import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15705342052) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7583703085) (lf 6376054863) (lf 3309867)) (node (lf 663569) (lf 1564735) (lf 1071984270166999238) (lf 3416479)) (node (lf 1286173) (lf 127008023109831) (lf 139104396091621) (lf 15301927012)) (node (lf 127005338427555) (lf 5704933443) (lf 140754200363224) (lf 15436415078))) (node (node (node (lf 1122437) (lf 139654083887216) (lf 1122437) (lf 1122437)) (lf 837768498751226002) (lf 1004422578034032798) (lf 3342667)) (node (lf 99516071190675) (lf 1144019321196232862) (lf 136905372803301) (lf 1245317)) (node (lf 12819095707) (lf 128107132035269) (lf 69826572574767) (lf 1376401)) (node (lf 32438747504683) (lf 52232641470535) (lf 1720444884026638398) (lf 16912908412))) (node (node (lf 6198790635083801870468) (lf 11584834533905444192282) (lf 15772475619) (lf 3490145)) (node (lf 118207768879251) (lf 55530505183301) (lf 131407546245347) (lf 15301910628)) (node (lf 11476967587) (lf 129207314800843) (lf 140203773485231) (lf 15436226662)) (node (lf 7315267629) (lf 136903762043093) (lf 141304291852528) (lf 125357748158536))) (node (node (lf 385041) (lf 4094124077) (lf 130307497435301) (lf 3408241)) (node (lf 50031738724379) (lf 8412670172896167501956) (lf 68727060930661) (lf 1245319)) (node (lf 125906229436579) (lf 14966989007) (lf 132507192074449) (lf 14362542166)) (node (lf 3154468903) (lf 14899962010) (lf 3227913) (lf 119861129461846)))) (node (node (node (node (lf 1204359) (lf 139653278580836) (lf 1204359) (lf 1204359)) (lf 132503030833321) (lf 8523603999) (lf 3506491)) (node (lf 1712273) (lf 8523341871) (lf 1071984270166769830) (lf 3359103)) (node (lf 10537361557) (lf 8486466157489772093574) (lf 139104396091565) (lf 1917063)) (node (lf 1035923583015338118) (lf 5839151123) (lf 140754200363224) (lf 16912810108))) (node (node (lf 1105927) (lf 103366241173668) (lf 778321) (lf 3473749)) (node (lf 99516339658901) (lf 401441) (lf 136904835899561) (lf 1474693)) (node (lf 14966841503) (lf 7969930299079227113608) (lf 140203907735787) (lf 12483436602)) (node (lf 129204227498147) (lf 1540278906820018198) (lf 141304358756543) (lf 117660227125306))) (node (node (lf 368657) (lf 103916399648923) (lf 15772442787) (lf 3424613)) (node (lf 963853893275631750) (lf 125907571876035) (lf 130307900334251) (lf 1917061)) (node (lf 12013854883) (lf 630853) (lf 9372026984762366017710) (lf 16107315312)) (node (lf 11611234469) (lf 136903762043033) (lf 3195139) (lf 16644636744))) (node (node (lf 1433745) (lf 103916399665325) (lf 1062975421309026468) (lf 3506545)) (node (lf 102815008792731) (lf 56630151028807) (lf 68726792429613) (lf 1474695)) (node (lf 125906229502117) (lf 14966972615) (lf 141303419314353) (lf 1917080)) (node (lf 11879702695) (lf 745557) (lf 3260685) (lf 131955757547606)))) (node (node (node (node (lf 1597587) (lf 138553901154406) (lf 1597587) (lf 1597587)) (lf 1080961228892078224) (lf 122610245099727) (lf 3547567)) (node (lf 10403094675) (lf 69823216705567) (lf 128108608659657) (lf 3473791)) (node (lf 846764701413228692) (lf 1477224663142154308) (lf 9298240007368016167084) (lf 2031751)) (node (lf 128104447385737) (lf 1531270608053633044) (lf 141304224653501) (lf 14228553812))) (node (node (lf 581639) (lf 103366241058964) (lf 6913040483) (lf 3424599)) (node (lf 6641530511650192507012) (lf 13356277955) (lf 132506789159081) (lf 13422862408)) (node (lf 270365) (lf 8560262142083443753096) (lf 132507192058063) (lf 14228267092)) (node (lf 129205167055019) (lf 122610110881943) (lf 140754602934462) (lf 15704997946))) (node (node (lf 1679505) (lf 105015911211163) (lf 1603340847750594596) (lf 3408231)) (node (lf 119307817394325) (lf 117111747322053) (lf 131407411765419) (lf 2031749)) (node (lf 8338730055520019054755) (lf 15906480331) (lf 1974385) (lf 16912621692)) (node (lf 12685025453) (lf 136903761928345) (lf 3416479) (lf 119860995244116))) (node (node (lf 1695879) (lf 139100906021021) (lf 1612349146651181094) (lf 3506547)) (node (lf 120409073885339) (lf 98530627489893313900199942) (lf 139104396091627) (lf 13422878792)) (node (lf 8412526040113556504708) (lf 7583965261) (lf 9445818464107209818288) (lf 17046896766)) (node (lf 12819226795) (lf 696397) (lf 3211535) (lf 125358956118106)))) (node (node (node (node (lf 73733) (lf 16913350780) (lf 73733) (lf 73733)) (lf 12148170915) (lf 140202699612319) (lf 3408201)) (node (lf 12013756563) (lf 139650796044462) (lf 132506789404841) (lf 1089543)) (node (lf 10805829783) (lf 119310502125765) (lf 69826572574823) (lf 17046757502)) (node (lf 1044928033423917192) (lf 14497259668) (lf 2089087) (lf 15436513382))) (node (node (lf 1630343) (lf 1396149972701069334) (lf 15504023779) (lf 3318163)) (node (lf 7822230220957885309060) (lf 15235342531) (lf 8855486620552901755048) (lf 14362386518)) (node (lf 2617548835) (lf 129206375243971) (lf 140203773485287) (lf 14630920282)) (node (lf 1053944578930204834) (lf 118761685827734) (lf 141304358969585) (lf 139650460008506))) (node (node (lf 1679517) (lf 855787295844155546) (lf 130307497681093) (lf 3309933)) (node (lf 972861642219094152) (lf 7822338331541218279556) (lf 1071986469458493610) (lf 17046741118)) (node (lf 95119098552483) (lf 1062963875027697860) (lf 1657386792527724592) (lf 1474712)) (node (lf 15906349229) (lf 1794139) (lf 3547567) (lf 131955623329876))) (node (node (lf 927837191354318982) (lf 1135011022429913260) (lf 128108608643271) (lf 3187075)) (node (lf 120409073868947) (lf 127007486189767) (lf 130307900350669) (lf 14362402902)) (node (lf 6912598055) (lf 1080978823360086160) (lf 203416228479026) (lf 14228455508)) (node (lf 16040583343) (lf 1024029) (lf 3244315) (lf 16644784218))))) (node (node (node (node (node (lf 1204357) (lf 131956697071716) (lf 1204357) (lf 1204357)) (lf 97318524526761) (lf 8523604055) (lf 3424567)) (node (lf 1187977) (lf 516155) (lf 1071984270166999206) (lf 3441021)) (node (lf 270365) (lf 7896134315035445444742) (lf 132507057823949) (lf 15435874311)) (node (lf 783718705347707014) (lf 5704933395) (lf 17181909224) (lf 1917096))) (node (node (node (lf 1220741) (lf 16913465468) (lf 1220741) (lf 1220741)) (lf 103915996995733) (lf 1144036915530088606) (lf 3375445)) (node (lf 117108257235091) (lf 4228358193) (lf 132506789388489) (lf 1376261)) (node (lf 14966579355) (lf 128107668906181) (lf 69826438291535) (lf 1474577)) (node (lf 1342097980676988962) (lf 1540282755446358086) (lf 1720444884026638398) (lf 17047126142))) (node (node (lf 7379382255801213173892) (lf 105016045559987) (lf 15504007363) (lf 3514795)) (node (lf 118208171548823) (lf 55531042054213) (lf 131407546245323) (lf 15435874309)) (node (lf 12013838499) (lf 129207314768067) (lf 140203773452495) (lf 1916945)) (node (lf 4094009381) (lf 119311441764505) (lf 141304157634800) (lf 126457259802696))) (node (node (lf 647185) (lf 8389107771) (lf 1062977070778040516) (lf 3441009)) (node (lf 50031738740763) (lf 1630279) (lf 62129722662989) (lf 1376263)) (node (lf 99517413531813) (lf 13893198023) (lf 132507192074417) (lf 14630977626)) (node (lf 4228243495) (lf 122060489179290) (lf 3178765) (lf 125358687682646)))) (node (node (node (node (lf 1335431) (lf 15705358438) (lf 1335431) (lf 1335431)) (lf 797232803100295312) (lf 69825364451415) (lf 3522875)) (node (lf 1543675923) (lf 8523341855) (lf 1071983720075411622) (lf 3383707)) (node (lf 12684861595) (lf 8486466157489704943750) (lf 139104127590605) (lf 16107044871)) (node (lf 92919941079177) (lf 6107586627) (lf 140754200363224) (lf 17047027838))) (node (node (lf 73735) (lf 103366241173652) (lf 778273) (lf 3490133)) (node (lf 117108525703317) (lf 1441185969645944864) (lf 128108474212521) (lf 12482723845)) (node (lf 8191210140627843104918) (lf 8560226109437932765320) (lf 132507192090831) (lf 13422362641)) (node (lf 129205167038635) (lf 1540282755446259734) (lf 140203773386943) (lf 119859250413626))) (node (node (lf 630801) (lf 103916399583387) (lf 8634112179769926238370) (lf 3457381)) (node (lf 963857191877664902) (lf 117111747289283) (lf 130307900137643) (lf 16107044869)) (node (lf 15235080355) (lf 893005) (lf 8855513644349823500462) (lf 2031633)) (node (lf 12684992683) (lf 136903762026697) (lf 3219847) (lf 138551887888456))) (node (node (lf 1695889) (lf 103916399665309) (lf 1062977070777794724) (lf 3391859)) (node (lf 120407194837147) (lf 56630687899719) (lf 13429788193594314162220) (lf 12482723847)) (node (lf 6641602578041397330052) (lf 16040714439) (lf 9445818464107210014928) (lf 16107372656)) (node (lf 12819243183) (lf 745549) (lf 3293453) (lf 16644751446)))) (node (node (node (node (lf 1597603) (lf 139653412798566) (lf 1597603) (lf 1597603)) (lf 1466419) (lf 140202699612375) (lf 3195205)) (node (lf 12013707411) (lf 140200551866543) (lf 128108608659625) (lf 3506559)) (node (lf 2080595991) (lf 1477220814650114056) (lf 8855504637150434525356) (lf 16912449543)) (node (lf 792726454291169416) (lf 119311307415701) (lf 17181941996) (lf 14362771542))) (node (node (lf 1122439) (lf 516119) (lf 6778806339) (lf 3473751)) (node (lf 7822122132367603810436) (lf 13624713411) (lf 136904835670185) (lf 14227767301)) (node (lf 88521290514576) (lf 1486230763086635074) (lf 132507192058031) (lf 14362001425)) (node (lf 129205167022243) (lf 122609976533143) (lf 140203706269886) (lf 131953878499386))) (node (node (lf 1286277) (lf 102816351084699) (lf 1603336999258325028) (lf 3424615)) (node (lf 119307280490633) (lf 125907840344261) (lf 129207851638955) (lf 16912449541)) (node (lf 1351717) (lf 14027432133) (lf 1657386792662171728) (lf 17046683665)) (node (lf 15906250925) (lf 977398781112287384) (lf 3449251) (lf 125358553464916))) (node (node (lf 1433759) (lf 139100905971885) (lf 1612345298024710182) (lf 3539315)) (node (lf 102815008776339) (lf 118210990497987) (lf 132507057873101) (lf 14227767303)) (node (lf 1368103) (lf 7583965257) (lf 9445818463007429755056) (lf 1474728)) (node (lf 16040452267) (lf 1024085) (lf 3244303) (lf 126458467762266)))) (node (node (node (node (lf 172037) (lf 17047568510) (lf 172037) (lf 172037)) (lf 12148170899) (lf 140202699579599) (lf 3424585)) (node (lf 801725406134829203) (lf 139650796044446) (lf 136904835915977) (lf 1089553)) (node (lf 12819112095) (lf 128106595147973) (lf 62129856897103) (lf 1245201)) (node (lf 1044931881915957384) (lf 118761551593620) (lf 210015244632158) (lf 1917108))) (node (node (lf 1122313) (lf 11584834534455804051498) (lf 15772459235) (lf 3375457)) (node (lf 1237015) (lf 15235375299) (lf 9150634525732254580904) (lf 14630469637)) (node (lf 2886000675) (lf 129207314784459) (lf 131407411994831) (lf 15301640209)) (node (lf 1417261) (lf 999917878962077846) (lf 141304224751857) (lf 116561655005256))) (node (node (lf 1679533) (lf 846779546229620890) (lf 130307497681061) (lf 3342701)) (node (lf 972865490711134344) (lf 8412634141899923931268) (lf 1062978719843958954) (lf 1105937)) (node (lf 99517145063587) (lf 1695823) (lf 132507192107241) (lf 12483493946)) (node (lf 8707709976289488486564) (lf 12765570287405265141786) (lf 3383707) (lf 16644735060))) (node (node (lf 139273) (lf 1135011022429913244) (lf 128108608643239) (lf 3219847)) (node (lf 837756402579759250) (lf 127008023060679) (lf 130307900350637) (lf 14630469639)) (node (lf 96218610196643) (lf 1080978823225868432) (lf 1859763) (lf 14362673238)) (node (lf 8781505959783715651750) (lf 1826911) (lf 3277083) (lf 138553095848026))))) (node (node (node (node (node (lf 1335429) (lf 16644866148) (lf 1335429) (lf 1335429)) (lf 132503030849709) (lf 6376054815) (lf 3391803)) (node (lf 1319057) (lf 8523341883) (lf 8781695141208057757862) (lf 3473789)) (node (lf 499741) (lf 8486430125394151096454) (lf 132507057823917) (lf 15436144742)) (node (lf 1035920284480454790) (lf 6107619411) (lf 17181909208) (lf 16107503728))) (node (node (node (lf 1351813) (lf 17047683198) (lf 1351813) (lf 1351813)) (lf 99517816152213) (lf 1144036915530023070) (lf 3391829)) (node (lf 117108525670547) (lf 4228259873) (lf 132506789388457) (lf 1376389)) (node (lf 12819095703) (lf 128106595131529) (lf 69826438291503) (lf 1474705)) (node (lf 129204361732267) (lf 12617996332616565440534) (lf 1720444884026638398) (lf 109963645616186))) (node (node (lf 7379454313395251101828) (lf 105016045559963) (lf 15504007331) (lf 3375461)) (node (lf 118208171532435) (lf 97926090784102505085681668) (lf 131407546245291) (lf 15436128358)) (node (lf 15235063971) (lf 981897982156300482) (lf 140203773452463) (lf 1917073)) (node (lf 7315234853) (lf 136903762043081) (lf 3162371) (lf 15705112648))) (node (node (lf 9961593105864873607174) (lf 68723570860077) (lf 1062977070778040484) (lf 3457393)) (node (lf 50031738707987) (lf 47833655337027) (lf 62129722662957) (lf 1376391)) (node (lf 125905692598437) (lf 14966972619) (lf 141303419347177) (lf 15302066276)) (node (lf 7449468967) (lf 14698496154) (lf 3195149) (lf 126458199326806)))) (node (node (node (node (lf 1597575) (lf 131956831289446) (lf 1597575) (lf 1597575)) (lf 1080961229026328720) (lf 69825364418639) (lf 3350935)) (node (lf 1812127763) (lf 8523341883) (lf 132506789404901) (lf 3408255)) (node (lf 10805813397) (lf 1646665) (lf 139104127590573) (lf 16107233392)) (node (lf 128104447402149) (lf 6107586579) (lf 2072701) (lf 12483723322))) (node (node (lf 188423) (lf 99517749035156) (lf 193520355377184) (lf 3359063)) (node (lf 117110136316053) (lf 4765294659) (lf 136905372803273) (lf 12483338298)) (node (lf 1318945) (lf 8560262138234951729288) (lf 132507192090799) (lf 13422960712)) (node (lf 102816082649251) (lf 12617996332616565440534) (lf 140754603065566) (lf 125356808634426))) (node (node (lf 9887797121271134814212) (lf 105015911276715) (lf 1876069) (lf 3506533)) (node (lf 963857191810515078) (lf 125907840311491) (lf 131407411962059) (lf 16107217008)) (node (lf 12013887651) (lf 14027432139) (lf 9372026984762365821102) (lf 2031761)) (node (lf 15906218155) (lf 119311307448473) (lf 3227907) (lf 139651399532616))) (node (node (lf 1302663) (lf 139100906021045) (lf 1892455) (lf 3424627)) (node (lf 102814874558611) (lf 56630687883331) (lf 13429788191944442740780) (lf 12483354682)) (node (lf 8412490009117514285188) (lf 16040845519) (lf 9445818464107210014896) (lf 2031768)) (node (lf 16040468655) (lf 1024091) (lf 3326221) (lf 138552827412566)))) (node (node (node (node (lf 873787397950718084) (lf 16108044400) (lf 873787397950718084) (lf 873787397950718084)) (lf 483379) (lf 122610245099679) (lf 3211591)) (node (lf 10403111059) (lf 140200551866527) (lf 136905372803303) (lf 3539327)) (node (lf 6375858207) (lf 1477224663142154248) (lf 9298240007367613317292) (lf 16912539772)) (node (lf 1044931881915957412) (lf 14497259716) (lf 17181941948) (lf 14631207002))) (node (node (lf 1237127) (lf 319511) (lf 6778806307) (lf 3490135)) (node (lf 7822230218758660702340) (lf 15235326147) (lf 9150666052579048063176) (lf 14228168788)) (node (lf 88521290481808) (lf 120410416455883) (lf 140203907735759) (lf 14362484822)) (node (lf 837765199746654370) (lf 122060287959238) (lf 141304359002361) (lf 16644522042))) (node (node (lf 1417349) (lf 855787295844221098) (lf 1603340847750348836) (lf 3457383)) (node (lf 720660063086346376) (lf 125908377215173) (lf 1071986469458690250) (lf 16912523388)) (node (lf 55528357404707) (lf 15906513101) (lf 1657386792662171696) (lf 17046839422)) (node (lf 12684992677) (lf 1117012018962432152) (lf 3482023) (lf 126458065109076))) (node (node (lf 1695903) (lf 139100905971869) (lf 1612349146650951718) (lf 3252619)) (node (lf 120407194820755) (lf 127007083520195) (lf 132507057873069) (lf 14228185172)) (node (lf 56628003266595) (lf 941365585509941392) (lf 811091) (lf 12483625018)) (node (lf 12819226791) (lf 696349) (lf 3178773) (lf 15705260122)))) (node (node (node (node (lf 303109) (lf 16644964464) (lf 303109) (lf 303109)) (lf 12550824099) (lf 140202699579551) (lf 3457353)) (node (lf 1220629) (lf 1144019321196232862) (lf 136904835915945) (lf 1187973)) (node (lf 14966595743) (lf 110514274869385) (lf 62129856897071) (lf 1245329)) (node (lf 1044931881915941000) (lf 14295793812) (lf 210015244632126) (lf 16107602032))) (node (node (lf 1188959098322862084) (lf 11584834534455804051482) (lf 15369789635) (lf 3440993)) (node (lf 5838659603) (lf 1017924579749298371) (lf 9150666052579047833768) (lf 14630821978)) (node (lf 6644129827) (lf 120410416439491) (lf 131407411994799) (lf 15302008932)) (node (lf 4094009387) (lf 122060220711062) (lf 141304291885304) (lf 117661166649416))) (node (node (lf 918828892453732484) (lf 855786745484361882) (lf 130307766132933) (lf 3285391)) (node (lf 972865490711117960) (lf 8412670170696942895236) (lf 1071985919098699946) (lf 1187975)) (node (lf 125905424130211) (lf 6375989319) (lf 141303419363565) (lf 13423018056)) (node (lf 1433647) (lf 122610245001371) (lf 3178761) (lf 138552693194836))) (node (node (lf 270353) (lf 1135011022429847708) (lf 131407277777095) (lf 3375485)) (node (lf 981871590655615122) (lf 127007486173379) (lf 139104127639757) (lf 14630838362)) (node (lf 127004935774371) (lf 5839167571) (lf 1851570) (lf 14631108698)) (node (lf 1450033) (lf 6376087639) (lf 3178789) (lf 139652607492186))))) (node (node (node (node (node (lf 1597573) (lf 138553766936676) (lf 1597573) (lf 1597573)) (lf 132503030849705) (lf 8523604047) (lf 3440955)) (node (lf 1450129) (lf 1040447) (lf 1044962122311188646) (lf 3539325)) (node (lf 10805813403) (lf 8486466154191170060422) (lf 139104396091597) (lf 1916935)) (node (lf 1035923583082487942) (lf 5839151171) (lf 16712007896) (lf 2031784))) (node (node (node (lf 1613957) (lf 139654889193596) (lf 1613957) (lf 1613957)) (lf 103915996881045) (lf 1144036915261587614) (lf 3424597)) (node (lf 117110136283283) (lf 499745) (lf 136904835899593) (lf 1474565)) (node (lf 14966579351) (lf 128107668971721) (lf 132507192090855) (lf 12482723857)) (node (lf 102815948431523) (lf 1540282755446358038) (lf 141304358887647) (lf 116560715481146))) (node (node (lf 237585) (lf 103916399648939) (lf 15772442819) (lf 3391845)) (node (lf 711652314142883974) (lf 117111478853827) (lf 130307900334283) (lf 1916933)) (node (lf 11476983971) (lf 1053955576194228418) (lf 9372026984762366017742) (lf 16107044881)) (node (lf 11879686315) (lf 119311441666201) (lf 3187075) (lf 131954818023496))) (node (node (lf 1302673) (lf 8389107757) (lf 1044961022799544484) (lf 3482023)) (node (lf 10404368998033204142098) (lf 47834058006599) (lf 68727060930637) (lf 1474567)) (node (lf 125906229469349) (lf 16040714443) (lf 141303419314385) (lf 15436284006)) (node (lf 11879702699) (lf 122060489179290) (lf 3244301) (lf 15705227350)))) (node (node (node (node (lf 1335443) (lf 16644882534) (lf 1335443) (lf 1335443)) (lf 1080961229026295952) (lf 69825364418591) (lf 3522881)) (node (lf 10134659219) (lf 69823216705583) (lf 136904835916005) (lf 3441023)) (node (lf 12684861589) (lf 44535120453701) (lf 9298240007368016167116) (lf 2031623)) (node (lf 128104984289445) (lf 1744981) (lf 208915598770236) (lf 13423247432))) (node (node (lf 319495) (lf 846776247694688404) (lf 1859683) (lf 3408215)) (node (lf 117110136348821) (lf 6644359235) (lf 136905372803241) (lf 13422362629)) (node (lf 270367) (lf 8560262142083443769480) (lf 140203907735783) (lf 14227767313)) (node (lf 129204361715875) (lf 122610110881991) (lf 140754603065534) (lf 126456320278586))) (node (node (lf 1417361) (lf 105015911276699) (lf 1603340847750594628) (lf 3359079)) (node (lf 119307280507017) (lf 125908377182403) (lf 131407411962027) (lf 2031621)) (node (lf 15235113123) (lf 13758980293) (lf 9372026984762097385646) (lf 16912449553)) (node (lf 11879686309) (lf 136903762026649) (lf 3326211) (lf 117661971955796))) (node (node (lf 1433735) (lf 139100906021037) (lf 1612349146651181126) (lf 3473779)) (node (lf 120407060603027) (lf 56630687948871) (lf 132507057873125) (lf 13422362631)) (node (lf 8412526037914533249156) (lf 8781650092566125297862) (lf 8892402629997261095088) (lf 16912679036)) (node (lf 11745452199) (lf 745501) (lf 3162383) (lf 139652339056726)))) (node (node (node (node (lf 1089541) (lf 2031850) (lf 1089541) (lf 1089541)) (lf 12550840499) (lf 140202699612367) (lf 3375433)) (node (lf 12013723795) (lf 105015844126878) (lf 132506789404873) (lf 1105925)) (node (lf 10805829787) (lf 1477224663142137864) (lf 1957999) (lf 17046683655)) (node (lf 8560081976655523119240) (lf 118761551593620) (lf 16980476092) (lf 15302295652))) (node (node (lf 1368199) (lf 4228276263) (lf 6913024035) (lf 3391835)) (node (lf 7822230220957683957892) (lf 13624729795) (lf 9150666052579048063144) (lf 14362001413)) (node (lf 88521156264080) (lf 120410282221763) (lf 140203907735727) (lf 14630469649)) (node (lf 1053937981860438178) (lf 122060287959190) (lf 141304359002353) (lf 138550948364346))) (node (node (lf 1417373) (lf 855787295844221082) (lf 128108474425541) (lf 3506535)) (node (lf 7969714099905612644488) (lf 125908377247941) (lf 1071986469458690218) (lf 17046683653)) (node (lf 1315075282931302404) (lf 15906480325) (lf 1657386792661942320) (lf 1376408)) (node (lf 15906218149) (lf 1117012018828214424) (lf 3514795) (lf 15705210964))) (node (node (lf 1695919) (lf 851282596235411612) (lf 131407277777123) (lf 3449251)) (node (lf 120409073901723) (lf 118211393167559) (lf 139104127639781) (lf 14362001415)) (node (lf 6912532515) (lf 1080978823360118928) (lf 679987) (lf 13423149128)) (node (lf 16040452263) (lf 1024077) (lf 3162395) (lf 131956025983066)))) (node (node (node (node (lf 565253) (lf 138554572243056) (lf 565253) (lf 565253)) (lf 12550824083) (lf 1144036915530088654) (lf 3490121)) (node (lf 1243008891726479364) (lf 139650795946142) (lf 128108608430249) (lf 1245189)) (node (lf 10671579287) (lf 128107668906183) (lf 69826572574799) (lf 1376273)) (node (lf 1400875) (lf 1761367) (lf 210015244501054) (lf 2031796))) (node (node (lf 110512261243017) (lf 11584834534455803985946) (lf 15369789603) (lf 3473761)) (node (lf 5838725143) (lf 1613893) (lf 9150666052578913616040) (lf 15301640197)) (node (lf 11208532131) (lf 129206509461699) (lf 140203773485263) (lf 15435874321)) (node (lf 7315234859) (lf 119311441764553) (lf 141304291885296) (lf 119860189937736))) (node (node (lf 253969) (lf 1548349) (lf 128108474179749) (lf 3375473)) (node (lf 1269787) (lf 8412670172895966150788) (lf 1941613) (lf 1245191)) (node (lf 125905692565667) (lf 14027448523) (lf 141303419363561) (lf 14228324436)) (node (lf 4228259887) (lf 14899962058) (lf 3211529) (lf 139652204838996))) (node (node (lf 401425) (lf 1135011022027194524) (lf 128108608413863) (lf 3391869)) (node (lf 981886983818403986) (lf 127008023044291) (lf 139104127639725) (lf 15301640199)) (node (lf 127005338443943) (lf 6107603027) (lf 141303956185305) (lf 15302197348)) (node (lf 7583703087) (lf 8523604059) (lf 3309861) (lf 126459138850916))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x95233dc51911f9184e33d8612935f12cc2c149ad896616261e885889357024408480b6935305040b849a78292051c12a49a58a2e0b8c24049a3807e0f4406d49a18c52163a4cfc3d10b0d267629c85b2886f05dc21b8470911712cc445499b836609524ccc21704a9265e17983b4932b104c2d9499383fa26460b98192931f12a42c1468b8aa6193e345864e931b12cc487498b870a1f422f8c25d04aa042c2f8451180ca17bc2ee450f8a1e016c2884989842a0a3411e498780b2015c28949858b2a260e1f083df03b2042c430805c85370494094887285330a6c03982989243248441c498180b2016c13b497f84c61ec2438c871004e119a4bec4af0b0525ee13a85948cd719ac2bc49798ab6160a4bbc12107c125d62808592915f00dc45749738a6e0a4c2d749718046009c1cd496f87d21fca4b6c3c1073125ae388807892d30044009893c92cf10c4405467982160f922f7c6790bdd2596159834692c71fe41e587be91c311bc470844e92c3008c0878508920715e448183a292bf008c013839c92bb170c2d6495b8b6a16b24acc5b90b01249e044808305c60bac49346498cee0afc324844e8c4f19dc313495784a615f24aac6770c9125464a8869092a7134c1f3461b8cee186a4a8c65508dd253e269825c929b14644a5c741129311043a24947813203ea4a2c01105fe031c1de49438a7216b2476c43109c223b24a0c3a308de24fe32a8632927b08842be493b917e24342cf4939842e2362318c6770c620e8a333c6910aae19963338664926f0bac49ac373062124ce10b857c9263086c2be48c189462302497c43902ce124c23348bd85d622f2496c51905d624ae471859a8be717cc0324929891a118a320c6430c81249e194872c924b18b431d4923921a11d2490c5530d131a24345c68b0cbd247e2a784d490db1124436490185c6240248ec0a7045d246e482857c9233133c12e49178792161248ac2870b45244e247854e9223137c227490f878a161a301c6770c052436347890b8cee194a484c44109a9241e21d8744920b003c008844a920718bc340866a9203145c23748c39186114247fc34707bd183e2db85928bb3176430748fd8806166a2e9c5d30c9123ee1b9855291f30dcc2ac48f785d611ca47ac3870b8923ce24a88f18b76160a477c5b50b25172633d85c88bcb1794032484185d60dcc2a9865f0d1621022f1c5e30099171e1fd83ff0b8d23b6161844e8b8f0f7c39c45c58b8e1712475c2eb074509ee159834f05bd09e613d805704f122b604b80c686ab0d541a98462911314cc0c084828cfb0c0433e484b8872119a35bc2f909011abe24b84828d470b24233461d8cce187233ec5310901192e14688b68bab0a1c2ce45d18d9e175434f85830b0a007c00c83cf07a20f2435986af0d6e174444e4629910e19f2312c3c90b0d175636786250baa15fc11a86a30952127445586bf0d861abc21882eb1106238423946258d6e1b3c2ea857f01761a8c254849d11561afc36188890d5d175634f85870792212c35b45d18c4a18a42e885d50c32192c456831691d314a443248cf8806239a456c8cf1159239e143859e91cb100c45b88e390fe0e8a465c6770c6118b6345862c90971a7c42586d70b6a1b4c2c383cf1195212e34f82870b0e0f3c359889d109622da470c8790c89233e24a84a1119d237e056839891bb12bc2df48db85d611ba46cc43b0af9235e05380f9013523560b384a5087613bc23248d386e610b2468c57b09ad233e36188830d7d2336158830491970fcc35948c984da165a463c0f904b92316291859a9187221c3224883803e007444148c185aa118a284c5070a1122fe28c88bd886211ba45dc43108e522e6218851908e122de201859e916b106c459c5430b5922c6443863a915f07d403c484b90961a22456c3730d95191e34086468a13142402e45f78cf217da455c4b30b0d22a610b8256914f138443a48a586860f92451c51f0b35176e2ed86890b3d22861368256913f089c234489d803e006c1be83909137104444cc34107cd225e1658394912b143402e48938a5e16ba33fc6810cfd22461e08586911f0f042c2488d891e161a445c3c50b01222621888888c5710541de45d78bae18aa444c01f003a006422986470ba2186418982e30771221e3458688910b104c1de48838862114a440c2fb10f5187e2eb861e90ff18c433b868e90fb0bec243487b877e0ee243cc68b0c9d21de161845290eb10c4228487387820eda282c46708ca0d5c282805c90e3119c232835705b1219e1b5886690df15141b5807890db06cc26e486b82fa127424348698a4e1372433c1f900f121962dc85ac90c70d441f2486186a2164a42fc24907c1217621f857c90b716dc2d64833817e02f441946558cce195242cc0970af9215e14a841d0b65215612b885382520f82428c0f907c1213e2ea864a909b11042be484b8bb6188a424c46908c612a40b5484784e220fa2f8c4d709ba07641a8805c8bcb17c42e5c04d0b9617922e2c5c500012116223834309b5210e000804d0b8a19e42f148418c9e11ba41fc4ff09fa017241ec3411077105c1ef4839851a167241bc2fb076920d619e82bc906705dc0bc8831800201942e4867b0be120be2f880648ba7174c341482d856a0acc26a482b815a0e6a414c0230122042407d806700b9) (q (ReplayFast.packedGroup 6 0x6fc11d4a77811a262253ac34d06e929ce3928009001a002c34046318d1e0bac31840e787da0fcc3e8408d822602340734a71879e1612537c00b0ce129b600586bc94d7181411e4a698ba6163a045c08b07120e9a533c43b08d12996167839494c7164c278879a94c31e7428c879886270b0c1894a5f886221da52ec4031499296e21d846494b3051c0da4a5786fa1fba52ac23d01be0f82529ca3f105d1156161845494a30f4450d4a4f889206a426b4a4d86fa0e9a525c37d0bd929260068009006d261621d84fb08d10dc627183710aa5260e2ca89830b2519e62ca859303b2257c4c2867909ee142c02e810b021e0f941ce8a4786ca2592522c695047919e62ca859303b2257c4c28679021e017443083e50122279233cc1d912be0e641ce83cb06ae0b6c02e82b30cf1290e29384808d2b182c34a4a4189ee206a51fc3f507e2172a51ec51910710e061c083830b8928ee1c685cc94730f042c04a378e7e1c0c2f24a3588ce118c0eb816a94670d541ba40e3871a0e2c0718830946320541b987c4945f1f741f487fa945b0df44964a2b925a1f2a514c4f70b25289e1b58302944b10e4247848094470b3c15e42918872118a147c291051e1792510c4950b05287e3478843842a17b2072c0e5108528761b983149437126c2c04a19810201f421647398e720034004800b0cd5285e10a8636942b18dc3464a1389be164a508c4310c6d283e3ca83fd0f2528363ef8a0b87d21ff2504c79107d21e52503c385074d281650283ff08061f82502c7ef07fa1ff2501c1a509b128061f687f886c30d841b4832e8be306cc2f849ff824603f24fec3ed0ff927ee0f981f702a127e60c0848a93ef06cc4dd84d693eb26ec26a49f380ee0d944f8c4dd039a06d24f7c039006a0ee24f6c127019527ae1b0830a93d30da418449e787da1fd24f2c12301f526a64d4881493c70a342cf49e1883e0db42128073024e153c23e83b893bf0db42a789dd80e6109a4edc449084708642be441f884601d420f49d980e201b421349d78abe159426a49d5888e15f24e9c127019927462218480939b08642be8145045126fe1158231043205b2022c083008926a62708800905310ec1678343073a13540e683e509f220a24a2c3ed0fc12336009814d068a137238cc1c709ad1c561f6866a8e030acc16587008df3003c10d86f88e23120c245831f097d1c3602c80fa8e13009401182308e0b00e401b848a8e0313540e685148dfb11a436ac1410da91be605386f5845a08ac0ea816c8ddb0d0c19d82db07291ba624d85868dcb10ec16786e186860af236ec3cb0db7129c2c341cd89aa073426e46d5839205aa366c3ed0f55005636680148da31ae437646c98d6a1ba2362c6d50dc91af636886e08d3b1b6436e469b8d921b6a34bc6b10d2d1a0635486808cef1a8433b46758d8a19d2339c6c10ce519c635286708cdf1ab4337466b8d7a19aa32ec69d0cb9190e34d86428067008401940298d3200a2306c0170c191bc601289a880f3079c466404580420112020c0210081010e0108042807b01ec015803c801b003403c400b801601e2004c00900f1005638680148ddb1be400a46e98dea0052372c71500291b8638880148dbb1c6400a46db8e12005234bc6f100291a0637480148cef1b8400a46758e0a0052339c701002919c637280148cdf1bb400a466b8dfa005232ec6dd0029190e36d801480df01bc00a406d80da005201cc039002900de01b8014806700cc00a402980520052306c697002901c60388014806b00d400a404d8c1a0132000c60d0001173e32e85ce8b9b19d42e645e18cea17822f6c6770bd918de340866a8c231a0431b46058d021812305c6110c1518d632186348af319cc2bc466d8ce215e22f6c66d0af117a63378578809b17b402645e78bce01322e7c5e9009900062e780008b9b173400048e188622382419c02d1065246e04c891a914300344a24889887626fa437c217114121ae222888890d300e443742f1888221a20abc01d02ad0b1601882f0803f007c162409f888a21aa01ec0190079006e00d809e921f129c48749a9839226a2466c087139922b601c88cc86f300d4456430b81120de2184c03906150c0e01c8302860f00e4183430580720c2216ec0390609009e01382dc808b00cc022437b81120dea1bac08906e90dde04483768163008c05840b5804602d2059c023016502de01180b68417021c105420f810e083a108c087042104d60428134808300cc0204137810a04da021c0330085219e01c8866818f00d406340cb806a032a064c0350191061e01b8186830700dc0c140cd806a033216cc02705b102e601180b8841b021c1064133810a04ca0c2c0370309062601b818885bf009c16f42db804e0b6a170c02705c105c6012817082db00940b6416f804a05ba0b5c02502d526ae01189aa92cb0d3c4b2427b804e09ea4e7c15b02c606da4e6c1c70419272e02d827e93930d041ef49c788220f7a187c30f0aa527161a084410a7613524e1c34106dd22c6458842c9383132c1f2446b85a611aa4dfc4f909aa0d3c23149bd8246095a4ddc4f309ea01722f7c1ab04a901962f780648c7307340db45eb809a18e42f549b988160e141d146538ca619dc34788fc936f0afc18849b583fa06724d9c4a90b0d26c621887d28b93172400048d191a2) (ReplayFast.packedGroup 6 0x1cf257dc2b50b412be61f987309147221c4514af782e6121a57ac0db01ba023c066499984da2662551c82d15452bce0d984da95e3085c1148aef84d209ac02e4aed843210fc116822908ca119c087835703b20172575c2930a8216ca555c8790c5a2aaa574c0f102212b9e20a8ae581ea0f82571c3c1072928ee1c58a3a95c3085c2144adf8b2a164c138850892f725ec41f4add89322b5e0bf848295ab049c0634ad3814e02bc07e483190620f82568c71d001600340048676869308042f2400380060d2255dc0031575225600188948aab000c2aa4115800604524c1c003130529260018a4893ef000c4fb45f1800617c2037c00300dd276600189d893eb000c4fa406d800601b201ac003006901c60018070806f000c01b49ef800627ba01cc00300711c1600187049377000c4dd450980061422282c0030a092126001884880bb000c02e483f800620fa423c003108d103e20786bd079e19da2d0c35705b5103e00185a10cba103c1cc80ab0ced2b26205859a8cd7000c56a45a180062b4c00a857b006a00e42c9859715a219ac35e85b50d3a2b5c5648287077a0ffc2d086d10d1e1a4c1c288cb0c822b7c34b8add07452b7e1e5839904461a0256ec0030af600dc01a803900660bac1b98675085a121c096857f01b619da56dc34f06892b660e8820c95a3000c036859715a2164c5698ad70b6a1af256bc00300da01c42e0842715ab0f044f74ad38b2616ec35e4ad187c2217c567c10b01f52b360e481b49593000c5644acb888214e42454ac7958e1af2564c5170a321c1433a4ac7800613c427f806f041a197441f827509ee25ec56380a90ced2b1e0018035006e00cc4df819b0afe036433b440f907e1a6a145c40f0516168a242c4410a4e1212562c4410a7a005a561c2eb070a0ff41d14a9d882a0eda521c2dd0779284e00f80148e130e1420583a68db3102c2cf46c187be1aa61b684d4804b14fc20b85b2804716cc2af85b080071aa40018023004a08b235ac26d045d1ac634788ce8d5b2a7401e46a583f20a7a34cc1b10526097230ac40d05ce0e8a08cc119019917fe24e85868bfb16d42ca45c98306122a28fc0bf074d079620c83de80ab0f1c1db4053881a147a010c1e5038a179200bc1b109ad001e094812304b1001605d812d01a9000e003800500061af435482170e12005c010805500a616ec13e4021802e001c002800312fa19c200bc6a90e12085c029805504fa172436c86ad000e001400180150bfe185435a82130d32005c3528021093a12a425986750d821ac4218851907030b0c1b9883912421a3c2728955121617b4229843702af0e042fe815693e3121c299818293a710cc21a85c480430154010802512e306640ce81e90419257e509844e927f037406c811902651ae629c85ae8d43126c181464f89c200522ffc95f0d6a000c00280070bfe0fcc36245ff8c9e1b6435c895f0d6a100c35080530046008400380050006239c34788cb149a02ec06a811707d219aa08bc133022e17fc1f049298a7627c2418c36507c9193e00380050006172410b86808b93014c00380050006172433b463987c2048414b4615878225c22e4c5b50b0a008c01080030b920f244e9861381aa17fe08e81328b93256c2d881f9052e049408d80d48aab13ec27c805c885302b411543a187520e0e49f847286bb0bb41778830869309cc13a805c861f03c41f2430985620c22162c2830f710b0612b81cb04b90ab6454825b03e218e2151c16708c908de21781e39252113a0e1c6470cc104560b384fb09f208a4116810f00b904162208a42803f13842188519020a167400f846f0ca2242c33f86630b1e0a8c2aa401f8a3204142ce859b08621384018811506ba070c3318955121621d4227888311720ab400f8615058a0e840f1401f869204e430985c9003e0e0c0f1c2370bd9070e28c81050b3613842148552820b146421884e10d1e1a343488955121619fc3328875089e220c45c858f1562070c09c8349020a17ac2ff8156822b146421884e1022a166c347869112aa1994187844e822b0bac171851907f6045455887330cc62554476872f0e96077e1e083b4822b146427088fb0062146421884e10cc6198432f89550cfe221c43a844f1106163c2ce81c3058204140ef85cb0229077e28c84e103c6077c45c864f0aa92b0608f80c6957f110c222869a822b0d7408a882e957b12ac01f832c93e315ec4f84abb8016003401a4ab987720da4456492b86d622b2494c2bf07291a1e16b89288a3f147c173892a8c17182c3434ab786fa1de255ac31b05620b6a559c2b706c60c0a558c08100fe155a44ac50b11292abe3308552955b0bac555c46f0aea0e8a554c4950b0d2a9e2728554954b0acc551c34f05b52a861f08a8107392a7e1f987de953b17842f34a97952e0c4254dc2e51535068e09e81a28db70f4436d4951869e0f92462c46508d2129c16c42e98a460ba44a888c495370e1c1d143ad91960eb254cc3ab152f18b430b4a9582e622e2549c37d07452a461f487f68dd30f443744837878a20da547c3ff11cd2a364f283e495072a0c1ef4a8b88d22a2636a84da950f023411e410386e6040c2164a85889215f2541c12307c92a060848091016129fe084839c943b00c40158a1d0ddd29f627b859694f700f418a4a79833e135a132c2650b1e))) (q (ReplayFast.packedGroup 6 0x2e1e1a18b36970b14e434d4b83801a002400586d097032d1c493847907792dfe2e185b096fb066c0cc81cf04192dee02280da96f30354083813296ef0df4481420f80ee01d402e80fd06822dd4107850f03b52dd62b4856503b52dce4b68ae3021e0d5c02e4b7187c20f7c078833b00b92dbe2c1858507a212e22f7c26f0bdd25661e584ad12b12db60ae846696d7056c1144b698b2a164c283c5070005289e2418a27090d06be0d7800a96cf122c241849106052d962a285ae96c7096c09080fc96c325143f64b5f89221ada5aec59716b709c45acc26f00b92d5e2ca859304e222525aac3cd072a0b441cc854915e20b1c34080ab01be1e3407f80fb13ca260c03a83df12ca112441f81a90b2e135c12f85170f3e16d43d188390d1a2d4e302898896a316bc2d881f306da00225a7c52b0a5a00225a5cb4b169b111c22486709697135426d81f3169314ac5374af181461d52027c04f15e12b7e0278ade95db013c5764003809e000a44ac04f112915560278554822b013c08a4983809e260a33cc04f0cf127de02789f68be3013c2f849f5809e27d2005c04f001500260278008801b013c00649bb809e26ea4b0c04f12c11426027850890d3013c4344505809e1412020c04f0081010e027804290cf013c433405d809e017241fc04f107d211e0278846968f013c3908009001a002c01c8488968b07540b84a6d809e0034536496b809e105c20c896a95df013c5774b43809e20fc26b4b41809e017419b83de94df013c0068a6e967f0d9c1ef4b3d811e031a4dec12913792cee2bd848713a22ce60fb8182952f2a5c1d4490d8b4624343a24b3789b613540f981b4954f08045534b35809e002c004800d0cdd2cc626a8b3109b12cce027852913ea13642d78b3188922cbe0f881b492f7013c4bd85928cf71954348867a965b15d4595c40312590d161b182b706892ca624e848290fb127c43e4b27843e08743404b258a8a16ca584c11f16112c8e0948976964312342414b1f8922120a58ec0f104b52c6e17b83b48a6b14d42d64b1982e61d121afc35f14e908e61468215047118a631488e6962f007c3ce4b15838e082a589c6290cb92c460be8198961f197431489e2961b0d0c1814b0b842a1e32584c09501f52afe02785b1157e16b249ac2c312692aee027800915752c16218844e96030f7c1a6c35f069a0dda57ec27b07bd2bee0998135021a00fc06c427f821e09fa57cc41b0a7e16b2579c37d05d60b0c1b98a9711d52b760fc854a959b013c005800d00121b12560c1eb03352afe0928866946f07dc390c04f0e411526027810900b9151e2a380770a910d76018835c8e030ad438048cd8af62332343c6c3146d140e281868693e70db44f94a598a662b724fcc44513f106fe2248af2834706fc0d14a23887a288a524c1ef14b11cf61b1873c88b3116457d4a3f82822b324a6c0951581252e2208abe9293013c0058009001a19d235bc6b7124f013c004800d00161c12457c0a301351d3602788ae8e43002c52442a9855210b238ec21d0af908961d5887f116d021e28e8a52810b12a4041c3cf0b0d01ae10f857c80d305240c140678ea2060a028c13f0305013e027806b0432019c11280510e41019e38e874d00d6086c042808300ce035406e83c9019901463a68087010601a4028819c920f05040b6406b80d2019c0358a728eab0f341cc4751829215f2133c2670b1d1abe29786ae8e930044058404f809e15f23a2c43108e11d0627285e28e7b0adc16e47358b761cc627885928d63232c35845df947e177a028c49d00a11cb61e588aa8e030b3c38047298a9e135a1a4c1ff06911c9624785828cbb098c2c745c786860f7a2b9c1b509b90ca615488f885730ae416e408981f2096a027c04f0e9901460c48192809f2bf4194806900ce01ac028844d009e1cf43a28449088e19740538a72809f1cc43a2804f0e9215cc194857f0112021c39285c70ae11c9602787490ae60ca42bf855b0b262c022b9c04f0e92022404387450ae615bc2e3c4f1160115ce02787490112021c26085c70ae5013e22680510e4a013c3a8872915fe1cb4398839d0e8a029c22484470cb91cb60278b008e530ca41e58af8809f1c942a8844d00d2019c0278051124e164c2ca8513098209b43948755052e16ba394c725124e16541368729120e1cd44a48741010e020c4a688390d1e242c45f88b905d605cc390872d0966066a493c9070e6a25243a0844d0652022404180510afe16d43aa894d08062c1434788cb121622fc55682e30e5a0f2c583832a920f0ca41e4871c8e7b0f2c57f839c86530ca43988395056a0e643a284490cba028c38e43298b0a0ca43a485c78b762c02194c9070e7a161449383290e5a252c21783f303861d4428c85b50ea90ca6028838f120e2c1c39e858506521d542da8b008653171c19486550d222c12583c2b505bd0ca6044808306620ca423c82e3117e1d02582c94d0b35171e034806700d601441fd84030e6a0ed41db83ff0b8e0ae439c834707c2112404a865c924f241c39e838f0b0a01a4033806b00a213843a887450b6a110422484470eaa1d0432e82df129a249c45f86550d2220e4394859b07f60ffc4288738924f0b8c49387350772030438e4b0381f20f920e1c3730586154c0e1844e96030fcc3a84aff856a0b6a57ec7450876) (q (ReplayFast.packedGroup 6 0xa044428acb0a521b444a480150afa0bac10983730622186430b861b0c0a21e45558663048208f423a8401080a154c0f081bd00ca139c2f142d9841e2a8c22b8bf5030e0b6409489f317e22b3414ec29d0b252fc60948b978012003460d42d9841e2a8c22b8bf5030e171c16c84ab12ee19c4598c9c900110b666088c2f05b10a762d4829c95472c8c5518296960f0f7c1f08aa5182e2fc2551c187041e2c1c591807703f22e5c4168aa3067601bc191831b0732305c04783e110f62cc42134c05900a20944118c0d101d2cc605381eb03e216a42c98c0502de12cc3cf4b0784f62fdc5cb8c3107be27cc1b68b0700b62cc2618c27b0e1a0f92617c05b166d2e5e0fc8a031661083e5cb820e985b21444d483de985700241b28b0298530034613c009184b306c5664c239016146440a491d84362472610c3bd076a0f244a64c1f8a9a249a608c34f05660b62107c20f0531301605380a504f2076c02e420f9822083c22b8187180a0b3c5d6857d013201bc14b4c05980a16a42c98bf8983b1b1460dc3f30d91304603a896517ed30161f083df0242259403b8296841f083c5cbc187175a03e44d4824f16462e5c602829e972f0a4c41d8b96935325941598070841f083c59189a9175a164c60b839906462a9460883de935326a414c4c19814e01ba60ac31b18030ac41814b8b97c215c42bf85bc9353083c0c38bad02422e2c20b85ab0b521d345f08c150242305c15f81eb0ae2300415882b5091625fe40c88011352259c227884f0d0a25fc6074c0180de02643cd839906460b6c13e822a97c30c841a983749717083c5d68121182e0f7c1a782b317152f062b484b102de09e40ed420f84f62fdc1078c1917c22f042c985a9053d2f8660c827b17ee2a340c38281057e306c40b8c1d15fa0fec600800d056a0db45f085c9893a1722600c3fb057e30040134c1d841e205c13d84ad004e0ad41f2824f0af9306e13d8bf71076305260cc20f04f6061c1f280f9049e301603782b50af9083e0c38c0504f62fdc150827b10761c341078c148e1b0034004870d05bd30560068c0b80121a6a602c27b07be301414c85a90b253016039827b07ca302c1ef83fb05020afc6028c15102e300624d8c00982f02445f94c1580e6302c19185a90b0a205a609c6850cb930160f581f9180a15c4608c5a905312f864b3881b0b3e1a3c4aa881913522f82607c9a90b1d174e2e9865c981b007c40e4c0b804e0b84008870c980b0c841a982e084fb016402d827c951b0c6c1588026830f061c591800b180a2a345d68245139a1e6a546c1871646002c0f8874d151a10fc22f81510432302c25487729817002c0f8843f03f2135c40b4c09875e0c0a603c5bf0b092a365468c0588922fd2546c073151a004c0078bad01f62fcc02c8b8b97e20b6a546c18700262a345c5843f08be2ff4602800b01ee04a41f18965067606cc16c84d70922128c2a74c05843a07d4601c1ad02a12ff6149829500152e2e546818700260a0415f827b004e06fc1ef812900160a4c5c58bd9095a2ff41fd8c0192ce206c400859f0d1e25542278bff935220625fec597048a0f925c5c49b102d2a36009800f1716115c16f827b00b22a341ef4b8b830e2e2c4b28bf5001604a45fa897700152fee2cf859d179a14645e74bf583f207c426b4b8b97ea0f7c5c584d507ca042c2cb8bf997d220625facbf517ef04a409083e297eb003c07d83e497e7042407d48f78fde204c47b87cc97e30c8c1cc47518ea2122a0c3c18717df01dc03a829697db036406d810d016d2fae3ec837d0fd12fa61f987d697cf0df43f34be58f520df43d34be386460c6c1da4be1889e2f7e1f987d2841f105c1f1418780ee0874107883104a22f7c21f845f094a12340c34bdf841e004c14082bf17c212b424a82db069e06fc41d83df07f62f8c0a9881b17ca259c4aa8bde97c706fc4188245043a2f8a5f2c68f0b3d2f8e114879a97c32f841b28bd897c30f7c1a0881697bf114c4004bdd87e61f6a5edca9f104d2f565ea881097b306fc40b4bd7841616f42b84bd587e61f525e9c82708061fb25e8c4030fc52f3e20187e4979b208420187e89797203417587c692cf259c4004187830e05425e4c43f0e39083e1078bb8978f100c3f34bc388061faa5dcc07700ea0a7a19ac5c10b25083e10e885d082e2f0c5dc821d001e20c4128824501e20f7c2be833506ce051457f85ad0966083a5e2c3f30fb12f0e5e0833516b92f061f18bbf848a165a5dec4b5177711142be4bb98b86105c1ef83670b592ede10b8a809427284c3394bb580ba0cec4fa4bb3842e135c27989bb163b2bbc58e4bb183ea0a7a5d7c11f012a033215cc43907720edc1b482b8971b002c5c646b5842e1ad25d6c83112ca0f925d5c83107ca25941ce4ba98ae215ac0f381c7094a082a588c15b16212e9e07b83e0974b15f410c821b00712e8e2bd822c974310e42498b9f82ba21c2356c163046104c609886ac973b0f0c46f40e58872124c24140e181c2039232dc41d0cb52d7e2db8b689637030404d465b88361c82276c43916bd0136026865b09d9182e305823c877f0efc58d4b9b868613525ccc2ff00712e5e006869a971f2e2c5c74b95946e121a5c9c2ff09152e460f58570971f04a41b681f9171b0024006869c97170db409481f900152e2629e853b1575) (ReplayFast.packedGroup 6 0x251c10889f908f530ee26a81f309b52d3e41c87ac8cdf205c0f28b4f024619bc6024c39986e14644f187b2986f278c3d74a1380122b344a4800b14262e325bfc2df04f6016402d83e515062c244f2800f0772277c2138b5189b201dc0da466f83ca205c5a78123096a0c8c5bf831b064219bc0148b51083225ac2a08b8b07321af4053879e96a3106416f827b00b20f944f28aa30a8213642e18b5096ff079440b8b4f02462dfc25a8afd05a20c8c619415982b20542619c3df06820e645838c3700e6153a617c541034a135a5ebc0f500d92dfe0f2802916fd048e24f89c508822a9416d8b8f09aa0f9402c853d02462a8a5e0cbc113392d3e40b81e5097e12dc191831b138622040148b4f17821dcc4e2842708820b625e0c441138a1ae420c85a71596135c0f78926969f205c1f081e5097e12dc19189c307322c1c048806d13b61dca440c441138a0ed4440841515762e2426b848b034a29224e1c441138a0b7c13d805b09b62a0c0d78b368d2b15140bf848a8abf08645dd423f9816270a103c36712c9072e0e5822e83cb205c0f2860f040e21ec2588059069e2e3c1f28a830b2e0fec06f89e504be2d3c26c819f104a1ed414689e30d2a08fa103c81718720c6c19181e50c1e1cc42cb855f040e0b440018772840f0b7c13d805900b60f7c1f28a83040d2e5e1dc808f13dd2e2e22481af09ad081e26a84d913ca025422481b5077201dc2134205889206a426d41e583ca205c102887b0962016402d834f004e2e3c1f286f9150627940078b4f09b206d41cc8077040e2e2a5a4ca83067601cc24b83e1024e026c5e08bd6892f03ac07a8bc100b9081640b8205092e2a0c26682d90ee5125e102881718720c8419181e5092e0b4461d8398892f01cc16f805b17ad081640b82050a5a2d3c5a44205902e30e424b81e506360c8c0148b9705a20e6437c8341187a11242698c2f14de061402e820503f52e5e41182df04f601641ef83e509aa0fec06f8947161210bc22483b91866209458588e70d1e1a342f68b9717c930ee61d8772987b135c0d78c3d034a29ba61ec05d036a02940374c3b815e029c02e8a4f0ce11be61ef86f907c930e655284bb0a4e2422537c00914dd30de1f08b070a9202445e0ca4f00d907960f28323096200a440b85290b5e2f042bd89d709ae09ec0a68399012619c25e0c029102e008c20c85290b5e07942588323104615f42248c2f186e2f74168839900ba305c5e084d307c930de6198c358732237c053867698670b7c13d805b04fa0f940b68c31982e08ba617c05905be0e64055875683cb205c2948aa505b613541f281e50af6305c13e822b0f3d30363f6881111d61f2a597c7e7165e22da605cbad07321be60918c168233037437c811901b12fc61ef89c304f52f860c281b903f52e5e302826313112e4614287ac971f2a941ef4b35850a1eda597c2850f612a8e00480fa93870f7c583807512c9052e225814f0016052c29b85af0ad207ea080c3e500b2040223dc1b903f611ec2be416f842e05ba4a8c4a1095a0b6a489c1ab09b521ee25284b105b505be10e816e8cdf105c29f89c28c87104c1da4213842e084a31fc1a70d3518365fa81ab09ae136c1a0854e8bcb049455d45a591fa1ea2273c29705b315f44ed821b00d90b2609484110e9a00340fc848a85431f741be87ec853b086410d89ee849b01bc5cb424183f216b2107c15100dd07864ed806c837b07e45c84187801a002c6054101923603ea014c187041e00a4080845717ea06f41678b2304820784615807102261284247854f054109060f085ab09ae09342be41e187c2093c46c41bd841e040422b8bf50052061c1208129185606f425382c90d7906f612081290052083c080845717ea0a740c38c11037a0db400681e102250906107810108ae2fd422f8029030e171c42883df12ee090214ec10108ae00a4107829d0b560a8626b824d11b10a760148295041e040422b8bf508be061c2e3885107be0906038833b118a29b2109caef045d040601481010b2e09bc138824512a20172080c24104262c8c014829d020230ac107818705420b1c33980710d3a1b1416c84ad0936005400f894885b301c453642a1964630ac1fd8281154a06f41f2851706da2e3c128800d09b61a5c089842f088225242d2868f1216236c3358b8284832c8c014829d020230ac10781870b5620b40de82411549040614e8213164600a4107818700ee07e41498101037a2a94191831b15e20e6459e887b084d0a761ef8aa5030e083c01488510b8e090635e84b30ce1084e014820f030e09ec5fb8b0307be04040de85ab06da003401380710d7a071e256849b0a9d06f626c825107c904060fc882d00dd00a61078187057e2a8c22b8bf505b20b3c59182d502020a7455182d9059e061c16a8b23041e115c5fa82bf020227cc00486c500520a82089c0090d7900a616c8b23041e2a8c22b8bf5030e0afc16782d5020227cc59a80090d2e00e401486430c1a1d341fd82810b5216ac2098acb09ae1b442be8be11292067c0da82eb042606ec0e38571002a0dcc18886190c2e1874302862d155618fc12083ab0a3614741fb810302261792080cbf507c22cc406f80fb0cde040402b810b165e165c26b86c5037a0a820f0c4a1122506f628b8b310d2e00d401b80390052190c30683df0682)))) (q (q (ReplayFast.packedGroup 6 0x134402e810f0d7a2d2461541b99656035c014831b03720c8e43d834f181d0c6e10e899a837327140a884bb06360c8c0b78b2b01ae00a457584bd07ba09ec12b8399043e2e5c4ec415182de2cac4e2814b01ae00a422b845f0d8206e42528151169727ec1a789fb07ba063c575856393f60f740c786c10e5209740d581b100ba043c35e856318551ca610f824700de1ca20a8c151134e2bae10786bc934f2d2c31f41b982de2cac06b814b00522bac5dd81b882a308740d989a702a12eee25e8b4b87ba2c9c12b44bd96062a0c5a541b996562bac53e84570d82117c0b789c501ae00a425e82d503712bae22b816f1656035c01489fb07ba063c5dd49fb87ca092c26d41b9837218fc1ee8bd9031f08740c74563824e026a0dcc419041e06e410e89fa841f106410f80f90d3230aa0b7cb2b138a035c0a5802907be0f845b88c1d069e0d040d58c3f02de21ec62281ab01ee214442f81d50ac6083c2248b7e8ac703dc5758a6c82df30fc59580d716e206ac1f080f707be0d044e28029096e312412a88d102de158c0ed4c4990a2217c0ea86bd089227ee2f889fb001530fe0a58b2b01ae2dc40d5802908ae30fc622cb2704a930fe42f857c9807308c2cd4b2b82961e6a4e2c0d700522cac4e28ac5180608740d9800b186703dc12e4c1d81ae2dc41378596981f2c0c35e4c039656035c2208bd980d61af25e0c9c500522f0429c831b132a0c0a5ddc8d916a3087c35e4b2b81ae2eb407c871d0d3523861b4836d09151c76222871c85bf111448d8181001508fe10e8212846f1f145958814831b06340fd421380de01c40368c1e834f30bc3ec418f836609720a5c23f01ae085c01482bf1192084c0c7814b06460e4c1e0857f154a0b6c5c7822d0afa2c0c541805b028a05b434b806f0ce61b1403886d113b2127425789490b5e0054175851709c223820a5c0d7047e085c1cc80a7029615f45dd84410d35052e11f8399014e237c06b818f0052069c5528b8f07ca052c16f823713b10b7e20882dd129a0ee211bc0d7047e063c46f80290732069c55281bf0ed1052e5418399014e237c10b84170afa19dc4648217037e053c0a5825510322ffc12f8801046e213c3428c0e834f02bc0c7821705a22bbc02e82550afa069c0d5844a8427035c11f821705be0c8c1c98213154a2c0c5ec884d16a21a6a5ecc217097608b40ad86bc8427117c16b821296a3085c5dd418f842e063a16fc23f0732029c16f86bc951b27bc4ec42df81ae08fc0148399015e029c16f834f17b10b7e10b8aef00ba0b7c12a423f81ae00a411f88c9160630740df8bf893530fcc411494797be201a48dcc03001518fe26a8c3b0a9d0b7e0d5863e847f085c1a7827b15de117c12a88a9042603e42a481ab034e26a20dac4b30ee5035e62280d705be06d424e877309362a9416d8059128e12745f3839317761bd20dac0d705be311411f8a8d095a2544552805900b62f9c1e083df07ca2a0c4f28427001e246c03b852b0369277603b89dc951b035c16f8c45047e2a3455282db00b2016c5f383c107be0f9454189df13ca109c0078b51123506d60da84d897cf1be41cc4b7f80de01c40368a12951b035c259877306460b7c1cc8aa305be0b441918399015e0174053831b188a08fc6198a8d13b62e5a546c9d913be293a16fc0d7188a009c24d84ad06460b7c02c8a8d04f608fc1ef83e516fe246c4f24aa38df22eb44b28075182d247e1e08c0691df30ec360891e918b2f9c3eb423f81ae00a4462823f091e126c55282db004e01644a386f90afa0e6423b8c3e918b23bc06b423f8052035c4628c45047e2a8a623c4cd0af92a8e55282db171e01641f28419082e1be44f28aa30732246c2a08c3f8afe16ba11fc0d7118a31142598773047e2a9461f82da847f12cc191823f0732276c0538670988b035c22b84a90afa1dcc49882190ce1231606b88c5004e12cc621c77918830fcc3c44c3f84fa01644a386f9045530f61f98818918b035c25384571822117c4628059128e15f261cc1e50fd930be1f9881e98530fcc408494787ca2a0c4a346318f9220943f58bc30c6222da60ac8110fda207c49b87ca81af035c40b4c0b96120f82334c61f0cd12fc614287ae97872f0c4124bbd823e0ef252bca570fbd2e8e61c859a8b4b2ea426b42d99072169206bc0d708ae1b0416c4b558786271e055839885b315f416c879e8d830d0436049c393b601ba440c341138d06be0d7820e8d530d0435442d98432086c16c806f14d9083e26b8a37041e153a386cbdd104519be3db83f30f4d07062ab81c10aa511ee00480ef185e0172192c7d50f9e23ac3dd424d801630a20f2c3f30f9d06e620b824d0d89063e22b857c8247249c4fc870481af19bc0f285930b8219bc06b8a8304f62a94191839900ea259419d8597000610641f08b5515010406224808e81af19bc0f28101096a0c8c19280d70b2e0b44001879e811f023c01a40d785be09ec02c83e50df22c2409980d70ed9040608081e5005227144e18123097e2c1c191831b11022f04213410197e207940c784b50646302c16f827b0201063e0c7866f03ca0cd20c7c66f17e207940148417082625941f286f908f6165c1cc859302160c8c2d3894715460b6c25f8bbd0afa05fc02d8981037207ec0c78ba288f7305416f80270e1a016402d849f0a8a) (q (ReplayFast.packedGroup 6 0x19640ed8c3f0d7a266c5cd41db83b614ac2968a6902522e9a0edc78702261c34275880f100a10c4347890b12aa244432c891b0d7a2c0c19d81db0f3d13ae38681bb0f0e12c4089859b0b3e145c1408b9b01f2087c4288c3f13ba176c2758127115e0f541ca4b9b8be22e6c35e89bb06860c3a595c575106611ca58dc9e30f19266e0c7855b01ee27d248dc449036621b410e89f709ae0d0402b84df16e221d420a81530e9a246a32cc343061e240203dc08100f61ccc175831489d700a4552830f1375076e0ed8bd9041201741288b4b165600a2203c3f109d619641fa85ea8377205c0dd879e851f028c58d41bb8e1a0fec3c384b1022606ec1ef8b8f067630720ddc78707f6266c3da88230226201440781bb07ee0fe420484070e961c3c367828f0bc61a3c032890b0a4a31160bc874493372dc40edc4f503b50a3e203840907f20a3c2f1899b0b3930ae61583e68c5309a40b18628970f01c41a349f5889227944fa800a963b004c2238b8693eb14b45c54901888e0d0c15e890113e906fe19d81be9633082419d84da949f111c1a189e5002e21ea104c217163a01720acca4f02b2145c58c41db84d208240d5816303b52e6e2f886bd088e2e6a61fc0f9043e214444d825d186310540d880088be3112410e85f0985706fc07c86bc94db111c1a18a6c983b2d2c02e4bf387c2171c5a8839d092e2fca147c3f9051d2f66577821704ae09540788bd8981f000c2cb426789d2099a370c4470dc1294e2038a5297b306ac02e4bc1806200bc2394bbb86760d62488c2bf122200a2483c1c9120d294e2048a5296a3029c1ce4335977629f2089c113102e13dc5a883349777075427b843b02c2000c19d8b36972f199440a8a310aa5044e412880f16a2207428c81130f6a208c22e88390d1a19fc3c3879f02ce205c21d846909be197208ac167087604542344b59815208c218fc3bd063e0eda53dc5e114f52d4640b84ef0876044c22e879f08d205a40b08b37068624c435e4b4b815e0e725a4c0ef07c1117622e80288227044c40b84f90aaa1e7c0788b2b842e2bbc4e0825a94cf0a1c41249a78d521f2a4bfc34716051aa61f987ba8bb730ac428456392fe20ea29ac4170a69022610f808884d72f1c2ed4113902e24e440b843b04d6299c354863f0686158c5fa81290016044a2b1c6a90c7e0d0c19d8563134d299e014826b102e299c21d88511656057c5b84b2b80522bac038806f0a9e2bd626b81ab16e12bae1a182bd09aa0dac31f4a8d83ee153a536c2f3057923461f083df01e20cdc02e4561805211a2135c8170876005c4f284a5005229b453480f70252063c2b0821711520b041354561825211a436a88d102d509ae1358aef176a0cec2b0835894db205c2528029127210ec4f2801714d211a407b86d5108a2dc40ea815f16a2096a534c00914d9005e296801694871cf41de49fb801a2aec52149e5868214ac26a49c5872a0e7405683d493371494032497f867a01c24abc33d0019254621e843f0d35253e454825b03e206da468c1d504b121ee00680f707cd1ca61b987ba8d83308c40d4629842e08a20bdc17b02b10eee01c803507751346247849b05c10b7e0f981ef09150ad620b841916ca0032014c02900220acc15a824905be0f7a25dc3cf11bd09262cb83e5150615f41248ace85bf12ec268802905660ad40a882df17f20acc00882cf0c5119d64b3814a8ccf0db42a64629857e0f9454186f913ca2b3c02b8629093a25fa314c9bf0f35134601482b305be0ad40a884bf895e1e0a25dc02905660ad40a8845792661e6a191cacf18610c862cb82cb16b10c6e34a84be85bf00a415982b502a2205a0dcc58f0c52206a0d7c37d11d505be0c188e082a32a0c3608c3b0019053e40d8a31102a308c333859a8297202c40d87c50fce2054611867b11b500a60148b2a81af16e44b940b1829e15f2014c15101ae00a4058814b10a20f7c1f08b71183a217c07b824b03aa05bc62385b282df0d3c4a8834101ae05bc22482df035d05be1a78951068201bc0e384d708ae0c6a0a5c0b102a2035c014887b029609c4137859300ba16d42bf834f16062a320a5c02901ae21ec0b780b104be054415f814b1782083c33a80150d8a0c8c339843109c229a4227414b8052035c43d814b03722c0c4fd831b88822dfa0dcc14b0052035c43d815106ca12f4552849b0e5215f20a5c02901ae21ec0a88457091e1b0439488d88163054406b814b00520c6c0dc8597064221441ef83e116e200d4037806d006601c401c86c501e206ac46883bd038e16c408b857f15ea02c41cc8c1a838f153c0e3848f15490c8601480d70636052c190820f0d01117e12984da864712a43384321837200a406b831b02a20c841918b0307ca2dfc220895709b50c8e1ee8aa504ae126c10f8b7e864306e401480d70636054422b848f094e1b044778c1107ba095c10f866b00da109a0dcc02901ae0c6c0b7c1510942035c2568aa51606052c038806f150629ca0a8cb2b138a035c014816f10f605440dc84d1169506e601480d7165605bc43d8c0f165600a406b816f10f60f745a8825682a300a406b8b2b02de21ec19181b90052035c595816f10f605444e284bb0642117a43dc1bf07ba063a22fc45f09a3303c25ec57b07ba253a22fc9fb069e2d6c57589fb07ba2d4412e81ab0362) (ReplayFast.packedGroup 6 0x12fc0e784b3012b19442bf85b1012a16b40928af903f227ea0e7c023097e12e41e2831f076a25841ef82f705e615f40e7844912e627320e7c08f0de9061625f81a7003e2f6a062c4b900460f141da82f305ee258418f8be313b615f41ef80c5030a023c26684d3053207ec10881cf03a208ba1d4c8cb12160ea411a84748ba7138400f87df0ba61f32421c4bf0046210c40387dd010e12cc47640878fda10c440f874f0e261b4c3e582c315e6305420084050c32185c323887910ee113c45e81c5010d23b63c48843897e008c42184b30cde23b45ef49938012290a476c43103ca22ec1be81a709c22e6a2e9c5d311d922ee3ec87bb06e61384175865d0d061a144aa861b121619944538315117623e40a9803b1325210e337877f097e1de43c284e10cba1a0c3bd843106fa210a354cbdf07e6241225fc023095e1e0425f802311d212bc3c58023095e1e2401184ad0d522adc25784a1095a01143b98757023302b41e78118956f0f0432846a9804612b4599866f095e1aa45f98ab703c92fce14281e511cb0bac4724be1956e1dea599c023095a181e3038c2107c112fe25f80228ca7194c46d4a4b8022031a4cbc28d0f4d19461da86078e7a0f7a04ac5ad012a16c2263c50b0b25008e0118816812b2cfc56e4023812a117421d802309ee11a419a879e8047025422e8113004614fc2a08a690b8e0f841ef80f501d60cec35e805d02be261204ac817012a044c2a0853f14d21e7c4ed84b58b8e194204ac81702260f7c19d8b3307c220f42e38017096e260c04a84b5107e164407786bd0f3e042410c815b045d12d624b847b14d102563da8113002e2ccc141821501be265c3ed880f100a10c425a84c70b6625dc2cb825f012a292c303823c9737197442186829667201400b881d104613843da83e101be182e10a82630cba0a0c3054a4b94961faa57ac367068d227e44f859694f3004c5f08956867b01d4008833d01f60f9a536ca7d07c20754085805c949f0cec1ef40c5863e293c0628aba949f29b401a831e942f303c19d84d493cb1e5c2188798932f0f8458385c707be03ac19d883f092d25ce13e83468a9701d4039854a8ce70724422465195ca01b2258c43b096111ee5c5847b00dd193e0048c1a894b12942d84023804616b408945a992ee2c1a280c2ef17b112960fc8125063e2cfc55d44a38012002c3278672831b2fac50b40238b86005e0898023002e06343288023831a044c280818d0226008c22e882317ba128c25285a9102d1cc6428806c8ca3044c32888168dfb21440384651887614a42778af48b4b10ec4f24375887614a42778b3306ea16922d4c413087614a427784d7138a1bf2011c18d0226008c280c5010c1d008e08980230ca2044c0c6845d17f214a427785a88ca3063422e85e587c20e740908c168b5310ec5fa84b189ae28fc234418d831a044c258801792d6205c00b856512e5005e0d885370526005c62a84d8841f25ac29b8293041e2e6a258c1130046044c0c68293052a29a425885348acf0d044cb44b182260634149829514d2159440b8341149e30aa0c6c113031a16dc3988816837b16dc62b418d90462f743da8113102e14a40c68c57037a16ba193c2630cfe181432e823b09be29e20dec11307f617943f58805101e06f431786510f0e12c43e482eb117608d41d541bd822625ac0f881eb082e14a4411880f100a10c4323867f1222197426f81bd064e24020c6c113031a205a13ccb5100dd06362b280290ace14a40a88bbb17e6316c20c85a912d627d43c385670aca00a45dd84b1138a09e40c64c5b82a200a42948c5a97e7104c5f9879e80f71cfc03d872a9487002c00686728bcb104c2f28a4298bb31743e045e598a60c7c29a80230a6e179262ec7ff0fa606bc3f14c598faa1f3c45e87ba8ab716b42ad860e9487104c6298535004614dc4fd81258826049409083e7063e290a5bac2930be201ba583cb070ad10c9e19383948ad331641f0418d80de063402e80a5073906362b48b75034a06325bac1a516e9316e1f0849718b3305c1ce437598ae105c1ba4b3380b2016c5994c578a5216b20a8c447068605424a9c0f912a6022262ac4bd0045064606e81910461314e20985ac96672ccc02e4c5188320f82599c33b1665313e0558754989b1be41ce411382261e7a567c8470b2902561f0831f012a2b3a625c1ab011131260f781470311311e41988b897b30bb44194bab81f201c258cc3cd072929d61a1806e947b07540e8819293830cec5ad4203907e165a0acc4ff00f2080c5a184db06ce153a089c1590226205c2e0897a933703c44e08208932f07345b8428f81f2087c147411382b2044c6024961932e0a7248dc75b147a1daa482c7d9003e1f72480c57114ea136246fc3cd11bd13ce27981be828b05b40a28141163105660ac8824915f26ec4fa44eb83e2095a203c5950e62164c284896102162eaa0acc159102d09be482806a83b70714203415982b21e7c2788029181e25ec2b38bba837709bc0d589130af6096a0d4c4030f79056640b81db0f6a1e1c0dd880f02262014218870d13c61a3c4aa890b12221e7c1ce8b51015e1be4480833b00ba26ec35e81a9089208640ac41db8f0e12c44078113100a10c438684eb0d1e255448881db0cb327143cf41db901e044c402843109d61a3c48589551222))) (q (ReplayFast.packedGroup 6 0x1f023dec43b09ee118c3de846480f7008c4cf8023012a052c03d8a45004226d43b5875b0daf1d9c200c75f0ec2146441c86930c821a3c465837d121614642018a5d14320e8c2e882ef143d01ee011899f0eb100864c8814b136a025401187ef0fbe204c36b87170ea6208403d8a45101210c446d87cd07ea0fc41758af3058624d420084050c32185c323887910ee113c47b80211179236e011899f11b5291621d84f7066a119246dc9910ee101ee4c880950296008c3b98771133e01ec21d84f711b501ee4c889b500461dc44cf807b1025052e01187690c4a202c01189b51322052c3b4446b8b2211ac001414b9036267c0a54a1f8ece1d945ec874493f71f9418f87e292eb16ec4ba49b5812a16ec4c14991812a008c47ac5b50b050aae4da82aa87130e2447a48ed82c22bb2441c1fb0db61eea0fdc51903f51a1626f8552812b008c04a868511da241440c87890876220a482c6db0edd23b634287a091b7118c2328c1102ca057459b48a7840204c2342c3f30d0a02543c880230fae10ec3bc888382ce171c43847bd98221a2e61d8a3f09b51a1601183f3133e1d7a341c32f06620c241b5867b97de16ca33ac9770b65068e1318a5482f3180c10a89890bda08ec04681a302f208e204ac675100e1f7404a80230b0e1dbc043c81107920f44043467597be141c1f980230b0e0f441e480950faa1f3c45d87788a0f0fcc3af40958a0e16e404a4669920a1f4a283cbd50a0e008c2d4c587078a181a283c5070f6e1f7440388270fda2f4c218837d0ab7287c4f1450780460f643378c3917be0fcc1fc83f70fbe100c1318b0f09d2161c359872f0bc617dc3ef8c390806278c34686050d1e232c142850707a21d7a283cc39134e0c941758577150e0eaa280c3f30fbe0a0c10a88cf04c62912263c091021202ca04ac5830047008c04a80c50cf215fc1cc83e1072a0424014883f1545031604a8023018a256c2da85b103f2131c4768297024216d44ad859309860f8a263c095004603142da855a897f161406a83d2818b025401180c5094e11cc328857f130511ce2548773094e1284254845d038a206c0a58780838b13dc10841a98b2a131c00140c58046031428381a8818b031401181a9096612bc3cc807b961601ec40687d9100610c40e240058c4e186c46586410722001418b431f8a320c7c3c984730f1d0c7e3e7867b18b107163f48bcd17962dda0d4c773018b025401181a9018a12cc2d481390f5e1f5440987ff0f861f945e7828d05860dcc1be88b70d1e1a4c313861b119619041c883170ece001652e842d013a00ec00240c5818a1e020d4c023012a06d43d9880d1006031421884b30b5212fc3e341398cd201ee03d87c110122f443e98a2d0fc501ee218807b0fde1f3452b87df05860bac1b98935152e185c43c823511ed01ee28c807b0f520c7c3d2407b8a3210c441c868f12aa186c465890b00f62f0462c846f08e2220c09c81a90f7a1404526413992aa0b0c43b844f038a04e410a81570bd919a60da87b310061f1c21884be8b53008c283c4b30c0d12fe0da87d9031a1fa43178bcd035d12c61be88e488e7100c57943819776303a18fc67b117903160118095036a12e4062881507020c7c1e283df076a0adc1b183a9868e016460540c5804602540da80c50f0a0e063ba833d8f161dfc5f08519107210c450f41b58b762da2092c5070b2902560118095024a12a43c04125812a1e6404a880b036a0cf401180950f0212cc5c78124867b02543cc809510160cf422e81b5169612fc33a433d812a1e6404a81b5067a12c4405433d870206d65ea809580460254254833c830b19a418a4095804606140da8023012a2adc0c28023036a06143d081850f2e236c04a83a9097e12e40c2879309c211cc3d283730b52145c34145a98b5216ca239c4e108e61972341c68b117911ce3418955114e054c34286651216186c27084310f1e0dcc47c82eb062a07f4239803b1321236e0c284bf0f390ea625f83a9103e201c3e588270fda210e175867b117d0ea60c284bf1086200c3e088090fc627ec33d83a90aea236a421c79d003e1e8a273c0df16a502560c284bf0046139c42181b5012a008a45dc8bb0f4d139e011833d096612fc011860709cd0ea61758b4f07521a3a273c4e70d522a7a521c81f0a32209a4fdc8030a322022273c807010e1f7219ec773030b008c0c284e708ba0cf425f84e7030a11745a580230cea12a43c14973887e108a33ac45d0aaa0842273c1850046139c2598675171e0cf61ca85e50afe16c2092c02313b604942598b4b16a20cf403685688ceb008c27384b3030a12fc2588ab70ce912c601184b3171e008c2598ab7097e2d2c19e8b5109610cf6370833d0609139e0c28023097e12e41e584e70a1e2586014839491db16c42d68bef15b9139e4ed84cd00520b44163851503b2075c48e8670899b0f2c1ca44b193b62dfa1c0c4bf004612e41e58c06830b008c0c2838108eb12a43c44381830a008c25483f30ef108de03784e68297052c3f38575046d084621d846915d605a40b08b3706820844498806e8423153c25841fb9216232c3e784031559073e3d987e917d61f1c14688e4830b210c0c287dd039e008c25987cb100e10c425f881f024a209c28c87130da61edc10a8380839f1e240c2c843024a06145ef41258046) (q (ReplayFast.packedGroup 6 0x643cf808d104604e40d480c50b4e205c21d84f7142d031600c879f011a208c09c80c5148a205a09dc19d033207a40c4413980321e7c3ed808d104620143f5813907f603141fd837d0f6a0854141866d0af2175c2ec87870eda205c09d809d01520e4441f842b0586165c3e4825f044e00fc155413b8276086c10c85c70d7904e600c879f0fb61ed4046882316be201440e880f0e1e1d2c36781390fd504ee1158a4f000504e61be82150cda17a41c389030c6a213c32a82ef07e229341fa80bf017a20cc0ba874509ca147443a815506b90496092860e811b2f7400cc00507f60f6400c8575011a1c0c3ea86c30e7e1f943d78799027204ec4098bd513c61a3c34688cb0c0a29741d183f107ea0abc05e81790ffe06543c04179886a274c2e685e30bf2098453b413b8f32063461441398faa06d4614408d803215d400283fb086202343d4878d0f5a1ec409c87b302761ee449687a5094e2914337413b8cde04562da897a811b00642188575000a04ec08a8179011a06bc2398a45032a1e0a0d7c7e3100620245c888e50f8207943bf408d800a0fec0468c390862257c2df83f31456129c2c4876e82f300143c880950ee627943cd84730f7a04743ac41158276001420b841902f204540c6c5b512f606a44b34115800a106420b83fb187206340d7857507e62b3440f88190ede1b6c60687cb060a18cc17583730c3a0c4415f8789022a1b8410d81dd843201ba0d7c73b064e1f720c6c431128d05e6217879113ca1e6c53983f30f4216d452a413b800a0fec09d8179036a0234218895f094210bc0c682a31881063626f84ef10322c3c40d41798f2202544ba89e4827716e44be813b0b7212842c1413b88621dfa00cc00507f600643ea87e50f5e0df409d855b102504ee3ea879907e620442da897b1015006600c878d0f521e9c39386ab17ca00141fd81390f6604ec3dc8519050e168c34788cb121629741d182ef05da20cc238413b8cde16d44bd87b0827306d43374019827605e400c8005035e06343c987ef0fd21dec0ca86d7023a04e20c6c1fb000a04ec00c81dd035e06342398267948a1e0a0c6c1fb000a04ec0bc801907f60cf40c641fb800a04ec0bc801903ba06bc0fd8195800a2774239816711da06240ca8ad9041a08a40e9857b054507ee002813b02f200640ee81af07f6063409c81e5823a10043b8418d9042239c0c6868c83bb0df41fd87a31616285458d41af82f2006400283fb0b7e01ec0d7811d07a21e2c2c584a70d521e2200cc179000a0fec0ee85b500321e4c4bd87e6803307944bd81a900322dbc3ab40198b0612cc31780190f8907963ce87730eb226b44c7878f15e61e5a0eec0050832105c0bc83fb07e61fb43a78713159a207c1be81dd0f12079460687cb0c66232c17583730c3a18f44a08315085a146c01e812f0a21079645583d10edd05e600283fb02f207940da87a30f262c6c1be863683cb0fec03d81af095a267a0d7c283035e1fb441384b10f9506be0f28215035d05e62dc8179036a298a0bcc5b912fa310209dc00507f61e4430c87df13c61a3c04681b50fb205e409d87d282f31f7c3ec83fb089a278c34781fb0f761b5c08e8778811b1f7c00283fb13c61a3c04687d90cd204ee441875e811b02343e984a10fae10ec27782a30ef102363ee82630fbe00141fd87cf13c61a34302867f0d1e1acc39783d904ce163c1fc834b0bd6178c30085f704c6180c3ef82850de61acc280821502f2023411d8389027608e230cc6190fba16d44bd87d68c33001420c84170e76296c45d87d3064f1f5c2a0843b0fb21f3c1418779152e085425481670f761ca4193846705d618644db48bb8f9e1de445d8a978ebe1de4543c3d11155296e2dc897d0ef12906520880894af03bc08846378d1e2c2c2f641af86fa19b431b86350d1a06bc4f187cc945715d44138a2b103d295627b854117ea16ba4afc3f3100d1cee004800d14a904761e8803f09660d842138127023a268a00cc1af119618f4319861d0cca0bac57983730e760fc42c98315085a137c00c88f88d2f0024006800b0d2d18be40187c7058606bc4af862e94ab002c364495f8c8e257a516c011002608821c3c38705da240a2fdc5fb011905e61468178943f16645fd423f843e08fa098c07d026106ee27f81ba85930bfc164499b89e2183a360c5510d81229e29c8c5308821ae445a85ad083a249c0f884dd17ea0d443a683450915006600c88a69147305c5bc440d933601720abc40d1145007600e8156847f15ec11f41c786ce071a4a7c217129d284e0068a12826300640984751888a1d424fdcabb17010ab610b82ac8947003425142c988860b224fbc013174126d60098b3a932315045ba46c188da1b024a6c21916d523de0ec8b7291b710e458f45c5889227da2d4c3691811140e21c85028b4b085c593431f85662b6a0bac5cb0bc620bc0ba85c4851313dc52d41758a3a05d423841cf851214942d1414b89de169204ac3f30f4101ee1f9876e800b008c2d48004804325341f04005932202540a589b50046008403d87bd039e0c7c3d787d50fca2fc45e787c30ffe236c1b9837d17f60b0c34780050d250c7e4da809502962644010807b00461ef409c831e91b726d404a814b004201ec0e780230f7a1b5a0e7c1cf10190c7e3ce879913f60c7c3e98bd1145a) (ReplayFast.packedGroup 6 0xfc418b81c1035304c421640b98a321aac37587270f4a1eb42188280816b1c845be4095812a2fe404a80b504de02e404383c90ed102e604a80b5010e02e40b183fb082a031c1dc82e31036300c347890b1846259c237880a82c700841db40b9812a1e0c04a80870c4a12cc40d81a9042e09b44e6822b045227bc0548163168223241fd80b8835302543cd40b989be308c6018b970d2102d612480b5087e10f42bd81a9012a021c1e4869b01f22144581841107620d1c04d80590171092605a808713661d5c21e843f13de030448782b8816b02d40d4877282b309242cb833716b5051615b83de816b021c2be821f035212a44d983c9078a02d42d28607082a04d40a2889504e22ba20a2c4630b2e0b345ad4095810e025410b89db11b215f44ea838916fe30fc07c842b1136105400486a50362022457782690676103426c4095810e02540a28139069605643bc414587e60512170c1ed03350ab60ec840c84d70d5c1704145810e09ac3c481450af62d3407c82ad1136096c6188952828b15f40a2821f043a19c21a5c3c9041215f44ea844913de030407c82ad076e226c618808884d70254043826b02b21e82185c4b30b0105660ac828b959e164a0acc087012a05642bd844708920a2c1e289ef01f20ab4044895304ae06c420a829e855b2d6c19d8b028517021c04a8159088e010c0138449088e15ec14580f911360c2c156808912a6095c3788079082a2ec40c942ad96b616445dd428b93de00dc037857f16f905662be821d041215fc1e2804302761bc40b8805709fe244c0ac8b4306822a340cd426b84d616fc40388110da6209c3a78713103e222c2188a430f960a061618373038613940ff861b062e177c01e426b8792161c25982090afa275422489ef018203e41dc889b05b9082610e821f13de05161a18151061e20fa04ac79107e6051446c821f043a1b141a1843b11de02541f241458412047627b8b5c812b03c42aa40878032021c04a87e7035e20f423881e51705025604387e7010e025400c8c39023a24cc2238388823b0d2c0da84490289021e04387d7012a04740da8087187906ce2dc897c823b006404a8087023a2fe40c6c26d0bf9047604382ad02da047400c809504da25343c582ad023a025400c826d010e20044b382171192137c11481530282266414088c30319047604382ad023a05b661e8138823b0ab400c8095042e09b408e816c831b100c0c6411d810e0ab421a844b003202541368967042e08a4115815302c6253c46488d1098e137c1fd89dd023a273c40d899918460a042d1826b0d1e1914465845118b905b6114816d03ae23220c6cc230b45021e00c8095042e021c0da81b3031a06bc2dc88e913aa14d420c8c268367085c22481b305162ecc295800b01ee096c2798aee831b025404381b50032085c21a818d085627740438019012a085c0da8435031a176c2158129097a2c0a215c0f912a610ac1f3428b8a5a06c45d9418d93aa0634037806d0499021e00c8095042e021c0d789d5022a0a2c41e847103ca193a238c1af00162ff40fd4087855a006404a8435088e11241c485bf0272021c6204401920e05b40ea8088810f04e44d78585010e0f4a1c4c21704da0e2462585ef00de100209cc1390fa9021e1f98087100d05160d9821704da26644a6825b01e220fc114860d028910d600c8933012910ae19d8aee881b218c28a440180da0a7a1c4c8c909fa10321c3c4190e610d7602b81690a090ab61568019012a06a45fc42ad812a24e400c4209887613e419d88ee835306a41a5826d11922254285850d01e2082443782ad035a214c14f434b89ee23220ccc4690052119204ac095187202540cc80190fce13dc53e815106962d6a04ac0950f310b4e30e8a7b0be502563c883f30032066404a87a10a2e25d40d4835d1042308c21d84f705a50d760d48517089a14643608a4108760b4e16984d509ae30440d581b310910b4e27b843b094e0b4c23142ef858206da169c2d316b902563c8819900320254177868f11fa1e8a193c3730692155a177c79103320bbc19387a30aa21dcc1be88cb080623ac3c784a707460b8c52e80bb0eb200fc1e889a3157a0cbc57d82d300ea0dda193c7910332006404ac1a901290bbe3c881990f3a25d404a42ed88320a542d841a98b6a2d5a0ccc199064e1c8c37386a70f321e4c3c8879713ca1e743d1837d14c2100c4a082ed07ea06a2176c2ed05de1a9c39188cb1216311c52e41ff8cc6155c0ff8a53054b1a3c331863d054a10b21a5c33b037e2c0c368433d825e10b2100c20109ca23e2152c5a3054a155a193c327003216d42c98acf0f350c9e0cc80190f321e5c3d0879d003e1e8c3cd82ab835e20f41308a72851720f40d78acd04c30a540fd41af835e087c07c869883f703dc0c781e580e6106439881cf868621ea0d7c54103622644223834309b906a6218837d12820bbc331868f07e2073c1458065154e178a0ccc01902aa06562dd8ade831b0d0429589d510da01c20bac21f137a0b0413f809a82ab02543c841398cd21f7a089cc110c7d023625482a2803300643da808d0f3e1fac41281131786203c3ed837d050a18c44f1868d0fb60df440782150f0e1db401f80c514222012062c16711da04ea046c0190f3e203c046842f0862201440b870d09ee0cd42b08a44811b))))) (q (q (q (ReplayFast.packedGroup 6 0x6e440c444b884e2e6413e443580ce021c002823f086a109c13e8281187e2e6221ac23f000a24cc04380f7085705d41bb840d86862a0a0bac127025205d211fc067010e001417b823f00e62774206828103fa2e6211fc00500ce021c60f80f7025210ac11f82ef85de0972215c2b7150507b629e81b109ba07f41a1803883d307b40f48482881b07bc0f9848280cf021c002807711c20da41b68481093a019a1d8c1ab09ea135a1bcc05913950a0613e874d10ce120a043c281010d07e60fc854c810f021c2be824f07c1021e043819510a2001424a894b06f214c424082fd00e217c45fc411797a6045c3f64379800a12541bc886b174e002a1bcc851000a12541a54377806e00e4243434b87be0f8407b827d056e00e215cc8150572200205bc2fd1069021e002808710a20f8405b82a98886111403d40b78afa08745cc8c20810f001404380b70886111437e40b7810e02dc03b807512ae0f7a05bc005010e02dc1544117874621fc47340b790a214ec2e385f100e1021e0028851129602dc0028087022e126c17b82f505510bde243848103ee153208bc117028a0c0a08bc0b7010e16fc00282f711a215f41f08057042e045c07b8baf135600341978045097d0cbe24e817f090d0bde00282a9847e15f2043c851000a021c2e382a909360bdc01c85f10a7a002a17bcb9502450aa618181230a7a093205bc0b705030bdc00240b7800a0cbc05b849b050106062418181028e30cc5a340b7865e0aa40228851000a15f44c183e10502085c2bf80f1175e02dc06c87568553001424e82a90696110c222844106c721441ef8c2d007200cc1a6832a8697001424e832f050315f41ef83e1050208fa197c57d16e2217c27f85968553001415482f790a2252a154c2a900090ae649a87c485531274428826707be0f84140c2b701ee09f62438a370901099e24e8303013e099a138c5bf0b0509be1b38363090109a6241836b090d099e1818037090d092614a829314dd084614a829314e506a60d4876e811304e4044821d00dd080603781fd843e231a0fdc9a10b3d05c60eb817083b7004c51a41c580b60d4442441a98ece1dac00f87648217119c0eb8462810f021c07b8851031e01b2043c07300ea073a002c087003a104c002810b078a190c1db82f7157e16d42dc8177157606bc5fc417780ea215c14a81fb0a95042e043801d0826181a062c7990f461e8458b879680f700e401a83bc803b007408581b51886007408581b5010e01ec00283fb095e161c0c883c517b62fe43af8043018a239c4d3868f12aa276c09d815307e6204452f88068217021c03d8005082200740d485bb02ee16542c989810a12042c1f283470022004c15d893c835303743b98191895e18920bbc735003904e6275825a80f701ec3eb801d032a30f403dc01d027201ec621416d81820ee209cc5bb05150376283876e81b721441dd407b803a12bc04386250ebe021c2578625032a01ea04ac21d1509007600e878b003a037406d8087012a001420a83fb17461dcc34786910d26186c33286410f0a1e0428c87790eea0a343bf893b05c609243bb83c50772031c59e8379001e1bd206ec01d0f1600740438785121e0372089c32f065a0d4c1bb40dd812a00141fd8ba3003a1ddc34886650ee61e0428c80dd0272117447d84df04221e0a06ec095003a00141fd8ba30f0214643bb80870d2219943b98411075e23ec26f878313b610ec08980dc8273160413385be81bb10ec370857d043619c206dc01d0f16021c1e4801d012a00141fd80db0ee6161c3c28ba30d1e242c4aa87810f06276c3bf88bf086209a206dc6db003a1e2c00e808701b612e431240db812a007400283fb17461ddc3488665008a27ac04383c90532105409c85850b7e161c22e8973038a20542a38c2306e6154c2ab84df03fa165c607827504e60d640998a7901ba023c06d41398ee60076043898d003901362598624803b025400e8177009a00740438095000a0fec0a7804302ee05b42088415142604e42df88e70d1e255448589a70eca1d644ed85850b060ebc5ea843110ee24440a986e100de086c114822d04fa043c02e8a3d152a30ba0bbc5bf131d053e2df8916809b1ee44098821104e174c404401d809a00743b440b98952031200ec0950172013400283fb0ee21d7c3b3876b0a321d6c48d86df0eca1d74141801c817312a43de404d812a00144f583fb010e0f2431285851366013440d8c030d26190451882a9029d01362c680b913b6013440987df10421f34404843102ee18f44aa861b122224d417183b90dc2030434e417786e610b40968177107e1644054819082ef00a41c0401d85860dcc486892108621a3c0bb84e50ab6255400e8452809b01343ea87ff186e20343e1868f0d221a4c16183730c361994320842d062e0fc41008130809b01344cb87d30fb21ca43d385191242137c49d802905c60ee437080c10d91013602687b310061d1c36587c713c610c4161868f12aa21dc0ed844e809b14640d489e3050a1a3c34889550cca0134218893b04d30b8c1dc80c1006a2444370404d95621afc3e0837307e20fd449081c1009906a628c87a50f5a0b0c1b98431122a0a940e186930c36138c272864103520c5a05cc7a30f221e643ce85190172278c34786910d26186c33286410f1e1e5c124c2c306e6) (q (ReplayFast.packedGroup 6 0x2d42da8bff0f12182c3ba418982ee2a9401281ad049a0f3c38e8c2d107630040c4424d8b0a161c2da82128313009438e8aa5160606242a2829300de0ad42bf89d082ef05dc3b441eb8a8619ea0f2c443060506b62dc8a208313106418540b5893a17fc2c185b90b4e02d40bf8b290912110c2d44177879e0e520b1c3090225035e20b84190019009606b80250b7216d40f28413078221cc0ef817703d606240b183bf05e612ec1478abb07760a4c0d6821d04aa0de447f41eb835e02541048aba83cb035c0f58bc9049a236410b81e4849b07ac3cd80d71792085c25d857d087a0e1c4a880cb11ad07ae0c480d7004a16e42da81eb012a07940c48211897608420f5c50f079607ac1ca4209882e14fc1a0856707ce111c5d5418981ae062425d82ab049907960f281af041229cc22384170a7e159a099c133021a0e620f2c07503c9093625d879a8313035c01285b900861d5c3b481af012a06241268758841306bc1c3868114e603e4104424d842e15f45be857f055a0e5206bc0d70046020c06b824d0782058a126c24d0e5a0f2c06b8023004a16e40208b010d05093601285b90086035c3ab824d052e1d6215cc011002608844ea42978b66008c14b80730a962df44ed8188852f16cc0118b3f016a28dc170424d804625dc11bcbef052e1d3456040d7804a16e42da84170832169c11b80d6849312ec3d0423789760f3c11b88ab0ee508de25d83cf046e092421d857d0732028c05582210aaa2e2a124c3cf0dda2f9a11bc3cf046e26cc3c142378a1e1e6c1e7882b03d700a42c340d7804a16e420985b5082e10643b480d70dba010c3ab80b90eb1035e3b780d703d60846396875683d71d644ed83050eb62b4430580df03d62a941f24025804a09340d782ed14e20c2c2d6853f15a10096538802481af1d94270876a804b1d641ba8679004a035c12689db135e160c4c78023082e106418282b90b5e145c2a08acd129200240068b830d2e264c251801508622102012c24d046e0bb40d780250492093411b83af0b5a14fc10843af882e0842124c24d046e06bc17680d7042e23645b78249004b00945374249835e0bb4124830b0b59092629f82488617105c56842378ee60dd4126823706150dd651c84130b5a0f042528650861716c42d78025083215045374237849a276c33c80d7046e0f2c2c08023083216ac14b839507321c0460c423797de09344ed8305061610ec3728931046d0c2e12682b9171e179215cc9db083216ac14b81f103d609e655282c909b107ae370827881af25f412688e9083214d40f580d714dd07ae126895906ea14a42d78535057207c40f5890105920e5417ec3cf0ead0b26552845909b90ae643285af08320a5a156c459005109365388768848b0f2c185423f8c8e0dcc55742138a1e00a2104c4171131080629e8ad683fb0c0c13e418d84de0adc13e4175800a0ab401440cd8a7a1372043c067010e03dc628408780ce00140438413082e063424e848f093605640668011043e03e4004840102720a4c0d78b650b6a05d411680a10ed10566009800b060615144fc40cd80ce021c20980cd000a063424d849d008a105c0fe829300de2d94221857f126605620fec00d0e4200e40fccacb0d3506360338087082e00140c0818d00120a4c0d78b650b6a2fe20c0c445043a002c5fe8545030107ce0bf8a34831b019c0438413031a033420b800503e6151403789d108860adc241893302fe01141f2875701e226ac30941f3801a252c1bb418d80ce021c20b800503da0034126818d0d0107b62a2806f05ea2742043c067000a06e442880870e3a00142478851129621440028067037207b40068b85124d07b6002807115fa02da0dcc2931649021e043800b000a111403385430b6609a409f826f043a06e41f18245045106e6043800b000a1114033854309020c04066826902fa1adc022826f03720f8c07889ab026603520dcc3d30b0d05665f68756810f019c002894b06ee021c1408b250019021e2a182fd0901019e002808700ce110c222844102b203dc094808882b30564002849500ce1104222857b010e252c07c81f300ee14cc4ee81b909121d340f641b9875e161a0bac37912fd0566002815900ce252c07c8441088a15ec04381f313ba04e412f800500ce10e44a584790882021c1fd817516b62c0c430857f077203043b4417597fe06e20acc00500ce10e4220808707f605641718369084e0bec0ba4159800a019c2208445088615ec043815900ee01c407c81f3853e0bba0acc1590e9a07e4244415982b22d1c244806f03db07bc0fe41598cce07cc100408980e601b410f82ee80cf021c0028067092a0654044815910d6002c07b8129031e2fe20acc005010e019c24a8089032a24cc0ac8527020a0ec45da80f108560a040f68b4682b3019c0ca893317d21e82044c36906da1202033c0050e3a0014044806b00ce021c1fd815900e603dc03688a50a9a08fc2e4848f09360b8c0bac81b11ce1a3c30d82b90fad0566002857d00d6021c22581590516109c2bf820882b30014043806b0896084c60f842717320b2416f815904b205d45ad4159800a01ac1ee8159057a0ab61ab84d082eb0cdc1f24089800a1c74002893300ce021c21a848f08ae022453980f702ea10340364089958a14f40d884dd07ba0d0c15680888373) (ReplayFast.packedGroup 6 0x2bc462788af00dd02d6012876c804300dc08f813f00422b945984021802e008416880fb027e00dc08f80b5001e12d4091413f802e008407d82c7006e078401080fb023e04fc0128037139229a209fc037002e0b1c168813f13920b5403981af0a8201bc5c582190a2a075c19183e0827f303c001883f158e02bc10c822a823f03ec00b802105a200dc20984170832047c10d80a70012150457889ed01360f74077805d140607640eb891c8247029c00b8c0f00062bc409a8a57107d047e012896b006e005c01082c7138603ea05ac0250a822572010c017004a008446f876c8043008409f8016804306b42098037002e008407d88df16962d441ce86f906860cec1a6812300ba047c01b8017004a02d44b5806f034a112410c817a837312ac5b640fb804a1e7a010c037002e110429c81fd004203ec5a889db0e0903ee01b84410a7207f40d6841901f500860088343004103ee01b85390882005c0128395073a213407d86f901260d0c037810702921c420d6c037004a06bc4b54189802e00941ca83cd0ed9052e049840e827f2c6455040fb8922212c46d813f092210e446d81f309d9008601080fa82470adc4f44107893e05fc0f68445090503ee17a82bc81eb26042cb40b5896e01041954021888611140374017806e02d42948021002e06b401180f5087613bc0a58a3309ae11942b781e7147d03d601b8017016a14a40af8122816b00940d68021002e008c01b80fb020e171c1ef83e1067603ac07a805d0aaa02d435e41078042009407d8075002e00dc083829a81f700dc41e8037024600940108a6901f60c143728021002e06b40118037004a29a42a0888907c215a40c4879e8247048c0d6c037004a042e0d7810b04c229a20c4c43b08f6155423080ef03ba0c8a0c0c7a50f5a22f43d4416b947e072a0afc5c707be0f8419d80eb1376125a091c01702d5047e0b48984821714fc1a0886d0411041e2e383e105ba047c44240fb8042005c01b81af00461504039802518a6170c2b48b8f05ae29b41444017804a00dc07d85290042005c4b5880f041e1ed410e8823082610643cf89c5057e042c0a889f50d7a041c21d8930820f2a9416d84d906a6041a085c4df09de304c402884f1609041e0f3856e81f70094209802107f61b3c3a587c9101e1fac40e82eb06e6036c18882bf0cb1036e175861710f218b455588eb15360eac28d8b2a816b10fc0af846480f704bc1a44021816a008403d841301b62674220883d07c21794090845d0501036e01080b50826062403dc5390882104c0dc856710ae27ea010c0b50826008421c807b0a5e12344ca867d0cea0a0203dc021016a104c06d807b087215f41ef83e1040e0a5c04c856917322ef203dc4390afa104c5e4821f00f60b3c07d810a81b7008405a8107132a10e42be841307be0f8414785e5024202644fd845d01b5041e07d81228043041c01080b50a5e0602010c107016a14bc20981b910ae27ec18083bd076a0f0c0104107820e02d420983df07c22a942b48ae7023e0aa431583b705fe00e41e1857d04322a820c0c4130cea05ae5c78568820f02d408384130246150c42882a907c20d2c07b81808247104c0dc885702d5041e05a841307be0f8455280fb020e11f45de8b06820f104c08340fb88260f841ef80250372214407b895700f6073c005854312b902d607d8037035a02d44ce85c70a72110441e85e50606117424040b5806e213429c8441035a105c20c80b510520c0c091845d01260e7207dc037035a03ec0c4cb8f0bca267207dc0370a7211040d68025082e10640fe821314b20aac07d8188855714e422082ab06860c0c565874d03de1ae42b284d68557110406689d703e21ae2109c417083200dc220853903fa06b40128213063609f2109c3030562084c1ca429b87be2a9432c42978026050c57a835108d10a3e1ef807700e625942b4424d8a8a2572083c5e50b6503ee0228011088606344e886f907ca0ac41cb80fb175e0f5408380d4843b16dc20341e58a8a05fc24181e5091102d620b841902b210e405a82cf0311084e2d482b1056e31320d6c1ad006d07f620b8419124d073e0e7857d088a11dc5c385b306a22efa0e7c21d081d05ae5a383df10a2036a085c4391792042c2be88d1043e0dda06dc26f088a158a05ac419082e009421c810b08ce062413e89c502d6035c434817f01c900de40b8025816a0f2c012849b01b6110429c884d0902120c17a8149006e024c1cc40db816a036c1e584cd15460e6206dc0b50796009424d89590e3a073c06d81fd0a860be44e8836283fb21441ca82c7006600e408940db839e009438e80b50796126c2c084170832169c5a381ed01f22eb41ca40b5804a02d4209887303be0c0417f80db03d611044ce829b0502123c58341eb87520f7a06dc0250826077c17f83c10e3a036a05ac025016a110429c81cf03d6105c20c81fd124e300416f8a250592135a0f5c539088226740f585c706062b2c240875103ea17220fec0b5039e009442685390882105c20c8159124e0e7437c809314e9073e01281ad909a14e42208095035e087c104870501ae073a0c4c417083207f205ac02502ee02d421c848f059e15f45d6809906ee05241348c01090d02d60bb8025035a2a9412683cf175a2a0c06f818907be105c05a85830cf2084a05ac1ad0086))) (q (ReplayFast.packedGroup 6 0x2894102cb39090d07ce39b80170ea507b6498897314ca27ba0d1c3c115c60e640f281ed167a10541da41958a322cb43294125888224ca082c9fd104d037624a858701ba0f040928be9020a0bfc0ca412591e612540fa80dd81ba23cc24a8587036604941e781a3022f209c15081f3022d068e06e81b311e612542c38125079e06f4043866f030630e41f987df04c6100c0fd84df040a2fa2092c49501ba23cc09281a30412083e04381bc84131cb4314804316221dbc1f6876311a2214433b42078fda0fb43f088d110a21b420d1c12501ba06cc0c188f303661dc43b0876f0eb6233c1f682150d1a068c3b1412593da03740d987710366107c1fd849511e61dbc1f9875f0e5a010c58881250eb62c3c26f8769040b05440ca4125883e085c2be844311ae276206ecaa905fa04940da80dc83fb1f5c0fcc3e90fe9049600b85b9024a06f20cac495020a11044ed89310071037624a81950c4a03720fac6250edd07ce1718105103106560f98087032a06f20f9cbe1092a23cc5ed8c390306100c45b868f11960e8c171810517f106b620188b710fe2a4a0a4c20502921f3a0c1c287058905163e582c3100d04c6098849511d904c60fa813105fe07d409882b1028904c621c8495026207cc0fc4145944212540fa81fd0b7216ec21c892f08c607e42ae81ad030627740a281bc840b05244c541fd83ea10e424a835d0a060b3c60e41f9887227c409841f5892a10e4498837683e725f42ae82a283db07944568075167907ae160827f04ad075e1dc81d707690306060889083c31ecc3d688bf0f5d075e09381d683770f040f540c183da12a40f08b9d07820304571896d0156028c02e8357059627bc3cd809501e903062da83c103ea0ee41da80c101861e6c02b883f12c2015c41f89ff084a0d940dd81f283eb016c55a8ae283e70ae410289ee83c32b8c24e84b303c207961e081e483db0f041228a3914e212740f5c39503c2079655c887283c30f040eb81dd80ea049c45681de83af2cf41cc41cf895e161a0e5c4e30e8106f60738a2e835f0fa43ee4189879e0fa43ec41878af60af20acc421002e109a0a4c37f06fa1f820a3c0af073104fe167839c809f085c115804f015e075c02e411f887613dc3de811f06d611f42a7873d1875047e21d84d509ae0adc39e8c11092611a45d286d481f70f045718aa517cd03960a4857b04d2120c29e84c31506002a01ac3b50772106c20e8097006a2aec2a088cc80f719cc58e403b80760c5a02ac4f50e3215b201bc16908c9006624982a2802f005c00c8087006e01ec00280550c72267205ac49d0b05015605a801900f616d42d88977002e0064002807b12b614e42da88b3006e061a00cc0170fb626a4072807b102e03ec40b80e5003200dc03d8a6900aa2214061876c80ab047c0118055148a1e7a02ac2e3023e203c53481bd103a005c3ed8805086204fc28b846f0cae187c49a87c900aa1db209fca691646265208fc11f14d104c621c848d090101560618054823f2c8c4ce401980f6205c07280fb102e039403d801700321f6c01b89a9088226745348121023614e45fb833b0f3e000c50b883f022202a43b6410b8a3a3112083c147030503ee29f867a81cb042c40b40d782620c5a067c44502fa09a201bc07b002e033c0028087164a15140f8886512b616b401b80d70882047c5fa84dd091e15fc1a88515076e0f8402b8b0881af033c03d8037002e00142a28087164a07d4083895b00ee07ac1db83c917d21dba01bc07b002e033c0028545164a07d40838077006e047c3508aca806f01dc00b80cf000a151403d8b2503ea021c08380d712b621945ff81eb07c2037c01b866f0dd2182c3b7403780e601dc01b804511461d5a067c0170e1a03ec3f588170a822654067843b09ee2fd2067c0cf00f604fc07d87eb02b2205c0728023002e06241ef834d04f60cc43c3803f0ed9062606780fb0fd60f1c3b640cf80f603ec3f58159102e039401180170a8226542e3807300ee194416e83d7110a033c11b878681cb15044ca81f101ca06244ed879e834718140d141ad88722c820c4c5c700dd03ee00b839f01f606220d2c4050a3d03ee00b80fb073e01ec1268bf9164a07d403980770882047c35782aa81f703ec1cf8017031300640acc1af102d04fe29b885a81f7151403d8b2503ea041c0f880fb01ca205a07dc077073e1514039806f01f60562083c443028a122a07dc1070f0d03962208b491685035e21c8b6680f7005c20b841900f6035c3908009001600e407281f9000903964b5807b80f60fcc09f407b80f6039400b8005024603ec35c85b50f1105ee2bf8b7a827f005c072800500f61de4091c441093a080207dc017000a11042a08419082e104c0fa81f105022b2c26e849b1619039603d81af0826005c00c801700f603944cd870c81cb207403d80170fb6104c3f5837d088215041fd80fb0c2e1e1c34a82e3088208040bf80e5093e201449a87c881f718b43f5844107460b8c34a8786816b005c5fc407b802e205c002807b0dd21da203dc413002e001420b8783006f12740f2402586e60b9c47c807b0859008639487d8802f00dc01280210a52057c05a883d002e03ec46f8ad0816b009401b85c7004201cc05a8016823f01cc03b899d08820a02012c02512d6062420c8037002e008416380b5816a) (q (ReplayFast.packedGroup 6 0x207c1f487f7001e25ec3ce416f94e22f120b6c14f02da02d440a84410a721ae44a1830105c20a4c0b7815906ca21b20b6c0170fee16d4126414f829e005c3fb824d029e16d413e414f87921e74312816d09761f640a783e90fee108c2be800f02ea24c414e8b990dc105b64a5847902d909f64538814844f04a41404213800a2a42061c3c91366001406181c71102048c00641b9818206e20f4c3cb053d034e3cd80d303ab12ec3b441c7832e003c0e380170189071e00780d3032e12ec00b80c6837316fc51c4197801e005c24e819703530374138419781a61d6407ac3cf0bfd030e1e480c31539034e0078bf8819f001406e849d04e1027e10c8302801f1da40078005013e0aac3c1409f801e231400b800f00ce1da407a809f1036060c1ec87070e861b1c3d888010fae1f1459787e7080606b4161868f0d1a156c1728627119618141fa83f107220e9c0458178813f1da40da800f000a1e0c05a801700ce034c21c809f0afa088404c83e5019e0b9a07ac00f0dd20012067c35101e9027e247801304fa0574067817d013e06e4594831d0a9a07a40cb414d93d60f7a0a5c2ff13a1003e0078176823f043c0ea822704ed003e0078aa307320f3c3b4400f801e1e6a063c1a90ee1025e29f8541001900ce03581b5087613dc08e848f012e00140638a290b6a15fc08f84f708761cf4019892b09a9047e1da83b9024e2784212836509a9031e04b811d036a00e44bd85b50afe047c46c83b50772086c56a4097823a13dc0da8a2911b216d4571848f08760b3c0f280970cd6053406384db09ae01cc0e3411d80d60a2408e81c5078223640a1814b0731071621d84f708c60a243de8c1100722a2208ec43b023901ae254806b087a071408ec4f70512118c16682b30239071606087d701820714109427d887e2e7a035c4a9038a01ac13e80c1000a26343de81f884fb12a431280c10ebd01ae06081c500d610ec3eb80c1042700140fc406b8182071400284a900d601b40ae828903f907160608439062201ac0e2806d13ee05f443e41c5862209f401c80c1095210e431281b500260bfc4e88213090e0cbc0e2830884fb16d413e41c588720ab427b82cd06aa07141ac43098612153403a88a0862310e42548625018206d41888487144a0cbc04f821300861ef40e98309077a25a442c806c86230bec060843909520bfc43881670c4a1d62185c3e90f4d0c2632d86668607086c5cc820486031ae44a1812902820562176c2eb070623aa0dac1b505d90bf63f9837f0fa90be63df837f0f750bd63f8837f0fa50bce3f783850ff90bb647884af0ee5026e04d806c85cf00741f283e106ca0d1c221896885c316bc09485ac859300340ac853710c909be09485ae84270f1424d82fb106e0db41094205840a1202104c793141e100c00b87a283a710e40b38019033a074c0b389708227044c1da41f78d1609bc18f40d38872059c00c88950b222d6201bc2e30c4a1fa44768bcb087222345128487006e07dc10682090032059c0ce859101a50b1610c82bd843601b201bc50d006d0ade2da85b10b5e152c15ac36d02b1034e0698230823b10ec08e868a855b123c08e87bc8557127431242a988c6119416b82cf02ca057402e806d014a0e62151c31f06ce135a14fc5870b0a12b42df41db84d2121c5138c0103b50a6e295852d00190a5e589859c852b0a5439687de852b0e3c14a800514150a563748770851f1464564427d916a09f414a8293001909f645a85b116ca09ee20e800c84cf029403642618b8e214403642138772084c1da416f82de00320e4c4410a72066c565418d888201dc29d857280e31104006818d125101be1c281c880db01b4038806f0019096e07583e4849b0fb440f42378df22edc1f2421f8db221fc38441c98816238c36c419b949213720a0cbef0b5e0db42d840b3858e0e5202dc96f0fa9013e1f487ce8073013c0508079001f016c008800f007216d4033885116062d441c48a4680f31d8c1f4875e80b700e42dd80a1042e09b4464804f00b608ac05984c7130e096c264857c80b7016c464850d09ee09b410b804f0142131c42e894e80b7085c46486b508b615f2027c8c904da016c285804e80b7016c46481c900f200e446485bb0282144c0a3c357072905060a3883e80f300e42dd80790142085c136857f079608a402780430282241c27e81b703de066a0e4c039119216d410b826d1332096c090822b009e2b4c1a8835707be2b8c4ee829e81fb0e541cc83570a91016e464826d00b6013a050c26d0b2a085c136822b01522b8404380a1043e08a40a081c90b6a03f40398237036d03f610b80fd02720a7c454421f842e09b410f4237907e232210fcb631331044e1b08112807309b42ca403389ee10ec545401583a60832006c00914d1002e24c84848013005434b821f001600340048039006608dc00a8697096629ba11bc237022500561268b8300160024006821f002a09844a48267032a2e32133c00b0012003410f801504c225241b9824d02b22e0c00b8739158618cc33287150d8a16d44ad85930a2e1a12130c00b00120034186824d0ce2252c133424d849a0f24568424d8016003400489ee846f0f44568421f95a2087c1e781cf14dd087e005800d0012087c2dd8c24843f25f4537421d8b0a23742c342138766049c13e42098872) (ReplayFast.packedGroup 6 0x2084146878b0372030425484b3104e20243e684e1086204141ca809d1222145c11f41058f160804060810485230a343c581b504390a3610083cf0ee10a06145867883f31ff45028ac3124a07e2100c7a3141a1e2c0028087093a206c22082010afa0b1413dc343150601c212dc3430b49066627087d282df0fb40f94169985a291c1f24165950605641ef415d821e096c1a1809a80f710ec0cc807b02ba05862be814301260e620aec3c104f610ec0cc868b00f60cec140815d0ee605a40b0816e82bb05740b2816f80ba05bc1f04281887606643458341002e277451f84d70e4a153a13dc43b079e066400b85bf066a1d6213bc0f907ca270409c427188760a2427b86d508c60a8c26d426b8db61d5a117c0dd0081089e167811884430e641ca80ab042720fc19041c5891e07120fcc8d31041077e1e081df0772049c11041d181460e620c0c2130aad057e4ad8227035900a6014815f11ea20640c0815e839b0da44ad41a78b4a15f20cbc0170379057e014815f0ed2065c3eb83cf0b7e16020cbc38f17f2057e3b4802901060392014c02902be308a0bbc00f03f100a640d8517005216d4170895b02ee05640d68bef00721e6a0bbc81b005216d448b876882bf12743c140e5801e07f2014c15f01ca123c40c850f005205dc5f4415f93ce2062072c81918460742067c48f052102661e08be907820f1404c80e7000a054c3b9409981ce001404c8197093a110409185270cfa07340af800c8133163407380cf17b6069c5f480e7010e00941468005093a1104091857d039a0f841ef8a2d06820cec04c800d13ee039424b8bdf0a2e138414b4153888215f4162809f06860bfc0ba81868273054c09c83e107ca0d94006415381ee215209fc22d027e0b12089c153112a02bc13a839d08c20b3c089415384d608bc44f843f02a509ae1ce822f85ae303a112c0051411088659e8a4b05b60e6a10dc10f04b108661588a3484271a2456440d381a6205a0f0c3e90fad034e1f680d30fe9076e20d827a83a3060440d41cd882a10440064181802e279a08ec9db00d9030e1e78748807f04740ed40278796286a012c75b007e00943d380f50ee9009601f86ab0e4e1bac1c783e907e20fd41f9866f0f5606d400b800f0f661ee40c087a5039a1eb401386450c9a191c4aa86410cc200943d4877501861d6a0e5c4090679055e1b98349064e156429081ca804b18b41b9840302ae2a4c152842d004a148409781cb80ca072a0e6c48f0f79060601f86e90eb5058e162857c82a710f4036414d924a2b0a01fc775007e1d6a035c68b033100fe0e687ab00d600fc2da8a71061501ae0e6814c807f1ee40e687ab0f5e06d40a9868f119600fc03587a915862a1c3d2403f8f5e1ee40e687ab036a054c347890b0f6614643d681e111720b8c0b9803f01820c2a01fc7af030200fc1e884b3065a058c03b8b7c839b005c002818d079e087408fc3cf138e003c126839507322f9c41f811f04ee00a40e88289033a00fc552418d897600120a9c3ff1745053636687b6804f1e343d587b10f6e0e3c2a8815309be0544013814c82a71ec43db87ab0f4a1eb4161838f0aa22c1422a87af02a60734009815113aa0d0c2e384ff04d60634541815905fe061a0e6c2c5071e009c4bd814d107e164411780a90eb50536607838106760532089c2c5045d01061e288ab0082126c17d81128393049c5c441ad8b6a16ba0d1c43105d905e6016817882ab16340aa4035802e00d2038c01300e106560da82b681ff100c11240678a72019a044c0f30111029e29c890880db029c03640ed81da01b2079c0f300d9028e051806c81f303e40364099813201b2049c09300d90246048806c8023004407f418989ee00740de80ef81de0214052875882db0fb43b7414f806e1daa077c0a50ee5032642c80c8814b236410c821b00da155405280af027d03ae49889d500d9029627b81bd003b005c0a780a501de05b4075801c82db03bc247801709ee13bc13841558cba19ba077c0ef014a053c5ee80eb887605b407540ef89ee208a066c2df019903ae2be8973057902963cf843b0312055427d814f02da005c2aa848f0dba15f40ca80e5044203bc05283e1073225b4075842682ab13dc0aa419b8b7e29420cac3410a76066c13440eb8aaa03ac12d83e1098616a4512418989de1e7427b85550312068c00b80ab138e1d541e783c30f92209440781950fd506260c484f7034700143864189829e137c3cf86dd03461e6400b87a30dba005c0c487b90f4a06543d441898a321b7441c86910cca23ec3c7416f81de01b20b6c343059e31320a7c55501e20f941a181198b4a2362033c441039a072201bc03700ce12ec3ce40a1875a1a3a045caa50115027601487010b41022e38085a109a9019e10987d8806f04640a7816d179a00dc31188871042278c3d98067151e1fda01bc16f02da02742bf808b100616fc08c87d90f3a1ba40b7816d1042053c3f480a10f660a1401b81ac811702740a7811917d61f640b68bcd0dd21f1c41087e90e161b2c161818907221fdc1fa80670f66278c34788cb0116006c2fa89d30ab502760a7811917d61f643ce86e90f8e22342ff8803008a0b0c1c881a7013a24fc02b827d84ea26fa08cc79d0dd2053c1e780f5111a011408c424d879e003c1cc80ab040505be53887d902de)))) (q (q (ReplayFast.packedGroup 6 0x123c0fa40b1800a06f2051c3c100fa16fc23a8580811707bc08340898b72224a03ec76f002e09240de406580ca25b4223844901450196571808b0162025a011c023003e0ff44a280238046163400b85bf00ca0374104406584120224011858d002e16fc2578005010601f41fd872d008602e403289db0b8e0f845c78bd70ad101f603283fb00f90226030877a8047008c2c1407b803a01ea032c7e700c3100c1fe809d002e007a011c061013a100c50283fb00ca008c24e877a80cb28141fd806500fb02541304065978e0272030c01707da007a029c20301e20c3c12d8138807b0d1416e836b09a9007e3be80db007a057401e849d00fa027400f87d100ca01841b980890fe20fc41fa803d093a1aec3f08149140a1fd42208287020218ec32f81cb00a600aa080c8870c5a168c4d28a92807b00f406dc7bf150e1d8a01ec06500c200f404487f10fe6036c2da809d10861f8403ec6250ec500f6032806101121fc43f98431003e1f4435d84b30f7e0b0c1b983f507e2036c2da809d0a32070c272816100fa186c2f0803d062d036e03287f512f61e52032c1bd003f1d8c04184af0fee03d43f9816901121fc4032809d1086007c3f080c10ff501963b18083095e1fdc04487f101ea1fcc218816914e216d43fd84e100ca210447d87e10cc6192457140658ec6020c25787f701121fc453885b50ff613841fc83f702d20dcc07a87f3150e0f3c35d85170052147428d817902021f8417580db080a01940af85dd11f200f40c2410195c625b40f2808b0e02040206dc37305d610b406d8315025e00f42f0808082f302243f884e1086218f44aa81e282d31efc4b188aa82bb01243fa408981121df209fc1670952074c09d408981121f4409f83f30ff502260ae8085008602243ca415d827e1cb40de413f8f2a1df4254816705121fd2094c0990b0104461fd83e3140902c60ee81e480ef06542da81b501622b74170406b803a01aa034c0770afa01a413440b182b2003412085b0815702b40b3813e811302e403ac1670bfe24bc1c9813e80e72c6c3d1401381560442003c07301ee022400980b1000e085c177812907ce0aec2be40078162022400980f7000e05a41ca4007974e05741e78a830162022403a8965073a001c02b874882bb205c058c40d011303dc1f080890b4a04a4093815d150502262d28ba7025203dc12e80b10111057607b825705820cec0c7815d00b9001e0098073036e2a0c1ce8007066e2d6c13f417181f20f920abc7eb17860ff400b87f8823f0f6c08f83ef00f9011e4d887d4805700ac023815681b7011c06d416f808e05e20b0c047005607fa0afc02b008e0d22070c02b008e03820a6c02b13a5047e0158a3a800300ac00040e38056011c07140b580561732050c02b008e20ba040c02b008e17ca032c0470056019203fc0470b9d01f602385e680c7011c2e54031921622f43b2402f842a1ed2016c2c5045100ae387802d0dde00ac38186e90dbd00b603e86f7005e1c5c031830d005a00c42018a99143900be031830d00fa1bdc0168031002e1bec1c283fd074a00bc31940638056018c381407d80561c0c36f82ab0dc5018e38580dd0dcd00be30e8a1c805700ac218807d0dfd00ae5e0807d0dfe195c30f80630dee1c3c017802b00621b8c44586ef111e0c4c379407d8e1e00bc4c786e2805f1c3c373802f006201f438981b50b6a00e438587170dd61464491883880fb0fcc37984bb0dbd018e03186fb00fa0fb4389407d8e1e01fc03e870680ff06d438580630df60e141cf802d006216d438b8a0501420a3a03ec0630df60e14017802d006228a437f84310741018e00b87170d62005c38b8403005a00c41d540618fee06d43fc405f8c420cca025c6f102e2135a024c04b093a14e422080f50092065a025c49d0a721104024801702da1d8a024c481039a057a023c71b008e1d3c1f6807d0e961cdc0c68722808f01f43a5871f0102011c39b800f05021c6c0c6824d079e047c5ad8591073208840df80a2808f020405a873300be01840248063008e012c03e86870e961c7c03f87530b6a0914395814d03cd01fe3a581b50e8e02d4399805f00c201240318047009601f403f8686816b1d2c38f808101820f043a781610439020603e81810e9501f605a85990e3e1d2c24e807d03521c8a03ec0b50e3e1d2c39180390e4e0a1403e873305561c6a03ec07d0102071445888b6816b1c7c3a5875302de1d3c2da80b483e712ac0b382290af61a8c16241e787fa28620e2c3fd080607ca0c0c0050e6e0fa4397407f8a3201fc040818082c316640b74051851213dc231868b069e303a01fc4f70512110402882710daa00fc422816104d60712028c44109ee118c1448039148a07da01fc4f70512110436a84d70a7a014422084f708c6121c18c803e80ab135c2b6805503ce082a0e4c44105fe122c1da81c9077107e610c89b4820b209404ec78b051a17fc100881b051a1e2c04e8809095203bc21d82a8813b027440982010522206c146878b089a10c408282950f9a07e41ca8aa507be0f945f389df01e221b410980f883f31fbc175882106e61c5c3a987fd05e628140fc8ac3128204bc319851d0a360b4a082c2911042209c2708813086202743f78201051a1e2c1ca82bf089e193430f89370f9a1dc42df89ac813b204c10082911036) (q (ReplayFast.packedGroup 6 0x3043c1403d800e16d403b4035800e0f0401e843b031200d42be839b08d2050c0f682b9012500f6009803989722242009c00711d216e4294806b020616bc1e081db03e209e41ca4007800e006c01c8012800f001c069401581820512009c0070f350036025801a80130fa400f40078012001c10740098072001c0438a08800f002404a803d000e03cc04b829b034e110408c8139001a00e4063400d812a001c09c803d0122069c1cc83cb0086005400480f3012e0e7415f809d00261694267825508820a6c08c8517168a0314145857f0baa1d9c09d868f0f3a186c3bd89370eed001e01e89d5088e094c00384db056629fc01e89d504a6111c00384db0566085c08b400793aa085c01e8007073a0e5408480c2800f0b1c006883f012a00540048159000e0ad413040538b7e012e00b8150801b002426184df007a005428b830f001a03a41e7809705360274502859b0d2219943ae88fb029d00f600480130112275410b803d098a09640ec884700960b2c16785150aba25e2025c39d072a043c061403d8026002404489d50096014c1ce82cb007a0172029c0130012022402589d5042e1d241e780530356225c02e4053888e136c15983948097004c04a804b021e036c2cb81588097004c004808900960acc1ce404b802600240448447012a136c08d801f13aa091c2cb8144802b00240098095002a012c076808880970f041ca8059058e0b3c15889c703bd005600a80950012004c025805d12da014c03e80898b4a24640d3407d809601741658ae280a702444ea84470672117a025c015012a0f0400981ab072a25b4090803d8af616941598912802b0f0400480130982131447b81a704b2003441f89bb07820e5415883b5007a301a006c05701f9002602981ab001a169400483c1002a051c02e8395058e0b3c1588b5503bd005641683948013014c00682530b4a085c2bd80130be2046c0d881ab002a1354416884906720cfc025805d00120e541e583cf019201f420f812b021a0e7203ec0430b5e16e42bf820d033a1dca00ac053001a094c2d2857b002617c408d81b1011e002400a82b100fa06b441f841f073a02cc08680c9025501f600685a5002a0ac402981b1011e002412982170af6004c2f8811b03560e741ca83cb079e0c14064874900fa04ac02c841f011216bc02485150afe07e200ac053002617c408d8159001a169402984cb144606ac0c382cb00ba0b1c15f81b1011e002426f8253042e15ec00985f1023606d40d6828b0222027420f80b30192010c095810d073215fc00a89b50efe239c3478955160a1d9a059c3cf0441023e02984cb001a094c2d28217002617c408d801f011e06d40d684fd0222107c04e80b3030e0dbc163837a81670b8c473868f119626e43c9408f80a6004c2f8811b02b1003600985f100a606ac4ea857d11b2003412b80cb186a0e540598aff06f2004c2f8857d0882275409c80530356032c05981bb060e0e64047826711b20e5457f8353001a134c08d81b1035a107c09b836f02560022065c0130be2275409c800d04ae014c2be8441189223640d883cb0086032c0da803915b21bc409940cb802617c44ea800d0196047404d40cb8782004c2f880530236007c4ea8139035602ec06581270b6602741038287043d047608e81ea801b004c2f8857d088227540488053035603b402e896d11b2092c11586f1036203cc0068c4909a6046c09c8399073a0f2c1a98043060e0dbc20f85af0b720834099c1930ee5046e0d881ab000e2dc40068365106205c412989d480a7004c2f88053023604864ea809104b9046e02980130af6085c2d284dd05660e541e787491502086a029c399073a0f2c11382788027004c12782510242275404a809111b205041cc839d079609e2009c09502ba2754121814d00a6046c00982028237046c09983cf0269004e009875882bb053409c875880a7014c0acc01b02a30fb400f414d80a6007c01c814587da006a0a0c0970d49014e04a801717720f841f28343034e04e4220809500a6001c00b815903d206ea09cc3cf03a104be0a48324822f0e54061839c820f00943da410389de10ec26b88c109aa0d7c5d440eb886605ba059c0b301d504060598c34803f007c3fc40ef9402208a075c39507320b44133805c81b7001c0a885a501f2097441881b10019014e14580530b4a09da067c2c501d501de0a08076819b08dc066405380a616440a84083895e020a066c3430882171c1ce89f305620334006405b800a016a01ec54103b500d616b82cf05aa005c077843b0afa00f401a40a389ae2c542b840158096135400a819c80d716e40a0826f059100760028439010e00740358c11019d01f608681368037006c09780dd0f41006e06d80a3000a01f400d819b0edd006e00d87888147036c0de401b8ede036c058813900fa0f245e980db05421fb405187dd028a1f2c40388270da6127408b881f10320fa422087fb010e009459a81070ab6040405e86230c7605341c881030bea006a08bc49d01b601f408b4139825e17fc3c4412f81b600140d7801e820f1274051807d104e009459a864b043e03fc34787fb05c6180c0e3823908822bda06dc2490edd028e3b7807d104e0a1c3d0807d08ea028c3f689050f96209c2c184bb0b7e0a8409888e51021028e3c480a303221dba051c0a30162) (ReplayFast.packedGroup 6 0x111c26a404789ce007a003c007000900d601c8034808b0fec022401f87ca007a022c3e1003d010e07c801e808303c400f403f81ee007a01ec343003d00e619d801e806f110c5c940198872006201ac3df003d00060008156805f000401740338002299a018c001180900b6000878680570004367402980021702013c0011039009600085bc80470004411402180021f2200ec0010fd5006e00087da802f0004407401580022012009c0010e1900460008010800f00044cd800680230fb4411400f80021db2004c0010f3d001e00b80ee800b205c000c0090002001c3ac8005150e1e5c25480850f220fcc00d87bd02ed001600080110f260824002879d0012001c3ac8a870f1e0dcc007809d00e6210c34786910d261e6430d86650c8203d4216879106520b0c1f884e501ad003e0008017003e0fa4007879080230004008801308da0892009c01100b600043b9800105561d62008c011073e001400a846d00260024060891e802b001400087990012030424e801b009606e2008c0010ee601343ac400f8002005c00f83ed003616d45388758800b00043b981b500360fcc0008791000a03d400740058002001400480830eb1003e0008758801300043b94005836a02c2000c0010022002400281fc801312ec0008757001e007400481c7003e00543ab801d001200040e38078803b003c3ab81b50366073c04c801a80131d5c0048043095223b409f400f8eae00240008011001e006c0da803d0039003e00080d2801b005c00f4009801a002425380110e5a26bc0f98167000a11ac0de400d84d60026000800f003e00341f9801b036a00a41bf801112ce001c01282150bda1a3c00489af0b6a20e404e400f8002004400b8005001e07a2006c00100121cb43eb40098f0600060088009000a007c1f4800900021d7a004c0090796276c08040098002004400681b5001203040198038801300344bd85b5036a0004004801d800e027402180110172060c3ae8a1f0d1e1dac3b3851900621d82006c00d003a00040088009131e25f4063401d802200342df801d00ca00d200ec0010ec2001c012801b001a027400880230002010c00480b911ce1a34302867f0d1e0a143ae821507ee0fe4132869f00c61d9c46582eb00620eac2918525017e0282004c757000312ec0008115032d0006000843b014a023425d877900021b6c25d801d001100060038025013a0044013818d150e007c1ff88e70d1e1a3434888cb12161844332802b036a00dc25d802d0ab60e2c1c6837f05f20bd417e86b300421464085843705d207041b880e30002017c027402d87d2011a015c09d0022063400f83ff150e006c10e83f307920f3c0974027802212ec002803e8023001c01381b5002200ac28b80290882014424e8045091e245c25d85b50082060c04e801f07fe239c3468605005a2d0c02b80a904f900b60038025042a067c045890704762e4c12f802c808b009c008802b00a2012424e804480a3145c0da80290882052c0b1404f87d6047a024c3c10abe25b40eb82ff00d901060a9800e80570044013802b00820aac022c04501c90106015802701ca004401381b50082010c0158007004a1104027849d0092048c2be809d16fa0b1441c817305fe01c434786030ebe08e405d862b0011013e0158011008b054c01fc01f07d21de2015c011004e03041e084bb03aa01ac220857d03ae11fc04f401180221dec008802b093a1f9c2208123009e007c2be8059058900ae008802a804f004400d83f3004e1f3c015c4bb0ec1009e015849d004e006c0a8803f02a62fa201fc48f000e03ea015c0dd001a006c2df8128804f1ba4117801b07e600443e7802701ba014a008c02b007e06f401580110ebe00fc0044011805600fc00f81e112f600ac1cf86e9036a00dc01f8149003e018400380250b6a02740c189e30ab601bc10f868d0d2610bc15782e30176174405e80bf0c0a1904034812d008a004417b835b054e0fac10a8989047604f405a80e103420202008c6e9007e007c2da809d00560e7c0038183043e02ec03081b5006e00944f186930c8201a4096806f05c605242ad842f0532107c2af80110af9011624e817a8023001c16280450bfe1274091848700e2014406a812b0316004413a823080d310b41f4872880a302a40688011025501163748045040a15fc06c80a90446080a01fc02b002e037401f8037013a001c012806113c61a3433f8051003616fc1f981550e4a0662028c02b001e11041cf857d058a0d0c028806902460162034c39f00d20592028c00f068611040ba80b702c900fe00b809d00c2001c01289e30d1a181434788cb0c4e00ac00b809d07b2018400380250ebe0fcc44e837d149a0fc41fa801b0ab602f4075800f085e1d9424780508057037401f802b000e12ec1cf80750882157c2be82c506862a0c0664075802e02740038025001e2ffc014801b16260b6201fc02b000e01d4098807b0f0500ae25d801f03aa03740158075091e00fc0b6402b83aa007c1c28007097600940ac897b0b6a0274325868f0d22232c332876b0eca0fbc34f82110eba0fac30a81a5005501ae1e084410392058a032c0c10782087202cc00704f500d60da801b006a00140734035837612ec3b9401380b2004c00b876114e216d45b04013802600d40dd80c1010a019202cc7e7001a))) (q (q (ReplayFast.packedGroup 4 0xe00180108027000c0094031800600c2012c0030049008e0018022806b15ac1af84d480370fcc00d4029808226ec01d40038052000c01a800c805300a4001803587d2006a014c00900660414014800509e20114083804d0072165c12f80350b3e011c346403587f600d2026c4f1181d011627888c880530024002802912f5010e24c80a2807f037c02240038006002201dc043007e0a6a017c49902fa122200fc39d154a007a001c00f022602b45ce88df009a0e74552801d020e000c141802f020a013c10f8baf003d00be001800f173a237c010801d015a0e7415f8001022600345af8a07004e18cc46586650c3a18f449b8051002d000e007802d015a0e74029800305960b1405d822d02b6026c06f825f173a000402688df004200bc0838233009e04145af8027047a00ec30440538176044c007802d173a237c0568053073a2a94000804d0852165c16283570562013c02e8105002a0074010800d16be08d41c289870346019c00b405384e61ab2028c02106e610b4194839d09be001455280a680770dcc30f8641085a04b41ce80d5057e00ea027c599001e01340168b9d015a0004473868d0c0a041c02785950b2e00a42788004809f097c001898901be0e7416582c5045a056c04d404d84da2b82021c041009217140214049807a) (ReplayFast.packedGroup 3 0xe0018013002e003c01d8039003e00a40024017802e004c00780230056041c08283ed050a098c00a803900420fdc01b801d000222dc17588e5161e0fe434680ff0aee13a40178a6a806b10e4246800909de009401a400991aa0022021c12500110106055800880330064004403d95c2002201dc0ad001100de5ce8008805f01fc2fd400b8012149c01789bb09ea02bc1ce85a104f20ac4524800a805f002401b85270882135426b804915660b14017800b00da05fc0b58a48806f0024293844113b6033c01b814b007a126404582f08073237c00440358a4e0152006c003001900462938441158a135401a835f0085)) (q (ReplayFast.packedGroup 2 0x41c0018b0f007e182a001c0030046000426f84e100320052000c023003600b40008041001d0006000800d0061000e01380018026008c0258005000600d40078007005a008c082800300720094004803d006e00cc12f800103f6137c00880048013008c01c800301a60fb40054003800e001400180090059) (ReplayFast.packedGroup 0 0xa00b4006802307da000402181050046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h105 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4148 u53 53),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1178 32),(R u48 Z2387 48),Z3524⟩,⟨(R u7 (R u6 Z319 6) 7),Z1534,(R Z2641 u123 123),Z3875⟩,⟨Z633,Z1789,Z2790,Z3966⟩,⟨Z937,(R u57 Z2072 57),(R (R Z3099 u122 122) u123 123),(R Z4042 u20 20)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4164,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1263 u91 91),(R Z2430 u112 112),Z3670⟩,⟨Z450,(R Z1586 u91 91),Z2684,(R Z3904 u12 12)⟩,⟨(R u71 Z726 71),Z1837,Z2815,(R Z3982 u20 20)⟩,⟨Z1006,Z2181,(R (R Z3235 u61 61) u64 64),(R Z4061 u26 26)⟩⟩,⟨⟨Z188,(R Z1454 u61 61),(R u121 Z2525 121),Z3762⟩,⟨Z504,Z1705,Z2727,Z3926⟩,⟨(R u65 Z824 65),Z1892,Z2847,Z4004⟩,⟨(R u6 Z1073 6),Z2252,(R (R Z3315 u96 96) u112 112),Z4106⟩⟩,⟨⟨(R u7 Z286 7),(R u32 Z1483 32),Z2586,Z3827⟩,⟨Z590,Z1745,Z2764,(R Z3944 u12 12)⟩,⟨Z880,(R u71 Z1993 71),Z2891,(R Z4022 u12 12)⟩,⟨(R u7 Z1122 7),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3353,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1202,(R u48 Z2392 48),Z3595⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1543 32),(R Z2645 u123 123),Z3880⟩,⟨(R u70 Z664 70),Z1797,Z2794,(R Z3970 u53 53)⟩,⟨(R Z950 u91 91),(R u57 Z2080 57),(R (R Z3103 u92 92) u123 123),(R Z4046 u20 20)⟩⟩,⟨⟨Z88,(R (R Z1317 u92 92) u122 122),(R u48 (R u46 Z2437 46) 48),Z3712⟩,⟨Z459,(R u32 (R u28 Z1604 28) 32),Z2688,(R Z3908 u26 26)⟩,⟨(R u71 Z732 71),Z1847,Z2834,Z3988⟩,⟨Z1037,(R (R Z2194 u44 44) u59 59),Z3247,Z4080⟩⟩,⟨⟨(R u6 Z256 6),Z1460,(R u121 Z2532 121),Z3778⟩,⟨(R Z524 u91 91),Z1722,Z2733,(R Z3930 u53 53)⟩,⟨(R u65 Z832 65),(R u46 (R u6 Z1923 6) 46),Z2854,Z4008⟩,⟨(R u70 Z1089 70),Z2259,Z3319,(R Z4110 u60 60)⟩⟩,⟨⟨(R u71 Z302 71),Z1512,(R Z2592 u122 122),Z3831⟩,⟨Z609,Z1752,Z2771,(R Z3948 u26 26)⟩,⟨Z889,(R u71 Z2002 71),Z2903,(R (R Z4027 u12 12) u53 53)⟩,⟨(R u71 Z1142 71),(R u48 (R u46 Z2330 46) 48),Z3376,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1215 u96 96),Z2419,Z3620⟩,⟨(R u65 Z399 65),Z1550,Z2676,Z3884⟩,⟨(R Z682 u110 110),(R (R Z1820 u44 44) u52 52),Z2801,(R Z3974 u60 60)⟩,⟨Z993,(R (R Z2141 u44 44) u58 58),Z3199,(R Z4052 u26 26)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1321 u92 92) u122 122),(R u57 Z2490 57),Z3719⟩,⟨Z468,(R u65 Z1670 65),Z2692,Z3916⟩,⟨(R u48 (R u32 Z755 32) 48),Z1851,Z2838,Z3994⟩,⟨Z1045,Z2203,(R (R Z3260 u123 123) u125 125),(R Z4085 u53 53)⟩⟩,⟨⟨(R u70 Z273 70),Z1468,(R (R Z2563 u52 52) u58 58),Z3786⟩,⟨Z566,Z1730,Z2742,(R Z3934 u60 60)⟩,⟨Z840,(R u70 Z1941 70),Z2859,Z4012⟩,⟨(R u70 Z1097 70),Z2269,Z3331,Z4114⟩⟩,⟨⟨(R u71 Z310 71),Z1517,(R (R Z2616 u52 52) u59 59),Z3840⟩,⟨Z616,Z1768,Z2781,Z3956⟩,⟨Z896,(R u48 Z2025 48),Z2909,(R Z4031 u12 12)⟩,⟨(R u71 Z1150 71),(R u48 (R u46 Z2340 46) 48),Z3384,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4160 u53 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u121 Z1251 121),Z2424,Z3653⟩,⟨(R u65 Z411 65),(R (R Z1582 u91 91) u96 96),Z2680,Z3897⟩,⟨(R u71 Z717 71),Z1827,Z2811,Z3978⟩,⟨(R Z1001 u92 92),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3211,(R Z4057 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u27 Z1348 27) u59 59),(R u121 Z2516 121),Z3756⟩,⟨Z473,(R u65 Z1682 65),Z2696,Z3920⟩,⟨(R u1 Z795 1),Z1884,Z2843,Z3998⟩,⟨(R Z1055 u69 69),(R (R Z2220 u105 105) u123 123),Z3295,Z4089⟩⟩,⟨⟨(R u70 Z278 70),(R Z1478 u125 125),Z2573,Z3816⟩,⟨(R Z577 u92 92),Z1741,(R Z2750 u125 125),Z3938⟩,⟨Z872,(R Z1952 u110 110),(R (R Z2885 u52 52) u64 64),(R (R Z4016 u12 12) u26 26)⟩,⟨(R u70 Z1103 70),Z2276,Z3339,Z4119⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1529 u96 96),Z2623,Z3866⟩,⟨Z625,Z1778,Z2785,Z3960⟩,⟨(R u27 Z916 27),(R Z2062 u112 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4037 u20 20)⟩,⟨(R u71 Z1156 71),(R u48 (R u46 Z2345 46) 48),Z3445,(R Z4137 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4149,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1190,(R u48 Z2388 48),Z3575⟩,⟨(R u71 (R u70 Z342 70) 71),(R u32 (R u27 Z1535 27) 32),(R Z2642 u123 123),Z3876⟩,⟨(R u46 (R u6 Z648 6) 46),Z1794,Z2791,Z3967⟩,⟨(R Z945 u91 91),(R u57 Z2074 57),(R (R (R Z3100 u92 92) u122 122) u123 123),(R (R Z4043 u20 20) u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4165 u60 60),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1301,(R Z2431 u112 112),Z3707⟩,⟨Z451,(R u32 Z1589 32),Z2685,(R Z3905 u20 20)⟩,⟨(R u71 Z727 71),Z1839,Z2823,(R Z3983 u26 26)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z2191 u44 44) u59 59),(R (R Z3236 u59 59) u64 64),(R Z4062 u26 26)⟩⟩,⟨⟨Z189,Z1455,(R u121 Z2528 121),Z3763⟩,⟨Z507,Z1707,Z2729,Z3927⟩,⟨(R u65 Z826 65),Z1895,Z2849,(R Z4005 u53 53)⟩,⟨(R u6 Z1074 6),Z2253,(R (R Z3316 u96 96) u112 112),Z4107⟩⟩,⟨⟨(R u7 Z287 7),(R u32 Z1485 32),(R Z2588 u122 122),Z3828⟩,⟨Z596,Z1746,Z2765,(R Z3945 u20 20)⟩,⟨Z882,(R u71 Z1997 71),Z2892,(R Z4023 u12 12)⟩,⟨(R u7 Z1127 7),(R (R Z2326 u110 110) u125 125),Z3372,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4153 u53 53),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1210 u96 96),Z2394,Z3596⟩,⟨(R u1 Z370 1),(R u32 Z1544 32),(R Z2646 u123 123),Z3881⟩,⟨(R u70 Z667 70),Z1798,Z2796,Z3971⟩,⟨Z980,(R u57 Z2081 57),(R (R Z3104 u92 92) u122 122),(R Z4047 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1318 u92 92) u122 122),(R u48 (R u46 Z2439 46) 48),Z3713⟩,⟨Z460,(R (R u32 Z1611 32) u64 64),Z2689,Z3911⟩,⟨Z735,Z1848,Z2835,Z3991⟩,⟨Z1039,(R (R Z2195 u44 44) u59 59),Z3257,Z4081⟩⟩,⟨⟨(R u6 Z257 6),Z1462,Z2537,Z3780⟩,⟨(R Z525 u91 91),Z1724,Z2736,Z3931⟩,⟨(R u65 Z834 65),(R u46 (R u6 Z1925 6) 46),Z2855,(R Z4009 u60 60)⟩,⟨(R u70 Z1091 70),Z2263,Z3320,Z4111⟩⟩,⟨⟨(R u71 Z303 71),Z1513,(R Z2593 u122 122),Z3835⟩,⟨Z610,Z1754,(R Z2777 u53 53),Z3951⟩,⟨Z892,(R u71 Z2003 71),Z2906,(R Z4028 u12 12)⟩,⟨(R u71 Z1144 71),(R u48 (R u46 Z2331 46) 48),Z3378,(R Z4129 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4157,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1216,Z2420,Z3633⟩,⟨(R u65 Z402 65),Z1575,Z2677,Z3885⟩,⟨(R u7 Z697 7),(R (R Z1823 u44 44) u52 52),Z2802,Z3975⟩,⟨(R Z998 u92 92),Z2158,(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4053 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u28 (R u27 Z1328 27) 28),(R u57 Z2496 57),Z3721⟩,⟨Z469,(R u65 Z1673 65),Z2693,Z3917⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z1875 u5 5) u53 53),Z2839,Z3995⟩,⟨Z1048,Z2214,(R (R Z3263 u123 123) u125 125),Z4086⟩⟩,⟨⟨(R u70 Z274 70),Z1471,(R (R Z2565 u52 52) u58 58),Z3787⟩,⟨Z568,Z1731,Z2745,Z3935⟩,⟨Z845,(R u70 Z1944 70),(R (R Z2880 u52 52) u64 64),Z4013⟩,⟨(R u70 Z1099 70),(R Z2271 u112 112),Z3333,Z4116⟩⟩,⟨⟨(R u71 Z311 71),Z1525,(R (R Z2618 u52 52) u59 59),Z3841⟩,⟨Z618,Z1774,Z2782,Z3957⟩,⟨Z898,(R u48 Z2028 48),Z2911,(R (R Z4032 u20 20) u26 26)⟩,⟨(R u71 Z1152 71),(R u48 (R u46 Z2341 46) 48),Z3385,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4161 u53 53),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u121 Z1252 121),Z2425,Z3654⟩,⟨(R Z417 u105 105),(R (R Z1583 u91 91) u96 96),Z2681,Z3901⟩,⟨(R u71 Z720 71),Z1828,Z2812,(R Z3979 u12 12)⟩,⟨(R Z1002 u92 92),(R (R Z2167 u105 105) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z4058 u26 26) u53 53)⟩⟩,⟨⟨Z141,(R Z1450 u61 61),(R u121 Z2519 121),Z3758⟩,⟨Z474,(R u65 Z1685 65),Z2697,Z3921⟩,⟨(R u1 Z804 1),Z1886,Z2844,Z4001⟩,⟨Z1057,(R Z2221 u123 123),Z3301,Z4102⟩⟩,⟨⟨(R u70 Z279 70),(R Z1479 u125 125),Z2574,Z3817⟩,⟨(R Z578 u92 92),Z1742,(R Z2751 u125 125),Z3941⟩,⟨Z873,Z1958,Z2886,(R Z4018 u12 12)⟩,⟨Z1105,(R Z2302 u61 61),Z3341,(R Z4120 u60 60)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1530 u96 96),Z2624,Z3868⟩,⟨(R Z627 u69 69),Z1780,Z2786,Z3961⟩,⟨Z925,(R Z2063 u112 112),(R u121 Z2943 121),(R Z4038 u20 20)⟩,⟨Z1158,Z2382,Z3446,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4150 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1193,(R u48 Z2389 48),Z3591⟩,⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1538 32),Z2643,Z3877⟩,⟨(R u46 (R u6 Z653 6) 46),Z1795,Z2792,Z3968⟩,⟨(R Z948 u91 91),(R u57 Z2076 57),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4044 u20 20)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4166 u60 60),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1303,(R Z2432 u112 112),Z3708⟩,⟨Z454,(R u32 Z1595 32),Z2686,(R Z3906 u20 20)⟩,⟨(R u71 Z729 71),Z1841,Z2824,(R Z3984 u26 26)⟩,⟨Z1034,(R Z2192 u44 44),(R (R Z3237 u59 59) u61 61),Z4078⟩⟩,⟨⟨Z190,Z1457,(R u121 Z2529 121),Z3775⟩,⟨Z513,Z1715,Z2730,Z3928⟩,⟨(R u65 Z828 65),(R Z1900 u69 69),Z2850,(R Z4006 u53 53)⟩,⟨(R u6 Z1076 6),Z2257,Z3317,(R Z4108 u53 53)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1490,(R Z2589 u122 122),Z3829⟩,⟨Z599,Z1748,Z2766,(R Z3946 u20 20)⟩,⟨Z884,(R u71 Z1999 71),Z2896,(R Z4025 u12 12)⟩,⟨(R u7 Z1129 7),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3373,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4154,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1213 u96 96),Z2399,Z3613⟩,⟨(R u1 Z379 1),(R u27 Z1547 27),Z2674,Z3882⟩,⟨(R u70 Z670 70),Z1799,Z2797,Z3972⟩,⟨Z981,(R u57 Z2083 57),Z3158,(R Z4049 u26 26)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1319 u92 92) u122 122),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3716⟩,⟨Z463,(R u1 Z1644 1),Z2690,Z3912⟩,⟨Z739,Z1849,Z2836,Z3992⟩,⟨Z1041,(R Z2196 u59 59),(R (R Z3258 u123 123) u125 125),Z4083⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1465,Z2541,Z3782⟩,⟨(R Z526 u91 91),Z1725,Z2738,Z3932⟩,⟨(R u65 Z835 65),(R u70 Z1935 70),Z2856,(R Z4010 u60 60)⟩,⟨(R u70 Z1093 70),Z2264,Z3321,Z4112⟩⟩,⟨⟨(R u71 Z308 71),Z1514,Z2594,Z3837⟩,⟨Z612,Z1760,(R Z2778 u53 53),Z3952⟩,⟨Z894,(R u71 Z2004 71),Z2907,(R (R Z4029 u12 12) u60 60)⟩,⟨(R u71 Z1146 71),(R u48 (R u46 Z2332 46) 48),Z3380,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4158 u53 53),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 (R u27 Z1229 27) 57),Z2421,Z3644⟩,⟨(R u65 Z405 65),Z1576,Z2678,Z3886⟩,⟨(R u7 Z706 7),(R (R Z1824 u44 44) u52 52),Z2805,Z3976⟩,⟨(R Z999 u92 92),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z4054 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u28 (R u27 Z1330 27) 28),(R u57 Z2497 57),Z3722⟩,⟨Z471,(R u65 Z1676 65),Z2694,Z3918⟩,⟨(R (R Z790 u96 96) u112 112),Z1880,Z2840,Z3996⟩,⟨(R Z1051 u69 69),(R (R Z2217 u105 105) u123 123),Z3291,(R Z4087 u60 60)⟩⟩,⟨⟨(R u70 Z275 70),(R Z1476 u125 125),(R (R Z2567 u52 52) u58 58),Z3789⟩,⟨(R Z574 u92 92),Z1733,(R Z2747 u125 125),Z3936⟩,⟨Z852,(R u70 Z1947 70),(R (R Z2881 u52 52) u64 64),Z4014⟩,⟨(R u70 Z1100 70),(R Z2274 u112 112),Z3335,Z4117⟩⟩,⟨⟨(R u71 Z312 71),Z1526,(R (R Z2619 u52 52) u59 59),Z3854⟩,⟨Z619,Z1775,Z2783,Z3958⟩,⟨Z911,(R Z2059 u112 112),(R u57 Z2926 57),(R Z4034 u20 20)⟩,⟨(R u71 Z1153 71),(R u48 (R u46 Z2342 46) 48),Z3412,(R Z4135 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4162 u60 60),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u121 Z1260 121),Z2427,Z3656⟩,⟨Z421,(R Z1584 u96 96),Z2682,Z3902⟩,⟨(R u71 Z721 71),Z1829,Z2813,(R Z3980 u12 12)⟩,⟨(R Z1003 u92 92),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4059 u26 26)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R Z1451 u61 61),(R u121 Z2522 121),Z3760⟩,⟨(R u27 Z490 27),(R Z1687 u105 105),Z2698,Z3922⟩,⟨(R u1 Z811 1),Z1889,Z2845,Z4002⟩,⟨(R u6 Z1065 6),(R (R Z2222 u105 105) u123 123),(R (R Z3313 u96 96) u112 112),Z4103⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1480 u125 125),Z2579,Z3823⟩,⟨(R Z579 u92 92),Z1743,(R Z2752 u125 125),Z3942⟩,⟨Z875,(R u7 Z1976 7),Z2887,(R Z4020 u12 12)⟩,⟨Z1110,Z2317,Z3351,Z4121⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1531 u96 96),Z2626,Z3873⟩,⟨(R Z628 u69 69),Z1784,Z2787,Z3962⟩,⟨Z928,(R u57 Z2067 57),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z4039 u20 20)⟩,⟨Z1163,(R u48 Z2383 48),Z3488,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4151,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1196,(R u48 Z2390 48),Z3593⟩,⟨(R u71 (R u70 Z344 70) 71),(R u32 (R u27 Z1541 27) 32),(R Z2644 u123 123),Z3879⟩,⟨(R u70 Z661 70),Z1796,Z2793,(R Z3969 u53 53)⟩,⟨(R Z949 u91 91),(R u57 Z2078 57),(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R Z4045 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4167,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1312,(R Z2433 u112 112),Z3710⟩,⟨Z457,(R u32 (R u28 Z1599 28) 32),Z2687,(R Z3907 u26 26)⟩,⟨(R u71 Z730 71),Z1842,Z2833,Z3987⟩,⟨Z1035,(R (R Z2193 u44 44) u59 59),Z3245,Z4079⟩⟩,⟨⟨(R u6 Z255 6),Z1459,(R u121 Z2531 121),Z3776⟩,⟨(R Z521 u91 91),Z1721,Z2732,(R Z3929 u53 53)⟩,⟨(R u65 Z830 65),(R Z1901 u69 69),Z2853,Z4007⟩,⟨(R u70 Z1086 70),Z2258,Z3318,Z4109⟩⟩,⟨⟨(R u71 Z301 71),(R u32 Z1496 32),(R Z2591 u122 122),Z3830⟩,⟨(R Z602 u5 5),Z1751,Z2767,(R Z3947 u26 26)⟩,⟨Z886,(R u71 Z2000 71),Z2902,(R Z4026 u12 12)⟩,⟨(R u71 Z1139 71),(R (R Z2328 u105 105) u125 125),Z3375,(R Z4127 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4155 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1214 u96 96),Z2401,Z3619⟩,⟨(R u65 Z396 65),Z1549,Z2675,Z3883⟩,⟨(R u70 Z676 70),Z1800,Z2800,(R Z3973 u60 60)⟩,⟨Z990,Z2117,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4051 u26 26)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1320 u122 122),Z2488,Z3718⟩,⟨Z466,(R u1 Z1656 1),Z2691,Z3915⟩,⟨(R u48 (R u32 Z749 32) 48),Z1850,Z2837,Z3993⟩,⟨Z1043,Z2201,(R (R Z3259 u123 123) u125 125),Z4084⟩⟩,⟨⟨(R u70 Z272 70),Z1466,(R (R Z2562 u52 52) u58 58),Z3784⟩,⟨Z562,Z1727,Z2739,(R Z3933 u60 60)⟩,⟨(R u65 Z837 65),(R u70 Z1938 70),Z2857,Z4011⟩,⟨(R u70 Z1095 70),Z2265,Z3327,Z4113⟩⟩,⟨⟨(R u71 Z309 71),Z1516,(R (R Z2615 u52 52) u59 59),Z3839⟩,⟨Z613,Z1763,Z2780,Z3955⟩,⟨Z895,Z2005,Z2908,(R Z4030 u12 12)⟩,⟨(R u71 Z1148 71),(R u48 (R u46 Z2333 46) 48),Z3382,Z4131⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4159 u53 53) u60 60),Z35,Z35⟩,(R u121 Z1249 121),Z2422,Z3652⟩,⟨(R u65 Z408 65),(R (R Z1581 u91 91) u96 96),Z2679,Z3896⟩,⟨(R u71 Z714 71),(R (R Z1825 u44 44) u52 52),Z2806,Z3977⟩,⟨Z1000,(R (R Z2165 u105 105) u110 110),(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z4056 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u27 Z1333 27),(R u57 Z2503 57),Z3735⟩,⟨Z472,(R u65 Z1679 65),Z2695,Z3919⟩,⟨(R (R Z791 u96 96) u112 112),Z1883,Z2841,Z3997⟩,⟨(R Z1053 u69 69),(R (R Z2219 u105 105) u123 123),Z3292,Z4088⟩⟩,⟨⟨(R u70 Z277 70),(R Z1477 u125 125),Z2570,Z3791⟩,⟨Z575,Z1736,(R Z2748 u125 125),Z3937⟩,⟨(R (R Z866 u20 20) u26 26),(R u70 Z1950 70),(R (R Z2884 u52 52) u64 64),(R (R Z4015 u12 12) u20 20)⟩,⟨(R u70 Z1102 70),(R Z2275 u112 112),Z3337,(R Z4118 u53 53)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1528 u96 96),Z2621,Z3861⟩,⟨Z622,Z1777,Z2784,Z3959⟩,⟨(R u27 Z913 27),(R Z2061 u112 112),(R u57 Z2928 57),(R Z4036 u20 20)⟩,⟨(R u71 Z1155 71),(R u48 (R u46 Z2343 46) 48),Z3441,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4163,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u121 Z1261 121),(R Z2429 u112 112),Z3658⟩,⟨(R (R Z442 u12 12) u26 26),(R (R Z1585 u91 91) u96 96),Z2683,(R Z3903 u12 12)⟩,⟨(R u71 Z723 71),Z1833,Z2814,(R Z3981 u20 20)⟩,⟨Z1004,Z2170,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z4060 u26 26) u60 60)⟩⟩,⟨⟨Z187,(R Z1452 u61 61),(R u121 Z2523 121),Z3761⟩,⟨(R u27 Z493 27),Z1693,Z2699,Z3925⟩,⟨(R u65 Z821 65),Z1890,Z2846,Z4003⟩,⟨(R u6 Z1067 6),Z2251,(R (R Z3314 u96 96) u112 112),Z4104⟩⟩,⟨⟨(R u7 Z285 7),Z1481,Z2583,Z3826⟩,⟨Z580,Z1744,Z2753,(R Z3943 u12 12)⟩,⟨Z878,(R u71 Z1988 71),Z2890,(R Z4021 u12 12)⟩,⟨(R u7 Z1118 7),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3352,Z4122⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1533 u96 96),Z2630,Z3874⟩,⟨(R Z631 u69 69),Z1786,Z2788,Z3965⟩,⟨Z931,(R u57 Z2070 57),Z3095,(R Z4041 u20 20)⟩,⟨(R u32 Z1172 32),(R u48 Z2385 48),Z3495,Z4147⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
