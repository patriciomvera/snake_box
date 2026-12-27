import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419314385) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 3506547) (lf 12013838499) (lf 12013838499)) (lf 11658617006051033448476) (lf 122610379350171)) (node (node (lf 385031) (lf 141304358904033) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 11275395112) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 140202699579551)) (node (node (lf 1237015) (lf 3522847) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 123155503644696) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 1612349146651181094)) (node (node (lf 2214830107) (lf 3539273) (lf 2214830107) (lf 2214830107)) (node (lf 12819259543) (lf 126458199326806) (lf 12819259543) (lf 12819259543)) (lf 1080978823360118928) (lf 139104127639725))) (node (node (node (lf 1597603) (lf 141303956185273) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 3441023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971869) (lf 68725718556701)) (node (node (lf 1187857) (lf 3195139) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 15436144742) (lf 129204361715875) (lf 129204361715875)) (lf 46734412128323) (lf 1585320401323032608)) (node (node (lf 7895918115861830975622) (lf 3506473) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686313) (lf 131952670539816) (lf 11879686313) (lf 11879686313)) (lf 7315628109) (lf 1071983720075411622)) (node (node (lf 12684894365) (lf 3473749) (lf 12684894365) (lf 12684894365)) (node (lf 1515689) (lf 16644833376) (lf 1515689) (lf 1515689)) (lf 1531274456545771540) (lf 69826572574799))) (node (node (node (lf 1122439) (lf 141304224653533) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 12080021509) (lf 127004935774371) (lf 127004935774371)) (lf 12819325103) (lf 139103322218701)) (node (node (lf 5570256915) (lf 3244301) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 12080783412) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 9445746397716005191840)) (node (node (lf 88520954929301) (lf 3522869) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466531) (lf 12482838586) (lf 1466531) (lf 1466531)) (lf 7449747535) (lf 13355929156955920744490)) (node (node (lf 86441664369572614550798358) (lf 3473761) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638710399019) (lf 17047683198) (lf 34638710399019) (lf 34638710399019)) (lf 52232641372183) (lf 140203907735727))) (node (node (node (lf 630829) (lf 141304358887647) (lf 630829) (lf 630829)) (node (lf 89462576903014139050622984) (lf 15704342533) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12685090993) (lf 12913153249393488019486)) (node (node (lf 46732801155093) (lf 3211543) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 15704662122) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 15504007331)) (node (node (lf 32437539397651) (lf 3547567) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363446580124630417428) (lf 15704342600) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8781650092566125297862) (lf 8389501035)) (node (node (lf 10805829785) (lf 3391851) (lf 10805829785) (lf 10805829785)) (lf 105015911276699) (lf 136903762043093) (lf 62129856716849)))) (node (node (node (node (lf 548871) (lf 9445818464107210014896) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 3187075) (lf 15235080355) (lf 15235080355)) (lf 16980091067) (lf 999920078253801626)) (node (node (lf 647215) (lf 141304224751841) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 12483354682) (lf 32438613270563) (lf 32438613270563)) (lf 97322144410151951708749891) (lf 9371954918371161129118)) (node (node (lf 10256524826167014998022) (lf 3293473) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695688749) (lf 16644243480) (lf 62125695688749) (lf 62125695688749)) (lf 129207314768067) (lf 131407277777123)) (node (node (lf 2214830101) (lf 3293515) (lf 2214830101) (lf 2214830101)) (node (lf 104465954128022) (lf 138552827412566) (lf 104465954128022) (lf 104465954128022)) (lf 5839167571) (lf 1135039063399415980))) (node (node (node (lf 172037) (lf 140754200363192) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 57349) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 123709890978005)) (node (node (lf 663569) (lf 3326211) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 16107233392) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5167980613) (lf 141302345490649)) (node (node (lf 31337759301653) (lf 3244331) (lf 31337759301653) (lf 31337759301653)) (node (lf 8855234388183685070992) (lf 102266661453876) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480331) (lf 136905372803241)) (node (node (lf 14832607389) (lf 3408215) (lf 14832607389) (lf 14832607389)) (node (lf 16711622825) (lf 131956831289446) (lf 16711622825) (lf 16711622825)) (lf 121510599237829) (lf 69826438324271))) (node (node (node (lf 1122313) (lf 140754468831420) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 589829) (lf 11745419427) (lf 11745419427)) (lf 140200551866527) (lf 8265136760400524181660)) (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 1187912) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 1859683)) (node (node (lf 119307280507017) (lf 3277113) (lf 119307280507017) (lf 119307280507017)) (node (lf 1482805) (lf 123157785346106) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 131407411962059)) (node (node (lf 14966595743) (lf 3391845) (lf 14966595743) (lf 14966595743)) (lf 34638576115755) (lf 1540278906820018198) (lf 140203773485263))) (node (node (node (lf 1679505) (lf 140754603065534) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218145800) (lf 2031621) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 17248526513) (lf 123710025195679)) (node (node (lf 99516071190675) (lf 3408153) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 2031761) (lf 7449468971) (lf 7449468971)) (lf 1477220814650114056) (lf 7315677253)) (node (node (lf 120407194837147) (lf 3178821) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447573) (lf 17046683720) (lf 103916265447573) (lf 103916265447573)) (lf 62128917192783) (lf 68726792478765)) (node (node (lf 15100813469) (lf 3285391) (lf 15100813469) (lf 15100813469)) (lf 855787295844221082) (lf 136903762043033) (lf 13577312605488510795824)))) (node (node (node (node (lf 1204357) (lf 9445818463007429755056) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 122060489179290)) (node (node (lf 1695889) (lf 17249050849) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 14228185172) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624729795) (lf 53332690051153)) (node (node (lf 118207768879251) (lf 3162407) (lf 118207768879251) (lf 118207768879251)) (node (lf 11216124826914795126800) (lf 102265856147496) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5436448843) (lf 131407277777063)) (node (node (lf 6241361941) (lf 3342673) (lf 6241361941) (lf 6241361941)) (node (lf 1515577) (lf 15705260138) (lf 1515577) (lf 1515577)) (lf 5839151123) (lf 1957999))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 139269) (lf 1368103) (lf 1368103)) (lf 12819325103) (lf 121510733455565)) (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 16912539772) (lf 3288703019) (lf 3288703019)) (lf 117111747289283) (lf 123709890961617)) (node (node (lf 18143619751945) (lf 3178801) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 14631206964) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 136355549880488)) (node (node (lf 4228128799) (lf 3195229) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 131957099724906) (lf 16711622837) (lf 16711622837)) (lf 120960776315076) (lf 132507192090855))) (node (node (node (lf 684626317392527492) (lf 1153060608667254972) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486285992611741450374) (lf 14362001413) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819341489) (lf 1826911)) (node (node (lf 801725406134829203) (lf 3293455) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906250925) (lf 14362484822) (lf 15906250925) (lf 15906250925)) (lf 118211393151171) (lf 811043)) (node (node (lf 119307817394313) (lf 3440955) (lf 119307817394313) (lf 119307817394313)) (node (lf 33538661834789) (lf 16644522042) (lf 33538661834789) (lf 33538661834789)) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 3539301) (lf 12819095703) (lf 12819095703)) (lf 11584834534455803985946) (lf 119311441649815) (lf 9372026984762366017742))) (node (node (node (lf 1417373) (lf 140203706269886) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 17046683653) (lf 128105521160359) (lf 128105521160359)) (lf 1153025970829459616) (lf 140202833862863)) (node (node (lf 99516339658901) (lf 3522841) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 17046839422) (lf 11879702699) (lf 11879702699)) (lf 58829040083011) (lf 195720318304324)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571348) (lf 126458065109076) (lf 846777897163571348) (lf 846777897163571348)) (lf 62128917192777) (lf 68727060930637)) (node (node (lf 2617548835) (lf 3441009) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 136904298930329) (lf 132507192107241)))) (node (node (node (node (lf 1335431) (lf 203416228479026) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 3539325) (lf 29140078370853) (lf 29140078370853)) (lf 16980091061) (lf 53332555767837)) (node (node (lf 1433759) (lf 17248952545) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 1785991) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 1585320401457348688)) (node (node (lf 10671546515) (lf 3375401) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849709) (lf 14631108648) (lf 132503030849709) (lf 132503030849709)) (lf 6241787981) (lf 1071984270166999238)) (node (node (lf 10537361557) (lf 3342675) (lf 10537361557) (lf 10537361557)) (node (lf 1515701) (lf 17047437438) (lf 1515701) (lf 1515701)) (lf 51132995624981) (lf 62129856929839))) (node (node (node (lf 73735) (lf 208915598639164) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 10200743941) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1564831) (lf 139103053766813)) (node (node (lf 3422724115) (lf 3178761) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 10201735192) (lf 4094042157) (lf 4094042157)) (lf 116561924366468) (lf 141302345474209)) (node (node (lf 10330428900450345598996) (lf 3391797) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550840499) (lf 131953475846196) (lf 12550840499) (lf 12550840499)) (lf 1695823) (lf 59930564976683)) (node (node (lf 6375596059) (lf 3342687) (lf 6375596059) (lf 6375596059)) (node (lf 16711622825) (lf 16644964464) (lf 16711622825) (lf 16711622825)) (lf 990910679573102740) (lf 140203907735783))) (node (node (node (lf 630801) (lf 210015244632126) (lf 630801) (lf 630801)) (node (lf 31338833174537) (lf 15033171973) (lf 31338833174537) (lf 31338833174537)) (lf 17248542905) (lf 69825498701903)) (node (node (lf 46730922074131) (lf 3195157) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488486564) (lf 15033573472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 963883583311200390) (lf 7181459523)) (node (node (lf 7969822190145161576584) (lf 3162431) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286613) (lf 14362001480) (lf 33538930286613) (lf 33538930286613)) (lf 16040714443) (lf 7584194667)) (node (node (lf 53328528793625) (lf 3457383) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648939) (lf 118761685827734) (lf 9372026984762097385646))) (node (node (node (lf 253969) (lf 17249067261) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 1187975) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 122610245099679)) (node (node (lf 6641530511650192507012) (lf 3277083) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 10201137176) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 195720318058532)) (node (node (lf 837756402579759250) (lf 3408201) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416606375) (lf 138552693194836) (lf 12416606375) (lf 12416606375)) (lf 132505178595533) (lf 139104396091627)) (node (node (lf 6644129827) (lf 3359091) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 1117012018962530456) (lf 132507191877809))))) (node (node (node (node (node (lf 286725) (lf 141303419314353) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 3539315) (lf 15235063971) (lf 15235063971)) (lf 12685107381) (lf 121510733373595)) (node (node (lf 647175) (lf 17249067249) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 12080021511) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 9371954918371161194702)) (node (node (lf 47830433718291) (lf 3178785) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 126454038577176) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 1612345298024710182)) (node (node (lf 1946378261) (lf 3162443) (lf 1946378261) (lf 1946378261)) (node (lf 12013854871) (lf 128657222615126) (lf 12013854871) (lf 12013854871)) (lf 8855446076609906966672) (lf 139104396091597))) (node (node (node (lf 873787397950718084) (lf 141303956054201) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 3473791) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 12839366271999003951132)) (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 15704342535) (lf 129205167055019) (lf 129205167055019)) (lf 5167947843) (lf 123710025212121)) (node (node (lf 1253401) (lf 3522857) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 16644374568) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 14832378013) (lf 3490133) (lf 14832378013) (lf 14832378013)) (node (lf 1515673) (lf 138553498501216) (lf 1515673) (lf 1515673)) (lf 1531270608053633044) (lf 69826572574767))) (node (node (node (lf 1237127) (lf 141304224522429) (lf 1237127) (lf 1237127)) (node (lf 11745435815) (lf 12080685108) (lf 11745435815) (lf 11745435815)) (lf 12819325087) (lf 139103322218653)) (node (node (lf 82814444134824463330082835) (lf 3260685) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 90673421238059478307651620) (lf 12482723857) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630151028807) (lf 9445746397716005126304)) (node (node (lf 101715094462613) (lf 3178809) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466515) (lf 116560715481146) (lf 1466515) (lf 1466515)) (lf 5302214727) (lf 131407546245347)) (node (node (lf 10805829787) (lf 3490145) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399003) (lf 139654889193596) (lf 34638710399003) (lf 34638710399003)) (lf 1540282755446358086) (lf 140203773485287))) (node (node (node (lf 9887797121271134814212) (lf 141304358887615) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218145828) (lf 15704563818) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12685090977) (lf 123710025195735)) (node (node (lf 46732801187861) (lf 3227927) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 16107044881) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 15772442819)) (node (node (lf 10404224882845128286226) (lf 3359043) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464594523139899412) (lf 16107044936) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 7315742797)) (node (node (lf 123705863954585) (lf 3441003) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 119311441764505) (lf 62129722499121)))) (node (node (node (node (lf 286739) (lf 8892402629997261095088) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 3219847) (lf 12013887651) (lf 12013887651)) (lf 103916399665325) (lf 122060556427418)) (node (node (lf 9961593105864873607174) (lf 17249050873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 589831) (lf 58827831877675) (lf 58827831877675)) (lf 13356277955) (lf 9371954918370892693662)) (node (node (lf 10256777027746147745798) (lf 3424547) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 62125695688745) (lf 138548666662936) (lf 62125695688745) (lf 62125695688745)) (lf 981897982156300482) (lf 128108608643271)) (node (node (lf 4093911069) (lf 3342667) (lf 4093911069) (lf 4093911069)) (node (lf 101167016493206) (lf 139652339056726) (lf 101167016493206) (lf 101167016493206)) (lf 5704933443) (lf 1080994218401956012))) (node (node (node (lf 303109) (lf 140754200232120) (lf 303109) (lf 303109)) (node (lf 774711505958748292) (lf 1105925) (lf 774711505958748292) (lf 774711505958748292)) (lf 1432179320012783646) (lf 123709890977997)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 2031623) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5704851525) (lf 123710025179297)) (node (node (lf 18143619768329) (lf 3260715) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 12080185396) (lf 1466419) (lf 1466419)) (lf 14027432133) (lf 136355549880550)) (node (node (lf 1302559) (lf 3424599) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 16644882534) (lf 16711622809) (lf 16711622809)) (lf 121510599237781) (lf 69826438291535))) (node (node (node (lf 40134926082057) (lf 140754468700348) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 1089608) (lf 127005338427555) (lf 127005338427555)) (lf 17114325167) (lf 9298167940976811278492)) (node (node (lf 10403111059) (lf 3211535) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 14227767313) (lf 15906218155) (lf 15906218155)) (lf 98530627489893313900199942) (lf 843875)) (node (node (lf 119309428007063) (lf 3309881) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538930286643) (lf 126456320278586) (lf 33538930286643) (lf 33538930286643)) (lf 7449862223) (lf 129207851638955)) (node (node (lf 10671579287) (lf 3424613) (lf 10671579287) (lf 10671579287)) (lf 34638576050203) (lf 1540282755446259734) (lf 140203773485231))) (node (node (node (lf 1286277) (lf 140754602934462) (lf 1286277) (lf 1286277)) (node (lf 10920724719606218129416) (lf 2031749) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 17248526497) (lf 123710025162959)) (node (node (lf 117108257235091) (lf 3424537) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 16912449553) (lf 4228243495) (lf 4228243495)) (lf 1477224663142154248) (lf 7315677221)) (node (node (lf 102814874558611) (lf 3195205) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973625493) (lf 117661971955796) (lf 101716973625493) (lf 101716973625493)) (lf 53331750395977) (lf 8389533805)) (node (node (lf 15100813465) (lf 3309935) (lf 15100813465) (lf 15100813465)) (lf 855787295844155546) (lf 136904298930389) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335429) (lf 811091) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3441021) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 1810525)) (node (node (lf 1302663) (lf 141303956250849) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 14362001415) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235342531) (lf 53332690051105)) (node (node (lf 10671562903) (lf 3211559) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914660876304) (lf 11274879016) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 5167996997) (lf 128108608413863)) (node (node (lf 6241624093) (lf 3162451) (lf 6241624093) (lf 6241624093)) (node (lf 31339638497305) (lf 16107913328) (lf 31339638497305) (lf 31339638497305)) (lf 12470386349580669698066) (lf 62129856929895))) (node (node (node (lf 1351813) (lf 68726792364093) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 1187845) (lf 56627600613411) (lf 56627600613411)) (lf 12819325087) (lf 139103053766869)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 17046683655) (lf 3020251173) (lf 3020251173)) (lf 112163408068740) (lf 141302345474265)) (node (node (lf 31338296188949) (lf 3211569) (lf 31338296188949) (lf 31338296188949)) (node (lf 3959840803) (lf 123157382692916) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 1925227)) (node (node (lf 6375612447) (lf 3277149) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280873) (lf 16644915306) (lf 136901614280873) (lf 136901614280873)) (lf 120960776315028) (lf 140203907735787))) (node (node (node (lf 756683911430455428) (lf 2089087) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 14362386518) (lf 1384489) (lf 1384489)) (lf 12819341473) (lf 53332690001999)) (node (node (lf 1220629) (lf 3326223) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 1785873) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 6789122479188201341064) (lf 3506491) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834773) (lf 138550948364346) (lf 33538661834773) (lf 33538661834773)) (lf 16040730831) (lf 1062978719843958954)) (node (node (lf 14966579351) (lf 3359079) (lf 14966579351) (lf 14966579351)) (lf 11584825526706189451290) (lf 122609976533143) (lf 9372026984762366017710))) (node (node (node (lf 1679517) (lf 141304359002361) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 17046741118) (lf 128104984289445) (lf 128104984289445)) (lf 1153025970829394080) (lf 140202833862815)) (node (node (lf 117108525703317) (lf 3162395) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 92369177608216) (lf 11879702695) (lf 11879702695)) (lf 1486230763086635074) (lf 195720318304292)) (node (node (lf 120407194820755) (lf 3227975) (lf 120407194820755) (lf 120407194820755)) (node (lf 828761849185206420) (lf 128657088397396) (lf 828761849185206420) (lf 828761849185206420)) (lf 101553310987325458780586000) (lf 68727060930605)) (node (node (lf 2885984291) (lf 3457393) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 1117015867454570708) (lf 141303419363561)))) (node (node (node (node (lf 1597575) (lf 1859763) (lf 1597575) (lf 1597575)) (node (lf 3020234789) (lf 3359103) (lf 3020234789) (lf 3020234789)) (lf 16980091053) (lf 68725987057741)) (node (node (lf 1695903) (lf 9482770506747171700960) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 15033171975) (lf 129204227498147) (lf 129204227498147)) (lf 42336097181763) (lf 1585320401457348640)) (node (node (lf 118208171532435) (lf 3408169) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702697) (lf 123156577386536) (lf 11879702697) (lf 11879702697)) (lf 7315529805) (lf 1071984270166999206)) (node (node (lf 12684861595) (lf 3375445) (lf 12684861595) (lf 12684861595)) (node (lf 12416622761) (lf 126458870415456) (lf 12416622761) (lf 12416622761)) (lf 46734814781461) (lf 69826572574823))) (node (node (node (lf 188423) (lf 1711436585126035516) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 10201636888) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 2089151) (lf 123709890928845)) (node (node (lf 5570207763) (lf 3293449) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 11274616849) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 123709622460577)) (node (node (lf 10330428896601853558792) (lf 3424565) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12148170915) (lf 16644472884) (lf 12148170915) (lf 12148170915)) (lf 5436465227) (lf 61030076801067)) (node (node (lf 4228112407) (lf 3375457) (lf 4228112407) (lf 4228112407)) (node (lf 16711622809) (lf 138554572243056) (lf 16711622809) (lf 16711622809)) (lf 1761367) (lf 132507192058063))) (node (node (node (lf 237573) (lf 210015244501054) (lf 237573) (lf 237573)) (node (lf 31339370061861) (lf 15033475168) (lf 31339370061861) (lf 31339370061861)) (lf 12819243169) (lf 69825498701855)) (node (node (lf 46732801122323) (lf 3227925) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 15435874321) (lf 1433647) (lf 1433647)) (lf 1035941177349128326) (lf 7181459491)) (node (node (lf 7969822190145161560200) (lf 3277119) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638464533) (lf 1785928) (lf 31339638464533) (lf 31339638464533)) (lf 14966972615) (lf 68727060930667)) (node (node (lf 53328528777241) (lf 3506535) (lf 53328528777241) (lf 53328528777241)) (lf 103916399648923) (lf 999917878962077846) (lf 9372022478413690945710))) (node (node (node (lf 385041) (lf 141304358969585) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 10200743943) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 7822122132367603810436) (lf 3440925) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 116558433779736) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 1892455)) (node (node (lf 981871590655615122) (lf 3424585) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416606359) (lf 139652204838996) (lf 12416606359) (lf 12416606359)) (lf 132506252353743) (lf 132507057873101)) (node (node (lf 87650737709102135901454371) (lf 3391859) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860061) (lf 1117015867454570648) (lf 141303419347177))))) (node (node (node (node (node (lf 155655) (lf 132506789224625) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (lf 12685107373) (lf 122610245001371)) (node (node (lf 385055) (lf 17249067233) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 12080701492) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 8265145767599913156766)) (node (node (lf 47830836387863) (lf 3211553) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 128653061865496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 1612349146650951718)) (node (node (lf 4093878299) (lf 3195211) (lf 4093878299) (lf 4093878299)) (node (lf 12819161239) (lf 131955757547606) (lf 12819161239) (lf 12819161239)) (lf 1080987069898670224) (lf 139104396091565))) (node (node (node (lf 1089541) (lf 136904835801273) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 3506559) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 12839492374438441746460)) (node (node (lf 270353) (lf 3227907) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 15704580202) (lf 129205167022243) (lf 129205167022243)) (lf 5704818755) (lf 141302345490653)) (node (node (lf 18143619768341) (lf 3162411) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686381) (lf 138549740404776) (lf 16174686381) (lf 16174686381)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 12684861589) (lf 3539285) (lf 12684861589) (lf 12684861589)) (node (lf 2039993) (lf 139653010145376) (lf 2039993) (lf 2039993)) (lf 12544200348022960848916) (lf 69826438324327))) (node (node (node (lf 1368199) (lf 139104127525053) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 12482723845) (lf 127005338443943) (lf 127005338443943)) (lf 17114325179) (lf 139103053717709)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 12483436602) (lf 11879686315) (lf 11879686315)) (lf 56630687899719) (lf 9445746397715736690848)) (node (node (lf 119307280507029) (lf 3211577) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824099) (lf 117660227125306) (lf 12550824099) (lf 12550824099)) (lf 6375989323) (lf 131407546245323)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (lf 33539064487979) (lf 12617996332616565440534) (lf 131407411994831))) (node (node (node (lf 1286289) (lf 141304358756543) (lf 1286289) (lf 1286289)) (node (lf 10920688686960707141640) (lf 16107044869) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17248526521) (lf 123710025195727)) (node (node (lf 83418980732527781374738436) (lf 3277079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 16107315312) (lf 3154468903) (lf 3154468903)) (lf 1477224663142154308) (lf 15772442787)) (node (node (lf 1270031589472165906) (lf 3391811) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11363464596172608667668) (lf 2031688) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 53331750412361) (lf 7315742765)) (node (node (lf 15100813471) (lf 3457387) (lf 15100813471) (lf 15100813471)) (lf 102816351084699) (lf 136904298930391) (lf 1657386792662171728)))) (node (node (node (node (lf 548899) (lf 9445818464107209818288) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 3375485) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 999920078253801626)) (node (node (lf 1302673) (lf 141304224686305) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 1105992) (lf 58827831894059) (lf 58827831894059)) (lf 13624713411) (lf 9371950412022486253726)) (node (node (lf 10256777031044682629126) (lf 3178789) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62125695672361) (lf 139648178307096) (lf 62125695672361) (lf 62125695672361)) (lf 1053955576194228418) (lf 128108608643239)) (node (node (lf 6241394717) (lf 3178833) (lf 6241394717) (lf 6241394717)) (node (lf 104465954029718) (lf 15034171488) (lf 104465954029718) (lf 104465954029718)) (lf 5704933395) (lf 1135037413930401964))) (node (node (node (lf 565253) (lf 136904768684216) (lf 565253) (lf 565253)) (node (lf 810740302977712260) (lf 1089543) (lf 810740302977712260) (lf 810740302977712260)) (lf 1432213954964602910) (lf 139103322218715)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 2031751) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5704884293) (lf 123710025113761)) (node (node (lf 31338296188951) (lf 3309867) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959857203) (lf 116560312827956) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 131957033582760)) (node (node (lf 2214846491) (lf 3473751) (lf 2214846491) (lf 2214846491)) (node (lf 12416622761) (lf 138553901154406) (lf 12416622761) (lf 12416622761)) (lf 119311307415701) (lf 69826438291503))) (node (node (node (lf 79790579942186610048679940) (lf 1153060608667254972) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503515811) (lf 14227767301) (lf 15503515811) (lf 15503515811)) (lf 17114325151) (lf 9298154428528259072156)) (node (node (lf 12013723795) (lf 3244303) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 14228267092) (lf 11879686309) (lf 11879686309)) (lf 98531217785703672605851654) (lf 876643)) (node (node (lf 119307817394325) (lf 3359035) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638579237) (lf 128655343566906) (lf 31339638579237) (lf 31339638579237)) (lf 14027448523) (lf 1071986469458690250)) (node (node (lf 12819095707) (lf 3457381) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051498) (lf 122610110881991) (lf 140203773452495))) (node (node (node (lf 1417349) (lf 1153061708313116862) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 16912449541) (lf 128104447402149) (lf 128104447402149)) (lf 855787295642878112) (lf 140202833862871)) (node (node (lf 99516339626131) (lf 3473689) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 16912621692) (lf 7449468967) (lf 7449468967)) (lf 1477224663142137864) (lf 6644342821)) (node (node (lf 120407060603027) (lf 3227973) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 14631469140) (lf 103915996881045) (lf 103915996881045)) (lf 62127843418185) (lf 7584194637)) (node (node (lf 8264866511433774596240) (lf 3375473) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 846779546229620890) (lf 123709622493337) (lf 1657386792661942320)))) (node (node (node (node (lf 1597573) (lf 811059) (lf 1597573) (lf 1597573)) (node (lf 2751766563) (lf 3473789) (lf 2751766563) (lf 2751766563)) (lf 12685058221) (lf 53332555767885)) (node (node (lf 1433735) (lf 17249018097) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 14362402902) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 53332689952801)) (node (node (lf 118208171548823) (lf 3227943) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 116559507521576) (lf 97318524526761) (lf 97318524526761)) (lf 6241755211) (lf 131407143526599)) (node (node (lf 85837127663781805736280084) (lf 3227987) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 171527639564312) (lf 2031834) (lf 171527639564312) (lf 171527639564312)) (lf 1744981) (lf 69826572574827))) (node (node (node (lf 1613957) (lf 208915598770268) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 1089553) (lf 56628003282983) (lf 56628003282983)) (lf 17114325179) (lf 121510733455517)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 17046757502) (lf 7315234859) (lf 7315234859)) (lf 116561454579844) (lf 123709890961569)) (node (node (lf 31338296188937) (lf 3309873) (lf 31338296188937) (lf 31338296188937)) (node (lf 3959840787) (lf 126455917625396) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 61030211084331)) (node (node (lf 2080595991) (lf 3277151) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280857) (lf 138554169589866) (lf 136901614280857) (lf 136901614280857)) (lf 118761551593620) (lf 132507192090831))) (node (node (node (lf 237585) (lf 69826438225983) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 1785861) (lf 26940786663461) (lf 26940786663461)) (lf 17248542909) (lf 69825498701911)) (node (node (lf 15944596496403) (lf 3424531) (lf 15944596496403) (lf 15944596496403)) (node (lf 15906218149) (lf 1786001) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 6913024067)) (node (node (lf 7969822190145161576596) (lf 3522875) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 139650460008506) (lf 29140480991253) (lf 29140480991253)) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (lf 11584834533905444192282) (lf 122060287959238) (lf 8855513644349823500462))) (node (node (node (lf 1679533) (lf 141304359002353) (lf 1679533) (lf 1679533)) (node (lf 128104447385737) (lf 1187847) (lf 128104447385737) (lf 128104447385737)) (lf 1153025970560958624) (lf 122610245099727)) (node (node (lf 117110136316053) (lf 3195163) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 98966247473176) (lf 12819243183) (lf 12819243183)) (lf 1486246156383649867) (lf 195719646969892)) (node (node (lf 120409073901723) (lf 3342663) (lf 120409073901723) (lf 120409073901723)) (node (lf 846776247694688404) (lf 131955623329876) (lf 846776247694688404) (lf 846776247694688404)) (lf 101553901283135817486237712) (lf 8389501005)) (node (node (lf 2886000675) (lf 3482023) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 1008925627905638552) (lf 132507192074449)))) (node (node (node (node (lf 1335443) (lf 1851570) (lf 1335443) (lf 1335443)) (node (lf 3557105701) (lf 3383707) (lf 3557105701) (lf 3557105701)) (lf 16980091037) (lf 68725987057693)) (node (node (lf 1695919) (lf 3162371) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 15033491552) (lf 129205167038635) (lf 129205167038635)) (lf 46734143692867) (lf 12986944728738600452128)) (node (node (lf 14429642899) (lf 3424553) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 126455112319016) (lf 132503030849705) (lf 132503030849705)) (lf 6241755205) (lf 1044962122311188646)) (node (node (lf 14832345243) (lf 3391829) (lf 14832345243) (lf 14832345243)) (node (lf 12416622745) (lf 128657893703776) (lf 12416622745) (lf 12416622745)) (lf 51132995510293) (lf 62129856897103))) (node (node (node (lf 319495) (lf 1711436585126035516) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 11274616837) (lf 96218610196643) (lf 96218610196643)) (lf 17114325167) (lf 139103322218709)) (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 11275477032) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 9445746397716005191888)) (node (node (lf 10330428900450345598984) (lf 3473717) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (lf 5436465223) (lf 13355938164705535475786)) (node (node (lf 6375596055) (lf 3408225) (lf 6375596055) (lf 6375596055)) (node (lf 136901614182553) (lf 139654083887216) (lf 136901614182553) (lf 136901614182553)) (lf 52232641470535) (lf 132507192058031))) (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 15435874309) (lf 26940786647049) (lf 26940786647049)) (lf 17248542897) (lf 69825364418639)) (node (node (lf 29139004497941) (lf 3277077) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 15436226662) (lf 3288719403) (lf 3288719403)) (lf 1035945575395639430) (lf 15772475619)) (node (node (lf 1269787) (lf 3309887) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 15033172040) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714439) (lf 62129722712141)) (node (node (lf 10625473221738958618640) (lf 3539303) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399583387) (lf 122060220711062) (lf 1974385))) (node (node (node (lf 647185) (lf 141304358969569) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 10201653272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 7822230220957683957892) (lf 3490077) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 117657945423896) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 981886983952629915) (lf 3457353) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416508055) (lf 14631485526) (lf 12416508055) (lf 12416508055)) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 11208532131) (lf 3424627) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 1117015867454554264) (lf 132507057856721))))) (node (node (node (node (node (lf 286727) (lf 9445818464107210014928) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 3449251) (lf 12013854883) (lf 12013854883)) (lf 12685107357) (lf 122060556427466)) (node (node (lf 647199) (lf 141304224751857) (lf 647199) (lf 647199)) (node (lf 32438747504683) (lf 12482723847) (lf 32438747504683) (lf 32438747504683)) (lf 6644359235) (lf 9371954918371161194654)) (node (node (lf 47830836371475) (lf 3277089) (lf 47830836371475) (lf 47830836371475)) (node (lf 1450033) (lf 131951596797976) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 13208364209366475784230)) (node (node (lf 6241361947) (lf 3244363) (lf 6241361947) (lf 6241361947)) (node (lf 104465954128038) (lf 16644751446) (lf 104465954128038) (lf 104465954128038)) (lf 1080987069898653840) (lf 1135039063399416012))) (node (node (node (lf 73733) (lf 140754200363224) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 3539327) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 12839492372788570325020)) (node (node (lf 401425) (lf 3285391) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 16107044871) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412161093) (lf 123710025179345)) (node (node (lf 13745439023113) (lf 3195179) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686377) (lf 139649252048936) (lf 16174686377) (lf 16174686377)) (lf 14832738507) (lf 136904835915945)) (node (node (lf 14832345237) (lf 3359063) (lf 14832345237) (lf 14832345237)) (node (lf 12416524441) (lf 128658296356966) (lf 12416524441) (lf 12416524441)) (lf 1531274456545656852) (lf 69826438324303))) (node (node (node (lf 1630343) (lf 140754468831452) (lf 1630343) (lf 1630343)) (node (lf 15503532199) (lf 12483338298) (lf 15503532199) (lf 15503532199)) (lf 140200551866543) (lf 139103053717661)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 589841) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 9445746396616225063072)) (node (node (lf 119307817394327) (lf 3227961) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550824083) (lf 14631256122) (lf 12550824083) (lf 12550824083)) (lf 6375989319) (lf 130307900334283)) (node (node (lf 12819112095) (lf 3375461) (lf 12819112095) (lf 12819112095)) (lf 33539064487963) (lf 1540282755446358038) (lf 131407411994799))) (node (node (node (lf 1417361) (lf 140754603065566) (lf 1417361) (lf 1417361)) (node (lf 10920724715757726105608) (lf 16107217008) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12685025441) (lf 140202833862875)) (node (node (lf 83418980840616371454885892) (lf 3375385) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243499) (lf 2031633) (lf 4228243499) (lf 4228243499)) (lf 12101424440460528091144) (lf 1053968771877191842)) (node (node (lf 102815008792731) (lf 3490115) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996995733) (lf 16912449608) (lf 103915996995733) (lf 103915996995733)) (lf 62127843434569) (lf 68726792478797)) (node (node (lf 10805813401) (lf 3211631) (lf 10805813401) (lf 10805813401)) (lf 855787295844221098) (lf 123709622509721) (lf 1657386792662171696)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464106941382832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 3391869) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021045) (lf 120960977551514)) (node (node (lf 1433745) (lf 17249050865) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 14227767303) (lf 58827831861283) (lf 58827831861283)) (lf 15235326147) (lf 1843297)) (node (node (lf 10268893331) (lf 3227941) (lf 10268893331) (lf 10268893331)) (node (lf 11215841098488869093392) (lf 98967321215016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1679437) (lf 131407277777095)) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (node (lf 104465551376534) (lf 15436824678) (lf 104465551376534) (lf 104465551376534)) (lf 5839151171) (lf 1135039063399170220))) (node (node (node (lf 1122437) (lf 1153058409375531192) (lf 1122437) (lf 1122437)) (node (lf 810742502000967812) (lf 1106053) (lf 810742502000967812) (lf 810742502000967812)) (lf 1564859) (lf 123709890977949)) (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 16912449543) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 141302345490593)) (node (node (lf 31337759301641) (lf 3457325) (lf 31337759301641) (lf 31337759301641)) (node (lf 3557187619) (lf 117659824472116) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 136355080093864)) (node (node (lf 2214846487) (lf 3490135) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 139653412798566) (lf 12416622745) (lf 12416622745)) (lf 121510330671253) (lf 110620845065368920025317422))) (node (node (node (lf 79791760533807327459983364) (lf 139104060407996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 14228168788) (lf 15503581351) (lf 15503581351)) (lf 12819341497) (lf 9298167940976408625308)) (node (node (lf 12013756563) (lf 3260687) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 14362001425) (lf 12685025453) (lf 12685025453)) (lf 98531217821735768159698950) (lf 811075)) (node (node (lf 119309428007061) (lf 3391803) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638579221) (lf 131953878499386) (lf 31339638579221) (lf 31339638579221)) (lf 14027448519) (lf 1071986469458690218)) (node (node (lf 14966579355) (lf 3506533) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051482) (lf 122610110881943) (lf 140203773452463))) (node (node (node (lf 1679493) (lf 1153061708313116862) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 16912523388) (lf 128104984289447) (lf 128104984289447)) (lf 1153025970829459632) (lf 123710025162911)) (node (node (lf 117110136283283) (lf 3490073) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 17046683665) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 7315431461)) (node (node (lf 120409073885339) (lf 3342661) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571364) (lf 123159530176596) (lf 846777897163571364) (lf 846777897163571364)) (lf 62128917192781) (lf 7584194605)) (node (node (lf 1335331) (lf 3408241) (lf 1335331) (lf 1335331)) (lf 855786745484361882) (lf 136903762026649) (lf 1657386792527724592)))) (node (node (node (node (lf 1204359) (lf 679987) (lf 1204359) (lf 1204359)) (node (lf 3557072931) (lf 3506557) (lf 3557072931) (lf 3557072931)) (lf 12685058205) (lf 68725987057749)) (node (node (lf 1695879) (lf 17249018081) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 1785863) (lf 129204361732267) (lf 129204361732267)) (lf 1017924579749298371) (lf 53332555735073)) (node (node (lf 14429659287) (lf 3309863) (lf 14429659287) (lf 14429659287)) (node (lf 11879702701) (lf 117659019165736) (lf 11879702701) (lf 11879702701)) (lf 5436448837) (lf 131407143297191)) (node (node (lf 10805813403) (lf 3277139) (lf 10805813403) (lf 10805813403)) (node (lf 171527639466008) (lf 16913219708) (lf 171527639466008) (lf 171527639466008)) (lf 51132995625029) (lf 62129856929871))) (node (node (node (lf 1105927) (lf 208915598770236) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 1187973) (lf 56628003266595) (lf 56628003266595)) (lf 1564847) (lf 139103053766861)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 10200743953) (lf 3288703013) (lf 3288703013)) (lf 954875284410613892) (lf 123709890896033)) (node (node (lf 10330320810210796666888) (lf 3375413) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1482931) (lf 128654940913716) (lf 1482931) (lf 1482931)) (lf 8707854109071898132676) (lf 59930565173291)) (node (node (lf 4228112411) (lf 3318163) (lf 4228112411) (lf 4228112411)) (node (lf 12416524441) (lf 139653681234026) (lf 12416524441) (lf 12416524441)) (lf 120960574849172) (lf 132507192090799))) (node (node (node (lf 368657) (lf 210015244632158) (lf 368657) (lf 368657)) (node (lf 31339370061863) (lf 1785989) (lf 31339370061863) (lf 31339370061863)) (lf 12819308721) (lf 53332690001951)) (node (node (lf 29138736029715) (lf 3178773) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 15033171985) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 6913024035)) (node (node (lf 7969822186296669536392) (lf 3277117) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286629) (lf 14227767368) (lf 33538930286629) (lf 33538930286629)) (lf 14966972619) (lf 1941613)) (node (node (lf 1318945) (lf 3424615) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 122060287959190) (lf 9372026984762365821102))) (node (node (node (lf 918828892453732484) (lf 141304359002337) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 1105937) (lf 128105521225897) (lf 128105521225897)) (lf 1153024871049330848) (lf 140202699612375)) (node (node (lf 117110136348821) (lf 3244315) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 102264782405656) (lf 16040468655) (lf 16040468655)) (lf 113813212455107) (lf 1603340847549022244)) (node (node (lf 120409073868947) (lf 3375433) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 16644735060) (lf 846777897163456660) (lf 846777897163456660)) (lf 101553901350691461298487312) (lf 8389500973)) (node (node (lf 3422904355) (lf 3506545) (lf 3422904355) (lf 3422904355)) (lf 68723570860085) (lf 9150593986187843240088) (lf 132507192074417)))) (node (node (node (node (lf 1597587) (lf 141303956185305) (lf 1597587) (lf 1597587)) (node (lf 3557138469) (lf 3408255) (lf 3557138469) (lf 3557138469)) (lf 139100905971885) (lf 68725718556749)) (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 15435874311) (lf 102816082649251) (lf 102816082649251)) (lf 4899512387) (lf 1585320401457250336)) (node (node (lf 14429708439) (lf 3457321) (lf 14429708439) (lf 14429708439)) (node (lf 16174686383) (lf 128654135607336) (lf 16174686383) (lf 16174686383)) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 10805813397) (lf 3424597) (lf 10805813397) (lf 10805813397)) (node (lf 16711622837) (lf 131956428636256) (lf 16711622837) (lf 16711622837)) (lf 1531274456545771588) (lf 62129856897071))) (node (node (node (lf 581639) (lf 1711436585126035516) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 11275378728) (lf 11342766243) (lf 11342766243)) (lf 17114325151) (lf 123709890928797)) (node (node (lf 5570224147) (lf 3195149) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 12080021521) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 8302034753247350751392)) (node (node (lf 10330428900450345582600) (lf 3506485) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1532083) (lf 139650057355316) (lf 1532083) (lf 1532083)) (lf 6376005711) (lf 13355938164705535475754)) (node (node (lf 6375858207) (lf 3440993) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 16913465468) (lf 1531963) (lf 1531963)) (lf 52232641470487) (lf 140203907735759))) (node (node (node (lf 630813) (lf 1720444884026638398) (lf 630813) (lf 630813)) (node (lf 31338833158153) (lf 15436128358) (lf 31338833158153) (lf 31338833158153)) (lf 17248542881) (lf 69825364418591)) (node (node (lf 46731190542357) (lf 3162391) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 15704342545) (lf 3288719399) (lf 3288719399)) (lf 1035945575865442438) (lf 15504007363)) (node (node (lf 32437673631771) (lf 3350935) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608782356) (lf 15435874376) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040845519) (lf 62129722712109)) (node (node (lf 10625756950164884652048) (lf 3359083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911276715) (lf 123709622509781) (lf 62129856946257))) (node (node (node (lf 253959) (lf 17249067257) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 11274616839) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570601027) (lf 140202699579599)) (node (node (lf 7822230220957885309060) (lf 3522845) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 14630977560) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 1612349146651181126)) (node (node (lf 1286173) (lf 3490121) (lf 1286173) (lf 1286173)) (node (lf 12819259559) (lf 123159664394326) (lf 12819259559) (lf 12819259559)) (lf 1008921229322190992) (lf 139104127639757)) (node (node (lf 11476967587) (lf 3473779) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 122610379350219) (lf 132507057856689))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x195442d4a3180b628c40008a2910b6216432e82e318dd351668f891a9a871f344334d41848e330269fc8571a7b327c4dd4d3b805600a4013813f06ca34e669488e8998f21a4663886a9a6f0bfc04f4d35933e1a84699c8af137d303e6078a1a9a631c8c4134d2f89761bfa696c54110ad34ae1d8882a9a53284449c4d278ae22992692c6630bad348e1d88cda9a4325e468fca11139134763c2807691df271447748f3941223ca68dc6510bad344642d854b10b1340e3098c7787e2212a47aca0b11e9000e0da8101025a000c63981d718ee29646818425087610bc5388a450caa29a46888a6d10b6286c45b8919126e25dc4e38cf11a3300b4015802704ce292451e84e9098a33bc52e4cf1885e291444a8a650056009c62b8a4118ba33c4015824714ba345e3b58c509a2300ac0148d1114820cb468a836098fb31f42764d159a1624da688c3a5111620a40128419066e31741b7847703fa09b4166822a9a0705740158029004e29a41d28cf907120e34520832b067e0d0464b8a451a2229b41fb8361127224ec45688af1236284c689847510520c1c1378d029a27225441b883914ca184c3ad8a5514c214243074d11946628ac445847108ea20a420d82f304de0ca4391825098ef016c51880010d1e077c63b89029a1f170c2a488569a1b1e8442b4d0b916e286c42d4d0988320e642384d07864e11d2682c6650a0e1832681c2611479340619f838899ff00b40148cfa99fb13a451e84c5048e297267dc5890b4533e619b839f071133de458891e99eb19d42838610984710246114cf3896216c2678c267147933be3938ced877220a2675c6170b4d33a6328885699cf1ee44344ce58c8a211a671ca11141d33862f28cdf912e209a66cc5e11059335e66b8cd882c70e9443f843b071a093c0b14cdd874a28ac012833718ba333c17f8251003a07f41b78373082e115407d8cdb8bc220aa66cc1d714560e9443f843b07120e3423a834105e6094266bc3a903ae21fc21d838d08ea09bc4144cd5876220a2669c43517c1334645689d4999f0cdc1cc8388999b24641334c718cf21772437c32708ed058e5198a2b02c619fc340809e82c728cc51585dd09ae1c5c04f843f10dd000e09681b50202058c63985bb147a08c40eb812314d20ea462e838b071a2904195833f084a29140018a33004a0fc41fb8a6d111620ac424884b08ee14d419080770c86191c2fa400380b600ac0148003000228a41b28937116e25341e682e518e208e2665c6290c15250645a894099930ee41938280998f1a043e0809e998b22dc50d88589987106c03b4cc1866e0e6c1c54cbf9166268a65ec8ad1977272437a4cb9911620aa65bc6f5196b168c659c9cd13ea2682658c5a3195f0d84656c9a31957271449f4ca992f2329e508899c994b0ecc4164ca386c21bd4650cc191279327e50e8a1a993b19dc2ee4c9b89861bfa64cc6cb0de9325e5158025191f0d0c1a08022922b281448a4c8b9116228e1d2882882c708c409681b50202016c518802b004e00045148a69191e09ac48c891b116e22b450d8939192e29140b1833f191623d41c785391146109422288cb14e2022c1768858992f3174643cc87148132561968360991f08c402d8a31000228a416f8c8f18dd324e1e68c91916e2532647c5391919322e19f8c8b071d32365198a2b074a0e3421c8437013d322e5198a2b0886110404f4c8990f2211a639c1b500b600045148c72990f0cb4642c02b00520d82641c3a51055320618381d707e20fdc53683a5111611da63fc4e918fb31e44904c6f811631bc4654c7b89d231e6459897e98ef227c479816498eb13242e1854b0dfd31ce0868c6f11c131c64898c6f914623d40b24c6d9356281c5104c6b876231a644a882898cf022c2678c65919a25ce502897298c7292426284e898c31ee44074c5f883211da62ec337073e0e2a62dc72318b3224c413492b93d224aa62bc32d07ee0d7262aca1d13a5314e25586f498a31b2c3794c4f90fa17c44154c4d882a01da619c5271865312e2f085d69893260c50489689877157461d4c478f9e157404f4c45854a1d52621c6cd0eb21cfa620c7b10ea930fe36687610e7930f650689df943a277a61dc303013d30e643d8866986f1b840114c35888a21c2619c529108d30c643c886a985f0a541f54c2d8976126424b4c2b8dc22072614c7bf10ea219a613cb0101c22cca4ecc9f513b12f665ec800e984b11141f44c23867e0fa2610c4490d0221c260fc3d9103930761f481d50c15306e0bb860a983322c44e64c17981e269a60ac4c516b9304e36e881c9823228c06d88a1001d303e45b899a97e7003c10f8bf2981b18dc03b4c0b868a0d1c0114c098e9e1d5416b852900ed301e4658c0580c6300e45188be98031e4c3804bff913e036c44ec89d001d2ff637185090ea52fee37186e500452fe606d8bf781c62fd60078bf380c6227450488bc97e321cc4334bef867e0f9a5f6c87310d12fae4c18a0913192fa64e986fe97cf11141f3477f8f021dfc03b4be58a0e2f8e33d860697c30ce420183e897bf206c5e64bdd89562d725edc503092d2f6604588a11416232a5ebc8cb01152f5641a8bd3915e284a5e8c48f091a1d325e7c1170bb12f36123871c979708941b94bc981ea16d25e3c179002201da5e2c031018e06640bc808d00ed) (q (ReplayFast.packedGroup 6 0x17bc5268a4919fe185c2b8899d115a25e44de84e70b821a6268dc00314720ed40808d1b105a17bc2f88a4d14b233fc6078d469a5b08c462e4d1994a2000c51c83b50bd220ac0808897111621fc44a8a5914da29c45328d1b1ae933f662a89c6990f1c8c6434cf183ae0562001c00314d1256e045842b119e27a44ad4ceb8da632ee26286fe990314fc696486f875a21ba631c31b08d926d6016802919d5247e19c840306dd234e1d6832708d922ae04588ab11a5058e46788a7136a1982096c91f12fa33f2001c1630202000c0968c8118c629041c98a3d005a00ac6a98cef12f2297445686cb1975318e080816300060e440968c8118c622dc4158a1b19e2296452485eb149a33e421d8a71084a00b40138cff133a22b44bc8d4899e333e421d8a71196310946a34c9587ee0f3a640c391005600a46408a41112e222c43f88951a0229645368a7114ca291432a832d07ee0d8c49c88ad149226f42b8869e990333e4212889710fe225452c8a7114ca19546a38a1b116e26ec34f8571149131ee6b08856929b00b40138727149231ec52e47e393a628744bb4003804e00a40808163000633c41d28d01148a325409f87e3129a29024bfc589196125361d28d01148a0cb40158029004e0d8449b8939116e22b44a6891b12f234646a98231147a0e34135842519020f3a3f1c1630202000c67883a5004e00ac6678c5d0fc6109421d8231116e29c44e98d5b147a099c4bf8a48992b00ac01488e911da22b44588939123e25f467e8c95148125fe01680271232248445b88b3143625fc6a4c85b0b8213a2678ccf11a6b225c52c4cf19a92208c445887f112a34045368a7114ca291432a8d351482333c62e84250462351c50d88b7123224dc4e38cf09a93222c43f8895074a29b45388a651a0219545228d3514823336666882c9a6b00ac19683f718ae24dc49d88b7115e253450d8a13079e0f4c42b8837084a0a143c887950eae0e245308cdd90361d3a666c87f14e20e940158027199e317419b842508aa08c442d836f143609b445b8ccd1479321e6898a5c82c729440808163025a321c6468a490bca29641c8802d004e20a466e8a41072628f46778d3499bb0e444148c8d1492178452685e514b2048c0168029004e35242d3899d115a25e4276857114ca1ca43918cdc9a93184c30b892314d934d652e872914ca15c46898d2109d932361c8882a990f321c2f285e114b229346468a489a37109467c4c8d805a00a4445889514da299430b85711a6a169a643c02d0052225c445889514b229b45328c87149a185c2d3899d115a26f468d869a990f00b40138c4b0bb2194425d8a490ae213a434f8d3312f5058e5288003020232346bb85e50bc229645268163084a335c4d188b3127e0e946808cf9190e291266bc02d005600a42d386130c2e29b4425884707e210643ab8a4106ca168c49e88131162273437b41638bc229342f28a591af629c46a4816319ad35ee2f28a590bc22934524802d0052009c6a48d7b0b4e266c4ce88b7115a286c4bc885b0ca21a5427384bb0bb935ee01580290c26185c536884b07e210642048a41148a0d941968d7992760f3c45789509a9300b40148027027e23a4456899d0b4e184c30b8a6d10960fc420c8d489aef323464146978d2e13b26b9c48b09b532365288101005a00a40138c8d0bca178452c8a4d1492222c44a8a6d1aee2992646ca51020200b401488971116225452c8a6d14ca35cc44a8a65112e29645198a2b005a009c62585d90ca212ec2ad8a490ae2139c4bd88af137e1a6430985b114aa122c33c84db013e093c6464d778c2e15c42d3899d115a25e44de84e70d3212ec32885dc9aeb00b40148027149215c46ba8a4d0c2e169c4ce88ad12f226f42738699097619442ed4d758ae200b40138c4b0bb2194425d84e71a1625da6b9ca4d0c2e169c4cf88af1ae3284c6b7c76b106935b61d2882c9ad729242b884ec9ad30e7c4164d67881e213a6b2c17707dd248e20c884a916b22d44914d638f56215a48eca071239358664f89c69abf28c441c4d5d996a314a6abc65910b9000e0018a689a2700b40158c9898e708c413343c78f0634721e1c43b199d000e0018c7302ba04041e3842519f229041d28d0107120e34522832b192e344c1e18d3b0726318c51e88b713a6355a689c02b0052222c53683f706c6344c518cbd312750f1e639800302020f1c1c88a3114e221fc21d8c6319f20e3445b8a4113a60e4c6ab8a3c98f7355c2628c7b13b535465e9899e946304040018c73078e0e446a88c63116e274c50d8a3114820e4c51e8d5b905233bc3948a5d149229942628d598f3631fe36586fe9463040462e82311aae28f452481b5005a00ac013885b1462170463f82649aaf08c41238a5d149213146aac6cb0e05318e1c889770fc629041c98d5314791f8e4e38977123200b4015802718ba08c44148d53147a09946318a5d0e46292453284ed0fc61be2631c02d004e318a6a9c02d004e33bc6318a5c9aa300b401588971116225452c8a6d14ca195442d8a1b116e271c3b586f89a9f33fc5264d4d8d961e6c38043c7804e00a409f88ed1162247c4be8cfd148234ec47488ad127200ac1d28d01148a0f1c1b04d01885e34026a5c2470e3533f6016802b004e3174118826719fa2922612c33f1849352669d8a409a8f) (ReplayFast.packedGroup 6 0x223c7194e3f8a1a1842719ce070eae2b843b0884915d9381e7038ae89c5b36fc2558cb49c0f048c0698e1d15c21b34048806900ca28dc7168ad10bc2378c56680ff01f60d9c00e801f018e143471986f7139a22c44d085a70c26381a719cae1016202bc3ab87610eb22bb4572888710221c8c71f4e2d87e2048c57080b1015e019451b8e2d1c661d5c3ac8ae5110e20446f487230b5603fc07d83671c83007400f8e3f8dce2072719c0d31c3a2b843668e331c4a2b62719c3f11c5a048c70e8ae10d9a38cc7188e3d943622dc71dc9c70de538e63ed880e9c671a3c1f88e2d0b76034c70e8ae10d9a01a40338e330de6271c4e688b71162269c4e9893d159217d42d58e3915ba1c8c3c588469c73131438186ff04621e443d28af110ce19442e185cb102e04041b18c5d158138ce70e8ae10d9a1bcc4e688b1127a38cc4144e37898a38d63d286fe9c670fc4069839106d20d945604e31910e21cc5728af11c5f1e547134e2d9c3a2b843668aed0ec237c4715ca13115e272c3794e298f222bc4713c65510ad38962f58ac9159a16242558cb50ded388e1cf8ac09c3b2ba470e83b907622af410e8ac09c3b2b846e788ad15d227bc70e8829112e21fc56c8af11c3e22545724e1f8eb21e543f285711591387657082110d9a373c45689d515d2387455e821d1582287c05780ad00d2019c40f847708ea1064576878d1c3e1c8c5728e230f2a10ec5784e23884a10ec42c8af09c43096c3f34e1f95d2207c6e788ad13de275457080b1015e02440478e1f15ca203421d87da9c3f2b743b08abd0d9a1e4c380825584aa1f9a70ec0af015609e414182310e521c9c5728c0115b92f4e5e989ca9c370fc46fac39f1be938662b887e49c2f15c43f74e15898a1c0a709c7a50e0138461cc84769c1f12a43784e0d893e12f42744e0b8b1e2272704c519114f018c46188a71366189a703c60f15a937fe1f88df09bf3185c41a4dcf9b9e2af410e8dff1bf138163ab8613109d380e19b83749c031d5c4274dff87322b026fccdcf157a08745608a0f04222b846fc8aed0ec220dc1f88df49bfb185c56c4dfb8b1616345fa4df99b9e2af410e8ac1042210646fa4df781a634d26fac33706dd37ce3668763095a1bc26d9c0b1015e1d5c3ac8db29be31d8441b4def94ea28cc05080d901be2fd26f6c72310e937ae30e88349bd3221c4234de7865620626f2c873108d378e2f08ac909562b326f0c6cd1bbf1d643784dcf9b9e2b7410880af0156091c1d082789143282c4504c07980e022a43ac0b1015e01a403387b910ea376e3c6880a9b9f2b843668dcf15ca1d643c98dda9bbb219c42386330d09376e4e486f115d22b242558acd0bc217ac5688ad91bb313142b88be98fca27b450e8be89baf16245684db1815e02b46d84dd5959a18cc56a4dd381ba0d7a67dc0e119f5373e1088dcf15d1374621d88689b9f02bc055872907520a0a6e6c2310e0131863168ad490eb02c4057887518c1372e3ac8dbe9b9319dc56a4dc78ca2182a6e2c8bd00c536f63288dbc9b8716246e0c0e10b4136fe25586f09b7b181c56a4dbb996a1bc26dcc6c30cce2b5244ec89f113936de3318ad49b6b13142e14bd597aa267a6d9c81115c936c621d84749b5f03841af4dad895636ae3788da997aa272a6d3c4ab0de23696659859e9b4732843794da181c208741c98360930728244c14d9f891a149425b437d83fa0df41b94ce5911e3674661878319c9367642588490c8e0f1a6cdc3f108ed36661d08d97848e0a02661c41d198536563de824b0e35364e1d083869b2307a432186c09a4f135c6934d8f96ba17945ac4d8d8a6212da6c5c0ad01622b4456c85e50d89362602180470bba2a526c3c06700d202c43c688109b0b36043c28783181a01dc6c1c41d109536064238849083630326bfc393009604fa6becb8b0bc22dea6bdc6110c0e1774065863902f1303631c8c0c9aef10ec4354d5388320dc249ccd53127135d62f185d89ad719ac35e4d1d834614d468e497d93ea25f26adc2291a6b0cdc1b94d278f761c6268dc3ab105532361da882a825b0ed4414400194d204b400080031472346c646802d004e17bc2f885e9149a292452c8a511a4e33fa68dc391105100060968a6900020e44080802d005600a401388971116225452c8a6d14ca3404522832d07ee0d8c49c88ad12f235aa4a6c8350217327c5064001948204b41c88a69000628e40808a331456009468d881f000233e462e894d08be014c0ac4001825a000c0008a2902160e5446f8a091285346e0018a39105a17a468d8a50825b29a40968d349a9f22dc4e987029a6b000c51c8d3514a20eac0168027105220ac2f88d4f14922964693c99d134222b44588979139a349c2764d4f8bde353a6a4c7b3187134d60018a390bd23524415412d94d234d46a4812d14820404445889514da2994016802b004e29242b884ed1a0225e452288ad1272315a6a9ca111235349e6438d269a93000c1d58a389a3319546a38cd798da170a666ca07135504b668c8ccd1a56000c51c81010bde17c45268a59025a335a699ca1d134d333668c800314720ed40808897111621fc44a8a5914da29c45328655199a17bc5268a4919fe185c2b8899f1a661a62096c9a1116204b268dc00314720ed401680271a3629c4627887310f629645368a65105a))) (q (q (ReplayFast.packedGroup 6 0x12ac3658ac1043a1bd2738c5e9191939b63bc80b1015e20444438ae8915b2b8457888ad10ae1e443d28add1b662ba26e7c0b1015e203c420880a9b6702c405788870e46203a456ca1b143e22dc45689c715d2221c39980b1015e024404786cd1b661c8c56487db095639ac4064db38d9a1ccc6d988271b9e378c37b4db795e236dc56c806900ca19242ff86130ca22b347368ac89cdf1e6c42b48af93ae22bc51088569cdb399c4dd89bd116e22b450d899d139239b472b8ae09cdb12ac2cf881310ae1bc43c8879b0eae1d3436e8adc9cd71d5c3784c6598ca022a734c0e106c1399e2b886989b6f36dc0a54cd199a227ea732ca211cc7281c4eb4e55843a0d746508c529b4b12ac6d286f89c6f045c1d181588d471b743a6464d829601a4032864f0cc619320a5c091011a052c351868a829701a4032814b0c9e199c32643df83121a6a0a5c08d01221a8c34285ff1c6e19440a58ae9159a0e941a0887310522b44309889f07be1f0c6ee8adc87bf206c047806710d21d541ef82a6934f13142b885c3134e22dc4dd86989167268c70b88b313ed052e04680910d461a143008e3702962b745668ad10ca2184c6eecc17159136c600e801f0dcd052e43c881d182630dc6f680d102961c246e845f7935228444fd414b90f22b34568806900ce21d43c5884908322b046ee85f7029636c26eecddd105203841dd8ab89ca703847114c178b12131425585c3182e167a61bca79146e1b7c61b46a38d4638de5748091011a01a40328c830d4a1a2c439864e9c3f0fc441c4e07843a32626ffcae10d9a387444f8d870de6271c45b89d3116202c4057887b10ea203c56e87910dfe379e2628ac89b0f1d646d98ae49163227c6ee8ded1c3a2b8436680b1015a2bc46c38ad90be217ac55c8ac9159a03842c484ab18a62b044e389cb139a22dc45788b1134e27e450d8a131342379c2cf86131c3e2b943ca8e070ca21b0c411888906e237fc5764e1f816202bc0568893101e1b0c3c886511c0f217c2e38dd5884a040467c4d8795e22b8444f8e1d0d9a02c4057865518f62b946d986f3138e22dc50d8d87101e1e447134d87816202bc0348067110e215c3c687911015227e70e8ae10d9a227c5788d8715b2195463d8ae51caa2b243798cfd1c6d361e6c3889f15e2207c70e8ae10d9a01a403385eb15922b342c484ab18a6271c4e688b71162274c4d08e370b3e1e2c6dcc613108d361e44f8af115c2207c70e86cd016202b457687610de6271c4e489cb116e22b445789d3143627bc5098d871c3e2b9456c879510ae20d432886130d85227e5648ae10d9a38746ea8aed0ec21bcc4e688b11342207c05880ad113e2b342c484ab0b3e184c30b8db915b137ae33386c2913f207c57086cd1c3a2bb43b086f3138e22dc4e989cb115e284c4e488ad13de26f42f785eb15722b646f58df1106a186c44f4d879b0e2b226eace1d15c21b346ea86f30eb22b945648c531c0d37564e388b71baa1c8c5648add1ca61624703cacd1c0e2b52730c4ab1cbf16242cf4dd5903e019c034878b108e375430989cd116226842c4859f09562b2272ec2031039396e3c886fe9cb302bc05583a91b2d395e3ca88569c671e4442b4ddd95922b8470e8e33159a17ac56c86cd016202bc03480671bba2bc432a8c7b15ca395437989c7116e274c50d8e3710ae1e44405880f110e1e32718c6330c0d31ee36687590f2a31ec3794ddd95922b545708e1d1c662b343668e0715ca1d6471e8ddc9c0f17bc55c8ac91bda3874570808d00d2019c0328a3710f6381c3c686330b6e212c259848d091e007c307881d07b605e2703c6cd016202bc408880d0e521c8c3c88abd15ba012c26286ff13a622dc4bb89c709d21bcc24c87610b6e18cc5764ddd95c238747198acd0bd62b64366806900ce1f743ac85710f161bcc4e488ad13de2b843ac85eb15b217bc55c85bb0122023470387e51c621e446ee4e1f95ca387c5784e5595c202c40578091011e1d5c6d9881f0e461f6c4064e53898a21ec57086cd134e274c2e186ff1ca319443c888669c9f0ea41c54db38ec236cc4438aec9c671b347274ded9c3a2b8436680d31bda2ae47198acd15d217a45688ac91c9f16242558d5c9c8b223c4064e338bde2ba26f6c0d31c6637b47038ae89c530ecc4144e258b121682703cae10d9a38747128ad915da01a4033878d016202bc37989c71392272c45b88ad115e274c50d89bd13de284c6f888350326185c30d8acd0bc22b24568889f103e381c572880b10f638a2703c5710fca1e5445ec87f15e1227e5708a75146602846c38ae50ae2385c3f282e305721e443cb879500c62bc445e889f10ce2324328808b03b21a7a6c3c06900ce1e3457086cd016202bc6c3880d0e461e4465d8adc9bdb391443c81231c0e39146f6806900ce019451b884910961e2c2d580ff01f6007400f833d103a1b9c3dc88670d4617f26f6c06900ce019451b88731092212c3c585ab01fe03ec00e801f067a20746f686e69c8b391456a4e378e4638dc56e4e4d849a1c82724c24d0e39391657086cd1c3a048c7038e331c8a39240698091011a01a40328a371096184c2d58acd01f6007c063850d0c221a2c5748de30dee392e65985a69c932b54723c62d109538962f28e2515a139164458ae89c871b343794e3395c21d843ac8aed15ca) (ReplayFast.packedGroup 6 0x2b9455e8729101d103e19f838e87cb2b541f2889f081e1b740a5881d191e14243088edb1d26210445143e5881e1b7456a814b103a323c36e806700d214243088edb07ca3a4c620878e93e71dac4f9499f940e267a4bdc3e51039227e56a83810c261c8c5728ac9113e2bb43b5897b15b218a4566858913e712ac4e5cbd50b3d25ee3918ae5113e2bb43b5806700d21e3c564840f0dba2b540478a3714f2184c2b88c0b0f2223ae3f28eb713dd227e5648723081e0e0456a814b0c2618b43198ad9159a1624255859f133a28444de889f10e63b4a44fcae515e21954733440f87022b543098ae1081e227c3938723157a2b9456486cd0eb223ac3198acd0b12369a475c7590d9a2bb41c08ad50c2620d45098a15141e281c4fa8a11139623ac4bd89f3137a1bc43798499095608745668ac10c523a4456c85b5157215c47338e1701a6012c12d813b14371704275489f881e209c44a8ae1081e227c1c08ad50c26286c566862910fe2b645768ae50eb62bc432a894d1cad286e570840f113e01a40328595112e193a44fc38115aa184c3168ad9104e21cc4438af115ca1e5432a8857143628744dd8e6715911c567158834881f0e0444f840f10fe2fea207c40f15c2052c38a8ae517f6219c57686131d3e2f4c7554d7b940e272a5fdc8b107011c564148aed07022b5405880af0c263bbc40787b915e21c5456c86290be22b3455c8589106a284c503899f1ca6168238ac38115da184c32a8d9a881f0e0444f840f10ea22c2207c61307022b543198acd15ca16245708e1d0eb23694564438195aa052c0468a3714f22b445748ef51e021c542ee840f103a0e0c76a8bfb15ba1c7440f872307012fee56a8ef50c662b345688ae91e0217a455c840f103a29e40a58715011a0cdc56080e1146e3b5457086130da638746f18e4b0de9103e568814b15d22b5438a85dd1e0217a455c8ef50c662b340468065146e024403486130d92206c5fd8ee71af603ec24a840e97f7052c56887150bba28dc53c811d17f535ee2ee881b0d9217a455c8acd011a019451b809100d23b9c28680fb081f35ec6f18e1d0dea27344fa89a10b4e0384560839f081e0dc238acad115d23c045648ad51dea18b456c8a79012212ec76c86c90926136c38a86dd15ca2b842b88de30eb2139469086f09db32b540a58ed89e032ba46418ae911163bd277fca0711d53bb67768a229dfb21fc4154efb912a34c277cc8951a553bd6574814b1dea1a3c44b8d8a9deb2bb45688ae902960194034861315b2193c2f085d50bc20e94415889515ca3a34578882d1cee2ae425d8ef515ca12ec56e8ef78ed6356474288349deb1c9c5648abd0ae21dac025883509d63bce5098ef1940e25ea777c0b1015e1d5c40687b10ec22b826e7c18b0d35302e40e874d0e9e14241058c0a8e2b1354647881d0e161c546e74eed93b21bfa775c7b315c23ba63b088349dcf007c0658e3e9dcb220c4334ee38f863b8621d88709dbf1dac3f2474b8e960fba76ec79b0f2a2b7436e8ae09db702340328ed69db33b6c24886111db2207276dc81d191f28dc53c8c8e9db30234032833f1daf0d0c0bc4ed58bba047419f83411af614240114381811e024440e838307021c8443587d69da71f0c4334ed1866e20726dfc6cb0ed636fa767c4ab0b4d3b361db846c9d6f284475b4ecb8ae212ac2724ec981960fa2763c21d06c13b162e186ff1d8727644d64ec1816202bc3c887a5101a1de45704ebf815e02b42128e8a9d7b02c40578791101a36cc3bc8add0f4a2b8275dc0b1015e1d5c3b0880b0f622b8275cc425070d3ade50788349d6b1e547418e569d67288c3f68eb193ea27ca757c4c50ae21392605cc0b054d32ae19e881c9347268c655835e9d5b131463f4eab8f721f0c5728ae11c3a3aa63ac8e429d4f1e6c2628ea599ae215a62fc0af015a0ec462f48cd919a022a751c9bf0d413a8643c8d76938727144e14e9f8eb620d274ec01f02ee38fa74dc33f10393a66105881c9d2f1d643794e95987a1cfa749c50917fa0f943084e91815a02ac1da85ef1ce93a3e08085ca8297052c5748e8d90fe02bc056843b1d170e9423a4e8987ee20e2743c44510d11a9669989ba82971a940a58091011a1a2c314868c9b3702c40578d9a9d0b31545064e838fca3a0650d8e7f943a27b273ec7d90e9939d607a815a8d4b1a945744dc9821620e26cdc811101e1d5c60fc791106a22de0858856907702bc056883b141a22dc50d885b084a11d241dc0af015a366c41c46a59b922bc473a8aed029619443098091011a29e451b85e1074a20ac35286890bfe22545728c1f066e207473e83f108aa33e408e8bfb15c21d6c72b810b107539f653c8a3706e20dbc077821117f631ec5704c1f95da02bc0568ac1183e286c45b8a0d10720fc41fb846d1cf710bc5624c1f815e02b4033806510ae216c72b87910f3610945708add08da1b743aa8c1f084539e667189bc9cef02b405581170756056273ac14b01220234319863d0d1127264e48c509ce70d0440e4e6d8f261b4c37f4e5b8976396a336c0d30cd936de3c88868915b03bc1ba466d893216d2326c21d18a1052e03480650296193433686770c911936326814b159a19445788db715ca22b47368779016202bc447880d0f221ec456e8857143622dc4e38ae90e5221245648abd0832)) (q (ReplayFast.packedGroup 6 0x28144524947940a251a487ca05121d238e50288e291b7281446d4985941626c24b3ca0b1309249e505892691b3282c46c48ff941223fa4acca0912b1249650489249223282448848df9412237a497ca07125d07ee50381fa8187281c0614961942227ea244ca110911253e508894e9217287448548d1943a23420e0c961038106564b0819492ab25844aa48f192c223c246ac9c511a9233e4e288ce92cb27144d742c393ea0b0a40cca031031258e5008818925f27f440c490b93f22062480c9ff1031164e4cb859291ff264c2c948fd9332164a47dc9950b2512264b2848891ab259c24448d192c61222161c92f058507ee48581fa838324040e0419591fe0652467c8fd0329231e47d819481872354061408b91a2022a461c8cf0115018e46380629183230403148a99186018a007c8a9001d2296452800e988b1b9462247158ed61c5267ec6cb19f934760568d1c9e2b011c78a4e41819e39026c2c88f1b090df61a0837c9f171e4c6754f1f86823c7a780c3a31e0136563708d949b2322446c84c47808e311a188c0a706210c4e053831283bb02940ee41df814a077a072c02901c9039e01480e6861f029c187422180560882086c03b0219042601d8108847300f411c423b807a08ea265c03f0995133e01f84ce899b00fc26644af805a12ba2b9c0a90ae5013e013804e809b009c0264577815215da2bac0a90ae93d2e1638f4a9e9f222c7a74f898762247a62fc88b18bd369e0588da69cef17a473b4d73808e35ca72cc7271cb1363601a8d8c8b0b02c42c244d9808e136226ec04709b9137e02384de89b7011c26d44b5806a12d2029c04100a5161e05885868aff02c42bf45838162160a2c0c0b10b0103e601880f881f700c407d40fd806203f2194c0af06510146020805083db02b40f64c3b808e30ea090c043024103fe01880fe84a3011412844b7806a12da259c035096512e601a84b8845f00cc117422b806608aa116c03304593cde0568f369e9b00c47a64de78a4a379a6cfc0351b3d3e1e19f8f209f0b141c3034f838a0e1d4a7c0c4091c8d3dfe26b87209efb1b0c35e81eb0bf13dee2af8551101d3de6404855310213dde27087e49ed3141c36e87c50e9934f6283856093cb34f434f49e193ea279249dca071275232e50889e0917f065c23847699ed61e9c04588cb141622fc7b487690ece018a7bac1cf07d13dce06b81389a3b212468e884a9ee31dec3be80769edf1dfc4244f6d853a0f9a464c8c901153dae30e83ff10713da641b883507fe0ff430d80629ecf196c42d4f6581ba0ffc1af4f6383220d7a0b1c1630115231603189b711893d8640986f09ebf1d6c41b4f5d8d7620427adc5711d06389a7acc1c908e93d5e67189a89eab17944154f299e521f927a9cce90ba92286450800e9ea30c3c601c063180624ca66eccdd07cd25b603184af118228144b6496b941625aa7a7c409109126ae50389ab0b8d3d36063819901f93d2e0ff822e9e93081c10283e69e8f3a043f34f45821620da7a1c3f1141f284450788369e830b1c1f34f3f8f8621c279ec7a510ad3cee15283e69d930d1c7644f398cee21c279bc1c3032e07b279ac72910513cce3b588369cff1f944e9ce7f13a53cc636587009e5f141424b4f2d8ed62dd2795c7e71e5320dc793cce313dd3c961188c0982020e323c4c3ef07ce066c60447878f0e01d43c44f238de61be436784ae9e43091c1c34f1f849a0e3a78ec07300e21e2a78dc63310963c66305860705ae066c61980769b9f284c4df861d1b9e20e278bc65f10b539263708e489e2b13642a7855d10153c4e323864500ed3c46320864300ed3c3e329869f0a7a170a786c46508aa0e1a785c5710f261d6c3f24f0986e60dbc0d280fa9e0310e408983889b4f14bc2bf4d898d96369a614cd89153230a2663c7291c5130a66148e8d10f6331c2258f0093f727ec40c4f019d1a30a47844d8998523a3443d85bb0cee21ac4338d491b121f0404f81cd03a2182c30885dd0c6e3c02784c44d013d34de0228d369e0f1f042238868985319fc6144f0589562d6a781c031006a16d2780c4910a193bd654c809e9ddf34e41af4eeb8bc216ca773c52d10193b9610e8e2b0c993b66556809e9dab07442ee4ed38d023ade226886a9d571b2c3668ba69c97066c3074cd1865a131440c8cd10dfd232650488c89c5732841ae4de7891a143267ec6ff19fa1bc26eec031034a0f1a2fbc8190bee170a6d2c031006a16da6cdc7b91dc9323e0458109119e27a447249c994222722620c3e515d12fee196835c93af167c45eccb30de9227e222838e87cb3a341f2483b89561394654859e87cb2b5441d8633159a0e043168ad907ca2b743098af10caa377241dc8bd15ca2b5444f862915b20f941c0814b0c2620ea4cec895102120ee5768add0d962b24262883b0dfe27544eb8a11140e283c5108e2715e23bac61c483b8f2230e457888950caa0e9441d48bd87ca2b740a58bfb0f3622f44ce4c0b84621c0a5fdc38107ca2b746f383e515ba1b2c37f89d51422283c3098d6f15d9227e576838107ca2b740a580b1015a01940348613159a193c2c488970d8a17c455c8ac9098a227a5eace8d15e12736212838c933b1e443cd886715e1227e05880af0d9612ac2cf899b133a268450e8a1113ea274c4bc89cd0dfe13a46df87910096) (ReplayFast.packedGroup 6 0x418e72b8b2120a71c8c4515025971a2cc48299024a0c31bd45eb851f1809409652b8ad5204a2e5a82fc04b119a13ac276897320bb11ec2675053a0a62c6275ac7590ae23ad2829cb9909c6414c5cb50558bc2320a829c32d20aa19445ca86cd043a17842ea882b09760e4482989d513de38d45c78d3116b62e4c3ac905b8ae21e543f250578bc2209a82ac21d18f6415450f901b20ad416656d8a9f180d415610e8c7b0d9a0cb468f8d2912c21bd423f905906c202ec82a50598722336c82bca6b15d233945dc5055843a1b3468f86f5005a1bcc3b287630eae34a4399832d077e414c5fd85e10bc60fc41fa8a6b15d22aac5738bb910a223043238f13114a0c940f7822d05b20ab404c843703da11ca829cd1f1a521bd43368360a0a3178c827c1170bad41360ee86a0a09708d41198bd8a09315ac34c504783ae11ca822c7951725410e08b8388a0830fcc10c835ca07f09ac13481f1047540f65d8857116c140ee4c18dc4a073270c34c503796e6395c5ba50359a7e399a819c1a90c9140c67538b66a05f1314762502d877620ba815ca1f10ad40a62ae84d8a03b0c2c3f644e38d060efc271901d1729409e2148427180d40967ff8b90a04729ac5748fff176540767ef901ca043215c72b87a5203f2e141d29019170140765cc8a5716322b545988b971ffe2e4480d8a211af6247449d86cd043a2b4c52a900d15fe2d6c1c9804b18f61bcc5fd826704d61d8c3b283f505be300e6018310a037215c72b87a517260e945c790198e4620a280bc32b202b04041c4501390ae395c3d28b390e462cd2808c39106bd403e1f988c0a01b17bc68d500b91b62302804c91b137a09ac34f9007860e40160eb8474a00715c42754c65807e109c42b854918ca1332800c0a9014a1a7a7ffcff70c8e19147fec77f1ff3330c42444e389c6109421d8ff89deb2b5477a4ff99ff22d1a7fdc32d12c13fe65b68fdf16fa16245cc8a5715aa2cc45cb885b065a28844cf892f0d9a2e447fb86131e0a167a271cb9510d62d1c59884e316d93fde423884b083a1dfa7fac427191d3fce1a082509fe3258450f4fef8eae211a7f4c6d10d9e1b2c01f859f1c4a12ac06d8fe89fdb07747f5c8a9120d3fa62668db9801e25d2271cfdf17322e3454b8ad316322e5c5be821d0b12138c1c8839310522d6c2558db9135226f450f85c310b613142608429084e2e3c4618723120e2e4c2b88e670d3e18640ee4db99a3e329c37c859f0eae36e2271c589043a2b5452b8ad3152e29547f3891b135226f450f85c30b8e216c42b81010852109c2a483a511560e344c8823104c6099c183847508de075c661869f0a1e1f8427185749fcf0cb46538d2912c20d845fd86cf0da2038c06d83f3113a37147f2c615095a167a7f1c0e11d8d3f8648181dc9fbf2e645c6865516f93f7614b87509fb716d424585d89fb319fc340801a9faf0a943c44fd594d22e845558ae717722c2434d869903b607647e9c56f0ad2301a7e8c0f7082e0dc27e7c1c903d93f3612587209f970a947b8874e9f933dc43a64fc7813a155c7e2c755143a0a9a7e1c55b0aae125a7e0c047008617622c2c5510b09384e3698e129f6f3edc7dfc761176d3ef65db8bbd175e3eee3c9873c9f73073c0bc4fb79f5a2eda7dac091011a1a2a7d9ceab1f631d843784faf93ea3eb636686f09f571dac3b08bb09f5315c402584ea9f4f1a0c2af86890132074c3ec870f0bb13e962af87d91f4702643454fa1806600c41b946878dca0cec40e46838d0e026c3414f9f812e024c3454f9d8fe61fec3a64f9b8dc620727ccc1d302413e5e36f87189f2b0dc41bb833b0455014e05580529f27014c0ad4f9194d62ba403b4f8f96462d445568b3a98471dac6114f8d8dc61b940114f5598462d1a7a5c5b5034e16c2544c14b0c622a226f4c11d0711308e41b83f716612ad624684b115212a1600e833d15092ac6398871a955b0fdc3b58aa9951a2a9651888369543010c022838c953b183c5488a9980e605e254ac047008a1c82548c74d143a1e3a546c21d18ad2a262ff8635143a01da542c0ef15030dcc1b88a7d85a608aa53cc1af119129de28485010bfe28be25985b09457142424b4a1d8e9a0b2c3aa4a1184363142505c87d1ea928261f28de88047299c0114a0394a6280a500ca4f140127fe53789fe93fb296c4fe49fb94d627ea4fcca7313f127d653189f493d3292c4f449c5948627124dbca3b136d26c652f89b0935f28fc4d74999948e26624cbca57132d281e2178c22813f28dc04f4995946e26524c9ca35132501060178040806f28b401b495f804a257a502c0331e95014e017805280a300bc028404f8146013a026c0a30099013e01c804e809b00e4026409f945e027a00dc01b013d006600c809e802f005c04f40239552008a501ca9500452806548802293ff2ac401149fd953a008a4fdcaad004527e655a802293eb2a9401149e9951a008a4e2ca85004526de53e802293632a8401149af9502008a4ccca890045265e54c8022932b29e4011499394ee008a04ac0950045024e0498022808f011c0114045808a008a020c041004500de01b802292bf28ac0114097812e008a021c0430045018e4af8062801f257c007408b936e022a4c4c9b7131124264db8908917726dc45d48c393d2230a454c9e9115123ee50288fa914b)))) (q (q (ReplayFast.packedGroup 6 0xfc430983e517f624f449b893f19ee34cc64f89c310b610941d2869b03ae11d4183826304620e340808947214d42ce1e790b182ba182a857c6dd0e9d428e25586f8a13f01b4583909917093ff6158909f0ca2196c32a90af214621642128ebf065a429c3ab90b1127a3064758864d1ffa0044009801514be228c3918a671c3227a27fed0a71e32211460682d11ff942c61968bfb06c20fc4070884b074a11bc16890a51819429e4248847214e106c309893f181a32fc0088013002a294c1d2882b0bd228ec4f480e11d9d428e510893b17f60fc4424875710960f946bd8639065a41047048c8514463ac450f86f30d9a42c45168a35214542c63ab8d850efe2ec45518adf212d42be10e82b0a15b42a4422847108de0b443ff8329181a026452985e903d942ae1188e12a15318e46c150a79092211c1f8841b07ca0d7c60680e12149427e158832d10ae288450f8d7b12763214820909f00f201fc10e8bfb07e221243ab90a2a14b294c8358a3aa1471bcc4098fe6a13f0ac442b8a211276427c850c3f11ff1427e1588857144224ec704832d190a212c4248613043a0d840708757144a270c5108d7b0df212b48008fed0d35425e3f387e506163f4a376c58b0db224ba158cabd147e0ac43288655162e3c6430986370dda0e4441585e915e62c4c0708d85212e330c5908849095615c43ab85a70fca3ac44d046eda12e1bb284cc5e90bae175408a811102f218442aa84910a1a3f043bf90858dca0a6c3a746ed957a28fc15886511e32303431b8cc310920b448428a3f157a0ac43288f19181a0abc31b8cc310921e0458f86cd0eae28846bd893b0de6382437642b18562425e51f8abd1b0a2c843ca9098856328fc55e832d10ae287c4a782b10852425c15783f3181a0f341458ff7163d251e2c485c68563215c5118eb1143e253c510893b147e2af4196909700ba0abc1f98c0d108e087c5fd836301b6038415883d302ca23dc4a3839685631d5c158828b0fce2c7c3bc8b20a12f215c51289c3147e2af484b86191b0a2c8484ece671625426e2c4892ea12f28fc55e90971b0a2c8463d90999a2a2c7a84bc6ed10ad382619683f501c60d7a376ca231d622884196899f14fe28fc51e8abd157636145908217211237144609071125e1b3c36686ed114a2c7c06d8ff70c2616925e2c4e3178a38245df5095839211ca849c01b002e0112823cbd7011630144f587af0eda15bc37c87ef0a3a0c1c823869ca1230d7c0c183cea11f23d4493829307a6423605b8164a117012c2764e09978238245bb50898eda15bc3f25061843a1b2c32687ad20c1420e0ee869c9c1318cc6d28e0915d2408c78c8d850ca22ee410e8c7aa013087437c4ff9843a2fea704c6331096211c6d283bf157a371e78c841d198630cc299860f210616da5e2c4e3178a2de45e18dc70caa41545c44dc796f22c946e38393201a2c2a6e3cb2516f241545c4821d065a371c6a38425074a40345858b67009638241b0893d127e33dc47782671e4a04ea704cb7920aa2e248068b0b074a2d9c02588a31a8e10a4212821d14da2bac55780dd01ae38241f88bfb127a34a467b897d2012099c7068c810ae2412c5dd872317593826238846f03ae0c1c135891b124234a44e18bfb07e638226e3cb2516f208741968a21144a247449d89c317f60d841f883f507e6371c7044fb5874a11c26e3c0d3164a2bb40eb8dc7161617bc1dd8f929c1329b4575869b1c121a7a6e3c1d702620e9423b830704d52f161df8bc515e2392c5bd4bc5978a2c546e3865516d63fe47da508785d231ba7fcc391072620ac2f48afa9f6b2b345278dc70ca23c6460686390c6e3ed45108ff905ae1dfc1e382d116e62dd43ca908590b210947fec3a508dd3fe65278acd1ff13c664258f19108d3ed610e8a4f159a35ec49d8bfb07e2212442587570c721dfc7218b729b8f293c566821d1b0a2dd463d8b731a2b3fdc31b86391ff92f1619683bf0c66212c42382d71c9601a47da8eeb1a2a2f146e3507f8aae379a7dac63310960fc45688fb50c163afc0ae8d471e3741fc1e74e4b8c66212c42382d71b4a3c6c72581a500ee30cc3079083818e3ee2725c2d70c6636942db8533096601dc2468e4a9a2b0b5c1f88da50bc23bac2d8882b01a60694299839100ee0d7c75f8d1489c72cc42718b8ca1031ec438c507f92aa289a83dc21d20f60cb41b0907d81c241ac580507b87220e4c41585e9160140965cd879b173d138e2718b988b2f08747f344e3a04a138c2cb8b18a0ef186430a8c04a0830cb4820506986c2406e409859b0de9165e5cb906920362db42cb8b94a0db15ac2764ca3842608646fd48ed92fa23b22cbc32d043a165c651907320d9328e2cb869320da08745698a9714aa0e4c0708fe711d235fc5ad4597865a165c836821d072603841b0893f197e3c142d34597902608742cc859720ee2bfc2f4882b0722328a83ccca106c141de10e83931945406e1968b6d14ae2b545ca83a5203620ac5c885e91fee2bfc5ad86130726038410e84ab06c232b42d350758bb2175c26a84d10d1202641285073872632be0708caf1b8141a65ca906916d941c62c5858d113941be30a9048a0d32b5452b8a21133e41a440986cd17223fdc3098dc120db2bfc835c5e91a3541a610e8a211af6314c5ad5067822e0552832c0e115e5) (q (ReplayFast.packedGroup 6 0x329c4b090bb0df21b4436586cf0c2a2eb4452872311821dbc5dd42b185622efc1ac835707e229b45758aaf065a41ac5c486550b122d9c25585a3133626846538d33193e242c60c8eb1137a170c2e38d4710ae1b3436584c10376109421390469c7719446d1c5e9209d0ac6592821d1b460ac45fd4da3977e213649f8cbf126e327c699812315d62abc196906b171219542c48d470b86171c42b890b0852109c24385490dfa42da158cb25177e0fc45368aeb155e41ac5c486550b120ac442d8597143d0ac68358b890b120eec5368aeb155e10942378471060e320c0a3838d0462165c48d8262809f2f14271832d009e2c9c5e082b107262c34835884d122f16245c542b1964e2f041588b8b0b120cb4426cb2715e229cc8548d810eae1dfc10e8bb70d9a242c71d42b1865a2bc453990a920d6360458687570efe08740708bb706c21b346d1408986820d0c4fc404f85622c8c027839105620e4c48b8b09043a430c42d8a21011221345c34107a19209342ee86752125022642d8a1f129e2884666899f15ce2aac5748a6b14d20cb42c485c7125e170c36686d10d9e2ecc04490b3010e06d40838fe9079e229430c8615201d02262c48089217a3fa2859ca21125e1b3c365899f15ce2aac57490bf216e10dc21c85391db121364cf8d7b022e42cc0298b650956314c85d86f91026184c3ab85a3109a034c2298152a187194432a8b87022e177425d8b65218e28848618858a193093426b9092a18f12ac6bd899f1de242ec34884e4922f0cb42128429084e245c85f885721872ba453590a91b0a36045dc877f0f2a2eca85fca2513862884666899f143e2c2448b821d15ce2aac5748a6b21662e1c2c485c70b86258436686cb0d9e2ecc85b853d0d3242f63098ff6a16f22ac466897511c6042406d84cd216b12ac2d150b39cc6267c6bd8ae914d6045c85e8389071a19e433a83410462424c6c2824f177235345d5491795d229ac3288f1921663602027c2b1009e2c8a2cdc0a3014e09aa027c59b084a10a42138ae914d6087485a90c310ae013c3d08d851771013e10e90b52186215c5738aab14d20cb4464808b17ae245c4f590b7127a24dc49f8c1919ee34cc65f88ef1386013c2c485c312163fa43f09076809f32445738aab17ae23d404589eb122e232448188cd14d20cb4863804f00ba0fcc3f0858b0b1a059445288b985120f4a3f0c90b0d9a1b44365823b0f5e0c34131404f9192263445c8bd720ee426485f90bb0d32017c02785750fc209aa863cae914d6038c07081dd0d36184c2cc890b1fee43163668bb2a1872b9c55586510cb2232485b893d127e306465f90bca18308ec13150bf81c223344718bd720ee426483981db0b1a043409c50bd95d229ac5b28f190c2642ea85bcae715d229ac534832d1c1241045fd83611b8a0fc4070850f16120e8c238846f03ce3e441688d808b37087485a885b10b2351c32886590cb642dc2cd893d183224fc65f8b65217712ac2cf90b99026314a2cdcb8715ce2aac534832d1c1241041b080e11612166c48d8979022e177425d8b65095613942b58c0517ae0b8c17682628b372b9c5558ae914d629a468f859b0b2d42de5738aab14d20cb430986190c2a182c0ae90b7126e32441e783d507e60ba460350b78c262b9c5558a6920822fec83b83f117ae21343d487a317661de45dc50b595ce2aac5748a6b14d20cb45108a1f1af624ec2cb83610b37204c2cd86f70eae360284cc8c917ae371483b84ad0b4d12862c584a10b3d3f9e2b584e49db7320434c4e618dda0a4a158c32d077e0ac476d8393215239847f386510caa39dc8528d851b02426478c4fe785623f9c1f28ebf108e216c3ab8a21159208746bd90a29fcf0cb41588e610726087485a8ffd138e273c6998c9f197e270c42d8429084e3f9c2c48cff0b864004485803f0a921bf424386d117ae319445084ab2043036c2d14fe7a15242946c2877f1fce1e54810906b160d42d642488470836184c6068a4b214a16242558c170b3e42dc6538a67213f26f47334e6187260e44730909f0ca2195473b821d1ffa271c64f8859084a429478c90b3908a3034168846e9cef2ae473b8ad0a13f0e4c730839110ae28846bd893b199a427c42583f1043a0d8c0698ffd015602b455c81531cee04044a38ad0a13f215c5108d7b072639841f2821d1ffb1d5c85486f90de612ac3668a4b0efe2d827f3cb8320d62c12730c849108e106c30983e5181a00440098015147641ac5258a030caa215c510899f1cc13b6e15883bf1ffa08747f386510caa215485a909f07ca3af45728edd0c163b6c40e509f865a0efc84f884b07e22fec49b8c912165427e3ab86132172294c835909f147542e630987572152361484c909f81c241cc1b088131b4542663bf8c0d0c6e1e4484f8795170618dc606877f21322c1285ac32d108e0f948534fe79fce0f9475f884b10b60fc4510893b17f53f9e15890b50eae3f9c42583f117f624f460c90b91fee428c52550b98de61be436684ab16c13f9e15890b51fce216c2128613108a42e42c483a508e211bc0eb82d10d3630344de8025145a28d42cb50b990b610941d288a3215a20aa823c3f507e6411a85bcd8520a6297a7f3c75721520cb45108a1f144a35ec49d89c3190a1bcc40986cd20023f9c516877f154542d61968849108e) (ReplayFast.packedGroup 6 0x162487d88591442287c4978ce3129e1b247448837079e0f3430f86210eae1cdc142828711522e745fe88f90e9e05943a980b30ab227f41a08f01003143ee3d187ad173e40645cd50d595ae296419683f721f2435442c50f9865a0fdc17483cd12a243de49d8a8ca1e72e8458d8ad714b22a6c19683f721ca0e4c580906b16fe162487990f59442287c4978ce3129e3a2441b83cd0c3e188439b81f9056a23144968292a1e72a6c52c8ad707ee216468888c30116232447c892d21e23a2441b861f0c421ddc6e250f1865a284c506893b125e32441e783cd03f21cec149805d04320594875c0db06c5439619683f721a2344486aca21143e24ec671894f1c12410474483cf0c3e43ac4798dc4a1a30cb41fb88c3119223e48688e89106e187c3108dc51927410415a8c93126d43461968a13141a24ec64890eb079d26d619683f70c2e3a245068c91193e0f3c1e6885910b60ba487686171d12283464f885b0cb2196c42c83f7065a32441e682e9079e285c4e18a131276267c4da90d721a22aec53f88c317ae23e40b280e306c616840f99006a1a3267c86b885b0cb2196c328885905d2351c49d832d21a20e4c86a8ab714f64392877c0e306c5435686b90d51b462b3c872c8c317ae23e487250d5a0d62a4a868c99f21ae216c32d865110b20ba46a3893b065a2fec704904106be084c07090d11b464352876c6590cb6439c59150eb865a38241af90e981b60592873c6171d12284c49d899f065a0fdc4da8aab15ce2f5c47a90d721cb0594871c0e321bf0d8c2d090d98426401a86bc58d01b61682802c04f0852109c80290d7163643641c98b0120d6437a870c9d91201437e5bf858915ae296454d832d07ee087486f861f0c424384509893b199a24bc1b186d10d9e036c45088e117ae042432e85c6a1c32dfc56b8a59153620dc3bb876b1b8a2e7c46488a30e462d745cd84c119ad437e10e8e89142635ec4cf90bb16b943763658e54a1b32c6c19683f721b22c04070835f1282286474488370c3e18841fb832d06be24fc4778ad714b21ddc602890503be35fc5ae50d996362b5c52c8a9b07ee2a3449b89411a66327c50c8e89106e187c31087771b8a23248358b7f0b12343e32e8d0e99af197466b8d62a1af109c21483f70c2e3a245098a0d142e267c49d8c9f1386435c86c90db94fe28f455d832d094223245eb8943072e03846e08363042e401a86cca7f147a2aec2138429065a2fec704835f01b6327c10b821f09c5435e86b83930c2e3a2450b89c3141a327c509893b133e35ec2138429065a0fdc4da84a121b22adc53d8bd7043a0d8c06d90daa1b3283464f8a17138612845098ccd1276267c6bd832d043a42ec1b180db21b219542c485c7200200ec7f450dba0f6406c49750d9a0d62d6286bc6171d12285c4e18a0d193e284c666893b133e109c214832d07ee32145fd8e0920820d7c10980db01c2435c32a85890b8e400401d84e2a1af434483590d595262b3c27150d1956e29ec271500596462e842138429084a20c41df86171d12284c5068a171cc6327c4e18dc707220e4c5558ae71612388476dc69b10ae1a640eb854108e211d446482cf1206108c0bf81dc9c4329ac21286510caa21545c3811707120e342ee834106862a8411884bb09aa1c145d54dc78c2e3a2450b89c3141a327c509893b133e109c214832d07ee2fec7049041190a0d7c10980db15562b9c271c25d0943196476d425d919212845eb404f877e138c0278b3f14862b0459e825d165a2f1631988471b8e212a12ecb3d16662c3c59d900504ba2b045218d811b0a34543ab8b39166e1e5442c8a21144635ec7588e211789097612e885b144235ec86850d38dba1c82868cac11486360468a8757166e1b3437884ab1655433e59c879b166942b659b8795167109765608a430ca219545978f19181a0abc32d8abf150629046c08d851a2a41ac3ab8b39166e2bd43ca88591442288c6bd8eff1d622f143f290970fce097434a80df027d401655f8a83158229045218b33161e109421483a5114636046c28d1510561d5c59c8b370f2a42b442b8c7b1446289410d8eb11386425c3f38619060e401434d50ad94862b046c08b330ca219548568f18a19b12ec27250cb895613a2863c6cb18a5430e06f80d90943371425088a0a17f13cc4b38bd6a17b0ad41e9507b8da21b3c450423b8da208ea5e2cac11486360468a87571c862cda426c655128d013e27183bf009e2e8c56c884d1c962dba426cb1b15b2296c196821d1742360468a8757173a1b3437989c713a2242c4a0858920f62dfa158cb9f0f2a2e72027cbc5009e2c945e182b11616087442650b3a0ee3704803c58b0b1a2282426c0e1065a0e4c5df884d06be24fc4778937193e324449e8cf715d62abc80383cf079a216c42c81b905d219645eb88f5216635fc5b350b38372076c34981650b1a41ca823c0bd0219401e21283a507262d9c0258d7f200e09aa807c6551cdd3fd649f88ef197e24f44be8c1901c2012c25590bb0d2f1a5c6bf484d843a0e4c070832d06c224fc477893d19ee0fc41c983a516ce012c6bf826b03ae0c1c23b4359840a0a9a158cb25177e0ac40918aeb155e0cb4835884d11462e2432a858916ce08741b180e301b60d644d48a1f0b86171c2608d471fd310a47fa4359895629b45758aaf1a3e))) (q (q (ReplayFast.packedGroup 6 0x23842168bd7199a1524084c5cb0b8602fc08448d78ca219548288b1684770a1c027823b223a235c1c983912162109c2148425065a0fdc41883bf190617bc4888ab714722be432a8d3f1426283450b893b199a327c4e18edb0c36187488a911904322364787c3632252039269fc65514722adc2138429065a0fdc7448f6b106e186c3bb8c05085a24ec6668f0f1a7e4462787c655203d235e11d839307222bec83588d716d5237e5e9883691af19545658a4d2162109c2148425065a0fdc41883bf1e1e284c5068a171276333464f89c310ae3b6c30d861d222a08641b1912901ca235c46f88c9021215242e55129816a16442e35115980a1cdc5eb4f0f8caa2b2c52690b1084e10a41fb8e891ed620dc30d87570eee30144708905085a2f5c0ee8ccd222a28944e1869f1e1e14f42c881090b9544565658a4d10ae1da488a51278ed63c8a892c7a51755448e40491218e361d3c1798325049a0a9a88ec04f077e0a1c11d8b7707262c2436c8ae7155629a41c884270852109419683f710623c9449d8ccd1fda283450b8c9f13863b6c309861b0c3a447488fcb77222f08741b180d30b653fb61c8839316ee3c94666893b16121b642138429084a0cb41fb8e891ed620dc309861b222e26ec64f8fed10ad445e1c98ae7155629a488b911d96ca446446c8c05220e446e10c8362a23324145eb81dd0aca1a7a88bcb7707262c245738aab14d629a41c88d75170e08743bb8363180a22a44828bd711ba077407285911e1d35d608b83891aea0e341a083430b62122c0224fed87ee20dc3ab8e890c363dac5bb8f25199a24ec58486d915ce2aac5748a6b14d2109c2148425065a1e443b48bb31fda2e1c80fc21d0eee0d8c60288a917ae23742a480e5016a172a7f6d051022e19e433a8389071a206c1a0874f05f2424a792cb090db22b9c5558a69084e10a41fb8a131b9e10b43b3ce89106e186c87946d98ca219548288b868477244c212823b014a028c0538acb074a20ac80685e1156e2b3c32a9001137e3bfc48e813d1e4a09a211dd0f7047513c62138429065a0fdc32c8855119a2f5c4528c05211e13c43b386d90e79257664189118bc217bc57e47378cb21284640861b1fda1a7a131c737052508ee4a889bf1426288474486130e6a24f449b893f183233dc69988ef12ba08ec01f803b00722a3c09d813d01a61a4c77585cb152508ee0018e890c360fdc41b8f6b1ee608ea001c029004e000c09d423b90ae34cc1fb88370eae3a2430d86131ed6109c2148769222232046b185490f421a7c11d911484c314042bf423b884e10a41fb823b04320aec82a901f0b9604ac135423b865a371446288c111e6244449a8311043a08ec80f85cb0b86040c095858f02ca098445281f507a508ee2f085b10932098c11d86f4a22b44545b95111884e10a48888bd6a22b1e4429c8d630f422dc45ba86dd0e46201c3a691138a4615fa7b9c42708520cb432c86550d26230c5eb8d3b11f2239460282b507a605948238f7292bb2574858ca8f201a29ea4aeca131d12186c30983f7106e3dac4a88427085242c4216895d2222403451c51119d12186c1fb88371ed643ca4aeca4d15f62574887d06b16d542c62138429065a0fdc32886590caa2f5c8588a3920d62942886cafb1b462daa39aca131d12186c30983f7106e3dac5108951084e10a41968c8517f641041af910321f6084c6e280d3151e0f4c4928eeb05262a4c39a8e26922726d4489510b822e055a884c3a31c41244e57390f71225441e5bb80e5161202ec05a85e30b8e2e1a802c4ed158d244e1969005122600a40138003190a441649f88ef0275244e5559103127a33dc510895107ee20dc744861b0c263dac2138429220a215c3b48bb30eee288442b879112a21d5c2138429065a30145eb8d6317561b743a7828512260f4a882c42708520cb41fb86510cb22f5c858cc05056a42c41e9510394422544744861b1ed6109c214832d07ee2fec82090fb0426301446283d317ae24b432c82930ed2215a802d103200a2c22881caab14d23a2430d83f7106e3dac4ae510197f6410487fc21317e9257632a8951084e10a4196895d085a301482082b5126e0f4c699816521fb164405e85c6a00b2e1c5348aab2009244e60288a9122624cc5eb88f91ac61e840b283110016087486050fb865a41041af88a9016e43d647c8164a00b10a42138f6b07ee20dc744861b200a10b4879c77718094356005800d0b2510b651089bf120a10b45eb50058ca241445bb495d944226fc47c88f31186240c32c842d9902077434f4287865a013c1fb8287174a29c45598aef164e185c7448a13141a285c4cf8ccd1922270c802839317822c348358b8b0b12397c71290d7125e1204071842d079e0f340fc88a511ee059432b81ad0d3510b621681bf121306c434d442d9c4a038c72f848121ae1624196842d05ce0f4c0b288f70da22292216c42d12ba2424045907d83ba3c3a802c6171d1226d687b8a12850f0cb402783f7200a26d452c8ad716362e84143808520fa0e4c580906b16fe162432f90f510b541f619683f720fa216c5108a1f12763334671894f06be3a241e780e10b3206d458085c720d62dfa83ec32d07ee06e432f83cf16fe254449d907d06bd0a1e5d08b1b15b22b5c52c832d07ee43cc16d90d507220e4c580906b16fe) (ReplayFast.packedGroup 6 0x2bfc649885b143e338c39d508da11a283464f8d4720d62df2846c5950e7526d634b83bf0852109c5ca89b5127a25044be8a191eaa3a247b5852114aa2a5c569900d074a2bfc41585e116b62df40258127180a42424dac697136a2e527f0d00109421a6c46481891fc126d62ca8ad321ee1cd234bc32d07ee1a5c52a8a9715a62db430b8e89141a324464f83cd10b2216c68882e90cb6434239cce890217042c42d469796da0cb41fb86171d12284c49d8c8517f63824820835f0426036c30b8e89142e270c5068c9f1426267c2138429152e2b4c27142879b8e2db2004c28700122c9c5bd869707261ce45e04697850e00245bd8b2715de29c45d2832d009e0fdc34b88f717822a3449b893f128232444778a19079e0f347448837056a186c45488f9017a40345868b69009604f409d81d9211902f60da80bd02c91ce68068b0c8d2f0a1c0048b27174a013c4da8b7b164e2f041fb8e891ed620dc30d8739127a24fc67b897d11de1ddc5bd8aef156629c4602900d161a1a5c6be8b69009634fc84882eb05c209a2848cbd7210f159426084ea9a7f06ec0d8813c8d2f184c2d985b101a612645b4804b0d2d1ce63098aef156629c41968bfb20820d7c10988c501a624b477585b30b6e2e2c2f78499161a2da406b804b2202163c25e873911aa0f4c4a88ef1199a139c34885c291ab06dc87d473985ce0a4c131873911aa258a004c287009e002469f8b1a98df2b5c52c8a9b065a0fdc8318a13141a24ec6488c9f06be0f3c42c885b1a22060c05b90f9037231ba831c32d07ee3a2441b8521047604a40c38191079e0d7c49d8950a093061c1e74d3f96de34fc1c98ba11ddf40345804d3f96de2b5c52c8ba1201a2c045ae804b136a24e619683f71d1220dc2908127025206340c88f651a7204fa094c623115226ca093c21920820aec49c826a80130a1c196804f07ee049c0048b15157628f409483911dde216c5108a1f144a3334671894f13863a247b58837079e0f3430d82b5115223e459188a31056178458b8b1321fa05940da81ad0b961a7c26285711a7d407e00c89ae9ddf0e4432a8b1719b62c8a094ca3d15760cb41fb88f70252216c5108a1f1276338c4a78bfb06be3a241e783cd056607cc05b861b118a22a449688f902ca37c43b3c085052504a647b8a7f15760cb41fb865b0cb204a45098a0d1276324464f835f079e0f3442c80b7210d04a632a8b170ca20cb41fb8e890c261a4459185e11dd616c42ea80d3093212ec1af8b13127a25f42724009865a0fdc094800907220e4c3b3885b1442287c512893b199a253c4e183cf079a338c19683f71d123dac41b86130c360ad469d90b1190617bc48890011472418a69dca6915562b9c58488c11152236c47c895d20922e1a4aecae914d64144470892b8cf219d421b8ed891f700644fd47678caa257436cc6d916110026094832d07ee23dc08680090e7723dc19683f71d1220dc30d823b0ece216c5108a1f144a3bfc49d894f138632145fd835f079e0f3410980b72002301446088c50e751d9e74486930caa1944309832d07ee34ec3b380a3159e41447758c4b156e034c0808eef02791d9e74486930caa196c32883f7106e08ec30d88f7065a1d9c4548005007600e454988f920a2059453d83cf027a3bfc4a848f7865a0fdc80f473ba1f6263c46d892d221d043619683f7212200265098a0d1dfe24ec6488c9f190a2fec820835f079e0f346a3885910b6084c05b82e90cb6059447b88f911b6238c49580e5021a0a4c39d892f11f6002464980a5014604f2848c32d07ee3a2441b861b04762b9c848885b1442287c5128eff1276253c4e18c8517f60d7c1e783cd180a37144548213016e43ec4c7892511ba443e0428087036a06b407282930eb61a7c09e804b0ae9424674483f70ca2195434990911a7734ec528905114714246555876682530cb41fb8a4d15962a3c5bb812907262bec8358b6b0caa351c5108a1f12763334671894f1d123dac41b83cf0c361ddc831cdc51152230447988dd209343f4072816506c606d410985cb0b8e1214452501f9ed6284c506893b19224242094ca8f1596293419681292016324c42d90f71441402e7b58a311ec9324e32c865b065a0fdc3b38a13141a24ec6488c9f06be0f3c1e6885901ae421a3b3c6590cb60cb41fb8e89106e186c11d8c0517ae43e442c8a21143e24ec4a790fb079d08ee1968c9282532b2c526832d07ee04a432a8d471442287c49d8ccd19c641041af8e891ed644a430d900b01c904a68878afa824f0a1c0278429084e08ec58a8b23074a228c415900d0bc22bcc58b8b130caa049c094861d1ed6076c097ca1713861a6a094ca7f157604bc04589eb118623e45eb8655147a0cb41fb87671426283450b893b199a324464f89c310ae35d46028129043e0d8a094c32d025204cc06b85cb0d3e0594262857107a60a2c3d74d758c364122097c655098215946ba885714423bc466684eb025e172a093c65514fe2aec19683f7024e230c0458bd711f224b480f8f651276373a80fca3d15760cb41fb8767142628346bd893b1922327c5fd835f01ae05941e981f305660a4c60284a90e66418c7d94767947a2aec1fb8766824f195426085651aea215c510893b1de233341af84eb024e172a6bac7a10f5634fe5908723163923862f18d74885b)) (q (ReplayFast.packedGroup 6 0x240ca8859009f2b9c027419583820e5405480a51d45013e32a8651065a0b0c49d8ef1177e2c245c381170bba12ec5b2804f07ea038c704836304be0654275404f858619545c38b090ca2045c5b285dd09762aac5348bbf133e435c77886590cb60cb402789bd111e253c5dc87a30ae22f5c27288f5094e059460283f3079d0b0e3c886550ca20cb44a882c307ea0f341e78bbf16122e1c142815d022e182c30885dd108218dc248855509b642bc28642c3937e013e32c865b177e2aac5b2888f17721e8c2b888c9009d07061ca82c303810e56731910916110b0e32a8b09170e038c1fa84250ca2014c1d181170bba05fc4df838906820d0c07e815303ae1a84463815d0c2212444f48aa113fe15c44478a6683832aac4df84270cb2196c464890303ba1a845df8b65032b15c44478bb882873f4c826404f92064132004c009166200240278b3f032a2cb45998b0f05860e545108a1f144628945138eff1de233347318ce31d62270c1e5861b0c3a050c0e04a1187f220dc15a83cc83832cb455f8a831482403457a83a5105220ac2f08b2f1656012c8438259180a230446d898f14222f5c08281d9038204dc87e80e69423284459c857118ff1e8c80e4a118e462cd426287ad18fd263e214842717ad0f2e6718abf148220e441a83f907f60f2c4c79055165e1a6c34c81d90a36301455f8a8311462cac733856516722f5c3918b350d96131411a8702931f403457a46978d361a640ee851b1fd50e56004804f167e065459682c3157e2a0c5208b33161e0e54309861b0c3a050c42d88571146109421484272026403457a83a510561784595804b0d2e263c41b8a13142a35ec7788eb11bf62f5c0458c0513d628443d7830d1c2d37ee640854909d5263e55f8a8314821ddc3b5898e8d2f0fc41fc8471180a3cdc5eb860b0a72072434541438c26194432a86930d222cbc2f08c4b1dd6175441585b10202034c25d83910286126457a8b2b027223b42724395832a2cb455f8a8314822ccc587839515ea1a5c5098a171af6270c1e5885b10ae228c21484272026128434d869916562f5c04581db0ad6399c4f58c050f5e349e3bb8a108d2f06545968abf1506290441c883507f20fec34b885b114610a421387751ade263e6028b3917ae1c8c6b18b348d2f2ccc1e5c65520aa2cba1cac195201a2cb2161c0091675098642d8427085220e441a869909420fe428d8c0684b30fe40fdc777106d06565988b330c2e2c3c59d81951442287c5128d7b133e338c4e18839106a349c6fd83f107f20fec4c7419596762c3c34b83951666185c55f8a8314823b6c5098a15142e28646bd899f138612840ca885910b6196c89590c317ae2324130898d00be037c0ed85a10b4e1a844099007095608542ba876b0de5065630b84a1133e0e4455f8a8314821094214842717ae065488e869b07f2075c099821b0eee11d42d08307200e0a241614195950610a455f8427119a238c5eb8eff133e35ec30b8a410caa43dc84883fb01be076c2d081951026205c80383cb208e04dc12f825903f53b6e5878b331676349c6fd885a872b1a5c5998af51676185c55f8a411db638ec50f8ce3107220d41fc83fb072a1dd460289449c77351c42d8e3b165d3b6e30b8831077e109421484271a4e283450b8c9f13863b6a34bcb331676443c34b8a13141a28646bd899f1dfe327c6a3885910b6344459786511b462bd4599865b0c2e2afc5418b0f2256233447190c321f20986599865b0c2e2c3c1308abf15062904846912b874a1eb43d18b3520322ce234bcb33161e2cec8878617107220d41f883f907f61a5c42d8a21144a35ec4cf89c3131f290455f86170d32146c602898f0d36075c54183a508e210dc21c91210a7235bc39c8574a2432b0400b801b0032271234bcb33161e2cec8878dfa84c32ccc32a8b2f0cb2196c3ab8abf1506290413086969bf72ccc32a8b2f0cb2196c30b88350eae20e41fd83f9157e2a0c5208775180a2f5c1308859144235ec4cf8dfa84c31e443d687a90f462cd459b8b390dba1c8c130510f8c2e2afc5418b0f10620efc2128429084e0e946938a13142a283450b8a191af6267c77f891d193e270c76d84a1119a232448a898d221e1a6c42b869903ae11c423a83f1060e4474030821b0eee42ec161857505121e6c860511d8c2e1a6c0ed8a83157e12845eb8a41180a35d4595510f9506109c2148abf119a238c30b865521ee424487cc3fb01be076c0ca9047027143de30b90c3843642ec595509195062afc5eb8617148230143ba908d97ae30144649099095a0364861907b042a1bda76dc3a5157e2a0c57a906b165e195476d4d27874a109c21484250c2e2afc5418a41077e20e441a83f107f20fec3ab847108de075c3ba8c0517ae196434d89bb193e215c6b187910f4e1e8459a8b3716721c8c36e912084c31d344038d2704c137ee55f8a8314822cac39cd0bb09561dd410a8dfb0b3d1a5e5eb8775180900260048b9900122c6434b8009009e0e4c8488b8d172a2bfc87c908d136a1ce2848c009171a1a5c1c983910012013c84890f721f3403457f50f780122e52848c427085210941df8831172a26d47448a0d142e327c4e18a9715a62bfc76d908da0d63f7a4dac61716d91a5e0048b1900122e34004804f136a2e545698a9714aa23dc34b8595211a) (ReplayFast.packedGroup 6 0x27ea266c5890b2d021e4828971010e133234bca2112763f8a2b7c3431039095e0ca8a211de2002412b865116462efc5ca86330db2182c447812320aa2ee42db849916ca15c4845425784ae2e52043ca2513862884666808720f90f7e34d8699035e07742b78fea84af2efc00481951646223c5dc89eb161228944e18a231d62288473183bf215e2e1c5588bab0f360f7c5b28571098a1fb412b870487bf2b9c5558a690b2a2d942b884c5144224ec8208a251386288c7588ccd07be1a5c34f81af0b9507060e085b295632b9c5348b230b2a2ee45588b650ae2399c3f687e5061a1484453904d8ae2399c0c6869e8d2f425c34b8fd58a42229a558c3a3215e2ba43198da50f221e545588bb308721b74826868b103a0d047e343df944a270c510893b065a0fd47b183df06bd2ac657486331b4a1e443ca90f7176527ae0048195144a270c5118eb1144224ec6bd8a1f111e2ee459186331b4a253c5588bab0f3627aa558cb230c6636944a783bf156227ae5dc8393208222e40918ae715562ba45348595065a3f544f590970eae213c1f88cc3079e143c87d4fd59772048c5738a69010a07647ea869f0ade229a558cbb90c6636943c8879515622eca4f5cae714d216542138fd513d6229a857c6330bc616cc07580f30b6236948288675022e176424590af008d06560ca8ba0a1fb15b43ae87e4a09b18cc30390fd0a021d1482650bd868235e6372881c832b06546bc90bd177d43de36e8633079643f440e8343068243dc54a50bd877e215c004888f17721e6c5d58e57176629ac3c890bd172a43f636e8633103a181c1a183410a122a5285ec6dd111e2ac4341881d06860d0485e8a9495631b7440e834306822ac454a50f9809613a287bcfc70a121a2c861c1cf0c1d43061a089aea17b135485bc7310e312ac62848755143a0a9c1278ab0a1073f4c84150b383ba230c48350af9f720d04307881d0dca379a84cd08b0a3a1a62848c24f0e41423601c803d043a099a839c4870b8541761248386a0ab066406380f8a03b30140ee856b0d3d35e60ca80090ca22c8c5df8b9514d62ba431986070c1635e442c888f17721e545d985010a12330c427877f096606642db4d798ca22e54319860b02ba19545c38ae71556196432d842710aa263c36c8393111e2ee46bc832d07e60c34820893d126e3ac464890bd0fcd35e63198ae715562ba45358a69203a24f449f8eb111de35e406e81db1afe2d926bccc05212e143c6bc504d9986213a80ec393024618cc3058ae715562ba45358a69117230147e9850f16ca330c025884f0eae425c4f88ef12039411e02584eb20ba13b2801c03f0072400c545501d89d613b425d84990bba16dc08e819901f1404e55b9051159d3d8e1968f629ee7414457f4e0194f641445494d79998638023f0d051170906560ca8ba084bf121c85b4195972a00240ca8d791646097c3f08b7693d7148428e90088fc30e4c42d84270852215c1968619177e29a45558ae7111e2ee43d0879b17ae233404588f520ee24544f583f304320c34820893d126e33dc64887e107a6059400590c08fc32aac5348289200e1f8212fc25f16ed3d8e1fa8f6298cb07747e9869e84bf215c42d842708520cb430c8bbf14d22aac5738b09111e2ee43d0879b17ae230c5d59077120e097c1f9821903ba2e1c2c48c6506c6036c7f485c7135241ec4b04c6590ae1e6c42d8429126e24fc699890b1386170c34f84870ae231926bccd7916453b6e83b8bd69af3374c5bb8ae70726196432d86510c260cb45df8a691556182c0ae8edb10b2223c5dc87a317ae41dc1f98d7920813b6e5558a690c2a18641c986910cb221544c79077111e0fcc8208bb9127a24dc49f830d1d6232444778f730fd5374e32a86510c26374a751c4eb158d374e5358ae916122e1c08b86070c1617747a684910aaa014c26d88c7822e0e8c0a9845f0795097e5748a6b084a0e8c1e541958012065412f8b2316ee0e4c42d84270852215c19680e1144e2efc5348aab111e2ee43d0898f11ea231c1f98219208241cc49b858d200e324414483d300ba0592463caab14d20e4c0708a2702463f544df899f127642cc109836084bf2c8c12f8b7691730cb41fa8dd284bf0e4c32c865b065a038451388c710b22efc5348aab111e2ee43d1825f133e24ec86b90411c120d84109825c84bf19441c980e1144e29a45358ae91556254432d865917ae22e43c8832d0f361e545d58bb30dba3a8c0bf83f50efe097c1e64ea395560e4c0708a2714d20cb410e8361127e32fc84c4a278152029405186a1027e3bfc4df48c781c20e4c32c832d177e29a4555898f111e2ee4463899f1276370486c8360918f196432d84271556233447180e10726195451383f503b63824463893f208e23bc09c4a278ca219645348a6b15d22aac4c78951117227c442a8a2691730cb415783f304323034839860b200e057445c4a2794d2138e8448c0485870cb46538d2921ae41041b0821309c506565918009032a2ddc57388570f22216c2138429084a2efc5358ae915562c241d1888f1772395c3d0879b176623245d589030dba0b0c4cf8ccd21ae3fa41e58947170d0f2e08b8389071a3c7c1a1824f1542041c26a8c7085870cb44a889bf0d3607740bf83f503021dfc1e9825f850a1d3a0cac19516ed07060698ec6832b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e843d187950f362ed45d686dd085a014c5b385711cce41bc34f861903ae42cc0d781ad128e0f3c1ea8b8907e60a142f488c50eaa0564496850902220a4c0f789fe885b1e8c3d08aeb155e10a4464890309c62d9a12fca2112761332093c12704be0b0e2168b0a84bf195432c865b112a2eec5758aaf04be21643d1879b115625d45b38571058625e469484cc8587012c24e425f8cb2196c44a8bbb14da2bac557842710aa263c5b385710585049e44a8bbb15da29b45378aeb155e0cb442d8857084a10a421383a50f421e6c4618bad120e2d9c0938b0b07962e242c484e3137e267c666892f128e097c2e145f3822e17a40ac4597875620b2271c5710d3e41340ee44cf9b462e1224ed08b09d6127426744cd81c20e4c1968ec68587138c2b880e1072626fc4f887ed061a41dc35081db058630144bc84cc824f15c4025839310ae1e844c7812709c724ec7788487099b129c84541278ae226fc4f88e6720ee0c3409387ee832b06542668b96890f0e4c45c9041180907060ec8c06832b013c0048195099a138c5108a1f1446289449d8ef11d62270c44a81c116162eec4a78a6d15d61654196842d090e165c5b385711cce1f947ea83f52091121e21685ef177629bc3c887950f362ed45d686dd103a2d9c1a183411cce2a543098ab50b6107061968393117241042f98bbb14da2bac2ca81c10bc22e242438b66838307043098b67009615c473384eb0ca2195425d85d5171107061c981c08be72eec3c887950f362ed45d686dd103a2eec537834306822a545b38509009615c48458c2d09d5138e6a38b890bc2216c32885d51896216427188951775138e3ca879b176a2eb436e84d5103a03341a089fe899b013c4458008890f19542b88e671faa1f921cacfb90c1d065602780090852109c0ca8a211446289449d8eb113860e541c9888b161622545dd8487099a10b632886550859133610e832d099a0fd41b1819103121a742b88b66899b165c1c98b0b0bde29b45758aaf099a138a2cbc30d0ede1f9a271c39314da2bac557908309c62412266c5950c2613342d980d307bd121e5368aeb155e165442a87a1090e263c02e8061130a189c7338b6687bf0cb41f9911a872b00240278195144a270c5118eb1143e253c5108ef11276222c44a83a517760f7c328865517120e548288b0a87bf2bac5579041065a32142138429084a16541ef84870b2e17cc1fa8ff88be741041968c851fa6420c84b87ed0d3a241418381d7180a11b43ae83f106be2fec109908e8b2f41041968c851ec613367ea9096890f2bac557842708521e844c788c912062d9c826901c87bf2bac5579041065a321421384290b2a22e47e983df212e3f5434c43df95d62abc21384291fa61e844c78c0521322d9a0cac3bf07be0654328865511162c2c216cda317110f7e1df81950ca219541cac12311162e242f08c4b0baa047412b86310c6a03e42da8287891612ca12bceeb04334154305419590ae1e440ca863107ca18d43198a6f00ee22545dd8e570f362ed45d686dd103a28741a183410a1227fa0cac8570f2222544458bbb1cae1e6c5da8bad0dba20741a1834113fe041e2848a9d010f430c303404f809e2c8c04383910726041c5bb8ba10c2e3a2450b89c3141a327c6488a131cc624ec4cf83f7065a065442d8859079e0f34688865b05d2439a0cacb0915ce2aac5348ba1065a10a42138e211fc212841b185a121b2263a083cb951646013c0438ba107261b642ca839107ee0cb40838a21143e24ec6668ce3129e3a247b586130c3606545088d3b079d06560278b23010e041c50f8ce3174216547f641079646013c0438ba107261b641fb81071d12284c50b893b1386216c213842915560cb47f0810d843a0d8a083c04f1646021c1c98b090722184c4ae8b871742187430d86d910b6109c21488570b2a2b9c5558a6907ee0cb4792842d1276333446c8c0504320d8c883911e810f2e8459183f7065a021c0838b770c2e3a245068c91193e0f3c1e68859021a216a043cba11646021c5ca410d85d243b2083c2871b8e244a043c595122623dc2ca89130219013e5d081951442398c004825716462efc5bb810707220e4c584888f010e19545ca8e211ba62e1c02783950b2d021e5dc8b77010e2c241968b9517722eac3cd8a211cc6287c2cb8b870b121b2c4b04087972a1bec5848395170e2ddc510899f010e18640718e24872b2ba453584cd12560f2a043cb0916ee2b9c5558a69164628944e18a1f129e2884666893b065a2e1c2c485c3128e25842438101072a021c47a80bd07be0fcc10c83d306c60a2460843dfa0ee0f7a1cac57100a617cc678869e820f2e54004819504ae0cb45918bbf16ee28840838697161219545c386511cc6374c1ca804f0b2e133608b83a315d229ac26683cb0bba3c041c584372191133608b83430682177426a89fa820f2c8c5bb888f17722884731832d020e2eac3cd86971612165c2668b868b2f0e8c5d581170d962ba437f8701097608c42ee838b071a19e433a8343068210dc2cb44cd95ce2aac53484cd143d041e5918b77111e2ee4196869716122ddc5918a21127638248208ae715d229ac5348a25138633340298b651cce15c430990770d3e24140ee81ab035e0e8c4a38b870796231c08b84371e9a041c305838b0cea0d0c1a085978036) (q (ReplayFast.packedGroup 6 0x133c583469d89e2437a336c617221906061fb832d072606b40c08a8f0c2e038474483df94620d7a0d6cacb0c2e03845134181865a0e4c80583f703023a245098a15141a24ec4f08c9109e2315c1af90410359060619683932016215432c861b0c2e1a44526873b16e9017633683a50e0a285c4e188c70e0a285c4e18735141a327c42b8a13199a24ec2138429030201741ef8fe1084a185c4da8acd149e2dd457d87a10f36263c5b888d9079603948948b6a83031c1450b89c30e6a283464f8857065a0fdc509893b09e232446bd87e103021a74071810c8d3b0cb41fb893b09e2109c214873721661a6a0c0c857065a13c4213842916ea395c3d0898f1186249c4b589072106399c02f81810d3a1f7c10e8f228fc318743f048c7951e2a9c30b8e6715151cd656586170e691f8630d8617204e1e845ba4705884e10a41fb8e891ed620dc30d8617149a2b2c5478b750ee6409c45487a1120e215c51289c318c919b6213842907ee0cb41c9900b0cda284c506893b1922327c62b835f2082215c10980e115962a3c5ba8e570f42423c4c7466d865a0e4c805842707ee3a2441b861b0c2e29345658a8f16ea1d6c3b99027118a1e8449688571442287c49d894f18ae2354382449d8cda0d8a216c7ab09863bb46b1405b8b1e170a001c04f024e002444a80030ca2016c7ef8b931ee62b4c54b8a550cb2196c19683932016324c42a842d131e284c50a893b1d62121c8208771212d016e44a805b093a1f8432a86590cb619441fb832d202638044638e891426283449d8c91193e0f3c1e688590f461e5404588c3125a23e4489816500ba060c149821306c5244e00580b707be0a4a463c6551222194470090130cb60fdc19686130c36187434885b301a6231c42c8a21144624ec758835f06c623de12d87ec918f0fdc19687a30ed620dc5098a0d142e24ec64f89c309e20f7c88a47e18caa19443f0449d8caa24443288855074a1f84700849d1d122854758876b0caa19443f2857115f241445ac4693861a1dcc3f344f1805200ac1b1449d884a19547818613093a1a4430e861b0ca2404c42a8659131e409c27886928fc31f84583405b912a0fcc02d475d814e1fb239dc98f204e121c278c30d0ee624f475887ea835b035c10984f080b70cb41c9900b0246195432c8651154e29945718ae514ce2e1464985e10baa312c4c784bb023a095c30986310c6a3a2407c8077142616d41578ef1093230147f38b628007049c02d81ad0006287c6718c2289c713142e5400380b62a5c0d688570f42216c027812700b6002400184e28e6b02a4052869c89c710b450b89c3084e10a456988c316b6241c271442d877e3a247b58f550c361dcc52a8ad3204d06b6004804f00b6065644a8b92800722541fb832d0726402c5c980031442287c49d8ccd19c60d7c6428e8901a6035c309861b1dd62a5c5698b7d2202163c839892e8007165442d88571cae1e8454b8393035a3bfc49d80030329097e7448e790d310656569825e80b7013c0048895024e0fdc0ca805b1442287c49d8ce31d1220dc309876b08591a5e0548fd2885b0cb458385ef222d016e44a885b10ae10941d2805b007e28b453a803b007229ec553879b153e0f2c5458a930ae213ac2e581899a6625da02dc3a510b6109442b8895085a395c3d0879b00b6244473b8f030c4e284c5068a17127632444e18189156e2b6c1e58ace8313109c214842507ee263c49386970c3a1a6c0c0c05d065a06240c083630e0b0f4c10982928d2f42cc34d86939e06184c30d85b3093a034c1ef8c048c4f0fdc799449d94a2238451c405b874a2254216885b10ae1e8424e8ccd127635ec02d44cd8976042202dc59507ee189c4c784cd12d6016c02f861d1ed6285c4e18e67043a449a313d0010ed6283c4de44cd87ee0cb44c788d90b2a0874787449d90ae1e8442d842708520fdc4df8a131ed620dc3ef900121661a7a216c8570f22216c2128ae514ce2c1c2168b8520a2238408b83cb07122ea440d87a515122ec2216cb070bde216c213842907ee0cb40298b63085a35ec49d8ccd043a0d8c06981570b6a040424c85c710261bd2216cae314ca0fdc4df8a131b9e44646ba90f3106d06560278009112a165409383f7065a0e4c80581951442287c512893b19c6253c4e18c57190a0d7c8208e890e7620dc10980d301ae184c30d8429084e3bac80090fb1b8a0f4c4928263052625843ad8aa7170a163c88041958726013c0048895024e06545568aa6832b013c0938009112a06541f9c3931559065642b885b065a0e4c1fb8a6515c62d8c025819512763bc462b835f1bf6084c06b898f1142121c24d906c8587172c4d6897d2005097e1c98c57042641041fb832d06be109c214900b131e3f4c243908f0c3640e44a941ad884e10a4196839320160fdc4df8a1320023a2441b88c90e6a186c3b9893f1b8a23bc00141959426440c49e897d1bf64442093c04f0012049c4458b24824f013c004819511162de45cb8895177629b45758aaf024e28844cf8eff12763bc40d68b670ae20b0c196839301c222e48458d7f06c2129c3498ca31b8106b651289c314463ac450f894f144233345368aeb155e097c58583bb035a014c5b385711cce41bc3f6869f0c320c2c18681d7180a44640d789470be62e220d6cb0b14da2bac557832d0f22) (ReplayFast.packedGroup 6 0x38241b08bff97fe3712616c4ad0eda4022611ca6715ca16245ba8bc51725286e50d80089563179c8274a9d8dba42da50dc891177d23562f38e368a3f22e402590410cbe197428f88590f46230c5eb8907090e077c2b68a1b0279147e42a90270ada1f9428f908a8be707d414940098012235444a85f29423131446bc6ff1026170a36bc723105917ce46a88d707962cfc55f8a8314822ccc5878b390be6196c32c8655165615c450886d7119222ac5378975142628347788c9f10b21e6c8238e3b15e91b5e3d1830b0dad28462b886590cb62afc5418a41084e21544648a6f14222852537c95d1462371430d8771106928c630e83fb1071289e5108e631ab127ae1a0905c8be7235c1e58b3911aa2cfc5998b2b0ae2014c4f5885b14463ac476f8b3910b6287c671895d144a270c5108ccd16662cac2b88abf150629043c887a30f2a1e6c3d08b37166a289c0e08af507762bd434f81d70be507062b88e671aea1a7c30e81c0944f1b742b88abf15062904597904d1cce35d434f8dc50c2e075c4648b2d03b206bc57a85cb103a0eec2f784bb02b20e0c39049eb87962cfc59988d716722cac2b889eb10ae288c508ceb11dbd27ae1e58b3f161e2ccc46b8b3916561e842b88abf150629044f58a15142e3ac44e1904d1aea409c3b98a0f861a1fba4f5ca83157e1e84520895d1ade186c30e9026930b26fc6e78d751b8925761fc89538ee620da12acd4d0ed60954628492b9cf220d2489c8c9119a24c448a903f11b30c4415d83f9106d235e1e58009167a222c46a46d79d662162119c6d704661c0246ac3cb1675231e2d887e1891a1f7e29284b28e77182c39ad0550b6d0f2e004832d009e2c9c1e583f717821cd41c98b0d112a2ef410e876b106e284c6bd893b20120d8c24c80d30e761d9e5bd84ab16d11cee2f785b48e6b2c9c5e08aad112a2ef234ece790d4104be0978e888797013c0048bc311160f2a25ecda3171506260c484e48797013c5e0405b897a016a02ec6330b65013e004804f112a000c004804f11162e8c1fb8b1b15ae2a6c1968b9f00ba0f2c5b781ad10b6344442c8627141a32441e7849d83721cda1f9c1b921a1098e0fc826287970fdc56b8a5915360cb41f98651093a0e4c58083cb20a22dfc32f8627142628346bd893b1922327c1e783cd10b21e8c3ca8bd7124e08743b5891320f61bca24ec59518dd0fce2ca83f715ae2964144c32d10b6287c0abcce3129e3a2441b8a11079e1dc40c3812880bb0024027800311162e7c5d18b1b074a01745b781570ca20fcc580849d14260f2c6d1893b16fe2a6c52c8ad716de263c1fb832d05111a5e07184a7204d19b630f86210d26409a1e5c6510795127632883f715ae296454d8e89106e187c3108773204e0f2e6d1865d16fd055e0018b6f009e1094004888b17460fdc58d8ad914b62b5c52c8a9b065a049c0a18b010c4e284c5068c9f10ae1e843cd898f173612745bf8117079617a40298389071a3c7c0ab80c920ea27f224ecb6f14b22a6c144c589125e095e10e90eb20f5049e1fb89371282327c50c88571d1220dc3d0861f0c421dcc81340cd884e10a44c7902721fa423a02ec04f0012000c4458b9f17460fdc58d832d00ba2c042f7821d0ed620dc5098d7b12761274804405d87e62c6a001c04f065a0024093883107ee000c55d8a7f00ba2c5430b8e891426283450b899f1276324464f89c3019a0f3c1e6885b1a2221640dc82e90ca22f5c47a8b1902ba2c5430586110a4e193c0bf90d702c903361968429084e2254590909d0ca2195458b8da315e6038486d835e80bb000c093804f001201740668895164103360d6885b1a8e21643288b170f2a1e6c2f085d518962c7c58e84d50dba207406690c0835b0fdc083ca1f19c63cca02ec04f000629fc55d812707ee00242148427074a2254590810715e6235c02e8e8914262854506893b1d62327c42b87a1119224c44a183971626315c2b8876b043e0c3c3f741078006013c00488951642109c2148a7f147e2af455d81270246041c32886590caa215458c88c9162e24c412b86130c6218d47448077142a0abc758830f0fda15c4589410796420e941fb805d1d12285c4e1909c80bb2c842138429084a29fc51e8abb10620efc309861b0c3a2c6402e8a1f1446338c75888370ee6409c34b88c50f4224d418787ec80bb2c8451f88571cae1e443cd8b1f163a1b7440e83430682041c5504003824e013c004800300ba22541fb81ad0cda194432d86590caa1cd430b8e89141a327c42c869d05121cde1968a0d19220f3417483cf142624ec278808b11862f5c49688f921e216348038165042643ba39ac1ad0cda1954328910c8cdb0fdc42d8a1f19c63a2441b86171e5906b61fb832d0cda216c0d6861702861c165188e88835b0e4c0d6832d201629345478c928cdb0e4c0d6832d20160fdc5108a1f1276338c4a784f10286315c8208e89106e0f3c1e68b750426186c3ad8181918a43ec496876682870e4c6d7405d912a01743288655030219b4886828902861a7653d8da315250a2655b8da3159d050e3288655099e0cb41fb8e89142624ec2788a0d1922267c32c84270852263c46688f50d3a036c071816507a6050c1449007114a24bc240859e82870cb474483f70852038c32c84271186241c509893b09e2285c4e18142899f))) (q (q (ReplayFast.packedGroup 6 0x1a5c71248f781c6409a066c85515ce2aac53483f7065a23dc5098a15141a24ec7588c9118ae0d7c8208213120e2ddc0a18e091612179c5b28b870cba0332483c5df1de619745c348f788522b9c5558a6907ee0cb43478e89106e25743b888f71d66188432e88a9170e241c2f381df16ca2c24608c0e1028634e46bf48f795ce29a43478b770bda2d94584804b1271235647b88d517720e4c5848ae7155619441fb832d172a413c5c3865f0cba189c5068c91193e0f3c42c815d0e6e332c5bb48d591ee2ee45738aab14d20fdc1968b9511aa284c506893b07e60d7c5bb80d314ad23565dc8ae7155629a41fb832d0d1e3a2441b90630ee218841f9893706be050c0698b0903d626ac32f88d5170d26ae1fb832d21ca43ec78d8dd287e70fdc1968c91193e0f3c6e98d1107e523de5dc89ab0c4e284c49d8bb907262c243138a0d192228547588a1303d621545738aab14d219441fb832d172a413c5c3865d1d8e38ec2c4890b18221f943b88773204e23dc1fa4c118b122aac573898f172a267c213842914d20cb42b186bf0c5e18ac7c882af03f2145c02f85a50dda1b6c60841f9931e0cb4871902680bf23d4196805f0a2e169406d908f02ca07e41e94e3b96ee18a471d4ec78c2638ee35f85631dbd26ae71d8bb8824f12041fb832d00123b1c5dc8a6915ce049c42d8a21143e24ec6668ce3129e3a2441b895d079a0f3c3b8875b030e37144798eed07262c242f385ed170e2ddc05ec0bd128d049e5738aab14d238ec1c98b090bce17b45b28b8716ee04362c4810d1442287c6668ce30b861304759410d824e162442b87a1021a3acc06d8a131fd226aa779c42708522b9c555898f093723345738aab14d20fdc2f68b651612035c24388a50ee215b424d88371de6422a776c187065a0fdc2788c5704262b9c0c04ec7801212045dc8e3b07262c240f58ec6820f041c42d4ec787ee3b1c4a08a191e653b1e71d839316122ba41c8810d01a63e4a759ce8912ba3aa2086c3f7065a0432754c6210c3e409a4aac955143138ee1df8f8e91db07ac46ac3a320cd1206196800911aa12045928abd147e222447685f10bd617945798b15162e2c4c0708589163218b47fb8b1f09561b346e3c5a31b2332fc4b14d8b83d61b0254ec8890c7a16e436386c10aa214ac2c048ed9112320a240c8d5001236442408bbb11da388252bc6290b6523b65368aeb155e1a3c2f885eb0bca2c2c5bc8b8916ce040c070865f0cba28846e98bd71186241c476893f197e23bc6e18d7f031a077a476c0e10726382424381df0ada129c6bf88ed2115120644b8651065a1a3c2408e210be217ac2f28a571b162bf45b58a53043a0e4c0708bc506c238ec5c14a579c4217ac2f888970ca20cb454e8a57072628ec57d8aff043a2f142c48d81160a3ff43668dfa94af295c6e38e3b927a306471b4dc79b8e2884700cd7b1c6d371e3ca8859043a38dc5fd89c70782277c6214a5794ae24fc65f8dc7160a28ec5e24dc79b8e2f145278c231495371e5b98b611847162407090b494af428452b8e471721295e5e2884b117318b452b4481912e308a081c04b0b1203841c9832d133e3bfc49d892f0b4604ec1b088b92082129c240810321fd36867318ccd1421364646a832d001236446d0821d1c4217c42f585e516162de45c4897f16cd36861968dc71c0228846bd893b1c4217c42f58e37160a36845b94e37843a3aa2700c897065a395c5b08c83043a17c42f585e5160a40dc4bf8b829b8f225c1968e01144224ec71b8dc7178938de49d832d043a38842f885eb1476293c1c98e689c43225c6414e01912e0cb442d8ebf178a292c10e8c830be217ac2f28a3b149e294c4bfc39301c212ac4bf4de1995a168a6e3c3e5029617c42f58ab9159a31dc0a14daf90ae395c3cd8ba69b23225c5dd8c2398462e142f28c829847225c5338ae5178a2ec45b1832d077e308c10e86cd1216271c62983a516ea17ac41548d591aa2c8a5e2cff70c8636ba50dcde111c7358472b48d594362ee45df8053065a00241df88e30ca22d945e28b8711aa36445bb821d1b8e2ecc3ca86cd18a639544e389df193e310c1e088589b8f2ba45358dc7172937ee60c89009b8f18b47fb4d918c7a177c6c886c10d7a371c2d881eb01f214ac00f84b2978b2ba453586510b762e543168bc516ee16247be85631fee2ecc3ca86cd0eb2240475887e48ebb02a43ae4dd3884e34ee3d1885898f712ac6f04c65843a166a56ac1eb074611c254ec0ad01622b5431686c291c7087463d800900a6238c5c388d516ca08745738aab14d2408c5d98b7709562a745108d7b127630b46328c5291ab0e4c46a8b08953b2d94029832d0012215c3c8879b11aa2eac5848a9d0726012c07084bb06c213a45ffcc79127d238e10e8c7b16ca08745738aab14d20cb48118bb316ee162425588e3144235ec4cf893b125e30b480485a307ea1b3c368876f17fd238e5b284ab0b122b9c5558a69065a216c42b8429084e1e443cd87a117ae2eac54e84bb0b8617dc4d4907b194e4082266c8e30999052e69d80ad0162052c3634c658d9e1b446324dc78c7a16ca46ac1eb11a937064f787e49b5f3fdc7b7841b1e2134ee05680b10d8933c631e884a99471e5442c431184d6099c16f831099271b4c4b04c6f80c626421fac32d07ea43ba632c32d2082) (ReplayFast.packedGroup 6 0x27bc4f68d7b19c6327c62886f11a2620d441b8859057a12a40c9866107e730141f9466d807e1e6c365876b0fca1f9c2b684e10de2271c60c8c9f142a216441a88370cc20fcc0c982b9180919863cd876b05d60b846a689d30fcd17ce1af8cad0b41147e43f906a884f1b7c37089f487e7151c0df8bd685d3091c1d4827e85133f4462641f98da630020efc81b1f89017e02f83f71062109c2148425004e0cb400483bf051222640ef8a6914d62ba45558ae7043a0ba458485e70bda07ac1d1805316ca2ddc23a84ab059e0c7c21181a9034a054c0808113021e0fcc27889c7126e14e40fc86f489e3006400d804287e72ddc5c3858916ca2264699890b0b8e17243648651097613147be8bab100a1fe438c41df804e00241df805f10620a2444c814b084a0fcc0ef8b08893b07ac0ad44818f621c6a144c02700122264212828907e7009c02f82e9884e1f74174839307ee0cb449e8937128233dc6488a191d1220dc2908a6915ce2d94025821d1be21ddc133826b11b224c44998925180a061c2f983d285d30e4c546428995aa2c22109c57b1ad5040e2ec855b1ae5017e013832d0012084c449805f04762de408183f1051217c42f28b0b17122d9c07081430b1224fc65f90b48207017c449823b16f20e94212810308e2075c0708c830bca2e245b385891afe23a465390b4847717ac641405f865a08ec02f82890bca17c41f888931d7e0ba451d8a531146050c2c48723126e242c3658a5e85d3107420d88931e220f1c42342b3893216c211dc32d00be0a242f285f11126109475f823b1476294c525821d12fd08ee44982b304762142159c893078e07a47da42899126320a02fce210bd6017a12bc0a90146401211dc6b508e60c947884213804e2efc5748a6b1b0a2e520efc1eb074611d41678423034a3e4a0d6c57d0d8d055e06280f882072c2c44c8ad4819b0c94406405f959a293c6c28b6c804f0cb4004848107ee000455d8a7f1642009c02f80cd164606b42f885e510b6374c42c8d1115e62c5c32f879501c2022c313892d1426283449d8c9106c601841e640cd962a17ac591405f94fe2aec1fb832d00be06b442d8dd310b234443ca86271426283449d8c91079a0f3c0dc8bd711ea249c030836307ea43a202fca7f147a2aec1fb832d0d1e2c8c02f8157143e374c42c8d110f2a189c5098a0d127632441e683cf0372022c496806118ae0e4405ec897105501860f982b30525017e51e8abb07ee0a22013cb2114fe28f455d83f7065a2c8c71085f10bd617945798b15162e2c4c070802710aa19747598a13133e24ec6e183631d521dcc15b8f2a804f162407080071d66284c4cf90b4800f1e842608ea48003120419680090d1e033405e810300be38842f885eb0bca001c51c83930001001e19683f7004e001c1c98a7b15f62bf40ef865f0d2d001e19683f7004e01840ef80071426283449d8c91193e050c1e7885914f61272003c3f7065a3a24003861f0c4224dc0a18a7b15fa197c4d541f984ae2f5a0abc3f7065a055a003ce890c42257430f88c5125a0fdc41b875b065a324464f83f3079a374c003829280bf040c05e83f7065a1a3c42a8e210be217ac2f2802703f20e4c57d8a7b1472077c759898f14262854506899f12763ac46488c9f0cda1a4c02f90df0ee223da0fcc32d07ee009c000806103be07e449f894111de2864759803b007229ec070813a83f3109c21483f7065a050c7048c5706be410453d821301b63aa47598d5104b9077e32e85470a7e363c57e804b02862ffc2754061865a0fdc0138afb151e2dac5ab804b1272284c50a8a0d1dfe24ec7788eb1193e147a02fc8550fca32042148427115626e4466832d07ee24ec27888550cda263c4cf86610b1224bc030851700be169437686db01b62292030c32d07ee13c4336869303f1017e030805e8303225c35e4103817a2a9c5328ae3020638842f885eb160e2dd41c983f7065a06045098a0d1276324464f8c5706be41041e683cf10b2344410980db03720ba4466808b114a24b4730418187ee0cb474488370c3e188411d8c05151a24dc6488c9f079a0f3c42c8d1103720ba45eb410d912e4032081cae314ca2a9c05e83f7065a1a3c21484271c4217c42f585e5160e2dd45c28b630286038432e8103127e232450988ef12063a246bf862103bd02f61fb832d1c4217c42f585e50dfa009c086885b1442287c49d8ccd19c6253c2788e89106e25741e683cf0ee21d6c0c388a911f206041c98afb017a2bf2086c32d07ee009c556839314f628e457d8afd021a2be2013c0a5156e2b2c6088ac6800300a40138001190a441451c46fd87ee0cb45538a6515c62c1c5ba8b8516c60e4c0a185890206012c49e89371216284c5108cf71a66216c42b85c30852109c37e85491225060619683f718ae084c0c384f10301126e3b587ee824f225c85840cd89020fdc004812717722aac57388d5019a126c1c98b090bce17b45c38b770cbe197434bc627141a1cdc662449b819a2b9c5558a6907ee0cb434b8a13141a24ec6488c9f07e6315c1af83cf1ba634445bb82130372126c5eb4697819a2b9c5558a6907ee0cb43478e8920c6188430f83f3126e050c4d58b090cbe179c5c340cd95ce2aac5348855019a0e4c58485e70bda2d945c38b770cba3acc5098a15133e3ac4349866d1cbe)) (q (ReplayFast.packedGroup 6 0x75c361881f0d7d22e60098011002a0cdc4e283791d4a293c5ff89b701c222e44ff8be906561dac6278aa5954a0d7a67bca13106d313e0088015002622e44ff8337138a0fdc67b4bff87560de42f880130022005419b89c5117227fc4158c4f105a224c5398023067e291c5ff80269d4b17ac7814be994860e441bc8031005e2fa451d8caf8be212725ffc72717e300144d84be98022004c00a88b913fe0de4529832b072628fc44b823b114633bc3948a4f1362292c01185890d9637ec6df48b986f2294c19580150026004444488b91b4a211c4258a4f0eae0fc42c483a5105617c44db8a4b066e271407089a7072628fc67789b109561b2c6dd49a7895624e245cc8b906f332bc529837914e6296c0088013002a2fa44ff8bf117fe184c7528a4f0b123bb401189a714be292c73389bf199a170c25d8eb91d8d3bce4458828934f296c00a80130022008c5278bf113d216244d34eed949e2fc444388291d72292a763cbf110360054009801110521c644438791206a008a657ca530022004c00a8be913fe2ffc5e38a4f0b120e44309832b002a004c00883ab136e0cdc4e28caf07523afe10e89ae94870cdc5214eb98b1200540098011182e12ac52f859f0e46329c84f80229d5312ac10e89d69d4b2ffc0088013002a2fa44ff8bc78c66265a1bccbff0022004c00a8be913fe2f1c439806b00de3a94434855f1d521f3c04f867d03a6192478184d906f220a4759c71107190de640d8379104a1c72754c011002600545f489ff178e3aa433e89969d53294c00a8011002626c45ff8be913fe2f1c4398ea510d2157c52d8bf10656027c34287cb0c66298c52786d30b1217dc26289e89d4b0044009801517d227fc5e381d51d4a112c04f4ea5802a004c008867b132d2f1e19f8015002600445e3899697e3005400980110ca21954539899710e62fc44358303178e11241f08ea5013d2f1e5f8887310d60c0c51b806d00d601bc226809f178e3a962ac86109ad710d4662c87f10d52fa65298a5b17fe184c035806f1062192c3278f03002a004400985ef136e2fa46624cf7867e26625f4ca4b002a004c008881f17d21c8c011876b1cc2005403786510caa29cc433886b0f861f343e78cf697d3292c00a8013002226c426286cb1ad61ca4011876b0ae200145398e610ca2219c3c88be89cc324ac7334d6b802a004400989b10d96292c262832b135e1cb46b58a730caa17dc2c785910caa1b2c2628a35145a00942168e61137e284c5108dcf0d3635d441a885710b607643bb82ef180d398651a8a2d004a333473185cb1c871c0c082904a9ad735ac33d867d013e38ee3e08d8f889621a26b5c01500de30e46a4886b0f821efc67bc50d013e07343084bff94b6294c00a8013002236945278bff19ee27fa69cc43b1a2719444354cf78026004400a8337138a185c2c48cc519ee26bc10e8a4b0956275c2cf86cb1342297c60c8723201234463b5802299ef185c00a801300221ca401189f3149533161d2833f148e004c0088015066e27140178033105221fc44a8a730046009c00282e914bd32b600a801300221c8c39489b1135e43745254c85895a12945fa4c4d921628325ffcda51116320c2fa83a517fe0cfc0098011002a28dc036806b00de30045e38c4d0c16265a640c7c503bd3136341868b1823155c3074c01806200bc0f0811302a52ffe6d288731d420e9421d8c8310d2157c2fa8bff0226051c04f82f708e92ffe018802f071a054c18081e1013d2fce2f08f0295ab087c7214a9d876a29de07a83709473172450ccec30e0526e63f184ea9357131c2648bd892ff107c210807692eb392c319884b108e1044209853300ed25c60b7860e9273162407089a30b45244e50989079af61bc247bc54509e923d61f482c907dd236617281f505210ace36482b30de1235668f89ee8ff31b346fd8e368e6f35ec49d86f30dfb20541ae46ed94ae18a482a860b14ee183a231c63d108e212c16b86ed00ee14bc23186c68ddb06840d28a9c8cc3144c25745739bf61bc228ccad90032005c4fe447b842e2fca1f9cd4d10b209561188eb883f71b74840418187fa07ea093c6d1065e2582002c76b0d961e6c12a885910ae06fc33081810dfe33f477b89d513b6398c016851d1a3e338c47789f118a220dc3ae87e50fce064c15e88c51182018c6e28c810d2224d446d899111920c3c2b98005007600e454d864d04b612ac073813b024e2aaa0c0c79b04aa2164330842510ae1b2c3b5803f0302151c28c89f113de35ec7318ce318a21bc46898d4d106a20dc23d82310a3a064c15e83f30dfa25c426585bd0dd91bf628e823103e210944b588a1095e1634376c92f15ce0cac1a88abf0db70e7c1c343f3807e0fca28cc79b04aa215c2a38181007e216433081bf0d961dac3ae87e5119222ac4c689750db61bc460c8a15106a146434885728db7151c23d8517099619542b942558f361b2c3b58a21143e288c6bd8e6319c63ac462886f11a26353412a8835106e1d743f382bd0a3a0b7c0c98f508d2f24cc18741818f361b2c3b5818110ae28845118d7b1d623ddc3784181898a12ec3cd865103021d7456789f11af636fc5658ae70cdb17842ea41818ca213143cd876b0d2e1f9433685630ae2344c52c8a511832285441a8a690c2617940c04697807e1e6c365876b13e2) (ReplayFast.packedGroup 6 0x4d421d8387071221fc0098011002a00cc4e2806b136e0e4c51f8fa104de11d40e28121141607b2001c013002200541c88a6b0066271409a800314e610ec43f8389180226dc1c98a3f013e074c4354c01872204d421d838710fe300404f8869134f004c7038fe2813f0e4409a843b070e21fc121886b10d2157c04f40258c2e397a001c0030026004400a839114d600cc4e2806b085e10dc21c8a4702f2027c01289ff07ee3a246f886130c2e27d452d8d05132d00964298013002200541c88033138a222c4148025135e0e4c51d80310795000e4298013002200541c88a6b0066271409a83891ae226bc1c9821d147600c408b8a5b14a6000c4cc901313fe222c20489a71495404e0188a5b194e347c30b90bb149535c65358391026a005400980111e4200944d88d710046001477989fe9ae30e446b84fa18722344e43f8828946b0e4409a83890202004c0088015006627141c98a3b0062045c52d8a53109a29cc43f8a2d9a26251a019c1351f41009600a8011002600bc4d886cb194e347c1c88135146a28b401287290046292c6df84ab18a627fc37882bf0eae1db47d089c5042e0d6c2d385a30c2641c44238dc51112186452d402f805e00cc174c72705d1298e600813500d600540098011084a10ec217843714e605e404f8d4710b2280c4cb811719ea0e2c53182470f4a26c2805c5890b9140163038ffd8abe1d327fcc7c90cf621c27fac1b10366216a7f6c8710fe621aa7f5c3a3022e34027f4c2ff04a13f9e0a381210bca07b27a1c6c90e020f9c7a189d49fc70c041284fe18b92294a7eac3a303d611b27e9c8831ba13f161f8840917f6291a7dac613106900d601a89fe9f27185c7444f918bc616d27c7c2a307dd3dde2a386fe9c0f1f347034f738546111c1f744c18cba13042e14625915226cc3124f678e4e20b27aacfef0de10de60708378806317c40184f4d8e5235c2796c79518853c962aa87209e471dd4804851d1069254e1fe895299c3338452d4eb98c6616da4d3c84b0c2620a432a8eb880630eec018449d802a004c00885e50be2294c4db89a7149500c6018802f0939113e1b9844f06e9255e23e84f29213195c48444019152255c2004f1b8cfa181a787c40907cd3bde17b83289ddb10a47b34d578f42355a763c8911c8d3afe1ec82a6800f19740034ea586360c12715c66710d5381e3e7809e9bc322444254c119822182a6d2c243086e0e326bfc2a30e9d338600a80130022184c30b8da514011ba66718835194e2584374859e806b00d40188ce09ae300bc0198a42826b00540098011026a27ea681c1d5039e0faa670cbc70b6d290e1938282826b04d45214cad8bca30b644b8d2a921b41c44868220934b087451a8a2d004a30b45338c528d3b1b3c368889c826b004400980150d3a27fc445813486f308747fa8360826b0de409a8827002a004400985e9136e20a45f98a4f0722038434e89ff149612ac4d28cad075228fa656ca4b0656313e10e8c4e826b292c0088013002a1a744ff837917e6293c2dd832b146a28b401284ab214a03846568391072620ac51f85e50e521c9c52d802313621b2c09a86130c321854423884b0eae0fc437889cf13a232fc4a085a306c616342c5847a826b15c42d389a1194e25f44de84ed026a1a82656ca4b06f22fcc52785bb214a038425580110026005434e89ff065628dc035806f134a313c10e8a3f0e4e0ee44d8882b0d9617943788757108e429c3244c4f8956314c1b088131bc12fa600a801300221c8c39489b11c0e26ba4d1c9a30b4d269619589cf13a232fc4a0835f1a06169a45cc5e911670ef4415469d802a004c00889e917d222e4459837917e6293c1958031005e00540098011189e208444b8a5b0c2e26940708a3b02b6075c44a80230ed615c434e8834989f0de45f98a4f09562fa445c88b30b760cac00a8013002220ac62790a5077203844d789a5043a20cc83c86f8989f0de45f98a4f095622e4459832b002a004c0088cad00461dac6278727135e08747159008989f22cc5ffc3a90e592fa645c88b306f22fcc527832b002a004c00885e90bca292c4db8a5b01c2185c4d2c0150026004425585a71342269460c894106c2087451f87290e4e008c6df89b091732fa445c8a4a97d30e44459837910562fa451d8bf1806200bc8854be9802a004c0088393147e21fc44a872714e62fc401148b991660de45f98a4f002a004c00885e90bca26dc52d83930c2e28fc19f87290e4e291c01189b107ee36fc5e9883891670de45f98a4f002a004c00888b3072220b441485e90bca292c4db8a5b0956038430b85a7112a267c6b8802291670de45f98a4f149612ac459893d127e306465f88b917d228fc1d4882d0bca169c30b8a5a97d30de45f98a4f149612ac10e86f51026168a45cc37917e622e45274a678d9e1b445fa48b386f22fcc52788b31173038451d85e90b2d22ce1bc8bf3149e12ac195802f002a004c008803306c2087451f8ce107720a0c52d8307064e185c01185a70ed622ca1bcc32b002a004c0088a5306f22fa47528a4f0b120cdc4e28bff136e038445c8a671126313c4148a4b0956168c4d2894107723afc1b04c4f81c2005400980110e461ca44d88a4b135e08741b084c5009603842c4893d126e24fc4be8d33197e23bc2758db50b4235fc2b186510c26)))) (q (q (q (ReplayFast.packedGroup 6 0x2f443ef4fe987163fa41c45041803e03ea81fc2a50ea534ee1b9836f034a34ea81cc33906de40de205840d00ed34ee16b807685c30b8469d50358e4e32923b8c83510721dc41fd8dc49c87315469988d70b86172c3d588130b1e164472148d798aa34cc46b50238cf205cc305501d8bc216c2809c535035201da7ffc7bb0cd61582703cfff0c86381c1e3841110913ffe425884708260f1a7fbc77f0842212a37ecd7b12761bf437a4fe7848a1c6a707c7751c1d256644a832508dd10ae1fb83fd085625646e24fe39aea1a6434d85650316301a7f0c8791b1f1f3c6c74fd790fe33ba7e5c02d00561be24dbcab90032006c00b89b69f932cac59c8b2f098a3b143c98b369f8b1d1c7e0c60f1de925d605780ab04fa209413c4003800625d2144c003051125fe001897e89e3000c2784f6f80063dba7d0c0031ffd118e00184629e33000c78c48e18006238268ac0031a2936060018d809f3f000c8644f718006424a7aac0031fed3d360018fca9e27000c7eb409580060252788c0031f3d3c260018fc89513000c54440938006024a021c00300852a860018aa0812f000c04b404580060112781c0031f81011e0018046952b000c54a4d1d8006347275fc0031e25381e0018f108f13000c3c44deb80063dc26cec0031e1136160018d9c878f000c1e34ce580063392661c003198535c60018d84981b000c6064077800601da3bfc0030efd341677a80b1015a37aa5f9c1a9033a0faa5e3c5b7201a03e24b6cce312c220d47b5847f0c36185c4b64367978e0d9c682884a86cf2f1c5f98d390b6e35c40d2836701f217bc4fd4d71978e2fcc2d88d398a6612ca682c88b13f5338625985b698ef14a42864c01800630025f9cbc717e5313e1648ebe97e7211c5f9884e980317847e04bf3800611542328aa097e3066c0bc4be98f221c82531c00314c52f1620c81a3109529ce0cf847294d7068c0f64a638f221e6c54a89b094b70dc41ba83b30455293e001804500860cdc1cc838a948f000c5234a4b8caa1a6223dc4ad094a11ea523c891178928fe1d0842f1f0d28ee21d8a3787420e324d3c0e106c92696394882e8477225c11d47058e0a315a24ec6dd0f8e35fa00ac7c310d1004e0e5812080231c946a54003800600540098011074a27ea1b2c4ab196a294a137c6790bad04d626d85dc813f131425590f880df047c1c7406d87fe03741b2406b860221a2019c005004500c61798474800700540098011000627ea017c47108da200c44d4003934e292c0018135002a004c0088033138a00c40358a0117e6027c781881f005e01bc0368d010712291c21d83ca80db01b4009801102420e1404c81c504a211d4391832880df04d40088387071600d621c8120805f00540098011005e3d344d88035004501ae52d80130022005401989c5095601ac4d7821d147601bc4e789d1197e25042cf86130c2e27fc4458fc5109501be2558015002600445f48a532012008c07180db0ede2692035c4ab0b2a296c0098011002a00cc4e28a3700d601bc0178f4d1362008c365826f0ae212746df86f113fe1d5c7a78a47065a211c3098649214e1624262883a893b12ac0098011002a00cc4e289cf13a232fc63c894109ca13145018a63136e03842d385a30c26185c40b89ff18ee0d7a018c0130022005401989c5149600c444b89b70476293c25580e1093a273c4e88cbf1282169c2d18613102e16241b089971406087433185e5147e175435e802f14bf153c26d449d802a00440098031136e00cc4e288970476293c07084ab17d2008c5298a3f005e26c43658dbf0de227fc3ab8f4f1056291c196884907e21272529c21d189e205462949a7949629ac63489a69477004c00880150066271440b858906f2280c5318a3a934f004400980151de627fc01989c517e226bc0018023155a2664680842f00da294c52f8135070e093c1948c01112e269c080876b043a20b46708715106a1b244098a130e32333425d85d11fc1269e3c880130022005401989c517e226bc10e813507120e1c4d38a731802222c44b89ff14b61dac2b88f5b0fca280c4f88bf31af6428c5274c0180d600444178475038a3f9a4d3c87f134e071423a4bf1802a004c008802f1e9a26c40118a5384de20a251ac7a510b128b624f86cf0de9282e3098f5487e717ac43e882a800700540098011000628044fd8391002a004c0088033138a027c4db8393147e00bc7a689b1004609bc11d803584de004c0088015149600d452d800519c21dac5398d391cc109be00a80130022222c43f89ff000a29ca04fc5ef1e05000e0018a13141a333464f8a6b013e0fcc018826e87e70e4400a8013002228d451f802f1362282c525426f872200cc21d8a52813f004c00880150722000c5098a6b006627145068c9f1cc604d44db8393147e00bc7a6809f1362008c1f98a7280070e4409a8015002600445358033138a000c4ea8a1f04de29cc51689b7072628fc0178f4d1362008c1f9c79b07e528b61378a730006287c4d48a6b072200540098011145a10940188a5b1a8e280c531c5e917e1294e2178a4714b6004c0088015138a298c1e54a2d872204d41c48101022e294c426803114b5282e365813507120e1c08081170462294c2c484c5147109be00189a9072229ac09a843b10fe0e24080809f022e28b4529409f8722) (ReplayFast.packedGroup 6 0x9e26c3c38f04e20e22033c06715d131be0bb83ec986f1d843794c1f8eea20d2504c11d0bb9272e40d83a1071126763318ef4932b16dc43ac0eb0bf5208e63785748f1b1dac6d547498eb6272a3a1ca131cc61bfa033cc1f07ca206c364806910462b9443a8add00ce17842f58dd715a22b2456c8ded098a1b943718995018a1d243a188250e523fa23a4c091011e0234033806907ca307c6eb8ded0dca1b8c4ca80c71f891d0e05880af10161e443d986ff15e21ce64ec8a231c4d019e5668ac910462b9460f86c90e722b8470e8dff18a62b444e385e5193e277c56c806714122bb43b0909680cf2b8443a8add10462b941f286c900ce01a43ab878d18522bc43d288570e7a13bc6de473990462b943a18729157a307c40f84ab10ea2b7436480b1015e1ce440687570ef21bc457689cf212e31e456c85e50be22b4404f8ab88e73208c57287430e522af460f881f095621d456e83e50d9229d40508a330f221ecc3f8874915e2211c576899d15b2425c6de86170eee1dd442b8c171bde2884568899f0bd2169c39c80df157126761f280b1015a17943618ad10ca225d62c4902e8e8721d456e882315ca307c36480b1015e25d45688dff0b1213144ce87910f661d0c7628af1102219544498ad8933b02c4057880b101e1d5c3bc88931b1237f4576497590462b9460f86c9016202bc2f28ad912ea267440587570ef2425c576499d90462b9405880af0e8626724bacc1f0bca2b6443a882315ca1b2405880af011e02445708d87212e2bb44438c291c7121d64118ae5183e0f94364809100d21b7436f872315c2387443a89750a1a361c57887910de6271c64f8dbd10ad25d605880af00ce01a46d98dda904725d44118aed15ba00145ea482390462b0662f8ac092eb25d4568882315821f7460f83e510361b2403380690dba1b84570878b1bda296c1f888b11b96306450a8df1186d25d64118ac10fba307c1f2881b0d92019c03485e10bca2b245668ad912ea2b7436e86e115c21e2c6f68dcb0eb2296c60c8f5307e2285476e8df115e230de6f28aec92eb307c56485e515b21784566882315820f9436489752142425c4918aec92eb1dac62f8aec9047307c1f286c9015e02ac0338349186e372c36e86e512ea2b7411785e11bc62b2456686f10dea36fc3ab821d15da2af44238823103e0a0a6e5cae11c3a3a5a4bacad115ba30dc1a48c1f0d9229d40508067146601a437286e3045e26540598ac9212613146e58ebd15da1dac7078dbf1a2e1bc43268acd043e085c24f8abd0bd622944ba8ad9118208c430e83ff0e063a1441f4ebd87ca222c4234dcb8692307c1f286c9011e023404887570e8e1bc42558acd0bde16dc82a8fc0986f2b2403483e5183e372c6eb8acd139e31e465f87dd00ce12ac61b8ab90bd217c45688ad91cbe15c430b84e515da131456e86dd11621e2c6f24c3780d20f9460f8dcb1bae2b3425589d11282273c63c8cbf138e31541a4808f011a024407085a30b4e205c2c48ad11dea179456c85710c2e13948458aed09762af475e86dd186e38741b14ebd8fba0f94033806915ba3af4570878b0eb242844234ebd95ba307c03386e50dc6265411789750462353408e8c9d15e1375e84985b69b97273c63c8cbf138e31541a48c1f0d92019c6f686dd0dca2b741178ac91b9617842f785eb15a22ae456c84c50ae21c0c2758231009625d455e4dcb80ca0d2456480d3159a03fc25585e91bae168a60fc3e500d2307c56690930b61307e6e583e50d92024475e8ae5110e21ec4498aed15e22b64564861720fa307c56e8c171b5a2b443b08ae10dca1b8c4ca84db2139307e57680b1015e019c03486dd0e462b843c68d87183e202a75ecdcb0d923af456484ab0de2306450a90a115ba1b74570909f15b23d4c76e8af110e62bb4852c6171d3d427e6e58ebd15921b2425586f1138e327c1f280b1015a1afc43e8651213e2bc2850d0a115b2222443e8aed000a2bc2850c6c9212e3d4c576879b10e62bc284fcedd10ad41f6047808d012201a4328907d15a217542eb8dbd09263bd4286860b0dca032c4ca4ebd9b961dac75e509d823a176284cc1770c1d3af64458aec9d1b3c2c30b89ef19c63a7a6e5c3e500ce01a475e8dcb15da211c3c586e31d1a28bc5664e8d9d7a2b941f28dcb15da211c3ab8e8d15e23b740a58ad90d922b247a9c57109561f9446a86f09b973a345788ebd15ca3b740a58ad907ca1b24034876b000a2b7436e86df15c212cc56485b10ae22b343f288d51b953af67468af102962b64413882b07ca1b2405880af00d234c43948add157a2b2484985b1159a12ac75e8aed212e1d5c3bb8775101a1e446f786f5043a388a6f7c61715921ca455e89c7139e327c62a8cbf1c4e08cc37f85a71cee12fc6f74ebd9d1a2bc46988add15920f9436488471d7a1d5c67e86f1097613144e38ad1193e3d4a84bc6171b59424e24784b2a11f123c69c4d0587ca3412620c32d1cf530de03386e10dba023c1548c41186e0fc4034908f15da212c427888f0f15423e40d83f1011e023404883f7158a0fb40bb8ef4a107216c2128ccea1030ce440e507d816202b432886550d7e2b6283ac6071de941ce07a85b2a0df2bb40028ae4a0db10bc833819917c1419e1cc8370a0c70c9c404505d883a1dfa824c72919d9411e3ac873c8fbf)) (q (ReplayFast.packedGroup 6 0xad619f8be684c70ad4131435985f20d62627c5551c45082e1058c4e884f1b742134fc180ca006400b801b1361004e06580129ee3019400b801b00322a527abcb23048e2eaa76dc0eb01a134de0328d369d7700647b84e9196f22f0c4268b889ca710244254de5868a20726edc8390d360b047fa8fe298db0ed44164c5f8ae21e4c73f8f8a98830cfc22283869817172c6368d4697ab0cdc08b839d07152bb600e80f895d31e4c3f24ae58f3e3b6a56ec3371b3a375c00e8fe8954b0fdc5524ad98cb2358a568c3f7106d2b361d6836e959317bc562c3bd10592af61a3881c957322548164a7590fe4032519c6cb212d28be24881de83ff07fc115499d81a60dda458c2a50e9d182611f8386879700741e543e590f2248a1e5c1fd1b3902c619b8c12815f185c3b58e76815b0e7c54040ab8956185c3c6406580ca2ba2050c6d103e21bca048c43b1b2501960328bd4811f1024427408d8f5a01a642c82eb1e6101960328ae880cf0ebc19b8a7680cb310456683e500ca01a43048067145e16cc7e280a101f20244047808d2242214c05583bb105a1c9c1e58ddb15890286564889515ca02ac56c85710c12222c5768ebb00d20f946208acd00ce28bc1d88e91105a2ae43938abd009602845688eeb203a034c24c84b3211613544bc89811de2176468f88f113e2040437c8e1704b604ea050cab90762222c576889515ca02ac56c8a75015e02b4050808d146616ec32a8f5b02421e843d180b108da10946a38a1f144628946718eb1138620dc70b82b9038102c622a8cf880cf18246208acd0bc22b440588c5f07622bb475d806701562b6405780ad08ea11dc21283f11e8a351a033cc41159a17845688853116218240588c5f15da3aec0558ad91592023c0468091112a019c57284d91eb61e447298ef480cf310456685e115a22b240558ad900ce222c44a881f15da2b9438c8ebb0f223d6a058cc41159a178456880ab15b21824564885300ce023c04680910162222c44a881f15da2b9475d8f5b11621e4477a87191ca61362058cc41159a1784568860910a622c46f280b1015e1c8c3d8880e8c13310456683e500ce01a456e86cb1eae3fbc304801f096626742db460995ba3f045688ac9098a17bc04681210c1202ac56c80af015a0ec423a84251a8e288462e8e63181518262f78fc1011a0484055885301221a2c1f2808f00ca01a407c85b7096612341d28d0102f2182477a4fef98822b347ab8fc10156214c048808d0d160f94047806500d228bc7f784b3091a41d27f7c5b91f8b403469580f8945f007c5174fc187ca01940348eeb0bc240748358d2b09663d8600f80f89eaf222c44a906e9cb3222c6414c4181562b646208add1cb22bb475d8617106a284c6bd899f159212ac73bcf610b3d39666208add1116414c6208add111633bc048808f011a317c8908853015e02b41d284770812009c5624c4198822b940558ad91eae2bb44458e590d960f945648fef1ea53106048808f011a3d5c5768c5f2242222c36580af015a0e9423a847718820fc48248abd1592087472a8c530726271c73b858912153d5e72c80ab15b2001430b8ae5112a0e9405780ad08ea11dc21283f11b92216272cc6cb01562b6405880af0f221e6c72c8ae515da22544068757212e2b2236bc5ef0dad3b7632a85890c2e170c7ab88349d830cdc36d4ebb8ed62b943918eba9d7b1d843668df10de60fc4108836e9d2f07f41154e858ede371273dca21199a251a72cc79b15ca221c7604e5387ca019c032801f0a12181c3aa860f12f63ee271cc283050207f41174e238922136a70ec8871a0b1de4423499d81922072055c99d0155052e3ec874e820f00740bc40ab81562b340a585eb15d102ae05581071a0937fe42d81bb0b8d37f63c88ded884a2162682c99d02952bc63108838894f187c253859e87030e247f9838c820f17c457440ab95d202ac578899d011e02340488d04815726740a583810b76165405880af015a02ac57281070d8619446f688570f22203c2fc8381157229d40508a330e521c8c5648abd15ba027c6f7c4c51c8625da6f6c38110a602c4056899d020e1b0c32880ab15ca052c2c48a21199a170c25d8ae9159236d456e872303f622c2083c595133a052c1c085bb07ca17e2055c381015616544ce814b0b7617e2055c7dd01562bb41c0899d0b1202c405780ad07ca1b0c56486511d4e2b746f283b108ee11d41f88425020d3796048808f011a448442980af015a39641d280271cf611d26f1c1050cbe171a687c3a11e4131866998c9f1a1d267644b8ae8870302c4056808f011a0244568838115d217944ce453f8a7e152c3f240ab912202aa560c5090c0d02ae5748de3029617942f585f1157202ac5608c6100ce3b42630cacd15a216245648757011e0234048912115c303847164ac18d9a1b2c5708add0d1b10ec00a40ab829617ac56685e515a217c455c8ac91bc61d5c05880ad18c21b0c05780ab011a02443468e4707e212ac6f28ac10de21be43658ded04222b7455e872705052b062c489cf197e168c0708ac09bdb0fc4047808d0122205462f912112730e4c49c4de58722379437888151272388a6f2c589139e32fc72985a29bc731844234ddb80ce3a6a4cec99d0d7d375e1b980c51b39372e0ec869a9b7b124c26d4db3908e11544274dab8736) (ReplayFast.packedGroup 6 0x11348e4c1130719471e284874ca36f1354023518d823e4632037c06f071e449c8c691992386010a037c44d00dd46ce8d991b6a35f135c21c8437235d47168cc881ca387135439051c1874246128dfc42f07d146f612383a10e4a46e28ddc11d233146e68258d0ea36f07542af8303236b005c00d89f8a367157c0ea8303003146c621c8d37066e0e6421b90b3071546be00c91a4a35b1f1c3e290b2a3571eec3de90b2921f243c46051a98a1244fa8d3c33707363c828d2c4d509ae005c02351a3849a1b8400c87cd1efd468600d80170032280a8cfd15f1ee21c2c2ee519d849e3e7c2ee519b866e0e6c84f51998dc21b7c02151979b3a465607d80710455464e16683288a9f153c26c51918bda45142d9518f849e112c1c3518d8f9a1f3c85942079d7e1772100c207040209f25f9c5890bed1de61798328859714d4445877908e611bc0d183bb00ee0b2c1f583e71e6e070c1a3862d02f51de629a82d100ee06745f983e905e20d1419487790551462e1dc846f08e20c840d18076a3131d443a6820d054d461e78388690f7e42ca8c2c2470715460e40187fb05b1460620b841500ed45fe775901d034a14cc03b517d8c16181c0b7917b8a0201da096c72d02593db62088f6ca2f30ea441651779c6e328454651758896446a8b9c3d507a20ccc19a83fb07f22fd2457c7a5115e384a8b8c88b1f4145be112836ea2db212c423878312fd40a638d90290e3945ae5108a1f119624bc1e2873ea2d30a8400c51678f9e21a2400c8010d814596203840500ed458e20880769c0f223470351618d9a37c43b08e94a0bb0a641f350398f6a1edc00b406580ca4172809c065202534ee0328d3a9fef019481c4fd980ca3fda703c0651c0d291e0328a4680070194001428980ca0a224bfc06512fd13c603284f09edf01947b74fa180ca3e82231c06508c53c660328f189a2b019468a4d8180ca36027cfc0651f3d392e0328e4a9eab01947aa4f4d80ca3d32789c0651e253c260328f088033019400c401780ca005a00dc06500353afe0328fd89bd7019475f478980ca1e226eec0651bd536160328ddc9ae301946c243c780ca0f1a672c06519c9330e0328cc2988f01946b84c0d80ca303261dc065188d014603280508eff019461d407780ca01da200c0650efd0b061608400a2bf019475d801700360064023871ea2bb019431a863100ed456e07a81a30b65057e460815f119930de3668c36a2b30b4c11751578dc21b7c4fd48fb80ca006c47d4ed980ca19ec33e8ed8a2ab1d846d6515390d2411c1c751518a6614d42db514f8d821b142968580a06f019481b514d85ae0b541bb514b8c2e3ba280fc0650036407a825c06507161c74825871aa29315643088c9d0c0e451e0ce90ba9eeb07547ba456589861594275514580ca18ec31f8076a2870d0c00e8c5d073e031454051418c62183a89fc7530e9a0bf4153499980ca006400b801b133144f63a687510dca0bec153513b80ca18dc31c897f1edd44e60328ff7108d44de0d38370a26b01944458d14a01f2764511900e934b0ee444a89a4a2673b0c2e551318aaa1244285512f80421414154512d82d2182a895c7270e35449e08e838ea23f007c090511b8f9e21c285dc1cb21753ffe26b857b1ffd26ce0ea911a8c471b346f887611dd21ea43798e0f03260af44548c0513662f5c32d8622a23b1e9459b511b839a182a831c89920c544662b684a909c9445e3df8866a22b08c47985113887e10f4890511183aa1b0a887c7570ac6201a411c6170caa305c2c48a21143e28944cf8ccd19c6270c72f8e250b8620d441c8a4b095a063c2648777104515362a69112a21b16244f9510b8b021af2884c0091651441e0028b38a20b07541c446ad80ca1ab40f48deb1019440e1218d92a203090413f50ff823605cc06850fb8bca175287bc4ab19f943ce4b08a1f10bd42fe45b8ee89be713bc61f42dd8c2e3ba450a89e1188630fc7588a131af61d84366878d1be61f943f384a50ad20b7485f41f783ee0a4a878c4c521df1e9467e50ed849e43ae1d283869f631b347d850e98a121362873c4ab21cb131467e4d898b123622871c5270a19437e30b876b21b7162486ccc4d1069434610e8b10a1931844303819d02f1430e038864ea1831dac5a750bb819605e285bc76b172542d67658b5e9b7f2ce45968b351b7e2caa859c065002e13c2857c6cb0de126d64da8b8c97ef162c10b8bf6a14f0a7c1f345838b061844303819d0a5a193a2c1c54d0a46160a850cd9f0c22181c0ce85310c9d39b68708e6ca13f090c1c3509d8752425e1f7820504a141d62259074a0fb19fc3e48866a0eb1f2c43441898b1213142558571031236d2837c3030fa9416603280190036005c4ff50538eae1d347d5504b83a230ea823c3011d7540fe08f85d69d77019475d502f80ca1a047ec8019002e3ece0228043071d017e1a4805e8003094c000437987260de2013c853004d013e1a4804e9bd31ccc7d94ad58eca2b523e9c3431bd11f463e8809d0fa510ae1ff842a80bf094c02f4dad8d9636b2000c853000111ee015847a935700fc4d540278692009a027c853009d3fce01e904a9fdf02948594ab5891e2ad27e6ca5d20b13f1e36690469f8b157c7e34e358da638d2711c6e11f993696372903e97cf1f0c86946618742369223ec47d0cc1))) (q (q (ReplayFast.packedGroup 6 0x3f7489e529f802e155c84c4db3983636cc303524f96a22ecc5df8bb9249e2cea456d181067a22b2144c33707320a241b7521396c22c7c5d38b8324262c12925d2210b12492a94ec8390c2e2dcc7af8b749d1b2edc5e18b7b16d22ef45d78e8d17494a6e1968954a5332d545e18b3f08ae2b4294bc7d71ee142b68568b3ea52b2d445d98bb916760cb43ad8954a52742ec3065291a4b61832947cb511782009c59d528d96a22cec19683cea5172d4c5e18027167949965a28027165d492e3ad8b82a427131487c51ed866e375c1c54a999cca38d222bcbb70eb62ef21f0c00916a90f5e54c8457245246340bb8db30c0e0f5c42783e1136619442128499088211149098665236a006c8f65213a42620742478c011e21484e3288fb1884a12647d84db39bce123404b44579b662a64914924b08ae484a901cbc324062ef2909c9b3093210dc9378651242619949325213a4de19444d9842509324a2c90985ad1f620e942f7928d0e4e481a946d245251a216c5108d7b0df2084469a800921a34344594528d974a2da45868bbd164e490c2b88d219a42422a945c43725164a1a93ed27d0c19447688e8b34a1e32ecc5df8b65170e2eac3b090f088af115c92589b32452109424c843724de194433291b50036005c8f6d05913ea1b343b091eca4f743945d7523987322a02909c9b324f5115e9258a991366109424c926f0ca248e42d6928b0d16157c2a884571f621ca43918895101a0c942288f9524254a2e21b86750bc24a1600b88faa4734a1491c9289912a320a943c6750036005c78152858ca21c8c7d8cbc110b628846bd8fb0a507175c2ea90b3023a134402352818bc249fe1d4882aa4fb496c2d9527ba4f616ca353c6a70d52203293dd25b231949e624584d8a4ef032c090527580122d42939cbb50f4a2eb2925d18d039a49bc33d844b0036005c92552718a5615fa937c7e10c0d49b611682d8a4d7183c0bb92699e063c4254cc42f1531499e3738e9aa4cb46d400d801713ea286c0115263976e2ef49218b8b175e2da44e38c551f15485619b8d529533367c91b8a99242947d65da86cd23e949865bd8bb716d22f0c5de8ba50d9a02aa92fc4c517e549765f8884ea4b7031c917474996ee2efc5c385890e91495e755925710b628846bd8ddf1f561bc26efcbb51bbe2eea92ccfab106d495e5bd8b6917862ebc7df8a33174949360028bb8a4873edc5e14a99896a12e400f8a98a453493491489b324854956406852b0965493691489b3249a0062929c5cd09b149462f5868aa49f1d6c56852459f564912926d24d0dca48fa926c099004200748c6924b82f201cc2595249853e083a923c44708920062922cbb50eb22eea921c4410031490642d885923f61e6c8fe523f86060bec3a7523d929e325291dc899101948e66b08bc0a46f07540e6860ca46b11342258018a46748ac0048b55169648c60028b4ea45f06640bc5225966a2cbc5998b3f1672403c912522d8ab22032915c00916a548a604d842f00420074259807302f2304270acb8b175e38545b4521380122ca45aa90d12425489e1968c9493a73e2c4e98f0aa44b2cd45978b371f162caa911c6d30e0148865ba85891709487e661884ea43b460490dc39906dd48665a285891685485e5e18bb5115e2eb290acd9f0c1d484e9088eab1af61bd2908ca2110b5483e75586f51bd2483659b821d163d3ec65d98fb1177d115e22c84571019482e1d78a769ac32ecc5d58bbf146a35846f45125a24a2eca904c36f06ea0e7407d5207a3d647e28b7c3b322dd47e65b391f9177547ae7558fab21de480c8f58daea40b0ecc1b75203974a2da45db8baf1f6e235478550ef9f562ef45d48bb1170a47dc877520197862e2432a8ba2a3ff00148fecb9b0caa2e028fdcbbd170a19545cf51f997862e245da8ba3175a403c7c551f7975213145b151f597762f0c5c48bb517461d6437891f39ac238ba8f8d1f117151d263a48bb8a3e32e940128b7a8e932ecc5bb8749174147be5c38655174147b642d91eb9ac21bc28f4c7951eb537963708de48e93185c3a44a63882601da213ca630f361e5421389b08adb0ce482a42b98fce1f9441b88350ada064c15c8128a3cf01dc2808f08a3cb18d477551e3898a16242728c7912c547861d68376837b076434d81bd027946d600c91b4835b22640d64e6d8da639b28efc31b23bb10dc23a51db864e1c941404bf798a6435c2d38bf70b3d4766606841b0c7218b4503842f02ea11bc23983a303d9468e20f8785109146366088de70c1d4406608860f1bce16da817ce5f16f93afe112910090cb05d43054863866a242a08dc11b0bb91c5e114837689e303d47c8420796162eec7d48ba280df081c340867f09e22194430806f205e206c7b8406f8d0219fc38b824f00de206c1a091b70e4101be127838f00de174c71147178686005c127912689e3081c33f868109e204741a180170896454a278cdd1040e19dc34087cf1d7e468c4cb420789e2081c6bb44f1803a2824278844b089a4692278ca09068621c438b9126840f081c438918d1e3e46dc2ee42078896113443191a3234a13c404b86df040e0e1439044f189e2467a4aac3f715a225541e751d780a209e28eac243071d474e225844d003547462da8f4b01f1473e121838ca39b16dc0a285b0840f006c2688206a397) (ReplayFast.packedGroup 6 0x1f849a691ff10054dde2d980ef20e61cac3f0872f00a24bac043866526ee02541cd9350a6ef0ce41128019053e08f418e83e706d209e29bac61716e54dce19c8c2aa66f37a45e98df0849333e41cf9337049149269248018a6e31ecc8f3536f8e9a36343ec40cf819e12d43f084b30a624dac41287e100e614c49ad83d7071242ec8a051ffa66e04827d1c09d1f4547ae90191f921de47fc8f5536d854e1d429b5d2f70b654da604a8097012600ca9b3c24f070d379e97b918d1bce026c92d527d8b02026c2a8927c9cfb36348028e7ca5274a4c2eb53658be230b29b1c337073e34d440e820315014d862c489d6a6472d045a98b4916962d0c5a7932316894d7e97e8b70a63b4c745c4535d9776185c5cf52fda5fa2eb29adc60f010e3b5a715c87d1c554d661d0846ea6af2eb45c48bbb17463abc5b35355822642ca9a9cbb517062e740128b72a6a33aec859838ca69f156c26d534d8cc6181a9a5c75b0fcd2b368c08acca6930fc40698374a68f2d3c0138b38a68b2d340138b36a687032c021534198f227da99fcb531692185c5a1533783a64cda99ed1ef17814cee0e585dca673389c5a453378396183248bc91716f51fce334860b25e6070c3f987f50d854cd6017827708e54cce07985b2a00b141c8025331852e0c5c16c4ffd8a0e3ff2997c33715994cb61678422a657066c76b531181364c4433c860aa653141c3328606a64f411c1c653258c16183c33d8de685771fb415d87e487a70f4c1e782e705254c8e2b884c5004a32a42725321968a4c747444aa187422a8245fc19b117d2186430847294e70694539531fa0022b5a98ecb7f0c2e2daa487c46f08e60edc79b4221921e088290fc501243d4c6e0628042a5fb185c5cd4d8d8e9a0bf43a940cfa5fa033c6c6872a8067005c82c8fc1003200cc8da53198ea24c5e04e82a6a62b1f2c7ee5313a5f60252107c223041d4c4604c87d925e54c3e04c87d8a2d32d3c7448b38a27f05cc0494d8d9ed21b746c687e109664bac3a6914100e61f1c0e792b09b3f3cfc36e8f69002a19f44308be70e9e0be47b84d8d8dba3da46c684b71b3e01d43a9808722d244fa93bc243070e0e3c1d39276a61b1f3c1228720a5fb033c1eb923924de46340e784b30e5601cc97e530b84520dba984c6630ba94c1e2c48572a60b49bc8c691d50b654c0e2ac8de6a5fb42ec97e5301a4de46342d9867d24b54bf676b8802819f48e406783d725fa12cc03980750a4a4bac3078fb9019600744e5913ea5ff0fdc1e952fda5ea033a97dc6e522d21d3a979c16902e64bcc03b52f98bb2207408e86e500854bde30391d50c1d4bd63f0872f0f621a8a979d08501254bc63d98fd284930e241c38043049242ca067cc47019d01768c6805d23ab073c92d4f1b90061cbc1cd92ab04da0e32401c81d0e1a0e3a067d2eb019e3c6c1eb84b300e619946f3866910061cbc30790bb0cc24ac2401c60f21763b5c958824f071d033e975880307ae033a655c39924e9033e24c87e1096612d45e0807322823ee485d81cf019e32ac39290f10cea47549584cab8e5e0e3c3868cab24e9490e5db8bc324862f4c77452ef8c1a1afc0e1927ca5db177c69252eb8fc212cc2988606a5d3087459e52e7863e2032958c01702f13c6e3148d8c90070f5c40187e1096612d4039853122823c6c95848038f721f8425984b510d221c403980752282200c33e867b02f23b5c00e801705560c14972c70d10394b8e971879b0f2a2e9a971cba90f4a2ec2970c3b106e14b5633692d50bb14ab65d986cd25594b7e5b0908b16094b7614e8752a5b7123c74d52d98f2a1d6c7ad52d7970619545ce52d58cea42ca1ebc42f07ad4b4e00c9286a5a319ec3e48d3ca59f19dc2ea47df86721f7a966d23f053a1d3c3a985070fb14b2e1f18610a59300848d98fc503aa006a963c5ff0e9a157c3ec52c58b523632961c00913314b065a88e89167546ce00f850923654afe3178076a57b2de42c48b88a56f2dcc95b8b7aa577283464f885917814ade51a8b70a5570e6c69a524f97662efc5d08b6517562ee49278f271e15487619b921ca5432d0c5bd802716593ec61ce8d3487af0f5c7d892b703aa17fc95092ab17a2157c00d52ab87ae48e629884b29f070a6c00c86e51f05481e19b92389f630f5c2988287255618a4319915d08764adc32881d51f624aec34585510abe4acc24c9093103a0dfc3909206a5774adc0ea83d7255616a429882870cea176421b90b2a57346041b84fb1a56e194421d83d7255618cc7d852b787ae4a9629887e1254a12ca95ac2470e414ace44a80cca56339040bc5229a48a48a2957cdb123654ab65df878d17714aae1eb92a98a6212e2953c88b20d54a9600f91b3a3661842914cd1f19c620d46ef51b3833a07340bc47dfa06e0dd21ebd2ab254e1f7c93792ad07ae48a44d9929f0ca210943f092a90c1e1e442af91b307c6006c3a989e9254a1b2436e8fc110be28847318cbb18024682956c4410fbd4aae22287dea54f1f7c1eb92291b3e48dc84c8607254e4aa42af801b09694aa63a883e30c1d4a9e1818bd101294a9600b89fa9f0b3e1400b47df886e0f5c4d9926f254a007c00b855f0fbd4a9691483d713661f84307817900e601c4849913ea547033403b47df8fbe4a8c259524d97822efc9268baaa54701d489e52a18606)) (q (ReplayFast.packedGroup 6 0x4b8c9c490ef11a64c8c25a9257143e0f044658c42a413008400f849923ea491425c925d00e601d419b822b24120fc441b8a131af6267c7d69352a4cb19d433c801aa2c7123400f9162959b08a4566525da48a0f840049265268a4d1c5a091e91691495633c92518bc24b528f3c55f0fad458e30793051f72207c41288bea14f1994334801aa0bb0ea484f49ff976a2d9c5bc89ff17453ece9ba8b9c9f5f0ce420183b11c653cee79d8fad166d3cee7d69009163d38ce1f382f108dd367e047848d07ba09c400f83d71b3d380e33d867d10d21f0400d4d9f912a367c25c839580e60e526efd3371699367e9b588250c1e22fc7dc4801867e43aa138c08f091a09c430346bf90021afa138c08f091a007c1ee82710c1e021c92e4cab96ee16245c3486184224872155c499271d09c61ee808f091e12341eb80f91956367c24680870cf6006c010801f0c1e3ee403882ab032e2fc43988271063621826cfccab0cce19ec938808f091a021c973801a9957023c246860f07ba4bdc04383d71956007c7dc819700e22fc40108d9f0456380c9474d9f9b3e226c99a4d9f8cca006c18d8d9e99570f5c04783dd091a021c307801f17e23ee40cb8e33005f00bc6ef8725195538ce44c866508e60c7c00d4ddf8e5e36ce1938d9f874211b2138c31b08da09c41824c258f9e4242501c75913ff1b343ca8f5293632cb410e8b148aa32ecc5dc87590aa1245642784b122c508e648a823891c74c34398455197662ee44718fac882716246da43dda5b6023a106c5510abe203207cc087200a363400d408fa5d608341ee808f019e0f5c83f90990c1e0f6c07c884710e6207c4108889103a104c93444b5974e2edc5b08b83173a2ec497182b9a01e32ea07cc0cf041a0f7483f860f07b6021c1f8808f07ae0ae461580f90cf6006440e8203041225ec25a872d14ea0c6c1dc91d692f721ec78340f9819e023c10683dd20fe183c1ed83d707e20ae46158651093203e4469ceab27164b8c42b82499442287c6bd8ce324b2377a07cc3dd07ae033c124808f041a0fc415c907f0c1e0f6c0b78087213212d444a80f90abe49542308e9b082708241c340f9912a403407c85b31dd6494215cd07f213212644fa89ff057219dc50188d3004649643ad8bd31f5d0ae620982b8841b0f7404780cf04920f5c427820d1b664dfc1a2905c841b126483f90990c1e021c0b7820d1c5619ec33b897b068a429c00c497b93ea27fc4fe8a0311a6008c366878d0c2e280443f8a7501f23cdc2d9882508e1234e391887b13d226c44348761098a1e4467e420d91a6083415cd07f213212644fa895f132627fc01189f90f2a1d6c7d784b51832347c4f48595142a27bc82d82b891a7104c106c34507ce083474d44138e46499a1eed26f12f6023c06783d726e20f742098411108e01dc439881f1112149493543dd87ae033c9b88e3312f60fc424c83dd1b3e234c4d8802313fe1b2c3b588df0de10f761eb80cf26e21f8484c83dd0dba4da24bdc0cf07ae213c4bd917d053a2fba4bdc3d7019e0f647d988d3008a010c612860f1e7625ea7d9cfb307ae033c1ec87e12132183c9b486dd12f725ec3a94fb387ae033c1ec8e33811e033c3f090990e5226bc39189b1093209244e2821d1932271c64f8097012a010c02292eb0ca2021c259807500e60f5c719408fa3ce0f5c067808f25d63ecc9b8cda50c0a200a7d9d37110361d2c84c8fb28e97206c302874aa6e30f7429283dd0c0a0cfc1f7829d080e01da8f3c08f019e0f5c1ec84b30a4a4e02719ce331e77206c1c74e33a6e2479c71991b487b30d1479d414b868e0f6404a814a984b181461243dd8c1e0f743a94803868a200a469c67d068e05dc7b9929e847b08f4182408f91a6023c06748d3819e234c83f808726f24e1c9c1834507ae12649c683e7053e006433a938fa1e22f029c6d37909320fc49c2538b976e4cdc5e148d3819e4e0c1a283d711a64dfa9c4d2e310ad4e1e9c180cf07ae4c940ba938727121f845f180190f820a7c11e831d06094e269bc872ea5cf1f0444192e6a70f4de4395538597664cdc5df5383819e36cc83f9381a13227ea9bfc6070c1614940b78076a6fb05d41f752f58e4a4bd26cfcf6907ae367c3e18f3909b14dee36e8e9aa6f3033c3f090991bca27ea9bbc55b0abe1c829b9c411109d22de97188b69d2b1d6c74a8f5ea5d34ba45925297812a025c0499296a4272eec3ca8bc29efb22647be4f41a6ba2dd26b3c8cb0e7d234e202905c90070a941f74249819e0f5c19c84b5049214c42d7915d206e3d043ef4249896a033c19c83d70932359c4019373049216b42f0881f104a1f8425992eb06e6207484c808700ea080c11589e9012a27fc04b8a031e221c9c3948fc110d2008c26287910ed633f2124c4b50b6603bc067880306720f5c3f092eb11a619d412448d3900612d483983d70b661f8407788d29bdf2b7c5518b61174e29845828b1f1bde484a9b9c4b510063c6e2f58c2c91a747fc67c4803819e12d419c83d7100616b43f0909911a64dcc0218f1aa2af0ce4201920a91a71cbc469822513f5234e955872e9007033c25a85b301de200c8ab8e9a9007033c25a83d720e616cc07b80ef10064ddc29291411e6e1cbc395840311a54dde19c903700ee0f9c14c89fa900712d42d980ef20e6033c19c83d726ee) (ReplayFast.packedGroup 6 0x7fa256c4ad0eea1bc22a2c54512ad0af642b8a1f1196338c5108d7b217e30dc6f48df1187e147415e81930a8640ec4ab52679a3e338c75e50618f564182487c33f085e243a92ec21d186d495e4658ce31dd22f4461f516b8bbe16c23edca1f22d61f6a92ad1b1071148e65a587a5169948ae07785b6a4532ec45ce903d0fc948364f08a22a413188430f8dc4a407043c02151eb959e2a4c0b151bf8a7e151c4f88e631c691cd67ed915d0e69331607b8cc4a2c705b4305513381ae3fca878c3f7065a0f32876c65f10bd430e4b3898ea12b4b8c42c505da2ca3ff619f91be9fb745743054f1196ce3ace5ab861716b93a7694f8c1a85930b245f14e038cf6445a6efcb67098a2e226edc5791019342e64f8d0b23fa28d496b4c6f868e31ba6bfc509092e1d342ae936e929b253442c4cc5a2ba16da5f7c60b0c0e05bc27e807697a3184c2778606947705dc60d88f507d218448ae84b70352149c327490f850a0f9a47dc42f17dd1f6e6718f5e8c0712dc8be45a98f6e35fa25bc62b257d123662785dc826b006c85981348823141c3da874c87d7216c42b82ef263e2a8c5308bb516c22dcc5ce86171bb637e21ebc5b10b6e03d42fd43c18f5a23221c1c8f522b90b26281809684e3140c00d424980ea430a067c17717c1023e5d58e35176500be0478531029600bc12484b90c6a1f841eb861104e242ec067886b10e2208475940cf829600bc0478531097218d43f082490c2209c485d84b3003e05e40e182870cda18a4319915d07ae033c5fe82c9058a377a067c7230e4e4172017c3d7029609240178f3f10e24c0c38887cd1fda446c0478383019e006c30881cb14761cc21c1c5311d3a18440ba88fa8633006c0ba8610805f023c0178633255100be0a58249011e14c41eb8271019e007c2468611033a05e403b81c3005e2ff497a82c9058a12e431490ec805f14c42468611033a007c0bc81c30c26126425c8629255a1c9493a9181005d09c604785310631052e0a5827086f72dbc2b88b56862f22146bb414b84920f5c18b8cc502950c668498e9a82970c5c124808f0a620a1c3368629063218cc31a86130932052c067801f091a123c308817901364dbc75591f90f1a43ba0a5c3170492023c29882870cda18a418c863307ae12648f5915d02960a745fe4319862e092404785310966007c84987e10c52457431a861106323a6c0bc809b013249c43ed92b286330c5c3f082490c22023c2989093096645741eb8bd117fa36343da87f70592006c0e18dde862f1cac1eb831704923fb218bc3170e55052e319915d0296206c37288f502ee4da20a5d2dd053a180c28383c111ea052c1f54317811e16a41248531062e0a1c2ea4317811e18cc314915d0492184c1eb8499062e123424786110e5e0c64878924286330c945fe8f9d0592243a18bd239011d09261248271a552023a124c08f0c66457431a85a904e2104433b8663070618042ff85310c260f5c24c8287212649542ec881d1b1a12dc393831906f620846c083170ca2490c70183f1230242443c8934510ae1b341244e0388da045c7e74d81a2ca0faa1bdc37b105512de9018eab0ca212da612cceb098a44ca208c08f0a6212e4208867b24f219f404785311b0212cc8498c25003536061c18411011e16a4138872d07523bf2208c271082230be4458d808aa348344eb4411811e14c425c8551011e0e0c13885af22ba104461787271c064b6c9b1925c9c071544047915d082209c424783d717fa3ff416482c50d1607246efc473104211b2617c551011e45741c186510c2612647d28c2f1d5647e490184b525c642fa208c08f0c020f5c2084c2f811e17fc5e88751053a033a2a8c08f0a6218a425c44b7a71248a450f4411819e0f0447a83471e210e0e138808f0a620f5c2599093097216a42d7841107063f6c40e837b112a20aa208c87b1c050e0e04782710a6212e4314863322ba16bc25980210e52424c39184991f460e0c74d82ad26c608b4004832505b248ac1f88dde8707023c29884b90c52457484984b30bfe0f5c5e88bfd1ffa3e743fb82c9212a1a2a18cc2fd05f21c82155c411185d09c60478531097212dc138848f09161264155872b0e6219442a8930d1db10aae8b1808f0c52457431a85a904e2123c24583d705564b3c93283191da2176408b881d06f60e0c0288fcf24ea09e41698db2855712dc047863322c618a431a853107ae0aac33d8ed924e24b9a8facb3b177e2d441fb938485570aac3929275230200bc0338fce8aa315445e0516387ae023c853c60122ba0cfc47a44b7811e14c425c8271011e17fc2478d8d1ffa006c33e81c9214e2ff41eb915d0c660b2416284b721db226c23944b784e2023c2ff848f1b1a3ff400d8bfd22ba0b1416481c907ae3e742394271811e0f5c0678531096e1804962915d0c520f0447a834704e10f061a2829907dd09c604a8ed924d1023e047801f091a123c1e082710c0d417667c925c9b3f17bc83943dd8bd61afa1e0c84f0c1e021c40e83db17e109c6047848d091e03e4138801f07ae0f741e093251f7201cc33b867d0cf612e498085ef103e20944ffcf99264e21a21e0c3dd1b3e023c246848f01f209c41eb83c122c612e4039935b20ba43b43964907a48a27fc5dd48d39d56241a1e0c6510932429c8b1926523ea482439392611d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c5558a69077e188c4ea8a1f011e384c42c854705d606fc04588c9125a08f213bcad517a6060211ec76111b2458439f83ff13c637146bd8e0e83e32eac3d28bbf0ca20eb412a41859c262164118842502db0cdc1c3416397562ecc3d28bbf0ec22b9c55584ab146643dc6b08de921ca151c0df89c702c631541758e1282372efc328872f030a07c459d827716a20cb408d915d1fb62b04303815d0a02141c03b816902da4a144fd87b7063a0a8411e91a9084a1d5c4aa411b96a22cec5d586cb0e5e2d945738aab14d2194415780710efa0c8c3f9802f1742196432d85a9142635ec7318e0f1cb6046c30e854a8237284c49d8a171742196c32c933d055e0cb41fb8bab15ce2aac53486510a961b648288f6501ba076c028839106c6233c108815d04f2184467a8243047e3aec627811b13f516a632c8b3b16a20cb45738aab14d2194496086130c36182c95983c102ba48f450f42778ca245f43be92ca83e3061432881f122ba2b0430392eb0a024b5a0f8c72f0ca206140f88b51177e2eac3658b65055e01c43be83230fe608a40178ba1267a13c40288277142635ec7318e0f1cb623443c885a891a34c0495d45a980ea421445689fa8a97371481388c90f5a4aea13bcc1f1462196c32c8ae7155629a41e08dc51442232473187ad1b563cc20f8ccc122f906165df8bab0d962d945bb84ab04ee061459d81f103021ddc48941f194d22aac5738b51065a1b2c0f88a131af6267c4978e0f18a616342c58217114a230431080e31d9d07c65a8832d07ee12ac36588390c3e07c437a89c713a2242c4a0859906c507c65738af114d2371449288f3065a0fdc25587330d962aac4688217133641c4497895107a606e48108164830b09dc5a88b77177e1cbc5b28bab15ce2aac534865104a60d240c28ba1079a1cbc1298a6915562b9c5d58b65177e2ddc13b8b51069206145d0865103e2088681c8220830b12ac36592db0c2e28cc3bb854b0782284c5068d7b133e398c64881848a9712ac3658a21143e35ec4cf8e63129e061662981850b3d088601784b711ed07c613b8bbf0ca201c40f8933d04924de20f8c2af06922d443978b6516ee12ac5d586cb15ce2aac534865104a6387c5098a0d1af6267c7318c911c1e314c0c2859f125e18841998220830b24342c581f103e63cc442a854b22e606e40c2427796ee2efc5b28bab15ce2aac534865104ee2cec0348ba10b520f363fd87fd0efa0f346ee45a98b52180a034c4ab0d96196432d92db0c2e28cc0348777142635ec4cf8bf680d31b2c0c08af11b8a23243d6903713aa287c03450378956347c6538bf68b5316a43978323080a088a13bcb77177e1cbc5b28bab0ca2330413b87571466180c5d0427786721cbc5b28b7709562efc5d586cb0ca209dc5d092db0c2e28cc3bb92e71442287c6bd899f19c6314c2d3883904224d22660c77d206d0f0632c865b14624acc6e283c110b1088e14e8c6f044627ea47bccc100ee44b48b189fa91a312ac3658af1042e3714838898312160cc444e84bf11ee2342973c6510b5209dc5d086590cb64b9c28092f30c2136ae1188daa8c47338c68f85950ca21d8492b8fcb0f4a1e9c56d8a9f0c462d7a9bfc229265d43d604b850c87ab1f842db43cd896e1b0c0cb860a830b205c2c6890d03e207cc79888550f5a0f541e688c3030a43d297dc1811b8944b689691a98dca10447c2cf8500312676108899ca073008437191a89f0b1edc97d486f913221ba70fc32300e208a47c286131c3e0eb444c886f26ea0ddc81c80fa9cb71b8c28484971cb63c223f9c0750c52332c56087f324b633829bcc60b0c0e49ae85d848c808308a470f80410447088c14d82d89f0b08a4191807100ea0eb444c918124d64dd499883771f0a03ea81cc1e50d6e40e491d5375876e07ac23b53718dc6142450e526b913207944374041808201146d5511583421b0a7fbc5011b4927f6500861713f916a63718509082216a418c420fa10a083c3c8911484ef00bc13b8cc18afa49aa13bccc104e609dc7fb503788160c8c9b84cc1867240dc9b88077096e05bc5608c1b07da0a94021804519814dc614e822905b14dbe5d58bb30f4a2b9c53482bd10ae39940474255866e495c4ea8a1f1c26095451a535393c630fa965c33f25964c9c8e387b50f6e4a1499ac17511ea3f6a8e3cf1313f61b8c8e352cb8886110494285070f6a4b2c3a84a3b82ee0d1c51d8cf507de19e415180169e271b941a28f12a64f0d1c51d53238f56132437f530390b610941cc87d2a60319645738aab14d2109442a92b31426398c19b83991e6208c41c343d19a4e1ddc1e852f58886110494252f39b4a05dc4fd52e7a55a37b45738aab14d21e443d68bd7180a05fc03b864f210a306c4fd52db8eea12b41e8cbd31bf107de68f894f1a4e2314602892d17ae06e41e881f7079d45f68ae917ca59f459421792cea5af331403b52d5884a11ba967c33f24e148be3058ac1245616dc979922ea03f005c80f52c58a7a1bfa531d2711eda298a95fcd63204e216a959ca31204d4a8e6ee92a2a55b40dc19c927187d20f9c0b79270a53f1dec017926a94571b8c5154235846a1eb479852758a421bc2938c29d00ed49ae3bd85010c5614da934c03f007a1c0a81dc5010a6d2bc61ff8af0983f186c60f4e6b893239ac0a541ff858e) (q (ReplayFast.packedGroup 6 0xc842374e9d9ff640aa72dc177012d391e7318e129c3f0b4c16782789b57100442747d98ab21f626c3c63711a230326b8d13b2271358650e917c92db338c41b835112d933068a6915c992b0d5437a4bf7a2ba16c255ec005173d2a663e9822126d10106020872a8d77109435d4a3b886e49da4fdc19f03420dc24e6cb75000a2de24aacb85000a2e22489c3a1085e0e32486c0bb01c923de0808660808301045e048f3a6b649ac30548e580ee2346114921c90c741c4431889c911b223472342998532089c8c147fd8ffa44541e348cf85f60fa2456c32d121521962c486cb1af63334731892f1f5a31d46f18e13066a12947f946ad863e1edc35647f387320cdc03a86070ab248ec16a8d3a8d4f18cc6b88d05108e0f1c6c2819b2201188e4ef89c68c131e1420d88508a33006c28c46039bba1edc7ee45939a3e34a483489608a9736c455e44f5a3de305c5c342bd959612ac12b4041988e0102111c3a1041f08843e98aa0836b2d141968b2e83172d241968b3282972d6432a8b5c811f02a405286a08083023c020936f177d033e5248ac716c21e9442b82bd15310106047872f019e29a45558ae717562d945df86cb085a062c5d0814b16a201045c384c50212083c5108a1f1af633347318ce3129e07bc7358e0f1422172c12c8a3107ae1eb46028b3b17ae06d4913420f898a1b2c2168ae7155629a442d842503de26a44ea87f30b950426262861322ba0abc0848a21143e28946668e6319c6270c50885cb10721a6c3d681af1fc5042626286cb085a215c42d8eed0f5a07bc46189a9137a23946ba869b0212076c813404182962d440c58ba10e5e2d940478bbf17561b2c2168ae7155629a406785950e6616ec02082231442287c6bd8e6319c6253c0f78e6b1c1e096451888c5115224b427a8b3b0b6e48ac07b92f71cb6140403b8ddd13f60a6c372833b041d13d647c832d244e43c449780c102ca164c042800d0525088e5d08b6517561b2c2168ae7155629a442d842507421f4c0f789bd13aa35d40f88a131af608844fd86e30a123e7430788bf1cd6396a110c3410c1107be68f8ce31c1e07c2020c61322ba18c431a877d064600bc0f78a21143e398c6718e5b258208a4456804083df1df442b885b0f22109484283a10fa627ec37185091e11052e0c58ba10e5e2d940478bbf17561b2c2168ae7155629a4067814b1442287c6bd8ccd1cc6338c7358e0f0a96088c1108b8707ae28446da805b16761eb42c88f6b030223046e288a5119207bc0d589fb1d3a3e8c60d4221819e2eac365814b1442398c6bd8e6b0a9613d451d89fb0c46088227ac72f019e2efc0a58a1f19c62eac3658a211cc635ec735854b044613d43da87b7250a075443244f5819e052c5d586cb1442398c6bd8e6b0a96180c4fd817719ea4bd2111c61322ba20e43be832307e2088a0a5c18b019e023c42b885b0f2210941108177068e4c9c51d88f51f46457474e814b03a63b6c2fd85b084433c4c8e389fb0efa3774284915d12e1062e3978b65011e2efc5d586cb15ce29a406785950d1e046c27a8b87098a062c5a882211442287c6bd893b199a398c671894f1cd6383c6aa8cbb04621e4412c86a71b6a172c59d92c1102e04040948f63030e0e444e68c9483171cbc5b28bab019e13d45c384c50c524ca408d808f0296062c5108ccd0b96040419f92f51b0d1fce6aa86bb820208c451b422190b6109442b879104411a9e31485b10b6e03dc6ee8077245e0c8c35344f58c524d343f084f48c47200c3f881752351180e37282a5188a0d147a6874f0a0e01c43ab917d18a219e41088d372491152e2848e5b02de18d430744f58c5245aa0c5c62910ae216c3c88425031616c2244c0a901462b3c26284ea8297052c3f089711bb90f368b2927083170c9c44c916508e61aec0f492a2819f1ccc047872f14d22aac5738bab16ca2efc5bb86cb095610b40678b3b02c626a450f885710b61e44212818b16a210a41108ba125b6185c5198e890eee284c2a5899f01c6169a110c3a1064e046c44c847508de07a40f281eb00ee4a8c02882d30af609e41218eba831710945bb8bbf16ca062c5d08a3308261d5c5c38a3b238d062e2128b7716ca104c5c38a3b0cc60f348e3416389561b2c68f8ce318a612b40c08af1042e3714460898320e213d44b08331114a12fc24440cf977e2ddc5b280cf031626a450f841310b62e1c212816326060cdc6c38d931742466c08f823f008a28cc75d86e30eae10420c5cb770d962d445b2842d0956347c6538ce318a612b4378825904221d5c0c58a21199a104c5c382211742185c41c85a707e2034c8f042218cc6387c110418b95ce2aac534885b084a4acc0b18ba0819f2efc5b280cf1352287c42b885b0f221094956877b238e104c51d8b86819f33041df834916ca1b2c2558ae714d2347c67184ad0de21d5c0678a21144a33344e18413170e180c5d0861710721a6c0c582c08c07198c30140cf90ae216c3c88425019e471a2d4c21707a5151e7078813094d08f61aa85a282c7046c0b141f184b24aca0b1c327075a22648c0846e823715f494f408f8e5e2aac5738bab16ca2efc365811b17661d843d2816316ee07c459d823d16a247d456884a9093e284c50a8a0d1cc6278464f808f0e7a21642a382a1a18613ca11ecbb304ee2eac3d286cb16ca) (ReplayFast.packedGroup 6 0x2f4c7d64185815a430c9bc8eab0e520df45a98bc3176a2de45b39273030a48041e0c975171106165b38b79178641ac1d2800915ba084462989c7193e31540c2437da6f21ca486180ad0aa21d8c1be8b6116ba2d043b08df90012284c1d28d7b20d62b741088c3686fb4de439490c3015a15443b18eab09561d943ee837d169a29845518adf163e2e7400483d125b634ac1d885e915ba084462989c7139e306464f89c3142a0f041f5437d89561d843d28de921ee271c4e78c19007e12ec26184bf18aa277c63c8a150baa384c61f873f1bf217a40fa8b1b14b22d241be8b008ecb4de4861872916aa3efc7db8ba5139e306430b8cbf142a169c41e80d307e20fdc59f83b11f2a0dc4038824911e51d8e5a18b7316f6458c0048255876209522a8c1ef0a222d845b48eb3246a052c85f4511895614442a88b83173a460c312c655182d15463b087a511a64394509931d106914468f88cb31f6d07be7558b6f16d62d0c5268acb151e2d5c5bd91630caa389c2168a1f03de1fca22dcca70aa2397a1bed08b10c606e6288898d0aed02b686193790e5234940dc83dd015a2e2c5c08b5917122e0c5b588650ec212ac6f488d3138e278c62a8c3f1c2613bc1d28231228e0e32056ceab08b62d2c5d38b7116be2eb425587610b120e942b98dbb06560cb40698389070e2cd41be80ac87bb18a466585eb07ba47842d9445b9d560e9422d8b5317862ed45bc8b6724e633ac2c484c513aa0f147fd810119f22cf222dc3a51d56116c5898b6116d22d5c5a085890c4a0cac1968389070e2cac9b28dd71d2e10544ac46258ec20e944858c93138e275461b864d1c260844595823126ca47b222dc3a51d56131422d8cbb13aa276c68f89650c4a16244b090170b9118961d28b73186e08444d8936515b9116e2628eab22c6162425583c5020233e41c4920f065637ea1e2ca390b9208c44d48387065625820dcd0c326f234943478729084a44748fa809b0a72116c3c883c517162d1458b8b8116b22e245c18b6b0ec212ac6f488d3138e25445108c5510be08d470991eb046206e49138b2f26ca31748a18120878b4de4692911d23ea0e948b08eab10c24de48618d25223a47d422d879122c215ec212868f078a2ed45368aeb16f22d9c6758589095627548728ca70ec61d942cf85518c4a168a1e2d3791d561ca43f98b1316c22da45ab8b410ec216242a8861326a6271c60c89df1216285439f83c510794d4e3b08c370c9a084490e8b2aa3eb47d421b8439234134962f28d252573175495bcc4f228d47d67558437087246c44cc90590032005c00d9121140227a44fa832d0b1212ac3b08572a23b18a46f9d1f51fd9116e86193790af608ec22d911d16b22e245c18b6b0ec212ac46989e317022e0c3b0886521ee12ec6f98560a23b179469285d50aaa451a432cb8b0f4a2e0a22dd16126f208ec1d28eab08b621865a58ba716e22d7c5d687610b1212ac2b98dbb06560cb406992b91669116e861916126f208ec755845b16a62f0c5da8b7916ce49cc675858913aa3fec68f8b3d10c2314a22dd16126f208ec212845b0fe62d845b4885924ae287a3f9ceab197627544ec8d1f1446216495b84ab1f6d15463b08b41158e292435e85f115f2181c43284ef26a5116e9bc823b0af63aac39491630b1248d425585510c261b0c0f4845b00ee48ec3f98757241e15cc6dd8c19142a44741a98836a23b447459f4551895645544eb88610aa148d65b087a516d1458e5b987a516f5458631584f90c0d430e9bc887b10d6380c43387c10fe200bc8618fed0c6218d48b150c3a6f221ec43387c10f22380c861886b22c2113491a91d31f82468400b89e913ea2804262876121ed4e2e3198f18a70f219c9c3886a8c4b06443125085a5ce4212736c4c51cd94e1e8a4906ea28f181c8a38610a27f44fc305447b81c611ea91ec43d2479436e30b90daa137426c5c353838ab214329c0c63322014de6020872aa6df2e147e38b810f262e129a4cf1d109d4c8604d801f0a0605e4308419b833601da981c11f21654c0643c8d14a4eb147493a52f58d962cd2979c55d0ab2125c04b52e7813602643ea52d7910a3ada8a4c55d22914b2e1638bfca5774c845974fbb8da63eea959c50714394ab62838a90a54b430441a4d11802e006468852a3875a4ae294fcba926be35ba89dc43d227549de190846ca4e314d4303526f96f22e246e18b3ca4d70a3c12e52498f8210f4436523d889a4a12917cf4b0b6e03cc2fd41c388924c9c04941978c161b0c0e18197256147860e1925a9fdb182c2db81cd24b535862838d608533102c14c4041808248bc7f691e11db148be21d8040a3eb4a9493744119bba10428f7c7c110d1461e19f9186a3c31f047e951c795b612245635187888a461c8a943838c020e0a8c1cfb3176945ce5ab8b5916561624456516b96e22dac7568b56a2c7113471fd2b1003638fa861c6772186380c7f687c1091a04d28b0ce0310ce3fb43e0913b889a4162246c67703a2073424686108b3b167437a512d888e3c4c04a5115a4de4406305925b0b6d03e6371850901f133160388cc4a18719dc4335085887e19f443641118222010a834c9d91d621e7c79882df0fcd11ee06d847aa0574bdc2db4db99b72132a810c62d1e313f8e2c48e9c9fbb41548c64c6f853a31ba7b2cc0d1082))) (q (q (ReplayFast.packedGroup 6 0x16d4077931b008a317225ac91910d5046e68c8787005e1fcc396811b096a47e23f9c6290bd616c208dc11b096b4074144c63122ba08a4144411b9d5612d408d8bbd16d22e2c3c987f29a330cdc1cf8687019e3e6c975936915cb48ac0778d5b22b9274e5b789d316d526e64dc86fe9423398c6668b6f16d619545084255815a4de412a848d15ca2f0c5dd8b790f361d945b38d19248a43dc25d90fb120d2b9612a848d15c9346641e848da6f202b43b1881f10d64e1c433848d20fa0c0c09a4c93a6362a02572c255015a4de45729245195a321e7468005139a2d8c5198b9e95cb1d9412a883da6f21a1c0568337103a1b8c9b48a09023a313c26d8c5d0c22026c136925b25550956056937904aa1a3c41e8a6d15d62eec5bc8b89190e21f4433879115c9321e0568bbb15d629b43478bc30f362b965b3845b8b1212ac75690e513aa1dbc3b6845a907b0954056883d15ca4de4715887d10ce41bc2ac8337103a4abc3034ae5907a02b44a8c939000a27345b184ab21dd24e65bd8b690956498a076c0ed0ec920f612a9379107a38ac43e891990ce1f2c3e4844d208e42cc62e483d815a1d9412a80ed866e1a1c40e86e326d220cc90e92a3045203b403b48338a0218ac3034765815a1cb22dfd23116a90956056937904aa12f42df46bf97462e242c486cb17762bac5578a6d16ce12ac262857103124d5c41d86530cae25e44bb8d1f18aa314c3788ead057e2b922dfcba30b3b2eec5e192010f36215c5108ccd1cc63a446a681011a590956056937904aa121c25ec87f1aed121e5de8b7b122e2e943b58617106a284c6bd899f073e345c2d083dd842237da12ac0ad031b214c4aa89cd000a4d745b191fb182d046e0028255176102b69bc8729015a352408d8b4b090e046c5d69379015a35245a58729107a06346928008831b2d2c59a83f7065a4de45af8b7109561ca458e8b81001224e435f8b02823702b49bc8d490e52046c0c683dd019e0f820c6d379015a352408d86cb16aa2da43948b2716f606346928917019e16fc59f418da6f202b46a4811b16d22dec25586cb17862d543948b27174a185c41e8b3f065a08741bc9361097a2c3208dc0ad26f23524394811b16a60634243c3dd12b1063608d8b7926f21b2c5b38b53015a1ca42438d25171216240678b3d25d20cb40c6448782364de45a980ad1a921ca44a8411ba6f202b408d83eb07ba3524394848712b22d02243c6cb26f22254056811b07ba1ca43ee8487148a2b0c5a28b11150e2d243b287ad019e2ca4868859d201a2bda2cec655098a1b2c02583931c86271c50689191c1e349c7b58c0304d5121e9bc80ad02360f746a4872912b1046e056811b090d058e2f88d1a82371b2c9bc8d2502361ccc39480530b3a29145618b4516222d0c90c8a871682131466b88331652058c4bc89a9013e172457b8101074a07ac2f8815890670ec48c0899c8b3b1b2c9bc8d250e661ca4067883316262d5c8b98b2b138e283449b832d07ee0874744859d06c520ce365868f0e521afc0fb8b1716d62bf4597832d07ee08d61c98e5483ef1b2c39484c5027212ac2c48cd7192607dc587832d1b2233ea0fbc58909561b2c04f897912ee347c6538ffb18aa34cc6438e0f0de2397c5418abf1d5a08d46da8621106621540fb4c9395ea2bcc2dfc32d043a063648589c718a504e63658a4d15962a3c58a8b2d13622bec19683f707263b945fd87050eee1dd449b893f0252390c48588ef01ba06342df81388d7f0e94394805303d617c40ac815b0d7e043c31780fc933b12ac554832b1216271c4cd8c53133a168a554c4ab06e20dbc06982111ab92566067800892a320f400448f3898a346241ed379107a02b2430cb4516862d045a4933f0c4920f639480ce8ec74ae42eb4487a6f202b46a48729019e00245228ac316222d0c5438b49267e2ca48688b4100d30f4436592db095601a481b8c5313ae10b44de89d5143e35ec40b869b046a216c6e7837903623fba0c2d379019f0ec4343833726c620747f486e3263502b69bc889521864de47558729015a06140678b4b163a2e6c5d78ba716be2eb43b0848723fa00243b083b1090e2e0456d8a9f14ba403419b8b0324ce012c4bc89a9137a287c70690871aea351c212898f03e20e244b38a15020213cc4f085c70e82164414788a0890f1784415839107622cd41fb8aa8819f061405690c326f23aac39480cf16a62f0c5da8a6d155e2bac5b38b25174649cc3b192011712131465d900d11ae30944ec8b0b126e25dc0808a230096217c2749087084a263c2548cf9090e2cf23b1c5e10ec5033e0c280ad21864de47558729019e2edc1f583e1073e2a141d8900d066e499c4ea8e150462317401a86da8fe732ec92b89d487d7312c95b866c819f4de439490c3015a061475583eb019e1fcc5a68a6115462b7c5c18b9d0caa10b408480091b3e2e0c32a84c5163e2b7c5518a61160a37bc72184a9138e283469381f11462351c6e28a21199a398c2e58235020a23223f9d379015a1ca4861818507d61fcc067c14b019d1fce3d293790e52430c05681851d560fac3b2825500111d965a28cbb13b2288c99c42558f4a09521f5c5e10cda12ec1f58b4d0ec734ac00443eb8ec21e9471a8cfd13aa12646718fb520390616056818517362e9c5b88b5f175a1d84255837da296) (ReplayFast.packedGroup 6 0x2bac5578a6d120e2d9c7a990a10b061d5c3b7876d0db62b04303903b1532141c988843720b11b6e3098249206e40e450f8ded15311afe5e18b8924023f8a358cbc70b3a1afc5e385bb0db61ac235fc5bf031a2dec5de8b8b167e1dac365832d21b516765e386bf18ee167235fcbc7190e334419b86be99a31a1c5e38249123240e49b4833d103a34b4293864f230244da63bcbc7090e27344aa800518ee19545328ae3066e208c9209389084a2b0434383890c16032c9b44c77866e2f1c1248919090e27344aa80050caa2994571882324824e2421280cf0d0e40e41c4931b228e149c9514bc7874a2f1a634c5890d96240460c84ab1d5a478c3788791221d2f1e0578c688333031c0cc80fa958b17a4562456b8ad6301a4a8c6cb095620f2057d379015e04247258633103e16cc30585b1033200bc2008de6907716242628571107504264a8810894cf20ac0a985f493af18dc606897f05aa2122446c11d1fd104b6617888b1a2a31da084d379015e04b49bc888d015e04246d18763103e3c6412acc0d0c7218dc1d48c2f19860c847b28477087207b2084d37904aa042405789d716e22ebc5cd8b5f14771f74617888b1a2a1d5c75592e31ea5275e9bc80af0d961f74617888b1a2a1d5c912848d13ae2d545c58b69122e33424ebc9d70d9628ec2558f5321ca2dfa51dcb4116b2052c7f149d796d62dbc807916a911b09543ee872c8ffb00245a54765865a1fe2267d1f31c6d09560849379015e09543948b75167204b45d486cb169e0cb45b184ab26f202bc3fe85bb0ec6133c40f80e11e32184c76789a118321d9437847fd970a47ec8fb8bf284ab02bc12a8c471751095612a93791b460424057872d1a4a221c78c86130ff920f66c8859e8ffb1b2c004910916862c445a090d116922bdc2558379102e275a3b2c757185d095605793790e5a221c12a888d0c5a1ff44234255a6f202bc396888702121b2c1f082550012184c5a2921916822d2468284c50caa48e47624697967e2da459389171d51189625589d684ab0f840048b4516862d043128b4882134de408480ae82e7222c6c38922825b222481040ed8caa0622064c0ed185e222c1d890a90832248c606812d05aa4534064836e82130cdc1cf8c2f1116248c29a8d3b05aa3032076c887234630348b640af92a202b40848bad175e02bc5d48b4b26f21dac12a8b9b01da2cd45688a1716be270c1f591fd1cce184c0b942558c5217ac3f987e1005e14cc93e92ee81db04245d680ad17521dac5d780af0eca09545af8ba725c615c492b8dc0815f254405740c9819203ea057c10916e203b459a80af02122eb45a580ad17522b6c54f8a5d26f21dac5688a131af6267c5af8d250956428c5c086f1043e162488684a70b4618840c2c0db14cd02be0848b4b175a03b459a80ad16e22ea49af8e89142635ec4cf80af173503b60848b4b015a2ea45d78bad01da2e9c971875b16e22b6c54f8a5d1d562d7c92b84ab13de287c99b878d21fa1f940c983f90ace409c42c40af96be12ac05740ed815a04249bc818501da0f165d68b71253e284c5068ccd193e0f120c2c83d03090f165cd8baf170249046ea884c86ff11c423b84370651046e80a83c482134de41bf83eb12a24de41bf80ad02122eec5b38bc317121b2c2628d5913aa403c68f8ba31cd61fca084d37906fe02b4396825302361b2c2df823b02e6184c8ae82af02121dac002878d1ade29c45598b3f17162da45d2849f1426285419687150ae224bc7589069042e1fbc2c888a10d2d04265c28bbd14ca2a9c5718b6323f604245cf41738c164454043816902e61f842d8881f178d0dfe1bf8951897a4de21bfca3b0d1e4de4056837f12a234662f28e2092a3254468c44b592aa00144e68b6323ee43da1bfca3b0eca12d441984b906fd28ee0568765190e42841bf84b48db71b2c0028b7b16d202ac5d246b196ea2d8c7a084cf167245a425580e11426267c2d344b595824de405686b10d7e12d444b88330c164ca42c08197013228ea35fcac10c0e207462786e50bba282402144b58db61afc7888f41031a2dec5d286cb01550dfe25a8d5d015a4de41bf872c8d6b29b45758bbb16ce2e246ad845a86ff0ea4317862b096e225c19081631906014435a91df08ee11d470f843906fe08fc71f881d26421b9a6aec0ad190f49147468c87120d356e5dd879b178534f604d930e9a5b1b948a385dd1b7a157498c4d1994da2bac5dd8b7916ce2f0c5c4879b08b51ac61a0834326d112d69bc87650752184c08d80ad1a3212dc692862f112e0c8441581630d621ad402880ff23be11d423b84b5084a10e416b8e1f09ba00cc7c1823106fe0e1469e9369103a03443c886c902ba1c044ea8d1f194e253c69685bf244e36fa696d26f161534669bc83a90c2602b412486db123240e454c8439086e04d42839147227a15742ee49198a6a1e3a36dc6db0d7f1afc5bc46db831a2ef45bd8b69221a2e2a12ad379076602b412a87e125d600bc30384b10f1e16bc8a64255a6f20fac1d980ad198a12d45728254896b28ac99084de892b0ec477e448da5c61e4c5db42558d0e4da208dc33726f20e7c12a80ad0236123440e84b50f0e36c40178cc5092a1b9c104820318ba1b6c69a844d01ea048224ac337103a4c8424a91d3228e33e225ac3370d0e3e6c97584b5103e)) (q (ReplayFast.packedGroup 6 0xcb41a489c915fa2d6402884e118ed272644b832d0b122a644858961141a287c7448af10302187c5b48ac714922a2c95f413994022de45bd89cd063e225c09c81eb0776477209cc68f00a204e439484e187722af44d240a18212028429e86cb17022dc45cd8b4b1026194497e8bad04be3a245098b5f133e333401284e10b850a3e33d867d10fe0a3c7e04969877620a2430c813178640c45dd4819939a2dea407c89507720c9c7bd868b03aa3d6229ed1351d550a3e21e88690f963aaa0a8c80f1b4e2022050c1090ca2028454f8b9b16e229745c08b4b0b120cb40a88baf1ff624bc4b189bd143e284c65f8c75051e4bf41308bac851f44d46238ba71c5e2ea20a8c67b0cfa3f0443f843d10d21f2c5d3902d17522e045b88589169622b44e380ed98f62d7a050c1090ca20d24430815101da2d145c58a5115262dac5bf8b850f36215c74e8a21143e288c2c6858b1af6398c6718eb125762e246178757147635346ac87e5014214f46dc40ed82a2218414780ed169d0a3e147858902a22184328832d103244d44978961144226a4209865127122da240cc65118290a3e0a888610ca22dd45bd879b10ae28845088b5682a319f433d88610ca20a3c0a88b45169e2d240c48b4082a3218433d867d051e21fc328834910320eec4b491a1087a21a482382f708ea11bc0eb81e7139230bc7798cc308363bf46fd852902a24d6c39682791cba08ba4e4cb7f17124c740974969877621fc2c489c91de6282c396896913a614624b4c3bb1dfa30bc3ab887f087a25a418d886902a2411c13c8211115a271c62849d3831227a24e4c589065a21fc4e48b9f174614641fb843d121621a450687cb1ebe2e724e4c58910fe40ec89d88690f223b142628b66903321fc33e867b0ca2206489a90a91f9e25a43ea8dd092d330bc89a887f087a21a417b8473198637ec294860f1c822fc240cc32d10fe20645bf8b89263a468457e83f7087a0384744812f10d2284c0eb82f71276404423a4819865a21fc2c48819227621a482389611352251c1d28c089033162419683f712c220644d48941128e040481d8b010a32050c3308b1a851f21fc5a18a01065a10f44348791208e0bdc3e5828f185e42a43ab896903da0eec7798efd02a245ac396827913aa08444e4496988ea11cc1c883b907e23b9458a428f96e60cb45478a4d16de2dac5ba8b7907ee3a543ad89d3253a0a3c5098a151af624bc4f08d9f1f7625a423e86f090c3311c81b906f10c22d52837c67b0cfa40b44cc4c15865a3054836d25f16cd40de1a49037201d40ee2c4879ea01f225480750378cf619f481683a508764d42816c43d2041280600b801b1401408643d91ee81db03b45aa49e9802e006c00c89e894172d8c2558413182e282c4d44a0180322802505cd1f1415405e43d9048859f0b3c406500fa092002269dc8870e5234ea60ac32d0b121e7c60a85f6989b163c26385f6821331342c18b510212403c4489020a01f0cb45d5900f062e4932807cb77170e226454c8b649bef3b843e59284989b160c5d586cb0b062ddc6268b5098eb038c30c85a0989b2e845c3858917562b9c534879f177e22b44e3899b201e3fec4ea8c4d1fca404c602907701c61682626c58915562b9c4d48a1f1bee31d46268bd6a0271dbc10f8c50989b374c626500f97422e1c2c4879f177e311c5dc496d805625b23b4c7a90ed11f6e3ad87da8ee325743b842558c5a0952231c88908c5223600e888c80bb18cc02e50018cf24a1a165c2cb1e9d12363ee848c9e3337ec78c4bc58686449a206c40d1789098680082609e87206c7a14e33a60a16c255ec89915790956445825480bf214c02f44638bd6118a66bc4c919ad22361a1888c9a2310c4719405d80ba1512019c01b00652116859919e85972114165400186920002357c01b1a211ab635786ac9f5f10c47d74fe38b2a492a7dac6e325912a961968aa48c0701c43014f9f8f9644b27c1c67325ad123637d848c9ef30cb497f4f658bbe4c227aed1b315813d3619d916e9e330b5c8bf4e4d8dc23932788c3a123bd23b62f388ec978b0cdc836445f88be2f12759c24f1f3d3aa63728f4c8c13223c3044e97910649222a2c6330b61144e28985449d1b0e6490a4e1f8ab6494a705c09d225d255e289895687b70f6c9954dfb85ae404a11bcc051b8a2f5c11b889c9bef287c7768c4d9d422f023cfc32d0c2e313474442378f3e08dc3804ded8caa3cf205bc0b707a503b65a18b49168a03b45a045838b06222c6f64def97362ea45d38de716bd1e2e294878a9bdb02bc4514de78eb23d4a2bfc8111ef215fa6dfc57111d536c644b8cd49b3f16447054a118f3628426c8c89319a9361e2f88d5d877a20ba69dc3bd1051160e2c180af1a592a662c486cb153134b644b88a29a4b225c2f8902c9a2b488400289169a0b2e0459a8b1d16062d7c668c589134f0e4c4d34c77846a2c5a634c0e107ee0cb42c4890b1336283449b8cfb15a22f1e377836282732d5c5b58b7b098a04e255ec32705020a0c0fe9159045e11dc16a8f5c953343846344583897a160a36dcc5307ba3b3a358c65717ad160e5e386b1178e160c35fcba317362af45d246b187620ee491945838b062f1c5d68b7126be2ea45af859d8156204c4f94583978e167491986b11ab62cf43658b79178e2d4c35f8bbb1786) (ReplayFast.packedGroup 6 0x2dc45cd8baf174e2eb43b090db065620fc1d2842f202908de1e6806b085e0e94243823108ae2dbc5b9823716f5115e06483cd188e115c5d1851116b9115e035833f085e0e941c48101090e08c41e68eab08ad20fe2c4884d131a26a46538fe488af162451c84c516c22da432a8864879b03240fbc06b067e10bc1e6877b1fee0e941c48487112a41246418f9b04a2025408785f4819301ac0fb8f8908060ec4064887f086a344c7d7846f04e6464a064c1f7076201ac19c840306e2034c064883f08ae321a41fc6e90d7e2ea45d6935f0ed638946a88df888af0ec419c840306e210bc67c8f9b07b24c6a0fbc06b03ee23dc22b480fa3160b2a22bc1f71d56203c92286bf0dd225d486d84570c2e20d45098a0d1af6327c4b18b3f06aa1bca407c06b0a1f222c263cc2f1ca6303416891d8846f195445741f780d644d411b887f03ee0a3c4074237a26a1ba44ba806b226a1afc30b8589077e10bc19f83a51a02121c7cd83cd020208c4287898d167e2ebc5388ab315de2ef4365876b1472131c26489c9164e19344e389cf183231546998cbf142a251c63a90d7107e195c1fe82369393340421782211542043c7648b0d07e2370c6a8883e931b185c32a884d135233346538ce3137e28846e78cff1bf220e498f869b1c4e351c1608ff505de10aa4bac6bf00d62eb45dd8bc3085e0e946808487020208c47488ec31a99115e30b8e251336267c64f8a13106a115c4b1c6552711254e30b865510b6303c7124819a05a2062480c827077617d247bc87f086a4214435889f90d219ec82383a518812006118842f1001219673d8f3c9033380c407c3e30a791ba640c8b708aeb142473e8d7f1b1a4b1c8504551a13227e229ecebb21660cfc44f44f591ea0aa2243c33f070d12162628fa888b71b2474d43e38cfa112443543c5867e393a0e1c44903850a3e147834702ee3dca0e1c1751006026433e81c30783142418c428f8f960a8c7cf86e30a121d520fbc67b1ff2141c3e48be30c22092448c83e30ea107be1248918831b0cfc1c4909d071d00c61d888971c420cdc8d883870d5600c49a841098b06199c59f8b2d165e2cd455f8a410cca19a4328868f02122ce4867800508b62caa084d2f5165a2cbc59a88970d1e311c07e8b3d165625d43d281f7114501ae0358bab0d9601ac0c68bc116a2042459d933d170e2ddc2c48bab066e0e640f78bbf188e10647468bb906de034c3cd821110ae28846bd899f18a238142d041ef970e162466b8ba115562b9c5348617000a13d441188571dda216c3d688c9131a07bc4de8a4b25b615d20f7cca719c63f940f8418d80d6042459d8b8716a22ddc2c48bab0d9610ec19b83c3073205cc1c38101046228e40c6887907ca10644eb836e831b2ee4365858917422b9c5348bbf0c2e1dac0c68835066a0ccc5098a15199a41a42e38657135505ce44181731c063b6491e91ee831b2efc5d090df177105ce441886b1c0648f2035c1090b0619440358813102a14f40b9818d17362dc45c092fd175a0a3c5d786e91352287c4268dd510b5063608486cb00d505ce97a806b8b0605cc59a80c900d60f140648bad16e20ec45c08589112a41245af899d09560fc499b80cf174d05ce24280c902e607bc2c18651031a2e8c5e18d5b10ae28846668e631d2204046e68c5c831b03240c6848683df22540b980c90b0619440f79049019e15445e18b6724e60f02356c99f0b4107be44a817301922de482480cf03dd05ce2c1806b8cf619f403540c982e60322035c87f076210ec760806b26a112162c1865116522cbc5968589090a2ce43568b3f1d4e2caa356c58316522cbc2428b2d0b12194433d867d10fe444c89088690f963f222fbc32b21d5121624280090e52203a242c67b0cfa40b4890441386860482150ce791ccd046e1188ec0821304240508b7717562d443658b87175619442c48ffb1352104c5b240ed874e473a050c109014203b408d86cb1695046e33386650cd2194429e86cb16e22e047e08baf175a0fdc08d8ba9004e3ccc5098ccd11ee251a08dcfc1112e0c7c1d284371d561ab423a40ed8212028433386650cd2194408d8b7117022d2c2c4832d1216271c1508bad226a311c5d380ed17510a865b88b810b122d2c1968963197e0d2415080fd1606308c5af42a196960fdc5d7832d121628347fd8a1f15b6297454f8ba915a23a7441c8af112a6216c29087a1204d04e63948d5c8237042405086650cd2194409c8b43133248645a28b41098a2fcc19583a5086e046a09cc1090142199c33286690ca20cb409c862d1112211c425875705ae44d462390a919861f443c5850f26b617dc4808acf17162a4c5ac8b8510ca2e0c63d84ab21ee271c2b984850986327c4ef885f05424dba480c5891416258c4808961091a25944ec89e1143e104c5b08b6913d21fe4621885f1a9a2c4c142842504623a922fbcb6b1402458c5b98b57184a0e9421b901482730cb408480a10cce19943348651069204e42fb906d171117de1a486690cca199c32881390bee0cb468a890b12c2283450f8e8915e22b440c0861f0ed62a9c5328ae3257e2ef22fbc349027217dc07ec8971a4a07ac1dd85f10e52014c0ad8159021e42cc07e831f086e29ca2fbc3f7065a272439485f715fa2c5c11a8b588bef0cb42c485f718d2131457c49c987ee)))) (q (q (q (ReplayFast.packedGroup 6 0x3e7e2d883158fc24daa182c297062a0c127c3c0eb0b6933062f7907301ea0ed466085ef076a2f24017882c9f031f843a887e1211e1d527bdc5ef11653d66847802e8007000c2a24e73a64a16da6e0c67b1a8535ae68f85711b8127fe43f89ff0cf635da4ffc9ff1ce6206c75b887f002e10f4434904721d527fe75b887f13fe19ec6b588670ab24322739ce730ade3d627b9c787005d3d6675b89ff0cf6025c2818d6b219127fe53a89fe9cff39fc65d49ff9d6e21fc25e843b074a19dc4ff48d58ae238dc46a87e49e8b10ec1d283809e6b21fc4514e798e4639e275bc87f0cfa3ada799c7c71fcd3b263e292ac9d8b136457e4ec3848e0ea48dc4e9d957a124457e4c6f8e4e091c1d4912b18de1c743bf8491071a3a748a3445788ae00ba752d19715013a7641486a910593a563e38754808b011c022809518de1c7c36e87d69d231844303819d264139e63dc915e9c9f093c36f871a9c47008400c84d90f9e388a125c6e1068a006492387cf049538ae22391669bcf1b346f34e07888e446a701c7cd09a61c62539cd4314e537be127871e9bab160c74d86dd0dc21b7c40d842f074a37469b383df02ee13d26e6c09901260d1c27a4d959b2a00626e4cdc910ad0aa616282a898d310bc6344dc3922e30526dcc55b0abe1c6234bcb7b0d2e2eda6d6c68b236e2bf227ac4f507dd369e17b82f30e35301e3108c0697c72f8c5ba4d8789ae43ea6bfcd7b0dee0d544974d7982ea20fa6b2cb630f2a2d826a8ca950a122a4268ac4ab0d9a36ea682c4d3092d33fe57e8d370efe1c6a668c73d241a216264bc4ab16b1321e3918c77912a228a637c045008e1c725edc4d317b531a6165888b19dd311e2ac85551c9931064458e52984b006c00c881098471b7c3708810982b2dec5b48b3f164e269c5864c0f90261e32604c71d0e320c043eb4be38f2a2dca158c2b117491a5e366869684971c6c125820526fa457a5b5c3a91f0d2bf638e90470e312af62ac85550e312a8638d855d0e392a6626c80450e39160e0348a110cce160c2228e2a94e71124223853c949b45942384a3b91261ca46c34a398752143a508c0691a3200c2505c19907d927f617883e6936f282c58549398da61cfa07ec4fd0a6d03261a2809480670d1c6b2403180d200c403480331126032419c840307620dc4217840317c211c40f58198819310bc01980691c0e24e404e809901fa0e940648d01264e048249cc03300d2224c270833f074a058c68083870026425a270c8930e5213846c3805090333d1442d46b580260fba25ccb8916f22d9c59e8b2519a22c2a25ac9b7203e46844f48a0119a24482084c8932091028616a822e806701a401980318142160c332866900620424594403380d200cc33286690191067e0cf84768193225c710842f074a1aac23a848705e64d42019c0690d1e032444b80330dd2491475589390d6a4b8c4aa85890972184c3159165106a4364506832b193e4254212918b07ce1cb40ff8d251f1212d468244b980d2225c25c872d114512e603484b907723404009860a8973225c69285f111661cb225bc051050500ce03480c913fa1a3c37486b50c2618ac25b916518de284421984310066206437284b89033109437492cd255a1d5c3c8894d1031284625b8c6f07b212e24fec0690192225c60d8ac113fa4da24aac9551701282e5818005160d27f621783a51146088439649c58ed636b225cd3690dc61424560862b09722a4451592f309bd20665d78b8b21ce2da235ac6b517590f1612a8175264e200c04942558132026c1e040c991123e02034c0c900d219dc6b5858283df1114435412d9ade45a2034c12d188e032444a906b0c9e0f142c186790cea0e94641888d079a173c75d926513d2006482c8519140246d480f8fc110ca0e2c64b8993138a00dc4fe8068825b07bc06483c50b062064445906b215219e433a8c831146173c396866104aa4994958812d0c1d27e659a8b3f220e2cf24ebc0e106c507be89a80c9078a160c33c8675074a07bc44a864f20d6033c1e6899922420cb42ba43cd863e10dc1e6457593d21464500901f136e0de489041ef806610dc3e989eb26d23e6c37185090aea07bc9ad89d380e601c43c748b7916e20d24e6ca6115462b7c6034811808e010c2ee464f8772225479a43c5885e0f14165833f074a032482184870fa63a6c10483df04a23e6c17982f907de3cdc23a889510310b2e44582cb1ca50f1606483a51a02047c21787d3090e0cfc82183c50a1e088475d8aa10a061344308860702de0954327852d0a6214d42b08a2b0fa22254193872910210f8e08b83ab07c6410a18ec31d04860a02467c8cf07d9272640b89a680d30874034498d8ec22cda4bac839106e1d848c148f7868a35e21e2c3a90a1e14441d4850f0789227e5cf8b5d18f62e72101c337073e2b7440e888d26c6080c8ca486598ba34dc67c483f8c22438c30548198dd23aac9308c8725c637ba1e2c6750cf2173c75d83c48a2319d433c92d28a1f0cfc220909e88af14cc25c43e39a6e0e2a1efc043008a0e2a064c06b019221fc21a886b07c6227a1e6c47508de07de0d081ec819303245bf83cd188e2e245c08b6b03ee2e0c3b08a3316b107de0fb83cd81922e2c5c0806b0a1e255211bc3df10710326064889500d620640648c4700d60efc1e68eab046e) (ReplayFast.packedGroup 6 0x131427586271426283450b8ccd11ae270c2e5879d02550d9e36a8c4c864721e47d042d98eae4c52095c69f035e04ac7f742ad8fc212cc3a8852b05e2202a064c0c9062e0ab215ac5ed1b150ab6064805d13fe2d945d98ba117560ab45df8173177215c43c9875b1e1627bc4658fbb09de181c30988ea855b03246f7429f8ae22ba214ac33f1e1a0ad2138c0f506ed032606486670cfa19ec02e89ff00824a140a8c7c111060c7c0a8414d86460a0c16a880a819711c499684748193199c32889ff1c660324333867d0cee01744ff814d231a032c7208bf126923ee20a6c0c913fe017433b866707ae493c06488791c9503264ff86670ca238cc4ff805d029a032440d8271052a126424786e7053e0f9c1f8938501920a548478c88852b032440d89ff029a199c33b85b70b6217ec8e6814f071109c633e867b1f92006437340c993fe03240a6c4471db103264ff805d0cee199c06480cba48a032a064c0c9231a05bc83f909913fe017433b8667103a0d9c48a875701972d945c38bb317422ee462f8baa819327fc76c89ff0cce19dc02e867b09be032c40e854b0191032e24b860509fa360414a922f00ed0176065805d0cee3cfc1e087c30dba19dc7038d6118422112065c05d01961ee479c844d00ba19dc38780cb0f723ce40a6863104e2112c42242718cee027426b8a091f9d0536065870f00ba1ee479c86771be5032e156863313fe01740659245029a184c13842ad829a1c3c02e86770c0e182c3f091012046072c6118c710bae135402385e3270601d440e833b0e690536387805d0196053433b8f3905b21fec70192eb1fda4e0430982ad22b91fee33b82d922ea2112387c05d0cee3b32065c67725da332c7b280cb0396135c26a8c3b008e2a549238f38829b27fc0a686130c664914138805d059319dc77042718f222a620a6c05d0cee181c30587e1029a09c4387933b222909c633b8f06829b19dc30586071c0e306c0ba8271102240c400c405d80ba05341648f3f07833d749758f3f1fda1f0c79f86dd22ba4acc8ba8395887e3dc2164c05d0f861b7433d867d17b60b241ca8e4f1d890e563e186dd072a142426c8be71a6e0be400a87fb0e9d0e5636e8e951f3a0bec00a42c98cf619f4711805d0dba1f0c5448bdb029a27fc1e084d90592007c28483951aa10f064718afc8593136424583c10a89017602e814d059218a430387e11fda221443542c9859201744ff8dc10c2618cc5428faf25d63e5c3c887b91b4d2a166e086330c262a143c887b913fe369a542cdc10c66457430982c900ba0534433888305590b6604d9010855b21c4212886713fe1e1c8ba843f08aa116422e887522be0ab416c90c9012e1b8455e42d9803a2a147fa42ad8f0e2b9455e86c90dc20ab416c821117721c545df4ae58c2243240ae8ae51b2937064ff805d029a181c3f083d71bde3fb443887910f72370229cc6df0dc2024a164c05d1b3627fc16486130c6618a429c89958f22369a29cc9ff00ba0b24319862922ea05343098e1f248a18c48ae82af0c6a1cc41298871087e38fc29c8aab15ce2d945c38bb317422ee45df8da70cae1e6441a88c9142a24c4758830f1c2d0b264ff805d029a181c3058e73132a22141644e7380ba181c3f089ff029a0f5c7398dc10f223c1e7f688709b8349145b28ba117722efc5a88b3b0ae21c261fb8f2885931cc46e0886710d61c240e68017059139ce02e8def90f24e2a4cac0992229017602e89ff1db21f3e4418d8e80bb27fc33386511c66017433d8e730dbe13644ca87cf1bdd39ce02e867d0cf605347628afd1d3a122c815405d93fe199c328805d1c67184c3198e1fa48a2d945d08bb91cc22efa02ec9ff00ba3b624cac9ff1db1017633d867d1c46199c0a689ff00ba1b7c7ac8e33132a025202ec14d00ba27fc33d87310f0e4c3401784d9092240aa6cad295177d01763e7814d00ba42441e0ce1f0916124497b8eb8829b0f040a64bdb8cf619f47b8414d829a3b3243ac6df17b6006a0a6c14d13fe3b644418f06829b053476642c98592388c12087cd1e490b26164928486cf0d141b3424b87fe04a20a6c67b029a27fc398824b24f200bc7ac8d39261a3f22125c67d0cf614f44ff867d0cf6388c33384470496365404a81771ce621d42d84d958dbe3a6a125d15d0c62180414a8d80829b05343f090150cf619f41258d9524f21ee457e915f1f2e424c04a81772281405670392eb0fc2380c18c424b829a27fc33d867d20fe092c93c8afd0dbe405484c80951db105360a68ecc9c071b7c7014ecd9c0e30d4222833f0f9a4cd429e4dbf83c23b326d3d24515332d945d08bb91b7e2efa1edcbb30ec22efa0a6ca99086a19ec33e824b13fe199c33e85b70b6217ec0a7814d01d63b6404a86df1d3a20746d3860f07b611b254cc4350cf619f4125915d0c6218041c18d8110360d1c14a8fc9153140c63e68c34952b451c286883f00e642ea1e0cc130f861b7447b828f068e396c54a8fc907813b1633d867d1d894056318863321261e1c0178afc8fbf0ce43ef840b058e0fb2808c871039a20fc3088ffb89223e5a7fbc7b9187130ae1a08c2a9feb0ab49364fcf9f9e43227f3c70d07153f3e1388c4721e93f2633d867d00353ebe24592ea8567347c67182b30c263ba272dc67b0f92141c6b086110dc6396a7d4d26713a9)) (q (ReplayFast.packedGroup 6 0x84410e82e9164d1fee6bd8b7b18f6291c5db47cf8a7a2e623c7c6fb0ee3160c5cc4765843a1dac39b4309897e130c5ec41af8ae2413434f81af1fde07744828c050ede0c243f747638e4e20a23a4c0d315011d1636e87271d850f761ee85a28e872af4286471783a61a12140c28104fe0c8411740e981d2293a0becd0102f91c3e2298cce8dab10e46df468b972e2e3c0028b928d0b1a14020868a8cfb14d4324467b8cee194c2d046778b122df2333c24506360a02329c9b5172d18568c0871700ed18164aa8b8a8c030104342886c8497347c56a8ce30d9a3ba46f892750495154e48b8b7b0ece36ea0c7c5530abe1b1205cc0b9031e2fd22e2c3b11fa1161e07b83b50bde456c0ad455d8832222c42445558c8225fa29ec3a91ece160a23ecdd517310f1640d92b4872b160c5a342c980822d1a155c5e1062a407214acb51154a2cea092c633168d01be965903880d7010433a85cd1811011e14a8b76808301043338316808301ac02380410b0601bc7fb82ab024a1b741ca85071ed249c476441cd8e4e38a20e1c24d1c9220841c3406f80d63adc037417996f22dd41bd88ea80df05e403580411baa160c09280471a86006c00c806e82f321fc035406f802e20fc864801702f21432035c1c3008e01ac03791490591070e020806f00d6011c61a855d193a175408b85fc80df01ac092804702e601bc1e281c3039a047c1e1811f193a12ec2268f390f2211f485e86131582408c40844358492246481c43c5a60201ba16cd0b5175107360238125072a01be0358047024a05cc0e6886b1e7201bc44187d480df01bc03541cd83a2073416c8c9c82e7005c612406b808e01040b983c51dc601aa207c95d24121dc21cacf3f0f861b741ca43c582e60494023840f088a3fe41e2853c881f05cc0928047088a0cfc7fc8f6d14c614f4606850102ea18320b9c041008e0aac5d08b77177e185c0b9858700d505ce1558041086a15545d58173177e2ecc5c38b7717422ee4207875b214a41a450a4555808e10d4092887110d61f342aa45879b36265477045558a7a10ec19f81750aaa13d41268f0c8ad31b84540455582ea11241f4454b8c2a371226cc03f0076402c549444b8dc20904550429589562d92147cbdd16dd0496020828f024a160a147c099013a011c020828f17422e1c5bb844b177e10f40b9911b10d621c45dc8bab0f96411c17e8bb3214a1d6c50a89e11f7613bc14a8bc52191112e023843d1861111e5a18b491d962d0216dcc7b16810a3e16d8047008216ec1558125175601ac14784471d2e103e5df8bb316ee2e845738aab0b762ee42078749214a1d6c3298657142a22ac4f0898b12ae3eea155c0471d4104960239174816b124486440478cfa19ec05a80191f92005c02381250082160c6ea89991d762f9c4fa8e790046280433b91a10b12293c7eb91210eca407a092ced9016b0aac05a80410b06049400a887320421b743e5828f0cfa19ec33b824f21221c6c41084d90ade463c28493710896363448c935a884700ec64742fb8dba1c9c79941258082160c36e87cb0cf619dc17f82fb17ce43a43aa40b585560a3c33b804100d6010415593010cee1f2c14782db0ca21f3c36e8aab15ce2e845c38b7717722efc30b90910976108c5098a17133e33344e18e250a961a6434d80b5035e04942b48c8e884702c496042ab80820aac2c1887f1b1d0aae21e86770ca201042aa8bab00d60aac0b9840f97662efc5bb8b8717422ee48528ce3081d0686237847522ca460416b81a108450aae43c843d08120aac42545559fc21f3c328855517662ee45d08bbf0eb6185c41a8a171386399c5b2455580822dda2a5c5890b89103e4d489d5128e07e40808231081d0dee1bd8b748557303430082aa8a3b227c5b742d985b2184228bcabf18ca2aea23ecbbf17564b0436587428123090c048444b80e601c4548878f0a124c4a1e0cbb517763eec5d642d98aaa124441f417980e613f40498178832f1cf461e925882a32eec59c83f7169d04d62b4812b88fa31244ab40c98a3a145c34c405d8dbe1b8404a404193fe05cc020805d019204ac419862917ca160409a8099110a065a09ac05d019201043148be513fe37da02ec9ff16ca2ee45d08571008201743098633177e1dac1e088ea80bb01744ff8bab0d9604d404d8b6517722e842b8812b16a201040648ac10c0e0b649758b8707ae131459d832d02a21e443a28dd91d5a1dac4ea89db177e34a463c8eb9109e139406983f1178d0546020844b0c1504d64ff8bb902562d4402080c90a9602745f287c90a0e05443198611026a3ce45df815d167610943b5929a8a9727fc0208df70191137e5d48b350c4e2d2a247c6ef09c9112e0e68870826b0324020805d0ec604d483e8be519ea3fe431a85ab1dae115422c837087831e4477042d99582182c26d81cb1939054602080c900ba2f942838e910c6213742c392d0825704ac02080c922fa054421a8405078a0f6472d853c82a318cc3c093728257010406487cb1dc10106333867b00ba27fc76c812b177201040a8412b93fe2d943338ba10ae201745d580c91db20a3c5a88677170e131416d8323177e2b9c5558a690ca20f04272812b09322cec1eb861322ba17fc16c8e60878325e44bb897d19c634cc46b89c114de172c3ce8a790d3d04ae2b8825f0c3a) (ReplayFast.packedGroup 6 0x476a618c2470e4a1b7c6188725048e1b7c38d87bd00423222647c3a7239132261238725064e0e841408439140201448ac8dbe99030084370902898b317ac62c4c71a1162c32626c7b50f6e00623cec79d258a1f92251c8a109463012624c43900312fbe3a785590ea52b6e3e28f7e93f30e84680495588823e3a2cbc5ef0b2d155689c85550c8500d62f8881f0069154e5de8bb70eb2154a01ac5bb066e0ecc20c8e8d06de09cc136846f006a3172407cb6316ce00145af47d195322e4a340cf1d1091143e340801887bf4594445880e85cf18d42c14033867e10bc1428f0f175a214c39987d117521d643ca86cd077e2b6c54f803307ce0fbc1f89165080610140ba8837032e27e45098a0d09de35ec64f8e37163a0e841ef89552712425432e865f05cd0f7e19f82210a1e0f7c00c926517de1344296856085cf0b9c4ad4c1b9582306c04949fb93f607b231fc0f70c7e16ca5f3cb0d0f2a2c1216ac2d504552bf66dc8afc86b31b743e1835917cd30f622a91a6986b1f143e3801898632a843fd4c09a36e1c649798c088a6746dc39085331a6d29de1d68a771862106419b82471a82469c746932f0282412c13984769863206c36f86e101d2354a53bca77066e350408e91c494ef35048d38e8d006b031401a453383aa3b52297c6dd00323a74640452990360cec19e9296892f1c9c61d4095875a0cdc04b85330a5214bc29a922b012a10641b78a77044a024c36f84970b62014426991b71862199c00c8c3507ae30ee4458cd4986b22440f2911108e130c61d6841914ee1c9c2fd8ec71729290e3ca8bb894031c94193827a812b025419b83ad186203d41b6805114021c945214a0198261e1a3fdd1b1234d025619b83ad06e20dbc07782251402024e0498094812f0eb47e891810ff5025604b8095003130c61d68371254637ec612c5330b6d05a60b4860e98471dec2be8806984345942198472982b091c3928480981f0eec2f4882e92d31c8c4b447bd8f7a1eec00c45f98bf21b025edc98f21da2f5a48ccbdb1785104667a85070cea181c0ce87c50dba3da450e841108022462240c6dd09012fd60208b7c97e301045c94a1180822e52505c8851b1d27a61628328935f1f8430380870d0a40142998ec88adb4bdc2b6860e932f0e74821435986b21d524c9d15d20550bbe42b82ef10b5257e3918727004d229e1db8d0690cb113400c46439096190c7b746af876232e228cc5330b6112d62558af8884f0dc40ff8a0a883f01045c741af90fe011683a907d1da62fd201bc41f1091006e667800880334a1400bc017006e388428c4017806e14640b990b30bd617c400b81af0e4e219425a401797ea284400d8019002e01140d7c0370a3217ac5f8403793d205cc8d08019002e006c5088023006e3f045fa8739236900de00c80170036284401b89af0e4e2fd4022403797ea46d40b991a10caa006400d8017006e05cc8d08a110046109c7138019002e006c50880230ae2264c4af8a23144a3ac44e182bb21121f9482686990d5e229a01bc019002e006c50880230ae205cc8d0899312be00dc2c484ab132e01048da8655084e001c42b8a21144628944cf8ef1199a3ac44e18fe5211606bc4264c01874a15d621d838c82e742cc75d8c5d181e17942f480190036005c6008a11074a0f7c1c6832b02e610ec3448583008a1c9c2ba4c0f8036005c00c8f0297f31ca466441fb8e4607ea508d0b31d7622541d2838d0876228c327872317f2284477a4bf9a1663aec1d2838d0876340462e823b25852fd60208ef497e3160c77a45ff8b6217fc24b405b9de23334843805b17b12f962da8bdd8a623baa5edc041172d2f1e5bd861717852f160208b5a941f0f942ae8f1d0cf91d7e3af8a0e95d3037c2d04ae5866e0ec47608ccf049a27d208dc42502352b5625585711a4231ea2c3c88b0b0d2af639383371a8246ec7614a9996da12ac5cb8653181e27ca2a8c0f90aa12a560208b9325e22e42544cad300822bba39cc79b0c9619544098ea68c971ce465d45878bde161c66084f120e614c43254a85896614c42d947378e6e33da52bc5eb14ad29e6020889e94c71c8c6354a4f83fa27d2500c6df1da114e6370853900ba025c8af49ffa3fe48dc67c49f5950203147524999a30a182c30785cf0aae1c5a4cac041171925fe5bf858916dd245e0698850920b1c8c6c848e3922e010441f48d79f7e2f0a44fcb970ec22e42438c4ab16cd21465b68b911a2a2d6a422c0fb034e214241fc67716d920ce3948ca49043222c9404811a19a19b2405c61320391fee98580768f1f2d245a08e67169d040e2f0810318951b3e04d81d31ae619b22a5c5b523a2031400f8c4b269e17622a3c5ef1f0d01260248bc0830b1db474240498ece2dec4cf8049030a2e942a3821d042e087c59386cf16f62bbc5598a71122e41c45cc853d0bd22c340708ecf0c32152a2a3c99f16f61d9c0248185174a151c6bd8c528d9f168c2cf80e10c2e2c3469d8bc28a8f204c366859f176e184c30b8e1d178506160248b7b069235ec3c78baf09c21c8c5938d25043a42e460a40498ece2dec4cf8d7b15de2acc5388bbd00922e943fd8bc30a8e1dac37886f910261b44367821f17f2168a024cd7b16f63bc44cf8aef156629c42b8878f09da2ebc02490a318a61db43b7881318ea06142d140498092))) (q (q (ReplayFast.packedGroup 6 0x1045e19273176a165432891bf0cda12ec6ac8cfd13aa398c46589f107830f043f285710255117632884bb0cd90b3602e872701fe01441668e2907660cf2225c8df0df10cf66cb845d234d0ba61238c8105010b3602e826f81fe01c63ff80510bc21c9c038422f814208bc03a857e80d71c9c1d4806a8403295c3f986291fb903fe2f783bd1ecd02d62f4811504dd017602e85830736017432785830e4e349405a881b0d4e043c8e040b58b061c9c0208dd5048e320419e8201154236b4393824704021c7405a902880bb193c02e40fb8e4e0ea4615805100d70ba40358d9680e30ea412382e91b2e3204035c2cd045d017603585830e4e0ee407d85390a52112c25b83b9003e007402e85830e4e37540a3822f00ea01c4124850d01fe4d6c028866721fe006229cc89719dd14a607d83b900d6007402e85830e4e051c1238343238209ec7b38013045e09244cc444b80d6160c33a84d7141103ee1dc858301f61174225881b1e41112e035858304031c9c1a18ec281f733bc2c1406b8b0601ac100802101f6160c353872700823754637833d9a96026c04c87d6840300843538727236e2f3207dc583018b17d43ff406b8b061a9c04980410b061c9c22582410e361f5c17b805104023b0a02ec5830e4e298c81a80c50d4e1aa402e806b0be90176062805d0a72184202ec58314c61c9c020805d067a01cc07d85288a7301042c180c5033214a401086a90d4e40d45318727028e428460485f48a53298c294853901251aa61d98583206a1c9c7148a630d521acc0288ebf0126181c19ec04109fa0172062c33d003a1e0c2c1885f14b603146a0485f8b061c9c61e8e288f070ecc03a82290f060cf48c092048f0701c403a80fb0c291c361cf833718563a9440e870d2285051e0a387830c6e18b46068c2f1116330c16883a50c9311dc23781c714d5051e3c18637181a19242c183ab185e222c65c8cc325520b4423b846f028e078442f881d086e15bc1a088750125217e40d86ac900b2d645bf8b8314062e123ffc3a91ecd1fc6123871e8f07046432485831baa30bc4458f1d1096330c619860f26b642ec356881c8e872d345a18af716922d3c5888ad516811ab61d28fe711451a9e36f86e1012514e61d98bca80bb01747fd85390e851a5e26a8f9680bb15643eb93830132017474e468396d2317c5d746498c92222c72546498c663102320c3bd0ec51826539886a8893112400c45f78bca2df22e8cbbd178627cc5b44561934e2c6a296cb4315ee2d044d38b1088c72c2c5bc846316cd13764db8b0c88c72cf44d38b2486db19fc88b42cb8f921f2c00c41f983f22e42101ca1f12f215c46ab905e83cf04642f58463105506d62628a191b69046608c8608833f0e241c38f99003a094208cc3a51a42221c0f38849108e04643208cc28233221c69083a503ce211c64185950d4e1c8c39481b520d60f346448c330a5a04641c085cf023e174400c8a6b0ac21fdc23a41199a42080c44381b520d61ca42ca83a50e4622340cf86a703ce3d3c423861308721a5c6268eab02323c1441e41199a6e04645ad41e78f061ffc6618d1d08ed06d6353859506da0e944438c830c9234847ef86830bea06d40f381470226332c00c82cb0d2e1e0c3ff8cc308ed0b2e44383a51996348439182030e520b2c2388475198620143ff8c33108e46242b086131d5612ec26e802104a217dc41e8bf3192d079e0da83a50b2a1a9c69087230e52221c0f3884719121a5c2968381063e39120f3c887190616542fa83c703ce34843ff83a50b2a1ca4029888714ce361423b46978b2a1a9c4438849108e32242288ee6836b221c6418d210b2a17d435386491fbe1c8c1d282030e52014c3c887f10fee15747a78849108e184c6508c290f6a3aac34b81b507021094229885f14ce288406986ac836b04040a38475084a43cc42f8e7b0369328618183011996051c1c64c298032044c21c83808c9334843918729110e30a481684bd1fa633dc7a287bf0e2d080e69087230d4e3394394883f110e41ac3248203166119263538ce5110e20fc8358aff1a422d6c3948b19102e204c1c9821d0c12314c6508e688c131a9c6728b6c86db01d403886490c11067e7468337033e0db46ce4d3b820a3fca691cb7d1a462cc2353cd210e46221c35385829a6f2c441968b0e98731b7c74e40d181a2024a3e0c0190d0a1f0461c4d21910e228a08ccb31065a2d0c4d38af6808704640214bdf8e4e2f7a4c4c87f1d0d144e148892d1312144a68ad14f00e6068c885486590ca21aa684c1eb113211da1e6c0990799341e19b83891a1207144fd4cf79c76327267ac041163127f62a78868858b0cfc23689fd058a0f9a4fec33f13fa0ca2665c31f23b9332648589c71336314c1adc35b0b4532761a38d768d0310ec7508f8310d219c417b8018896b12d457d467d909619f4424442188421a02422cb2f166219540208b3e86db0db4422419f88320f1c3c287ff033e3e52644c8472066212219dc33b067a024a1a3c671068d30c60cc8370958b0e4c09e813b03b244ca339c86b10d24b9c2a7c55f0d090e6e3938ac4868f19cc00c427f868e024a044cc3101120e6c1d0814d848e1c94790918503a2412c8d591990dc21c7c08e810f0a9e01440a6822f04fd0e6e6188089048e1c941cd8d41234e412c8cc810f00a2) (ReplayFast.packedGroup 6 0x230446484250362236c0d581051a7e0e0409b8393223e048405980e6817f333473185c30b96355405f8d3a85cf2d1c1ca85e10b7e26941ca85e10b7e04645a98b4b16aa1b2c1738b4d24721d84288901d09321bc467e89c7193e12ec2ea86511e7914463b086cb0c2620d485f8a130ca2398c697866c85cf0e542f085bf178e1b8c284936b05ce45747848603189a144408f8c4a978f42f4077811d074a3fa22dfcb4b0b7e2c1e5a98afd82f62d1a2c9c2170b26049a56ac1eb074611d216dcb4105b612ac55ac9cf197e397a542c0ef103929ce200921e94d715c470c87ef0a7e0b8c4644a678ede086c8514a5b88764d622e9c6510ba62fa442b4a1d8ca219548288b449413196c6e545939026205c2c94a03868e21aa4ffc2c916a9128e83d86f30de2085c25149f383a646b21f9c3f30bc21a120dac6cb036926de5d185711775065e399819685730ae45e1467b8b2a19ea411c005104514be010852e817300a405c47b78caa302a2a8c0410aa10ab63db82ac933303bc97c4997808239f24b1c1190e59070e1a081c292ab0cec64943598f860d6227ec4fd26f1237e0b88dcc87bf0f7c6204031808200c2469ce9304fd22de19f89548d470cdc4cb43438f861a8a0bdd135028d03be1a0817a812703bc049416b82d6024a0b8c1710125047608e809281d703ac049417782ee024a063c0c7012505ee1a18092816702cc049401f803e05ea00ec01d02f5048600e8120911b14cc07dcabd01f507e64ec81f8910f2e4c5cc8b8f16b61ce45be48619662009c5a3485f9d362d1a426c023160d1f5e43f907510ce21ac3e4843f002d1f2e43e886b10d21f2c1a3454788ee151c23847d3978e2e922b7c56f217a024a3cecb5516f62c345938b3f0726038455242b98f362e8c9008b8916ce218415c477f9ba60c2c7a343459e2e232213fc34504fd1c4621784091ca62124353c53508e211bc0d182d100ed1a6e5f891fa86b31b7450e83588d07206c1c582091fd1151e17a91928a5334048419346804b2ee4011c025004614a2248c053195d0ace07986350b65077e3418e7082fb03d47d840238bde05f42cb802301e616cc31a8b92821f1f84087417d8bde222c3884135805e2ad469c410f956a34e43a640239776009453a8bbd17521b2c5b185ef04762e7c08783410686008c09a8b8501fa192c3c88b93156a4dc45fb4135867e0d0440d823b0e5a29d42f78117209e2f3c08186610ca240047d38491203a414c0ef8613116d043e40e823b173e2eec53a8bbd004a17bc0878f8d1762491407e82b3170a27544f78a1f0269043e78083bb0a8e043c76d8f5902f9131e5f88bbc804b00944d08c19098e03fc3e98b210f3a2eec3bf86dd24ba2ec2263c53317e21a9c8fd8b9f004a329c4de899b133e131c5de8b8502462a9c5ba92210d36222c5dd469b9a66213464f8dcf0c2e351c1778c610d3606ec7f7479d9116131a353c897098d00963538b390f3a00923e9cb390f3b33045c946a7804a17bc3bf86df0d4e151c0758a848eff03fc5f88bbd06923a6c9a34025898e222c5dd8533112e2e7c5c28b75004a12ac5b144c797e22ef42998b8515c629948068b7516c612ac2638bbb0efe2ce43c18163173d1e0e32a8617004a266c653899f193e26f4509885b05de35d441c890908551dfe5f884c717762d8c8068b75095614cc5c28bbd154e299469585f1173e3d048fd80251336329c4cf8b93193e26f45098dcf1baa09845a744c7898e2e4c6b88146898f19045f884c68e23000c5c946b9887621a438887cd23964d42341c3b50bd241cc2c386b91ce915fe6af835c898f2ef49a384c7172514ce1d585e9209e2f3c26b857f03aa14cc40d83e28aff1f4c2bf45338bd22f3c26b904f03aa0f8c3bf8341068614ca2c2d1af08721c7457e8385233915fe8db85d31e3d10460ea8cfe816b160c05a803308220bec00c45298b062e4a27ec0330e590806019872900ba17ac449882f00ba0ef41d9820089bf193c019445d8ec23aac713864b1442287c5638b2b1af6234c671818112da30da1e0c8cb19c61d849338ee90e7a0ce430984ef26b50a7e2f0883280670b3402e81470f0e00cc0178041028e1fcc35f9245078203f4302901d0c2620d45098a15141a398c7588c9f026a2edc5de8baf053e2da209ad24525c6203c9148e1917523cf422e8e3481fb4914755813525c6203c3258f5b175100ce1d4814700ba491416680410a521afc354860501fa0f0409a8963101e288450f8e6319c6232c9718eab1d5a2e9c26f80330e7d0f0602081470d7e491475583c0826b2edc3418bbc81fb04d47a6814700ba14a43548787194a33046fa833704520dc404b915d0b5a03bc04984fd01fa47fc4ff85851a024a42294c05d0bd620b209ac05d026a17ac0a387870fe600bc8bc413587e2010416681470f0e491402e85950d7e14a441b8a0d193e15fc09a92e30d5200bc80e915d080a33a405746a98bc245e209ac837142a27847588a131af63aac0208bb7177a2ebc7de87931e1642bc09a8f288aff49147558605106e284c50a8a0d1af6398c75889e1193e258c5db8bbd175e3ef47c590af0f3a04aa294c14700820b3435f92451d5601741e0c14700822f0c2ca83c10a5248021e0cbbb175a49cc5da8daf1436288450f8a231cc6232c758879d078114a60a38bbb175a)) (q (ReplayFast.packedGroup 6 0x8ec63b92890c9e1c8c2f08eab08ba046c58d8b1d163e2c4c58b866f164d046e271823b18ee193c94485e108ba1c8c755810502362a8c56f8a61174e2d845db8b9d160a2e0c32a84c51c86271c50686f30c9a20dc1088e1b166d11763918895074a0f347a284bd1fa6157c38b411b98ee1c8c75592890bc222541d284e304760f3432787dd02362ebc5868b8b16d2131422e8b3f24ba0e4c4e389d118aa25043818a8d0462039c3d2c42f090d117663b87230fba138c11d864f112a0e941e692890bc2046c5d78b6917160cdc0cf8439082a1ee469a845d046231745228121012511762628fa91aa9067e19b83a51d82067c12881fd1f1202bc5cc411b874a046c5818b5f23fa012c22e833724ce287c42d84251d82067c12881fd1f1202bc5c7445d874a2cd43fe821d24ba0e4c21789d1090e22d4639411b9d560e94082845d0f4a046c597800924ba039c4e3842f18aa42ac243411b866e499c4ea8a1f1c26046c51a47a58f4a1314872864b19d612a424f8b0113aa012c46589b90e7a14ec2798beb0aed11763d28b5d16b2389c22e8a1f0f7f0cdc93344498f7e1124435480b8ca219b23a1cd1f19c61bc441a8499101519be3d2864a8af319bc81f42ed8e060bb437f444f8bc220b46b483ab0a950db601787f2820b0db45948eab1f5620c41ed889511ae15e4082898d114e113c2f085eb0bde27fc53e84c515ee039c1d29049085e0f341c08487020208c450c85ca889f20c41ed92891f5504164538fab10620f6c44a8105135a276466a8fab10620f6c2bc84e306da2bf44ff84c507622ca475587570e521c0c118844f1d81138e44a900c820b3eac41883db0af21d5c2718743113e04142f7802f1791138e09184e295fb178477c44e390620f6c1d8857911ae3eac44a836d0eae4124695844f066e0e242f0810109c627fa2bcc83107b62ca42bc48d790620f6c594857910620f6c46b823b14f9235e41883db14f2235c7d5889516521d5c32a889f13fe41ac82b85e1005e19fe77c854a8a1f19fc287436d96522bf20b9d02d06da3b4c0b94b4382ee03425a0c34710cd2ca641883db190e3eaa008c72500220c9c3f886df1e290e16726811d070a1b7c3904b118cd619bc00c47f18e4a1fc2583c439191d19e633c867500312bde418889f15ee0d24347804100112bf63b08ba695ef193c7d54a79906229e255cc0410b06298c6ea805d153b00240734a87a30211446ed4a7d8ec22e7250ec65f1bfd27fe3b08b82914f1d845b0485f886e312241ec33724a916b68d886a28af3160c44f444f886e10e400c889520324a2419b84150f7237d4227921d15ba11442bc85ab0b5a48b429b47b9866e39741154415912a298c19b8075082a0c9490e8e11044e27ec7f4823b13e91d0e3b08b048df322648c0847108de07a41928076803f220c3dc8e86803b007c0e5801c803f4d0c0e5801e8aab177c26b85d4830b37140c2821f0df1148e6b187ab1eed111e825838685b7194456042ab8f56326a150c1eb1132229a073c2ab1a32039c155853301f60a845a18b4105922d3c5a480e7055614cc22387430dba217c0558a1c85570a845a18b41168a486422382c9169e0aac07384ab05b620f45a6832b1825111e4ff844716920a845a18b410956039c36486cd169a292c40982c90556148c2cf899f14264a945a988890aa9148e15085231651292e3938ec31a4a0d0419b805100d5111e36482c9169e0a845a182ab01ce1a3c5258b110e4e3b0c0778bdf168212ec26a84ab088e2d146548e5e9497204c5a082c9169e0a845a182ab01ce12ac2b8859f1342329c4be89bd2116292c57b8533168928760bd8b528f1f17ac62d468d8bd61ffa2b7c6dd0add0a8657e82a08cbb17ac66f42a181ce0a846438b4e85430a8432e80e700e20a8457b865d16522c441c990d10fba2d4c15580e704761c54366878f169a21fc34642a18556039c2f783ab0dae2d3c5a08a75047632e45aa8b4916a6287415092a48f1f2d545a0804b169e2d242b882ab01ce1bec5618a8716a6430495288eb1426285c67187a31dfe270c0de878f130b292c42a82028cbb039c30180e7073e11ac028865d066e0dc469a89850bc2160453e8727067a07324c2c39f1a6a0cdc1b882d3206a08ac010858117ba12ca235c39f066e03fc2f7900d153a014c2358e748cbb039c32e89850c0616da522c39f066e0e1c62e81d1223d16061cf8337049a16024c2c39f066e16ac1b88d3505a645745a3465d81ce16d4301c3370b8730ac40e86df012516061c38c5d05cf074409041e79112079a155c2e7168608ec1558b4f0593321c07342ab85922d545838b4105ce2d0c5a3861305562d245a3861301ce2d1496c8b4d0dba15bc85e8ac10a123f142c045bf8ade2b042848db90b03021c34242e78b2a0b9c3478afd267d0b9e5a4889701ce0b9c0e693650b2a14b63868cd4872b17c464642e7969216540738b2905ce1c9c1ca92190a4714b4288c5f1112e346a1cac0e705ce1c8c5a486130bca225c5a386631b0e1af468a85810a464a4a173cd2d169106c632e8d0c826f047408141058bde2ae2073c2c905ce2d142df811916a62d2c5aa83950b2a1b2c5228ac3150e08ec44a864f201a0e945a48b1115ee0f345a0865500961314325842d1c861eb44e388e712ee383c6938e0d017e28846e789851a8e) (ReplayFast.packedGroup 6 0xabe2c4840f12ba232406c90270cbe48420ebcbb1015601045db87a10f46139c5da8727163e2d8456f8a6115461e1c01792450df61a3c81e83c30c263ecc80e8b830b621954412881f0bde2f9c22d883707e2075c4e089bb1d62327c70b8d47060e4b520ebc69f0382075c157837e88b7285450b8eb11386385c18681c087872ec40208bb70f462c7c56f8aa3106a285c67189c307862f9c7338a0913090f0e5d8859d16e601045db8b1f19822cdc10e871508b64d12055cb91172e139c3938b190d9a2d6c2b684e7078621340fc8b8d15fe02ac53a8b6c87871e444c480e710fe07e439381231726170454c8b311a4616ec1d8887f078517061c99176878710ec1e1858110da074c88f89548adb41145cc44e7a5c6139c24680410ad912362468bae8adb2e3c2b5c7931721139e97184c684b7139c930825b1731139e5de848d175e1c9c68c851109cd154e5db86cd16d22ef45bd88e318f62aa460c83f1142a4962273cbb70d9a2ef42468baf0476370c2a98337073e16043a4425b89ce01045de8b69176e1b340198b27028e2f0c3c3802f248a0db480e85b70b620ac45c580d30bde15c4586804b0ad63ba438a8a13142a285c77f8ef11d62270c2758e171cce096c2e0813a8ad701045de848d175e2edc3cc879700662c9c0a38bc315de29c4559854124ba076c85645418c3618742b889cf1a3e270c4f7875f180a1ac40e044e78c2601040a3803309ce1d9c92144e78c2601045de8bb70d9a2c9c0a38bc30c621c54108821d243a42b225ac041028e0e7c3c38033105a00bc2d886130c62487410884b5091a076c9718bae896b49145d88bbb1b5230da16ec5eb06da20b20edc60326c507660978033028e491474d833f028e2eec0208bbd085e0e94243820903b21b7c6e841d9841208c45d492e304a20be47a1412f825e05460bc8631259d04be02082dd0c2618a4319915d0c622e7c15784b50ade03bc5d484e723f604bc56680ce825f2eec5a78bbd109a2b8c5328aa71672054412f812f1b9215040ec81db16c61eb42b544e785ba184c314863322ba12d42b790bd0bc204744cc934f189512d65dd8041177a3e6c2849371066e1e440a88dc90ca247ec8a38c4a85bb42f401182dd1f361b8c560850926b63f14043856d23ca295c34242dd81de207416e874725ee16dc8a884b285bb0b7418a80ef217a01045de8023203a16dc97b80932636141c9a3873b0d0a0ea488243158ade42f402087e109664bac09b80751f4a3e8c9b64179867e3e6c0bc42dd8fe617ac18a41b39ab62eb20bcce9b217a306c0bb88b70c1e304400c89b30e95037e063870d0bc2375422b8a171386283464f8a1513c23ac45098ef1133e35ec07385e500d21bec33885e90b7606cc047883124c2041480180df096a282416e8be302f10b762558b610f2a0b720d9cb7516c62ec4082813189563eb206fc08f0f9604c45458a4916d22d5c57c8a090f2a167c2d388130b1a037c39f84a11ba60a2c9354131811e15c434c86a103661f9453f8b2715e62c543ca86590b3e169c3f5858b02620b8463384e68fcb15c482d8c708f972c7c81e92de88af20c441a92450bc2375422b47b981a61ad2386c5e51062178434bc7d116b5115e2f285e100d2115c21a856e8ce317945cf876b0bca17840638835142624ec58d85e916022dbc3388b8d00d2375407380b103162ccc61383f707260d7a338c5e50bc2031c41a8a131af614722e6c85f26ce00622c2c0b10011115e2f085e500d2115c2c287c70cf22b042b744578bc2179403484570ade135451545858dba1c6c34b8719049a173489f8eb2818f17942f089b500d2184c2f480fb0ce21c341cf8069066e03ec57291af0b0a217c72486df0ad219d406346b587e2118a338c41f1369195e1d48c2b0ec6182619e806a818f031c30545478a8e233c305860f0aae00622a3c175183914ae3ca8fc685c710642a3836e856f1f943f782b705c63d4205bc571142a285c75889c30fca1fbc15b82e31ea20c3c82689310cae29aa005c0e5001602da231c33725c1107e0048dd501cd0bd6121919b05ea09e4114822500ee12c408e42fd800a2e3a136c077228a1af429585b083f321f4641843b0bca17c443e87cb03f2182443488a710d64b9c1a3867105fa0cfc35a915283f31ee43e588530bca17ac471804101ce118c0fc87fd16b62cc41968b8f1cda2e420fcc41f0f721bec23187cb10a617942f588e30be221f40208ec119aa0e7c19b8cf9046204046eb826d03fa0944180886d0ca2171c0fc89ac883f107c3fec87d0ff9118e0208b930f9601045c8898d0082118c5c7498d90fa339a231c3a508c5235e57f80e116d9118e37d85e50bd617c446b82530232039c42988e30082118c5988ec1066e33e45278adc88c71b4c1298349115a118c4e3925c91af010480b8b18914f21f44bd8a028ffb459c50147b98bca2fd2304c87d0c1238ac1a344c190a600221a2d34701ce214c945876b004e29045418abf165e00242608259106e35bc710823b07f617c45968af51656162430f84ab081e001c81380d91442374c1a240d99af6267c37885a301b21a72260c0e7268e009c5978b0f142628346bd8ccd193e374c55f8a831482388411d85f1165a2bd45958589221a187c53384c11bc6301a337c7271a9512f61d28d011d361b7c08e411b89c6))))) (q (q (q (ReplayFast.packedGroup 6 0x160c05883e0815702ac1bcc17b173102ae2278767015504ee4e483788157113c22f87d317862dec5938b69161a012c23e88e9027602ac59f413b874a0e4c070813b0b4e04044cf8d0114263a2407340ab889e2e642c180b114c602aa23ecca719c6169c06980e108fa2cfa227c44f0cda17842ec811f074a4a2466c81e70e5a46b436e8e4d212204749328b98889f178422783a525121cb466c444f889e122c2f08efb0969113e22784d5094e12d62b781e6889f113c39684a78bc23bec33f445f8476117c5de8893094e34c43b844a78ee217c42f2845f177a298c6e1447d8d6a20e222fc7dd03ce117c5238bc288bf1f743b581e708be08ec5cc85830dba1444768879c88bf11f43ee85eb08be1cb466f445fa6f6079a22bc1e518410f9624c8b6905463e043c887c724f50f0644b800886db1d3c3a985590a15000e001858285630f9c101c443088200620f3c1e705622c9a0f3c0ab167e2edc5de81e71c02284a055c1e7142a3ac45098d7b176e2ef40eb875901562f0c7db836d04062da21b6cf1b0ecd080e5de8e191749079e0f3878704062dec1e085eb112e209c1b68b9883cf080c5bd81e707832edc5de820301562f0c5d28b7b03ae2e640198b2716d21b343ad8e1913e227bc6bd8e371f5a2cfc24c83b1198a0f020e3c88b076210642378477038e117c0f6420397320f945d28bb7177a429410143e587ca20c42ca8b991baa4a6465683b1066e154a0ebc1d700b634b21f2cb99040701040a38bc283af075c02d83dd040608540559260842b21fc4808d12840708541018fd703ae0ac60198b988407016c2cb81d700b6080c79a8b0c84070ac40eb820319ea2c9a158c1d7178a2da2101c2150406075c02d879100960f9422b8bb705622cfc2b88c3b07622f0c2468719097613ac3df8978891b206c37086df012615a222bc04103b22cc21f2c05b19163cd415883dd0406075c5448919043a0e4c3c88aad01ce26245db8ab314e22e2c3cc87970d9a38dc2a0871487bb0e9402d83dd112e179441743dd80b6336477981d71a2649821e1c27f1039085610181d7091a01045c7820303ae1234020856a8407075c26341d98762344a0ebc20301be08545dd40df8406037c0eb934709be2e4a0ebc1d903ad037e971885300b635a41e18abd01bd0f0e0ec805b19aa0e7c19b8be30406008c9718791170a16041ee871f048e4d8c4fa80d319f210944a983c287bb080c0ec8b851062491402d8cd517c612ec76e83c3912e2e7a0ecc20300460764971805b0762014466a833d03b50b8e0498a8083b3080c429805b0cba0ac45d88ae314ca2a9c85682e3142628843b48eed169e07645c942e38406016c429865d05c62e148fd90ad074a35ec66683c30976172c0808b931a02137c9a343c384062ec4971805b0f221c7c123925d16410b8e02d825b874a3362101c05b0406096c2cb8be284b71e542ca82e30406096c1e1834903ae4d121e1c85300b631b485642e38f2a0b8a12dc59504061e5410a8bb510a617c46b282b123061672101c05b0f2a080c5ce8db104b5075e6ea81d684b7096c5f1879510a62f9c10a8bb5215a03845c88dd501ce49140198aa507262c7a12dc79500b6080c32e8b9c8407214c3ca8215176a4b8c12d90ad040626f467183c315a220dc07383f11bca0e9425e8d0100263ff21e1c795042a2ed459492e28407214c12d90ad17ce1e5410a8bb525c61bec1e18b1f0726491410e873707fe0ff45b0879515be298455187a10f46070432d88550caa080c4e68d1f19c63c8a1e1d2e300b6014432b425b8f2a096c58f82e380662e4212dc25300b6214c5f383b1105a1e5410a8bb515be298455187a10f463594025825b12f225f47788ce313e20c344e081c10caa2e445c18cd905c50c3618687731c2d0b8e3478795042a2ed48c184570be9096e3ca903d1aca016c97183b10f221f2c27584bb0e323e5c40d86e10ad2024c2558be2842b051c0ebc1d7172502e668f8ca707ba1bd202dc05b028e2e4405c805b028e41120ebc7951721058643981f9028e258c1d98a0f07ca15747bd80d59bd637ec1688648817302e402d879108762fb2061c3371a0e0b8c21c89fa8173016c055c1471731016e055804104b6139c055804103ae484c92287270f2a2d8c590805b170a02e492e8fad167212ac5ba85e1096902e60eb879500b62e14055804124261e1c0179245139e306463c8a15017220d4309901d1e8102e605581d70f2a016c5c284e70e4e2c845b1884d00961e1c1b6866321f62f8c25d90ca80b7075c3ca80ab00b62d3c0ec8dd480b7075c3ca884d16c616ec27387271642012c055804115c6299455387a70f52484c36692450f0e0efc9a380b906da0ac48fd83b1055e30dc707821504360f0c5098a0d193e351c7768529204e016c080859101aa0cd40b080c287871b3451881f11d7a371442d832b1b3e3fc2157c9c7139e306464f89c3142a351c6ba81f0817316ec3ca8ae3154e1b345f19221095636ec7d68573139e30641998cbf18f228542538e0d106e096405c41d789ce02ac02092450f0e1c9c5d88bb5176e1e8c3d081d7173a0db45f182af0a222c12157cdd501ce2d842558041176e2c7c56f8a611546012c06c8b830bca198c87d84bb09d225e468f8c2d1e750366255910d0b12187c31082af142635ec06c8a671b89) (q (ReplayFast.packedGroup 6 0x10444429074896f010425b83f719c63d7c5c944b799c62b4425b8733020913865558a6917b112de0208b91082222043d9843d90d210f45a04411808212dc4418041096e338c56881050f661d5c4a78045082112de67185c0855b0ab46718ad1020a0ca44a784b70eae0fdc41c861309c242da208c41110cd13860fc887b1a921ecc434842503aa43c414287511f02155c80e87c0896f0ca40838b990652338c41881f90ad51046434842503aa43c434282850aae1d42194c041055b041c67184e70c4e2ef2153cdb908210a4e4348f450f921c5a0a1c47306523bdc04e80990c01041e083823b0285041e0a18d2907ee1384083889505262fec153904916350a9e1c98eee8527084410e84b71635041e6718ad1020a1ccc1fb88390a423dac27081430a7a06040838a55118a22a444a892d11ba0a4c108821d096e2c62149c595129e34a41fb832d17f60d8c005839320922c62083cce315a204141fb88390c261d5c27081431a520cb41df80f905260d8c06985b71dd600bc25987e1055a4bac039807502d24504043855f020e0a9c7c0429399c62b443ab83f71072184c07c81810e6614847b5853d129e0cb40158217118a22a449688f907a642f40598165010a10a414990f089c3050c67183f70c4e49640978b928287138467186270ada225467184e10c4e15b42a9858307ee20c40a186dd12e915b64188f411d11050e19683f71a52154c2c1856d19c6189c0a184e107ee20c41df8ad112ea1d5c3d891228adb13842a9858319c60fdc41883bf15a21d5c313897516ea1b743d888950e46448a270c56d0aa6160c6948ce30692189c5ba87231a4a138457d85c507262c522b6c5530b06338c3138d29074a225c19683f71052050e3918727109a050c590455399c615b42d585528b8b0fdc196835f18ae0d245469065136116ae44b8d2919c616ac69287230b83189c5c945ab96da0fdc1968aff11ae050c1af8b1907221d8a2b6c8310ad7194c7444553971e214c67183f7065a00143658961107e2db45c98553163226940638e888aa734a468f821d20360d8a2a0c08502c914f629e8acb15ce34a42a9854118ae084425b821d157512de4d2872907720c9c2f784b68aa7338c3138ae28a8322542a08aef04764124027454194ea193c55b8393157514f66718e890b2a34a430b8ad715a62b9c2c1853d01a6038455b8d290a822aec5468391092115063938d248a7b16542c183f7065a0d8c10e8abb040214de36e8a4a8a53010454b422991223e82035c0410092193c0208049075200cc03587270b06457485e8229167e2ef45b48629174a15c43198bc30c62184c9678b55015e194412f422984520cdc1b98f9b012501ae0208049006614a48ae863111a201aa294c04100920ea42c18dd50a7a1b7479982470ec61acc542871d2552135443a8fb5191e17d2035c041009200cc5de83a90c2618cc8ae8597217a2f0c028806b06422ebc14186cb04221c52285c17707d9139e327804889bf1c949bc4485883206a619b921a834b142497b4169810e1a1430340d1835206940b4850901a111f69b393550711117e07585b4889f0084372836c88431dd46d484ac882b00145cb41bd884219f20cfc42515c902ae1e589f48093117c02480ab037a2cfc1d8844f175e1b2c0cf897718aa38541188c5d1d82291421c812112a9067e0de8b3f164e2da422f804901562c342278baf066e2e941d887710b8a2e2c262804b090a13ac2748bbd0ac6126408c8895251231dc5e183cd033e046c42f84391bba1ed4543841508c601dc2d584fb0a6d113e53184b507c3298c0f386dd174a2da45de857122e22f0c3b58b99103a420419d850907c226bc662935a87c3184c31888eb0f222a420dec0ab00920d246e181bd03ce046408d8bc2837b2c9c0558b0d07262da402580491716117c5778a71043a45c45e184df0fba06f44e78921127e09ac133806d046207ec3268baf05931c8c24041fb85be1dd43bb8c02837b2da40248b8b164e117c0558b0d043a45c426f81fb178611f41c9834900962e944778c7912ca13ac2748499037a1d5c1f086511fbe1a4434a8705027e04f439a82c901a6040414e88d317fa42f45a143e196d201245c581fb08be01245c583e10b962e6447b8e9b067e05e408086e30b562d0a0decb9916d22c9c0558b0d009601245c5845f174a31e47069087138623bc8b884df03f60e4c1a48aef14e2113c5d7864d07c2271c0bc90bd1d36315430986e31aaa06f40598ff2889f0d2422741fb897613140fd8bae89bf2f0c1c9804b174a2bbc5388ab3177a15c45568b9901ce137c63c848509da13ac5d7849909761b7451583c289bf1dac10e8393139e285c4fb893f145a1bcc804830d1ed6205436884a911820d8406b88a488fb2c9c22f8ba516d201240558b0d07264a245de85710ed62ab45cc80e708fa131e3968d6c88fb20c436e847d103a184c8ae827f11d61e449b844bd8802245223ec6dd135e16c2055c04908be02ac25a889508f912d64718b7b06f21f4c2e8447d92d21dc2227c6dd08be3a6c54e40aba01a117c44a81e701561b745cc8cc11d360f82055c44f20190126055804916f64034299844f8b2e225439640498b2a1dc42ca845f089e1f4c3b3924317862da45cc8dd50162039c59f8e890092284a227c59508be04640f38b991baa) (ReplayFast.packedGroup 6 0x8b44aa8c5c84f7015c02c807900f601f402a808f042202f44e680a301521c7438d84bb0f223a8c05380a912f23bc468f89f1186e1fb4575811915c5023e0478ae684d32b8c6328d451c6d023e0478aeb017a08be0a38ad2827f015c03e805900f6015403c80bd139a029c0548268811f08bc05e8abf00ae01f402c807b00aa01e44e68761027e2b5c0478acb014e02a408d827a827f015c03e805900f6015403c80bd139a1d8413180a7015204fc13dcae303ae09a63f58e0113e1098e05e839107262adc2998acf04c6144456b4263811e2b2c2cb8a750dae016c5778ac71eb62b8a047c6171256023a09fc72301460294692878f156e2b2c070813f11d214f45618dd515a508be573822f07620dca117cae7017a08bc1318a6315c5098e3ee81d70eb908be1178ab701a6015c03e805900f6015403c80bd139a028c05289f113de3bfc671813f07220dbc1f884191be22baa117c0bd15ce015c03e805900f6015403c89cd014e02a407a8a63158e2b2c57181d70fda27c46bd8c7a817b02c405e41f395ae2bbc98f808f0caa031c56741e790a62a2205ec1a715d6029c05481e715c61dac3f781a715d62afc10e80bd0dba029c05189f113de247429e8c6504ca2b0c1c882311542217c24341e7957e069c57580bd090208c40e8891b0a7a4dec561401d917e00720e8c21d014e028c13241a7827a2b9a05ec0bd15cd064620c91710aba222c746867d034e3f6205ec0bd027b05ec56940bd8dba029c57580bd15ae2b9c3918ae3158e1dac70b89ef13ee338c4e18ad3106a184c40e813d157e0ab419f8ac2827b0cec16d931e817b2bac573813d0722029c054872315c61dac3f789f11de202f40a2cac70bd60af209ecae7158e1c8c5718253027a145c490891d18f227c412b84ab159605148b88aea827b2b9c563872315c6029c05180a9027a08c41348921123a31e44f8825709562b2c8b8849b15d504f65738ac70e462b8c36e80a3015204f4490891d18f227c427584bb032104f65738ac70b36084409e41799112190a0a2c0a70152126a09ec0a3014a02a419b8df51d820e7c62e81d106e604040bc84bb09d62604478813d156e05147868c82836f1b7426a87210baa27cc2ec419197d21d720bcc6dd0e4246b41c5416585c20c3a0aec33720cd04d619d8096824f079435b8c4d2475032e1d78d0881130a741f6406b875a247a024c049019601ac0448bbc81f32224414406b80d6012406587dd0a6e079a065c771173202de03587f30c5217ac02482010fc24ca49b58087269a005c5c583e50eae36942a8406b809202dc3ff80f90196139c0f380b7024e2e6403585450fc2181c307936b1f4a05bc62284bd02ed049e5cc84e7177a2f0c3b58baf0d9603e45c580cb016e2e9403585b109321bc44e78c791d5e2da207ccbaf0196139c0f38bbd016e2e9402486a910422f0c5b4876b0d962e6403585b1026a39ac3c88d6a819702dc3e78048816f02dc06585e101f20f8459f40f9816e01241dc8727019617bc02885e106920ba2072c0511b2d02de024864f0196079c02480b7167e0cdc04b8075173201ac0bc8f9b0a021a1c049899322a20c5205bc0cb03ce45c45e18baf16d22ef42ca8d7d098a2e94024825314e22acc577876b173201ac0bc8b55055a2b444bc8a13223235ec05b8d168197032c2f480490c9e12d2065c37900a22dec3e98bc316d22e9402480850b3a2ef2042c3b9112a0c9c3948bf9198e0a0c0fe822e8057151c284827e8017104400582ad178100a62f685e71955002e014800b129e338c1fb8839019600ac87881f319c62b44005832d0dd602144b0402b801600ac6718ad107ee20e429082bf0a7a00a406588a91292237415681231a520cb402f86eb072e0d7c4b085991219032e15685411772253c69483f710620cb41a483bf02fe18740c38f6317420f3c1c8889903d6109406540858016338c56882bf07ee20e4290853d0056231449688a911f2253c1968df107a603040b28085036e12da014c541055a00a45dc40b3993e3bb2014cce3055a20c40148ad107ee20e4290861300160afc3ab802b0422104429e894f065a2e545d080e51f263dac462892d024e2c8c19383a104f608fc1ed82171be203e41e980b302b9049e1a48253001100a6005821d055a06440938b2311320e84014419180160ab40c8412780160ab40938191972a039626f80e4824f15ec44c8ce315a21d5c40387b50209039610e8b2280530c9c42f847503ca0064028831c801734a419683f706c6338c41c819115a214843ab855300522fec20882ad0a7a253c08287330016166405d812701ca0e4c5558bc11646060460a88c5175624b40ae83cf1ef20f4c813800d03ea1eac6e28813025223fc56c84c91442398c383415d915223e4309815d025205945ca868f035603e43058c1123521a1400c811d0cc1049e67183f710722b44290853d11ba0604454400b9a520cb41fb836319c620e40c88ad10a4200a4156853d12c2002c06b8aab0d3a4bea005c32d19c62b4408287331a520fdc1b18ce307ee20e40c88ad10a4200a429e894f065a060409388a9118a23e446e892d0016098c1e945538a820ab45dc454199c6189a131cce315e20fdc41c8ad1129e0cb42cc80db12c205940db90f1244e150413144b780c243c2208c411110a327425b80411722))) (q (q (ReplayFast.packedGroup 6 0x2fe02a80be86f3000c02a895a86e701543c1436f80aa2b121afc05500062f6a184c00300aa0c2218ec00300aa3212125c05504950c5602a840e861f015421142f98006367a178c0551ea10ba6001886283e3015400181f085cf0154001847a85b701544b642c380061a720afc0550006057a160c05510450afe02a82c0857b01540018e428563015453742ad80aa26aa0e0c00300aa0702141c003200d09ee001907084d3015483b426580aa000c8304263800601544c7426180aa000c813412980aa04a212ec00300aa097212bc00304c1003e001800e845f000c450422d8006229210cc003113907ce001805517ad079e00180551199078602a8003119106f600180551155069e00180551185022e00180550115059e02a88c480c70154031415580aa23020a2c0551809045602a8dc4821f015400187688153399475640a78d4a2422018c629006102960f188930be2056441787f503a61b12041c38b05ce0e1a040c1cf0a9d01fe62e8ec1089a048201fc041083221e40de403b83c204540aa403788320dfc01d8036807b0bc44f4403b88ee0b441bf40398cd61552001caab151600f454985291566000c01d803f00722a6c32a82c2807301fc53d810d007101fe2948ab3007200f4549812300fe194432a8a97153618a452b82191e3600e203fc03900fe08ec54d407f807e00f4549803b0b9626b44be90030007029c02a803d152600e40018a9f154e1e3c54d8119155e020c040807f007628a401f86550b961edc4d48ccd19c626fc5108d751c4e298c6e78a830302301421589e71be21eba01cc03d152600e401f8a8f095613a44bb8d33014900f60018a9f007a33bc0548a7b00062a7c5458039007e29fc08785e50bc22a6c54784ab027613a4541897914c6347c5538c7b01622a8a087c03d151602a453d8d2b15060e4c846891b1a3e0e9466d8a8f020f038452940a9800614cc54f40a18e4e357201ec88b01522a2c557876b0fba225c54d8003153e400c4bc8ef119c627c441a8df91c32184c547879107ba407436e810e80071b2c555803d00062a4c93489d513ba347c45a8107028a29fc050908d0726303c53d4145a4d2276c63c8aab07522a2c0018a93155600f401c803f0289041e93489db18f2000c5498aab007a00e401f8a83020e0ecc545814599b6432c547410795562a0c93489d51a3e00f40018a930df60e7c0838cdb04222a3c6298a8a820f39c41cf8cdb15b902f6201833903de3444287403d955600f4054c895154d00f62948ab3000a00f2053c529156500f64458aae80072a5c5558041156600f437d80a701522a9c0018005155d000e2c185eb1112000a054cc590b05029e0208ab3007a2a6c32a80a7199a28847378c77154d029e0208ab31536195401d803f0b9500f637d803d007600fc55586cb1aaa27544ed8d1f12ca02945478a97008239ac55987f3153619542e540a58b761362050c0a10df61cb2050c6cb0e522a2c53f908d0726087462988952161023e4228b3280fb0a9414e817102ce13fc03b407b972604645ca4079940a02843a740599cce2d6a02bc7c30dba19ba02ac05700aa016403c807b00fa02947e681a715d62a24053808f0151029e05280a7159e2b5c05e931f137e3bc48e3408f95ce023c0848aba814f2a24573807900f6015c03e805500b202947e6808f1576069c57580a70bca2694054c00515c5029e0d38aeb011e2aec57380a715c61ca444a8c0f00a20212053c07900f6015c03e805500b202940028fcc814b2a240478abb045a2b3c0838abf014e2b5c0528425234d029e573808f1576041c55f8a6315c61c9c65281e715d6029c054876b028a4d043f74107811e2aec57383a90ec6225c573808f15761ffc1168acf1512079c575885315ae07cc05289bd084a041c5b58ac2845b023c55d888d15cd079e0478abb15ce1c9c0f38ef2814b029405480bd13ca351a0f3c08f15760ea457341d18af600620b5c63b035904f60b58076817b195454440ad8f761fea055ca2f01dd023e573808f027a2baa047c0ab15c601e403d805700fa015402c808f1f9a079c0028aee8157225404780ab04ae471c24c906b094e02f2055c0ab157e25e44c0800b116a2b0c1d2842f090e08c40e840ab912a20c403c807b00ae01f402a8059011e3f344518ac70d9602ac217822f159e122411684c512ee08c46998c5d02022b4c2e58651015908be57e80bc815701e403d805700fa015402c808f1f9a1b2c56383370762094c7608cf9046208b43518afd015508b65678489098a353c4bb40bd8b062b4a051c3391bea3b040fe8251013a0be4158408f95ce023c55f80a300ae01f402c807b00aa01e405e89cd190e09a209fc8952031023e19b808e8147023c0518ae700ae01f402c807b00aa01e405e89cd027e222c44a8aeb15c61d6c131413f95ce0e4402b807d00b201ec02a8079017a273480c8ae303ae1d6409f40a3866e2afa047cae7017a023c10880a300ae01f402c807b00aa01e44e680a70152166c48d891d1a3e27c461b8aeb02322b8c0eb87590fd1028e02b807d00b201ec02a8079017a27340478211014e02a4051872315c6075c3ac87e913e235ec11640a380ae016403c807b00fa01540478211017a2734051891b1a3e08b661b822f15d5028e1c8808f0422094c05380a304ca08c413d86e10dbe) (ReplayFast.packedGroup 6 0x1a3c5c884a325b21b344f7874316f9016602b8b6d0092222c8b882731722039c3ac80591a5617845ad91e916f901663478035001100de08c888b0762106401b9139034619f202bc68f0b2a015c02c8b9700b62bfc329803516320e9434b813f16b62e3c255813b16622b741088c99139e306465f8a150b4e1ee441c405b809217a42998d1b171e00140ca405980ae0164953839f0d1e030c779405980ae2cc45ad8035163204ec9538afe80af1a3c024803516fa3f7c5ad84ab00ae01ec08c873914362e3c5c8805918d2218202cc68f0321015e25585950d1e012452a8b970ca6305c1b987d1171e298c598403580b2046403d805716da00d4309825314aa0ee44458cb91de6394c7aa876301ce2e4402d8eab171e2d6c63d875921ce271c68f8b7d13be27bc2f2873d18862e3428a828d051615c430c82f10fd1016602b80350ca6016429c8b8e80b3015c01a865303f201245cb800502122e4a02bc05715fe3dec07f8ac9171e1ca45c98059171a07e444484150091016602b8aff15921ca45c980ff171e2d6c02c80490e7200145be8821172d016602b8aff10fe3dea02bc071171e1b2c02c8b5b00ae00d430983a92092336c5c98b7d01f2012421d8db71bb21d5c3b58847172d01c602c8123039a01c202cc12300b22cc41d9805100fe1c9c19e407f80ae01645988b5b0246014401a8613171e1b2c0818b7d098a01fc95582110b6e126437a89c7139e31546998c791aaa139411886911d1e317203fc895171e015c02c8b31024601445ad810316fa02845cb86cb066e2e4c44385710ed639fc0eb8f9b012608fc03f410387662d6c5c780350c26208414f901d1dd6040c5cb8b93093203dc2b8876b000a42bc17a8049139e143c63c8810814301ec43980f900910166091834900b201c45c7405980b22df444a8b93014203e602b873916b5016641085e1172e1ffc5c780f90329015e5c681f90bd6012409c889311122e4c5cb80050ffe2e3a01ac03516da016402b8b8d027317ac93f405782c21c9c5c7803516da01645ad813917261a3c1dc8cdb16fa1ce402b8049172e3e841ef416180b233b209cd04900b3225402c803516da04e45c781610d1a2e320b0c03516da04e45c78727096a285c4e18b930d1e0ee443f8b5b19b23f7c7334139972603e600280a190fe012202cc88b172d015e5c68b930e720124365876b1cc239446ec4035806a2bfc02c8b8d092e2d6c02b8b31039a331c7388b8f01f22e4a02bc4450092125c5ad84ab02c22e5c2ca80a116fa20fc817899b133e34cc5098e891dd2039c5c8805703dd02862228049006a2bfc24b8b5b095605845cb85e9035e04e40508eab0f1a2e4a02bc0570ca20f72222c03515fe125c5ad84ab00b22e340b08b970b2a29543e881390bd2111224bc19516b601640b0859515310586445803515fe2d6c03d8059171a190445c8b8f01f320ec5be4059806a2bfc2f88059111222ca02cc03515fe28ec5c981f9009217c41de8b97000a3d9c5c74035896e2cc41d984bd172e01645c6888901f220ac01a85f680b312dc59884bd172e125c25b8b31097a2e5c03d8b8f0d962d6c02c80490f363d4c3ab855c80b312dc59880590ca212f45cb811910e638a43eb816080b32e3c26489bf097a2e5c02c807a89931b2c25b8b31076635ec4cf86db16b512f65ad84bd0c9e2e4a25ec4bd1062165454c85e5221a2df225ec4b7166220cc81a8b93138a2e3a25bc0e116b63b3c25e84b7172d12f60708b5b1d9e268460c864f172631ec5c883b9194e26f44be899b18aa327c25581230b2a094c4458cb9148e33bc2fa8b8d04e62e3c0d78ecb01ce1b2c02484c30dea28246a682171ba6071a25bc99f1426193c25acd6f1725112663f8e811ba511161b98b7c839f039c4bd844910cd063622288690abe40b48c381d3039e0632149c1af20ea07e421d829289472e445c68b9303ae1d6c70c43df83f2046421d8ea119062fb4339850f0b9e0c0460043598eb22352139cb951e9e310429a842f07bd050e21d86a70742050a11cc5570ab60d620e3c23903cd030e08c839f090a222c0e382730185126e0fe80828913222c806434192e6079a041c34101051206077811d1fd111ee367810288b7260c4ab42d191164034168444d9a061a22215d0930c8a16ca168c1c712460b446f54423812616ca208c6dd081f1f143aa43ef90824ccc20043ed883237821c1c6511c622e521b4c241190109562a1853b09d508965b38b891bbe32ec3f190f8840b12ec87c41938da61e6c8df88571442287c73188cb0dfe150c7dd414f83ae0fb204dc09d0742217c631406b844a01aa04cc1930251021e04c809b04aa1424371808722ba0a7496e82d71a05026604d802102ea026419f844309e903460828834813705d404d8fdb04fe110c47a409b813609fc0ea81d307060344043409b84fe026c6bc81d50706021c286807302ea0fbc46f82051eea05d48c685b703a607540a783690719053e0ba918d0b6216dc0e981d515da053c1c643ed94862eca1f2cdf1177d03460ba83e911ea140440180d100ed0f86508933c87bb2e3c6da8b5a86c3087468f8ce31a523c8c1b0815501ae08b215bd16508dd015602a84e0855f015415b418580aa0612001c05500060aba06cc055000603620fdc05503f50f3e001805508b50dfe02a80030945)) (q (ReplayFast.packedGroup 6 0x10ac22f40378c660acc539936a806b19146f586330536113a00fc341099500765ca8015800600545cb8873006a00747aa87d7003e37ec6618c3306860a4a00fc003003a06bc00a8b9710e63d54191800d03f2212433e87810346050a00ec0351632000c0068015172e0074598821d03f209cc073887317262e4471b89d11282007c2448aff07262fec1f8884910960e9406a401f800600545cb8873001a07e45b6801f07e2212478e867c803f00345c98035000600545cb801d16622c645c88e3713a2250413980e7065a0874439835d13ae0e4457f8ef307be363c35c401d83f215741688037007d005600181f9106200543298b6d003a06bc5be800d172644345ad4015803a000c3eb887f001a2e4c01a8b19201a2bfc00a8b3107262ab407389890f860a4a00ac7d710fe07641d88495003e1cb400a843f04720fca00ec00d03ae2e445c9800303f22e3400e8b6d1bce2d6a00ec003003a2cc400f80e7076221fc5c886cd001a075c5c9876b03f22e3401a8b1914aa40345ad8cdb15fe15c4251804b16fa3ca447589f113de0fec1fc861b1af63bc446581151f5a421c22d873c803f0ec443f81f919a607bc05e80811311007600681d717222e4c00181f9171a00d458c835916b5003600187dd152a003459880351632007457f8393043a04645cb800310f649744e8894118ae039c0e7801f03190076001851f16b6000c53a8b6d095607e408c8653006a2c640068b31043a2df49b086cb171e1c8c10a400d82322e5c001887b03f2298c5c78b5b001a2bfc53a8e7116da194c5be8d89182e29e432887d6801b000c0ec81f9006a048c22e800310f605ca001c05b172600740018b8d01422db40068b31195a0ec4482883f171e2d6c365899c801b016c0508b6d1726000c5c68035163200345c7872300b2349449e8b5b15fe30641c98106801b0034073805b00f62e5c1fb832d006a2c640508b6d00062e345ad90dd0726144457f405b8fba000c5c68071013e3c6c02d409f803a000c5c6876b0eb22e5c0bc8b9080e30034024803510c1016e3ee800d00062e34024803510c2016c9b28afe80b7003401a80490fba21840738b1900fe016c006803500921f744308003195a2e3202dcb7d107e2db45ad801d001a039c0018b8d009200d458c8a55000e03645cb817910a2034c746401d801a039c0018b8d009200d458c8a55112e00745cb805b072a3c6c6568aff16da2df441f8b5b00e22e4c3b5800701b201fe3d1877e80e3000c5c6805b1e362db45ad84ab195a20fc5be8897072a2bfc1d88035163224145c786cb013e02e44bc405b80062e3401a8b191662087402d8b9300e224f460c807f15fe0e4c0508b6d020e2d6a050c00304762e3203fc10d1a4a2db43918b5b218e2e3a038c01d172e0034073832d006a2c6410e83f100062e3462b836307220e4c069849115fd016e00680e7009200d43ee8026803b0fc400680e700062e3401a8b1900f610645238b311722087471b89d112822fec1c88393197217c457f400d803a0fc401a8b1900b62cc410e8273172e000c5c68897080a00345c9876b0e6e0e441c98aff0f4a10bc3bc8ad4801b0074203916500062e3444b805b1662003401a807100fe11840508c231d521c8c18f82510f49028601a805316b6225c58c8c4d0fee029432e882f15fe2db42f28677134d01fe3bd857d112e48ec62681e51d1501c68b2877b086610c42288c4d00db48ec2bd857d08ae006200ec003171a225c1d28d01085e00747fe405b806a000c5c683390762100c7c493651e36109a006c27300062e3444f800d16620ce41d884031e3632b41b8883f122d00365c88273172e00d458c8003171a00345c9925d13a225044e38c55009201645c788011c25016601a8b19043a1e3c3918b5b16da349457f8393139239a2006c273172e0efc0248035163229543ca8e3704ee271c60c8d1f13be28544f78c430a563a7c7af934b1dbe14541ff830b0a76045449289830522003427940038d1e00d402d80e7001201645c9805716da000c57f85ef1df1000e024805900f62e5c5c98a63171e00d458c86cb00b6039c02b8b6d0d1e295457e8b5b16fa3f7c02584c5085a0af40018a0d12ee349c7078a311c1a098405f921080b701645c9803500b62cc45318403085e028a02dc05716da01645c98b5b006a2c6444a900d15fe012c03d8b9714aa08741c9805b00e235ec48e893b04ce09ac036823103f619341648b8e80e3012402b8b6d00b2016c3998b93112a403457f803516320e4c10e8b5b009601ec5cb868f14aa284c51081811ed6307c0a2893313ce0c4448d89211a3e23bc63c8a2d00e21bd424c84a716fa3f7c6a38e27210e0bbc69f82650f5d01c61c988150da20d8202dcb9300f6046c5cb4059809200d43ee807110c2012402c8b97000a2e3c02b8b6d16b64dec02d4071809201645cb8005171e015c5b68035076212348408b5b0ae200d4029804900b22e5c0028b8f0ed6015c5b6868f16322954073807116fa3f7c7ad84490f4201fc2358aff079e070415889bb0166078203fc30d1e4e0962038c5710ed600d458c8a550bc2077c57f804b00e2338c41a895d1462184c30d8145089216c424c84ed12ee3bc464f89f11dda38643d081f280e3012c2b88979137a27bc2758e19061a31fc25d85491016070202dc76b0fba) (ReplayFast.packedGroup 6 0x2ce44a89690019029600680a5112a41aa052c00d0bd20eec0528efd17490296006883110a614cc35f400d814a003459980150b2a160c059897f01720b3458d8b9d102601040248b9f16022d74147851d0f1a286c4e780c70ca231e410285d4817302c42c140b38b2a00542c1800d166602c40528b9f0ed62d742ca800d16662e7428e86cd183238b450a80d30d6a20da052c00d16661654042ca6300d100362ca8b0116ba0d24052800d0b063754073818b07ee028c0428b1b102608d2052c9950b2a012404f80151baa039c01380a3911a0312042c05116022d74042856081432dfc0028c16813f1654034409b87f60982001c02f03f205ec001407b9baa0052038c037000501760b883e8805f00ac0178002806344a4161402f80ba225c0178037006234640b184b880bb00bc01580370062107a01bcdd50b0601742b782470e4e30543a286dd0a6e0bec03d852f03a60a9c51b4031805e160c01880370a6e017201bc031195a00bc2c18a6317760e7c19b8b7910e22d9c95e80370b022a0406985a31342306463d8c13176900de9b28031866e00bc2c18a6300562f0c6098906805f00bc11d8ba2805f00bc0188b890bc24a22018c68f006e2eb4365802b005e00c45858bc314da16ec32a8b671bbe10b444a864f074a2c941e6804b057a239c4bb8e0d017e28846a38425070204042e589ad13b23554118836f1d822cf201bcc87005f00bc03885e10ffe01c401783a519b200dc26a91af0e2603bc1c34037805600c4017807103b60e9466c85e119062c2c5b38d19136e17542ec81d30136070c08e86df006e0064344824f0bfe06dc7b940378dbe2c9402593771f8608c424c8c7d006d026e21b838510be1f148f34071847600bc0188071164a1c9c677808f80a20da41dc87270c1101c6129802b240200bc5e18071029e1b7474d81db00b501c6018802b178600bc5b3800310ae26dc5dd8ba3161628845118ef11d62422c1038e19093212ec9228a2b0add00be0158003175a1b2c01581b300622c2c03886bf1a321fcc6ef8499044a2c9467e87f30bd61d5c922802f194a1bb2038cbad006200ac34780710bc2131c03fc0330d5242f403f8137005e11ec25882871e32274c0f6809b24a101fe2f0901d0512152a018c07f01fe00ac564872903662eec5d685ef1786023c19f80ef013e2e5c03880330062069452b409fa09e2f3c32884bb144e215a047c07f01fe2eb456487290bde00ac04780711e02413c5e7855b07c5023e03f83bd172e0b743f9908f103901fe1d585970bde00ac5e1928900fe14cc2358345067e4b943d2407f847617bc944802b00fe48cc6608b9680ff08ec1d5802b0f4a3fac1189201242e05445cb4069805601a2038c2b9177501a62c1800280b307f4128403f99b62ffc82b4037964a2cf4974839304cd001601b8059000a00fc4298ab91fbd0166002811b006f00ac0248059000b19443eb8049000a19443eb8fdf00d23754073803714c6403a01bc6510fae3f7c6ea8069106201ec2b74005806e001436e881d066e00dc002826f00b71304073400581ce214c7ef865123fa02bc00291fb18d6403a01bc8531fbe19446ea917d053a016c8fe800523f6225401b405b8dba0f0c284840f1d2a0c6202cc69b000a47f43b588531fbe194402d82cd00b201c40738dd500fe023c71b89c71832277c50a852b17a220d203fc3b1091a4202038c69b000a47f44298fdf059a016c36681d70ed61944004807f076201c492b830713de287c29f8edf1946098c21289671d8233e41268955013e0dec2c4880480ff1a6c00291fd10a63f7c166805900b61b340eb876b0ca2002403f87db076201c492b8ca3060e27bc19b8425037e14fc76f8ec119f206f4126898b15022554069809f06f638b40a5409f88f21a6c29f83b110a63f7c660911f0296071487e846d09e60fc40cb4081895632d4851407b886a2b02038c69b0ca2016c0eb87e724ae27ba032c8b70031016658d8059162d016e5ce8b8300b3195401fc02b009100de043917d11ee31343be829d26e2234c3a8850b0a9a0b3a015c04100290096012802b080203dc746402b804a10644278deb00560b1c2424035875e09c2015c025066e009420c884f1bd6191c191803504523394905802b1d1a024c371874f0ea634f42ac81ed00324cc417b836b08d900ae20c884f006a0c8c7d08ce508b2354c04986e30e9e1d4c91f87d8804b45c40128409172a18cc6d5816f005625c2012d171172a00dc012805122e208a46728633007e36ac427817f0eae29a45d08bb916ca2cec5d58b510f361b2c70c89f113da35ec7318c9f202642bc15588590952098201fcfa1108601946618465083a45c467293790a02450401d899721761a0a01dc41b08d2119471c4037a2e20c8c5e04025864645c46728025178200dc8b88bab22e22d941149171174245c439c8b86806f3e8419182290bc60fbc01f803b1bd61914319884300b200dc004812480b30a7496e836d2262141422685d480773e841f7884f08aa11944704037807e00dc42785b10b66330c258852501d63a643a94037876e00fc01b832304523e846f58645006a210c190803b0b5e03ac02c86d500321a2491f8d8d24ee44c40a085da80b31344797403b876e3e4401d805909162f3a02cc11106da0a5c00c8fc50bad00fe37186e501d6)))) (q (q (q (ReplayFast.packedGroup 6 0x14b403440038006001c41880011b6207e4393864f0dd1000600b80a30006016c00381f9011e225c0008cef2541028e0a481370092023c02d8001002e039c0178007165a2dd41bd8b6f0016287c051800516da257c72b825f16e6184c36e85be8147016c00080fb0736028a07dc08f00b600bc0038137002e4a82047c01d00021c8c69680410092016c08c802f000e2cb4000813f002e023c073405b800209bc00b823b00b604f201fc10301f5000600e80410002160c327801701ce03fc01f8629001103fe00e85830002193c020801701ce17ac004403f803a160c00b8f9e800305640868001003a005c020858302c602bc33c817b007e03fc03f81170cc1043600e8583021a17ac3764001803a01040ac817b005e0124013800502c200045978b350e722ce2000c04102f600bc0248583004e005c073832d06520fdc4de89ef143e0004177885b1dda18140978e67209a15c439c81b114ba07843b589030c361a7c0f882af03ba284c39b893b02660d8a0b0c01d008205ec0178049002e039c8128b3302e2215a0acc01d008201242c1816102e605640b641738b0613f432e416d803a01040b0817b005e012400b80e7166600141948a1f2711058600e817b005e0104024801701ce1a3c0b0816d271248940b8c329143d05b600e84fd02c7007412d858282c300740bd802f0d1e160c00b865107d600120acc5e110a6396494486be804f009c5ab8151800e052401740ff802e0f040734027826e009c5ac85e1009203fc57e86af101e009c5ac804901fe052e1d88cd90e4e076a07fc02716b22cac07f888b112a0e9466c801701ce257c40740ff802e039c595823b004e2d6466d808f8772013a013c02704762d72013c149029604dc0248027074a16ec07f8727011e1d8a013c14b074a04fc00b80e7004e076c595414b829629d48068049112a203a0a5c1510b7600bc347801701ce052c63b845d12b2046a0a8c64f0297203c09e414982f600720a3c6330039015e40d8056828712ec4dc41418cb210b209ec137024904e631a801c826f010400e410b8a6a1462043c177003901ee2f08be4804714942db401780f600740a883a500460cfc00e807b103a005c2f08cd919b63d6480e85b51e96457404384930e1636f42ad848109fa368c14c8aec810f01ec00e808724a219b422090a6802f01ec00e833f103a005c2f587f31eb220b200bc01d028e00bc002833f00f620740208049010e04dc37086df02ee04e42128441002e3044309810b01a104e619f936709e904de011801d067e01ec40e80870d0604dc212848704121b9c88f859709c613f209bc01d028e00bc0208005020a0cfc03d881d0d9201246858819138e28341f886f30de2034410884990c2637d42db91cd20aa151a011c42f14720ea400e833f00f620740438b6b04420e2427a8177092600cc9288023002504b60738b50824b01245e04111866e0e2c1e58fe882131b944584107867e3a6c60986e10dbe237c08e919d071d003e00788fc819303242574015802a13ca081cfe10a1d03ee43c8fe11a86219207cc6dd048e2b6c42f8d0f146e03bc08f91ad238503ae19b83990d46333c236811f13f503a61cc816c80df091c21d88790aea074c03740df87460cfc23e40d9860607542af801880fb0a8c14e807d003213ec705813c81ab0c9c1d6846e818f1dd40a240c5910a10f45058f830f9a006205fc399066e217c23689fb038a20f205ecd35093602f205ac337012e18ec01b8899035a1af405a8453044202f66798422816b0cdc04b832708de217c28c820c816707ac2f6816b1cea46044378052814b374c0f0831481433cdc6d9409f8d96355417681c680e326fc5098a211b9e1a6441a883904ae146c15f406f93fa35da01bc3990afa15ec42f86f880630c9c9ba402389c6160a00ac22d130d001e2ca8031000e1b740344007800e008c01b83b50062206c2ca80150b06080402bc6e10dbe03a42b440378062206c01180070b2a027c36e86e1002a08041d8889713ea1ab2018ced1004500ae0f1811302b1008e00a8023000e16542c187231a59008e00381f9009216544188023002a375468c83448047001c0fc8595106201c2003c02b000d00361c285dc800f003400385951062015c2c18dd514c6039c01b8008801b16540348595000e185c024800d000a008c018883100f60d12018c04907523d9c12387270062364c1c6881b1542028c08981490cce0062018ca3f0e4e091c212885f154204b436e8a0d03ae327c42e4023813e003400388310b2a185c0118a21143e267c671883510721d5c1f884631bea034c2d0867b1fc63754037856e8047003404f8337000a012442b8c1301bd00362ca80690a66003455e80b1020a075c00380490c2e16540cf894c801b16540068595006216540248533004602d417e403181f601a2006c00900f6039a003c595001a0eec0038015027e160a003c015173e028400685950062001c5bf40319baa039c0208583016a1612003c5951baa039c02080490ed62d741478a59106216ec2c4910d000a001c310861f0062216c130803707f22c6c10d844a806316243b58a21143e35ec4cf8ccd19c61bc42d1803106290286052800516fe16545ce8b5d10620a3c05080b3173e14744e389cf193e32fc72f86530082395c02440a18b2a160c5cd89b50141) (ReplayFast.packedGroup 6 0xa920d9c1b3003a0a3e147817518990abe04280af016e030c0ac8eb4855316dc3f0801c854f231c0bb42a5a0aa0f5214fcc47082109ae0ef826a85371f840fe4083847e020a14cc0011d5a01020b5c1eb0bda05aa14bc24d0105066e423884b05ae05dc0f18c3303350a560df81768043008413f842f049a0e1c1c783a302410a4e09980b7010a01740238ab50261007e09980b7024a01040008f3d0da6488c71a85230e7a24e432d82e50906007a093c1c304764604192877d024e11da148c7410e7e1e9c279428f82de0a2c7548086851706d4371874c821306fc1014003893a1b74084874d037e06d40d982030032459400142678dba1f14133428986b6428a143c5670f423a0c0d84283842e144a13ed0db1a3e338c4b08181106e307c7b5858f00c60d5c4b784af0ded09d60da801c84e738640424271847609be0df826b83aa05da134c1b302ed099e0df874c84cb07140bb425fa6ce4c0c1c4425b8986021212bc08703c509460eb813e8477070c0e680768473075c0ea8018846b091c51b4225836e05da110c31f0602203210dc57b03aa1b0a103c17503ae078a013c327004e28020edc1db040d005e40b807b02b2005c2e3421589de05da106c42f07ce1e94688846f1e920aa2103c1d900ed07ee49d8269028a081c1fa8217050504ce09981fb0eae223c104c849108e0764661420781c6267c49d85a50dde0fd2102c3930091080630c8ae883fb05dc8ea801c815302dc0208001015237b20fdc0b70eb202ba02bc6e10dbe0cdc1ce9203230a015a0fcc6e1049a111a0f8cbd505fe1a8a0f7c1cf156107b65888ab082cb059418941ad885e06b200ec60f0039078e305801c83bf140c00e41dd8c6200720edc639003905be0b7801c82eb05d400e41d98c6e00720ebc66900390756332801c839f198c00e41cd8c5e00720e2c62d0039070e315801c838318a400e41bf8a0e00720dec675003906de27c801c836b142400e41b38a0200720d7cfcb06fd06b61d182c4834b307c0f8409b87f2026a05ac3ad0169068e3b0837c805b00b418e419f80ea1f7a0cac4372205037e42f80de81670ebc0594191873220f20c6cdfb0d4d062e43b868082ff0eb430a417b8dba3a5206cc3a701b101f6152807c82f31ef40a640d9822e03620bbc607003905ce306801c82e319e400e40d9848e46141c6881b01de13548e180d90bb905b6308801c829b1c943f88d4b0926206c0a6416994be1772076c11701d9058e30b859c82c30e1c1cc83a100110006000912482b300041f0415180020e0a0a5c00107c9015600080548053000401441498002431209fc0010bf104d60008294808f0004023413380020f6a097c0012135046e00083d6823300047be410d80024932081c001251903fe00092c081fb000494740fb80023d5a02fc00100bd039e00086d8819f000459140c380022e8205cc00114d102de0008bb2815f00045dc40a38002226a047c001177d02160008b6480ff00042fd407b80022e1a034c0010bf901760008b7680b7000459d404980022c22020c001175500d6000872a80670004398402f80021cba013c27d076e014200dc661086e006a00bc2ef061d001e0258310800b0d1c18b400384fe0172000c01d00020cdc00b881d000a001c0018001076200cc2464017800202c4002c01d000a001c020817b005e000c01380b7006a2e045d480011e362e6c00b876b01fa3d6c3c8868700b6457402487e11f024c5c0b4405b800600041d8807526e204d419d82e28093000c0008cc5002e45ec4c94035800e00040018f1b0762178466c86af006a0074660807f0e5900d6000814b0005001600386fb006a094c396800100063c6c61d802f0762336400281d90df6012401a8253000e016c51080cf2711016e013805b0002000c78d8c3b005e0ec466c8005006a094c37d80071b42033c0eb405b8002000c78d8c3b005e0ec466c800503b2012401a802700b6012c003801701ce2e145288b7f0f3615c442b84491442288c5128ef11d62270c2b286930381016e0a486fb026e021400e40358df600040018f1b0762016c09b8069122234ac357882d011e028c07a858700f6014c13a91810069028e00384dc810b001c001800119821372034c05b026e0124003884d0002000c78d8027003a330439c8b0080b704dc013800100063c6c0518b1b000e2c842b88a3d00b6204c09186fb009202143cd8857085a28845118a251cc63ac44e1870100d21fb415d802f05be0702051c1230df604dc0578069014600740008003000e3c6c37d807e815f1bec0008003026e01240038f1b004e00740bd80330d7e1ce409740a3800e01a4302405b826e016c09186fb000e000400183b100d2023c66c872d0002000c37d805b024601a404780071e3601fc00e408f800e1812042c00100063c6c1d8808502f6222c66d8fde810b194402480070002000c78d83b1002e00bc0028cd9015e1a2a02dc1230002000c78d85bb026e012402d84251d8208c4034802f000a06d401340698002000c78d80c31875016e01385bb000e00040018f1b00b62e7c753801d000a05ec017405b91e6009a003c119005e00045318895198e000c067811a800705440008085027a000c017817b16d9000e00e8003004e2dd45b78001076202e45b9875b20b60cdc93389ee8007000c0009365112e)) (q (ReplayFast.packedGroup 6 0x33c3ab8133042210bc150803a81c70014198832f102e1b2c02e808f01721a3c071835506a6189437e861f1426060402c402d8b1a09ec01681150b4e32cc25640e58c3e108205fc3ff0c42038c11b408187fa087c39b407d87fe188407185f280df001403d8589024a0104365808f0172335c03189a913aa287c50e808d03c201bc097890b1426271c0c08af1095a0452037c5890d9602e41978331055a01542e4809f094a0c3c10e88bd19f5018e68f8ca719c6164c4b0818115e20cc40168c950b4501660318115132208642bb849f097e1392026c16f1bba0a3a01dc899064e0e8407691d7189a090c0e8923a806b04dc01d81ef0069011683c8c52806b017402d803b006a011c04287b100f6162460a80cf043a0114069804d0101011660a80530f62162444c81eb0746332c0a98113003201142cf89a11832428c026c75705710116309821a806b017403d858900b604cc0a48045010a00d40a14045829204cc02e807b0b12049402d803b008e08f450f8045019e0e9c1238179029a37f46474045800a02140a4813300ba1624047821d06ca050c1a9873680770174024803b000a021402d808f182a4dec067812d0726269c19683f71026395201dc1330092017402d803b008a0e4c01f80ce808b016c0708005011e04d40e781068077016c01d803f91320c9c1d080ed02f100ee02e807b0b12012407080cf07260d940424025864e1c946cc4005804a0714012800519ca07f2002c005148e0092002c0e500ba016c0a4813d015e001406780b71c6e271c4ef8025029e14ac62184ef050a00ec2c4826500f500ee00280cf1c6e271c3fc88ad06560afc0964035869e38b2012c0e5026e001406180af024a00d420c8485042200940a78133016e052471e8e2f10b201ec21280eb03e203a2012c125006a0cdc002848504220e647468419015e02fc020879b007601ec0128059022100ee06984190186195442b8a211af6267c07b805d18a238147124035824a001406780af00b603f419f82bf050a00ec03d8035029e02dc71b8623188500ee02d81250186001406780af0076133c05b403b80760016072804d00de049443c803f0876062c022800480df01f405b8133020201bc020804d0b2a01ec05781fd0186056439c8e2f1436064c50f812b028d0406026807b00ba02bc03780410f3601f409980aba1ce021203ec04d00de010403d80af010a009402e8a47018605640c4406f809a01f401f8125055e01f451f806f0156013451f822880df01f402686dd007e049451f812d02b2030c03d80b9015e017402385890202329c2d180d31d1a016c196806e820325e44d48a1f020101f603e805b11220e84388812d065a013403d8a47026605240fe814380ba011c98340159d5602e402d808500ba011c09980b7009201040008fad15c2038487b89c7139e16342c584c318aa277c65f8e130e7e1cf476781f50a2a0052076c1e5087211d2026c04d01cb223c1048785078e076c6c1409187420364072404d826e0244092804d026602dc0a780ed018602bc04281431c3205444f784ef028f232c2954143815e3ad404240ed809a052409b8125029e04cc04880c3015e01747a98084809b0b1402680910186017407c80410d9602bc20c8137024a1e6c0428f530eae213c9bf81da81230714026407d912229da026c19b026e02bc0928035029e02dc061804d00ba379c042404d824a00d405b8147018602bc04282a50ca23ad201ac035007701f407e4035815e049407c80410f36094c06186cb00fa04b401d80350246045c1cb80850036252c2b881711176177402681428077049402d80c3058a017407c804100fa04b436580af0f3602e401a8117010a006c7a9814102e21db43b782bd127a288c704826110b100d6162805d00b6012407080c3024a03e402086cb015e1e6c042803500a23d4c3ab83a1007642f430982811d9e08c44cd8c551a9901be68f8ca712c23f9463a8184808b3e0c048866115aa104a01fcea110f210ec434855f007e011497387d50a9e03b418d8f1103ee296a022c879074210ec75088690abe011483a82cb1eaa1c5c0e4818d0712272c238820b0ea6149c661403f87423a8401f806e817f0e6419b829f017d02ae0ec8c13087210dc61a80aa858f217c12f42c581f200920f8c2f3232501660f8805917a90a7e14f82c390be11f207bc41901ee051c6d5411182221a1c4fa40bf87320cdc14f885f017e4d9c8c9429f8dba07fc5f7829f05a90afe2178f0e857b045c4ec897d0bba12ec15e4101848e216c42b84250f2208d439081010976251c7658b5883b3343c123823501de323c8d680ab078a0c142458deb239901f6204842f140e0cfc1ec8f6d1e1e0a8c03e817502de021c00c840100ee1b8c3a6855f03b10af66ac82d916e102ae36e80aa845301fc114417f81a605fa15dc1b502d900ee7aa803b109d08a60a385b1053616ca0c2c5a3030a036c161419b9122066a10ace570a56194410a41c5838a0fb20fec8910c7a394c114820919e20b5c3c58cc303fa3092134c47900a907660ec826885730a2c2b7423d9a3e329c4b0823d0ded066e0e281cf03350ace0e785d48563347c6538961047a314a13ac27501dd09960e7826481570f1485e80ab1039041e74d86e11d36041c36f8441088604748d285dc854b0a9c0f181770bc6) (ReplayFast.packedGroup 6 0x10943c886dd015e023c51f833f019e1e243b2803d07e211bc2398ffd07463cda01ac035015d0186057807b02b20494061805b011e04b407e800b1352287c7768dd31cae215c0d8824703e6079c05b879121a603dc2664059800e01ec0ac81250186016c047801500c20424096800301b602dc05d802180b6023c00a807b0006036c05b8277029202e40838c1f1ed604540108a21143e35ec02c8c368043023c60f805b002a000c06d80b704ee02e47b581151306041c1f8814910b6215c212810f0356009419f8ffd0042033c1f3808724ba0a1423c89c713be0a42001c003011d018602d808f017216540208061077e022c06d80b7000237b450f8ce301fd036e06d88350c26007206dca0d193e038c42d408b81c204ca030c05b011e04b4030876101b5001e0478007015e1dac05181010186016c045812d021a033c10e873707e210bc19f8feb1ffa0f9c79b803d08e50446151817b036a0f0a086c0c30202022c51f812c817f09dc3b58a21143e288c71e8d7b1d623eb470c82da8117023c057876b024a002c55689ef019e03e40a78272801f0cfc4fc81952605001e2dd80c3002a02fc020808b026602dc0a4800f00b6023c00380bb942635ec92e8027804a033a003c05b011e09dc05c8c1f1dd23dac0b38613126a009c61b89d1116a02143ee80251fd6033c0038048804f084410e80cf0e4a009c122824102e2078c0bb825702ea30e2007c05b011e02e400a8595025a04d419683f715a21cdc50982171af624bc7d680bb08fe003a045c0150116005405f8041025a04260128008800b00144e94107800a052a082c00504910406002810c81470014051408f800a023a05fc005024a030c02d808f01721bec36580bf026602dc000827701b603fc5098a15141a35ec73189e1193e37a43798c3f12720234141885681ff09dc3658c1f1dd23dac3098167028a24b407f86510cb2196c0bb81f309de334461f82eb1c8e278a07fcf3d115e287c46c8d6681b71b2c196800b07ee3b944ea8a1f0e6e148c709808d1dda085c0e340bf824a030c2ca873300c2022e06d804d040606f405f4061800a1b2c02d808f017204b4196800b07ee275450f8523011a3bb40f3808b03e6236c49680f701fe20dc09a873714262834030892f19223de40c1890c81ff0fdc1968777018e3dac30e8a0d046e15fc64881830b5103de002808f00b604b41fb80b901ee031c41b81350e6e284c06b821f1af606ba063c777018d03de1fb832d0c3a037411b406d913201b200ec04d01b6042400e40eb838222642ef807d039e1b0435e82b503d215ec6b984db1ec216e2071c42501b7036c02691651b020fa414e827f00ee06d409c801c80b3085c02c40e1809a417406dc1dd0ef606ca069c04d07d2233c1018171017f06fc0b6406da47601b42be82a322ca3372053c899006205ac8b2407d8bbe0aca014c899189a201c404857b005101be133885f1a1e08d413a82b9039630d2031c1cf0bbe0704153405986a20be44b0404f8baa175c35e82b50d8213542be81e90966055c2dc40458e4a1d5c08287b120c5000e3ab8003020900a618f8018802b001400a8029026e0432014c005011e0054057802900ba030c0b18084805300a409b8005024a023c00a80af0ed6016c01a8a131af6267c0228813008e1bc2022c05d010a011c1444029826e017400a80af024a0014047805b0ed602e401a8a13133e24ec014812d026a315c06980e10092011417388ed1cbe01ea014cd7b00510116310861f1276267c6bd876b18ae2a941738599030a35fa01ac005011e1dac3138837025a0fc4217833f00524dec1f389c7016e0a144ef8f2c805300140478a3f26f6033c92e80b6802b04dc0028029011e017400a80c30c2e016c05c812500b201043658085008e28cc0718cc9006a1ddc3ba858d0b16013c129804500920e5c7f58945025a03fc0fd8a12808b00143658141011e185c0708ecf133626846538c9f18aa30644de808d18a6282410b8054806b0014365808f0186185c05c815900f616241608cd70f3e216c1778379014e2872014c137002a0174042805b00b201040378005011e030c51987770d96049496d86170172013c01480bf12a2011408a804904f63fac10b8705025900a601480350091016600a805d008e001409280c3010a023c02d80b906e601ec027802587420092027c1250186033c027813b025a3fac0244045800a023c06186170246038411b83f107ee04b4217803b81423ff201ac00507421b2c0478617102e0cb4197833100c604b44de89d5143e10bc2508a09011a09a41074025804a01441238b0702f1000e3d88002805b22640f58ccb03d900a61968feb02590056002803500821b2c02e805b010a011c01d8137024a00a41c88cc90b1201ec0e78ab100920e4c0678899002a0c9c07690bd189a00b43be877b04e2217c0d0402d839e48ec145811d02d100a600280410d96023c05c868f0fba049402c858d0b1600a40228217045a01f410f802d0c3e055203ec3ff0c42268a014c0050fba1a3c05c808f024a01642c4807b039e03840248029209d016636582b112a201f448585731b8e25e44ea861f138e1ddc06d82ab18a6085c02c403b8d960174071803b0279038e40b834d069e32da01dc6cb00ba205c15889d5055625e4196812d0fba038c1b28e2d196e))) (q (q (ReplayFast.packedGroup 6 0xc05680108053000c1cc8337004a099c16140278162000a012c00307320cdc133885f032203a49b3825f0026093400c804303a60aea010c89903ca094200ec00311320e6403981e9039a1be410d885e80373b44001401580060e640938062801f226400185df0c7e15e4007885f086e19ac109928304da18ec113921c801f000c01b83990bbe18fc07486f900ea042c13682211621002e118842502c1001e0018337217a3e6c0499206800b0d24001c00f004203140018021001e001c00a8025003a033c51f80050036000c0578021000e009400e80cf147e04b4092808f00b6002c50f8dd300f61dac04282870012078449883f7016e053c13b81651e55009600a8003000e00840078391024607ac01280fd035a037c3d28d0122ca093490184b109ee1b7c6824025811e000c057876b003601ec0928021000e016c1298a3f072e04b4042894300160a1c50f8dd30012078200dc125000e0084007839100b6023c00a85df007215e442f825f0032206c19f80ef049e04b426a838d0016175450f85d2801f04dc0478003015e1dac00380210df6030c1c8805b024a003c00d801d019e03ec51f8083025a002c4f78085055e014470c8e170dba1e44183807904f1006e007815900f604940478003015e1dac003802101860e4402d8123010a0abc1438f5b0dba1e443d1801b006603f438c842f1a02037c78984d32405006e05c808f04a6091c1cb90d30976006a007c125011e000c057876b0042030c003805b010a15c4007801d019e28fc07c812d029e1c22007c021000603640074021826e000c080400f9fd603f2004c65f0852216a001c0030012001c01f80cf001e0076102805a801f001c0048003007e22641c881eb002a332c2f6816b00a6056c01580f30f7a006403b857b064a03343638dfb1a11000e09b8125000e002401280cf00b60e4c02480c3011e0054073821d021204b47f5800301b602dc61b8bd30041002609b800900b6001c014804911320e4c067800f00f60104092808f010a009c14c89d5003a002c0964027800e0e4444c832701da01ec02d808f189a009c005812d085e00d43bd806c804f131400a889913aa35540e0823104de009a014c00903d600c444c800f00f6049402d808f000e0e4400a85ed009e04b400589d5010a014c01782990056056c01480f31bb900d621782b68063226419382a1006207ac42f857b002a17b40c786c71bf648ea004c00f024a030c03d81590012012402d80070726033c020808f002a00ec26280a9008a002c01a40459352275450f85cb1aaa1aec42d403b8d96165405c808f007604b407080b7026637b450f8ce304fa0d2c083403b8d960cb400583f706ce26f450f885b1ac6098c0d2896b142603246bd893b125e164411782170dee0d8c06e80c68013048c007815900f6030c020812500b602e404780150d96021426280a90282192c3d6801b000e0e5c12980090069006e4a1894503c201645098a0d199a327c2e581bb10b5003e0228041024a005400d805b000e01241c980cf0b2a030c05c808f0b760214032812d085e003c01d8223037a077c8b281dd02ed01963658141065a002c1fb89d5143e023477681f3034e249c02c8a13141a24ec4978c9121aa027c0e383091c26035c0608363043e0f4a00dd05102e2045c7f5801b0259018e0e7826f02ee313c0da85dd023e3e1408e40619132086c42f8474807710bc7f5803a80bf04e40ee8076800f04dc0034055840e01341378064809f10bc0f5816b0746293200ec015014e07041038327008a10bc1d0846f009e244c00e91d6809f0cfc1038243047e006427a826b010d01160278014804f0c9c1d0885f15aa475c1c6846f01da00760909158800f0494003868f00b6023c05c80150b2a018403d801d026602dc040824b13de287c01380af029e395c0d887e70382197c17081e11262059471b89c713be0852013c007002a165402d80b90d1e023c05b824b13aa04cc0408149008a009c0968025019e087492e8737138e30641f889df142a3ba404c8515121e1d02013c05b011e0fdc01340458532021200ec061024a001c00a801d0202011436e81c1040e09bc0888018808b0494030801d0202001c00a80fd000b0704137885f00de00146878235217609d200ec055000e016c0478015003a04b41fb8045004f1cdc10e8026808b1ec436e808f0eae01143a780cf050a2a3402f8937192243c202ac0070e6601ec02d801500820154031812d003b070400e4063811e020436580b9065a002c1fb8ad113aa287c39b8a13141a4c8c04682171af624bc64886f10b1e164404284a9045a24a40af83d280ab010403d808f0eea1ddc36580070d1e016c00a859503820074096832d0016275450f9323011a018c067821d151a017c382893710b6015448585bd0e05018e047805b002a001c0e0801d025a002c4ea8a1f011a1b2c99189790eea1ddc3ab868f0b2a0c9c0428ead098a1e44381923b0ac60154247870480ab023c02d812d07ee0cb405c81291ec6061c49b8c9112163de4081858f0b2207d42148054809f03ac44c80150bbe07040e7804e80c300540318007826e001a02cc181183e3dac0a2403581c204b2003c00700f60494061805b011e0164057810100c200d405b8149029e02fc71740358146056409280351426283464f885b10ae) (ReplayFast.packedGroup 5 0x23c0308041016e04cc00080d1146a285421289e107ce0a1449c400b800a01fc02a842f1ffa02840454005811e02e409680c300821b2c092800b00ba185c01d80cf07a2007c03d81590b120b04002892f19ae3bb4177899f199a0cd4199825d0402005a00fc08f008200ec061800b00ba185c2dd802b016e03445098a15141a398c4f08c9f22aa007a015c07700ce00d404c802b10be025c4f5808c8077023c061800b00ba185c0208085146604cc01d807b02b2305a01dc067032a00ac01ac7b50075002e0968125008200d4047804100ee019c0928007016e000404189d5143e3cc40058a34806b01dc033809103ba00d401f819502e208940154035810a019c06186cb024600d404a80e700f6020410884c5093232f4022403980720164030804d011200e202fc0550382017c0358071010e09ac101405f80c2233c11c81e28007018474d800318561b7c043805e8117015447d81ff0139017e045805f0551000e2e18002814f049c001405780ae000a038c0d5000500160028070806f00dc001409f8166000a035c06b000502760d48002813316b400140978322000a049c093000502560be80028123025c001408d93ea000a045c19f0005020e93380028103046c001407fa2ae000a03ed1a7000501e6206800280ef0e640014073882e000a037c0f1000501b65f0800280cf0cdc001406586ea000a031c3770005018619c800280b3102c00140558806000a01cc23b00a900ce00184030672034a018c00300b619ac19b8032805b00e402d400f80060cdc016800f00b2016c3dd84d70cd63934018405b80060cdc16340598e4a0c9c0484011800602540084023800603d4033817d05a6464200ccc4d1bba2032009c003066e025c31d80b5001e0c9c44c80ed00c21aac0098661044a0062009c1210026447c98d802302e5014e0018051003a0cdc44c831f064a08e411d8077027e00842338019036e30c40b94051800600dc44c81eb199608e436181c30476460419280ca809f22642ef81c100fa084c6b985b080871bc44e78cbf00060cdc0ca802b162207bc007801d0086184c0e1817f1d9d010e001801d064e018402181b702e6066485d870f02b9010e4728002807f000c19b809703ba01fc08d829b017900ee04e81bd037e05b414a8105033a37748c440358006178c04b90730a6213c2015c00326060642008c725064e0244008401b80060e64246801a801b00340154033806607e4018c9f5005f000c1cc83370716333c2ee84391d6500ae0018337073200dc08c81d703aa1732006c003039e226419b8399006e1b0c0f287bd001a097c37c81b71ffd00368d7800c8023)) (q (ReplayFast.packedGroup 4 0x43f4651842504c6026c03e8967032e001c23c84f2802700340058001000a0044047807700ce04940a7802d018602142b88edf010627ba008c00d016d003e099800d804e002e09b8001020100160578001800a000403b800b11320074007803700f6014c07680190526184c006400b811e001402e80010186185c023800b034602dc01287571bf2284c6bd899f1ced002e0478005008e030c03b806700ba000402b91bd034602dc0148ddd053e01bc0398062800f024c2db8ce1093201d47d6822b1832019450a83f1020d0016002801b000100160088001826e0014000803900aa018444c8077041900060968007000a010409287dd00ee014400580b70266000400980cf011e02e4024805d0d1e1b2c042804721ee04c412d84bf138e273c62a89df18f208cc61f908b05d206e2009c05d002602ac03d401380ee01743658085008e010a005c07700a200dc00e8899014e377400a802100a60062003c0051132001c02f808a800f0014092808f025a013c03d809f0092010403b8013019e02140258007016e04cc000829921ca27544ed89d9119631e449c8c3f051a09544ab896714460d7a003c077013e004c00340058172023c092804101860014005805d0c2e005c50f82c119c601ec01980d0802f015400b804d006601b4658807a802f) (ReplayFast.packedGroup 3 0x9b800b001a000403b80050f4a0934217807900aa28fc033800311f63ff4106803d03fe021c0518fd52082018a002c00d025a0524003805d002600040068005011e02e4008800f024a053c03d85890fb606c40048ca3014a284c50a892f13c20f2439f4013801a003c000800b011e001400880b900ee01740a48125029e016c0de84d7005e175408b808500d2011c63d80e50f1a271c60c8d1f0c42277c50a89ef0e7e00c412c934b051a094c1784007825a003400280b90016023c0008011001e05240338125029e01dc009807b010a0abc14380830382008c4f78a1f052e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h45 h50 h52 h58 h59 h61 h64 h91 h96 h100 h105 h114 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2902,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3840,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1502 u32 32),Z2306⟩,⟨⟨(R u7 Z293 7),Z3298,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,Z3946,Z1002,Z1002⟩,(R u1 Z1650 1),Z2427⟩,⟨⟨Z474,Z3467,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4024,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3660,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1360 91),Z4126,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R Z2060 u100 100),Z2788⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3096,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3883,Z866,Z866⟩,Z1526,Z2348⟩,⟨⟨Z315,Z3319,Z315,Z315⟩,⟨Z1043,Z3968,Z1043,Z1043⟩,Z1698,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z522,Z3514,Z522,Z522⟩,⟨(R u96 Z1200 96),Z4044,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1925 6),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3712,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 (R u91 Z1406 91) 96),(R Z4144 u60 60),(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,(R (R Z2140 u44 44) u58 58),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3198,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3907,Z928,Z928⟩,(R u91 Z1571 91),Z2369⟩,⟨⟨(R u1 Z386 1),Z3375,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z3984,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,Z2484⟩,⟨⟨Z554,Z3570,Z554,Z554⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z4078 u100 100),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1968 7),(R Z2725 u61 61)⟩,⟨⟨Z709,Z3761,Z709,Z709⟩,⟨Z1430,(R Z4166 u60 60),Z1430,Z1430⟩,Z2188,Z2841⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3245,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z972,Z3929,Z972,Z972⟩,(R u96 Z1624 96),(R Z2404 u45 45)⟩,⟨⟨Z437,Z3424,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4006,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,(R u121 Z2529 121)⟩,⟨⟨Z586,Z3620,Z586,Z586⟩,⟨(R Z1293 u58 58),(R Z4108 u100 100),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2005,(R u50 Z2758 50)⟩,⟨⟨(R u96 Z771 96),Z3803,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1466,Z2252,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2907,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z834 65),Z3866,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1511 96),(R Z2324 u105 105)⟩,⟨⟨(R u7 Z297 7),Z3302,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z3952,Z1009,Z1009⟩,Z1661,Z2432⟩,⟨⟨(R Z495 u27 27),Z3473,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1167,(R Z4029 u60 60),Z1167,Z1167⟩,Z1895,Z2621⟩,⟨⟨(R u6 Z644 6),Z3668,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4130,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u57 Z2067 57),(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3895,Z882,Z882⟩,Z1550,Z2356⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3327,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3972,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u50 Z1705 50),Z2467⟩,⟨⟨Z530,Z3521,Z530,Z530⟩,⟨Z1212,Z4049,Z1212,Z1212⟩,(R u70 Z1941 70),Z2691⟩,⟨⟨(R u70 Z679 70),Z3718,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1410 91),Z4154,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2154,Z2821⟩⟩,⟨⟨⟨Z141,(R (R Z3206 u122 122) u125 125),Z141,Z141⟩,⟨(R u91 Z935 91),(R Z3915 u100 100),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1576,Z2377⟩,⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),(R Z3992 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2488⟩,⟨⟨Z562,Z3585,Z562,Z562⟩,⟨Z1269,Z4082,Z1269,Z1269⟩,(R u7 Z1977 7),Z2738⟩,⟨⟨(R u71 Z721 71),Z3776,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1439,(R (R Z2194 u44 44) u59 59),Z2846⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3259 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u52 52),(R Z3933 u60 60),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1628 96),Z2412⟩,⟨⟨Z450,Z3433,Z450,Z450⟩,⟨(R u7 Z1126 7),(R Z4010 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1823 u44 44) u52 52),(R u50 Z2547 50)⟩,⟨⟨Z610,Z3632,Z610,Z610⟩,⟨Z1307,(R Z4112 u100 100),Z1307,Z1307⟩,Z2019,Z2762⟩,⟨⟨(R u96 Z781 96),Z3823,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1477 u125 125),Z2259,(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2911,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3875,Z845,Z845⟩,Z1516,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),(R u96 Z3306 96),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z3958,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1679 65),Z2437⟩,⟨⟨Z504,Z3498,Z504,Z504⟩,⟨(R Z1187 u32 32),Z4034,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1909 6),Z2627⟩,⟨⟨(R u6 Z651 6),Z3696,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1375,(R Z4135 u45 45),Z1375,Z1375⟩,(R u57 Z2080 57),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3899,Z898,Z898⟩,(R u96 Z1562 96),Z2360⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3335,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z3976,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1724,Z2472⟩,⟨⟨Z538,Z3545,Z538,Z538⟩,⟨(R u57 Z1226 57),(R Z4054 u45 45),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R u7 Z694 7),Z3743,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1414 96),Z4158,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R (R Z2164 u105 105) u122 122),Z2833⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3210 u122 122),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z947,Z3919,Z947,Z947⟩,(R u96 Z1615 96),Z2382⟩,⟨⟨(R Z417 u105 105),Z3388,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1099 70),Z3996,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1783,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z571,Z3593,Z571,Z571⟩,⟨Z1274,(R Z4087 u60 60),Z1274,Z1274⟩,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3783,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1452 u61 61),Z2205,Z2853⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3263 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3937,Z986,Z986⟩,(R u96 Z1636 96),Z2416⟩,⟨⟨Z459,Z3439,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4014,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1858,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,⟨(R Z1318 u122 122),Z4117,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2028,Z2767⟩,⟨⟨(R u1 Z795 1),Z3828,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,Z2268,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3879,Z856,Z856⟩,(R u96 Z1520 96),Z2342⟩,⟨⟨(R u71 Z311 71),(R u96 Z3310 96),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,(R Z3962 u45 45),Z1035,Z1035⟩,Z1693,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u91 Z512 91),Z3508,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1193,(R Z4039 u45 45),Z1193,Z1193⟩,(R u6 Z1920 6),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3706,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u96 (R u91 Z1402 91) 96),(R Z4139 u45 45),(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,Z2124,Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z919 u27 27),Z3903,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 (R u91 Z1566 91) 96),Z2365⟩,⟨⟨(R u1 Z376 1),Z3351,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z3980,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1745 u100 100) u114 114),Z2477⟩,⟨⟨(R Z550 u44 44),Z3564,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1249 121),Z4059,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1958,Z2710⟩,⟨⟨(R u7 Z701 7),Z3757,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u96 Z1419 96),(R Z4162 u60 60),(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R Z2169 u122 122),Z2837⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z959,Z3923,Z959,Z959⟩,(R u96 Z1620 96),Z2390⟩,⟨⟨Z425,Z3413,Z425,Z425⟩,⟨Z1105,Z4000,Z1105,Z1105⟩,(R Z1794 u100 100),(R u57 Z2505 57)⟩,⟨⟨Z578,Z3606,Z578,Z578⟩,⟨Z1281,(R Z4103 u100 100),Z1281,Z1281⟩,(R u71 Z2000 71),(R u50 Z2754 50)⟩,⟨⟨Z746,Z3789,Z746,Z746⟩,Z1459,(R (R Z2220 u105 105) u123 123),Z2857⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u96 Z3294 96),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z3942,Z998,Z998⟩,Z1640,Z2421⟩,⟨⟨Z468,Z3446,Z468,Z468⟩,⟨(R u71 Z1148 71),(R Z4020 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3653,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1350 91),Z4121,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z2040,Z2781⟩,⟨⟨(R u1 Z811 1),Z3833,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R Z2273 u100 100),Z2895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2903,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z828 65),Z3841,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1508 96),Z2311⟩,⟨⟨(R u7 Z294 7),(R u96 Z3299 96),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,Z3947,Z1003,Z1003⟩,(R u1 Z1653 1),Z2429⟩,⟨⟨Z478,Z3469,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4026,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z638 6),Z3661,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1362 91),Z4127,(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z2061,Z2793⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3097,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3884,Z872,Z872⟩,Z1532,(R Z2351 u45 45)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3320,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3969,Z1045,Z1045⟩,(R u50 Z1699 50),Z2462⟩,⟨⟨Z527,Z3515,Z527,Z527⟩,⟨Z1202,(R Z4045 u60 60),Z1202,Z1202⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R u70 Z674 70),Z3713,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4145,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,(R (R Z2141 u44 44) u58 58),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3200,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z929 91),Z3908,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1572 91),Z2371⟩,⟨⟨Z391,Z3376,Z391,Z391⟩,⟨Z1079,Z3987,Z1079,Z1079⟩,Z1752,Z2485⟩,⟨⟨Z556,Z3581,Z556,Z556⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4079,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1971 7),Z2727⟩,⟨⟨(R u71 Z714 71),Z3762,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1431,Z4167,Z1431,Z1431⟩,(R (R Z2191 u44 44) u59 59),Z2843⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3246,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z973 u52 52),Z3930,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1625 96),Z2409⟩,⟨⟨Z440,Z3425,Z440,Z440⟩,⟨(R u7 Z1120 7),Z4007,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,(R u121 Z2531 121)⟩,⟨⟨(R Z601 u5 5),Z3621,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1294 u58 58),(R Z4109 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,(R u50 Z2759 50)⟩,⟨⟨Z772,Z3805,Z772,Z772⟩,Z1468,Z2253,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2908,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3868,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1512,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z3303 96),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,(R Z3955 u100 100),Z1013,Z1013⟩,(R u65 Z1670 65),Z2433⟩,⟨⟨(R Z498 u27 27),Z3481,(R Z498 u27 27),(R Z498 u27 27)⟩,⟨Z1170,Z4030,Z1170,Z1170⟩,(R Z1900 u69 69),Z2623⟩,⟨⟨(R u6 Z647 6),Z3670,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4131,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u57 Z2072 57),(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3101 u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z894 u114 114),Z3896,(R Z894 u114 114),(R Z894 u114 114)⟩,(R (R Z1555 u27 27) u32 32),Z2357⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3328,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),(R Z3973 u60 60),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u50 Z1707 50),Z2468⟩,⟨⟨Z532,Z3522,Z532,Z532⟩,⟨Z1216,(R Z4051 u100 100),Z1216,Z1216⟩,(R u70 Z1944 70),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨Z686,Z3719,Z686,Z686⟩,⟨(R u91 Z1411 91),(R Z4155 u60 60),(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2156,Z2823⟩⟩,⟨⟨⟨Z161,(R (R Z3207 u122 122) u125 125),Z161,Z161⟩,⟨Z937,(R Z3916 u100 100),Z937,Z937⟩,(R u91 Z1578 91),Z2379⟩,⟨⟨(R u65 Z405 65),Z3384,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z3993,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1768,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z563,Z3586,Z563,Z563⟩,⟨Z1270,Z4084,Z1270,Z1270⟩,(R u7 Z1978 7),Z2745⟩,⟨⟨(R u71 Z723 71),Z3778,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1442,(R (R Z2195 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3260 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u52 52),(R Z3934 u60 60),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1629 96),Z2413⟩,⟨⟨Z451,Z3434,Z451,Z451⟩,⟨(R u7 Z1127 7),Z4011,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1824 u44 44) u52 52),(R u50 Z2548 50)⟩,⟨⟨Z612,Z3633,Z612,Z612⟩,⟨Z1309,Z4113,Z1309,Z1309⟩,Z2022,(R u50 Z2764 50)⟩,⟨⟨(R u96 Z784 96),Z3824,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1478 u125 125),Z2261,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2926 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3876,Z847,Z847⟩,Z1517,Z2329⟩,⟨⟨(R u71 Z308 71),Z3307,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z3959,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1682 65),Z2439⟩,⟨⟨(R u91 Z506 91),Z3500,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R Z1189 u32 32),(R Z4036 u100 100),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1912 6),Z2630⟩,⟨⟨(R u6 Z653 6),Z3697,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1389,(R Z4136 u45 45),Z1389,Z1389⟩,(R Z2086 u45 45),Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3178,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3900,Z902,Z902⟩,(R u96 Z1563 96),Z2361⟩,⟨⟨Z368,Z3337,Z368,Z368⟩,⟨(R u6 Z1063 6),Z3977,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1742 u100 100) u114 114),Z2473⟩,⟨⟨Z539,Z3546,Z539,Z539⟩,⟨(R u57 Z1234 57),Z4055,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨(R u7 Z695 7),Z3746,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1416,(R Z4159 u60 60),Z1416,Z1416⟩,(R (R Z2166 u105 105) u122 122),Z2834⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3211,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z951,Z3920,Z951,Z951⟩,(R u96 Z1616 96),Z2387⟩,⟨⟨Z421,Z3390,Z421,Z421⟩,⟨(R u70 Z1100 70),(R Z3997 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨Z574,Z3595,Z574,Z574⟩,⟨Z1275,Z4088,Z1275,Z1275⟩,(R u71 Z1994 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3784,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u61 61),Z2214,Z2854⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3291,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z3938,Z990,Z990⟩,(R u96 Z1637 96),Z2418⟩,⟨⟨Z460,Z3441,Z460,Z460⟩,⟨(R u71 Z1142 71),Z4015,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1874 u5 5) u45 45),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z619,Z3645,Z619,Z619⟩,⟨(R Z1319 u122 122),Z4118,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2033,Z2768⟩,⟨⟨(R u1 Z798 1),Z3829,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,(R Z2270 u100 100),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2943 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z858 50),Z3880,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1522 96),Z2343⟩,⟨⟨(R u71 Z312 71),Z3311,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3963,Z1037,Z1037⟩,Z1694,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z513,Z3509,Z513,Z513⟩,⟨(R u96 Z1194 96),Z4040,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1921 6),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3707,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1403 91),Z4141,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2126,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3182 u61 61) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z924 u27 27),Z3904,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 (R u91 Z1567 91) 96),Z2366⟩,⟨⟨(R u1 Z377 1),Z3357,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z3981,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2479⟩,⟨⟨(R Z551 u44 44),Z3566,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1251 121),(R Z4060 u60 60),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1962 7),Z2713⟩,⟨⟨(R u7 Z703 7),Z3758,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u96 Z1420 96),Z4163,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2170,Z2838⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z962,Z3924,Z962,Z962⟩,(R u96 Z1621 96),Z2392⟩,⟨⟨Z431,Z3415,Z431,Z431⟩,⟨Z1110,Z4003,Z1110,Z1110⟩,(R Z1795 u100 100),(R u57 Z2506 57)⟩,⟨⟨Z579,Z3610,Z579,Z579⟩,⟨Z1283,(R (R Z4104 u45 45) u100 100),Z1283,Z1283⟩,(R u71 Z2002 71),Z2755⟩,⟨⟨Z752,Z3791,Z752,Z752⟩,Z1460,(R Z2221 u123 123),Z2858⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3295,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z3943,Z999,Z999⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨Z469,Z3454,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4021,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,Z2594⟩,⟨⟨(R Z628 u69 69),Z3654,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1351 91),Z4122,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z2045,Z2782⟩,⟨⟨Z814,Z3835,Z814,Z814⟩,Z1491,(R Z2274 u100 100),Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2904,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1509 96),Z2317⟩,⟨⟨(R u7 Z295 7),(R u96 Z3300 96),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3948,Z1004,Z1004⟩,(R u1 Z1655 1),Z2430⟩,⟨⟨Z481,Z3470,Z481,Z481⟩,⟨Z1158,Z4027,Z1158,Z1158⟩,Z1890,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3663,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1365 91),Z4128,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R Z2062 u100 100),Z2794⟩⟩,⟨⟨⟨Z35,Z3098,Z35,Z35⟩,⟨Z873,Z3885,Z873,Z873⟩,Z1534,(R Z2353 u45 45)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3321,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3970,Z1048,Z1048⟩,(R u50 Z1701 50),Z2464⟩,⟨⟨Z528,Z3517,Z528,Z528⟩,⟨(R u96 Z1204 96),Z4046,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨(R u70 Z676 70),Z3715,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4146,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,(R Z2142 u58 58),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3204,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z3911,Z931,Z931⟩,(R u91 Z1573 91),Z2372⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z3988,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1754,Z2486⟩,⟨⟨Z557,Z3582,Z557,Z557⟩,⟨(R u121 Z1260 121),Z4080,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1973 7),Z2729⟩,⟨⟨(R u71 Z717 71),Z3763,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1433,(R Z2192 u44 44),Z2844⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3247,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z974 u52 52),Z3931,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1626 96),Z2410⟩,⟨⟨Z443,Z3427,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4008,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1820 u44 44) u52 52),(R u121 Z2532 121)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3623,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1295 u58 58),(R (R Z4110 u60 60) u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2016,(R u50 Z2760 50)⟩,⟨⟨(R u96 Z775 96),Z3806,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1471,Z2255,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2909,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z837 65),Z3873,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z301 71),Z3304,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,(R Z3956 u100 100),Z1019,Z1019⟩,(R u65 Z1673 65),Z2434⟩,⟨⟨(R Z500 u27 27),Z3488,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1176,Z4031,Z1176,Z1176⟩,(R Z1901 u69 69),Z2624⟩,⟨⟨(R u6 Z648 6),Z3689,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u91 Z1373 91) u123 123),(R Z4132 u45 45),(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u57 Z2074 57),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3102 u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z895 u114 114),Z3897,(R Z895 u114 114),(R Z895 u114 114)⟩,(R (R Z1559 u27 27) u32 32),Z2358⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3331,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),(R Z3974 u60 60),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u50 Z1710 50),Z2470⟩,⟨⟨Z533,Z3524,Z533,Z533⟩,⟨(R u57 Z1223 57),Z4052,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R u7 Z688 7),Z3721,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u96 Z1412 96),Z4156,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2158,Z2824⟩⟩,⟨⟨⟨Z162,(R Z3208 u125 125),Z162,Z162⟩,⟨(R u91 Z939 91),Z3917,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u91 Z1579 91),Z2380⟩,⟨⟨(R u65 Z408 65),Z3385,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z3994,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1769,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z566,Z3589,Z566,Z566⟩,⟨Z1271,Z4085,Z1271,Z1271⟩,(R u71 Z1988 71),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3780,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1450 u61 61),Z2201,Z2849⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3261 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z3935,Z981,Z981⟩,(R u96 Z1634 96),Z2414⟩,⟨⟨Z453,Z3436,Z453,Z453⟩,⟨(R u7 Z1129 7),Z4012,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1825 u44 44) u52 52),(R u50 Z2551 50)⟩,⟨⟨Z613,Z3635,Z613,Z613⟩,⟨Z1312,(R Z4114 u45 45),Z1312,Z1312⟩,Z2023,(R u50 Z2765 50)⟩,⟨⟨Z787,Z3826,Z787,Z787⟩,(R Z1479 u125 125),Z2262,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2927 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u50 Z849 50),Z3877,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 Z1518 96),Z2340⟩,⟨⟨(R u71 Z309 71),(R u96 Z3308 96),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3960,Z1032,Z1032⟩,(R u65 Z1685 65),Z2444⟩,⟨⟨Z507,Z3501,Z507,Z507⟩,⟨Z1190,Z4037,Z1190,Z1190⟩,(R u6 Z1914 6),Z2632⟩,⟨⟨Z656,Z3701,Z656,Z656⟩,⟨(R (R (R Z1398 u27 27) u32 32) u60 60),(R (R Z4137 u45 45) u60 60),(R (R (R Z1398 u27 27) u32 32) u60 60),(R (R (R Z1398 u27 27) u32 32) u60 60)⟩,Z2117,Z2808⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3901,Z905,Z905⟩,(R u96 Z1564 96),Z2362⟩,⟨⟨(R u1 Z370 1),Z3339,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z3978,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1743 u100 100) u114 114),Z2474⟩,⟨⟨Z544,Z3550,Z544,Z544⟩,⟨(R u57 Z1235 57),Z4057,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),Z2704⟩,⟨⟨(R u7 Z697 7),Z3754,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1417,Z4160,Z1417,Z1417⟩,(R (R Z2167 u105 105) u122 122),Z2835⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3231,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,(R Z3921 u45 45),Z952,Z952⟩,(R u96 Z1617 96),Z2388⟩,⟨⟨Z422,Z3405,Z422,Z422⟩,⟨(R u70 Z1102 70),(R Z3998 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,(R u57 Z2502 57)⟩,⟨⟨Z576,Z3596,Z576,Z576⟩,⟨Z1277,Z4089,Z1277,Z1277⟩,(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1454 u61 61),(R (R Z2217 u105 105) u123 123),Z2855⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3292,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z993,Z3940,Z993,Z993⟩,(R u96 Z1638 96),Z2419⟩,⟨⟨Z463,Z3443,Z463,Z463⟩,⟨(R u71 Z1144 71),Z4016,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1876 u5 5) u45 45),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z622,Z3651,Z622,Z622⟩,⟨(R Z1320 u122 122),Z4119,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2034,(R u50 Z2770 50)⟩,⟨⟨(R u1 Z804 1),Z3830,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,(R Z2271 u100 100),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z860 50),Z3881,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1523 96),Z2345⟩,⟨⟨(R u71 Z313 71),Z3317,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3964,Z1039,Z1039⟩,Z1695,(R Z2459 u64 64)⟩,⟨⟨(R u91 Z516 91),Z3510,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1196,Z4042,Z1196,Z1196⟩,(R u6 Z1923 6),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z668 70),Z3708,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1404 91),Z4142,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2135,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3905,Z925,Z925⟩,(R u96 Z1569 96),Z2367⟩,⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z3982,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,Z2482⟩,⟨⟨(R Z552 u44 44),Z3568,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1252 121),Z4061,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1965 7),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3759,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1421,Z4164,Z1421,Z1421⟩,Z2181,Z2839⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3236 u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,Z3927,Z963,Z963⟩,(R u96 Z1622 96),Z2399⟩,⟨⟨Z433,Z3417,Z433,Z433⟩,⟨(R u7 Z1113 7),Z4004,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1796 u100 100),(R u121 Z2525 121)⟩,⟨⟨Z580,Z3611,Z580,Z580⟩,⟨(R Z1291 u58 58),(R Z4105 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2003 71),Z2756⟩,⟨⟨(R Z760 u32 32),Z3792,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1462,(R (R Z2222 u105 105) u123 123),Z2859⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3296,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z3944,Z1000,Z1000⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨Z472,Z3456,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4022,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2606⟩,⟨⟨(R Z630 u69 69),Z3656,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 Z1356 91),(R Z4123 u45 45),(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2051,Z2783⟩,⟨⟨(R u65 Z821 65),Z3837,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R Z2275 u100 100),Z2897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2906,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z832 65),Z3861,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1510 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 Z296 7),Z3301,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1006,Z3951,Z1006,Z1006⟩,(R u1 Z1656 1),Z2431⟩,⟨⟨Z487,Z3472,Z487,Z487⟩,⟨Z1163,Z4028,Z1163,Z1163⟩,Z1892,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3665,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u91 Z1370 91) u123 123),(R Z4129 u60 60),(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R Z2063 u100 100),(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3099 u122 122) u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3886,Z876,Z876⟩,Z1549,(R Z2354 u45 45)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3324,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3971,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1704,Z2466⟩,⟨⟨Z529,Z3519,Z529,Z529⟩,⟨(R u96 Z1207 96),Z4047,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1940 70),Z2682⟩,⟨⟨(R u70 Z677 70),Z3716,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1409 91),Z4153,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R (R Z2143 u44 44) u58 58),Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z933 91),Z3912,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1575,Z2374⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),(R Z3991 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2487⟩,⟨⟨Z560,Z3583,Z560,Z560⟩,⟨(R u121 Z1261 121),(R Z4081 u45 45),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1976 7),Z2732⟩,⟨⟨(R u71 Z720 71),Z3775,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1434,(R (R Z2193 u44 44) u59 59),Z2845⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3258 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u52 52),Z3932,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1627 96),Z2411⟩,⟨⟨Z446,Z3432,Z446,Z446⟩,⟨(R u7 Z1124 7),(R Z4009 u60 60),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1821 u44 44),(R Z2537 u114 114)⟩,⟨⟨Z609,Z3629,Z609,Z609⟩,⟨Z1301,(R Z4111 u100 100),Z1301,Z1301⟩,Z2017,Z2761⟩,⟨⟨(R u96 Z777 96),Z3820,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1476 u125 125),Z2256,(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z840,Z3874,Z840,Z840⟩,Z1514,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z302 71),(R u96 Z3305 96),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z3957,Z1022,Z1022⟩,(R u65 Z1676 65),Z2435⟩,⟨⟨(R u91 Z503 91),Z3491,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1184 u32 32),Z4032,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1905,Z2626⟩,⟨⟨(R u6 Z650 6),Z3690,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u91 Z1374 91) u123 123),(R Z4134 u45 45),(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u57 Z2078 57),(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z896 u114 114),Z3898,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 (R u91 Z1561 91) 96),Z2359⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3333,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3975,Z1057,Z1057⟩,Z1715,Z2471⟩,⟨⟨Z535,Z3531,Z535,Z535⟩,⟨(R u57 Z1225 57),Z4053,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R u7 Z691 7),Z3722,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u96 Z1413 96),Z4157,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2161,Z2829⟩⟩,⟨⟨⟨Z163,(R (R Z3209 u122 122) u125 125),Z163,Z163⟩,⟨(R u91 Z942 91),Z3918,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1614 96),Z2381⟩,⟨⟨(R u65 Z411 65),Z3386,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z3995,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1772,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z569,Z3591,Z569,Z569⟩,⟨Z1272,Z4086,Z1272,Z1272⟩,(R u71 Z1991 71),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3782,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1451 u61 61),Z2203,Z2850⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3262 u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z3936,Z984,Z984⟩,(R u96 Z1635 96),Z2415⟩,⟨⟨Z457,Z3437,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4013,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,(R u50 Z2560 50)⟩,⟨⟨Z616,Z3641,Z616,Z616⟩,⟨(R Z1317 u122 122),Z4115,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2025,(R u50 Z2766 50)⟩,⟨⟨Z792,Z3827,Z792,Z792⟩,(R Z1480 u125 125),Z2265,(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2928 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z854 50),Z3878,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1519 96),Z2341⟩,⟨⟨(R u71 Z310 71),(R u96 Z3309 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,(R Z3961 u45 45),Z1034,Z1034⟩,(R Z1687 u105 105),Z2450⟩,⟨⟨(R u91 Z510 91),Z3505,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u96 Z1191 96),Z4038,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1918 6),Z2639⟩,⟨⟨(R u70 Z661 70),Z3703,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R (R Z1400 u27 27) u32 32) u60 60),(R Z4138 u45 45),(R (R (R Z1400 u27 27) u32 32) u60 60),(R (R (R Z1400 u27 27) u32 32) u60 60)⟩,Z2122,Z2809⟩⟩,⟨⟨⟨Z88,(R (R (R Z3180 u58 58) u61 61) u64 64),Z88,Z88⟩,⟨Z911,Z3902,Z911,Z911⟩,(R u96 (R u91 Z1565 91) 96),Z2363⟩,⟨⟨(R u1 Z373 1),Z3341,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z3979,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1744 u114 114),Z2476⟩,⟨⟨(R Z549 u44 44),Z3563,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4058,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1952,Z2707⟩,⟨⟨(R u7 Z700 7),Z3756,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u96 Z1418 96),Z4161,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R (R Z2168 u105 105) u122 122),Z2836⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z956,(R Z3922 u45 45),Z956,Z956⟩,(R u96 Z1618 96),Z2389⟩,⟨⟨Z424,Z3412,Z424,Z424⟩,⟨(R u70 Z1103 70),Z3999,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,(R u57 Z2503 57)⟩,⟨⟨Z577,Z3602,Z577,Z577⟩,⟨Z1280,(R Z4102 u100 100),Z1280,Z1280⟩,(R u71 Z1999 71),Z2753⟩,⟨⟨Z739,Z3787,Z739,Z739⟩,Z1457,(R (R Z2219 u105 105) u123 123),Z2856⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3293,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z3941,Z995,Z995⟩,(R u96 Z1639 96),Z2420⟩,⟨⟨Z466,Z3445,Z466,Z466⟩,⟨(R u71 Z1146 71),Z4018,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1879,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z625,Z3652,Z625,Z625⟩,⟨(R Z1321 u122 122),(R Z4120 u60 60),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2035,(R u50 Z2771 50)⟩,⟨⟨(R u1 Z809 1),Z3831,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1488,Z2272,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3095,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z863 50),Z3882,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1525,Z2346⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3318,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3967,Z1041,Z1041⟩,(R u50 Z1696 50),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u91 Z519 91),Z3512,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u96 Z1198 96),Z4043,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1924 6),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3710,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1405 91),Z4143,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R (R Z2138 u44 44) u58 58),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z926 91),Z3906,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1570 96),Z2368⟩,⟨⟨(R u1 Z383 1),Z3373,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z3983,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,Z2483⟩,⟨⟨(R Z553 u44 44),Z3569,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4062,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1967 7),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3760,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,(R Z4165 u60 60),Z1428,Z1428⟩,Z2183,Z2840⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3237 u59 59) u61 61),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z965,Z3928,Z965,Z965⟩,(R u96 Z1623 96),Z2401⟩,⟨⟨Z434,Z3422,Z434,Z434⟩,⟨(R u7 Z1116 7),Z4005,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1797 u100 100),(R u121 Z2528 121)⟩,⟨⟨Z583,Z3613,Z583,Z583⟩,⟨(R Z1292 u58 58),(R Z4107 u100 100),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2004 71),Z2757⟩,⟨⟨(R Z763 u32 32),Z3801,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1465,Z2250,Z2862⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u96 Z3297 96),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z3945,Z1001,Z1001⟩,(R u1 Z1649 1),Z2425⟩,⟨⟨Z473,Z3458,Z473,Z473⟩,⟨(R u71 Z1153 71),(R Z4023 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z633,Z3658,Z633,Z633⟩,⟨(R u91 Z1359 91),Z4124,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R Z2059 u100 100),Z2787⟩,⟨⟨(R u65 Z824 65),Z3839,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2304,Z2898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
