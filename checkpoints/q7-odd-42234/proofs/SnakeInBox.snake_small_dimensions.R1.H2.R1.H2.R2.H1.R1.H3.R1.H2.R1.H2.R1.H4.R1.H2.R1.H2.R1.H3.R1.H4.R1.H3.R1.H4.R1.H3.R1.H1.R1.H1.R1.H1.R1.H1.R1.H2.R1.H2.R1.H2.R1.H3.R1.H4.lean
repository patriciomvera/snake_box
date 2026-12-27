import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2465802 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 14228185172) (lf 548883) (lf 548883)) (lf 15906250925) (lf 14698569875) (lf 141303419347153)) (node (node (lf 3422724115) (lf 14362771542) (lf 3422724115) (lf 3422724115)) (lf 103916399648923) (lf 139103053766869) (lf 1148553160883421374)) (node (lf 102815008776339) (lf 8338874188302428700867) (lf 1603340847750348836) (lf 3440961)) (node (lf 95119098552483) (lf 1679437) (lf 68727060930637) (lf 3359091))) (node (node (node (lf 565253) (lf 17046757502) (lf 565253) (lf 565253)) (lf 12819226795) (lf 990909030104334484) (lf 2023603)) (node (node (lf 46731190509587) (lf 139650460008506) (lf 46731190509587) (lf 46731190509587)) (lf 8389107757) (lf 6376054863) (lf 3350935)) (node (lf 12684861595) (lf 125908377247941) (lf 196819158614054) (lf 3244369)) (node (lf 3154436131) (lf 15906611405) (lf 132507057823949) (lf 3539325))) (node (node (node (lf 630813) (lf 16107044881) (lf 630813) (lf 630813)) (lf 1080961229026295952) (lf 14564384981) (lf 140754200363224)) (node (node (lf 5838725143) (lf 125358956118106) (lf 5838725143) (lf 5838725143)) (lf 8523341883) (lf 140202699579551) (lf 3326223)) (node (lf 14966595743) (lf 15638077637) (lf 59930564976683) (lf 3490139)) (node (lf 58827831877675) (lf 14966972619) (lf 7584211023) (lf 1474565))) (node (node (node (lf 1302663) (lf 2031768) (lf 1302663) (lf 1302663)) (lf 103366241173652) (lf 1558295504352788506) (lf 210015244632126)) (node (node (lf 972865490711134344) (lf 138554572243056) (lf 972865490711134344) (lf 972865490711134344)) (lf 499745) (lf 876643) (lf 3326245)) (node (lf 2885984291) (lf 58829979607107) (lf 1071986469458493610) (lf 3457383)) (node (lf 837765199746654370) (lf 6107603027) (lf 1144046262788374734) (lf 2031749)))) (node (node (node (node (lf 1335429) (lf 14630838362) (lf 1335429) (lf 1335429)) (lf 8707709976289488486564) (lf 1531270608053633044) (lf 9445818464107210014928)) (node (node (lf 5570256915) (lf 16107602032) (lf 5570256915) (lf 5570256915)) (lf 105015911211163) (lf 139103053717709) (lf 141304224751857)) (node (lf 837756402579759250) (lf 55531042086981) (lf 130307766132901) (lf 3195205)) (node (lf 125905692565667) (lf 5436448837) (lf 110016382146554406048989228) (lf 3506547))) (node (node (node (lf 1613957) (lf 1376401) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 1540282755446358086) (lf 135255098540210)) (node (node (lf 99516339626131) (lf 128657088397396) (lf 99516339626131) (lf 99516339626131)) (lf 139100906021045) (lf 8523603999) (lf 3514795)) (node (lf 14832378013) (lf 5839118407) (lf 16175145189) (lf 3391829)) (node (lf 92370185240710) (lf 5436465223) (lf 139104127590605) (lf 3441023))) (node (node (node (lf 1417349) (lf 16912449553) (lf 1417349) (lf 1417349)) (lf 417827) (lf 14564384921) (lf 25502392380)) (node (node (lf 118208171548823) (lf 138553095848026) (lf 118208171548823) (lf 118208171548823)) (lf 8523341883) (lf 1144036915530023070) (lf 3227927)) (node (lf 12819095703) (lf 15637979273) (lf 131407546245347) (lf 3440993)) (node (lf 10994520702001000833058) (lf 16040845519) (lf 7449960495) (lf 14227767301))) (node (node (node (lf 1695903) (lf 12483625018) (lf 1695903) (lf 1695903)) (lf 417831) (lf 122610379350171) (lf 141304358953199)) (node (node (lf 32437539397651) (lf 139654889193596) (lf 32437539397651) (lf 32437539397651)) (lf 5033730115) (lf 15772459235) (lf 3309867)) (node (lf 3422904355) (lf 120410416455883) (lf 62129722712165) (lf 3391851)) (node (lf 1417261) (lf 5839151171) (lf 1144045712696787118) (lf 17046741118)))) (node (node (node (node (lf 1597575) (lf 15704580202) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 186922681532436) (lf 9445818464106941382832)) (node (node (lf 14161191059) (lf 116560715481146) (lf 14161191059) (lf 14161191059)) (lf 855787295844155546) (lf 1135028616763703452) (lf 141304157634800)) (node (lf 1286173) (lf 14295802051) (lf 1062977070778040484) (lf 3342663)) (node (lf 125906229469349) (lf 13758980293) (lf 132507057873101) (lf 3187075))) (node (node (node (lf 1122439) (lf 14227767313) (lf 1122439) (lf 1122439)) (lf 7583703085) (lf 12617996332616565440534) (lf 139654621749462)) (node (node (lf 117108525703317) (lf 139652204838996) (lf 117108525703317) (lf 117108525703317)) (lf 139100905971869) (lf 69825364418639) (lf 3195149)) (node (lf 8117414157133615939732) (lf 14430101703) (lf 15638241449) (lf 3359063)) (node (lf 97318121808009) (lf 6375989323) (lf 8855504637150434525356) (lf 1105925))) (node (node (node (lf 1679533) (lf 1474712) (lf 1679533) (lf 1679533)) (lf 12550840499) (lf 136903762026649) (lf 141304224653501)) (node (node (lf 963857191877664902) (lf 16644866148) (lf 963857191877664902) (lf 963857191877664902)) (lf 105015844126878) (lf 23623090208) (lf 3277083)) (node (lf 1318945) (lf 972891882010476680) (lf 130307900334251) (lf 3375461)) (node (lf 129204361732267) (lf 7583965261) (lf 8523735087) (lf 14630821978))) (node (node (node (lf 401425) (lf 15302197348) (lf 401425) (lf 401425)) (lf 1531963) (lf 122610245066907) (lf 141304358756543)) (node (lf 10404224882845128286226) (lf 13624713411) (lf 15772442787) (lf 3309873)) (node (lf 15235063971) (lf 129207314784459) (lf 68726792478821) (lf 3178861)) (node (lf 3288703013) (lf 14430150867) (lf 1657386792662171696) (lf 1245191)))) (node (node (node (node (lf 873787397950718084) (lf 2031751) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 121510330671253) (lf 679987)) (node (node (lf 12013756563) (lf 128655343566906) (lf 12013756563) (lf 12013756563)) (lf 4094124077) (lf 6376087639) (lf 3219847)) (node (lf 4093878293) (lf 125908377182403) (lf 7449894983) (lf 3260747)) (node (lf 8412526037914533249156) (lf 14832771277) (lf 130307900350637) (lf 3416479))) (node (node (node (lf 11342651529) (lf 14630920282) (lf 11342651529) (lf 11342651529)) (lf 132503030849705) (lf 9076798002144061571222) (lf 1153058410315186392)) (node (node (lf 7822122132367603810436) (lf 131955757547606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1135011022429847708) (lf 122610245099679) (lf 3162383)) (node (lf 6375858207) (lf 15637995717) (lf 16712016041) (lf 3490135)) (node (lf 1044931881915957384) (lf 14027448523) (lf 7584211051) (lf 1245189))) (node (node (node (lf 9961593105864873607174) (lf 14630977626) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550824083) (lf 1558297154224275530) (lf 140754468700348)) (node (node (lf 720660063086346376) (lf 16644915306) (lf 720660063086346376) (lf 720660063086346376)) (lf 139650795946142) (lf 1859683) (lf 3178789)) (node (lf 88521290481808) (lf 1044953874766004360) (lf 131407411765419) (lf 3506533)) (node (lf 102816082649251) (lf 16174948557) (lf 140203907735759) (lf 15704563818))) (node (node (node (lf 1450129) (lf 16912810108) (lf 1450129) (lf 1450129)) (lf 105016045559987) (lf 999920078253801626) (lf 1153061708850118878)) (node (lf 120407194837147) (lf 14161600707) (lf 55531981545509) (lf 3391803)) (node (lf 8338730055520019054755) (lf 129207314768067) (lf 68726792478765) (lf 3408241)) (node (lf 12684992683) (lf 14698602707) (lf 141303419363561) (lf 1474567))))) (node (node (node (node (node (lf 548899) (lf 14362001415) (lf 548899) (lf 548899)) (lf 12684992677) (lf 8043744303020015894674) (lf 141303419347121)) (node (node (lf 1812127763) (lf 14631207002) (lf 1812127763) (lf 1812127763)) (lf 103916399583387) (lf 121510733455517) (lf 141304359002361)) (node (lf 120407194820755) (lf 1613893) (lf 128108474425541) (lf 3522881)) (node (lf 99517145063587) (lf 5436448843) (lf 68727060930605) (lf 3391859))) (node (node (node (lf 1122437) (lf 1245201) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 990910679573102740) (lf 1859795)) (node (node (lf 1243008891726479364) (lf 117661971955796) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 8389107741) (lf 8523604055) (lf 3416479)) (node (lf 14832345243) (lf 8412670172895966150788) (lf 196819963920422) (lf 3260753)) (node (lf 319523) (lf 8707854109071898132676) (lf 132507057823917) (lf 3359103))) (node (node (node (lf 630829) (lf 16107315312) (lf 630829) (lf 630829)) (lf 1080961228892078224) (lf 136903762043093) (lf 2072701)) (node (node (lf 10256777031044682629126) (lf 128657491050586) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1040447) (lf 1144036915530088654) (lf 3522835)) (node (lf 10671579287) (lf 14027366537) (lf 13355938164705535475786) (lf 3318163)) (node (lf 32438747488291) (lf 16040714443) (lf 7584210991) (lf 1474693))) (node (node (node (lf 1433735) (lf 16912679036) (lf 1433735) (lf 1433735)) (lf 99517749035156) (lf 12765570287405265141786) (lf 210015244501054)) (node (node (lf 972865490711117960) (lf 139654083887216) (lf 972865490711117960) (lf 972865490711117960)) (lf 1441185969645944864) (lf 811075) (lf 3162411)) (node (lf 3422855203) (lf 12175256455500821782594) (lf 1062978719843958954) (lf 3506535)) (node (lf 1053937981860438178) (lf 5704933443) (lf 1144046262788374702) (lf 16912449541)))) (node (node (node (node (lf 1597573) (lf 15301640199) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 186922681647124) (lf 9445818464107210014896)) (node (node (lf 82814444134824463330082835) (lf 2031796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102816351084699) (lf 139103053717661) (lf 141304291885304)) (node (lf 981871590655615122) (lf 11953868503918561476612) (lf 128108474179749) (lf 3342661)) (node (lf 125906229436579) (lf 7315529805) (lf 110016824881924623227781164) (lf 3539315))) (node (node (node (lf 188423) (lf 1474577) (lf 188423) (lf 188423)) (lf 8781505959783715651750) (lf 1540282755446358038) (lf 17114800375)) (node (node (lf 117108525670547) (lf 131955623329876) (lf 117108525670547) (lf 117108525670547)) (lf 139100906021037) (lf 52232909938767) (lf 3547567)) (node (lf 12684861589) (lf 12027664488512300269574) (lf 132506789388457) (lf 3424597)) (node (lf 95668787273862) (lf 6376005711) (lf 139104127590573) (lf 3473791))) (node (node (node (lf 1679493) (lf 17046683665) (lf 1679493) (lf 1679493)) (lf 417811) (lf 136903762043033) (lf 208915598770236)) (node (node (lf 118208171532435) (lf 139652607492186) (lf 118208171532435) (lf 118208171532435)) (lf 8523341855) (lf 1144036915261587614) (lf 3162395)) (node (lf 14966579351) (lf 14564335753) (lf 131407546245323) (lf 3473761)) (node (lf 10994736874783114616866) (lf 8781650092566125297862) (lf 69826438324303) (lf 14228168788))) (node (node (node (lf 1695919) (lf 14228455508) (lf 1695919) (lf 1695919)) (lf 319511) (lf 121510733439179) (lf 141304358953183)) (node (lf 50031738724379) (lf 5570601027) (lf 15369789635) (lf 3326251)) (node (lf 87650737709102135901454371) (lf 129206509478091) (lf 68727060930667) (lf 3441003)) (node (lf 3288703019) (lf 5839151123) (lf 1974385) (lf 139271)))) (node (node (node (node (lf 1335443) (lf 16107044871) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 121510330785941) (lf 9445818463007429755056)) (node (node (lf 10403111059) (lf 117660227125306) (lf 10403111059) (lf 10403111059)) (lf 846779546229620890) (lf 1135028616763637916) (lf 3162371)) (node (lf 1946378261) (lf 15369543875) (lf 1044961022799544484) (lf 3162443)) (node (lf 125906229502117) (lf 14832738507) (lf 132507057873069) (lf 3219847))) (node (node (node (lf 1237127) (lf 14362001425) (lf 1237127) (lf 1237127)) (lf 11216124826914795126800) (lf 135804653084887) (lf 141303956300009)) (node (node (lf 117110136316053) (lf 119861129461846) (lf 117110136316053) (lf 117110136316053)) (lf 851282596235411612) (lf 69825364418591) (lf 3244301)) (node (lf 1302559) (lf 118211393151171) (lf 16712081641) (lf 3408215)) (node (lf 792726454291169416) (lf 6375989319) (lf 9298240007368015970476) (lf 1187845))) (node (node (node (lf 918828892453732484) (lf 12483493946) (lf 918828892453732484) (lf 918828892453732484)) (lf 12148170915) (lf 16711884953) (lf 141304224522429)) (node (node (lf 963857191810515078) (lf 138553766936676) (lf 963857191810515078) (lf 963857191810515078)) (lf 139650796044462) (lf 193520355377184) (lf 3490077)) (node (lf 270367) (lf 1044949476048404616) (lf 130307900137643) (lf 3391845)) (node (lf 102815948431523) (lf 12396716465226540220432) (lf 140203907735787) (lf 15301640197))) (node (node (node (lf 663569) (lf 15704850538) (lf 663569) (lf 663569)) (lf 11584834534455804051498) (lf 122610245001371) (lf 140204310388927)) (node (lf 10404368998033204142098) (lf 14161584323) (lf 1053967672365564066) (lf 3424567)) (node (lf 11476983971) (lf 120410416439491) (lf 59930565189709) (lf 3342701)) (node (lf 7315365933) (lf 14698586323) (lf 1657386792661942320) (lf 1245319)))) (node (node (node (node (lf 1089541) (lf 16912449543) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 990910679573217476) (lf 203416228479026)) (node (node (lf 14161240211) (lf 131953878499386) (lf 14161240211) (lf 14161240211)) (lf 4094124061) (lf 6376087631) (lf 3227907)) (node (lf 10478020867438799962132) (lf 14295867589) (lf 6644359207) (lf 3342667)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 139104127639757) (lf 3441021))) (node (node (node (lf 6198790635083801870468) (lf 15301640209) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030833321) (lf 9076770979996205891734) (lf 140754200477928)) (node (node (lf 7822230220957683957892) (lf 16644751446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1135011022027194524) (lf 140202699612367) (lf 3211535)) (node (lf 10805829787) (lf 14027382921) (lf 1117024664621449384) (lf 3359067)) (node (lf 1044931881915941000) (lf 14966989007) (lf 69826572574827) (lf 1245317))) (node (node (node (lf 1302673) (lf 15302066276) (lf 1302673) (lf 1302673)) (lf 837768498751226002) (lf 12765570287405265141786) (lf 139104060407996)) (node (node (lf 7969714099905612644488) (lf 138554169589866) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1144019321196232862) (lf 827491) (lf 3195173)) (node (lf 88521156264080) (lf 1663051) (lf 129207851638955) (lf 3359079)) (node (lf 129204361715875) (lf 1080978823360118928) (lf 140203907735727) (lf 16107044869))) (node (node (node (lf 1712273) (lf 17047027838) (lf 1712273) (lf 1712273)) (lf 105016045559979) (lf 990912328639266970) (lf 1153061708850118846)) (node (lf 102814874558611) (lf 15235342531) (lf 1603340847750594628) (lf 3440955)) (node (lf 1351717) (lf 981897982156300482) (lf 68727060930661) (lf 3441009)) (node (lf 15906218155) (lf 14430134467) (lf 132507192074417) (lf 1474695))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362402902) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 1744981) (lf 141303419314353)) (node (node (lf 3422740499) (lf 15302295652) (lf 3422740499) (lf 3422740499)) (lf 105015911276715) (lf 139103053766861) (lf 141304359002353)) (node (lf 120409073901723) (lf 46734412128323) (lf 125909316706469) (lf 3547567)) (node (lf 125905424130211) (lf 5167996997) (lf 68726792429645) (lf 3424627))) (node (node (node (lf 1220741) (lf 1245329) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 1761367) (lf 1859763)) (node (node (lf 99516071190675) (lf 119860995244116) (lf 99516071190675) (lf 99516071190675)) (lf 103916399665325) (lf 6376054815) (lf 3449251)) (node (lf 10805813397) (lf 1630279) (lf 1612349146315407398) (lf 3342673)) (node (lf 385063) (lf 1695823) (lf 139104396091597) (lf 3383707))) (node (node (node (lf 9887797121271134814212) (lf 2031633) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1466419) (lf 119311441764505) (lf 25502392428)) (node (node (lf 87421443301523) (lf 131956025983066) (lf 87421443301523) (lf 87421443301523)) (lf 8523341871) (lf 1004422578034032798) (lf 3227925)) (node (lf 12819095707) (lf 15638143173) (lf 13355938164705535475754) (lf 3375457)) (node (lf 58827831894059) (lf 14966972615) (lf 8523735147) (lf 12482723845))) (node (node (node (lf 1695879) (lf 17046896766) (lf 1695879) (lf 1695879)) (lf 846776247694688404) (lf 122610379350227) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 16913465468) (lf 1269787) (lf 1269787)) (lf 1597507) (lf 811043) (lf 3195179)) (node (lf 2886000675) (lf 12175328513094859710530) (lf 1071985919098699946) (lf 3539303)) (node (lf 1053944579064430763) (lf 5704933395) (lf 1080995317913600174) (lf 16912523388)))) (node (node (node (node (lf 1204359) (lf 15301927012) (lf 1204359) (lf 1204359)) (lf 3288719403) (lf 1531270608053633044) (lf 8892402629997261095088)) (node (node (lf 10134659219) (lf 16912908412) (lf 10134659219) (lf 10134659219)) (lf 855787295844221098) (lf 1135028616763703500) (lf 141304291885296)) (node (lf 981886983952629915) (lf 11953940561512599404548) (lf 130307497435301) (lf 3162439)) (node (lf 99517413531813) (lf 7315497029) (lf 132507057873125) (lf 3252619))) (node (node (node (lf 319495) (lf 1474705) (lf 319495) (lf 319495)) (lf 1450033) (lf 1540278906820018198) (lf 16712130775)) (node (node (lf 117110136283283) (lf 16644735060) (lf 117110136283283) (lf 117110136283283)) (lf 139100906021021) (lf 69825364451415) (lf 3383707)) (node (lf 14832345237) (lf 13893165251) (lf 16712016101) (lf 3473749)) (node (lf 95668720124038) (lf 7449747535) (lf 9298240007368016167116) (lf 3506559))) (node (node (node (lf 1417373) (lf 17046839422) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 16711885013) (lf 208915598770236)) (node (node (lf 711652314142883974) (lf 128658162139236) (lf 711652314142883974) (lf 711652314142883974)) (lf 140200551866543) (lf 6376005665) (lf 3195163)) (node (lf 14966841503) (lf 15638077577) (lf 131407546245291) (lf 3490145)) (node (lf 10994736881380318609451) (lf 1712209) (lf 69826438324271) (lf 14362001413))) (node (node (node (lf 927837191354318982) (lf 14362673238) (lf 927837191354318982) (lf 927837191354318982)) (lf 3422871575) (lf 121510733439131) (lf 141304358953151)) (node (lf 50031738740763) (lf 5033746499) (lf 15369789603) (lf 3178801)) (node (lf 11208532131) (lf 120410282221763) (lf 62129722712141) (lf 3457387)) (node (lf 3020251173) (lf 6107586627) (lf 62129856946225) (lf 1105937)))) (node (node (node (node (lf 1597587) (lf 16107233392) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 121510599237829) (lf 811091)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (lf 855786745484361882) (lf 1135028616360984732) (lf 3187075)) (node (lf 4093878299) (lf 117111747289283) (lf 1062975421309026468) (lf 3195211)) (node (lf 6641602578041397330052) (lf 15906480331) (lf 139104127639781) (lf 3375485))) (node (node (node (lf 1368199) (lf 14362484822) (lf 1368199) (lf 1368199)) (lf 97318524526761) (lf 9076798002144061571270) (lf 141303956299993)) (node (node (lf 117110136348821) (lf 125358687682646) (lf 117110136348821) (lf 117110136348821)) (lf 1135011022429913260) (lf 122610245099727) (lf 3260685)) (node (lf 2214846491) (lf 963883583311200390) (lf 136905372803241) (lf 3424599)) (node (lf 1044931881915957412) (lf 7449731143) (lf 9298240007367613317292) (lf 1089553))) (node (node (node (lf 385055) (lf 14228324436) (lf 385055) (lf 385055)) (lf 12148170899) (lf 1794139) (lf 140754468831452)) (node (node (lf 119307280507017) (lf 139653278580836) (lf 119307280507017) (lf 119307280507017)) (lf 139650796044446) (lf 193520355377184) (lf 3424547)) (node (lf 270365) (lf 1044953874094915720) (lf 131407411962059) (lf 3424613)) (node (lf 129204227498147) (lf 132505178595533) (lf 132507192090831) (lf 15301910628))) (node (node (node (lf 1187977) (lf 16107503728) (lf 1187977) (lf 1187977)) (lf 11584834534455804051482) (lf 999920078253867210) (lf 140204310257855)) (node (lf 87421711769747) (lf 15235326147) (lf 1876069) (lf 3522871)) (node (lf 15235080355) (lf 129206509461699) (lf 59930565189677) (lf 3285391)) (node (lf 11879686315) (lf 14295916739) (lf 132507192107241) (lf 1376263)))) (node (node (node (node (lf 172037) (lf 16912539772) (lf 172037) (lf 172037)) (lf 16040468655) (lf 990910679573217428) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 16644522042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8389107771) (lf 8523604059) (lf 3293443)) (node (lf 10805813403) (lf 15369609413) (lf 196819964149830) (lf 3178833)) (node (lf 8412526040113757855876) (lf 14832738501) (lf 139104127639725) (lf 3473789))) (node (node (node (lf 368645) (lf 15302008932) (lf 368645) (lf 368645)) (lf 797232803100295312) (lf 9076798002144061472918) (lf 140754200477912)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 140202699612319) (lf 3244303)) (node (lf 10805829783) (lf 15638143175) (lf 1925227) (lf 3391835)) (node (lf 1400875) (lf 16040730831) (lf 62129856929839) (lf 1376261))) (node (node (node (lf 1433745) (lf 15704719466) (lf 1433745) (lf 1433745)) (lf 103915996881045) (lf 1558297154224275482) (lf 2089087)) (node (node (lf 972865490711134356) (lf 139653681234026) (lf 972865490711134356) (lf 972865490711134356)) (lf 4228358193) (lf 7181475939) (lf 3227941)) (node (lf 1335331) (lf 58829979623499) (lf 1071986469458690250) (lf 3408231)) (node (lf 129205167055019) (lf 1728595) (lf 140203773485263) (lf 16107217008))) (node (node (node (lf 1543675923) (lf 12483723322) (lf 1543675923) (lf 1543675923)) (lf 105016045559963) (lf 999919527894007962) (lf 1153061708849987774)) (node (lf 120407060603027) (lf 14161633475) (lf 1603340847750594596) (lf 3522875)) (node (lf 55528357404707) (lf 1053955576194228418) (lf 62129722662989) (lf 3457393)) (node (lf 11879686309) (lf 14430134419) (lf 141303419363537) (lf 12482723847))))) (node (node (node (node (node (lf 1204357) (lf 14630469639) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 186922681647172) (lf 141303419117745)) (node (node (lf 3422773267) (lf 15704948842) (lf 3422773267) (lf 3422773267)) (lf 105015911276699) (lf 139103053766813) (lf 141304358969585)) (node (lf 120409073868947) (lf 55531042021443) (lf 130307766132933) (lf 3178821)) (node (lf 99517413499043) (lf 7315497035) (lf 68726792429613) (lf 3473779))) (node (node (node (lf 1351813) (lf 1376273) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 47834326425623) (lf 1728691)) (node (node (lf 117108257235091) (lf 125358553464916) (lf 117108257235091) (lf 117108257235091)) (lf 103916399665309) (lf 8523604047) (lf 3482023)) (node (lf 12684894365) (lf 5839052867) (lf 136905372803301) (lf 3375445)) (node (lf 96218610196643) (lf 5436465227) (lf 139104396091565) (lf 3408255))) (node (node (node (lf 1286277) (lf 2031761) (lf 1286277) (lf 1286277)) (lf 483379) (lf 16711885015) (lf 208915598770236)) (node (node (lf 118207768879251) (lf 16644784218) (lf 118207768879251) (lf 118207768879251)) (lf 8523341855) (lf 1144036915530088606) (lf 3277077)) (node (lf 14966579355) (lf 14564237449) (lf 13355938164155175485482) (lf 3408225)) (node (lf 58827831861283) (lf 16040714439) (lf 7449960527) (lf 12483338298))) (node (node (node (lf 1433759) (lf 1474728) (lf 1433759) (lf 1433759)) (lf 103366241058964) (lf 122610379350219) (lf 1720444884026638398)) (node (node (lf 32437673631771) (lf 17047683198) (lf 32437673631771) (lf 32437673631771)) (lf 4765294659) (lf 7181459523) (lf 3244331)) (node (lf 3422871587) (lf 113813212455107) (lf 1941613) (lf 3359083)) (node (lf 1053944579064422562) (lf 6107619411) (lf 1144046262788145326) (lf 17046683653)))) (node (node (node (node (lf 1335431) (lf 15704342535) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 1531270608053633044) (lf 9445818464107209818288)) (node (node (lf 10403094675) (lf 17047126142) (lf 10403094675) (lf 10403094675)) (lf 855787295844221082) (lf 995415378645057692) (lf 141304291852528)) (node (lf 981886983818403986) (lf 13758931139) (lf 1062977070778040516) (lf 3211591)) (node (lf 125905692598437) (lf 14027432139) (lf 139104396091627) (lf 3449251))) (node (node (node (lf 581639) (lf 12482723857) (lf 581639) (lf 581639)) (lf 7583703087) (lf 1540282755446259734) (lf 17114783959)) (node (node (lf 99516339658901) (lf 138552693194836) (lf 99516339658901) (lf 99516339658901)) (lf 139100905971885) (lf 69825364451407) (lf 3178765)) (node (lf 14832607389) (lf 14430036163) (lf 136904835899561) (lf 3490133)) (node (lf 128104447402149) (lf 5302214727) (lf 9298240007368016167084) (lf 3539327))) (node (node (node (lf 1679517) (lf 1376408) (lf 1679517) (lf 1679517)) (lf 3959840787) (lf 14564368537) (lf 141304224653533)) (node (node (lf 963853893275631750) (lf 131956697071716) (lf 963853893275631750) (lf 963853893275631750)) (lf 140200551866527) (lf 23623090256) (lf 3244315)) (node (lf 8191210140627843104918) (lf 1044953874766020804) (lf 130307900334283) (lf 3514795)) (node (lf 102816082665643) (lf 7583965263) (lf 8523735119) (lf 14362386518))) (node (node (node (lf 270353) (lf 14631108698) (lf 270353) (lf 270353)) (lf 1396149972701069334) (lf 121510733373595) (lf 141304358887615)) (node (lf 50031738707987) (lf 13356277955) (lf 15772442819) (lf 3211569)) (node (lf 11476967587) (lf 129206375243971) (lf 62129722712109) (lf 3539307)) (node (lf 7315234859) (lf 6107586579) (lf 1657386792662171728) (lf 1187975)))) (node (node (node (node (lf 1597603) (lf 2031623) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 121510599237781) (lf 811059)) (node (node (lf 14161207443) (lf 125356808634426) (lf 14161207443) (lf 14161207443)) (lf 1548349) (lf 1826911) (lf 3195139)) (node (lf 4093911069) (lf 125907840311491) (lf 1062977070777794724) (lf 3244363)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 130307900350669) (lf 3391869))) (node (node (node (lf 1630343) (lf 14630469649) (lf 1630343) (lf 1630343)) (lf 132503030849709) (lf 8191327264458147414166) (lf 141303956185305)) (node (node (lf 6641530511650192507012) (lf 128657222615126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1135011022429913244) (lf 140202699612375) (lf 3326221)) (node (lf 6375596059) (lf 14027382981) (lf 16175145129) (lf 3473751)) (node (lf 1044928033423917192) (lf 7449862223) (lf 1957999) (lf 1187973))) (node (node (node (lf 647199) (lf 14362542166) (lf 647199) (lf 647199)) (lf 12550824099) (lf 50033349713947) (lf 140754468831420)) (node (node (lf 119307817394325) (lf 131957099724906) (lf 119307817394325) (lf 119307817394325)) (lf 1144019321196232862) (lf 23622975520) (lf 3522851)) (node (lf 88521290514576) (lf 1044953874766020744) (lf 131407411962027) (lf 3457381)) (node (lf 129205167038635) (lf 16174948559) (lf 132507192090799) (lf 15704342533))) (node (node (node (lf 1319057) (lf 2031784) (lf 1319057) (lf 1319057)) (lf 11584834533905444192282) (lf 999920078253867162) (lf 140203773386943)) (node (lf 102815008792731) (lf 13624729795) (lf 59930162520133) (lf 3359035)) (node (lf 15235113123) (lf 129207314800843) (lf 68726792478797) (lf 3375473)) (node (lf 11611234469) (lf 14295916691) (lf 141303419363565) (lf 1376391)))) (node (node (node (node (lf 303109) (lf 17046683655) (lf 303109) (lf 303109)) (lf 11745452199) (lf 972894631594852500) (lf 2023635)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 68723570860061) (lf 6376087583) (lf 3326211)) (node (lf 10537361557) (lf 15369674949) (lf 196819964149798) (lf 3211601)) (node (lf 1368103) (lf 15906480325) (lf 139104396091621) (lf 3506557))) (node (node (node (lf 368669) (lf 15704342545) (lf 368669) (lf 368669)) (lf 1080961229026328720) (lf 9076798001593970114710) (lf 136905708339416)) (node (node (lf 5838659603) (lf 139652339056726) (lf 5838659603) (lf 5838659603)) (lf 516155) (lf 140202699579599) (lf 3293455)) (node (lf 12819112095) (lf 14564335813) (lf 61030211084363) (lf 3440987)) (node (lf 58827026571307) (lf 13893198023) (lf 8523751535) (lf 1376389))) (node (node (node (lf 1695889) (lf 16107372656) (lf 1695889) (lf 1695889)) (lf 103366241173668) (lf 1558297154224209946) (lf 210015244632158)) (node (node (lf 972861642219094152) (lf 16644964464) (lf 972861642219094152) (lf 972861642219094152)) (lf 499761) (lf 6778806307) (lf 3309861)) (node (lf 2617548835) (lf 58829979639883) (lf 1071986469458690218) (lf 3424615)) (node (lf 129205167022243) (lf 5839167571) (lf 140203773485231) (lf 2031621))) (node (node (node (lf 1812111379) (lf 14228553812) (lf 1812111379) (lf 1812111379)) (lf 103916399648939) (lf 121510733455565) (lf 1153061708313116862)) (node (lf 120409073885339) (lf 15235375299) (lf 1603336999258325028) (lf 3350935)) (node (lf 1315075282931302404) (lf 1053962173398221003) (lf 62129722662957) (lf 3482023)) (node (lf 12685025453) (lf 14698569923) (lf 141303419347177) (lf 12483354682))))))
set_option maxRecDepth 524288 in
private def p2465802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ac3418a738a5a18ea537c68314dd29c631586870c711e8e3ca87a50f46273a356c57b09b61ab428e4a6f8c5619e24d5c6451356101a395c78f0e5529b63ab84fa8eab1e3c3aa4a6b8ab611f2534c17109e5045e08b84d08deb1c1437a4a67802a024c5094a658ab60a52531c0990211096e12d862894c3136c2df895f8c36197c4af87848ebf198c3d4878f0ebe26a24b8c2c112fa25c43ca477d8efe1df252fc62f0869297629489ac94b70fc421a46bb8c5e19e2358c0590d761e4c11886b10089100e009801708051af635e80588ec310a439b877f0ec2147252cc99b09a1135e26b874d8e9e1d3252bc56b0c8924f649e854494ab0c441804a538c4e0de4483828b08f929460bd84fc8f2f14b431c46ad8eb61ab43ca86448d471a8c3cb864492af255c3ca4a4f8f4a1dda526c9d30c91292e3228a4993a6197a523c4d10c9229164bb8746948716e4270851c928713c44a14a41815a099251fca2b0c5128f616186649477155c14a4a39889618f251bc53312eb18b44ba46a58ebe1a943d4865e946b179c2ae4a338ace13ea518c4470c7d1bce3c786f2945f1ea4516c78f0ebd1e0635687810c3528ae009801509e528a639987990f05289e14b86489237246c50b4a2587be101a511c499099d28862dd865e943f0c941a94a1d890211d250dc82508a6211a50cc4a31429285e1ef840a942b171432f4a1386fa11f24b9c2c112e52846342865692d318bc4b44a0f8d0a1952381c4f30c511aae3558702941b1e8c356875109f9282e2e2851c941316ec503c4a30cbd280650088f191e21d52502c5c50a3d280e26e8573061213ea500c5710c8d27fe14b825e93fb1a0c32a49fb89ba27e62b484fa8d2f1e4c34b49f782aa242e485805893eb151c2a2838706c51abe1f084068d2b1abc02246938d2a1a4a4f9c5710c8923ce27d88f30ea927c63ab840692f70fe44bd49ef8382071c22e845901d603bc1b0835d12091c4e3c88712856f0bc41c88322856b0adc02682b493db0fcc23b49eb8cb2195c245899693d31e5435687a311f9279e04a80cc93cb0e6c1cb850e93c724bc1bd49e1873a0c8a489c4871225277e189851293bb159c28749db893213423ebc7d70ae21f4a4ebc20300a5255616186608f671f7c4aa89d70f8218ac3f3862d0f661f324ecc7510b7e1ab43d1866693af268c3dc49d58c8a274e4b6879492ab1f7c3e089d30c5a18cc4aa49718b7e25c24e9c7df0f82274c31b89d4935f14b44d749d5931e1ef24e9c7b90c7e112c4aac9550f9927462e98938939f128c4e6c2c30cc527264b084288e6b1e3c39a491b923610a2398c7a50e61268e229863c8f671ee4161899f13921e8c31e86ad0f66268a4aac7b912aa1f9c31589cb88a618fa4aac7b90586272431f87b312a9272622889558f92103448b899e8f6718843d9801b0166255413089c78406098a4e2c5350d19270e30e89c1832214ac28849bf89d218a2360c1910a5613a42c68510875b0eac1d644118042007420846a180b21a8436049a38e4e268a4dec6250abd26ee083847c935f26bc3e949b9892e198a4dbc107052926d62d08052936725b43a845cf8b9e197a4d8c5670c8d26be010801f12cd26b618f850e932f16944cb49ab91e21caa4d4c5bf134f136c28e49a589b614824d1c40d0f91268626d85bf0a3d267e2518662933b197c4cdc96d0e892666112806c922f245c3d143ad875a197a3a9c7990ea5265e2d38052932b18b44a649938636106a365c7910d9526462df8660931f14e431f498d829a0b624c5c251051d1b363c986cc931315ec4a849878b7e197a4c2c429076a197a4c1c2a9051d26063d186ad0eee17c2206c021003a10324bfc32100a510361ef840c92fb0a74324497b896a0ddc23e49798b56014a4bbc7990f2d256e010801d12b525d6223863892e7127433149718d5a1e8c330472f86f211f2354c6a90e5d1d5e3ab877f0e591ca63cc872892df173c330496d8f4a1e8a4b5c62504bd25a625b843e92cf136c27f46f78d5a1bda4b2c5950cad258e226863892c31cd44afc78f0f512576270861a89570f9c25583290851256e1f0840c92b30fc4220843a881310243e449578f4a1d6a4aac6210c3e107420f8261025e254e1ce805292a3136c27e494f825e124c1c983a10ac524be1c9892e929b0fc42218438929708340e4494985d20e141b1830d128f1c4c3c88706928b144c288839f0b46014a49dc3c71275250e0ef8564928313742b48544927f13742b88542927b1e543b3c7a50ecd24ee114806c927318ac3438678926f13742a34935833e05e2499c1d9052924c61ca847a925f0e5432a492d8c4e0a0423b492b839e0a42494c5d90d0a19e2493c0c1017e23e2492c77f0ec1248e04f840a924318bc16784c10d01247e147814d08ed247608384768d4f1a9c3ab491b922e1cc248cc61d0ab9245e3568726922b1454287852f0329244e242805292230ab4480490f8abe1594103839500a5243631586830cf9242e35d8699808a1a6435849098b72147a349c6930009241e27783790ac5241600280450d261e4435749038d721e4438e49018b3a166c02948ff86ee12ec23a48fd8592198247dc32d06e60c0247cc1a3034a23de00280590d2e1e4c35d48f58d760162479c64511e31a943cd48ef85ea0bc42ae48ed8166107a475c1910a25) (q (ReplayFast.packedGroup 6 0x2cee077890489ab01cc03784d4907320e4008800d001e1cf259cc30d000a1c2a59bc62b0cf92cd639c87a6966724bc180839f073a1952598c4db0d7d2cbe1848406965b136c39c4b2b92da279a594cb29093a128c4594b29917e12644654b2783a215821e2c3bb078a0d5a4dac1df13692c961e883cf12152c8e19f83450c192c861908514963f088c1138178963b077c573855e96372b9c2ae4b1980d60f0458bc5650f4a078258ac3c507820c02589c037006610ea588c14b01a12c3e1e28334940b13845024b07960e2c3646e857111a92c2e2dc85429613051c0844b0791ba2a4c46a4b0189b615c427d4a9389ba13ea3fbc7f711ae15c446749e78592198a4f0c0670bcd20861e485e7103b019c2654819804e0094131481589e2131e12986288987131c03484c29023019403084ca901b17e42ff855c90130fd42778628900b0c441a848018296034a3ffc2530c5205c412f47fb84c2099c12981968fef15ac2bd88cc8fe71fbc249841a8fdf107c096841a8fdb09541fb86288fcb02cc06e47d985e20c543ec47d1802609543e847e1809e04223eec027004a099a3ecc55d0f4a16d23c9c16f0f251f4605687c784c6098410181968f6f0de418047b5889a1ec6296863e8f4b15740fd85648f2707dc0ca40198fba00623c8c7cf0f251e3e3e587908f1b1f943c7478b8fc21e323c4c7e90f151e1e3ec87888f0b1f0c3c347758f761e123a7c7d50ee91d0e3df874e8e831f1c3a1473d8fa21d0239dc7b70e791bfe3da873a8063008c018401b80361bfa3ccc02713cd01b610b89e08077008c01d4011802201b2007c00f00d90036006806c8033205400c4793900a00623c8c80100311e3e40e80188f1b206400c478b904200623c4c81100311e1e3fd80188f0b1fcc00c4775901a00623a7c7f700311d0e3ff80188e83202400c473d8fde006239dc7ed0031018e031801880c3018400c4037806e006201ac035003100c601880188dff1ec400c406580ca0062019c0330031011637f8044800b1bfc00246eb8dfe1baa370c6ff0dc101663a180588d3b1d0c34e469f8eea1a7a391c7750e451c663ba87188d371e3434d46dd8f1a1b72364c78d0d911b163c686c48e2b1e4c38a46e58f261b9236dc7930db51b8e3c886e28d7f1e3c35f416b8f1e05aa39cc79915251c163cc873c8df31e6437c46fd8f4a1cea35ac7050d69022e382808a8daf1c1437e411b8e9e046a36ac74f0e811b4e3a787388c371e2c30d46c38f12186a35fc7850c351ade3c3861a82d71b540b546b58dae05aa08dc6d30235022e361808a80b31afc02c40458d6e0112359c6b300891a7e35a8044800b1a7c002469d8d3a001234dc69b0009249e015892691f300b447c4a3f813228fa533c40114cd2bae2748aea930709444c140c38056030a119c071046505fe00f817e865700bc195430d80420c324a4c02112910c2e010830a87a701cc1e940a3803a028a568c52d1579279e0fb8ad085ab18b416a49e180f22c024a5c02913c10f6e01989e6866b00dc19a407b80f60f6a05bc025016d02e601280b88177009405d423d80f208f2120c0790481090e03c824282b301dc0ac403b806200ea0adc07702b507ae0f5894a927700dc49d40cd80660332068c03301a1033e01980ce835700d40d540d38066034a11fc079047d0676013819c82af01dc0ab41a9806a06a20d6c03503590c8e01483228337009c0cd4197804e065a0ccc02703310656013819495030e4454042b780520ada582c52f0c7d2c0e30b824902fe13f2580c1f5047d2bfe097849515fb014415d4afb86ee11d24aec3770ac51e0e3cc878312b92be61bb855c95ef182c1de86128eff0ddc1e5476d8efe1db257ac03901c52bce2a9847a95e312b445247698f321da2577c62b0cf52bb618e851695d7165c2ae83910a1d2ba60a3828e95cf16442c9805295cb240432b4ae383ae0a3235cc6b900b12b862df85f295bf07ec0f142cb859612a43314add87ce10a256dc56b0c8d1a5e34b8004937b26f41464ad983ba0a32384c71f0f261c2256bc53915ab114c3204ad38a7218ea568c16f03352b3e01c80d8959b00e422980e09597274c3234ac983ee0a32563c1a309ca147a562c49d1429240e1e9890300b12b0e0eb82909583077c14644378c3e10da55fc25105192af63168a30957718b431f4ab98626143a55bc32f08692ace27e85f10a3e05ec5594ab5896e1a02559c22d033e06ca558c3f90c512ab63168aac955f14bc31d4a4f8af62aa23adca4f0eb52ab629c8a3086eb0dd41804aab87ce2292554c5f10c8e25dc3bc4aa7863a143a4dac295051a048448745af8b4626d22d6c5ad00a216ba51fc09b147d1c363c8870c954b091c16482749547013c02685b095430fcc240865913da253623a8207024224bc02942d5829205344a642d385aa019c16941178f361d2408b8648953f088c0f14a9d891612240294a9b84c6097c09580b895330a7444c4a978d0e28da54ac5350c752a4e3c1861a830b06142884999806a2662548c5db059a19ea547c0250052107a546c5270a2d2a2e0ff82b295130fc4221841c950f20640364a858c5618bc45d4a8388ee11e417e837c8d731e4435c4a8185e20df253fc0250256265a514c61b145210a253ec0250052108253dc6910cf129e6203875709fd29de0bd895094eb) (ReplayFast.packedGroup 6 0x275e00389d692ff001c4bf494d800e25325bcc00716f12d960038b64963b001c58e49b5800e26d2031c00700c5204600388109637001c58d4061800e0182019c007006501960038064806b001c01a4b13800e2c4a01bc007006d2a760038a9c8b5f001c2d74ae7800e2b9a54dc007153527ae00389ea932f001c4cb4913800e244a4a2c00712892456003891480a7001c029490f800e243a480c007120124460038910987f04bc0918290985b30b43c54c3d889e036a61dc39106f530e60ff823e986f04840844c3583ee0782619c5a70cad30c6091810a985f0f8424e895e8e771cec3c54c2d8a721d0a615c07b06a11cee003858f0b3a018c11f873b12020ac42ca8c2b015e1dd2615c007006a00c43fd8c298a7206e2259c4b3058e1992613c4a3099d30962568986984712b45104c2187ce12642144c1d87ce307260fc19f036d3076256842a983728b44d04c1989b6147a60bc4ad0cc53056342867c98270f9c24c842a982311d4607c3c90ab930362ee84bb0d01206634085f90cf91f0e12583e50e71001e3e180071031302e1f0840a98131ea44e74c07859a0a325c9c4451725301611482d898070774166829496ff17443334a8f860e1a6a53ec5330e8129be1f98420946f1274331845d057a039414747e98b0a19123eec2e906c51f5630f86788f7f030421546d9897a11d227bc3891449012e22484388093054c2684047853a191a012c1dd0abd008e4b68954801725dc32287290e7213dc2034009829a051c148400780160024003878b0f8609443ee8023004a01240238689057100960118a370049008e3df85390045009e5ab86d902fd008e0248023004e06dc0dd8219047d0096310800b0012001c012804b0f1a1f5431e86530fba1e1209ec0e301be04f40ab47d58016002400384530ee91f3e299863a8f9701ac168404b804a189c023804b0c8612542268a8e8e8304e400c402986120c1c4824025800e002400580250f1a1f3c3138a7d0f960f7c12287410f361afc3ea86250052009c5bf474180160024003897d0e8209443c247bb8f021e52012ca6f0fd21f3c3138a7d0f96128c3dd8025004627343d487ad0e6a1d345b480bd01b205442684c01878211ea537c6830cb21884023800b0012001c53782790cfa20045ff8775004a008c22980da94df1884023800b0012001c3ba86830c7a0094011800714de112c40080d917ff05040ab4a6f94de19f411482d1029204fc06c4bfd8b0e0a843264bfb8b32165c0294bf9816609825fbc53306b12fd6193832911ed2fce15782b100a5254e32b8655055e0ac44a949d78cae1954288812f13ad2fc639c873297df03fc23d4bed944a22c25f5c2ef06692fa6326879b0eaa13ea5f3c3e70d7d2f96192835497c70afc4504bc98c420a3c14a81f905752b7e14781f905291d6e109816503910c2e4c5829304422b7a16ec1910a2108561c2830a84232f2427d41398af6136c2df875b0cc204e428e875d145a25dc3bd864705ba17c209cc57b042a16fc3ad865f076600bc33082110272136c2bd85f30d421c4447983b305ce128c195475b8af6275210ac6a30ef108462df857b042a08444d0875b0be12f860a180cc92ff107420f812f12fd2f7e298803906a924262708908962f189458b4bdd86362f025edc00f002200ca2e7c4af0b9d1f5626d87d497b30f8422e41cb82c207b40e54bc7978e1e725ebc75512a126463d3899097ab1e5437e845897a71b5c3d04bd18d521b0a5e7c3df10d52f364fd8bcb936628825e4c6a70d6d2f1e3be85ee8be701cc2f949798b5225e2216c02f005610b23c1c3e10f051c960228724972b0b045ca8662978b1604322424f849e09d25e1c57f0be12f061f8844108352efe1f9848108392ef622987b097770e4423d4bb98a5a14425dbc3f107e62ca22f9c0710be5291652284ce964b01cc5924abb88962aea5dac3df08512ece387832a976315743278474975f2c2423d4bad889a2e025cfcb9f08e92eae2c6850e9753236426e88d0974f13c43144ba581d61172231c70508c52e8e2e288da9743051c04e4b9f828e11ea5cec11f011e02da5cdc11f08412e662ca865a972b2e543d34b97905a0034008800f0f092e564bb897c96572cac3ca4b9387e2107a5c8c12901c51fae1b2871b008a1fac0024b8f8706133a5c6c00f0e852e2e007878a97131e7c3a684d087d701f41f5842a970f171446c4b858886114442b4b8389c21afa5c0c31f0835020e1f5808308552dfe296851296fb1b2c34a4985924a1ada258c4b11309272625889c90b9d2dee2df888896f3196432b85ab12252dde2518b6896eb0f8c1f2869696e7111c21c4b7189d21442182c6b90d7a1a6c182869496df05cc0f04b6d87be22fa182c3e3060a101a273c3e309ce1afa5b5c4f103aa157a5b4c3df08552d9e1ef86be96cb0044006803496c715141c3854696c315f41e885ee929b196432a894d08ed2d7e1e08a809543120432c8655040e0fcc53e8aa116ba04ac029892f08f6023c5844b5d87e612045adc44d08392d66296897496af0f8c1f2869296ab111c31e4b538b8a19825a8c15509a11e5e3168796969f0fbc1f680ed11ed2d3637d873f13de09ca5a5c3df12bd2d26097848e968f258432f495f89c217144af4b458b8a22da5a1c4e111992d062e288cc967f1ea459ec2470d7d))) (q (q (ReplayFast.packedGroup 6 0x25fe02d897e929b016c4a64b7980b62de2550c05b15412c7602d8b1c936b016c4da4b1b80b62c6a007c05b001d003602d800c8023016c0084a9d80b62a722d7c05b0b5d2b9e02d8ae694ff016c53f49eb80b627aa4cbc05b132d244e02d8912928b016c4a2403b80b600ea49dc05b1275014e02d8052921f016c487490180b62402488c05b122130c6149828d028a30c247cc3e307ca23e2697c58f0ac134b602d848308fe014a695c62707ea0fdc1318183006534a6059812702522fe4313841c9a2f02cc68b4d278d66039c35e4c7f89ba31fa692c4eb09da1e2a691c05b17e6195c690c20504c92e2e02d801117152a1e02d84bb097a2a1a68fc623073e0e842104d1d80b6064416e8513073e317a68dc2c311c5346630e861f1701318e02d8c629a2f2fe41318d158406344e09782b89a23081c10282669a1f133c5a887249713054c2528b889a1b016c480855e9a1710d421f844901992e3602d8011171934260c882629a0f0f0c1fc847d12d211d4682c123198d340e04680cc9a030b3414682230d012ba60a68ae899ff2fd43594cfd8cca28bc60c4c9b8b7e326c4d041e18ac6157411181e0978708c45e14cf98aba33e42b04cfb8c3a19cc2ae4cf989e233de11081e099eb016c242848717e62b92624c05b189219525d0c12d04c12e0602d831f1702143c28987ef0742081402940e98c4a188c0a58ba081171a6434b80a101d2022a679c25904ae1e12663c143198d33c62b5888699df03fc1494ced866210d2675cceb111130d629b8c3499d7221409c888c8dbf1a7436f4ce98bb219e2673c1490139339625183df0f521e9c3d6872b0e6a25dc3a68a25142e10a43228649184e0c2408c83290b0e1c92671c2c9048e09ba670c0c500c12c9632289d393a62732524c4bd172d280e04380f0899b23f44e98046853f1ce43d38666841b29244f9411b93e61e743b68941127e1e5437e877d0f361d543cf857109ba23cc50184fd0bde17c4183816103da0f3c1068b2511ea1b9438a8b750d2e07ac1b180ef01422e9414f84cd0235337e4478cdd8b8a221a595cb2b008d336e177894a99b3091c43e4cd787260df266ac4db0af6334e1ef8cd18f761912667c14905a1333623e847502460422665c04d0929332644d857b112d331e049810898cf016c33e8c670cf12f6e02d800d17b5331626d88f292a7254c4444cc382f6067c11681b4998307641464cbf997a11f423a81230732125265ec3b9071e01ea65dc2b708fa11d4091839d092926164c28a429973055c0ac81250072037a65bc12b057532d611485e49967016c0078011001a1e32634c21b0371319e0a4893a988b0c0c1aa4c35807206e22f1c22700bf016c02f436789de0d9a2f0c05b023e014a248c5e100d6178a246c48d009e12425fac61718892f860178bf486cf0d9c63447d985ea1f6258cc3c91631282e2708a0a96df13c4633421585d208525b2c21f16dd26660b78c34908f024c5f0407580b6266202fc00f16c9017645788e916ee22f202dc05f00ba016c03a8b96905312842144075908e01d44144cb1991a289263cc01303162a6a4fbc2570c51266e0a989f6909b266c613483d8c5e0fc431445198aee242a17ec2fd06f501e605e8b7680ef1464503407580ee20f4297807900ea213250dc0b304c521360c881ba80ef01dc4268847143618ac63c4caf82de065a656c2a90cb532ae227841c9953077c2af4ca7816609924b4c3f912d1329622780b315e9328e2bd8644994325dc4f94c9f8a6629c264ec53906b1057e26f815f09f902de00a80b6993728bc3324c99949a198264bc19d02f101de03b8828985315fc34a48438f521cd45b4483593aa20b624e89cc80ef01dc42348258b1e195203bc077108614d403c807500ba20b40dd81b9030606b203bc2c300f201d403b85bf108e18b441a84a30cca1ea451689a1033e30a203bc84700ee2094225898e80ef01dc4124c098e6a302203bc45300ed3256226898e8fb30c643ec4c9385461922358c22f0d6132462c182310be1002e005830c991f0ffc31444b18e6225b4258491d88022472646c3030a1d322e4e689dd8f521e9c3958977080e0ede322830313b90eae1d583b70bdd32261bc8474990f179c2af4c8589c215122f6c5ed05c5320e17d83349903041c1494c7f8ae213f263ec1ad03651c9639283d298f71c7c1e948f38af623ca4d5c56b135531e64c7882898ef0bd41914c75820e11ea639c3e7166a305a04bc097012a18a203bc07700ea016c638c0e301c202340694c6f81661072636c35717d60d62635c33505f60bdc2ae4c698b2e0c5c2ae83c706012afe1548abe98cf077c2b14c5f84c6097c0958c5e98cb094412f8c63854a0a9c0294c6184a613b4131825f0a22144c095839f18bf081c0294c5d859a07742ef86810c3a157a62dc1dd051a08a42af4c598c420a3c14a812f03f2014a62bc03b06a5315636a87ac98a70fc4221841a98a30e840978052989f09445fc4c4d8556195a625c6590caa0ab44cb4c4992020ac432c4c478842143413245018042007c2804c458f86092434d4589808a1dcc2c44c43815a02d40854c0187e630044f6471986ca1c643684775904a003c008800d0ee931061e88c2692a716e44434007800e254a5f9c00717e52f6e0038bda92f3001c4bc4bfb800e2fea572c00715c9) (ReplayFast.packedGroup 6 0x23a264bc04f00a20ae25d7cd49175e37a40078c971bda37946c74ded89da142c6ef4d8f992e35245d78de9001e0b346be827d0cb60fcc5408475092e03fc10d8221057a0c0c6f68df3168637d429a8df711a623a446d88e10cc615a46c74df78fee223c33187a90eaa13ec4424df590f2223c33188710f521d546df4df38636014c6f8c187041137be31987fe9bdb325c5d78d7d04fa196c6a48de9001e0b346f5c2bd060636ea64bcd49175e37a464b800e9bd305340a289ec9bcf1a3431e4de18fee37844694c97992e37962788dd2992f019c5d783f3002635f46e78dca975f35245d78c9709da142c6c98ddf001e04140a684791502077c2af85290bcd377e12b82251bbb07640bc4d93859a0b3c0074c97975e095c6a48017057a0c0c19182b700a22dbc6c9814d001e01d40ec82cd1bba14e42998de3195a377c64b4de3892e2d0c43d88710cc61ea43aa84fb0fee378646d856911c137760a6800f059a3774656888a9bbf188c32d827d08f537765b78dbc9b272dbc12b82bd1b2211e423a81050512188c0078075059a05e40bd8dbb0a7214cc43d8b4310e213fc6c987511b9a236a6c9c4ff0ea225b409c8b5311ad2ebe00b80131b26188c2818323056e013c5d784749b27364c6edc5310a5a21da6ecc6630cc216fc6d24dd3845208842af4d939a920d0400b830306460adc6ea804f1ba6014400782290aba364c1694db39686125c6d984ff0ea225b4331887a9b6736cc46a4d938026042423c800f043608a4338847b0c1e0f7432a8d93033a375e29c888a9b2705ec0c18b431b26227c46988e111b636562b48dd69b272d0c3fb8d931b2a375c4344d959b2a229a6ebc2470421374e6e98dd5829a051423c4dd38026003c03a8109044211ec31381789ba3228444b81391135373e08f81089b9b25b45a94dcb868a10726a4cd491b9301ac03482d08177037c07081250175371e270851e9b8b22ac1ef88b89b870fe452f4dc191260f7c4484db7868a0ce421a4db5897611e26a4c06b04ae35246da8c01051236dc276850b0a56367a6dbcd490a6636da6dfcb01110d36de6da8c0104fa196c6a482bd060636dc6df83c116de36ea6dfcd491b6a300413e8db707e611d41bb83030cb636f615e8dbb91ce26ce46c88d111ca2d4c4d98b009b732d043304db396862e1c6d94db7980203fc1f98069002e12ec6c68369077e0d141a48a5f00a6055c20e8c71173a061c6324db59a9214a400b8d49056e36346cc4db38cc21ea43aa8db189fe23426c6c4bb0bb236326d7c68b0c1d36b62978d9e9b5336946d48dab91d2128c45e4da990f604e46d3c4a31169369647184a31171368e12082089b43238447488bd11b6234c2b484fb136628225a1c4db1685367e0d5817897db2fb445f49ab91be23644d588ac9b3b05e429881aa9a9335246cc4d9b894622ea6ccc06b00d20b626c7c9b309f5356e47088e911b62f344694d49897635246c7852d097635246c7862b04ae004c6cc8c0107e60a2413e80ff08ea18a41b483c302e219e429c8d5a9b33005c25d8d491b1e18ac15b8d8d068a365e337863c9b2b26ac4394d93919e22ac26d8a789a9336441b48d489b2311e413e865a9b1f363c28584ed0976095c03586910a6206ac0bc828908f211dc1e187d49b1f12ec6c7827d08f2300415b4d8f8a76222c0c1825704bd363623a83f306460e5c19c83ca9b170ab40294d8981fe04ac1494d87801a2e2a3a0c7410e9d36161d0855c9b07014c1b88b1a9b0309442af859115ce33be6318cee9aff050c04980d299130ffc6444d67801e359a4c2c4e1130930ce1578c329afb0fcc6008a8108f535ee3078609042e07d4295823c9af3289420383e1116535de03380690bc935d6314825304aa00da6b9c62504c511162228c6e9ae311145c980b3083a0e7454e8bf31adf06341334b9381662e4a59dc0eb167535b65e9827499db11046764d6b8436183a6b4c35b08b1359e00680110f111b7636e86b29acb0de40f04d63802200340078790837306e40db81fd047d358608e8156933b26742694d5f84aa094c3c44d5d815e098221ec2a9195a09840578996886f10dc21e4d5b80d601a4029810b06ee17fc12085ad041117fe30285ff041135665448c5302560e7c0294d559aaa11da6abc3f313da355623a80ff06e2014a6a9c62d0886296a571c2ab15c535464f585a51aa1327e2268c9e9aa3195c32a848917e507960fc81e48d4b17143528a0496632cc445a4d4f8306097a6a5c6590caa16962d28bf283b7076c0074bd797ae1ea2590cd4b055e0ac45904d4b8c4e09946a5841312f2196a6a6c293028a042a6a5c627016a09926a4c65b1a8f0ab46a2c2ab00a5350e32c8655055a25e2485c35d12152c86311805312f22c824f0c06913c1350665188b89a7f27cc45e4d3d8d0a312a087c5b91171026e227841b063610742f0809b06221e14058810f02122c244a6806900ce11d454084f1120207542af888b0d121a0c2f34d3b8f4e34e637c8aa49a6f074c146409b8136314269ac67b0cfa088c1e4800c99ef0a2467b4d338baa175c0064d3189de13c43a14c51814e32aa02dc05b18a1316602d8c5898bf016c62f4c6580b6319262bc05b18ad312e02d8c4a98c3016c630400780b6001a5f9c05b17e525e602d897897f7016c5fd4ae580b62b924ebc05b13ad)) (q (ReplayFast.packedGroup 6 0x213a711c5d30abd370e25b8dc294fb094453e4e218132252c70fc53110ed38766e981d70abe158c1bb85e69c3701942f34e19850a09e41044e1783a61e2a70ac4670aba0f242f34e13940e224a6f4c3ff1bd1383e314881504aa01826f4c01506f237a26dcc62104a609545894daf915e289445e4d979112295c44349d98e5627626c8c12d025e0992616c2290cf10b6e16d850b0a0614c46164cfb82f2018a616cbb910ed19d61e4801085b719d404c82db08ce36440a682d085b70b6c1694ba991a2136c616495d83aa003c278895c85b7026433a8db9062210641a4834505b62ea467d862b0a72365c696848307e62dac6d780610fa2219a6d7c15705a2038c6e98d9100c60344312846f013933ee696848107e61a4467d82290ce60b440a2847d0aaa222c3f6881500c133ee5b586790c3a188467d8dd308de0b446678d6b813a01825d4c0990cea0d041a48345073a174c477832308321204696853717520b44667813f01b6213a5d4c5370ba6088410d8dd30c1e13c403187d117510b6e19c83f905b618bc25b834508690b6e33a80991ad605342338d9105b535ae1fc867506720d1421a84370c3a05246e982da92b308a46b546758cea0b4a33bc437198e11f233ac09912b2120420a83031b5e19c433a8341168618f433b8671150e086c3078c2c9b5f25641f98dd51b5e0b42701cb43185937fe6fd86a7160137a615a847c9bab01a40a28a8108f936be04c895906820d24696848307e601ac0338229044a086c540847d021228fc336862b0c1e14ec445818d036530b646888e511e6237a4acc099073a0adc4a58c77002a0ffc15a895908fa0b4c1ff8017002a19c433a865704b72fcc12d4bbb8eb21aa44ecc8ad144a22ea4acc099068a252c1a082b7057a0c0c4ac8dd5029a27640088dbb096a14cc6168e0293b3125c15e8daf0a6614e443d8b43177623844ec8dec9b5f239410d8229057a2ebc6d787f69bab02646dcc2b71296005415a83ff08f930b66f08bae9777378415e8baf968619143cd87950eaa25b46a484fb1b71256600a82b507fe11f40a686710cee12dc33a84bb0022086c307863d13550ad609181450211026604c89590a06374c15a8baf1c1e0534705852d06261e2a53ecc6304c9256615a8dd507e6256432d82ab055a09f45dd805292b330b46ea8de9056a383c4ac8e0b175e0c443a787890f1a29f40328b8a985b37546f482b51c1e25647058099175e19dc4778c2c92b3383c6ea8de907e60ad404c8baf00d60b346e98dff0c3a0d1419c8c51083a340c4ac84ca9c1f2ebc04c82b5123a32246164dd78ce618a26eac2b501322ebc15b8dd518ea375c6ff8e0f0cee0f2400880650f16384629985e69c1f15742b08623051211ea6ffc22911de018a6ebc47508f2188c1448562963300343c542b581320ad42818dd3175e375c58c852d029a0034008878a9baf026415a85031ba62ebc644852d0fc21e2c57dc40115f600323f0c14500c2100423b42b5975e02643f08de9056a0b426e5c3f308ee373c6e542b5975e02643f08de907e608a46c888ef06e2018c1a2841d1b9e27b415a82d29b1f23444738d8f11c90ad6056821b044219c432a82b51bae06623f0c2b71baa36443f089f108ea2c641e48c7700a233e23f0c2b70fc2004423d83230c4601440f04d9184522c9c67c42d78a5e1d0a04cc2d70a5a0262517ca2f16a502665d782d70a1602646ff8d909c1b2474704cdb308e936467048d9105b137fe0358221043637d45408c7508f6018c13e80ff062e37fa705c00d078231d62008c749c130b3454382cd1b2224746d98db51715290612a8a409c0f2f44512409981320b4a15ac0ad01560ad46ffc20900a51f2e054809c81330b5c29687cb0cea0b5c2818d9109762a045d78df70c5211ec04c82d10626018a6fbc3ff08021e2a6c8c069150237523e5cbaf0f960ffc2008df500c20b423e5c47708ea05143e58a808e07063412f42d785ae36445d78d7d020e36cc1438de90e060b6418880629bd71714333470387e611d41668db50cea00443814db395020bc40324d9185ae35f40a28dcf07e6372a5d4c6050a6e066415a820885af0b5c15b8db31b2219543388ba91baa0b626d9cba905ae2ebc15e83031bee37ac6ff8db3056e247423a83ff1c0b1e343a087889bff2ebc5d485331bd737ac6fbc2b71baa36d40068b8b0a722e325d4c2d7056e2ebc15e82cd0442086c6fa847b08ea041c13e80ff00c6196c181830f00a608240bd8ba913f236ce29c8de293f3125c4fc4ba98a6614dc6d949f9975227e23c3c6330c510b5e15b8dd5175e37dc3c382d7056e37546da87e11bfe11e23c3c2b71baa0b5c15b8db506061f843c34db5897611d44f8c3ff080201923c3cdb508f600440068cb307ba1e3c3c3874f13e22c023f0c011001a1f841914e0391a6236c26e8da09bef0adc5d78df508ea37dc6ff82d29c0330dc32d49f991ce198c3d4875511a223644fc88de9bff19c432a4df7856e2ebc6fa84751bee37fa6e7c08f1b9d37fe15b8df508ea0b4c1a28671096e19d431e8df89bfb13ec10886a71b8237ee3ce80469bf30c0c4d54df38ea637ca4d5c8ad11ca22ec1ef89aa9bef086c11483410c1e19c41694df587fe10040314df392ee37b43fb86449bdb234c46d89f911c137963fb86469b1f04e446f4d49960e) (ReplayFast.packedGroup 6 0x1e746f2887894db0944146816f04bd18163c7874f00321e343c884db0af629b451241a79bee026c04c8a69034e1812500c28d052e27e646888d90e83239436cca011601181663a878b195a2dbc1818e54834f37dc04c809b14d20c0c63a81a70f162dbc5a18339068209446c686d91b862e2c23a84ff02f61d0430e860489ff23445dd84fe8e83003c2ed82511bba0864307866b0c51069e6fb809b195a0ce404c8a6918ea0944181853b0f162dbc6f08e57092226ac1fc8475173e125c25a8d5b0e8207640d3822b051a08b4473829705b62aa44fc4e579b8637e272ac8e713670b0c4d94aa99552346a6fbc52d1ca937766ee800e9717187c6fb8819097611c44998b8a9cab026c04c8a6918ea3312708cb6f00ca33ee2ae8e3b0bcd33162858251063a318c53e828d1316385c2f04a6984a20e4415b8c630a160a344c58a7d020e17840eb81d31b65026e04d8a690a72219a534ccc51cae29a404d865b05622fcc1c88e55055e19543448bb90a7233ec3c38e191cb235ca67dc53910f6188c1ee83f91c222d0c7318cfb0f521afc12388689cc7128c436481d80d6207271fc3f31c321072708c5331c76396c2ae81e10ac6100470880691c7d398631082629cbf0fcc70c8d7d150239760348dce9cb738ec2f18a349773331404d86831542195432b894b1226080c2818bb8998b026c29c8879013614e472b8533060621d466288709cb305c43e34a7987be29e272bc52d01353956313847b173e298a729c89d13d327a44be4c118c920a7443e4a998c92191454c856b12fa226a5d7cbaf0b8a3042727c4791c9e0422728c8b7144a22a2727c40108e933ee4f38cfb1131393666384769c97024c0194cf199e2222271ccd9b11cd2db65b688b09c2738e432f4cfb9442226a608c8fd1c25178e1bb8c1083b7076c2f14c0f86ee303a2f1c55f0bc633ec2f34e4988ee11ec25d8a809c8f03e402946d9897a01a404c88190c3e1b6423b83911502174c6fd4e45801a03f4721ce3100a538ce1238a289b2b189c58f8df48137387c72180671c66026c31183f3056e36542b18999080201840b98a690692196c52d853b187206ca36ec6dd02fd390e04d83f30646014402782b70802188c7198a691b2a15742b18e3f03c1365604d83dd14b60c0c5a1889d11a223646ca88de81b7091c39c409b9c6629a452d86550d1e38cc53480db173e0adc1a28bbf00d22a041b8865b17e612f423b809b1739036e7198a69068a0d2406d865b06362fcc4454e41811a00ca06dca6906460adc027847b1c32331c0ab80db10c138fe08481db079211e271ec8a71c5b38b44574e3b8aba088c2b14e398b7e279c44d4741801a32cc00787411acd34d63488d349c6f06040bc4e35913e23f44744e3394b60c0c5d44e318bbe07442af4e2f82060182716c139115538ae1e18a809c5307e41324e2589e2076c2af4d9f84a6061c6cf4e2189e207542b14dfb81f2040c6fd80529c3311d46dd847a9bf72dac0304dd59b9e09925d7c8b7175e267a6ddc1471b9d3526331865f0b8a2eba478c8d511ba23a46a488f113e52ebe160889894d312044a54a3f801a04224ddc069150118162798177001e05d42ed867b0c0a08aa4c8c57116021a9c6fd889c8bf719ac51f409993220c4c04c42db8b7e171446b409985b6264433a83ff12b20bd417885fb01320e7418185330a720ffc4dd8baf057a36ec6f08a689b770aac16c86571b7a06643c34baf857a244c02980ff1bc611f24ddc3ff1baa18ac6dd49918bf62ebc4c88099073a17ec29982db057a0ce419183f3090234b41a0853903ae386470e862509e226ec233846f1aa60a4c14b887910f629346ec49bb8ac208a470883c91376019270cc2cd059e1dfc701c00d171926462fd8991175f140c2858bb8932302641ce85fb0a660b6c181832307e6120469685391bc22ebc4c8887906b61914466cb430f361e743aa876d09f6233458588ce9baf09446318260975f378415e8a69975e21e24c8c2cd0c5609044c8819914d218a20ccc2510331264670c862909e6074c6c98209097609f423e45fb8bf60c4c4c84dbd8442086c104499185b617ec33a8311132119d617a82f107fe158c6e988ef051211f40a68674932302641a28a5b0bf60bbc16d8303132236f448982ab0d1e195a6decdc313f72eec46888d913f6237a4c8c2db0bf60ffc4ac834114b60bd417782f1057a0c0c6f08dbd1bae2d0c5d78df311c226444744dd787fe11f414382cd0022375c1e54dbd9b7a375616684bb002136ee23e82870c5135ae0eb856294b714dc43b495d879600422fdce21063e0264710895d0bf614dc20c834505b60c0c19c84811a5a120c1f982bd1b763874278861d0c4a296c6ea82d9029204146b54dd5857a36ec0338229164e018c0ab846f013a2bd40684a5b9a5a38941148b2708ce296a2fdce21063e17ea4acc14d1ba917ee29d8e21063e02641ce8341067225747108d2d090210641f9834505b61a2c4ac8e031c4a18c416c8149020a05346ea8e270c5217ec0ccc2570331389e31284f11ad517ee0eb86290abe17ec70c4e2585b205240a684369c0734b41288c6314fa07dc0c382931633041c3c5495d9c420c7c04c8e2105b6120c16781571a5a120420c834506060ce41a48341059e0b347128e0312ba2c643bfc4bb0bba1dfa712c53701c6)))) (q (q (ReplayFast.packedGroup 6 0x125c56f8983048a21ec435886d07be257c443460f8a16069c00c8497073a264440e89d9064631dc29c8e150c1d276600c8d2d0622233600c8469013223324c8c52d034d233604d830f15be0964408450b8a66069e466850b096e069c52d83030626076e24b81db11cd142e2858a5b119a0c0c4fd8313034d24ae155892a919b069c17a801908ce0c0c4778c0f1c7616dc46680110a1626424d9c80d0cad264625e849711ce197c4ec87a88a170c440d3c0190132026c1ce846918b211940d3832313fa096412b878a834f0e742348c59068a1194696830f15be09640d3430f84ae074c14a41a780c62a1c49e4019803200541ff82f105ea069c285830f08e9178e2288c6e8a17196c32a847b173e1e1c1408c36861f142c00c82f105ea05d40d383ff002e0054181830f0bc6392425e84b71c322c2461b804d06260c4429c819716863784438886704ca09146fe8878919b12d425c8010861f006417883ff08f603fc5cf850b05ea05d40d380990bc612ec25b8011062214e418746d984a218a2187c3131bc20c0c1878053168621c45c581cf09f60a5c14687590ea609440cc86a90ef2082411688890be216e472845e380320bc428582f502ea069c29c84970db20c0c2f146d98a5e183e43d8adb0f4e25dc43c83131bc219122f1c87b1bc621c443c81391a35142e29981a780320bc41ff81a708e9140e61b8dd4834f006417883ff002a069c281847b173e3802281c01905e20bd40ba81a706060c4c46888e5132223620edc8d911a2237c2b481da89ff196c18a8d44834f0064187801905e20ffc23d80ff1442006417882f502ea069c25b84ff062237e227fc01907fe0bc423d80ff05ea05d40d384b7173e12ec008834109fd0a0e14185fe89ff0c4c17a830316860c4427f817b061e176c02981cf046e183c104866b050218a216bcc6305190a0e0cc828c83b7236446888df17962a4a0d3c1a71b1e0c4c00c41a78d16069a0d7c1cf035e08220d3c01905e20ffc23d8b9f01fe02640d38251061e014c631828d039e07d40ce8010834f006417882f502ea0c4c18189b3111d06761dd83c90c1d05d61ff8b9f0bc638ec00840198a16067404d83030032076c14b817508ea11dc7068ac9125a0d6c54082830556080c299806b034e378429c88cd10f1069e2818dac82eb076c00c850b033a026c04c849716be31d423d8b9f01fe0a0414181a70556195434186330c6e1a243c389fd09b224f40ba849105ae12d4007822b0a72090a16bc2ab00a60c6c29c887b05b621c4435886d07be197c3d48735145a1afc5b4826d1831069e04d81db033a00645af847b05022e7c28581a705ae1b6431584bb001e27f43c28b431bc20a5c1818539155127f628186288f0b18ac3438a908db3142c0ed8019052e125c1818df70a5a2d0c36c82db0cbe1ea43d3875512ee37946f642d796be31d43c241db8032142c0ce809b034e026432d81db1c1a2b2412b8d3683b72d7c63a8b9f03b612ec3c282571982003a0edcb5f173e125c181853303b6095c14681d9001e12d42968de116863684583864483b72d7c63a8e0518ea0b5a00cc50b033a026c04c8e170032247423a84771aaa27f449681050506080c0ed862b0cfa1a042aa878683b714cc1bb8a6509e2076a532c53306ee018c2f3855f0a06381200cce170a16067404d80991bba006415682ab0caa014c34186330c6e0e4463a893d9626204200cc099013637746fb8e17052e142c181893d1ab600643c6852d0e9e136c2bd8be8927b026404d8ddd127a395c49e8099013637740ce81a7078211cc53282b7068a1074643812b179218a270bc09b034e0264560865b1c2e24743c24e178132026c56081a71c2e356c3c24e558516158a70bcdf70132026c5608e171caa395e63a8e049cab11cc14782591c09385e6fb809901362b040ce81a70a06178c72d8473051e0a4412c81dd00c22e5a6fbc5330a1537765b7847306412996312847314c92b0612b8ac0990f096413f8063190d363614185628643095c1904d5b897a09640838c031c1533162e288728db3235446e86d911d12c1e3cd87950eaa25b45838adb85b6197a466c8cd1bc92b2623a8477072203fc0294a6d85b62552534c2590f1528864c0805293fb067404d8d5513030aac32d4767944216ec4c0419d8136069c1f98401127a0adc0ce8b6f0f09067649e83f3064601440d3850b0a72067429983f90c4e188c3b389fd10f6221c43882db14da067c0bc8e63037a197c3d3876914d129b673186a493fb10043c247678a160fcc49e85390a660c8c028804f0136069c04c830313fa2d0c1f983f90c4e187c6f082bb10e20a3414784fb037a11c43a887590d021d9c35485b71ca229a64a08888927b14b428546058ad624f456d41af835e08aa285c1a711150c860ef8294834f026c04c8251034e0c841ce84191a5a318c5648a7c86430d140d383f3083a026c3028cad013202b405a832104a20c6c2858c6300a618ac146862903a6075c279450b84a20c6c2998c6300a634dc70243218a160c846324605868a069c1f9841d015a02d404d80990636094463180531c2e0a320d3c09b0132069c1ce894b18c614b44c581071989069e1a2809b013229a463a8cad060637dc19c81a70a6614e45368e051b861812536cb6f14da0a5c5c5cb431bc22aa643884fb0d4e) (q (ReplayFast.packedGroup 6 0x38a6dcc44900720fe4242891317e6063412f862504aa094c6dc860f065e30aa67accf51891399e0c680529ccb1e946794d119a2234b2731c1df02f1396670f8a5b1b1d049e092812704c12ade3108ab71b71395e429897d10c5394e45c8139117939462278c6e9c0f22c445f8b6d1c0d39262c88da282e3065c0b8816f1b41385e5738dae9c1707744fe4e0184ae0a4a6fec221051d37e604f8a169bef073c14649eb890227ac4128655132e29fc0908d7d14dd37ce57385d7164d37c651582590c5137b63ad89f49bcb244c23384691bb9378e63a878e9bbb0aac0eb8d6b0c4a0a4a6edc9e710f937560d28c188e3f164c38f4dbf87e6106a0ccc2a5031a06626d8c06506f936be27885f91b5e003a6b2c01709de35926d7c5d71c4936b60c081d5041136a627783790f49368e1b88b6e99cf0dc409680529033096440c8ce70019368667783710ac5362e5d080529ab703fc23e4cef84a233bc029471f854a08ec0eb818d0411134e38f84d29aaf0fe40838259103225ec14a8d458972077400649b589e2095c4da4d3784b22062269c8f507a6054c2694cf39a5a355a674c1d51be123ee277837911f5332e2c8837107b20c6c23f83a299830ea428e4c7798ee2b8c6c54caf97e6196a643c71d07a53206631825118ef0a3c14680ff17d11ede27787b698bb129c25488f519261a625f4c1d700a52f2e017802d0a412f264898d5497770dc41d14a33860628cc00c4bb983ee32ba5c5c0ad14dd2c6658c819312262e6258cc2030b2a13a40c58bf306e20782584c9130cb52c1e47e889a95931db43d54aa988fa048c5fd4a99889e23b61f988ec87570eac1d9877b145a282a19ec43f067a10e2486c3f3016a2432283c507003129e6331865f0b7e346a534c2c311cd299669689ec9443382c48e42f585ea36d2500c4bb19d10c3e27482031c3a0c3c5cc49fd84b232024ecccad0326244a4d9c55f1ba6179a4c8c379060215741e38cfa92bb2dbc0ef817906ee157c11385e6927b2754330490d9a5a1082120c251020e090448e48fb865e0c02478ce41083d23361ff847708ea03fc1b680529033041c48e8adf051e11f4696812f07261252307c8fb00c9069e00c8514832b1e4c0d381948bff189c14a40258bae00922fcc3770baa1572248c25107e6004c083891d015a090423f819314f90d0656f8d2c8647080c69642f586e60192141c0511995090623e839318c6079e4c582930442078a0d7c69b0dcd069e1018290813713ac276803281330ffc008810508f900660d380990c1e06bc486860f035e069c04d8019073a376c19183ff0eb214e429982b708fa121c4898017002a31dc18181e7021201a40338cfb0481079e0d3809b00320e746ed832307fe06bc3ac860f0a720adc4898c7706060aac6b5865716861e1c122886b119a21b20d7c09b1bb60adc00c839d06460ffc0d3860f08fa244c2438017002a0d241a28c7706720c0c0d78dc303ce04240338a5b0a7627ec48381f503ee31f20f3c2ab1ad628444fd41af8136376c15b8019073a0c8c1ff81a70c1e11f42438015068a31dc19c8303035e19dc084806903ce33ec4fd41e78136376c15b8019073a0c8c1ff81a70c1e11f400a8487035e04240338339068a19dc4898c7703ce241c0fc89b283cf0c8c00b83031686079c5dd888b000e2fcc2ff817b1b6106be04d8ddb056e00641ce832307fe069c307847d12260d0463b833901320aac6b58105050614ec24883cb002208d40d742838136376c15b8019073a0c8c1ff81a70c1e11f4082891305560d0419c80990a6e195c2fc82f505051d663168db68c1f026c6ed8019073a0c8c1ff81a71975142e1608be288cb394c473425b80c617920ccc25104bd026e04d89d904b6069c00c839d0c1e0ce404d80990c562cdc40c84811a5a10641f9830305ae0d04188853908ca041c2858de103321e1c27981d3051a0a5c43c864d0f361d546df88708333066412b82810516018c6d1450b820a041c62e877f171911966798ade81371194188809a88cb096c0d380190c1e0ce46a9850b090202641818465168623c46f985390f4e36a456d44659a5a11940eb89068c1f14b412d450b8a66096a16bca7d04a207dc16b4465890234b4187862509e22b7c0838e04861f35ac0eb846f06ee0c3c56f8c8705210bd60e7895c84b70c4400c8481063e34b41f981a701320c0c04d825b05ea041c3c5825703a6280217ac47d061e2b7c12c8db284b734b40eb825b0c4a13c458c8ade84b734b42b1846f061e29a456f41a7834e00642338497073a0c0c285825b096e12d417a852d0a7231dc67d887b10ea2d0c43889cd0f521d5427d856910e50bd612d84b7034e18b400c846908ca026420a8d2d0622026c56f830f04b224f212dc1a7003211941ce860f0c561d6448986830cae0aac5dc8015002e0bd412d48cd944a0f7c5e847598c1e12f425d8099034e142c00c846908ce0e7418188cd092a04bc4c88c77064614e40088e3b10e22d0c6f084fb0eb21a9c354879d13fa2a646d749fd90e237845a184fb0d4e1e7414782511b2e21e2466c60f003234b404c8469119a27661888bb8919b2b7c128831119e5183e28581a7003211a41ce80990606183c4898481119a207400b82f5132214e470a89d90483079c120886717e608240bd8b4310e221ac53c886c93b3) (ReplayFast.packedGroup 6 0x3474747a58f4a23523edc86910e207a443588750af6011c3cd886d09b60f7c59e47a589b6238c45888bf0af6091c669476f8f4a19747298e2d02721f6c4208da50edd1e966d38b948edf33944f3453b979e21b2235cb45117d0b7e5a088d484b722a42e288b083d314cc044408b848e136c1ef86b70c3608444928309060e147428f8ac706520694493808b11e906062d48e6882e724a46c3409388ea341423e40899c3e0b7c52d853b113a237c70c8455011235dc3d280930c46189c200825b02e6333c44541738c4e187c31189130ede060433e8d9505a1024e70c8a5b0112237c44e88d111b215a416f8d7709b605cc23b84751b960d6c1e188ad16161dac04981b3848e3af20b9ce1914b6022422a88df113a1e9446888d90ad20b7c6bb85b709b612044898485090e22b40f48a1313f5022616f8a5b0a7638642ef8089126a188c31383ff08021e2c235888b030636e4480825f003232bc61c83711776158c1a68173036511ae489846b0b3a388249ac08905be38642ef85dd1b0e234426d889d111633d433488150a9e1204489864f115a3ac400c837911f6241c12382bf08fa3af40de80e50df609da2a7cc891c5e11da16fc8d114b6237c2a788d90b72227426d853b05be188c1ee862707fe10043c5888b0306091c39c86b70eba1db428f893512811dbe48986530302097c44542df94b6227446f854f057e234446c85690b72293c23b847501ca0d6c585876f0ed21b5c3bc85f1048e0b7c13a4a4f9c32115452d88df113a14ec2a787a511a223642b485b909b61204489888b115a07a4157818d14ce27ee12388bb13f63af41ef83090ed61dec3c08985161625042f7875107521f740e386e112a127e63178dc915691e9646888d90ad216e426d88e5008e0a74527879b0f3a27e430282310eaa1df43b681c7131217bc5858389074e1f74370c71b0dc205fa2a7ca5b0a7602242a786230c4e0ffc20087a50f16222c75c81831b7224022a7ce19156211d41b8808908ee23fc6448a5b0a7625342a78ba91202194407e878b1116047c129818304c92ea66fd8ead1b0d153e44e8e1901120afc12380e519123adc45688d109b61874278854f0d021f8432d82971cea3af437d82749563022452d888b1c3214ec5588c6a85d72cf43cd41af848e0a7402382bf1ad902264688a5b11be23942bd864517521e6c3ca86f711ca234446f87551312227429e84db053a08bc40b87df048e0afc13a82730d7e05840e582eb011206ba75ecb67117508be11785c3149d3ace2d581890a293a0e1e1837c999f060c759425b88020ffc4f8825a812718bc0494a139a0e284a049c33d198e024c0278d0b065e0df2533c9130c5e1aec55a8e830c9e333a509c62f067a284c2248a6701993a0e3178e8315690426034801506e6042423e4b99973211dc75dc2030242014a727c3711c9d3ac670785551d61032e19e8ebb01962f6a75dc8fb00660cf275cccaf06e215726dec4db11091e96311891308d61e92635ccf51c32244c3278653031a00645b58dbd00d231ac3db806104aa097a6dec18d199e1a046dbc62104bd333e6de82d0956333d43178db711f60cf455a8815199e00cc12a8093156211dc23e854f1226194c0c68dbc9d6f0fcc24084771b96322423a80f906e224046fd4eb5992e0df2759c5031b2a11e41e185e49d6311f47108e2e95f3177457c4d07878e341a757c32f1a1535960498a6708fa0e4c23b4aa999120a0c1bc8c8915523592756ce251c8a018a585c4e116153aae1bb87a49d53255c60c4ea7864e249a15cc90f03f20ae2752c57b008d33263228649053a332206dcdc501b536161b88d8494270cf46e18cc7065e284a751c62f19d93a8602783a11c9d3a7e34289ea9d3b0b3c0308d37880234da74dc4e90bf128fe09d811d147d3a6648985a718993a5e54c88609d2b061c12f4e6586ee3992749cae70bf13a463178ab499ff0c9c67f4e8f801e00443a74e8d9a7a244c2d382ab14210d0623483409d17247414182409d1337c46854e8780d201ac2ec82d10cfd3a1651f801114253a0e25b81490c5e0cf2740c2cd136a018a6e5cdcb07e611dc6e7842082eb13bc1bc817494d7188c0838a6b13f92436026890c9cff188413047b787fe1eda73ec4d51a1d39ee063803299ef19c467b847c995702c4655420f924a1df42e18c19041e17c273cc9070f1138660ed88e694df386453741db9c3e23440ed888a9cef240424389110cb124d60de89349ceb0fe423b833d012630da739ccbd00f60ef42ae4e7183ae27f2737c4851a8e195a116c56915b61a943b387a9033e08b43aa8a77036539b610f8173035939ae08380649cd3121432a4cab87e632aa72cc3711a8d366e4b68a789837240432d4ab398361ea211ac59d00da08d468685630786179a0edc8611c3e296c29d803911be16fc26d8e591cd223642b481db1b360aa444e88fd0f521eac3aa8a2d0efa2aca6cdc68f0cb1076e52d8e1f0a76396473488d90902121448988ad03b62fcc0c68d9b1176097c1ef824512bd39a63478cf495e703fc5798cee9b730ac412f43398672196a33bc251055232b419cc261015e24020edce5914b61a3c67a83f91c3e14ec01c84491cd2121448984871b7206341818339056e31940ed86769cd333d41fc894d0caa196425c8aa305522fcc0ab892f1c32))) (q (q (ReplayFast.packedGroup 6 0x2f3c32a861d122618e40ff82030c260cfc54642278f321a24608822710cd30463448bf7929a187c31d4227890e244c4cb823b0cae182c57b82030bd2089c0da4bd381c2022431586830c752f3e0c0859f13ad074636580f28137024c6b28a8106fa026c5e740e183a22b440704bcf872a143a513ca27149d2ebe0c58c608a37146c1374b658322347428983131abd180e301885c93872264301c4a312bd0746070808903a22d945d7860310c621e43468ad68c07218c43c819115ae00e45de81bb0c06270a5d7c1d101c218ac5c6cbbd10c52d960e8888c8eff2d945c6897d0efe163416e886c96cb13a45b24b8d92fa1e6c3bf872b0b1a32c2554c6bf09c221ca518ce3b1332158a0e8c0e1011207445548b45146222845c1c8930946370441787c5139a2c943d487a70f5a2774395873512ee1d342748a2508521924613889907120ca4150856b1a1d28c604480e103a22aa45c184530c7e190430e861f0c421a3451880e5053a25f43cd87950efe1cac37b858d0a1e0c0c5528bec946328c423b4b8383a218da5b2c97d0eff091c3bf4b4590aa114c31f861d0c4234744354aa983a22d144338aa90d1a2b5c31b4b459126228459ec7a318212aa60e880e10112219c5a2845300722b5c31f861d0c3e2cf42c68aa91d36144419a818f06ae17f4303855f16ca30d259eccd918221dfe3cd879512da2ebc5b68b8311b918de42b863710c916ce5de885283a318ac07087b101c218ac0e8808908a621442d986230c4e10041ff8c791a3a1d0a2d9c089045632fc2d984e915522f3c3148d7504aa1dfc018803500c606e45c645b3845602245e98c2b167a189412a8a63009e013409185b317ee11d2615c47708fa0a0c1c984951a2616cc09682610c4a09545fbcdb30a1d2f4e0348d770d0205144ac847708fa0a0c1c985b306fa13ac2874bd1977a21525e7c4e91552383a5e3c2b7069e0bdc1df833497770c941e6834e8f4b184c30885930bd103863d280e10c56022431f8ba988a6218a3d2c0e10c56022431f87a516cf114c42d47a581c218ac044863f08a61e944294a3188fa0a0c1c98d13174212523d2c0e1011228c412387a510aa33243cd84db0d7e0f7c42b4a318c5628c259fc3df11011e9607081d18d0e18ac044863a81c3038434680890c7618b43d2889f115e234c0e88e35117a136c1238b670f511e96070868d011218ec31680e11ba21dbc3d24ab1888e211c21c40e19562038259ecaa104c2098c64b8eba9563022455e40e181c2227c45788d311d222f46d584db07be2a6659f89e681c303842f5808915322ac431f47218e420f4a54ccab50c3e11dc0728b3d17521f144178a9911252ea614e897d17a62a9259ec2eb11412a86047811f01710386070862d011218fc22380e0949f091430c819b92460982070c5eb01c22ad45508b3d05d503862f58ab1149e0a0c044863f0c3e32ec070886700722fdc1aa83d70c0e0cd40dd801703350386310861f0c3a0a0c68980891cfe097c096849507420e4c1cc809308fa373c03480670276266407085630bd218340d8823c95632ad45588aa0968b21945a0c8810c6e223255acab51121293e04485eb149d2ac617584531679293e31d862d149e2ac41758ad716790bae17588e8967b218c5ca84a310ad2ad645788b10c6e228a550c7c5105e2a844494a4f949e2ac63e2882f11262244550c8a1113e2a6644b8a6799ca273a527c879149e0bae46a8b6d12fa136c1754a4f90da18de2518b9483530e841cc8612811302240d480cb07e62a842408637083a27b420d811f0032240472f40cb811214e4065886683d322142b48886819706a404480cb0d061e6467a81e8942712144898bf3040a195a065c0890a5a032a4a3cb7903022fca065c0890a72032c433433d97a2101a065c0890a7202240d48799019621d44a3862d07f20cf42238093086a0bdc1df837d009e121472640cb811206a43cc80cb10ea251e434853b90f621c429d85bf11fa136c59f47998d1230cc4898d4a8b4b169432c44c781ca34e20d4c0890a7206a215ac331065e0df404941d191c216fc474406d8f3207440368c7c84870e842da41a990ce022429681a8845713b426341a9811214e40d441e98c56284a0d4c22b07e6101404481e908aa11340d4862b0486293c2d68019121a2a6420d841f007611fc0568947052e0ad44f48def1427284c59b42b5821201ec1a88c8305ee18a423e82b514c635dc34049479bc22d0c43c864b0f361e74516877d0eda21cc43a887111e6290c58585b916c20ba41d78215128e0d8a527c62b07e62054527801906360c442da8207040a29043a14a4f8c560fcc40a844d1532106c20f803b08fe02b44f48de90f6e1a0419285b710f221c44d38957199127a601b8065185506a60f4887b10e206a443c47db85b616e446e422b811214b4115475981a20272169c5bf099908ae1158539011108ae43c87db048607a46e8822b119e23542df824313d22352121c0890a720fe4044862d088e0cf452f8ab701260cc41978c670c52090c2788eb51bdd090e72087c68457022429c81e910f606a609c887481970fe4044862d088e10d41978331156e0cf43ac88150c52024c06581a91c8215542ad82d30456090c0fec1fd03fe0992509c6791b9232d24fdcbc70c891f6e044853910f2022429c87da926b) (ReplayFast.packedGroup 6 0x225c2938b8281371ea439a8b76808f2d14023809b00da08fc44088bf117221b41008141045908fe11f806d168a011c04d876f0c6e125c29d852d10f629e43d4873516ee02f44278453177a2ebc30e8ab9014a02bc4b58810957339fc06e82b117fd25ae4bc8ab88a7708fc0368b45008e026c24b853b12d508fe0368b45008e026c3b78c8d040301b440e852d03222ebc0d681b5187208fc12f82010c4a0b72646c06d168a011c04d849712d62cd60a0822d10c925ae471896b14f11dbe1ef8497111e336459a8dda8c6f011c04d806d0d1a18dc0a0845310f61904296876f10f1026e315809b0d062b4c4d1884e97531ccc3ae8b69124e242204dc62b0135289e3948977144e1ce204dc09b10f22ea44c7409b991a026c4364c8d8136142e4c782eb88a6215a04dc3df048e1e043ca897c808f01b424b87cf008e1e6444788811bb60f7c04d4047892e18dc299814108a618fc30e88790a160bac1238cb107be1afc3c0879b0f521c9c023866317da159c64688d485d732c41ef84f515320baa31bc63710c52d065a0888e8f9f1a1c31587ce968b01b443f8d4f156a1e646ac88a70a5a2d126acc8b1115613d4116814110d5353e31588551a7321ac691c453131d344e07e81309a1f14d4320409b81361ea2682c5950bbe374c33d4ced8c562f421e2c00d002233b20a0c453007214e41e284cb029605045664ced801e1e3a66dc4e90b1a374a5e7c6890a4e2f3a667c689152932fe299845314e132d6297864099632e5445f43e987d20c9c5144cab99121e2c200854e992f0d5c66d835898fb007473e4c798cba37624e4c103139131ae2ce8ddc985713bc6154b9987c211823edc5eb0fb52c0e02d8b9895e72bcc0294819820e206257cc61d1b3d27a601889e893932be4722450186522722013c5011605007e00f802683cf09440f3443d84a210f2630c0511a450c2e128830a98a31a14743460f93e2183a16bc05105ad30ee20c8e5e8fc305343f04c2b8c46389a60fc3f11ae12ade3138ab69823120c6554bf7809a37ca5f2c5df1d0123ee1ff88fa97a737a46444bc784a6353a5ccc2071ab12dfe1fb8c5096e30fc46764b1d89e22c72285c2710a152cfe2768eb2960f12046df47dd870a1f72576c2f11875016e103805a83431a6434a88f503421a4a558c59516e1235e25280488343170c0d0851e8c0704d407942b5858a2dfa113c5c9034a371a08ec23305c503862c68e9a8137336435f406d81122af404d822717a60384044806d19ea08d408e845312ea18fc48986530c9e18743108e7f04be02940fb8187120e157c0318e1a823b0224070809b00da08d408e822710be214c116c85510ae16fc15a406d97a6038404d8227011221440368866823b0224070809b023a08d467a822717a608b422989750c7e244c329864f0c42098412f80a503ee061c73c423589d2165458c8510845b2f4c432411d97a6038404d82270112219c432806d88a618fc30e861f00da16542878511063a063c4898b9880db114c31f861d00722b5c4ba8485090e244c329864f046a36b4739806d06b20adc2b1409b8112180c55d8227011203845e98603023a08b416d809b11ae2ac45de861d0c42347443488fd0f4e1da45de861d0c3e188423a8d1d06b621cc5858567154e32ba558c089044e180c04d897588a618fc30f8475197a2f1a46bc89b11ae2c1c270896b81b61e9a116c8e3045a21ec1a58b64845b228412388dd09c22db446a887b0ad208444c2830308a600e45f2411d97a63364447896b01c2180c5e98227111e142c66c8975045a026c08e861f1779047616d88fd0f4e1da437c847708ea03946bf835b04ea0a5c32d856712f22c2c08e8acd10e525d66e288d71b4a257a301c09b12ea214c42b8bd310ca21541ef82470c05270e3288aed17e525d61fc847707f218b4558496b912637044e1409b81c225d41138bd30112244c329864f01362cfc55d896b1822307c4498dc1113221a42518bf712bd307e6088c2b05b623f43d48a2d183e1cac229863f0c4239fc12f809f031a285c4364c1f914e21ac4d0818d0072307a615c2db113622ac6e288d71b4a23f44af87a90e56293a608c4530c7e188412f818d10f52cfe04d897501c2193c329891301122cfc4b5c19312d6144259fc22717a6022455e8865167e214a5fbc2450e052cfe16d885f10aa215c15ac8fd0f5a1d343d48a2d0e6a0f7c2518b77184e135421487b3079e216c7538c188137038448989750c9e089c5e9808901360ad4433818f0a220d2e30e8bbc856b2aec447887d045b0b6c4338b4319b223f43d486bf00720b6c47e8b430f4e036c59f88a31152229c251822c81372f4c4ba80e10c9e244c1138089056a0d2c04d818f10cd026e1fc862d0a2213ac2238439086a0cc404d434b90ce063c28884d906950ad6070848517a6089c5a1834b0c5a0fe45fb8439056a10d25fbcbd3044e2d0c223834a92eb03840448bf717a6089c0708089090a121c4ba894712f2275c26c861d0c72111c229834a92eb0384242808912ea304456b886692eb0384242808912ea30465098bf304be188431d497596862f4c113808912ea0d2e66c885310fe142c44083df0e721e9c6ec8864844f038404482270d1220942c7865712261e640ff820310ce184c320834b0375089e0708bd30112089a5e7cb790b3e)) (q (ReplayFast.packedGroup 6 0x31942d0831d15191e3e33a8047043212cc128868d13b221ec3c7886a93b32764554478f8d1a1e3c4ecc61d14e51e3e16d8a670d1a28f233ac047043212cc12884e90f1e149c07082010b1a0094288818b03260c746408c6300a619d416c8ae900c2100405488188f1f08640238251096627643c7861f156a29246318c8104a231941308193154233bc02981dd025a02a416c81a708f52ad6274859706e238ec67d8e5b1c2a0d9c23e81071c212aa62978d1c94cf281c3d388630a5a01f2524c25118c631941308193015e014a51ec52d15a91e3e27489bf05ba0f74200878f0f1a1e244e7852d13b9276627482510316077c4ae85990b2e33ba259c251128e0aa42598975147a193c4ec825e947b0aa465689790b5216ac07f8cef13060c2c0ec82d9029a01a4541497589d216544ec896b8a2a0064288421984322202475c7850d0e28043e08d628047008c3ca430f9226075c6b58e1d045b11bc1484219808e08b4475830f043218ac02385b70b72221c274861712d612ec524496b8c2e1a0433c82cf172e3aac1bb896a861f21fc11688eb061e223c1ef84a319ba2dec274852719150c3e023822d11d622345e784b312ea238c18782da92eb12cc5e7830f0fb525ae4a1856513e233da187c59509d212cc2968ab10a1e0c4c18e830f1a8e2c2249acadf03c523ae116893511d61ea4503888e929323a46d58a3c91d721fc11688eb1292223c2f5886707be1cd4251852d08520c945bb80bd10a200e42298acd17be0d5c65c831d00d201ea4a9c74d184d252611689358c562ef442849238c56217c3c2868714021f043ba48eb91d6219a100c527040123ae395887f045a23ac4448bcf144a0c0c428852f177a114c56b80390c3a1a341ac86010a1d23ae02382198c56086444447c1897a1d3e167867c82db05b40d644b38d0606065bc81811a8d08b6116874f10561fe43e0888110fe22146de8889111e0f7c5bd84a30ec223ac3a48b51096523ae19383290f8220ac39a8a2d16ee249c4d048998a7200e42298c9712e91d3e3a786830c562b4c433477f8bde16e4439476f9cde19523a7c22d008e220443f8885111a222409c888f0c561d3c30b85b30dfe2e5a3a7c8890f821fe441588871b2e254c5c4811a8dff0b3c36946178c2e09640838c028da7041419086a980ce12f474e863786f2026230bc5df03ba2f94277861586f215922d9c4bb181a0ddc2ee894313e236d423e828304860a242b044b389b60f7c3b083290e921dec3d48c41056a12cc35c8bc30d2916964a48b0a885b0a0c121422d808e08b43448e9918950f161bb85d505ba250c032422d845a17ac41587c1110221fc442888d14ce223a1dbc6630cbe0af42db89b485bb13bc64742358a66272a116c0470c5608663c28687140229243438785166e0b3c5cb41db86ee356c749401b996600341e28011001e358c3a7801b0dfe299a0d9c067020a11dc23e839315fe0a0c24a8293025a20640d3837d002e078a0d3c37903be01820d0ce3d1161032e30f863c80fb1ca44bb83b71449011e023889d00fa222c45d88e703b638e44f387a7115a0f7c123887710c200e40458b2d11a1022e0c88baf02f901f6023888b1176022c26c84db09c2234446c807d0b2a2c640d3823480fb136c46884d9113a22b4472807d12fa125c3cd80cb0e56289418188eb10ed022e023888b0116387c43b886103222ebc01c817d837606dc10c81ac8117011c44588ad0366239411688d111be22ec0be84a5092e0f7c44e8817108a1f7c12386c30d6e1aa43b68877011623644918cf503420954129878b1912244c3298d6e834333d413086530341022e2dc856912820704045417d808e222c456889d0366239411688d111be205c42287df02fa22ea0d0c26304c2060c1588bf31956393a0bec3df048e1b0c35b83e914521aa4369874d0d4e24941948b2f16d22d4406080bf124e068460c857f0b8625440be8be0845b1a1461989130b4a283a0d9c047115a22744be81b30f3508062748baa808f011c30a84d900da125c26d84e1040221f44488897113208b444d82dd114216fc32f852d046a277444f42dd8c5616ca100c04709c2136c30b861500da125c16e842d0c6e1dbc3bf852d046a23746a487a904022aa23bfc8cf166a21c23b7c06d092e2ad43bf84db12d61a3403e852d15aa218a31bc06d10ce0504428442d80da125c25d84bd0ede10b43418cf5128e2d0a216c06d097a12ec31584db092e10b445a82eb90da0bac582442d8c6e33b43158b8d00fb139427184db0c2a0a74324879b0f3e1cac39a874d144a103450b842d16d2133c03e84f7167118de26d88a711a620ec3e98637041624d23b7c62b09c213643e0882b110221fc6de8887172e082c31b888d0d06341231bc4e50c2a0a74324879b0f3e1cac39a874d142e2da421488d700fa2f8216ec06d092e18dc3b7879905ba2ad23bfccb111790b7626d896b0a4e138426c8ab905ba149c3bf88789573159c2c688db165623724b5c8d3172a23523b7cb41179e36f231bc6870c562a5429d86870c56149c31d453b89b621c2023c04710fa224c448882f0f8a37040368497045a226c11f88a10b7e0b0c33287a90e6a28b45bb842906520c9c493851e847f21a4315898f08a6214a116c893112220bc3e2806d092e17ac3cc889f10a632fc45089cd19ca) (ReplayFast.packedGroup 6 0x5ec0b78abf057a28340a040cb803600d410c80cb034337840d088790c8a1e544b683b510f506860d0868d1686090c1da83bb95ae21921dac4a314f1090e1ef868d0f4e289c56b88628197006c01a80470432094415480cb04be2ee455f82bd10d61f1c04f8a170e4e25b443d81418946090a065c01b006a032c279804704320aa4128825f04c2063448981e7119a050455040cb808e0864154801b04a2032c08389fd03ce0e6e0fb825e8197011c10c82a9003600d412880cb10d603a4082825f02f62ee40cb8abf040a0af416c8cad00c611bc23682510f8e027c1cd84a310f50e6e50b891b0e4e1cb4192896d0d4e0c04181824312ce2352121c2db0cc903a612881e7052601445dc8c648197011c154825104be09840c689130cea079c656839f072a0414550839b019611d43f08810819711c444c401b808e086406585eb018a006c65f8922818b094427881df153636042ea800f020a0a4c7248c62803708640658799006a011c128801b0c3a0f140be881d0196011c10c8251006a1e6400d861d018a0f142f580e91a6605f408382d9001a288456f828f0776016c11e85330c1903a60be8497020e188c128813301322ba4074829718c6027c1c083b482fb041c3118a6b14ce11f2062c01b0c46187410c80cb0f3200d402382510e3e0f1408380c5103a077423e837119dd0316023821904a200d40658799003618741e281070a6a18fc27786230bd6031469982d9001a28846408d37051e252c02d838107aa125c58782970c1a25242fc817d1ae6276404f8a1704861c9c39880c116d117e60d88352818b011c10c8251006a032c3cc801b0c3a0f14083871f0c4617ac034813301321d0c062825f18ca027c14b838106e211f424b83b590aa090e3c4891b142e00bc1da87290e8e219426a85d10d721c741e98c26803708640658799006a011c51e801b0486094454d85f900d210040838099018a02a404f8c6504be014414b8d830b6e1e24435491b87be246a51ec0470432032c54d82510f321c7c00d8401020e17e403480990e86031412f809f02560a5c6c185b70f12252645888af149a273a3c4ca170e4e1cac4b6879b0f1117e608382d9001a2884147805b0bf11d0e083840104a201a404c80c504ba27f45748a3c818b041c200809d1622206204cc0a5018a027200dc0470432032c54d82510f3200d42f583c50036187c1bc8743129201a41ef8b6d013222bc57489cf052e293254dc5d703ba36024a4c3790432032c3cc804704a21d0c0348b9f0132125c574829718c636141ce85b70f6e0c9421487330e6a25dc3d487898c9225223a1c01105b23a4c0278c8080371e24031806500350f162f582dd078a1e24031801b80c2006a065c035008e086412880cb0c56185c16e88210b662644354805f801a017c01887429323185c0078d930da51d0e3a1895d8a7206e2410c68319e9032e01a80470432032c30e862309de13c40b8868d1c0a06840838ad31346090c3118d7318ca027c1b88a1708fa1c9c24b896d0cef29e443242439772065c10189fc82e3094415481711ce22b8c031867682e3244c656859b15e5032e01a8047043209444c8801303be29cc346817112ba011c128825f054a0a9c02d8a9b121e208422980cb1aa905c60238219006a264453981df02f6060c0c3817119de159c1218395128616dc4108479020a3014560829710f2191c3cd87950eaa25b4503895111a929ce0ef825105522afc5e3829301fe240412f8e1d02e12646023821904a20d2c539899104bd2a366c280529323318c1528371132238142008107126211f46078cfa94e7011c1288a73032e2ee410282031c3a0a32539c04704a206344c88e050802041c4988da1147a303c2658cfb15d2299e1b88c62926316d41218930947b041c20082511aaa34dc23e827b06e2362a4ecc0a501aa02724c8c37907fe1e3c2da8243073e32245cf87e1962a132a3c7c3ff06f2396c4c88e3b1c2a32ea1a5c25105520d2c12f467780c20b621a5c2510696065c1028e1d15c50d2e1548251031a09844898677195a2a842cd8af313060ffc6fa87e105b1087e25e8e9c836f168455340358696011c10c878f13b228f429684ed0c46011c10c8035036e13b42758623008e09446b9825f18ca02941528241063a2c3c28b839b18ad06de083862b04a2097c55782a5048212ec25e8671001a0a5410b821f036900d627684eb006200d40db8a66947b27642768623008e08641a5878f032228f4533c4ed09d61d0a51ec1930c56011c12881070482079c25e825d013a2ef406849d9808e08641a5862b04a22aa431489d9031614b42888513073e31924ecc40107fe1d0a3c7c62b04a213a430b8aa903561e3c27482510316398a3c7c251137e10042748aa905ba1d0a3c6c04d0326251233acc6300a603fc0f3434b8696086433a878f0a4e011c2598baf147a01443c6862309d6276418e83d90322315c5878241006d1e362d0850f14ce1e345394a3d84a2318c632826103262a840f3478d8b421e321a5c2190f1e149c0238a49175e168451e834b14e70e4418b839d1bc528f63c78047043229242d08527175e28f4533834b8696143a533c391062e0e7463a8788947b1e3c0238219149216842938baf09660d2c3c649dd944e1e9a3c6c3df0a1e0e4418b839d18ea1e344ee89ce93b3))))) (q (q (q (ReplayFast.packedGroup 6 0xc94198832f18ce1a0c343846d17b60b3430b8e911a6e16dc0198257085a34046f08297019a068443889a70eba25dc1da446d80d2248416786d31aed11ae675888e8283013c02685b4806700dc019843e8047008c2998140885b13b44fb43db9bfa0a4a1eac3f9197610e447d8e7a87a3184c304821d04790e5e24389968433274c324417d84ae2e9a0a0cabd0035008e10c887b043205f40a0801b004601b425c84970c5a0fe4433887510d20b04438875f064a111c21d80cd1a060f6c00987c6862f0d5c1aa839700f5050610c887b0036112c10c802300da125c316831710ce18fc43a8e130f4e1da43d48a2d0eaa16fc434886b058221c44d48c9b09b600bc0a088730ad225044a8815f0382007c54c414187f220541fc88711352136c0a04317803618b45de4219955a006a0e6c52f01150506192843b018e00cc51987b68047006c223802281d3078c148402381d21a34011801b028237840e68879043218b41fc843508720cc4197830f108e07a623e8cd708ed0736074868d003618b4165414181d21a343cb801a81d3008c00d862d07f205f46f88447004605f400d862d07f203a40a084970972033421d832510ca2b6c3d48a2d05b62d0c28e414187f210e40a08847019a11f423b806919ad065e5178a0a81d3008c0be801b07f2073418b862d07f2219c12882a903d2097c074819708d2081465643178c5a10d41978b1310ce07a615487fe839b068400d41b383d222220bec01b088e006c31687b082830fe421a843905ee211c23e4023803618b41fc802304a220544df862905ba05c47028d57020e05f44bd84b9001a30140ee89fd18c60a941b889310ac1008e011801b0282190c0e681b309de13c4702887b062e29ac57f891c862f041c4bd849709720f1400682971c1506ce01181410c86006c316844703660c5c70283f913ed06ce12c81b2862f073401181410c861e3c2b3842d1912086643d849704310bae31682ea83670fe46ab810712f606cc25c8317001906ce083897b07f210e448e81b315fe10b462d8bda878b293453c434b840e0aea18bc1dd1ba627f41038930861f18b451c42198c8a366c3ca41418036073443c862d07f208b40a0822d0c4a34c4083821912f60a4c6a28a6a839b006c31681cd0d1a0bae22382cb8a7218e20e6c1cd045b39dc3b741cd803618b41fc81cd0c4a13bc27884471626041c10c89fd14d60a3c0ee84b905b108663298d4706e231d20e6c62d07f20506314844702810686225816b8c5a263a0a0c3f904ae09645898379028224043278bee828305d46f28a528047008c346801b0c5a2d52011c02309d216546a3830f0cb5043e1168d6a81970c5c28740558946198c48b8a16806b210c50a4023804613a42cb8371156a27c467d40238b2e368a00dc04708aa086400d88a30046015445c8035116a136c06588b70282378408788bd1a7e27ec3cd879d11e60f441e787550efa1db4183898919222c2c4a0836302c21b82065c0550c56185c41085b313221aa46b140558c5623aa01ac01b004618ac1754023803622fc01a88b708d6015445e80cb116a008c4f940cb8036015445e88bf006a22dc023821904a20b0c5a987a712ee192414b886d0187064412f4055803600d445b84e1117e011c10c82510f320aa425988b9116a15a4161825f16a605ec5064035803622fc10c8047006a22f406582c3116a136c451853d100620cc3e6825104e201543228b250f361e5425484a70de625b433085d10d7a1b2408e82c30c320f9447c80c304dd047639586bf080e092c1248a8e80ab04e426d85850b0e04743d487a70e5625dc3e1864919260a5c359869504c2097c371809f02f6015420786bf060e2fd202ac6c90de60b0c30c83e30d36068c137816b039a0154061411d858619844b782cb139a174462e88f500b21e8434c86f10d560554151811c8197006c023821904a213a4554886c806b1e644ba80cb069613bc01a40cb92ea1e642788a72806b1e4420081708037006c435801b0196011c0d0862b0f0a1a1c50087c11c05006e01a821901961e6400d82df0342229c458825b115222bc251820c85bf18ac3438a94834308640658799003600d4023825108aa2d0c0d082df078a19143cd87550e56285c04f8a5104c50f161ef87e311d236ac40d88db139e2e8c280895f0f521e9c39587350ed22cbc2148543064e0d8c5fa871685bf06841ef8b4305be2c3425189dd13990b7e1ef87e311d236ac424881b11b6273c4af85750ae61ea43d387ad0e6a1d342148b5119fd06861ef8b4311aa234c16f89dd140d032e0d0886b0342006c01a80470432032c0a088751bc20944438887907be0f1414b825f04c205ec04f89890eae102a1e2c87110f20f14326809f0f36098c3aa8a76878b0f7c205872b0f360ed63268878834308641da81a1178d0ed610c801b008e09440d0825f04c2063433a81e7009e04146bf8aa102ae2b320d0c0470432006c01a80cb0c5605046f0829703420ed44c7845312450ed63158539131e114c1da85b910b90ed6431864d0f361e743aa8a2d0efa262460c8cc30be1090e125869a83432d9c4c7414184a20aa434186591426097a065c01b006a08640d080cb008e086412882a9178e090c0a0887a84873a544894141806a032c10c804705522f1c00d887116860944656856704be) (q (ReplayFast.packedGroup 6 0x40c3c8809914b6025466585d31d3e0fcc03386170276120c6968ae703ca36a45fb82371b5e1874312846f0c1a018c0fe888b015a027468b80d083fb110452f8439066e23c209dc103012a322404c80670275040e3c88a87012a02640818d2d08ce2fda0f2cae71c85040e08184bd012a0264188813b8b622dfc6088e1700c5040e3c88099012a183c696846717ee2a1a04ac79110c20254476818908fe24c420c8dd7013210541f981031c56176c2ec847d012628fc3f24103812a23b40c48d2d08fe24c420c8dd70f22026452d810307ae3724340862111f607f43064103812a23b40c48d2d08fe24c418884191bae1e4404c8a5b07e607a419f806712b2040c09d80610d023294129818715f20794132433f87e60c4440881e9083211fc696848302ae298c7428c3d11f608dc1a1860c831323b41f98e510b610426248847c812b1e444308189012a02b412a87910132140c18f84bb097a00342ed8a5b07e63944696823711f6182c3358a2b0fd902563c88861067e120c5ff80990312004c25d84bd001a005469682370a06106420a831f0bb612dc3c88a5b07e613cc06e80950c5219ac0848610867f026425d84bd03120034281831b1afa03f4029823708e60c7c5af85db1c7e0cfc1a285fb0c21140e0c4879107e61d044304473802a026474f810718ea0964166828f0e3a0df20c4c791150e24c418d831111da12f425d84b701321e442ed806304a623ac61d8189090634b411b88fb003218345ff8801068630f44304189897612f418d831100c623ac61d82531afa30dc1304109868631c204cc1890f220fcc498831f063623b4239850304aa153c49a86730da60424081809910c104260068afb0bba042469646d392620c7c18d88ed0a060624239854f0ce61e442ef8957129119ce4c085b48a9f004c1f984810a9e259a281c79112620c7c23988ed06360c440c483f30f6e1cec4b185030dfe0184491881504a601340c3862f0ce6286c369885f01ca2274468889911c9140e49888ed08e6140c3c881890f6e361a4b1c93111da11cc281818906220c6c3db87911b0e018449184f104a601340ea8187121e097a281c18906220c6c39d87b7063e0fcc03386170bbe018c71282530b6a081c102850304ca106423b473b890232bc5f989010e7602d4129826088e723b4498831b03120fcc25b84bb097a258c12a80ad001a177c4b78b7f1622027423980fd00a62c9c4c0c207040a29024b7cd2d08ce23ec5934967815a12046578bf316fe0564689890092c71e44543818912620c4418d88ed12c612f425d831f0bbe018c71282530b6a081462f496387e612046578cf50e7619ac40a49578c3a29ea4a4c9c91c62299249ac6170f311ede1f987b70cc9248e7238a6491f7016c69048d392ae26923ccc7b70dfe00323a0c44f0f311996034837719990d3e19a834e8c1f0fcc20d844f0b631e4443041898f221d040c488ed11be24c4181831f063623445a188fb18760fcc240847708ea26ec2d84491877e0bdc0f441d99aee051434041898e821e441f988ed0c1e0c7c248890d031211d469288d283130c7c1288d2d08fe064c15289230966062453e81d90022105c4f4460f91da1e445a188df11a224c418188fb0f220fcc2408e5110c112ce1668df683a712cc603418980d60c7c332860f019a06240e982571b39248e167810515bd234e70f846c8e831e443a0831f1d2e23b23a0c79111b2237c46884dd12620c0c491893116be0c6c188830311da1e4446c88d111be15a425e8d7d0e82227461d85b11bfe23922d8ccaf154616c453188d2926323b43c88e96925b0e8c6314923890223ee47988e48e83234425e84bb18ea1e2c0ec82971a8e1d02476c791111523ae63181d891a732bc5f98d20919b0e2426748998af606ba424c6ff1b0d04265b583f300d60ddc08480650ac22c5c05689991c51211e27480cc8f6f17741bb89430f6d1676240859d13010fa627183e8908715840fa860c904313b40c4851083b3095c00781d91b260a3240ec8d911a215c4472481181260df40f4804f198d1ffe1288a7d054a07dc14947e3825231c23f0cbeb062d1ede1f987b68f9b1d544c447b7897617741bb8e6508fa13bc73547b1801a0044018412982ae0494094841c8f43114431f42d189d22e0203acdc905a201d463447918c561e443cb8451131e219a3ccc0a7083d1e5e22883f318de02cc688845111da006431f47918c563254427472d88a218f2165c44d0595087e2968962821311f423a8123021103a608282cf097a019c034821f0e860ffc12884770e5a0a0c0744127824e055a3c7c39900f51e264898afe8edf019c03082590e851d7e526865e8e8724d414a459383ae164c2af472d95fe2a0c38ec04f15f916ee26e85bb0dc11bc61ed88188dc3150c56486608da7033c0ad814e821f12146a38913090e24040eb810e88f31b4c3138c770b360dc432d8d8d08f11b4e3148bc9125a167432d46c988fa041c14386650c511ace1da88628d5313ac27680628ccb13ac27680648c9b09644db46379596198a2ffc4b30bfe11da2fcc61f18b211da012c58d09d20092259c91d03b2073c466806288db0334287839500a50ed642f813910b5033628982050a1d01b601981051a6e0c84030403380ce01a431b401b80360fe43168023096e01b42238dc30872) (ReplayFast.packedGroup 6 0x319405a820500a5031e2748bfb0a2a064c0c581e10726014a04cc0390a62022a04acb6d03ca22fa049c09311ca011c34789471115024e24b804708aa1f7c40b884511b2239c46f8a6911a216e42b48adb032e33f43b385bb0f4e1eac0d28231075e0bb437c87690efa25042f7838306c61c6c37586a1008a1d6c073829b1549009e36f802680eb064c288404b8dce1c5c6f64047812a006c0238099018e01d4049804b0c5e0fe404a8069181a17741bb897b11fe199407e8283092a3a8467c40758126011c04c8237008e01d46c380e90126227412380470132031c47283f912fa0a7415f87950dee09d40728108818f024c04c80c70312012e02380750132012a074c34312d1012e3178d8707f2012c43040c78126011c04c8237008e18bc03a80991b0e086c0874093808e18bc03a8099012603a406382b7109103a604980470c5e01d404a80c7109217741bb897b181a16cc4a180ff020e0a2414c878a818f024c023862f07f2026406380690662074c68580130481031e02383f900ea026404a80e91b0d024e023862f07f201d404c809302e60cdc2168181045a25a41a2836906e636c40638860868b0fe4317822d00d211f40838d0a8303011c317809900ea05cc049818082e71a140b94337812618bc1fc833712d23a241a1c0c910c10cde0498331030107a608281e885eb168c30642b78bba038453d429995ce241a120c07501320254032891d0506078c120878913f908de68389f8845b18bc1fc83c7077e1b24748404b8192012a10dc3f902920514084896881d30414074801703d1043e10d8e90808f02540878046836f170c6ea41898bba0ddc6e481b6821f062403a8099012a024c42485dd06ee250c4f88db508fa0a0c07f810700a60a643c54093845a08dc6c38033059e043c049429989de361211bc22d0bba08dc33c410f820a0c8408780610aae1932087c10f08f108b630f8621045a2f243368ae2846f0ddc4a189f11b6a2f2432781d70ac1062604a88ad013201d40c488bb05ea1ccc04488d9008e1d743a388e5108a205c3ef845511160a6427a82370f361e74395876d144a0c0c1a188df14b60adc3c6850f0a26168419b42b7812a188c15b8d24868715ac2d242379926089c11b429991b2138447283df102e1f7c468829913e617243cd879d0e5604743b68a250e2e1f7449f42f591ca236404a88ad0e5225dc50b8a250c9219144be8a57013e0c0c44582970ace207444e88df04a2099417a818b0326361c4f882411a4a296c287433f8322145a17ac105059e0a3a15bc4ed1d1508de324864511ae0a8428c421b982a17920c4c095008e062474688de82e71f040b94189812a011c03a80990bd60604445886110ee09441548261014a097c0c6818312260bd20c0c5e50126361a044c3290111040e118856f0be103562f9840d0be217bc27b86b08127041416786810c3e17e42428476811312845da4075812a006c04a809311ca02640818a8503020b3444e897d0f2a1bdc14e822914f622ec35d82bd07f2019c123827501ca218423b807517a6336c4a5808910ee112401c83d506b218046d7407587f211f41668067092225a421a808901aa01d443b41818cfa1a042ed86908127040c45d82370bbe3a4404984e90b2a374a049c0990302040c45d8a85031202241fc8095043610e40498cbd056e0d6443b803910c1086e081821b117508de0c48099020622ec54283f900ce01ac0e988110872086e224886083a7005475741038416026404a8455084a074c02388ad0c2e0b3408185db14b61a0430e861f053208dc288821b0a1e0a0c445839d066f062c33a429991ca236427083df108a205c3ef88d1103a27cc669879b0496092439a811d03ca1af45f088288207239446c8845102e109446f81031356295c2b584a1094a1e74350876d0e361f7458542378b5e168407f85f8843701ac2ff847501fe2a0423641fd928a063c02941e5894a1efa0c0c5db14b606020e9c425012a011c0c4c09911160944154818883031a140c087d50436182c1cb894c836f19fc340861d0c3e2ec20c4c1d30966244a0c0c5db0d0a19fa09dc2990d31026604a801b150e025425b80990c2e011a081c8d911ca22b445d88df14ae25dc09d4099812a006c25b8095008e12dc04c8a5b012a17ac10584970206205c42288d9117622b447283df1116060446889f30f361e7c39587350e9a2cbc5da84cf11ae0ca44814181830212f425d86a9036e1e34475867482070b340818d3c8303176c16681070c9a262c10b8c6307b2183402d839518e9026604a801b096e025402382cd013222b445d88df11b2222c25e8497027625dc0c481e50cd6060452b88e483cb094431481e51a49062624b8095096e22ec45688df11b21384023813b12ee1d4c468856913e613f4472817b03110796083864d130634d20c4c2510552097a09dc5b907be13843b08327065221143ef8ba88207244c234892a8133189c23889331be902560c48d2d013202542e9848315ce2dac6d4813b0206332c74f83f311da07940fe80611bf60954056809d02921a0430e82b90abe266452041e591da026404a85d30f22296c0c48d2d09062b9c0f28b6b1b5204ec6658e9f0dfe1e646eb87b1006e106420b835483fb02543c8809914b604ec0c485d31a5a120c5738d8703cb0f5c1bb88428277))) (q (q (ReplayFast.packedGroup 6 0x73446a824709b6381c15b8a288177114c01c853901762b3400a8cb900d20cd418b457f89b60c1c1848021145a0f844d085bf13521afc5e5865f02ce1e9c3d587050ed21df45ec84590be6021c1d7869b0dce1c5c1b285690ece25044f781ea82bf15fc0af459b80361234007859b0c5a169669188508b37006c246800f10a2006c246859b0ca61a0c3448d230c4216922d7c293051a051416c45a58a7200e422985a500d201ac16c8c711ac20a3a2d2c78f18d9168e46b84cf01e20e9c38c459b95ae006c246800f10a115f616782cd0021153e2ef830a8a332b5c42a4503893a292a264c483003502ae0558060898b322448e806087ff273443d41a787fe1cba070c1df1c01009627480e10b1a00942c9855d0abe00446c181a7080224745e4812d103111965ea864480cb1194472406388020ffc030c06100ca018c00840f981f211ea25dc2471125119e1b0845888730f846684413982e258460e439f9a5a39421cdc6fd0f290c2e26084bf00210bee6968a6e84db14c44d640e78caa143c1ce89d6811b208c4138ad7108901ee5fc800f011a18ac3418c950cae196401d83a1153a318420984190c52039c03d8c8306a1039e6e4867b079219f2046c08d0c3e3254073410d82b204c2073cbf9109d02360468261016a039c02880ad17f201ec74a84c504be1c0c102803b0cae31b417d8804811b098405a80e7015a023474a84c481cf2a74029865b01730e7c20d408d97f20c44196841b153a097c38182050076195c1aa88050c660f34404887510e21f6c43d89550f5621743be85690efd00de034810d0eb1003e1548251006e119c05c80e7057a0c2c0b880370d121a0c02f825105520e6c5508091011a0f6c136800f05b22ba45b9426d8c5a003e0078856817305c401b801306161a24341805f04a20aa4061826d007612ec05c83db131610e42ca84e90a0626fc3c386350991140e048826089930b6428780690fc102e61548251017200da25dc2a904a209b40b88037002618b41fe89bf017210e612882a90526079c026805103f6123c656439b84a20aa4130426d806e0944154846682e300dc00a801306161a0c00d83f30996247463a8b8b02e22d7a073c03704a20aa44c180b9811e098201bc30b0d121a0c02f825105520e6c6568567006e039c12f826101722a84551829307b6262c2a881df098a0af40bd801b05b22ba40a484390c6a18a41fd826c887305ec21c826d801e22cc45f88b517ae20b2007cb2910ca216c42c885f1936136c63985bf04da003a21cc62d07f610e2073c251055209841cd8cad0b2a0aa412880c3006e159c18586890d06017c5508293131606f415e887b05b619843d38769190a21ca01bc39b195a0aa401b85a901cd00de264839b195a0944154844d006e014c05a8260806f0e7c5838037097513de05a890089e7106c20e839f0bc113261cd8cad05520144073439b80be094415484cb186213241cd8a9c89932e8405c826086170aa432c830b0992132e240801a86170aa432b8659074209440098ba115ca014c185808f18c1132615486570cb20e841288c3103f6362a02fc2510552313c12f8261003602bc052805f03ee014c264865707421962264c251055209840578c4f0036029402f825f02de07dc34184c900ce078c48084c509de014c034868906de28d2264c25102160f6c16c898a898b019403180610019017e12882a900bd12f601c8c9c89770944154825f04c21f445dc80b500bf353455f403784a20aa45e3870304c2039c05680b50b360c2c0858067028a078c55f403184a20aa432b865912ca25e42d581231b22062c0f34011801a361a007cc1d095a2d1a006c00d001e004402f400d8022003c0068031097612f2018c00f0022003401b80310a660794264844d193e0d5416c831b098a1cf41f9812909e6132c70444f38022003c006803117b6106461e877489970fcc4f6841d1b9e32045cb44c58022003c00684c90a6600c401b844d193e359c1ab83cd098a358a264cd630992114c3ba44c9801e00440068037006214cc1ab83cd003629c441c8d67098b213441644bd8a66003c008800d006e2f6c223801b086e29c426444bb8c5a110c1f88b12896f05cc3da44b38c7a271431f44a5883e0e7454444a18a7205b62288039131e2b5c30f87e300d2019c6368607186a05b40dd44958c42187c05a8c4689230e741328d910832123a23cc09f0166102c458447386be171c2a1447187ea0c64210805b0a2911be41b80471095002e4bb872907c21924322840703e604641c6869f008a1b1c38580a30002020400543b1800201fc5cc8bd907620d92236c39d0925119e0568260882b0134249413b853604ea206c4a3133e25845da43bf96da011c0c0c3bf0302228a1ecc2c317c50f5658688e8878f2304464857111850efe0c08aaa81eb095407a87ca872f14d431f437395be32dc147416b888605aa1b4c89b1352225a1a2c3db05b10bee17d878686872f9c46543378afa30a20f8c2e70655057e4a885f102be07c436e42b7864a311214ccbf90166194c5f9831b084509060a581e4846f014c4bc8aa6845b18943138300843722f44ed88c883cb131402384ca83c3237c48488d88313011c70c418187c20f7c45941738a5a113468c40e3816a114469480e2821f0f8446540e98a722d92073c25104c2) (ReplayFast.packedGroup 6 0x18ac27482d103220d1a17cc44d083d0b4607a822b8c562ef442741238fda202403040f589d20bec2cb8c6306ee144c524802317f616542c6856701ea048c15e886304562192091c8631652130c128856713160a3407d80f703ba154c2a68061001a0be41e58645079a291207ac59705f629242ca84e918c60ddc2898863004609442cc8bfb0ace26fc07a898b051a048c2f080fb0aa6125453e806103021434322885706021e6c19287350b6103d617d8251137e165c52484e918c60ddc2898bfb057a0f140ee855305120b640a4813f01ea0184632859510c6008c594858d17f6159c274850d0a120c0419282d1091a08ac09888571162027c48d43c58b2e0bec63182510b320a4c2f08e7e86ef094427481df03162b046ef85ae86cf2ca433b42fb85f616542c685670d1a2abc1ec887b10f224f42df887485f716542c685670bf20f6443d82d310f216fc49e42d380be217a115c9d518f1008e2cc8bfb008e09641b382d30046243405a822b0a1a3982169c5670b1a09641bb804705a6237a115c4e907e60bec3f6822a86cf163444483670036222a1b3c0470b2a09642cc85671a5a0d9c1f98bac845708ac030436791ca0b4e47382d3113903f607e806085f70fcc1bc831905f5096612c8367003509662c68259092e159c1bb88df0c8a1e544b68047130e239a1b3c25917f603fc2cc836686ef1654472436787e634b423d8c0106f2154c0d68295052636244df814d12fe10cc0f2425997f603fc02385990b2a159c532801b04b20c8407082bd052e04bc23b83f911ca239c71c863684b32fec07f81a7035a16642ca84c504b2018402d812d08021bc212cc4c513e20ddc23e8123020e014c1b38060835b095c12c408b8162120c20e405f90ea14e401c805f0116222202fc633118a21d401c805f119e136c4448aad1a4622e430e86210c56238c68d8c73095a091c59283c51ba2159c3fb829718b62f1c0d6895c8c6721d456b805f0c86011c34645ab80ce16ba06dc45d08b2044c174890480bf017c45c81a110e9017e4708889084a114c248805f0b56233c44d868309b6238c6d289e70f4e18cc14c80da8c67188469188748b572b5c43a448b89160aac4888a9d0ca9122e32c848b15c9166e15887fa8a4f11440698481177e02c460d43838e4e1cac37e879b08b21174324838301e20a845be41eb8e0e1c2c37186b90d2601140f5849f07de2e9228cc3f31a5a106c20e8d7d06361782071c0e308a212ee059813c87ff11342eb43238036113400d81710a6a18fc191825507fe171442e43ff803609541e8c04710c90c8e316801b02e21284428425587e61e5c22880b318de1884130832304c505c629c801b01a6011c226816b8d1a1902069c01b01a6113458341578256080c12e82b281a7034c61d8b5c81a711345df817109020fcc20d8d7d173a041c08280ff02ae219c0b580d3159908966a18a9d0b56313210ec225035506c63598864835312fc2ec86ba81cf17742ef801081af0d7c48540378a661a2431d81a9006e1a2406b865914fe352c625858f01ce187c5ad8cd9168618ac1ec862d0036060435f87a9036221ea0d4c0370b1e1a2406b8c4b199e18ac6a58cd901ce196453f821d168618b400d81810d7e1ea41ec81a8843b187c5ad409d813a01820d4c1b1062d035e06b86890c75043e08788b081af00dc2d38a9d122618b40c080e70b1e18ac5948b430c42265c096812300b6159c34480d7174218b40c0862b165218840d4828f05260af40de888f168618ac0d887a70ed2221c66f8544836318ac3168b290cce171441688c283532d0c66c86bf0f520ffa06cc2c91bd5035e2cd8ad7062e098466c86bf0f52214c1648deb10b900de12a862b0c42149c34486550cae04bc3198051125e06a424483990c12087431a800f07a2190418b8037024e056c03480d70bd228c413140378c5618b4310861f001e1a2432a848516520f642db86670f5212240c080e7006e12ec59840378e6a1cac0078655091212140c08b29125e195c097842b085202f41928b33006e027c50b8518806f08741318a31030606c42f4806101b200da31ac689025e0f442cd82b28c67095434486550cae04bc3448633091e113432046338c561a244f5802284ab1a2412a86548a4f1a2432a861d04ab18e4293844d00360952293c68900a20e6454a83d081cf1a2429380e70c3a18ea073c59f0a4e1a24073461792ee1c14324845d052e0394148461190e615c4438409b81362822307c62d0d1a18ea303c0af172117be62a845c892314b45de861d0c42181c2f782b11ab9095632a8b490cad094e129825500c1031e248865a800f00c42ca8c4912ca001c09780c6815302a403046078b5601d22ffc403085917ee59b867b1aee0f240f245f98c3a188455445138c5a0ff436c43478a5e022c58283470a2517be296823684b3096403045058a0a1082168c44d05a1179657683c30abd175e31f863d0a661a322eac5d50bae00422e0c5c1198217ba2e3c883111e22042568b248b87094414945bb8c46157c1e185628b67157c2b2839506f50ff61fe83fb00c116c6214849910b10eee1ce841e866b02c4097841c862f223c1dd8aad0d120c5c4588c95089a05cc30f862100f6194c4c98bf2862f2ab4202831700462ca218bc00f114221942028aad117e0f7c29c803908a6)) (q (ReplayFast.packedGroup 6 0x1ac219802700760b6c296868d16b20604594842915b5062e57888a280d713a4115852d0a22143c0c9818b08f20c7402983131b3201ac63180fb131501ae219806a88f3006c5768cfa80d7015c43d887912e221d2013c4330a5a009c27484790456006c288850f063a0c4c5248171146226640358aec88f310cc01384e90a5a08ac00d8471892a1442219cad110f614b4219801b09660b6c238852d0866006c23c84b389d22ac42ca84958f26143c2f2856288f3114c00d8b290a5a21ec56d87a90f5a1cac39a874d10d621b4239ca250606133c5dd8bb488e32ca40c0803b0cbe10a648b865f0f521eb439a874d10ae133c21483cd064a0d4c181840710a910ce248884e87eb13a455885951462143c576831d062601ac4cc817086ab0d5465140db835a18a204ac8b1117e1f9c3998747012a2da45118b5109a202f405f80db02a211e406e410b8036042c05989c717f10d461cc835086ab1f343cd434387ea107420d80b1120213fa11fc0a7083907b60a280128247094409181df121e03820b8c55f0ac60f0c1bd40e9963e179a013c027080a03a40b8805f004e10140748355177a17e400d888282e3006c4644027804e017c200821f003622bc45288a90ad6140a074c02700be03a40b881ed14ae1e544b68c23047e18b4440423f80be114c4c7823e83db22340b8c02700be2ef42fc823f10f103a602f88db110e2ef42fc823e804f223c43d80271a462192013c4330f3a1db43cd87550fce207c46e88e30802187431688bf09c221ec18b80e911d2378446a8171127e32144c488cb06860d840f681610496009a219c8dd08660c5c43d443391c6295c474440185a61f6c2dc862b0802272c42e44018a7221d42dc853910e50f5611280c5057a26e4262426784ce0f6c23b847b07820042133c105123d031e13180c704cd0f1e5598c24844b0fcc64080c506e2164423f847b02ea041a063c62508e2094a03cc22504a20f1c54e84810c9e064c06382650a2a2cfc03c43c784a2100465689790b5202d424a8a7d0a0a18a21d8c62f0d7619ec166830a87172754536435590f608fe16182db127a15ac43941fb82560a420d0c1fb0521050e321881d0342050c3fb853315760e2a0d0c64307620f5440e8143034215c441f87f70a661f5c11f801b078e0b0c55d8355078a305a1d8c643103a050c65f87f685a31a1c3c281a905a10e5e25c84b500210da63058af70bd1068641d87d30fee190c22986111a1e0da4343823f00360f541e381a110590da61b4862d0fee0e2e250861086d31fdc3d0853510e10d5645b8571116908fe4548571114d050e42e857110b5005600a8143002500567258143002908d626784d10716266a0b5c81500c1055e22880b680af015c4294119893a296408c405788a6055c2f580570a5a21f45de849102d5055e0ab801b112a22443e2882f113600dc219889f10a632fc45089cd03430fec3d34157896e015a03cc4eb00c1015e43480790c56325402b407982ae01e402b88690a6605b4429415780f2015c43484430c5a0e5a03cc8531ba201e202bc85302ae18b402b886882af224c448801b112a08fc45084ad139a055c03cc89f00f221a20abc8a1112e1f1441783c480af08d402b808b00f1015e02b88a1011718ac6914057913e022c44a865d093a04641d887a90f4e114439589770e0a015c44840799142022c44a803702321ea439a8157096e124403c41579142022c44a803702321ea4516889b112e0da44d08325033e068401c84530a720d543f0806b0371022e023801b074e114400c889f114212cc3168b3d11250066228808b01a6149c5838bbf1202055c159801903fe00e40dd43b1913e1a3465a8dd0874f095400d4119893a384a03cc89108a6263c0d0862b112602ec03c88a080af1f141f0840b0c9204642038645071a20bc0f986950e261b2c22c82e900ae295c44d889d07c200dc44f85eb0f8a20bc1d887270e521cac37e87470f36045c22c84cf0c9219141c383a703e61c921d8c03707c2101c29985eb076211cc3ca879f0dfa1d3422c84cf119a0ba41d383d3861a1c241e94473912e227c1f08407060619142b3850f0c3a2ef472b43b1806e227c1f08407181610142f587c5105e2cbc183847313e6324c5fe86950d961c4c02b87050e8e1e9c72b8c7d197e173c450405787c2117422c83b101e2015c1b2447391220f842f5879b0f2a1e7c39586fd0e9a302c20383090866117422c807f0226012426780f1074e0f4c39186d08867127424c88a1152e224a200cb21031602b21fdc7290016302a1c1c68315dd057e056862881b701cc1c1401d803a036a021c04302bd0fde32e8a78878b04e467241d989b617020a3c14703b10e7e270847283a70fec0e9437782021dba1b3c0631c19022e1f9808a82170fcc1cf40f587e23a8a056c3f501e90186056806081f703ec030410182020182053c0a700c102960528060820f041c03040918122018207ac3f700c1023e0478060802b005408540cf802a033a009c0130215008e2b3858d0b2a008c07a822b06ee0d9c31585a486cf1a3444686450f2a25b456b836686ef08ac2978abb01ea2142180c1ad137d05ae315816a85f714b4307422b8b1a165407a822b0a5a183c2b385950046171c446421f82e61a3410f42d18c560c2c3a7800c812f025c06740f581ea) (ReplayFast.packedGroup 6 0xdc44488670a72220c428803908a6187c0b987e3110a019c1e3819f0371009e01b862b0c5a0064594809507ee1ea403d81810d7e116c428809516520fdc3d487350302220421580bd0d7e02ec013853a88b718b422d846f092211e2237c03708b618ac04a801905a618b459483f70f5a1d343d487350e56139427184db0922229c3e98b771882289405f842e88b7188430e884f09b62aa442d407b88b600dc31686210c3e05cc03d445b806e18ac3168019165202541fb87a908b611bc35f44718a3610c2237c1731b79116e44083e71105090e12180b481ef066405a402b805603da037c06f08e110ee0378588846b00ac037823483d700ac03781ea81af01bc01580d6803b00ac037801c87f701bc1fd404380de010a09dc06f0275002e037800a805300ac037802881ab00ac06a442f80562ce208ec02b0239007e015801e884f00ac03784d287ab01bc0158c5c878b00ac0378b3a876f01bc0158d26874f01bc1e2411b80de00ac08d434f80de23e219bc02b16e90c8e0158b56860b00ac0378304862f00ac34e400580560012175c02b0d2d0b2e037802b16990ae6015806f169d09be015869a848700ac3494237805601bc47a41d5805601bc35e419980de00ac35c416d805601bc3504059805601bc02c410f80de1a7a022c06f0089042e0378698816b01bc34a406180de249a00cc0190c42042c427862d0036113412182cb0032043c31586210c3a14e4320868d00c213246968e9315ce0664381818d057207e413185fd120e10641a740618c5a006c22685390032190431582430596043c34680950c42042c0b9861f0c3a106c20e8311016a01840298ae703aa03145e38b6b1c6e015c1ec82970b6e067c12388fd0f521e9c3798a2d0df209bc13a80e513da125c42b885b09b614942138a98821f120465784f7177d006600d844d0596090c433816d021e0064428416d8c5a18ac00d817310ce14e4235816d10a1043e00d810f046d0b2e30f847f1325090e31082cb0c5a006c0b982430286113428c862b012a0bac38182970c961e544b6832312a90bae0a189d5139e21b2165c62d003605cc121862b056f02540a1864504ab1e8c440424381a61884446810b10c501ee03d844d055e2fcc54e899280f7113403d410f855a188430f84cb021d08de2ce8052844b2dbc1c98192832f091c44e411989b62a62017c565078216ca00ac015087500b61298627089e02cc18b402b8232200c40b802b05d61fd2015c817046e207c0cb880b005a00bc3fc8243102608942e2880f134a207c016802b0eca249437a87ab04aa338c3fe42558232200c12a83fd07f20edc24e880684ab094408c88030c5a05f431484ef04aa20b4403425580360f54083806108fe1ffc6964225806e206c26d802d005e14943ae89250f5623f4330865f00ae0af424e880700363284112880e848708dc40f8197101600b409c85bf1342206c492800f0f5623f43fe4237832e202c016802f0d061a1c40d881311a6328a0cbc7f50232200c2978abb0fe1046608c880707ce00b4015802f102e126421887330e6e1c1449289a50a42148c40584d909c216dc40780231ad2157208cc047103e3024023881f094600ac017842e81fb188c27684eb045503de1248242811b018c07e809c811717140cb82ed0dc101ce167828f051a01cc560810109de03dc480855d0cae19a434185d30b6e075c07280470266231c32d88df09de0b9429e8a9d115a18a41fe88bb00de12641f087df102e014c1c0808b11a2136c3b08329011a06dc60c88f5124e1c54215836508c61cca046c06f09320f843ae8763145a1ca4382874d0ef6116c5a880d506ca1c4c19b408b9c3e08da039c1df03ae040407b836f00a501c638d836480df14244198845104601bc00d883700e2212c2568831104e01cc51187490e561cd429c84530072289415b8bb480e3208c422808b104d01be422882700de022c425406f80e22114228882700de12f442085350f42187c3108255105501c64228837074e20aa037c5091066211403784ff08de00dc420807109a901be0378845104e0234425862b0d060b2a046c845006e12f4420406f908a20ac007801b106e00dc037811909660232284c845155a209a282c5310322097c31289df04a513fe24c84a308dd01c63a5877d00e201cc57044bd8b7e17cc3bb896d093a197a259c683109511b6188841a88532ac41fa897516310c5e188841e80eb13a403a410f81fe099a04ac87b096602540878641062e1a32087c53910f502564328429096621ec29a801b021e232c01b88b111d21f9c425888f15762ca423683fb12fa0252236c79f0e9a1e6c39584b310f610a400d88cb117e2fb45118303079a12f212ac0b317f231bc12a8335883e0cd423644b388a6219224ac379035911e626d88b488e3205c3ef88f6886713a471143d1808e006c1e88255111d10a643d8535157a05b443243b3808e21ea1b3c1ad05250d46031836716be11ea18ec3cf0936133a189c0ad08822e4c5e0841f0fde00ec0308053065e0d42024c49f00910bee19583af0766116207cc063025e04ac07c8379013908ae053841e8327005c278817080d7018c083847b1cb2099a013c43305f6009c035843310f6064c00d8863111222044418cf1110e27546114193803601ac296802309d211c2035c01b10f6)))) (q (q (q (ReplayFast.packedGroup 6 0x25dc66888f302c628b43be820f04960c1c184800505d60764133871b046e16e424f836508c904d6428800b1a46219a078c3e10c92291c3cd87950f3e1cac37e874d0822102c203845908ba0c74466807f05d204d4186842f0e0e1b2c389819901e20d942de81c30c0903c603f811301e10bfe04a84050036068424e82d9939a1ea43d3872b12b60fea16ac4db10b5056e092815a858f0c2451242b78f4e1c143d4872b0816044c22e42b1875a066464342a580162ef214cc37b0ac1095643182550016272a133c75d0ef2269c56381d904b30bac5d9421189b61ce435b89850d8608443ae87790eda083c17386d5158e076408181d084ab14e443c421f80ce0b3c3a1421d89d60bc4287421b842a086c0d084990016142a10dc2150362006a10ac86d0946126404a8047034101561f98481183603fc5f7849500a9080e1998374840307dc54e41eb863e03f452e41e98c4610720f3c0390c0e12ea0f2c8bd1a8222d20e8c5b9161632145b085f103d608520ddc1a1118d06e633182b5058e06620d8c00b19290686437800b1a4621620cfc22d035906562018814825b04b4158826081af07140e080d6831301143854179801617ea066c0cd06c905ce38980b482df002c22689a3005a0a6207ac4bf01e904ce0288414821f04ec13a4109801607940088c2d166d037e059844f0072394469580de81f3125c24e8a1d118d033638a8236818f02cc0c880c6816302c4098409389c216fc1d5865f0f521e9c51687690a3a0ebc585401989d613b4052400987e6019c0828019002e002404982510e860534532847d054a0bfc2e1862903ee36da049c0090032005c08283f3019a190c24080d3173e27b41a8836d012605cc6a385a70cb5033603381050012222c07c80cd111a011c15b40f987e60e5c0848d52801300641f9803306f213bc5cf8d2d03ae35ac103800881d3050c3224019820a03e44f6848114ca011c0d68adf021e075c2d581ff0406016c0a4806700d2006434581330c3a157c0b78179031218c4074821d0f4a110421b833b037505be087810501f229940eb8047035a2b7c2d582a502920fcc04e814b814e2142099c10501f227b424081ad14ca2b7c02380190d16043c0eb85ab03fe016c0a483f308fa03340be8629013a155405381890c1606c200cc10501f227b42408a65008e06b456f810f03ae16ac152829702920fcc00c809505aa05f404e80a710c6095432440f9821e06b41f9814d02960d0407c8b9e821f06b4082806907e607a40a6829506ee05dc08780190c51043e1f981ad00d207a40a68105052a0ddc0bb8629008e12e431840cd820a01a41f9810f026603340d6819515be0a5430e8d2d14ca2e7c0a580f906fa0ddc1ca816f12d503e6082828f15be0dc419080f900a503360668259120e05d40eb8d2c819b0c642758017021e04cc08280670e860944066817314c903360c480cc82e7005c03383f31a5a078c5cf842100120db46a38cb6821f041403383f3003210b40878d2d14ca2e7c0a68173084206541b6837900a6078c0958008832b10b4180837682e70fcc18c83011af9043e00c810507e6043c18c81ad0602256456f410f87e600642168105021e2b7c3128251019a14bc0ca8515040e0682087c3f3029a14b40874133820a053453283f302e604cc082814d14ca05241f9850712b20c6412c81ad104202720b9c105029a27b453283f3083204ce0c4810f80d2033442384eb03d102ee031810708f5028e0cb878080ef15e42bb80b480bb22ec71c8499008e231a02ac3f304cd009e0aa815303a202d2005c62d0c56025400c80270176002c02a89cf0f521eb439587350e9a114c03b88af00ba086c50b807b817a054404f80dc80ef009c02a80771119015600580bb0c5a015403b807b0942219a03bc00b08a2009c00c86210c3e067a02ac62b012a02ec4e787a712ee1ea439580190c5a2ca45ca8b250c920a5c15082a300aa220c4528df91cfd015631580190f4e25dc324829700ae18b40c087050f521cac594862108ba11640728387051e0f6c16c813300aa03c436786d10d8a043c05180210811015600c862d03021e9c05d824b017e01dc39c400b817618ac0138019012a218c0b9885910aa1ee416189cf00aa002c3d341738c5618b401388630176006459480950c3a21643dc83e70586273c3d389770e0a05cc22e8459076a216c1ad84db17fa27cc41a8c73172a192442e85670b0a092c151855d016a1754365813301e102ee31688570c5a009c00c88810c42187c05d8b85033f2fe405983350bc502ee3168027117a18ac00c8b29012a27343d3897711021c143d4872b1166188430e8181114625f4322864908ba116402b8567052e03941ad828f07b60a4c73f825f1b320b6404f81f702de052409f840f03ce2b341818cfb04022ee203bc3e70c5618b400c8b29012a02ec39987a700ee10c205dc3e70c5600643168b29012a18844bb87050c92117414b80e5146e0a3c3d482bd0de61cd4238407d8e0a25dc52b86450c92117422c85830b02045417683af00e30114038407b8c56009c44680950c3a11ac5bd8a070f4e087c296807d10fd009e013824700ae003c3168881003218ac04a803716f62ca432f87a90e6a214422987ad0e9a1cac433853900f611cc43f407b804e091c02b800f0c5618b400c8881012a) (ReplayFast.packedGroup 6 0xdec5768393084100be6cc83c11271008e00b8289001605f41f98287101213c40f6804f02e2051415685b3005e36644e882210045005e00580550246029c0be84f103be038400b8193033a374c2dd8d930e3a00dc2f34017814e03844888567052e002c0be83f103be13c400b812300aa0af41a580d11b26177401789d10047008c0a040d184aa086c31b80948163077c02d8224814f002c0538809050a09e427780ad0246034401b848b0442366409480b10c9e26ca058cc1b01622142094c13f025211440ac40d18016029c404828509de01540dd825501a215942b185b7055a159c16785030129034605380ad024601541b782f10fe6114442840ab859e0b3400640a7815a048c02a800b035a0c0406d80ab0ab60a4c0a580a70e3a0b3c1bd83c113a203420a5c48b0ca608fa055c00b015a036c18081ad024602ac16782cd0022088413d868701a3052c12a84d9015a027407a888901a211441158303059509ee05582cf0576002c05681ad02460ec411f827b013a1cb406842cb91e6221213dc00b082e18f211fc23f10a10886341848a81570aec00580ad01b606b46cc80a718d62a741108011029230ac0558901183609ec2b0422184420f6c4888560814f048c02a8851035a02b4053823f013a04cc0a4826706890aee00580ad01b606b415e85b70aae0ab414982cf13c20a5c04a803719320952153c0ad054a034422883bb047d0a9622184a4824701540dd800f00160af4152862307ba02b41f880e1052e0a9c09185b7055a0b3c04a86610f4e25dc38282bb16de0d6c10d8458857726c412a42a580160944404817d0db205ac04e8149054a0ab415d827b04c10aee2e185611a3e318a156c0e718090a962ad85c318c60e4c1c8842080ab011c00583f302fa01541ff4267825e0aea048c34b012108fe0568451047d08263cd8735183a215a0f5c4ef0aa203ec14941e78836055c21041e580ae22720e6c09511cd070e1b0835d048506a611d82088217042c63d41a18b1a13a452e419d89e232a2041c08306c5066e245864f137a075c54e41998cf624bc48c41278ba61a142c78a11024e19ec6a382ad0c3a24bc58d406b815a11b4035419586620f2a06fc44f03ce037a015c30709f200ac3c0417584ae398a035c0ad0836107418d80ab00a50156245848100aa06b4035405589020154328817482f3113c0f541638d7e0b2a0adc19d18a104d66a8888a824f0b3c16680110bb2163c09a89290782049c2b041358b1e18742af812784f6195a08dc62f03522a44008830b0e9d045e57a8acf089202f460988ba821b1e0c4564109876621ba078c6450c92324c0f9838d087500660578019128903a606284c481ab0d7422c40cf82aa291a048c1df15821c740c9408384de1c5a01dc19900760b4a03ec4011d5203a203ac72b033500ee03a803b155a213a03ac03b084a0bfc02381a1157601f4651879b0eaa26bc03a407d854a00ec225800b00f7263c438407589b6058a01dc07b10ae01ec0cc803b05a6015c03e8075026a0bfc02381a10332086c169800b09ea14140c88297068e1364078407d909e01ee17f80470342066410d803b07c2002c2298bbd131e3324436879b0f3e1cac39a874d00f501d61238cd510b500ee0cc813505fe094410d804703420f84005807501062ef429682670822102c203809f060600ec0e6807d0e6625dc0e1407d87c2217c199874700fa3084436403b9a1200ea041c1990802086c17f804703420f8400580e90f361e7c39587350e9a0b4c0418453131e21b403dcc13081601ec268408381d21e7c3a6879b0e56216c20880490236217203ac13505fe094410d804703420f8429e8075010604240cd81990e561e6c42d8ca305a501d6005840505fe011c09a81950a7a033c3218251043612340d08bbd0a5a008c27489bf15d6042403a855d00a6087417e809101f601a408640cf826a0bfc128821b008e0684202800b01aa14f40ca85df0bba004416780cf177a14b401184e9137e0424287898b05e60402067c2ff01aa177c2ee8011059e002c2028047026a065429e825104360684041810915d2033c130410984e20f8414b8c630c920e043cd87950f3e1cac39a86fd0e9a102c203845908ba215c5a883eb05d2168a067c15b1542053c0678e408107002c20282ff008e04d40ca853d04a20664229805f131e1f1c04f80a505ca066432182ff04e2086c02381a107c2102c39387290e561cc437e87470f36045c22c845d03ca2f1404185a281ab0664321813505fe094410d804703420f84202848d001635dc06a8453177a16b40748b43028618fc093879b19a21194638872b06b60d241a683a318c6293a06ac5b7033204d417f82510436011c0d083e104ce102c208809f01aa098413182970322291c0a9885d10be046c42d40d585fe011c0d083e1080a04d4133840b013e101c18185b70332190c10d848d001600ec084866f05ae05e406a85ff153e185c39987470667133c42b83cd143e2ed206ac2670332086c17f8047034203a40a1879d0f3e1df43a680d482f3099c0cc821b026a0bfc02381a107c214b45a18143144e1d1c3bc80d585a6012418e8b5101aa215a084cd7704a205e4084893b077a0f0c1a9852d0b5a24b4130426783321cac3cd81c385a6295c42e41998f9e0bfa0b1c3e1194615ec1aa879b0f3a)) (q (ReplayFast.packedGroup 6 0x23cc124876d041e1bf464881d080bf017c25b800b089a01ea02fc05f039a019c01d8255001e221401d8a7504a9019e03388a680d3003c43f405f80d2017c12a800f10fe008c433406980be095400784b71109017e02f8069001212dc0a140698012050c01d806780162f4202fc9d5009e086c4e6404f955a002402782d1012a3314027803704aa0024568814305a20254161893c809f2ab40278055802a0952027caad15a221c40048ad116860154556814300be011c321844307e2002c322879b0eaa13ec1818c53083e04cc07a80ab10ce011c128883d062605dc027405f80122b440a1838b01290156556802f155a0052027c295028e310a017c255007621aa011c03b04aa003c00b40098012008c12a803b10aa002c69c4023801e005400bc00b0b490056007886680270ba41c285a2801b18940f54009802e00342db800907ba0fcc0dd80ad15820c8409080e5002608844808095176e2dbc4aa835b08c61e9a009c017001202b41f98023002e00240568ac1002a095410d83f303760c84072829707ba004c2b386470f2a1bf422e4013889a005c00480ad06420fcc5b78ac10242004c0348aed0c4602c4033800b084609740ba898f0355008e1908ac102420242004c015001a16dc00b800b02fa008c00481ad01b603ec08381010aae039c146802f052e0254594804f09121d7c12a404f9a8e124a017c00b02fa0024011808f009e036a004c023002e002c40484ef051600bc2b182f1001230fc5cd40098046002c404828b09de00bc2b182f106de0d6c0be800904a203940f381bb002a00342db849304420254594845f18aa197a017c023001620241458015001a16dc00b8567005e30fc1d0890104aa086c2498a4b07a100be005880904a2008c18884210836047c0ab40238016003400b809710120944011854d0522081c02d8911005e0c5418c85b50bee17d431d402f8842106c09581568047002c00b800d012e2024011805505f20c54017805280ab002c0be8017001a025c00481bb00462024128824509de0b9400a85b7016e114402a8255043601ac05381d70ab2014c1c08315033e245419280b90ba6017c356888481730c942db809507ce095432f87a90f4e292c3af87350d7e1c140f988850862117426f87b3017e045412140a789de0a442b1894f05e2106a004c009120d01ae00a800b10120944440405589160d0c3298ac31539008e226800b002e003405c8096802b003400b800b07e205f400a802301f6025a011c3f1088602e200ac02300160fc40be800d002e005402982a500aa01ac04bc1ad1476036a035c00b07e205f4011801500a60a9400685b7101213bc18a836f04a2067c10189151c7602dc19280110192265424b854f012a197c3d48a2d134e221202ac08f101213bc1b78e54802b008c00583f102fa110c00b81d7002a106c5448055005f18940d682f11ad50056005801707e2110c01180150556075c028802f15be06b44838492805f002c00b83f10886008c00a82ab03ae01440be8281005e124a00ac1d7051a0a4431281ad1ad6241c17b80148047002c1f8817d0886003400b8549014e15342a58b0302be036c148802300a62404573806b012e0cbc0cf409788860fc400582ef086a11a4099406b88860fc4005841b05de10d42a78de68047013461f84f2801b005c4da80ad0046075c0358625035a00342218097014e014c05cc3110fdd029e1d080b8812f1574477836f0fde014a006c02300d606b43128017136a075c056800d0aba23bc1b78053089a1fba006c02300d60a2c13f81ad0c4a002c00b89b50012077405680d1001a02ec17780a70706066c48084c3084204a40928097029d029e03581ad01760bbc01186250016005c4da8009015a1134053413f964a0252094c451068502ee011855300d602ec0d640d18046154c03581ad065a02ee188822c814f106c3f983a107261572035c017136a008c0eb80a7089a01aa053c017014e0a3c14b800b136a02b44048023001206ec0ee81d7025e2a74029825501760034068809d054a02f467082410d020254104864882470f9c5f8842a81a3008c0058017136a075c54e80a7015a202406840bb8016005c4da802303ae2a74053828f025e014c056880900d202ec068c16b06e502ee05682a70139029e011800b002e26d4056880903ae03ec0478053014e0e7417c40a78016005c4da815f1012023c027400983ba075c0048cf31a5a00441e08c0101760a2c16e4023802e26d40058023005e189430a81ac805f202408382948047005c4da800b004600bc02ac809011e0a52017c02f0046005c4da80ad0c4a09440d6856505e2106c22880b7173a07ea017c023002e30fc02a802f1202124a017c9b5137a157c6318d470c4a13bc0478372804700bc011805587420e4c2b04023802e00bc61f8022805f005c4da80ad16b5008e00b89b5015a002c029802301b634342c987d909261082011c01700a618945718493009d005e0058017050e0a240a288090046041c047815f01f60ab4027802f044224042448d99053100be00b82890046002c1438809011e057c0a282ad009e03ec083802f09260dac68f8560809f11340f4402f802e0a2400582871012008c0568107011e03ec0a282ad005e057c4df827d0156013c2b08d1f00a60814132846a805f2b9c2b0802f009f) (ReplayFast.packedGroup 6 0x125c24e81bb07f200942db85d500ca041423e847706e215641418cef11150096004800d11ca22b40238057039a12740dd83f90952129c24b87df004a1e6c3ca872b0dee00cc44e806505820a74035804d01ca11f423b803b06e20a0c0ae80530222013c2e88236809f1b3419b80f300fe102a026c009113a065c13a403b87f211f40d3847706e2094c1418053015201a4046403387f2013402784c5007600cc1418267034e06b4147404f89e2067458e81df04ae164c07f829300b63552019c4c500760a0c13381a7035a00ca026c3f904a203a40628283007611f41b88c8118c600ca01dc0ff009e041a019c97b07b6069c0268010804b002400681cd093a06ec24b804711ca1f7c4be864911160794150825101d20314012828311a21fa41ea820b0076004403681050066013202bc00d039a27343d387ad12ee1d34324805585c21342023c00911ca22b400681cd0fbe14f42f588bb00ba0f7c03d8b9503ca011c0dd8219054201541c080b50a0206e43d487a7074e1cac4bb80f11449015600487df11160a8464082bd0cc610343d487ad0e561d3451288cd099e0ea40854047801a0b640e6400d801214f42f5865d008e06ec02a8057001a01e41df80130fbe239446888bb00ba22b402f807b00ce0c0c0478a2480bf002432e83bf008e06ec2f587df11ca234445d805d115a019c03d8537011e35e418380910e921d1c39a89770e0a12ac5fe807100bd024600487df099e0f3443083fb00721ccc1a983251841023e39387290e561cc43a3879b0956133c5fe810a80fb11642308137140501e60358013001201e203dc2a3019d019e2c286a308ca1d1c5c7400d80d60024023805700aa234400981bb001a0024472806700f3037c4304067801222744be879509b622b41f080a2801b004c317800d00ae174c023819d12421c7c1fe8067092e1a042be833116e20f5c0e98079087e12341e581591c82392c1b5805318c604c2033c0090ba600340ce83fd04a2046c02b88e50c5e019c340857d003601e6198844914bd019e02381bb0616019c0ee8c03052e1584072864906b60e6c22f40699cf6006a009c00910ed0036004800d0ace015c02a80470376006c47288d10c8a136c3ca80a310ee0f8403580df115900360048ae70b220154468800d09b6004a006c04703760f741f38a8500d201ac1288815001a18a2035c009111501a60048c631115004e004805711ca011c0dd85670c8a1e5437e859115ce174c6688245002618bc08d86011116318c03386810afa01a42a9819480d30a4c072846106b6250c006856480cf0c2c3388ad88027002402b88e500aa159c0238cd1037619143ca86fd00ba1174043805f0f3e1d343cd875511a209c457381110a7a002445d805d002613ea02bc58f14221a1441280570b1e049c2e98047025e0acc0ff81f902b6343427789e31a5d015e2c78685024e174c619865718922fcc0cc839319f10156004886100121f7c27485d30b1a15741ad805709ea011c29e85eb00aa22b4034806b00ce239402f873f0daa1cac3cf80f11af101ae2e9858d09d21574294804700d501a6294804700d201ae1c783b9043a0dea034c4490c1a085c0fa823d00720d5c1ac833115d9019e02b858d0ba61a146bd405f8012011c0dd88bb07ce017422c40578b1a10ca02ac58d02f1013e2778da915190136031814d029211f4673809c8077018c1cb897b03b613bc083402f80121f7c44e88d901de03ac0e1402d97260e745fc8a1b183e318c68a401b8012218200bc2a900f1002e1f484db02461ce4361833d018209ac3ae86d5061206dc48480cd08b100260058009002d00561e2845e8017219c004c02f001205bc0164009801600bc5de89a3002a2d0c0048057003606ec026803b07c209543418095093a2a62026c00b1a7200ba01bc047037500be427802f0a5a002c64a8ad30a0a06444e1804c805f005402781bb005e00ec12a803708020f845a1800900ae002c12386bf0f52213c569868311fa0252027c0150016011c00d80d307fd00be005884f192a215200ac02f00360054026804f0376002402b800b10aa213c1f08aad15a61a0c04a8b2905aa2a62027c0090a5a0fd2026c25500762152017c00b192a213c00ac00b002a00bc3968683005b02cc228800b0f42038c004802d06922fe41318d15084500be00a800b1a46268c341802e802b002c5de800b1a4600540048057012a013412a821b1729013600483d9002a015c04a803702de31e400d87a90f5a06ec0c08b290e561d3454c886b08f2104c50b84d1017a027c0a8845301b900560048057012a0c3c22580150d1a0f640b78247003606ec24e89cd0f4e1be4382804d120221ac1f0845915320d6c26c8cfb0aba158c1e48ab7037a2ee44ff8272809b0134057859a8047151406b8542802b002c01b84470bad003e26d87bb1d4900260048023002900260078069009e003c00488a90f92006c0dd818100be13d412a814300aa1004455821104d201f202ac00900be095400788a9002a006c02782df012a096c0c5820c802b003c435803b00a9003e027800f006e095410d800900be13d40a18c9f027d003e0d8800900be13d400a8de1001e06ca00ac009080221d4202800900be136c027821510da21cc3de801504aa04e408483e719461a8c23282110f3a1e543bc835f06c2))) (q (q (ReplayFast.packedGroup 6 0x19632e8064817301b464c406580d609442d740458a56184c1b4860b0452088c148828d01a618944f280b8802302f4270865d015a017c2958081008a125c0088a1504721e9c3b48065018e035c066865300a6063c0e781a8818f196c0748d4706b608741c78547035a18340de82290529019606a80df0cb613ac0658d46808b14ac040804501a6037c275821d0a1e02e41ce80aa808b14ac07180a901ae033410e837d1d06014c1dc823b05e9009e00a801700fe004c06280090076016c0f284e10cba00cc3d9856700ca23f432187a90f4e1ebc27386bf0df21da43e186ab004e0a5c0f9829b0cb6195c03580d7019a017c0c880530bd606a402281bd16c5009e1648aa504e6031c0e281ef038e15b41378027076e129c1e7899c818f0f941398275038a07bc0e3832304de1bb43b886cf0466162c17180410c05031602d8c2f007502b66a18657019a351a04ac04700ba2d2a040c4ed030901fe00a8033003601de03580c70025005e00d8077007600540198567011e01ac00b804d02f200fa03ec099002501de03e804d00ee073402d806d010201ac52782a9011d01f603b8015039a0914019806b001201b464c8013052e030a03bc08f002a01fc03580370f66016c122803304e2092412580771816027c684801280ef15e4393872b0dfa1e6c649807703861b2c03e407f802a00cc026806b048a023c15480c3002501864b684b10371011602287730b15012e30c849d0bde197a00ac01500d500760668052802b01840f284f500fe016c00e8015009601b40e682a9149e02066e68726809700740368015010200740e6800900c2016c2ba804b094e199c3d487a7145a1da467e81cd07c60f94004805b0f66068c13786e70eb624dc1d78a0a80970f8c1f284dd185e15d43d980950952199c3d38769015a068c137804a815b12a467e40958f660d3c5178a04810300740e68061002a016c2ba84dd0d7e1ea45a981cd00b600244af84a70952137439c875d0d7e1dac61782c5046e1b9404081c902ca2812040c2370e2a137449b89f505da282a030c01500b600742ba85730102073425384a9093a018402d84dd0f660b040048b530f521e9c35f84e70df21da41f28095038a071c037409584e627d414d81728023032406280108103016c2b485730aea007400a8061039a13743d9800901b20b243d487a70f5e0a7c51686f90d5602b404a833706461bbc05a829b02aa02041394095838e0252056cac7003d02560d186b480c309c4047401589ea01fc01d801d039a03cc2b380150086033c32d829700c2079416080e508421074056809481cb010c07780e50836113c00d40ef815636ec07440e596be2a0472e80e2815b2d7c1c88e2b01c632bc591812115150256067804301d202540728d3b0cc50186067865b0086351c00d844f1325005627a807f003a159c00a8061015a082c008803b03ca006c0358cad055209446538a9d03ee16aa056c1e5003600ec6cc806b195a0aa41288ca704022afa030c06109ea01fc01d8015003a073402d84dd01ea079402d835f074a127432f87a70e0a1da422c845f0a8e0f741f380e5037a011c0568d4701de0a4c31281ad065e295207ac01d039a127402d85750f6628543d6874d046903b60aa815301ed018600e80090399005600e81cd002a018204ec27304ee04ec04e4015803a07341608271093a016c2ba857309ba1ecc37c870501da00542a080f501f1005600e81cd093a1ecc02d85730aea03b43b4870509ba0052076c705093a03b207cc45d01f20a7a07ac61908ae09da00ac54708b2071c1f6801481db172c2e6853f08be03b407580f6813b03b411b408185c6071411940618f4e25ca00ec4f501e601fc342801d013a00ea00ec03709ea0f8402d807f01e61a142ba857309ba1ecc03085b70bb6176400e8011008e2a14260811b182a079404782bd0e720cf430d86bf0eba0c1c36b873f134e2b1c17d83c5021e1c3a030c037080a1a142b38a0f142204bc07883990c1214dc009401d89ea016c07985750ae61374212805d0bb617640088061006e0f9c02d87b30e521c1439c80f5142e101c5ec824503ca020400e80e502ba087a030c06100b503e60f2824d005d018601b842500ba1ccc56e832707ce10ac255875d0b6e13743d980610a3d03d638284670e0a1ce45ec824d078903ce02d80570ad200ca01fc05b0ad6015a01ec03f007901f630c807c81e3115424740ef88aa0dfa074c47b0375038e23b81ba81bf041c0dd40dd88fe06ea06dc4830375035e24381ba81ab11a40dd40d381fe06ea068c1050375033e24081ba819b12140dd40c9897206ea062c4b5037503061bc81ba817f0dc40dd406380c606ea05ec3f90375010e1f981ba807b00f402140bb87c20ada05cc52b03f902de1c483d280530f8406a4021804200a2028c0510ffd02c6010842e815b12245ee40ab88ea06ea054c47d0375029e16d805700b600cc50a8ac9128100260048b868147002408b409d801204d204bc00902190176004805c812b002407c40918012028a047c009032d01be004806e80cb0024032408d8012078203fc009103901c60048ebc80db002453440698012363a02fc0090d1d016e00488d880af002446f404f80121a2a026c00911c9011e00488ba80770024456403380122342012c009008e239400681cd00ae) (ReplayFast.packedGroup 6 0x9440354023832201aa010c06b0166010c2278e51083e036c06e831100a629f40c380df00a1007e2dc856b190a089c56381c8803b0734001800100120066036893c802f04dc22c40038006009200ac00300d10046001804c80170fb41f782eb0572070c00a845e800701ac00980030016004429884288007000c01b801103ca023c03c803b001613d41f0800100b6138404b8781067a1adc00987470e4e0c0c3b680490816005c02b85b900462c2c2a2804101420d840e380b0802f167c02240118026094415480c30017000c01b8079007600cc005842507c21ecc26d80110a7a003402b801703ca023c15f86b7067a1afc39c878100261a9c4928309060e1bec38087490e661c9c0db8049063a102c0b68059046e027404f801b0e221ba409d80a30656072c0a889a70bda254200bc0130022005c00d40118066136c001803700f200ec00583e100b6004404780130122025c35b861b067a1d4439387450eee1d743b686d7060e102c024809f00321a146a5801b089200e4303813c8033079415f805b0066136c02b808d0b72068c01e802e80230004008401589360192005c00b00fa006a005c0130066011c001803700f200ec1f0805d0036136c00a800d00ae005c0f2808f001638ca00bc003006e01e41548251002201cc19c826104be159c073812d01e2060c06280a4802b00cc26d8003006e01e401d83e10f66000402d801103ca023c04882bf02c61d1402a40118066000c01b807900760f84154825104c2097c04f817b08161d5c4a8400780560752001c06b0006004400386c100250046008807900d600540e6803b006612741f08118802b004403c81cd007607941f0882d0552094403a87a88023000c0088007002a01ac2948428802300440354015800e000c2c780210006001c2c7803f1a8e03840318015003226340ee80171ba500666a3829103ae007432d40158b1e00fc6a3801f0152075c0608366802301b401981cd000e000c2c7801903ca136c009801b004e033405f865b052e00443318a990f4e0f7400a4011892e017405e8010804f00c42c78bf3195e035c029823b00e20634674825f035202943128e6d018220340da4021819a02fc05c8b6f00c5007e00880e3003b035c02940198b1e00fc1548cad0b86035c0668be8800701ac00e80070006167c00981911382189400d801904c5007603c803b003a07340198007004e17ac1f0849d00b61ecc0048ac512be012c3d487a70f5a02ec043872b0ed21d345978407073e321402484cf060e042c0b481bf00dd00760e680090066016c0038079004e007403c803b039a001c06380130f521e9c3aa8769190a006c035802103ca07040e3801f12a100760358079039a001c013805b168600240e6800700f2031c3d487a700261afc3b48245011e32141548021037a0a4c0698aa100fe02ac00e40358f66011c02e8095006a286428080850f521e9c39587350ed22cbc5da8c850a860c9c0b48082804309441548261087a097c05780cd1ccd001e02f8021009e001c035404f809e01e401d80570f66008429e81cd0066024c04583e10cbe29843d487a70f56012c04387550e5628b42bf87050efa26844d4840f08b22d8401e81670196044c17687ea8117008402f808a8127008402f81cd093a022a008c0cd0021022e018806a809f015c2df81cc8063312406b80cd17e62b92010c00100ae073416d805f00b6008402787a70f5228b403c803b0062109427087b300da1f0c27080931486022c5638258809f013c47e80ad03c900c602d80950062023a010c05b09c2073416d800100f2015c01980930042109404d87a90f4e1eac3aa8a2d0ed21df454984fd14863214081816103e21c3c36d817e813703240e640218066016c270800100ae011c02e8a190d4a029c3b38bcd0f4e1eb40b282310e9a0082018c03100d5008601d804700ba0f7c04d8b510e72021401040ad9a8602b406b897880ff0aa403f40cb895e0ebc22c40c985b6031e036866080471ecc000805b0b72008a062c4ef06de157205cc0bf01d200fe01f80d10ba901fe03f8cac815709940c38265031a1f1a040c3f1088901fe32c899700bd01c61578d6e80cb127c11b404f958a0732017c1e500b600042a281c50a861ecc011835f005e0a6c127806e808b14ac19f403f81a600fc58e80de807f0304277855c802f189427780df0525002e194800a802b131c0744011817e02aa001c52b002500062b380150066000418f80030036113c07e400384da004a000c011039a005400b803700b6138401f80570ade15b402784250076025c3ae84e107c21afc3b586c30daa1e0439385b90f660cf42058045093e126c032800100060d8417384610a8e149408982130609019618687070e1a0cac521404587c211645ec83610089013e01d83e10f66011c02e8071067a0fa439f878117b21c9c2058045861a044c0c4403f802a009c2b3803302f2006a013c015006614a4035805b0022073401b8017002a00cc01d83e109c2159c00981910a2e0c0c19e401180fe00ec32e8017002a00cc02d87b30ace002400980c5004e0254008804d009e00fc2bc85770a56019410582390c2601141e682970ebe1924253879f01da135a032c03b0cba002402d809500660314008804d010214ac02783690476078c032829701710206019852b0101)) (q (ReplayFast.packedGroup 4 0x1cac01d800700461abc6058303013e00c42d08026800f00443d98003006e003402d84e1000217ac01986450f361e743cf872b0eda1d341cf807900760f840038047058e288c08e8720800f00443d98003001a00040198079007600dc1f0805b0c8a1e743b6839f0f3628b43aa87950bd6109400c849f18fe089c0038b00803300443d984e10872092c12483e10c8a1e743b6839f0f3e1d343ca86fd0f3628b4232802906c20bac3878427065617240d285248017004c0018037001a016c0008009004a00b400d400980221ecc322879d0eda0e7c3ca86fd0dee13840f2808f01220a7415f81af04e603ac0e081c7038a002a001c011003a004400181cd003200040048502803306840174003839a008400180010012004400c81cc805f00bc01a8033039a17ac00887b3008e12b41f380670a0201ec01c82c50ba20ad464c87ad0542042c4a9403980220f9c28084ad00ce00e435187470f4e235c1588c26807300443d98587046a02d40308744806b0734019802f0042000c02d80010012011c01d83df09b600d2010c0390042006a017c01b0026004401c8025039a01b401680030002002449e402d805a00ba01cc1e5007201e40014039802207340008009099900c6022806a805f0204035402d805a01aa015c09900d5009e53e806a804b) (ReplayFast.packedGroup 3 0x4009802b0035000600087b30022000c01980150af6136c01b800704e201e401d843911e619141258249060e0c243cd879d0f2a0c5c0028a2d0efa1db410786fd0dd21c6c0ec806f00120d942dc8103003d00261f080171731001e000801100061ecc00a8037006615ec0f2808f1d4a0a7415f81af001e1e6c3ce8795045e1d54516877d0dee25440ec827302c20ae2001c05700030044001800d0002016c01b85eb000e13d4004804700ba0f9c35187330e8e006c03b803b0c8a119451180890f360d8439580b7144900260098011000600dc006805b0002002c00486450f36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465802 : (runProg 6 (evenMask 217) (s2465802,get4 s2465802 0) p2465802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h100 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465802 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3958,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1099 70),(R u121 Z2109 121),Z2899⟩,⟨⟨(R u1 Z376 1),(R Z4053 u26 26),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1460,Z2361,(R Z3263 u125 125)⟩,⟨Z618,Z1687,(R (R Z2567 u52 52) u58 58),Z3616⟩,⟨Z872,Z1905,Z2767,Z3833⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3978,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1150 71),(R Z2168 u122 122),(R u121 Z2938 121)⟩,⟨⟨Z428,Z4089,Z428,Z428⟩,(R u32 Z1496 32),(R u48 Z2387 48),Z3328⟩,⟨(R u70 Z667 70),Z1736,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3691⟩,⟨(R u51 Z911 51),(R u70 Z1951 70),Z2791,Z3879⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4007,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1214 u96 96),(R u100 Z2251 100),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u27 Z493 27),Z4133,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u32 Z1538 32),Z2427,Z3390⟩,⟨(R u71 Z721 71),(R u100 Z1837 100),Z2710,Z3739⟩,⟨Z1013,(R u71 Z1999 71),(R u51 Z2812 51),(R Z3907 u26 26)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z4029 u12 12) u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1318 u92 92) u122 122),(R (R Z2301 u46 46) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z578 u92 92),Z4163,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u32 (R u28 Z1599 28) 32),(R u57 (R u51 Z2499 51) 57),Z3496⟩,⟨(R u1 Z798 1),Z1869,(R Z2750 u125 125),Z3789⟩,⟨(R Z1051 u69 69),(R u57 Z2070 57),(R Z2853 u115 115),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3962,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1105,(R (R Z2139 u44 44) u46 46),Z2906⟩,⟨⟨(R u1 Z386 1),(R Z4059 u26 26),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1468,Z2372,Z3301⟩,⟨(R Z627 u69 69),Z1710,Z2580,Z3633⟩,⟨Z878,(R u6 Z1918 6),Z2776,Z3840⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3982 u20 20),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),(R (R Z2191 u44 44) u59 59),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z453,Z4118,Z453,Z453⟩,Z1514,(R u48 Z2392 48),Z3337⟩,⟨(R u70 Z674 70),(R u51 Z1763 51),(R u100 Z2685 100),Z3708⟩,⟨(R (R Z948 u91 91) u115 115),(R u7 Z1965 7),Z2796,Z3883⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4011,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 (R u27 Z1231 27) 57),(R u100 Z2258 100),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z507,Z4138,Z507,Z507⟩,(R u27 Z1547 27),(R Z2432 u112 112),Z3425⟩,⟨(R u71 Z729 71),(R u100 Z1841 100),Z2727,Z3760⟩,⟨(R Z1025 u5 5),(R u71 Z2004 71),(R u51 Z2819 51),Z3917⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4034 u20 20),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u28 (R u27 Z1324 27) 28),Z2306,Z3242⟩,⟨⟨Z586,Z4167,Z586,Z586⟩,(R u1 Z1647 1),(R u121 Z2519 121),Z3524⟩,⟨(R u1 Z809 1),Z1880,Z2754,Z3803⟩,⟨Z1057,(R u57 Z2078 57),(R Z2858 u115 115),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3970,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1118 7),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2910⟩,⟨⟨(R u65 Z403 65),Z4079,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1478 u125 125),(R Z2378 u112 112),(R (R Z3316 u96 96) u112 112)⟩,⟨Z633,(R u100 Z1721 100),(R Z2589 u122 122),Z3651⟩,⟨Z886,(R u70 Z1938 70),Z2782,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3993,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 Z1178 32),(R Z2196 u59 59),(R (R Z3050 u91 91) u115 115)⟩,⟨⟨Z460,Z4122,Z460,Z460⟩,Z1526,Z2399,Z3373⟩,⟨Z682,(R u100 Z1777 100),(R u100 Z2689 100),Z3716⟩,⟨Z989,(R u7 Z1973 7),Z2802,Z3896⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4016 u12 12) u26 26),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1249 121),Z2265,Z3199⟩,⟨⟨(R Z525 u91 91),(R Z4150 u60 60),(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1581 u91 91) u96 96),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3446⟩,⟨Z739,(R u100 Z1847 100),Z2733,Z3775⟩,⟨Z1034,(R u48 Z2025 48),(R u51 Z2824 51),Z3922⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4041 u20 20),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1428,Z2315,Z3247⟩,⟨(R Z601 u5 5),(R u65 Z1673 65),(R u121 Z2532 121),Z3550⟩,⟨(R u65 Z828 65),Z1886,Z2758,Z3810⟩,⟨(R u6 Z1069 6),(R u121 Z2093 121),(R (R Z2881 u52 52) u64 64),(R Z3943 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3974 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1142 71),Z2161,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z411 65),Z4085,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1483 32),(R u48 Z2383 48),Z3320⟩,⟨(R u6 Z650 6),Z1727,(R u51 Z2606 51),Z3666⟩,⟨Z895,(R u70 Z1946 70),Z2786,Z3875⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3998,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1196,Z2219,(R Z3099 u122 122)⟩,⟨⟨Z469,Z4128,Z469,Z469⟩,(R Z1531 u96 96),Z2421,Z3382⟩,⟨(R u7 Z706 7),(R u100 Z1828 100),(R u100 Z2693 100),Z3722⟩,⟨(R Z1002 u92 92),(R u71 Z1988 71),(R u51 Z2807 51),(R Z3903 u12 12)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4023 u12 12),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1261 121),(R (R Z2297 u46 46) u61 61),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z574 u92 92),(R Z4159 u60 60),(R Z574 u92 92),(R Z574 u92 92)⟩,(R (R Z1585 u91 91) u96 96),Z2488,Z3488⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1851 100),Z2742,Z3782⟩,⟨Z1041,(R u100 Z2049 100),Z2840,Z3930⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4046 u20 20),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1455,(R Z2326 u125 125),(R Z3258 u125 125)⟩,⟨Z610,(R u65 Z1681 65),Z2551,Z3591⟩,⟨Z840,Z1895,Z2762,Z3827⟩,⟨(R u70 Z1091 70),(R u121 Z2102 121),Z2890,(R Z3947 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3959,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1100 70),Z2112,Z2900⟩,⟨⟨(R u1 Z379 1),(R Z4054 u26 26),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1462,Z2362,Z3291⟩,⟨Z619,Z1693,Z2570,Z3619⟩,⟨Z873,(R u6 Z1909 6),Z2768,Z3835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3979 u12 12),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),(R Z2169 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R (R Z442 u12 12) u26 26),Z4113,(R (R Z442 u12 12) u26 26),(R (R Z442 u12 12) u26 26)⟩,(R u32 Z1497 32),(R u48 Z2388 48),Z3331⟩,⟨(R u70 Z668 70),Z1744,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3692⟩,⟨(R u51 (R u27 Z913 27) 51),Z1952,Z2792,Z3880⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4008,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1215 u96 96),Z2252,Z3158⟩,⟨⟨(R Z496 u12 12),Z4135,(R Z496 u12 12),(R Z496 u12 12)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2429 u112 112),Z3410⟩,⟨(R u71 Z723 71),(R u100 Z1838 100),(R Z2721 u61 61),Z3756⟩,⟨Z1015,(R u71 Z2000 71),(R u51 Z2813 51),(R Z3908 u26 26)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4030 u12 12),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1319 u92 92) u122 122),(R Z2302 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z579 u92 92),Z4164,(R Z579 u92 92),(R Z579 u92 92)⟩,(R (R u32 Z1611 32) u64 64),(R u57 (R u51 Z2502 51) 57),Z3517⟩,⟨(R u1 Z800 1),(R Z1874 u5 5),(R Z2751 u125 125),Z3791⟩,⟨(R Z1053 u69 69),(R u57 Z2072 57),(R Z2854 u115 115),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1110,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2907⟩,⟨⟨Z391,(R (R Z4060 u26 26) u60 60),Z391,Z391⟩,Z1471,Z2374,(R (R Z3313 u96 96) u112 112)⟩,⟨(R Z628 u69 69),(R Z1715 u36 36),Z2583,Z3641⟩,⟨Z880,(R u6 Z1921 6),Z2779,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3983 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1158,(R (R Z2193 u44 44) u59 59),(R u121 Z3026 121)⟩,⟨⟨Z454,Z4119,Z454,Z454⟩,Z1516,Z2393,Z3339⟩,⟨(R u70 Z676 70),(R Z1768 u36 36),Z2686,Z3710⟩,⟨(R (R Z949 u91 91) u115 115),(R u7 Z1967 7),Z2797,Z3884⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4013,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 (R u27 Z1232 27) 57),Z2259,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z513,Z4139,Z513,Z513⟩,(R u27 Z1553 27),(R Z2433 u112 112),Z3441⟩,⟨(R u71 Z730 71),(R u100 Z1843 100),Z2729,Z3761⟩,⟨(R Z1027 u5 5),Z2005,Z2820,Z3918⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4037 u20 20),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u28 (R u27 Z1330 27) 28),Z2307,Z3243⟩,⟨Z590,(R u1 Z1649 1),(R u121 Z2522 121),Z3525⟩,⟨Z814,Z1881,Z2755,Z3805⟩,⟨(R u6 Z1060 6),(R u57 Z2080 57),Z2859,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1122 7),Z2150,Z2911⟩,⟨⟨(R u65 Z405 65),Z4080,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1479 u125 125),(R Z2379 u112 112),Z3317⟩,⟨(R u6 Z638 6),(R u100 Z1722 100),(R Z2591 u122 122),Z3661⟩,⟨Z889,(R u70 Z1940 70),Z2783,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3995,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1186 u20 20),Z2202,Z3083⟩,⟨⟨Z463,Z4123,Z463,Z463⟩,(R Z1528 u96 96),Z2401,Z3375⟩,⟨Z686,Z1783,(R u100 Z2690 100),Z3718⟩,⟨(R Z998 u92 92),(R u7 Z1976 7),Z2803,Z3900⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4018 u12 12),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1251 121),(R u100 Z2269 100),Z3200⟩,⟨⟨(R Z526 u91 91),Z4151,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1582 u91 91) u96 96),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3456⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1848 100),Z2736,Z3776⟩,⟨Z1035,(R Z2034 u36 36),Z2834,Z3925⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4043 u20 20),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1450 u61 61),Z2317,Z3255⟩,⟨(R Z602 u5 5),(R u65 Z1675 65),(R Z2537 u115 115),Z3575⟩,⟨(R u65 Z830 65),Z1889,Z2759,Z3817⟩,⟨(R u6 Z1077 6),(R u121 Z2096 121),(R (R Z2884 u52 52) u64 64),(R Z3944 u12 12)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3975,Z35,Z35⟩,(R u71 Z1144 71),(R Z2164 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z412 65),Z4086,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1484 32),(R u48 Z2384 48),Z3321⟩,⟨(R Z656 u46 46),(R u100 Z1730 100),(R u51 Z2610 51),Z3670⟩,⟨Z896,(R u70 Z1947 70),Z2787,Z3876⟩⟩,⟨⟨⟨Z188,Z4001,Z188,Z188⟩,Z1202,Z2220,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z472,(R Z4129 u60 60),Z472,Z472⟩,(R Z1533 u96 96),Z2422,Z3384⟩,⟨(R u71 Z714 71),(R u100 Z1832 100),(R Z2695 u115 115),Z3733⟩,⟨(R Z1003 u92 92),(R u71 Z1993 71),Z2808,(R Z3904 u12 12)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4025 u12 12),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1263 u91 91),(R Z2298 u46 46),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z575,Z4160,Z575,Z575⟩,(R Z1586 u91 91),(R u57 (R u51 Z2490 51) 57),Z3489⟩,⟨(R (R Z791 u96 96) u112 112),Z1852,Z2745,Z3784⟩,⟨Z1043,(R Z2061 u112 112),Z2841,Z3931⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4047 u20 20),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1456,(R Z2327 u125 125),(R Z3259 u125 125)⟩,⟨Z612,(R u65 Z1682 65),(R (R Z2562 u52 52) u58 58),Z3593⟩,⟨Z845,(R Z1900 u69 69),Z2764,Z3828⟩,⟨(R u70 Z1093 70),(R u121 Z2104 121),Z2892,(R Z3948 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1102 70),Z2117,Z2903⟩,⟨⟨(R u1 Z382 1),(R Z4056 u26 26),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1465,Z2363,Z3292⟩,⟨Z622,Z1698,Z2577,Z3620⟩,⟨Z875,(R u6 Z1912 6),Z2770,Z3837⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3980 u12 12),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),Z2170,(R u121 Z2943 121)⟩,⟨⟨Z450,Z4114,Z450,Z450⟩,Z1512,(R u48 Z2389 48),Z3333⟩,⟨(R u70 Z670 70),Z1746,(R (R u51 Z2620 51) u59 59),Z3696⟩,⟨(R u51 (R u27 Z916 27) 51),Z1958,Z2793,Z3881⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4009 u60 60),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1216,Z2253,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z501,Z4136,Z501,Z501⟩,(R u32 Z1543 32),(R Z2430 u112 112),Z3415⟩,⟨(R u71 Z726 71),(R u100 Z1839 100),(R Z2722 u61 61),Z3758⟩,⟨Z1019,(R u71 Z2002 71),(R u51 Z2817 51),Z3911⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4031 u12 12),(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1320 u122 122),Z2303,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z580,(R Z4165 u60 60),Z580,Z580⟩,Z1640,(R u57 (R u51 Z2503 51) 57),Z3519⟩,⟨(R u1 Z804 1),(R Z1875 u5 5),(R Z2752 u125 125),Z3792⟩,⟨(R Z1054 u69 69),(R u57 Z2074 57),(R Z2855 u115 115),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1113 7),(R (R Z2141 u44 44) u58 58),Z2908⟩,⟨⟨(R u65 Z396 65),(R Z4061 u26 26),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1476 u125 125),(R Z2376 u112 112),(R (R Z3314 u96 96) u112 112)⟩,⟨(R Z630 u69 69),(R Z1716 u36 36),Z2586,Z3642⟩,⟨Z882,(R u6 Z1924 6),Z2780,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3984 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1163,(R (R Z2194 u44 44) u59 59),(R u121 Z3028 121)⟩,⟨⟨Z457,(R Z4120 u60 60),Z457,Z457⟩,Z1517,Z2394,Z3341⟩,⟨(R u70 Z677 70),(R u100 Z1773 100),(R u100 Z2687 100),Z3712⟩,⟨(R (R Z950 u91 91) u115 115),(R u7 Z1968 7),Z2800,Z3885⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4014,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),(R u100 Z2263 100),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z521 u91 91),Z4148,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1575,(R u48 Z2444 48),Z3443⟩,⟨(R u71 Z732 71),(R u100 Z1844 100),Z2730,Z3762⟩,⟨(R Z1028 u5 5),Z2011,Z2821,Z3919⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4038 u20 20),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u27 Z1336 27),Z2309,Z3244⟩,⟨Z596,(R u1 Z1653 1),(R u121 Z2523 121),Z3545⟩,⟨(R u65 Z821 65),Z1883,Z2756,Z3806⟩,⟨(R u6 Z1063 6),(R u57 Z2081 57),Z2863,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1127 7),Z2154,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z408 65),Z4081,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1480 u125 125),(R Z2381 u112 112),Z3318⟩,⟨(R u6 Z641 6),Z1724,(R Z2592 u122 122),Z3663⟩,⟨Z892,(R u70 Z1941 70),Z2784,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3996,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1190,Z2217,Z3084⟩,⟨⟨Z466,Z4125,Z466,Z466⟩,(R Z1529 u96 96),Z2419,Z3376⟩,⟨(R u7 Z688 7),(R Z1798 u115 115),Z2691,Z3719⟩,⟨(R Z999 u92 92),(R u7 Z1977 7),Z2805,Z3901⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4021 u12 12),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1252 121),Z2276,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z562,Z4152,Z562,Z562⟩,(R (R Z1583 u91 91) u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3481⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1849 100),Z2738,Z3778⟩,⟨Z1037,Z2040,Z2835,Z3926⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4044 u20 20),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1451 u61 61),(R Z2323 u125 125),Z3256⟩,⟨Z607,(R u65 Z1676 65),Z2541,Z3579⟩,⟨(R u65 Z834 65),Z1890,Z2760,Z3823⟩,⟨(R u70 Z1086 70),(R u121 Z2098 121),Z2886,(R Z3945 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3976,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1146 71),(R Z2166 u122 122),(R u121 Z2936 121)⟩,⟨⟨Z417,(R Z4087 u60 60),Z417,Z417⟩,(R u32 Z1485 32),(R u48 Z2385 48),Z3325⟩,⟨(R u70 Z661 70),(R u100 Z1731 100),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3689⟩,⟨Z897,(R u70 Z1949 70),Z2788,Z3877⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4002,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1210 u96 96),Z2221,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z474,Z4130,Z474,Z474⟩,Z1534,Z2424,Z3385⟩,⟨(R u71 Z717 71),(R u100 Z1833 100),Z2700,Z3735⟩,⟨Z1004,(R u71 Z1994 71),Z2810,(R Z3905 u20 20)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4027 u12 12),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1312,(R (R Z2299 u46 46) u61 61),Z3211⟩,⟨⟨(R Z576 u92 92),Z4161,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u32 Z1589 32),(R u57 Z2493 57),Z3491⟩,⟨Z792,Z1860,(R Z2747 u125 125),Z3786⟩,⟨Z1045,Z2064,Z2846,Z3932⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z4049 u26 26),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1457,(R Z2328 u125 125),(R Z3260 u125 125)⟩,⟨Z613,(R u65 Z1684 65),(R (R Z2563 u52 52) u58 58),Z3596⟩,⟨Z852,(R Z1901 u69 69),Z2765,Z3829⟩,⟨(R u70 Z1095 70),(R u121 Z2106 121),Z2893,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1103 70),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2905⟩,⟨⟨(R u1 Z385 1),(R Z4058 u26 26),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1466,Z2365,Z3295⟩,⟨Z625,Z1701,Z2579,Z3632⟩,⟨Z876,(R u6 Z1915 6),Z2771,Z3839⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3981 u20 20),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),Z2185,(R u121 Z2944 121)⟩,⟨⟨Z451,Z4116,Z451,Z451⟩,Z1513,(R u48 Z2390 48),Z3335⟩,⟨(R u70 Z673 70),(R u51 Z1760 51),Z2684,Z3707⟩,⟨Z925,(R u7 Z1962 7),Z2794,Z3882⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4010 u60 60),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 (R u27 Z1229 27) 57),(R u100 Z2257 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z504,(R Z4137 u60 60),Z504,Z504⟩,(R u32 Z1544 32),(R Z2431 u112 112),Z3417⟩,⟨(R u71 Z727 71),(R u100 Z1840 100),(R Z2726 u61 61),Z3759⟩,⟨Z1022,(R u71 Z2003 71),(R u51 Z2818 51),Z3912⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4032 u20 20) u26 26),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1321 u92 92) u122 122),Z2304,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z583,(R Z4166 u60 60),Z583,Z583⟩,(R u1 Z1644 1),(R u57 Z2505 57),Z3521⟩,⟨(R u1 Z806 1),Z1879,Z2753,Z3801⟩,⟨(R Z1056 u69 69),(R u57 Z2076 57),(R Z2857 u115 115),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1116 7),(R (R Z2142 u46 46) u58 58),Z2909⟩,⟨⟨(R u65 Z399 65),(R Z4062 u26 26),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1477 u125 125),(R Z2377 u112 112),(R (R Z3315 u96 96) u112 112)⟩,⟨(R Z631 u69 69),(R u100 Z1720 100),(R Z2588 u122 122),Z3644⟩,⟨Z884,(R u70 Z1935 70),Z2781,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3987,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1172 32),(R (R Z2195 u44 44) u59 59),(R u121 Z3037 121)⟩,⟨⟨Z459,Z4121,Z459,Z459⟩,Z1525,Z2396,Z3372⟩,⟨(R u70 Z679 70),(R u100 Z1774 100),Z2688,Z3713⟩,⟨Z981,(R u7 Z1971 7),Z2801,Z3886⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4015 u12 12) u20 20),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1235 57),(R u100 Z2264 100),Z3198⟩,⟨⟨(R Z524 u91 91),Z4149,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1576,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3445⟩,⟨Z735,(R u100 Z1846 100),Z2732,Z3763⟩,⟨Z1032,(R u48 Z2019 48),(R u51 Z2823 51),Z3920⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4039 u20 20),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R u27 Z1348 27) u59 59),Z2311,Z3246⟩,⟨Z599,(R u65 Z1670 65),(R u121 Z2531 121),Z3546⟩,⟨(R u65 Z824 65),Z1884,Z2757,Z3809⟩,⟨(R u6 Z1067 6),(R u57 Z2083 57),(R (R Z2880 u52 52) u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3973 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),Z2156,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z409 65),Z4083,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1481,Z2382,Z3319⟩,⟨(R u6 Z647 6),Z1725,(R Z2593 u122 122),Z3665⟩,⟨Z894,(R u70 Z1944 70),Z2785,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1193,Z2218,Z3095⟩,⟨⟨Z468,Z4127,Z468,Z468⟩,(R Z1530 u96 96),Z2420,Z3380⟩,⟨(R u7 Z701 7),(R u100 Z1826 100),(R u100 Z2692 100),Z3721⟩,⟨(R Z1001 u92 92),(R u7 Z1978 7),Z2806,Z3902⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4022 u12 12),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u121 Z1260 121),Z2294,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z566,Z4158,Z566,Z566⟩,(R Z1584 u96 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3486⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1850 100),Z2739,Z3780⟩,⟨Z1039,(R u100 Z2043 100),Z2836,Z3929⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z4045 u20 20) u60 60),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1454 u61 61),(R Z2325 u125 125),Z3257⟩,⟨Z609,(R u65 Z1679 65),Z2547,Z3589⟩,⟨(R u65 Z837 65),Z1892,Z2761,Z3826⟩,⟨(R u70 Z1089 70),(R u121 Z2100 121),Z2887,(R Z3946 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3977,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1148 71),(R Z2167 u122 122),(R u121 Z2937 121)⟩,⟨⟨Z421,Z4088,Z421,Z421⟩,Z1491,(R u48 Z2386 48),Z3327⟩,⟨(R u70 Z664 70),(R u100 Z1733 100),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3690⟩,⟨Z898,(R u70 Z1950 70),Z2790,Z3878⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4005,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1213 u96 96),Z2222,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u27 Z490 27),Z4131,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u32 (R u27 Z1535 27) 32),Z2425,Z3388⟩,⟨(R u71 Z720 71),(R u100 Z1836 100),Z2703,Z3737⟩,⟨Z1008,(R u71 Z1997 71),(R u51 Z2811 51),(R Z3906 u20 20)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4028 u12 12),(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1317 u92 92) u122 122),(R (R Z2300 u46 46) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z577 u92 92),(R Z4162 u60 60),(R Z577 u92 92),(R Z577 u92 92)⟩,(R u32 (R u28 Z1598 28) 32),(R u57 Z2497 57),Z3495⟩,⟨(R u1 Z795 1),Z1866,(R Z2748 u125 125),Z3787⟩,⟨Z1048,(R u57 Z2067 57),Z2847,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z4052 u26 26),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1459,Z2360,(R Z3261 u125 125)⟩,⟨Z616,(R u65 Z1685 65),(R (R Z2565 u52 52) u58 58),Z3613⟩,⟨(R (R Z866 u20 20) u26 26),(R Z1902 u69 69),Z2766,Z3830⟩,⟨(R u70 Z1097 70),(R u121 Z2107 121),Z2896,Z3952⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465802 ok2465802)
