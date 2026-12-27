import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2471140 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773485231) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 3457393) (lf 6644080675) (lf 6644080675)) (node (lf 68723839311925) (lf 136354475212896) (lf 68723839311925) (lf 68723839311925)) (lf 1761367)) (node (node (lf 647199) (lf 141304358887615) (lf 647199) (lf 647199)) (node (lf 828759099802173576) (lf 917509) (lf 828759099802173576) (lf 828759099802173576)) (lf 11806208975238779568176) (lf 68725718605909)) (node (node (lf 7822230218758660702340) (lf 3277079) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 15033171985) (lf 35737416605737) (lf 35737416605737)) (lf 127008023044291) (lf 122610245099679)) (node (node (lf 2214830101) (lf 3424579) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119897) (lf 117660227125306) (lf 66524279119897) (lf 66524279119897)) (lf 14027448519) (lf 130857387475110))) (node (node (node (lf 1597603) (lf 13577312605488510795824) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 3219847) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138605) (lf 16913350780) (lf 106115557138605) (lf 106115557138605)) (lf 122609976533143)) (node (node (lf 401425) (lf 141304224751809) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 12080021511) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 121510733455565)) (node (node (lf 1253401) (lf 3244321) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 92369177608216) (lf 3959840787) (lf 3959840787)) (lf 1486230763086635074) (lf 1585320401457348688)) (node (node (lf 14832607389) (lf 3260747) (lf 14832607389) (lf 14832607389)) (node (lf 106115288703145) (lf 126456722931776) (lf 106115288703145) (lf 106115288703145)) (lf 101553901283135817486237712) (lf 6778593321))) (node (node (node (lf 1237127) (lf 16711876792) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 1105925) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956091) (lf 1117015867454570708)) (node (node (lf 10134659219) (lf 3293443) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 15301640199) (lf 15906218155) (lf 15906218155)) (lf 14161600707) (lf 9298154428528259072156)) (node (node (lf 119307280490633) (lf 3244331) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464594523139899412) (lf 98967321215016) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5167996997) (lf 9445746396616225063072)) (node (node (lf 14966595743) (lf 3490135) (lf 14966595743) (lf 14966595743)) (node (lf 67624059232283) (lf 17046683720) (lf 67624059232283) (lf 67624059232283)) (lf 14430150867) (lf 62129722662989))) (node (node (node (lf 9887797121271134814212) (lf 141304224653501) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15503581351) (lf 589829) (lf 15503581351) (lf 15503581351)) (lf 12819325103) (lf 121510733439179)) (node (node (lf 46732801155093) (lf 3326221) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 11274616849) (lf 7449600047) (lf 7449600047)) (lf 954875284410613892) (lf 69825364451359)) (node (node (lf 102814874558611) (lf 3359035) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416508055) (lf 105565196386356) (lf 12416508055) (lf 12416508055)) (lf 15906480325) (lf 15839568068)) (node (node (lf 87045020344130017658339344) (lf 3473761) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 102816351084699) (lf 14362214486) (lf 102816351084699) (lf 102816351084699)) (lf 12544200348022960848916) (lf 1135037413930401964)))) (node (node (node (node (lf 548871) (lf 1144045712696983726) (lf 548871) (lf 548871)) (node (lf 87650737709102135901454371) (lf 3424627) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570810909) (lf 15705342052) (lf 68723570810909) (lf 68723570810909)) (lf 12617996332616565440534)) (node (node (lf 1433745) (lf 140754603065534) (lf 1433745) (lf 1433745)) (node (lf 32438747488291) (lf 16912449541) (lf 32438747488291) (lf 32438747488291)) (lf 11806208974138999439392) (lf 53332555767885)) (node (node (lf 47830836387863) (lf 3424537) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 15435874321) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1035945575395639430) (lf 140202699579551)) (node (node (lf 6241361941) (lf 3342661) (lf 6241361941) (lf 6241361941)) (node (lf 66524279021593) (lf 126456320278586) (lf 66524279021593) (lf 66524279021593)) (lf 16040714443) (lf 6913040425))) (node (node (node (lf 172037) (lf 811091) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 3441021) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472861) (lf 17046683760) (lf 139101174472861) (lf 139101174472861)) (lf 999917878962077846)) (node (node (lf 1450129) (lf 1157564759124410560) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 12885426183) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 139103053766813)) (node (node (lf 31338296188951) (lf 3178789) (lf 31338296188951) (lf 31338296188951)) (node (lf 12148170899) (lf 10201137176) (lf 12148170899) (lf 12148170899)) (lf 120410282221763) (lf 1585320401323032608)) (node (node (lf 2214846487) (lf 3178833) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280873) (lf 138551351017536) (lf 136901614280873) (lf 136901614280873)) (lf 123159329751184) (lf 8120770601))) (node (node (node (lf 79791760533807327459983364) (lf 8389615675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10846892702916925472774) (lf 1089553) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823216705567) (lf 1117015867454554264)) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 1916935) (lf 12684992677) (lf 12684992677)) (lf 46734143692867) (lf 53332690034767)) (node (node (lf 7969822190145161576596) (lf 3457327) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447573) (lf 116559507521576) (lf 103916265447573) (lf 103916265447573)) (lf 7315529805) (lf 6913024067)) (node (node (lf 12819095703) (lf 3440987) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558541550665754) (lf 125358553464916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14698602707) (lf 68726792429613))) (node (node (node (lf 1417349) (lf 140754468831420) (lf 1417349) (lf 1417349)) (node (lf 3288670245) (lf 14362001413) (lf 3288670245) (lf 3288670245)) (lf 140200551866527) (lf 122610245066907)) (node (node (lf 86321931657363) (lf 3260687) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 12482723857) (lf 12819243183) (lf 12819243183)) (lf 1026937276964839556) (lf 105785658228184424664121374)) (node (node (lf 120407194820755) (lf 3522875) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819161239) (lf 119858847760436) (lf 12819161239) (lf 12819161239)) (lf 5436465227) (lf 129757741613220)) (node (node (lf 106113677910169) (lf 3195235) (lf 106113677910169) (lf 106113677910169)) (node (lf 846779546229620890) (lf 123159932829786) (lf 846779546229620890) (lf 846779546229620890)) (lf 119311307530389) (lf 69826572574823)))) (node (node (node (node (lf 1204357) (lf 7584211053) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 3375481) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187757) (lf 139653278580836) (lf 106115557187757) (lf 106115557187757)) (lf 12617996332616565440534)) (node (node (lf 1695879) (lf 140203706269886) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 139271) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744817) (lf 68725987057693)) (node (node (lf 118207768879251) (lf 3162395) (lf 118207768879251) (lf 118207768879251)) (node (lf 797232803100295312) (lf 917521) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436416071) (lf 9371954918371161129118)) (node (node (lf 10537361557) (lf 3342663) (lf 10537361557) (lf 10537361557)) (node (lf 12416622745) (lf 138550948364346) (lf 12416622745) (lf 12416622745)) (lf 8781650092566125297862) (lf 8121016393))) (node (node (node (lf 1220741) (lf 1728691) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 3359103) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 119311441764505)) (node (node (lf 1812111379) (lf 3162371) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 14227767303) (lf 4094042157) (lf 4094042157)) (lf 5570617411) (lf 139103322218701)) (node (node (lf 10330428900450345598984) (lf 3211559) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550824099) (lf 123155503644696) (lf 12550824099) (lf 12550824099)) (lf 129206509461699) (lf 123710025179297)) (node (node (lf 4228112411) (lf 3424597) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184537) (lf 14630469704) (lf 136902151184537) (lf 136902151184537)) (lf 6107603027) (lf 131407411765419))) (node (node (node (lf 368657) (lf 2072701) (lf 368657) (lf 368657)) (node (lf 11342766243) (lf 11274616837) (lf 11342766243) (lf 11342766243)) (lf 106115691405487) (lf 104576584825608357357961290)) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 16643981319) (lf 1433647) (lf 1433647)) (lf 55531042054213) (lf 69825498701911)) (node (node (lf 1269787) (lf 3375413) (lf 1269787) (lf 1269787)) (node (lf 828761849185206420) (lf 125355600674856) (lf 828761849185206420) (lf 828761849185206420)) (lf 100344827939109294114947140) (lf 7315693667)) (node (node (lf 1318945) (lf 3277149) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 136353669906516) (lf 105016045559979) (lf 105016045559979)) (lf 14698569875) (lf 130307900350637))) (node (node (node (lf 918828892453732484) (lf 69826438225983) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89462576903014139050622984) (lf 15033171973) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 3178773) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 589841) (lf 16040452267) (lf 16040452267)) (lf 47834058006599) (lf 123710025195679)) (node (node (lf 981871590655615122) (lf 3277119) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954029718) (lf 15704948788) (lf 104465954029718) (lf 104465954029718)) (lf 5302214727) (lf 7449927751)) (node (node (lf 123708011454617) (lf 3391845) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311931) (lf 14630649946) (lf 68723839311931) (lf 68723839311931)) (lf 121510599237829) (lf 69826572574767)))) (node (node (node (node (lf 1335431) (lf 7584210993) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3473785) (lf 1351717) (lf 1351717)) (node (lf 103916399665309) (lf 138553901154406) (lf 103916399665309) (lf 103916399665309)) (lf 122610110881943)) (node (node (lf 927837191354318982) (lf 141304358969569) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 10200743943) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 123709890978005)) (node (node (lf 10671546515) (lf 3490077) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 16912449553) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 53332690051153)) (node (node (lf 12684894365) (lf 3457353) (lf 12684894365) (lf 12684894365)) (node (lf 16711688377) (lf 117660629778496) (lf 16711688377) (lf 16711688377)) (lf 53331750395977) (lf 7584129097))) (node (node (node (lf 73735) (lf 141303956054201) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 3473791) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 136904298930389)) (node (node (lf 5570224147) (lf 3227907) (lf 5570224147) (lf 5570224147)) (node (lf 90673421238059478307651620) (lf 14630469639) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13356277955) (lf 9298167940976811344076)) (node (node (lf 119307280507029) (lf 3408169) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661720085) (lf 10201464856) (lf 33538661720085) (lf 33538661720085)) (lf 1053955576194228418) (lf 8302034753247350751392)) (node (node (lf 6375858207) (lf 3359063) (lf 6375858207) (lf 6375858207)) (node (lf 34638710399027) (lf 1917000) (lf 34638710399027) (lf 34638710399027)) (lf 5839151171) (lf 129758144315562))) (node (node (node (lf 630789) (lf 14020088513050138345532) (lf 630789) (lf 630789)) (node (lf 15503532199) (lf 12482723845) (lf 15503532199) (lf 15503532199)) (lf 12953575583) (lf 104576584825607806998102042)) (node (node (lf 46730922074131) (lf 3195149) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 17046683655) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 52232909938767)) (node (node (lf 10404224882845128286226) (lf 3506485) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416606375) (lf 136350717116456) (lf 12416606375) (lf 12416606375)) (lf 15906480331) (lf 7315693637)) (node (node (lf 35736342732825) (lf 3342687) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (lf 46734814781461) (lf 139104127590573))) (node (node (node (lf 253959) (lf 14093884496544365527102) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 15435874309) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356162593) (lf 53332555817045)) (node (node (lf 117110136316053) (lf 3293461) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 14362001425) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217785703672605851654) (lf 140202833862863)) (node (node (lf 2214830107) (lf 3408193) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542169) (lf 139650057355316) (lf 35737953542169) (lf 35737953542169)) (lf 7449731143) (lf 15973802182)) (node (node (lf 8265006124671624741008) (lf 3342701) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570860077) (lf 125359358771296) (lf 68723570860077) (lf 68723570860077)) (lf 990910679573217428) (lf 140203773485287))))) (node (node (node (node (node (lf 286725) (lf 140203773452495) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 3482023) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311917) (lf 138553498501216) (lf 68723839311917) (lf 68723839311917)) (lf 52232641470487)) (node (node (lf 647215) (lf 141304358756543) (lf 647215) (lf 647215)) (node (lf 828759099802157192) (lf 1089648) (lf 828759099802157192) (lf 828759099802157192)) (lf 11806208975238779568160) (lf 51133398294557)) (node (node (lf 7822230220957683957892) (lf 3326231) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 15033573472) (lf 62125695672361) (lf 62125695672361)) (lf 127008023109831) (lf 140202699612367)) (node (node (lf 4093911069) (lf 3178821) (lf 4093911069) (lf 4093911069)) (node (lf 35737953443865) (lf 119859250413626) (lf 35737953443865) (lf 35737953443865)) (lf 16040730831) (lf 7584145509))) (node (node (node (lf 873787397950718084) (lf 1007715) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 3375485) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138589) (lf 17047568510) (lf 106115557138589) (lf 106115557138589)) (lf 999917878962176198)) (node (node (lf 663569) (lf 141304224555201) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 12080701492) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 139103053766869)) (node (node (lf 18143619768341) (lf 3277089) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482931) (lf 98966247473176) (lf 1482931) (lf 1482931)) (lf 113813212455107) (lf 1585320401457348640)) (node (node (lf 8117414157133615939732) (lf 3342667) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288703129) (lf 15705047104) (lf 106115288703129) (lf 106115288703129)) (lf 123709085573325) (lf 8121098313))) (node (node (node (lf 1368199) (lf 140754200232120) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 1089543) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956079) (lf 1008925627905638552)) (node (node (lf 10403094675) (lf 3326211) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 15301927012) (lf 11879686309) (lf 11879686309)) (lf 14161633475) (lf 9298167940976408625308)) (node (node (lf 119309428007061) (lf 3260715) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608667668) (lf 102265856147496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 6913040483)) (node (node (lf 10671579287) (lf 3539287) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115739) (lf 117661971955796) (lf 34638576115739) (lf 34638576115739)) (lf 14698586323) (lf 62129722662957))) (node (node (node (lf 1286289) (lf 141304224522429) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 1089608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819325087) (lf 121510733439131)) (node (node (lf 46732801187861) (lf 3162383) (lf 46732801187861) (lf 46732801187861)) (node (lf 91277957943850287122169894) (lf 11275477032) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1026932878448541828) (lf 69825364418639)) (node (node (lf 120407060603027) (lf 3391803) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259559) (lf 12080185396) (lf 12819259559) (lf 12819259559)) (lf 15906611405) (lf 15839568036)) (node (node (lf 87046200935750735069642768) (lf 3490145) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 855787295844221098) (lf 136353804124246) (lf 855787295844221098) (lf 855787295844221098)) (lf 1531274456545656852) (lf 9298226494919463764140)))) (node (node (node (node (lf 286739) (lf 1076488969238724782) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3506547) (lf 11208532131) (lf 11208532131)) (node (lf 95507501207548606221221916) (lf 15301738596) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1540282755446358038)) (node (node (lf 1695889) (lf 140754602934462) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 16912523388) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115691421881) (lf 68725987057749)) (node (node (lf 10256524826167014998022) (lf 3473689) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 91882494649641645491191824) (lf 15436226662) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1035945575865442438) (lf 9371954918371161194702)) (node (node (lf 6241624093) (lf 3162439) (lf 6241624093) (lf 6241624093)) (node (lf 11511308769138242289688) (lf 15704997946) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 14966972615) (lf 8121098343))) (node (node (node (lf 303109) (lf 811059) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 3473789) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971885) (lf 138555109113976) (lf 139100905971885) (lf 139100905971885)) (lf 999917328870719638)) (node (node (lf 1712273) (lf 1157564759124213952) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 12886007872) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 123709890928845)) (node (node (lf 10330320810210796666888) (lf 3195173) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1532083) (lf 116558433779736) (lf 1532083) (lf 1532083)) (lf 129206375243971) (lf 123710025212121)) (node (node (lf 4228128799) (lf 3342673) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280857) (lf 139650862661696) (lf 136901614280857) (lf 136901614280857)) (lf 123159329734800) (lf 131407546245323))) (node (node (node (lf 684626317392527492) (lf 8523833435) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144904496058220550) (lf 1187973) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 11732417495893935505438) (lf 1794139)) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 1917063) (lf 15906218149) (lf 15906218149)) (lf 46734412128323) (lf 69825498701915)) (node (node (lf 7969822186296669536392) (lf 3178801) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996881045) (lf 117659019165736) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 6913024035)) (node (node (lf 14966579351) (lf 3490139) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124558541550600218) (lf 126458065109076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14430134467) (lf 13429734148748914294828))) (node (node (node (lf 1417373) (lf 140754468700348) (lf 1417373) (lf 1417373)) (node (lf 3825541157) (lf 14362386518) (lf 3825541157) (lf 3825541157)) (lf 17114325167) (lf 120410684874907)) (node (node (lf 99516071190675) (lf 3293455) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 12483436602) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 123710025195735)) (node (node (lf 120409073901723) (lf 3178813) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954128038) (lf 123157382692916) (lf 104465954128038) (lf 104465954128038)) (lf 5436465223) (lf 1892455)) (node (node (lf 123705863954585) (lf 3228003) (lf 123705863954585) (lf 123705863954585)) (node (lf 855786745484361882) (lf 125358956118106) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510330785989) (lf 62129856897103)))) (node (node (node (node (lf 1335429) (lf 62129856946257) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 3408249) (lf 12013854883) (lf 12013854883)) (node (lf 106115557187741) (lf 15705358438) (lf 106115557187741) (lf 106115557187741)) (lf 122610110882003)) (node (node (lf 1433759) (lf 141304359002361) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 1187847) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728441) (lf 68725718556749)) (node (node (lf 10671562903) (lf 3195163) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544912) (lf 1187952) (lf 864788446912544912) (lf 864788446912544912)) (lf 5436416069) (lf 9371954918370892693662)) (node (node (lf 12684861595) (lf 3375433) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 139650460008506) (lf 16711622837) (lf 16711622837)) (lf 1712209) (lf 8121016361))) (node (node (node (lf 1351813) (lf 1720498) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 3383707) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 136904298930391)) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 14228185172) (lf 7315267629) (lf 7315267629)) (lf 6644359235) (lf 139103322218653)) (node (node (lf 10330428900450345582600) (lf 3227943) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12550824083) (lf 125354526933016) (lf 12550824083) (lf 12550824083)) (lf 129207314800843) (lf 141302345490593)) (node (node (lf 6375596059) (lf 3473749) (lf 6375596059) (lf 6375596059)) (node (lf 136901614182553) (lf 15033172040) (lf 136901614182553) (lf 136901614182553)) (lf 5704933443) (lf 130857723322570))) (node (node (node (lf 630801) (lf 1711436586065690716) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 11275378728) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405471) (lf 104575551798932480008470554)) (node (node (lf 7748434236364146507923) (lf 3178761) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 16644104312) (lf 3288719403) (lf 3288719403)) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 50031738724379) (lf 3391797) (lf 50031738724379) (lf 50031738724379)) (node (lf 846776247694688404) (lf 126455112319016) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432139) (lf 59930162520133)) (node (node (lf 35736342749209) (lf 3342685) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559963) (lf 138552693194836) (lf 105016045559963) (lf 105016045559963)) (lf 8043744303020015894674) (lf 139104127639757))) (node (node (node (lf 253969) (lf 1720444884832075870) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 15033475168) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260913) (lf 990912328639266970)) (node (node (lf 117110136283283) (lf 3195157) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 1187912) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 123710025162959)) (node (node (lf 981886983818403986) (lf 3309887) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104465551376534) (lf 12080513076) (lf 104465551376534) (lf 104465551376534)) (lf 6375989323) (lf 61029808365639)) (node (node (lf 7084274890716363292816) (lf 3457381) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064504365) (lf 136354072559706) (lf 33539064504365) (lf 33539064504365)) (lf 119311307415701) (lf 69826438291535)))) (node (node (node (node (lf 1597575) (lf 7584194641) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 3506553) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100906021045) (lf 139653412798566) (lf 139100906021045) (lf 139100906021045)) (lf 122609976631495)) (node (node (lf 1187857) (lf 141304358969537) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 10201653272) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 123709890977997)) (node (node (lf 14429642899) (lf 3408159) (lf 14429642899) (lf 14429642899)) (node (lf 3557187619) (lf 16912621692) (lf 3557187619) (lf 3557187619)) (lf 43435877294147) (lf 53332690051105)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (node (lf 12416524441) (lf 119859653066816) (lf 12416524441) (lf 12416524441)) (lf 62128917192781) (lf 7584129065))) (node (node (node (lf 188423) (lf 17181909208) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 3506559) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 123709622493337)) (node (node (lf 3422773267) (lf 3252619) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 14630838362) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 8265136760400524181660)) (node (node (lf 119307817394327) (lf 3457321) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782372) (lf 136349643374616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053962173263995074) (lf 9445746397716005191840)) (node (node (lf 86441664369572614550798358) (lf 3408215) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638710399019) (lf 917576) (lf 34638710399019) (lf 34638710399019)) (lf 5839151123) (lf 130857655943338))) (node (node (node (lf 368669) (lf 14020088513050138345532) (lf 368669) (lf 368669)) (node (lf 11745419427) (lf 12483338298) (lf 11745419427) (lf 11745419427)) (lf 17114341567) (lf 122610379350227)) (node (node (lf 46732801122323) (lf 3244301) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 17046757502) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 69825364451415)) (node (node (lf 10404368998033204142098) (lf 3522869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416606359) (lf 138549740404776) (lf 12416606359) (lf 12416606359)) (lf 14832771277) (lf 7315693605)) (node (node (lf 53328528777241) (lf 3375457) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911276715) (lf 125358687682646) (lf 105015911276715) (lf 105015911276715)) (lf 1531274456545771588) (lf 1135037413930598604))) (node (node (node (lf 385031) (lf 1720444884026638398) (lf 385031) (lf 385031)) (node (lf 828759099802173604) (lf 15436128358) (lf 828759099802173604) (lf 828759099802173604)) (lf 35738222010417) (lf 53332555817037)) (node (node (lf 117110136348821) (lf 3162391) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 14362484822) (lf 1450033) (lf 1450033)) (lf 98531217821735768159698950) (lf 140202833862815)) (node (node (lf 1946378261) (lf 3440961) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023605) (lf 105565599039546) (lf 66524816023605) (lf 66524816023605)) (lf 7449862223) (lf 15973802150)) (node (node (lf 8265006124671490523280) (lf 3285391) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570860061) (lf 126458870415456) (lf 68723570860061) (lf 68723570860061)) (lf 972894631594852500) (lf 131407411994831))))) (node (node (node (node (node (lf 155655) (lf 140203773452463) (lf 155655) (lf 155655)) (node (lf 6644097059) (lf 3359091) (lf 6644097059) (lf 6644097059)) (node (lf 68723839311901) (lf 139653010145376) (lf 68723839311901) (lf 68723839311901)) (lf 52232641372183)) (node (node (lf 9961593105864873607174) (lf 140203773386943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 16643981317) (lf 1400875) (lf 1400875)) (lf 11806208975238779502624) (lf 68725718605901)) (node (node (lf 1237015) (lf 3375385) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 15301640209) (lf 62126769446957) (lf 62126769446957)) (lf 963883583311200390) (lf 140202699612319)) (node (node (lf 6241394717) (lf 3195205) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023593) (lf 123157785346106) (lf 66524816023593) (lf 66524816023593)) (lf 13893198023) (lf 8121016421))) (node (node (node (lf 1089541) (lf 1007699) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 3391869) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472885) (lf 16643981424) (lf 139101174472885) (lf 139101174472885)) (lf 999917878962176150)) (node (node (lf 1187977) (lf 141303956119745) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 12482723847) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 121510733455517)) (node (node (lf 31337759301653) (lf 3293473) (lf 31337759301653) (lf 31337759301653)) (node (lf 12550840499) (lf 102264782405656) (lf 12550840499) (lf 12550840499)) (lf 120410416455883) (lf 12986944728738600452128)) (node (node (lf 1302559) (lf 3391821) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 12885819456) (lf 136902151184565) (lf 136902151184565)) (lf 114912791199888) (lf 8121098281))) (node (node (node (lf 1630343) (lf 8523849851) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855876) (lf 139269) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823350956063) (lf 1117012018962530456)) (node (node (lf 12013707411) (lf 3350935) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 15435874311) (lf 12685025453) (lf 12685025453)) (lf 945866985711370435) (lf 1826911)) (node (node (lf 6789122479188201341064) (lf 3309867) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973740197) (lf 105564391079976) (lf 101716973740197) (lf 101716973740197)) (lf 5436448837) (lf 6778806339)) (node (node (lf 12819095707) (lf 3359067) (lf 12819095707) (lf 12819095707)) (node (lf 32439015923739) (lf 119860995244116) (lf 32439015923739) (lf 32439015923739)) (lf 14295916739) (lf 68727060930637))) (node (node (node (lf 1417361) (lf 139104127525053) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 14227767301) (lf 1384489) (lf 1384489)) (lf 17114325179) (lf 121510733373595)) (node (node (lf 83417800140907063963435012) (lf 3211535) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 12080021521) (lf 11879702699) (lf 11879702699)) (lf 1026937276495052932) (lf 69825364418591)) (node (node (lf 120409073885339) (lf 3440955) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819259543) (lf 116560312827956) (lf 12819259543) (lf 12819259543)) (lf 8707854109071898132676) (lf 15369535652)) (node (node (lf 87046201075363972919820304) (lf 3514795) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 855787295844221082) (lf 138552827412566) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510599237843) (lf 1135037413527748780)))) (node (node (node (node (lf 548883) (lf 1144045712696787118) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3539315) (lf 11476967587) (lf 11476967587)) (node (lf 95509714816837451367415836) (lf 136354743648356) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1540278906820018198)) (node (node (lf 1302663) (lf 1153061708313116862) (lf 1302663) (lf 1302663)) (node (lf 1342104577746755618) (lf 17046683653) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 141300197744829) (lf 53332555767837)) (node (node (lf 10256777031044682629126) (lf 3490073) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751783081) (lf 1916945) (lf 106114751783081) (lf 106114751783081)) (lf 44535120453701) (lf 8265145767599913156766)) (node (node (lf 85837127663781805736280084) (lf 3211591) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526453) (lf 12483166266) (lf 12953526453) (lf 12953526453)) (lf 16040714439) (lf 7584145481))) (node (node (node (lf 565253) (lf 679987) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 3506557) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100905971869) (lf 139654620758136) (lf 139100905971869) (lf 139100905971869)) (lf 123709622509781)) (node (node (lf 1204243) (lf 1157564758855778496) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 589831) (lf 7315234859) (lf 7315234859)) (lf 6644342851) (lf 139103322218709)) (node (node (lf 10330428900450345598996) (lf 3227941) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466531) (lf 117657945423896) (lf 1466531) (lf 1466531)) (lf 129207314784459) (lf 141302345490653)) (node (node (lf 6375612447) (lf 3375445) (lf 6375612447) (lf 6375612447)) (node (lf 106115288604825) (lf 14227767368) (lf 106115288604825) (lf 106115288604825)) (lf 1728595) (lf 131407546245291))) (node (node (node (lf 756683911430455428) (lf 8523833403) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10847144907794593103878) (lf 10200743941) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 11732696719620923834398) (lf 52233044189211)) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 917511) (lf 15906349229) (lf 15906349229)) (lf 55531042021443) (lf 53332690034719)) (node (node (lf 7969822190145161576584) (lf 3260721) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163571364) (lf 119858042454056) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497029) (lf 13060754226330580041762)) (node (node (lf 14966841503) (lf 3539291) (lf 14966841503) (lf 14966841503)) (node (lf 94905178115550791936065562) (lf 15705210964) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14430134419) (lf 139104127639781))) (node (node (node (lf 1679517) (lf 139104060407996) (lf 1679517) (lf 1679517)) (node (lf 2751766537) (lf 14630469637) (lf 2751766537) (lf 2751766537)) (lf 17114325151) (lf 999920078253867210)) (node (node (lf 117108257235091) (lf 3326223) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 12885426193) (lf 11745452199) (lf 11745452199)) (lf 43435608825923) (lf 123710025195727)) (node (node (lf 120409073868947) (lf 3277117) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954128022) (lf 125356405981236) (lf 104465954128022) (lf 104465954128022)) (lf 6376005711) (lf 7449927779)) (node (node (lf 106113677893785) (lf 3260771) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548349) (lf 126458467762266) (lf 1548349) (lf 1548349)) (lf 121510330785941) (lf 62129856897071)))) (node (node (node (node (lf 1597573) (lf 62129856946225) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 3424633) (lf 12013887651) (lf 12013887651)) (node (lf 139101174472891) (lf 15435956326) (lf 139101174472891) (lf 139101174472891)) (lf 119311441748167)) (node (node (lf 1695903) (lf 141304359002337) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 1105937) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728433) (lf 68725718556701)) (node (node (lf 118208171548823) (lf 3244315) (lf 118208171548823) (lf 118208171548823)) (node (lf 864788446912512144) (lf 16643981329) (lf 864788446912512144) (lf 864788446912512144)) (lf 44535120437257) (lf 9371950412022486253726)) (node (node (lf 14832345243) (lf 3408201) (lf 14832345243) (lf 14832345243)) (node (lf 12953526441) (lf 12885491776) (lf 12953526441) (lf 12953526441)) (lf 53331750412361) (lf 6912811049))) (node (node (node (lf 1613957) (lf 2039929) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 3408255) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 123709622509721)) (node (node (lf 5570207763) (lf 3195139) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 14362001415) (lf 7315234853) (lf 7315234853)) (lf 6644392003) (lf 139103053717709)) (node (node (lf 88520954929301) (lf 3260711) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 126454038577176) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 141302345474265)) (node (node (lf 4228112407) (lf 3490133) (lf 4228112407) (lf 4228112407)) (node (lf 9150449853405299277976) (lf 15301640264) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 5704933395) (lf 130857723322538))) (node (node (node (lf 237573) (lf 1711436586065690684) (lf 237573) (lf 237573)) (node (lf 11745435815) (lf 12080021509) (lf 11745435815) (lf 11745435815)) (lf 140200686117051) (lf 104576584825608357357961242)) (node (node (lf 1220629) (lf 3227913) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 16912449543) (lf 7449485359) (lf 7449485359)) (lf 97926681079912863791333380) (lf 69825498701903)) (node (node (lf 50031738740763) (lf 3424565) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 15704850472) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 59930162520101)) (node (node (lf 53328528793625) (lf 3211615) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399648939) (lf 139652204838996) (lf 103916399648939) (lf 103916399648939)) (lf 1744981) (lf 139104127639725))) (node (node (node (lf 385041) (lf 1720444884832075838) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 15301640197) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260897) (lf 999919527894007962)) (node (node (lf 99516339658901) (lf 3227925) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 14227767313) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 140202833862871)) (node (node (lf 981886983952621714) (lf 3350935) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 136351522422836) (lf 1515577) (lf 1515577)) (lf 7449731147) (lf 13208364209366475784230)) (node (node (lf 8264866511433774596240) (lf 3424615) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064504349) (lf 138553095848026) (lf 33539064504349) (lf 33539064504349)) (lf 121510330671253) (lf 69826438291503)))) (node (node (node (node (lf 1335443) (lf 7584194609) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3539321) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021037) (lf 1917040) (lf 139100906021037) (lf 139100906021037)) (lf 122609976631447)) (node (node (lf 139273) (lf 141304358772929) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 11274616839) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 139103322218715)) (node (node (lf 14429708439) (lf 3178785) (lf 14429708439) (lf 14429708439)) (node (lf 3557187603) (lf 17046683665) (lf 3557187603) (lf 3557187603)) (lf 50032947060803) (lf 53332689952801)) (node (node (lf 12684861589) (lf 3195211) (lf 12684861589) (lf 12684861589)) (node (lf 16711622825) (lf 123158187999296) (lf 16711622825) (lf 16711622825)) (lf 62128917192777) (lf 8121000009))) (node (node (node (lf 581639) (lf 17181909176) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 3539327) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244527) (lf 136903762026649)) (node (node (lf 5570256915) (lf 3260675) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 15033171975) (lf 11611234469) (lf 11611234469)) (lf 14161584323) (lf 9298167940976811344028)) (node (node (lf 119307280507017) (lf 3162411) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608782356) (lf 138548666662936) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1679437) (lf 9445746397716005126304)) (node (node (lf 10805829787) (lf 3424599) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399003) (lf 16643981384) (lf 34638710399003) (lf 34638710399003)) (lf 6107586627) (lf 1941613))) (node (node (node (lf 630813) (lf 1711436585126035516) (lf 630813) (lf 630813)) (node (lf 127005338427555) (lf 12885426181) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117039) (lf 122610379350219)) (node (node (lf 29139004497941) (lf 3260685) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 10200743953) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 52232909938719)) (node (node (lf 102815008792731) (lf 3178809) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819308711) (lf 139649252048936) (lf 12819308711) (lf 12819308711)) (lf 15906513101) (lf 13134568224772871192612)) (node (node (lf 53330676293661) (lf 3408225) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911276699) (lf 126458199326806) (lf 105015911276699) (lf 105015911276699)) (lf 1531274456545771540) (lf 1135037413930598572))) (node (node (node (lf 647175) (lf 14093884496544365527102) (lf 647175) (lf 647175)) (node (lf 792726454291169416) (lf 1916933) (lf 792726454291169416) (lf 792726454291169416)) (lf 35738221944865) (lf 68725987057755)) (node (node (lf 6641530511650192507012) (lf 3211543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 14630469649) (lf 35737416622121) (lf 35737416622121)) (lf 118211393151171) (lf 122610245099727)) (node (node (lf 4093878299) (lf 3522881) (lf 4093878299) (lf 4093878299)) (node (lf 31339638497305) (lf 12482838586) (lf 31339638497305) (lf 31339638497305)) (lf 100949364644900102929465414) (lf 15503769766)) (node (node (lf 1335331) (lf 3309935) (lf 1335331) (lf 1335331)) (node (lf 35738221977645) (lf 15705309280) (lf 35738221977645) (lf 35738221977645)) (lf 990909030104334484) (lf 131407411994799))))) (node (node (node (node (node (lf 286727) (lf 1144045712696983758) (lf 286727) (lf 286727)) (node (lf 6644129827) (lf 3391859) (lf 6644129827) (lf 6644129827)) (node (lf 68723570810925) (lf 126459138850916) (lf 68723570810925) (lf 68723570810925)) (lf 1540282755446358086)) (node (node (lf 1302673) (lf 140754603065566) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 16644087928) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238511067168) (lf 68725718605853)) (node (node (lf 47830433718291) (lf 3408153) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446953) (lf 15302008932) (lf 62126769446953) (lf 62126769446953)) (lf 1035941177349128326) (lf 140202699579599)) (node (node (lf 4093878293) (lf 3227973) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023577) (lf 125356808634426) (lf 66524816023577) (lf 66524816023577)) (lf 14966972619) (lf 6913040457))) (node (node (node (lf 73733) (lf 1007667) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 3416479) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472877) (lf 16912449648) (lf 139101174472877) (lf 139101174472877)) (lf 972895731106496662)) (node (node (lf 1319057) (lf 1157564759124410592) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 12483354682) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4765294659) (lf 139103053766861)) (node (node (lf 18143619768329) (lf 3359011) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 105563317338136) (lf 12148170915) (lf 12148170915)) (lf 129206509478091) (lf 1585320401457250336)) (node (node (lf 2214846491) (lf 3457359) (lf 2214846491) (lf 2214846491)) (node (lf 101716973658265) (lf 136352327729216) (lf 101716973658265) (lf 101716973658265)) (lf 1008921229322190992) (lf 7583899689))) (node (node (node (lf 40134926082057) (lf 8389615707) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 1187845) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 1117015867454570648)) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 15436144742) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 53332690034775)) (node (node (lf 7969714099905612644488) (lf 3457325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996995733) (lf 11274879016) (lf 103915996995733) (lf 103915996995733)) (lf 6241787981) (lf 6778806307)) (node (node (lf 14966579355) (lf 3391835) (lf 14966579355) (lf 14966579355)) (node (lf 94905178124558541550665770) (lf 123159530176596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14295916691) (lf 68727060930605))) (node (node (node (lf 1679505) (lf 140754468831452) (lf 1679505) (lf 1679505)) (node (lf 3288670247) (lf 14228168788) (lf 3288670247) (lf 3288670247)) (lf 140200551866543) (lf 122610245066955)) (node (node (lf 83418980732527781374738436) (lf 3244303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 12080783412) (lf 11879702695) (lf 11879702695)) (lf 8412670172895966150788) (lf 105784551419033653416149022)) (node (node (lf 102815008776339) (lf 3506491) (lf 102815008776339) (lf 102815008776339)) (node (lf 12013854871) (lf 117659824472116) (lf 12013854871) (lf 12013854871)) (lf 1695823) (lf 129757741613220)) (node (node (lf 106113677910173) (lf 3539297) (lf 106113677910173) (lf 106113677910173)) (node (lf 855787295844155546) (lf 139652339056726) (lf 855787295844155546) (lf 855787295844155546)) (lf 119311307530437) (lf 1957999)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144045712428351662) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3252619) (lf 12013838499) (lf 12013838499)) (node (lf 106115557187765) (lf 138553766936676) (lf 106115557187765) (lf 106115557187765)) (lf 1540282755446259734)) (node (node (lf 1433735) (lf 1153061708313116862) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 17046741118) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744825) (lf 68725987057741)) (node (node (lf 10268893331) (lf 3522841) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766697) (lf 1917073) (lf 106114751766697) (lf 106114751766697)) (lf 4899528773) (lf 9371954918371161194654)) (node (node (lf 10805813403) (lf 3227975) (lf 10805813403) (lf 10805813403)) (node (lf 12416622761) (lf 136351925076026) (lf 12416622761) (lf 12416622761)) (lf 16040845519) (lf 7584145449))) (node (node (node (lf 1122437) (lf 1666398938913718322) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 3539325) (lf 99517413499043) (lf 99517413499043)) (node (lf 7084401006900703232156) (lf 139654889193596) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136903762043093)) (node (node (lf 1543675923) (lf 1157563659344150720) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 1105992) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 123709890928797)) (node (node (lf 10330428896601853558792) (lf 3309861) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466515) (lf 119856968712216) (lf 1466515) (lf 1466515)) (lf 120410416439491) (lf 141302345490649)) (node (node (lf 2080595991) (lf 3391829) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184553) (lf 14362001480) (lf 136902151184553) (lf 136902151184553)) (lf 5839167571) (lf 130307900137643))) (node (node (node (lf 237585) (lf 8255135803) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 10201636888) (lf 96218610196643) (lf 96218610196643)) (lf 12953575611) (lf 51133398278171)) (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 1106032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 7969822190145161560200) (lf 3309873) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163571348) (lf 123156577386536) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315628109) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 3178845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124557991190806554) (lf 14227996756) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14698569923) (lf 130307900350669))) (node (node (node (lf 1679533) (lf 2089087) (lf 1679533) (lf 1679533)) (node (lf 3825606697) (lf 14630821978) (lf 3825606697) (lf 3825606697)) (lf 9371810785588751483038) (lf 999920078253867162)) (node (node (lf 99516339626131) (lf 3490067) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 12886089792) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 140202833862875)) (node (node (lf 837756402579759250) (lf 3162431) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101167016493206) (lf 126455917625396) (lf 101167016493206) (lf 101167016493206)) (lf 7449747535) (lf 6913024071)) (node (node (lf 123708011454621) (lf 3309923) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222026805) (lf 15705260122) (lf 35738222026805) (lf 35738222026805)) (lf 117112149942421) (lf 69826572574799)))) (node (node (node (node (lf 1204359) (lf 7584211025) (lf 1204359) (lf 1204359)) (node (lf 801734203301724323) (lf 3449251) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 103916399665325) (lf 136354877866086) (lf 103916399665325) (lf 103916399665325)) (lf 119311441748119)) (node (node (lf 1695919) (lf 141304359002305) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 1187975) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728417) (lf 105180088500219139439820828)) (node (node (lf 14429659287) (lf 3277083) (lf 14429659287) (lf 14429659287)) (node (lf 1466419) (lf 16644186232) (lf 1466419) (lf 1466419)) (lf 12101424440460528091144) (lf 1843297)) (node (node (lf 10805813397) (lf 3424585) (lf 10805813397) (lf 10805813397)) (node (lf 12953526425) (lf 116561118134336) (lf 12953526425) (lf 12953526425)) (lf 62128917192783) (lf 8121098341))) (node (node (node (lf 1105927) (lf 25233924152) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 3441023) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 136903762043033)) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 14362402902) (lf 7315365933) (lf 7315365933)) (lf 97322144410151951708749891) (lf 139103053717661)) (node (node (lf 84122774184073) (lf 3375401) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661834773) (lf 15704719384) (lf 33538661834773) (lf 33538661834773)) (lf 981897982156300482) (lf 9445746397716005191888)) (node (node (lf 6375596055) (lf 3539285) (lf 6375596055) (lf 6375596055)) (node (lf 1531963) (lf 15435874376) (lf 1531963) (lf 1531963)) (lf 6107619411) (lf 1071986469458493610))) (node (node (node (lf 368645) (lf 1711436586065559612) (lf 368645) (lf 368645)) (node (lf 127005338443943) (lf 12080685108) (lf 127005338443943) (lf 127005338443943)) (lf 12953575599) (lf 104576584816600607743361050)) (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 16912539772) (lf 3154468903) (lf 3154468903)) (lf 97926681115943859833552900) (lf 69825498701855)) (node (node (lf 50031738707987) (lf 3473717) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819308723) (lf 11275206696) (lf 12819308723) (lf 12819308723)) (lf 14832738507) (lf 55531981545509)) (node (node (lf 53330676293663) (lf 3318163) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399648923) (lf 119861129461846) (lf 103916399648923) (lf 103916399648923)) (lf 51132995624981) (lf 139104127590605))) (node (node (node (lf 647185) (lf 1720444884831944766) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 15301910628) (lf 92919941079177) (lf 92919941079177)) (lf 35738356228129) (lf 1810525)) (node (node (lf 117108525703317) (lf 3277077) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 14228267092) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 123710025162911)) (node (node (lf 1286173) (lf 3375425) (lf 1286173) (lf 1286173)) (node (lf 35737953542185) (lf 138550545711156) (lf 35737953542185) (lf 35737953542185)) (lf 6375989319) (lf 131407143297191)) (node (node (lf 8265006124671624773776) (lf 3309933) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570860085) (lf 139652607492186) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573217476) (lf 13503521126143398363182)))) (node (node (node (node (lf 1597587) (lf 7583965233) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021021) (lf 16644915320) (lf 139100906021021) (lf 139100906021021)) (lf 118211661586583)) (node (node (lf 270353) (lf 141304224751841) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 11275395112) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 123709890977949)) (node (node (lf 7895918115861830975622) (lf 3211553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840803) (lf 17046839422) (lf 3959840803) (lf 3959840803)) (lf 50033081278531) (lf 53332555735073)) (node (node (lf 14832345237) (lf 3244363) (lf 14832345237) (lf 14832345237)) (node (lf 16711622809) (lf 125357211287616) (lf 16711622809) (lf 16711622809)) (lf 101553310987325458780586000) (lf 8120999977))) (node (node (node (lf 1122439) (lf 140754200232120) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 57349) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244511) (lf 136904298930329)) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 15033491552) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 9298167940976811278492)) (node (node (lf 119307817394325) (lf 3195179) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363446580124630417428) (lf 139648178307096) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448843) (lf 9445746397715736690848)) (node (node (lf 12819112095) (lf 3473751) (lf 12819112095) (lf 12819112095)) (node (lf 33539064487963) (lf 16912449608) (lf 33539064487963) (lf 33539064487963)) (lf 6107586579) (lf 68727060930661))) (node (node (node (lf 630829) (lf 141304224653533) (lf 630829) (lf 630829)) (node (lf 15503515811) (lf 12885991488) (lf 15503515811) (lf 15503515811)) (lf 140200686117023) (lf 122610379350171)) (node (node (lf 46731190542357) (lf 3293453) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 10201735192) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 120407194837147) (lf 3227961) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308695) (lf 102266661453876) (lf 12819308695) (lf 12819308695)) (lf 14832738501) (lf 130307497435301)) (node (node (lf 53330676293657) (lf 3440993) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911211163) (lf 15705227350) (lf 105015911211163) (lf 105015911211163)) (lf 1531270608053633044) (lf 1067481769849749676))) (node (node (node (lf 385055) (lf 141304358887647) (lf 385055) (lf 385055)) (node (lf 828755251310133384) (lf 1917061) (lf 828755251310133384) (lf 828755251310133384)) (lf 35737953509409) (lf 53332555816989)) (node (node (lf 7822122132367603810436) (lf 3227927) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446959) (lf 14630920282) (lf 62126769446959) (lf 62126769446959)) (lf 127007486173379) (lf 140202699612375)) (node (node (lf 6241361947) (lf 3547567) (lf 6241361947) (lf 6241361947)) (node (lf 66524279119913) (lf 116560715481146) (lf 66524279119913) (lf 66524279119913)) (lf 14027448523) (lf 130857387475110)) (node (node (lf 2885984291) (lf 3342703) (lf 2885984291) (lf 2885984291)) (node (lf 35738221977629) (lf 15033303136) (lf 35738221977629) (lf 35738221977629)) (lf 990910679573102740) (lf 140203773485263))))))
set_option maxRecDepth 524288 in
private def p2471140 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ec377863914da29942db85de9a1729040128d09865e0cb40114d07948a000c51f8085049a239c507893299cb33641238129035e041402a8a45000228fc6708a85021a333447e88ff1202295445b88bb117e244c473893502b2056c18c8ced109e2544468896119ca021416e83c707ee0fbc5448a5d1a0b2284681c399107933960018a3f010633941264d01999a33fe6768a5499fb0c6419f4cfb82b2213c0ad4cf9878e33de468896099eb0cac678837299e7291c520839906e2116422b809899e3291c520846308c20262677c89710cd33b618c8ceb805600a419f4ce9873220fa673c7cd10d1336666c8ce58f1e2a02671c9bd142e28da670c7a914c1337e473898f941e263a66ec08519aa239266dc5b70db213dc3034cd1871a334266cc2d700ae000c51f824d19aa24c266bc60709d61df266ac8b7127e0a2a669c5b10bbd329e653895299a310942514ccf922e22fc4a1828a999b0c8c1c9836e99970c1c5404cc9884a21a2663c9fb1285331618c83f70675330e0d086bf0aae158c3dc4cc1913218fc41f4cbf89be17cc1a98423084201c2655c557195532f62e0862f0c4932ee3b287630ac2138265ac58d196932e6402858d013132de14f87ba996b0bdc04c4cb38ab232c61608070988f311c5fe4caf85320faa656c37306d60e7c08f4cab8ab2219a1ebc83107ae19ba654c5db09d6131c2624ca7944e284a652cb31194703845b54c6781aa1772623cc67188e301263fc33b04321d9a63bc4690e122242637c5c71065319e63f8c0318ee319c14e829f052e2c0c55f8a73109631bc5f485350a6614b463a8023013201c40b683330d523282623c46518ce31dc63f8c030f62311c4444c7f98ee319c14e829f052e2c0c55f8a73108a211c6028be90a6a14cc2968c75004602640388c7f02da0ccc23481a107c9311e6238893180132861f281cd0cdd31fe63b8c67053a0a7c5818abf14e621144238c0517d214d4646802318f305b43374c7798ce0a7c55f8a7318fe31dc4188c7517d2212c6028c79193f11941f24c9d89a2176a64dc0e11933182c2ee8c81990e26e263cca73157e319c14f8c7718ea2fa44238c0319021ecc5ff87cd17f22c0c62f8c7f01a2057463c8797180132065398abf18ce0a7c63b8c7517d2211c601884b180a31fc3d687f910d22ffc6408bfa992f158c3d94c7798ce31dc64ac3e1106532163c18bfa98ef321463b867517d2212c6028c9388ca2242642cabf160631fc63b867517d2212c6028c6b08d2324263bcc7f18ce0a7414f829718ee2fa44258847180a300c6478c851926220c4354c9398fe324619583e4991f1eb443f8868990b1ecc42f888907b620ca63bcb03157e29cc3398c8d180a21146018c770d5201c263fcc67053a0a7c5818abf14e60f6463f8c05190a300c4238be918ea19d4646c7050e060262642cc7f180a319c14b8b0314e6107c63d80710f661fe45ff8bfb1902219c2af8c849917231c4d785dc9913036c2ee4c8791a226b2642c7830ec22fe2641c8d11372181a640c8930f16300263fcc6707b20a7c14b8b03157e29cc422884b18062fa420f807118ef1a9c3398c758ba2173c0114c6d8d4e01c2633cc6716062afc5398c6d180a31fc63587bb18ea0fa41f38331066631dc0114c75957e2c0c6368c0518fe31ac3dd87b518ce29cc63d8c751806211c5f485330132119c63983ea98ff31b46028c6716062afc539846907ce0fac41883310666008c63a87b918f6300c4238be90e0a19d263dc41f18bd31d65818a730a6a14ac5f488471806107c20e807098db319c5818abf14e621144258c0317d231b429a8c6f07d231ce1988333004531be4228c03083e31ba636c7b918be107c35483e9106219ca633cb03157e29cc636819318ce05ac6388c6b180a21146378c0318be1ee2638c7b50f760b342ac807098cf31b40c98b0314e62fa4638884718cd31b6636816d06662fa41f1884b08ca3012636cb03157e29cc63d816b02ca31b4011833107c631cc3da87bb18be14cc6018099108a31d263dca73157e2fa44258c0518f6008c1988c7d88ca0f8a63dcc7b06560f8c6398c770f7531ee5f4884b180a11a419583e298db2c0c55f8a7302d60594632853518be1eec601884518d931e65f481711096211c0ca8c051806224c4354c7796062afc29a853117d202644258c7588ce3012639c1c516062afc53982f701321ffc2c48c050f7221144258c0317d2059462f4c7197d2211c601884b180a1ee45818a7307a6064c20e80710a4e31c40e387b50ff22ffc5fd878b1802224c4454c7197d2212c6028b03157e026440087b498df2c0c53988451096300c5f4841d0a5a01c2636cc0518d720043ff809898d3239446cc061116e2362633cc5f180522c6458800e98cb14d43dc4c6381c6318600780611162287c46b4c5f8faa1f4c0384c5d8a661c0c3364c5b864a103c1f24c598f7e315e200885498ab13445d94c538a5e1312628c00f010a22d451088e4989f23940424c4d90a6312e4648a28989312ec3d94c47912a30f661e8bfe988b172c2e680229887094c3be4c41822e189a61fc2590ef930f63d18bb298772e843c58ba4987308e43b24c3796de1e2c5b94c3597961e2c5e74c339866303460b8783184930ce6198c070f16302a619c7850f2e3052618c031018606440b7808700e1) (ReplayFast.packedGroup 6 0x1c240cc819087629a409481af020a01540158029000228fc6b78d5314ba04341cc8d4511fa0db452a88b7062e0cfc489895902b623344da8cd31abe29926bdc68b0bc535e61d7883c9aa729a40ef8a711af2354c5464d79835e01540008a3f088205640868913144223f26b7c819087604a40d7810500aa00ac0148001147e2a146b78a5d021a351447e8a55116e244c0ac83c31a7535de36288729adf092409481051add35d65238a410b921bfc33786750c56073c44884bf0aae161463585389ae7284c6b8ca27144935be21d802b0052009c23c8475106e35a65098a19118e232c4a9893b068609c452a8d6794a20c8c1c7836c9acb229441d4d2f9a2e254240cca691a5e2a141248129035e041402a8001147e043447d88fd11fe22cc45b88bb123a252c48988e702b220640ad4d5f8c5e21026adc39d1acd33f66ad8d689033015c02a8a45005600a40138d6514a233f453c8ccb14ba07941258a8d0d96357c52a8319067e25444a988d1118e28c449c887d04e2206416a830a9abf092c5468a47148229140158027004a28fc6668d4504c2097c22c8c450132159c28180850c4e18bc5328cd3135a26bc46888c7146224e443e82d504e1092e1cc889b08b60db41b8883104c2092a665c3b7005600a4013847103be29c46a98d5f14aa0c6419f8953118e24e466582709abf18cc5208025064633341c9836d04c2097c6af4cfd94a2048402b8a45005600a4013876b1ad22a3467e8a7103be1b2c52e8d6f14aa0c6419f895112a623444638a31127221f413887e90fea0c2a6b7c399148200941918ccd1a8a0bcc131801d04160d341a88423091a03fc6b6c62f107d33f601580290c6633f46b5c393108135a60e88a411aa629c40ef8a5d0732226c22d836d06e2128419682e704c535961ce8d6514f2359e12c836f1a16140461f4d6580aa29140158029147e356c5468d6514ba07943658d6714aa0c6419f895111a228c443e8d0f8fe6343a6b3ca47148229140128a3f199a351412a825108b2311404c8567010a1fd443e8a3111a226b46698a65197a18bc2c5862699a700b40148cd29acb356c54683b7005600a423881df14e2358467eca5519fa25444688a311ac721d43f48a809ac318cc1ce8a41004a0c8c666836d04aa09446afc46f1abb311437b86249ab70e746a98a7103be29746acc89b1079355e1d2883c9aab17043134d538c66353e44c883a9a5f04a40d7810500aa000451f810d11fa22dc48981591a7e34bc53c4d4d8d9621da697cd2f1a9733845284d4586460e341b64d2f84b234b452a8319005600a412c8d4a9a231e4c5284cdb8e0218aa498ca45147e20dc50888d1146221dc43a857b1a1d223e11c834c84cf00b40148a11142623444638a31135e177c53285c10c5a189436286f51a5d092e5238a4104961c1c38480988497291c520862b0a061ddc04c845f111d092609481af020a091c1338a510492092c4988a85073a0dbc195883d1a22296452e8849109a077c5448a8d112a29c2498c82714a2091c6a642dd8b863512124ca51048e01540018001147e10ec16e8249126222dc489815907860ef41b8839d150a00ac6968a5505af34e419d424b820a06bc094826704962944123802b0052353c542839d199a0dc41b78a55062e0cac41e8a5919b60d0c16b895114f223443bd8a310fce220443a8a8c9a9f04140d7812904ce29446a78317048e01545228001147e34b41b98a55063229640ac8cf508ca244c2b38a8d116e239441b808514220b7c6a04d4f8252099c6a74d51942220da6a7ca51048e04146a6c02b0052352e6968d3c9a9314d433a4cdb87ee0fbc5448a5d1267228441e42d780aa291401580290006000451f834312a223444b089b9078e0b5c1248931126622dc45d891311ce056c66d80849a8f077c53888770d8a1b6c5368d458d3219ba687c7f50109256e467895a8497099c5288247025206bc08280550006000451f810d11fa240469688b7117e2954489893502b2056c124824b0632213c16e82d71a7e2a14676895111a2258468783c707de29726a1cd37135d35064688a3110e934fe3c58a809a7b295469dc33f1a73254c69bc8c71a6b284c41b4d33884e01c2698cd19106d34be43b8a8c9a5b0c8c1c7836e9a5723344da4d29914220fa689c89b1142344a693c33f1a4b26d4691c9e512b1348651389ae9a3f0ea44204d1d909a2a3268dc5c10c5a189437a86eb151a212c5364d199422345e5198a309a031bfc3154cf3999e056a672c67d10ad3366459893d0515099e1238129035e0414016802b005233641338ce519c22a146668a5519e634044128827067e256446689b50bbe29946888a5d03be29c431c883b1a2b226444f8d13951a21145444d1187320dbc41e832b1142343652c8849151134062b38247199a29540a88a4700aa29140158029004a000451f8d0114b20564195891306de0dcc45b8399087611944728a5d151a02140ef82df14e221d451888d112a20d0c1f684011512227c658c86b07d221a43598563196134066668a551a020c644a8895911a223344b089b51a1e29740ef83ef14e234341e34d0f999a295418c839906e210ec41e83c711420fdc5444cf3999a29546798cf514ba29640ef83ef1a0229c44a98959118e23344bc89b50902343601680290876110454688991116)) (q (ReplayFast.packedGroup 6 0x2a342378a71039a1b2c65e87230cf229926ebc393107d37566e589789ba71b546e8c7271b9f15bc4394dcd874a20fa6e5ca2712a537262ef8cd30b5a29b46e3c6eb0c49371641b81331436370e4f2890c9a1f18bc68f4775948a28fc68787749b83232450a4dbf943e24426deca15142e25ea6ddc8770af621d26d9c3ed10d536be1f6840107e2295452c8819864a0f921dcc08502b62394124ca21122501660d78151020a04a4124881900b229741dc8c8d991a116c2278a8d1adf213452c4c8d948e29046b78a89108e21244228a6d14b22a3419583eb1b5e222c1b982ed191935be5238a411aea2964426884f151a29f453688971112222c4008c8c99f701540008cfa877329740e88d6f14e20ee421d845b151a1b446d98a85073234145448877146223444a8883d1b730e642278a59091a2a040158cc514aa0c8c666834d1b6e29443d38a609b6f096411c8a790f0629d26dacda712a136ce3688db2877329c452e8151005600a41dc8a850732360c1b68a55062e20c41958d0b14b224cc54483f7067e36ae4aa88c91452215c33b867d14da29f429a8672877329740158029004e20dc5098a19118e232c4a9893b0772351452a834307da127424f839505f6368a1dcca5d14e20ee40a88dab14b236be195836d09260f926d5cdab1511367e6a28a54877305441dc8d4714aa34ec18b831914b210541f24d3b805600a469d43b980aa29140158029000228fc44b8837151a2a045088a130da223444638a3112a621dc43982e10fde02144728d45116e2954489833f06860ee40ac4d6f94ba074402a8a4500021c5c0f2891d116624440ac815b1ade116c54686db1b6a2a144528daf151200ac6cf8d91198a29526d7c8a5005600a46d78a550632367c19f4db588b62a3421d8db3906e346443b4daf9146291c22b842506460e34251834d06de0b0c13983109adf297401580291ade2a141cc88a51b06127452a83ed1b3e0d0a6b7cd6f1b5e2a226d8c6070af221ca6d7ca5d1b5700ac6a28a551a7233126d4c7ef10e5369e4688a3110ed35be52e802b0052228c6a38a55063234ea6a3c425071a127202cc8190252054408281df14e201646a38a851b56369a6a3cd6f1b5e351c6d48a8c9adf209c01580291ade360c5468a55108a0cfc544889f1b3d36ae6d58daf951236b6424884514b211945464dab948e29046d48a8d08d611b46c6cd8d013136a6426884b14b229b453e8cf10d3a1bb429986709b4f209c01580291a7a35a6191836d071e352a02cc1df10320924094810500b211e423a8d689b4b0e746d1c27114a1368620d83e49ad310ec538802b0052009c6b48837150a360c52a834312a6367c463889912722a34138844114a229646cec39d1b0f0cac1b64d69887600ac01480271ad120761a5876680b301640ef8a711032092409481af02a200ac014881d150a361c5448d9d1b2229546cf84010685367e4ac88cd136a3664532863910753676538889915022a346ca8d9d14a93656015802908020d0c4a889531b2a25526cec899151a2a040a88055148a000451f83230726366c1f683f108fa29640ac8cf107d2244c2b38285116e239404287f110ea0b8c51c8a031291366e44c8a8d1502365c6cc8a650c7221026ccc02d005236226cbc9ad135e26c46cac8d1118e23245188979145221d4240881510a9361e0158029113e351c5468d871b26295419f8343062e0c641f68a591963291c0128cb09b27227c6c8c3931079362e279825914f1351e44f8a47148211ac23680990df2362a40ec05903be29c40948a471482351c546846508d611b452c80991b1a2a241f888371426285446388c9144a25ec42a8481103a2a026c7c2390ec5363637c88951b17221c3ff8a7c98d7137c0384059903204140a8812903be29c46358a8d035e016402a8a45005a00ac0148a3f1a8e2a146c18a551b162a24200834312a2254c4aa895911a2231c46488cd146225e451489b510ea21dc24088570c061b8c36d82d50bbe021434b88e3143e273a6c5c1051b0629546358a8d005600a46c38343067e0fb41f7831707ca29626c4c5af0bbd361e4ac88cd136a25444688a31113e00b401488771076180c31c8d858bbe29926c1c32307260db26a3c819025205440168029106e284450988d1118e28c44d788770c061b6c2ef8a6d14ca170c6a34d8187e2215a6b7c899148e290444588890df21bec04c880505ea29e41b88a81073a1e3c5284c8f919624ea635cc8f150a22645238a411116222437d8c6b14f9359e417895114662812647cc8f148e290444588890df21bec04c88051a7f34fc53c4c8f805600a444a883715022a245098a15118e23244a9897b191e2964195836d07ca0fb41a1848114aa0c1c1c78a50991f00ac1f88cc5090229541838d669033206453481d102a204145238a411ade29c40ef8a5d191e35f4546884d109629645368a7d08a611442e480991aff1bf429986749afb291c520845508ba117c52c809910921c1c5448a7d112e31ac4434c8f991e2a34426884514b22a246bac4151921323e6ba8a6d109e211c52c8a8914fa105444b83e71116323c4444d6f94d206bc0a8810500aa000451f8d7d151a35bc086846511fa296445b884f1226056a6bec84510962a2453685c90d3a1bac3374d6f9aea1bd4536888b108e22545444d538fb2) (ReplayFast.packedGroup 6 0x10946ff48bb800220ea126c02d0052009c0ef8133120e242446388c9135e25ec2f184830cee1a2c1f6886b1511000e25c8506800329a4082802d0052009c00180010c6618bc41c8a7114ca298445d8a5d1142226c5448a8d049a2a0245dc43b005a00a401381df0266241c46389af0bc61a2c5448893151a0f062208d8714b1000600082e3903e2972000ca69020a00b4014802700022a3444c889314e22a240ef8133120e242446388c9135e277c1718cbd1af62992171c6c50dfe1c8c33e8a6c8003000c0da843b14d204145208a45004a000451f844108862964086832b1b060db447f837314aa0e7445d824714a2239c171808511a20f0451887f314f2097c206cc451065000e5348105005a00a4013800314ba2294450889b14e22a245468a81103e18bc5328a61049b1a2c2ce85e3135e231c4ca89dd0a2e1c8427586c50d9633c4315400394d204140168029004e000c319862f14e2299453081df0266241c484890b118e232446589af13be26642f1867914da1724540859d0e4e145c36284eb0c55000e014802700062a3444c889314e22a2454081df02662424464897b090e120c183840114a2347c52a400394d2015c082800314ca29842068a71113e2a24540824d135a234451889c5148200946cb887710ea0fc436287e714b2189453e85ad0b9231145368cb70d02146432b440d805a00a401381df0266241c48488c7119226bc4ef85e30cf229b42e48a810c4a16743628726849b00b40148dc8800729a40828a47148200a40138003000228fc2e08cbd0c4e1b142c58937026606a40ef8a710e5a1bdc2fb809909720b44283876b021a356c206890114a233d445f8a59126a093466549379b4e2412489c41b10d924460b683ea916f1094435481f873221023f9c7f310e510365238a41004a098412f8d5d01310f0636286df19e21892171c02b0052009c49b895104e211cc1a1428d868601664fa885680af0414014802702a206bc02c82e3116e323452e8057103e2a1202bc151191a297467d8911116625ac02b83790706378452a8a51199a360c12c824714f20a34546846511263432146c43b109a21141468a89113e2a0453887e90da221ea02bc151191a2974413805700aa00ac01480270266241c48488c71192254c4bd833f14aa360c21d848307da0f0452c840d193e211454648b7835e0b8c67d8913116e23f40008a3f021933c62e48a6c85c7016408282e31be22a12625c45b1a89207e1c38dc485c701640a8810505c610ec6c18a55103e29741cc8e0506da296418b88311a1620f40158029114a22845388a8907ee36ac1a049f59896255240fc43b02a20de46f383ed077a324452c42e39a1e01640d781051b5e0b8c5468de11b5e226c52e8a8106f20e0c52a8a51199a096440f8a7892931a2c6b08d989287312c4d8481f8f1a2982171c105035e01646878daf1bc20b8c52e88a514e211ee54086d110ee28c446889db0e4e167453042e39b5e0de41c18a5514a2333412c8a791ac6096453c8a5506460dd451888d112ee276c23d848505c62a2444f8a7115021b4440f872685c728c446889ad04b229e412382e31a3e239631c87759b322992171ca37119227d44de8a3111a2276c02a800114e21b44391867d02b6244c53088b709e62394171447b87da0d3411c8a750f062a02146ca3111a225dc02a8a45000228fc52c815919e2244c48b8567116e22fc4728943010a1fd4146848505fe2a02171c60710521dd2146ca391196252402b800308f60a341714daf8052009c0998905121223444648a3112f636bc6c88a551bce37ec5468e011c0f340c52e4dfb804e00a4099890511a228c448488c912f636bc6c88a551bce241c4638953005637ec52e83991c0a29641df833e9c0b113c6c34e0384b21dea700c15107da327c52c83ef1b22295264fc32b193d37ee0138029026624144688a31121223244bd8dfa9bff379c52a4dfb9bf6121a6d7cdaf14ba229444d8a71151a37f636888769b5f054424184871bf62a344498a891b5e0fc42328a589bf701545228001147e21dc43a86e30db60b541dc4d0f80b204146878df19be237e61c4838114a229546fbcd2d1a7f096469f4df58e0e37ce40188869be300a40138dc49bdf1e945288ded84b234b2687c055035e000451f810d11fa22dc489815b02b229a402c8105150a343c21d83bd1b0629546f3837506fa0de45288a5d1ab629e441e88a51142226c5388a89151a2a04365867d0fd21c8c6f5c8731bd3345c4ed4de7805600a40138133068637666e589069a1f2a1402a81af000228fc08688fd116e244c0ad815911fe22ec4738a6900b204146ec83751a1e20f26f2c5690a41378e17980989bc30dd441e4ddf8bc616746eec9b10e52376e46489de9a1f37645228a3f1a1e2294450889b14e22a245468a810d9619f439189db11a228c443c87ef0fe20212687c3b7005a00a452e8379070629545288d831a1e2a34449889911062a245388cbd07e219f453285e31ac326d442b88cd1459343e016802910de35846878a7114ca1b2c33c88770bc6321e6438a309bb300b401480270266241c48488c71192254c4d7897b13be33b452a8ccd1b060bcc6ec8dd70c6618bc5388a650cf2178a6eccdd908b622944508a8d14e22a24365867d0e4537661db8a5d09060fc45448893113e))) (q (q (ReplayFast.packedGroup 6 0x4cc02a8cf514a9015641b8a19119624ec50888d11462297402a8a450056009c51f83231a8a0e3421d836f10ee21d46fe82470dc6079448e88b311c624c40428a7905aa09646d1405784ce00045428057020a2394546802b0052009c41b8a111426286c46888c7119a25844a989af13e228944868d99026629940e881df14e20f2c6b48a55067e0d0c676831710560fb42008a591512225423e43cb948e2904236846508d6296404c86f90796221c2c1873d0cee1ab46c08a88879710ec44a888115120fc442a83cb0f7a0a1448548e580022a14133802b0052009c41b8a111426286c46888c7119a28c44a989af121a36640998a6519620cfc1a1831708ea2392658c001150a099c41b8a13118e26bc6cc8a6514222344518810514aa0c8c6b4843b11cb21dc36d88e484cf0004542810514d2099c658837507020e1c52a8a5d1c0a351452c8d7d1a3932c60008a85106e29a4133810500022a146588a5d19fe2a346be8827005600a450988c712a60cfc6cf4cff904e00ac014884b14da20dc2e48a13118e254c19f8a55109a296467ec325106532c641b8825005a00a40138a131436231c46689af121a177c0998a6503be346c5384267820a00045428a691962099c52e83811a6e254c67acced14b23814678c3951a95099e1c0802b0052009c41b8a131436231c4668953121a0d0c19f813308ea20b40ef826714e1332e47d8a1f123932c60008a8514aa0414540878b1bde29e24f9c56d1b9d24c6191893108760db41c78d1092730c3424c48ed805a00a46bd48c5864a103c1a642e3810a23144764001820a000417189391bc227cc52a8939104e00ac0148027067e20ec4a98959118e233448389b502663664532863914e2077c70349f39b2224e6413802b0052009c6898a5d127229541bc833f12a6231c483813303be33d249cca41004a360c6668323072636b45448893151a21344258a5914da106c1a6820b08f731d441942e3820a0004171812908f6378249ac3f7079111ee1ba802b005211ec52a837914ba2294450889b1c0a29c45448a8d15022964368831907ee0d044a988c714c2277445dc59d0e4d11ee6c18ccd087622ec52e88a5113629c423d8a8c91770e0c528825914f222ec53048e594da11ce2e1883285c70004082805702120b8c41d8e07005600a423981df14e218e45328d9114aa36644d989b5119623344f9895906860cfc1f6840107de0c5c4158a8914b211f6523802d00560094658886910d606543de856300e21d743ec8a7488e700b401480270266241448388d1118e27144d78d9114aa379c23983ed151221ac33b85e314ca18e43518a7114da11e62db86c70ca90b8e015802705c629c4452889f113229745448a81151a239423c8a551b06333419183931ad610ec123863914ca366c6cc83ed08fa26bc1a688c7127209c46db8a5088f300ac014802708020d0c6ca89530876110423c88c714b224e4195836d06e60e741238da291cb227c54488a514ba00a40138133120e231c4d7847314aa23946b544738802379a171c2e3107211cc0ef8a5d1142226c7028a89151a2964368893514aa351421d8dfd146223444a88db888e700a40138133120a2344518847314ba228444d8e0515122a3452c86d11bfa24d46654473804e00a40998909119225ec48288d1146211cc6c1836d14aa0cac6f383ef14b111ce21d84831bfa2a34449846515120fc452c42e388e6077c171493580560c641fb8cc512a2255446888c912c228c451483cd10e6215414287e70f7a242e3da8a7c88e70b8c01380290266242c465893b121223244ef890511a228c40158d6b14aa379c20083ef15122964449832b15022a3436888770e4e21cc21d844308e6165c3f4836d1a0e3692000c10514d2000449a8de1126a29040128d1314ba0de41c18a5514a23334191840d84a2103249accf1126a29c4319883a99f717246e3493599e2209c412802d005600a40138cfb0c5e29942ef89af136a231c466890712b204cc19f81df14aa29741d289351afa2a347028d6e99f720ec678c827104a344c52e8cf119eb34545384cf1948200b40158029004e00940ef8133120e242446388c912a626bc4ef833f0bbe295453285c10c5e32f431386c50e4619dc2fb85f9097203cc011896b864e20ca000ca69020a0004094896b1bc131161ba883e92d7092c319862f14e22994530896b188a2972665ca55191b10ec6c1496b805a00a4450896a988b29841c18a511ab622ec53c496b95122a043458dde926f37742f148bf935e289c4ee48bb8f1a2a02125c375108100065348057020a000445d86330c5e29c4532824b087624d445f8a5c926b24d44da88cd12b20e647028d8319fe296249aca47005a00ac01480250bc619dc3458a8910d6219c1f684250852109c3de8a5500e20d0c3eb85df12ae29d441488cb13e61d7245fc43b005a00ac014802703be04cc4838d83118e2954126c953135e0cfc41685de849718bc532863314e224d4546824d14ba22fc1258cfc926b18cc538862f14ca29841268a5d005a00a401388bf126a178c4d689af11a2231c518899510ee1b1438e86cb0a2e29b427585c90c5524d601580290cee1a2c544886b07da109420a8a5514b20d0c18c8955079223244b248bf805a00a40138133120e231c4d785e30cee1a2c544886b07da) (ReplayFast.packedGroup 6 0x29c052848b15be38d406a88c91c6738741a489ad029a23440828e329c6b029c052814706be053a464c0631496031c081448b80ca018c4648b17107e375c2458465085d38ce4dc860a91930fb421d88c908b62bba464c387106e28445098a1511a2231c46489b9135e25ec3058e1d0246120a718c021003a196c03380630d761bd42e94e2f820a360a716c3ed067538ae377873c9c5316bc2ed4e2781520294712c39d1b2d388e2e8816e9c430e741b74e1f875220f270ec5af0bb9386e05480a506ea365a70cc25f0f01385e12f877c9c2b1a7443548bb83be22ea709c5390ce925f62208d4c919f233c4be4e118da221ca707c5af0d1617744a1885a9c1b0e4c191834c9c170dd441b4e098b7222c2703c6c50cd938062d985b518c137fe1938329004537ee06a83509bf3224c43348b5944222d2634cc69010937de05480a5073a0a0a6f8c3a9050537be05480a706f636dc5774ddf81ba0cf26c4c0e11b1137760ef87269b9f0dec18c83ef0675372612c83729b8f1b1433748d791ae0182626cc4d142937162d788b381c21772458c8b3116136e627986069b6f116c2504daf8802215a6d6c0e1067935fe2e48d7e9b5702143fb88eb13ae27f26d2c8330986361c33088669b47110443c44e7943e266a219c4bb0aaa139a218c43300d610c26cfc5c30cdd366e1ca8d9784b20a02699c4291a6536561ca836a9b17362c6c6c6b10fae219a6c5cd5310ce21a43598d329b0f32ac29b4d858f4e2ef23f1c56300e21acc3f14d7d8abe13826bdcbb30c662eba69ecd3d1af62d1c3cd8bb49af71e9c3cc8b509adf029c0558afb160618cc39f4d6997b61e0c5ee4d3d9a7a302a6aecd550fae1f646ae4d63806600d453187a11ac31d9453b4d5d98da01c46adc42910d535564338869084e31b26a5c37d008e04ca69fcbe70c5e2f5269ecbbb0f422d5a68ec789168d346e2e486750cda18ac06486a902dd31b63548c6c9a0f116c4454cf5884a0d3a670c6311aa9242e4858a5119c20932485c90b06ea09346838a5506f633d452e490b800229341cd824d1a0e242a68ac84b10ed344e1bd88369a2310ec1b64d0f918e27743914cf599ea2982686c25106dd33d61268105148e290467a4cd784b2335a683c24d020a37da4ccca03133133d63c88a7904b20dc41b7845708b2342c04c84ff0ef933c611a895386460d42485ca55020a00ac01488371426231c4a9833f062e34fc1b748cb8f7a1d823aec25f06dd1816363872288fb0b24038424d950a11f41ba824d10790f0643588690d52317a126c105150a093423e83751a2629743ae8a5506ee294468a8a71104a000452688cb14d2210430283c114c22a344d6884d0da2234452c89b90656181c6c5836e8ebb11f41ba875c88fb09345428001149a11f44854cc1873e20fa4cac3ab107d242e4138825005a00ac014893114aa0cfc4ac88cd107626d44854931875620f223ec24d104e20945428001149a00b4015802908fa1d7452a833f12b223344da8841121718f46c2475d950a09344128001149a04140168029108218f431f863714ca29845388a690bbe26b446889b9146218145468c8d0da2181c43d84eb09e61f9c3bc8a788c0b0934412802d005200045268a850c7a29942ef89af118e265431b8a690c7e29c4530802711262a24540890b0b3a181428b447d99822a12126ca85049a37841268a8508fa0dd40008a4d0eba297445288a1113629c45448a8d150233c44988a6899e30dd446549499276214a3aec375000229344658a69108218f431f83c114ca298453889af118e27744a48a8911262a04546859d0eba1b4423b8726929310044a4493b9a2e288a465c00104ce293223eca55049a0dd423e8a848eeb1fa46a0447d800229344208637119629a2126ca85049a00045268475873e20f21e0c63d0ee90a363b0885f0bed0936542847d14aa041467a8cc1049a29c4452889f113229745448a81151a365421d83c0849b33040008a4d049a2974450889b1275093623e8a5500022934015802919e218f45328a611b32093414689b5118e2a2446689dd112625645408a8d068616743ae86d108ea1c9a67fc8d1146237f267aca8500022934534863719e33304420424d805a00ac014824c851b1004345802b00520a32660c001073e2932658c6d11bfa28fe671860693e3285c4de49719902181a4b0ca33137124ee5448a8d150224c6368890b108124366438872921718f45328a611b321a2c472c59d1362376c390447d9b2211f4465c001149a0eac016802711962a34660889314e22a2454088410c7a29945308d990d1616744d788c7132a277428b86050e41232e0008a4d0756041464688410ebb18f431f8a6514e236646438dfc88fb29a40008a4d07970eac133c637108101560e8814c800304140008a851bf2099c0008a85020a00ac0148055104e34f441b847d151a291c5208029004e286c1e588cd14ba243409981df14e235a46d6846d08d63634544447d904e208c0158029109a21144258a59151229b453e8d3d005a00ac20d88371426231c4d789f11b322994351886d0f7a1f343ae8a7480af021422588e913f625c202ac26700022a14084810500ae297402a8a8d106e0f2e22d8d4514aa00ac0148a13118e254c19f831719e20db202aca5d0052009c41b8a131436231c4668953121a)) (q (ReplayFast.packedGroup 6 0x39a649d887291a323447344e658f162c2a468c1470c5e21040a38e65163e39bc58d88450b821b1433b839907262bbc573840110ae288c4688a3110ee110473ecaeb1cf70cac4194e79880239de39188571ceb35c44ee4e73814e029408b8e71873e0532737c1470116021c35186ad0e2139b60118e6b865a20ca732c1470dea2c4c03180670dfe1afc7328e69962e399e3d18af29ccb224c729c62f1075122e08b8ce0828f019c031814709161bd437f86ba8917122c589465b84720a0a245c1470916196c03380630d76172432e8e5315e5398e3f388729cc3022403280210f7620cc19582a09ca72c3c7298799160d394e04480650f9a1ee4419832b1c770cb41504cdf99be0212719c0e1067d37be2ce87208cb71cac396865b10762c5a6a3c39d15c5196e58f81470dd62bfc57b85b10e56196c5738d4715de19dc6688def15be382e0708d439a8617726f7c0a7014a354608b83970299334605380a506ea0e046684d47828e1bac57f884b15ee16c424586c50cee0dec6a888d1138a28c432a865110e621dc0a885190fce10ec2208aeb06560f944328c998f662c3a32dc1470dd62bfc57b872d0e56122c33b8b1f0d8a16c405380a519322bbc32d88d11422382c6548cd195be045c0a64ca9870e20da32dc84b138a28c432a887702a210ec32d4c998152029c668465b8646029c6a38aef10ee11046d08aea8917051c03380630d861bac36041478d8a19dc0458087028e2c7c38987150e561a7432f865b193238ec58d8b1715de211472588371422284c46888c71462289443b8daf10ae10ec2208ae707da2064575414780ce018c0a386c30dde1b020a3c0870116051c386865d15ee2bec719848b1ca639841968323162e1b1433b8a9714962b9c19780231952344c41b8aef06ea225c6f74ca98b5e284450988d1118e26e44d78ca90c0d398672d8e5f912620f272ec4f30b3a181c4dc88d113b61c8272dc39f0c8539662758c829caf0194525820f047939561918ae69ca7122c4194e519376289c5034d0f9a1e26ba640c5af09e613443038c810bb5051e2458af715f619dc05380a50e56196c64c8e3b162e2bbc72588371426231c4d78e1d01aa051c56f80e115ce393e19188329c97029c0528375070e053456f4e3b9c962bdc57d8c99162e196c33b8e3b15be393c05480a5106e0dd41c0838915ce2b8c70d8283161608e43c28b069c9f02a40538a13118e26bc5128e1d01c22b9c1c684a10946113c1f6842515d62c6c42488569c67392c57b8afb19322c5c32d86c50cee022c0438b030e2638cc5778e3b15be393441b8a13118e26bc70e80e118962b9a726c0a9014e0dd46db4e3b814e029471d814c9c67029c0528e329c972bdc57d8c99162e196c3628677014e0294045808700ce018c3968b030e261b0c44b8aef1c67376c56f814d028e0dd406a8e329bb70e1c0ef88370e46376c50a4c998116021c033806319321cb438988930d85326664c883e9c9310ec43b4e4787da215a64ccc991c8b1cb441d4e43867e2564466c8cd136a38724b8c9711c39326657d86c50cee022c043806700c62c0c38986c3112632646eb8ae69c7b26e44688e3593b61c8a64ccaf71932326e1cf8ade9933038470e89af118e27741cc8aef110b077c391465b95f62bdc36286770116021c0338063020a326c58187130d86196c58b8893110a20fc5738e3506ea2b7c07083991c3a2bbc4d781df118e241c096465b95f604142d780a7014a196c30580d5137232644688ae7142203846898adf15de053c71dc3ad1c85326e0828af715f616bc3628677014e0294396888515ce326c58b860b0cb626e406a80e111a22b7c5088e0b029d326e57b86770d8a1cb44428ae7020a2bec2d78e3519362b7a71ac0a7014a018c525810f073e040c0a74885910a32646eb8b169933041457d85af0c1626e446889ad0bb623241948c9915e613445838351047238c63d48ae299330e3c72148c9814e02940438a971c6a047a442c10515f6035432dc5af1931122e57b8afb0b5e1b1433b80a7014a022c043806700c6196c36087150d7638c444a872b1c82122c44281051c722bcc4648391029e035464c48c9814e0294464814f07360e7c57187a9162d36964b08a10910b2bdc4188da5014e02944428adf028e23244ca83a71c89221657b88311b4a221470e80e11c8e2b9a442caf7106236943628885135a23444dc80a9014e222424f83e515de2bac7238ae707de38f2442c9ad11a226e4362888515ee16bc30384eb06ba1e0471d4da58152029c052883f0946053458b8aef15be0e1c6d28e339a8638726d2c0d501c20d3c573448b8cb6390403380630d761cac360808701161c5444a8e3110622bdc57d86c50cee21942458e3315be38e41b6808b1b4a392c4dc88d1135a39246e28ae69c9302240328e489c9722240458da507da02240328e3d15ce392620d82a10f722c3a723cdd7071e391658b8e4395c61e945894e3d8b5e038470e8d251c79390604380631c7f03440b84e3d811201941ba833d0632181c57583eb05461fe471dcb0b09e62bca71cc087152e033408f4e3395ee029c0528a9700ca292c71988c9028e053c066802307360e7c25e823d162e1d9c71bcaf30f3a2c1a719cafb014e02947198e358722053a719c5af014e029406a8e3289172bdc57d85af0d8a) (q (ReplayFast.packedGroup 6 0x2c7c3fc8ed90ef1278e42286d11bde27744f18a2713ca289451d885310e61ef43f38e3a946328c457949b1942e26c42ed4a319cda051c58785e51dde2c7c34e8b1b108a1a6457b85af0c0202240328a97011619dc64a87e716263bd45838a310e6a22944208aef1cfa28a450b89b11dce326a73eca4b152e214c6d787bd15ce3b543b14a31908a02ac05480a714962a5c39f863f15be20f477389ad136228cc50b8a31145221d4429885708761ef41f68763093e3b5473e4ee794962a5c2ee85db01c2131c7738ae69deb1efc26888531de7250c2ed4ef1942e26c264ac7790a0a00842e785350f7619d464a82a09ddf22647694eed91263b4a775cb13163e1b446f74ee9841631d2773c7651dab0d14119847a9cdb17947368afb0b9220cc54b81471dce021c5258ed49dcf051c2f28afb0b923b9a1afc35f107d3b9e76c88329213285c4844ed99db2342425f86749dc7226c41f4e6d95f6399c58b85e5028e19dc73687170d3218cc6b78af71ce622644528adf163e2bbc58d8ee31dcb35ac5734ee3908a100407083791b5e28a450b89b112aa0cf4770c82d0bb939b657d8e67162e17942e4814700c6019c361862f197a188c08d862f1ce61724736884100c6292c54b808b072603f400185fa932f285c4cb4edf83061c8a71dc8330f661ed429a8e3a9cdb17247364edd810e018c76b4edb906634265258a971a113b66043806306563b5e197816e9dab2c3c2e4862b02360cac1968d1b0a6a008a769c7f9110d3b463f387b49cdb292c54b85011cd93b3e26885e29d87292c54b8dff106539f64648ae69c731674718c1df0e51334605480a708763a522f2c5e5160e3266589879915e531ce3f38c98919336bc57746c184a61dea2f2c5e5028e02ac053806300ce3b0c35f873f1c721794761806300ce1afc3608aff163623240a386771cfa2c5c75a8b1716362bcc6398e3115cd31ce2e086230a0231cc5148a17142a334441b4c7394962a5c7498aeb18e620ca718cb171c6202a40528239071e0a0a73ec5c10156029c39f88a5197a39f45774ecd88760daa73ecb13108e39f42208d81144628cc51888750fce1fa4585877b06c22102464c14701561794053806300ce3b0c35f873f119238e658f88991cc1232657f814701561794053806300ce3b0c35f873f0d8219dc46483ed15f61b6c2db8b1b108e019403188571452288c50b8a33137a28c443b887308761f9c5798ecd162e229421a843906563a8c6c18e3910653b3630387911d9713ac3bc8b0a9193051c05585e5014e018c0338ec30d7e1cfc4648aef1d4f229473048c995f62bfc36d85e500c6019c76186c11636211c33b8ea7146e28d450b8a27142a28946d78ae71ad6232458b4ea795fe2c6c423887708761104575832b1d4e0f92763c7a3162d3b0e7618ec7161d3b265018a009d8f022c03387cd0f6614dc25d87609d871794044806500c6292c54b808b00ce399c58b8ec31d8e1d843b1883b1a46227c35d84dd0bd614dc41987b918e60a82763c08901162034762c89310753b0e42f883a9d4328c451989db1d41348e04580670042083429b87b89373170431145e5828e179438b8735137235bc73049b5936a348c19e4ec1888221d275fcb070f322c4a75ec7cd161d3ae63f484f31cc728fc43949b99cce2c5c2f2863915e618fc56f8af715fe16dc39a86771d722c7c42586db1d6e038470e89ad146626e4518860709d613cc5858e630ef13ae67338b171d2e179439a8e67162e18e40a3888b0c7e2b7c57b8eb908ca2baa75dc01d0042174a75ccaef0cee3ae470e89b513ca25646c88ae706f20fbc18c833c9d73038475bcd9115cd3ad6585878b1625239e47380849d6715042904e4d9c9a2bba758c1050289266e50f899b0a41179657f806300ce1aec2f286be9d5f3a7458b4e619cce2c5a6a3c08511d227ec480810a8bcb2c0c2f286771cce2c5c3178af315f6351c58f884b0d8e16dc044806514962a5c589859d0e4227744f18a2713ca271c51d865110e614643f38b0f1cc220cc3dd8e3b98e638ea6a3c89316262bcc3d38d4710793ab66f78b129d5737a43914ea9870220da70dc3891c362b8a74ec7a316253a6644b8d069d1727944f14e89803e05b47094e45906214d463283e10ce9234626e8760918f0fac14f8b0e828f19dc0438a9700ca018c362814711a23a247458b131cce2c5c74e8e4507260c8c7518ea90e5a220c5818d831d42047c4ee80f3118e0d3c5128e9908693aa672283231cce2c5c0a38dd70bca20ca722ce9d1d123a2c0328063087239145758c9f0656197c753ce41106539167458b1b1d3a2bbc7338b17028e2c4c36286771b02289446389dd1d422c0c31c8e449d4b0e7c4204ea3814e02941d5863d1d053a86390859d15e53a7e2d688329d3b3a247338e97162d3a6e3de87629d330fb40a38e8b163619dc42b885d108e1ef45878aff0cba11cc1ea87b89d2f226c05480a708b63a561cc84a09c97392c5714e9390920fdc42b4e4b9b362c2a464c837070e392c56f810f01f22322748c5c51065399e7338b129b0321246c04e8f92c2276a69bcd3714493a364638a2510a53a2e46881470116021c35186ad0e193a2646881470116021c38986990e293a1e3f488729d0b203c3d94e8381f2053a468c8d116253a0649d88569cff20dc58b4e6f90a6) (ReplayFast.packedGroup 6 0x288449f492b944224aa479ca2111e525be50f896e927b287c49e48fb943e23ea48cca17123112de50b84b6934b289c5034551944e15424c0ca27138d258e513896291df28cc4774209946608224bfca33138925a64bf8968921f25fc487418d93ca063205fc9e5017d251e4f289ca924f27944e0457d940615f215cca03057120be506882e9237282c4174919941220ba477ca05105d1d364f4874c91d727b43a648e993d61d32470c9ef0e9915f64d3857c8aa326942a844b7930212da15cc9470571082649382088377246c0dd418d9232063205fc8ef017d0216475808491bb23a4042406191c2018246dc8db00c1230e46e8060801f230c00748c19182003a45ec8bd001d22e645c800e997f00d465f4f99906e3002068c0cf01a13a262e88e889b4721346d14f1f808a3c7a796c32d1e593c3e1cb8f0e9b430c946d04d858f4a361265cc04519710c2e050830a8613028418441e1813e07820f2c09f03c9078e04f81e281cf00a407342278056089a086c03b0219042e01d810a89f700f427d44f9807a13e226ac02d09a9135e01684d68b3f028c2cf4049804e01222d0c0a30b41039601480e49f2f211462b4f95908a21d27a7c8a11e9d23161d288c49ce702a47ca4d7d8c6e39ca001c045000516ae01a8d7c8b5302ac2d44505808a1412284c0450a11142e022850a8a0f011428344e5806a1392026c03f0099169e05585aa8b4b02ac2d340fd81561692018c03101f90406018810081ff00c407f41038062040a188c0a906210c56054831483e7029c0f941f9814e07e20fdc0a703f5012e01f804a83eb029c0fa4cb5808a32d208fc041023d138601a84e0862702a41894245806609120fbc0a703ed098e021826289c700d427144e9806a13a2121c033048508fe019823e848300cc120423d806608f223dc0a708f53b662aa8ed8886700d42194f9585760c4a7c9c32b1e5d3e460ef837909053e3e0d086c31f1b01bc21c4f8b8faa2f327c4c5030f013e1e29987b287830f045e64f858a661fec3d9440d889e10327c1c5330b213e066f48726944b289441b4f7f83361aea7bec23705053dee6988dfe92ab285c4aa4a15942e285441b4f798b6e28fa7bbc6db17893dd611b87629ee7063c24e4f718f9e1ecc2aa8760944b28945094f6f838e0f927b6c0d702593dae62f88689ed30a5c1f148e391c602127b3c2c105453d9637a888a9ec71a447b0c40910ad3d7e36b887681bb0374204833c9ebb062419e4f5b841a0f8a46fc06113ae237a7acc6db0b6e181a7abc67d178928065008a0313c13d566b889ba9ea7211442a4f518e862f2245ac8b5001d261e50789869e8308647a04985944226127a7c41510d126f650b89bd0c153d3606388329e97084c10883e29e930a8c1f14f4789d61de27a2c8470cfa214a512ca27144a21527a1c7f911213d063de87689e7f0a7c1f14f3d864a0f8a79dc3ed04320cea79bc6ff11213cc62e4883288f706f40c781f4881b0e5479b8bd1107a10345e1839506560dac57b8ab31c0a095479b8bd11e762f5412883951c0a04141958ab314ce22947988bc7146e1b4450b89bd0c1611ec79c4f3b91363cea206cab3072a0cac1b58a6708193cee444888b0b1e072c04c4f398b6e2f1279bc39506560dac12c8c34911f0e54195840f111d3cd61f583e3032631c23eec7cd0f691f6e3ed806f0fb9034606888329317287c4c54f3397961fe45e64f319142229444d8bcf17a62f1c5ea88451bfe37f43f4843b17963cbe12c836a9e5b097c1b94f2b80da01ac3ef4f298b861a8c4358d9f1e4f19b41668193195601c2792c1c9039a32f26d2c8371b4a183a76fca2913be1a4476f88569e471b9443b4f21969e2ffc6028b85060e11042404e3f865620cc1f183e908c638fa78fc46319690b5e41382d69e3b1adc35a80709e371ac435980709e331b3c393856b0c0d3c5e249848d06d53c56036806f085d3c4e0e6846e9e230d441a6819d01fd3c3e22c811306d93c365c583f1174532ee65d80350ec9281e503882e9e1714343904f0989a22ec2783c22d0ec5378e0218de29e0b11945184f03873a20f2780c46b11113bfe5bf8b7d17063bf62d88c9c9df711b44454ef99bb20cf277bc5c10c5e17e2777c46d0e12222a776cad301313bae0e4862a9dd319bc33884c30a713b9e3a18c129dbb064c33948e3943e238a76cc4bb0a7139464178e510c0d3b5601880350bf93a86448888708aa22ba71bc9af1c6e2c5a73ec3190675396e3e687609c77224c4434dff908a3842656c84510a531d663a8af2919b03844668a2c935f2bcc4d78c9b961631d63c68b1294630cac1b949af961e051c4d78eed161e17944d78c9b1062292c54b8c750cc2198c6ff8aeb0ba228c45818e6d0c02021c33b8b1f0da22c4c4268ea110ee10ec12f8cac9bff0a7c3dc886507d1326e2f289af0d4628c45878e6d0c02051c4198d090a6a19d476e8e4510be325641d8e5b1079278e5258a971bfd26be4d78a31161e17940a3806300ce1b0c2e188331a12019403385350cea3b743f28e44935f2c3c5188b030bca39b4044806514962a5c33b89e316361a8c3e68af70ec21d8c2d784c70bb626bc51389dd192a1fe47758af2992b1dec7748e3a93c72c3c5898a31160617947368147011201940318a4b152e019c33b88510d86170c4198af313c6))))) (q (q (q (ReplayFast.packedGroup 6 0x403e7e98bf7169a3fe4806cd031735402e18c8d211b96269419f8e7d0e8a1d1c07180db07e622c446b90038d123ffe26985da933f148445c899e9c87222c7214ff796d63fbe5b486c716cd3fae5e38bc50d8e2f0a7f4c7431fb61b1c7f2cbfb0ff22ff27edcbdf0ff22f72721cfd3200e3f5c7ed8bd1150a30045ac8ad1181a2fcc5c78c2b17c62dd433c85b106323fe47218a37146a28ec778891913023a2c8018e1c9c872e3c7fc8ba7063219e41118b1515a22c5c5438a851ffe0dd41cb8b3b01c2390a7edcff7200e3f5c7e98fdb08e23f941ba8397106e284c5088a1b1a42372c4c089611a2e3a2c43b88730892111c7f4831919da3fac5a78b5116922b8454e8b4b169a16dc7f74feb90e6372c690900b17922bd45588bc517862cac11185b70c0e0cfc4d2857901ae1d147f5500ba012038419f822317f22f6c5f586791c39402654c8add16623ff459750079f8630b2802c3f318c13f967eb8fe517a22a145438b1718022d645688b15181a2fcc5c78c2b17c62dd433c85b106323fe45d38fff146e28d451d8ef11232260474585dd20071d143a386550e4602c40bd80e111620554800c91d03c13ffe7fc83190b6219e4111887710e611242238fd906fa3ff44ef89dd1de227c448c89810bba181c3a287470caa02c42bc8c509ffb16c433c87210e4627cc46e892303c205e40c086550bba3bc44e44fd990ee3ff44ef89dd12aa26047ec8e7c9ffb21dc223844906321c8439189f303a2313c24e899d07da34cc73e853d12a225fc47786511ff71d142904ff9888236d452d4fe59fae3f947fbcb430f3e2e1a7fac249189d3f967f28fed1fe72d447f8c79716ad3fbe33c8a13143634844c089a51d16177432a86510e8a1d1c39080b10ad231427f6c37f0f3e2db27f2c8371426284450d8d211b9626044b08d171d1621dc4398449088e3fa418c8ced1fca2d3c5a88b4915c22a745a58b4d0b6e181c33c86510c1626942bc85db0bba12a40578feb8e8e31427f4cb6516d62a845728b6916ce19e42d886070bba1c8c32a860b0af2060405881231fcf313c47980e49fcb20dc5088d1710ee111c224887314363a2c4b08a1313020c643cf8bc915822c145fc8bdb17d616dc3038679134a19442bc8721096a14fc6278fe3933a14827f0c5b70c153f7e3918dd30d1231a27edcfdb1fbb3f741c2837b16813f765a2837f16c13f6e41b8a131422372c4c08d1710ee11045cb8b4516c22e745cf8b99173616bc18c8223067619e47ecc3bd0ca9296e1f78a5a9faf21344258b829fa73f4c7ea8be90db62f627eac6cb0da22f5a7e9cc0517ce1b1c5fb4fd1980219f45f94fcf8e0e1c2400d4fcd968a1e6c5d24fcb853e3cd27e4c59b0b2e31a27e3c0fb08460d3a7e2cc050cfa2fda7e1cc110f3e2d727e0c1c103e93efe26f87669f7b0bc417a82169f7709743c04fb9812e161c7dbc7bb14820a827dac84917153ece02280410c4d3ec64238bee9f5f2ff433e8bee9f5b071c0b74fab8116021c3894f9f9f3e30727d4c015152a3e6a7d3c58f101e1c3e04987128e171c3c04a870a9f4b21244228b929f47072c08f4fa18f361e94606404d814a01327cfc7bf18113e765c28b7b110a2c927cdc5c309ba14d42fe87b3148219cc3e78c309ce72fe433e8bea9b172f5c33e8bd8959f008410a85370f75287e5658a1f159e214a6bac03509ba2aea56dc5fb033e17da56bc32918dd2a560a386a115292b4e08d836c959f21541fb8b6b0cfa2da2565c84710922e0a563c4bb09b22aba545c01d06522a2a561c8491d26214c3df8b6c957f0fdc42487bf153627d442a4abb8082010c1b84ab78ce62abc036816e956701140218780955f1ecc52087e49557280c108836a954f1d9c513c20d144d2a8e1cf8b22953f1ed43b18215144d2a6e1118cc4952f0e7c5994a958cba1a945208070951703cc53dc351069e0b2411f4a1f943e2e0c423885294b70c641bb82230675292e29a84c494831ecc16087ba9467077c1c18488944f0af411e4a219892137c29b87b2943f2e1433e8b82942f228c6c540239506008a506ca6b1419282e5338a0a9413297c5044a079516281a502ca731409280e5438a0293f72a3c4fd49ef94fe27ba4f6ca6313d927ae52b89ea93d3293c4f449e594f627924ebca7713ad272e52989ca938f296c4e349c594de2712507c44f1ae9270652589c0934f29244d3403f805e00fa01bca43006d25d6012897481330b94739404d805e0132025c02f0095012604e80390091006e00d80988033006404c4017802e0262011cacf0045283655b802294172acc0114a099556008a503cad70045281655f802294072b4c01149fb95b6008a4f7cacb004527b6557802293d72a8c01149e99536008a4f2cac70045275e561802293972a7c01149c7954e008a4e2cabb0045270654b8022934f2a54011408f811e008a046c08d0045011602280228087010c011403f807e008a01bc037004525d652080228123024401140418082008a030c97500c1003e4ba800e920725d4481408593ae0212460c9d7118124964eb892491f3275c47c48eb93f623aa46ec9fb11b9230e4fd88c2917b27ec45e49a193f626824a6c9fb129923a650788e89173283c45c495f941e257a496ca0f125923fe50788fe91eb283c47a48d5941e23523a6ca210e992676510899c927f) (ReplayFast.packedGroup 6 0x1e7c5ba4fe58b5e3f94816ca6d15722bf45a68bf32037088c1bf9015906e402c5094fe5863216bc33c8fe516b24054477891b13b6284449389470e46344c754860b1997332c32a50159fca40544434fe58f3e406a2b8cb4f18022dac1bf8319106e284c4d28fe5110d12be2578bc9181e29d45608bf916da2f6c5f58e3b0cf20c642d790371a4226044d285dd0bb6194425a80db0a8215c4303896113b61c842b4902ca083135481fc00f131115c633c85db0a82177406d84b5158229d42b8902ca06f16bc18c86791376277430387210ad640dc477891b135a251c2ed8651094e14342a2903989aa266c4c150378cf21c842b58ac114ea12cc7ed89ad12fe195432881570a7e40b6816874b133d40b660387f918113f6e259856b0bba176c06d850d0a8a40b2257c4af16922f145e18b6517a616dc18c8e3b1e6623bc4a88a5b08b62e5a799c7431e6512be2578be517ae2d9c5ec8e3b0b620c6433c9013135a23bc3a18fdaa027176c2688bae895f16bc2578b4d16d22fd418c8e359c7638d4477895114b6401e22d8b9a9c6b1d0c5f687f917dd12be2d790070cf2404c52a8aa116ee38ec81f84af1a4226044d285dd0bb61954328831f0642134426984cd02a622c481c88f11d32181c0728b6112c2077c71a44af9542295433c85af1376277430387210ad640bc4d68d2b12fe19543288157095e14fc81b891aa07f1d0c5b787f916e140be2ed84d116c5404e33c85af106a0c6480d8b5b1c76405448d8d2b202540563a18b530ff22d52809c5af0bb613445a350078b5e300c5a78b6b1c760c647f6cfe5105e256c52d845b17393f963a18fe49c873f4c8098f7f1c86401c43b8a37146a3bc44f88dc1202a40bc82090430b6e181c305903f16923fb45e8503f9302334c33c85dd0ca2176c05784af0a82134481f504397c63fb45a55041981a3fb45a8503f807a40e281dc319134940be5a68bf31fdb3fb441b5015969e30047f68f98a0273f4c81d4e439fa63dfc7218af717aa299c5e48b4914ca2f145e18b6517a621dc7fc85b7063228dc51a8b9713e224644c087430e8a1d1c5e68fd90cee195432881572022181a721cf7f1fa6390c5ed8be716962f5c5b38bd910ee088c2d8901314693ffe1d8883e9c873dfc2d78e4317ee2fac5378b4d15fe2da45fa88771ff228dc5cd8ef117de3f6433b8f090bb5390e2d78e4314ea2b045fc8b6d182219e418c8877146e28d451d8ef113e224644c08e8b0bb6387430384b30ca21c842a0850d01b640ba721c5af1c862de45b58a55154221dc33c8a37146a3bc44f889810bb63874303860b0ca2134426984cd015e40e2721c8351c8621dc602901b16b9390e18c85af146e28d477889f11232260466986071c8619e432885712029390e6018b4f04463ffa3abce4311163f4c3ab903b970a2dfc5c98b8717062e0433c903b1dff348477f503d9172245281dcb7f170a2e0c2d88fd70cf22ba455289bb13ba28d4303860b0e421c8c43b88730ad606a417088dd122e40d432a89c91de23bfa81ac1a9016e05e40ac47579efe3f4c3ab8b7916ca2dac5b68a5515422b945b48b670cf216c481a8d211302176c32a865109a2134c266815502ae40e43038927147621dc4398447078615d462789a50e8e22d281cc571202e269481bc31f133d405e3a18747202d40d651a903390ee40c6220902b9a062d827bfc84d109e2fda3abc3191fa61d5c5ea8bc916922f0c5e98ff9172e2f142db8ab115ea29945338af71efe26044d287430e8a1d1c5e68fd90cee1954328815502ae22d48088607124e28ec43b8873088e15d462750118f42405a7ecc86710d610a462f4f7f978a16dc5338af71efd1d5e18c8fd30eae29d45608b0517f230445ed8beb0cf216dc7ec8d21130226942ed8e1d0caa194425680e101b605542a0902b0c0e4044817c571205b13544c1898b11621d2c27c502b924e258451d89db10ee40a622384411ff94046303860b0ae2143439089db1a2e21dc807c4471a8d3f6651a88770882340c5cf475786323f4c80785b11fb22d3c5ae8ae114a22a7433c90291a4226942ed8757202140a651a8877204f1104812cd031689408e1968262a043269451a4fd9844616c47e988351fb2406c6028c0314e62c0c7fc8b9d1ffe3dfe4dd86070c1613ac082839906da20c4196832f15764084699886b1efe1272810ccab098a15842af88669fff2c045388abd063234846e589a50e8a1d1c6f08319067e39f407180db07da0fcc45c886b11b619dc7ff501b8b620c6433c901b13762774303860b0e421c8c2b5824d035240841bb837d199619544e48ef1202a2462665c1a902a6055c0f08ccb02154086051856b007a088c2d890210e8a1d1c80a89ad136e25fc4ad86550ca239f40a981570a7e401280ac7470e8a1d0c01e85db1c3a134406d9014a043028c11185b10632246448d882f139234ac4ad86550ca2387452d8e7d02a614fc07083f3203f078480ec8c31245406e33c85b1063234846e58981134a334c2ed8e1d14b6195432887430e8a1d1c26884d301c6038406d8155202e181c4b089db0e421c8c2b4901983c214844d08922a02f00f42b8901589f2003c4c84fd9844616c45358be717ca2bec57c8ab517b23fe433c8b992026277451a88770892111c1cc8ffd06fa3f62809cab515f229a4808cde12015)) (q (ReplayFast.packedGroup 6 0x12bc831cb591c872d5c3b8c7a3168d12be7e987711efe390c51b8dc120c612bc77f8bf2a0c73bfc60044af946e370477f8a3d119e12bc4b18dcb06321754838844106ee0fbc7c8833d07920f1c73e848102a6055c0ff821f05fa410e0738cd911e1401e2e284dd0989390e7bf84af1302372c3a78877088241c47218a6f15fe418a721c877088217546768a731606390a676c37f19da21dc2208447089221cc41488371422286c4b08e8b0c0e182c7f6803d09661dcc2bc900711ce086c474477186323dfc8218b4d0b6e39444d284eb146a21cc3b887e70ef22d4a821c3191efe12bc4d285b714de2bfc5f9837f106e284468b88770882418a257ca13146a21dc2209072804b3f4c3858f7f076e12bc0128c0f17f22db46089043181a3e7451e88cf20ca2e7c22083ef1f222ccc31e8a97107d419653b8d19960e34627ceca77160e3e72821ca7716a22c1c77f8a111a2e3e7643b8441173e34664d08c08804b1c2c1db84af0baa3f4c7bf8f9d004a2fd46018b7718562a245f28b5b185e16dc77f82231ff23462012cfd31efe0094535906d17cd00968218fd31efe009483a906517ed41de224844718d141d618c85b711de284483a8c2d1dfe2d7283ac3190b6e269451a88730fce41d45ac87851ca23d1c5a95075863216dc4d28a3510ee11044778a1120e73bfc838ce2d174d3bfe1bf8836804b3bfc7e98f7f20e20094832ca6f169a2bfc8325071985a2d748168a5b20df329c6894025804a2b8c5298b5916aa26847ee8b4519ff20dc2208cff1421009641485d504463fe40128ba714ba0dfc41b8d199426284450d8dcb1302258468b8e8b0c0e182c8038876804b38b41bf88371a320092716ca87162e268460f402590ee10ec7fc822310520c642ea907120e6372c4c080251342029c0548b17093e0dfc716402590ee0094543837f106e28448378a1aa0e721dc22487450e8620a44dd89dd0c0e3fb43d08cdea0e321dc60f8a7d06fe20dc5098a111436372c4c0906f92c23a2c30390070c153bfe7e98f7f1dfd3e767e98f7f1f3a29ac5f38be520db2d2c57d8b671ff241ae5cc906993422f7a833c1230e453e767bf8f9d17ee29bc5a68aff16d22fd4832cff920c72e6c830c9a117dd417e07388bd11ed3fde41f8399073e2c9a77fcc0514e62c0c77f8b4e9f3b3dfc7fb8f9ca0bb14fc290505995ce295c82c505b8c7a33027fbcff720222d0282cc9a116e1415e082836ca0ab055c63050118f362dca7fbc5b71efe0c647fb8b5d16b62b8c5299011134a28d4829c87708822d14826c9a116a9404654e8a5314a22b8c18c85d50e8a1d1c5aa89a1168a11041f78dfd146e28d451e895512c6233c1e48f9102a6055c59088b10c7a23c441f80e7200b0dd419e4ff7863216dc41a8f7f1fee40148268c2f1bfa28dc8088918a09b0c642db904d11de26944a88a3514b621dc816504d8b6e20d482986b7135e404443b8a8f205a308c78e8a5b18be2544434897f057e194428c87b8a0231d1c3a287430b6e28dc51a89f11302181c30586550ca209340ab9010a00b0c642db900511de26944a88a3510ee4132802c67b0cfe19dc11185b70e8a1d1c8298ad516322a246178dfd1ff228dc5d4904f12aa27c459e860b06fa041c8028e7ca0a7414c8168a5b06ee0fbc6e5897909020c1c61450538e8e1d1411183190b6e20d46fe8a37146a25544f889630c0e182c01e824d10d60fb41a08e7d079202bc1be815520a322d447e810aa09f18f47ff4ff784460c642db88350baa3dfc7fb88ef1236269472889db12a2249c4a38a3514b6182c1269007209b296c825cd031755412647a88daa00f06d47f6803d088e21cc2bc88dd11c623dc49190490caa1c8c0a99006a0930c6433f867b11ae0fcc1a08e7d015e0df40734ff79efe3fdc6178ff92037340c5d44ff78e8e1d1411183190b6e17547bf8ff71b96260480d865502a6055c1de83411cfa00a41ba837d107e039c31e88f1153222c2816ca8f163e308c4d08baaa03719dc52d82231a0621ac1f68e7d06ea0df441f863d164d401e1de81e106fa39f27fbc5b71376182c3038f7f13ba3fb40da8a350e8a1d0c3d08bc119bf00f422388730af2337c27c4fed8146027c3934f9d980a300c5398b03169e2dac77fcff91c872e7471acbfd13433f6435b86b50eaf317c6998868895f1d5c21d8e43095e2d0c5c38b9113421e7c5c749a1970a2dfc5c186791dfe2e0c5c28b810d8e2dfc33c89dd1d3211d47ce4571922e268429044af895e3fac7fb8fe91c6a15c44278b4d17e6088c80345719fee15c45f48bd70b5e40b22b8c5b10ae21b1c5f18b4b14d22be455a901a9c6b38d44278bf520922fba7f4cbf917b61b1c5f54e359fee0c6471a8be517ae2f6471d85b10cf23fa447789ad202538d618c85af1fda1b1c5a68e3517e93fb618c8c03169e3fb471d44af895e213c5f58b4d16d22fd45f7822320922fcc803c37f05ae0fbc80350499c76411e17b87ff08da3cce57f801b002e00644e244af895e3ccc5e48c0d14ea2d445608bf916da2f6c5f5904586fe0c642d78679106e284c5088a1b1a4226944b090159d16181c7f2cfdb0e413cce7f28b49178a2f0c5b28bd10b6e0c641bf88371426269479988869fcb3f945f18b4b14d22be455a8bd716ce2f641bf82230b6240527f2c5af0ae23f94821cb41206f) (ReplayFast.packedGroup 6 0x246425a88b91582421c56450b19bde2ce2841ca371de23fe4841837506fa20fc31b8b2b165232762d886791939420e1118a350632420c4d285b10f422eb2841ca3712aa39f41f983f506320cfc6758a3b1d163bc451a88290e8e1d1441d86371fda420c86080e1216143067f68af714ce2ac45e68b2b175a3f6406b867711721c842cc88daa1632a648054ff19bde2eb27e1cb5b16922d342d886790d963f0c5ac90b110e61f9c7f88b5121222d52858ca3714763bc474585db0e42144c5a35037822e05227e1cb4d0d962d2433c85b1153a2944570831916aa3f0c5a29037135a25fc68b88ef0caa194443b887302ae055425a84470fce15d484888e716a21d1c45c5037a16220fc1d89036a16318dc81bc5dd01c22c827e1c6cb08820fbc43b8a3d119e3e447cecb2119db18dc6604a97804a33b454b8c03169e2fe45b58f9d0f3e30027cecb4f160629cc1db862f107e0dd45fe89a1173a296c1f78dcb12f23c8254bcced004a3dfc7e18a9716822db452b8ae716ee2da43658b7113422d842208877147a233c81b862f107e3e740ef8aa29f3b18bc41f8375090e0c1c5b945bf8b7e22e254bcfc319da00947bf831921822a5c1bf879f181e2c1c53b8beb18121b2c4d08b9f08820fbc43b8a37147a255446790b106752a5e7bf90c3181e2c1c53b8beb181a3024365862f1f3a20fc4d08a3d173e233c22083ef1f222a5a861c79b1ca63092860cfc319da00947bf8b5b16a22b8c5298b4d16aa1b2c4d08b4508820fbc43b8a3d119e3e44590863121823fc45ac50c199822c8285fcb09158a31a27e1cced1f860092822c1df02613f0e7e18e53185933b66769044a13717043189029822e1892676cced21361b2c5378aff20522fd285ec5bd1349427e0f0872899db33b484dca8f163e426c6175045980629cc8224ceda13e33b485dcb5b18561e946134ced99da295c57382b116e142e633d90b4a16f1e4c3c58b56a16b16643904ced9efe33b42208877146e28f46e088cf1a260fbc85450b384321d8a858c269090142961bf8e4299db41c467687a3214942be26390ad8eca1d84855c2cb047942a65ac904d1849429e1838480a14b41b45ca50a3822e0db2850c3f3043e0cea4c5c98b1305427e7298024a13b0c1c519509b8562308a822cb0305622ff2814cbef05631f341588f1d10cd40562df85bd02aa314272cc3991729361e60e859d17710ac63ec886905920afc3b387b50f7213742c48d86804b3dfc7e980250e9e0ac472c8bd317ea300c5bb8ad516322a245f28b5b185e16bc33c83191fca21dc224844708822ea46818c2b06fe20dc5098a1b1a423a2c2ee80e11ff93f962d78a3714763bc44f89015123139663a78fd31efe325472c8c2d180a2a3456c8b5d17ce2f545fb904516f1396664a8fd31efe39645e18be316962be455a8bd716ce2f642d8867906fe20dc5098a11143634844c08d171d16177432a887701c205548144e59a10e2dc47e98c95210e2fbc5fe83190e9e3dfc7f28e5916aa1e4c60f4fe58b6e28dc51d8ef113e2370448c8e8b0c0e00f484d883706fe2d245288fe4a13700f45e88a851fc939662db8f7f1cb1426645f85da9907320c50850979d161c8272cc8730fce2d5460f8c1306fe20dc3bc8e59142142565b887e72121424e3f3909117dd3f9633c8fe4a1231f343d9886710d232ac842508f8fd237ac6f7508d90ee1104845cd031739422626382190ec9421e3e6886710d21d842af908583421aea841cb27095e2e5a840c8770882340c5d0507f9d1e37ba83ecce310e541a675c8bb2895f038433c85dc856300947bf84af0562300c5bb8be5185e4196681883b175218f422083ef167a41666fe8f91205b233c51e4e359d722efa158c2b1163e2a3c61187cd0ec6219c43482c91e390ac67e98f7f1c6a2d045b58b6916ce16dc82c8b61088237f451b8a3b147a27c474588cf0c0e182c5728aa114aa20ec41e863d06ea2c8c5b181df021213c43918487090619fc33d82b105fa31a271acfd31efe0edc8168b4f1c6a2e7422083ef06ee21dc51e88cf1e4138d65818a731c6941361838377090140b67e98f7f205a419451e88cf209a2e6422083ef1f22416c596504d95f629ac834502d863217547bf902d169a41345cd844106ee0fbc6fe907b946e28d451e895512c6233c83cc33d07923e4424181790162069c0ad80e720c323d448a504d95fe29bc830502d863216dc8168a51153a41345a2844107de37f451b8a35147a27c448c8963119e181c30583c707923e44259820702aa055c82850759202042a826ca5315c6413282fca3510e540b62db83190baa40b4220837707de37f451b8a35147a25544f8891912c6233c73e833d0c0e182c1e48f910056086c057803d0966054c82f50738b1a1412816d02d19d941b65dc8a6315e62682816c83d073233fe3d38b9499db30745d28b1315062682257c5d5004a1d3c7e98f7f095e2fd46018b7718562f945ad8c2f0b6e0c641bf8837142628446e58981134a345c67644af9efe12bc5bc8b6b16ea2d9c82c8b611fba33fa257c74f1fa63dfc18c84af185a2a3456c8b5d17ce2fdc1bf85b7106e284c5088dcb134a2584303860b096640b41f78dcf067a086c05788c111c213cc5e0506b8f4a30a2257cfd31efe12bc5f18b4b06fe34c4832cafb14d621dc220906a895f))) (q (q (ReplayFast.packedGroup 6 0x2bdc18c864b133e2f246ae8b9708820fbc1bb907b10ed267e5338af71ff22e5c5e687579fb21a9c3548756804b0c641db85c30d4621ac43382cd0442019c4cf8ef7004a30c46e342218d4621ac43382cd0b863b5479482210f9a1f5c0388db58326067433985fd152f161c76c499f8d4621ac43382cd07da0edc0318afb1f5610bc6cf8cd102a237f43e1d08307910886351886b10ce0b342e18ed51e5208840ce8071195619cc1e2c0c31f59088616685c30d463b542fe856109c601c425d8edc804b0b341f68ed50c5e3bdc2fb883f01aa06742b08375085e01c419e8cd11b6900267bf8025152e00245bc8b4116ee08845ba83c38f4a2dca15cc2c9047908865b28b6b16d219e4365822116da0ae451d8e8b0e4620f41cc8aa303be2d8215ccb6b16d21b2c84a8872844319e42d886cb15ca2a8411085dd135a34844bf8d1713ba1954328887710e61c840aa8575088e0f0c29f82e311de268c7fd42218cf216c43658ae5154229544cf822110ee0f0c32a89c91de240ba110c321063e19e42d88a37146a28e451d8ef113023a2c2ed86550ca21c8426684d309a20f140a983bf0ad222c44d488d70b4208843e183030571267e33c85b10d962b945508a5509f621dc4398449088e11045b08399107e18dc5918b6301b213442ed89ad12fe23bc32887450e8e15d462844fb8cf216c451b8a3514763bc448c89811d16176c3a287470caa194439084d302ae15a44cf4009952e00246018b4f09f630041bf8d391e122fa45e38b4f0f3e2fe41bf85b1063220dc5098d210bb6131c5fe87cd19ce3cec3b34f09969e0dfc33b8eff076e28744678f2089f72a5c0048bc717d216c45a78c03004a0edc7848fc317f233b459880e109f625646e58d2b12f2177433b8f219e422ff227dc31909f5420e4b48a3c9f872d3c78483b71f8625646e58d2b12f22ff479086771166402e6768b309e432c0c5398fd910d62e741f68f209f87088c7848319067e296c0708b9d21862cc2784c37506fa20fc31b8b3093672fec3f48bfe89f70cf41f68ce717f9002654b80251efe00245468ad9163a2d746178bd517ee16c433c84fb185a0dfc41b8a131a42372c2ed89b318223c2473e83ed19ce308a784c4c704321d9c693c7cd184526ce111900a89f72f5433c85b116ba2c7456c8a8d063213ec6088ced167e0df40708d27116626cc10c89b70d8a243c5e08047025e04143b28cbb0b9612e431549b38cf216c418c8d271166086c10f89ad1a4225fc47789dd0caa1944390815302ae12d429f8c6089f70c6411190cf19da2cfa004ca97004a3dfc7e184fb00121b2c5fa879f218d26c6346868911b1263e1bf898586324282004cfc306fe261441b8a131422286c68b8e8b10e600243cf8beb21262fd2004c8770882111c2248fed130234842d88679077a3ff432885db0bba1c8c004807d0a82038c80c49859f860dfc5e988371422345c43989850f3e2f224c2c7e721222f3227dcf7f09f62f4c5fa8c2b0d96261443b8441077a2ea48618b3c930b19e42d88a371de222cc6768b3c89f70c643008f7f210626c436586d70daa2f145368ab915fa2fcc7848beb219a313c47388e3130a23fc4c78ced165e0df407090d321ae433c459821f135a26cc4db88ef1332256c19e83f511ae2ec402384cf0b32145c3ca84b309f5435e070837d06321c6c346868911ae0fcc10f834312a225644778d2b1b86177c6a584ad09a9434e36b86cb0b6616d455c8a6d116a086c18c860106fa038419f89591b862ec4023810d025d4336223909310e9380610d821f1c013c26365831904463c2486690cf21a5434662780b71169433678486cb0e36434c1118afd157229b41be80e12016241c8664f098d960c6486890d304460df4070833f12b234ac78485e2a1ab1e0c5f850d18e36175c86890d399da2cba868c22306fa0cfc4ac8dc3219b352c5d849b186323dfc43b887308821f9c4d88bc514de2bfc5f98b9b073220fc5f7863721223f645978bb117d619dc1be80e10446134419f90cb9a4a178a4d8cf7f10e61f9c43b8441088e11244d88bd115a22c542d88679077a3ff45de89df1de2176c2688c0d2122307a804c6270c4a140427e87110126098a4d8cf7f10e61f9c43b8441088e112418c90cb0b6219e44d883bd1fee18dc5999091166d0ef633c85b106320df407088b3135a26dc4bf895b0caa0ef419e49b18446433431b90cf20122ca44ef84d11361433e1be8d26a19b20fc1ba8ff71a4f038469388b2a19721dc22090c99a062e5a841ca3b1d1628d44c08a371de20c641db908317a22a145688bf30b6219e4365891911661954328815302ae055428c8de5181a307c84887cd10d2219c3dc81a1057e0bc435d82a10abe430610687669bcb12d47fc8747116a003c48f89a303c21c9429f8de4a10728dc84186cb178a2bf455c8a6d12aa24247788319107620f431b8375165e2ec4070833f067a352c10d821f07ea1c6c45985e3218a133c46b5083a1064304863cbeb210e2fba862c5b30b6a22c2861c6371ffd43063d08bb0a10728dc77890832182430c2d8867911663fdc31b8b37210e2cca861cbc9210e2f32860ca3d119e28d44c08963146e255418c844107de0ddc7c883c91cfa0cf424183c7090233ac0a981570436087c04f82fd051625144a088f911be039c33d85b10ca2) (ReplayFast.packedGroup 6 0x172484889011dba038433b833f219e25642da8dc3021a04bc0238b94a0f728dc4aa8e7d07da0fbc4358869135e41946b1907a99a301e436886d50dae1b14184802b0446086c10f8cd11a0621d422084470632297c5778aed15522e7c5cc88e7189e17244d88edd18da1f6443483ed2122038419e89591a5622cc2d985b51171334618480790da21b5436b86c5063228d44b183c11ac641ec4d78afb10d617241f6866f02a233441e44d5b8d52356a83dcd5d1a7941e6434886707da109c4d7833d18da038453590c3149d0f0651b89551f1628d44b1821f04360c6432583c1088e110452f8aef15da2aa45cc8c4f0b923b74832886907da371c19e43c1946e25547c5864b20f20f0452f8aef173241942e48edc878328f446783ef0906120404f8307159a0f0283cca3712aa3e2c51a8963043e086c18c864b10d20fb419e83c9078e036c070815b122e331c8498a3d119e120417e828a80f30c2418c8873146e28f44aa88cf19d6261483c807908921f048698e7d067e0fb4070886b10d219dc4d7906520e23f9486b8d5d14d641ec52750d79666430c5ed50d3889221cc68190aa99b3336446b50d198be302285dc867135e42ea855c223147a233c3e08b9f215643363e68ba2a15728f446787c1212b0c6484a5079861241e468190aaa18f29dc3e68a7ea17721a4433842718da00d43b48a76a157111c3258873146e28d44b18a3d119e146c4aa8f8b06322bbc8558e7d07da21ac8328868a1572aa45768a3712aa33ac51c8ec9044642543de8ba51f9242861348820a12b2aa451b895519d621a443383ed0cee0cf47f280e121272e64848cb2720f718dc7fb50798c960c244398a37146a258c51e88cf0a3625547c5831919d641e41f6833d0792036c070815b122e36fc48e81e11a0628ec7458aed11861a2439150798c960c244398a37146a258c51e88cf0a3621ac43489af1a064192838c74f1a794196354905394be317c5d1451b92aa3e2c18c844107de120473e833d07920f1c17e83010436036c67943098a361b445a5830906ea20fc31b8b2106f23eac5a2430995c6294c28d86c50da22d2c2e48edd18da1aa43538319076e0c243f388711f562d141f781111642257e0708f911baa0cf2088c5c90c6e18943118115022205bc33a8585097e14e47d98c5f052a1ed2184ca5315c6192c5708a51153a146c36b86c50da22d2c2e48edd18da0aa41848b450d4e34cc43487d516a90c26220830910e9146e54e8a5115c20c6428d8fab168a11041f78877146e28d451e89f112c6233c1e483c71f220b6c590822506ea257c41f8637169616bc48c86070c16081c2bc84b321a1089651e88cf146a258c51b895507de110454e8a5115c2192c73e87c1044a0c227d5ca5315c63eaa817c441061221da28dcde10a35257e1ba831907de0de41e48b21035e20fc31b8b4b129b16bc305451b8a3611244398a3d119e40943e0c3ef03ae120a28dca5315c6146c1548c6d10ce2d543e68d3c8aa3257c1c5422587e6294c5718319044a0aac5a883c71aba11045a2451b90e6378454e8a5115c2192c8128309946e25547c58a3d119e28d44b1831908820fbc1e0848107920f1c73e833d010602c40ff815b122a245c49688b9129a230c11384cd06121a2428d87c10b3615427fdc5af12313eae3ab8b549f170c641fa80e30679267e06d81ff19e50f0651e88cf146a258c51b8955063211041f783c9078e0cf424080b102b60b4c7fa402580120edc012884d163e0f046174025801200944cf90ba9e53006c00b80429e430cf40bd83c89c5b1d943b0820b2155371e124893f05160f346dac0b102b530c63e88766933f0edc4cf8a8f163e2d745ea8c2d0b861a8c43588671dba0b343cf8c111aba1f346da842e933f30c44cf8bd09a330784392499f96920dfc5588af514ce2bdc4cf86c50dae1b543688bc30b9220dc76e8a13143a31b46e58963119e34645cb84271f1621a268cc31908820fbc7904c319b8e30c41bf837720e130c66e386a310d6219c16685c31daa0edc7d58d190d8a3ca46cf866d00ce022c58b8c310f3e17f458387cd1db134666e386a310ce170c76a83b710ee11047fd8e2d0f3e346475e8d5c9a33170c3518ed51a313fee351886b10ce0b342e18ed515de10bc76e8193033a19cc2fe85871db21f347e1cfcd173d3eae351886b07da170c76a864b146e3c244aa8a15174e39f458b8d5d044630326e3c6a310d6219c2e18ed5076e2b8c5ac8edd1b8e28dc50a8fdd078b10a46998cab0ac219cc1e285fc9b8f1a8c2e18ed515c63b743629052804b00240128dc7185d3c9e1cf8b3c9b8f2f4c7298dc69e1328f44678a3512c628dc4aa831908820fbc83c4dc7a0ca2f92012c3b7004a2c7c1e0c22117a9009618c864b004a2bdc5338b4915ea2ac44cf86c50dae1b543688bc30b923b743538c6d1b8e0f045e48d5d0fb22e5c22083ef1e4e3c2443a897b12f225544b1833d07920f1c058817b1e770b6c1dc4f2787de0c6451b8a35147a25544b188cf1e430cf41e484811f22120c058817905fa039c47a88e69b8f0dd41be883f0c6e2caa1e0caf714ce267c36286d11786172476e86a90d4e0f044bd8dc71e13299c57b886907da34cc5cb844109020c1c5e74edd90d6219c793866e8783088c5338af712aa39f41f683c09b8f317c5e6499f94ce)) (q (ReplayFast.packedGroup 6 0x2eaa7d5c3191f563f7c59f899f1756257e1f7895ea0cb16bc5f34fab96ba41ac6168b1d15b22a3418c8fab17ce16bc7ef8b3f01c2267c5d583ef087a10fc0ef833d12a225646e589611a563a2c4bc8e1d1e3228cc346868911c60c0446b4fdf96ba41ac23a8c2c9f9b26d470e4fab8632267c5d583ef19da2cfc07081df067a25646e18d4b1781267e58f8a8f1ab6355462f8c22844b0cb419789fa80d301a4112899f16b23eac7ee499f844a01a41bf8377133e2e9a700c5c91492097c31586fd1e51292612f85031e51267e58b8a871ab6355462f8c1e92970b8c473899111fe042c06d84f911ab13442ef422580d20c64325822508e23eac7009065106e284c5088a1b1b96345c7458ceb1f16261473e833f07da03843cf8a49133e0b7c2248447079e1b5436888e3189e247446b89b103c21ca42cc8bb519ce29fc6ae8e6d10d50f3e7e681e11fbd0b7e18c88371426372c19f80e101b626147c58ceb14363a2c5088d171432323c4b1887510ee1b5c36a82df0782238c62788d3123a252c46b8249136207840ad8729079e16642cd820300920c2c13842df85aa0b6c16f8271079e056c3d4891511aa0122832d0650f363092849c1510cdd404e16d8c689c0311c418c864b0056088c10d821f20ca20dc5098a11143634846e58d171d163e2c524899f0bb20ce44388449088e3f7c7e681e101c20f044f987f30e421a2470088df134a177c25688e0878320dc5098d210781267e5218a931aba2b0219cc8371422345c43b86d50dae21d45098dcb1f16258c690821b00560c644cf89631a42087c10d822300560c6434489b11c02237c62789a50fea0b6c47084ad078e0ce42ef4a499492026c6ae8b04933f404c4cf85b30bb641ee25689a4933f22f445c891711ce056c4cf5065950e2c5c6ae8c0c933f0b6c1e745d9906e284c6e58f8b1422345c690887310ea1b5c36a84470783238c4738c4f11ae26c4265901311710896034864b044a0f044cf86c50dae1b5436885d9174e2bbc5768aa920ca21c43cf9093106e284c6e58f8b12c60c64434886707da19dc1e483c720263cea832c8371426372c4c28f8b14363a2c6908a5d15522bb418c8875088e238c4738c4f123a235c4d884cb202622e410d833f01c2078439485991729404e2da80db1a85132e2d984cb0bb517660348225133e1b44362844107de1764809879f14b6372c4bc90a8a0270edc849806300ca39b485545d988820fbc03482250bb239f44ad8dcb143a25e42408307106e30922ecc64b00d208944cf86d70daa1b4422083c110ea087c10c86c510ce19dc18c844107de257c809895b143a20dc2ec8b3aa0270c6422083ef12be192c7c5833d01b6176459d8add153220dc509896307923cec1e345d987de11042ec895b1b9628744bc88372151176610d83ef08820c643258f8b067a036c2ec896507920f1c0ad82db199d17661118ef1132e370441b8ad1162a30345f185c9022e18ac2758bbd0bb2176c6d9c4c70ecd17660158e010bb216641368516933f192c1e0831910ee11242238441174e2bbc5768aa914ba20dc5098a1b1b963a2c7c589851fbe3f340f080e1133e0cf48328db29f9b247448f88e3136233464f98720933f29745548aed01c20cfc10d8cd0878328dc6e083c1106e2e9a1e0ca3712aa26147c58319147a233c51a896308820fbc3e0848107920f1c73e833d05fa267a112c3190c962b8454e8b59168a11041f78225106e21d443b8a130dae1b546e589631f160cf41e483c701b63cea034cde100d10c264ee8dee82232b7c6be8afa80f3253457d40699a060c2403c811106320edc86383c10d8a1b444388fcd20f6424c4b2897b00d221ac1f68e7d079225640a88d2b0cde16b42e48b9909061c6c80940698fce0edc35386a920a60fbc2408307150601a46364fcd876e431c434886707da3c543548e7d085e372c15f89790fce01a43da8ba287830edc863830902220f0483d8a3710ee11047e690cd173d3f3683d8a3710ee11047e6507b92aa39f41f683ef20ca21aa1e0c3b710d2219c1f686770d5239f4217895112b20aa468b8e8b10ee11242238441078241e623a8b26878329745548aed0e461c840ed8fc91749044610c8223022241ec85d41118782087c10d822300560edc83c86c50da2431c36b90930221431e0318065135e42ae217886aa127431c85587cd0fb231b484950aba18e2f6c2e48edd0d524342088c22304320edc43488671e2a1aa42178111212b1d8c5cf50918fd22e82088c86910ce1aa44d783ed10e21b4436287e7076e04446e5897900d33e44240830700d1044643488670d5226bc1f6821f04361f9c18c864b076e3e2c19e80db01c201a418387f1090225e44b183c919e60f1a034c069167204445f05079863221dc2208aed15522e7c41e839f164e4334668c86910ce0fb433b80e1067a25646958e8b1166178c3918721218a076c2a288d68783088c015831919a20f0422486d72155334651b895520f641e43688cd0a0f7431c83d8ebd160d41ee6ad8d5d21a1334651b89f112aa219c83c86770b5e181c01e8fe48783192c66886c50daa1b441e04cd1947a233c51a8963146e088c28d8b9f219a088c84a4079861201e436286d70daa1b44668907b1a064242849cedd0b922f7a848c8750882111c18c8a5f15de2bb45548b9911ba) (q (ReplayFast.packedGroup 6 0x30b410c80e118222cfc6768be71c5224a6263876483b70c6400483f7076e3e940ed892914e22c045a78cd11fe601fc813837706fa2e7459890c317b216bc3728cd910ed409e18c83f7204e21dc51b8a3512aa27c46b88963067a3a4c1e480e10bae06bc598860b19da2f62813c31907ee06cc37283c917b225944aa833d01c2402a7f9ccd1169e192c8138de1160229c418c83f721163fcc43a508b86320fdc16d83c712ca25a44aa8a2f1cfa2a6c42a82191d362fe2813ccd1169e192c8134cd9946e28d448c8d7112c63a4c42a83c70d261a5410382ad19b141e64a2828aa04f2af45388b01201e0ddc845501b863228a45118955123233dc1e483c7040e0a2c02d821f02b6036c1a0500f86320fdc7cc8dbb1fe728dc51a89551ae2258c7c589851d260f24349900f1b7e235a7ccc31907ee237447189171f323a4c42a86930d2a235c67cc985055a33e44a84f99863228a4511895519ee403c1e44cd1969e0c641fb8c0106fe3e645098a111ae2258c68b8855078e21d43de82850fce1ed45fe492986320fdc3458e93144633dc68b83c9078e21d443b82db19a224a27efc2df173133463458e931446345c43b86d50dae21d41fb831919ee0f1c16d83c914522554778864b11da32246688ae1153a2374627891702b6038c1a085dd03fe0ce2668cef1191221dc36a86d70d8a21d416d8dfd12aa192c18c8cd106ee0df47f98add15323f7a808c0e306813fce644864b1fe60b7c57c8fdf91ba313c48b8fde9fe72aa48618ab499a321dc36b887505b625543258e7d130a333e807821b199d24a636a86d70d163a4c51489551de2192c18c83f719a22b8454e8b5911c6313c49482491912056c7f9805b01c61d3c1a081ff044d33463258cd0a01f0c647c5833d01b6056a668c68b1d2628a44aa8ef106320fdc4768cd106fe2b4458a8c4f049232247efc15b01c63eae1a085dd04360ce2644c5b5191133463458e9314523bc44768a2d1d16288c68b8dc112aa0c641fb88371cfa3e2c4c2833d15a22c5410d80db11a5076e1db80091f4a110466881db211536c63718db08a2b1b8c51f87f283b73eac813412b953a29445708835063208144718c4f11ce257412488ff0716038445983410bc638742da8339021a07fc1e6815b03b62d1c394851502553eae2208fab06fa340c83c4fab8d163a4c5168e8b1446345c51489f112aa3bc4220844708920c641fb8ceb1cfa3e2c4c2833d0436036c0708fdf1f562bb455488d29fbf1b442d7860b1fda00ec4694fab9f56430c55a8af911a53eae56e8a9911a533462208447089210ec42883b719a22d3c5708a9d16b22d143458e931452288c5168dc11a2e3a2c41b8ea906ea2c842b786c50da22d2c2e4811706da18ac196832f13962d1c280879116a5334622384490c9633445388b0118020dfc41b837f06320fdc5098d711b96258c7498855131e39f47c5833d0a9e086c06d88d71b7e24f40ad828b079933462208447089210ec42883b70d163a4c5118a2d1a2e3a2c539837506fe0df45688b15174e2cec547856f8e4621cc39081d10ade127425088e3058a247421b817703c12a3e543843b0d8a1b445f185c9022e0db4315832d065e2aec5de85010f2a305a539c68b1d2628b47458a231a2e28a46e089551de2111c224831907ee39f47c5898519d60cf410d80db106e2b4458a88d3804a081636a8cd0804b238c1028c4e8013002401288d2878b1a8c433886b0b860f1476e48d396ee2d04469901116d9295e5b987e916dd286606f813291a72b9c52b8fab16e1132e43588690fb231b2102c8d7099622d2024c6d11299009600483b7004a300c581804904422f1a024cc05169e2c045388abd0c9601245ce83ef06ee01a452d8e7d17f208643b187cd17f901a61bb83ef0882213418c895112b2372c67b8d171a5625e41e483c710ea21dc241848103660b6c2bd81790602238c62782e3123a235c12489d903c6056c37380e10b7638742a585de80932c0c539875717f9009618c8009004a01a45ad8c2f00922cf41be8205175211044af43398b6616d445a4205867208122ecc0b70219146e3bc850119750ce6070837d109a2a2458c8ad50632192c7548a131b963e2c4c2833f04360ce42ec8449088e0f043f78c26879f084415042098892403a024cb5b00920dfc6158377203501264268b5b0c9601246158209175211046768be51bfa28dc51a8a3d12c6233c3e0851a87771b1416fc5c90c6e40a2104c64b16b60124102cd03185501264268b1915aa20dc5098dcb00922ea422083391b9d012641b8a131b9604845448b1915aa11c41dd8e7d15122c6441b8a131b962614426847115aa04841dd82df088e11245088d1714363a2c7c583cf0daa313c4d888e311ae234c1e08397087628646478d2106320fb410489a50936081417d82710bb6133c02443bb906e284c6e589851f16286c7458a111a2e213410d83390bb211242238871079d08262d78be5105211c441b8a131b9626147c58a1b1d16284468b8121109a2a2458c8ad506320b7c21d8449088e0eec1e786d5072e045c1e08371048e0822034c025001201a44268c2316ba0edc5474fab99ce1f344338763059231b2547ca8f163e1d5c2ea8bc10f42304467387cd1e2a219c63682bf059231942708766933f1f343b1406980d22d747d58377133e) (ReplayFast.packedGroup 6 0x367c38981cb03d205126d2c2230f920d0446c88c3189e23dc2bc80e7015e183a4b9cbd10b862c5c5438c0d218e3e6c07b80ed0bee1ed450184df052a01c2276d09b022e1c0437e836d06e20cb43da82ed1e5102b659d82030b862c545688b17150a110422384490876192c18c83f7076e25945148a371dbe1134749885510e625cc33b868f0f7a1f9c46c8c1f055a1f241e68c0d02a2056c7cd8d9f0ce602b43da85871406084414d837102260062101c6c50da2426c5f1412789da11040938d0315d9049e220864b024e080c6478d031551323e1fb831912aa0cf406e8e7d0436261467584470892323c5118a2d19ee345c7458d0b088e112418c83f70d1e433a647c3f70632255406e8a9b130a39f4675844708923a4c42a868f1f52235c46f88e313ee1b5464783cd12d228f443987ef0f95323e4aa8ceb01ba1a3c46b893d048f086c145420392aa0fdc18c833d0882192c1018a2d1d1642a4123869103021c8c36286d121a2253e7fb830b8c5e18f45964247840628b47458a231a2e33dc4aa8985063233ac22084470892091c138c6d5040a27cc347901f0e4d091e1fb89551cfa086c18c833d130a4332101c3f712aa39f410d8319067a26146758441088e11247498f630d1e3ea446b88d9118624f448f88f703c2039c00288e30daa0a2c1e6896712d23a2c51e8dd0824f192c4b289df145228dc74986770ea2255c4a88959191e25846e18da5024e00f401d8039156204bc09880d50e363bdc3078ab4824f0004749868f07ee21547b1864b0bb2049a000c029004e0004097412790e625841fb88551d261a3c7b1864b0eda27cc3f985790fde1c9c7b688730fce1104223844907ee080c10f82b31ca6434c307812704e2091c3bd908084070c6446b88df11b636fc4a789f706161f2c1118e5321a6183c3038107024e16e40ad82711172080c1e650d39a062e623b6c4470892237462789170ed93db63f78bce8bb3111c22483190daa1b4438d88dd189e379c48b890111b20ab41e6815b0bb23db26d2c4411b4a42a65548ab1209e2a626d2c64b0ea225445148e930d1e19dc1fb88551ec628dc4b28441088e11244b98da5089a21cc854876d149a413c52e476d9d261a3c1fb88551ec6112418c88d9055a1f241e6815b017a002c00688ef0eda1d32854c4410c9629945cb8b2b2152430c5e14da58882111c224831907ee1b1436a86d1189e43446d28a4d14ba430c53450d196560b7c5e1475194520c646758d3a89db1d445148dc109da20dc58a44ed8ea228a44aa8a2d1d16288c68b8cf71b8227c44cb84ec951f111c224831907ee1b5486644ed87ee0c6419e8441106e2e9c276869101ba060459d8723072e2a3a276c83707ee39f410d8319067a261432590d10cee1a3c27650d195a2111c224831907ee433e10290cd9b8e313a3a8ce931ec619dc3478cd90ea225544cb89f11b8213b2863cbd10b8617e2276ccd9063233ac4c288c311ee0fdc19e80d511b2111c224883717a22b442e18c4f0daa17e42fe84c7177a165405a80d7008e42ec2768516816b2f440738b3b016a02bc318860b17c5336658a87a915e11d4618c8cd90ea200a4013800119d641e64ac8dc3025d1d464b28e930d1e0fdc7b184470892192c18c8751000e2b4441b8a131b962614685cfa91a151d463258d3b12b628744a88a3712ca0fdc42a87bd1d261a3c33b8f63076e20dc5e88a870b8641e443987e7183e1d4415487c9181a3e6c41987b5065a0cbc04782a08ea328dc43987e712ca1ef422384490c960c6446189170f6a0a141e6815b0ea202f44775079888e112418c83f70d8a1b546278da591b20ab41e681511b3d34ee4b28e930d1e3d8c223844906320fdc73e89851f52086c685c8df20f20f3266cce930d1e3d8c69d8cd916762a645268441088e11246854d3b86321b446d290c71a762a126d2c03d0076369456850c79d261a3c1fb88551ec6192c85450bb9cfa2614855c21b18c142a636889650882111c224831912e6113446c8985055a25441e6896102b6409e2dd80b70c153366749868f1ec61104223844919b22f8c5348ab51a1720dc5098dcb130a236462786d5089933667498677088210ec2e48d0b19b22b445548ab10f3e0e5c318811715820db4196832f1aea17da685ca8514ca29743cf8631072e045c53a836d1a163fce26e85f68ea3236446f8c4f13ee1fbc3a887ca9f530c644c2833d118602c448b815a99b3112422384411ec625cc2e48a3712ca0fdc42a87bd1d261a3c21d864b06320edc08b8cd910e611343f388d9130a0ab43e4895b079a28740ad8837015a2f445438ba7183e3034318909b072e1ed47d48fb304220dc2226ca3713be247c2268c4e99b3111c22486c50daa426c6278bd111b2263e69c898e92e728dc4ef89171b7e237448e86d5089b27cc0f0872683b7192c18c800907ee0edc7d281db180a2a3456c8b1d16ba1a2c7498a29144628b477889f119ee3a2c668837f06ee0df46168bab167e430c5f385af1c5238746448919095a038c22683c9078e081c45c891502b61b4c0d38722889b11340dc892583561c8a226ce1d01c638a42568c890b5e0c6422682d9079a056c48a8dbf11fe22e448e810b0e8e07843068fdb0e5111362268973124a02140f08f1899a31a2c7498a291b822554778831907ee20dc73e833d1536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfdc47d8a291446255467b8d17067a0f2443a88771b7605ec058908b03660ee247dc31907ee3a4c42a854f19f21a5c0bf8189079223ae19e895512c912c65e38441173a12c41bf837d18021d6e8278b30896311045ce84490962340c60046978d2e230c4e844b19a6e0fdc3cf8b0114e20c647498855142a259425881890bb334e419e44b18a9e0c641fb8697139e274c4e88dbf00c226141568951079a056c005800d017a1e4c47588ee815b076c325831900120fdc1db8fa5015a12c45a48ae114a223ec1ba85d910ee28dc51a89551ae2258c7498f6310aa0f241e3868f055a236c47a892d0eb62d6479d8b2106f2409279dc63d107d1d6e1c0875a9adb00644e5475b855a3364073834103fe1d6a66cc00b01620d043adc75b044d17661ba86d1169617646b68b588bb30e042ec8b2091f72944570831907ee3c8447d8877146e28d44aa8d7112c639f419e8e9307920f1c15581ff01621a3c46f88c3128a245c86f815a91f73c8454e8ae106320fdc36b86d511f628a4511895519ee345c19e83c9078e21d40588f3a91f71b445a586d50dae3c8454e8a5115c20fdc74988550d1e23ec41b8e5316b123ee18c8a131422372c4b18d171cfa0f1c43a82b5202512c618c83f7076e3e9447d8cd906ea0dfc1bb837d040621dc51b8a35147625544f889631d160f241e38d710c960c641fb83b71f4a3a4c7b188550cee1a3c15684b121523fdc543c63d06163fb452690b48963192c5428ad1162a2e9c59d88db118623d448b8a8709622f8a670c3410162039a543cb17150e170c84d84ed0e021bf422b8eec929f006450142038da2253c1018b3a99b323ec325831907ee3c8466c8ce121bb3c8418c83f71d2621543478cf9000a21dc51b8a35147625544b18e8b19d639f41e483c704363fb477cc8df21c10016749871b0da21b1433b831907ee4374002809d15f2426c77b8cbd15ba03540828ef902610016749871b0da21b5c36283f710aa33e43478f210632374c4618005007600e455a89172136056c54c83c9026224244b24f2186320fdc79050e19f52251486f4cd98c960c641fb8cd919c328a4511895519ee345c73e8985067a0f241e3887510ee086c05882db0dae33ca66cc64b06320fdc74988550d1e33e466c8ce110ee28dc51a895512c633ac73e83c9078e235c10d8fa9127a437e03f828a99c33a4c1fb86c50da21c6c67090dd9bce29a484d8a4c99c302e46e9883715a123ee47d8ce106ee432285ac8d71186236c6df88f70963409c073815b068206bc10d860f0c1612c445c4f219ec628a4511895519ee3c82670cab115ea2994325831919c2420482488771e124322840cf6313ea0372824c6d50dae0c641fb8dd31452288c4aa8cf71a2e0cf41e483c710ea035c79d4dd38daa1b5c18c83f71d2621543478cf911b2237c62789f71ba621d451b8a3512aa258c7d483c89ba70c641fb82db0fe20f1c3e5896512aa2a6a67cc31919f1338657a8a6506320fdc67086d11bfa28dc51a895513e235c44c2833d1d263d8c80f868f2092039a670cb2b0c9643445e186c5218621dc7848b9691f72bd4532864b17a20dfc41b80b986320fdc5098a111ae2372c4b18d171d263d8c1e488770d1e1b5c7d440ad83b60edc0048fa5088202b45a280b91a062d622bcca2d1d161c8a226c68f2169049e0ff82ab051502e6325812706ea0e045a48b210bb2170c2208b45153a294c5708447089210ec42883b7089a28a45118a2d13e2345c74588730ade19dc347869109da2d2c05c8dd30af207843078607123a16ec288c8fb021502e622084470892237417189231356078439388170b421444307860701720822226cb49164217642e18a9d14a62944570831907ee3a4c7b188550cee1a3c2268873146e28ec4aa89f11d1613b45a580b511e6236415a9080816b23f448f8c4f03c202d2276c63119c111363de8f631642176454e8a5314a22b8c57087e716aa13b45a5844d11b21f2486dcb5121b31ed486bca270ec5113647e844d189e27c42bc89738c1e181c05c810a8bb31b14368909b1695049e54e8a5115c21104223844906320fdc09388371426284450d8d711b96258c68b8dc31d263d8c42a8e7d067a1a3c15a80d70bb2236446188d711be21cc6278917127a27dc3f7815b0f960f3410e828a824f2a745288ae107ee20dc5098a11143635c46e58d171d163a4c7b188551cfa1a3c15a8972815b076c1db80091f4a049c6f080aca1a703541a050818682039c80fc0af0b76182a4b9c8d904e2313a05ac7271e3215ac2dd810b0c1d02b600483b71f4a076c093837f17a20df459d820308822e9c58a8ad1150a0dd4223844908760c641fb8851015a25544f88973144628b468b8e8b0ade19dc3478691016925ce1db8fa506ea0dfc1be8bd1015a27c44aa8b3b04061104223844906320fdc7498f630cee1a3c80f89dd13b6258c68b897310e5407e1be837f162a2b4454280b5a03e2ef484088f311b202d4867c21f0681420648f8c4f03c21654393501f86fe431c6e8c0d51b4b09ac1a04ce1822e0db46708371065a0cbc2fb84b9008525ce1db8fa507ee21543de8e930d1e19dc7b18bd1015a27c44aa8b3b040611045d38b1515a22c5c5438a85088e112421d83190fce307c2768be31b4a30344b987b50f6601341428a270a660f343b381510be6) (ReplayFast.packedGroup 6 0x37046028837185a3c8482d8b3f1a0622145d541299f8a3a4c5168e8b144625fc5148ef117ee301418c83b71f4a33442d8837f06ee0df448c8c2d167e1664328865502a6055425a87210ad229ca05cc0ad076e00247d2885101720dd40ed8b4f15c22a745a6867d0d962744749843b0892111c2208a29144628b45a28ef113e2345c7458203169215bc5ac905b164220fc3178723169604a47f0456f968a2d3c5a686cb153a2b841ba83810add080e36583750b6222cc2b741db817202b41db80091f4a0dfc1be81db04062fa46008b3120b616645e388770d02374a4e7cd711d25080e1db8fa513a22fcc59782030b3214fc4e74dd392763a4a0edc0b906fa0dfc05683b700123e940ed8be918022cc482d8599178e1a047498a231a2e42320edc0b906ea20f40ed4203a0b62cba0edc0b906ea0ddc1bf837d001202b40ed8203088e112421d83b71f4a21447e88ad1162a2e9c7498a23145a345c745856e942b170408b837106da0cb419790091575076e223844908760edc7d2885103b614fc7498a29144628b44bf8d171d16285436588731ba62bd4558856f172d374e3658ef108920c642d889190ca219542ba84b502a629ce2ed87230e42151480c4a1595722bf45cd8b2f0ade16666768fd28a7f1a2c7ab41db888e112418c8bd117e63f445688b150b621b2c7498a29144628b448c897f1a2e3a2c328865510e615d425a815305c623744d189230a42078429f8724817302b418c800907ee0edc7d280b9169e2b845288a9d169a19f436589d11d26112422384411452288c5168b4512aa27c46e0897f1a2e3a2c73e833d10e620dc5ac839903b62d2482d883f164218bc3918b4b02463f820edc5b101b62464328820103b502e6056831900120fdc1db8fa501722fa450a859912a2256c67b8d17145e0f2443b864d1d25166650a859914e62f1c1fb83b71f4a39f454d821917f2374c5118d1710ee3c867298fd29ba70edc74d8a1e94e72fa418c83f7076e3e943408e931452288c4aa8d17067a21dc070900b1fa528562208b9d1a06166660087a9176512c64b184b0817302b41db80091f4a285479089d114da2ae457e80b9106e2fcc2cc895112b6345c5178dd310ed16664e88afd157229b4790859906320fdc1db8e7d130a086c5398b2f209221dc51a8d7112c6287c74983c9078e153c77c4a7393a229cc5118d171bfa33b45eb4a7393a2437250ac441142a29cc4ad8a2f1d2619f48064a738b322854220844708920c641fb8ceb1cfa261419e821b14e619f43658e931452288c51689f112fe345c74590012102035c3658fed0e4634e4091803d0c1e394c55a50019d2628b47458a231a2e17548548c8f9fda081439188e303024002539cab915fa1d4482d8c8f165d28562208447089210ec18c83f710a20edc50a867d1d2628a45118a2d12aa37044bf8d171d1633ac73e8985067a086c41b8ad1162a29cc84080d71a731b2c1028721189e236445a853f0b7a1942539cba7162a2b443658b3b072e15ba50acbf31a6e2bf45368d39142a34ea2ccc31907ee16644e88a6d15722bf45e2868b1d26288c67b8d17078e21d443b8dbb05b61b5c7cc49d18cfa1b2c4e7ce9311a724ec43b459988821664864831907ee1a2c7498a29144628b44aa897f1a2e3a2c6758e7d1f16261419e821b01b6234c36585b110e6194448c8575096a273c29089a300c22a4400749cf8a7e1c82469c0db0d163a4c5168e8b1446345c5148ef1088e112455c8afd11a516665398bc517a219f44e941db8aea12d462840ad83b602b45ae8bd50b321d661bf837d202630b22ccc1db015a2f542e18b5d163a2a34602864b063200241fb83b71f4a1d6479089d1185a16644a8895912b633dc6e18a2f07920f1c7498855055a1a3c4618917016e416c59f8bc1008e04c409781d51b6902de0d780b702b516665ea89d1185a0edc7d28f21163a2a3418c83f71cfa261410d89cf144628b467b8e8b07920f1c81285991df140965ea9013a0b62cfa4e7c3f706320cf406a83b71f4a3c8458e8ad9151a3a4c33b868f1dee17e42fe8be70c7a131c59f8bc101ae011c85d85b909de273c4c288df128a39f410d831907920f1c86f8fa893a334e44e889d39a6e3a4a4e8c3f706320cf44c283b71f4a3c8458e8a8d0d1e285446d896511ea0f2441b8bc11f5202c450d81af034e039c6e1804702611d660ed80ad17aa2d74602864b063200241fb83b71f4a41ac61687591452288c5168cf71d16416c59f8599210227422ccc68f0b31274618c895516ba39f410d8985163a2a343ad88df079a25141dc45999782166439481df20951d665ea8b5d0b8641ac616864b07ee0edc7d28e931ec6215434787bd13a2255c4a88959133225846e1875905521f246088763047a083c419475997aa2c7456c8a8d11b2236c4c3905b167e20ec69f8bc1008e404c3ac843d20951d664e98c4f09e23cec30387590956135a809c1b5035604c279dc59509e2145a4e9c1b90d9e313a4e8c677163a2b6454683191cfa261419e821b11be03544a28ef70bf217f45f3863d098e2cfc5e080d7008e42ec2dc84ef07721d6c1e689cf92ca265c4f885170e32181a3adc1b11f5112c605883cd07730b6414540ad83b6192c1db80091f4a02b45a78bc709620ee41bf837706fa30043ad8b9c87732c045388abd0632)) (q (ReplayFast.packedGroup 6 0x1fbc7008c4e91ff213418c8bcf17e22e944be86cb0b6219e422083ef146a3fe44b1898118160f1c3288285183a14643e687b8843f192c10f88ff146e28d451e8963119e252c7fe8cfe92e7045c31b8e70929725544268319179e2e9422083ef06ee1f042408e7d07920f1c4c282fd199d23fe325884d0632334447f86c50dae1b444a5844107de0ddc183887509021fc44bd897912aa258c4c2833d1cfa0f241e380b102f6086c679494b9fbe2c9a47fc84d063221dc439843b0892111c22087ef0fd22e5c52f8aef15da2aa45938b951742238c473839f13fa247447f8b990b5e3b544ef8ef113e224644a68973021612cc005894b11d13b562ce87271daa0782668c84d174a2ce422088771bfa1b1428dc2df17c1087e1be821f0a3628f446790ce8a370df44268cd11bfa21d43f387e921ca255467f83ef0266296c73e8bc317962f2410c851aa1cb25ec867d09f19fd40c6197832d14113c863d9885f0cd933462208cfe843f2f3c5d28441026501562db860b0e4e041402a41298252087c87549cd86fa257c4c288d8843f17541e180091142334410f8a37146a28f44aa88cf139a3c847fec4411f370fbc8264f21914243924e6c963109a0c645d2844107de0ddc2418481067a39f41e483c7130a077417e80b11399087e668884d043e110443b86c50d963c8210fc009078622844be8cd10baa21345cd8a5d14be2bbc5768aa9164e1b2c43b887308761f9c1cf8ba32062087c5cc497d909a2fc44be8ba49e13110443b4cd180120f0c4508cd1147a233c84f90e699a30df445090e9109a0c6443b88751b761b2c36b8ab915fa2e6c5f883ef213e3ff43f8897b11ba255448b895f067a035c0ad4129a1d643b432583c30baa213400488a1025221d478490e6825300241e188a1219e192c2ea884d076e04a478490e31f3504a635185c310ee37f4362830b0cda367c2fc85f7201203dc07684bb073e33440b78a0d038a070c09450cf80120f0c45083b702423e6c351864b0baa21347848ffd10ee05443628d9e9f373e6c5d243f386320fcc86750ed80120f0c87490eb984e1e9c5df50e988822284873ccff1749439659390e38c7a3a927cdca5f0d46170c3f38f9aa1173bdc8048d9e9f371fa45d18ba1211620cc197832d14123ee429a8673038e402477b8712956f3e6c29a8ab720d741ac33650e1916a1d624e9c68b13a5437e3b390c9944e1ee285ac7cd21ae1ee2854c5d120870cbc41949cd8436410a33fc67f139940763918721035207842cd901ca13f1104846c3ef1f213d1e3c58b528e23162c3884f09909a0ddc7844ed58b3a37bc0c2872699a31a8c2e186310bf203b42fb8ed5022e189c25c8e6b0089043609880d7021927360a986548cf73d1c4b9421f8b6e273442688770892111c43987ef11ba248c22081e10b6e1d644ce88f3063219ec668805f07e6087c1a080e7001a055c80f8521137619664c08658939b0c640bb867f07ea054c62f86550f6a27341428969079919ee2db8449088e237449187590882213466f88d913be277433d89f11302195430581570411422e2e186a3106619b4197832d0a6a2aca835c1c70ce5412e19689caa06709843bd4d199f923462521ca4315320e5c818c631142940ae0f088dd12454096197832d0a6a282280cc2610f01404e6ef8c1ca01b12cc303500b84b60daa804c191018600c2800c84d10ee1104223844906320fd46e98c8f06790f0e7ae83c316b13ff618c83ef1f220f244b189789ebb390c3d28f578f522eea6e9c3191ba53c867e9909b165d3ace593909b1731091e12383cc9c0326742d88ffd13be277477889191302176c32884ad1d65377e3e6886c9ba70fd47ae4cdf83c23f243934cd1909a21cc3f48877089225444ac896111de3a2c30387270966167466f4a9f8a9e2362539c7cd0ecd257e18c83f51bbd04ce18c895e813b028c04f809d0e5204cc48489de93fb172408b836d06e23cb41978261157638042808cda931f0a143da45438b9240a21e1cd851849080e003828a81730dfc4c740ad9f92427a004c0ad00120edc7d28b7901722dac1018543078628f23c9c3f910aa0ab41e343c3919e2d9482d8b23078620f23acc449088e313a2a1c0ad00120edc7d28b7901722d941018b6b20661b447298b6687870dd41df839916c10efe2208598840702b410143bb90ee111c224885710a61c8410283f90a9231a2101c20316e904a6196836c81732b9452a8b6b16820edc34580b916d21b2c2d883c316ea04a451b8a35147635c44c08e8b143e215c32a8651056e150c1fd83bf00c224644d184b50a4215a4390412996d22dac36590328173080c5ba8b41017204a41c1902a8253080c5b58b2316ea1a2c81883bb146a35c409443bb9bfa21dc1dd8b6684070f0c5a040b996d62d0405c8b752062080c5118a2f1a2e233c6fe887716ce1b1416f8b23205616661f881df090515be5738017003600644f54203968202e41018b748a3b2a7c419420396d61a2c094cd81205502e65b5868b15ca2a8452a88371426284450d8d711a2e3a2c42b8853040a0fe41fd80b910ea21dc36b81290fe22dca094cc4f010a23644fe87c50f261fda05ccae5154229542248447189e23643e28b72815b002405680b90251076e28e865082532d740948bd50eb22d740948bd51f8a3a4c5168e8b1452) (ReplayFast.packedGroup 6 0xfdc4268e931ec62154347868b14ca2bd45588bcf0f8e41dc46187ef124621cc51d8e8b19bd091e223844907ee213418c837d2102091c5148a23145a255467b897f1a2e3a2c0948cc5067a2614439821b01c2035c57a8ab1179e1fbc3ac90771b8e1a1469c4247909a0c641be9081088e0fdc74988550d1e1a2c33e8a6515ea2ac45e787c720ee237c3f7894510e628dc51a895512c60026662875b048d001602a885100120014455430b8b82170c7e940b58b72181a002c3c300aa02d400289671fa5001600286d10616207a3a8c5c317be2f6c419832f065a28346ba8aa718c904a6014802b0681001636b86cb07ee213418c837d210204a43a880051452288c4aa8cf7067a33144c283c9078e035c10d815b122e331c68b88750fe20a2a3a8c37d109a0c6484083f7073225f47498a291446255467b833d198a261410d87510da21b2c4268997151d25f6438884d06320df484081210da21b5436283f70cee1a3c38d87191bce25f44ab908b1569255e3ac9077139a0c0c3e389571d9220824bed08b15f1184610d8a8e82531b444be40b580aa0f0c05a81290732184451a8d711d2619f450a8b2e8c230f0c02a80b50252213443b843b143e00f401d8ab9148619f455a8e930b6e28a44f88610943f342c42688730fde21dc22384490786015405a812908e20fdc50f8a29144628b44aa8cf71d1634ec6c58759127e1c8c0bc902a9b17028c04f87249a77287c5168e8b088e112433e8afd11ba2ec44918ed4943f21341db8e931ec6287c347867d0f8e29b457e90769a170f0c02a80b502522ce4679c63d043f0ec4420412987ee213418c837d210204a410f8a37146a25544f88d71067a33ac74980d501ae19dc347867d1dee2ae457e8d8b217616e48068918843f213443b88730fde087c55c8aad0cfa13ee6f78e751d25087e2238449109a0c641be9081043e24244aa8001130a33cc27d8cd18cfa2a1e7498e750e4113ee57e84fa843f28a410f867b8cfa3a4a094c84d06320df484083f7159a2a045888bf10cfa27447498449088e28a45118a2d12aa25fc68b8e8b067a33144c280d7043634e205ac3c308e201541fb884d0b8604a433d8a37146a28ec4aa89f11ae2258c7458e931ec6215433b868f19a21d4442683f710aa1f1c749868f0cee3d8c2e1864b0baa0c6405a90dd07922a1c6e885f8816b21341fb88550f8e170c74986770d1e3d8c18c80b50616342a05ac4470892170c1fb8319016a342e2fc80d51b4a0cf2679c0a31f9102d631e8fed016a293446c4cd186322a045888b390c7a17e406a83f30682237c1118a5f93ee1f2a33dc3990cf6285454c467b873219ec52f417980b60c640c08179048e0d0252fc30b108119ee238884d0732297c43b88730fde1fa466889f10fce111c22488410c7a2b7459a88dd120219ea668c84d10e61fbc43b844708920fdc4ef8a291ec621544098ccf9fda40ac3934a5f9672285631e88408253192c1e1805507ee213418c837d210204a451b8a35147625546b889631d16331467589851d26437410d868f0892111c7f68d0a8253192c1e18055025228544b38ab4942b0f0c02a864b02522134439897d0fde0df443b8399043e24244aa800109f6265e6af8af892fb2f844b3c3991abd04a6094876d959a1d463d38aac82530df4426887710e604a43f7821f1212255400084fb0e231e9c57844fb86fa331410d898507ee0c6419e84470892213484087591f9227346e3868f212e259a10fc4470892213418c837d21020fdc4ef8a291fda3a4c42a88e30ea21a3c3e3895911ae370c000412986fa213418c887710e61f9c1fb8a8116222eec023812912aa265c4f88795198a2a6c19e8c150432086c60580d70ef21d9427584c70c0e3cec2dc90e082532c4454083f7109a25945148d3b10aa255c4a88d3d0f7a26643b68761098e3cea02ac3c3001204a45ad88a1168a110402a8b49043e1b1436586d1169a2d2c09982df164104ce1bc8132843f22845a283ef08822a74528884d063221dc51a896313020f1c142821f169a16c433c86510a322d543dc87cd09f62d4210fcb45109a110443b8a3d119e427c590831907de28d44b183c7079228dc54e8a5115c2192c10f8b4b0e2218dc1ba82df022e1c04026814b029a065c0fb471186320fbc426844110ee28d44b183c7147a233c51b89551cfa1f04155902e843f27c418c85af0c0e409c4a68919096606bc103905080ab0f0c0948b5b076e015436286cb0da22d345a585c30d4618bc65e866f0bf2070c064900901ee05ba02ac12900120f0c5ad88a1168a11045ab8a53109a21dc51b8a3b147a27c474588cf213e2c8431e821f169a0e7c0268b470b3a01545a585c12136285408b86271e4a1c4210fca3d119e427c590863d063221341f78441146a258c1e481510b861a8c33985f90bee12ec0768e6b139504a61e180090252087c875494b873e099a47fc5af0c0d19fe3c18c18877b04641b6421f909a0c64450821f11fe0ef422083ef06ee0c1c240897b12f225dc4aa89631a2e0cf473e8985079221dc43a8dbb02f6086c0d986cb0fe22ae457e90cc877b213418c8b971736297455486cb0b6219e41de8a37146a28ec778891913023a2c459867f0ca2195428c815702aa37945d190b5173d0ef633c86cb15522bb4426831910ee21cc2248447077a))) (q (q (ReplayFast.packedGroup 6 0xc64778890912aa24642ef812f067e257c4c284cf095a041c8554fc9897e16142824fab8d6621aa6a8c3771aa13b5644f883a9507227c4268319076e2e9422083ef06ee3fe443b8c0b146e255419e8a830c7e18e476a4a8395062c4c6608b3901c22f3c11082b118393db669d8f3b11d53d5e3198bde9e7722946814f25914a362c3e689af10cd34ee4268d3b16b62d645ab8f25168a3f742208d3110ea1f9c5aa879713fa2d42792cd3b16b623ac5aa88a314a62b8c6f3cfd90d66379a685cd0b19c13be642684470fe221d26a9c7d71aa529fe36286db14fe2bfe05380ab15fe1a7439e4a7f9b162fbc53f8d5c9b17362c3e68033006a1d9a6f2cde5014e02ac0a387409dab2ce40708bce9ce31ab4700c5c10bf134e60f88d389bcf3f647b584271e35379605380ab0e7d374601e803b0c1936963c48c14935701844d543f586320fd48084d8b99ce10a450b4d7587da127269dcd851a753546426844119c240b443b4d3b9eae309269cc6351aa134661bf8377174d342e4bd897912ee25544b18d17130a39f402ac3c900aa0f1a670c3ef214d337e1c183be8d1f0fe466e88d70d1e1f144294cdd8d220fec42b4987865a402a26bc4d7130e236a663c9df1dbe113446b43f987f2323e3e38854956f27c4778894d024638724ffca3714763bc44f88e8b1c3a419c4a647f793fe1fda475c8eb154f2dcc547cb4114871e9c5b14a1f8706077c24349fd8f9a43624e8c4bb0aaa138a4e6d0090bf9265e112883292fb08c43b149299252176a4abc7a7185115e62bc8e9291e713bc30348eb800a1d6e5ae875b1851207e46789e68eb71e9c5e0426984d228ca392c5c30d4617e228dc917128a1d8c10c834101b6175c0ad891900fe0f0e103828a86070c6433b864d1dee0f2406a88ea850f255419e42478892111c47189a90d261a5483b87c706061e9c2cf88208013237c4a283f706320022095c3f7109a25444ad8d17145e21cc74988550fde1a4c34a87c720ed0016002809d97fe2d3c02dc7a7176501566dd8875043606cc16d8cdc800b0f0c426831900aa21441fb800515c22a7402d8b490d163a4c5148a23145a3bc4484895519ee345c745809d13a20f241e388771bfa36ec43a81b305b61b145a58c4f04922d342e48151169219bc33a85570d8605dc644815a813b213418c8449088e11045ab809d0d8a1b2c3688b4d16960b7c59080e102560cf202dc00500aa0f0c02d8b57109a27445a685c3048e21dc6fe88750d8a2d2c3f4862f137232f45a985011066032c8254247969a170c5288ae107ee0c6451b8a3512aa35c44b18e931ec621541e483c70f2619dc34787bd0f7e054414288db1186237c5aa892d122e25143da8d9f0ce61624123815b001602c41138340848f069403f871305163bdc0ff90d280b700141e18441168a0e6402a805b0da2357c5a5405b96ae11045a2839907ee016c7498a2d1d1602766f78b4680b72d5c21d8851109a0edc33b867d169a170c02d8a351ae221543df8b5110660cbc1968d752159016e2e18a5310e61f9c5aa8833065e0cb455b8aba800b01541e1800500b621344e883f7013a091c36286d70daa1b44392868b1d26288c68b88750a360a1c19cc319144633dc1e382db079228a44aa8129010a23746278945122e406c2da833902b6086c8084725813a091c36886c5109a274438c424787ee213418c8877146e28d451d89551ae2258c74581291d263d8c42a83c90f26265c347868b0f7a236c5e788f50f7e2f243b1821919c1027642689d107ee0c641238877013a1a2c056861193ea3a4a04ec37d013a213418c908113a229945589048848f0df404e831921020fdc51b8a3512aa35c44b18129198a261474983c9078e086c3478ef880b70fdc42683190892111c220805b172e29745768aa90d163a4c5148a23145a3bc44aa8d171d1602b459382050eb23eac64786c50d961b447ef8b9a815b0df46d6405b80b61b1436586d1048e184438c8287015a146e55c8a9905be2ad2143cafd15ba0b7c57c40ad8d8a1b2c368851b06320fdc7498a2912aa04a45118cf71de21b542238449109a1d6447382490e4a036c071815b079a02b414383391172246425685da815b0c6474983f70892038c36a844711ba248c5148955025228b474584410159146e59c851b17e11c960948faa8e3343445e246118d16434429f424787ee0c641be809d048e2ac434580e11d2609c64fa833c813b2bd434580e10139091e426831906fa420436583f7048e3a4c5148a2312aa33dc662833d130a1842123c84d06320df484088710daa1a3c345871914ca255c5e7405b848e0e644be875b145a3a2c4e6875b145a3a2c4cb884d1446345c4398a2913e225542208447089209c402d83f3191e10ec345853f15ee299c5e78b2b0fde1fa43ac8bcb11e627f4073901f178509c63ad8a2d1d16265c4268a231a2e21cc18c83f7145225540948cf7103e1c9413880e31b4909c6426831907ee25540948441088e1124138902b0e451c964268873063204a4220844708922f3c3f7875911ba24fc4918d1902f2205c392481f8d22207a4bec75b145a3a2c4cb8a231a2e28a44aa898512fa27365588acd0d1637bc556499795ea1a2c6c5497d87ee0c644aa833d0252400442688730882111c2248c8f103f1a3c3458f6d20ed1d6e22084470892) (ReplayFast.packedGroup 6 0x4320edcd65173504c6220833f0afa3e647ce84470d8a0fdc42683190e2e3a4c42a83f90cee1ef43e2813102ee1a1c6e98189030a05fc4a8895919ee370c1e681db0dc61d6449f828b03fa081c47785ad0c0617e42fb812d096203b41048b9f09ba2822258cb2707e722947fb433f9aca2e5a0edc4410876076c77b8cbd0182426c01841db97322f5c1cc875082631a5c36f907680ab01ec5668a81162204c40ed863f0c722ce45e7837d00a9076e5888a81159a076c6ec805587ee213418c805507ee213418c8e9310aa1a4c34a8cf911be23644fb87cb1536254467b8d17078e0f2443a8dbb03660b6c62741db979e076c1bb837d174a2ce4104c8a520b5076e5888acd07ee213418c871703b601565148a2312aa33dc68b8cc5130a01520edcbcf16222a041fb884d1d2623ec36d830317c104c65888a81159a01ec1fb884d06321c5c2248447088239c431f86390c662ce45e78be1177602b407086e3067e25644718a291b8624747498d4b0d2a079203dc3f7109a0c640ed863f0c7218cc2588811026221dc51b8a3512aa27c46b8896302523a4c42a83f9078e0f243e2817f1186245c03d837d16562cb43408dac80f70c641fb812902fe237c4a288db198a0cf410d80b1051601fc03d8fa911721a043278bc311e62eb2098c31907ee2044098837d153229345958b2d07e62ca2098c31907ee20446a888350e2e009c0988a291446255468b8923015a2a641048b2c92473cec5cb4811813e2b7457a8d8515e104c6098881a804f00a4013824d19d641e452641319d261a041fb884d10aa0fe440887c5089235444618f6d124600ec01c8a99156a07944a68131121e270a40dc7a7175912c61fb831916722f3c5f08bbb015a03842d7895112b2258469586070a1e177a0edc3f7109a3c946a881db10ee28dc51a8d7110aa1ef43df824b12aa331410c8763107622945cf41db9e4a092c22384491aa20fdc42683191f323e742be84b11452288c4aa8cf712fe345c662833d130a21cc10d87ef189e24fc14583cd02f602c446c8dc7116a1a1480a81da8afb359457644b1909a0fdc42a87c51d260fe46a88f9d1f32111c18c881120ee236c46f87ef128a21cc51b8a35147225544b18cc5067a002410d84b1117216f428f89190966206c2be4f9d9aca29727cccd6515513db61fb8e93109a21541fc88110f8a111c6b7812b0fde00248418872902321346e989511a2e20444394f2587ee213418c8a81162239c443b8a37146a35c44b18e9310aa1e4c1e48f251bb30ddc6ec4f2582fe153c46f89f712aa2a6c3e54e71888237666b28ba49a830b1418848e98512288c19c8d40851316bc1fb884d06323a4c42a83f90d2a1a4c3df88c311b6236448b8c4f1df228dc51a89f11232258c1e383c90512056c05b800d0c1a13cc4744d8581c202b46ec8d4a92d31b8436f83f7109a0c6474983f90c9a1a1434383c911b225a46278a3d1df11f0e1fb884d0632403c7d487c31df117861fb884d063233dc68b83c91df236ec0d98f9884d741dc13583f480bb092418c805d0a8a178406d8dc702b6081c1e6426f84de208205cc0691b0a02e26d6c0b712990fce2d78209146e28d44f88d710c0e13c43a64209825616bc42688730fd21fbc1f9874d01b628a410489bc81730fdc4268c2515022c441bf879f1dfe02e45098d711b963a4c42a8dd30a9e297e46f8a5e8e9b213474983f91add0fce3ac83f7109a0c641f983410436088c6b78e9314523bc448c85e1095a1d326b7c6950d2641da69dc6850d0e41da66aca2312fe1942622c69300112bfe4b48a2e94ff055c0a980e694d71e945f9495f83e204d61cb903680d323ac1db8d3b00d22d6c5718a5316ae227c57f86c5026a18cc5a586db169a1a7453f8fd916a92356695891a826b1b1444f8a9d15c2213418c83b711aa2d14535844107de31145a686df0dc21b6c5a58135169216c44af89511b9633dc68b88ef12f20f1c77c82070902313c1828cd492bf2d2c1f7831912be0cf2685c2ff090133fe0f8873a95ff213418c88d5168a11041f78877146e255476a863f0c722c845a48a6f86f236b24afc0e11f39235644f8a5315c6379c5aa40699a76213418c88eb12be23540348ad51632309c5d4844107de0ddc68540698d8a0c641db889f00d23b5431f86390c6629fc5378b9917862cb41f78377150637540564a7f8d3a219c4358f15059a10bc0c981990ce21cf42bf80fc826b227c3568e71197a29fc09a873a950711046704a7f913e1ab47388cbd0e7603040cb803094df213418c86e50dc61b6c5cd8ab915fa11041f7837719c225ec4bc897712aa258c68b8e7d067a26141e48ef9043605ec866406986321c5c5668a8116222e941f78ed50c7e18e43198b39179e2f8405686db00d129ae34e873b10ce21ac0cc8a67859a10ba46ac8d521d5298e25c84e2949f170c34c85f891ab229436287171aca18cc46a8d6f14d6379c5ef48d594fe359431c863f114a1b1436d8aff11aa0df452748d5950629bc4ac8d2b11aa293e59b8a4f1bcd235667f8de714ce23545314cff979a2ee446ac5af01c2235253fcf251aca18cc5ef88a514fd29be5418a6f04460fb473e4a6f94de38545f74a6f9bce21ac34e8a6e950729dc6f38c0892bf34ec4758f6d12be309c6a88ba892bf2a0c6a88cfe867f011c2d780e106fa)) (q (ReplayFast.packedGroup 6 0x6400b8a0485571d1c18d89188517101c3e4885485130e4c1b5426f87ee1a04136c33d1a4a1772135c70710062242125c89b2185091e44e8f64837306e4627420984b20e7413f420381ae0c7419e41e58bf217ec0d08c6a83b7006400d8040831b1b7c3f941359b66177a098c6270b16000a095c63919d102e626f8760810b1b6c5ed40838b621952034c0c100610176426831911d601a41fb800915c2294454e8b5701720174041877116b204ac31f863310ee3be46dd8b2116962d1c37286db01c2021414489451452288c4aa8cf7068204a609383c681072a745288ae1109a1c5c5a4863b0c722c845ac8ea90252284c041887680bb2a7457083f7109a0c64098805d16b204ac43b8ef910ea36ec3f38b55026a28a4511895519ee0f1c1e481b3010a2514093824b198904d61fb884d10aa1ef43df90da8257294457083f7063228dc51a89551ae2258c749885507f20f1c1e486810d261a543de87bf1186237c28d8b5080bb04c454e8ae107ee213418c805d031a28a4511895519ee345c1e383c91df236ec0d98c4f049224ac49f812b024e3f741c0834107ea2c8406a80db03e204d40ad86db169506363628a9d14a22b841fb884d06323a4c42a83f912d21a4c34a8b4d1186237c46c8917125e06344aa8dc1106e0e04590854316961b943718c4f1df228d44b183c919b2056a0c6c84d12ca28dc1e48ef91b7606cc627417981c23aa4653833c80bb04c45288ae107ee213418c8877146e28d44aa89f11ae2258c74983f9078e0f2434086930d2a2d3446188df122e24bc05b812b07022c844a6805c82632a745288ae107ee213418c871716921dc45ac8131010628d477c88751b761f9c5aa81791452288c4aa8cf7078e0f240d988dd010a23dc4a28127198a0d041ba80b102f6039c41f8379114a2d120bcca9d14a22b841fb884d10aa25a43de87bf169a2d442e1851c82632d2454e8a5115c20fdc426831910ee28dc51a895513e235c44b18e9310aa0fe41e383c90cee05fc3e287bf0d2e230c46f88db0c9e055c47b892f1232081c11388b9198a0d0425980d514fe3bdc092860f169504ae3cb833b03fe0aac113412987ee0c6451b8a3512aa35c44b18e9310aa0fe41e383c90f8a1efc0bf88c311be1a5c47b892f0c9e2464103822706760d041c08a7e81732d5c54e8a5115c20fdc18c8441168a418c6b2863f0c7218cc5908b4916962d1c07085af017221c4371874d145228ac77889551d9237142ef83411ade1f1c1578513104102e62d780e1088e11241fb884d063204ac1a0807b010a1d345148ef113e224642ef86070402134425684f311c101ee3f784f11cc501765a586eb0a8501561008226804b1e5c5a8400980d20c644758717017220d403d80550012009431f86390c660174526837d004d017618c83f710222134094837d15322cac5968b2900ba1b9436d88e882530c641fb8811109a206c02e81291452288c4aa8cf71a2e02b41e4887515322cb40d986db067104a61fb83191d26063434086930d2a25440568a99165a1b943e1402584960092041c3f7109a0c646b889631d2621541fc896907921f1403ec17f0d2d0096098802502f20fdc426831900fa04a40128179031a25dc4a88a83010506367498695109a0fe434988df128a0fdc340831919ee345c2f083c71df2080a041c025109a2afc1fb88550f7a0c640568cc504320fcc84a407d909a020403e80830dbe403a012c179026200920bcc31919d6372c7ce8979150504c655f83f7109a2c1441d88a515da2a0c4bd897912aa35c46628855021b086474d402587ee213418c8717004a0434094ca29144628bc4aa8cf71a2e233c6628985078e0f2477c8a83043606cc14589451f320212086c3f7109a3a4c47d86db12d22ac41818ab4804b213436f8dbb127623ea004c05500f61c5c004863f0c7200941be87a71651009618c83f7102220d4013881b00ba00944ac895b1b8628bc3a6803b00722a64070812e804b111c22483f7063202b47c58cc5067a261454c821b01b635bc3a689430049017637187a71af5002603d8055021a0c641fb81e5145225540948a231a2e33dc5158ec9145a00241be8441088e213438b8f990afa12c402e87c50f8e04c40ed86df0eb241dc49f80e302f2054c0c641db8e2e00240f28a2914563b245118cf71a2e11047cc857d00ba1f1c3e2831907ee2554094837d0d8a076c371826a83b7110425883f31736150c5cc4131888215f47cc88710d8a1c5c33b8681048e1b8c09881da80bb0c641fb895502523bc443884470892213413789f3048e238c4d4805d0b6208242a285da80bb112422382e313b20c641fb8955025221c412387591de2213437385af12320174223844911c626a4104c7a70b3d017602f805c801321c4220844707ee213418c8f9d1f3215f40f28a291456288c4aa8ec919ee345c7c58cc5067a261410d80db041209b485087c520ee1b7c004426d9de2111c224884d13e60092104c955130a3e2c3408c4483cb11042be8f991f3a1b14749874d0cee1a043718d6503b711045d18b9b1732172441990250cd90436125810c8263229467f410d80f61104223844900aa1b141fb83190e2e2afc7cc857d067e04c45148955198a0cf406a8a4f03b61b7c36d88e311ba2474480820901ba0794136810c84130fcc759410d9212) (q (ReplayFast.packedGroup 6 0x12b2889c0f301f605c23e1c5c30f86367a888c0e3221622fc70e510f819a3e8a886cadf0032006c00b89e88b37166c34490f2a21707743468722a20b20c41b5836f0392047a063c0c7020143fe0ce8030a1ef0d440638f10894f3a444e040b5894e02d22bec089010e022c2d685c30c0e1b1c7994011802215f22cfc0110b3d178600885e083b700440ed4d538022354a3a8c0110ea13dae0088f6a934300444d043f380220fca23ec01108f9079600881e49dbb004476e44cb8022132a276c01109d91d5e00887569aab00446aa4a4980222922794c0111e510f1600883c49fb300447ec42b180220ac27e5c0111f95023e008808e952b004454a408d80220232020c01100812aee0088aba8123004404840438022010a7d9c0111f6501160088044956700445594f1d80223c7278dc0111e353cd60088f349e23004478847e380221f8a6aec0111ab9285e0088a169a6700446994c6d802231b2659c011196501c6008807098e300446384c5f8022317a63dc01118f538ae05580a71c55051e4188673028e19d284ac1a1032a0f9a43cc01110f2010c022877d20df2794700d09513ad27162b084e290f343dc43c48f390961b6c4394879804621e48898a0290f323cc43c8a0c91e70044418910e90f327b400888790d4627143568a050d8e16dc33b8023008601146f789df13e236e488248798022008c4188041008a219c436910d1412442c4e28e011126227c4fd9111140a43fc479884b0c561b2c43c8a0d146e16dc4f889ed0c0e0044021804509e64412700c011011e21b46c2910b10ce443450488310122280c83785fd1c02445e2aa85369b0b0afc6c25115858a0c4a889c011008601143c59104a0df0d1c889906f13d5442e008886710da44345048023011a442c362911521e2227c39789fb1406293c87f88f3222634bc43d511580220234436910b10ce44340119111112621fc5018ab30f162792889c3ed062e03541a389eb06f60cf2888c0111062023404888ad0e26443e3178fb2a21b004424684931575442e418866f07ae44260c9816ea20f0af415050ff802243fa882c77d13c9440e0cd81f4a20306540b841b98ada06e2696c0110f9a008c4eb804300821e6c69689caa1ff1f9c3f48ab313c943f600880430082333287dc34f06a60ea411f4de78022379a87cc38f047d43de3e689eea1eb1b94222887aa1e71b4439050f1912a219a877c40110b915de30685770c15379e4518de69ac70e542278f929ac3116c529c39506e104ae452812a8c231844662402f8ffa336200ac7f91111004e0e1811e8023358c017801500260044529839d1ac143b627990e98b6e1b1c30350e58e021892870c5070c5543760828372a1b71cd433750d9823a0dca7d4c69d10cd29de37187f2806b0bd4444402f805e00d24b4c9f1009100d600a80130022272c01a8a770f36008a019cfa904c500be01a8a77005e00540098011006609fc011825912d1091e22d82469f530bd47d450d38b6e434a6b0cd611405434e36d860aa1a3077c09650cf8d163db441688b29a23041468850cd888a31a285ac84b0db621da855c5b70d8e182a850c68b1c5142563c18022a10716bc30650818e921d2c45c50798cda418e2c787b2835b1ffc3818890835706ac0d68876a0970ba41895049872e045c7025037822e18d467d502f872e047a812c2f304c500d601a80330ec9406e2408855202b35c44bc5011909221526b0cd6100453ac6758860c98c31324630500f88360d4a805c681108e215a1fec5b10d021772157c3fd06760abc24050018d163a4a7fcc29d07d53fde49682269fbf25e46b88dae9f530bb43da4f9d853a119c1f548d3908a1a0436d88d318893e6620084809b7b20dc6de848289e31b8c278860682f310040bc4f6d88020384345833d12b225546958a290bba20946d749b581c226d46e24f6784e221527afc0b102b1323e2038c8e9e4b1a8c760c5c30bf93ace365884b10ee195421d815107c939c6349885292db16c473849258da62492205c8c312da102a6b0c03500661e5c6b0468f90921a3a738c0e104dd398e4778a109cbb10541f14e018f7227ba3e0c43f0f81376622d88889b9b21342248f5e9b8f0e040bc4db38b6217726d6c895110d151e2a285471c5106060c58483030a060470e418b8316061c70e4d8587aa0a8203dc6e300f535be377888a9a971b1c6f74d25914621aa67fc3f7144933e612a845706e123ce22088f299b30a743da4c6b909a3b023a9cd7110a634844d287530bb531164228dae95070d940a24a51839a071c1f34a39914a37323a2c7450e8e22c24f9c27f05060b9c18949858c7e21024b4c78313c924fe44f883c925716bc72e492383be343c6e2435986b21df2480c1df08021ca473a885c91f7115444d888a91e70cac4e348e99bde277c4ee89f11ae2181c412885291c31efc01148dd91de288a408c7fb1f6d1f0e2c386728ee318b470047518fa21f3c038474d87561b9e07c834e8c0713d427b8c508bc310ac216807088fb21a44338763034211f22cfc41d083e3c74038856110cd15f611086a310d6219c20e841f0ac201c22a1c5b1095d14762d780e1136a177a28dc3e5057e0faa258c81907d20bbc7b344ad90560cea1facc47109e2e121f9c2390fa21f3c1a68351033a01c219fc8490673311c5c243039606) (ReplayFast.packedGroup 6 0x2b8c1838f9b09022b9c32d8ea315bd3abe03c8af71c8318e4463c39d10811c5673d807915ee379438a8b1f118e22047578b0e918f01e457b85c30b8e17144e08e411062231a8abc07915ee029c0528375070e0dec56f8ae70c763a0a38ac0a70bca02ac03c8af720462c5c31c873910de021c04591570e2a45662e18e7aa2af01e457b91538b8239ea811cde510de3af471b8471106a22a2765c5b70db636e2757c08b00ce170c2e385c50a6e32dc4e04ea78d0e1a1446c4ac789ba2b1a733c80f0f6938de6f28aef114a3aba6f2c07915ee379431c8e608bcb01e457b86990bc9191643b81b50c1501e603c86450c7e38da725c0a9014a1e443d48e4a80f301e45778ea71bc910162028e2b8d2a215a6bec693099e176a03cce611c562c7c32285d50156029c0528087011626bc31f87391d960eac0a780eb00f210ec2208aeb1afa0c8c1b58715106619a42e783eb0422270203cc0a70c8a18fc0528ebd163617547158b1f135e02ac39c86c51d960eac0a68105108a21dc51b89f11cce01e2765c39f014e0294031814f029a03040814eb78c7e3a92733cd7d0c8939361b6902306e138ae71588991c6f2c5c58986450f161e94585914d15c538ae3228de50c7e398270dc65110a614643de87b28c8b386c58f864515be38dc7158b171952393441b4e2b9c362c7c3228e670b5e2b7c75e8b1b0156029c0448087011626bc39e8e2b15e61b148ab8f33108e3b2c4dd860b020a454c5148ef11b8a3ada8a9ce9715de36bc6c08ae715d611946c14ecb908e16bc6908d710bb6214c26384d10f7a454a71bcebd1636191470d8b1f142635c471b86c50156029c39e86771d951d4e3a984d49d97222c22d8eca9c6f28444b08a131ae2348470d8b1f0c8a399c2d78adf1d7a2c6c05580a70c16041471b873d0cee3714573888b18963b2e23291589c6f26046b88d211c362c7c56f8e671d7a2c6c044808701161bbc8ab8f331b8a211c041900b15ce05441f68c4b193e456270dcb131d7a2c6c4228e670c8a16bc56f80ab014e45ec58b8e1b142628446908d711a2e258471b88730c0e1f9c3f48eca9c6f1b1439e86771c6e32b446585daa2f73af458d8e670c8a02ac05389af0e7a16bc4228af30d8a3ae45858e2722f5461e2e7883298eb460c58946458c8a2c5c5898c751616389c8c1cae30f4e2bca32dc0a9014a0dd41c1837915c62b9c7138b0b0f06196c5834c739dca2bba322ce671d7a2c6c41a80870112022c63986811e6619dc30085d50156029c8c186ef0c8a1ce28c2c4030f8e28928c1c8351d7a3b94454518181c20d0a772cee5162545fe08486e50c1545de1ca8f2e9dcb02a4052878b0f4a392a6d8c9611a2e36c263cc5d118f1399672785d10b9e03fc4e0823306a531ce75e8b1b0112021c0458ee51e6631cc4228849163e2bac58786ef1132119458b8b1311221fe47324c7396262b7c8bb8c73163e227444c8aef19522c5a639cc7315e5386e41b8e1b1cc931ce043808901163b947998e670b5e2b7c75e8b1b0baa1e8c77a8b17160e26bc8be8c7310a628a477885db1b8a131c5738765047245ee3d38ae298e7019c3de8b0f0ec213842e785350cda31cc6bb51779cce16bc75e8b1b142634846b885db10a6131c3de87bf22a71d845834ee595be3af458d88471dca2c7c44e889916262bbc58b879719520e1c5838a131ae2214c3de91769dcb192c2f28e670c02175405580a7010e022c43787150e723b9445286449dcb399c75e8b1b108e16bc7728b0715e63bd45894ee59d7a2c6c56f8e6715de45ec57386db108e399c2d786011d7a2c6c0458af316263ae4585917d10e61f9c1918779106613042824e6795be3af458d80ab014e0224043808b15f639b47338b170c66454c39c8899114a1bac58f8aef1e6645ec772517d946e28d47788d712286176a465c4c7119545ee34080e1188a45e64a183fca2ef16c43408837142634848bad1450bb545ce3de8ebd144a2c6a8b8c65b15c531366268836a2df21241f888549d7b3af444f8e60a2db14d4336516b85421eea8b3c30709113afe25e88329d7b2bcc8b38ebd1d7d45a62378d82a2cf219c34e85e4a2cb3cc4799516386a2030478841d583aa1c8a8b0c0c90cdd457e44a886aa2bb1a8c2f2515b82da0fa28accaef1b022baa4d5c9ab0b41455e044808701161a2c3408b030dde3cca755c1df1d5545560b68672a2a718cc6f251518942115421b50218b6e408485a514f8cee350a8a6c0a9014a09641cd8280a297258468b84f10fde209443951498b8a3fca8a3c5050ef145162638760a287131c4658852a283094c13e513f8f9e136c3d9858d09893cf620d8f3ca27b233c240502586de40941b6513b803e03fa89cc29f0f7144ce1a8834d033a44ca89bc325069a105e20b841900e144d61938351069a1d8c3b2819d0ac244ce1668070a2633054897c7a3176d44b614e83e305ee1ed2895c85310ae1f141fd88d6a2531d543e54947928e28ea892c5c12249449e2e8870102d219ba892c62f0bed16fe2b181a100e116f62de85bea2470c94373496f883a21a22cacc5f085a21aa226c2570ef5112e1fb8407089625bc46b4183889a1c843918595030631a2890c709223f117c445511d912e446e402845d1111446644d8d788e3734dc42b871b1b790b5643a8dbb03560b5462744ad8eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x196c79986c71d59216e2be8af700f22c0c34580a7014a0224043808b0ade216c1ba89e318de2bbc1bb90ef06f22b8c5148adf0222389c77889f10b5e38745858af301aa13cc7584c6f93c60dd42be8af700f22c0c345885118de32b458f889b22a131be4f1857d15ee28a44f8837501160224043856f00f22c0c74b8b1f18de2b8c475837d15d604447028105009131be74b8b1f108a2c4c5118d1714522554778807916061a2c05480a71c4e37dc58582190fd221d46ff843b0222126407088b307da20b41a049e381160224043856f162e0dec639485b93c62c5c42d808b0112021c2b7857d15ee01e4581868b1de228a48778c6f15dd216e4f18b1701160224043856f06ce15f457b807916061a2c428885b145243bc5778cad163e226c41991510b5a0ec44598ade98df15f457b807916061a2c74b8929995a2c7a42dc85b15d6278c58b808b0112021c2b783670afa2bdc03c8b030d1627c44948afb1b8a38747148adf01aa131c637883315f62bdc42880791606029c052806500c6196c1cf8145020a012458f8e9708ca10e47a5836a98df2bec64c8b0700f22c0c05380a50112021c0458f33215604140a283b3215a313675d88329253022c04480870ade0d9c2be8af700f22c0c34589291d3e22ca494c60113c6044458b485b81160224043856f06ce15f457b807916061a2c42483f710b628a477889551d3e331410c807916061a2c64c8929160d278e0458089010e15bc4f18aeb1507212467f49e38afa2bdc03c8b0301160224043856f0d16313403c8b0306ce15f457b868b0112021c0458845108e20dc58f8b0f1e66284c6b890ef10ba2bbc1f685e588aa0f8c14f871486cf17940458089010e0d9c58b83230ade278c56f857d10a2019403183b7109210dc67f808b0112021c2b780a9014e0294031837506f62bbc197849902062a0a4f1ce550afa2bdc03c8b030d160e0407088371a86284c4128e8c919321241fb8f6686cf0cbc191836700f22c0c2be8af70d1632645838089010e022c2b78e5711922b7c0708765098e432c1b38ae311922b7c2be8af701160224043856f062e31bc05648c981160224043856f0afa2bdc03c8b030d1621444f18aef21de28a477889551191278e03181030152029c0528065076205141b2832b086e1262464c57d00c6040c1b38ae315ee04840458089010e15bc03c8b030d16214454980a9014e029404d806500c6291c684839f06560444252814515d610dc2d78e1d06ca2bcc1fb8c8901c612646be90bb06ee2bba1b3c57d15ee01e4581868b00c602a405380a50112021c0458df10ade040c46489e315de0ebc14182810432214c514895506ce0c5c070834118df0fdc2f249e3811602240438df10ade0c5c2be8af700f22c0c2008c57145225544f1837507663db456f49e3862e02a405380a505060a0410c834101c20d9e56f83670289232642485e586562baa2becc99160e02240438063011631d47308b17135e37c48da857d108e21247998aeb0b8620cc1988333138200c426e85fc8afb32645838e61162e26bc6378c751dee2bec4f18b0b15e613cc2be85fd1d5e17e22bec0791606022c04480871be215bc71b85c50b8e15f44e089bb0bca35c41d788c898df398458b8c75236a022c044808718ea398458b8df10ade018c018801f1a1231ba6f8cc99160e02a40528df098df018c19a8c6f00611fce36a87f29d6b03e41d383509cdb0e3c1a64e619d6a278e63a8c99160e278c00f84dd0b8a39844d791252371278e63a89e304b245044e08af301161dec3be8505162618047368ec7236e21fc729514199322c1c05480a5045a45024f1cc750116278c2e285c70b8246f24f1cb1f108a31d40448087011620cc4f1856f1cf62bac8e08e27229a28a458b8adf1b823aa24f1cc99160e278c26e8c389be308e46f851c187ee21528dfc23907420d328dccc99160e022c4d791b90bfa13748dec9c12377141462151b999322c1c03191b90c7a17cc61c8030a373018c4208d1f076600c28dbcef7018232f28dac63d235546ce1998832a363084c41951af913620ea8d6c89b209d46ae1d98840a3530eac42051a7a0b62b7a8d2c3b31079468e08290aaa343083411f519f853e1ed2680c5c91a01454605480a700ca018c8a884a2a33b09441b54e3780f22c0c044808701161a2c33e8e3715ed466e22a8888a333224c6c85195803a46528cbc897116d46561058f10a32717342e589c0a323116c6ca518f81aa0fb41a7518d9e9a03fa8c5c5ff0bf217142715189803e00c28bdce8110e945ce3458caca2af20e41b650cf8da216bc34586071eaa32b2860c23f0699408e1bc90ce9d7b0e7c08f4e378b863cca6f2c32305112b9e1958f308e2b20cc32dc5d10b9e27022f2c0a9014a0a0c1058280894f0a0c140820b048502ae25f850680f32bcc75e8b1b1c6e1c54575884907e2196c58b915701562c7c41b9173144a284c6e580788157196c8118b1680f338dc32d8b1722ae3af458d871515d60fc42f2807915ee02ac0538b130f7e2c3c5838de50e723abc3b382191cfa2b9c56b83230466129a757c5e71d47137476d4de59bca01e457b808900ca022c43f86ef0f6a288486082a08cb71c545758e371bca226458f8441014e1794055807915ee18e439c86c516263af458d83f1109221dc51e88cf1d5e) (ReplayFast.packedGroup 6 0x3a2c7148e1d0c0e32b442b90f309a6061c27b87c913553ab62d78ef49cdf21147374ea391d62d7a74ecab70e453a5e635893b22dd3a36129827e9cff45bc732c93b144136ae68b897f10ee21cc32882e10aea36aa730c80116e1395e2ab85389cab1b1c3904e4b8b5e23744294e37970e088c5a14e278cea19b40ca816e9bf701ac3614df9971a1efc5c34df790a621245af90ef16f537c6064816e9bc7018c4458b07110d36163c38783177534de5b98b6f1a471e345b141db80c6005c0ed453f8a7e2f1c3408be88b4b169433a866d032a156c36145a58afe154c2d24433886619d43368d09832a157c3614cff83be343c4594cf984aa0daa670c0e106f2434266ec19d0871326e1ce83eb0422098a64cc1cb15ed31f652d8dd519c131d62358b1e98e71c1c637c7ff110d2c7e400888896370bdc4054b178ffe3082589c80118412c3e03180190036005c5034b0b976e1e6460a4b07839232d2581c7ff17bd2bee5ed878916952bde17a808a95e70474312408b80c6022a577c53f10a52bae4008c1295c71e6c5a94ad390523f6a225c40108950026132800884df16c4137405d90de0172002c335000920261978ad2900f018c0c880708d7b201c04b88088d731ae403686bc95bf3fb480e444b8812112a004c86f0011180e01e860284df0c64137405d866a01723c9c8490f25001643780048a47148c89f496d863225b20bcc38702f12a4e04f902a948f29e485f4a21909a3c224f1c3791ed927064248cdc87f321241fc44ed8b8213b225ac4b5202d26be2c78fb88e2b21248e0418d9096063232dc7f90f0117be1ca8cf887870cac63e42ad855a0f0a1e7c2ed079d02ae2c280aa8bcb08546c2457d841a441a1edc0630032005c00d89e4828f018c00c801700362822009c0c90025029e031801700360064559409b80c6378a045c0191e5102265e98c2f00922f9203cc41510d5018e0318af280cf43743064065803a08cc788406399322c1c2be806709ba026c053806500c601e48ae886d19361d8c04488331d86083c2178333138102262e085e4810f0cc441940799626029c03c83db11563264583857d00ce137458f80870fce1fa45858ec701161de47298504810f0f6c58f806716262c6c053807911562c0c577859d1d3a2c5c043884500f22c0c4398a3b1d161c9c0ef91a6810f2c7c03c8b030da2394c57d4067961e021c044808b00f22c0c2be84c7162616741ed8b1f15ee026c03384e1097617bc79984bd004201943dc82a110660f840a345ef8d9616c433c90990e410f6e04d80791606029c577857d098e022404380650116019c5878e9d162e26bc1ed8b1b0bde2bdc270868b004212f425d88330f720a841f083250ce615bc79984010b623bcc80545ef81363a7458b83db19322c1c58780791606029c589859d0afa0194031808b00ce137432d85c30b8e14dc4e09139086a008403c8b030112021c0458067106217042e185eb0bde2bec79985371a4621b41a986c722722c6c2b78cd115d5196e2be8c991d462c1a1edc9af1bf1029e04d8b0f014e2884044806501160f6c407865b0f6a08544e083330541196e2be8a21014e019c270808b01120f6c4078c99160e022c4f1883287b715f403380a709c2326458387150ec60f6c2e38eda87b7326458389af00c62704119865b0c5e3bdc42083b1006102a66f490f2814f326458387150afa02a4053808900ca008425d809b148e2c3c3dc82a11b0a0c941ed8763047a0ebc24c4a479d7e15f2510ce970e29278e2e18a2092531704419485b8d9619f439047159c962c5a32dc08b0042082c282877c8bcb022c2e385c50a0a2704105877c8afb3264583876101372c3c64c8b070f7a1f3404d4367865611941b54301803a00c217ec3231e22458c00e90248137026c58d4111803e05ba052c68b1a6e32b204dc57d15ee01e4581868b0112021c045836710b6026c0528afb02222c5c58982fd1452214c7a2885d10923ccc1f68b0f15d6179449442fd99322c1c7788e29098e1e9461c8ae28223044458941b9a2fa37fa088c85b1be2460a052c57d15ee01e458181b9162e216c04d83a506ce1a2c0528a291de2044441941b99dca026a088cc99160e16b48c985dd046637ea052c36700f22c0c044808701163d148b2409b814a04445148dc11cfe044451788cf145a3a2c511897f14523bc4052807916062bbc42d833506ce15f457b868b10a232645838089010e0194031808b013608cc1c981b915f616bc2ee80d5069e10d41db88330cb63ccc42386c722161c8c04181df03ae02c4072906102b106e68c98832813737c45718aef15ee01e45818a930136291c38a83ed106616b44f1835107562b7c0ef8a330bba176c394872309060bf418080df0a8a23640dc49e38b5a319c57b471580c60d341a983ab2319044605280791606216c1b3857d15ee1a2c0318c99160e0224043808b10a63d1442e88251e660fb438a8111162e0eac732411187da01e4581868b19322c1c6a180d502220d4a38acc990e2a2c1a052c0791606216c1b3857d15ee1a2c64c8b070112021c0458375014a3d1442e8f3307da1c561a6811184661c52052c37515de326458380a9014a044458b838522e104465168e8b14523bc41ba8aef19322c1c03c8b030112021c0458df115c60e0c0888e1d01aa0d4457982331066)) (q (ReplayFast.packedGroup 6 0x73417b801883b3076450c523982361734315523788b2026c191838d08ae076c1b752358ffa1fec0ed5233925a236a918c709023a11b40498f2d0eee482431585cd011948be29a9106a27b44f4517522d86460e3c797522b8a02140c00b8044a453097c00c88031f11489e00d801700322832912c261149218aa911c8af1115488633b9092a43f067c07f521d850209fc1618312a4371ffc448521980e2137c2fb52179e2203fc035823ea42b35c47a2521384660d42908c26108d60daa907c803100a076a906c8af110d482e11d91330ecd48267e785cb0c55481e109820f04f94816194832713f5480e2d78e5088f7158c4509203093e126c0cd83b100e20b041f383e308f606f4199869d02e1480e2b182c700e242541728310a4030ebc24d849d061e066c03851ff872e38128fec0f5069d2a7e12c836e8caf1a0432b442188461084038497b8b6219e46a142b3856619ba16ac5c31b3e0ace33681650a5a01c20c2c401108a25ec5148a371f32120c7cb8daf05660b540c28a9ea3f71eec52083cea3f3173c2e889e4a3ef18bc4dc4f69883a3da28afc6ad22bd3d9644a8f64a3eb2cdc1c38ba2a3e744141288042a3e30fb41f78c9f171147be43488670d6a178284cc67909a2426472a51ed84b235840898c3f1972380a8f5c46b1e5107ae0f5846d0226073a8f4c8a11341474e3e787790ef63f6c10887ba943f0c1c50f507384560d32753ca5b0e86359a6ddc77b20e61df269dc5c123a62f8236fc84f142628446b88d171df236ec69d87ef0dbe21ca69dc44907f2213c69d88e3225536ee5088d171df2284c6b883f9109e21dc6dd86e111c6313c753912aa3cf08cc3b151e590022f7a8f1c46b0031477614d80189f7f201444445ed8bda10ac2168fbe8bdb20c41a991dd0bda354c43651e187d207140b851df88c200628eec83101f60d4a8edc413082201c22f5c76709be17ac8ecc86d23af107c20e8070a3ab21ac433841f1aa5474e2e091d18f462eba7dfc0711aa63efa8e7c803112247362c58780a397113c1b551c982e201c40e2841d05260f8a8e3c88911160bc42c78016a38b0f7c86e4ce58c962b2c67245bf981e1e7c5ad406380c616fa899c063226544de0319136a26b018c89a4de780c6379a008c0630021167e031859e8bc3018c2f04d5380c6354a3a8c0630ea13dae0318f6a9343018c4d04d8b80c6362a1f9c06307e511f6031847c83cb018c0f24edd80c63b72265c0630995414e03190528443018c110475780c61d5a6aac0631aa929260318a48878b018c1e24fd980c63f62158c06305613f2e0318fca8033018c00c401780c6005a00dc06300353f3e0318fce9e3b018c78e4f1f80c63c7a78dc0631e353cd60318f348fc7018c3f14d5d80c6357250bc063142d34ce0318d3298db018c6364cbf80c632fa65cc063197132ce0318cb28097018c0254cb580c632d2038c06300e131c60318c7098bf018c62f4c7b80c631ea205c2b70815470e1f483e3220307148804e638b5e398c41b51c197ea42d461742db85fe0b6c41051bd80c61a943508070a37303e40cc819b0dce20c42fc51b787d6469e0c98170a327018c2f0886905960d4a4a7c0630036253a776c0630e061c14776518d91122bdc1b9518380c63c743f0517180c608e46c787650ac244ca2adc73b0e7e156c07e51659a6242d220bc063082d45760d08434a2a30b341658354877f0efc80a916ea29b018c62f87b49adb018c00d8d6c960f018c1b7877d160e1dea8a0c589227f172433a8d010cda43e60ca8df09edf07347b750d180c61aac3578070a17f1a843395047a08e30bc4238bf6a08f21144258bf494d7309c4228c2884eb018c2ca90470f9a219462f87d5032a067c13a8325217e0fa41a9829f21f109d60318a6b0b2a432c7eb8b93208e317c35b819f10ca158c13a8021064e25ac1a98ebb041a31cc29b87bb10023ccc23690d084eb29ac2ca90cb1fae2e4c63a8a6b0b2a432c7eb8b9304ea222444381cd135e3cca13ac06314d616548238c5f21963f5c5c9819f10ca1ffc3fc8f3308da222c0e5832306e60d4c1a7827504c5411e031859510d210ac2f0841b0aae411c883c7b90f660bc4150504780c6411c5358869083616548658fd7172617842ab842b1e3a1ee43d982f10ffe3ccc868c88b12d61c2475d504780c629ac434841b0b2a432c7eb8b930bc2155c3d982f71eff1ffc2368f3380c6006400b801b138d29ae031859521963dfc4278a6b0bc221942ab8f3317e6434482387b2a1a3213c7bf801517da0edc3c590d09e67018c2ca90cb1efe213c535842b10ca17842ab9107111622242c788011e66072c6c1510780c60edc3dc87b305e243743ff846d0031437617782a094d7018c427859521963dac1db90d1033e0c8c1a7838f072629ac5a650d1971a213c5f850cb80c61a9c35485e11ed51656031859510cd42fe031841b1ed621ac830c19f069d40ae03188a10ead407615b88d8a02f1b4475c4fdb8b0a12fc29b4531804214c41514fb982360dca7b6c22d1f793d7e00f811e9e5320144484f0981fa1cf26f8c1c31be13b1e0e68ec69dcb1a046564edb82ca0fa2763c1c50cdd3b0e236846b0add3ac6201830509013abe32b865103663d7a4d5c45f08ba15ba3e4c1c901a5134e34586d1190216bc4228a37146a28ec77889f11ae2) (ReplayFast.packedGroup 6 0x4eee4188fbd25cd4ee67f68b00a76f2f643458bc2a76b4c945fe52dfa5be2d429d9c0a71f762aca9d8c0c100814ebe3458bfaa7374e6c5e453ad8f660bc43dc4e01802e0f6c00c8e00849f093c10b53ab97ca2f4c5bb8d8916794ea6049880ea74f2e347498b728523200414887b4a4e30cbc93853a58f7e1c529d1c891272e19b29d0c235069926e637589b8a73f1e0c5d2539d8e2a2daa9cdcbcf27331e0c5e553978b123b629cac3f707994e4e31380c11f654e468ee87b4a71f0a543dc4e1197562e645ce92d91c214e3633693810ce54e2e9688352a7132f9460c8db9177d4e1e418837306d60e44887538597be2ff49b98dfca7070db41b5804104b6076a9c0c1c725a14dfe1308372a6fb4dcc43b537b8c5a33ea9bccb8708822e7a9bbc9d109c6157c3365375972211045d45373971611045d15371802e05ba9b7cdef17294db63768590a6d70a5c3dc4f838e061ffc7c15369a5aa0a5c9b3c7b50f7214cc40753659b5e2e8a9b1cc6d083a132a526ca4d17cd4d8632e87b30b1e203a9afcdff17012bfe424933f15fe3a4a80ad01510ad4d765c78e9316e94cc62e7801f0a6a4cc26aec8a11ab94d6e5ae8b79015a2cfa9accbad178e37bc5e75357970a37bc5be5355980a2f545bc8bab19fe2cfa9a9c69f00e14d467498b70a69f0c646e3534d833e06841a9534b871e254a9a4cb711d262e2a9a3cb7f17aa01745b25345912e35729a1c39112a54d063688e6e95ff2bfc1e3533f87ee0fc45b0533d970e36045cf533b97fa1b445ef533980364cde00c92eca66b0cb41978090a6673c3442b53318cea06540e2816ea65f377c20e841f07a201c42aa87b8a6031724980532d98f24c0c336532b802e161c8aa53298656461a8aac5d122a94c9e60987e918394c9642b93238d162f32990d30918454c7e40680a6a63b155425d84e0a637306461593198f16309a98bcb89262b1fa45c65313971e30b402e8b74a6232e3c5ba831907914c3e07980f108620b3c038530d972230bc02e8b76949b2e0402e8b6680030004526530b86320fbc1e4530996e201745c5530791d62e4a982c31907de371a981ced90976024271bce3716bd4c0637e801b002e3eca96ed2dd14414bfe25c8504a5fb0e9c1a752fb84820b3a95ecd1712c221dc4128bb9257a304a97cc01700454bde0209024a5eb173c4f74cf5864633d2979c7030cda4bc62e785d101214bbe00d92ed802e27ba975cc23109a2e2a968c0c325a14ba67da8c20a5cf173c2e8808ea5cb3e7c42a52e380da01bc21a52e1973e10045b652df860e2e7a96ed02d19bd4b6e233846900314ae67cf8c20a54f4a9c95c52d99f4a21345c852d790ee21d495787e925614b5617b82ef0f694ae695c8c2ea5a707340e28670a3c711b48f152d1832205ba967c319126946c68d88780a59b052c0a6819702054b2e5c68ba516e62ffc0998b38a5932f3c2d78be0a41b116c90652c791d62e2a962c5af17bd4ab69568be6a58734cc43652c1871a0d3295fcb810b5e2dfa95ecdb917bd4a6e94d8bc8a5771c0c33852b9908a308295bc34d06a60e4407f5073875241ca95ac3a906994ace6178be50da2300a94ed29d17b54ac65fd86d117b94abe6148be10da22ffa956cc0517822f5460d868b12554aae60a84f317754aa67738c08a54b4a945f352a7908a308a952cc0521422f52951cbe30da23002950c86d10ce1054456529f84a2085a94ec6d117f14a6e3458bf8a533315c4298b97252f1a2c5ce5295883e01c2949c32520113b6e20b8edaa52307240e183eaa51f1a9477b528d98321a045f6528b80da01bc21b516d8b9e45b27d5c23907420d5250bc8a31f56285a91dc01924754a26186845709414a1e63684270d521a74507844f02d6126c24f839703e9403e192900ea50b170c3e18ed90ce54a0e2fe80d50bb14a0635185c30996219c3e68d53032606743e186731db217f293fce290bb616c45eb51fd80e210848fe4e8d84563a3293ec32111dd49ee1168cbaa0ab131c61c415382a64152853c385214d49e63848707011549de197832d10f149ce23686fb112148260e3832b07d63dbc15f82a29f9f482438487071f9e220c43f80a724971c24383927304c2492c19692530f01492e1308373249618847dd5273865e005c1308fb89f9f482438387091f9e046c197801708d646327e7d2090e0e1c247e7888908d6029a7e7d2090e1220143fc8fcf245227ba904d277241249ca93bc01d247249dc235846d245549de91c832f11221ddc7dc5209a4ee224479492511e5a494c31592091062010c1b9527788d611b444092292456029c048925f24eb0da43c052739bea222c936846b08da48a400b89cb0f4a008a938c32d011933be677886b0852354a937c117072e0dc2936c46b08da006a56dc5fb15b600c2935c11721360e6c934cfcf24cf09541b852658bfa04e42fb52638e5e498a92cc39b24b1498e39685f6a4c31be46d6524da4721c24926525f803613f4904525d8cf233fa92dc58b11214966236925782260dc292ac0e116f609bc5d452538a020112928c11d241d493e00d89eea49b48e43838016a49743641b98fb9241e490402050d988da4362924c4010905491e2818f1f08c2118c053524595ee1df2921c11d08b20dca920c5010f0148fe22783e4a47b03f43a0523b802e006c4fd4a198b1e))) (q (q (ReplayFast.packedGroup 6 0x471433a550995be25324fdc2972a1231944fd43c580f20f12a8cc6a30b8621ac433841b0bc215842ac9517a71a3b02a8acc5f0d52544e63d886aaa2316bc82f550f8bf2532c8049284aa1b22b4433550b96be0e045925509852e456aa83c6a723ae21a282fc84d2076417aa82c16d012140ee426903aaa071a9c433550187de2e32a7fcc5f10d953f65d0837b16dd3b46426844107de0c6476854fb8b9253d297ec86d25fa03d462f50cba1961652a7cca4105a953de3c18bfea9eb173c2e891f2a9e70a7c10b53f9984e2ea49fc8b90a9e3065c0cc834ea9df1e0c5e754ed8f062f82a75c1050bdd49f6207923ea18b431493e88b0a9d308fc10694b8a8530cc4a1454e780160c7c0ff83c7079a10fc0ad54e586620fa2a71c2ef07c9538618c88eea9bf0c644da4e238cda388c33854dd80360c0aa6dc3ef261612140ee815aa9b30fbc1bd8480a9af2e1418c8b6aa9ab2ebc3688bb2a9a7028c04f8728a33b0cb48ce54d196be28845b054cfa3b652aaa66c2550115532e2e185f6a99308d473654c7812214e2a62c8530e2a4f6a917c021245d0b3e5c28e9316d508a61148295059d530e29a8a40a9832e246c08ba0a97f2df46c08b94a97b14b489c54bb8a5a067c038546f94161a2c50247c9866651bc3e48016a9733b6c29687b89db70c9476d8070a96f19849b54fcb86623f2aa5ad1391e7e14b48ed54b3866651baa58c44321990b568de82d4a95f476c227832b2955121e04f80a1090d35b600b8d6ca52b52ac7b49294a95b178443647738ee6181aa55c3e507c60594a554339909a0ce2a55c29700e152a663682b2a94f14b42b24e2b881238aa8d0c2bd2341433620290cc837b06f4a52c18f03e5528e91b836ca9430e141c38b20a93f14b49614ca7994e373aa4ec0f31d81526ea4d823b18da377aa4dc2c90f9a08cc2f0852d220d5266636886ca7d74fac5af5497812a1bc477454958d2a1a4c46b54938cea06543a843f384720fcc3b3548f821e01029b3c0f506a900ce019948f04b64d9a7a0cdcb1ae21c547a08cc4939b520c8de89cca923172472754738b8603eca394ed192ca28dc1e38875050a3b42a47c211006552361fb8319078d522e1bf8389164552266119487a64e21d2a42d1db247f0cac91f5483a37a367aa3fd47f177d520629c9154a8ff2eb43458bb2a6574cac63c547d87ba14bc33a5363a6c6219a8efc46323bd51ee020836ea2b70ccc8ad533b922608ec63652bda6764af2a3cc535098a1ecc2c69416a8ef44e414f82170a661ed417a880ea8eb173c2e889faa8e746f42fe54718b9e19bc33681650a5201c2a37c16d18f2146c1f28675237a4d4c0d085570d850e8e1d191fc929f005c4a7546d90620faaa35d0950d854d4e34d9352a8d302ac31554678036076c8704407880e215aa32c5f70bfa03e432354638a3646f2a30c52f003537ee0378dfaa8bf20641f482ef054551762e7801b02d619d2a2dcba708022dd2a1bd43704c551666168b8f27f62e9aa2bc8310cc6146aa2acbc70b3a2eb2a29d3271845514620b83252801513e15f87b89fe33fc45e3544d96ae309c6058b8d16e62ce4111837d0c21512e8ed83e6a8932df45c28b7f12562e226aac8a11aa9511e38187051f7e006aa1bc2ed286d4ade19192b6a88b1e6c5ad53b5a5d24ed2a21c6fd0e02006aa20c58f101950fe37686f1003550f65df8b5b0f42303a991d32317f950ee6048bb90f422d527c8c8cf18422e8c5fe8b3716e23c349b98f90a71744249c55019900a4062a1ccb71179a2e8c5fe8ce1166d50de17382cea86b16bc6dc54338b9e41ac83c93ad00353cfe1988f3e9ccf023c73343d987b21ee2a0fc331283d50c69938872a85f05ac1f5542d8b163862a15c58b0b1e1e02a14c293042d509e198931ea84b2ee460e901717f94c7e0478091011a4c7aa11d403179d508660e8ba322ce2d52a0fc29f07d550760b586f10ce1506e97382a2a83344e404894178f664eb44075415a6be047a387c0970e1d504e2e1938d0bf150463c18b86a81f09841b5540da5562f82a05c5c3271a4a1476c809525a13a169d690791d0950266038b531742296c5b754079bde2ee2a02d3af17954ede9db8be4a807309c3458bfea75f4ebc60c540186a60d341d580fea7ff20c4339906b1dad35be44c8d6ea7df10ac9f74e659cca36029fecfa510ad4fee6c0893b18d54fe63f48c6aa7ef0e5424d53f59f4a215c99f8b9316be31145bd53f390ae4cfc5af8daf16f54f0699f93c116bd4fc608981daa7df0c8c72785d1256d49de93b8832a7db2134510909110e54fae6358b60a7d32df42208b94a7cf022c0ed8370a7cb1724375866ca7c717449e453e1971a01745b953df819201029eec8eb1709336e2e48cdaa7b72e445c2868b16fd4f665c4844117414d7e0e5935ea5474a8c61653d7838618aa9afc1c30ce141968328bd49c2338446358b9126be2e129eac6f10ce206f439e50798a6641e2831c53320c54f4e5bc837b175542468488ba49cdb0c8c73642c5858a10da9e8c5330dda19b2817c831270640bc9e453cf95ee0dc29e6c3cd27970f1c0d8815aa79320c41b9808b277e010a9e3cba122ce2d4a1dcc3cd07720f229e2cb4b17c2459c5cc539590924e529e1cb81276e3a4a9e0c40116f53dce0c98f72a77f20c412d8372a77b2f2c5e18db91759) (ReplayFast.packedGroup 6 0x457483086c2ac1b1e3459455cbab962edab00d6011815582e5b9878316d95826a768bdaa8cf1724a3381c5039251a433a5607915620f27fdcffb146d58165fc94f717f554466178be525665442b01c7832c031e345da49ff93fe37faa77d4ef2b3d0a1e1bc80e1050e0612affc5af2bfb2884afdd03b146955b6afc834f06a24b8cab65105859201c2788c3230ba2173c88295951e2157e6061819101fd0bce1c982f2abef18dc8d555f5862e20b4633834e85e70c8c1a7819f01fe007c91c811b1012141c66682f3012a11baaf9c6030c0d57c618c89e2abdf2d9c5bb95e916c157b64a19022abd71d0c26888d4abd31b4473255e797022f0c5ec8b9902662cb2ad4d5a9182957964498e3b10ce1eac33855b196ae2e345b98ba52aca0ddc18c95b0abc72db4af0c79b16814b2e9658bce8607222c23682f708763dfc3ff8ec324da478c1818017028e44340998a0aabbf007c2e895830ce957760c981991dd219c42bf873cabb7046c81255d98996540c2f053d59c2a1a746ad8d33195615749ea8e22abaf2f043d08b5ca4072e346148c15179e302c4268743240557565cf8b8716da30445e48bf91666110409955d397962dbc5fd8b3517424f6409955d196f22f045ea8bab180a2cfc26889378b3a03840ef89368e332dfc5b28bc7172e1c6463595cfa05a427aa6acb7d175e5354a88520397c24abc955920291ab23542ed55cd913e1a7470a88670bc215642ae93d52a81529ea5394ac9a5b4b4c71148b79aaa22841d28d5b084a22dc636893105964544ae6834c806740ac86583231c9e17442e780331a5a1f4c62f886122660d3c10580f52209573606280feab972f2c60c94051d59551660c8bcb17122124aa28a29144627c468b8bfb18362f7496b8049087638ba7bfc88b110e31d47bf4aa3809a2d7c5b98b4116ca2dac5b18b6716c24cfc345859d09e616bc1838d81145228b45178ef113e23a2c4678e1d0c1a1ca451980d5020a07445918aa302893a8e7518997000a4b1caa88833065a0cbc4e34997984655444cb55c9a60e23acae08a4d170a4f6cae3c6d12891571600b89d696072c0c91355c38f322f02ae0d3e1185156a6ad48c0aab7f01745b655bd9b0a3022addcc270fd230baadccc0b0fd230429d4c095275156de5c88bd3185e300c59e8ba916ee56d69ba8132aa7f54fc59e55b38ac61f92ad8cbe1179e26d459c55af949655c42854ee3874a3b8a678d49d01e633c48de55ad832a3b5aad5c01925f14bde11992f680cb0c9c03255a98f0e2eeaad3c4d1178156960ed8ccc85131e345e04033864600cc666828903924b5423755a38f06309aa94c0172a51567eacf8c10ab43226c683559f8f0630a2aced411171953bea778bb518162f245fc929b253a24ac5ed54ef90de53b4a77878328062eec9578c8085fb393c1c989310ba2173c17e9105041641baacdce2912865302accc62f2b25565e31f8cc0ab2b082c0214cb189e632c2ac9c5c90c4a188c05590f8a5db222c23691e324da4bb2ac8c45f26713b762e186a31db9563e443958f1115540e3eb9502911b556c446558fa2822c6aaaad3e52aaa43e633690f90ce9563605785af07e2212442b8a291de2288c18c8dc511de562e3a59050ab1331b433087d5271d54be22e845f129d392e3458e4aa4e754f4939952f1121561e7fd8be2ab0b2e2caaed55d16e138ce5cb8b611c662c9aac1c5890a71207640e886cab03354c4368767059210baabfcbfd03be2cdaabec239269555ee351951aaaf3225434e8dad2ab655ec2e88e1511164424abc8b1aaaf71a7444a8edcaaf3162433855779e5621b2abac46b112155ce2368890aae3025400f852f02de19d2ab7c387164555b6164956b832601c2ab4c11d03b51d5e44b8756aacf2db43a18b6e878331b443194c885ff0bfc1e05565974a0fbc5b95563983a55863d28b54a4430e4408f4935863235c44b19349244224d2aafc58d0b121314048555d9b9e2e8aaadc0950126202aaacc89d223d554e3a887ab0d3e554aaabc89d1a0d429e21d90a6aaab1cd467d4f878ffe3e1aaa9c15f0ce145062c69140aaa345b4aa7cdfb2925553615e8c64aa974f0c5b354938a6a45b4a49922e986308dc61843f387420fcaaa4c233011954c62998a40aa4b1d44a984b17910e2c5c44582f72a49551e2998aae886b31c415f8434a67b06fc0e4814c9bf34cf442988571bf21efc1f88ba491c3005c00c88e113ad551660a8c07171250143df884910a5325e2968c96aa87117422f8b0eaa8301b42b18e22aa7f2f4c5f28dc516ed54f69068890aa7711b44a7553988d20234a59c5d129654a0e9418b70aa47284c6b89522aa6f08ec8de9464aa6b155c33a548d90925232a99cd9f1d8207149685531a5aa1ed42be8766a9f314cca7c498f87e221246b8896322de0f1c3de898eaa5f11ac4a74a9b86fe2a6aa94c0190036275aa31d5291769197e32f9462aa5b007c29c552ba6463082a94cc07179250d45ed54e1975a2ebc5b185af29c1549e2368e13a6e2006c709552588da2c3aa91d2e926464ccaa90c4671f96023a808d33f2021546e2e1866f25a217f2503c0170036281aa19c535286551ce0359472940f546c50354bf977e51fca5f551f8dfe221a446c45f0e0a2232525c5cf149554765f293b7173236045c0551b938e360450451c59106)) (q (ReplayFast.packedGroup 6 0x1d824cbd613007e003c1d284fb1ab2265c60c8c03185e4accadd92d910e628dc4f88089020a340c1918aa31b05265eb09800f007e0e9427d89971c9e42a42e78a0c932f584c007803f13820e946ac899716062c5c0dc8f7f97f62ffc704c78d17652c5e19187e7264e393c7b885cf23fa13849054b03874a45720dcc5af1f4a1a2c0dc4997ac26003c01f83a51ab213eca3a8996954740944ffc48d047239b24e0d623179525762dd8e0889f708cc89a438b87f21a2c36888ed138254221b1c55f0ec100fe0078d031136229401f8c1917a62f946138c2f256616bc96c8e34807f003c681889b073221044528471106a3e9401f8bc3276e2e045f08af9156a2f645b393c317ce28a45118a2d0012255468b8e8b1b9a3be410288e312ba190c090838b175e3e2c2ce8a930e5100fe0078d0311363e94452803f16de2d945b58b7916e62d8c2d79016807f003cb098d03114a226c01f95c9024212dc1b18b8527b6571c5c6436386c650145fd8c15256213ec5db436386c63e944ff90a908ee1fa453b867722da32ec116946e94ef0c642d78e9322fa28a496b8dff14ee3bc448c8a71157a2c043ac8c890e921d2c45a447787ee0c645408acd28462eec7498477145127fe2d78fa528490d8e7d28b7f17962f1c5ea8bcf15462eb436885ad1d7100fe0078d031136229401f8b6516d62de45918a570d161b444ff403f801e340c44d8fa5114a00fc5c48b7f170a4f6c95f8b93171a2c9436888b30fd2243201fc00f2c26340c44d88a5073223aca7a8aa31606554441990a9065a2aec1b1803f09220a02581cb37264623364668e92896f12dc60d4aa387ee3e945e58bc717aa2f3c36887e910e628d46b893251d26554441990a9065a51ba25bc2891851003e0078aa3096e30645d48bd31722003c5bb831907de3adc59e8a6f12a2345c58193f9185d2c0e44c8b16896f003c25b8aa387260c8c6c88eb71e222104ab690da896f003cb098b031f4a3adca6d84b7164a29645748b8916fe2a945bd8b9316be2e341bc840109ea28a451b8185188a323c53b84430d26433227ac0e11de225546c49089068512de25b8ba1174a1e345ca44b7a67e2c0cb09800f1d6e536c7bf90a915462dbc5b98b6514aa2a845728b7916461fa42d78c6b1d2e4fec51b87bd0f8a1f1c33b86951de21d843b188d722da131c4f585df03fa083406c88b10f7213d43a48519096d2a8e8548eb70632529402e839d29ea210441e88330e6a0cb48b68a0b154627a2a52c31917aa2a8c59f4f7fa67e2f345b8831918460174993839d18d6210451b863f1d8725545378b36963718fc8d54b03801e35bc44c888705ee11b458181470ffe2e8a581c00f1132584c41e883b1ade221c17b846d0c7e0dd47618b1b16053b0e7bf8b8a963711b444382f7267e2c6c3ff90a91d8649b488691e306322a8c5054b1ba67e2c6c2c18589179a2cdca52867729be2dc2a52c73d294a19c2a6dcbc3170229a457c8ab517322d9c5f3828716593f3698e90c8850f1104143400f801e3c6660c8aff984e11fe3c68bbe88ef3bc482890891c510b6e1f783190b5e077c0708379026629bc7e6843f087a25444ac8dcb12c23a2c4bc8f190912313c18289b0801f584c325800f179650145fd8ba117ba53045168e8b176e30546f7859d0d9e1b4c39481df166a0b6c1d592f685b72fec5d08bdd298228b4745872914523bc451788cf144633dc5158ec92b36131c2d78b8910922c245628b6f063232243b096170f7a11dc23f8aff29b60b6c7fa54d791563642007d613001e0e4c97bc3231c9e45c42e885cf25ee32ea007c00f25332df43c68b8c801f584cb118849267e003c5388abd17b22e74a6b8b6b17662ff455194e10cee45b465d82192532414627985af12aa27c448c8341286a18343a4874b01b606dc82854e189e616bc42493f31de628a42648ef113e23874a1a860d036e5632551c0e106f2017e28e88cb1191003eb0996230d162a8c09088490d164fcc51489f11de2288c99f864b2c5e003c5cc8b6700be16b42e885cf2c2e283465d8377045a2d2a02fc8332aa20cb41978a0c801f1d3c2d790a11ba2131c3b087bd0ea205dcac5878d11da33dc345884916c6538418c8c890e921d2c45e800f1182245c4c4894509aa017c2a283b9150e06cc0ad558b8b5e374485088ed0d1621245b98bbb25560c6464494350992183472586d32b1558be60e96158f1a2ee2551d6132c46190cb0a88410b5a0dd41ce9617154558b63b284c72141585e4249616ac5708cc65d529994524a643de96298ec2589e98e9625a75a15f43dc5623975a1e345e75061aada4184337562191563c0ab0fd4d722cf4cfc5388abd16022e745b59167180957a65988b27165a2cfc34595e8ac3b2f1c5e18b9717aa2d945958441205b427c8168dfcac2b5854aa88833062e40c4196832f140a27ac4f189e8ac2b4cfc9da8a291de22554a958b71267e0c64b0a8b36ac370c0c4435619979a5544419832d065e282ab0bc61121123bce77993f2ac2b37145378b989fff229431f8ffeac275804585cd85161558461c9915c850f0fc418c8286a2cf1104143407d8f2601f41e44f27984e2ea46018b911e4e0fbc18c837503be038419e8dcb073a25e48b38b5aab47303cad18c18ac035804603560f8b3a2eda8aecf111c9d418633a8dfb0aae) (q (ReplayFast.packedGroup 6 0x748e4502190964082788c5c91e21509e00e945ea6030ccca1352818e024c02904c46b241121960e6886488f711ec7a746578b62195a7dcc32f1f710ac694082b09b1b1fe4a8f80151bea221c384947a942f228c50b8d8d1a65526e3fc8899110e1bbc37c8889039a51ee04d8781014e0bbc3dd92d50ab23f6a1ddcfed0775482e04f920a9b57212c6d541839fda060aa3ac84529614fbe03593eea257212489553338b8654da3e4c16d0f9138464378e10a13316bc84c4ad3807a2b4a830c38d20c13ed67da9332a39347240b9514b8dc6452a28ac4f70a29517e19795daa4970c94a2f4e0180363802904c80524952196049920888f7219423d519380de464a888c68d222112c619284b080130cd400448e180362382a34c6f12aa5502e2fa940aa7c7173c9f15467804249ea6a6c84b1a99195e42386569cab19e472a513f8dfe44fa464c3191191421e1589086a8a72004a9054398df65562a08c76b28a54e5618c9394937318b44dc5331a66245b2967c849259d41ce193907283d71bec0f55289872a4a224afc63512bd460e2b19182a17f170c85f4a4984c2292296cc6ef1b59484e35194ca99eb0e3467a5117864e484a298c0970a61362e4518d8aa21f21bc96c461d8c3a443a46ec4bb222d018e16680628da70c64345884911ba3a4a0f0c5af11661c8439486d303c136f621f81d71b794fe68ce825108d64872905c1d70e3a57ca8aec6d31ae7075c391499797f61e2c5ff47f588861fd443d4719950a2b4460b8bd118022f8c5ba8ba7185a4a8c2d7831907de21342208a21146e28d451d89f11232258c74580490e921d2c988910b016e409c81e42df81620ee2117cdaf044b35cc689403391ba4fca007c00f05be08bc0199491001e0b7c1178033132e40acac993b50c6e5754112915d0e3243363cc8b7c8e33089400782df045e00ccac986372056574c00782df205608bc4cb80332b2618dc112915d276a5754300864b0fd21c643cc8f27a7d22ecc5ca8b6302662ca2112c997001e0b7c1178033276a40acac986372baa30a4ae8867722da0894798422fa056227c34e95cd1c2a219c78a8c5f03260664338873d0a6603f2019c00f05be265c86693b51e4e432c90583ab045e0c8c019916d25fa139443085e1085a529c2968e23012a16a2905c00f05be265c86693b524163c9e79393d5176e4fae3cc8c06a7ab35a43f48d8517924a745da8b6d0b5e3ae45c3882320bd3c9e7938b72a76b1f34991c7612c4e1d8a965c39d1a79482e00782df2196265c1c983231e2200cc1e0866f0cda57e429685e1069d45768ae8b8ca3fb1f34a4d8762a19b265c25b42df932e003c866889f05be47f4133920387660eac96351fd801e433444f89971846304c5ef92eb179a16bca1250e1906217442e790892b2a08b4a3d50898b9e32ea16fc2df001e433444f88a1132e4bac84485c90cda51a40828e4f18464c9c9b98875146e436e4849438a11358445c590cd001e227c4cb88eb1ff70e74755c64310810bce179886d032610ba179c5590fbd0b7e00790cd05be0bcc117c3ab10c631b41e0832310820d341a7822f0272409246ac23b0ec50bce16f90cd001e218c450899705e6584216fc2df219a003c42f8c6d113e265c3b1823711d62e245c6878f16850b7e33b800f219a227c4cb92eb25523aac16f8b711d864c9c7938bcd29aa35a42d788d528222e2246ac31920be2354268929c9e4f2e3418c92029d8742246144eab932e003c866889f1142575433b864b1d56180486d8b8b264e1c645d18b7106320fbc6358ec3146d3aae79392eb2c3a43849938ffb16ce2dac5918b6127d61b447554ffba5520c645d1844118d63fec181515d974a44d622092caa1c32f9c5468ad9163a2cfc5bc8bab180a0b6c61450cd932e003c8668d91107a0e7496350dbaba230a2866c69d2b9a385443382cd27aa3c54aee842ea11330443c18c1a9f23575c6084f2796fe2e145c092bf16f62e4c5af8b250da233fa4cbc00f112620f41c9800f1c76224c44582f71d3211d423689972c361ffc34e8e15002e4424af24997801e224c23a883b1e4e55e43214303abce2d9a01fc4d116f9003e007803f0c6621042e48996807f00fc1cc803f07260c0a793c8872b1e222c639880128cd0c0e01f800f1e4e0c0c41c95929e4f2f4c7938b7686070c0c0079613107618dc01f83750b923e44aa888331976433410c820f138e27aca3786108607003c41d8637110e0c0cac74f919f222f324cbc62506b70d6c419403fa1b6304c0079613107a265c01f88410c6e012c55d9061847239b424a828295772aec751c7950f1a2d5a55dcbbb0f1e2d1a4cbc00f108218dc01f85c90646418201fc9971842003cb098997108218dc01f8bfd21122e2a4cbc00f2c2620f44cb8d59108218dc02585c92aa220cc65d820f219a565455d849105023a8a866c5c9019e032c6bf90e0a1131a2c5b8934907ee0c645148ef112aa2cdc07083412112178a7c8cf91170a587c5984f91a19a1a2c9fa8f91145d43365d58b79185e2e4c60295f1167d265e78c800f007e210431b90db17162dc499f93b5063228a48668955132d436eb09800f0b9255448548833065a2aec99a808f28cd43365b88319166e278c5d14997973a29bc598403f801e584c2e49618801f003c01f8997202f22946ab4aa38ab2) (ReplayFast.packedGroup 6 0x28164148823185e38d46134477896e1a2c53b87e908ed1e2619a88eb075e1e245fe90a929f620cc1968fb70a6a28123c4c3350f124f145448ad5185e309cadd8b3d1d7221cc51b8fe51de227c434493ab00921354083903ea78b12dc34588cd14ee1fa459c4dd98d8a2f1c5ea8bcf0fd221cc51a8d711bb14a6e607929b28c60fdc7aa93fc8f13303c94d88cd166515de3b7882910461b142bb8b8117262e3475c8b7c8aef1dbc38787430d8a3e9c3c4857717b62f7c5f291678f9a267c505c57d0f691e263b78335104620a43a1878914164ed4a128c22941730449ea8c0a8f130cd4475882310521e243a186c5115646945054b1fa0d23012505c82b066a282caf489d922cd1e265bf8b9717862f1c5ea844119622eb23b7c6c50e061c143b7889b163e1e24886cd5d20564aa23c4c89b278a1e2422e888910023074a958bfd12562ee23c4c0170036537400c8b0f28de008c49583028edf1c1438187432c461dbc449910d0f122e1c5c591e51e6544365ed8bdf23ca489a3c4c78911263bce8d28aba8f13224c3a187891de651248868bf923ca2ff2a24cba323ca2e7a886c743221a479459b8ac914fa2c3416d51e58f9a200496a8888a21b2ccc5608a75160a0b6a779c147002e006ca6e8019221a269c01b897505b51dbeb1186c51de61dbc5c04ef38af62bfc3a183350c96276455e8bff14e22c045ce8bb303661a54a7049d99052208c19a868b27e63bcc5438a29005a20be77889f115a6181a013d4a50d8a009c5628bfb179629e45ee8b890b5e0c644ec882f1836213481d89191236277451a8a291a5653547e093af077630627e0d02b18252bae22e8aeb111127665ee8bcb0b5e2e243628ba1105e57f460d482f97ba1c143818bcb17f62e242d786d31832224c1ed8c751825009ea5286c5066a009c41789d917022f9c5f0884d0fd221cc51a8d712a962f946ae8d6893b31b144ec8fc1200b2e349ed94489f8340ac5c549d99f8220bc3628d050b5e40144ec8bff20be3012802d5bb2a213f0641786c516fe2f3c5e38bd5109a1fa44398a351ae23f046ecd0051bb21c4a802c84d17a60fdc38a93250f7a418a6eccbd50d8a2f3c3f48b7f109a21cc51a8d71039a072c6ec8fc1a0562f326eccbc717aa2dfc426833517a64d1c1fb93fd0e2a0e74992836d0cee1ef4a199270905f1c14381882f1e66226c22e888910022e2a417c7030e0a52fc589882e963f489c22e91e496270ec46ac495b88ba2c7a417c89b0e0a1c0c3628335105e40ac6ad8fc112b6202c6ec495b9aaa357444d845d11120bac250849f075e34cc2138063048a15649dd867301a24422417c319113620bc5ec8be5276e489c59683f708ba03847498579111228a40e882eb12aa4014250482f913620bc587954316262222417c5af06320fdc42489a5105e26ec4ad894d020a276459894dd015a17bc5a754bf91364f16374845d111220045e652bf9b8a2cfa4ecc5af0da51ba600b801b13b115ee5ec8be1276e1ba4a8e4027a94a1b142bd802717022e4495f8b8d278a2e4cace93b516fa4bac75c53c597221c0c38288931e6631d45c547899e0652fc3c44027a94a588c2bd86c5004e27549e294f5975e1e345f053c58b5e4f146148c230f064ed460853c5abf64fb2013d4a50af6009c57f9051912611d2181c017003600644f64027a94a15ec38287032c460c643628a0b11260c0c26583ed004e2f645cc8b2d03be0de45378dcb1e0625e49e24027912653d42d7830311260c6478194bf20a20de453789b5004e25444ac867712c23a2c4338dd127721f3416d8bfca97f0cd4ad8867710ce1f3460e430391260cd4a5f8303244e10ec8f2d1e5111152fe44994bf29eb051c63a8ba2a97f224c78187890f062b045fc8a75160a0b6c5995051a21a318e63a8b368f13302c3c48b569417300c5d48a8916322f946138ad505b62cf24ecc019141527565d48be52bfe30ba3bac95112c250d22bdc57b170221443b7d3db0d8a51245c6457b90a21b14b11857b17c24edc9e18bd90dd328b47458def175d15ee424831910a216bc47789a5144626eca1a94be8aef21449db8be71cca2e622b6c78d17790c1633b93530bba32241548c62836f28d463541b38e961d243a188490b5e06cc3e3830507f228a45158a2313e23b2467b876f0c1a181c2b681b70fd23a5a2b6c57b0ada20820dbc1b70dd227544ec824905c602dc21e930a836721241f7831903661a4ca6f857712a211043ba41b390920fbc18c85af1b5e28a45118ef113e233dc64488b9122a25041dc80b702b606cc305457790920fbc18c85af29be230c46b895112aa245c49e88b119ee258451483b9016e409c2bb9050a9bf235c46d88b1125a036c19e834106ee089a828c3ef109221546c0854f063241440d994db887e4c2a828c6e913aa276446c82e3087a1e4a4c1cc25183e1d0c606874b0e92208c6008ad1150a30ac1fb868b10ae41445148a2d0ea23bc4745817721423224458891d130607842a2859d09a9414634583f70e961d243a18823063216bc42b88cd145228b47788e8b2142535464484c711621da448e8983043207842a2905109a95356071868d0bb9532e61692a320bf1fa482f54b181c61772a53c757183d5296007947b982e2ef43c68c24a8bf4ed4606512b87f244aa96bc86f25ad4cbe3e6932ea393))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x208c1f8868b10ae28a45168ef113e23a2c70e894d0c0e457405786028067003c362807d00662fec5e58bdd17122e845b785b313071c3c60d8f1312a3288448dca3713e238bc02445b397962fec5d08b89001e1b145ee8b6f105e306444990cb182500ce00786c500fa00cc5c08b5f16fe2e145c683050e1e2e4c78987e91b06041402489f1146e1e0c4398e11170e47f497543058726003c3818705060a3cca019c07d2c4600cca7a457b8f1a2eba019c033001e1c3c789857b0b66360c08285af0d8a182c4f88a3727da0a222d9c5af16f22dac5b0884d088232c45b1457b96e62e945ff8c291b0621342208dfd020a25a451b4033801e00cc8cc87030e0a224c2b78c7516e100ce00787050e0600cc5bb85b3161d00ce00786c50af6003c38287030d8a00cc1c9891b060a537248dc3930b5e2124345882f028e11ac6c181050c1626ec43ecd211ae2269472395f4905f1a2c2d788491b0228a45168ef113e224647458d99214238746e880b506420c7c88587231162077c47880e4806716bc4248a5515ca2dac5b0856f267e1a2c1688857006628a45168321063e27c4745860722ba180a415c32f023d1e2673a8dee8eeb2de45b58b770d1657ba3b7c84922de4a5c429471984c608e48b145b387260c16235898725ce393a03ed4a50d8a009c5e88be3182e2e3c2d7807d0de21bb4377894f185a21341828c250fd2017443985ef146e04144de4305804e529403e86ef171e2f445f185af182e1b1418287430e921d2c60f945f185a2e9c22083ef06322b4458a8a85185639fc7328a210a9e1a5451b8a3512aa35c44b1879329bd0c1661695fd174d01f60138b8f182e2f8c5e894a500fa1d0c6068c1f060a11c42d9870f13061f34831941726c2527a2d9cc0d180216bc5c78a850d8a0cd49a28c2b0d164d74543882f14510c160138c1700fa307c3a18c0d171e2f445f194a50d8a0cd432587190e061c147768801060a30045c789d9185501f60138c01171e2f445f185af182e01f42d994cb184916cea538be30b5e1b4c615407d804e30045e88be30b5e2e3ca5283350c961c6436987030e0a3bb4615807d183e2004182c7cd27220a4491790a9140502de1cd926680fb30cc013d4a50d8a009c37780b7104601f45c08b8916fe2e4c5c687e910e628dc4f8943516f901f641186ef0dda1bc4362807d221a0c145e58bdd07b6306c60c83f7182a01742d988550f7a1efc60994170366301a2d9ca2913e253ac4a64305860a22946bc805c860b0cd488684b30e961d243a188a5105620a45f38ad9151a2c74617923b1822308c1fb8bc1286a26ec6908dcb1afa0c142d987cf0ea203f40f787410c7e4a249ad45b3a75a06ce98e876080fb20ac37786ed0d8a0cd403e869d113e385443383ed059a3c54217819903662f2c60d8ba127da28dc4aa8a6f166a18fc91e41b3913e20a44118743036616cc07e87410c7e1e243ba87cd0ede30723bac7431052208c6058eb9176916ce5e687cd179106ce6938c1080fb20ac41186ef0dda1bc438b86c50c9601f40d98a7916120f6c60d8ba118320b449ec8e651cfe21dc3498695146a35c44b18793291a237c4a282ac8367192c36287170dde01f441488230dda1d0c0d993ed0b6628dc4f887750b6a2f923bad3ed146a35c419a90110f7a1d8498e9417183a2f7c3b7ceb9177106ce03e882317ce2b646148a8d163a2eac6178bc1286a06cc4dd8d71080916ce9bc8bdb176a21dc2bbcce3286902dea5280270dde1b1405b8bcb17ba2e2460d85af207628d42bb85b31f8230622d9c8a517962f742d78b891836213418c88ef12a20fdc7ff8b3501c2378419e457794422e8205bd299294a009c37786ed0d8a0c6405b85b320564bac2bb8bcc8b67227c34e886710d60b341f68319066a3c5421781990ede03f43a0863f0f1216cc4268bc10eea081a3c4c31917ce2e645f08b2d0fd229bc6978da28edf2e5c5ea8bcf109a11043f4887d147a233c7fe8f03169115de5ef85af1236249ca1a8bb8816f0c64a5280270dde1b1419a80b7096615dc5f28c2f0b5e213448d89270b6b50d45df4577866a1bc437686ef0d8a02dc2598849114a1b147ff8577075e210c398804b0b66489c18684a101360a022d9c3190b5e394427992ab20be2f022bbc84907ee0c6419a805d20ca359c9ad44b3914a11de6bc9346816f0c6438b864b00fa02dc57c8be714d22ad45cc8be5109a399422083ef0d261a545108a37146a255448c8d7112c616d42d985d70f260f1c1a088db03fe22e2103cbab14de2cfa05bc5af06322754424891b134a249c51a9435172a28845e0407d86322e5c57a8a6517aa2f4c1f7884d1cca110473f8a210a9e28d46b8896300f9009ea5286c50c96009c4118829105611dc5628bfb179629e45ee8b890aee44345d083ef0ede306c9ec8a21222228dc51a89f112c6012430383c9078e12cc81380b7040e40f23b7c7030e0a224c1ed876f180e4794609476f98ea3b9a2bbc47717ba2f2c5fd8b8910521b149d78c19150e3a4c5148bb71de227c4850850d0c0d11de41588230d8a1d0c3b78577221a11dc5528b8114b22dfc5c28b9327b63f9498a887288ef1dbc41186c508ee2f9c5f08be50fd239a49e14477904620a43b785770e8637647d3870f0e961d2441586c50f12048494d8a05096e11dc53bd06917fd) (ReplayFast.packedGroup 6 0x2386330838b106a00cc5ef87cd11c24d8c4318c6d052e4dac9b489838cca0f9a470c7cd1bbe50cc4c191d68cc30e2c41a8033138227645b7866112a2304c2d988e108d20f6c38187ff2a6214cc44387bb196e47e48e248e18b6606b445b83da8cc32fec5d085af106a00cc60d866111c23064a0288451b5e288c68b8db11bfa0b8466c48e18fce4c9c3e687b30f6a14b414b8b028cc3306c5fd86611832501447046619a5e0cac35e87cd1066461c85494190cc214b48ec4d2f865634bc6094d9d86364102697c7cd10661ed414f91f89a4f022c0ed8f0499b31b4434585af188a248c5148a2d1de227c47458c891ba201248ae8fed1a8d326e3e68b1783661eca585ccb70f764bc48e24b03a3ae5262575c51b054529de6178a77167d2a36200909c95132d8c3c68b728a27144c3904a778d16278c4138dae941710ec6ce4a0586560daa4ecc38b106a00cc55d89d90766438473d4a038e0a11a444549ff8f1e2d224ecce7b073a53ea4a8c8930996540c8eb49258ba239ea1c5c925071620d40198b0b1822301c94e95b9181625444eac78f16a125464ea8a3710f6302421d832b073a3da494a919d230e0db41b58c6d0a5a275c9af895093ab27c4a3149aba73e2e824d4d4ed17b9260e29694bd22aa28324b4c32b1c41254612a932a924b0e2c41a80331126246ca8a8c09071620d401988931236545460e87831825246ea83886687170e2c3fad60b16dd0e2e41a8033076e1fd41c595a291c3311449d8dfe8feb20d401987f518420f7c2d98b0f10fb11a445b47f5906a00cc3fa8c0907be21f445b95290b6716cc199816d1f3922de0b5941f104521f623392db08d2006cae247f5a73620d401987f517ba2fec5d09405182a10043df885d14523bc485084d1176d1fd63c187f49047024c38288292a711fd65f08bff174a500c20087f51452217460e87bd07be208c43e88e11002336243ec0930e0a05aca59941f004620a629a945c9047119c23488e08feb3bc4850877389a22eea2d9c801053a514c28ac5350f750f7e38181ad0a661ffc65b92f125e619d46fd95b307be1eda1c5d6051d8621149cd868b0716301c5cf929d2b7239a4622438b908a0e2c5ee95cb18290e2e3c1838b29d9134e6fd95b287171a2c422838b0a2a297457684d31bfa24940da896913bd1686195836d19360dca28ac5af108a0e2c28a8a5d15522bb42698dfd1bfe0b8402b44cd90ee21cc21d87e71f950e2e368868b0b5e21146d78a29144628b477889f10556345c74588ed19121fd4390920b0e450c86049816b0cde19d42ab8f8f1bf61b0c1f4819f0f920c7c29c802105450c7e29a829f011900d679d80350726393c182ceb71e2106e6424884d185d02be9cf8b9e806b003c3778b7916ce2dbc3628b6529a228dc4f8943516c500ce03e803317a22f8c60b8b8f16ea30042d781b9185a4a8c42680350e86303460f91fd18561a2c044917d13761dcc4394035806606e46168be3171e01f45ba80352546300461980af109a2f442d78c1718561a2c1c6887d146a21cc3f48c24837300d4019807d16ea307c22d8323071a393c85481ad0b9e40bc7878f1081131a2c6908d712286428201ac033174e300403e8b75171e305c5f18bd1006a1d0c6068c1f23fa30ac34590a91c9e36042e78a2914063bc4119962c806b00cc03e8b75006a30ac04480afa3fa307a044c033186500d603e803317a22e3c5d38be30b5e30045ba8c1715a22a14424882f0d1636043678a291de2561c8508e1d06420c7c01a8c0d25ee0e3c5ac8795177900d63458d81145a3a2c5148ef11446212480184d1099a431447889a90f06168439481df03ba0392019c07d0066003c01a8bfb17962f745b788b71832022460d81b92a890226381870511362bac1ed4035801e1b1405788b7006a40145c04035916e00d400786c5060a300c6178c272b7621344398a3713e202240828d830f06303c3c78d9113fe2d6a182c323001e3e9c45b870f074a1b1442489c1060a2f9c5ec8be1276e1fa44398a351ae245cc9fe87bd07da2f7c505834c860b2704424800f0d8a16bc1c5830514ee06e61d28b03162e06e21c5c8b729dd0c169568c28806b003c381870511360e9422d8de5006a4f9a057c471001e1b145af8b6716d62dcc0578b79109a1fa44398a37146a28ec6b88e8b060a40ac4508f0326410c164f88ef116ca2ddc1c5868b1d3902be00787030e0a226c4d5856f1cc22222019c00f0d8a01f4019830517f62f2c5ee8b8917422dbc60a898316de1b14381870507b60b444ec8bfb17422c2456293af183253045148a2d1de227c47458e1d129a442c8ae87210e4602bc2cb81df1fcd0c1601988291046003c362807d0e8616cc5af8b7f170e2e2c5c6830517261fa443991fd17224f6c8be4775912616522d9c0330e86208c00786c500fa16cc3878f130eea535c4a891fd179a2f7c5fe8c2312364df24a8c70f1e261b145e48bdb18222e7c4a88bf88eeb2d943ba9567276a2dc22d9c00f0d8a1c0c38289d50b65276644990cb2bb24aa24eac00f0e0a1c0c1c983231c9e42a42e79383013611acad249bd8e961d243a1882910460fc43458857145228b477889f11d1642846cc8e1d286a37444a68721015e151c82045b394aa2b945b38b6516d62d84ab38b710ade0b442d98b77112647922d9c74b1052)) (q (ReplayFast.packedGroup 6 0x173c284883118f20bf44f681650cd6399c8a1936d0b4601c4270829304620f8c1668766a28720c49c193c9073e004a733c5cf25e2399a4f6c8310a360faca0d820d21110f8617e855d07c21a7c9a98751296e4dac14b9369010e14cc29a87b52966023c40743e185fa31e48b683e113da05943358751283127b617e83e122da31e418f86710a6627968a191df13da008c3c689e4a287507c733c04127910f868b68c7927a219bc159808710660f843e88e66863f0bf42ae831ea21b1d941658760a1b721147564fed923605aca59941f0119246e049809510510c7e0b580930656118c2d083eb0a3652cc1f2811326a651c4a0a808d063e0844a4b8de500da10e22aec89f0d3a385448d8079083e475c2ae8cab0e7a1cdca0e863f03e50c8604a83209c03224c6aec46511150bf617e85150dfe2b0e573800e8a7b2b0c9d345159c0238d429e8e01001e1b1428a8d5d1fd9388607083409c03145481582fd0a7a003c38086fd0732436c7004d6d860635b43d095289c03380422b8809130e41bc8c385351c42134c9ff87e580da01ac3f250dba21a0bf42e48833065a42a428a8e4f073214f40078841215a186498e90db08ae0dc4176912d85ea1eea886c2fd0b9220cc19690a90a2a0e6429e800f108218642f790da9fdb4a9c6118fed286131a653e8ac9161a31a253aca7515822c1463450fd8ac61f82870c045008218aa86dc7010dfa510c18183db0f1a008a23dc8a108f601e2446c117073e223485150cb98321e1c60750c5a9c60fa2834c68b20bf57b4622503fa1b628a281dcb85178e2e745988b6b07de29ba793cf2716f9145680896212022145417e853d001e1b144638637207540f6045921ca077308c9758fa79f4e50c228ac53d05fa17249da85151c9e252caea88eb205f2df43d08b428a2b0bf429e800f0e021bf41ce88c70c3253341b78371065a0cbc23782ef05ee14540474fed94763a2c5fe8fed1799404655d9005982a400e5a987a7176d3fb660e8c210d16501a7f3c2a307cd395e33a8e570cdd3f06455883a9f4f28ec7458ba317fa55fc6c387269f3b19b42c886a70b4d3c1637e870100324a0267cc32b08c233e2773c6a918da16ac6a982370ed13b6e3b0886d09b6475a74ec6a918da354c7ba4e8588c2118c7004d0d85920912581c2cb0489260e1758280918b0b3421c48b7822e343245ac2c92259223604d836e90470104021836e8a7b2b9c17e43df93064daa0fac19903e90bf61ef82fd089726a45ed438b89b61d8217ec3df05fa20d41c5803284e309c442b438b87162f7a207cc112b7237fa1efc2fd106a00cc1ef840f11361154445888d11121c0c57b88b6881f103c1ef844b2572304cb02939b10464a9c34588531446345c742959e88970bf441a8033114201e46aa8c6d058e4a1a1efc40f05fa20d4019902b0896226c1ef85b31605112e20782fd20564e6c41188350066581423883b7089e0cac1cc8e05299e041429e8ec30d1621143688049137627c46908d7113be28dc76f8d9922e6215c9dc87231bfe37f420581ab05c2112a411d5a3081f0bf445a83a51ab20bf445a83a5106a00cc192840f069e231411d82331aba208c5e682fd1aba20d401988b5118a08cc11d83a5064a103c1a7882318424a9c06a8bfd0d1638744d68d1718463a163689430904703542078325104652ac03888070876114c228819f1c1e2c3c91d94dd0dd2211434586d110ee321c70e4e0f8a664bc43394b039406349a45ac2fd116a238644d8d02916f0e641b348b5916a2f3417e8d5d116a2ff49538c230b5e1d3c99386d110e628dc51a8ef113e235c46cc8dd118421a2c9928b711c3a0cdc7f248b585fa20d41c580329047208c3e7852d16064bc4a0b48238f9e52f21c5c44f06560e648c390a91c0a0dac0208f4b296a104c3a842fd906a00cc1c582fd116a23845ef85b31c1e0f7c45b8823244d39fe11c92b4916b0bf45ee88b52c1139a651788cf1cc32e8cabf94209c8f11948ce42fd85fa238471ad5a918121e645dc4e2f9156387a4b8c5af12e10bf6470883500660e2c17e85b31c1e0f7c45b8e119046349a45bc5b300324b6c45b4e0f9126432a17ec8e1106a00cc1c583251c2238bc4558e3528ee0bf49cd87bd106a00cc19292b507520fb41a880d52c0a568c70788451d8538d641a8033071623847088e2f115608ac17e4e2f853e0074192841b1e7a41cc1f4816518be50049b494e89c2320d40198e11071538862e785351d0a51e49d693610865384619290a9230e43f26f0c7052a713766036806b0fc123861c5883500660e4c27d88e09a5f0c9420b9137069e08ecafc924a91c30e4c1928a0d1cf642a481285cf008122d641a8033071622d44704b0b87562762581c7cf0a5a4eb4a0b8e8526c2148c33a816d283128361d4917093b30c9420b9137069e08ec07a807092a31f3c76d48e18726393c78888ab126122d6330841b064a0e4c27d834d2676354c0b284b08cc31f3499d8762871720d4019838b0cc222d44a88bdf0b66238423492270e063e1c29987ff110e1f4458548e18b6606b445b9226916b19845b38b9917ba20d40198be711c222d43f48be0916b2f945e18bd9276e31145148ef11446345c4228ab515f229a443988750d8a1b5c36a843b088652cc6278c89175e39ec2d685cf0bb6283426481fd1169) (ReplayFast.packedGroup 6 0x5b42728c7899fb3e3c7748caf80da3e32182cdfb0d860a8c0d0915a806b00d40078e670609249633883310d4e31b48eb829385260fa201ac035060a4bc4492883328fa0242272d5351d110c1601a91df006a003c18284530b010c862e785d1263d0c161828035001e1604272910506421f262e785d10cc50c860b5800f19fa0c8433a84bf260113960b5891b011a17442724581a3ca026c65a877a89cb003c67e866f0cea3e3c2ab85350d86198c0cf833307bf43143e44305806a003c8ef830487bb0bdc4064305924a198c2e78833060a0f74354867524163e72182c66d0cde05ac8f284bf008900d6573800f060a11eca59803509ca16041ef8caf1f9a094c69e4caf801e4bc498f843318a713fc6294581812e37ec7e6858121fa1d8c3b0820b0abe0a8ca3545818ff63f2c3bc84ff15651396272800f060a11eca5980351bf643f42c092b9220a1986275923b184516063b18761220a12e42af9301008a476c7ad44e5806a003c182847b09ca134c1ec44e588f60f643e78751299e059484a88310f5e19d223dc47b056722846bc4035860a003c63c8035195e491498f82b30b5213922b2cbfd17be3084a95934089cb19843ed84e51f9a3d2c8ed85650b0616043bc45a98b12161470c42b3801e3f348c39088806b0c143308edb250e1f6c15985cf18f216a42828034a50f003c15985cf18f24662940c8b316cd48ee91d8bcc9db70acc182866118f2003c7f690db0b9e0f5c00742b3801e19b41598f9d1db548ee5fe8bdf219e30827cec4bf22090ace1828c79001e45b415984111e7e198e02180450ef91986450807889d3006c00c90e0860b2b9c1828661001e48ec1ef84e929663e7427f8045260220cc33183e507d63e3c933c2111bc93e7633084e9001e52cc04b80951f3a173ca30843309893e760488c431a7913a600783df012e02543538c6d09d2515c419833106664c04aaf84ff28c23e721efcf8507be134a91dc3052476491604b80950b9e5184336523b801e0c1463c91f98122399e12f8fcc995f31e43fd916d1f9602421ecd4b31fda00bc00d801907af011473343058cc20f5c18284d329660f6465793290a0932be007932926024c7c41992670cc632bc40643d9a96619840078fed005e006c1ec51058efa1de417a880c860b0c1428284bf0b9e19b2182c5a907ae19848fc87db29664ca401ac00f26024c7c272883324ce203418280352776059433583e30aca44128fcd4b3001e3fb48b68e67008a436e7e587fd0031399e92293b287b314149d987fd00321ba418194dd2476489c587952900461a2c86d43d79cce47e4330800f18f20f5c1ec88310b9e4c7c940880d006a4eec1f1841d1e7a0912940c77b04ba0844a1780a6a4cf1e049d98211285d0f7e35391d718da1aa462f829707bd47e691e800e87b320cc336866f23f24c021ebc3d710624a543e9852d10da0f6433843d7906652a41eb87d510d948f61ce8f92a417317c72251f9897e05ac8f2c77d15ee1de28a1c5051886450a330cae70cc232564558c94a38b173c010916d2659466628291991975198600786611f9a461c7339088a30f16242c28778a11331e433685cf2b2a42227e6c77b0b1a1df276dd3011065198600791871cce3b6c3308fcc9ccf399c6364edb98f22a8c0b28d530ec61d8476d92ff233356543be4aa38ce23ba42aa8aa29f9b1f344cf8fcd0ec1461e00794671d3a31e48a194710fb23b6a8a1c50500861df2013d2db25dd003e17e80270dde450c007517b88d2119c693514388ca35ba399ccf90e6541be009836c8e67076c3994cf9873a33e2561c06f0d360aca013c2fd004e1bac56142e585ca0f8a75ed5e316e53a166ec88c492230ccc4884d2f87da24ee422887712763d4a660c01307d52c2e3d08b5a93db21148bd4305806a51b4337428f804242b201acc7905320a3ca38808e804f0bf441a8305004e00d24f2c2970ea21ee2399c32b073a25a404d836c860b1ccc17e83050de21bb44f28e7b0b9e174430e93e323be27ba399c2fd060a18fc8d5804d0c7e1bc43768cc1073e1ccc0a681db1cf611844c392e693cb0bf418286f10dda0cac73d90a9230e19a44f245a3a21a1d842ac8070860b0bf479d830487c32cd459c878316650c7e9a982b2860b0bf42ae83e1063e27b495386bd2572308c73d85cf0ba241bc2d1843b060a46622d1c5d1161619ac33185a296170cac1f582990422168475e8a048b47173c28485d1065619c40b2914326da168c038829307c60b24a148251202127b619582fd0aba0f84ad1918713da1744837829f161610ec742853328321eec3de87e71d860c144228875146a35c469b8c57015f02bc5d04b0b8ba241bc17e941f1e7e05943359419118a0c161c9830493db0cac8c3808720de05b4a5986750a663a121f0c2fd07c227b49a9832b1616174433192f5052608c41f480630ec52c2e8e2843b05fa27b434d86770aba0f8495380871616522451a8d71174630846d78b7096170e4c5858d2ea38b0bf44f693531ccf515c73d49ed87c239ec4f682fd0aba31e421d92f50b9e142441886bd254e477c73381650cd60f4c9b685a300e208c495b87630f7a308c8ccd32710ea28d46b88ba318423e5c5b84e6798f21574338931d0a4a399c035829304620fa43b194511189399e3f0876093db39ec1f086bd063e))) (q (q (ReplayFast.packedGroup 6 0x4e745c244e590521392629cc5300352bee1988878941313740438a0910652b6e8c3866c957f170c0438761221a20cc8c1947114130ccc331444d8dde1c143818043221a1d9447d91e5266608f499b8cb9089913960218365983a307c120c7a31771010e02185c304821bfc65e91f70a06140427289e910660d947a149e9a1f214e472b806d1be1139602186ff23ee1404281862f0b86021c4f484e51f6527a602188298b8620cc3fc80870b660ccc9948ab3266e20a247dc7030e0a485a0eec1dd09050d6644881c51cae19d4153c4bf0ef1090602185c31cd609043fc90a91cf62acc29a8fb7148231d48de8893158e545a120c5c3008639ac4f4839d0726090485492ad0cc509064f480430b8609044e89159054e1c0c38292ff06b201b435090bf28264dc441c89ea86b3138c80c9336854f4cb41ac883284830e4c1ce839f008628241208839223e27ac15387051ad90a9e02189eb223e170c4e6888b00de01aca9342418b86010c7358241242617dc2fd8adb0d42402419780c1054e1c0c382801708d64dfa153c01f11f6170c72b8097054e0c543ed930e94130e4c1cf804308ca0cac5048839223e280c4f58d269413170c90985f715b6197ca5949e98b86010c7358a15009627a472790a90cc620f426e90ad1f464d024f4c5c3008639ac4f489d1108217c483592f325fe47924f4c5c30086285473d804b13d21c0c382883d110621fc81993e693d711ac7df49e98b86010c73588fb23d620f444987db13960c547278431139a275e15392fa926b24d471349cb84b248724e3cdef16c524d6a3085a9298d010e02186ff0b8639ecacc450b97522d6c6078b9118fa2dda1dec01306e5010e95b88931e324bbc1de90e3009642a42e18e4f1cd6404495b88fb1f464d0426e808f008648721ded2ef126a438c2e18e6b256e224c708889911f621041de86c50e06220c43f8fa30a16393c4e589d10be22b1c33989c700260cbc81249cb8862090452589c7065e40941b5810501823b0433b91bd289a50dc3de8df7145228b4745935713e22554a048afb0c1e13cc68e8bb4877b4adc2e18893126a384487188411cd623ec73483bd1c9e273403595af2152271e01189cb13ae27a44f589c714120e0c55f43bd8b8621047348e6b077a0c8c6788e91104539a62e193770be245b21dec8fb256e170c4498e1121c6012c9fc8899139a01bc03585a72b5e14247c18e69263e49c41de808c9cd311b4235903c9c2311942d98087035a384249ac5c31c9e170c71a8e6b256e224c8ac92e921c6226447d89350e061c144418e6910723e8c9f390a9215a1374047535d86ee2c8249ace3521c624d488689cc926b23ec95b889921c6456444992e91cd22dc45d185c30be24e8c21d935b17fe2e3459c893512f242329add61518254d064e6823705060b1c3b449cd8b862732734cba316e210042e1884106ea0e749a0940b0bf219dc7349348a68317dc2fd867701aa09c418c8b8a9f471c0c382888327ce09541b8836b065e3e8a99dc5c31c9d4cde381870500354cb625c9376a6531c0c3ff94f8832f07dc0cb819b0bf14c7e44889830b124c5633a80d11c4d260e81e8af713054c0631e91a8a5ef50245c452f58022484a977c39d20214afe2e186a32a3221ac00890ff0bf94ade7819010a23f1c0c6f948fb91f6170c73548fba152447c2e192b70e06024429788fb1c4d4ade8d6911f1136568422d83990dfe22247d193cea55b13748564e4d88b60e64726511f91361c1488f529b8ffa1132933c7fb2a8d485e28291e4a41732ec856823d00de13828e3c259073a2c1c79743d987b22f7a7f3cb7d171a3e3e3d38b429bc3461c25f91e4922309641ce877b0cc61f243be8cb5097e0dc448890f89adf485c53d4cfd8f7a1d8495c491190821cbc41e43058ffa1eea013c00f006a009c04a870508d205ac50188fb1e8635bc449830506620f941f5926719f90c160b584690e0a024c04a8de115d6173c192866f19fa37ec7f34027806a003c94d802706561194956920b003e05b4182891107ca1c0c8e38d27112648442d983931f1d4ab62328f2d04be483c3bd520b806a003c90587031a4e4aa64029032a53700d4007889b08aa23ec7df9447002a1c0c99b4fbb8042006428288051f754a66045804513df196c4f7529788ce3efa943d4f103ed0c160078035247600742e8816d18f2005c33a88030a66149471d8304a477119c794520b806a003c8d9c66321b61604794801aa1b7200c84ac4ff0ef1009e01a800f293622643778d6f1be6119c0134f8f995e3e3ca405089995645527c6c093011a0ccc5754e81908a3a04439447b889e11ea744c58b0b1e1de2334cc292b863042190cbe12592181a01ace89006a003c73d88310cd20c847c68093039a0faca0f82111f3b20343bd4f8d80320a642c083ea9eb71c4c92991e49db7215c3df92e095d72bac1f542e785d60b9c3bd4ead85da0bc43bd4e89806a003ca158e7b04be4bc2561d45726a500d6561800f1cce00d2561c03525e239ea2aecbd5257e2f9a190c00f0f9239ea01ac55d001e17241908021006a1414882455d810e0c8601a800f064239ea1eccead177100d6007803507b215748ef8fed21b50f6601a855d001e1f24561831f1d121604a5983d90cc61f4429a801b0ffa2aba744c00f0f92246c8d9808c89cb) (ReplayFast.packedGroup 6 0x84479689250aaa044c3b3882f179e30945b98b3901c228c2776c7a30f4a2d1a709c1df165136f6401933898ab035480749e984a63f324ded2db249d1e7e3cf8c0a804b3e840128b58936320bc612879d98161e745dd482f937a3e8c5de4703978e31545fc412380861c0c091800e8e071c0c417804513622f8c2e480430126025caba846b10022bdc7dc8e2713d212fc6808623022e1922417c703105d27a604b89e9225e023a4f7d0cd170d26f63cb8fb29363010c30081230e0600cc417c5b3183d1c0e022912702462afa37fc32306d648841b94123a3d6011602187030e0a048c99b808b002e006402286ff13de003a2a3c9bd0a8e20ba37fc1230e061c1400c9337002e1bfc011454786324444689837b07de284c5088a1b143a36f46e38d211b96258474588cf067a253447f80db09ee351c085843d11fa0abc2a346ff82461c0c3828eed0dfe1d5e3c583da8dff048c99b87050e06005c00c9298824726c409180432066003a168c03b1a8d048e4d885b30dfe010c97d803302460a465ee878b17c1048e14889b11c2616cc37f804325f600cc22e847105a21b142d789970eae1a2c091883718660dd43a7898725ce393c61b93291d261b4c5438a291de227c46cc8ad311fd4ca65c692df8f162e22091c68b0b5e284c5088a1b25be34844b08e8b1092387447f894d1ba24ee43918b89203e13dc0d481231a8d1d5e4d880430dfe0a443ab92fb0b6600cc98fcc27261f1e2c60c52df8d1616bc5098a111436370469089611d163b7c70e88ff129a374439087230ad64b7a709c9b10b661bfc02192fb186a00ca148c9b11c2626c42d992fb10021c143818c330f9a4e44148922f2152023a97dc9b1206720048194437893612848ed8421059a066421b52df8352048c54952a997b61e6c5a549b19362010c954800e9e170e4c19192109363307c7858c1c8a8f26c446c85470e413c2e95488fa86432eec7858320a47751545e742f390d60bcc433523997f62f1c5d9943517b1281e5e38e1d17b108960a3856f044a281a8f6c78518313b067608674a3770a8c1e1512f88d6096c1968372a24f2004aba479f8f3e2d5a81ec7bf16e52d466058bf916662d4496f8a33173d406606288789d83161425f8e568a53556c760416f80da14a4046816e9f7730743cb8c089f5b309c5b983f7171924d649a8b8894632ffc5b98b39174a3aa41c081df1436370c09681051461152e2a585450e413e0e3cb8c1c9efb3c544364ed990fa253a760c1c511213a868b6866f0a0e070c680495d92ba269266dc897134105a614293cc8087010c0b48cdb28f5384e4578c749c230e441b64df78f2244c26b6c7a3182913963c584e49a3b0c3c7be4cf1809a051266dc16918fb11342cf4c779aa601c44368c5d85921d8a56dcc1f157f23ec60e4a67874e45c249acb6f07ee306247dc78b1825167e60a84e58f222eea226c78b225d0bce7958a6681a3034488495771f590b762cf886a82d30bcc0b486ff05ba1a6463e42dd9e86170c62e866f038a16020b4c16905e61bfc2e182dd089a13948de86a30b46443487c85f10c4913962e188330cda19bc9cb8df7019e546c92993d6889b170c41986ff010e0ccc87084dd157d0b7617982dd0dfe113427286a31c21139679b85c30dfe19b43378d1d038a461c053444d85ba11321acc6ff012e140c91c893482d30bcc37f85c309ca0d64401880511f61a943508e1302d207140e495df1cae336c010925282d3139447d82f30b860d6440286ff10061a943508e1302d226e6928862a82d3170c2808e5713d205a4796804491f70d6427282f30dfe170c336866f13a2546c89381c319b6189428080450c62560c03785c310660c9c4e6435989ca0bcc16e86ff0b860d6447d90db26ee55ec70848fb8b861bfc1ac82dd0086029c67886a31a39113637f923b0086170c63b8ea1014e1a8c56d42dd8dfe170c9bd82dd137203240e185030a0232e402289e925b63cda179c5c305e6113434c86ef05ba31748b68f43038a141404d865a889b0bcc47d844d18fa0bcc272844d1e864cc43fc85c318ba451a47dc2f309ca170c47d8f4326624ddc7a1953318fb1fe44438f43008646f4351953119e222bc22f80a685e7170c47d82f31ada1a6463e85a30cd935b66b682f30b8620cc47d84e50b4619b433a86a5237a3b5c88684dd24e1168e8c38ed90ec237642d14d6d85e623ec27280430b861a8c9a2866d1ada461c76c42f391f613942e182f30d320b7433689d12a662244401951b02d234f481e8f8285e723ec2e182f3265a39a2179c2f30d46139435086a511f6170c7608803100a384c7dd845f1a7a4064ac1903d897e30fa80cd0f90cea05a47c184c50eee294a7ddc043115e3bea7d9c7a317693b0617986a311f638421acc09506b11dfe448846b04b2029c2c2877e85e734f427288fb0086170c33689d128ca0bcc337953311163b044574fa38f3230327c1d1bb01193b766138797181d3b0676091ed20110bce2e1866d13a219bc76e88972af60bcc04a806f0a7212fc734cc3f1a793846021953c9bef008410795830ab21d9a6b6c5c30cde5194a8d815f2b0134762e1866d012e024c76c951a99e32014794888708ba22ba63ec8951db923ee63e844d8e061c147dd844d09ba23ea63ec7050e0623ec8f2933719721dec12b8d3c9053)) (q (ReplayFast.packedGroup 6 0x1a740918a03265626f22a3c3ef1f16537a27ece030f4a2d6a219c46b11150896402888683034cfc5af4123a5f62b6a053c037112a3082022c7051df500de0218045024600dc00780a70302089464b4181806e0114021800f014e13f4013812302df3d0c64b846d0a663e14aa09266814f011401b8043001e13f401380a70b4605bc2e488330cda19d40c095ac82df029c01b816f044b010c00790db1f9a32ec854959482df010c01b800f014e048c0b781810b9e17448cc4181808600dc00784fd014e168c022866d0cea37ec87e815f06c601c20b7c01b242d029e0218037001e0114053816f044a0604ab9416f814e011477d8037014e0254021800f02de173c2e891431a790c569a6940082df05bc440831486b312fc2824315808600dc0078e69006e029c021800f008a1ddc76081c325960dc20b7c0a7008a55ca053c043006e009c00781230a8e0c54440816f06b2029a18ac0370086003c09180451be64ce20b7c043006e048c2a38881001e05bc2e785d123f2029a0b7c043006e003c09184fd008a10cc62985a5004e151c44d88810ade386418a816f266a164404885250cca1b0c0cf927501a505be00b8e5702de389a18ac7db0086009c337866d02de0244292816300e21924727843106291926021877f001d0c5618a89d682df005c0b785388adf010c01b802709fa003c09180450866314c28285852629151e01b8043001e048c0228dbd112113f602280371126222c2368043006e003c0228e3b0ff2224c6f9812326710f364b1930a83d348c486c408b82d6395a01bc037008a022c0f483cd228254f21acc0950b92140c1ac8525227d0f36573803683d3022c01b85c9008a2b9c8a0888703d214cc79041e9808a00dc0458ae70b9239ac04a812303d2346c92685250a5e531a0f4c045006e022c0f48ae7079a1724021858509fa19b47739010879b02542e4850306b2149468d41e99866022c01b826b0a06200c93a8d00811700dc2e48123008a05240f4808b10fa0f34619854710fa172402181151a023a84aa785068a8f010c324959289d337ecad9922e81170114091803703d2022c02193b518660f360228123192e07a60228037024617240a4822503d10a465c68797170d08962e481c9038a3b0468041e9808a048c01b85c902923cdc4058181a4a248c46808f2d1f72494a0a4c01709d1022e2e494a90faa0a5c20e915b18ca022c79f90e0811711a496d801b21c100de091804500860604367803700663d0c3fc8c25177a48343cc9167181900de0c080451cda00dc3ff920d035900de0218e6d0d9e06040918045192e00dc22d8291186a44c498c89972652022c708868b0b5e1e2c61b93a7119a28a459c8ef118ce0522045c08b27ce15bc1ba89d282930e5c08981e90c8205220a3c15b03fe0f3201bc0450246060464b80431cda1b3c911843b2662478c2369227161e3ccc374801729ba0f6c0a38849134e25d401b946f07e2151c112871b06460dd44114fb387f252548954e6d830239b47d987cd1f0d3ece7d98c329fdb4e2c95d4fb3830239b43ff86cf0a6654c47d1c7bb079e1dea7d0cbc7172e2d948468b2a9e2f1e2c5ee4e6d83021b3c02193b51cd9329e5d08b8929fa2dbc65388369cdb060402281231866325e7a187f908da029a367c18102460114367892588ca06b47f68d268dff325c36146cf8302048c0228465065606b47b492951a4e31b4296816b0ce1060660f8abf183a060409186ff008a341ca9e88030d9e249499c4e11871a0a946b0cf111c9d24963d28b5508b645dc12c8c3f106249c46b084bf21f11b3e693845b065605ac3678aeb04be3c5a38cc15b07991bfe60f89250086048c37f883706ea1c647088c3309f64bc47274719906e0dd46198e11064613ec736808b054a0dac38c836c9cdb11b493680171045384641b8ba306f62dc23e0cba107b632a423682a516691bfe3e086ff0302010ca914a5b9c9e1d9411992f094630c8c1c79170924b06040918045115e37cc97647c1830230823bfc89108da27a43bf92f28dff0604022846524451b3e0b5846907c9159e11987c88303307c60e818111f513de27b86ce878311a44484181824601140c08897111637ccac8418183023072045c01701161bfa16dc46d23c649b497c41818302307a152c32314b506065d1818105b642a449280450246393c2e782a525e2023451842a58646010c12f8233042e4fbc1524137847204da16dc92500862f3453e8ac9161a2ff45ef8b8b16e20b6c59b956305ff30fc12c8e0324b232e20c0c123008a06041c3837b070a0f042368b7116aa37b417f81da87830dd4448880327ce0f04191922d06da044c59043c19fba159c5914181808624940918837142628446e5896103024ce42368b8b179a0f045fe8bdf18121f045b8922d2ac1296e0898e108f832c3453e8a5b05b62d5459b856784b249621e0c03d0076420c55a41818086249402281231006224421d8b8b179a060401282ffa23e010c6f683c1026e4914115809125e245820c0c837143a233c24385671426372c6908bfd14fa2b245ef8c0916e255740c0821d06321f0415782ff29b104de1918ded04b24d2c736838f22c604dc88a82789463005c00c91b28d9f1b3c47f4925808a010c0918c9308ca0cac401888b1a4e05ac6d08c9f07d62bac8eb8861041a) (q (ReplayFast.packedGroup 6 0x36ea060ca7b018235ba693c58711f5346e2e785d10cc6094c6dd4d15978e1c0c2ed4d0197b216bc5e34cdd8da237f467188fe994f1b6c47f4c67a0ca00dc3abcc670eae2f0a64bc3fd0bbe2efc2688c0e98cf1d5c79c4c65965a2f644428b9898a72ea43408b96961f1bdc319862495f7411c61795bb10e52b9e12a919095b7146c66e83e4959f18bc4634ac390962fba149c33105252a8e9d0807094f32e145be8def171904c631785c1026232f252dc1172599280e11d807093af0ccc57d49d397fe2fec5f483f51d0e30124dec53f17ea300c33c8bd2936b220c93449a796da2fac5fc85b124b926564348867083a3c6a4bac7450f951ba603191ee8ba7305433c86c719022eea09cc39f0d8e0c8c09c8c270cfa41c45dd90e3179e32043748c1482733074191839f0d8e1d3c4d38139132a224c4508c29174a212c2e98a3713e225d22e9c877144221cc21d8b8d0fce3f2c7b4841b218104e64d38c1d06460e7c36386010c961d3c31e894f17762f3c4d686791a2e320460a88331d7629ec07580f50272174c62f8d83098610ec3d987f91a2a30a24d3c3230d8e2eec752863d179e19e464091c71829263e4208259153e04f490e497587260c8c38b804d215604146c1814d267a4a1a4a7c64b0c7a2eec5e784d10cf249fa492d1870a71247e1e7912c91f7072c386427f850209fc187824290fb380c61f845919691f6e41884c48f830c8c8b8470d8e1a00dc389477f8ac61aea382c7570e0a17723abc5b10b5e2f5a12bc257061a0a0239fcc0f184e1e5c615471b97e22ffc8558be08e0b14fc33c8bf48ddf1e5c61446e99e5e096458346498b06163c39f4011a8e603ec03680110bc220e41a745b3874a0c8c7e345a581f60eac31e91b9029d151e38b8be71fa624aa1fcc5b117ed0f1644f886910ce0f0635885e0863f39ac9c942db9af23e420e7c325069e44dc07d82cb00e106b610a8acf0f6a15643dd417988020c1c7ef848082df0de420086811369052610988311f9a1dec3fe87ab20d6006209bcb8f11922dd2091c87f1102073a053d54d245d0116451869d0789010e5ea95a7182100de02280370dde2264021800f223e0894a4d813680fb526c5c54045806e1bbc02180a7008a048c3ff853305b6221c1e0814900fa1c6c5ba4149814e011409182db171e00dc3ff92d918561bbc04b8887113a2e9c18f8a2f119e2244612843b02de380ca988b5926a63e6c2d28b748247011409180370dde029c443888b100254ea091c045006e22540a48043014e1bbc93986cf224e048c4a7807d16ea30cca3487048293011405385b31db1011605380370dde052463780a7029205e463a804507f105e60538149006e1bbc7698c75008a1d5a0a4c0a7006e227444a817905b605245c68c27174a06b418f8a291b8220dc654837b070a30cc3248b72835b309c16d8b8d07e221243ff8f851c061ef45ab8385144905260538179006e22740d6854702910f0601b86ef0b92555218fd16f0f7a3e1a0d6c78b014e05e416d831f0a8e2e240d6831916de0f043cb8c06835b029c0bc82db171200dc44e87ff035a10ec37494fd0e370f0461946e9906e263c50945478ffe380c776431f806e225418f930e87830b6c01b86ef0ffe06b499893350a6602547278f872a62296c2e8875f26a63fb218fc7ff09f90b6e29987ff006e1bbc65b92f1063e19d4a61950482f3010c01b8895113a029c37783c10d9e449c091817917c22e346138bcf182a2e9416d884907e20fe43748a250a8e1ef418c8b730e0a30ca374c37b070e2dcc1528b388a8f0fc44248a81159a2c4441b8a251cc6284c3de87430e921d2c6b88dcb18163604382869316e60cec15a854687f3006cad54179814e048c01b86ef0d9e22740bc81498f162e82091c0370dde449c36785c9024604740a44179806e1bbc053889507822274374871b0f1600dc37791270d9e1c5c0218bcb07b62f742d783f9142605e46b8831922de2dbc3de87bf0e0a301a1fcc8370f8253f20bcc1a5161229e41f88849142628746b889a5119e45bc1fc856f080a1ef43df88d911b6301c48f892d0e0a2dbc65394fd02f2080411381e304ca4f1a38dc0370dde2254367930e8e0b393c2e785d12a921d8a374d2df0d9f3d0c2358c96878300dc37785b31249048e01b86ef19f6340439a916d0a0d029e60f80a70246447c55f4123814e048c09bc0452671029e05381230782307447d8037113a2e8c09b91f5070a0bfc5aa4137971629f401b889d174630745868043179a3c3442892e90dde192c41b8a25230a284c50e92b90f7e1f146b88dcb12c6233c2028fb311b636fc49e892d026e561436794e71006089c8538890826f00dc44e8c1d008604dcab046cf9e1a2e8c5c5885125d24ce4ac28b71034a539c18c833d1b6a0ee2361cb4507122c9a324c32316ae299c59c45a5812a393c19190a925e208cc2d48fec87830f0455f456f8f8a39c21e0c3c1100600dc3778c92878300dc09186ef0ade202c1e093388adf048c053933910a200dc377846902d6227464f8e7b1586525c5518caf245a50ea053c0a7184200dc377856f2af216940918d27006e1bbc445869d25b2162495d83d31c2915be2d280370d3a048c377911f0ade005c70a91090ce232ac77445a5806e1bbc445869d038a4b4c65594968adf00dc377911f1116) (ReplayFast.packedGroup 6 0x31bc3da87b321ba01bc7ed4c6f806e1f3c3e88fdb21ba1eea4ecc8c71e0621bc12c8c3f1c06471c7e684eb0fce20c4195832f065a40c44ec9253097212fc5cc910d18de2e6c47986db1ef131be545885f26a622aa545c66d20d61cbc7ad4a07a37a545a4ecd031065a1d8c3b082370976441c5d142e190e60b8443b4995802e1be463746b3932a354c359841f10d523963e688670ec211f62af847c90470e745aa4819902a1222399c6331da917fe2368016898321ac3598f6a85db0cd45cf8b97044616bc6b38e32854705d40fc81a2827315842fb40ff89a22ca2061c87b054621da048cda713b5004620d832500220e4c7a6834e80230244449889f011e0c9420d80c312260044013813907260d341a780ff2bf201b479583e910321eb414f87af2342023423187331cf6172c260870b0b4e1642151c84b0fd22fc209cc1390186244c3ec87cd0836004404795f924960e4c032413988360c9404cc393069d004606189130122106c0088d530fae03ec0e7900f10721d7c2ff40118272030c48980110132244c15187df0ac2484c54542a398be1f4c07d918a813302444508099011e0c9420d8839069a073c025820d23421f4c15182ed0501004604880110186244c449889f011e0c9420d8f3d07d210ec0e28393069e073c88987d30ab215842e1866d224a1b1438787132882162c3bc8c23257a276cade8315966a30545fd88bb176d04e60618913083601bc1c981ce81870244449808f064a106c42f82c12386030c78e82bd21c1030e18a820d057a0234061813909633afc3b040c381fe01c41b190fa8123106c43580c3012200dc160c6a30069030e20d886910d6158c8418325003a04e47b580710962030c8c9413980d6067c87d4091883621a4435856321060c948e182c11e3a01c418a819f041a43ea047c32508360eac891834d069e009c07a80eb13b20af4038813910d2158c435408d8122023c04680168273224c44f832508360eac1a780eb01ea448c013834d0796276410682bd104601c409c8be717aa30145fb8c2911ca46846a9838a91cb39fc6088bc10b3a426209cc32508360eac1a780f5069a448c01380eb13b20af4038820d1046227c44983cb1fa604e447291a119f20a8c62f92fd0a561ecc3f38a07103210ec43d4a07a20243f24ecc325083641ca472c32508360eac1a780eb01ea23941a641398756106c192834d069e03ac07a813911cb27641198d530716208a09cc89f0756106c8918325069e0f2c07a80d50272239433b891318be2ff2472ca371de2281a09cc41b07560f2c891802711ca2fc45f08139181523961d5841b2246009c44f83cb0eae224c7e98fc3064a106c1d5834f01ea448c01386771226317c5f783ab0836448c192841b07560d3c07a88e50cee19e44898c5f17992396365832508360eac1a780eb01ea03540138e9f20a6239485a843b1b4243f6152817091cb1b2c86683cb175e23942ee50df9d0e2f72866c3cb1785414e425875710ee10ec8514e9f864a3a7c7e1ca3b1d1628dc778832508360eac1a780d5113e1c842ee923a802322845d288931756227c5ce90df00222e6c7e1867712262a2e8298393064a106c1a6834f1516468407d9073a3c23cf2829c32508360ea483993a1069e073c07980fb0fa612c40b88093038a0a8c79e40119142227c5ce889317562e9486f86a312260c94866801120a54336351891311421c9407d90529f87106c450889f173a224c5d58ba50d963f0c866936ea1c30e4c1a64fc39142224c5d5889f173a2e9486f85b717322b3c7e150df973e009c5cb8b9b0d96429c5ca50db9a2e25fc75950cd864a43064ee89db1302345c75950a78cf2425e6f7908d917e3bf2841c325083621a44358ce71aa61f640ca934d0466492a83ecdbb09821df2838c89b20cb256c6399121002d40ce3df8f449e931b2c5104ea7885621a21e6c54b0bb5074e3e690de82a7054c1dc41bb843a16f44d24157858e0c4a083cd530fb21f3420f8f4881af213c0aa81d3087e1b7408483cd037502fe18c85b702ae041c06b8203017e25621edc3191d4d0f5e86986db20f90c0e2db884b0db63ae200bc3030032005c00d802307ae1e341ed43d78032006c00b83d69fdb277c77885429fbf116c1b84fc5a2be1ab416690f09f171ab42fc4f8780d60a5c8a64f6d8c763fca79ccbd50d1630ba79bcb9516c6175438b8b291df600dc4498bb1177e51fc2a188471e67250c6d74f278c42072c8f24efb97822d8c5ca85d50e2e2ca47938035176216c433c86cb19fd1dfe795877e9a8b0c8c1d28de51a8a030612f80c09ddb0fb48054ee987560c8c4b990a3037e4a1a773c323238d198e61f850104b23f347018fb90cc60cb47968f6d2ad107ce0cd81f29db30c8c1d14ec180c606842af84bb289e01c24c4c5c509ba17f4031876692eb00dc5f8475395fa00dc58e40b39ae2348442385b12016214c2ed82b7030e153446b88c300c223dc4c489f91d8202cc072833712ea2692059c00d01661d4a760cd210b62176c2a6865789a21f2a2b9c847001a02c432b80830ae6148235fc5c11dee17ec26f86be9d43425c51d4e718b6e3ae2736c639149d39a603586be9cc70fb47404e5784be1dea713cc2f0d962fd270ad57f174538461539187228d36f67e28c2e9b6b2f645f2867d17ad35be2e787c904be))))) (q (q (q (ReplayFast.packedGroup 6 0xbd49da9105012a45a2842c867210a21a2939d0df1cf549b61938329011949a607a8391069d499e01b88950d754976434886b0fb23c6a077c0ef0119495e3ec88d48df71be437d524f89d630fa926c3ab1309492e08283d6a48b224c91bc88b1112556c913c58f0e19488e44c8633175a2f541818bc29407280c1a64ce7864a0ca488384bb011931763e68ce710ce068462e8070a4431ee4b128a2723ae0fd46ef52198fa6219c655855f03a5483601084c3220d1bee37d8016a4030ccc04651f98b16072c00b51f58736495a8f9c0211b7547be6178c0517ee36f47a291e59cea352a8f0c22d0eca179c46351b98ec21d8cb128a2711ba16243da51b3853e1d848ba88dd2271464e0438833215a0ccc26e808c94132824856428f9f9a1df46dd92ff051d463e44f9596a30b437c4195181913e219a8bac7b50b121ee27c4c7fb1f1145ae2e585c90f6a1eec2ac8536a22316143dd50df8b9a172c04650c1880246027fcc4611ff141fe33c8bf70baa2de46b0c3931ac13d3e04a809708dd3cde5e08b790796012c3348b790f4e2d746c783a904721f6414182e70625151e00785471dfb19e45fb4ecfa0fe43b258fcc0b211e2ed21e0c59507821302505c9df13ba3bc46b88c97231e402a4c7cbbb176a1e0c5db485f887648f21fac0270cee1ae40088f031126218c1fa8b6516e62dac5b48b790b621b2c4c789c687eb217c1fa8a0b0c0235ec4634a0b90be0fd41ce8bff14162fe46b3878d17f5282e3cc8bfe921326b42ee485f963e009c35c8f031126217c7a780110cee3bf48608ecf121216c479b8ba519fe2ce2484cb9b165e45ac0ef88250e46277c4ed89091a2e338443b810514153cde01386770d7200447a78f0310be2c7c77e889321823b3c2d88f3722ea343a79bcd2113ba37bc79b50c197562fdc6148b3f0a8634844ee8e391e6d3b3e3658b9b17e22cbc07090c10bc6131c79b8ecf0ec22faa860cd2113ba38e45d84ff18f1a2ec277ed5f707e93ace60a8bb7212e301a6f4cbbb1dfa302a58fcbc7004e2f1435c8f0311262f54365884b179e19dc58f89db1a2e21cc3f4832b23652c7e5e386cb1fe10fd601386b91e06218c4498f4f002219dc7e9875707ea4d546f48eb3172e2f1c5e28b1f16553ace7e9916b1d662f64598832b1b8a26b468b91c713a53ace759919317313ace1db8eb3146e3bc46e28b3922222c9a759c8f3216a10ec759923d21213ace67f8b39073a3e4c3f48b349bd31d5c5918b6b16d22d8458fc1df0e46263e19590c087eb009c35c8f0311263f4c008867707660fd45b98b6b16d22d9c5bc898f11e642d452b843b1f25263e51d8e8b138d174e5cc8b9d163e2e921fac0270eae1ae478188931fa6218c7a78677065633e48dc898f0ba60fd45cc8b9d163f2e544958ba08ba7009c35c8f0310be2fc45ff8be10ba6302c3b08833097a16aa4c7c3b3131d0fd67e983b71d660fd45eb8bd917ce2ebc42591851bd2437a1fac3f517d224ac5d843f5a3c20fd458f51e192562f0488891c38fd223ca759cfd3076e2fec5f68bdd176e306c6a5911113ba260475951b9979e3a3c8d9d1c7179544464259111146e28d451d8ef113e226047458e29191202d404186510b3615c68ae872102b215a42b8519399fe2cb28c5c8e51845343e4d38d0f1df5269e59989a7173d343e6878b73214e2da2687c4d12316343c5cd90a71749462e59c9097165d343e07081df1a1e178a8c2cdef17c145ee4598d2113ba33fc9b74c4d866231328b5cb6917362fa467f8b2ea2cf37d48bd91639bea222c7df91618e12005a747cbad178a2f1c5e187571a963a3c6dc515b96e62c8c5b58b611c722d8a868cc05175638e46144f4f804e1ae420a8f4f1142158c22792009fe72d8ca1a8b669cdf1b2c73740f18c7243442fc8ff301e202328a6d16d18f202328a3d2a728612bee57d8c18a28727c4778875724721c149de514197aa2f1c5e2923b10b544fe8bc8ee49afb0c8c1c99025012607241318de498c316c41fe85db1afa037c06c8c609a93173c6a45137853e539266ac67d19aa3d1285ec749217944c690e809313050be6a2c8c2a84bb005c12e91dd0ffa0be2793c5010c461bcc3138f270c4543468689218a25b1d8c3b0823b09be01c211fc2cb047d44ae74491e4a1ef20c487b51238ff2369c32d5121812e1fec8b5511f90a630ba500ca011041444e3658bc6a2132ecc3658bc0a20330445fc86cb17d543f63fd87fd002d114e2298016a1f71e8c5e04d578ef2557c882409ba4a61e046ab809a87430e841918259160e48b2870c77b1f9a203284cc5d11dd7173c0464eb59fae21ca6abc1cd1dd5204600b8de1102128fe4508d56905f16dc51f422b86463f1c2b0856321320e84417802104563ad441985c123e5426607985c70bf920be1918fc70ac2156404685c5098a13fc91b922c8f3b20bc3ce4fc787423f1c2108aa2a0e7057c33950538cee4d4c8238852908718dc421503197a21a045f94fc38db62fd27bccc2b1d0230b2162c49d09423dcc1624f5ba88a303a73ccbf117c22dcc59c8bff184e1b1c0ef867d108e39e239bd38d252619ca0c1c2e1030507ce0f987369e9b18ec7c54ebfa16a338c8694a3f8db628fc85a4e9f909a213c719cbab006e2e6a6d3c3cf0f75359e701866304b230fc65a81c906de14049384c6f806e) (ReplayFast.packedGroup 6 0x170486f81fd0b92030c5b98b6916d62d945b18b790806187c14083398f4e2d02061c23103f217042e490df0b5a0ce41a28c610b06269c4838649172e2cac91d911303be1c9c4ed8d170c520e7445f919d0876030a324c61f09a22e6c59780e10bbe26dc48788cf19c2427c0828b8304a225a22c1c5ad0b9217040fc823106720d1432482810b0531865ea8bf7167e1c947f690d08c9326f4630864917a931864de904718c2322c3658e271736417c5974c8b9c32322c593917b1749322e67f8daf0f122ce2630c9bd172e444c5e993591cea36ba483c3451f22269c48387a11691241e30f87a11699187e33c86cb1a1d160e2e085cb05d232ec0fc85cd0b96437caca90110efa1dec7e6861f07ba3cb219cc2310b9217040fc8b9d178e2fa460283391662038439c8c0317fe2ecc2c182810f32269a2c1c5c104622f1c59880e10b9207e45ce8be9180a0ce439c8c030b060ba45fe47398a7e45e46d74649967e2eac53b89431165100e4de904715ca2a8452a8b6116462da45b58b6516c62de45bb86cb2336277c4ee8ef11ae2318420188568b072ecc5a787a117f103fe45985db01fe2cca118c6331aca08c22adc3eb234e0f8a285c50b184d07ce324858303e5121e0df855a8463186c314836121be097c31981f90b8217242e587331c2e3f343bd90470c3e3cb421d8581248e0bdc1ee81bf1df64c341188b3916562cbc5918b210d0205e2118c3611df634f421d930d03fa32ec8dc821904621ef43e787390cee414c5148a2f1de225544678487120e2a8452a8b7316d22d945b18eb118c1241e860861116fd18a641891c68c3718cc309c8c7202107660ec86831916241a1b0c361164e4d74591436186c20df41bc8b4486c32d841c18b4086bf2c8c59f805d164907e62e080c70b92173486f85ad0c260d840fc861b0c661bd444391e30b1a0d7a30dc5ad21be17342e485c1018e184c30d836103f240fc2328c73210a1dfc140901086bf0d7c314477f8efe0bca81fc5c90b8226f42d690df0b9a031c309836103f2119463993412033277c5148fa11df907e64498899110226f40fc89df1452456c77e8fa120320a7c3da87bd10a643bc4238b9a9f432b2c9f941f99132224c35c89bd110210ec778903f08ca11b4218817503f2068c0c0904321924fcc51788cf22ae3e845bf51578bba176c07084c701fe54945994181937a2da45b2915b16ee060473a900aa193211c59788b31789410e59e88b317a540fe7788899267136165cb88b3164d2aee3c68abb1b0a49ec5da5019937a277c514915b1dfa3ec49b24efd984e2ea459e8c031c722efa77dcb97164e2d8492a8b9a9c33309c59e8b77180645ec5e94affa1be47748b543618b9a172c1b087090e0e18749e443618c3620c41b092ef06d5275e3ff8801002d0d8644585c10c26186c2e48899117e224c4de88911062275c3ff858d06c20db40828aff16e23ec45d1903f1b5d0d8641c83610c51275e2e588310a0e2bdc08e91570c51186e86f883113ae458c135861b1e52005c12f90d88c3717342e5861b0e1221fc9d949d7a1be275c4408df5a3c6140c70c49d7a1be37d48f14613913633a430995a08e4b3bf45ea43459df62eb2174c7cd05021ccc4cf82e91f7218bc2e0884110660d14107901913ae1c948dc4fb98f9a1d844cf93b5263a004486442e98f9a1d844cf84dd09b612ec9da801124410a06567873305023ee417487cd133e1d8426d84bb24413ee65678bcd159e1cccafb82b3266e003c1749344917f2e8459a8bed182a2f2c5fd9333176e12bc33c88be85d30ea43e042818502094486f904301190a0615995f7073a012c140921d05d2261c7dc808c917f22fc71c53459c2a2ff459b8bef16e219e42a18d2113ba361c39453419de24ce65e68bfd166e2fbc2a18b70895f2cd45f68bfb095e2dba8b3c89322cd4cde1598c3f2bee0964281877b00960e748985279a4f2510299ac0150ff23b4c0e6870d285a26ba842c8691e2a4212889d11317894cce5f685b117954cb65d885b117594cae5a685b116914ca65a38b4b1b722d4a817d02f170d4c662a18b2c85db2d845a28b9916f60c641765315973611045c140d381a60232987c889039a221a86ad0d517d9269e88089a7179104665c9831916f1010608c8040a5f72e2c4278bee87f30fe45ea4cf199e2190a97ccbdd0db62fb2042c08517d511f623e8866a3372dac4428b609997226c8cd45799116117e22f8016893316dc363884f0cfa15e47498a29144627c44bf8ccb21550b96913888885770cac24c82e505760f8a172c32b05ca0c4290ccd0728724862979c45b1d3250e444486f905d6005a07fc0ff16553c4e6148b8d17e22f8436d8a208e733c4c2378739012a03f2976c42d00d61f346ef8a73269a339e1938ce6874f0e9c9b352198df2005a777cde718110f162ca84c100c60f12750cea1144131ce6398c751dde005a7f7cb671fde1b4401b8b7898bb486462e52e989d64a6296fce1f0096190c45289f2a5b71b1c49549f3875208e46c78283058e27ca96cc841107a18cc45549f3847227ca4a3c9470ca94b4e7459406a57b0084b1552bb8d96423a709ce13172912c608784b101194a663f38778a52b08e46c78d5310c24d9a949cebb12d54a1e44f83c524ba10b46a9516989d60f2c5f088931142004495587790efa)) (q (ReplayFast.packedGroup 6 0x18dc08a90e4815308d405483b3130a00dc01881071156210c1074235815257dc01880a91ffe041c107cc2118123074a9583d9179906fe1ce8e6b0096034610480d11b2d04fe1ce82590412365c8f980d18586090a067c8a51af102a6054800f065e471a054c00f015203440678021001e00dc01a89111c060254049880c81a300849298c3e819f00c401b800f2572198495c87790fce159461140a9811a00dc00789e904a61dec40682eb0096481c8e340318062034463680a9019e04fc21581bf046a0ea495a83550652487a0dfd43b019f034435386a918da00c40078037006a1f643b0897d0f9220cc0678e89220a12e42d540cf8f9200dc06784b92ae24412067c7c9124a02340678674827f04fc05480d10d3a19dc018820f006e00d40df8bd51756301459f8bc116f2010c49b420f806e00c401a8b8b041e04fc068869d015200dc018803526e604ce5fe8b37179a04cc5b8420f827e2e8a0dfcba5185244d45c6413f81520344353869d18da00c401b80351aaa228469982c71af204fc1d29320827f128c24d81bf220502a606886a70d3a31b40188037006a083c0548d55114234a469982c7234a128c09f9151258d02a6068869d0cee00c401b8035020e252c6118bfd1b0e4e140548bde841f034434e8037006200d490140d181a200c4107894b073e003c01b80351062173c2e8808d04be0dbc1b58113054e16a47a7942b1142356c69642a78a0a0f749d940d190660c8c018800f1cd6083c1cf8037006a42a4499883d108203443368e891515034606885591ef9083e8548d050062003c1538037006a0d1c1078d5327fe31dc43687631066159c78a420f8062003c1a382a70696399c018800f054e0d1c1a58021097e3cc41078cba897f0a9c018800f068e0d2c0109198869702343e4867320d619b40c9912b1d12132c280889f0e190d1e018800f054e00dc01a834b05e6227c1a38f2b10da064c33886730b92173c387808d28821b049634347806e00c401a834b05e6227c15392c70062003c01b803527fe3cc441983470f9227a41298f9c869700c46b04347806e024c3878e22854f00dc018800f01a20a9c43680351aaa358478a42a78062003c01b855901a30344153892481a31624406958301263782018c037020e170c35191590442228444f80d124264494792863d271a0d1c43680311aa61f6407d89cd0d8a1c3ca208e111f4e308a018c6a30b8645640688f25271a0d1c4368559242618f425f9009069600c225fc0d1242618f48ac82210d460d1c43685c31e4a4e342ac87df059620e4a4e913312d612fc23e434781a2484c31e85c322b23c9411088a110c20ccc3b48583068e20ca2c1c6a30b864e3480480311e2a0d2e3e1952c86670674164834b085d0346351928501a2137c199819318ed0cce351928509ba170c4368d531066058c735887881a3456435192850b86274483580d10cd90b068358e890e1900c601890ff2aed041e083803725d6009c160863d066611f69ad8c1c8583041c01b92a725d60b0401385c30bee4a140b2847d118e50ea23ec4df1aa64762199c107006e4bac01385c3254e0b04008950f020e00dc97580270b864a9c043847d113e0b043178333011a20cc25f84b926064714835912a897f02342e180371e4a355c25f87368667170c01b816d066631e43e1870f0e263b1c575447d806e0b0401392f510d618f48eb9089257d041e2c189071126041c13288231079041e97d89070b0622dc083943a844b222c6f9822508d2005a083d167112600443248c4d215a0cac4f58465020e11f2483cfb1184122de2c192fb11260322324d1d51e3a1f644b740c9865611946ae88890b1e556c405918d05e20f0c1f5841f019205c22c1cac318450d1644f86b285b72ee43d38b5483f330a46178bc11dea30420d3c0c321be20c41cf81a7116e01320d3c6370b8217341cf8a5a818717042e485cd0b96437c41882310186069c5988bc717d22ecc5b580e103f22fec0fe8b4f06fa1e845fc8cbb2b2a08343be8615107621044508493091e300c1f1826f170907f61d7840283f3170411881a717fe172c55d90de834f07e40d38c230b8207e40d38bd50b5a437c2e585c903fa2fdc59f85431a4227743928bc1185216743908ef114520b6c8238e27223e3bd474987bd182246cc5c942db818607e445082e905b5069e86f85c90b82030c11881a7179e0d143f38bcd0fd22f2c2c18677137a22847ec4583978a212c88985ad26b227744c086510a3232dc8fd877a868b2f144259113068a37ac9ac43458cee26f44508fd91799069e86f85cb0b9217040fc81fd018608c40d38b2f068a19dc4de88a11fb22fba1a2c5c917622fc42ce85c10b96437c2d688b31a42277439087a7169a0ebc93d840321aa44020d3c5ad21be172c2e485c103f207f40618231068a160c0d38b390c3f1e9c59041a78d9619e442580e10a8626b44db8d211a2e25fc48789dd0ca21954a6987210e4637bc2b481a7159a2d5c1be8047025e23ac1708ff52069160e42586790d962ca42a189ad1a42345c4ee88eb14f213345dc43458cf217042e590df0b5a0ebc93d80ff135a345c20186cb0cf2212c7598b1f10e60d143f48bba8807437c621861510810d1636586790f0e3aca0fecb7316d22d945b18b790d96429c5b687a724f62d02061c23103f2) (ReplayFast.packedGroup 6 0x21cc1708769159a2ffca11822f0e4608140d58a928ed31e8c5d9868b0ebb205c390473d82ca00dc3de8b6517aa211439e875d08761da47a98a291446370468b88730fce1eec14e843b006e2f544228ea916561dcc5cb837b14491dce8ed840d03da0c4424f476982ca0fb420083e707ca2e5c14e8831081a19cc188819b093d1d7601b8bd516ca24ec20094af172d1d06a0f8a19196d1cf63de85350f5e19041f583e90e3710ec69747138ea205943e887128d1b1f34613868d18551c4e2e191bd0ce614d4360c64110651a363d18bbe8cc305941958ff9002e3dbc23181a107d61ebc83991551dd50f7e3a8816507be507c89b81a10ce2154e29991de87bf1d440b28d490c821f443e6914d0aa60234031819f0ba20f7a2bfc75102ca1f443e784170cc244dc3d7857f0cea35242e8808c8aff1d440b287cf082e44dc19290c51ede15fc00b466192a252e22bfc32525e220ca2a9d14d25e214cc33a819502da01c4291808c837b1bac2e493e50cde06f439e857f0aa63c22320c3312401126e6f38c1c858f158c24e849b03360b1c03846218c021c5c3638975255d177e52091228b07465c2b188688acb15942bbcbbb099230942b3c7a916ad159626487170c0219041d684cf0932096443e8a5323ea04f47018fcd04ae48d44064499899e159424c8c26845708ac6c74499806e2fc423881211ac6116c5c6922d09322dca2b2ccdb1839133e5dd84c9184a1e4460a44c9824200d460a8bbb21c62f3c0078bf11d4a18dc31f8be117fe13cc87486790d8e26ec6408c0b099215944509087183913268718bcf17763a9431f8bff0c6e2f8401a800f17e219e460a84f321d226ec6908e29099e132436389f1146e277c4c0897102422e942b38c291de6224c2b245678d8e19e42d8884b0106194488593ed016215c22acc117073e0134a138ee92599144636d8577216903f639d87410df203f2265c0f70d4a17e2190c5c50d6a3c743ea938f052a45d429b42ab984e211c4ba8a6a83b703e49a141af93a206ba0dac67d1cdd06be56389c50f65053601b889917e219f45ff410f811e107463d8f1d10cd023e43586b71ed500d623a81db035e00d40478cf31155023e0d78035236a18f404d81db255e043c4d689611a2e11d461488a1174a28845c6839f065601340a6810522b21c6a01ac09b03b606bc9578bff021e34844ee89ad12fe258468b8ef108ea30a45f0812116222b345e792c90092023c5b981b5184e22845d28bbb144213c45c6803517e2212c33c808305c245748138d46836b25840248a291a2e211476f868b1bfa0b846d88c450369023e0d78bff03b630a404d8be1021e26b44b08bcf00924b249578d2113ba345c778847502422b345dd84f1011e309c53588ab28463b7c6fe82e108e206d639181b51525023e04d81db035e4abc08789ad1a2e11d461488a1011e2e945108b8c835f043c778847503b6229444f8c2714d6438c9268bcf174a28a40ed8c2916e6315c20087bd20162fc401a81af171a3b447cf410f821e2dcc1d58985021e11d40ed809b17c22ffc9578321179e132c6058511184e22ac15590a08a230c845e78b7308ea076c614809b17c222840478ba5171a4ed44268441144200c466e8a3717e245a44f8810521a5132e23a84cb0136043c5ff832125922f3c0ed92af177630a45f0812109a2253c71485df17e21a34a118035114200c45c68ba5109a11045108cdd146e13ac4f887790efa012480f87fb01ca2bdc47881a50a21132e08784ca86434c045b9410f821e0ec450a8475021e2284613809b114a2ffc5f08bcf21420aac3b98c0a855711d445088a528462f3c04d81db255e2ffc5358c2717c202244dd89dd0641043e19a81db0136043c60590e3035e3adc5f08bf1179e302c5d2833517fe19e471484c7055639ec3148c4d21590aae5f8867918522f8436d884b159a2a045c68f1306323f920d7c47503b630a401a93e10766210431f88ab276a00c2087c33508ea076c614809b17c206bc5e7863d236a4f841558c27113e2ffc1cf832b009a0534082810f1cf617142ac85c317e1156642590ab07ae27c43f38a37156637f412f8ecc829b0db40a6814b267a03dc0fb42ab88ea076c4288eb7115506be3b9809b17c216bc2ea8ba5066a11d40ed8c2902422b3454085db0bbe036c2ac8c27113e2ffc957867917e200d45c6884d063255942208a2119ba28dc51a8bbb09de27c41558963009222f41e481af20e915662ea833508ea076c61488510d0222ac5f8863f006a46ac9f041db88ea15641cf81da8acb2f3c5f88c2717fe19f45888acd15023484059870483b70d9c195846504c20db4089920f03b6496c3bc4559806e2fc44498c2711322ffc33e809b17c21b1c44d8ba5171a3a9431e8bcf1b0228a45168ef113e23a2c1908e28899746a45b9405980b20cea25fc2e90061026e1cf8117013620c43ae90de81370e7c31b90291882026c1ecc80907b1026e31b8c410a0640a40e6888d196a0cb4197809a894716047e68e8906d248921ecd2530c423cb21a5c1cd0b01082610c8208868f083c71a43298f1a4faa161c62f1ca62104153c3af115509fe0188c20841f02a40188037236a231c31c804b041e387c1d488ab0487365c248922c846b09648f9827e841f02a409fd1b5118e012c317813e81a30e7406841158b92))) (q (q (ReplayFast.packedGroup 6 0x42ba08ac7cd07be006401b802301961f440f0929b002e045432185c91e621c04a499270822b2104153883a819700dc00c83df01964f7406580a5006e0f7c98980cb00461f3400c83df0fa204540f08581002e3ab4173830504ba14d490541e18a661fec6d38fcc822b132401b8115260e4c3452681b90da223ac9a393db16fa04de04483088197029401180370f9a00641ef81b90fa21ef40f380cb185e300c5e994672536078409b801683c314cc89040cb8f9a0994090803700320f7c0dc875102ee1ef4a628a29145a3bc44aa8e8b019630a46168b93180a3ce45ea95f7234a2f9c95288ab1782131c238859d0eca078410c89210aa23312065c7bd0f9a0f7c01b81b9003253143e88751051230045e395f707664694a338bd91a3622ac41981ed058a1b14a498cbb1b76023413b80e901960512162ca2913e2493c47f42898f7a1f341ef803703720064a628a2d1d16288c68b81210ea205dc1448bd116fe2f3c55895f7234a2f0c455923b175a373477c86d1229611c466742898f7a1f341ef803703720064a628a2d1d16288c67b8a2b1d9228a477881210c961d440bb8289184a2b4458a8b8f177a1a2c2ce8def19121ca436b86d5058a1fc4223882105a65232162cc4f15260924220815b26150a2634587bd0f9a0f7c01b81b9003253145168e8b14523bc4090874f2bee13248d288ab1a3611c44768833062e0a245d790cf21e62b4c7254289945a3a2c5118d1707be1d440bb859d1bde43cc39486d70daa2ad45c08ef91525079e01b8b7316f22ddc5ba8b6b16ca57dc8b9868b1fde1e245b140a5814a058e5b987a316c5029601b80190f9a20d4453802307be06e43a880a5185e300c5c88bd3261a0c6461f8e032536163400b81372b6e2cf443e81e7072a35d46e34137987e13ac12c839b1ace2f9466e843b23e9029601b80190f9a20d4453802307be06e43a887bd298a28a46e0813727b62e4c5bf8b85045e029477f8b7b06ea542c0b18b42826f1ef43e683df006e06e400c94c51452370401188eb026e0a24754829b8f462ca2144c023106a00dc3e6801911d604dc3de83df114e1d44541837506f61e8c5ca816383da058a109cfcd2261058e43e82591ace4a248ce91f5102236ea09bc7cd0f7a0f7c01b81b9003253145148dc128463aa41178b39174a21f412c8fcd253647d400b402398fa00dc00c83df0fa204dc61285150b86133473590a9004504de01b87cd00320f7c3e88751026e058c007803317a230ac6168b8f182e30049898b750b921fa434583f705f23a044f683ad0d8a10ec40490a3292649bc109808c82c7170c265863d0ad904de0b180370f9a00641ef87d10f7a003c0198bd1185630b45c78c1718024c4c5ba8b3b0b921fa434580e107ee3a044f681370d8a10ec1ba9493031f20248ce808c82c700dc3e6801907be06e43e887510f7a46f426681630512229c6158c2d171e305c9898b750fd21c5474b8a23174e345c43988750d8a10ec6cf8395031e0b12144c2890c5e3c148454289806e0a245c48c1918362dbc49a92b100ba24ec21d93d9075e4674854808c851300dc1448037037211fc2cf866082c71f441ef84cd006e1f3400c87510f9e025c14d8507063e1c3c2e187d107be13343a891bd02c519863c68b7c863f170c317831f251d167e3f4859f146a35c438a8d228b3f170c43986c502c7367c0b184379cd6023214dc1b90f7a229c6158c2d171e305c9898b750fd23a5c38a8ba714460c3468b887508760e5421b40f1899a170c56b896b0119006607880190536167c612457f86ea15fc3e08b568aff0e141c48ba51db22ce214dc0f100320a6c2b6c56d182d0a6e00c844c849f058c04641b983723e945c8415f845a093a00cc0190f56395c0af401982be1f441ef829b1f46057c3fd946900310a6e14d8304899b170c29a84dd140d057e3e8935307be42a4046916d0a6a50fc48f87fd0ef505262d78c83106d03c63e893530ea2052400e801f0ba2058c33793d101e21bac3789217001d05263e89353029202342e7916d0a6a50fc078800f1d5a0c120a4c57f0fa24d4c1ef87510f9e201c0af8e6d001e0524419866b099a1fec8fd8fcc8aff1f449a98e6b0b861724007857f0ce21eac708457f8de21bb433384cd802e477418243df87be1c4c01343df87be1d440b287d1099a4d4c37886ed002e15fc29a86411ff115fe3a092e70ce5133601b83df0ea21f3c3de868d0e2615fc6008c2d17a245cc4228a231a2e0cac362816510ee133421d866129560684707457f8e261a3401b87cd0afe0f7c36287510f9e1ef439e875d12761dcc6148a291b821e2c3d2883718362d746b193d28ebb05941f691370eba1b140b280370f7a521433093d31c1e211443b867712911d760b283ed226e00dc3de94850cc2383c33b8837142635c46568b7908022eaa39ec75102ca10ec39e83ed19211cf63e787510fa215fc1ef86c50f9a00dc453868d0e261cf43de87731452288c5168dc11a2e3a2c3b48b7316f22dac422868b0eba21ca3b9c8551ea6217479c8c468ed31f3c3a887d10afe0f7c36287cd006e229c34687130e7a05dc3de87690ee630a43c58c1a8ee721147a98a231a2e21cc3b980a5132d1dce1bd94af21211da621d86c50ee63d4c5118a2d1a2e3a2c3b44773806e20dc77f83751f262d723b4cea9108a) (ReplayFast.packedGroup 6 0x3ac046416d82da0232062c0c5011905ce2e3808c82030cbc04640cd819a023200fc01f0201040e00f810282e3007c0b8401d803a05ca2bdc01d02e1047e00e811e83fb026c77381fd0732359c0df455b825a393a137cc53173507ce8bc900a825b20c4096836f0b9a172caca85c1197505d617c9174825b437c2e68831006e0474096846506ce08448db8f4a825b04b430b90df0b82045c03288410b5a05d4a858b2516be2dfc0708d430b822dfc01b8b83022e187408e861721be1a0433c8b91170a285c0f991e31ec905d608e85cd006e05d408b861d21be17042e5883104de22448ce9383241e1ffc5b88b37063242dc5e5855d1b8e3a6449a426fa1be170422d846b245209bc59a878b167109be61a826f186d07ce44a81f31b5909be9828c3a825b185c86f85c1022e0194420861d023a04142e585cd106216b459d8bd116ea156c5c780e1006e2fcc0968ba71d32116c615919d04de0df45ac455b806e1194555855a825b0de4070803717e60fbc18c896d067a30ac4ac8d2b1b86150c2ee812d180219dc0e888950e7515765b78c1717962cd45d091f1269e2e2228ac6791ae513d604b80930e1a449a17cc7cd02ee4c6a141cc75243105de00c875102ee1f343de81e720220c7c14182f9086213d460c8bf517a62f9461795bb0db623cc51b89f10b6913d675b90471e06231c45284f5179e2f2c9118bc489eb145427a85e3167e2ca459a8303165d13d628a875709ea1a042bd885316f228a4778855c89eb2da45cd840118ae0de427a8a288af71a0436d913f22fa038452b88728a2b2d9c5eb8be70cce2cb2218c7bd0f9a1d440bb801903ce404418f828305f2226478142f9937a10c42c082f90b3e14545f68be917ae2ec42bd892a8a2b211c28a459f97a6211c5e242f9886216044de82f90ae32f2c5e28bc717861b1c74742f98862160417c85710af638245fd457b8d8e1ca22b8c57b17b910de5fa8c030d8e2f9217cc4310b0226f417c88530a290be62188581137a145451489f1086216044de92390eae28a477885dd0052176c5168e8b144625fc4f8874f0e42152c6f782f9175e2d8c5db8bb10c0e407c05a8ad3086e195436985708b0313241d64431875e356482389bd0862178c389851517a510c67e99047137a1d5c090858110a6288c68b8431179e2f547438bca8b0354fc6438afa88633f4c51485d11de22adc9404283863e40440f380190ea21f443e687bd2bee186c4de859f034e39ec1448acb145228b47788e8b050641c48a082a30e7a16c41fe84af1946150c5b98b7925762d8a151c5d3167d0a0e4de95f70b3e069c73d828914522554565804b073a1ae445f843103024f044198317065e40ec08082a30b02024c1898283043201641bc960d0bc5167e4de8b7717ea2f4c6018b3d0a8626b46908d1713ba167c8388efc8b3f389c57d45819736167c2c0476f9736278c59747698c66231a18fd011159e40448da90111c8200643e687bd063e238482381ed0e271c4c6148c1517e22eec5f08bff1d963d547a247139fa61c4c39e867d1e8a288c5168d171d161c842ce8bb71d0e2f02389cfd317d22fec5d98bd91ce2301218fc7131cf6079c00c87cd0f7a0eb47358833065e023426e876504320c7c5b58c03173a2cc45c2882906f227d4662431f8ed21ca42db86c7063e1d745df8b6316522e545be867d06f2184218fc9df13ba27c46b893890cfa0c7a3b4cbe516ce36d45d78b2d17321674480475d8d8e16746a587270cfa133239ecbf10e533fc45f64713a022171c2e291e101191c3e5b4805d17051b5643993ed262d1a363c78b408ccf038489f466193fe2f2a2f1c4c91671174e5948b3104ba42c22e8ca23145a345c745872313a5167e5cd85b1172d16067a289431b090be617c8b988aff49fc5e1456d97ba1e3c5a54551a41612f4856451598322fd46018be525b62efa22fc89b12b6221c44587ff08bd0be65cd82f9172d13ee75d8e6a899b300c5d481df167911fe19792ad011910de66a8db917610eb673c8ba4863f2b2c9e08858861331d4236899485f32e7436385d285cf08cc10b42c591320a9e445888910021bea144cacb10a509de56b8e910119079e19181e684bb2cc43658b2e83db309c6178be518322fd41818bbe83cf283480840f197e2032e5a687a7176100663e8803707be006401180cb03ce03c428a41e78196008c0f383a509f61f2472741e78046032c01b87cd0032535a065c0230646032c72785d10b9e0234119825f042e1eb43bd40cb8f9a4c6c00c8023064600dc3e683df03721f443e787bd28f6079c5098d7110a6032c07881ed27b5032e3a883df0032008ca48947b0f7a00dc3e681b90f9e1f4419181e7142635c442a83ed10a6284468b88a7071a032ca7892d7087612720f6d16f0ede2e5a0f3c83706ea15fc3d291711e8d045679c8c048197006401b8c0500460f7c3e887510f9a19dc79c85c3099a51cc07d92050ebe32fc2fc402387be1f4401185c3099a029685484368047008c01b87cd00320f7c0dc87bd014a032c08a8c2b171e30045ba8bd116760fdc18c89e30d1603844668f67174e2f8c1be8b5903c321f43314115806e1f341ef8115261a1ef43e6803707be006406581150372079c9ed8b7f16be2c9442980e114523bc445985e30b5a07820f3c0370032045447541e19cd6)) (q (ReplayFast.packedGroup 6 0x8f41b08b71126e463430ec61d106524de18b8765098e2cdc28e8bcc926b2264492492b858a3d5a492cfbf0ef9089644c8225252e1bea48fc86f11d521e69f0807d2b7e0174af04843865639ec017810122720a7c2d491df002e4a44796460b9b222dc2084c5b70dba042430540b38d0202ca37bc6f715e51b9e1c886e690131c1c8b047c98d0e3d8239cc6fb110d16162c585850cd91b9638086fd002d1b86475807c8c8b0e6c08b8c3f153e134628080f288b31b94322445788ae116400b41c38646528a0b8c171038615ea0b8d3df038605c2144c89d1b6d0826370844510ed076e200900a830b038439c407d971a2df40c288791086061404d807d03b618a40dfcee7037d076e03e902e830f0e746b3407d90862e143e48b91123e2e3403e8b9316fa076c5bf86cb030d061603e8b9316fa2e340ed8b7f030a210c5c08209170a1b446f789df13b63bc44f88d171c5223fc26884eb17162e1c3bc93b50fce37fc5c8420996fa2e3440489252b2e2c941448b911e064a1c10449259086229475b804b1fce22361ce821384b2084c701428983b62dfc5c0807d030a3c0c6818d9116f6223451493f480fb210c03e803717062df45c681db16fe06144218b85124a2e440de81870d8e2e0404d88e1164a2dec71c89dd1ae21e9c1448b42924b210c4498b8b1243363499a491f97162e0c488c5d312030064466c0a5014e1d8a3e4c1db276a2e2a148d1c71d6e0cb419182908e9b0ebc42047338112277487941db971a076c3998b4283b7210c0ed85a5a1c6125e12c8e03073a012c10941f781a218a473541db8f9206144218b91171a04ac5c28fe7075e44646af8b9316fa2e042ce90f31c06276c3f38d171bfd052e1c98323236a18f482d80f903b61d34026814b05921694741811300e2125c0fb889f25c522fe6b5862f117b22f40808e4e917b0e4c191825f06d633342e5c1c9023d06160c28b7f0b9618e44638fe6916f452433348218b860292399c7a716f91a4e4b5808c8b972e342e58b7b0d262e4445086771fb22e2a349c5cb16f606145bf83991abe06145bf8b850cfa2e0c2e1867717160294735916d0a6a26bc34942c1814a45b429a82c08d2741ac38645cb8b962df232bc7e71d69185e105823c8b9706145bf85cb08e2210c0258f8f073a272c94d8b8a8b9746d47f341858baa061438b867927b62e0c0188b8d276a27ba154c0f3238d06161548843030a2e1431987330b962e4493686811e622e0a154c843170a06142ea86771fce347c1d48e1f0c7e1cbc44f804b25be2e44746868117060d1c84c916d24da20ca0c2cb85108606145c086330e66172c5c88681170633ec421811b023a097c3bd9235171506160c28f3b16f5061645b863f007e06145c8889f107a0e74104c89f104240ba0c2cb2516be0de40258b7d0b5e210c52c8ae9154a1a0434a8693170600dc5c985d3041228a40c28f97055251d446f8db100f627dc4d686571b110aa601b8b931f2e1ef41548b8b245e0292104cb5f1086255444682090c2d22de5be8ed517221a043498b83006e2e4c6b28eb71daa2dec5c885af16be00fc52c8ae9154a2c941bc8841073a22345c68a29030a01ec64794748dc71b8c6d4488d96be3bc44aa8d890c2e131c10c87651c6d210e4218b8c83b318dc0ec48798c66231c7c741878cf237bc4ef89dd1de235c44c0818690bb19e496d485989ba199a421cb7d0f1a2e22374c67d0d8e38f48764595811e1ba42ca47c991421f22144d3f3051237e411c8e9a90534c04007482198ba2e2a260c5c32866199a184c7e71c050a4602580d084eb07c41cb84a0807f06f401f822186124bea0decb91037200dc565403f807e0a9c5c9403f9bce00fc7eb869d037a21b41108b5f04ea47f45c342759fae1a7401f918110522e3a110c3351e2a20820dec03f1f523f5a01fcde70faa3c6c3e68b87104e2dec1538b931fae0a445c7889f231e08842608275164a06f45bf83ed16be0de45c0803f0a390a463e682909043443c7eb869d109a46045c794ad16be21bc97588a316f60dec410829090531e5c5c648218d3a267c6ef821907da0b5a40bc84d102d2036351880c902f2e34408c7a316f92036961950c90131e645c34573a4da0d4a2a6c52b220d061e52c85b10cf217744238857030e176c429854d15d20adc46b808189ce36fc32884a90b62211c32a86510ae605640408520900f116c9fb47c993422e2a2f6c5ed046604023e1c0d501a51eb62228f228daf1fc4221887483571b5c0d5872283ab1b5c0ea479d90fa45da059cd2101660ff2184c03725d50a9e44a8309054d1df637d888a8ee71d44896450d8a1a176a39dc89311111cde08088328ab3300c2ce8c26877721141dd42ed86c20bb20ecc09b0ab1032601b80c881bf037c0ec47058baa1c122a8c1010aa11ca601088108e2721bc8a346b9806e27ea333c0f3106514a62e18a0682f30ddc0bc41c7838e14a22efc7f90bbd186e41887368c2f0de486045d38b9235ba265c5c91a350c9e0b38f8c85cf0c9c173432f8b86132a190c32f0641174619192688b97172c79345cd8b863c422e3ce450c8117161958ff88b6b20d43ce459f8ff21eca197d589213105ce8158030820317140b940f3865a0402046c0f3011905860b0808c82cf059c046411b82360232074c0e9011903b6076808c81d7) (q (ReplayFast.packedGroup 6 0x2ff404090e3026210145dc413182623072202d5f70ac9020660e8b3705b6133c01b82251f5e02045fe8405174638e45dc440585b62384267408185b6133c11280371f5e1f9c4ee8d710102332c409935100f9020660e82db099e08945fe803717de27746b890331812279c4678b371f5e041c5d18e1510f62dc44a7881501023c3440c8a3306ea1f045aa4081983a0b6c267822517fa00dc7d787ed13be27c44ee8d7117de2e8c083887b16e2253c3e387c513023bc45868a7d0fd60edc4a88bdf10422f342d8840507fa176c63488d70d9a02024a8c325006e2fbc855839308ca415a4a7c10710a521ee7d78dae90430c944944813874a35623d6cbcf0cf256c23c8d5cf1e910b6e16d8c1c8f0b1eb4671917e8c3718e46b542dba64e1f9c70182da8ad319e46f44565979a2fbc42e8bde8a2719f465686cb0f11139e31c8a3889af2e6c33e8ba8899f504460d426984d20e4c5b943d9a2b2170c1ec86770d321a8c8de8667184e00dc61485c31d2214d4a6183230fce3eb474086c5255e43e465e43d98b8639ac26488211d2245b429a93ff135e41ac30d928f1cda1c321afc00f030e060e16d8c1c801b0034078417d8f4e2d32006c851208e0f64197862f0c6618dc006817d167e097459c8b2b1bde277c4ee8ef11ae20ff442b80d507da02640d38e7b06bd05f631786370c660cbc1ec800d0aca2144823817d18522f3c36581831de20ff41ad80d501320fb48058a2d1d16144a0c1c9df145228dc42b8853056e060a0bec62f0c6e18cc19783d9001a1594428904702fa1e9c5ae417d8b3a1b2c42d89df13ba3bc46b8898110ae214c81982b70f8a05f43d3932a82fb0fb401686550ca205f425484cf15ea135a267c54307fa035404c8338801b21448238bbb17822d1c9968bad1652003426789df13ba3bc46b8854307fa215c5b1828981aa0a22267c4e71de2150c1fe8b6301aa02641f6900b144625fc3cd84ce89cf27245149033099d003642890470aca2ab45dd910914c22bc45e0932d175a2ca42ed89ad1a423bc468b897f13ba28a476f80830ca21c840ea885710a615bc2b48813056e235c43d8dbf09ce41dc290800d02b115962b28bcf0aef1e9c5a4456590a2411c2d885db135a34847788d1713ba28a4151885710a60adc0c1895716b9060e0ea86cb1bde2b345408182899f1b2c328885b1bde152c25485692071122e2e4802712010f663198bff0c0235ec3d38b4e865f18cc3178637065e14fc013807d292223aa197c53f0b9206fc17e428987da02620dfc187037d02ae1ce8629107a0964455825705824382022c045218a19bc3398587002d01160b58ca0800713246128397008a2f8424581172136162c22b81c321460f641968c15000602ac14490ad0f0a302a144c48b2136162c22b8397214603cc19683d9022e47fc2f7926b101e3edc60e404589920e5c1448bf1006e30a42bb804517fe1594267825910fa0dc46ca810501e626c42b3832f09ba354c3b040458aee0a245f880371852170c2648397008a1a642b381050992309427289b1182a3db40798a9e8acf0aac5dd8c250f22305461f84eb0c1e27c451b8499861221ca144cbbb099230942b384c9184a16dc2728c150c9625644a78a29146e12645ff863b051112662648c250b6e139460a894f146e126461484d9861223ca144c3231ac60a2433b86ad274e309a144c1f101e620c46b18259072e25442fc84d9097203dc0388781061e1f9c1448eb518511bce0958c250c762f8469d86f292b316dc4a78a3709ca305412c9177232210ec85a8c2892a320c42fb494f93e2181c2758c3f25551bce08b86f7213617bc37980168efb227488d877c9133456401345fba0122b6a134c5e300fa2e942fd822517fe10041ba8bf119ca19f41ce8a2f0c222d5c46782688bf701f4614839d00b90d5649a85f883cb0d4411d81e50bf60d3c26e926c86a30d4444c835492931b1c3688e3285bf039c00582de88e711cc013409986460262464c78106e6200c2ff4899931249b240ec81d0beb3c7421585f4903b17b440e8d5301f610b42fe875f09ba15ca40ec8c911322072464c5ed0bfa226626f94ac8beb1adc78e8d53047617d41a9926d0d5f13743b345f59e3a08ec35b8d530bea1d9a355c3250c4f17b4419450b8d8e419c85544078cfa101a271c8eb004e01f21adcbf10bc6150c5b941318f1e2d52034c5c11d6e18cc44c8e5302621cb435586af197a47dc0348a630bf504c631988c7224a0d6c25c87711d6e2264271806d06024ec409885c1161e48ac72980c5138a274475e88a506c21704587877101aa229444f8a4906e610ec2308cb505de142c03e87b71f3e23221adc5c10c66189c1ad8840926f1e0c5714935818a20ca44cc6331ad51cc60c881708e571a1c46d4487812a121a37cc7bf22dd08961128d4e88cf222444384670df513ee930930f1e02005a112c4fb044a2264235846d0df637cc00b44fb91324ada162c6811b010896319863f11320b1427d82251112222caad86fb0df20bc41958cc1231913ee16286390c7e226401b807d09f61cac398492b9e062d4a398cf0317de2f3459b8b7116aa0df44b6472b9132364227dc2c5184224ac49a82c50c6618e431f88990e76222c37d86f90e561cc417582f510d6219c16683ed11161cecaad80371bca3a5417984fb1e06) (ReplayFast.packedGroup 6 0x2ffc33d8bf085870a141088ecd078d04366e58d7110820dd438a810d198904d616281350c72231c02e4135858a35c442483f7076e04d43a793a525ca2ffc67283d917e10aa603f815a826b35c442887150f7a21241fb8857058a04d41db82a9173a2e7c26b88cd17450aa66b8884907ee214443788570e2a153c3de82c50baa02846e58319055213045fd8a7117f22ffc647800517660b0c3b18bd904320d040c483030d2d1306154960107ee0edc6b88ce51092215c33b87150f7a0b146e583f706321cf42e1879d06fb21642fe42a99ae221241fb88570cee1c543de82c5076e0aa4672837d17d61304972437d87ee214443783b71ae2339442488570cee1c543de82c51b960cd43b18cf30432012c73e83751abe0df45f880ab27c10df616283f71b9635c4428886f0e2a1ef43b182191cfa0dd46af884106320d04014884910ae1a441db8ce50cee153c2ea80a112c6323c34788c3127a23dc16f837d0f263ebc0558b548f271d8426e8dbb0bce09644808b4c855335c438a87bd1b960fdc5fc87630ec233cc10c84dd166239f41be82a9169d0b166b883b7058a1e4c3f8900117f21c545fe87bd26451fc61628d71274a2144a118e928f270b146b88bc70f264e945e747939ae221241fb87150f7a0edc5e487610ec6589c99242c59e7604d46b882c5274a2e92162cd71076e2e7c38a87bd26462e8a056c1351b9635c41fb8319058a2f145cd8793114a3ffc59780ad1e062d323c9c851090b26f474942c5826a35c442483f7066a0edc1628b9710de214442b9347019e26f2162cd7107ee402a09acd71188a258c22092cf02fe3e5c2a7948d06321e4c0508dcb10920fdc09a80290162237c46d88d7125e251447a8dbf090a22e462c87f11cfa0de407382c50bae056c03f82ad13491fc60ff87f1044d22e65e78a6f0bc51fc6622817f08820cd41db826527c23e6c093897700fe1fc468b815b0c9a368a242cd711f2e31142a7896308824b3c0bf83190f2602841fb88491b96523409a802911b623d446f892f11ae02c406a86770baa3bdc0738379198a07fc0048377844e01543df8acd12ba2f8209ac33d06820ddc1bc802b03fe178c46f8c5913d502866e58d7110920fdc18c809f014204d457a8735162a22e4576897d1f2e110462287bd090a19dc588897718b2345c582879d122925f658e8753044a19ec58049159dee2be46fe90b5160239b457e48b98e6a2c5409a8af51ae221241fb83b702562c04672871510ae2bf43de867709822c323cec0d521660d02252c7bd09491cd658887a315e112966e590b3198904d66b88e931b961a2c3408b010ea604d458a84a501c22b7431f91ab00b912961fb8319067a0dd4252898515b912961fb831906fa29bc57080cf15d904d63408afd0d162c041fb83191b8e2b7409a85af206e2be209ac73506320fdc3408d710e2a1ef433b8dcb1a4221244d284a501b60d0410c8755026a2c12252c849063226946b8871515fa01d4039804f12c6129448a894102b60ab49ca44a590920c644d28ae10f7a2a4452280511b9624b402a8dcf15da129445c874b161a2c24a1980f30f391296252874901e61e7458440558eaa015239ac68100121d4a364c037157112ae255907a8d73228c4d044d589aa262c27c45f1859200dc33442c98cee00dc1648c2f0d721d6c78188c70e6a308c00c8d8f0ec217c4364402f805e005a364c03717aa1d8c10c8b790ec2009c263807d02320fdc4a88a291de225549528e212bee2cfa35cc03713d90b2663687d912fa00dc34e87631d3a495c16493070d72308a19bc3371dc1165e2cb86c90e411736191838d0b9a20ca503c42506464b024ffd0fb185127ee3b0910d0fc127b64f68bc093df00643b146cd81f6354a28ac6cd0a2927b661687a3185127ae497822693d31bbc61649e3862e31fa4ead51310cd274e8238dbd10ae30ba31ad09903420674839853501a5098608b83731e5a098431a80168def503c9f8836c8c6b18d486f86f692a325445c949cd80422082466c5c3119927260538666936f08b411b8071049e520a2c2c3950bde0db437284570b0a18aa4d7c9d5180d0216042878325f1269e3c187bf251a32b24c4d60522022624365878317d9265e8238027037126564798bde93132fc43658bfe92eb00648f3896a92df3ddc5e1459b94763a2c51b89f11de238a46cc859b016a32246ce8fe492d7426441942db88c6005a0fcd3b5184502266338bd517ce2f046028c2918463414617811505b607e404485478a8e2f52044c08913ba37bc7e98911804e244216dc2db1f49151e2a38c1a92d3131c4acce2d051d079607c81e492af00344204289a0160a241fe49519d262de20f9cbd5004e03840f98bf6903339ec1958e9102020a7c41091751031253e0e2857a917731c489b4823914a23aa410c7b50f72162429b4819995e1fae1f1846308c2005a16dc027208d020604087e705b61fac610481597ea300c4f889df0f4e352c5ad91b51379204e07580d28fdb2ebc59688bb17311e3e3c78bb88fd738ec39d889308d6073441e801706ba47323c7c7e70102380c5aa87a7183915961d88266899f2e8c5dc8bfd1c722cda16dc2db184510166908ef113ba28a44298efc82633c044044081983a0b6c2678c1301023084449883d0f1e208a040cc1305b630742678037044a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e4318863b255e000a092c831020208b4161929e80ab054c08680a112c6372c6b8884907ee0c6438a8857191e153c0f585d504de192c34380551cfa0d0401480d511b2230c46f88f7128a0b7c1c0812515a230b47e8845d177a2f8c2db807b0eb23afa02ac26f12c635c41fb810d02a6212464788570e2a153c05086870056237c4a282d90c9e24bc18c8335076e269402a82650f4a4c4a137c1eb0baa35c442483f702a6215c38a854f191e02846e5833504de0aa4015828304ca0dfc4758dd30e2e1a5a141c26f055235c438a87bf10920fdc42b8c8f12c6111a137cd71021a1c543de87bf10920fdc42b867703d617542a78c8f0142258c6e58319150a2fcc60f8c0d28661d8c3ce8219218e0d040c488c311be1a5c47b89450e2e0b7c090864701e63cc20f5cd710142043421f8a8502a62f447d9893d1b7e21247158c2d03d60fdc42b871512c6372c18c8009055a0d042eb80db04de269414183c8887f07ac6b881530e2a1efc4248c8f07ee215c4b182a9087e2f540048447855a05fc9ca82d903fe3fdc4a042ad805635c438a87bf10920fdc42b854f191e02844b183191186237c3f88917125e25144d2822705b202f4156443f855200ac6b887150f7e21241fb88570a9e323c05089631b960c647158fb311be36fc49e892f05b209bc19e837f044e002c156c1ff279509be6b888491c560fdc42b871512c60c642eb80db134a056c0d8826e855335c442483f702a6215c33b87150a9e1ef464780a112c6372c18c8e7d06820dd41bf83810052062472188c311be236c48b88f7128a0b7c2eb80db134a09bc21d828315b2308c5fb943301e63cbc8408c1a8507111c22482ad0e3109bea4692cf05520ab20f5cd7110920fdc086815310ae1c542a78c8f0142258c6e583190c96402c343903117aa299455888c311be236c47b8945001205a473e834107020b7a0b4cd7110920fdc42b86870e2a153c0508963063205a43a24153821a02844b18dcb1ae221241fb885106320cd41db803705061c5442b854f03d61ce46758cc5067a374c15a88c311be245c47b892f128a054c13782d902a202c421f815b2016193c53f8ab1134a04843a580551786099485d87491f9e157221fc07f087e049e093948c83772fc48058bce82a7372c18c8d7102a60a0c0f5873919d621241fb88571ba6028438a854f198a0ad403089f911b61c5c2ea86970ee22b345d281bb0f951dc66b8884907ee0a0c42b8dcb03d61ce46e980a1063233ac38a854f198a0ad446f894512c61dc416cc84907ee0c641e4939505b2049a3b8c8491ae20a0c38a8dcb02a607ac39c8cc5056a0fdc42b8dd3063233ac2a780a10baa1c5c34b864f134a0fdc6e58d71050607ac39c88490e2a331415a88571ba60c64675854f0142237c49787a500a91d2e1fb8dcb1ae20a0c0f587390406212442b8dd30e2a153c050831919d6331415a88df128a24bc4b185b7106e26945088055040225841dc8dd10c9a403485d473986f612965d287a3172907ae0f584a508761ce2252cd71021a1c5461287bf094a303239cc10d05062e9c6b8884907ee215c01b8bf30d0e1c542a780a1150a309464788df128a230c47b900b206219dc4b18dcb06320dd468c837916760b7c27683410e721d163f889a483d735c40868283006e1c5461287bf181a307c5d387bd02a6258ca4692cf050a05443da87b90ffe200446e80171e820de40f58b3a88bb19dc3b89030850711740a9889d021a0a0c60f44ad913a1fe4256445d82a6227490c8dcb07ee0c644248d7102a611746628ceb006e02844b18745183a2fbc564871510ae323c2a78dd311b605a45dc89a50f521fc23a2c153113a31d222ec89d06ea0dfc1c08e432aae1bec22e830d094207c4631473982a61c5c01b810d0e7235c442483f710ae1c542a780a112c6372c18c837b1b9e33ac6e982b50d2e236c2db8ab502d11ce65f985b717c519ee3a18bda89832b445428c50895b222422e873882d3193c2de81ff2729054e1fb8d711092215c38a8dcb02a6331410c8037095a3a6c739415387ee0edc6b8816919ca29c455e884910ae1a1c01b810d1fa221444de86770e2a153c050896306320dd41bf837b0702390c5ce8b3105fe116c2768bfb17fe36d485e87c70b6e237c4d289450e96054a0b4c0371ae221241fb8857021a3f440b4837f0702390c59782ff17da1e2c5f841699ae2212401b8be91ec629b442883f710ae26f42568e730baa1c542a787bd0142258c6e58319198a0cf415a88df11b6235c4a288f51b7e2fbc16f82031e82137c26e8169104112b601b84c08377372c42483f706320dec6e784ad037513066b883f7076e1c543df84c0858b1d144d2410d840e04346b887150f26089416287bf17f219ec5f5428b85161f1c60547f1856a48cc02a44858f2604d46b883f7090a2fdc8058bd4890b1e4c6b88851044a12123c9c037040f043409a8c111ae24e94614410d826a04343f88037040e308c00781770f25081e3f88037026a04344e7832f1b960fdc4288319040e18e431e804b006e1d6c2f880aa840f1d6c5ea81150c7e033c103434b9d120d2a3f8c10d026a35c41fb88510fe22fdc4e9900b0c722f523f8c10d1ae221241fb8851044a1c5442b87bd137a1e4e3b0868f89ba179c33344d7911239343ff88fa89832ffc6728bf0858b) (ReplayFast.packedGroup 6 0x4545708197163221140518af902322b940ad8b01013e10ec916415b8e6a2c5408a8ae102322b945888d1f014601dc03a807300a6013c028863f0c724b7c0dd4119822a2b8439a8b15073a231c12c883d023218fc452804b1c4a07cc90e41198e6a2c5408a8ae1118e028c57c8189032e2c64422886f1602046404f89dd087604d491e8ae8814704545708735162a028c3b48b00814704545708735162a028c0fe8aec8147065c08a8ae10e6a2c5446384710e2e2c640c4886f0e6a2c5408a8ae10c6e18bc56e8af51c5e41a4572409f813e028c0ad8f811bf9065e39a8b15032e24cc0fc81eb15e907e608a8ae10e6a2c548da804b042507ce1758e0283d704545708735162a065c49f8b01013e028c0f58af902b616bc39389df13e2335a0f5c11515c21cd458a8b1100ee01d40398053009e014414081bb94ea1e645784197822a2b8439a839d1629062658e8189022a380c570418980ee01d40398053009e01443fc8c6882ff17d42fe84df09ba17842b94169800e34d20b0c16100e1056e36386d10ea5054e11c8a06828f0cac8e541278f1a2bc2092c5c10c7a426c4b981c1032d04665808b1d2772534c368832f15f104563888b1081bb3dcc0b840c397e23d645f040a1a91e034a044c2c90cd101fe00589e880bf002c4f640438dde3042014c53528664dac9a9400b80161d6c014804300fe02241ce88a525b2017c5bc8d1f249a4b7a02fc00b00be3adc59f405f801602244528bab008601fc6178401066a00a43ad839d25b22f9c5ea80e106f207cc5c9811900bd0226781875a80ff002c44f918a8087002c3ad82911d8500a63ad8e410017002c463875a80171d6c1ce84b70eb6308c94d800b0c7a00a4015c04b139500a63ad84b7001600a45bc822b0cd100a625b875b075e002c31e804b0c5e0cd411a8029096e002c611875b18520ebc4998bc10baa34fc317802b0ec21d8c26e82731b7500ae3de801923dd00a625b800b0eb60ebc31e804b1b2d002e014800b0c6e0222005c0290eb60acc025875b00520ebc6178669001620f48308b7880532f54602875b175600ac5bc80290752277c4ee8ef11ae201fc3218043185e265c08a8d8110ae2e4c1f68325004e39fc5fb83f91415010e5ea875b0502010c83f8c2917aa3cdc2ed800f07f101fe0158b79178201fc602402b805618dc05089df17ce2f045ea8c050eb612dc6148c230b3a39545fb85f1017b132c16040a197aa30143ad8ef10cd2002c61781f91846009c3e68725228a49fa015cbab17aa30143ad8643005627743348d71050229da014cbc1180a2de403f8029167d01fe191875b0c6e30a48e3854680532de4602875b1dce00a2015cb3f178230143ad8335018606fc014c00f0e4a4342005c851022a2f5419a839d0016099c0d38d67167e003c07083f90bba3bc45148e7b12a1002e78180891155001e0a98055185235c4424800704ca00a4715800a800f02f46b8884907ee037442b8dcb066a3f740028169000d00a605e8d7110920fdc06e88570cee1c543de802912c6372c18c83b704ca002c348817f1ba61a1c1e4939506ea0e041bd8b9b087607fc5938b9715522e7431d84ed173206ec0f59378801735c406e871510920fdc42b854f00520ad401580a112c60c6446187f1122e2694093844908822aa4092807f0016051a093cd7110920fdc42b802912c6523496781ff024d02f66b8810d01ba1c5442483f710ae153c01482b500560154050896306322e9c220948d259e07fc0bf88df13ee02f44d281278c9e01fa05ec2b5225101fe0148d710e2a0ad442483f710ae153c050802b11be2514461891712c60c641dc80bd02b601fc0d8812681bb35c438a884907ee215c2a780dd005200ac02a80a106322b34004812517e206245ff82030baa38ac3f889a5206e4b22101c05517fe2fc456683b702a60cd4ae08d710e2a21241fb88570a9e00a415a87bd005602844b18dcb06322f3c34b863b02fe4e5437981ff0376302c0f5c79d149d06ee15a802b12c621243aa83b9134a25142dd85b91181062602a8009159a04945f88851076e054c19a95c11ae21c5442483f710ae153c33b8029056a1ef406e802b01420c6438b8f632846236c46b85c3125a06243a7821d25ca0ddca1980f3022e16120c4c7bd04321d8c60540dd80aa04346e583f7063230945668b39001204941c08dc7040635c438a884907ee215c2a78029056a00ac02a80a112c6372c18c838101ba230c46f869714be245c4a28ea9043a0ee4508815b1a2e3732003cdd310920c640508029005635c41fb88570e2a153c3f889a5056a237c4a2871712c6372c19e85d70d2e04943278007077105a60148d710e2a0ad442483f710ae153c01580550142372c54d837f1ba6297a092c0291ae21c5415a884907ee215c2a7802b014205a439540299b960c641fb8341005239f402a810d0142258c6b88849184a2b3438a88570702153c0c4812518160a2c46188df11ae23dc4a282df0bae036c162412580aa0fdc6e58e7d021a30941c08b391b9e2e9418c83411ae221240a9885110ae19dc1db83352b8203541ba8963024a508c4af8be107ee35c4086815310a201540dd83b7066a570438a87bd0ec608b484c8761184a30a498e81eb0ace13940828c150bde096448090e083d735c442483f710ae19dc7034125824a)) (q (ReplayFast.packedGroup 6 0x2a34924807d10be2d32307c6010be6125c005889317ea0cd45f8822517d21a2c6d78a291de2408c7148b2f098e2ec430782ff12b1125e24b80f08c6b139473d460989ca199a24bc4710c122da424b8621809627ca24bc60916d2347c24b886f08e217cc31f88aa8c1318245e2849717ea21bc8238621235657dc31f8bd70eae2fa44de8fd31b5e288c68b8db105c23362310c609178a2ec424b8bf508e229b4597804b073a2fc4143807d19f2272c307c78d17d9182624b8bf510de411c23891b5165e0e744638a311abe18e45b48bd717d2100482c843b262a46742ffc32b0e6d125e2ff8bed10de11c40788497076646ac8da8e03187e0964301858d027a44c2301d1c71c0630fc12c832b0b1a0dc49da83dc892f11c424b45ff9fe22fc22f9cf0301e117c66ae85f089af41c44ad822508b6135a2f8cc75110e0cb444545d7a08e11940cb45cb8fb61902188c09701261c320cdcc1f112e21ac4348f6b0faa066c22d849d093e31d41ca83108b7b3b4c00a84552a5e161c2c585de8b77067c216834e87e70fcc26f8fc688df30645fd8b3516a64b745d0432d88de1ffc22341bd865a06f2046c08d1afa3d7a2dcc325053e1cda2cdc4471102220c2c840f98c7a0eac07c4585959e5032276c4ed0a4111be9d4846e8ae706c432a423f847e0d4a2b3c5c11c9d15860378e68877b1fe47db41e588ca0ef464f40f981f2079488b81008abb1fec3dd454f8c422f822a3c3c7050a1ee229cc4e524ed14ae2128d2488671c3421980168a3728043934517a1ce2d12283c9371b4a2d5a276c99d0551139608085c104be41f2260c501200d12de8da804b20c235e222ecbaf0f4e2f82224c0771841094e12991f286a308e468f83a9187217cc1a8444788d617fa21fd6250ecd0cce1998766886b1f9c3da840b8f1e307a1ffc7e71c064c9a1a4c097072a115c49c408b8692022c2e1891b0a6a41ac8de829726d60b345284349811600840b580930656118c5754327852e512a0a1c16b0126146c1f28aeb0c6a10e2045c16b0116520c32084630a35022e04586410b8607340e5865f07fe41aa045c5c30c82025404581cd0cbe41ac29c806d02d60fac19382111ede170c0b592850bfa072c0e6814306920dc20a1c5c302d64a142fb85fd03960734180814306e10ffe0b583e50a3614b4a0f863500e10fe684c816d0ce50eee6008be325461b1c01b8bf283bb0ffc0ee43b99ea22f2a1d8c6b51e3a34cc3ec8868870719ec5ee4085a08e3ae422586db010a2fc2027c04f09810dfe0278a5e807300e42cd40b38072013c05940578072013c02b42d1809e0b421bbc03920810a1e01c804f050d0d0602780390dbd0cbe027840a85c700e40278daa85bf00e42de42d9809e331a162c04f0c050b0e027803920ed0ad601c83ba855b00e445842a98072013c627428b8072013c4734283809e00e447142738072013c1714061809e0182137c04f11b1099e02788d684cb00e47f2424f973a25245cc42138fce398a101c4f312e104365a08b45021a06da0dec36f0b960daa0cbc197037904be93680eb069d04565e286c7178d009641a80250f3d00f65f88681179d00e65568acd00721e8c568403b88b61df201ccaad025e2b641378ab500721b4455e81150c7200ec5664039959a045401c8abd0c7200ee463824e807300f41378ab5025e2b6401d860f13e228dc4df8999159a080c56280390b3a145c3cc87a71592131c5608a9d0ec2014c70180190cad04be566811504de2ad401c803b007a00dc1128ab9157a16dc1098609137e270c4cc890f0f321e9c5608a9d04ce46d488c8aa115322aa41bc9044822b09940978a99022a2aa41d88fff159a2af42ce8272822b2b340978a99022a3adc55e4115825e2a64137847108ea2ad45588039007a1c5c2ce82830a2e131c3b0811511561f345644115807a09bc55a8ab10b3a00e40978a9908ea0a0c28b84c70ec21ef438b85af006e224c55c89bd022a084c47442838076264c4cc896113c2012472a86c915b109ce558826f156a24cc6ac8ad5132e2b6434587328283277439040a387562104498924d14ce27cc61c8d8f04724a541928141263a15848a880a31156448c3f0412f84de0484025812f06ea0994420883d0c862294554838306f22a744f98aa084cb09cc560412f84ca2aa40908ab104de2ad40978aa1074a405c75542658242012c1378ab5156211c41398ac1025e2a844f98264825f16bc01c803b01c204bc48289611ba109ce3cc8acc84df2b34556826f0f322b02137c203158a061c3b68a9c84cf00e401e8acd0f4e167454e90550a2d0996566824f8f4e2a7211acc71053e10d2115c58b136a141a10ec3a90ab5084e36d86c70016089455e4203959a1e3455641f989523f8a0f9cbc30cf22f620f5d099049e034a0ddc32304b248b41c78b06832f2b2c4278bf482bb11a41f1829707ca05740388f6f1e86317c4348893032e157c0c4419782ba53fa0c5cfef16d506263b08c3282cf0a7c14b816702ba14ac038415b9f862f92093c7792a8e0d6455741199db632b208ac1210bc62f9421b8bbf102a181a051c765097232ea04fd033176901de3fc8e0280eb10ec7a1407380de0f3a029c32b238d01460278f59137634846b8900b1dca15bc0c5901c809f2c44039807500a201dc0278053013e049c523409f8312) (ReplayFast.packedGroup 6 0x167401b91b50096133416a84370a360bec71242d58202089401b84c10c5e24d435f41c3844a00dca338253236a18bc18086be814f35e44754023804616ca04ac0871411008e0d786c508be3f4c00580230b860b5400c89ef092e029cb12883300fa14b493689b711d5008e36281af08be3f4c01380950386008c99141c3835e1b1422f800b1fa6009c04a82fd10a209742a780a58c52029204ac6c5035e117c7e9802710a20e94274926d12ea0d3421184210a5a1574711809526be070a2aec6c5035e117c7e9885109d249b44ba834d084214b417e896b10660e9401384d31f0a58943dc90f71e1e4772274c02704ba35248b680191a121d8216ac86f1fa6170c4198323253a0b54274813f0a9f247c03e44e990de153a16ac86f1fa61b1401382d50b860a5c274854fa5621e0c95744e98d8214d42ae830528b90d360d788510d8a16cc17e8027074a0974936834d106625ac105907c84bb13a48b6424f8ff23d0c3bc8f711fb61ecc52087bb23a6324c86e41af835e012412786c7022a0272127c5b3022a06bc7e98499049e1fe42b6424f90a206bc6da8fd30932045412e8049108e093c3628891087605e40c58609035e3f4c24c824f022a0974024884710a236d42d986c5112210ec0bc818b17b2153c80a8a1f165a03e49498c9318de1de40f3454f835e045412e84990f363fa224cc54f17fd04560d78fd3093217c47f48115031608e431e4115835e3f4c024857f0d8e2ffc53886d90dba17c47f48847049e18fc4b28a2910f6076c6478daf022a1934342868703b2099c03e8283087a4b3a31fcef1035e3f4c2bf84990be23fa4463863f0b65193e0c981708c7f10c43b084c70d1e14fc71481148aff12640d785f11fd201244238fd3049e21446da85b30862363c3b0818b098e36bc5148ef1118e1a3c2bf463d8b66183e21887628be717cc04c460987da0fc404c807d0be7119464f87311b0517c624c832d035e01242f886c729ed17c624c89a88baf0d441d94499835e3f4c03b85b2886b0e748f58259118e272c025813d1c0622041b84433a676003a0d7c037035e214445543bf8b8a005a196cbfb0b8e2f7212ecb4f0b8e2d2a0d7c6c50b660cb40d78ed31fa506be2d981af0b8e153c219807d0932093c01b800b086a4a7422083f1109220f41ba83bf04ba2cb48d28b4a865b16cc0d785c708660cb47e9844b08d2003a196c5b30d8a17c20d7c4330d8a06bc005888b110e3b4c400832c835f10cc4378fd3035e10d600c87610bae1d8a0d7c43310de3f4c24c824f00fa214474b87e713661dec0d7916f144633dc22083f1106a10d42f9825f213117ce4378fd30d8a424c2f9443589a637ec1e784348be721241e48317106514a629691fa835f11a409381af00de14b4294446980322332219c8990d8a3f4c445888708d210cc3ff85b397fa171c5ef44998d8a1ef42d98bff0f7e2ff45fc87630ec212642ebc5d70d8a17ca2d9c7bd0d8a153c3df85c717be2f6c2d987630ec2175c2f9cfd3110e58943ff88dc8baf2334b1345c78da21b1c0058037009116ce3628bdf0933125c7e9888b110e11a43ff8432892f009c2e185c710650af68f489b119b61ae48f487cd133e1d8426f84dd1a6620344108ddf057a3c72149c6b51e3a1a8c8eb91c90525124e1cd948f06dd037645283991c0a113c06e923e84bb1efc183901a82fb0e7449f40f180a601f2056c8931c3d01260248beb17621e645f8404982fa2e6c02480f1111e02b4103c1a71cf503c62f9817d1736226c05688a117ea0e644ab40498be605f45cd8049015a03c409bd5f700964182056c5f302fa2e6c44d88a51fa62f5c4508207137a2f145f48bf117ea411c09b8bb0809301f42f9817d173622844528207137a2f145f48bf51136411c0058b691d2602b45148a23137628d4778825d17ae3f4c3ab8dc500920b846d8845919120b4212ec493030e09745f744938be605f45cd889b0e1e002a12ec5f302fa2e6c4508bf500fa229410389bd16d23a4c51489551136002c0568a3506320fdc5e28bf117da05dc3f4876300ba3ad410c95f71c420972103c17d1736081c5f785b30ee5081e2f9817d1736229444d84930c5e1cf47e98b69092e081c2eb807c840f17cc0be8b9b1136002c4508bf5208e081c51a84988baf05f45cd873d1ac6125e2f9817d1736226c249862f0e7a002c147870f1c5a179c8c944938be605f45cd889b00161d3442083a5091e124c3878bef23263cfc080417d9762032c5b4849701f2012c5f8847113e605f224bcbf108e2032c5b4817d076727cc02580a303cd032e2f98497001608945f4889317ea11c40658827020e065c3048bc50ede183c1d9946700ee175c0bb87611cf60cac25e80cd06d9183e2f984970016224c5fa84710196209c1128be90c122f143b78197066a183c31b8c4d0aa239ea307c5f3092e002c4498bf50196209c3048bc5044a2fa42388ea50edd18262f984970016224c0658197020e03c40ecc077063e1d8c3b0822d09ba190439b40cb892e002c1128be90be6224c5fa84710c122f5c0928b2f01962f144de8f332045032e5f8862f118e032a092c637118e013409281d88c13183c5e2863d09ba182439e463d8c1e2f142f9849700162fc41128be911262fd439e87610eca438c3de8219165e315c1bc81df145228bc4aa88cf198a))) (q (q (ReplayFast.packedGroup 6 0x27e3458a37146a28ec7788d711d1615a46f7809e80b70384059405594422e72028cbff00a22fe43cc8bb280a32ff402a805b17660cfc2ea8b13025e002c5ec80231a022ffc0288eb9009224445fd412f80b618dc10f805480b7016c024812f16d6173402a405b80b62ffa097c335038604ba0adcccb11360e646ae81471c0a163c64c412f97fe01542ea800b00a2056c024802700fa0174065c1fd1ff50156065805517fd032e4288bff025e012401b94d680ab2ecc02a879917f101565b58b9d0baa2144121823d019600dc013800b115601f441e805512f23ff41ce8b4e84872e745b585d5001e012402d81db145227c40928023247108f60288c05173a04bc5b581db145208f4778805b0d02192c17f812512d249fa11ecbb317f22ff43cd878d169e01dc5fd412f8d0216c45d9833f048617541d9809c80b7014460286810b622ecc19f82911dea016c5fc40518c960cfc2ea8051173a04bc5b5823d030a2cc211ec05110a221bc28d412f90a221bca6b80518d0216c42ea823d074a04bc5148ef100a23454420805b0c85014602886810b622ecc19f8242847b1a042d88bb3067e08f4121cef517f108f611e80518d0216c45d9833f14e215945ec8023030e01ec5fd917d11e642d417087e70ef213ac653805113760aa44c08572847b1a042d88bb3067e17540ad8ca51dea177489f8bf91de21ef4514876117fa1d8c167931d22724dac029823c825f1a0419f88530f7e2fe43de886f0c9617546c783a5025e21040068642825f0e94340833f10a61efc5fc8bfd0f7a215c1f685d50ec24af446a812f19ce136c1d1418797660c0c5ec415b976617540ad405b97661754598885100b62d3c121839d030e002c96c815b801e056c02442c387322384420800d09160d7a148c5d5038609763218d6a838700dc5f485d5067e2cc45b581c3030a190c8d78b9c848700dc5f485b1067e175429f8bb31dea2fe43d18c0122322e741d9818516d5070e598803717d2175419f8b6b030a2e748388bfc82b716c442386811dea2fe45fd864b10de0c0c5ec81c31de2056c2ee8ca5074a04dc4ab41c397f60c0c5ec89b3108e29c45148a371dca402c2b7818d10ea1f1c1f68bfd0876070c03e81ed9e7e49ca0e1c3fb0585056e86186810b623bc42ee8d91194902a604080a902b6227c0e18b63078a2ee20e1cd93113e3c0c19c417d8f4e2d2a0adc0a90102227c5b983c5183902a60548081044a002c03e889f1e060172054c081068a05f469e408584120b841544081977e070c5e981ed17ca090c04080a9009216c40ad8c0f185e309c1d78291010a30620f6c2432bee056c5df804b03da50f40fb90ca83db056c19181ed238e34f2054c15b181e2efc04081c316160296013800f073a02a40528259107a0a4494d825d0e5222ac0e5834b14a50ebe6138bd3137a423424b42fd8a66005a0e1c1c30c5e231c121cc2702b63d6a0e1c24302560bf40f690e3117a070a17ece41048707b4871815b05fa2d6c2118d790096094c068c3af04860342211c0812c410bf6613815b0f36303a0f6cc2702b619fc60741c382b60204617887918420cac42187e5118a1cdc239829f1c7d056e6138bbf08920bf472081ed02b6009c2e984c082b72efc21b8be517a60204617815b0386470451b89f111fe13ac61381ed187e11220e1c1c3184e2efc0f68081185e10ec9ba923d089107b621b82fd0102108c2668639118e4c3421981ec899b020461781c308464dd421b8c1917ca2efc5e9800f0a220122211c32b1066020421b8423001e07b2211c4370102170c0f642fd85fa070c2ae84cd010210dc5df8c0325662ea4617889900fa288451d8e8b0ab21c9a17ec0810386535c04080490386157421b8be5177e300c617842308be0bf2211c081009230bc0e18ba91806157459e8b770f222e442118c2105f22062211c081038610dc2ae8b3d2566300c5d48be517a6190c6b58b771246108c4de455d8102070c28dc8ab08e913a63bc89ad0fce345c47941c383863c6222fc9df13b627c468b8f5925d223ca0e1c08108be411c024843717ca30bc1cc81c310fa380c12c84d78fce492c1b8445f88be170c6108e7b120102ae1cc812b1a3a46f4055445f9e76117c5bb92bd2132009c260445f886e003c040802700fa30bc02e874d0996190c43e8e0304b224048fa8a530b46489c87c442397520204617842317a510de5df8c27086e117c26b81870385135e6018081132e30bc60c800f137a389c84744c19202308224bcc03137a389c6f7445f984e2efc31988c708931e9c5ad443792ce18bc0408fc10b8239ac729862f086e1cb477b9149018a1cda21bcd5f197a0e741c992ad0235108e01395b500f9108626b845e869b082c13142d588ca3f2a10ecd41093902066138bbf01021e6460740818102070e8758b5a8103070cafb8b3d01022f4c1128037137a44646018049043a2ddc2a18d2113ba3bf20e1c037009202045e985b1177e089460189bd086e11249c489f113be37bc6134081a2320b541a68c3900ee168c3b08cfd184e02046ec81c2869b00dc0248acf17ca16dc1128437177e46d488c834c85ab00dc0248acf17ca16dc1128437177e46d488c84dd05aa0d369c489f113be0d3216acacf05a90d361128c03006e012417ec75d184d0b5612c8dba8387070c1128c03177e) (ReplayFast.packedGroup 6 0x190c05d4099801a02640728177172a226c5dc9119084105de01b860908022d8a072c0ff01322ebc5db81210046003401b8049108e16c4028868b0baa21448058e771452288c77889f1228625fc2ed894d09ee407c32885410352042c0fc88fc813303fc011800d006e0124028809901c904de006803700920144072c68b20161e24264409981fe008c00680370092211c2d880510d16175442883ed256e226c2648def13be27748a1898101aa195404c8151193e4f0205dc0bb01fe0fb400691af004600dc02488470b620144345817713ba03944d6897f026d05de1f680370092211c4c081378caa054464f8d6b278103961f6802300a21a2c0928def01ca10045ca40e5975e387406a809916c502ee00680ff235e008c01b8049108e16c4028868b201628a45118a2d1de227c44bf8e8b0caa04946f780e5026e23bc05d81771ad62d8a0bbc74f0046014418d8baf1b32428405a854b06ed04de072874f001a03fc8d780370092402c5168e8b00a2008c34581251bde28a44f88ef11ad62d8c5d7812d91fe36645698e5481cb014434580ff004600348d780370092402c5168e8b01ca04962f18885174903960068037009203fc0118051235e049442385b10d16402c511897f0ca228b47458a291de2176c2cb854b095202bc072899b11e1049600680370092211c07f80230b6201443458851235e402c511897f0caa19445168e8b145227c477883350b0237bc09b86d311de01f418b8465024a04b209bc38311fe366472a9027096a2b4a096c36d020a402c51489f1215635a2092c39f073a04b207fc00d01fe46bc4a58125118e35ac096c0af001a00dc02485b100a21a2c0968a29145e3bc4467835b095e1a34200902316a21e6c590412d908e3d1442b8daf207a4b8207fc94b024a003401b80490b6201443458851025a226c07f81371a7903fe2ea83230656060480c8ef101fd04de006812d1072226c4a5804b27f2437c09280370092211c2d880510d161754428813708ca11ac2368df9243a28a451683691de23a2c92f80ff0bba456c06a956d01a504de0968839001a226c4a58125006e012442380510d1621441b6836b023a186412a801724363e7c202935b0ad104b6092800d18e63e7c4a5860b001a00dc02488470b62014434585d501fe3bc45148aee824b0034096824b024904b600685d510a204dc0bb832b106640fc1c9812c82ef10c4b14860e826f04dc00688e1174504de006813706ea04b472780510baa11c400680370092211c2d8868b10a2081c0c09019030a3bc459b85db0862451209bc137001a0e4c2ad4137840e04da09dc39d025a39ea09bc05108e2003401b868b0baa01f47d08a29145a3bc4745915b0c224ce410c860e823318a404d81be81cb16c45148a23145a3bc44bf8e8b0bba1954442910b0162039204fcd1712fe21dc43982e10ca219540d8857500ad0036028800d0046046404f813b00a2003401181370232075404f85d5001621444cb868b286221cc0bb8a5703fa215c8008daf07da01f4848832b10663cfc1cc8e05019a12f43b041fd8baa003c5148a2d1de23a2c1ad8def0fd22eda04fc5d5001e027c02441d58016003408c85d5001e04dc011805110a2265c345843b25ae28dc51a8a3b1de235c4745835b134e37bc0ea87f50072112a0eac00b10a217544cb800d023210ec09d92d6838728ec7458def175e00e45b1413b8baa003408c800f0eae014442889970d1645f208cc137001a175442881c302760464147835d06d220f44558e050dc1046609d843b0baa0144345800b001a008c09b81c310a2265c43c8027089e22ac2c084750232288c5168d171d1637f4632413b8baa00344288c950baa0144005800d026e1a2c01181c30732075412f88410c8623ac03e832b23fe1bdca47813b09fe0aec109877883ab002c502854e838721441ce884104b220f4455887d06e23f340658113027a095c00b4137801a014400588510baa265c3458137146e28d47788d71195a215c3de83ed0132383406a85dd0e0a16b49628027139104de00685d510a204dc1c983230046002c4cb825d10ee21cc21d87e71b06379437b825f212a523a09bd01107261f042ea800f009200340118051013f112c345898f013e3acc640840e801b014400588510baa265c34581c303aa003c02486cb001a04dc4c78eb3211e1e1c60541379e0604dc1d9400d801e00346b541d58386014400588510baa265c773809b03aa5244024800d043e375c04f88ab1c9235120eac1c300a2002c36594910091070e028868b0baa07540fe8a29145a3bc4745823d0136138c0e1424396c6038459441c38386002a11ec1fd1446345c5148ef103aa014400588510baa265c007804906b616c4365823d1d0e12ba11ec85119da22ac82486e083fb075402885d50d16069c0fe800d043e39ec29e807c843f21441618fc083fb1754013807d269204bc29e41d580a2002c42885d5132e1a2c0d381fd195a215c15b95f7037e003c02486cb03aa2edc5dd8b6316521fa4486854283ab014400585d5001e012436585b110a2265c345821f150230542f1835b135a34847788d1713ba0b643f982e103aa0a0a10fcdef13be3bc484784ae83fb57dc5168e8b14523bc40d3800b0baa06fc00781c380920d6c15186cb0a86271a097c911001d02ce058817b02b1)) (q (ReplayFast.packedGroup 6 0x432101c2730fed07f614e8f3483b70e446d095f9201d075619587eb03a3193c1f5416785ee07342c7801682c30a7414b8167002e149c29881608363114422941ab9146379c664852b05961f8a026c04d1a71061637d88ae82fb0cac17882f50b8a0f8c327837282f7225415384670192222c40286fa809301245f8417997d600dc6084159866253ca0a7d0df0c5505163dc87b52752162457b4137915222ac31c810106a902ce2fc85f701ee137c63b4059909636bc4fa840100b218441a1882d063619543288e8102f615d40594127908a277c5148a371dbe1c844298857056a1524197410d85ca341a078c3750f825284361404980922fcc3d18bb081cb00f405440df81ba08945fd803717da2f2c06f8679065a3aca06fcbcb001a30644498cec81bb2e8460a803701ba2f2c999800d1832224c06f8b35234a400a06fc00d1832305406f82812005037e1128bfb03be00dc0068c191126421c5f68679182a0cb491b872319fe10ec4f38b6f119e387c50f8b5281bb2e8460a80df166a03744498bb70f4e24aa06ec22517f600dc5f68c190cfa037206fcc15236a400a06ecc19044a2fec60a80dd1c722eda06ecc15006e2fb442389dd1ae236bc5b78c130862363c80140d994363a2c5088d17035502ce6228a2312fe211443b844505c21004042828b04920b7c32a80b304e20c740ac40bb85fa1eda052c29f1e7e32bc4e6403d807a011e31c8612807b00340078bcb008e00f40068bc51d6e2f3c006822500160cd49a38bad06560c0c4198231178500f60068bc5007a3c0c91188c6808f00345cb800d044a002c6228a231a2e2f2c0078bc5066a2f3c3f491c327f62f0c103807c805b461c1ac400d805a003480b802d001a011c31980bb1a3e34f2023c0bb008e2f845ed8799175d011e01683930646036421d836d020a011c0528048808f0034112800b21a6011c4dd40d9801a089400580a5009242d40238a34814b02ec00682250baa21440528d3c819f1dec29481268177003475b802d072621442ea83b3001a089438b884125b2033c024875701762f840be8d7a819f0e4c032832312d502ee0168393064621442ea800d044a265c0058681008e1b6c8be89bb10ee34448694047805a34846b88288805b00b469e8047009600b400682250016175442880a503ee01241f087f50b621a040708c971de228a47498c45201601f405783ed01b9011e75b800c805b033c0248681001a089400588511e7600b431981a725b2231c1ba804716822d845b983071cf601f49fa93c1088244f2023c00d044a18cc463800b00ba39ec03e402d801a3cec75b80cf00921a0442885d5044a265c005802d0176011c07289d9013f2e545cc83031741011e340800d017608940058b6316c22d9c18186db16de3994078402d819e012434085b110a217540068225132e002c1b0802d16c62d045b08b671646011c36d878501be399404f80d9021a26b45118e29119632b2086c6db1a2e25fc6d880850caa09240ac409f8db616c410189710bba2dbc27584e8805b012434085b110a217540068225132e002c01680e5164e2e6436d8dc5013e26b2072c6810b62076c5148a231de227c468b820911661a042d88b2d1652234c27890d31912110c168402d80920034112800b0baa21441db933f090a3bec51a8441005a42d459640cf801a175479d80cf004e01f4097822500164f843c7805d14860432067c5d5004e0034067807d025e003c112800b0f1e039451a8c6b13b103962ea848516e100b618c828706f200b428e8a6881770034112800b17c22dcc2648b39174a37144a18c4481333cfc14f894f07d101464428b36801b003405d839f01ca0144441883c80a3003404c80bb01ca04dc7018099017600340728137073e014419586f70b161de2028c0bb0132039400681451136026c011839f006e012442380510d1617540bc814f10a637e47d087bd25260c8c2588d82829f01342ea83110b6228a45118a2d1de225fc74585dd0ca21c8c06a851903a2053c2ef91f919e105e604c80bb01360034264889b004601443458fb525a628b20a2c475017504de43f847481cb026405d809b00460e7c00680e50ff2200c22386f706460cacad093c1026e2ee2072c099001a06142238df3001a061422d8c93013202ec04d8023006e012442385b100a21a2c21a80e51452288c5168ef112fe3a2c32885190176003426480510132026c011868b1bde111c22d843b073e00dc02488470b6217540268b95168e1774391872102f203540e8859316c605142cd832310664a4c27f80cc830b224400640bb8132003405d8185035348244044185801a026405d8177830205dc4484181900620149288447002e3cb491890df21b2134431540c19e1620240608447100605da060c393064604646c18de50ab603020bbc447024b37d428190df24ea18aa07fc7f910663d0c6fa90de81cb00dc02488471f6a093c6fc40bb8132003401b8049108e014434588e101ca402c42983ed0f7a02ec7858e0d0be615f47da87f90f6902ee028868b001a238407280370092211c42987bd20160fb4428858101763e84819839d0786435c97040e5801a2384028868b004628b4745812500a21a2c5168e8b0046319439087231452167455b8b28817700dc8058fa107da0cac232906f193d026607f80990baa) (q (ReplayFast.packedGroup 6 0x4403e800701322dc2052c9bb21d9026660480f9166d0256040800d1381014e4ee80478e421c8c2ce8e12806b2e5c33c8b9c8057158c09c40278b8606c47078533237a19d40b3953080232264195801108ca00ac1ce8cf91c8e0db40138aeb02e201ac0c991ba804f012401a80810022056c232832b00560e741b68105004e391c91e82251d22076402393df291e01040d78c9f13ae0fb444480530cfa05346428e7280a7211c42b8a29145a27c47458fe118c900d60088465005648f40138893021e0322015c0270bfe00ac008846502b60894013832b042a158404a803500a6026464f81c7032a15ea04cc1a10871014e0088465065637940298d82812b3cfc14f8cc280570044232815b065600ac04a809905aa3cfca0f829f13ae064c9488d83118a029204cc5ff004d0256013832b0e6e00440158465065600d404a8373225e3d2c2d08193038e15ea04ac011005611940ad80270656014c1b38de5073e17ec04a8ef7023d0256aad81cb1925014e10881d11e9500d60088225009202040ad8465004e0cac796825f12520d9c6f291cf06ea0e7c0ea81e5041a0fb474287631f3e2ff490a89791cc100ae2328225004e224c39d8e010276043c7298803244e23ec79688648023009c195873700560204013832b0042014c00888330b8214e404a8183053e05d401a87dc8023009c0158081004214e4029802700222b3c04ac39d21c606f2008c05300560204008809901290046013832b042a0044436847d0faa09140ac40998656107c1e9817106e50256029802b0102004423e91371a1a0562029c25f04a2014c28389af1815014e01580a9004e0cac04088330b821c2c108820b04be085401091d500a617ac35e850910c21f5c3f585a70a761642015c02b073238140a3844f004e0cac39b82111e960fac94884130af5014e013832b063e1cdc14f8144808f17041958e91010e046a015c04700562144024800b1096009c0298989015e5814455867d20b60f840ef809508961c8c4ef89dd13b627c46b88d1721a636bc96b8105191a1fd204ac027005621444558e5280d3105c0e74053808e21440138069063e014c40c40698056011c013800b00922ff4365867d10a222ac82d871314763a2c2678c1c80b328dc51d89f11d1642ac63240478c6a009a015c00b004e18e4095802b008e01646b58c0b118e2e7c1888027065620cc2e0809880b3009c31c8d6b118e139404a4047808e009a029c02706560c7c2dc8737028a0b9a01ac053101d00ae3a7802702562144024800b10960cac41a802b00d20b6417282fd006a2a045f08b57117a0d8436d8b73044610041888c5712760b44511843b1a2e25fc47980590fce102c33b8fcb1d2204da188c0270f7a210c7cf42fd8a0e0b96720802685b3009c31c88c7001601a401585070f7e1d3c013812b0c7235ac04cc8510092009c195883525520b64205884310661f9408088c501310b664798a351ae23e5caf140698e9e01a4013402b8e9e009c0958049174a26ac03480270c72231c3df812b00160cac5cc86db1cf6040412f802b16c222f46f2871b0dcd00ae12f874f004e0cd45d1884316060562013c0270056020400681f3979e05f640d8b4882af28b47458d4b1759014e230817c807b2f845ec8bdb178607cc84b8bae804f00f4015802705b2404201ecd3d0057009c1ce8cf900562144008847b01520fd4029813b05ca00f414095f700960bf4a7f886d00d6055c25342fd883a4454253403d8056214405483f500a604ec0138fd305ca231c01e800b08f6004467c839d0656190c188836d05fa0be4997876086232144195813d243a09441b48f690626129c17c84b085fb0124425839d06da10ec96b8a371de227c4a3192390cf20d6c178c7831d6504ee44989d5019100f6029802b08f62e5c013800b10a202a48898bcf17961fa4024884b10e628ec7458bc7007a57dc91d8ddd165500f642880a922262f3c5e587e90092212c4398a3713e21d5c9de402b80560204006840d19f20e7401e939b13963adc025403d810200345e7840d073a581c040800d00562f24232923d273100ae040800d081a2e5c0138049108e33e41ce832b106a0bc401589bd178e215c51489f1007a0aec232813b06da468c5e1403d99f20204006840d007a00ae040800d00560ecc5b2403d90de3c0c040800d081a22aa015c39d1d6e00ac01e42f1801a0fb42008e7f16c90b96024800b1096214400880a905ca1d3c1408fd328620bc45e68a371de20124425867903860d6a178c85101522ff2172c85101522ff45e6800b00921b2c3c780111096304c33c8873146e28ec7788e8b06b637bc16fc78317690b6619580111066471c0d38c4d0aa1032644980c885a34b2c41e42cf8cf22f32161c07d171d0aee0058c2c856f23743b042b58f721ed42c487ea8547106c2f087d304410a4e191836f232a40920bfc5fd02fe137c3af94ac85231ed414f9272851f0c8c2f085d115450a2e1c883230bc217445014289864a0e4423285d1193e05c41b6428788aa3d0a139d11d1011095644b911d1be615e2127c2591f12115c8bb8a5301e6047491a92408497225c1d88249912e33ba11ec19f19e908c644b8c72843f437c14f9174842b1adc1494213853e3cf20d6c7f9106646c410a911103590826a1588fa840f116c44b8fdf0396) (ReplayFast.packedGroup 6 0x1244498cd1010100b6016901080ab2cd41ed8b32805b00b4023c01100fa033c02888ea805b033c87184e500aa224c0238037002213d43fc81ad0ef200b41de405580a2139441d8e6b1a7a1a3c8564047806e01240288031019e004403e80810b024f04011867d174634f4023874f13ba279c04c8007119e42745a0405180aa02340188065001e0124167808d00ca003c024805500a2132401880cf002201f41e589310ae20034040889300163f4c04f8d871d410196980805180ca0ea40288d5f00aa2f3403280c1011a0ea40288035001a02b404040359abe00d2028c055011a0144008810700160194051937d14763a2c51b89f1019e2e8c05780490182263c5ef8ecb062903063108064815f0ea43e08346814700c4067811504fe3f52028c0650752015401880cf006e01245d180a30102008c33e87c1257248544ee8050814702b40324091806e0122032c08d202101561c9801100fa023402a800f0092213c0608031019e019401a8091012a224c040800d1bf22e5c5958bcf28aa28b47458e30812b20fc6398642812319dc3ba89bc806b003c0248031019e004403e800b006a028a032c3230726023402a80c100ca28341498d7d012a0ba44198f5f019900d6365884f0cf200d45958bcf0882077c0488138814700c4007804900161b2c067801100fa213c05186d5146e28ec7788e8b008e15a2051cb97179e515475040558ace004403e80a30b2a224c005884d0182023401880cf00aa0ea419187c11d2202bc36a8a3b1d16030c18a8ba0818700c404680a300aa1654449801100fa002c42680cf07521f041918e91015e1b5451b89f12c061654449800b0b0a0f6406140af8d8a3f5418593770d263c9202ac0a30182023419186270726393c02a88410bd206f410589528147028c05780c10246387c04080370092023408794f5006219f40678023011a049c5dd8b29172a2d1c023881f01c9049e018867d1d9e1ba45d281df0bc5048e05180af1c3e048a051c0a3015f02bc06788aa824702040678023011a002c008807d01820cd4018846f0866012433e81231e9229745cc8b9521da27c40934123810200c4024808d0016004403e80cf004611bc51e88cf14763a2c51b89f10cfa31942db90ed26522ca466f8b94815f0e4c420862f006e0124060808d03ce02040678023006219f4008807d109202bc6fc83f1145a39dc74581df008e178a07ac12313ad03061d58a15018203d4449893081eb004403e80370092023401880cf010226f40068bcb172e2eb46c08a2913e243b486640c1811a079c046882900920f2c87187570062002c365801100fa213426486d5146e27c49de94630cf20bc2046c08d018203d4191881d257a461207ac08d013634f404683a9080606fa051c62f1bad023604680a308ba2d2a051c08d01ea347c5f080cf175e190c051879917b503d60608e1f1126002c04680310022052c1a8825301ea1b147ea820f0d4609dc8b6926c81eb2e640188be1002201f43f689db1a2e0c246d140c1811a00c4067801100fa020400680c117862e64011814b07e22cb45f087ed13ba279c6b888cf0df242745ed8351169503061e580cf072636446af80c11155023601880cf002201f40468135009203d404089bd001a2e5c5e781571b0103d6300808d019e097407a847482731c9c391867928a903d619188331126002c0468601002201f409a8049109e3aec07a878f11e60f5c51b810513e2360c7ac8f4f09d6441207ac62906460eac0088fb914f603d40758c5f09864834b12842b1c1904d62e98e4e823f033c28d408d8022052c04640bd89ba1d92046c601117900c60678031013901561918a7b011a4092018c0cf0062015408c960480ab00c40678281010200345678bc68067001c51a4031819e2f6402a8bfb173a2ffc1ce8031006e01242db80331cbe0202019c39d17b2004403e8023176636e44dd8d71000e1be45b587c117f100c61ce80cf2c0e015400880cf106a02f40248033006211a4b0240bd80aa002c0678bff030e2fea02ac0cf00aa01dc5fe4055819e004403e800b017a02040118055146a001c7178b6a817b033c5ec800b002201f45ce8441017a00c40a340bda53602f4090804b073a272a05ec0cf173a004403e8b31023e04d409c8bd902764694449800b109a110405e8a37216a31ac510938500921f9c94c86c5099600b479040bd823e033c5988135027646d40a2870302722f648d28893173a2f1c7788bfd1c5219dc05e800b002201f422081478092493c4174145819e047c5988135002246d49da8bfc8277033c08f8b31026a00445fe9605236a4ed209cc135019e57dc598413780221b8209ac0cf0139047e0678b31010200348718bc68237224c843410f96a62edc3d080dd180d03e6067801121090396183801100fa20d450f8a33087611041f683f11bca0aec7068081069a0bd439d40cf8152003442882250016004403e883501922e5c22083f1021e03945b280f90bae347c5e78bc90c661efc74b893b0fce102c067896e81f302a400682250016003c5e580491a3e18cc5e180f91759039608780a9001a03245cb80e502362c6c595411b8152004403e8225001604d44bc83f1088204841bc848105f6012c712410f8152003406481f281f313cc41740c99c820894005801100fa017430d8aa68133))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c51a8712813700b404c8173010200dc0058031002201f404d943116e21e4c51a409b813200b40b980810e2e003c4b38022813320d4024809901361c5c0528b65014e02ac36582bb018200b2055c09901361c5c0528b65014e00b405780ab018341c45e640ab813202945b280810156026a057c717014e2f2c00a802d006222845e78bcd20e23f640058677211d02b600893468157004403e800713ba1c5c8a040a7802201f418c8bcb002a00b4018875717863fac6dc89bb134a001c5e683b90102228484340a5906a029402882ba814b00b405282b3013621bc38b8136814b029c040809b00920054055878d002a004403e8b7317c2001c05240ab8092026c33e8015002201f45b78bdd182a001c4ee8d4a814f259c016409f810247a4609409b813200b441a809b013e2f1c31780a3235e0aea051c62f005a004403e886f19d21d34411409f81320324112802d114a004423b409b8136028c04f8b7081472ff404dc099005a026c04f812b16c9027e04c802d013e04ac5e5409f809208940058099013e004403e80a9000e26ec7658014813f00b40958bc2813702640248015005a004403e8bc716d62fec5ec91e90b6e02040118007137636e204cc051005a003404088a101520044053807c80cb003402cca3f0101005600a8bad001a020402acd0500590146470802c807b0e946af4015802a2ebc6af802d08e2396200ac02d002a04ac5d94015805a0054450906c802b00f400a800b00a2014e005802d0732180401891b5107a0964129804b1b36034405584911c06135c0244015805a226c22d801480a300f40288601002201f402e88bd16c50146016801100fa46b4827814b104500f68088bb7010200b41cc801100fa2eec4c791190f82002c5b187e9006b001c51a8dfe802b00545dc4031802201f441a884f109a0192016c053202200b402881a7007a00c42ea8053001e012433c801100fa213c0068081050200d431b84c920520154362800b1d66423c16f4035807a0034040802d05020e742ea8053001e01440678011006a224c02c408d8262221a032c049006e0aea029c02d023234f4016809b00a204641b0803d00620034040801100fa12fc02485b10cf2014c2f18b732aca038418c826c80a7014454780310cf216c40288361002201f428b831907de09b4070861f048500f6016803d00a601945e5811902f901960168065011a02560d48176811b0194029803d005a0144018801100fa2dbc5d080dd07de438c59a81df06f22b3c9e38dd525ed019601e802d00ca2b3c8024065819e00b43178fc1005a16942e0862f1a7a20ec14684dd0a71014e01e8051002230545e785a500a64f840054053805a004401b81a9030247dc65e8e3b0a06140408e8081002e03cc1349210807b00b4029803d159e2f3a01ec78d0079016607c80950efd01561ce81170c6e3104814822b107d014e751803d975a1dac016862f0c2500b6067801100fa00b404c8319007a003c3ab8053099201545e18feb175a2f2c008807d001e01244278031019e20d42798ecf1ca226f475c8bcd0772046c15d4055805a00f40078049006219e402984c9019e004403e805517420cb406f800b2c1e3a8202ac00d010200b401e800f009200c433c80530992004403e884f0eae026418c80cf00aa2ebcaf58bdb00b23c0c449800b1fa6423a02cc01100fa00340408051019e23ac449908717bd01560068081005a00f400780490062014c264839f002201f404c88350b8e015472f82ba80ab217433c884f27da1e0c01c4053805a033c008807d007a003c024884f0eae026418c8031106a014c0058fd301464fb40468679146e28ec02c89191d1609343a1826518c9014e016803d0132033c7fd801100fa003c024884f0eae0144018836100a619e404f85c700ca02b467f8055164102b65d08b9f0e860bb2032c053001a0204449801100fa003c0678051210e491421d81331745014e0188051001e012400886610f5900f604c802d0062033c008807d106a00f45e780650c86028c15d805310750196018802d007a2f0c2e380cf2476026400880ad00ca24845e640ad805a00f45d680cf179e0264008807d0016001408f8e030182011e3cc8bc8807b00b406780510022003404080ad073e02bc005804704b2231c70180c103ee04f461f837109d61634282843b06960f7499880491fa620bc01e40c1918e09641cf86031f9a04f40898982815f00348288080815b00b40678643118e033c321800d01023b1402340a3972e2f0c59583ef0145027e18c8b2d173203841f7826c813300b402880cf00222d9400680810132224c04f892116e1027e028802d16ca0264018803700922d9c5b98b6f10ba2d8a04cc0cf00a2062c5b3802d16ca2d84018801100fa002c4268441144223ac66e8a3709d627c461f8ff316dd00b60288099151200b41ce80510062033c008807d106a027c2648ba50bc655945f080a3057600dc72f83ac814721342209058813f00b48da802d073a027c029883c813f0264005878d002201f4426803116522e545d793e92059014e01880cf002201f401b804911260204011867d000e014a04cc02d0b4a014460a8b6f005a00c40678835236a012c446832d176e02342ce82bb01ba0194168408d802201f4426803117422f7459a93d920590196008807d006e) (ReplayFast.packedGroup 6 0x6601b81b9002a0aac00c864b004619040b688450052006c3cb8026805305ac0b282c90051006600a80370372008c0b6864102d6059400c802d00530f7c89c866b005100b601b8edd004d00a6a5e907900e2005c45a8fbc804f002c15d88451855008e01b81b9002a192c013801b00fe002c01b81b9002a009c422873e8037303c4228178802b00dc00a8023108a0aec2e78535005a19ca00ac03703721904014801507ca0fa489b82972132011401e8031003500f684c81cd039219d4a5d80d2806300dc0dc8641002a44dc84c8045108a022200ac015108a00dc02f4015801600a401b81b90c8230ac00a8ba900860e1c1bd8b3d16ee00c401e90991025010e0058037002a30ac01481b90c8220940218417083214b485f823507f22f4c84c86770cea006c6a181cb0f85005601480370372476c2968cb70029010e0148037037219042e28031213200f4069819d15b623141e88463017500f601b81b9005200c42e28041002e006c7074031996e154ca0f4029806e06e432080290a661ec43d583eb25aa0b6a016c2c9008500a601b81b9005219d43389099053e1ee40319136805300dc0dc86410052163c3a0909907f219dc9a991bd02ce0fac14e86e511f6034c01e884500bd00a614b83e9059a1ee2011c5350b9e008c3394019806e06e400c802302d900660058665006e06e4615829f0f72006476e401b804600dc0dc801b02da199465b401b801600dc0dc80230c8219dc615802903421a7c0cf86a5218a44dc60181eb0036005c5d48d7f291e4acc6ed8b3c805300dc0dc8029053e22ea014c00b006e06e401186410cee30ac84c8015175200a42998d7f0cea1b143768c031bb62cf405080ed007900a601b83bf0371008e00580370372008c013873e8047002c0118be50b9e14d40108677006e06e461580151a922ea43628029011607340e58bd306560f940a18ec1098a13ac4b8814901aa0e145ad957d0b6900a66a48037037200a4a618a9526a601443864029a44e4d4ca1f8029052e0b3417b83e6804700dc0dc80231a9217143724023806e06e4011802782d605942e7853507be27949d680710a46005a011c00b0e7d005601b81b9002a008c013801a804742647078673036214b429a8641299d006e5e980370372006c227800b006e06e432088271856316c1f28b7707da371ca478b3c803700dc0dc85351a9201440e581b100a6006a00ac037037200b401380230029009e8de80270d420c9a011c00b01aa19dc01b81b9104a30ac5e980470bba350c6bf8d210362284c62d8030802b426401b81b9004600dc0dc832b0029014e14e93ad0ac6512a00ac037037200b402881b11a9200541f5829d0dc90056005802d21322f945e980370372209461580d30a6a3524362805103620f9462d8ec1002a131449384eb143600c40a440519a921bb4831801909a5011e01b81b9033e00f46a4810318b606c40b386ed0dfd00f60058bd318562f9406a8e1d1a42284c0dc88251a8600c40758b3d070e49f45d44031801606e46158b7706f63bfc5d48e431ac64c7a016c00b213200dc0dc8827185619cc29685350c82034c02280d507da476c20b8ba916ee0dec2ec40238c82034a00ad0990d8a197430384eb1496172c06940118016307a007c837001a55bc5b0400d86f63aa4593400b801e0034008800b029622fa005c00d001601242e18030801700b4006800b013e002c01e8c0700462f7460a802d001e00342738bfb002a19f48f29032807b00b4007800d096e4042018ce4f001d008e016800f007a0032005c0150f2a0054751800b0ed600b4007800d096e008c2258acf0019008e007802d001a12dc00a85b700920d1c3c683d88017002c3b5802d001e00341d28d5f001a003c0168b4b096e112a005c02d001e003427383a5002a180427980510016011c21d832306da041430689f1146e01540408023005a003c00684e7001600540188eb917fe1e1c005876b005a003c0068015006202043c6840f28620fcc5ab4047802a1804016800f001a139c018804717fe0c0c75c8049004605cc0404047802a00c4658400d805a003c51f8081001a005402984c9008e014c00783cb005a014c26480550102003405280991136002c00a923b178e2f0c3c68bcb013601240978bcc80a700b40078065014a003c016883500a60aec77180c10c85014e007802d00b2029400a8bcf178e003c02980490a261efc5e48323141a15da029cd61001f004400780a900a6003411284b30059003e016800f00a20acc09b400f80a2014c007801100fa02040068b6524762f1c00389dd0156008c8a09347150e132c5e68677058102ae029800f005a02acafb80ca8157014c040800d00a202b2052cf3b0059014e029800f027e0292053c21d094102960298d3c814709cc12a4053805a004403e8f3b0132226c0298acf11d5014e0168099113622840078f3b002201f40518bd900a6208a051c00f005a005479d8099114202042728023002201f40518b6717c216745438db512022f7a051c00f005a005404c88a10102226c005801100fa014c02e93e10b3a2dc405180490137117c42d40999a0600b2007c0990136003c00a80a306520f62051c5c30022240204dc099006e002c00780a50146026a052c0c9001d026e04c8037013600b40b980810016004403e8b6b0046)) (q (ReplayFast.packedGroup 6 0x178435a8106844730a485a8be0843b23cc43986cb17b104ce0248a97030100ae015805e80db04cc78e85f500da5324012421594422e8a108ca311eb9082e5ef9373216905269938994826721b406086cd026501b6008859500da218c083c20b018103ee18184e5007901b600883230292041c07d401d80da007207dc32329fe03ec1a7838f1a79083e3d3809a820f041c419420d8f1a00f2105c5e1083617b43eb84df03f70ccc2fe41918b3e1fe4708417f8c4a378c31141498bea04cc35580fb1aa652b443684df0665025e41882511b2901a63b08f7509be3c74961402b9a9a04ec0bb8069005634cc20a8429102e21dc43a8dfd0d8a037c0c08555028637c42fb85fd264e025c5ef402b805621dc40b8d4d028f04ec73d402b9a9a05dc436813b0d8a1b4406f818102062f7c0158d53032217f425d9276805705dc09d818101be01a479589d1196617dc2fe86310056402479e88171be2025ca43410382ee04eca7f8ddf032201e64e885fc80d305dc09d886f010221ac43383ed005a1b1443b88270206205c07282dd13aa4a0a016c86710d60b3406f8181195655aa015c177027610ec437802b102e21dc36280df0302071496885fd0bf215544e880531a66377c2519486805705dc09d80a90362114403c848f005a014c2fc802b00d240240c08587009100b60bb813b0292037c0c0814702fe0594034816d1aa60c0401641f98296037a0fbc1430f7105e614b936b036205e4a2541f380ca011416183f70122004467284ad013107ae9d69139002e04fc0b880de83b3052c0c4913903b107563fd81d483d31ecc0a18070828348540a041e784620042074c165226e068c09f80e9028a01220f2cd530852033a0efc07102ca06020edc7c504dd07660ad813f02cf052c0b380de83af050c06f41d582961eca0e8c1650091073e93b8e4f1cd60ae435741cd987e4bfc3b0414f9e5a053a0e5c6771b6605620e4d40f2ad20db20b6c16d0301057e41890df05324efc12d8987022e0b9c0af80a082b7055c0ad8070838f096452941bf82d605c41f288310301046e44b8e9908b6023408d926e80e7049403940419e0e380c12c8c3f0ec2200c25c8cb9088e03cc0208372837b096487041b987da10044368064834f05f40d341af820217ac01080ff841608b405080fe810f04ec80485fd09ba021c0b641ad905a209c365894710e5069e0ba807082e7106c79e8da12bf20d3c1a9838f234105260b98149002d03d6434886702ea34ca04bc6310c56402428086928127037c9c0804880db024c04b832310022bfc419401d8ace0a9c63988091d320c8c04881a70ffe275c44090d9054a04741b6838f069a098c0ed802104221ee40c1806d03f6007407a41a790120c8c4488c93088e393c8ba90df0f6615f414a852700e24d34a564125888e200c0d481248343225449240ff837a03341b74073835209ac4488f2903d2005a035c7f90f6a167c19180911242068441980ff098601ac22386cf030601cc9c3406b8ff21ed42cf83230b0e486c29385a921ba52b413b806b24cd068602c80bb18962024693419f96e634dc547807716e1042e2b585b709f226344c8899d1206042c813905d0ca5066e2a281d70e3e1c7415481f90ca1065e34085b11ae2260470d419596e62d8c3d18044825b1b1c096418b84424e12011d19f004504ce2f6813282f711940bd4123912e048a0c4c06b13c9061e32586ba803b192c00e41858c963aea0c1c64b0a6d01263398048830319bc024416d82da01220bfc52f009105f6354804882f31994024416582ca01220b5c16b009105de351804882eb1a9c02441738e0201220b8c6f10091059e376804882c31bac024415b8d3e01220acc69d0091055e34d8048829b1a64024414b8a6601220a4c6fd0091051e2928048828b14d402441438a5a012209fd099009104f62e480488277170c024413990a2005442b412d8cf204b2042c84b0109043622d810c826f211c2034135888e4632099c5f502fd00de01b828881ff06a407f413181e6124a097c1cd090d04ae42583d6824f0e441474123884a160a08fc063058d046e17a9278823322549794115853e0582087c89509f5041e190810082070a8c00a40f99c86026a076c6c5020a3f82072c73902c5037e336804881bb19d402440d380fe034601e878d00a902de08b80b68017002c1dd40cf8016066a065c00b0b79013e005804e8193002c0c440c380163de2060c00b136102ee005953c815f002ca2d40ad80164c42055c00b262502a600592a0814b002c68c40a180160ed204fc00b1151026e0058b588133002c600408b80162a12044c00b174d020600588ac80ff002c612407d8016229a032c00b1855016600588ae80ab002c5de40538016191a028c00b17c5011e0058bd0808b002c5ba404380162cea01ec00b182d00c60058c0c805b27142fe40298df6555a013c00b06c9006625e8766802b00544838037254d005600580150092411c4238c2b00321fe460c878b0555006600580150092211c61580191db9008e3da81610f65006600a8197208e324c00a80190f66161c15b40198016005402488471856006417c84fd0555006e0058889030a224200cc00b002a01244238c0f185647b400580150092211c6158e030b7d005601b81b9002a008c320816d053e00643dd85531e69) (q (ReplayFast.packedGroup 6 0x1400693b5000a00fc98e8e5a807f1f343dc818922723c6c8c283d51bbd003601380c10f9a00ac15d8089000a003421d8441058601d473d832b030a3da478d8ddf1226475c3b0931d09b61ecc06687fb06e6073430b899e801b011c02a805100fe0aec9da87cd00ea42d44178a37147a13ac77888cf001a01142878e290cee06e461f904d013500ae4ff84a5004e001406093b50056009c06087cd007e10ec1958e7b043e437c0af80171f96084c05093a8801b0034489402b804e03043e6802b000a02c45088d17276a001403a80ad11e64742050c7fd0ff6072400b8261014204746e4403f8056009c00280c10f9a02b401f8a371b8202c201fcc6b10ea212c03a803e81631e8c41b8f5d06f6363c5b140ad8f9a1f9c58b409398be07a2047c165226d00ae013800500564ed4060402b800a009c049843b0656023c7b488371e36284468b80ad01821f3403a891311e62f8473d802b043e437c0af880f233d02b63f38c9b0181024e013808f018220dc3e680751422212c68b887504461f9c148408f86560e141c3837b16ae2ce45b9841b024e1ac497e40758f9a07640ac807503d6050c8eb407582b221b2036ce030cc60bdc0de4053827e393a015d1850cc6097c796836b022e0282006cf1b039608ec62a4009827e05b2002c0050182003403f800900ea0342006c0050576003404c806d008a022406080090f9a00ac161831907de213422080531e9228d44b183c7050a1ee48ba88d10ec2137c0c140538056030400487cd02ee04ec6ef885903f500260088005801a00245ce806d000a024407280c1172a20dc508896100a62e848768d3b17461f340494053800a030402980758f9a013a029c009174500863e680c880130024010844c809f013c0c84009815a030404787cd000a0024036819f01ca2e3418c83ef106e284c5088dcb12c6258419d821914e61abc26f80750162014a03ac091109e1fe42cf87b503060a142c38075078d02c60798928811f008455f4053977602e45f0402180da00140cf80ad0042014c060800900da00140cf80e5011e20cc41b8a131b9649dc26e89e307de2042047c05301820014419800900da067c07288371426372c93b84dd2a02278a029c0ad000a01b40cf80210182001400680490fb23c746a9837d24ee03dc029914880130304324806d000a067c04880e5015a02c43e6808f13ae220400485ad1062040469d85eb02ba0a7c3dc941f1a261b1c10c83ed0a32054450982d70cb1023e7c38f1d011d02c65dc80b11bed02e604890ed1ad902c6056800500da067c73d8021820234ec6898a1112c20082056c00d1879002604780092325023e3e6886d0172475a004c7cd01223c7435a8297031230c48ba84dd03050016004800d00da2d845d5802b16f6001474f8b9d01ca20dc5088d17011e1b2c43987e71c064242049c8d10ccd023e004802b16f62eac03680e5106e284468b81770182003404082b1046a1b1410a402b801a03040408648801301b400680e501821d3c2ea805f01020ac4324822117161104047831907de00245fe802b146e28d451e89551b82258c4678dcf067a0abc654930b078e07740ff8227016224bc47c80e6811f01b400680e516d634c4015407b909e0554a6d4077806201fc00880770f36026a03cc43d1a15013e2e0804980e606a409280f3112214044dc4021804203cc04890e9215613ac082912f04be2322007c165026617f42fb80f700a5003603686ad001a457c0bd8fc521e22254153817f1e2a01c43ef819d03320df4080802110623c5407e863b0bce03fc3b2400d801a1ab431685c1116e0302006c00d0576003c028813b00fe03ec02a400f80da003415d80890d5a39ec00782c308820144022807f00aa012436d8303105e354401e84eb187e026a024c2c3088201141f7884d00fe01540278a35147a258c46780ad1ffa054404d80491f9230fc106404f8882213403f8c6b10ee102c3f486c50f9a377c01e81f9039a073a007c08905861104036804507de213418c80510d5a003c31d8f4d0bee03dc4e88093216a28d4008896318be151a007c03100da02241618441008a0fbc426831900a201fc02a804306f2003c2db882f216a408406b80bf00f613bc51e8747009e233c685400f80da023c03c8242801b03040818831020200340078f5d07360944116836f06d6085c0898f4f05de005a007c00d020603047ae810110620e6c128822d06d650a4825827a801b040c09d80c1001e04ec418806d0c6a06bc3e6800c8207030435681071cf60524007c9ff00da003c5088d1701821ab440b820b02061f346ef87e70f661ed47e482bf079e1e0436a887104a5052606081490d5a39ec158825b028a49da0a4ce7b01821ab4036927709ba56042fe822b2012089443541078c7602ca006c107146e37045b8800d106d041e0a48c228207205c4798875173211045c0408f8d5a01b40478103085e317c15f8867048a17f49318106820706740c985fd13a20122047c6ad011e096c4e881030461096e04980df0e5e17e2129c223216a3c5a03cc6ad00da0bcc3978079044905fe2e0862d0dea05fa126c84f007d09164e887b884871ab409d85f71f1640240994235827600b203cc0df201201e2118d263030108ae09d819d032604cc2fe4225827606040999262820f40240c0406d80da) (ReplayFast.packedGroup 6 0x3fa039c0050f9a03d407880311bbe03dc6998427085212340a18093220e505c9d49227012e07e2018c7cd000a01cc0d381750191003e00c80c100d20084040800f261203040188018801f05dc09d80a90166354c318800e80d301a460e802100d22ffc0298bcf0cf22dcc06080050f9a02fc77f80f916ad01a67ae80530182008407d8bfd07fe212c36588730f461d3c5d6878b0cf22edc03681c280a7039c06640318102001463e84e5187e21f403481c724ee12e43ec918324c900660608005006200642128a070476014c0d3901280a700c459c80c1000a00640a98b57071233d406a802117fe25ec40e8bce803300c40608053003202b49f040198062021c02980c100323072043c05300622ce45b98ea91422345c0608081010e0884ae080ef07fe35da029c02100622ffc59c8b731d52284c6908543019a2f3a018c0c1000a00c4503823300a60014073803119ea57e450780c1140e08ec119838d02a60c8c01095610093001421287cd1bbe441c2dd8557030d00c602480b90062030498480ad800a283c19580ad02ca289c6a98762809302e4018930901ce02e40248837142200c400284150656034403a8bcc81a300840188bfc817300c406880048063008407380c1017200b400c88eb0061006601687cd000a0e5407887cd000a03d402580fd1bbe069c0be8175186208dc98e84e1003203fe3d994172752163c08880dc81fb00146998427092a07dc0a183cf2c4a09e205cc0c10f9a0084073884b01f601244758837017228443658d1710e61f9c4fe40fb800a03043e680f981e231f207bc0f3000a0e543e68fd91bbe34cc213848d031e46742a640f3800a105422781ec81e3380c12787fb039903be0bb813b030240241be40d18096034463e408782ee00140438a0e81cf020412040d1872a095c0de40cd81023072064c1790296062205cc02116622dac5e38b8501c216c48a780a8807f00fc9368005084a3eac11c808125da44ea05ac005049e584a056c005089e3972047c777029d00b60028415089e283c1958f3f1ed2397414e811502d6059409f801718be01c43d9858f0059020615e800480eb16c433c90da80e7001420a807329fe023c09f4073800a105443694ff03a205140a587af0c8206c472e405da31217f2024d48b01f100fe0028425237d00860028a17004100de1d0800480631e945a1402b909611c436d8459216a0b8421d805722ee0172010c0051dde1e5c24d8004803b06ac503400d942e0016002800d007e034a006c011000b007400680e5006220dc5098d21006e00ac04880050b6219e42ed84c7004230743c58037182500160028037138100c601b8c3b006e3dfc00682a70092003404885b1003a067c44a802b0d662e2c18c925d07da093401b80e5106e371c5098a111a42372c4b189a512c202b4669833b067a01ec10080db006210ec21e8f6511161b146098bdf058a23fa024c00d054e01d201bc0370ed6007400680e500561d3c04888371426284450d8d2112c23a2c02485b1012a02045ce8ba500e62e62040c03f001a0254048801d01ca20dc5098d21009216c450d8e8b142225844c0876b019a00fc01b8bfc809300145e6803f8056003400287cd0366167a01bc0d1001900c64b183c902aa0f1c6e58837143a233c241848103c60b4c48e893d017100aeb09800d006e00ac00280910132011c33c807f0062277404a80511a960152018c091013200c469080c88057584c00e803701ca00340cf8091000a1dac024802b007e2e7c5fc883712f6284c5088a1b01c234844c089611d162ccc28a806b17b619147e7403f801a3e0c3fc803e8057001401b802b1791012643785ad0092319a015c005003a03940068bcf106e28444b08bc701222f34015865b09d643a45e1812503523d0a015c259005501ce33c85970bb61b1c8748d4b016a020426a4037801a0344b09401d801a00dc077832300e6039c3e6801c81df00dc006832300e6584a01bc0d7006e28c404d807f01b31e9c02a403781ae0014023803100a2003404880d9013219e40058037007a320402a403781ae036401b801081cf035c00840d981ae003400888950781035e10885b4819b14545ef806b8cf2176c2ee86c721d242ac72a850b016a14340854037806e0034490800d09ea00dc1918091000a1fe4727806b030a21843ea8c5f05421eec26180cd01de37b411f403786460034002841b08ca00dc0b940d1821e06844018446817f1b2c2d8884b1426284450d80d91a42260468b82e31d1602042ed865105c2063425484ec81031a241e6402d82ea075a006c00d005a020447280bf00fe00c43cc80548193327402a40bf805a003404088e50b6902c66cc8a68805b00445d18fbb183a02c4064800d1422345c5fe8fbb017e0884006808100be4dcc0168b8a819330747dd80bf001a032451b8dc1016320dc07280f10162354c21685d0805b353443b813d0d8a00b40ba817d00e2354c7ba8ea711d503260c5805e817f00340408fbb23aa02fc434836323ad02fe00680811f76420c8ea8677000a354c0be8bcd174616c40728837142634842ed8a1b1d16284468b898100be212c60e86d717fa1b2c102872303361c8205cc31907de04a46e740ad8b621a0ca5840a182d605c40c04075800a2f3201fce031a7900ae3cd8b48801b00ac06980270182)))) (q (q (ReplayFast.packedGroup 6 0xfa018c13d02c2056c04981de8057000403f8055041e000404c80c1002a0aec02281e100a200bc6b18e0305861f9c01a402986320fdc03a401581a6000600a8001007631f200bc169171900560018163002e02c40008c7d214a017c0f880150181005e7ae80b108e2005c0148a5516e62de45b38b23106e284468b8961012e00ac8b286db068204240418056805331f401488371426001c6b18b928053005c63e80b100560964701887d14a61f9c0828169025600a2015cc7d0002004e12c887d187e36ec529907d1f92004c7af817101b9005e63e80c1016200040f880159ac60964701887d187e47d46dd8fcd097243f400b808d00c60d22005c1e1009900060008003802a1e8c0154001800600c40ca8c7d00d2017c04880c1106e1d3c5098a1b000e370c000806100162e145988027065602043fc8bc705aa1cda005c837142635c40298091013e286c7458a1112c2001c4c08d210cfa3d1402c87bd0f8a016c1338dbf001501a6018809518f901865098d71013e286c7458bff1776126409b8f4521720dfa001cc7d0062065422d80950006429412c81c724b2483c1048068800731f40188095024206540488471106e284c508800712c2000c0308b8517b2009c8ff80ed050d01860488837142635c404f8a1b1d1628444b080071302348433e81371e8a1ef402c805b0d8e42ac4858ade80b7013c5ef40038932000c02d4059813e19f409b8f450272165c3e2805911da299202cc06104ce268c6df805900162f0a02dc05b179d00c60b180b500be00c461e405f87020a6c59c4031816a31f4852825906ea02c4018805f018247cc83e8e0310fa30fc0988fcd0fce47d47e484b90ec21c343de811f036a037a05ac16318fa017c05888371426001c7ae8d631c0600a45c287e71ef502c67ae8c7d03c20302004c41102f23cfc00440818b6202d2032c0530102019413740a18142059c00b400b801642ac81a8604812704f40eb4071831201c202cc8371426260469085b112f60cdc2ed80590126148202dcd210162016a05ac6811c1502ce022804312da011a056c4e51cd611fc419407d80fa2f5202dcd2100b60ff2054c0c902b501f6340807c814f1ef402440a3827605340508167002e0a7418281450d81002e0058478800b00140f9409f80161f2204ec00b032d006e002801a812f002c3714093801612aa046c00513f5021e00586d6810b0014061408380160b82040c00b0add01f6005822e80eb002c1384073800a32ba035c0051bb101a600280ba80cb002c7154063800a4a2a02cc00b1d5d014e0058c8e8093002c512403f8016020a01ec00b10e500e6002809e806f002c3284031800a01f2017c00500c900b60028058805700145df4019906e006450840299ac62e02010c83700161b6c5098a111ae2345c3e48c8f10aa1b8c0ed8084803b075401740198016258468b85b70db623cc6d8845905c2080a00ac005184d003e44e80cb0021003600584090d2a038c138400b802a0016060800d001e0044007800b00420aec0608005140e08ec1198cf501aa0e3419184250132377c40e8677034e011c02485b100ea2422005c0c1001e0074002800b112e09240678d331956157c0e980108017003c008800f008a030400e8019005202ac00782bb1096002c02880c10f9a1d3c04c808b000a10542278a0f06563da4436802302a219dc78e87e7035a011c132821c8053003c00e80310155009651a802a803b001400780c1003a0aec12481e5019e34cc20a85570abe10fc008401d801e004400780c1000a1f3400e80f10079007643780c1000a362c00e8025001e002c04c80470e9e014403f8153008a00a4425867923860c0c01c4029800a362c0394025801e02040084021801e001421280ce803b0014007801d084a033c01280290022008401f4029801e02d40084025803a003c00288a30782004200ec01d000a379c0078010803b003c00281e7001e004400cc019001e02640408047001e0aec0228005015610541959049005a01d402189ad0a85006600782bb013201fc0028081049e00f405a80f701e619dc161884d00aa4aec039400f800a00640078a170039003e002800f0032048c8cb809100a608f40c34019801e009400c8029000a285c44b845b021a2224472955a80530014007889720ca067c01490a5004a092450b845b1d32046c04688090e0e1c2488182eb106e127c50983ed1a66018c6e5855f13c6187409a4019801e001401282490cee285c125819f112e0244437911d01460954633845b003204340d281c1014e0e5c04e90a50ed620dc5098a11143634844c089611d1600dc0359318806f1b149ac4025804a00a6002800f112e116c00c80290232091ca1c8ae70bde09d44154019800a3a6444b845b1112163c00c80372ab6202c91380b7061a4a240fa8806806f001444b839508b63a64444858f18e631d44eb8fd911f6070408f836d093a17943dc85571a65006600283951d32028c12c8206801f27fc00280c10032003c67a8a07051608cc3eb838b01d5008640e8005084a377c3e691bf006e08e4447883124da0e9c539931d09b63124a0b81872752163c76b80dc801f03040108069001e021c60e803100e64f82043cf5d001e008403480c1048201ce00287cd006203c407a8073034e05f44318c31061e08a498e85ab027e) (ReplayFast.packedGroup 5 0x6600180051c061f9c00b82c30656096461f8f1f06e60414028812b028d005e0008003011201140178007036d002e001807f0182002c00ac0d90135002e002800110de00e40018089008a00bc12c86451c0630fc331806d003a010c87e843b06960b0c02581c5000e25e42cc8f9901320bec097827d0c5a185411b80b302b60602001c1630016000a007c32b001d004e1958e0304b230fc78f84eb00cd002e0098005002a002c00b801b065601f4007c465004e1fe4007400b802a0014009840100020394060801700360cac00580490f7a308c73d8e9102020a7c89c85a9056a01cc0c140178002039400b80150026100400c87a3175e29840104019802e005400080e5000a1dac00c8be0803b380c61f8f1f0cc5005e0608005003a005c7ae87a30cc604945e0401d8182001400b8f5d0f46380c61f86630fce10ec78f8f9500662df200bc00101ca03040028f5d1c0630fc3318f1f002d006e00080e500361e8c0b48b7c802b00540098401000a000407280c11eba380c61f858d014e073200dc00101ca005a00ac13d018200147ae8d670cc60d5c419401380021292007c00103fa006a005c32b0002009c23280911d2239ec08082d51e7e507c3ff80730326060c0384009810e43d404b82a8800b31f406940018002002400a800f0002004400480150ff20244000802f013219f403f8013008e001414386c5013a27746f78054800b002404880010026011c2d8801501821d3c0178099008a0b0c00280070da628a44dd89dd1de204b40054013801200540488001005e026433e807f00aa16740098287009e1b143de81408027000404c807f002a01540048091005e19f402282c3000e27746a5800b812a0142004c001002a0024009800b00a200740238001057600bc03f80110db616dc022832b006a1f9c3f7809d1376009200ec01d018202b400a400b8002004c00480c1002a00ac022801f22a6011c00882bb0656113c005803521fa1b1408e808f2485007e00082bb005600540608009002601143f3840b001700bc8a980470d0216c4005804301c244fc2ee87bd1de2008c5148eed247d00760098d630029004e00480c1002a000415d8045005e02ac1618007146a078426c80508013000400880c1002a00ac00480a30062476c00981d9003a06c405481be802700c48ed87d10ea2056c0f78165034603a400f40098002002400a802b0156380c43e8259002647d487e400981820054015800100120784055403182ae1f3c0a181d903d5007e89b80c7003e031486280a080130584018806f03121f440a2814b0362002201ac02f0d020aec01e8085146a0fb44c0923f02a2)) (q (ReplayFast.packedGroup 3 0x29404d800501120de4021864500120aea003c00300160aec048807f005e00040578089008a022c0028013001e0b0c18c800712f2025403c80510b6e0054023900b0d0200340b78a23005218440218cf712fe036c17f807b01360c1c10d848900221c5c0f1891d05060ab436c851f006d00560028095015a139412c8e0305fe010400a8dbb0ff20b2c035875f23060172007c00f0009005612c80bd1b750046002800300160aec000802d12420042009c003000a002c03b82ba8017000c03f800b002a0026002800300a201fc0008089008a022c0178e030fce005c1618019008e16bc00989bb13e235c451b80650011) (q (ReplayFast.packedGroup 1 0x83a001c00500fd000600180011462584a002c0d70001000e0dd8001800200140018045000e0024052809b01120de417f80428013000c0228001000e) (ReplayFast.packedGroup 0 0x1400180550002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471140 : (runProg 6 (evenMask 217) (s2471140,get4 s2471140 0) p2471140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h52 h53 h58 h59 h64 h91 h100 h113 h120 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471140 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),Z3829,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1494,Z4144,Z1494,Z1494⟩,Z2170⟩,⟨⟨(R u7 Z296 7),Z3246,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1002 u116 116),(R Z3931 u120 120),(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R Z1609 u64 64),Z2335⟩,⟨⟨Z471,Z3427,Z471,Z471⟩,⟨Z1174,Z3999,Z1174,Z1174⟩,Z1786,Z2421⟩,⟨⟨(R u6 Z644 6),Z3625,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1391,Z4080,Z1391,Z1391⟩,(R u71 Z1991 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2883 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3868,Z858,Z858⟩,⟨Z1518,(R Z4160 u53 53),Z1518,Z1518⟩,Z2214⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3303,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3947,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,Z2360⟩,⟨⟨Z527,Z3471,Z527,Z527⟩,⟨(R u57 Z1235 57),Z4015,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3666,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1412,Z4096,Z1412,Z1412⟩,Z2034,(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z3896,Z895,Z895⟩,Z1538,(R Z2270 u100 100)⟩,⟨⟨(R u65 Z396 65),Z3325,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3965,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1681 65),Z2380⟩,⟨⟨Z568,Z3521,Z568,Z568⟩,⟨(R Z1294 u58 58),Z4032,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1912 6),Z2487⟩,⟨⟨(R u71 Z721 71),Z3722,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1438,(R Z4112 u100 100),Z1438,Z1438⟩,(R u121 Z2093 121),Z2765⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3199,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u91 Z942 91),(R Z3915 u100 100),(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1571 91),Z2307⟩,⟨⟨Z437,Z3380,Z437,Z437⟩,⟨(R u7 Z1130 7),Z3981,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1741 u100 100),Z2398⟩,⟨⟨Z612,Z3589,Z612,Z612⟩,⟨(R u91 Z1356 91),Z4050,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u70 Z1950 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z760,Z3761,Z760,Z760⟩,⟨Z1471,(R Z4128 u120 120),Z1471,Z1471⟩,(R Z2142 u58 58),(R Z2803 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2854 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z814,Z3837,Z814,Z814⟩,⟨Z1500,(R Z4148 u53 53),Z1500,Z1500⟩,(R Z2192 u44 44)⟩,⟨⟨(R u71 Z302 71),(R (R Z3259 u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1015,Z3935,Z1015,Z1015⟩,(R Z1613 u64 64),Z2340⟩,⟨⟨Z481,Z3434,Z481,Z481⟩,⟨Z1186,Z4003,Z1186,Z1186⟩,(R Z1796 u100 100),Z2427⟩,⟨⟨(R u6 Z651 6),Z3641,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1395,Z4084,Z1395,Z1395⟩,(R u71 Z2000 71),(R u52 Z2651 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3876,Z872,Z872⟩,⟨Z1523,(R Z4164 u120 120),Z1523,Z1523⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3312 u120 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3953,Z1057,Z1057⟩,(R u1 Z1647 1),Z2365⟩,⟨⟨Z533,Z3488,Z533,Z533⟩,⟨(R u121 Z1252 121),(R Z4020 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1883,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3689,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1416,Z4100,Z1416,Z1416⟩,(R (R Z2062 u100 100) u120 120),(R u52 Z2667 52)⟩⟩,⟨⟨⟨Z163,(R u57 Z3112 57),Z163,Z163⟩,⟨(R Z919 u27 27),Z3901,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1550,(R Z2275 u100 100)⟩,⟨⟨(R u65 Z405 65),Z3333,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),(R Z3969 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1695,Z2384⟩,⟨⟨Z576,Z3540,Z576,Z576⟩,⟨Z1307,Z4037,Z1307,Z1307⟩,(R u6 Z1921 6),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z729 71),Z3737,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1451,Z4116,Z1451,Z1451⟩,(R u121 Z2102 121),Z2771⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3206 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u52 Z964 52),Z3919,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1576,Z2315⟩,⟨⟨Z448,Z3386,Z448,Z448⟩,⟨(R u71 Z1144 71),Z3987,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1745 u100 100),Z2406⟩,⟨⟨Z619,Z3596,Z619,Z619⟩,⟨(R u91 Z1365 91),Z4054,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u7 Z1962 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z771,Z3767,Z771,Z771⟩,⟨(R Z1479 u125 125),Z4132,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2147,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u52 Z2860 52),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3858,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1509,Z4152,Z1509,Z1509⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z310 71),(R (R Z3263 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3939,Z1034,Z1034⟩,Z1622,Z2345⟩,⟨⟨Z504,Z3441,Z504,Z504⟩,⟨(R Z1212 u120 120),(R Z4007 u120 120),(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u52 Z1805 52),Z2432⟩,⟨⟨(R u70 Z664 70),Z3651,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1404 91),Z4088,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2005,(R u52 Z2655 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2944 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3880,Z878,Z878⟩,Z1529,Z2253⟩,⟨⟨(R u1 Z373 1),Z3317,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3957,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1655 1),Z2369⟩,⟨⟨(R Z552 u44 44),Z3500,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1260 121),Z4024,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1890,Z2468⟩,⟨⟨(R u7 Z700 7),Z3710,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1420,(R Z4104 u100 100),Z1420,Z1420⟩,(R u57 Z2070 57),Z2742⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3158,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z926 91),Z3905,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1562,Z2297⟩,⟨⟨(R u65 Z412 65),Z3341,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z3973,Z1110,Z1110⟩,Z1707,Z2388⟩,⟨⟨Z580,Z3563,Z580,Z580⟩,⟨(R Z1319 u122 122),Z4041,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1926,(R u52 Z2542 52)⟩,⟨⟨Z739,Z3746,Z739,Z739⟩,⟨Z1456,Z4120,Z1456,Z1456⟩,(R u121 Z2109 121),Z2786⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3231,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z972,Z3923,Z972,Z972⟩,Z1587,(R Z2326 u125 125)⟩,⟨⟨Z454,Z3412,Z454,Z454⟩,⟨(R u71 Z1152 71),(R Z3991 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1751,Z2412⟩,⟨⟨(R Z628 u69 69),Z3610,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u91 Z1373 91) u123 123),(R Z4058 u53 53),(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u7 Z1971 7),(R u52 Z2600 52)⟩,⟨⟨Z784,Z3776,Z784,Z784⟩,⟨Z1485,(R Z4136 u120 120),Z1485,Z1485⟩,Z2154,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u52 Z2866 52),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3862,Z845,Z845⟩,⟨Z1513,Z4156,Z1513,Z1513⟩,Z2203⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3296,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3943,Z1041,Z1041⟩,Z1634,Z2356⟩,⟨⟨(R u91 Z512 91),Z3456,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1223 57),Z4011,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,Z2437⟩,⟨⟨(R u70 Z673 70),Z3656,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1408 91),Z4092,(R u91 Z1408 91),(R u91 Z1408 91)⟩,Z2022,(R u52 Z2659 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3097,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3884,Z886,Z886⟩,Z1533,Z2261⟩,⟨⟨(R u1 Z383 1),Z3321,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1079,Z3961,Z1079,Z1079⟩,(R u65 Z1670 65),Z2376⟩,⟨⟨Z557,Z3509,Z557,Z557⟩,⟨Z1286,(R Z4028 u120 120),Z1286,Z1286⟩,(R Z1901 u69 69),Z2483⟩,⟨⟨(R u7 Z706 7),Z3716,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1429,(R (R Z4108 u53 53) u100 100),Z1429,Z1429⟩,(R u57 Z2078 57),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3182 u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z933 91),Z3911,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1566 91),Z2302⟩,⟨⟨Z425,Z3373,Z425,Z425⟩,⟨(R u7 Z1124 7),Z3977,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,Z2393⟩,⟨⟨(R Z601 u5 5),Z3569,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1350 91),Z4045,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u70 Z1941 70),(R u52 Z2553 52)⟩,⟨⟨Z751,Z3757,Z751,Z751⟩,⟨Z1462,Z4124,Z1462,Z1462⟩,Z2126,Z2797⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3235 u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z3927,Z998,Z998⟩,Z1595,Z2330⟩,⟨⟨Z463,Z3418,Z463,Z463⟩,⟨Z1158,Z3995,Z1158,Z1158⟩,Z1769,Z2416⟩,⟨⟨(R u6 Z635 6),Z3615,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1387,Z4062,Z1387,Z1387⟩,(R u7 Z1977 7),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z790,Z3817,Z790,Z790⟩,⟨Z1490,Z4140,Z1490,Z1490⟩,(R Z2166 u122 122),Z2843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2849,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z804 1),Z3830,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1496,Z4145,Z1496,Z1496⟩,Z2183⟩,⟨⟨(R u7 Z297 7),Z3247,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1003 u116 116),(R Z3932 u120 120),(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1610 u64 64),Z2336⟩,⟨⟨Z472,Z3430,Z472,Z472⟩,⟨Z1176,Z4000,Z1176,Z1176⟩,Z1789,Z2422⟩,⟨⟨(R u6 Z647 6),Z3632,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1392,Z4081,Z1392,Z1392⟩,(R u71 Z1994 71),(R u52 Z2648 52)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2923 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3873,Z860,Z860⟩,⟨Z1519,(R Z4161 u53 53),Z1519,Z1519⟩,(R Z2217 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3306,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3948,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,Z2361⟩,⟨⟨Z528,Z3472,Z528,Z528⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4016,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1879,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z682,Z3670,Z682,Z682⟩,⟨Z1413,(R Z4097 u53 53),Z1413,Z1413⟩,Z2039,(R u52 Z2664 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3104 u116 116) u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z3897,Z896,Z896⟩,Z1543,(R Z2271 u100 100)⟩,⟨⟨(R u65 Z399 65),Z3327,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3966,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1684 65),Z2381⟩,⟨⟨Z569,Z3522,Z569,Z569⟩,⟨(R Z1295 u58 58),Z4034,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z723 71),Z3724,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1440,Z4113,Z1440,Z1440⟩,(R u121 Z2096 121),Z2766⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3200,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,(R Z3916 u100 100),Z947,Z947⟩,(R u91 Z1572 91),Z2309⟩,⟨⟨Z440,Z3382,Z440,Z440⟩,⟨Z1132,Z3982,Z1132,Z1132⟩,(R Z1742 u100 100),Z2399⟩,⟨⟨Z613,Z3591,Z613,Z613⟩,⟨(R u91 Z1359 91),(R Z4051 u100 100),(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u70 Z1951 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z761,Z3762,Z761,Z761⟩,⟨(R Z1476 u125 125),Z4129,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2143 u44 44) u58 58),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2855 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3840,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1502,(R Z4149 u120 120),Z1502,Z1502⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 Z303 71),(R (R Z3260 u123 123) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3936,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1614,Z2341⟩,⟨⟨(R Z495 u27 27),Z3436,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1187,Z4004,Z1187,Z1187⟩,(R Z1797 u100 100),Z2429⟩,⟨⟨(R u6 Z653 6),Z3642,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1400 u27 27),(R Z4085 u53 53),(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u71 Z2002 71),(R u52 Z2652 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3877,Z873,Z873⟩,⟨Z1525,Z4165,Z1525,Z1525⟩,(R Z2222 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3314 u120 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z3954,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),Z2366⟩,⟨⟨(R Z549 u44 44),Z3489,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4021,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1884,Z2462⟩,⟨⟨(R u7 Z694 7),Z3696,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1417,Z4101,Z1417,Z1417⟩,(R (R Z2063 u100 100) u120 120),Z2729⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u57 Z3117 57),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z922 u27 27),Z3902,(R Z922 u27 27),(R Z922 u27 27)⟩,(R Z1555 u27 27),Z2276⟩,⟨⟨(R u65 Z408 65),Z3335,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),(R Z3970 u53 53),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1698,Z2385⟩,⟨⟨Z577,Z3545,Z577,Z577⟩,⟨Z1312,Z4038,Z1312,Z1312⟩,(R u6 Z1923 6),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z730 71),Z3739,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1452,Z4117,Z1452,Z1452⟩,(R u121 Z2104 121),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3207 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u52 Z966 52),Z3920,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u91 Z1578 91),Z2320⟩,⟨⟨Z450,Z3388,Z450,Z450⟩,⟨(R u71 Z1146 71),Z3988,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2409⟩,⟨⟨Z622,Z3598,Z622,Z622⟩,⟨(R (R u91 Z1370 91) u123 123),Z4055,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u7 Z1965 7),Z2594⟩,⟨⟨Z772,Z3769,Z772,Z772⟩,⟨(R Z1480 u125 125),Z4133,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2148,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),Z3859,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1510,(R Z4153 u53 53),Z1510,Z1510⟩,Z2197⟩,⟨⟨(R u71 Z311 71),Z3291,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3940,Z1035,Z1035⟩,Z1626,Z2346⟩,⟨⟨(R u91 Z506 91),Z3443,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R Z1213 u120 120),(R Z4008 u120 120),(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u52 Z1811 52),Z2433⟩,⟨⟨(R u70 Z667 70),Z3652,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1405 91),Z4089,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2011,(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3881,Z880,Z880⟩,Z1530,Z2255⟩,⟨⟨(R u1 Z376 1),Z3318,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z3958,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1656 1),Z2371⟩,⟨⟨(R Z553 u44 44),Z3501,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1261 121),Z4025,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1892,Z2471⟩,⟨⟨(R u7 Z701 7),Z3712,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1421,(R Z4105 u100 100),Z1421,Z1421⟩,(R u57 Z2072 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3179 u58 58) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z3906,Z928,Z928⟩,Z1563,Z2298⟩,⟨⟨Z417,Z3351,Z417,Z417⟩,⟨(R u7 Z1113 7),Z3974,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1710,Z2389⟩,⟨⟨Z590,Z3564,Z590,Z590⟩,⟨(R Z1320 u122 122),Z4042,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1935 70),Z2547⟩,⟨⟨Z745,Z3749,Z745,Z745⟩,⟨Z1457,Z4121,Z1457,Z1457⟩,Z2112,Z2787⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3232 u59 59) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z3924,Z978,Z978⟩,Z1589,(R Z2327 u125 125)⟩,⟨⟨Z457,Z3413,Z457,Z457⟩,⟨(R u71 Z1153 71),(R Z3992 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,Z2413⟩,⟨⟨(R Z631 u69 69),Z3611,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R u91 Z1374 91) u123 123),(R Z4059 u120 120),(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u7 Z1973 7),Z2606⟩,⟨⟨Z786,Z3780,Z786,Z786⟩,⟨Z1486,Z4137,Z1486,Z1486⟩,Z2158,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u52 Z2871 52),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3863,Z847,Z847⟩,⟨Z1514,Z4157,Z1514,Z1514⟩,Z2207⟩,⟨⟨Z315,Z3297,Z315,Z315⟩,⟨Z1043,Z3944,Z1043,Z1043⟩,Z1635,Z2357⟩,⟨⟨(R u91 Z516 91),Z3462,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u57 Z1225 57),Z4012,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1853,Z2439⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1409 91),Z4093,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2025,(R u52 Z2660 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3885,Z889,Z889⟩,Z1534,Z2262⟩,⟨⟨(R u1 Z385 1),Z3322,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),Z3962,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),Z2377⟩,⟨⟨Z560,Z3512,Z560,Z560⟩,⟨(R Z1291 u58 58),Z4029,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1903 u69 69),Z2484⟩,⟨⟨Z709,Z3718,Z709,Z709⟩,⟨Z1430,(R (R Z4109 u100 100) u120 120),Z1430,Z1430⟩,(R u57 Z2080 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3183 u58 58),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z935 91),Z3912,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1567 91),Z2303⟩,⟨⟨Z431,Z3375,Z431,Z431⟩,⟨(R u7 Z1126 7),Z3978,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,Z2394⟩,⟨⟨(R Z602 u5 5),Z3570,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1351 91),Z4046,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u70 Z1946 70),(R u52 Z2554 52)⟩,⟨⟨Z752,Z3758,Z752,Z752⟩,⟨Z1465,Z4125,Z1465,Z1465⟩,(R (R Z2138 u44 44) u58 58),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3236 u59 59) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z999 u116 116),Z3928,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1598,Z2331⟩,⟨⟨Z466,Z3422,Z466,Z466⟩,⟨Z1163,Z3996,Z1163,Z1163⟩,Z1772,Z2418⟩,⟨⟨(R u6 Z638 6),Z3616,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1388,Z4077,Z1388,Z1388⟩,(R u7 Z1978 7),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z791,Z3823,Z791,Z791⟩,⟨Z1491,Z4141,Z1491,Z1491⟩,(R Z2167 u122 122),Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2850,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z808 1),Z3833,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1497,Z4146,Z1497,Z1497⟩,Z2188⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3257,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3933,Z1004,Z1004⟩,(R Z1611 u64 64),Z2337⟩,⟨⟨Z474,Z3432,Z474,Z474⟩,⟨Z1178,Z4001,Z1178,Z1178⟩,(R Z1794 u100 100),Z2424⟩,⟨⟨(R u6 Z648 6),Z3633,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1393,Z4082,Z1393,Z1393⟩,(R u71 Z1997 71),(R u52 Z2649 52)⟩⟩,⟨⟨⟨Z35,(R u57 Z2924 57),Z35,Z35⟩,⟨Z863,Z3874,Z863,Z863⟩,⟨Z1520,(R Z4162 u120 120),Z1520,Z1520⟩,(R Z2219 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3309,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z3951,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,Z2362⟩,⟨⟨Z530,Z3473,Z530,Z530⟩,⟨(R u121 Z1249 121),Z4018,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1880,(R Z2459 u64 64)⟩,⟨⟨Z686,Z3672,Z686,Z686⟩,⟨Z1414,(R Z4098 u120 120),Z1414,Z1414⟩,(R (R Z2060 u100 100) u120 120),(R u52 Z2665 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3106 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z3899,Z897,Z897⟩,Z1544,(R Z2273 u100 100)⟩,⟨⟨(R u65 Z402 65),Z3328,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z3967,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1687 u113 113),Z2382⟩,⟨⟨Z574,Z3524,Z574,Z574⟩,⟨Z1297,Z4035,Z1297,Z1297⟩,(R u6 Z1918 6),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z726 71),Z3733,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1445,Z4114,Z1445,Z1445⟩,(R u121 Z2098 121),Z2767⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3204,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3917,Z951,Z951⟩,(R u91 Z1573 91),Z2311⟩,⟨⟨Z442,Z3384,Z442,Z442⟩,⟨(R u71 Z1139 71),Z3983,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1743 u100 100),Z2401⟩,⟨⟨Z616,Z3593,Z616,Z616⟩,⟨(R u91 Z1360 91),Z4052,(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z1952,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z763,Z3763,Z763,Z763⟩,⟨(R Z1477 u125 125),Z4130,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2144,(R Z2805 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2856 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3841,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1506,Z4150,Z1506,Z1506⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z308 71),(R Z3261 u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1029 u5 5) u53 53),Z3937,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1617,Z2342⟩,⟨⟨(R Z500 u27 27),Z3437,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1194,(R Z4005 u53 53),Z1194,Z1194⟩,Z1800,Z2430⟩,⟨⟨Z656,Z3644,Z656,Z656⟩,⟨(R u91 Z1402 91),(R Z4086 u120 120),(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u71 Z2003 71),(R u52 Z2653 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3878,Z875,Z875⟩,⟨Z1526,Z4166,Z1526,Z1526⟩,Z2250⟩,⟨⟨Z368,(R Z3315 u120 120),Z368,Z368⟩,⟨(R u6 Z1067 6),(R Z3955 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1650 1),Z2367⟩,⟨⟨(R Z550 u44 44),Z3491,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4022,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1886,Z2464⟩,⟨⟨(R u7 Z695 7),Z3707,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1418,(R Z4102 u100 100),Z1418,Z1418⟩,Z2064,Z2730⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u57 Z3118 57),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z924 u27 27),Z3903,(R Z924 u27 27),(R Z924 u27 27)⟩,(R Z1559 u27 27),Z2280⟩,⟨⟨(R u65 Z409 65),Z3337,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),(R Z3971 u120 120),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1701,Z2386⟩,⟨⟨Z578,Z3548,Z578,Z578⟩,⟨(R Z1317 u122 122),Z4039,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1924 6),(R Z2511 u53 53)⟩,⟨⟨(R u71 Z732 71),Z3741,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1453,(R Z4118 u53 53),Z1453,Z1453⟩,(R u121 Z2106 121),Z2784⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3209 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u52 Z967 52),Z3921,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u91 Z1579 91),(R Z2323 u125 125)⟩,⟨⟨Z451,Z3390,Z451,Z451⟩,⟨(R u71 Z1148 71),Z3989,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1747,Z2410⟩,⟨⟨Z625,Z3602,Z625,Z625⟩,⟨(R (R u91 Z1371 91) u123 123),Z4056,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u7 Z1967 7),(R u52 Z2595 52)⟩,⟨⟨Z777,Z3771,Z777,Z777⟩,⟨Z1481,Z4134,Z1481,Z1481⟩,Z2150,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z835 65),Z3860,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1511,(R Z4154 u120 120),Z1511,Z1511⟩,Z2198⟩,⟨⟨(R u71 Z312 71),Z3293,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3941,Z1037,Z1037⟩,Z1628,Z2348⟩,⟨⟨Z507,Z3445,Z507,Z507⟩,⟨(R Z1214 u120 120),Z4009,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1812,Z2434⟩,⟨⟨(R u70 Z668 70),Z3653,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1406 91),(R Z4090 u100 100),(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2016,(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3052,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3882,Z882,Z882⟩,Z1531,Z2256⟩,⟨⟨(R u1 Z377 1),Z3319,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z3959,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1659 1),Z2372⟩,⟨⟨Z554,Z3503,Z554,Z554⟩,⟨Z1269,Z4026,Z1269,Z1269⟩,Z1895,Z2473⟩,⟨⟨(R u7 Z703 7),Z3713,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1427,(R Z4106 u100 100),Z1427,Z1427⟩,(R u57 Z2074 57),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3180 u58 58) u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z929 91),Z3907,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1564,Z2299⟩,⟨⟨Z421,Z3353,Z421,Z421⟩,⟨(R u7 Z1120 7),Z3975,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1716,Z2390⟩,⟨⟨Z596,Z3566,Z596,Z596⟩,⟨(R Z1321 u122 122),(R Z4043 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),Z2548⟩,⟨⟨Z746,Z3752,Z746,Z746⟩,⟨Z1459,Z4122,Z1459,Z1459⟩,Z2117,Z2788⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3233 u59 59) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z3925,Z979,Z979⟩,Z1590,(R Z2328 u125 125)⟩,⟨⟨Z459,Z3415,Z459,Z459⟩,⟨(R u71 Z1155 71),Z3993,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,Z2414⟩,⟨⟨(R Z632 u69 69),Z3613,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1375,Z4060,Z1375,Z1375⟩,(R u7 Z1974 7),(R Z2620 u59 59)⟩,⟨⟨Z787,Z3787,Z787,Z787⟩,⟨Z1487,Z4138,Z1487,Z1487⟩,Z2161,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u52 Z2872 52),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3864,Z854,Z854⟩,⟨Z1516,(R (R Z4158 u53 53) u120 120),Z1516,Z1516⟩,Z2209⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3300,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3945,Z1045,Z1045⟩,Z1636,Z2358⟩,⟨⟨(R u91 Z519 91),Z3469,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u57 Z1226 57),Z4013,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1857,Z2444⟩,⟨⟨(R u70 Z676 70),Z3663,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1410 91),Z4094,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2028,(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z3886,Z892,Z892⟩,Z1536,Z2265⟩,⟨⟨(R u1 Z386 1),Z3323,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z3963,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1675 65),Z2378⟩,⟨⟨Z562,Z3517,Z562,Z562⟩,⟨(R Z1292 u58 58),Z4030,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1905,Z2485⟩,⟨⟨(R u71 Z714 71),Z3719,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1431,(R Z4110 u100 100),Z1431,Z1431⟩,(R u57 Z2081 57),Z2753⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3184 u58 58) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z937,Z3913,Z937,Z937⟩,Z1569,Z2304⟩,⟨⟨Z433,Z3376,Z433,Z433⟩,⟨(R u7 Z1127 7),Z3979,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,Z2395⟩,⟨⟨Z609,Z3581,Z609,Z609⟩,⟨(R u91 Z1353 91),Z4047,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u70 Z1947 70),(R Z2566 u58 58)⟩,⟨⟨Z755,Z3759,Z755,Z755⟩,⟨Z1466,Z4126,Z1466,Z1466⟩,(R (R Z2140 u44 44) u58 58),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3237 u59 59),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1000 u116 116),(R Z3929 u53 53),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1601,Z2332⟩,⟨⟨Z468,Z3424,Z468,Z468⟩,⟨Z1168,Z3997,Z1168,Z1168⟩,Z1783,Z2419⟩,⟨⟨(R u6 Z641 6),Z3619,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1389,(R Z4078 u100 100),Z1389,Z1389⟩,Z1979,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z792,Z3824,Z792,Z792⟩,⟨Z1492,(R Z4142 u53 53),Z1492,Z1492⟩,(R Z2168 u122 122),Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2853 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z811 1),Z3835,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1499,Z4147,Z1499,Z1499⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z301 71),(R (R Z3258 u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1009,Z3934,Z1009,Z1009⟩,(R Z1612 u64 64),Z2339⟩,⟨⟨Z478,Z3433,Z478,Z478⟩,⟨Z1181,Z4002,Z1181,Z1181⟩,(R Z1795 u100 100),Z2425⟩,⟨⟨(R u6 Z650 6),Z3635,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1394,Z4083,Z1394,Z1394⟩,(R u71 Z1999 71),(R u52 Z2650 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2925 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3875,Z868,Z868⟩,⟨Z1522,(R Z4163 u120 120),Z1522,Z1522⟩,(R Z2220 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3311 u120 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z3952,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1644 1),Z2363⟩,⟨⟨Z532,Z3477,Z532,Z532⟩,⟨(R u121 Z1251 121),Z4019,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1881,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3684,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1415,Z4099,Z1415,Z1415⟩,(R Z2061 u120 120),(R u52 Z2666 52)⟩⟩,⟨⟨⟨Z161,(R u57 Z3111 57),Z161,Z161⟩,⟨Z898,Z3900,Z898,Z898⟩,Z1549,(R Z2274 u100 100)⟩,⟨⟨(R u65 Z403 65),Z3331,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),Z3968,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,Z2383⟩,⟨⟨Z575,Z3531,Z575,Z575⟩,⟨Z1301,(R Z4036 u100 100),Z1301,Z1301⟩,(R u6 Z1920 6),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z727 71),Z3735,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1450,Z4115,Z1450,Z1450⟩,(R u121 Z2100 121),Z2768⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3205 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u52 Z958 52),Z3918,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1575,Z2313⟩,⟨⟨Z443,Z3385,Z443,Z443⟩,⟨(R u71 Z1142 71),Z3984,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1744,Z2404⟩,⟨⟨Z618,Z3595,Z618,Z618⟩,⟨(R u91 Z1362 91),Z4053,(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z1958,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z768,Z3764,Z768,Z768⟩,⟨(R Z1478 u125 125),Z4131,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2145,Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2857 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3854,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1508,Z4151,Z1508,Z1508⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 Z309 71),(R Z3262 u123 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3938,Z1032,Z1032⟩,Z1620,Z2343⟩,⟨⟨(R u91 Z503 91),Z3439,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1200,(R Z4006 u53 53),Z1200,Z1200⟩,(R u52 Z1802 52),Z2431⟩,⟨⟨(R u70 Z661 70),Z3645,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1403 91),Z4087,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z2004 71),(R u52 Z2654 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3879,Z876,Z876⟩,⟨Z1528,Z4167,Z1528,Z1528⟩,Z2252⟩,⟨⟨(R u1 Z370 1),(R Z3316 u120 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),(R Z3956 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),Z2368⟩,⟨⟨(R Z551 u44 44),Z3495,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4023,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1889,Z2467⟩,⟨⟨(R u7 Z697 7),Z3708,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1419,(R Z4103 u100 100),Z1419,Z1419⟩,(R u57 Z2067 57),Z2736⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3124 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3904,Z925,Z925⟩,(R u91 Z1561 91),Z2283⟩,⟨⟨(R u65 Z411 65),Z3339,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,(R Z3972 u120 120),Z1105,Z1105⟩,Z1704,Z2387⟩,⟨⟨Z579,Z3550,Z579,Z579⟩,⟨(R Z1318 u122 122),Z4040,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1925 6),Z2541⟩,⟨⟨Z735,Z3742,Z735,Z735⟩,⟨Z1454,(R Z4119 u120 120),Z1454,Z1454⟩,(R u121 Z2107 121),Z2785⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3211,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u52 Z969 52),Z3922,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1584,(R Z2325 u125 125)⟩,⟨⟨Z453,Z3408,Z453,Z453⟩,⟨(R u71 Z1150 71),Z3990,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,Z2411⟩,⟨⟨(R Z627 u69 69),Z3606,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4057,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u7 Z1968 7),(R u52 Z2597 52)⟩,⟨⟨Z781,Z3773,Z781,Z781⟩,⟨Z1482,(R Z4135 u53 53),Z1482,Z1482⟩,Z2152,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u52 Z2865 52),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z840 u113 113),Z3861,(R Z840 u113 113),(R Z840 u113 113)⟩,⟨Z1512,Z4155,Z1512,Z1512⟩,Z2200⟩,⟨⟨(R u71 Z313 71),Z3294,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3942,Z1039,Z1039⟩,Z1629,Z2351⟩,⟨⟨(R u91 Z510 91),Z3446,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1216,Z4010,Z1216,Z1216⟩,(R Z1821 u44 44),Z2435⟩,⟨⟨(R u70 Z670 70),Z3654,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1407 91),Z4091,(R u91 Z1407 91),(R u91 Z1407 91)⟩,Z2019,(R u52 Z2658 52)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z88,Z88⟩,⟨Z884,Z3883,Z884,Z884⟩,Z1532,Z2259⟩,⟨⟨(R u1 Z379 1),Z3320,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3960,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1661,Z2374⟩,⟨⟨Z555,Z3508,Z555,Z555⟩,⟨Z1275,(R Z4027 u53 53),Z1275,Z1275⟩,(R Z1900 u69 69),Z2482⟩,⟨⟨(R u7 Z704 7),Z3715,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1428,(R Z4107 u100 100),Z1428,Z1428⟩,(R u57 Z2076 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3181 u58 58) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z931,Z3908,Z931,Z931⟩,(R u91 Z1565 91),Z2301⟩,⟨⟨Z424,Z3372,Z424,Z424⟩,⟨(R u7 Z1122 7),Z3976,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1718,Z2392⟩,⟨⟨Z599,Z3568,Z599,Z599⟩,⟨(R u91 Z1349 91),(R Z4044 u120 120),(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u70 Z1940 70),Z2551⟩,⟨⟨Z749,Z3756,Z749,Z749⟩,⟨Z1460,Z4123,Z1460,Z1460⟩,Z2124,Z2796⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3234 u59 59) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z3926,Z980,Z980⟩,Z1593,Z2329⟩,⟨⟨Z460,Z3417,Z460,Z460⟩,⟨(R u71 Z1156 71),Z3994,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,Z2415⟩,⟨⟨Z633,Z3614,Z633,Z633⟩,⟨Z1386,Z4061,Z1386,Z1386⟩,(R u7 Z1976 7),Z2639⟩,⟨⟨Z789,Z3816,Z789,Z789⟩,⟨Z1488,Z4139,Z1488,Z1488⟩,(R Z2164 u122 122),(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u52 Z2878 52),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3866,Z856,Z856⟩,⟨Z1517,(R Z4159 u53 53),Z1517,Z1517⟩,Z2211⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3302,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3946,Z1048,Z1048⟩,Z1637,Z2359⟩,⟨⟨Z522,Z3470,Z522,Z522⟩,⟨(R u57 Z1234 57),Z4014,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1863,Z2450⟩,⟨⟨(R u70 Z677 70),Z3665,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1411 91),Z4095,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2033,(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z3895,Z894,Z894⟩,Z1537,Z2268⟩,⟨⟨Z391,Z3324,Z391,Z391⟩,⟨(R u70 Z1091 70),Z3964,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),Z2379⟩,⟨⟨Z566,Z3519,Z566,Z566⟩,⟨(R Z1293 u58 58),Z4031,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1909 6),Z2486⟩,⟨⟨(R u71 Z720 71),Z3721,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1434,(R Z4111 u100 100),Z1434,Z1434⟩,(R u57 Z2083 57),Z2764⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3198,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u91 Z939 91),Z3914,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1570,Z2306⟩,⟨⟨Z434,Z3378,Z434,Z434⟩,⟨(R u7 Z1129 7),Z3980,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,Z2396⟩,⟨⟨Z610,Z3583,Z610,Z610⟩,⟨(R u91 Z1354 91),Z4049,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u70 Z1949 70),Z2586⟩,⟨⟨Z758,Z3760,Z758,Z758⟩,⟨Z1468,(R Z4127 u53 53),Z1468,Z1468⟩,(R (R Z2141 u44 44) u58 58),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3245,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1001 u116 116),(R Z3930 u53 53),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1604,Z2333⟩,⟨⟨Z469,Z3425,Z469,Z469⟩,⟨Z1172,Z3998,Z1172,Z1172⟩,Z1784,Z2420⟩,⟨⟨(R u6 Z642 6),Z3620,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1390,Z4079,Z1390,Z1390⟩,(R u71 Z1988 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3825,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1493,(R Z4143 u120 120),Z1493,Z1493⟩,(R Z2169 u122 122),Z2846⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471140 ok2471140)
