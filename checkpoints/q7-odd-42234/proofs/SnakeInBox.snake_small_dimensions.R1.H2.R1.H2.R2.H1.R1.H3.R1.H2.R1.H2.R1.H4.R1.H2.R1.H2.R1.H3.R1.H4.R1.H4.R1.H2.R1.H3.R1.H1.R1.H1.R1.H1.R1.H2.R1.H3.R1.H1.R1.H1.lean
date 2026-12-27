import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2472829 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 141303956250849) (lf 548869) (lf 548869)) (node (lf 1333088032240467976) (lf 15704342535) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 117111478853827) (lf 1008928926440472734)) (node (node (lf 1319057) (lf 3227943) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 128654940913716) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769480) (lf 131407277777063)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396149973036613654) (lf 136353804124246) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 62127843418185) (lf 110016824881924623630434348)) (node (node (lf 3422871587) (lf 3441009) (lf 3422871587) (lf 3422871587)) (lf 106115691372719) (lf 119311441764553) (lf 141303419347153))) (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 1786001) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56629748359235) (lf 141302345490593)) (node (node (lf 46730922074131) (lf 3195187) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446953) (lf 138550679928886) (lf 62126769446953) (lf 62126769446953)) (lf 1679437) (lf 136904835915977)) (node (node (lf 12684894365) (lf 3490135) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184565) (lf 128658162139236) (lf 136902151184565) (lf 136902151184565)) (lf 8855446076609906966672) (lf 9298240007368016167084)) (node (node (lf 88255274378863047984037892) (lf 3539321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441187618913386528) (lf 14967070923) (lf 3080313))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 3020251173) (lf 1785880) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 6778806307)) (node (node (lf 954862087519248516) (lf 3162431) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8855301943827363070096) (lf 14631305280) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906513101) (lf 9150634525732254580904)) (node (node (lf 14966595743) (lf 3473761) (lf 14966595743) (lf 14966595743)) (lf 11658630518499183001628) (lf 1531270608053633044) (lf 7449960495)) (node (node (lf 1368103) (lf 1523845) (lf 1368103) (lf 1368103)) (lf 7121298999747529801888) (lf 123709890977949) (lf 2072795))) (node (node (node (lf 647185) (lf 3490073) (lf 647185) (lf 647185)) (node (lf 15906218149) (lf 125355600674856) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 130307766132933)) (node (node (lf 963857191810515078) (lf 3227973) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916265447573) (lf 138551887888456) (lf 103916265447573) (lf 103916265447573)) (lf 14027448523) (lf 62129722712165)) (node (node (lf 87045020344130017658339344) (lf 3359083) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9298023808194401697964) (lf 52232641372183) (lf 1974385)) (node (node (lf 127005338443943) (lf 16912523388) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 53332690001951) (lf 16980484285)))) (node (node (node (node (lf 548899) (lf 1157563659344281824) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 16912539772) (lf 92919941079177) (lf 92919941079177)) (lf 125908377182403) (lf 53332690051105)) (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 12483739702) (lf 16040452267) (lf 16040452267)) (lf 1486246156383649867) (lf 130857454854310)) (node (node (lf 1286173) (lf 3162451) (lf 1286173) (lf 1286173)) (node (lf 104465954168998) (lf 15436824678) (lf 104465954168998) (lf 104465954168998)) (lf 101553901283135817486237712) (lf 139104127639781)) (node (node (lf 11476967587) (lf 3539313) (lf 11476967587) (lf 11476967587)) (lf 864796144299327662) (lf 136903762043081) (lf 132506789224625))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 15704342545) (lf 102815948431523) (lf 102815948431523)) (lf 56630151012419) (lf 123709890896033)) (node (node (lf 46731190542357) (lf 3424565) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645356941328) (lf 14362820694) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 5436448837) (lf 132506789388489)) (node (node (lf 14832607389) (lf 3244381) (lf 14832607389) (lf 14832607389)) (node (lf 1116994424628740264) (lf 128658296356966) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 5704933443) (lf 62129856929895)) (node (node (lf 125905424130211) (lf 3391869) (lf 125905424130211) (lf 125905424130211)) (lf 141300197744825) (lf 53332555767885) (lf 3080313))) (node (node (node (lf 79791760605864921497911300) (lf 3293455) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315267629) (lf 15704342552) (lf 7315267629) (lf 7315267629)) (lf 7896134315035445444742) (lf 7181459523)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 128655746220096) (lf 3691405347) (lf 3691405347)) (lf 8707854109071898132676) (lf 61030211084387)) (node (node (lf 12819095703) (lf 3375461) (lf 12819095703) (lf 12819095703)) (lf 106115557187757) (lf 121510599237781) (lf 132507192090855)) (node (node (lf 30239724216359) (lf 1785861) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933327044768) (lf 123709890928845) (lf 1794235))) (node (node (node (lf 9961593105864873607174) (lf 3211553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719403) (lf 136350717116456) (lf 3288719403) (lf 3288719403)) (lf 119310502125705) (lf 129757943210180)) (node (node (lf 13745439023113) (lf 3227975) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366442524820) (lf 125358553464916) (lf 103366442524820) (lf 103366442524820)) (lf 13893198023) (lf 59930565189709)) (node (node (lf 123708011454623) (lf 3178861) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 1540282755446259734) (lf 1657386792662171696)) (node (node (lf 127005875298467) (lf 1523719) (lf 127005875298467) (lf 127005875298467)) (lf 55530236715075) (lf 6376054815) (lf 7449862207)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 12214255633) (lf 128105521160359) (lf 128105521160359)) (lf 125908377247941) (lf 1585320401457348640)) (node (node (lf 5570224147) (lf 3162411) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 130857387475110)) (node (node (lf 4093878293) (lf 3424597) (lf 4093878293) (lf 4093878293)) (node (lf 104465886920854) (lf 16913219708) (lf 104465886920854) (lf 104465886920854)) (lf 132505178595529) (lf 139104396091621)) (node (node (lf 29139809902627) (lf 3473779) (lf 29139809902627) (lf 29139809902627)) (lf 1581121) (lf 136904298930377) (lf 9445818464107209818288))) (node (node (node (lf 73735) (lf 3211529) (lf 73735) (lf 73735)) (node (lf 129205167055019) (lf 11274616856) (lf 129205167055019) (lf 129205167055019)) (lf 98531217785703672605851654) (lf 8302034753247350751392)) (node (node (lf 83418980732527781374738436) (lf 3359031) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 15436562534) (lf 106114751766697) (lf 106114751766697)) (lf 7315497029) (lf 128108474212521)) (node (node (lf 4228128799) (lf 3211615) (lf 4228128799) (lf 4228128799)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 12470386349580669698066) (lf 62129856897103)) (node (node (lf 99517413531813) (lf 3506557) (lf 99517413531813) (lf 99517413531813)) (lf 106115557171361) (lf 68725987057693) (lf 136904835801273))) (node (node (node (lf 368669) (lf 3277077) (lf 368669) (lf 368669)) (node (lf 11879686315) (lf 98967321215016) (lf 11879686315) (lf 11879686315)) (lf 44535120453701) (lf 59930162520101)) (node (node (lf 47832447049751) (lf 3473729) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834789) (lf 117661166649416) (lf 33538661834789) (lf 33538661834789)) (lf 6376005711) (lf 13355938164705535279146)) (node (node (lf 1318945) (lf 3506533) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 990910679573102740) (lf 132507192058031)) (node (node (lf 56628540137507) (lf 15301910628) (lf 56628540137507) (lf 56628540137507)) (lf 5033730115) (lf 139103322218653) (lf 208915598770268))) (node (node (node (lf 1433759) (lf 3359011) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 105565196386356) (lf 3154468903) (lf 3154468903)) (lf 119310502109321) (lf 1062977070777794724)) (node (node (lf 1261025489527685128) (lf 3424585) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (lf 16040714439) (lf 68727060930661)) (node (node (lf 1008911880453079184) (lf 3342701) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 4362592303) (lf 122609976533143) (lf 141303419363565)) (node (node (lf 8486322024707362447494) (lf 14362001415) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 46734412161093) (lf 123710025195679) (lf 7382745150)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 13422362641) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172895966150788) (lf 123710025212065)) (node (node (lf 10403111059) (lf 3178801) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 126456051843126) (lf 62126769446959) (lf 62126769446959)) (lf 129207314800843) (lf 128108608659625)) (node (node (lf 10537361557) (lf 3359063) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719529) (lf 131956428636256) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 55528357437477) (lf 3424633) (lf 55528357437477) (lf 55528357437477)) (lf 35738221944865) (lf 1117015867454570696) (lf 811059))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 1053944578930204834) (lf 12885426200) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007083520195) (lf 9445746396616225063072)) (node (node (lf 117110136283283) (lf 3506487) (lf 117110136283283) (lf 117110136283283)) (node (lf 7084346957107568115856) (lf 16912957564) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14832738507) (lf 136904835670185)) (node (node (lf 6375858207) (lf 3342687) (lf 6375858207) (lf 6375858207)) (node (lf 68723839311917) (lf 138554572243056) (lf 68723839311917) (lf 68723839311917)) (lf 46734814781461) (lf 7449960551)) (node (node (lf 6641602578041397330052) (lf 11274616837) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197728417) (lf 12839492374438441746460) (lf 136904768684216))) (node (node (node (lf 1417373) (lf 3375385) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 116559507521576) (lf 11879686309) (lf 11879686309)) (lf 1477220814650114056) (lf 1603340847750594596)) (node (node (lf 118208171532435) (lf 3359043) (lf 118208171532435) (lf 118208171532435)) (node (lf 1387141674136125460) (lf 126457259802696) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 7449731147) (lf 131407546245323)) (node (node (lf 35736342732825) (lf 3424615) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472877) (lf 990910679573102740) (lf 1080995317913796782)) (node (node (lf 88859811120685952352403462) (lf 16107044869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6644359235) (lf 9298167940976408625308) (lf 1711436585126035516))) (node (node (node (lf 139273) (lf 3195173) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 14631206964) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769540) (lf 1612345298024710182)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 125358687682646) (lf 34638307581975) (lf 34638307581975)) (lf 53331750412361) (lf 68727060930605)) (node (node (lf 2885984291) (lf 3309935) (lf 2885984291) (lf 2885984291)) (lf 11732417495893667069982) (lf 118761685827734) (lf 132507191877809)) (node (node (lf 22542605918217) (lf 15301640199) (lf 22542605918217) (lf 22542605918217)) (lf 97926090784102505085681668) (lf 122610245099679) (lf 141304224751809))))) (node (node (node (node (node (lf 155655) (lf 141303956250817) (lf 155655) (lf 155655)) (node (lf 1333091880732508168) (lf 16107044871) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 125907571876035) (lf 1004422578034032798)) (node (node (lf 1450129) (lf 3309863) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 131953475846196) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443753096) (lf 128108608413863)) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091751) (lf 138552827412566) (lf 105015777091751) (lf 105015777091751)) (lf 62128917192781) (lf 132507057873125)) (node (node (lf 6644097059) (lf 3457393) (lf 6644097059) (lf 6644097059)) (lf 106115691372703) (lf 136903762043093) (lf 132507057660081))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 15033171985) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47834058006599) (lf 141302345474265)) (node (node (lf 46731190509587) (lf 3309875) (lf 46731190509587) (lf 46731190509587)) (node (lf 91880723694654925561987088) (lf 12886425664) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5167996997) (lf 136904835915945)) (node (node (lf 14832378013) (lf 3539287) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280873) (lf 131956697071716) (lf 136901614280873) (lf 136901614280873)) (lf 8855446076609906933904) (lf 9298240007368015970476)) (node (node (lf 88255274414894044026257412) (lf 3187075) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 141300197744829) (lf 14967070875) (lf 3080313))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009387) (lf 15033171992) (lf 4094009387) (lf 4094009387)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 1237015) (lf 3211583) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (lf 14832738501) (lf 9150666052579047833768)) (node (node (lf 10671579287) (lf 3490145) (lf 10671579287) (lf 10671579287)) (lf 11658900736126696652828) (lf 12544200348022960848916) (lf 7449927759)) (node (node (lf 25841275035683) (lf 12885426181) (lf 25841275035683) (lf 25841275035683)) (lf 9445602264933595545776) (lf 121510733455565) (lf 2072763))) (node (node (node (lf 385055) (lf 3522841) (lf 385055) (lf 385055)) (node (lf 15906349229) (lf 126455112319016) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 130307766132901)) (node (node (lf 963870385950048390) (lf 3342661) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101716973625493) (lf 117661971955796) (lf 101716973625493) (lf 101716973625493)) (lf 14027448519) (lf 68727060930667)) (node (node (lf 87046200935750735069642768) (lf 3391851) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9298023808194401697948) (lf 1540282755446358086) (lf 62129856946257)) (node (node (lf 127005875314855) (lf 196615) (lf 127005875314855) (lf 127005875314855)) (lf 111063963566275) (lf 6510338127) (lf 141304224653533)))) (node (node (node (node (lf 9518817198302440767492) (lf 1157563659344281792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222823) (lf 196625) (lf 101716705222823) (lf 101716705222823)) (lf 117111747322053) (lf 53332689952801)) (node (node (lf 3422724115) (lf 3457321) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 105565330604086) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 1071984270166769830)) (node (node (lf 2214830101) (lf 3277139) (lf 2214830101) (lf 2214830101)) (node (lf 104465954168982) (lf 15705260138) (lf 104465954168982) (lf 104465954168982)) (lf 101553901350691461298487312) (lf 130307900350669)) (node (node (lf 11476983971) (lf 3359091) (lf 11476983971) (lf 11476983971)) (lf 864796144299327646) (lf 123709622493385) (lf 9445818464107210014928))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 129204227498147) (lf 16107044881) (lf 129204227498147) (lf 129204227498147)) (lf 56630687883331) (lf 141302345441489)) (node (node (lf 46732801155093) (lf 3473717) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 1786042) (lf 106114751783085) (lf 106114751783085)) (lf 6241787981) (lf 132506789388457)) (node (node (lf 8117414157133615939732) (lf 3277149) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116998273120780456) (lf 131956831289446) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 5704933395) (lf 7584211051)) (node (node (lf 99517413499043) (lf 3416479) (lf 99517413499043) (lf 99517413499043)) (lf 106115691323553) (lf 68725987057749) (lf 141303956185305))) (node (node (node (lf 756683911430455428) (lf 3326223) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094009381) (lf 16107044888) (lf 4094009381) (lf 4094009381)) (lf 8486430125394151096454) (lf 7181459491)) (node (node (lf 47830836387863) (lf 3375425) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405331) (lf 131954281152576) (lf 3691405331) (lf 3691405331)) (lf 1695823) (lf 61030211084331)) (node (node (lf 14966579351) (lf 3391845) (lf 14966579351) (lf 14966579351)) (lf 106115557187741) (lf 119311307415701) (lf 132507192090831)) (node (node (lf 56628003282983) (lf 1785989) (lf 56628003282983) (lf 56628003282983)) (lf 9445602263833815416992) (lf 139103322218709) (lf 138554170359994))) (node (node (node (lf 1302663) (lf 3244321) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 138549740404776) (lf 3288719399) (lf 3288719399)) (lf 119311039013061) (lf 129757943210148)) (node (node (lf 18143619751945) (lf 3342663) (lf 18143619751945) (lf 18143619751945)) (node (lf 101167217803412) (lf 126458065109076) (lf 101167217803412) (lf 101167217803412)) (lf 14966972619) (lf 59930565189677)) (node (node (lf 123708011454621) (lf 3195245) (lf 123708011454621) (lf 123708011454621)) (lf 35738356211759) (lf 122610110881991) (lf 13577312605488510795824)) (node (node (lf 127005875364007) (lf 1523847) (lf 127005875364007) (lf 127005875364007)) (lf 46734412128323) (lf 12913153249393488019486) (lf 901214)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 1523729) (lf 101716705222821) (lf 101716705222821)) (lf 7822338331541218279556) (lf 1585320401457250336)) (node (node (lf 82814444134824463330082835) (lf 3195179) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 14631223350) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 132506789404901)) (node (node (lf 6241361941) (lf 3473749) (lf 6241361941) (lf 6241361941)) (node (lf 106115288719541) (lf 125359358771296) (lf 106115288719541) (lf 106115288719541)) (lf 132506252353743) (lf 132507057823949)) (node (node (lf 55528088969251) (lf 3252619) (lf 55528088969251) (lf 55528088969251)) (lf 35738356260913) (lf 1008925627905638600) (lf 9445818464106941382832))) (node (node (node (lf 188423) (lf 3227913) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 12080021528) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217821735768159698950) (lf 9445746397716005191840)) (node (node (lf 83418980840616371454885892) (lf 3408183) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030833321) (lf 15704997994) (lf 132503030833321) (lf 132503030833321)) (lf 7315628109) (lf 136905372803273)) (node (node (lf 6375612447) (lf 3244383) (lf 6375612447) (lf 6375612447)) (node (lf 35738221977645) (lf 136355146301546) (lf 35738221977645) (lf 35738221977645)) (lf 1744981) (lf 62129856897071)) (node (node (lf 125905692598437) (lf 3539325) (lf 125905692598437) (lf 125905692598437)) (lf 141300197728441) (lf 68725718556749) (lf 140754200363224))) (node (node (node (lf 630813) (lf 3162391) (lf 630813) (lf 630813)) (node (lf 11611234469) (lf 100066832859176) (lf 11611234469) (lf 11611234469)) (lf 40136939708425) (lf 55531981545509)) (node (node (lf 84022336846697872777953286) (lf 3506497) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 14631370824) (lf 29140480991253) (lf 29140480991253)) (lf 7449747535) (lf 13355929156955920744490)) (node (node (lf 35736342749209) (lf 3539301) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138605) (lf 120960776315028) (lf 131407411994831)) (node (node (lf 56628540203047) (lf 15435874309) (lf 56628540203047) (lf 56628540203047)) (lf 5570601027) (lf 139103053717709) (lf 208915598770236))) (node (node (node (lf 1695903) (lf 3424547) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 109963242962996) (lf 4228243499) (lf 4228243499)) (lf 128106595131529) (lf 1892455)) (node (node (lf 1261025489527668744) (lf 3457353) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638307680295) (lf 138552693194836) (lf 34638307680295) (lf 34638307680295)) (lf 16040845519) (lf 62129722662989)) (node (node (lf 1008911880453062800) (lf 3162479) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 4362592287) (lf 122060287959238) (lf 132507192107217)) (node (node (lf 8486322024707295297670) (lf 1785863) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530505183301) (lf 123710025162959) (lf 7382745150)))) (node (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 14227767313) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172896167501956) (lf 141302345490649)) (node (node (lf 84672462880915) (lf 3211569) (lf 84672462880915) (lf 84672462880915)) (node (lf 35737416605737) (lf 128655075131446) (lf 35737416605737) (lf 35737416605737)) (lf 981897982156300482) (lf 136905372803303)) (node (node (lf 12684861595) (lf 3408215) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (lf 132506252353737) (lf 139104127590605)) (node (node (lf 55528894308389) (lf 3449251) (lf 55528894308389) (lf 55528894308389)) (lf 1441187619047702576) (lf 1117015867454554312) (lf 679987))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 1053944579064422562) (lf 13422362648) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393167559) (lf 6913040483)) (node (node (lf 117110136348821) (lf 3522871) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855234388183685070992) (lf 109964048269376) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480331) (lf 9150666052579048063176)) (node (node (lf 10805829787) (lf 3375457) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311901) (lf 138555109113976) (lf 68723839311901) (lf 68723839311901)) (lf 51132995510293) (lf 61030076833871)) (node (node (lf 8412490009117514285188) (lf 12080021509) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115288670369) (lf 123709890978005) (lf 1153058409375531192))) (node (node (node (lf 1679517) (lf 3408153) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 117659019165736) (lf 12685025453) (lf 12685025453)) (lf 1477224663142154248) (lf 1603336999258325028)) (node (node (lf 118209782145171) (lf 3391811) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387137825643986964) (lf 128656283091016) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6375989319) (lf 131407546245291)) (node (node (lf 53328528777241) (lf 3457383) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472861) (lf 1761367) (lf 1080995317913600174)) (node (node (lf 100616656707747) (lf 16107217008) (lf 100616656707747) (lf 100616656707747)) (lf 97322144410151951708749891) (lf 1826911) (lf 17249050861))) (node (node (node (lf 270353) (lf 3227941) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 123157382692916) (lf 7449600047) (lf 7449600047)) (lf 7969930299079227113608) (lf 1612349146650951718)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149973036711974) (lf 126458199326806) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 62127843434569) (lf 68726792429645)) (node (node (lf 3422855203) (lf 3342703) (lf 3422855203) (lf 3422855203)) (lf 106115691405495) (lf 999917878962077846) (lf 141303419347177)) (node (node (lf 26940786663433) (lf 15301927012) (lf 26940786663433) (lf 26940786663433)) (lf 97926681079912863791333380) (lf 1008928926708973774) (lf 141304224686305))))) (node (node (node (node (node (lf 286739) (lf 141303956119745) (lf 286739) (lf 286739)) (node (lf 1333091880732491784) (lf 16107233392) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 117111747289283) (lf 1843297)) (node (node (lf 1712273) (lf 3375401) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 136351522422836) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 131407143297191)) (node (node (lf 837756402579759250) (lf 3244369) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107859607) (lf 15034171488) (lf 101717107859607) (lf 101717107859607)) (lf 62128917192777) (lf 132507057873101)) (node (node (lf 87650737709102135901454371) (lf 3482023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911309487) (lf 123709622509769) (lf 141303419314385))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 1342097980676988962) (lf 15301640209) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630151028807) (lf 123709890961569)) (node (node (lf 46732801122323) (lf 3375413) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494582086001678942224) (lf 13423296584) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6241755211) (lf 128108608430249)) (node (node (lf 12684861589) (lf 3178845) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184553) (lf 136354743648356) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609772716176) (lf 9298226494919463764140)) (node (node (lf 88255274414894044227608580) (lf 3219847) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 106115691389105) (lf 999920078253801626) (lf 3080313))) (node (node (node (lf 79790579942186610048679940) (lf 3244303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288703013) (lf 15301640216) (lf 3288703013) (lf 3288703013)) (lf 127008023044291) (lf 6913024067)) (node (node (lf 30238247673875) (lf 3277119) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187619) (lf 125357211287616) (lf 3557187619) (lf 3557187619)) (lf 15906480325) (lf 9150666052578913616040)) (node (node (lf 12819095707) (lf 3514795) (lf 12819095707) (lf 12819095707)) (lf 11658900734476825231388) (lf 1531274456545656852) (lf 7449927727)) (node (node (lf 30239321546787) (lf 14227767301) (lf 30239321546787) (lf 30239321546787)) (lf 9445602264933595545760) (lf 139103053766869) (lf 1925339))) (node (node (node (lf 647199) (lf 3162395) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 128654135607336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013063) (lf 128108474179749)) (node (node (lf 963870386419851398) (lf 3162439) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 103915996881045) (lf 14631469140) (lf 103915996881045) (lf 103915996881045)) (lf 14966989007) (lf 62129722712141)) (node (node (lf 87046201075363972919820304) (lf 3441003) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9298023808194401632412) (lf 1540282755446358038) (lf 62129856716849)) (node (node (lf 100617059360931) (lf 12080021511) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 6510338079) (lf 141304224522429)))) (node (node (node (node (lf 1204357) (lf 1157563659344150720) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 11274616849) (lf 128104984289447) (lf 128104984289447)) (lf 125907840344261) (lf 53332555735073)) (node (node (lf 5570207763) (lf 3506473) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 127558852591782)) (node (node (lf 4093911069) (lf 3375445) (lf 4093911069) (lf 4093911069)) (node (lf 101167352037526) (lf 16107913328) (lf 101167352037526) (lf 101167352037526)) (lf 114912858317001) (lf 130307900350637)) (node (node (lf 93469629776035) (lf 3391859) (lf 93469629776035) (lf 93469629776035)) (lf 864796144299262110) (lf 136904298930389) (lf 9445818464107210014896))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 102816082649251) (lf 16643981329) (lf 102816082649251) (lf 102816082649251)) (lf 56630687948871) (lf 123709622460577)) (node (node (lf 46732801187861) (lf 3506485) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783081) (lf 15033909344) (lf 106114751783081) (lf 106114751783081)) (lf 7315529805) (lf 136904835899593)) (node (node (lf 1302559) (lf 3342685) (lf 1302559) (lf 1302559)) (node (lf 1116998273120764072) (lf 136354877866086) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 5839151171) (lf 62129856929839)) (node (node (lf 125905692565667) (lf 3441021) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744817) (lf 53332555767837) (lf 141303956185273))) (node (node (node (lf 900799099506311300) (lf 3391763) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234853) (lf 16643981336) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 1876069)) (node (node (lf 47832447000599) (lf 3408193) (lf 47832447000599) (lf 47832447000599)) (node (lf 11289650596080848748562) (lf 138551351017536) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 5436465227) (lf 13355938164705535475786)) (node (node (lf 14966841503) (lf 3424613) (lf 14966841503) (lf 14966841503)) (lf 139101174472891) (lf 121510330671253) (lf 132507192090799)) (node (node (lf 56628540153895) (lf 15033171973) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 123709890928797) (lf 2072701))) (node (node (node (lf 1433735) (lf 3277089) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 100067638165556) (lf 4228259887) (lf 4228259887)) (lf 128107132035269) (lf 127558718357668)) (node (node (lf 1261025489527685140) (lf 3375433) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103366241058964) (lf 128657088397396) (lf 103366241058964) (lf 103366241058964)) (lf 16040714443) (lf 68726792478797)) (node (node (lf 864779649745649808) (lf 3244397) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738356211743) (lf 122610110881943) (lf 1657386792661942320)) (node (node (lf 6715398561535624495238) (lf 12885426183) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530505150531) (lf 123710025195735) (lf 901182)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 1523857) (lf 128104984289445) (lf 128104984289445)) (lf 8412634141899923931268) (lf 1585320401323032608)) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 123157516910646) (lf 35737416622121) (lf 35737416622121)) (lf 120410416439491) (lf 136904835916005)) (node (node (lf 6241624093) (lf 3490133) (lf 6241624093) (lf 6241624093)) (node (lf 101717107974313) (lf 126458870415456) (lf 101717107974313) (lf 101717107974313)) (lf 123709085556937) (lf 132507057823917)) (node (node (lf 55528894275619) (lf 3375481) (lf 55528894275619) (lf 55528894275619)) (lf 35738356260897) (lf 1117015867454570708) (lf 9445818463007429755056))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 1053937981860438178) (lf 12214255640) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 9445746397716005126304)) (node (node (lf 99516339626131) (lf 3424567) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 16107651184) (lf 132504104607917) (lf 132504104607917)) (lf 14027432139) (lf 136905372803241)) (node (node (lf 4228112407) (lf 3277151) (lf 4228112407) (lf 4228112407)) (node (lf 35738221977629) (lf 138554169589866) (lf 35738221977629) (lf 35738221977629)) (lf 51132995625029) (lf 7584211023)) (node (node (lf 125906229469349) (lf 3383707) (lf 125906229469349) (lf 125906229469349)) (lf 106115557105825) (lf 68725718556701) (lf 140754200363192))) (node (node (node (lf 630829) (lf 3227927) (lf 630829) (lf 630829)) (node (lf 12684992683) (lf 12483625000) (lf 12684992683) (lf 12684992683)) (lf 44535120453641) (lf 59930162274341)) (node (node (lf 84023517546408279781031942) (lf 3522881) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538661720085) (lf 123158724870216) (lf 33538661720085) (lf 33538661720085)) (lf 5302214727) (lf 13355938164155175485482)) (node (node (lf 53328528793625) (lf 3359079) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138589) (lf 118761551593620) (lf 131407411994799)) (node (node (lf 88858040197222780681601030) (lf 15436128358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033746499) (lf 139103053717661) (lf 208915598639164))) (node (node (node (lf 1695919) (lf 3457315) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 116560312827956) (lf 7449468971) (lf 7449468971)) (lf 128107668971721) (lf 1612349146651181126)) (node (node (lf 155033153011739) (lf 3490121) (lf 155033153011739) (lf 155033153011739)) (node (lf 34638307680279) (lf 14631485526) (lf 34638307680279) (lf 34638307680279)) (lf 8781650092566125297862) (lf 62129722662957)) (node (node (lf 1335331) (lf 3211631) (lf 1335331) (lf 1335331)) (lf 4228309039) (lf 999917878962077846) (lf 132507192107185)) (node (node (lf 1384489) (lf 1785991) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 123710025162911) (lf 141304224751857)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 8560081976655523119240) (lf 14362001425) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 141302345490641)) (node (node (lf 1220629) (lf 3244337) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 131953610063926) (lf 62125695672361) (lf 62125695672361)) (lf 1053955576194228418) (lf 132506789404873)) (node (node (lf 14832345243) (lf 3424599) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297257) (lf 138553498501216) (lf 136901614297257) (lf 136901614297257)) (lf 8265082710607389065360) (lf 139104127590573)) (node (node (lf 55528894341157) (lf 3473785) (lf 55528894341157) (lf 55528894341157)) (lf 1441187619047702560) (lf 14967087323) (lf 203416228479026))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 14227767320) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 7181475939)) (node (node (lf 810733704834072708) (lf 3178813) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855301943827497320592) (lf 116561118134336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027432133) (lf 9150666052579048063144)) (node (node (lf 10805829783) (lf 3408225) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 1531274456545771588) (lf 61030076833839)) (node (node (lf 8412526037914533249156) (lf 12214255621) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197695649) (lf 123709890977997) (lf 1153058409375531192))) (node (node (node (lf 1679533) (lf 3424537) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 14631108648) (lf 15906250925) (lf 15906250925)) (lf 1477224663142137864) (lf 13134568224772871192612)) (node (node (lf 118209782210711) (lf 3178821) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387141674136010772) (lf 131954818023496) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7449731143) (lf 1071986469458493610)) (node (node (lf 53330676293661) (lf 3506535) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971885) (lf 52232641470535) (lf 1080995317645164718)) (node (node (lf 127004935774371) (lf 16643981317) (lf 127004935774371) (lf 127004935774371)) (lf 13356277955) (lf 53332690001999) (lf 17249050845))) (node (node (node (lf 401425) (lf 3309861) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 125356405981236) (lf 11879702699) (lf 11879702699)) (lf 8560226109437932765320) (lf 13208364209366475784230)) (node (node (lf 102814874558611) (lf 3293515) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149973036711958) (lf 128657222615126) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 62128917192783) (lf 68726792429613)) (node (node (lf 6644080675) (lf 3375473) (lf 6644080675) (lf 6644080675)) (lf 106115691405487) (lf 122060220711062) (lf 132507057856721)) (node (node (lf 26940786647049) (lf 15435874311) (lf 26940786647049) (lf 26940786647049)) (lf 97926681115943859833552900) (lf 1008928926708973726) (lf 141304224686273))))) (node (node (node (node (node (lf 548883) (lf 141303419248833) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 16912449543) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 53332690051153)) (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 138550545711156) (lf 12819226795) (lf 12819226795)) (lf 1486230763086635074) (lf 130857454854342)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 15302606948) (lf 105015642742935) (lf 105015642742935)) (lf 101553310987325458780586000) (lf 132507057873069)) (node (node (lf 11208532131) (lf 3506545) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 136904298930391) (lf 141303419314353))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 1342130966160048171) (lf 15435874321) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 56630687899719) (lf 141302345474257)) (node (node (lf 29139004497941) (lf 3391797) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491191824) (lf 14228602964) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7315497035) (lf 136905372803301)) (node (node (lf 14832345237) (lf 3195229) (lf 14832345237) (lf 14832345237)) (node (lf 864792845495992488) (lf 138553766936676) (lf 864792845495992488) (lf 864792845495992488)) (lf 5839167571) (lf 1957999)) (node (node (lf 99517145063587) (lf 3375485) (lf 99517145063587) (lf 99517145063587)) (lf 106115691389089) (lf 1810525) (lf 3080313))) (node (node (node (lf 79791760533807327459983364) (lf 3260687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094042157) (lf 15435874328) (lf 4094042157) (lf 4094042157)) (lf 127008023109831) (lf 6913024035)) (node (node (lf 47830433718291) (lf 3309887) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 126456722931776) (lf 3557187603) (lf 3557187603)) (lf 15906611405) (lf 1925227)) (node (node (lf 14966579355) (lf 3539297) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 121510599237829) (lf 110620845065368920025317422)) (node (node (lf 56627600613411) (lf 14362001413) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595480224) (lf 121510733455517) (lf 1925307))) (node (node (node (lf 647215) (lf 3178785) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 131952670539816) (lf 1433647) (lf 1433647)) (lf 128107132035271) (lf 130307497435301)) (node (node (lf 18143619768341) (lf 3211591) (lf 18143619768341) (lf 18143619768341)) (node (lf 103366442524836) (lf 123159530176596) (lf 103366442524836) (lf 103366442524836)) (lf 16040730831) (lf 68726792478821)) (node (node (lf 106113677910173) (lf 3457387) (lf 106113677910173) (lf 106113677910173)) (lf 9298010295745849426076) (lf 1540278906820018198) (lf 1657386792662171728)) (node (node (lf 127005338427555) (lf 12214255623) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692867) (lf 6376054863) (lf 1153060608667254972)))) (node (node (node (node (lf 1335429) (lf 1157563658807279808) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 12080021521) (lf 101716168335497) (lf 101716168335497)) (lf 125908377215173) (lf 1585320401457348688)) (node (node (lf 3422740499) (lf 3522857) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 6241394717) (lf 3391829) (lf 6241394717) (lf 6241394717)) (node (lf 855785096552431766) (lf 16644784248) (lf 855785096552431766) (lf 855785096552431766)) (lf 123709085573321) (lf 139104127639757)) (node (node (lf 1351717) (lf 3424627) (lf 1351717) (lf 1351717)) (lf 860289795624386718) (lf 136903762026697) (lf 8892402629997261095088))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 129204361715875) (lf 16912449553) (lf 129204361715875) (lf 129204361715875)) (lf 98530627489893313900199942) (lf 9445746397716005191888)) (node (node (lf 83417800140907063963435012) (lf 3522869) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 15302344804) (lf 132504104607919) (lf 132504104607919)) (lf 6241755205) (lf 136904835899561)) (node (node (lf 2214846487) (lf 3162463) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 138553901154406) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839151123) (lf 7584211047)) (node (node (lf 125906229436579) (lf 3473789) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744801) (lf 68725987057741) (lf 141303956054201))) (node (node (node (lf 237573) (lf 3227925) (lf 237573) (lf 237573)) (node (lf 7315365933) (lf 16912449560) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 59930162520133)) (node (node (lf 47832446984211) (lf 3440961) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 13355938164705535475754)) (node (node (lf 8191210140627843104918) (lf 3457381) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 120960776315076) (lf 132507192058063)) (node (node (lf 56628003266595) (lf 15301640197) (lf 56628003266595) (lf 56628003266595)) (lf 4765294659) (lf 139103322218701) (lf 68726792364093))) (node (node (node (lf 1695879) (lf 3326241) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 12483723316) (lf 7449485359) (lf 7449485359)) (lf 128107668906181) (lf 129757741613220)) (node (node (lf 1261021641035644936) (lf 3408201) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 846777897163456660) (lf 131955623329876) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972615) (lf 68726792478765)) (node (node (lf 1008894837821505680) (lf 3309933) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4362592311) (lf 119311441649815) (lf 1657386792527724592)) (node (node (lf 8486285992611741450374) (lf 14227767303) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042021443) (lf 123710025195727) (lf 770110)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 101716705222793) (lf 12885426193) (lf 101716705222793) (lf 101716705222793)) (lf 8412670170696942895236) (lf 141302345490653)) (node (node (lf 10403094675) (lf 3326251) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 125356540198966) (lf 62125695688745) (lf 62125695688745)) (lf 129206509461699) (lf 128108608659657)) (node (node (lf 10805813403) (lf 3539285) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297269) (lf 128657893703776) (lf 136901614297269) (lf 136901614297269)) (lf 132505178579145) (lf 139104396091597)) (node (node (lf 29140078370853) (lf 3408249) (lf 29140078370853) (lf 29140078370853)) (lf 35738356162593) (lf 1117012018962530504) (lf 811091))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 1053944579064430763) (lf 1523736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118210990497987) (lf 9445746397715736690848)) (node (node (lf 117108525670547) (lf 3473719) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607913) (lf 16644522104) (lf 132504104607913) (lf 132504104607913)) (lf 13758980293) (lf 132506789159081)) (node (node (lf 6375596055) (lf 3318163) (lf 6375596055) (lf 6375596055)) (node (lf 68723839311925) (lf 136355548954736) (lf 68723839311925) (lf 68723839311925)) (lf 51132995624981) (lf 7584210991)) (node (node (lf 125906229502117) (lf 196613) (lf 125906229502117) (lf 125906229502117)) (lf 141300197728433) (lf 12839366271999003951132) (lf 140754200232120))) (node (node (node (lf 9887797121271134814212) (lf 3277079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218155) (lf 109962437656616) (lf 15906218155) (lf 15906218155)) (lf 1477224663142154308) (lf 1603340847750594628)) (node (node (lf 100615985488019) (lf 3547567) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387141674136125476) (lf 125357748158536) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 6375989323) (lf 16040960235)) (node (node (lf 53330676293663) (lf 3408231) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472885) (lf 120960574849172) (lf 1080995317913796814)) (node (node (lf 88859811084653856798556166) (lf 15704342533) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570617411) (lf 9298167940976811278492) (lf 1711436585126035516))) (node (node (node (lf 927837191354318982) (lf 3178789) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 117659824472116) (lf 4228243495) (lf 4228243495)) (lf 119311039013001) (lf 1612349146651181094)) (node (node (lf 87421711769747) (lf 3539273) (lf 87421711769747) (lf 87421711769747)) (node (lf 30239992635415) (lf 123159664394326) (lf 30239992635415) (lf 30239992635415)) (lf 1712209) (lf 68727060930637)) (node (node (lf 2617548835) (lf 3285391) (lf 2617548835) (lf 2617548835)) (lf 4228309023) (lf 122060287959190) (lf 132507192074449)) (node (node (lf 26940786663461) (lf 15033171975) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 122610245099727) (lf 141304224751841)))) (node (node (node (node (lf 873787397950718084) (lf 3326211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118005452542083208) (lf 1785873) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47833655337027) (lf 123710025113761)) (node (node (lf 29138736029715) (lf 3309873) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446957) (lf 136351656640566) (lf 62126769446957) (lf 62126769446957)) (lf 1053962173398221003) (lf 132506789404841)) (node (node (lf 10805813397) (lf 3473751) (lf 10805813397) (lf 10805813397)) (node (lf 106115288703145) (lf 126459138850916) (lf 106115288703145) (lf 106115288703145)) (lf 8855378520966094717072) (lf 9298240007368016167116)) (node (node (lf 88253503491431971867082756) (lf 3506553) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441187619047604256) (lf 14832853195) (lf 2039929))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 3288703019) (lf 14362001432) (lf 3288703019) (lf 3288703019)) (lf 127008023060679) (lf 6778806339)) (node (node (lf 954848892909928580) (lf 3277117) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855301943827497287824) (lf 117660629778496) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14832771277) (lf 8855486620552901755048)) (node (node (lf 12819112095) (lf 3440993) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 1531274456545771540) (lf 7449960527)) (node (node (lf 8412526040113556504708) (lf 1523717) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197630113) (lf 139103322218715) (lf 2072811))) (node (node (node (lf 918828892453732484) (lf 3473689) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992677) (lf 123156577386536) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 1603340847750348836)) (node (node (lf 819742003734659206) (lf 3195205) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447589) (lf 136352864600136) (lf 103916265447589) (lf 103916265447589)) (lf 7449862223) (lf 1941613)) (node (node (lf 53330676293657) (lf 3539303) (lf 53330676293657) (lf 53330676293657)) (lf 139100905971869) (lf 47834326425623) (lf 1076488969238724782)) (node (node (lf 100617059377319) (lf 16912449541) (lf 100617059377319) (lf 100617059377319)) (lf 13624713411) (lf 6510338135) (lf 17249050813))) (node (node (node (lf 663569) (lf 3211559) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 126455917625396) (lf 11879702695) (lf 11879702695)) (lf 8560262138234951729288) (lf 131407277777095)) (node (node (lf 120407060603027) (lf 3342667) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396146124410372118) (lf 131955757547606) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 53331750395977) (lf 110016382146554406048989228)) (node (node (lf 2886000675) (lf 3408241) (lf 2886000675) (lf 2886000675)) (lf 106115691405471) (lf 123709622509781) (lf 132507057856689)) (node (node (lf 1333091880732508196) (lf 15436144742) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 112713432342723) (lf 1008928926708908190) (lf 141304224555201))))))
set_option maxRecDepth 524288 in
private def p2472829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c44da88589a7b02741754d3b8dce1f4a69cc727199934de31e8d358dc2195a699c159014e03b240ac9a5102934c6282872b0ecd34be0af83a09a5b05745b1cb6300d134ae20e8566912f03342b34821912e121c41088fe84eb09d43694d2985860bf2693c6d50d9e129c2434d258dce2d3a691c7391999309e0558c2696ab2d544aa4d218e7219da68fc83500ad34762ed86349a370cdc68ccbe50fa92d165a289989a2f149c68ac0ab0a7d344e1fa86569a230fd45e1865684eb09d4112481397be195a408c8131021343e1b48d0d86620f1a685c4270ac534264cf88290a7d341e19b87d49a0b02ac16c4d038cae34065a2894c99ff1b8c67ec7d117cb2f944d44cfb80d21d1c424893712f123e64d188f886c70f7c25b841886c30d8c02c836099f3061c18282ea98f3146463c4cf786320d6e0f1822086b30d6c1ac4cf5898212f43344cf38ea2079c3444cf186320c2266bc44719ad33be07d85a499db130c2094ceb888a33a4343857d0ea21d3c06e807699d3007422286870d1a1d440f64ce789861062672c7510f25338e02180f299c304f40a483c699bf0d5c1744cdd887a1a1a65fccbf05b5336e2f9862e99b30adc1e148f3930a23ca66bc74f0d0d335636f866899a71c9c3f54cd197b2265a667c1c10d1d33361b787ec999707043444cc9881e15525d7cbaf0ce9331e5ec8544998b07041864cc3905a24642b14cc18bbe32ea65fc2c3137932f62ed8cbb86de1fba48ec99b123932e64da8918996f0a841024cb597322522659c06906f2211c4bb88c4996306d4355866a995f190c656c4270ce932ae012802305862f82654c1b50d561c0c3354c5589a23152616c31f18592fb618f8bec925f268c4974ca7868e0b9a652c2f9073d328e49c884b80d22084425481d908e207449ac9350bd5328661b8c24993f14143094c9d8bbe322264dc955136a23b264cc3690615325e1b487ee992b274c63f89ce9927081c1734c918f361502306c60d08b9323e1ee844a97e7030c5f94c8d862e1ee2645c71300bd223e415888e99131cbc3f54c878e861faa444c99b1111321663b87d499072f7c5cb4c818bc61fc263fc027004a2efa63ec1c1040131ee207866898f31c4c3ca4c4d8e2e313263bcb4311512ebe5d7895c98eb2d0c4884c738e5e31c631d867498df18ec33c4c6d8c761cbc33b4c6b86f60c2a634c1e30d11319e4a5888698cb10fc3434c6383c62452630c28b00ed317e412893e98bb1a6c3d94c5b883a19d262cc3170f6d315e2f1861318ab134c3f54c5386421eda453c9ab114d31462f68576989f23bc4a5c9ab1295313638c805e9897267c430c94510c1312635987b2988f10fc2bd467d8e7219f2622c40b0a9d310e45889b511953106412899890cb268c4324c3f9332266c4674c3d904a26643d14c3b8d722f5a61cc7ef09be1fb261bc369186530d63788b949867177c3f7448b8812122c1f14c318ac613743f54c2f8e6a1faa616c2b7079130ae0138023184d30a64ce895b0ced309e2938540984b0c5c185488b91560804413c8271115308e202854e98431c7402f4c1f8d46307619287b498371d0c60cc5e30fd5305e0c48234982b176c3f54c13932e30464d589a8981f161c606c8050f65302e2c187b89813160c3db4c0783c60c32602c6950f712216458882d1109300e19087b4980316243d94bff96ae22925fec9c90f82277a5fdc72f129619dc5fcc82312ad2fde189830a975b2eb41004885910a08025fac5f90af92fce2bb8bf18bb61fba5f7cb5511612fb615b83ca97d72ddc16b48af905622ba5f4c58717352f9e2a0890f17cb208c5f1c9970f490d661ac805e97c31e9c4cb89ab114e0b6a48ac315061920a6414891497bf15044a7c94f130a244a5eec2db17b724544a288ac97b326ac4874bd786461ee25eacb6b11552f4e388866a97a31cbc3f64bcf863e0d1c5e6c1b505cd2f2e20e868c97931ea433a8bc7973226525e2c65b17872de43d34bc19332266c4c04bbf8c76196a5dec8f3130a2672440c99311012eee18d87b4975b2eb44454bb9937e1f244e44bb7804a008c16d4bb586361eda5d9c43f17412ec634a87b2975f116447ac82911e92eb6413899d0f512eae2c787b2975310b42b184df0ce92e9e1908ba590061ed25d1c43f0d1923a64c988e8974316042bc4b778f4e2ddc4534b9f862e0c325cec69b173720043d94b99936a25525cbc3f50cb52e5631d8658972710442a582ed06aa2e461a9805e971f160c2bb4b8d87a2128c24383fb171723e44d188dc971319b433584c50e2a017a5c3c66d0cd613142094b7f89e22dfa5c2c63d0dc21b3a5c1c1dd0d461a325c0c63d0dce1b324b0c9b512c12dfe147807696fb18f436a4b7b8e522c525bcc94b16ef26ac4cb4b7581a2033c5b84b73916e256e4c2895a96e307440e98b499692002a5b7c09d0a7d2db61f7865696d7209c4a74b69819a0bf25b2cb6512312d9e41188a705b12d96416890c96b7002c0ce8b5a96c7210c5b0c057102f205c41b4b5f8e5219da408c81100152d760058b5b80ae20444d1883496b31e9c17d899516af26d44584b55905a26543d04b5391f2268c4804b518de22d3e19b87d2969b10fc2b94b4b892a0f8a5a4c069102a26944214b47908601a25a2c7d1168720944d64b41931626d44ca4b3f83c61a3259ec1a705d5) (q (ReplayFast.packedGroup 6 0x1122225c03f0895105e01784168a3b021429242c1810a147215fc0850a4102f6042851e805700ac05e40bf805602fa15dc08305750ae604182b882e3020c15f416d81060b02040c08102d9012e0408170807300e40254173810205ca026c039009905be040816e883700fc5bf40df8076037a070c03b01c1039601d80e481c700ec07141f1807a07c20f6c03d03d9104e0178412818300ac06042bd81060af20f9c03d03e507be01e81ee883300bc20c4415805e10520dfc02f083500b601681be837700b40dd41bd805a06f20dcc02d037139860408e609c3312dc70c4363805e0d8a695c6af0f711a3e18082fd03821e6c695868e9d6b094415e4eb382be0e72758c4470d213abe2cb862e9d5b13cc27287929d571e3427387949d5312ac3b34ea7887615ca752c3dd0d19259e4c289669d3b3a743d24ea3841211f25e5c1c117953a8616b88a9933622a274fc1b30cd5258e4d589629d1f045c1e248438bbe39f241bce910e7e01a442189a5106e3a3c37786ed00ad3a764d489969d371c14383805e9d33044c3ea4841908201a274bc25704693a5622a85689d27116c22e83cf07f93a462d8833f0fa93a3e3e987d1067e0cf42d780569d1b09ec13c82fa9d170ddc744c5e50fdd3a1e053833f05b13a1608982d8903b2074034483d80ae24dc41e4e838dc61f4a740c62d0f2939fe3c684c10f2539f616180cd05fe24842b44e499c921d9a73dc16b078d205640a800a9cf30a8c40bc057102e226a470c99311c139de136826b05f5237e4d288de9ceb1c9c3f485691ce710743454e7189ee10742404e6f8e4e39b620e86869cd7006404c832f0f8e08d24d4c9ab13521f4a0e8c1d10c8e19da734c4bb0e45399e39c87ea9ccb1614731c5db0ae5398609d811702dd397e35a87b49cbb1abc3da4e5b86621f4a72cc6f10fa5371e3788e4a92ab371c4aa4e578d7236a272ac6b90f75394e35c87b89ca317cc2b94497892e0f8a727c8070a361e4a726c7c915c9392e3b48e498fa6391e608897e9917103433447218e2a322a38fc71f00ba1c82472c9a311c9391632c865f0c7e0fe2721c1e3061139060f483109c7f10f4346438b829205345c74389871601c41c44e3d884e1e846c985689c7726b449f85b10faa04343084e3986ee38de2f487ee9c6b03bc076815f14be010c56a4e338892138c278878e8bab17542e9805e8b9f173c2e8805e9c6305341c64e2f8a0a1ca437187669c5b1e8c5e386789c570bac1738125017d2e1e5c3802f0cd938a6260851c9c4f1ad46c2498d931a1e72712c1a90cd52ebe0218bae98c300f46304e238b123122710c9f500ed387e1618a889c3b160c2a94e1b8c7618f45944c6798ce08025fcc4270f3a2fe433a48419346210270cc3df0939385e587858f15a5385633a8cb50cad25ce4d1897290af01a4069884712ee215a4a7c53d129e196a709c0e71b05384639c8d6a9c1f1b9c3e84e0d85421dba705c6f107ea38263e88c750a7924464cd8910904b20943e8494d9336253242ec99b10b9380e1b78e029c0f200c62e4e059006314a701c2c31bf6341a6eac9a913563752700c6f118e6372c3e848f1933623c26ffc5811699285650a8a209bfb190c39c8da4942b1f2450a4dfb935a22d417e4df981720ba245dc8d7117537de00d844501be15f26fac63b0de2344a6f9c3f50a8937c62b186751bdf256c48f4ded83ba1a226f5c7270fd937a61b483089bcf1a543444de59b261ea24c1c9851305378e213850508ad33463d08cd10a7937860da86990cd9377e2138c709bbb1b846bc4ddb8d521e52422c84500d137663498668928b18544a1c9451285375e37187d09bab23341ce4dd3881219a433f83e29ba3030c2b44c85990a0b5a6e7c6df0cd5208e41189a90fa1373665c893a968b1e8c3788b449b972e644d34dc9936622bc16b4dc7936a25f26e2c59d0bfd370e3088dc18faa36fe608893c9b7b1ee418d880e9b771ca432186749b5b36b46d14db5813a36d26dcc0b905d936de19582ea872b0e543084db587ca15526d9c19b172936c61fa87911b5f1b7c32b4dad93321e826d5c43f0d4216242404da98b121ee26d3c0ab05b536960e686769b4714143074da1839a1e7433b8bf997f2263245ac99b116925664cd89589b3f02ac684cd090f4d248649089451171243e4878823127a18426cec527084e0fd42b18b650a79366e3d28cd11b05317e0af87a50c22266662f89989b330cc43ea4d9783360b7248cc2a1040520b6066815f0aca2464416893b0c2136560af86109b2732e44ca4d91819a15926c7c2a10ed136362d386349b17149c29e4d898e561faa6c3cbc3172d361619187b49b07149c29f4d8182aa184a41ac057090e23e441a4d7f8f522de432c4b418f3a2d043d34d7d83d21a426bdc1e90d1935e631e86589aef2ddc16e4d759a260fd45ef48d5873a20ae41588d49ae7252432c4d718e7219d26b7c72b1ad520964d68825129a19626b6c7271ad7177c3f54d69831e0baa6b3c6571acb2d0c69d4d63858635861b782fa9abf1cac6aec3690fd92d0e5a1894c9ab70cc46acc31705cd355e28287669aab14143b74d538b4e155a6a8c3f30cad353e1f4841f08b1353629688109a9716ac3e84d498ff61f9a6a3c1cd0cf13516294852b16b9350e31e86e907ee195a6a0c69b0fea1ed269fc0f11163) (ReplayFast.packedGroup 6 0x6445ae45318812153a002c005001214c27bbc1310c213dd629580a50a7d3dce2f385648f771acc3dd4c318bce30c27b8c5e7190d3d262f18f489edf18f45404f6d95021cac5414f6b815203ca78dc41d08ad028e4208b471e363d4c684853d07ee0fbc68f80a310293da634e8c6487d721045a38f1b07d63d4c68443eb8152028468f83eb10293d9e320863f10293d962ef8f3a9ec72c643958b169ec33c6c68a8f538a5214ac40a460d915a218441488ab11e62dac055804307ea3d4c3068ce29ebf3b8c2228b869ebb21045a388451032347c78d83ea9eb7062c1194bf391662fcc17e4d7390ea35ca7accf5703d215f42fb8f349eaf07a42238f349eab0fd42a04f5387ea14f43cb8b969ea309bc13c81fe9e9f1e944cb8bd9108221145a38d1f1e360fac7a588189e9b0b6c0558a389e9714ac0528d0887d714a41f5853c9e9331543074f4787ea197a7a2c5891da53d0e3978ac69e832c8c3958b209e7f2b243958aca9e7b07045024f3b8a4e159279cc0ad05b13cde0a083c69e6b005c009803c9e67010c1014f318d9e129c36a4f2f8e063caa796c04308b93cae349866a9e531f1459a45038de6140c3b34f278c7a1ba43674f0d833618ec6d987451e193c960cd865e9e472ce43978b2e9e431c9c60a4f1f8e821fb278ec7490d0d3c6e2d685a916c114e616d87970a72196a78cc0ef10c6257a78bc191032e351278ac8f310bd3c4e5ea82da97bb02ac5ee8d149e2314a429588109e1f176c0618b8e9e1b196c5a384b116c13c2e380805712e13c26021884508b611744748f07879e10ca782c5830f653c0e51389fd16c53c060af80f09dff072c0e38b489dfb13fc3074efb9bfe2ecc63284f3029617fa77cc66d0cd209840dc4ef799ea0b0277ac19705ad3bce102820302ee0762778c2a10ed93bbe598850515b539be73787ea9987330c4ca4eed87ca063c3364eeb884e37c2774c6a70cd53b9e27884489dcb364454e4ee38d2a1a1a770c29716c53b7e3d18b0e9dbb1a4c7364edb89c60b0276cc2970ed93b5e34d87b49dab030c1854ed38d421eca768c07f00f6184a710ca211c413b3e76187ee9d97190431f863b006e14f46c183f5014a3b2a766c161103e21b226ac03709aa3b2e218800b801623aa764c7bf16153b1e2d48ec587ee14f2761cb051d83177c57a4ebf8aaa0f742bc4ebd89ca13bc24044fd8a0613f45b14ebb81760d541744eb9819a15a275bca9b0dce2a5a75ac043040938fe0a0816e9a430a24146818c9727079c3484b7b8d3a1a1a504c03f007615e2502c6431a4127fe54e8d89153527ee39486cc93eb386c4f5c6e70cad27865518cbb1511276e31e8656934b269459886e716452756282804308b527462fd84f30bfe01c40a5875d0cfe15e22fec0710c0117ee2fe80730bf526d60a580e093572dec58b49a58dc61bc459049a394820334549499b8aaa049c2a7499381b60c2a4c5c0191315264602d8104931f00fc01e8690931b18ec0e688a10cf2157e2af82fe92170624485498b8172261617582e912ef097c0dd496b8b1e1a843dc49378b1e249e35687b89217094c0dc490983322e5200fc9db003d23f64f0890a91f7275448448c993a223f2041c9c111f501de4e588c8807309f40414029805200e2026c0290099011e03c8046808b01e4022404980f20122023c031008d01160188044809300c40244017802e01da00ac01500ed004e0098076803f281400f490b9412007a484c9ff003d23f64fd801e91f727ac00f48c993ea007a036c06d003d01ae035801e807f00fc00f403d807a007a037c06f003d00ee01d801e80af232402b400b9192002a437c8c910dd01a649b806891b724dc47e483b92ee20ea40fc977103d206e4bb881a9033264c40c487b932621ea42ac99310a9213e4c9884e9067264c41942cd934a0b3246cc9a512d5235e4d289269183269447d4893934a224a43cc9a510f121c64d188709147268c460489193462242429c9a310a51e764cd879c908f266c42348a1935626321edc9ab07b5024e4d5809290eb26d443a484d936a213241fc9b5107d218e46b8862830b26140c2479d931e1e7243ac98b0f3921ce4c8879c8a63242c2984871921214c21edc8db07b5213646c83da859b2284166484991460b320c2c8750309211e4398184907f21c40c24093909a024a034c84900d120ee423806880af20fc02b48399072015a40fc83b00ad002e40f800a9037206c00548199032002a017c02f1725209637888249c2b18ec70a4ceb802e33aa674c01719d12dd60198b7496e300d45b84e33807e38ca6fbc0171bed38b631d8e2c9c531ca4657467d8c8619f2676c6971c7d339e3578c1c854f01f415342a580fa0a92154c07d0551058603d816082cb01ec0b2416380f6058a058c023016102ce01180b2854701f415141a3804a068a0cfc025033d069601281a4834300940d040d580660352069c03301a5075e01a81d683ab00d40ea41d9806a0762217c037085d10ce01b8432886300dc21843fb804e0fea5c6c02717190fe601383f887fb009c1fe450780fe141a023c021008d011601080448a1701fc285450980fe1422024c021009102be01180ae991f1ab46d44b7f8642329a041c0831d6902160428e288a4b00fc6474523805e33b2290c02f19cd147e0428522889b00fc2264449807e))) (q (ReplayFast.packedGroup 6 0x16439250af8ace42b66f786789937326c22d4397839a03342138043112e247c491882710c622ec10180f1072e0c02855c6b3090542a6215842d16910d7e1ae835f00bd429e4d687d2a14b146c240444d87ba1132851c5dd1d712d9e5b388b297f718ec6d981cd17f542863b38bc10f4509c6138817f0449427e0da866aa13b0cdc0cd90909bf70dbc1618dfb169d426e31e872b0cae42666c79097929625fa7fdc5071ff6240a84ac33b02b20e82849c4ab1f2140a63e987d106760ce42559028a1232534454908f8cb2421e3cc82d6a10b05040404e01862e2e7c1848095070e03826fac4a307f121ce439865696b706545ad4de98fda07046f44a2d867a1bf43e940b38c820b1445040038de218ec39787ed0fd604e48428a2d0cea3854700895712ba256401384af129630444308981172a1f4c7ec87670ed20454125883d1072015c68f8c550c0e0e4c44f884f120e21041518507000600cc0188db307ea02cc07789e2945b1cbc3f6908506d21fac31d86f1006e37d426d9087130225fc4a68959188230445ca865718fe31b43e887d3079e070425781150496422484788e7085e1574516508f895e07040bb8c4106d2237c40a83f90a5628b63d0879d145a0bcc1688a11141e423618b8308a11300dc84450878e5e1fac26d8df5006e1fb484281390c761bc47ec87671082212c48088eb210e195c5b589af0fa212ac3038506a10f136c1e784a9085e177c2834df58e5e1fac213841d0e5e176c8438fd9143a26044a68c411bea286c3d08a2d2117160c2b950878bb6109c39786f121161d9c3b4908709ee141463f89cd138e2dac4ce89af0fda1e843e887d3072627742d389c30b0e418a845c0370e5e18ec378898112fe25346088b950cae31fc3e887d30fda092c1f98115210a42265b09080a10f00dc397863b0de21d9c3b4850108a2195c5b589af0fda1f443e99085210204541238b60a10b1cbc378827704da31b44aac9550ed1420e0a180dea103136c83fc139168d41f617e827705fd41ee296841f0acd41e60f1831d043d41de04f82c705b141d619b88a9129a0b7416b80a7013e1e6416286590cb61bec37e83e916b93e264018f8897233aec5c84b5f8c862d7a331c6630cca1322839c40b1fd141c600a8017007541be087816510d2235c2db506d8e921a22364c6c90dfd336e2898cdaa0d71f14510ce190b4928662bc84ef0a49272e2c68bb48b9f10446ec45bf8b7e28842e7407980fe01e450c45cf9396173a834c2b5078d419e15a8790a0cb02ac5bb5039a07226ba6f2c5271bca1592831c8050c5d418604a802a9fbb3f7457a505f900a2ed282ec25b0575416e378876699871e8c2938cc2a0b3310476f505780e6038282ac52714b1414e27080bca0a32f44584504f9c3a15542e4904d88c6412e1ee8414a08b41145a350498b76154a823c10f02c93c5678a8f2c9eab02ac7aa50459ece21d2821c7c1152537760cd8ddc97b72f6c2a050418fd636243978b28a07f17d42f98f34a07b3624532503b813a1502439cb6b10e540e64c18766a06f02ac6714fd980fe3f62610c71b184140d61fa8d36a06704bc0b25031806e00cc2b3502f8e561fb2811c58b204540b6102820104d60a9a815c643114140a62838057120d409e1fb86f31e49409662a84db08b5408e2e58f7aa0432cd480fc7c51621407614983c0969b16145a64fc18b063f0280dc6750f2e158a80cc69b0f71405e39b87eca02b16bc37b87d0a0272a0c3959011a01e2a027e2c5051b463bf430985b11f89403e3e28a78a01b24fc71d8efd1a3d402e37c87d29c2724744888e131e753e76488891d1286360c7ce8f3a9b7f36fc3e85009849a1f4a803c2030402091415350058d5231ea801c6ef0fa540060af839e9ff33fe45434fff8c8e071c33b4ffd87be12dc20a4ffb91be2d840cc8e449ff31f0453c4ff78d2e31ea7fac6ad081e19b27f9c83310713fc67ea84569fdf107c7ef4fed881e3fa27f5c09d0aad3fa62c0854e9fcf17142a94fe591520b627f1cb170f8a2c127f0c66b0cde1ab42094c7798ee0b627efc52d0ac52fce6088bf29fbb1f1457e4fdb853a1be43b44fd980fa1db27e0c573171e387404a8fc09faf169c2a944fd80fe13f27eaccb911d93f4e3e28b309fa3149c2b14fc980863f227e7c6a118c93f3606b830a9f9714143b64fc99e5a116c1f384329f8f16245a64fc582aa2d8a7e1c58f1ef53f062c18e1d0a9e3ebc01583dd0b4a016c3e28fbf89d212727dec7030cd12f4e3498bd28dcb140437287669f77010c22c4fb9828e026a0b0c161107621b27dbc613095618427d0c0431f413ed60f586909f670f947964fb183ca0c227d7c119012e00aa783c04308b63c1c22e4fad963a1f045824fab8d2e31927d4c4b316c13e9e20e845a9f4b064416d4fa390ba24fa76cc7371db13e8662a84dd08b53e7e37e890896b307345ac4f9d81ce18427cdc5ab15c93e661f2845c9f2f09b41014f9589f2108c22d4f93826a04c40784f918b6e207c4954f8f82262dde5bb82d8995732ac4de4efd8b5e3bf2069c5690ac602440694f8d96861f4a7c5c0890a5e1592766cb611d9a2d1a7c4c6a717753e1e15a87949f0b1ce45964f8389f2184a7c0c09d1c393dfe2c18a3e9d9b178c7a48c550b5e3b343094f7d881e19c250cc45d14313dee207854e9ef3) (q (ReplayFast.packedGroup 6 0x2d9e055833705862d9c8fc52158a0e1dba909c73724230dd43f6520f86721be474e520d81560b72905c0cb0bd21592904c6f90fa6091c3b452078632390a618ccb9186148160d782eca4070dc4900c7450fd932de0218cb6a3ff1f2471051fd86720e6a8fdc4d109be1d9a8fcc36f16d12cfe34c8b3ea3ef190c77551f58dc235fa8f9c2eb012a38aa648d065015632428f8c1550c2147be124839a84230c44108830aa3db1b9c32c4e99914e304419f8e9905b947ae48185089a071bc46814e098dc638228f4c5ab1bad479e71785ab12fe30446eb50978a0a0fd43b390970cad47962d591e387ea340a0e1c2970386080a7d2c2c51f491fc61ba87370fe14786224868699ab0f9466a87d0a3bf1b7c3c74e6f9cde15a28eec819026a21128edc65b0f320b6a8ecc481089a120a8ebc0691106075260bc37b062601648ea8119023e0cbc1e087c704fa305c17351d586260ba28e9c2b70f19474635a831d0f69473e37086cc8abf1e6c2af51cd951237f455951cb861a44fc18551c9824e148c00d80bea3870bac17381252385471e1a7835100bd471617582e70cd619b409284c52387098c02f501784da405a85cc6a317ad406e5cc8cb92036158c2b487430f2e14b429790b8a0372e6465c901aa3830c8c01451bf851e0e3c039875aa37b160c2a751bb898e04a402f51b98b4a1f2409d8117020946de3a785f309e946d613f878ea367253445490870cb546c628d858b0c5d46be34f91ad83c21a226a8c6fb1aa1228e19e83791146347a8d5cefd0c1e184427c810d16c53b868508fdb0ed21b9427d8ee0a35337fc5d9814b01bd469e2dd90b2987f2f943ea8609187d46963f68c39228609bc5a351a38a36201c31c51a1804e009432f519f8d121a1c21c81e9007d467602b89710dfd466e3289086a3331e8c5bc8d36a32f0b0c17d519588de148a7efc29f16c52e461e78fde801b00345c8435f801a0d7a81fc00d207d41c6006907098430034610470b801a1c2a7abc00d1ead3cd60068f349eb300347ac406d801a01b2035c00d00d500ee006803a80df0034037403d801a00f2504c00d141100fe006803e931f00344c745d5801a1752390c00d0e413a6e0068e9a9c5700347154c4d801a31321acc00d06b12e260068b8880bf003402f4f618156057c8bb915d01e63d844188048a3272d547145191898a10528c7c11b020908ce1298232a31b0d5c1d3811f05d1462e08f83c6a313048c0b7507f89a241fa8c3c2e905da0c8c0dd51858bd20dcc3f851838bbe183a5adc3f707de2d6a8bdcb95121245ea8c0c1cb1ea219da8bfc0cb0aca04cc0764d1d8aca3474076517d833245ee0c98b5ca2f30c641bd8e42a2ef065416282daa2eb0c641875173819a03b28b8c6b322bd45be2c88ed297bf02ac5ef516d8b221eea8b5c0dd061545a635a87bc939720144e55167920645960218f2d225211628b1c6fd06721f4a8b0c69f18d12f7e1fa8bdf17b5332e3938ccaa2bf16443d9515d8666067416e515b87ea3eea8a5c0432295456606e8310a2af0cfc05382dc803f000c00f511f84fe0f2203bd11f00ed2f6e0cd8bdb0f322e5a8aac7390fd9454e1f4863f0cb533160618cc4a2a3070410f514f8a261e2a8a6cc550a15452e2108458a21b16ac886879b1a2932660618c98a2930dcc5b151478b56362a8a2c7f90f6941e63519078a28704c409987eea2830a0415e513f851607ba89ec2a1066e392a89dcc11119944e609c8cb2a26f169c3e8513582d218c2899cc11169d44c618a82eaa25f06040bb82d6a25b1a4c336512b859614ac4505129899e142a893c61509a21422892c3f51a261e5c2a04d1d82a23472347c8b5123a1a3a891c0cd060144863fa8c5ca23f1f240414fcb85423f2a77ac3331de94476122839aa23721ec0d0511989b619d288bc88103ad445645488b510560b5c17d81f722270cdc1cd4f79832e3de279cc3351e7130fe3d28c3f073924ae2f384230ac516e640f892b0b71444635187b8a1b343643f7510f866e4192886c337015616ac88645dd8bba3e0a886c2d91152442e4d68d068c1b02ac30651098b0e15da458c0ef11620bfa883c4271cf91eee40187baa20b31dc3e951038e562e12880c1ed0d2143fe39f8840a1fb0ddc17e89c1826e1fba008c6fb1e4a003e25787d0801b2704008800f001a1f2403b50fb867a402a87cc37701920bf26c9c7a51b26159a87bc34321eb207c45f4cd98ffa3362879c5b30fa143c61e88486a1df22ec17f4f778bc23dda876c0d10ac943ae40f88bf068130a60e68c290f4543a61ab82ec9b431ca43218da099031cd464050e78e6a179c3f850e5873e04341cd50e3895212ac6c550e1a1be0e74087810b1b05437e08a81111b05306639a8c18a1bb0a647468768985f179c61750db86ea3a343f650d99872207286bc8c1090d434660890d10fa1435629d82daa1a71d247b450d197b22284327853ca19f056c30a50cd833635fa865c2b7044543262c38c53900a314a863cf1110ee067a862c68721871a343a881eca18318fc32088108c1b066c30682daa17f087c111827f05792f6e0cd83f5172e0b6c3cb8bdaa17b18fc3208b5ca17718d43d58630a17319e40658efea16f0fdc1f78b5c96cb149c6c88b651a2942d637e83390fb142ce2bf85529af306746bc470b8e1a1c2c02f50b180b6) (ReplayFast.packedGroup 6 0x4dc606d857ca6df0e0c630831307024aa4186536d802a4d729b4c30726d21a429b5c7550ea64aa29b4c74f0ea24aa29b3c7930f16097415c536590f620e29b1c7210f1d4d8618a8e42a6bf054c5b14e4b8542392a9aec445088e004c01f535b83d63d5c2be5359811203529abc82f00914d5609380bea2531164894845ca6a7088410f825905794d4618a92a2a69f017c208854ea69b016c08f80bd0c614d2e71580bf00b206ea625c0430f52312c077534980862eb29a3c68903d633729a2c25905754d0e352868aa683138c224533f836e470c337533d84fe0aea87fc74121fd0e562ef85ab17ca1f543d2899f12860e5461947878f0e1dec132533b86aa0d4c02f4fa9866e233c4d69113073a2d3c6838249234a043c7d453399006388a99bc6b90b1e0c743dc5335862a470a842c639210a18ba999c255046d4cc60f58308a65f06a4336532d85424002773c6891dce1a32117c22f00294cae0f481db0d851e163c2863286930d2c1a4805ea6531a5c66e532786560b9a992c37b061133ee3f68c3919f547be12791eea23b092c88e51bb859207146b04a15942a46ea8e0ca152381470e50a91c2a38b28548e2400d942a00321afca1506bd40fe50a903ea0e328548384c21942a3082385ca150e153d5e50a8f569eb328547ac4015942a0052009ca150025005e50a80168bab28542ea4721942a1c8274dca151d3533ae50a8cea989b28546264359942a0d62017ca15005d2e2650a8b8880532854014404d942a013220dca150835017e50a805ea647093c87553218a4e2d0298fc5290a562dc298ec19d172a093c16b531b8d3a1d3c21e868aa6331c0c36e5317942a171c2e1805ea3db18f48f6531584be00b2989c4ef09e635f277ac81516c20b1477a53118dce478a987ca150baa1c8a986ca15036a427c33684c523854c2e1b78acaa61318cc31b84bf0179471e50a91c6a60f04a41b2530591022112981c5ab1c1d4c0650a86a1005211f2950ca15061a1a349508688a5ff15dc97ec09501bd4bee1b78acd16fe2ae2633cc67177d4be621284f908b54bde14681ec9fe33fc42b352f58aa6155c2c58414a5e728542e485cd00bd4bc650a80150026005c04152ef942a103c7bd86690cda266c263826100bd45a6192880322d14bb62138e291bde15a2975c4e907c2126a974c6a30d112e8e3528ba2a5cf036c18852e583523482971c01b01c14b8631986350b0a02f2955c14325554b7e31987810c6146de2238513236d4b7608f8080a5b71a4c34452d98d2e1a2296bc73915014b5640391d2853f0ce414f839aa5a71adc3ca52d1829a18d2967c0d900d511362268217942a085c01452cd8a4e382a965c0bd0c5d4b260018a82a58f094415c52c5942a187c0b58e9b0f214b0e0ef8cf0a583384c30852bf83ba087a95ec0d90206026a95dc5870ae54ae60f58688a56f109c95ac7391c2927ae31e89eaa5672854359851b0b221eec3178325005242ac24083dd0a414ac62138e1497f72ad45578a5515622fec54452af955e066c52a52ad956a1bc455752ab81320412954ca15002641c2953c63b0cad4a967cd8b04921f057c4878d14a547077c18448fd942a005400b801311f94a860a4841aa53f0a3479a529d81ba15da79aca151e693b2e2938eca91470cdc451509b8dc2426a7afc6951ebd27d636389f49af31bac6bc4759942a046402f47578eae01d43ac4ffb80fe3fea451c33f1145478e31d91e2a2fb00948be4b5b804a2d6a854c03721513c5e0128f169dff00d477f51f78e5247da0b0c07b02c13d7e7d58f5e9e07274c78151cf8c7a473a2e7c7130b9d13561ea84d49ae3190c6b851af8ea246ba83fc07f20fd420601b90809beb0f446fa4f5b850a3d6a916c4e9245908ce0c48232a1070264841529b88fe138c24148fb942a0054009801711f5337666e9299942a004c00b8015131d318650a8c609e6b005479a52978b56346294acaf31eca2c0a949cfeb05b54a464318916a51f16ac5ee528d87ca19c2945c40f0aad4a2620e8d6d0d0d4a1e6ae8308a50b37ac3c75283803206bc715528190ba22240788cc5040134b60ab8d2ca4ff027c16d527d830e1a3293dc0190055222e021888b1b4d49e671591f30032472a7cec9ad1f3a26c293bc6a7174d49d65b0907ea4e716ac67e52719c3a02545c7526f8496091c0ff526d849649ae1238eb4a4d3157c6c852678cf649961619263a1de257a7d9c8f11f6646f28f2c63b23c949860c481baa1eb43d41a2525f83760bb284ec337213a429a92ec1db0611496e4a588a7211d2fee3788bfaa4b310b48515257873a0e8413682a4a4ab1bc43e852538032061c715525185860bfa927c3f50b56340a926c64102ee1962925c33105d147d631e91f4a4931d143f682772469491e4cb863b1296195a442c88505fd49161618b68a487006c015524181c2472a411c5df0a4e16ac4118562889b42ac2268480a47f229c16e523d87ee334291dc249049e0e8291cc4b3095a185291bc24705493e0e2f18f82a46b18ec33b52338dce18f469d86590662063c1735231830e06ea917c6f51a3d48b61f0844aa457043c1ce52298dbe396a913c7ef026a1592411c8231235489619d92238b6a1f52910c5b307e214f27efc2991fbd487e37c829f0ed148762938cd0a4370fd466852198d2a1ed290bd01b11d9)))) (q (q (ReplayFast.packedGroup 6 0xe9c9df93bd134a50ce55392731559264600b801313221062a0cc36907514ff61b193fc87531a74a0943a787520e9a9fdc09728314ef65788b3b1602149c9de506381320382239c28b051e01c4a1383690f821a44239943320c64fea1d3c3a70c71418e5f8943b284e0d8c2d2943f08de15cc3f793e720c650e69df93d700064f629fdc389284e0a2c14786910f8250ec1b1836927f611bc5f894389a6b2c9c59a8d35167151064d287d2a87316942b994390c5e18c43d691b901320c32a1cd423277d4fee038836306d24feaa19c47300e20d8c1b486b327f511cea13828b051e1a44140943b06d20f94a1c86bb0d7a11bc23994412866063c10c83a9074e18e4a178e630fdd510e0018b36a8830a2c14786910f820da45f8880b0ae618bca175439a84e0a2c147869100e20da4a1c83e50f820d8ca2086b727f750fc9fd5441a7d21e8c4cb894b0fda4f949fb8ab8a87f105c0df801b132150e6a149438a87711b425e81bea87350e41c4943b284e0a2c147869100e20d8c2d2943f0d6e0c7c20b82e900365062a1fc3e506d24fa4a1d8e1b051e1b0423683a505ce4f9ca1ec18f178950ee140828f26760e8c25e8790a8730a2c14787c1050201c41b1849906d20e04a1c805b00ba50d49fd925f820a4aac04b891524bd50e63e08363083206fc00d846f08da1e444068bf1286f46e4318543580b601741b2542788c60f7420b44998f9212628fbcac5066e29f224cc49920d600541438c6123ee19940c652ed819a4bb29ffc56b089141ae0a6814520d547de3e2807123ee126400c8e1927fe11bca149426a8670da47c25427a84e16929ffc4991c3201c400e801927fe1052a02c9a5280a2c9a8fbc7c923ed50c6116818ca80b2cd43708b38a3ef1264a02866523ee1f1470c542f8fde1fb49eb872f27b150b655b8aa720ca28daa02c01d08320d8c9899404a857201c3c8542986d22fc28fbd1f7262705340a285a4a3ef00546308287031912663e4849923ee11bc23187c500e601d41c783692625509ea0c8552a62701cc00c855328324c4ca0954259572508e5578ab12843000c55a541fa82e02ec0d5805ea62735f498984ed0b49506608c8104a3ef1f248fb866528315076353941ca8331f14a0c541d9552506e5588aad193a2ad2a0cc07300ea0e3ca00836928272ac48aa8ab2a80301d403980190f8a07a40c69313046e016408285a509d213b46be51f780e61f2400e801906d2105402d84b7020a4fea4d5cb27167234dc59a44998f9201d4039801d06d20f94a00866523ee1234274849909c213ac7f0841308de1a5c354838d0ae61f044d583af8c5e0ebc31854118c8619daa05caef0a4e2bfaa03caed0c862baa614c643185147dea0087c900ea01cc1c7940b280e1a9ca0885db0bee1f1435686a727a62a945548ab1156650248fb54078f9250040398075071e502c1b483e5280e504c2fb85ef0f8a1f044d5d4091355505e99d941586260b9aa04caa90a4e2a9a995c01d08264caca045413a8165046039801d00321f142d28757020a016c209846308da13d2a07c01d00321694082805b0826503623784630ae5502e3328075003a1f1434b81e9082650260c6805d046d501e3e49401003a1aa42098073280b00649ff54039cce2cba9e3d3c715d150063e4807306c6006400e841927ff016c08293fd86d24fee5f885a4a7f3386c4a689590cb64fd29fbce1b27e14fd65908af9163e2b5c9f9c4271ae14fc632d89f51502066c53243a587520e943c853ef8dce43329f6cb3522aa2cba9f5c7ed1f0a4f9401289f5145228045648fa915014fa6599915516594f9e9f287ec9f0b386c3f693e5178a3e1459953e596421ce458f53e3a7aa2ce29f0d04127a14f7e19182e6a7a326945958b3116462bfc9e892b4a7bb2c0c2ef8b1ca7b74f6400193c9a7922be29eccb150bbe2bea9ebcaff0bbe2c629eacb03163a327459753d39656399c59853d19656109c56e4e1b9c362c843218b1ea77b4ef459b49ab93564efe59c8b03166a35bc58e49aba77e4f443f68c3313554ef65998af1277a2c6a9e8caef166e2c642d58cd0a79f18f486653cd96d626743d0902f16654f2e0018b14a793177c58953c78b562c4a9e2c63d17894f0e59c8d8916694f0657c8aff1a6e2bf29dfcaf715c62bfc57e93bd8b5638229ddc2c316b14ee6341818ca76f2d3c3e88abd0b562b0a9dac4bd08254ece3b487670fa61f4428081152763091c7c853af8b7646c42c5851b100e41249d6d2dd0c6123265b882fa803f007c46453ab817a18c424e91b8a7531f2455c53a78b8e38729d2c05b00ba0d9a5aacb5524694e8e0da831f05dd05560aa8611026e03c239ec1cb0e7a19da9d0c4bd098618e29cfc6f11afd49a648d88b324d14e766c58af487ff0ffc23e84b507c54afe0d392bea7372f945a853998b164e3a9cbc0d90af94e5634c8688a68710fc9a15393851607b29c8c6e322794e3e34b92eea13337743709098a71b0c1c3484ea78b023a9a9c5c04d04314e260af833716a2495a9c3c555133600aa9c2c61b27094dce9b986cca70b185c2a75383888a00fa9c0c33707394dfe34c868ca6fb03741c18310a6db111c1c1838126d94dee18c8c06a6ef078c18c869f26ed4de606d8576a6ef4a8490353758baa1f9a9b9c3e5090a0f8a88ed11d053608127b5c1591ed5) (q (ReplayFast.packedGroup 6 0x1b141d393d7279a4f042ef8b1d16262d1458d43a786d20ad46f583a709ea4a6434f8691070607b2362c369071a0e24406807314d21aec362875b03c61a42534cdeb0f22096412d82b305da4bd2143c3a5098641341b185470ae6171498b85bb0b4e0da41f2807500e20a3c145828705022644a17801b003a100434883a714d2509c401906694d30e2453486bf101e5122534c6b50f221eb492043a786d21aec1d38f8520ce063c534542f874a0d8c2dd80751322130c82685470ae64c5c2e285a707ca1054a1e86b30d420da4a17543d850e0a2c1479489071252141b4947f0d3a419c9f493e7074650f43c3548985020a2c1478381101a1e44a42947ea90f01d41c754858d22386aa3fd48517c65014a3f5485964a2cec6818b3686c71f041b1548195d24874592436386d22fc41b15427a77e5014a41436387ca0e942618363284e50ec29081bf08de169c2b99481290a1acc35c86a10eae521c27a8b27166a4efc59c8a6b002e426c09f8acd100a18daa42c5730b4e521400e8369291250143e89483135a1a944a693c10fde1fb42ef872709ea1a4400b81ed027e0e0c405863727ae2c5c69b8b12a9131a741b4948306d21fb455986e727c952061d284c3037e509c1f285a7051e0a2c3488e1b29021acc35c9487164e2cd459c8d3514d6252484d8b99159a0e04a385487a80a0da4a41ce1b290552061d284c3037e11bca13857307ca169ca40948595e62c0c90e8b3aa9030e94147942705161a4470d83e50b4e0da4a40940529071f444d6894d0cae4f9aa40c3a5098650640df547f929630443e88d34874b1f141d2547da38e0bb2a3dc8410dee347aa21cb251676510c59643a58f920e924aac2a10e521b8c4aa54799c3a160c04a8578a8ef1634a0e547586d251826dcd33b1b712ebe189800d05cd29a61d18264949b2ccc56f8b2d14d22c0452686430e72109c5d7544595b629945948afd288a2922a39d155156151c659a8aa1165e37f4535546f8faa16ac5768e8315dd51b65378e1f156650245448ab114aa368455a544f95e22ccca278b3aa8d71b8c69854698f4626744ad91cd9562473452a5467a10615f2a32c75b25310e961d283692826518e34994618fda2acc3958ab4a8bf12dc1ef8412a8bb2ac43978ab4a8b7036c01d859b07ba15caa2cd2ab0b49515e3d08ab6a8ab4cec1765453817202dc1b0826500bd51466448b2ea89f2b7c58d8b2d23ce2cdaa26c0b5013551162138fbaa7fb2acc3718ab4a79f50245518aa915122a945588a55072e28da9bdd4091552364451b4777957212665538ab3154a2ac455a91e715590ebe5649155158d0e963e483a4874f20343c886ba874b1f041d3906b09324ff41d2877728520eba627d2af14dd2e866278f2c875f0e048358ba1139611041d7846f0d8a3ff42d2906326f61aea1d7d06b256e386427083ae888315fc2204ba1870241ac1b48ba1285e110423785830d752e865d092d795662aa45568d6f15694adea2285a497430e048358369088237fc9ae85830d8a078c6f58690922b4b5c53f43a5a0d60e943bbd3cf071d0eae5928b3316762b7c5808b2d0dce4ada1d2c36917e20e9c9fe83a513960e04403906b06d20f948d88ffd009a0eac36082b706321fb47c28727031e1e4410c85131e690eae40387770c6a46e41d580130e9e50aa3bbc7770a264a621d4c31313090e969fe83a720d612641d4838f00ea0a3c1458281122a26443c888031742152c1d24ba1a0d60e3c03a860105160a3ca268553289e118c2008ba1012a01b2a27c0750a4a4bf42bc544d8d3e154c34883dd007e02e497a43a9a7fa0e9c24c836917e20ea29f5c6e71d394da64018bb4a27f17dc00b801314110ea683583a90d661ad434d88031ffa44fc5da85a50a964faa1d4d06b06d24da41d4855308de16621d4d3fb0b4a0ea47fe536987020f949b4844108de1b0402682b70632386c1b493e90f4226744ad8f85031e08640e083070afa107433c8ab0888315dc2b992a901b6110401f5369a6ba4da42be544b88c64fb2a24c31d0f6d511e3958ab2a88b4fec2a953fda0d60e349e7d429122941ae039906a922b0e9c1b4807500e20a3c14582811c3216949fd855308de24549fe93cf0b1a15fc35d93ed0d214f3e70c85a527f6154c23793cf1c3a1eac3d88e610796046c082801b08921a44a1753fda7f60e249f593cea7db0f7422453eb9c3a1ec4a2253cf87ca2d7a48ac3a700e24fec2a9846f05020a2c147807506d20f9448a83a50b1a15fca1584bd082a0f7434893e90f42265c4ce894b12b64fd49f6938b93ea2aca1d2c46f06d20f944c88791074a1eac1d182e925ea1a7c7c2818f27154bd65598aaf15722adc52a8a6f0dce4f3a48ac3a700e24fec2a9846f05020a2c147807509320da41f28389220216342bf891527d60f7497a53eb80ea112497ac69127d21e844cb8c4112964fac9f6525f966a1ce4597491580e24fec2a9857f0b1a11bc92f801b07ba038434889150d81497e03893fb00da4bd407f805d286a497a880c9910f221eac4064b5f95662abc55b91991569264623684bd05810e9e3e483a6837b06f413245a38d464402239c1cd16bd0e9e3e084732876509c1b183e527fa05142d1943f08de264427a83a70d661a843ab43a78b4615cc0a2838d071e50643ab8681074e5116831830c874f) (ReplayFast.packedGroup 6 0x256c89acab3154a2ac4a758ab499df052c9bd41718f8a01cc70c81bd296207c420784110cca1b0c0b8932b226a17e42d28cef0206050c02f806b0afa523c3418809298609540c65135881e199489a8b0196021e849d9c99d13062acc5528ab9155a51ac55a537d952a177c548513580e6103c20880bd0a660f943029135005e52cca2b8ab9132e267460888a7130623cc5db807915662a9455a872b0dc64eca995c6c326564df42fc80dd0d0615f2995c6c300e601c43ad8e19289653fca624171a96206f43e281f1081e1b0c039841100e21d6c3328171265652fca3053b986de2a8a995c073265611243419158a65701c46be94c50476040c06b9453013507c60398e19265607c434c86b10896104c25e946f29ea4ee4a80d487287953e66b58aaca9eb01cc22585f1226a16940a194f4a8df202c94b94ed277317e42be937b828616920f8d32b00e63864038866507ca07c4361841300ba12f411b93b929f251bc2ed85f9277a1e844ca8cb926f551be038805d046e1b0c2d28103028601ac0c686830afa4ef43d0899718222024038805d057604ec1e38331157251bc55654f98d8617c489a85a50206050c035818d0d0653d62be8596a77301c402e823710164a5ca7685f90b4a040c0a1806b277215f2a76c9e127ae52f6559872b28794a5e2f894f50b4907c699580731c3201c4332846f08da1a5c20681f1297a44d44049297298651762ed945d0fd5530e2d28cef020604ec02f806b078e09440c654bd87ca202c55b94bd298653b2995c0710cca53e4a8084132656016c035810301ae026c5fb80c0aa0311bc2369135154e2ae455b8ab3155a2ad43719272a9f301cc70c80710cca53e4995806b29ff040ca7ec5a529f7176c47e54f990160f942378463297a53dc2fc8572a9ef53b49de543da87a2ab2a7ac13b0c6953ce55694f18bbe2aa27a1cf43159553be18a82e6a52f0cc42078aa7156e2ae494b8aaca26b17c489a54ed8f52265c5ec94ed15722ab45538395155153b655e8acd1586451c55f54eb9c522aa2a74c76d04921d9aa73c33715452ede5db89ba9d1f046c747420d841a0f02a72cab11c5e2ad2a71c10500b6045c20994e188de11b4318518b824a462aa6fc0ab17cd50b657b85ab15c54d96a168a6ea5332f1432b86f5033f4d940cf4b9397ce044c668498fa5322e4c4c7537ba6f62a22a6ec095007523f65598d89156923ee2d58b14803f004c47e88fb002a007aa6dcb0315e62a1c6138a4ea9b3040c0354d35a80a34d2838d07103be418c18854d783620b9aa6ac5ed0ae5526640594990c69534e6698690a9a32a5c0018a9ca99f2b1c5578acd299b000c56554cb8bb651fe82093d2a7972c4c9e58b189a6b4ef4a3f87a1132e252c69a8657278d53262768e18a98f06ac0c6825505d953166be898e87670bac176943507660ec431c54c38bf25032a60c7d3135a2534a5054b18f8a52c2a5fcaa306de2a22a5ec5f1294d52ee0b491a2a97315e404a8a08a96f0cb418454b5a7f60bb2a59ce1f14dd079618583090076079495454b18f825292a57c751055e50aaa56c1eb062141c600990711e6a0c427d8c5f70bf215e44c992a91f622822a55c7a117ce265c293894b15f22c0c4fa8afca9530eac3d0899712961fac9f2938b24bd529e237846d0c5d5286a508aaea94b0f94a51cab70f42265c4a58aaf157252864f58ab2a93f2adc3d08997133a252c4ad93f527162ae2a4ec32b05d252744cb9456a93b252c5578ab3189e18f432d549b8b4a18c409d92b6a91f15fc62853af8aa602e48dc948f275d526609d8080a92f51a455b5495a78a2abaa49d48b157152460cd8a868a4316ec290548f80e63862a46cb2515d22be49e3921ca9172abc7078ab2837b1f240de54898fda521ea43872f0e562ca2a43cb2b0e722cc2a42c6a70d661052a13d4270ae5520e32b8b6b129626bc4bf87691672383c5984b1b94ca2b6c7968a4896032ccc59b8b011ade2c6a9ddcafd0bbe2c5a596cb2914ca4eec54d4adf96662b7c5968b3716022cec6eb8dcb1c5151d60a492a8a8b72a6c3718a9ca8931b8c394913c837b1f140de5107955a2a2452a8a6f154a2ac45548a37039a177c88351958a8e4652a1ecd6b155150be2e0805ea84f05342fb8c61002e0a3c3485419a7fa1f429f4caf30a4e2c0a9e6c31724f14f061d28ab6a747516c2be52f5817e0bb21b1c12706c506f60de94749c8f1a545598ab9155a2ac455a8aa51c8e375a920c073290d06f60de83690d26504a723ce471c5d3e1617e8a699552033451b4991966a2b845818b2f1c522ce2362d33b27450e96553940919a10e3e99d82e686c704a417641bd8f8a0e942ce83a506c617142d3836907ca0e3c0de86a1074d147699d82e8850f203c62c41bd871e0a1c1d284c3209a0d8c2a385730b8a4c5c2a685bb0b4e0da41f28415003a1474362942704761a8c0de91bf0b4506f65da83a9075a0e8c0de46c5871a0e2440780730f6e1d6c181831d0d221afa28ec69b06d20e9e5598aaf15721b9ca41438f874a130c82683630a8e15cc2dd92d728320e94261904d06c6151c2b983e50b8a16ec14393170a9a169c1b48ffd082a00743f7823b074e264428e80730f120e341c786c50d3e4fa47c293d90f42063c4cb826518220cc48aa87d516691b161d492f4874f08ec1b487ef0b4e))) (q (ReplayFast.packedGroup 6 0x148ca2f805b00ba12f43e28757274a4bb4a07877728021a5435786a728d9503e35786a706360c24185933d25560f041e185a5100a38fa976c6ad0d5e1a5435392ed28da1ddca00c5870bda4eca976c69525da1ec4a0052ed8d4e1ab434a92ed276617b43bb52ed8d2a5074976940186164aac242c4850b494bb63d690848eaf016c356945f0a461a9c332875706424bb417553b3a8b215da976c0bf012e53f23abc05b286a4bd417682e7012e0c5c3ab85a497f72fec53751ab954a2ac455a8aa9146e2a249768ab2a32b25fc3b4510188c62baa49ad42d160523ee59c85ab1631118e47d8b2e82e31f0455b94b108c605c434985a715721e844cb8c110f8a5062231c171232a52c41f284630d52148c55b85a7262e16ec49a8ab10f4626744ad87c50b3a2acc2b9841d1ae136de3ea8ab8926b08f43d08997133a267c60888f3128601e44df89e9154a2ae45568ab115521f546b58c330bbe1d147bb91aa88c72adc0b894b108c6148c2dd87a30f8a36da231d1950b4e0f94231840f074a51742b948c594de09f66838aa2846f539c53741718f8205c2108cef30086058a0b8c7c52962084434986ab292e52c410886930d561aa40b887c5037a0f9417889352766263c11b941313d2284c55b8ab3154a295455c8aad156229bc39c86430f461fac4cb899d0272178c60888f312b61cf451b883b1e5a23143038d0706f108de55b87c52962084435486930d5624d40de81712766263c3d08693133a256c5598ab108221994a0b87391ae228143f5841d0382176c2b9857d26e2152c01d94c7031a08dc144807504fa44029d9c4850826016ca2f940f0b4a4aac2be8311089601d40f74935a962084434987c5298a24d455b513989b644e249ac6050d561a4c35483e512694ec639c8bc7195924d63d0899d11e6256c03c9445156235c4502873922aa00dc13b8aa5084a1fac09c883b084e24d29d5c10f0741414e59a8afd162e451c57644858bb60ece3f5823995661ce4558421182e21f14a5881bd042212141d98239131e2c02770cdb70f4136e6277844a9b6f26744c18ab915662a94a728aac977b1e845de8f2c931f17b42bf92b71c3213a42b9423987661214a2f841300b608e434c898f0bda1694955857d083a515c4ce895b156635c455842398826016c11c898e96034ecca2b498fa9f6517c2d292ab0b3615da11cc6c30826017402d945f0bda169495594e30afa0064341867f26ba08e4148829328ae2ae44ce898315662ad439583bd8dc61da21d9c3b3090a2c04242898f0cca18142998db729f60ef26dbd4b328ae2ae45598ab5132e26743958c11114e260c5db8fd927610ef62088db9005e4cec95b8db72756138431883bd05cd0ece242905307ca2adca2594fb07ca199424286c3082612f4a2f85a527f61e8c4cb899d114e260c1d994b3154e2ae49e08ab3156a518c5db86e30b6a1cac7ec87eb13d22a9452a81391dc10ece2cb83b2a60b0cc4838c09d05d9263e2428665131e414e34c932a9b6f18bc82992b6931f41c455b94ed0eae0f949828db7131d4c1627b94bd0f4136de405862f0a9636da838c413097a53b440587571d5d263ea2b8ab915662ad44cb86e318222a8c5a78a6e8eaf176c4f04485956e1a5c3589468842305c43e294b1037a12143ab898f0d8607d417883e50422036c01d8175290e2adc3d087eb133a23cc4ad80790fda2acc5588139140a35c401a827703aa136c982498f8cca06f483880db0076500470c94651a42263c2b8856f256e503a838d4ad1eb20c42526d4990b491d5e34b94cb281912160b887c5296206f43ab8a4d0d321214678906383822adc3d0899d12b62646a618ab2890b521c1f2880b156e0844838943d0bde121483185a4890b521c24284e10c6a02043d08109132e26744b188f312b601e44c887eb0fda2acc5588643140a35c4366827721021bb437186ef13b22d82838ce1920e253aa526c7c515522acc55a872b29f21f14a5881bd0cca05c43ab8a4d156e2acc55a8ab90a660f9430287a1132e2674608898311e601e44df93b18dc63a0c6eb872b0ed21d9c08a84ab2761026604c803aa9d730542d254bd933a260c4798b1b297a1cac3b386e3157152f656e8a671e5a292a526c3e5297a2934a25caa715724f042d58aac949b104c25e805b28be1b0c52692ab0b4a176c2f7944b28ca07aca694a4da95a2934a3285ef0616165c1de8630a97b104c1f2880b286a53ac9de87a1132e52f45ec8b3915fe2bbc8a38b18a9d7104c25e805b28be1b0c52692ab0b4a17bca25946503d61a44144818d29ba0bb4a5b4a4da95a51942f78eae8eaf05c43e294b10cca0f94237846d081e1a5c2068757149a2a9c55c8ab7155248742d594870fd6176c556846d08c611bc0de94eb294e169431884f529c6045c1de83b9077e004c04c805f061e0a1413254eb88da11bc70c807509d6529c318816b077a0ee41df805f04ca08ec00c818b01c20c3a526c80b29ee532c3174171a96205c435586930f8a01cc70c8cef0d52112c5fa8a4d292d53165598aad156238445544a4d80e6386467781bd062207041f286930d561aa452687a9133a23cc4ad944529872814558548f957251be55685ab154d514e403929683e3165c31841718f8a01cc70c8cef296206f40f8840f02e21a64225937b97ea4cae55b87a1133a) (q (ReplayFast.packedGroup 6 0x1da43b39017048e49d2106c7c10b4a46e41068cef26f508363618605231e4cac2ad857d01be083440592e109962adca4387a1133a23cc4ad807928fe1fb45598ab1027228142f5803504ee328a106c319041a33c211dd431294a1f043e287c907ca08ec58d86a929452c6e3e087c50f920f9458d94a2964b0adc18c83c096371f043e287c908121a4c35582648f0f463ca5a426587ba00741f28ab7291e51a49d183a4847750c400d83df294a46e43c2846f294a50c400d83df23721e143e087870b4a00743e287c907ba06f4831807101f633bc11d8bf5234e1a7c58d85970f0a0f94202854b00be0994198949716762ccc59286e71acf18f46b354978f42265ca4acc1128a72acc5578d3b15710996132949d031e0c440e08ab7292a2b6c532934914912c6e1f2945329ea13dc25e933b156e1e844cb899d129623cc58d949714c22b5c7968a44a34f1f041f2949e8f0b1e1431850638b4a1f043e491b907ca463c9fd8105287e53d48d380592826527c34f81bb293a0bb4196830a8f0f50c41ef94a50f8a1f242d2801b23720f740de86650d261aac3c3857d19de463c9fd80df29ea0bb4196906306111e1ea1887c50f92100c34994f884cb09943c394eca9f32adc3d194f7933a256c5528ab304722ac46578aa8a9eb201c1e394ed8f1218d2a52c7c10f925294a2254eba8260c42a72c7c528fd538e25987d2a94b1f243e294e30f8a5292a71c5db0d260ecaa65c63d0e56425aa63ca7503362962a62c7eb0fde1ce4a3254c3819a4942a60c27f04c94c2e3f794ad1b124c2aa5ecac519762a5aa58c6e723c952b65648cbb153552ae57c8b23193a2c4aa3bcb2928ee2bf2a4dcb5724a1526654d836f1591525e9e289db0dce4e92a48c72b2141523627784f30d215216114818ca8ef2cc464e8b16a74b52445354d359a6a4e9241ac997133a30444b1898310694c2e9858a9c9d5f201c7575465958e0dbc54c48359d06375c37181150ed21b3c36882470c9220d247dc8fb15dd51764b186cea8b30cdc74154318f9201b29f3ca97158a0dbc9f353b196762cbc5818b3515c21e8432193b0a77b16ac5764d35a77a34d43d0863d132e2f648294d659aca27d29d2d48d164d3ec69248b629c972c94a558ae889d71ca47254417a8620052036c7c1071e05c40de841709d63ec4350869b0d463ff420a805b00ba130c03693a528b21eac3d8944b07860f1415d807102dd51662a987c51f5e53f2a25c7c5220f2acc55a8aaf14aa29bc551872b213101b63508ffd082a016c261805d0d361a8c1f291070f561ec44c5806d0f8a53ec2d291b9020a0f2403882baa20f441c9d994458bb65112698cd31164151163e288fca20f154c3e294050172441c1908ab911fa176c95b91b900e20aec1e08331298150dea2387eca82733bc07053dba05e2cd2883c8fd27ae441c5898a5f1586426c58b5107a7ae177c57c8a5b157e426c57e4fb189d605c420b838f037a504c35986b5290a3ff402d84c31f62441c2c191ab8f8a5312883c55327b6200c5da91ab220d4f6e2a993db276617dc225947900554f6e9ed942d955a4fe65518a8927c3330455453db80563ebc00c80950b4a0c440f785fd80ea17f27d8c6b3290a1ad41f28fb110060c843db854b0b060ba41758331031e1f1455c93f9135a386c557865b1a76254447a94449f63130c02e805b1ffa50d47d8854b0f620ba27d8c55301724f6c9d985f90bee112c2bc80df062e3ec29edc7c527c231649ed53e18f8a1eb41739231211a4f6ea1e8ab313c21ce49ec53d1a7c64f449ed93e080db50d440782e90a961eda00fc06d00de01ac00f5413871e5092a07cb2f16722b345508bfb8e5e3332290c003155d13ae0b88417071e14842c684eb0d421a6c7fe8415097a1f14a7d949a89d705c420b858d071e14841f284eb0d6a5214400805b097a1f1484289cb157252844a48b99239913ae0b884170b1a0e3c29083e509d63ff420a84bd281e1f145578ab91562000c9e844eb82e2105c1c786b9282613ac4e58bfaa827105c0b8858d18a613ae0b884170b1a41241c7852108da1f14a4384eb182a526a20bc38f02e2105c35994018d4250925fdcbfb15714eb6a4787d09c8f26b44ac91cc8eaf48c4a1a82e6871f1f040b88757071e16ec35385a70d5a1f1472352ed8f8a415ea4385a195463334544438f8eae05c43568695037a0e3c97687c520ae154c9d694010b4246ae7d791ab0b49503e2f6949aa803415c2a986950d4e50744028faf2996169431784e11c314eb6356869513960c6ca0e830b1326168406e8faf0b4a17dc0f252ed871e05c435786950d4e48b63e2898f1571415e34a858328ed3f868208b38931f29545588ab514de2a8ca248ab28b4348b42d0908a89d738642d0807309c24eb21c7c757082205c433284eb06420e3a275c75702e21ab434a86a70cca06f44c784eb0f8a415c35686950aa602ec7f093b3235717e42fb92fd089615e27f0c6a70d5a104427286951fc25402272c0bd00e6139495b4fe18aa602e434a86a70d5a50dc2ed91aa89d705c433286a70d2a1ab43ab922d0f8a386403984eb09c2422c7f090578a961ec41754fe18aa602ec04086312a01263e612831705d6152c05c87c518b2203c7f08cef131e03827f0c7c50b4248b470c857320ad1d5e0b886ad0d2a1a9c33281bd1fc2) (ReplayFast.packedGroup 6 0x522455c83d514a9121659687c90f8a2fd435586a928d2121433787150e421b0c67f4485836e06bc3e487c519fe4c5c361855700be0b8c8e592ab29ba12442424cff99fe1f247cbc7c5047133fe3e487c515622acc52a8aa50f461fac4ce85db104e23cc4ad8d71195e1fb420e8aa90ae633fc2cd4b2d8f821f243e28b2d0d561ac441a4b2d8f821f243e28d230d522cb2770c0b90aad391e5988b171dde1d9a2bac5ed0b0a15d21eacab10e5e284c4c88ab30396190c3718d711bae1b348408d3107aa129486b4dcb8c8a19d2614d487185134c68fd84db130225646b84c29956229545598c29151120d6a4389bf13d2284c55c8aa515622ad455991930dc61e8c3f590a10fda141428084fb027220d4139881c9a472ae4a3482f115662ad43719487137e284c5588a5514de190c3d190a10fd6265c4ce87ed1822256c09c8e831bae1cf425588a28d8702ec3614ca39096241c6514cef826e33ba67fc139142627a42ad8605146e010c67f881d18aa109422d4cff83963e5a677c13301e1328e22c845b0952142a5fac66100d92cb653787a3133a256c4cb89bf14262a945588a551566264439c94731ae21fac657841d09b610842ed813915523bfc163857d2056030c0468c4b146d2b7e1578290907f2b842138b028f0b0e1c1c280148d8b5314a4c8b2d15011b0e98b855688eb18d423a86328c4b16f4a1745d986fa328a2d1c5bb0a9d11be2cc854e8833210444c82a687bf108477f419183220ebe16281c7107d08363d18c4104190e3e16181cd111508361d787ed122a07c48aa8a2713fa274c7d48b2e83e328a450089d71f522cd203cc0790986083403681f10d2a1a6c3c2904d0b76422c3e487c525ad07c63e0806d00f20f943e287c929461a4c2d38ab715722ad467f8ab280db1f0403641bd95d6487457d406d841a01b403c84c303e206fc20c838f281a1ae42d1801d08de06f41f287c90f8a169c1ef947f19de1894629946c87bf501470d94870fda2ae455794cf1566520c1c98d64871f0f940f8806d00f2169c261820d037e50343e493c083e31f040f886af00f2130c03685a30f920e3c20183dd003a006c332820d037a1b0c3e286c50bb20f7c3128adf26764bd256fc6af28d91896402831b176a0c24312911f03dd1b162e0944e87bf169c362805f0bb20f7c84681c1290e2ae45588ab32832372ca0843df86c251b41ef831106121eb43d880e100e604f498443df87be07ba362cab91c8e5062361d2bb0f8a513a0f8c7c103e10e965598ab1154609966918a8883e31f241c7840307ba006c332806d041a01e42d381bd07ca1f1413286c303e20e9456f41f18ae62fd40f884c30b821894311805f23920ac436283c707920cc418c94b326c909963e2806d0f920e3c2018665041a01e40de86ab07ca169c9e084c300360f742b98bf50b4e09947708331157234c43ea4ee18b821894311906900bd2fd66988bf5157134c64d68c4128ad2fd62d388c51b320d8c97a45c594b62bec57e8a91039a50422a3cae70a0a2b3a1d5d1c725e90e9e0888d1e82e32a046838ac880db05c403c85bb0b8a083426183e5074e2fd4826908b0f8a1f24036840127a10e9e0b880790b76171410684c30b4e0f94353904d21161f143e4943d07661fa41d3417180f2151c10684c302e22fd4826857282e301e42dd85c50b4e0f945fa87c50f9205c420083ab27621e844cb899d1822256c3e893f50dce4eeca544bf5881250c23c2c6950d4206fa2d1c6a70d6606fa2cecad71a622c4a272c289050a1a421efc285298108362ce8079837a50c400d801d07be0f7403c87c50f8208342d287c90f0a13942d1946128022fd4a1f4e8fa8fe33bea1c93c897eb33bc5fa92d68f0f2ab48f38aa68b471f242d291b921764aec23684bd017a50ec03980750cca1a54357878703de53aca3644e58f0a0f7c00e87c9003646e41ee83e508121004845840509ca3b842d14b1b820a4fec8c78059230d168e35f8b1b00e601c4677875b0b460c2c612831b28952c6e2d2810527f6463c95b87ab0f623a3c88344e58b1a1394318478587be1f242d286a70d661e14a1f943b252e1a9c359869b16354cae9958a86a52f200494b478587be1f2400d91b907ba422c3c2869b23551e162c68784841b1f241069444a34f50148d38b38a8c3100ca27c6950eed4ef634a941ca74713cc3ad510785d2441a9bdc5ef0be2005a995cae115e629ac5938b1d0c1a293a970ca950b562a3a8d3cb3515c22bcc59394cb1639418e9de8b169dc31a8c9e84d359a6a276c5404d3593b63c945324cf18a4e2f7a651c2af078d2c6e55c8b0195662a945588aad155e52c4553423b8bb61f141d9420d8f8a01e43e485db0d360eca03cd431037a0f94a5287c50f8208ec03c820d08061004a068d34841b01e43e087c50f922c020f8cee1289d01e600d83df237253843e287c900f20f943e08ab70f42265c4a594a1135501e61ef87c50f92169400d91b907ba0f942048407041a01e40398cef017a2fd40f840798f82041408480790ab6181455c8aa7156e518455a8ab30f421cac3718997133a30444c18e831bae3f643b487670fd616cc1238c55027217ac4988bb916c101e63e08ab907ca4f04a2b8aa928c62a9c4cb899d132a149c2d98bd91822260c4798cb9206230ac47e8ab5156601e43f486e31d06))))) (q (q (q (ReplayFast.packedGroup 6 0x50361a4837d078d14e64a588a70a722282a01c019017d331e3d280ab198e265aa00c31f03620862030c7c100c14ade41892b6a7eb0b4c5f353f195a2177c56a406180c21f143e483b2a7a3043c92b53c18dfa35fc12587d2a77735443cb9220a7630b4c2a04485856e0c7c403933b078501860308484a6cb35e45a18a2c9a8b151429e80ad1a8901861ea80610d6e1f1470d9365144a2c7c9f28ad716422c9c3d08997133a258c4ad8a051ae2455413b84db2102108444988c11a4e09c437782431d394d963e283d51c36018435b9365145e2cbc59a8ae124be1e844cb899d1296258c4ad8a051ae2455413b84db2102108444988c11a4e09c437582410cb14d963e293650f414ebe1a794d6a6cb1f245598ab1132e252c37391a11426348a99fc80717d94ade022845ca4cb201c0b48beca4c30734932406180c2121291ac9ad1f5248ce1b88a0c9b03015c5b089071b0110b63a1842d0ce936065a385091b0148ae0e08308a4471bec0518b431a9547f67cf8b4322c5317e3d08c5f132e267c3f585b10b5e30444a187430e8a458c6f45193932e2674608800f12b6458c924911ea303240428451499822003c5064f519ea21fb4136827703fd06f657583f70b6606f286bc7a3133a256c92489a11056265c0078c11244a458c86b883d16c230e444f8b47054a04cc1cf5139818603b20f2c313087610dc9b7899303c9447e2f185e5168e2d842d8833b0fa9441e2598656806f2684415899718220cec91587d4801f30444a586fb001e4a9a01ac037006a19e286bc63b132e252c051899d12b6492463f8c1117b21fa409c92350cea00d426d86c1103901863e28060a0cf0a6c8fe4f4b98222f6457489f9144a273c36085b329023c9e25887d09e1b0cfc9114e4b8b5e1bec3e84de980ae2d844838b470a1236be8a186128b47162c2d1406d87ca36bc0364d2584a64982506d2252291018603088208d8317a45a38b6104eb16d486f87d481470fdc37d865680c301841ea80a314c62c7c13a8be30d82274c4fe8a27059e252c60891ed13ea383c69d8199095e045440f88bf1a3e1fac3f790ff06e60d0213acb1f1c361e8c4cb82750d831f0459742758dce274c513894b1822258c8f689f51c1e34ec1258193095e045441e8057112a23fc166827517010b3626b90f0814701841ea86c10e720b3405187eb0f8228344dc8a6b0f42348e4cb899d129630444ad91ed13ea383c69d8d712492455412584af022a4222051ce1b089e028a1d7c94b182248ca051c7a322aa26744ad8d71132e1ce45aa81c7039a072c3f582cf075e04e426d8963006a4204422889311d2154445080a300aa0894793455189b615741eb842e875f1f2450940a39182224c05142cd8f820f54530873900c2386c36082cd0f461fac4ce85db12b615449e4851b0b1616ec31893af0a9d0b36167844f15d227e451289cf0e72386c3d187eb132e26745ec895b1ae21cf46fe8fff22aa136c840813911be3d4c42288a111d20b345748b27000e022c217855b1b06392c2d983fa822f04ec08b808082e3146c2c2862e80c31f0403040a3859a001c24386cd0daa1bac138406187aa05c41c88061140e28bc5978b27166a29ac92f87a30fd62d544ce81cb039a256c1d78d7080c305c41c883d50d82028c03088218f922aca362c5bb236115463f58d230ce9018670d88210aa20bc42998e1b089e1ce43628be3129630444b193f123da31fc7078d3b170212bc12581151bea237447188f900ae01848784d23883a176c6f446c58e7228944fc8a610f461fac4ce895b1ae21cf41d7d13922a9028e70d86c5145228044eb8b2116522a045328aed219a066c3d186df0dfa1bec4cb899d132a252c608882712b64fc48c083ef075e2c5c0518afd26420b141638e9916b9028e2ad8d230e4e028a1d7c5ab1d223d2c41e8839112a206411383ae9a47201c28d85850bda419c312862e81471e8c4ce895b132e2f643f586751ffe1fb426d8139014620725bec7431e1920865318a7f27de2c7a362c7c917c6252c69245518f9251a2106c19b23d905c61ea8e1b041a1e8c4cb899d1296258c4ad8171145e2cbc5938b35159a29aca01925f150e28146b893a506e235e486684db2102196c374889311820f3c138848716f905c61ea87a3133a256c4cb88a71822252c1068e1b0d82348c3628a291402275c5908b2915922a04532817127e249241b98a2d00220cdc0cd85a707ca0b7404e81130aa22d842c08b471ee22bf2362c3d50d8a1e8c4ce895b132e30441068369104228140e094b69bd316042b94d2387aa1e8c4cb8c111296229c69187c91a4b2abc62791ec9a47386c5908ac915022994576817127e20cdc0cd853b05b9208653f8ac71a4a2c7a362c7a3133a256c4cb89631822252c1068e1b27ce1b14a4c946528e24fc492491ed0fd21b9c5028d711c1e34ec1e784af049605dc5c086cf09b620841124c29818603c21eac7c907aa2ada4c8c0ef01860c3241ac739135a25646f49410890b1f2455b43d5890a0f5435887c10f921f1441a43d5890a1f143e487c11a4630a41ea87a1062626744ad8991291141a60e0934899ff4dbc1854b2d80ba4cfa4c8c369061207044c843d58f821f243e28bf5165a12141ea81b50cde415c99a943529dd0f563e087c90f8a1e8c55a8997133a30444b1895b2082) (q (ReplayFast.packedGroup 6 0xd435386b50d66171437585872576316420e8aa71572386c5178aaf1c562a92517c949173208e433a46eb8c0a386c5538e6516062cd44ef8a2f15c22c9c293842724be0fd470a86750dd21bac4ab8bd91a46362a732caa5155e2a9c5598aa907ea27d44a48b9927e5171601a86a70d6a1acc2e292bb083a2a9c55c8aa5155e2acc1fa86e72569171673285c49c570fd49fb45c595a22c0c57e8ae315f238ac1fa85c5196a27d2794c01b01bd3b5676a8f03a45642ba732ce1b04722a9455c8cad12ae252ca508aa707ea2aba691cd230a8138ae39c8afc9bd31ce456d4d3d84b2097c1e3400d801a535a691c1130b712dd65ba8c6e98ff06dc337472995622ad4559872918db2ad452a8d8f1545317e55e8f4d14e12bae276849c949b06d48984a2784be046c02f4a07895e441a4feca7d0c7629fa037c4f109da0f8c03749fb8c8627ea4c6ca1321d51b0e95687d08a3b0c7c28e46c195e62c0c68b8a868d7b14bc2f08b708d77155c4c282eb03564c5a17bc67905ee21d22bad06316691546a47948a8a2b05ac31a449380b21b0a231c61115590fae3cd898c87ab1bcc68f917705b63c4432a8540837b1e6c79c406d84be096c10c40358f8200d2030d3c90fd500d61ea846d07aa018435d844f2886118c01a806d27aa000c1f594e480db28ac4ec8a0316722cac58c93d715fe18ec3d08997133a267c6208c11001e256c4a18e3b278210b49248de8806b0184231803507aa510c35d86bd0ab601b40de84931b123ca400185148927113c1f5863b0e5e000c58e8a4f150e178c2f287a516aa265c4ce899f12b62184639894b145e281c0fa87ed04ee124c422883311d20124217855101de0f3c450850385a6196a0dec44f0aea5392036c31f00da140c0de94510b021bc43d08b45132e169c60885530a9e1f4c05d840b0662168ea6b805e837b140c64481bc8a07113c51589d914062ce45958b190c76292c3d08997133a267c6208c11001e256c4a18e3b278249246438d8080db113c2ba806d07d72cbc58a86f10bc617943d08b45132e267430385af0b6230444c1876f0ece1f4c13782471e0501b618f82cf0ab6113c0fa863b0e5e000c4ef8a07145e2c7452785e30bca1e844cb899d12962f644c1895b00da140c6398c6d03824a1c55083eb15722bcc2c093af262e153a1f5c63b03a2074c1f5884500a223a494c83ef085d15d651589d914062ce45958b19149618ec2f185e50f42265c4ce899f1822003c4ad89432782492442089011a3e14242d890ce88c7118c1ea846d8f922aba231c3d500c2118ca21846d0a2b2cac3e2904088db11b43d044758f922ac2236cb2f16561bc44e989fd144e265c4ce8c1113061f443e98475022a1da43b387ed048e405c255927488c70184231846d19122ce2249c3690382030c17c9175154111b603083d528861aec236806107aa510c3d080612896118c59c872f145e281c4ef863b07aa1aec35e81f5132e26744ad8c7318da107426d8e65288a149c2f4842b09261fb445082770302475a249d12b16e1118e03094e500c20f54a2184630f4111d63e2948688c7018400189d91456348c7e9403580c20f54a2186bb006a118c5918b1f158a1cbc3f5872f16262c9c4fc8a25139e1e844cb899d1822260c90f87ed06e2405488f44678b5e1f42231c46316562cbc5638b1508ce1e8437889971822458c3e887eb18321fbc2d785b10e6e0dcc7814467962a2cbc4e989fd144e1e843788997133a30444c191630fa2181c2d787670e6e447a231d3a900062b2c58c87a10006280c4ec8a2b089e464c62f8a4a837b2cac58f8b2f15d6118c5a2403580c2202c1ea94430d7600d40de85db08ce124c2368c89164511b631d943b0f45119e2c585bb2092153c05d846d210906f62dd94a70b4500d6302806107aa510c35d844f08ce176c2f6803516562c7c5978ac7037a145201ac03516462c9c5628af90e5e3d2a01ac63b289651143d08997133a256c01a842d129631fc608863b0fd61fbc7a1872f0e8a28ac59c93c12291119e03083d5288611d4233849396562c7c5978a7f27362b1a233c47500c2202c1ea94430d76119c3e4849288cf2c8c5938ac514fa1e8c39789971e96304457c8d070b0a169c23344758c0a018440583d528861aec227847516562c7c5978aeb158e2d142d385b3289e14563788aeb13a627f451387a115f6265c4ce89950a4e2f6460889831862458c3e990290ece1dbc39b83930d821fba23ac3d50f9211d45574493a8422ae223ac061289618ec3e4860510160f54a2186bb0d7a15d4a2287a1132e435c5ec8d3d08ea515c71594350a2a0b9c526818f092650146bf4e2ba8ae512c69e8e2b00bd515e08f812105d138ae02c81b1010238ac039813b003616943e2849c9a7b169c3128d83036234f22bac06110160f54a2186bb289e15d43d0544f8b0a119e31784670ae515d64ce895b132e304403083d50d7a510c30287c92896435c35d85a70c4a06c42ba50d783ea0c544f08ab90c7626744ad8035132e252c63f80031456435c5654575a3e60b9c2ba8d99083a31cc59c4f4b95d2149c3d08997133a26544c18c31243e1fac3f683711e95512e577800315e5511657f8003160502c604680b0a5870e04961543b932e252c03685a29e6f053479b5439855e1d34962543191760c02a17c527151d) (ReplayFast.packedGroup 6 0x37c600688011e061ca49e781b506464712506c44d001a37c45548a37137e284c5588aa713d22a8c5378ab5066e42644d68fa91a0e43ec7b883710b66283284cc0ab122222a46138eed05b93f9619b82d9220a229445486f70df230c491a4df1a3561814006876110023c0c7cb91d10f8a2aa45588aa3142627a4a048aa5156628dc52a8239084e010c3218f711ae237c44ae85e90fda23d41b88ca29f2f2aa47a6caa3154e29bc5448b67146d3c0e400915e9dab06bc5c34c35935a2312226cab9089a508a394c3170f691136394800d100230d4553844d25660c841928c0f155e50245378a55146e3a065ef8aa4889b1ca4400800d089a161c3d94def827a0202226c729186a2a9c400800d089a0c5c18e8aaf281229bc52a8a3717be457c552444d8e5230d45538aaf28122a245518aa91562003451b8def154a16442264def87ea109c1cb889714aa246c1918bd9184e29ba312c8b51f511136400851b0c6e18bc0918625010201cc038844d0f2a1e4c383875e9bd30adc1108223030e4c5401683cb04c23a025b8c63b116622dc450895b0a5a14bc2168c6f1c722dc263ac95920ea31bc0c79150986b1ca400688010f691ca63949424975f4f2c58e47aba49e1e5c7054729955a2ae43d5872917f22a9c2d58baf14dd2fe618b8aa315123e5c66647ab8f562ab25d2c0ab144f3f947d447ab956200343d587b90b121f1455c8aaf154e16ac5529311156527d65fa82e905d650d451347ab8f8a27d2394c00d10062fe45d2832506362ac455694b30f561ecc5538589265616ac39447ab954e2ae42d587aa974b00345d24bf9801a2e9a5fac097023202fa5b7c79b16de0ba25d7cbaf154d2f768868a36975f2ae45518a3716e72314580cc752219263e55d8a39015637ca4a7c7c515651ec65568cc115451eaea598aa7281229bc6278bdd146d1df65578a5514de2a8c84c8ab2801b1f04006477781b6472a394caaf0c7629bc5538a55154a313c5568a3707ea18343cd894e801b2ac401a8f4d17ea00343be87770b061ca45c74777957200343be80351e9a1abc2e287ab0eee4aec2c387c5083a15dc0618ab514de2acc6dd8a5524c22a223bbc0351e9a1ab42e287768f5700343be80351e9a1abc35685c50eee161c3e2905f131d1dde3e287768efb00d47a68bf50efa433ca0e477d957200d47a686af0d5a17143be8ab5154a1cbc6f7477d8b8a003401a8f4d0d5a2fd43d5831b0f8a521c55a8aa71552149c3be8aa51566190c5fc47ab8d5a1abc5538ab51552149c53787ab137e284c4f48a55154a2a8c3978c2f066e2fe489e86df0df21bdc3379235031e22a484347ab8f3226fc50989e914aa2a94551872f185e44f465686f90dee256491a477d954a1cbc21387990fda0da476a47298aaa02549c346c180f21f1438f410596e64912041c72f1645007e3608a4e801b00d4781800d17ea433c24986af0d5a171400f8ee10a9e1ec43d58b2d00be020c2d28729020a0d9403982e70a3e198a041c4bb0cde06bc24880828e5346e42d2810500e2051415d83c8803f00d400686af0b8a3c0c5fa90cf0f8a4c5c0db8b2d0cde0c8436f950121162ad420e87291565003601a801f06461ae478185c50f8a1c7c03c90cf0efa160c8de87b70b864c5c006880e8efb386ca55947727c6521c3be8b012889007e78180350b8a1afc2c78baf0f8a1c7c03c90cf0a9e155405c90d706422ae42e190d726764c5c70d859f05ce063c0d5801f07c6107421b8de9290e19d44ab894b186a2aba86bcaaf2842503a6f4d3d727a52ebe7818035062e2ebc5fa86af09262cb498b805f237a3b846f4836505ce06bc8e5803b0922504a6f4c317165a4c5c77091bd0926017c86b81af0cde12ec6f450d7862e472c86b80e0975f00d478185c5062e1f1438f8079219e2ebc2c793370a9e155462c898b0b86203ca0f91cb21ae03840f2908aa1af01c41c18f4383de42325d7c7c50e3e01e486786bf1e862ebc9f150cf8b7616342a74f439e862ebe2c191bd18b2170c98b880f03622eba7a1cf4329553c0e55c8f030f8a00d47a686af0d5a17143c3c78721924aec20e8ab515661b8c394cdbb12b226043944787954a2ad43c38ab2a0ab20d46eb4c9b993619d2781c7c5006a3d3435786ad0b8a3c0c55294871bdd3c0e552948715520c5c2138ab32812190c6ae8f029bdf2aa4a048a55151228dc21381cd112e37bc33d5041a9ba261281dc25904b60bb27a6cf4d157140e62c88c529e0730940618f029fa740e43e84f4d8b8a14862908ab49e870c5c7a14f4b96462c845898d6f15f13d0e0018d23166117163e285c49ccb225c0669431124538ae5ec903a99070fd417482e7013a063c6414a2f830e00f23bdd05514b517165588ab90b8a1dec03c803510021eac3538a2f0a9e169c71589f593ea2aca715d08b083a522c4d689591ae22aca2e2cab10b8a2ae2580ccad075e255a2e2c5c5156527d639c943c8b8b1ce401a86a70b8a27d45578b01287937a65d785c30b4a504c08281451849348e1d78957140a45540e0836921192c06845841d15661b9c39c8d711c2a255c1f28c11226e46f2517c0350d4e1acc58049f5957200d43538aaf006a1acc55285c5154e2acc1fa86e713ea2dac4d78d4b15591df66f486eba7e21faa2e2c0350b8a16ec2c6862f0a9e1df403c45c59562))) (q (ReplayFast.packedGroup 6 0x6faa1dc6df1e5550e6566836f154150d627784f30d0d09fe141827f0d110a2614282890d114f8e9f18aeea863111c95d542f900a16442408e550051509e0cd8a56a8471644240820f0f711e764a6865d05a61e729e5d3cb1541508656e872b15b54f2e566836f279550761fa863d1025506e9ea8c6108361a22a07c28f0eb5502e01e803f0d192d2e2218b4aa80f0c940f082ad043550065688ad515ba35bc56d51a595d2469458953ff94fa0b0c54b53f78f2e340a9f9c68d0d0e0a343ad53f18d46078434653e38e562bb29edc31d1c851dde5628ac90c7a1dda9eac68d253e1a1a9e7c6a308922e0c9e744e989da13a434353d38d1213c434653cf889200f4346534d863a493a563d34d158d4f3632186cea7974f6c59c53c189221322563d4cd158d39ee73d87209bd31ad40268de899e32c0c5798b2715c22a1c5358cf1149d3fc61fa8ff0a773007477c42ab855650329d4d3570cd212ec02f5137a85e2a4257dd13715f534161618d04a6e71bc48f1426584ca2b1a9abc66d04c219a29a6d4871999441e8838a9889d750142758b22a59329fc54392c914f931de157838118ed4cae4ab8d70944b275c5008a2916c527e64e789f9144a2d8a988c4c70e454c3e5438aa105862a1c6d38a4e9cbf0c944018e5e88c716ac51b815f08c508ee3e4823aa5db1e543c5828305712c062d58b00a58b1e6c5ef52c181ba4aa2580cb011a0d2d0e5a1865ca56b02ac07952b39542341c53642bf890211fc25e82bea5474ee417e50c78d5e0c8c863529996262c6456a9035162d4a1e9438b9e9f972a947e58a54a50f31846125275863a394a933c31d1cb94986614857c9ff717dc2fc80151ff5493e1c292a28eef2b2c3bb8ac4a45b06cc338522b8d721eca90fc03b007a0c3263bc3c9078604840b748d598ee1f520aec36f1d1632ec5a3911f16c226cc0ae833b11a946965628a97164e4f248d28a4489d72c7c5628a61164e13ac59051d7859620628e4c38701ae30928dcc713191546ae02d80590e45469629385ab1059464e02c81b717110a661b58299073d45ee2828fdf0ed9372e2158dca832f20bc68f8047032e08124eac42713a945d60679250a2bf1a9c7de51518b5a056c308415782ae184a8a4c42b07f144fe7b98430a26f511457c5107a9a22a82880c7c515b5249e2c88926a1e30c8c357930c84cb5334562423b8476099266ac5ab17b2304466a9146a18f06d486b8223043e09fc0f94d9983de00644da4b6f97b230444508d9916dd425e40382af0e061d343c64e55864a39526f4c3251bd245a2042c793010a1e3282ac4c1057d40ae05685ad0a7d40a637a819d17292e9619b8ba4906f1d0441b4ffb8bf244fa768c445284d305e1a88c1691930bf406880cf11910f5637a83d49b033b446c04f59a34245ea7abd1a11ff501fe03f90289bd3201c6f4407d80fa4692722d1a11c8926364df898c883301f420c4eef804a431a772c1272699188631092c49cd31884a1c473d8c861cf2717c1eb1eb12fe615894008323191c0c84b2d898e4c3a251c1eb1ead0b3625182cc962b13bc9ff4a15894643c22a6c54d239128361318a1480f701ec03e83a091171c2433548358e622d1a132c7c104c91e1ea058aff14964f5c772477795862b2455d84998dc2425a226c7951d560b02132c00d141a09942c38c0f0f661ee4400844d062e4bb2226ca0d001a09942c387b90f662004607844d063a48b2226ca0d04ca161c2bb80c3001a1ecc4008c0f0f8a2ae45518a6f156a2a2455986e31bf50996506800d04ca113418d8321064a2ac424c87b30aee15cc40180c3083a29bc55a872f151229540e6926689330994226831b141a0c9419085890f8a2ae455894b314de284c55389e9155a523c51b8ab3154a08e45448a550156190c0e6888b1b4a255c5ec8c112056151474883f11e2d11365968bf904cb2ae4506844d001a1ed413288030f8a323ca43849922022c545958b2915b21b8c2828fd2893311345068c8f001a1ed413288030f8a126486b804d1c5e1e1c58c8b171cd24f343bb81b7106a415474185a706620ba45fa80bf0b4a016ca2f87230cd138be506844d001a1ed413288030932435c3dc8c8f009a521c3c38e69279a472c3bb81b70ade00ec55a8e2f0b5641547778fd30dbe19a4a2f84072676017c1748119024e1692717ca3d159e2bb4a038a590a8e1b8c717898112fe23c44b193731e5939a60da94ef17bb0edc11147878f6a200c647804d0f0e435c0da8223043e0ab40f9426595722ab4006844d141a323c24c87c5154e26fc5098ab113d22a8c51b8ab3154a057c132930d279a29540c78043250220d449f8d4b1f06455437686ef2465099655982651561126655c8a0d089a00343da8b2d1006323c3e28498965b2a9c55c8aad0b5623144d6891114de2f745514a0d801a28345968e69100a300a734caa91cd2506a6a6c52f1a99435e0d791c49e07177c9604e69801a28345d38b2c9be3130c3344b2d95522834006844d165a2eec4028f8928352cb63e28aa92966284c5588aa713d250245378a89156628dc81580ab019a216c459891b01de43e483e92510ace3dcc42081cd084e4d5a506cab9235611340068a0d1be23c0c18b87290f7227d42c886230b4a517c3e28b2d1cd219a2781c44d235628346f88ab115122a8c1b78bd11569) (q (ReplayFast.packedGroup 6 0x23142d38e1d013a4a8c5ff81a880f755b44d6402b8b0600ac2a985550986105400d83dd1d7e037c0a585728057160c03d85db21162e3c04a938700560f7402d841480f7160c3dc8325007e233403d8b1d149e2a845438acd02be0dbc3f1839c80f701ec45489ad007e160c3dc8325119a27842c187b9064a07d474f94bd01aa28b465d8b4f1a0e26f45088a35152a1bec2d88817271101ee2c187b9064a278403d80d58f922b0203dc03f0b061ee41928f05013a233474f880f0ec207d42ad87e300f60b6416e82c327fe0b1c0ce89e7151a28d454a815f1d66495c1b983711132214c42080d51f063e8c07648cd919a3a7e5388cbb14d923364698943119a304474f82c327fe1fbc4f389bd14222a845468a35152a2a2c9598a2d06e60dc40af8e910b5e3e0c5b14e9f813a233c45488cd182222d44f08bb705b21f8c50b89ed159a28e45458ac321f21fbc3f588370f8e52623f1c33719762a820d4d4b314de539c16c403faad61f740d4803f2ad6160c3dc831d0fee55a47f38bd70ff255848de8e1d0fc60f7420a805b005649c42ed87bf26151f8e2bc85730296558a0d4c03f2ad6160c916841108121f8c70e8e9f036606a402f80b714113a7e3ed866a8fc717543f18e9eaae3559c97e556d916a4a8a916c03f2ad646f42ea87e324594a8ea5992a2aad300fc2c187b9063a55ac3fc95610f7e1f0c82b52a3a5462a223f2c5a72379174e3f6838d95820dbc549403faad600fc3ee91bc807f1a8cab587ad0d721abc50c95690ba600fc2ea87e529ad00fe2c1956b0ff21ae43d686a31432036c06e803f0ae61fdc70e80bb071a0d7c2d1438d898a101403c87c3243e17fc92e80751c6100fe1ee8525007e01d492e87c30719174e35c86a314321abcab480db2ada422c826805b0ba600ac70e556d8d46176cab6556f955a2a946d18ab4aadb1f0c3df83b29433160c50c556b8b0648ac78287b70d5e1a8c191831d1b7255a450cca19171d55a62c195632acf01cc0a595658a4a422aab1d2fd01be154c00d85d30829558635a87f51e0936e62aa9387012a006c5c78db90af13f9e8d48bb31bfe025406c8fe70bfe3af4279820f268548be379922e809704f4025555f8b1a5182aaec1b700bd556e0c38ee6aab3078c5d155578e224012aaac18f05b9554e0cd86f121215546671829b014e2d82aa7c421084a2d22aa6c2c31292254c5ab888f115e494410080e905b531264018c48aa970f3c2174a27866e289aaa4c6a30f69551e351946290872aa45448aad14de210c51b554587c2215e274849c8863212c47585271e76158c42b800708610ac6110821f056200b2aa1cc69167e55061c1841a88fb10e4201847c9917017c6108c8aaa7f3b0c308553d8c7635faa9dcb1116122c1ca9cc00316192fe65fc805eaa6f54d4a96853eaa6b149c57a553383c20ab41105531840e1a32a97c43d0a1a11f2a96d2a5162154ae0d381db043d0ffe21c83feaa53390c0f192a0a4ff0b1c93f5489929635e4608863d1c1e34ec5039488aa4f1a5c3345525881e266aa90d5230cd201d414195210f15548e3348eab0f2a54862358ef6aa3f08ec5555115866e0dbc6838fa9222a26ca13ec39104f954761b7862523f11fee3fd91b0aa3717dc2b593f2aa33089436955178d324c32a8ac699213d544e51b8d0514dd43ce37b90f280ff01fc706551182c60e7aa87c63d1589543600b946895df1a8c6c2454795e62bbc2a38fd2aa171a4c3435509956a2abc55c948f1689541e0c581ecaa0b061c0f955038c7a53f2a80cae109322c9aa7dc8391a3e2064a7d80cf20f9094e1298234a9ff3f6461587690ece438c7ef54fd85864c829cac1e3272953ee4208811019e3dcaa76d4ed156553e60ee93d2a9eb0fd45f354ed954a40d455754eb971206cc02f50ed8bc243b2a72c69527a900ce0198856a9c31a8c8d650318b56149c4cb8995133e31045ec8cb9128638ec6c18fd11e7640c43078611099e53821b3c3c307920d2499d826302420d9aa70c12f01ce0582a68c5ab11892bc65788aed15d24fac57954cf962e2c4c53d8ddd14bd151e2a38aeea5334a6457354cd95ce360c57b40358d3a00d2a65caad146e34bc55154c5964e31c459754c39606293c54394c315414cbe358932ea9832cd459c89fb165d52de34b9356a96b06bc3374b8b9bea2e2c50a54b1895e12a430754ab966a18f459354a988720f8aa52c1f5264d528e5528aaf1bbe2aa2a50cef70f1d498620e845524c1527e026821c835b06b43355247a48e1e82a4ecb27150e4334535549789d2386433491ab275119863308078a9130cfc7c851f787c21a1a7e6c1e326a501ae7e6806aa26b256489a4b5d82ea2d72275d1f709d537366e68eb8a9070f4c32b5481935a304448e92691d7151de2c78c3aa8e352cc4d688a928e229baa39c323275d310e17e8c432701498e931879b072d51c619b82d6a457163c9154bab8d5a2eaaa36d263084e1e5c44b5263884e073406692631a8d46b63aa91aca8d311249ea5465970e3be40dc805d08254de62c39378a8c7078c18e92a11c8551863fb87b2a8474f4c21e850f28454e465518ab514aa2acc55c939114dd514627483e127a9513e35181e3063a4ba4346841b1c854d2e9a58984893318f424c544b88861a1aa22c8031775510e45a8d28802b33cc00a41bf8986) (ReplayFast.packedGroup 6 0x1a6c40087291b0a0074862841d17d21ed43d9858d0b22004c5d382e3037640ec130878d0f2a1c9c27b85a10f9247245728b0715ea2b4c4d18ff09acf359c54b863d1535359e3f6949906de543a4fbca89155e2a94554940914d23fc208dc69b10021ecc2c88d8517d22e9c4fb811b24fa1a6c40087291b0a2e9c5f487b30b2243144fbc449268201d44fb411b8d3620046c287290236431256aca8f152e2a6c5468aa1220a0fd46b3411b8d363c7440087b50f6616346c2872917d2004c5d3801901c61a1c346874f253e070408d836315aa17c43e483891ba60bb419894bf15123e8ca4a88b2a20b3adc5504fa394d20c026e9cbf5017e047c0a74ad580261a6c40087b30b1a2e9c6c287b500320d8c5f485910f962b5404e8dd31ebf2c1c58886e7161539ae4d18af49c472b841fa8b269ba747246aecb0715ca2c2ca0e8ad295ab0bb4a3e834f15a90d8e1b182ed06ba0d7c56ac51925d90d8e17080bf024e1f9a08dc7270d3620043d9858d0b221ca45f48013174e1b7c08d87c30f821c5c1af82ed013a2a9ca9a8aaf154a5074559411b803242c497a826306ca1f242e940138d36004c00e81af1e56046ca8587710f660d8c2c8858d170d0d8e08d950b0d36004c86b8317003a06bc79587711c461ecc38187270e26215c5c483630cda2e9c56a8dd31aba2fd43f585db0b4a3b02732caa125f64f743f74e239e0a388c5c34dd38a963576a3e85a0823710746ae88010235357634d8013035e19b48788cf3003a2e9c3d98461170e3c149a0844913ef1d3c9b3411b802606bc79587110dbe1a6c86b831717120d8c679801d174e1ebc3b892db0316046c7af80bb1c39046e1b1811b0176154a08dcb872652046c133cfa31529046e08d87c901f23b0c64b835080271a6c009801b1cd620048828267191a27dc771919f088a164a4fbce6b1002004c3b88dd284cf004c4fb8445002627dc1ee8e6b0d3619a43b892db03821b7c3fa841d220a2e9c73287c904ce046e08d8ab884cf39ac34d801313ee0f74334877125b620041338a9482372a9c6a58a89023626b24fbc69b2a1627dc6ae51c9aa6a2b92884c403087237846ae51059cd6004c34d91930b9e102402f8669133602ec3d790c38aae28341744e6b80261a6c5d387291b0a1ecc6748d5d07ba10e422186690e4239ac2c684931dee33949b38727213f3b0c3f54e9f947e2bdc6ca8abe9cd7004c34d8d850e5235741ee86690e42110c1f084390f6633a45d385931cd61a243a887732a1a3a7c39385d29d3f170494b4e6b80261a6c6c287291aba33a420e8ba7038239ac3e48e6595ea2a4c5728ac1148254d41b78e649cd72a2416fc5a113c21fa40b9ca3715525024732411b923a28dc5549409112d004e34d90f102e6046c39487b31aba0b7c2c7859100250b7e9a0844919ca07b49e940138d36502c878811b0e5235743da87b302e6464c5d385932372017c230843d08ca19b416f8ce500264d9c3938e9f029239aca1e4ce584fe33926aed0c32a1534e65548aa710462ae208dc80102e61a6ca0590f12326046c0388d3901ee3a7c0a480d703da1a243938749046a0d44a1e4d39823601c403987f502e61a6ca0590f123261c8402f8669081a12dc2248f1d0d1a07b48e48d390f95046e0b9869b281643c48c98ba70936357408d872100be19a420693ed1c663f9e03a82b89abb1a249e987510025126ea85874f29c9046e34d940b016a016c3fa817321e21a1408d831703da039403a8289013603f407f849b26321f2a08dc685016a016c3fa90f10d36464c5d38c0505d2471c08d93070136357466e80e505164cc26aec449162a01d427485a505721f2c3818e3282e71a6ca058cd702e635749ea801328364a7c21f827f05123f9c36f87110e421c0c05a8be9010a427c3d7856f05d2046c04d509f8d362fa405a84a303822e9c84f80c321060d443e593a715122a8c1b78301116630445568aa71a962ae21a8c351065d427e04d857701fe17fa7f3c78f0f1a200477b4d5d8d36335c8789193174e01c406c82b91fce15ac74f8fab1dee4d8a0b9c69b28161a2434687270ea24d7406c856b1d3e1c846ae81729d3f03dca26456b8bea44220b9c69b0cd210fc66b90f123262e9c77b92ed0fea05cc74f901882e703642c187af0ad6104c02d8173029e04044fa4fe781b21a140f68fe7272d374e3a4869b0cd253243a8874f213e0f7400b868d03da32346e98ceb01ba3f9e0a68c2495ab542c3a7869b0d1a4a7c3938f1d1fce2b5454a872903d21dc433494c91ba60c5c90f91c92879374e6e984030b2534e606b8103184a026c98980b50986017a56ad50b0d362e9c69c49f79c4e1dc484f426783822bdc178869b174e2b0c00e83dd087237843348a5f03da1c443908267163a0dbc4fb8301019a290a4fbc36f02122b5457b8a2313ee273445988b517b2233c8338cbb187238e47618b4709262d84573852724413f9e3d98801191a2a543dc83211a7334e45614fb98f6620043dc8321158632347dc4fa39f462b0a7dcca951f4732ec7618ebf8f922ab274fcf2b19ae06bc171940b1d3e4f54009843f0ea209fca504e9f81b23ee42bb4bff8d121e3c13f81ec91bb1ad45eb48cd9432149403992fc902f2374471884100ae1374a7447e3839a1094398867a8353539c882407b93c2176c5c780c300f6)))) (q (q (ReplayFast.packedGroup 6 0x4c6c954475783d21c6695083088d770254650456d802e004c01e835f927a30443ea8c3306620da41738e43211a30940c3809484cf156c5278b1d159a2a84579815f0c2224fc488891d1b064a547e8809d0186107417582e918c635ec4bb425585e232ec38c8ac0802f1a6c80c811b174e160c00b82672032160c08d82551d86177c170c7c91551095634d8ba72032160c00b82551faa278212acd5d157d005e3ab811b002e2c1434d8ba7002e2b0434d8ba70026046c01e901912d6160c00b835f1d860954308815f1481095649f885d0fde0da48468c2503d2030c4c2809d1c5d005e80c869b0236004c5d3825505c21c9c3a787510ada007435d80168feb2b344f88aa08d77262c2c189850a921f2469285a08adb25ac2c1898b28163b9c0f48ce885c3262c2c1896b05c21a243438a2f162a1124173807305d61f248c785490b490b862c1801d0d0e1a241ee844305c218044c586bb0a921f2458d85a485c3262c2c1807103da34942a486ba84ab40642c1896b0d3609548fb84e923c1095680c811b0e4e448201ec11b00261a6c2d382e1191a0c5c2b685830fea262c4da82550f92349401e87270b0650f201ec6890d0e07a41f0803c9a4b504c9898c2484ab0b8418b80130ada1fd44c589b50d3632342c1896b1a82046c5d38ec315ea38d4950838703d200f44c280bb0f963c743a48e9b07c21b746928f5b04aa0b9a71ac317211a30940f480c3130a02747178859197239ba717ca411c6a2b024dac2e1062e004c2b687f513161a6c646858301c24a1c186874f03d2512c01e47f585c21d5e34d94628adb046c17083171a8254b43e4869b191a004c5d395290eae1fd42b685f91c5e0c323abc69b0236169c17083171a8254b43e48ba713ea54a400985a50f8a13a44da830d03d24d2c00d885700ba1d5a4dac31700261a6c04a801503d205248464095930a02549a547f5862e17f4718908d184a07a4820801b13690b8608d869b05c20c8c5eb8d410fea160ca9687c9291d1fd650e869b174e046c13387f51efe330406a4f7f8f922bd24f8d3dd19751fd634d8ba70236099c34d8ba727c22a8a170c69b174e046c4f8835f0b4e40ec17087f513e21a6c5d387c927f139963938ce98f9216825ffca9315ea28266608ac093e3169c81d82e10d362e9c0098ce91c3a46f405c80bb141246a467991911ffa105466b805d097a005415c878f0e4e174c3e485f927651fd634d8ba70236004c5618a951f720dbc6748e1d237a02e450491a919e6464420a805d097a0ae494242e18d362e9c08d85a720760b842c187f51cca27c42c1826693e3160c4f88abf1582177c38c49f18ce627c450eca930f922a224f8c5af0b1e160c1b78cc1143a27c44e38a5b1efe2b443f786070bc6002c46789ad20ce400414a911e8017010c0af885d116a23c407891bb08b63cb478380c5079e002a3fad03b0b06163c34d8ba70236004c3fa801d218a06ec221805d04c20b045ff8727230f160c890835f9d860d7a890c5830f9250f23facee72462061c12c82611c6643123f0c01d1dcd1c663e489e086bf0e343f7435d803a0f7486242e180261a6c5d38d4122421fd42c7871906ba0b843f0835f25da12f42ab47198fea1f9c38c8c4d0e2e02ec2ab9187003a105285ac7c3155540ee1b188d38f8627da1b1c36320764694588869b174e2b04520811b2a5a004c549802915ca0dbc0af8cbb18721fb44f989c9160e287c52e88d30c2a24f44a38c1110561f4485a839f0df609bc0ae48d38bb6287c4e489f302be13dc6d58ad300860fd427f921f1362234c85a911f052a0e7a90fc86111ea498422c51a5a0761a6c5d3811b00261f248d287c5243e26b4a49521f957222d448894bf154e154455789bf151227a45098aa314aa28dc8dd815f136620ac7458c3920020e748338295067605747ae852b1d8d46963e4811b291d40ee08d8ff19d7e046c5824ce59c1e1f1c58b4363823633945218ce5147e1a6c5d383631fab1f2473fcac11ba733045494d6795d2383c5764ce586c61f2400987c3023654b434d8ba723923b0c6728ac1105b20b46aeccbb152120b60af8611127624f4608893f1222469441689e7137a28445478aa118623b1c85a92331865339608d836315ab1f2458249f78f822aaa1b1c69b174e4fe408d8aac82e730cc554411b80261a6c5d3880117d236143d987b50b22163408d801b003a374c0b987c10f7e47241b186df0e321f848c382df813a35720b9c69b17d220043948d8502360074862841d0f6616345d381730e921a240e087c50f8e0b7c54943ab9346159a0b9c69b10021ca41d587c915121a6c40087b30b1a2e9c3948d85023600741d587c917d205cc392c7270b4105cea5f90c5083a1a240e0817287571a6c5f488010e52004c3d9858d1ba6361408d801d218a107400d8591174e1c946b387270d1207b413f8ce51cfe1e3427b90b1075627dc55347258026200434d8be90e5236143d985910b1a046c00e90c5083a47246e983cd00362e9c56a8fd50e4e1a240f6827f1cfe1e3439290b104c64bd256aca8f152e2a348828ad507ea4c144094fd5a3923f545728b0715a63fc448d903b199a2afa81dc89714813fc61fa894b17b244ac910939d0b6a27cc50f8a5d1ebe45f432e4fd595c2293c5358aa115e62c0c7118043112e3f5422c4dd38236) (q (ReplayFast.packedGroup 6 0xd5c17381a700ee52a41f1804d08864e0c86595331c5e1ffc23791ff8ff2300a3ffc7ff02d24b441e250cb863e0d5c173818f0d461f048654b378e562cda865cb0f0db72c1c58591f51619086e2d184c5098e3b846f0831f0dbe48c419890cb03ba069c0c6821b0e3e1b6c974926284371a7c15b821aa19748c419885a3098a378425d831f00ee52a48ff82e5009a2f74938869f219549c636f871f24c71f149314bdd863e1a8c5ee8c02a4cb4dbc9b05263961e1e844cb8c110fa62c42918c5a3098a378426384bb063e0ba417380b9031e069c03b94a907c648c42a7841d08864e0c34f86a3042a1c7c2cc87c524ca38bc0b483c10706498a932d2c324c72c3c3d08995161a2bd458883ab160e1e5c9cf52318b4613146f0831f097652a4263854f05d202e417381a707c64e0c0269533088638bc9189262875732e41d552638e3e49863e3924b8f8a2aaa918c31f002e49942cc45a3863e3aec99d85a2a45b265c60887d1162147fe18f82e90a3a283426285568e0b1d2402e87050f1e12d43e391ff0db9487e1a4837f078d47fe7ad906c87ab04541ea51e183c61a7c8364bd58156066c1618da717aa2f6a672c6b523a201346728220a3b31d443a78e2e8b2f18d4319851b0b2d40fe81f857ca35310f45bd51a598222d1c4258b6112f61bec00787470fa2463e2558e0c95a328fc52d8ad115c62f7c57c51378b163dea890c01b270d25de0c381ec81ab0354551441ba72a25dc0f18b3f0836052418650f78fd609ec3f750c59f26228a5e5c82711e624645e58458a14f0c84852c8050f79189e3568937081e2eac8e084830c4e3f0a824c58728c1410618b82e8a033160c21f86a11bfe3af675e82bea003057c30a4ff18dde0cf43e94fd58b663ee637687d09eff43cc5b04e9f85b60b5c088824f21ed39c60218ca29cdf1e6416282c710323bfc42287450ced0af612e82bc924b24942598d1f0b6e0934906416182c2184235bc2b70d6e393a72ac2c31b4d0e5e9318797072d38d6161951c9c5f47fc9784921839a0b0c066946d12424942624c58f189137162c88dc49bab0dbc1618a269b8b1acc8524dc18a3611ea6b4c52d0c922282692cd250f6d359e19180169abb1a9c8af92ef143135063e38b349a4b1ee435a880e99f3130c70e4ce5aa0a088a623c585188d32f625e84c30c6932862b8814b27a9318ea1a93d5029615e2614caa50f922b4a603c0a90a7d2c5600b831720752b5657283f5162254b49fb8e0a93e310fc6d58fcf09ce4fca4f5cee3136b4bdc346498b8f360b624bbcb3f088a078c34c93d3272a4b9ca058e4125ca4b02040d1d900e63af4317863702460202416c31d1a551aee40285911ca9118e3d38b7923d90d8e33090ce86bf424485342558b1a41220aec7cd002e0c8c18b80130d362e9c1b1815d04aa1aec1af846315f22b146608a968d77176c2ef8dff05c30b8457a446384aa005c18b803d0d362e9c2318a8b146a057c308893d18221aea231c017062e0d7c12a83230f9a0d8c0ae858f238200f434d8ba708c61aee70789e10f8e52b2231c9ad136224744a18cbb14722afc8c18e711d710d7e00b8323062e1f341b1815d2382046c6d58dff087e2ecc8d4851102963714a3c4255802e0c8c18b87cd06c605742c7811b0d362e9c5618a951f7232f46ff415d823605743e48b050d362e9c009803d002e0c5c19187cd06c605743e4811b0f8e290454987cd15a62b0452e8f5f02be010c3e88cbb135a176c761885d18522e3a0aec01706460c5c01e811b0d362e9ca5f8aab155a09544d889b3128620ac51b8aa5142627a455189bf151229540af900120ce18547c187ed04de13fc0ae4255807a004c3e2948a802f0d7c5558d4106be2ae41af84630f8a1a6c5d3803d002e004c80c8589154e522c4d6894d04aa2b1455d8ac907ea27aa12ac013002e1a6c5d3803d06be118c3e2948b135a244408d901904aa2ab42c48aa7146e2a94557815f1be6027435d85a10fda0da46128e43211a33e404a46bb8fd2492c6ea87d488c7046c12a835f155a177c554835f84aa005c6a09019007a046c00987c91d8616243e38f5f16221f444d6894d12222b945698b07161637cc1fa863d013a35a432e42558026350400b869b007a046c5d3825515ce2af45798a3d02be184449e8c111ace0d3e3e38aa684ab046c7f8811b007a35042b682cf04aa2f64488893d135a38ec30787d10faa12b4127834f08c626321a7c0131a820d7a12ac69b174e046c01e8d41002e09542b6834f15521f24a9b809d05d20cc46e08e9e869f1a6c5d38013007a406400b8589069e1aec3e48ad307ea2c1a35dcaaf07ea2a921a7c545013a1fbc1b4834f13c23094721908d132633e49a5434f86d21f2417482eb071a0d3c7218757037515b655c87c916210d7e3e487c71ebd099e56a8aac84ab156c0098d41002e1a6c01e811b174e0954133835f152a2b9c55687570ada26b4488891d299a3cec04e80c318c626122b6c11b00262c4c01e8ce486bf1a6c5d38013023600f46a0801704aa099c167856d142e270c51c8ac515162af41af861122a2384c4d687d10faa1bec991456d8d362e9c009811b007a350400b82550ab615b489b882d146915b634d8ba70026046c01e8d412032005c12a82670ab6164c2b6861102be28dc3ab86bb26c2078c603934d070e) (ReplayFast.packedGroup 6 0x3641c48e2f03c20a2413f8725052106fe3e0940504761f244078ab515723d142a889ad135e25344c19299185214143b393e31eda46fc5808f3e818302fc11d86a3064a06fc1568283040e03041119407009a38bc2fc8fc681830c9400c806f04761a8c01680590182395c0269533257a38ba156c805183d081e05f823b0d4617dc2238fc728624dc410341bf864a0ab40df8805077e0eb405f823b0d461f24aa392d72222395ca8d820727e638bc2b78103029d081e3e091a7280a08ec3e4844709d21a1ca3387270b4a169ca0c8547135a2534a768ab4837f307c11d40bf8f921f0455c87c9017e08ec1b2828308e21a8c0df84990b4106fe03787c1280a08ec35180bf06ca0a0c00e8471037e1f243438439077201347b6820704460a4c24c94bf1e7e2d3c89d91128933201460e42079eda52cc351818f262a11dc79f8805040d11de5a783371b910ee63e483251f2d06fe11d80bf06ca0a0c23887c90d461c9c0df93f103c209fc21c804d04420c942d041bf84761a8c1dc87c926f61d6c0398b4b284606fca1f85a488e308ec351944f18d201cc038875a86cb0074351938315d64fc434681e31e110a0e3e492d6817f08ec35187c900ee53e40ee8b830d121d6c141940f00e202fc1b2843f25ad0d963e0823b0d4653e40ee86890eb60a0c393806f0f9201348d38221043a518c192818f154e1ddc55a8aaf0932418a05fc23b00ee077435180bf0b0e2e8c628804d01be0c7411040bf84761a8c03b81dd0d121c9ca7c87c9279e038435d8e410b4101be11d86a31ace42e4191836508e201bca1a951b27e6164c2348439257e01da037c365017e1f0411d8d670d463614238880f0f9211dc2d293550c36007428e84c300de4b5a05fc23b1ace1a8c27683b900b602fc30d447786ca2fd423b861b967a01da23bc36508e208ec3518d670f92007458d807325ae4e0c9f94471864608ec85c86a31b0a359c3e487c10c3616443118805009a4afc03b83b913ea16921dcc49109d90d96191823b21721a8c6c28d670f921f0400d83650c36164431188050b0e27d42d284e908924fca1b2c23b06ca063c6b387c90f822acc55a8aaf1572523c31e8824874735ac5484365a82608ec85c86a31b0a1f046b3871f280a0c8c3e493df23e60bac198809d17ea04941b2805f100a2f74a0383a30772013423b8e5708e223f42ed93dd029e1f4c71789ad091a244426485a729e25332a09c323047642e43518d851ace1f0402e81b127be4cec12d880f0446164402644998e562a9424c8aaca3130f2c1e1813f231147de18e9110967b0c8c59e44ed89da47dc42b4aeb888a1a1a276c4ed0eb62bac0389450a817479c585477da88e1df288ac2c322294fe65a883372aa626b2740caa71d0228da9d1c07302d217d4984426584ca2b323bbcaa70eee4e8c59c8b352a022c729d1d47128310e3e5208b0915ca2b4c53c8a93071e29726d2c2c31142255c6d28a5c9e134e8c3ad80731bed3206477850519023c22856c427215a342a7aacf55146136661858d9906114fde8aa8b0aa7c3032c77f53d39a8e29729dcd551168d2b465688a76a76b29bc5538e81955e3a0452a53a78c7a2aca04dc09b00ed3dbe5449513154d035e7b78a7c8077035c01d539d95ca29e45838a4115a62f5452e534baa464d2c33553978b121a8421f8fc709e649f29b7d36f14dd236e112889511b60b32965d30900b6048c9654c7780e231da8dcc6a923714e263c783b70f154e1e204866e93331e844cc8c9e9a93172c6a449b5936a1a1a9b7c7c914f14d8e2ef8a76a17f2bbc0268593100a0c8c0da95150446097485f534f8f721ed42c3880ea17f06d485f4ebd9d7a15ca273c5890d5a36ac21f8fab09ce0afa76ac01d1da911ae203805e88c31a9c795952718ba45bc23584612a461e2c346821504b21a040dc534baa424d0612c82b8816b02d403b532f99ea4bb298cc45f27694c4e0e0874ca60f1fe46734ee98e063ba215dc3c507960a0415d4a219442153a982c4ef029638ba773c3152a5128be2c792ee8e9b4f4c3468ee727da4ee2340c01d003228bc340866a8e971d2c3a68e2ea33f164c5d844f1803235ec8cf84f10eb50f563d28997114e2f6405586f5260a2f9c648879b07a94c1605591770caa49fc16e8115216d4bee09f813d06214bde352831d0f6a1ee497ac591101d3dfe46789ad053e48947bf52f193462b046fd8a9287db20541f68b609d631d4c758520d866e4832973c447286a422a972cadd15c22b5c0018ad8a5a32c3456a8b06921f29e45608b05121e2902961c50520014b062c692710aa614c405bc0b700ed4ace11d8b089e870c5c8e5807102923d0a954d45702dd14564038514a5471f1497586dca543103c99752978872100423c422f9c5e079c1178755052134860f38d210d114a1622291c78ae617cc93e422980ba08a48e3832ea4fb15e46508572a4e34bcc9a752639c5e17d42bb813d0c6149063358669036e104402f5231817617342a951bf8e562922631cc630ae5432e13081ba9dc350d49ea47ffa342273a10ac2152a61166e1bf8e2e80df4e0c343806f27e5131e10a83ca840f131c2cd83c3055a081c387c68927a61d6a2cdc13f2482506a263c3cb078a081c8df8688898315f42bb843f0b35086e18f85a3098a12ec26084c71bc23b8410d87170e1e))) (q (q (ReplayFast.packedGroup 6 0x38600c80e081c7006407148b394d64d245704873961a2c24423cc9d15e920963e38aaa90271f1ca5f40c1818229b23f0c6ad145d1e762e692c08eef06bc0c640e9916a222410080e905fd151e1e5854707891d4e2d58d14857f1d4c15f46b99326497403b4661955a189664e8aa881ff03fc03b4623a1ae02d4174461b8a4e30c22c9ce2f0ea633722aec7970fa214d432b454785024d1228fd0f72061147610d951489db18948cb4499961a1f0447d44718f8e2cc2224c5a70a9d110e03180650e8d0efe2ef85ab228e2f64488893d135a1fbc87b8efd0faa3ddc45141618bbe24345ec8911186224f471d8e3921ee05821dcc2c3033635ca1dbcfa9066e3a821d6cb0d0f922ad21b2cd071baa169c7c04353803a11144f54307a6da0e0c3468ee1060e4d6a158c14d283506a63e281a88507063c83c4255807e0a0a107c23b0f7219841b18937041e1f246dc93bc843f1b8c7e9420f84761ee4330854f262e1f043db820f0d4e203c1a981b705cd083e11d836300de200435f406f80de16340d486b51735021635a832522d2200c15b858f19ca01d4042420b8b0623720d4c02b00de1f0438f81a90d7201e43e090cf175e5014105820f15f646f42d387d1135a26bc4ac8983280a521c9728e471aae2cac016ce67005a35c20d4c7c100de5014015821f06460c9418e92c9220e0b0c1d68255219e0ac404e83e515f60d943e481a8875b1f04015806f05060eda10fc7c100de00ac1d68baf0506087a105c7c1175e501410543b78f823a3a1d6c06f0b1a1ee21b2d4051c362cd45938b3924be2cbc6c48e150aba21ca158c5bb0b1a17b45eb8fc08507160c78287b9064a203a10fcafb041f177ca3f420b964e1f047f093dd0f822ce4597925f166a14cc2ed8d31211610746398e1512ae25644b1898129821d9c2828b8a805b176c20e908a805701bc3e086a30056160c2c7858d009a00b46b38d8506464afca02871f101e54cc1058223031e06c498b820f06620d1c172855707ca2ae47a58f8d0cbd083e6fc81b100ee0ba498b80bb0a96017c5a5851f2781082e1db8c930e1d06fe1ad83ad26c100b6037802b0b1e01342c186a3017e0c9408181e30d4601bc01585830b1e013405f8325020607740e08e5f072207d41058223031e00b411e85830f8250142c693bf041e16342c78583280206fc5988a4b16464f5c57f8a9d23da39f44a59268837f160c2c681bf0e56087c03041bf8b0616342c78a2913ae2c5c5248afd1536177c0668d6b2902494439b87d11d2206fc2d78e78843f1cac8f6894916d6252c4b089af12fe1fb46c4910328821f441de86e50ece3f6413981150c0e273473c420b80de00ac2c186a30b1e013405f8325020607043e08e5f0b1a0a4c9df858d0b06082c107cf6d14ee35ac53d420b8f8250142c6853304163d8c58c8b17139a288c58994892329082e2c187c1280a16342c7820b15362a446b78a9c84172ee40df92510f9229a20dfc8b3116e30444c194011d1635545018a2b16624f5c41b87ea82071f8415840bf80de00ac2c7804d0b061a8c05f87e1020606fa0f8d1d90d1506fe732868882071a8c18e81be817f00ac03781c103c616342c785830f82040c10580bf0f82160c2c687f50b1e040c1058bb903e227b450b8ac914722b0c55f85df290238e441b41f18b1a160c3e08d63116622d460883370fa632ec1b781f10dce4f22105caa1220a26f44f38a11153628d454a8a6d152e2a345488a8b26fa18f43a0873f02be2d3c19b89ad136226cc3f788a9123a250c415837320ee3fbc77e8611074243fc42285b11a3e20640ce823f058a211a103c221043e1f84159802c820716348c340c186de29c205fca7114ee330453d402b80561c9c888831d064a33a2015c06f22220c7419287c10d461ecc01580c1040e38bc05f86890d0e077421c80770206082c2dd85f11441082e3e4942c840f10f4345820f0902143c288880e805701bc01580c1040d00ae888831d21721a8c01585ed0b763f02103c06f0d461ecc888831d064a1f0485c82070ada203c344868704160a0c039844927da4482141ce2f088638cc3e486df232252cc2aa809d035229ba103c255219e16ec7d78ffd0b4a4deca1a85f128d103060f092e8817f4e5c632406f817e397c05f823b0182081c0378fc7268617e48ec406f8f9208ec03780c12a8e52fc05f86a30f820a0c1498be9155e2ae42a889ad136624444158aad14de444c55e85ab131d0a0e02682070f9201bc11d80c12a8e52cc05f86a30f8208740c78be9157215444d694711152317a103c7c9047601bc0609547297e52cc05f86a30f8207045f48ab90aa226b445a82fb151106fe83c820706b50306037823b0d461f243e080c1009a06fc18e81e320f20d6c3f0820784b200b20dfca6f297e52cc55c81bf157a271450d89ef15c628f4a8e8a8e837f52cc5518207015606fc75b81a8840f278c50589b7149228ec5228a3f1f52289c31e86e707ea149c3ce41bf96ce2aa2060c7c100de02fc11d87c9018203662c88b9c81832ae42a889ad146e2a9c4888aa3155a443453740bf80de08ec3e487c1018202fc97b9405146e2ae455394b314de02ac0d440bf817e1f04a02806f0f9229bc5578aa7146e2a941fa8aa90156149c9d38812817f030405f806f04761a8c3e481bf0b0e17b4628943126f2) (ReplayFast.packedGroup 6 0x244558817300f6272c18d8f89041d01ee9308ab1012218942c68661156a0d8c39787f715722a8c03d8a5505422acc9c883bd0c4e260430c913486c71894048858d06c61eca330c6a7173518960b980910c4a19843538c5b191919860b9831701222ac4107cab515561f143308583041d1896551807b14aa1b1455a82a115621894556872f13ee3f2c55c8989046e20aca6546c5955a2dd44698ab9046e29bc04886a700f629545518ab10c4a2a9455689bf142627a451b804302be2fec0ba86c5155236e450c83e5018603c442d885f10ba229c4798fa920ee4be48a5837306e22d225fdcaa500f629540218ab102e602444df8a1313d23be41f2840911762aa421385df242e116245dc0db1431189603d80910b1e2eac20786ad0052120c23f84e3072e1e0463d4397a0aa31ea0b9c173156a33941cb80910c4a16341b190a68c4b05cc55a8ab1155a22ec2c18624917702441cb832119250e5e04887e1072e2ab4558807b14aa2a240b98ab514de28dc0e68aa50c4a14142c18db907ca28643d8cf2d0186526c4764397956201ec52a8a8902e62ad45378bfb154628dc048880517562a944908aa91e0a0d8e1b18aaa82e701ec52a8a890f6229bc1cb880310022ab4a5f80910d4e2ac40e68c750b1e24dc20791c122be11fc0b98ab3083a22ec33e4c7580f6295454487b114de0e5c4018aa310022ab4a5f8ab1039a02445528a3702e6010c0af8583117647346ae80c31a7e0c021cbc0910d4e2ac403d8a5515123c145d58aa9154a28dc1cb8ba715451ec64698ab901221a9c558807b14aa2a240e687b110063c145548a3712422eac55247b1951226fc50989e9154652fc276407b98ea32d4554803f15721ec403d8ab48f631ec41928c7519cb351c5584cb598ea1ec41918a6f064a2a2451b8aa3137e284c4f488d31c6a2ae23d8cc75151202443578cb518162aa4672880310021ec2672c0910d5e302c5548cb5156231d455a8ce5155a20146a3c72f0b4133962ad8ab50c4a2ac265ace5d012131d6048882d18b716345568b758b062aa4362c5df1562399c69245c5969e4e0491d837116c502460488a8918b62aa429088d31572547c4df8a1313d21714556858d10021b1435a91690f7a2a8c51b83231c6a29ba362c5c5155a29543628ab1155e547c0488a8918b62aa44698ab90c762a942138d4712ae252c55590cf07ca1f149c546c58a42171455688012a3e16340488c5b155e2ac45ba86c513c12dd6359851b1512073455489bf142650bc8538a69083a29bca598b7124a11716a8f852118b602442e28aa51552177c62489e08b8b316c55485df01222a245588aaf137e284c2138c870b8a24744ac85691fde2dd22e2cab10a42234c55c8aaf18b62aa431d8d6b0e8a1c9c2ef8c87084e18140488a892a3e26fc50989e9127e38ec77e89e11d1602145a38a5516c2351c65a8f9e8123316c5548aaf0a42234c55c8ab12a3e26fc50989e90b8a272c72f8c49155a295451b8aa50bbe010c2138d6b190e406c3a2894910b223b47cf8d4f012240346198f931081024648e89590ac615a4637809127c1171662d8aa90a42234c55c8ab12a3e2abc4df8a1313d22a8c2e2858d0b1e2ab451b8aa5009a177c2138d6b190e1d142fe891d12b2158c2b48fef18de024406180cb03823bfc5cf8a5514de1ad418e8c748bfb26b48b185df201a2bec42045c58a42234c6b9880119ca2aac0fa85211562547c62d8aa91ae6200455688d3157236d418b8c8d0b8a17f47188d989b6b2a8c55791fd03ea26fc50989e914de313c11b909d0df636ec45491b31b6a0b726ddc5df135a3a447b88afb21ee2d8a6b9c8d315462ae45578c5923a229bc52a909d0dce34969258ab298b7316c5554ce594aa257e18e8d2480f7160c46e8e5f00f522ee4af88bb06023c3c4f04c5baa3e160c55788d315722ac43e28ab304721b9c62d91bd07ca385420e85730bb6399a62dc6e70c76169c3e887eb135a176c4ac8c5b21151486558852117ad33766278e5499272aac3e2820e98e72a945378ab9169e26b462087a1156e22d419b86a3017e2ad42828e490e4e4ba46348c72817f26b462087a1156e22d43268aab0d460e4405f91e120da31ce54494b303823582632c195142e02ca62fca072479310e0f1831098531f0455c86e3129d3076223857289bf137c137884097bb1bd40cc8f4697af27dc55c4baf8f7e2ae25c1c589187600a47a28dab0d4210fc75e861d25752de63d08b7913b52d2e2da80a91a112cf63d28997182216cc793921c963748947ea8d1f246643fc3f646c59556176c3624b15801e3ec2589ca2f15f62d8a199c6f5066606748474afb86e638da517c73706e21fb2515c5db0ae2534a513c5e522861842511c5e523e1288634c9543240d286e16380a505b5285e3cb879b0a710fb67b386590cae06541f64a0b8e164902501c58125dd27d620194a893df10fc2c291c693db0c64a9449e3817a138c7284619930225646dd8d89083a398a155c5c925e6185c30c82aa939b18ec85649b7996e4b0c52f49938586310a2a8c7cd0aa1263e6158eca91f7007488444eb8f9a13aa3fdcd672075041e2e587fa8173359c58a4077817201da07ec0fd00ed03de07b80768203040403b40db81b601da04bc09700ed021e04380768037006c08340198032041a06fc01901bd)) (q (ReplayFast.packedGroup 6 0x2ad44698ab9017a2a9c03d803d14de1a6c2d389bf142627a43d98553100602746ea8aa280d72aa45448a6f11a62ae403d869b137e284c4f4858f146e38d45518e5f00d62acc78e881720d901ae51b8aa514aa010c5378a8914d22ab455485df296601ec4df8a1313d201ac3a681c110865204458841d083e3fc404f8b5d136901ae52a8a6f137e284c4f48aaf189e1b9c31e93650772221468f81c51a99012e0ab8ab5155601ec01e869b017a2a9c2d3804b0b063f042fc8ffb23b24ae2025c0bd154e055c55a807b0d3651145518aad11a62ae42d785b1007a29bc2d389bf142627a4554946314aa012c2ab854f013a163c51b8aa502be338c42d885d1822233c49f8afb1f061712025c07b02ae2ad434d80bd154e51142d3803d11a62aaca3187c506c20f9412a8fc30e9a07a430484090a9601ac07f812b0096026a035c40908223f0c34d9463288a1c845c4805f269609643d78e33093641ac035460980f602f45538157156a1a6ca228aa30b4e2ab44698ab91f8600f4a31874d03d22a945378a55046e154c04e8a3702be14c467180b710b62e24453955484ab2acc55c8237155e4e9ca298c4f0dce2d0a0abcaad04aa055c2d78bd684ab16c45eb42038b1e3b4a0abcbd704aa055c551820314aa1d8405e8aa70b4e01ec2c7896b1f86154c2a7831b06422abc956809d07ca29bca598c4f1e263c92101ca37017a2a9c5568aab04aa29540ab8aa3137e284c4f48aa50d822a244a780430a0a169c70e91bd013a0f9479688f711e6218c447894101e603bc30487f10fd61fbc39a82f91f8a0a7410146c1817a2a9c55587cd0ec2169c03d831b1736160c8de8c050d821ee25cdcaad1556253e4a78aa884ab02f45538aab00f61a8c3b0825515522ab44a7cd6b0e56253a4c3caa9155a35ac03d87270d0e1a2440bc41d0382210a0abc0bd154e055c55283910ec2163c03d86a10f6627dc4074173830e06e20abc987017a2a9c5ba8aad089e0e443b0807b146e01340ab86a304aa2aa46608a89063a3f346b794e11565055e282844f137e284c4f48a551f96383402187371736251c47b815708b605cc40b8e929737010c150815f10c6223c41580f3196e34bc91d82d50f9e43d24c3c0bd154e2ab428285a71302261c4788943146e057c30985db0bbe2aa48de908b07ca3c6a5bac44f155a1cd45ba8fcb130e250c7c1815f146d2dd63b0807b0d4609546178aa8817b14cc05e860508b327dca4741578bca055a0b9c5051fbe45ec3b78737108248ba05ec07b155a02f408d8ab502e61a842c89461191a429c55c8a89297e2aac1078aa914d22a24551807b137e284c4f48afb145e16848738b470e4e1a3c7bf4173817a01ec5568533154a05cc40290c90642502490c8aaf08b22ae43df8357156618f46414459955a05cc402807b017a0c8490c811b0a664324a048ab5255a2aac3e28aaf154a2acca76863d16d6320c4d78e5a82e701ec55680bd02362ad40b9858708b22abc34a8c8d297e262655587c5286d116603d80bd155a05cc2c390b914aa2a8c552811b156a0fd40d4d09b1a4905ce03d8aad017a046c299817321721a8c85f81a9155505ce5528aa90a665024551807b155a02f408d8ab514aa0a840b986951daa28dc021896f122626242a0809d08b232dc101818f03822e1c752866c88b301ec08d8ab514aa1a5451b896f135e234402182a1137e284c4f4888d111223d44c08f2d08b213ec280841d1dc627ac39383170e520ba43fb83311b1e2ae41cd8b138df248ca4c4c07b017a2ab408d8ab51546295434a8a3712de217c02189bf142627a41f2853b0cda19a4077818f0dbe030c06680cb196e2a244448729184a26043fb836918da2ae48738737130b3dfc5a3496f8086209c5e58eed196d05ce0b98aa28c4b26bc8b18b1282e72abc1fa807b155a02f408d8ab514aa0a845548533281228dc0218173018603345448317173e07040f48203130a38ac4434173817a25bc554853328120fd403d8aad146e010c25a811b156a26fc50989e902e6044c312891f131232dc443894b17ba42f432d49899552284c4f4907b22f925be2d98bd68c4b010c41388f3196e353c796850122f912d606380a102e7150494880ee817b14cc03d8a6f02e61a5435186a1017a502474040bd80f605cc3508aa50d2a2abc1fa869b156a1a8c55685a70b0e18944028aab0bda50c431792cb017a12d49d9462594aa29bc55193f91572426c3df8ab282e729bc556807b137e284c4f481731552161c824928515722aac2f68c512862030c6078aa30c4a2a24a5f94431f51189603d80db01ba07a400a94630d121c9c9b5939082e705cc3128aa3100a1b165dd8a6f146e02ac293855b0a662a24a5980cd154a01ec60f8a55276a189e0219313116118960b98bd7146e29bc1c8804d154a149c29989bf142627a42da85b315563d3431289ad1f522d3c57d8627246620f468f85e7186230bc4b787eb121a43fc61383f50dfd189e7f8894e8c4b29bc03d88a906c60a0c906417380f605cc5518619900a45ba0b9c07b0b22518455c8aab041e2aa42d98a6f137e284c4f48173146e45bc93a8801156a0d8c4d68fa921f630bc919436394de24444548c27241a0f940c7866d189d083e21f94d482e70e4453789bf142627a4a5f94b3174a28da03dc07b2a3d02460c78e5480f7) (ReplayFast.packedGroup 6 0x2a8c51b800b14de00f403d89bf142627a407088d3157202fc074c58d23ee2a2471a89e11c063c3c55440bf80d6002c4698ab9046e03845378a37154600f403d8aad04fa26cc4158eb3017e4cdca5f40bf95722abc63980bf2559038655580e913661f0407040e99556002c6278aaf146e29bc0358aa3115e234c55c80e1046e26b416e809d01d2163c2aa83e50f8a0952074c9bf142627a483a8aa481c301ac551800b14de00f413e8ab880d727dc005807b01c21a540aa8aad00d60c946058aa9130e35b49ca406b80d62ad403d80e10d2a05545568a37001600f452a802904c22a9407480430a0a0c6c6058aa90e9a460c0f4893f1df223c47cc42618d2a163c207847f090610f41cb41558b1a3032074c06b01c22ae45528ab5155a141451b8a55008601ec34a800b007a261c2c192e724fa107422d88ef1822492ca0c406b80f6038434a8ab9146e002c53788031f12312472f8c5d1e0a2a24a598aa50e9a29542c68aa914d2010c0e08aad1162494405388b9128601ac2ef8efc81c3002c5378ab9146e00f403d8aaf01c22ad434d88031892397ca228f05154a29546278a892966010c5348885038241b455986e71a020832070c00b00f6038419286a3222225ac2c68583009a040c0f1898681c32abc0058a55189e038454494b3146e002c5378ab90de200f403d89bf142627a43e88c85135a0cf419f894d1152197c32c82db013e03a486081c11a3e12a41f98fd3154a1c9c350868881c328dc52a876100f60c6c4e5896b02a902f60c78ff4801727dc03d80e102362ad400583210646470405e8ab904c21a54a5f859f0b8a1c34a1b45c5817a002c8e083230642038403d811b1572098434a859f0b8a19b4208924b0e4517162c682e3036e199c97985588b3f19ac92081b7035e1e722a4c2a10a92221c4138c1111a21f445178c3923de4254a3d4549808624640e08deb1bcd098652a8aa3156a0a843028a37151214cc01e89bf142627a455792ad0d8626b44d789b3129a222445a8983105631b4706909509a606a4a5f906704c23d5c5b08043168e072448c426189ee00f403d850109522a946818dab0f323e120d4c36d02a60e7a070c00b06422a8c19191c1017a2a2403d80e1156a234c0ae8ab881c328dc556815f14aa00f403d8761054233045549019154a010c961893f128e2174444882b01e2329448c400b946e0384005807b12d6552452a87b70b062aa490c8017155a177c0aa87bf11f9002e03d896b154a005c55a80e1155a141451b80bd151200f40058a550d4642e42c18aa92306177c49f891d25123ae2005c0e1146e02f454481f500f625ac5528017156a2ab4282803d00161fe40aa86951816435c4da8aa9083a460c2ef8dcc80172a24556850500f619cc4df89e9154652fc660932d16ea002c4674155954a010c55a8aad0a0a00f403d8673142627a455c92ad0d863f4c4d689b118221cdc42e894302aa55bc8c187e91901038603d896b154a005c55a8a37017a00f44df8a1313d2163462990b9180a1edca5f8aa314aa1fdc150804315724ab43f686c30e6a1cdc4d689af136622244c1882b223a38341cf90e50a024d7a05ec03d00f60c5c00b8ab501c20f9405e854b18b2301455781a91ab21f7c55c8d030c7a34920d4c0e1017a152c646854904c206a22a4c0e1017a152c64680bb00be13140d4c079155502f603d831712d6013451b80e1002e00f417482eb04be06a42c68583017a15243518aef26c20d6c0df91408a932a9455a8aad0a0a063c12f83e514aa06ec796841111ee23cc99d888f128226dc55141a9862e0bac174825f12d642e460281bb003a02f467c841481c301ec18b896b154a005c55a803d146e03842c68583155a2aa40d480bd0aae027403b84b903c6295461b8c250186010c2ef8da3127e217407744b9862e0c245cf814925c502f618b81e9017906a618b854905d20bac12f93171555038651b807b062e25ac5528017156a00f43398a1313d242e462c8c0514aa153c2aa87dd15724ab43e889af136230444c18943035201dc0f48309173e0da40a480e10ab608ac5568d5514460a5c640422ba19e4bcc3e581ab045606320d4c07b062e301462c854f191a1f7455c803d002e4ab43e889ad1112266c51b896b154a42e452a8043156a06a40e0868307c6167c25c85d71396246455141a998b2323418b801706122e7c0a492e3088a3b4484586910c2e274205ec309173e012e0a480e0807b00f405e8aa70b1a012c2e2807b191a1a545578b9d156a47dc52a89cb1546169c2a783e50351171603d80bd154e00f42c6804b23ee29542e2807b017a2a9c01e858d009647dc4e58b9d156a1fdc5d887bf0ef9171605e8aa7007a012c4e5807b0b1a2e7455a81f515561f14559872b2721012e03d80bd154e00f42c6804b100a52fc5ce836193122ad2025ca8900f602f4553803d0b1a2e742d3916f0f662a943518a550096314c51b815714d2153c1f280432462154c842809d09ee3c5407741578b1a314c8de9231210a12f44f1404b817a2a9c01e858d00f62ec453787b30d46313c5eb807b017a2a9c01e858d0f661a8c52a8bb1155e45bc5528b9d0c0a26fc50992ad06be0cf408a8a371f2212bc2558ba11e4900f605e8aa700f62ab40ab8ab511a600f455c85b10b5e012c1b0858300d50d860258a8902ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32345518ab912de26bc4624215954a01ac55a8aaf00162a9c1fa807b01c22a2415f827d0b0e47dc52a8215007a417c551909b1a062ebc5594361863a106a13ecaa500d62ad413e8aac857f2a940358ab500162a9c01e807b15520afc55685df1b4624fc488891d1b163f441fa841d155e35b477142bf80162a9c5528aa901c25024544806b156a00f403d89bf142627a415f88050fee30bc5518ab91c162abc34a946315f628dc52a896f122626bc2a4922116261f4215fca3717ae002c5538aa515520384a048a8900d62ad401e807b1c162abc34a926717761ca455183631869085655587c51566002c5538215155e0384544807b0d2a28dc3cb806b156a00f43e08ab9292e38246eb8d89205e0f944d685db06d219a49ab8911262246ac29f85a501564aac6128a6e84fb00f428289f715722aac3e28ab30dc61cac7e9421581c22a240358ab500f60854556954714aa09f4350859128c2323455c8a6f27f22a8c18d90a484fb002c5538aa507ea193431e8ab30f2e01ac01e853d122226b43618bae842b0384544807b042a551c52a421580d6181431e8ab30c7e19043cb80e100162a9c01e807b0ce626fc50989e903ea0854552827d1552177c15f853f06c224fc49d891d18623d947c58c3321ee47721b0c00b154e00f43cb860500f601ac070863d156607d410a8aa504fa27a4509867315520d8432783e5230613dc980841d0f7e34e215fc5df0f2e24345ec8cb9186224f415f43618bbe1e5c29e890d17b232e449e8f49057f3d94619813521ee1844218828382be32ca13ec6a10b1210fc7e78029057d08560358ab500162a9c01e83f50a0a14f448988f31e5a28da070c0e1042a002c553807b0d422a9434a8aaf07ea01ac55a803d0f2e340c5eb421580162a9c03d80e10d422a9434a8aaf07ea01ac55a803d0a7a244c5b594ed1c162eba070c0e1042a09f4601421580162a9c51b8215155229a41789409007a01ec3398a1313d229bca5980ab1a2e243448b8b571972218c457925120fa3dcc077917f1caa05dc42281f9222d09f610a8a6915520384035800b154e00f43fc880515722ab47b2891b18223354361421581c201ac03d821504ab16247a2843f100a3af401483252221085610a8aaf01c228dc035800b154e00f4552825514de02ac5ea8df314aa244419289ad228a1b0c55c425580d62ad40058aa7007a43248ff8aad0f562ae210ac0e105e201ac55a807b181e2ab412a8aa50a0a085455c91ff260e0d4c13e4215850643c403d83610d0e1c9c0708283064a01ac6078255009a54cc5568ab5154a141451b82f100162a9c01e8a6f296602ac3f688d506d20cc410a866b170e1b5c7844215831e085472a83c1115a05444a2436181c201ec141806b181e09543e68a37156a002c5538445170e063c0da8a6f1caa22a455589ad18524eb2141c0e1181e2ab40358ab500f60954552850500162a9c51b839105e200f44df8a1314aa0d4c021827d059e3b544f5841d08b623bc4798c11128243cc3ea87d10c2a056c991427d80f6002c5c3818f146e2a9452a8043154e29bca328e55030e22ac34688f31f4d095664784e7064a00a2070c06b05e202fea5f83608123335449e406b946e02fc551809100f62e7403540bf812201ec34d800b154e00f45d3880322d229bc3de8bb114aa313c18d8aaf146e2a2472a8bd5115a2a944148f451a2e2aa2048c0bf001602442c49409007a28dc2c88aa700f61a6c0358aa3174e29bc68a8917115e511472f8cdd151102fe00580910b12502401e8a370b222a9c03d869b00d62a8c5d38a6f1a2a24444d6880311a62ae423086df275902464698ab900162a9c01e807b146e0134048811b0b0e29bc55494091a2e245c45780bf1d0237a45518237241a0a0c7b740bf80f6024408d8a6f007a28dc0058aa70b0e2aa468b8911135a245c45788d3157202fc5518237241a1f5c0c7943a817f02442c38aa9100201ec08d869b00161b145534091946e2a940358aa3017e26b40058aa700f61a6c5d38a6f0156200c55688d315724eb436f80e11226245c5b588af01222abc9818ab30e92474c5ed8a54812301ec34d8ba714de002c5538f89012219aa070c00b154e00f42a28df307ca19a455740bf80162a9c03d869b174e29bc055803d122222a42a28df307ca2abc7c4866d01230244544406b955a234c55c800b154e00f403d839102ba2dcc537400b807a01ec4df8a1313d2002c5378a3700d62a8c0708a5504aa234c55c823704c22ab40af827d135a26c44d9885d128620aca658eb3052a02fc2c786150c222a9427f955120fd02fe0358aa301c2295451b800b14de01ec12a8261155a234c55c8237007a09f44d9882b29960a5475989b1128626b442e815f005202fc4df8a1313d20dcc2e28aa520023e0c27f93b88b8b31742078ff70f0242aa130c58d1739095603d80bf04aa2ab4130840f1f8652dc979426181c229540358aa3156a01ec05f869504aa2ab4aaf8a37001629bc55c803d1a0e26bc4b78aa484ab2ad4070802914aa01ec05f869500d62a8c51b803d0c0a098455280e9a58625bc4a040e191a601ec0358aa3146e002c537803d157208dc0708aad02be09f44d889b3128620ac75980e90b0653c430840e9a3ee52fa070c00b14de2ae403d806b154628dc01e89bf142627a407440bf80d6) (q (ReplayFast.packedGroup 6 0x4bfc1c58229001500e63fb8587246201343d6816d270a1554867854f171e4bcc00c8039104201b435f8363088a1a0c717822d00ee0e14115406da9ae01b40ef81db088100e686785c925d6161c9188b8f00324bcc3d68c53009a4bfc0398071071608b435f844b28e606c400e81f30432415c3ae82bd00721b72116d2f30fee11143418077045208aa0b6c7f70b0e314c82683dd00ba172425e84c5216601e403b87d70bb617cc2fa8571089638bc94386a30cfe1a0c0b6822f045a325c148422f871208bc3e547d78b0e48c46298b8f1bde42ea3ddc7c716151cce0018b088dd7512452e45c592aa38a2285c733106911ce02f92f30c5e12f42a74449851e51d21d1c8b712b611cc585435fa7da19b2136caef1daa26d211fca4101562b92103ca6f237a0f943e386f10ec2193450789bb1eda2a0406b909b07be43ac4bf8fda8113161c82f406f94fa32349f34061935a3a2c41b402b8b8a0c740f18206801b00ac4e5944526d2397c34d858300c2003452f8a6314ca384452d4061a7ca0182006c02b139651149b485830d36386c62486c1001a280451489d716522b6c58b8a4915fa177c213901b1292269c32c8db30fa6063c6ad8a80801b00aca22869b26d2160c401831b139631dc72f8c490ec20c6c0378a4715b24f6402180890fde0da48468d9903de061c5bf800d1611022618d8a7f1562066c106837b12a60c244478c7c80df386c18d86c100de02246918a77041a002c4a4837b17323cf418440898e72109c9588d6b195e0fcc1f48a4312ae010c4b18c9b0d9a13342438b530a1501be39c86ea80571b0454b8a9b005601bc130858d153245a4014873901122a3428d8dc5215610741f28e14811328d4037858d22d2294c021844f04c22a641c887610e72022454887af14da36e40cd820d07ca25244a98c6712c2223c0e593cd040a08fc13882a71126226a044c26115321ce495883e5219e2a4a037c803146a26f45088a9500de1a6c60f820318063c145298a8d14da2a449be8043033608344a8895310c2250c4478201040a09ac1af8c331dfa4312037ca95100601bc52986b5010a3c1439383a280df2a6454a87d7152a2a64037826d151901be2c787bb064229b43eb894b041900ae54b8a9b0c7a1b04015806f064e294c0448a9502ba2a643f28a8d0b1e1f5c4a58c110cae1f441f284488fcb2a5413687d792ae00b47088a9084db2a5431e89e71422252c60883df0cae35443e88a9126fa0fa42d88f590a5e1ce4775408994a600a41308a99151618f451a80890d662a3413683df12ae00b21efc94b1822195c3e883e50fc909b654c86051516279c5088761152245541b887d68113098454c88010c7a3c14548873923fa02244ab894b12c647b432b86cd279a399c8aa819304e6236a044c7391ae232bc20e8dc5151901be0158a8b146a279c4de8a9b152e1d8436081f5064629b40448a9500de2a4a044c3370c7a057c9b28b4f135a26bc4d9894d115242444b3882b0cae41dc0ca8eb324ae0e8444c826d112220441e8951880572a5c36080890d6a00ac10b8a950f72160c4428a90842f20042c687bc80571b0454b802b01132a2c51a8a53213a022400b8a6c81132a6454d8217151a010c54589bd1422427453688ab1522160c3db8801152a057c1d7885b11de255c07880f325f228146b8886301120f7a455ca99151a2a6c21383af2655221654c8e111535085e359858f0f7100ae0158a9281031acc28d85910f2a1ef410b808090c70dcc744475fa2861d7a421c5b11a3120862fa929c902f1f3c29e47f18cf209e433a47df82b21f760898ce280f301e486747d7884e35c48aa895d06e623d47b88e708f5f160c702479d9c0a36e2179c2f311411df640382b70ef91e063778e6722aa42246b8477d8a364b4a3bcc7c900151d7e152839e8e8705a440387790a32487a391c10f19c51b162f985f51c5d1b063e6846d0dce20847af464f8e9e46a2304c101065d11b62368b068bef17e42fb8e2e8baf1e34755875e8b8b0c5c00b45498b9238722a1c80723b2453c2a1406b934a1f3403587c91ebd150e8ec8e2f055e1e32273d1d90f1d11862f4922688bb0e041c18e2e84a7201c99d83c5078605ac15a805e83171a74288878a828741644d64099868e305c189837b18d60c2400c832f050a062c1298ca6803302640a18018813302640a1801a86c715fc60e42bf8c1e18442568d2c8507321c3a1911880ab015425984ab07da3c9495b427d87ea1e5c5e28d13033606740ca8f11105e347c25984ad0a8a11740558044842b450c0b2420f8f42304c78640e1858643f203dc2c3067e3a1468c403d8ca64352005caab001627dc55c803d04fa01ac95687d1135a01ec0708a89042a28dc3508aa7050616448b7880524ea32341078aa306c62aa2141c00b13ee2ae401e827d00d64ab43e889b1128626b403d80e11512085451b8aa7155a0afc2c48f03155109f64fb8ab9042a03845448a3700f61a84035800b154e00f450989e904fa2ab415f85891552502466a85df123624f43088c3321ee482c7a48282857f1a846de8ed284fb2ae410a80e1151228dc03d86a100162a9c01e8591191a417c5378237118a2a8c05589ad11aa2444454879b0a863bb4906421581c22a240358ab5007a01ec55282bf146e09f42c391f714aa085434a8c0f2092) (ReplayFast.packedGroup 6 0x71c63784dd085d23ae89386108c5305a4314874b2855233e077812f01e5233602f92f318891af621380cd16ae32e4928889720f6086492c86bc9173162c8d148b78c8618ec5858703160d088e35582b70632088a456c3251a5519862c68660910b2b047c48a928f031b7c67e47799bfe2ecc0a580de88f7092c0cf8d1f22fa2394063913f1b2510de2c08fe90aaa266c014807700be10dc23d47338f422f043b743d18c7a20f441c889510320f448e786d30e5a08922e9c10d022203ca271c6ed0f010a4612f812500bd08ee27185d308921f142e987350e6e1c9c11d8b8305221a844428ac116222b94347caf515f627cc1c68a931cd61a3c4e48a1f1309174e11d82910d42221467485d28ad70704700423b84762c34275823b0ad51ab60018b10852340e427586ad0d4208ec148953a8ad72c1c3998b1085230c843fc856b06ae0a4417392a900e24d12356c3211b5207cc3bc88b889d71ab403681f309d60c846478779116e22b42c890a6916f01b42758321191e1de40f988cc89d71de40f9802900da13ac45b88cd8c3222e6224909e89d712fc58884bf00da13ac402952d03e622b4647831b15ca29e422487eb0fda2904549813906ea0b0c5868b050156235419f833d177227cc58584fd043d22b6761947e89d707cc03686ad177620d453c8b0d1526472416192b314ba3684585406d83e612fc27588ad005222dc11d8a7916222c34560806d161113ae45684bf0d5a07cc00587c9162229e457a8b0d15822b9419b84eb135a426452048ad8ef222b245bc6ad13e122b625f86ad110a07cc22485d29157103424148858e524bd464648358d5a300225fc7c3001511ee25f847a8fcb1c84920469b8d3641b23ebc26b0df61bf441c883d113e0a9c19b9077225e20623cec2b900ba4a8a306d2c50c191d762c18e070f3900e62c1908b0af2052c01c46eb82d2487a35fc9070a0d19fe0e68b088c2f20048b845cd80ea01c43014229975624dc4078325005208a22b8c0cb018e2d222b5c7f906420d5c2a6c3c3079605be09f918d02dd15262c7938e89d7516458544e5868e002a271c7791619039e0739380897b0ce480544a386e6054c9c0447f8bbe460c30887631c2626b46a544738b4e3eca224c779082911062c68c52882b2c343958b0a880b0c5c69143538d2a0d4a1e7c6950cd10e5e1c28b0d076216245698b0d072e26bc4c1882528d62c2a1d8cdd7074f20945854389813a0e221cbc587160a161c75f438b88ba4cc471743858b0e160c1c24389866241021c2c77925490af61f7865a85631cac8e742ab867a4024843429186ae151c173422f86e23c7a116c5830d2a1ab46dc422b8ece1dbc122826f1cf108a620786ad0b1e120c23f84e3072d08662138eb8840f0a24963878e83b73be43368669030e1dc46f340c1989633149a440798f462a7a037c1c11d6100d603c8a8514a229e40ed8bef14da28cc0668a8500de1c9c53880c1141e26ec4f291f923760c043cc879b0596070413c87a5132e26544d0894b197230c44158e390ace2d1c420841d102a1a2c1e7907b14e600d434b8a8314fa0a8432b90e5245d076e03c8a7114f201bc0608a330f8a29dc3938a850ce6294450789bb13ca2a047b687410e7e3da453980430f5226744cf89a1104e23cc430882b0fde447467790ff10962074475815f1e0e03cc1ce84ff074d01e63bc8a7880df03043f6406d8dd62c2a00cc587003201b403786170b9217345c7908b20c2412c2aa406f803201b44028587237a42cc03783dd082a016c93d94dd171e28642b585db26ba01e48fb94e1261501e68de806f07ba42cc00c841500b649eca6e8a1900da128403c41578f8e2a0203ccb8f0bb615ac2c38c510fee01e400590b3013a46f41f2815680f317cc251830d06221eb4158406f803242cc8de83e500da1fdc4028587257615e403c85f30bea049471792fd00de1ee493e831d259209940ed8b27167229ac55c909b1a81076e13281db09d607ce3e3800a83b70cdc6b281db03bf2cc43e38ab483b7000c9fc8a6280df1eb4037924f001501be7d786bf1f6a13943aa940f065e002a036c58700de4aec2bc85f503b601b497e854883b701bc95d85870af23c143db831d060a28ac35f4079a48649eca5c406f8b0e1edc782807900de022418e88210d7e4b742238683261238bc2b88311070a002a03cc587209d01be2c387b71e0a006404e806f07ca0f742a6904d119a464402d805d09424e8425e86a300f211cc84285db07621f9c00581578f8e055a0b6cb3922062cd20abd40502da055c9e1416da07a299a0abcb071a6a254c5b588af135e1f44a20811502ae081c541415783360b6c16189fe80df161c3db8f05003236e42a7899b0d46111c222927b064e53749d18b8f1c5e0aac00540198b0e006478287b702ae316419185c925e6172c35f806d209a1114341855500ee0b8ca42822a80db161c95d85790bea00e697e8f29082a155200cc5872462013400c92bb0af217cc2fa8617270a38bc85992fd062e323401c86bf03d64cc422486908073077c9a88281043206c40d3805f080a036a00cc0390032002c3e38587191a1fdc8838c53059e01bc56393ca8033161c01c87b9250a111c00c91bd216610541718077097a348493140198b0e4a1464692310b76185c2e492f3171e105400c855500ee))) (q (ReplayFast.packedGroup 6 0x63c57a80c3067e2eec2ed857d083a1f1c58587390c86369464d84ff15092eee7338c8916163ba45864627975620d4572952d0c4e290230ccb0f06a7339c34a8c03177629e45498a410c32002c3e18353175620d4572952d0c4f2bd47618b6486a7339c34a8c03177618645208a9314f20d4c7828af51d861d340e08e7d083a334c77143539622339c34a8c03177618645828a7915260b0c52089c915ca54b411f919f11aa0d4c19f833d0f8e51945c38b0b02ea063c9478da7158e22a450989ad1fa9186653c8a930586290434a8a5d0c3205546078ad3047e39ac3134d47908a22040ea42f78f362e6465c82f692bb555c4ae4d45aab619aa6a0c693096d18ae315862d0a8d2ece93d855693d33da46ff8bb30d3a1d3c650495d8e221ff42e7869306b225744f44d3f82be3c049ac80f29a73237c5144d318bb616947614d2faae22862696c4ef25fd34ae02b88e28987559c50c40398986413401c4d219c3a46f404e91391431347e0bc81a29a2b23e45094d0f8bfe5592685c0770aa511364608a2885834bb42268fe70581340e2bb8ee520c13406182809a85d706d485c83231bc2152c1754cfb8d5633e618a930c998b5574a0b4c7f941a155a61ec0bb18fe017a4fdccd723b24ae471749658d523df2333c4c50cce505a000c0010e5e34c43f540019b12000461e8964800333145e88139109623fc514872f13f64f345f287d30fa2045412184a5143e00042434cc58c861cbc817901704e633141de4b3388922cca674c4af19b933961258cdd822a298a59bc6c10fa12cce59b8b3299ab1bbc3768a12998b51744bf42bb823e0ca415d4567a2c6489450942f785ee159a504ca0916090216584863b160a2b4c2138a411d7235ac48f872712b602149e94cb590322112659cb091a162b4a652c1cd019a448c17f837706ea1e6416482cb168642ba651c3210d7645b411d4c939022284a647c3f5172e195c126819e990b2d9c53c49d79082284a491c427039a033444b90af12461e6487742178d6a0c8c10b47c58336252c60888a700220b6c41c809f10310bd64eb82f4819f275c06746bd8f8a1af2641c7c5233911ee4eb87c508f50f463e289d707a109f64eb87c504f901564eb87c500a932063e290928ae3275c3e2857084571f1411544e38f8a138a63ec9d70f8a436215fc9d70f8a0afa3ebc9d70f8a1f5a285c9d70f8a142a030c9d70f8a0182312c9d70f8a18921f6c7c513ae0fb226fc7c513ae137a2fec7c513ae17f263bc9d70f8a32ca58ac7c513ae2c52276c9d70f8a13b21dbc7c513ae0eda63ac9d70f8a44520b0c9d702c10efe3e283be9637275c3e28b1a86cb275c3e2836487ab275c3e283d498e71f149174c6d8f8a275c7bc4c6793ae1f14aa74c5d93ae1f148d24c5b8f8a275c737443193ae1f142184c5393ae1f1485b4c5193ae1f146ea49258f8a249261bc7c5291130d63e28e9e985b1f144eb8e34833f1f140cf4c2993ae1f14a7d4c2593ae1f147ae4c1d93ae53fa5b8c7c516e123263e288c880671f140194c1793ae3532606c7c51cf130063e28f0a832f1f140cb4bfb93ae1f147f24bef93ae1f147ef45b98f8a16e25eec7c521d52f6e4eb87c51ec110664eb841897ab275c3e292349797275c7774baf93ae360240ec7c513ae20725d2c9d70f8a48ca5d0c7c513ae447a5cec7c513ae328a5cdc7c513ae35125c7c7c513ae33ea5c1c7c513ae3ea25bfc9d721812df64eb87c521fd2dd63e2932296e71f1498f4b638f8a275c77a48a38f8a228a5b0c7c513ae406a03ec9d700f92d764eb87c522f92d6e4eb87c516b52d4e4eb907e96931f148404b478f8a40325a1c7c521512c5e3e290889627275c3e28fc495df275c7a94ac793ae3c4254fc9d71ecd2a663e289d716f92a2e4eb87c51e9d2a164eb87c51e2d298e3e28f9094a7275c3e28ecc89fb275c27e481b93ae206a40ac9d7102920664eb88189023275c4084a2993ae1f145a3484593ae1f1442248418f8a275c420484b93ae1f14425483b93ae1f1441d406993ae1f14034481f8f8a207a41ec7c51079015e3e2805690731f1441c4a1f8f8a2d82509c7c51a3d28463e28efe906f1f144eb88368c0713cc3014a0fa8de1f42500c6c119f927be34e89ee80970c34025830893ff0c7c98649f786620d1c6db49f38f8a30ac86f932293e3410c55049eb887e471a2f9cf370c6d0d8e2f9836293d311343f382b50ba9279e5f7830088370c6420d49e5a3b24d1a12ac6a104a9278e1c8880e93af27cc3e489e893a3190c39c8bc8936f0c7c5e686ab036a0d545c449a58b02332217ac2c923ad033e3e28cb91e76033c30d87ef21ee0bd482245638ac62bd2487c90f15c9266e9b18a7a8d1f1a3c56049898cda0f745c349878b663b124c2c7c500423fcc02440318f8a00840188b62929f201c1e3879302d2253a4b3c99718221f4c68787ec92bb1c441ac8d4892ab1604a92494f8a2638ba4a3c807056e265c60887ed06d230b412983c302d20cc43a587d30d8207be3558c7882330d5ca0a401b9ab241048468c25030e07bc7a194dd050a0cbc3e481190035251618b91c49283200c76b49378802153a48bc0c301351f1650987c9143d12de38184b71f791b7636b8688896f1d243e286dd096e4bac78e491381ba4daa47ec5e715e923de80b82a291e3497ca6248ef9ffe) (q (ReplayFast.packedGroup 6 0xa8452084bf16220e444e48695005a2b942758ad3008625bc42f88d1135e3dac87980e915260e340d49067187228bc4eb40e9811212fc0098801161a00b45728b110d2a02f452e8a4109d62b4c4b789af21e6010c42f8f6b123e272407486df169e1f4c53c8339191a284c2c38af523922bec4958a2f108103a604484bf00262004586802d15ca2c4434a80bd14ba29042758ad312de26bc87989c9079e19ac1f2818f196e223444488f513023eec796841d09f63b8c39387ed1fb62e92016c6950112004c4008b0d017a12fc58883910b1a3014074859f064e2aac01687c70dc62c2a074c0130b1a301434a80bd011220041c886df005a0e3419380e92462282a074c4e5161900b6009858d180a02f452e808910022c3415084bf16220c5c53c8b4f135e260c0058b0d0f8e2c2c22483bc802702f452e8a41097e2c441c88089160a203c0af86a705d600b4009854914f2076c56980e90812010c0d686df0e061c843b88b4f0f961a244d681e910ba02dc07e891701e106b6353854900263cac4858d410f9606b46a281e925ce27ec3c29158835b004c795890b0372097c12c81ad070e18220d6c6a7093627ec719402d85d6290425f83531612002c5888a790f8e2c2c58281ad0dbe2d3c4d689591c2200b457a41ad9612022458284bf16220d4c53c80bd14ba0e4400583650f8e2c2c8aa83730e7208bc40786a7139240143348ad3082210240218d6b15ea22ec2618a19035a343c061805f09963c04084884110b63354899436587222724549838d039a13b21a9cb090722022425f880f0d4e2c140af80bd06a60e343134353961229743cf89c9062e323460590d72396385c57a8ec30186010c21380f116c22162175c391011212fc40786a714822c145888ae5160229e400580b916120bac1a983171b523b0c27f42eb817a29745208b050722022425f880f02be2b945888b0114f202e458482eb031e002c35389c915a63b540218353062e472c94080c3135a03c43e392251a96217c585895b0e7a138a1a9c00b07220e3430c42eb8d4e0e444a28ee9071a4fda05ec0bd21e229e205ec2eb15ca02f456986af097e2c441c8808913922904026823f160231445828a9310020c74586934f15ea47245fd879900164d347e69353161207043978427215e32643f642eb8d5e0bac18e882d1816163457a8b051d8630cc1b48aab0f8e2c2c7218e6716110bae05e804d097e2c440748a7905d6431a074ca4115260e441c689c9058630b457a858317e60d9205ec4bf16220e444e480e914f20d4c549838d058631441db80bd047d0d4e0748a79148212fc588831d266e249c5728b01160903a652086af097e2c441919477124e36a45e68b052a5a3b0c198815f1b8502260448ac106a603a4330cb0906de189e0058619a2aa1eea136ca41139230b46288af51e0a08fa074ca4106a60bc40448ac10d2a48645d880e915ea3304582916f0b1a2b4c57291c911a62c44642815d064609b45868a5d083a25bc48f889681d3234c07445c58f7e13968178b0a81d302245d88587160a1a547828ae5106a2b4c90c8a4115822c44a968b0114f205741918b0d01d229721a9c00b06a60e8e3e18b1086a72a4c9338a5d01122b041a98b0d07460e5c5d88c59161229e4a2483a687472a4c9338a5d06a62c341d18ad301122b0457a84e5062e486458485c5074d1396549926706a60e8c5698a5d161a02245608a791556139430bd4590f75139657a8afb145e26b44ac88a9111229e419b82a1139230bc03488831482010c83b89191de628443978dca86a70224560926714ba27243538729148229e419b8353160a185c3308be915a62b948e48af500862bec00584e5135a244442e88a9184e48847b59077241a0f9c63644e595ca29e40448ac113922d3c91287bb045e335427288fd1081139666a838f96fa1faa1a9c6a70f6629740448ac10f3e27243028b0115ca385c7828af51d860d4c5a786df26950d4e19b815f1b8616c42d789ad136222a448e894320ee3fbc87b88630bba2d8c514422d96162c1458684490dc6355a044c391045a2c3446986a7174e221453c808922e2189a044c22d161a1a9c5208ba714f20e4444283531612339c52e879f15a602244908f0515e908b61a98b0919ce29743cf89c90ec20e8c5698089148208b4190844118122c1457a8ec3084e27545b088ec845b08b4673876107460e3c00543a3975613aa1c7ca7919ce2974520835316120e3c54981cd0f3e2b4c04489210b1a2bd46dc8a1901861f1c1d19250871f1e7c18d89cb124e0222116c76106a62c1485a8b11045a2a4c5da839710e508b63cf8ce70ec22c1485a8a7914ba29041a98b09039a189c4398ad301123c141168a190a0a0f943d8408981121864584408995ca2b4c5878ce701120e3c864800b160a2c3c93b8b0d0f861f1ca058b10871f0c849418a410ce629748e48af512462a4c7a191cb25c6537427282e8811329e45698b0f19ce29741c88a41047e010c0448af5084e2484549888506362c343978aab264a31ac0e080c31e3219ea044cb0f00162c3c5698a4119ce29740218a79047e0e3c04485871526073416188b1018615dc2ed84ff9cce1eea1c7cb0f19ce2c143e1952d16220e3c7c4839717690e3e5698ae514ba2a4c53c82c3039a19cc520823f071e248402188b111aa) (ReplayFast.packedGroup 6 0x281c2ee8613053234cc07885e1006102a601f8b091526004c583803924562b4c00c802d1392234c35a8e5f16223c1456085af0b622bd4735815f0d7a264c4d3893b10b20dac1b691630bba00c4078403f807200643518c1f2a8e3c145ff4039807229e41919477009a039c01f8d670d464d840df835b05023f3201fc0e7003200e453c8323035200b42d38013160e2c2431d803f15ea109c0549131031e155c1f2865b129225445cc8cb911ea31bc22b81c10c0e37445cf40a99612006401c8a7928ee013419181a901ce00fc57a88d31622109c0098b070c0a272408186b5100654ac5608ec300ee35ac64384b90e8a02a2081c019007229e4439803f80262c1c584803f041654e458840e7807229e4a3b802d0b4e039c0818af502ab46f46978e1c820700e453c80e715260064a3b80858ab618140098b071d862824042887281cf00e453c832300321a8c6058af51ace35ac0f984488073004c16780e71612551c54986a300722bd400c86051ba62b04192896b1d8601340818d6b03821c9c7368e7c81cf00e457a80e7161a041664e801881cf00e457a8013160e006430289c911a6200c5888ac11d8630b45498c33063a0da41b881a90612109c64380a9838217f44ac8c6e80730064302802d0b4e272401f85831c3a2c4404e8039161206e458688031582257c044cc51152500e64e491f722222a4c1928c51158100660098b07160a163400c88010fee20145868b1115821bc40018b09217247dc53c8a93071a4bc46fd80c9145e31f200cc58d00262c1c4e4922b0f6e1ecc5698325063a0c8c35a86a315822a4c53c801916120b0c57a91f9084e2dc2016c013160e022457280a914f200b49158ad31482039c58681550d462c2401c8b050b1a00643db8af50e5e0c9418e8ddf15260e34082403982aa1a8c584808915ca00b40738b0d00722b041928c09108d00e60448ae5005a29049158ad302aa1a8c58480e7161a02a400992c302be24fc42e88470d4648ac2c18c091b72348418e803882ab0224572802d1e0a1ecc3da8af50b1a0c9418e8e7f1609039e0448ae5005a1ad472f91d11e0a1ecc5498af50b1a2822016c0a914f20224572802d11a61ad4401880116222b0458283371a0e26c44d98943105629040af8eb3071a0c74605953e805b02245728b0d005a2c443fb803f0ff22c1457a8ac119822a4c64e9547161100b65868013015229e40448ae5160e272437881db16121a8c520802d136620ac10b8b0502aa163456091f715260e3462880e71bf5085e0448ae503b62c24351802d1362250c5868605042e2b0419281a918163b0c6d142178c0a1f344f141db961a06e600981ad80062c1a0d4c79f15a6385c72940a981122b940098b07064602a401f820b0b062c440d48b0c815306e40448ae528ee2b4c0098b0715ea02a446982171006359c5888b0515823b0c5848a4102be330421386111b862a4c005893f06622564820856b18dd02a60dc832301122b940098b07161a02a42c687f7035902a657a80a9161a0224572947715a62c142828013160e1bc46df9182837302245728323181255243db8e2715ea2c242c68b05193a2c32044c089148106b658881a9800644445844089811202a625f8b108113022453c80a915a630ec2c48af50b222c140098b071d8606a45848d67161a1bc47ce87d08353022453c80a915a630ec2c485911d8614cc8e48b050646004c583863b00062dbc586893d1cbe365456040a9811229e40098b07139206a45868e5f1c4e359c560880116122c1431d91e324461bf4054893f127a256460882830ace2e9443187ed0e8a2102054d1e30dfa18ec911815f07ea288c6ca8f83035a15140548a13240621020d6c911135a2e845d292008353004c58381a90f9a14cc56a8013160e161c9668af48353022453c8013160e237485c8b0d26e62c22048c0ab15820cdc88589111152262c29f40898156004c583809115a637cc04480bc81d340d47644091812202f64698b10812302ac0448d170a7e2bd43cd8e57064a235419b8ac0811324444d6802d1cbe341c560402d80262c1c92a8b0c802702240098ac10ff2200c4028b11161a2c140168ae52a5a002c05e8325179e29e40488e5714822bd47618d170fd62f6449e847e8123002c3e3802d00262b0400580bd179e29e4048823f148202244018b0d100a2c14569850503ea1fe4a968ae51622272458584490dc6479c8f48b09135a26bc1b08911115222d44c18a930a8a34143b582c307e20cfc19e8e77181902f6005808900262b043fc8805005a54b45828803161a2c442758ad30a0a1f1c5858449043d02460448013158220147618af50ff200b4a968ae5160a200c5868b1115a621cc6d18695012100b60448013158220145828803005a160c57a8b0d155601b66b787ba805b02240098ac1100a2c143fc880304522b4c5208b0d0a0a2c444568a5d15561f1c5858449045a35bc371898115ea11cc7e94013817a297425f8b1101122724520801310022c34150802d16121cbc51787ed0fd601b4413888911a2260484a8d8f0eda3f6c37b8a1f16a501b652080bd14ba02241c88013005a01b4569804310022c34584872f097e1fb41b480e9162232dc48c818f038242341848a790f5a373c89e406d90021f8403640e9871a4142016c0bd14ba02240098801161a)))) (q (q (ReplayFast.packedGroup 6 0x2bd40068b0f0f32022c42480af001206040bd934915a610bc33c8f69161100c63d289a110560e7c4cf8861132a2d5c8dd830105fa2b1c0fd82cb1a1203c4057402b801a2c3c3d289971822006a00cc00d161e1e944cb8c11244a18144d0882b133a23cc57a89c9003217ac40e893912660a54901837110de23a458490670fda0e7c02b872702c616cc7b487d115a612b47e44019801a2c3c3d2899718221fbc555801900373f543dd4019801a2c3c3d28997182227245d283391d3a1bbc3dd4017867248ec74e400d801a002a009d42b0a2614643758e2e801b1f1c3e1800d160a004c7af801714f200645608321068e110486482e91946472416f4019802e29e40098b07161618f43e18f5f16220034582801914ba27240188b0902362c3422482a12136363c6e3898112fe0ce419d894d1822258c1d791ed0fa20c5c0c98a071526337489583d0802f1f0c0098f5f16162c4400c8a5d160e08345b589af002e2d3c560401780262c1c3e18b11003229740068b05002e2c341068953115e25245cc801b161237f45028a9303820c6c992401b803229740098b07033603641308ad315ca29049628da6802f004c58387c31622006452e89c90e5637749b2894916d6252c4b089af12fe2e141588dd71d060ef482d84a5067e0a5c2668a13112223e41128009090d0036005802b11a62c44586801715ca006401c8c49001a29e40ae87af068e2bd40428a9306f6006a006c01715ca00ac5868c4915a6006452e8a410086004c58388d3162227240cd800d007e253444488a922a60804102915703821f5c6d9869b161100fe00b8ae5005600343638b0d1482006452e8013160e066c6248ad300860e444698b110c0a27244d68a2d1d22392c50f889b12ea40b4443888d1296218447a9153007e196c1f2875d15ea3b0c6198d6b1f2a43dc7c98a990e8d00fe3cc86410f8900365868a41003229740098b070336312456980430722234c58889c9161600349b2820d12a62534aa6888f00c2072474582050fd6178c20c403991a62c440098b0700322974560803914f21f1c7af909c80732b0401588d316222c340ae8b090f7600c60098b070e7210146668a928057005c572860500262c1c3b084bf1622000c584802b101e080c018402b9556004c58384bf1622000c5848761005609540368af4805712fc588801715ca2b4c3e3802a80632b4c0f9802a805b1cd4514402b80262c1c37887610c0a2c2c1168d6f0c7a25fc1ef8af4802f12fc00b8a9300262c1c299860500322974588952d00562bd48e48ec300622c3401686f114f2208c84e83b90fd62d9426e8161131d00c60158af50c0a3b0c299952d002e2a4c0188a7916ca2902018c02b15ea181476185332392005c549801914ba004c58387fb161207344e68cbb15a62b043598ba680572c4429986052a5a005c549801914ba27240158ac118ea29e401687fb0cc100b658885330c0a54b400c8013160e2c3411d87ab15a500ae58885330c0a54b40098b07005a2c3400187ab005500b600b8b110a662a4c00c8013160e4ce4569939d0ff62c2455591e50f8e01aa015cad304aa2c2200bc6050a6600ac85a8b11148254b40098b070032297400b831b005a4ce44a08ad316120fd43068a7924f2063c5df895116d620a44d7854507121f52016cb1100262c1c586839725a2000c3dc8ad30d422c2200bc6050a6600ac85a8b11148254b40488a7900160c5c0168017072e0a1a016c31700262c1c5848d230f7500ae178860515ea3b0c0158ad311a6004c58383f50a6618144e48b112a5a36741df92d1161202e453c402b95ea00ac5848e11074d00ae3028ec30a664724015831b062e243c469952c80571a8430285330f6a00ac06184bf1d864724a96802d101e02e4487402d98d6002a015ca4115ea181476185332392004c58389c91eca246c48e8bd9182224fc763915111a62c44a968d4b0ea636545ba87d48033234c00c802d2a5a00c458482ad1622004c583802b161a1bc400c802d2a5a00c458486a315ca16d42d989c9158200e453c90b9070a164457a8ad3009a2bec6178bef0c4a2dac4c18f470ed2063c393873720f21a3a01ccac100562c340098b07162200640168b51136620ac4d688a912220cdc0188b0915ca16d47cd8a4120ee483468284a316b62a4c9ed8c27145e0da463e402b80622c243518019005a54b45888ae50026359c53c8a4100720e142c88af5009a00ac6f48a9316ce2b0201cc0311612359c53c8019005a54b440086a3162247dc8b48a9304da2b02018c019005a54b45888ae500262c1c4e48003161a1ad44008d85148229e4055803115ea0e148b487bd15820c740444031803200b4a968b1100262c1c0018b0d10021ad46c28a790ce6156c0188ad30b221aec04087bd0dbe0c74978403180322b94293802d2a5a2c440098b0700062c3452088010d6a361453c80ab0c7616cc4e4844f07ea35d46f48c271ee21bf4560891117a900665208039007e2c2400c83231c4e00c200cc03f161200e400c831d23a200c66048b0d020a2bd200cc01314f22c1c01c922b15a600fc584863b003200b42d381f513922a4c0548b0d0a0a055457a86bd006225244be88a510b223b45038de307ca3fac161917305b6056c32a822a8063057c2828a930c7627244d186bd129224ec46588592052) (q (ReplayFast.packedGroup 6 0x17542ab80bb0e3619b40c782bb006a1f0ca598128857702ec14887db05750c1634b92ef00520d6c2c79399081e52dc3368c7b064e06bc1a98a0b0dae202405d8557141a048c08e82e901361a241829393267a0f1c195435ba732103c34b8c7b08fa52a4270905486a71a5c207866d035e52dc63d8b2d2356155c9d494a900ed0c9e34b840f296e19b463d81731df20c9c59691ab17650c9e34b86dd18f5082e55b8a6f15722acc5548a37155a26fc1054129813a2f8455b407999da1a5ca0d814525b20a3c1b487270d1a10e421f840f0cda063c63d86df27324bbc36b84690eb61c442e787210ee21dd4aa28221064e01e469887f280f3169c2e38129231248b406a87f5006a01e41618476864f435c03b90c2864b1a5c38c840f296e1a5c3368c7b03c607a40b98029218602ec03b83ff00bd0c8e34b843f01ba036c201945107c50c864da86870d1a06bc3409455098a19b218ec7490f1d01e60368078863724fc4d68e3b0c1e1f443ea84ad16e90c5e4e48ae50b66287a175c6e3074d0b7e1cd813107410ab62da85b3114e2f642a082db05b200f40be833d223620e214fc0ab1b4e49fc16e82c510220cf4509422b95ca02ac0068b0f114e2f64111853f0a820f9c2da87532442272414f822b0f3205f488782d9067a287c41c87a510d221ec4cf81a110c2338c14cd033189508ae57285b517b21d4c4538c11139222840bd82d1058e204449287d28447258c45389c915ca003458780ab053e2c1c3cb879b0a5214ac4c58e8705b60cf41158b0d04460fc414c8c6d0d562972111cbd9001a2c3c11187a48533063c4e483e507e219c441c80570dbe1c0c40c88ff161605e436786d309b22852115c8a715ca02ac0068b0f0f360b6c0c7898b067a3a1c29585290f2e30445ec89c9053e2c1c3d090f3133a267c1118c6d143e20e44ad886107ca14d452e88190fa205dc36f86710d322c2433c867708a6233c2854223932a2d5c453800d161e2b9405587cd139215042a2879b0a5214ac4c585a72a5a16cc2da910f05b60cc43e7833d158231b441c8a5d103205dc1118b0d15ca16cc2da89c9143e226c52e8a13158226545ab899d13062aac11584fb11ee1da43978737161221048bc80e11525088e45380ab001a2c3c16d818f13920a7c583844f009a201c11182b70d562a4c63c821d05f60a641b48513078e07cc0b4929e853f0fd43d3899717b20a7c2a0413f8a261464403848526762fb409f816b18c22fe214fcdf30b6a1e9c4cb899d129623cc13e4299856e02ac55588a717b2252c4038299053e2c1c1fa91250a821f3c4c5429f856e201c35587950e4205ac28a921f281a3ab471742998156258c4538bd9139237cc2a28f750a7e2c1c1f883e70f2e1e6c4c586ab1d0e0b6c19e87950f2620e436f87030e4e206458581790d9d0a5631e8d108477161411d4287896e1d24103426d934220ac4cb8c11174a284c50f87ed09be21a4a884261839a279a102cf9b0f460a844ce89a11306209c4158021040a0a04136839b053e0e7c3e78a1f1b1e3834434890309a6141c8a1826084db0a843d189a110560a044ce8983040a209c0108f9b04da3f6c7788d8f143e1f3c43483a10262058c143890316a6134413b8f330a0d0a1e15087a3134220ac140826d0fd50a0619d93aa84db1e8c4ce8983040a0a84413802106e609b2102c6f7231d00860108025040909b613d87a3132e304439a8841097a284a130c7a3133a209c4cb8c110542058c12f82791e65097e3b184d30fa6210419c8a1284ab1be493787d2847710fc34e8d7b250a036c2bc422f822a16e20ecc1d9110220e2116c2c320f908a6034889e83671aa4207858b0a36085c24181b30051087e23a8b08842f162c9798f7a84171e944cb899f1d3a35ac6088e9912860cf43a0873f0e5606fc5d742038f4e26844158995132e30445ec8afb0c36362c4208ba50f9e43dc3f684df073508064cf8943144d07de18985190a26117412941f3900e1aac15b8e7b23a5076e0d98f7c837f16bc7dc41b9950202ac52441a99a560fea0c2d38d0af90586485832e82bb2f346f0840d2675056e7aa8a5682ab3e2c5bf4127a1ee28a2081c10302c5041662a810482372dfc32d410590824602081c83b10d9039e2838057120d03661429506817341741e240a98e2637c2048c05f2676049c174408980e225dc3874085912628a2040c0a5015a324a036c00b0f920032035cdff087e17e47704061854e00fe41e889e807310f428884808063066c5f04019803200ae0068b0f0f4a2684415899516ae01941b98afb228600ac3f787ed073e0e743e781370e4e00c418082fd038207340fb8799161235fc96d8b068063003458787a5134220ac1b990671392265c608922515f6019401585b3103e214450f88e722860e7441e839f05261fb439387ef026e31045c187cf15ea267c430899d12b6252c0188a4119de03b402181fd0a7600e4569865f1142146c7b48b0716121aa445b878e806314dc0768a408057003458787a5134220ac1b990671392265c608922518822e0c3f7813722862aac015881f10a2284c448839f0fda018c4cf8861133a1f44018803f0f2e1e6c5638a4119de07f40fd81850d96089a01fc9c9103e214402b8971143e239c41e87270ec2003458787a5133a256c4cb8d090072434436488a08073) (ReplayFast.packedGroup 6 0x3aec52e800d161e07e48ea82e7148200a404e818f0196507c662805f00ee432c5838259025e080c56984010a9e169c5a28b0d03ee50ac6e0954104a5080e0068b0f06260302097c00d161e0c4c2c587a915a6267c021934910c207044c840cb831e29043028391001a2c3c4e484a10406162c0658ad300861e9c4ce899f104e218475a80ef0ba603cc123812f02ca207c43642038b92063c5208313001a2c3c0608c4515a507e61a38aaa819718142998391001a2c3c2bf858b15ea2b4c3d38043133e218407980ef019641bc68c41a59846342a0cfc727128d038e4cb86f101c6252c7a3417d8c760a0c58a417b933a02da0a4c00d161e1bc43d2899d130605240be905b168a12ac0bd417d801a2c3c3d2899516ae265c4a5924d059235820a4c735029105ee4e4800d161e1e944cb8c110de22d3c53c87d306720cc45a28115133a260c4ca8b5702f643744a582f1143e21fc0be8b95033e075c17d839306da1da412f876e833f003458787a5133a260c3788d8f1c1a134c0a4417d872205f20bdc00d161e1e944cb8c1112960bc41c886f113921e641618b450fa619645038a79022a0cc419c817c8293003458787a5132a2d5c4ce8983132e258c608894b13920bc41c886f102920cec19c819f145e0e3465d87d1034a07e43cc8659140e2e840bd41f985f643f462e91171089069692682c905f5067e3788dd723da276c31e872d095e284c44888f9142a1b4c0c4c179044905f60cf818f294905ee0068b0f0f46265c4a5824b0de227243cc817b05962d1432b8c53140e33720a4c99718223962094d0a109563372092c81b10d9048e0068b0f158229043d3899718222f64299818f024608ac19b8b4f15a6324436f86a92519048e3268ac10036156c0068b0f14821e9c4cb8c11244a26744ad88f312c62724091824b142620f4555887d034a068c68f817d0f8e00640158b0b16fa1fac26b86d48247193460886050ec2063c0068b0f13921f5474e86df049a3cac5098a1f107a320c58488e5120621f432181a5034600240bd81771ffe19e4450873b0a6a459421740af9392093440f8851143e240c50988f9001a2c3c32a864d0f9a3d7c32886e70a662c343d2899d11e6265c5ec8a79031e067c56381f50a7a04742a088a10b4e16ac952809d01160484057881115ea45940148ad30b0a146c8698b090246107421484811b82049440391a32976529c094874b0c4104a61da83bb05dd049600c8ac0824726744ad8995109a31c426c8488824300345878b0d1d3a09344e4881f10a2287c4818a1311f21b7c3d2899d11e6265c5ec86050f9a149c09181210c9a1b9c32885411ebe2d040bd808b033e2044057812516121d248b28ad30d3a146c3c5880704062b02092c995197226744ad8ba9085612244264123849a20f443e8c83034605ec32593208243003458789c91d3a093432a883d190621f40d1817b0c962d0200dc00d161e2f9400d8aaa823b195440b40e38de20034587894b182215745ec89c924421f4c1fa91251a26092c5c982d50c8218fc0cf8b5d0142290205bc00d1dbd02be2a08b93015d01e63d2899518622cf44eb405b85861e944ca8b5721b6265c4538c1111420aac78682ff05fa016c51f8b3d1b262c5c6f2405b8f4a267c4308997114e0b0c0558e551a1203bc0fc82ac806b1a5c63d8a03273200d4950805b0e16038c05b928b00f20da408e407981c6048434b8c7b006a016c38580790e061c2420792ef0b1e4e64501866d1012048a071c69718f6016c381840f29521b640714123a54202dc9458123023a0494409412180b600d434b8c7b0dae4e5202dc0352542103c6f0869725de163c9cc8a030cda063ca5b8c7b0dbe03f4596928b013a3ebc02d8121016e4ea46458d31025205241988189167635dc54341898fd63a745994149846a0cba094c697081e00d46f094b718f603f4596928b2542048405b93a92732280c7d78d31192d048634b840f006a03f4336843906b608249bf40e3806a1a5c207866d08720d6c104868a80b700d434b8c7b081e52dc07e8b2d25164a84090805b235602dc3e080e32951048634b92ef081e00d46f08c7b296e03f4596928b1f5e163c9cc8a030cda1b7c22793a919160482092c3c504260f1a090c18f1a62082a08ec5c71d9d03f634b8c7b006a1c8403c840f0e22173c95094b7046a46bc08e80fd024210e405b928b0b8e1f2a090c0350d2e103c3368c7b2a164dfc3b98ea281fb1f2407194a9016e03f404d8149065d04768ec932881c713a424f4079824a283494540358d2e4bbc2c793991406103c336818f18f61b7c22780350e221c843818129023a06bc0c4818701c60ca498d82890f9201e400a85fb01f20cbc090814e851353cc105411d825200d434b8a0325de163c2078ef918f61c8405d8557141a0ba4195811d09261c0c38894b7046a23ec04d87cb01ca0dfc1a841298d2e31ec01a87030e421c4420794b7064a04a477c80bb0926155c3e5811d046a0d44181838723b24b6a11ac289046904a634b8c7b006a1c84977858f081e19b40d781e919e60cb496d931b1c5e11740b387710eea462c63f83c6806b1a5c97780290b1e103ca5b866d18f60d6c182871b0e1230842ea8557017602dc148811f006a0c94278832d0fb609fc1c083c6806b1a5c977858f18f60c14610840f296e))) (q (q (ReplayFast.packedGroup 6 0x2dc04980f9161207241018b0d042608ac0f98a5d072226744ad80fd8e7a190c1418dfd22aa399c09c8c7681f307241018b0d042608ac0f9880700261a4c2a1878b0f1a146415a805f155603e40b08f2a8127003458790b5162207241018b0d100e084c115872102d60f1c3bf8783055e1b7c36381f3002629e43d18cfd132e26542d38bd9182232e431a8ff10bb61b1487b8e67161205cc07e8093148105ce38a874d0d0e50d40b9835e845742d45888605160e08ac5698825023b0474585422b84062c3485a8b11002629e435b8a5d016e265c4a5820d074d084e1018b0d042614641a48aaa84270cc410986df216a2c440068e9d161d084e1988203161a42d45888807001a2c3c0098a790c0a27243c58791056e0ed41578a5d0f4634644cb899d132a169c5558c11114e256c65c863506921f4c2ed86c509422bd41098b07033628b48cd8d771d322f1429d8a628427003458787ef13921aa43498ad3161232cc71e8fef190e109c3cb852f026a284433c420b869a2aaa101c203017908265e38a04840720940068b0f0ec2004c53c89c916161b8c05b8415132e26746088963130643ec7418dd7205e362419f81d904e63aa450f8b532141076636786d10c92129426b8d15090d07260068b0f06d2004c53c86050f4626545ab8aab0fda0dec54982c321fa34a474689a318f9067e1be859a830f2aac3f681218f8e105208ec63d01eb003458787a3132e252c5838d511822272458586c1166e34ec0ec91ec81272b940068b0f13922bd48e4920b00c309d403c401380260184549406f801a2c3c4e481210326047423d863f16d9004e0c38b0d100e003458780bd00261c9c3f6836915560d1c0498a5d0fd6176c3d18997133a30444ad806f01ea33f40b487431b19024e15b831f078501be009800d161e02f40c38b0d0f46024c52e806f1481024e18f819e80df003458780bd0f4626744ad88f3104e265c5ec8187161a004c39387ed06ea1fac2ed806f100e0b3c1c8860501262b4c28d80f502d218d431b85a70b0a162c3ea8af515ca2cf44f940f58e96476407a410b9bfa2c22049c043204a0e4440e820904921062009c06f05e2061c5868807017a003458782cf072227243d18997133a267c60888f310c2042c0e48a411556024c27b851b15a6013409f8a5d00862ef422d841d04061b7c00985d902a218b430f80f1018615ec73542038f4626744138997182233f43e984af022a49b45ee4093801a2c3c05e87a3030e2c344cb8c1103922aac520899d12b6209c40383910f2650ac36f8cfd0fa6024c5838bcf0d261c0c52e80f5961237f45854093822a252c16789c90406063c1258bdd0682281c45e87970f32190431f8865102203d406290710125080e08a89c9172a197c58484af0d3a1a7c5ee8ad324d629720e4c33126761f4c28c86df2855042e0068b0f0f4626744138187161a0a4c15b8a5d04062b4c0e4810b15ea2904104c00d161e3ad40668aab031e312c1a390708393061c58682b704062b4c52e8293001a2c3c3d1899d104e1e245208f33038207343448b088217061c58682af0d8a156c1018ad3056e2974149800d161e02f43d1899f10c22674413806f100e0e4430289c914823ad40218f33038207240e68c7d16120be40788c4b25b605440858b070c6a05940cc85a710d233f437d8a1e8407061c58682b714ba0abc15a800d161e1e8c4ce895b100e146c10186c50b0a3da431b8b0902d605a46fe805f1c5e2c2c247843b09e9080e0068b0f0f4626540c38b0d1482146c15b8a5d19722d5c4ce895b132e252c40389c915ea080c3c5869d0d522c2458383eb1949080e0068b0f14822bd40c38b0d056e297415a80bd059e0e444e486df19fa3a742d381150406017c74d872109422c2c5838bdd033247b2101c51b02d6145445c85db23923642037c00d161e02f40c38b0d06ee1fbc09b87ed0e4e38e457a812d0f4626545ab90fd06021e6455581c1040601bc717837d04622b7a101c00d161e1e8c4cb8c1112961fb4393860513922c2c8aa8b091ed24b6c5698b070d822cdc8f68a071a7607666898ce480df061c58683770fde290403a813715560d1c18087ed0e4e201c0378b09039a297415b933f002605ac74d406f9c72032457a806f0601061e05e82cf07222aac3e3815d801a2c3c3d1899d1306265c608876113922c2c20a86e31d06375c1de90a1022a091c2558bdc81970c7c0ae40c1834e2972030c061155501c60068b0f0f4a31043e689c9160a54b418d40618f8e026202eca4114ba01c45698187031e017499d91d5013a080a02ec00d161e032c5828a5d00e22b4c0218187031e2eb40fc87a5133a209c75a831305e20e444e484a100ba018468c85a70822155c04e80c080c30b3c1c8824717b90176250805d04d6063c0068b0f0f4a265c4a589c9160e06ec0ba80611d3a2e5412381d880c30924378806083f31e944cf88610ba6210a038c071030f0c4c6538aaa80e3003458787a5132e304403891d506624cec3ea840b1aa501c60658b05062601c40c3830906d2117461987ef15ea176c753407185ca032c1898ebb00ee10040fc8cc5036e46e421b820908ba04bc9a2933d00e24b8c1874209886a122a0fcc401031e032c0068b0f160e06ec2318259161604bc21a8496825f0c4c22e83c1255204f467f40cb8626) (ReplayFast.packedGroup 6 0x4c560836f030d016605e801315822b945868059155602dc4cb8c1106de00dc4a5899d11e626545ab8cbb139231045c18a790fda1c9c0a381f30fa20ce4198895b01821b7c58682f1002600344e4864d041602ec02f8cb10942173c52e810b1905082e17682e9036a0caa0f9c01315820ce41988ae525e601fc569860513921f3c66e8c81094212bc02f80bb21660bb457a818f0cbe115c583841d084e158458483010d26333a0a3c01315820dbc30289c9028e076e4cb89a103e6304441591ef0fa501660ed80591555076e0ed823d001a2c3c0098ac106de18144e487a303e7265c01b8c1129c6298a02cc00d00262b04178805883b700340098ac105e22aac0a3805986620cdc53c805901831f1c060405980b21c840db8cb1264d051e0068d19161d041e1c68bd080ff01fc5848605020e076c583863b03e642d40a38b1083e72c1c5848b0d0f7e1ab20edc07f161200345878107161a2b940ed86df03e61c743868b1100022c2a0f9c21715c9076e10b840f0cde162c0098ac1001a2c3c0c781b714f2408c66487a3162202744cb8337247d06a635881da820f01fc5848ae5020e2c1c354840f1f7a2c2c28d858b08f2052620e800d13a22c3a083c60501a62b940838b1100fe2c2431d8825028f003458787a3132e30444a5864d13922c2c59b91ed1a76281c67240c1801a2c3c5838013158218143d18997129630448b180c080ff01fc0698ae5020e2c44009800d006a2c1c5608605161e1e8c4cb894b1822458c41280c1960e272458586c1166e34ec67489da80ff051c57290b5001a2c3c0098ac1161a00d458380d31bfe2bd42c5844f0c0a2724588880b0de205ec3d1939b168a260c4cb8a790b4e304410186330c5e30bc0f4850f155601fc97d80c1082d051e5728035160e19cc0098ac11526051c34e8b0d029206a45884147828e2b920d4c0d3020e2c34009838d0b89051e0098ac11526034c6ff8af5071a02dc4ca8b570fda1c9c5208e6b23f20c043cd81c11ce60eaa069c00d161e1ea40098ac10bb63c840d481f3017a034c1058b0904262c1c34e851b001a173457a9429132e30448b18cbb15f643dc549822315ca162c94b8b7b09de4c147178e4106220c2c62181471a0201dc1964223801a2c3c57a89c92a6a489403c4213801a2c3c57a803515ca3b74661420b8bb6399c1d34203926e342a069c0bd001a2c3c0098ac103522bd42ed89c915a61e944cb899d132a229c4ad8cb919762bec87b8fef040629e419b80d3161232cc2138c870f2e14bc33c8a11225e351a069c013158202f40068b0f15a61e944cb8c11040629e45a785db03e632ec5498f2101a6082c52e91e1272a1b02069c5db00262b040068b0f03e602f40d48af50f4a265465d820314f2265c6088b4f15561fac87b8afb19723c84069873f0f75034e3398761108a212c42a897b01a61d1c20e86c72a161b02101c5db00262b040068b0f03522bd456987a5132a32ec5498afb197226744ad942904064d8452e8a410417003458785db00262b040f980bd03522bd43d28cbb0ce61fac87b8afb0fde26744798827132e30443b08f210c0a010c7d08b9d108a212c20e888112f6542c7798747160e0e4c69d420395a600345878fef13922c246598e3d084e321c3cb852f018619e40e08a11061e0c5452e41f3961a176c6c483a683df1e3430e878e8353004c36294290bb61fac3f7838d15561f1c5858739161207ac515831082c3146c3548792823b14bc45040138026080c58640939482003458789c915ca08fc3d28d09132e14a41118bd91822151478681a88027024c0068b0f002629e430289c9100e047436f877303de2c440b085a703e618d428a81691d361c848ec87a316162c1c70d8e9d1afe2c244cb800f26ca491c66e82d10a6a2d020f9c5db19a6024a0f7c7730eea201c38b8c4d06b217440b583c70c6a0a3c0a684f31c5d058608e86df001a33f4587411d83de169c0b08b11023a2b4c3be851b100e004c53c80b7132e2f6460888a7155607cc97982b50fa21e5435487c70d8107ce572800d161e297428d8a41005208fc6cf85450f3647241f28da70b0a120c0cd86a9160d07be0068b0f0f4607bc584811d15a6146c403816116221df452e8093041607cc45c91b102d2180a0f9ca41002629e411f81f284170474569851b100e024c3938585182a18ba0f9c00d161e2b944cf8861132a32e44ce895b132e229c0098a7901261c9c4e48af52392372c6cd8d1d0b6616d40638c6d053d07be08e8ad30a36201c049872723b205a460a863482c3201c0f7800d161e0474569877d14ba146c40385a70b9616fc57282b50f2a1aa458387a7002629e40cd800d161e265c50b8d9f148104760b0811d16222c1c40381ef002629e40068b0f0b4e172c5728a4107ea331a0f7c20b0fcd04760068b0f160e024c39386050f461fac4ce895b03de2c243a4811c83df1fb409c863b1bbe4924141881c82c3058405e41c9856e07ba0b0c8251616201c0498727001a2c3c0098a79072218144e4816116121a4c2a1812d02d21fac3d185db132e267c60888611fe22aac3a186350f2a169c15b82b519fa1f5452e92f30dda0cfc5728a1f10d2059481b8a4082e70b0c86d4161801a2c3c3d1864301261c9c302899d12b632bca088675084a1fac3f680f9827209dc40e4093874e)) (q (ReplayFast.packedGroup 6 0x2fdc1e080dd2551032654980af03c629740e087fd0232063c1ab8313002602dc4ce882703fe0a4c2a640c1961202bc0e08209016d02be5498313264a2aaa050c94b001a2c3c4e4863d13b60fa440882cb14822284062808d189501f61c78b0a80372c1c58586c113b500663d28997114e3044516819b142649fc5bf939e802702f40068b0f00262b0400c801b14f21e8c4cb8c11028d01663d189a11056265c4538051066a3ce40568d770f360b141638be71a120fd41f3810f10220e8443b82a1034101561fa827d29be2f9c66880a500aa16e200dc00d161e01640098ac10036297400c87a3132e304429990b5162208141d8401b95561f0c03e8b0900322c440d68013003201f4584801b15a61ac49868315020d006e00c8b1105d601f458480c100262b0402c800d161e006458887a3132e3044064807d161226744c180af003606d44cf886113921da45f787d3066253bc1768a93013a028452040c98b6a0cec3ec40c18e5e0062057c4fb0e621d9a050c153019203b203ec0a1001a2c3c0098ac10032016429980d313922d3456987a1132e2674608898300fa2c4400d80af160e06d46f086992a2a131420986df266a2bac6fb8727025a1da43b3922509f62fba057c019001a2c3c02c80e30f4101f605080d3169a2b4c03e8b0700b200640068b0f0f42265c4a580e880fb00640098761036a378434c866b1116131420a93350f861682015c13502723cea00ccb0d0026003403e8a93158218145878825161602842ad87a3133a256c00c8ad304762c24321920322aa399c1418373103900660158a5d001a2c3c05e87a3133a23cc050855b104a2c2c586801300b22b0400c8c550e7e1fac26d818708b500ae03e8a93001a2c3c05e87a3132e2c340098ac100b2229c050802b160e1aac5208123241a33e453c40a1904a2c2c05e801300b22b044e48af5016e265c4ca8c110c362bec58d8339200501be1198f2a80572c3405e8013001a01f45498b0f00b22b0430289c90f4a265c4ce899517b23044413895b244a02842ad8527130e458c2b3861b15f62e94037822316361fbc3f68b0904f22c2c26f826d23c22974799802a80df2bec58a402b801a2c3c52e80bd00262c3402c87a5132e2f640508527130e156c5608c11244a265465c899d104e252c0608605139219cc01591630c36088c87b8f5100de09b2050c00d161e2c3403e8a93017a01643d2899d11e618144e48af5003629040758b0904762b4c1fa80af0f2e18f45f38b0b0142478454f916714b902be0068b0f00fa2a4c5868af501d62c2411d8ad3017a004c560805900361e944cb8c11244a252c060864d0c0a361c68980f5015e47840c98a5c81d72bd405e80131582016400d807d1526003458787a5132e3044912894b018229e429980d30c7603ac20e812115a6361c689818f015e064c52e857d062a47ca090c63b001a2c3c52080bd00262b0402c801b161a1e944cb8c11244a267c430899d12b6272422791630ace0a0c901812081d718ec0068b0f148202f40098ac100b2006c58687a5132e3044912899f10c226744ad80c1139238b43f880eb22c6159c1418121974a210400c87ef130a33ba075c00d161e1e944cb894b1b0e344c0bb80ae8183004c56080bd066e0034587805913921e9468d8e9d132e16d42d986fd1296229c509919b18ca2b1c5a082c718a6140c5f3407f9b0645742a084af07de284c40c82c71e7101f605e801315820dbc0068b0f00b21e944d0882b132a2d5c4cb8c110a6618144e492250fda32ec61c807d067201fc2ad8e39167a088c1368279224501fe0098ac1001a2c3c02c8533161a1e944cb8c11134220ac1b7922500fa0ce461c8cbb0c0a272400c801b1426287c497889b0bd6018c3af407d873a1f4c1cd87d523de0c5c03e4059816e26740758761155604840098605158201fc569805901d6056415080c10ce6209c4d0882b145e04cc1b989831de213ec42288811de6061e0218a40826743943f78c39073e04cc420884510ce220410840c181d62c2439780b7133a1fac4ad87ed01d62c24397815900fe2b4c0098ac106e60dc40608605130623cc77884fb0a022d4c40e88df084e372c1fe8fbb1481056603f8ad3001a2c3c0758ae501822c1c02c8a9300262b0452e815914f233e452683150d3202ec58487a917a226741b883731556256c0c393af15ea15fc9384159955605641d141878e5e30bc2138cad0cf6191c6a34159801a2c3c07587a3132e30440098ac1028f185c55540eb9482004c5608b0d01822c1c02c8a93028e297467d8a79001a2c3c55587c316220cdc03f8ad30c0a27243d28d1b1d3a265c4ce89a103b612cc45388f310560dc41b98159124a298c2db8841247609344948c5505ba23840758e9282b30cdc028815922ae3a1c92b82c5113621e40d0414780262b040068b0f00fe2b4c52087a9132e267c6088861216a2c440a3833b0fbe1f520a3c00d161e01fc56987a3133a23cc4cb8c110182004c56086051392051c3ea87d10672290402181631072015c4708907229a3a4a0b1c4ad09622ef20a3c00d161e01fc56987a3132e30440098ac10c0a27240a387d30672337464084af177a29020a3c7a3134220ac4ce88270f9e12cc0ed8a630b6e0dcc91d829b049a24b475a886f02c5030655580bd0c9a030202cc0590ec2) (ReplayFast.packedGroup 6 0x28458487a5132e304400d8a79104a3a444e48b0b037e3fc402b8907107a227c41c8881008e2c3450f8aab133e250c4ca8cb9133a209c4a58391054e02dc09680650bca3a2c8a187ef1526184c09a91790a1229741068ef3160e1154349856913f62bd205bc0bd0bc628a2049c5e508861faa023d0b5162200340098b0f0f4a265c6088b05202a02845848013008e2c142f290b51622006c53c800d161e1e944cb8c1121f630647488aab133a209c4c189c9143e28a439b9213202e1fb4549827722f229745208ed900323ccc3038b0715a600d40494047a16a2c4400d8a79001a004c58780a116121e944cb8c1121f62c147488aab133e250c4ce882713921fac87b80b71d16450c1008a931f6e184c64f952d22f220e43b28ad314ba20cc44080351de62c1c00c8046816f003400990b516222c3c3d290f7003629e44cb8c1121f62c14748899f1286272405b84fd143e16bc30740b780262c1460c812680eb2aac00990b500ea04b42ed8b11003629e458289c90f8e2c2c05b80bd932e304441b87ea80eb176c00985ff099601d458380a11612003400990b516222c3c00d8a79160a272405b87ef0fd6265c13d894b182228b47258e91155620f450f897914523a2c549917914ba290410680190e8d01d600985ff09e602f40508b09088e132c03a90b50bb600345888b0f160a2724994950b291a50d45698b0d016e070434c89991b5a265c4ce87ef0fd6297408781310b5e3044413827b04aa275a05ec0130bf5028605e8aab00262c1405b8c1b133a256c1c884ff0bca02843e38b0b22aa2814057c27718ed02860098b0509fe179405b8c1b003629e44cb8c111d2227240388a290f8e2c2c0df8ff1143d01c61ba920080bb093c45e890112d20d040298111021a1bfc2a283f511d5006e1d3800d161e004c36382cf07222c144e4801b160e1e844cb894b182242d45888b371a7647b404c807d0b622f7200dc0a11526004c00d8af50d8e0b3c1c88b051d8202bc5888d6b00e2105467d805c815f006c0098b051d822bd405b8995197235bc70887eb161a2c24393869312ba1a1c8e4841d0ac502860508bcf1555028605b899516ae0bc400d8a5d01422b4c73580c10f36472417f80350cfd028652e80b7132a028405780c1802602dc4ca8cb900362c1457a8a411d823642057c01b15ea27243cd852d0a5e205400980b7133e21844ca8b57133a23cc1788af5160a29047358b69008641f47ca8f93145102865ab82f100360b240e28e6b05fd0266377824b1d39025e8768cfd1d3a16c41258c2880fb16bc3768cfc8037004c85a8b110d8e006c569809905e2028404b82cf07222c1474580af01821f2c03e869319ae0d1c0cf8bcf0bb61a3406c857d21060cba060c391059e026485a8b11015e02dc4ce895b01422c244db8dfd14b902be0098b05016e265c60881bf12961b1c4e48b07166e34ec8f685b104962f7203ec00d002602dc4cb894b18822c3c3638b051392399c71d807d0fd62c2466a8b470e4e3a74125950b23da2c1a00dc0a10d8e004c0068b0f015e1ea418f8997129630444db801b16220d5c3fe8cd902de2fb200dc7cd0026006a057c00d161e1b1c00980af0f52265c4a58c11216a2c4400dc01b166e0f942d38fe92a5902be05e800d161e02643d4899d12b6028452e80970f9a042c0068b0f05e21ea44cb8c110d52004ca85803506421d3c3469193237254b43ac8aab01b227dc0cf832e814342d458682cf07222c44363815c812f1b1c1678391216a2c4404b815d1619025e85a8b11001a2c3c0098b05018202dc4cb8c11037e26744ad894b0d8e025c20e8099139235c4584843f0ea24b6c5698b071ebe2cdc05793eb23da16c418f824b14ba284c0c980a0818310740068b0f018210fc4e88b08818303040a48b0881832b4c04b84471c4203040698a5d063e0322069c17500262c140068b0f083a026436389c90f52265c4ce88f31482010c7dd845b07ca14142548b0d216a2c440fc80d3160e3d7c23181990142284a069c1af225903260068b0f0d8e032458380af0c7a0d5c173818f0356361c36d8d7f15ca1ff436f9374819306bc3bb82e7194e4cca060c44515a61b1c0608a5d001a2c3c20e84450f52267441388f301924b3c1c88a410086116c069809b02021f2a069ca41001a2c3c5888013160a1ea44cf886118820b3c4e4809d00ee338ca96860b063503269678013160a0d5c0648a4100863eec22d8505161a1ff406990e917a601dc58383f515c9034e0c782e31d6a026c149814502760f1a064c357259e004c0068cdf05ce01dc0c784c114823ad40a681412039030618f9517160e02bc31e80c8815f00345878b110f4a265c1d78b06812f10740068b0f015e111c2228685087e1a0c56980971e6a030452e831f03ba4c34583863d0f42265c06483af162103260068b0f06ae337c1738077031e361c57240c195a607040068b0f013204b40098b0507221ea44cb899d132a258c41388f316ae2904799804301820a4c22d826f052e39dc13484f7161a1e648ef86ce812f2b4c0e081e1050a079c1458a5d012e2aaa060d3491e66010c122845b09f2141420c4097801a2c3c1a3832f012e0bb40c79349148102be0e0841d161219f44ad817a813302bc3638a930132004c06081e303d61f2c08c835701924d145868d5f0626))))) (q (q (q (ReplayFast.packedGroup 6 0x2dcc179436f9a860dba0dec1bd2055009e0138023004a476c4dd4141828226ea1c0cc2b138d0dfe4b1894b1a6e285415840a5933a260c4cb896301490df64a58bd911424ec432e436f9af2284a1b6caed0c7a2ba21b5c585087e0d721b2c5850d2e27aa073d0e301cd0d8624e817a815f04e4057435f883a0d76115857285170a2c1ae87550d890d761458913188d0a2e21f8fb505150d5e1cf923707390d4e1368352868f18ec8c28527145e30bc4208845068e255c4bf8dcb008e21d448688a51e720d5a1a3ca291182211431d8527129602cc45080d3008e0fbc1ed8657094e12220c0c18103a90a2e3628b4c82431bcc37a83d505161e6c6cf40a598ca0d1a015c3ef058e011c0ed88450056438203fc7a1132e252c453833317b2149c39b873518ca2bec0168845108201fc05680a502410d6e4a58bd911424ec45cb435987ea149c6178b9310820d5e6398c1c86a7039c3b64351955203462f480d11bc90d363cc82c30592281c647410b82161d1a1a3cd89205e1cac8fd8139068d031604f80c501d9011e16280468693434c53f4347810a2e121a2cbc30cbd06960d2805e8643179c190404b83d2012a039c0731a590d0e20094a886831a5c21f89b48427084c17c933b056a1c1c31483ca866b3c743828edb06390cb62d685a90686207c45f41d183a2074c322881883a7074433b867503a6319a195d2130fd62d4c3f642a3913624c415180630653019c2f5402d8e6e00b2193d2131d1600b43f543258c3638e45144321884615a218fc50506361e843998737168a265c2d885af1822303412387d286371e845e08d56862f08a413543118e561da2187c99d1306265c4b1894b0a66113c39587ed1b12176c09c8dff279218f4370865705622e148fd8df504e634e2186c211226d0c2e40c890485ef4cc417b4309836615fc85988210a6215cc96e844b0a2618c207dc23102f603ec235800c860b08c40ae4303a3b2458495c8e2f0a264d043c743018d2627ea17ec2b505f3084c111805e85ef45ac71742ef82d24762176d157007e40b20e4c80703910bae349854285d3144c116863485cf0dd442042dd8a36376a16ac0fb02f50aee1f08fbe855b08ac2bb42a98d260d7433442a7846600340bd4177936a4f5406e81ac82eb176c11981770c1e476427b8174851300741448cea854b0adca4f42a18d56389214fc40d08064cec3118cc4839f47640ba935c8183190c50281d1085a073c060408584e6021214dc4090cd10a5ea0192048523145c455428f8bb605ba145c0ab1e72369c8bb8a130caa2b1c2a0428982ee1d4495c428783a22f2a10bc5ad180d08161028a4e824f2c0c0938cc315e506ce0d982170e2a2592142c69d0e3109be3d0899717b21344871881c84db1da4256876c84d723dc154420b8d26082a134c79905ed097e2ef851e807b1e6401e40018dc60002006d4d9001903fe07f800c848b1254006423f8b86003207dc0fb001908d6248800c846717e400642318be20032116c5ef001908ae2f6800c8447170400642138b7a0032108c5bb0019065e246800c803b007422289b481b3036449240218042065a004c00911dd082e3818286824346841f640598242002a027c04f00b101ae0358efa841314ac25a42059166049a0ffd509001507e6a4e812683e7162c46641eb8d5653aa040c0230101079e5dc857083b7009c62940398d3a00e20e2c6a513d906b61898cfe83171d3c0c541a18d2e11f20a0ccab0281067e1ee9318833347648b041878f4236b44cc8997133e16c42d78c11128643ec87b914314a505ee2d2800c82ef17dc00641758f1e1e2c157812c80db01b4105416f80da13020aec06d0b2d05660368af0829b01b4237414980da3aba0a3c06d16bd05160369326828701b4195414180da277209dc06d0b2904ce0368328826301b4404412d80da2032093c06d1675048e036859882432ac47168aae823b038c005411980da2cec59a8b2716722bcc7119198821b386c3d1899712c61b3c5328b21219a2a02085c84b12f5041e5518a6f1572346c00540b981720f22080d101001903d6161925121f208b40e28cb481d7131c2a34085810a0892074c5c70019038e3e4800c81b3008c01282dc8017002c55b40a1912223e41128a150da1006e18692532395004e50f91ea801b0e9c0508a79216a2c4400d8ac1001a2c3c0098b05139202de19b8d1b0f4a3a742d885af18821bbc5c18a1f10c60dc405b40d396860b1c08e40c183aa05fc0048d268143006c5608013160a29040af800d161e272443180a106e242d458887a5132e267c4d08c411822250c4158c57002e210406080c99c763edc50940a180262c1400d8ac110c629043f787ed187203240508b108193006c5608013160a057c0068b0f13921e9461f8143133e268419c894310560e7c13780c1974248e423340a180362b040098b0502be003458782cf0f9a1e944cf89a110c2250c415839f073a09bc26f8247113222f4480834500a6044408a86150eca142467182a480eb1e5c3298be680cb52c41fc4047858e206200dd0b516222094585801b14f200340098b0f01422c2403a87a5132e2aac4ca8b571296011c58680650e8243dc0b987ed1d862a4c1b4917914ba0834583869313f633ac06e8e410202026c2bb84c10a963be2032c013160a003485a8b11161e) (q (ReplayFast.packedGroup 6 0x18e473486c48333161493081988373234c3d3899d12b6265c63288a717b2252c31d80ab13be2d0462f8541058e0fbc023881512da21fc473954b18de1fc40c090cd1b2e093c380419991a61e9c4ce895b06be23c20c5c18b007b1e844cb894b192a1e844cb8c11145a2f641078c6501461e5c3cc863b130e434401e8a4681471e844cb8c11145a252c10780a314262b1c5a082c703b64fd45e2418b91a6277c52793e9165e2c0c055863b0f4e2d046cd8997133a26544cf82c5058e2f644ad8cb910c2536c216920b07de316c023881510d6211441892030092411c07941898f42265c4a5921b11422d2c1a64159803e05620b3c8070efa0adc35b86df1d361c9c3a5816712cd0566930815882f33e4c3f7415991a629f453f8a870f4226744ad9249132e003c60889fd13761b0448a8b372a7a1f4c3f687eb179216d41258b168237066c3d18997129630444538c65145a3c340088a1b1426076c08d41058f4a265465c846100f1007e00f811c81af0b0c60888a7225622847ea91770a52324a00fc01f029d02663e38aae803f4984469809901ae007c4e78b271642291454b86c10f4a3a744cb8995067a0cfc60888a712c62d5c59b8fd51caa03840b9883d14262df444a87eb0312076200fc09901ae007c0ac86c102821e9474e8997067e252c5ec822b169a04141ce415991a618144ef8aa1166a293c055822b169a2b8411787a48133007c53a87a5132e252c807809906d629ca06bc8d3003e181406b8159138a2ba457981658f4a265c61b834f15d9056611d815923c21e9c4cb87c7155e313c52a8a37154a285c5ef4159847611b407786c102b2292414a8a3a82b31b043d28e9d132e0cf419f894b17b230441ce8fd5166e2ee401ec03d142503be469856c81af234c00f823b0ab619cc3028761150e29f453a8a3314e60fd43d08997133a252c5ec88f3277602648f0874914a205e45de9165083a133c48086911f6a35f4472903f08660f3406d409991a629f454386c101ae344a00fc11d0ce6007c930809901de053e7268aa681df03bc3608e9d02821e9419e833f132e304459b85b31426053c5228af9152e149c066805a829f00f45248a3f2a0628d201ec7a5132e229c5ec80ab22ee2b1c2a0803d031503be4698aa129564fa41618b408133234c54389bb14fa035c5408a75146629dc077814f14da1b040668b3d16960e4474e87a52642364c4cb82cb0592252c4b18bdd1a26090c26a86d2803f181404c811d24c2007a015cb831545007e469814f003e2af4579833702b1007e3d289971822056c5ec801f145a1b045a78a39157e2b2461385270c7a062a00fc8d30f4a265c608815b1772268441589951972229c5ec8b032956293c9f48acd003e536c30d88a1015602cc8ae83f7005616e41b890e082b7234c5628b270d822d3a0a7c8d30f4a2ee44ca899718222a1c5388a7d150229d453b80c7a2c62bec30d8b1a8133026408e40a9900e0adc18c83ab0331026646983910c0a1d8404c91e10e9202a467887a1132e26744a58c11114e209c5dc814f018e2ba452c8a3d298e2b3c516801100860bb2063c8d319e21e844cf88611772265465c8997114e2f64107815b14c2291457c8ad70156309c29384611f4a0f9c063415b91a633c410787a11772265465c899d104e265c6088bd9076a056c516898715a2066c509846118623d44420414f91a61e844ce88f3132e30445ec894b19e229f453a8a3314ee29cc52881792776010c13a83f5083a107c104869116ba41a2054c749100e1a7428d864f16f641b495c878b08ba10e40f485931d3603dc01d81690462053a04cc8d307221814054804d037233c404c8a010f42265c4a5816515d229641068aec82cb1b043d0899712961ffc4cf8861132a32e45ec8e9d067e0cf41ce85b3020a287c5308a4515f22b5c43480ab0a4e482c0b28ce283730adc34f8cf68153234c1c881c5013202a45748a5915da0db49f78af28153234c0e280a9166a2c8453281b90d8243343cc803081530714054846d11a618f48668a6b0ef61e9474e8997067a0df4518818b96822d2c16282c703b502a628d869d100e1b7c0c594af0f2a38bc15a823102d20be40ae409991a62a1c53e8a8114ea29dc07786c111a62a1c51989bb16962cf474e846301322f72048c0a901210aa615485231bb10ede8158104876b1dec0cd8a168763178c39f87ea875705a41c183c8874f338479b816e845f265c4a58bd9114e350c6bc8df3045e34121d1c58b09050e8620480fe873f1e8c4cb896314be299439582b123321b8460c831b1715033e2938e8b019d02964cb894b0dc235e4052439d96422b6c0dc912487372abc5538d1315490e5e352806a871f2a7c32b424184ee3cca0bcca3314a2456c53941258e5647d469b82b1205e36245c2817904e6090446d40ef94ea149c53b40c78086338c0778165018e04921c6c3630afe37fc681438996462de4598436f862a545a15ec74925b506f60de863b0f4a26744ad899712960a0c63282d3108a2a2c023819d05790b4e31d87a5132e306c6328b4115de28a2004c0090326361a082c94b06de35e45ec863d18ca2b1c45082c703b6150416993c4811f14ac294899d12b6265c4a58a1316ba23945638b97001100ce43188a1020a023c309815f00650e1e87b8cb90a4e0e162308c7685e7) (ReplayFast.packedGroup 6 0x454c0238c3481071a7428d83a280ff1374085407591720bbc35b40558a361a74103404f822a1964503824b14c5011634e858b297600a48ec80391c9e00861578e2e803f047400f802111a6038c0ff4021829e00840228a7d0f46265c608809902b5011600f80210c0a011446992c90f46265c4ce8c411296256c64a804f00aa4e6c1324055982228b45658b2b001e18ec1418bd4809f234c96487a3132e252c64a899d12b63c8c59c8b2f01ae1fac3f680a50c76480c1418373068e2072022d36f00ea234c010936f0ce6007c4ef8b39159a1e8c4cb89951296229c6328b57066628bc0228aa128720b0c6b180e118723ce442080691426220c81381d6808b234c00f802116722b343d180a5166a265c4a588a7066626744798bd913be1814022807f05162b84027805480ff234c3d18995145e26744c1899717b2277c581807f0c362bec1ac87eb2142212c13786be808b234c00f80210f46265c5668b39114e2f644ef8121149d008646983910c0a007c01080a30232039c4e78b2715ae2c8c58f87a1010632241078997133a267c60888f312b6218487d90f30fda20e402b883d103e287c09c88331272231c436821502360de45a48b5313f2074422d87e3018a011208dc7ed0272019c13b867b084e17aa073c0a30042007c073411991a6007c05180210722181422787a301ce265c4ce8995139e2c9c5918b1f1822260c4ad8f0d21f643cc0418bd1143e1fac09c88c302220de45a48b53064a19ec3b681cd05450446033901706a5039e1c8807501af234c3d18997129632544ce895b1e462cbc5aa87ed298a1fac31d92490272136c1798c768147028c23640cfa4c21b02051c01f0146008403a88d324c20462051c8d30042007c0518b271646035c54b93ff02ca1e8c4698b27139e265c4ca8c1121f643cc9098a1f064a033a06bc8d316462c9c4e7844f0c0a1e944cb8c111e1a43ec557917914c202cc067c36b15f102ce3d2899d1306265c5ec89950a4e186c0738ed90209028e01087a5132e258c4a5807511a6007c59c8125204102063d189952426265c60887d3133a260c068861b020a210412389012429008653e801f15061e8c4cb894b12c60494808401f823a053c469801f0102007c01080a301de01d63d2899717b2229c6088a2d00ea252c013819880eb1e6403a40a391a62a1c4dd8a7b14e616ac3d2927307ea486c4cb899d132a267c10086c10dfa1bec68c87970f3614ac2948bd912b62d5c4a18d870a8a3d240888b15143e2d7453f8a2914a2436c8f08a6c8043053c469801f0042020659393c70f4a2abc4cb8c1100671f1c59b4021803e02043d28997114e30445ec818b004202cc46987a5132e229c5ec89df165e2c74566920310c606f2010c01f01021e944cb88a718222f640c58021276e28b436090d30702033c3d2899717b2434c1c0879903310086469801f01021e944cf8861132e229c5ec818b089e277c58e8acd006600840fa8bdb149d00ce4698b1d0f4a267c4a1899717b2265422787610f321e6c1618ec7049e234c58e8cb927ba2c0c94a90f70c3600ca040c01f0316113c04087610f4a265c5ec8c11114e028c059ca2d01662edc067c075033102ce3d289970f321e6c0ac40a391a61e944cf8943133a256c4cb88a71296277c5978b1d0c76319492480a305a6228498e85e5228608045638fb70b5a284a051c8d3163a306c1c8879b058608240ed86c70ab606e4527408191a6007c0c587a5132e2f6460888a704fa2edc04080a302ca28b403a88a10166434caac8b3725c215d429b80d680eb1e5c32080748167234c6089321126a02b69308b368147234c1c8827d0102007c3d28997114e2edc4cf8943132a2d5c339818b089e2c7405190d32ab252ac5278aa1261e2284832817321f206540ce8aef14520cb47a440a391a62c743d289951972265c9ee93e916064a5409390f701662284067861b08c20f640f384308103007c3d28997114e2edc0c5844f0042020486986c1023608ba040c7a5132e304451688a717b2319405183b500eb18fc4c3808100ea0b6a010c8d30f4a265c4538bb7133a209c5ec8b1d14d64e94632803105ae14e46d38a17143602b431f8ec716fe0084123808084fb007c1c8818b03b6093e8698208845f49cc52f420991a61e6c3cc87a5132e229c5ec894b004e056458e83b71669076e46987a5132e0b0c3cd8799132a05649ee8b030fde186c1c3418b91a62a1c4dd8a7b14fa49cc2d587a504021b0437e8997133a267c608895b12861f547a4818b06760e5458a834914ed062e4698a870b56267c4a18f49132e30443ea899d12b62f6453e86e70d8208043b0825f14ee434c53f92491082017200fc01f0239059619f85b5015a23520acc94b17b2304463288a1145a3c3416381db0a06150200fc01f14ea2ba44698af3138a18140b24053867e3e3c68c401f803e11b201ec18f2419007e3b08605003e056401e820900a61e8431d8997129632540c5405393a62b641fa87a100a6265c3cb86410c7e252c5ec8c1129ea4eec51680808413234c302876113be2b847118b2f0c76014e3d08d87132e26740cd8195033a252c5ec835b11e61e6c13e8ac700a620bc4808b9b22520454832804483b31c9ca1541998f4e265c0c5cc65014500f62278159003e18140c5803d033107162c2851b02e2))) (q (ReplayFast.packedGroup 6 0x49244ef925f11e21fac3f68fff0272034c40e40198b161a7428d804501064bcc131825d0f2647640b485f2802311b400f936f004e0214008801903ea14cc9cd86f1168a1e8c4cb899d132a252c608898316ae32e43ff90fb0fa60cfc03280871c960c7c41e8a1f154a2aec44f917904d62a343b78607064d021e87d86f1273607d45568ac3190245e482d876f152a1cdc39a826b01c208a2032c6f10fa60cfc87d939b03ea14cc22786a5072e0194725883d1072287c509889f11c209ac722876f0ed206543038727005a1fbc1938c69026a2a4460b856480cb1bc40278c8115ee1e5c82d876f185e118439b8316803349843028011010a009c3b0936f003e14cc00c89cf1e82234c3b094050f4633f485089970956304487d8cdd288100664698761280a07d49cd8b450f46265c4ce8995129630444c18b570ffe43eca20804f19ba30dc3cc84ab1592416c3b780650e6e1cd413590fd045100462368097010e4dbc01380850f46265c60890fb1296007c299939b0de22d1400891a10fa6337419f8839143e238404c8093063e0c6c00c802d0bca061a04cc7a3132e252c6088011003e14cc2278e450f8e4aba04bc8d3010e4dbc01380850f46265c60890fb133a260c4a58761003e14cca0294cf166e1ffc74885af1072015c47088ff012e2c84187859c812f1e8c60c899718223a4487d899f12862674413894b073e0dfc0cd8f511c8a289428285e51b5d021e042802726de181493088d30f46265c60890fb12961d8400f8533280a510459b87ff067e337464084af214234d47a04085804e1e8c4cb894b12c649844698b270ec22cd44d5816d05623624817827309ae0b3409c844c80eb2aa48bc8a9080cb2acc8bc8a9a804f009c03280ee80571e940a08c4100550196071823724c21b0474e4041842218c408b817b24c213a470c854e804f11b4013936f01de0eb4020801f0d3e0adc03289e9018a099c3d2801f0ab64ddc34f8533132e26544a58c11114e2d5c5168e4b1d2228741618e8b02e62edc50988410bc61fac3938aeb1bda021c5bf88a1290621c2032d37700820e4400f85330f4a05044cb8995133e30445ab8cb9128628b406787d3067e01947258a1300ea02145488097151901d63d289971822033c3e9833f26ee0504509899f128621844ca8cb916ae07d41c8844f130a01d4042ce8b02e6294c42085e30fd6137485182e080eb4df451a87ef21ee3e4c451406580821e944cb8c11019e1f4c3e88a2d132a2d5c4b1894b26ee050400f8533152a2bdc66e80e1094a12bc9bb8a950586290c5b480651fc5010602083ac80cb18f45c0865d0da61cfc0ca80848083010400f82110d3e4ddc40380a500ca08ac1b1857f01ae4a14156862f210614641b04065842201d415b869f0c0a0e4433985330f4633f44cb8995129630445ab91a1145a1f4c61b8331009e33743cb8799095e0d140c782a50382078404c806502e6287204cca9115fa0bec3a48369129d01963d18997129646844ca8cb916ae11846188b8f145231dc8ba838e8083234c00f821116721a7c9bb80751542028c36f87a3132e26544a588a716ae32e40b980e1008208ac2bf80d7250a15dc8589191013101064698ae115420b0c34f89df03ea19cc58180410382493415281d7031e21fc441915305b6205403485e71f15010646994c2804f11b4469936f004e2ce453387a3132e252c10681de804f01049b7802700ca007c3d289971822033c3e885a7114e039c1a28d7f07ca1e6494940e781c64aba049d4271c890196469801f26de29ac9d2806503f24984a55406591a61e8c4ce8827132e229c4a589df0722498459a86e9186a0194570915311a6277c1c88047113a293c0218eb5049240b2032c69d00d5009e020839126de19cc00f85330f4a265c4ce899f1296304445388271286039c51680cf0fa21f4c08a8065004e004466e8a13107a025c4b9889f14b6066c106902d1ea2024c0218a528023392c0088a5e812f1e944cb8c110fa61f4408a8a2d132a32e45ab88a71296337450988390bbe3fbc02380970cb2055416d40979ad630cc13d8195182e025c23088a280cb1e944cb8c110fa61f4408a8a2d114e252c013806514b6066c0088d2b1c8901963d2899718221f4c3e88115145a267c4a1899519722d5c4a58065068a3c9432b819505a2297c3cb863f1c9630cc6b58461185209ec4514065822a12bc66e88390bbe23845c8806481cf234c02087a5132a32e44cb88a726de19cc9d28b0327ba1fac87b87ef01ce07e43cb863d08c230c408540e791a6277c1c89261166a1ba439f8c350f360b0c1c24041a6de01041d64099a0c21562020c01f042214cc02287a3132e304402080cf0fa21e8c4cb8c11145a252c45380270c0a026474e8cdd07e6498469a40998f46265c61b81008083234c3d189971296229c013899f10c226744138211008a0e4453593a515c2454c04c8a4f040a3ad493f8041249a3c9492d881907e6091c41c40419d6a09240b180408133234c04c8a4f1b2e010c2e940d78d3e4a143a48f1d235a37b49ae86c5259e15da062c6df066a1b02052c69f0dbe1b043a492d48147234c15b869f100e4b543ca91d90e862ae204cc8d3014e293a041c8070d3a011428d8f8725e501064698b39114e252c600883d107218f444f865b205a0f94020808315c2) (q (ReplayFast.packedGroup 6 0x4c93080210f46265c4ce808318222a9c4d4895b1e1a26fc5588ab32406138a010d261003e001c11587a3046e001c2c280050d52265c4d4857704721b7c33482a10b42100c06d401f94de2f5c0028007003e49841c8801300421e8c041c99d12b62ac452a80fd156500860038807000a0adc04186df0e4205ac01087a481070adc00286ab000e201c8e985d7051a01343d28221043a265c18c818f114e2a9ca598da7146d007e403822b02e2007c1118720803f201c115817105fa0b72009c11d01c6004c0038005036614cc302864d0ec2020c3d18a6f17ae53dc363899715462ac400f8aa88107004c0038211000a15fc859822b013a0c24a5994bf01060234150809714fe29445ac8a6c812f2f5c11b94b316ed0236390811f25bd020e108857f0a6208ac85994dd0aed004e0718013001500c63d1926129ed004e0038013000a06cc93087a501c653da010c23912cd00363818020800f0474077800701c600c4537400784ce03bc071800d011a0e4400280070d2629bc5538459137e1e949398097133e021436f80831286034c18080dd02dd00360718005000e023404b87a5133e250c4ca8cb9133a209c4cb8c11006a0e44349876114aa29bc4df8aa51d22020c55981bf1fe2287c44d800d29e62aa43a680bd0fde43dc0e09143026a401c74a8612801b1a4c1808307051203741198e410aee3be4006854b0135025e6a0890b1e5d0236003800524c2038c3d28a6f137e2884041ca8900a62aca003c11d000e020c0718aad0f4a265c6088aa729a22f5a038c7a5132a32e4230899718223c34453807129fa0aac03c408381c6020c5564085954e2f5c12f8aa88107001c9308a6f072211645eb89bf15622acc3d28201133a014c05e895b0bc602ba003c0070239014e4cb8c111d22014a003c00701c62f5c11b8aa3137e2ac455687a31a32265c4ce85b11352256c90184e31a49001e003839101c600ca029cff1037e039c509403394aa2ac43d1899d12b603f46924007a6de03bc00380e300632a8c4df8aad016e3492003c00714f600c453b80851ad500c60038a7f14f63fe40188a6d006629cc3d08997133a258c4ad8c1b00e23a2c034884b112a23fc9308a81122a190c5028d7100fa10842438d270d9a1bbc1384033822e0012018c005021a29ba003c2b7000a1aac0298033000e02643d2899d11e6399c3f580830e4e1c0c7de878f200a0f9427b8031018a115a003c05300663eb45fe8005021627c4161811917ae0ddc1ba811700621f1c3d08083012e265c4ce86430762229c4b1895b0cee2d040e980691096001c046889511fe349c16c824304e104668aa92610105042e0868bd680a7042c07192611c3e26fc5588aad15122acc11c87a10fd6306c029807d132e179460881011fe2284a08bcfed12aa1c840d4823f00bd042e071810a821b0dec18c86ab0d72493c92e87c705363a5c390834b164a3984197410b85e20e443d1899d12b62ac45568c1b1a4a02be8aa8e67015e2812083c735062d04065be92111081039e74588370fd61fb42f182e6800b038c002800a81af234c0e740d391a605d2067c8d3020d0316469883e8183234c1b340b191a607fa052c8d3292d028e46991aa8133234c9ee409791a6497a049c8d320a5021e46990b08107234c59a405191a604c2023c8d3025900ce4698b2e8063234c570402791a61c7a00fcc111a0e2d3c2598f7115f6480c51488d711b21bfc02885b680270844403857f008a08ac319862f236205ac28985250896490c2ac400588da234c008800501c65092002c0ef010600cc3d189970c76252c6088065002232544cf8943132a26744ad88a7004e007c299800f050649240498e9102fa20e441e881f142617948a18e8b109e220447488950fde399c11381350026156c02380311a4a00143e381d50d8238b495383d7085e114430940318f3600c404380b0808f007c01387a30022265c4a58c950c763044032800f133a256c141924901263a440be85e522863a2c3f781350026156c41c88e91102267c4a188a1008e025c0fa81811c5a1084aa580cf254d025e64a876101c620e402392af22a62ebc51b40139cce267c4a187610c26004c71e8fdc81271e8c4cb8533186e3f8a043c19b03222efc93f83d3102100ce0138a7b010600443d189971296325460880ef010e16c40198a6e810f29ec31d87a3132e252c6088065133a256c0be85e50fd6021653787c71229020e008821e807f1e8c4ce895b2492265c007863b1296304403289a11056020c8a18373006e00fc1ab40838c760a0c924817d00d20cec44f93d11a31019637e87d304961962013d261004e1b040088e1b0c0a007c299806519fa1e8c4cb894b182232545ca8a0719ca1f4a032c0270022007c29989d314fe2ca43d189970c0a30da022c57f06b9009e4698011165e18ec543802703ea18143d1899d12b6492493088d3165e1e8c4ce895b0506265c4ef925f166a23c43f587ed02722d24460881d0506211444089630182034a013d261004d0086403874b0f161e342898020804f009c0088605003e14cc02286c11c361e8c8668997137230dc53240458d82004453f8a8114a224543d18b550fd604344cb81cb038e252c4b192a71212236c5c0402791a600445358a870c0a1e8c4cb899d12b6009c469901e804f234c597863b0506) (ReplayFast.packedGroup 6 0x18e3d2899d11e600b451490250fd5014e3d2899718222a3c01e805280630504005860503ea1e944cb899516ae26744c188a718220e440188e4d007a3c3402980e1242601ba029c7a5132e30447868869042a24c44cf8861146a02ac076807f00c604dc61c85ea80632a2455380e1242601ec037401f80560044005839105e2106c009801f14a21e8c4cf8861133a23cc413898314660044326855b0c0a0dac5398043006233bc81285eb103a24c439b8f51038621e47ed81a2806343dc3f587ef0e6a026200fc02b00160044009841b05e2156c002860507220dac3d18997133a267c60888a712c6260c43090fb003e00945dc805300ea02ac107803d10d2020c52a807f0f8e00c48178a64810702ac14c903680ff21a43d1899f10c208543f587ef01da04d40164075800a00ac00587a3004a2ee44cb8c110026181455387c715da4f8c3718dd702523a0a029d0fb0c0a2a9452b8acf0156083c87987c71f4a284c56d9421158e1b8c6c4811129be47ec050402584560014108838d2165007e0718a36801703bc00f800500560e4400887a5132e26744cf8c411822260c4a1800b137629ec541899b14ee38ec87b825f14ea00d45398c9f2286023437c87d3048e3552005c01f000a1e944cf8861132a2d5c4cb88a7182200ac00883911772002c0128b19152a290c57b90fb0586484c0708c2f1d0e20ec514886d007a287c10a8ae70dee45cc01a87d1013a048c7eb40258f4a2ee44ca8b57132e3044008867300ea00d402990fb183202a4012899f12864df454690f71625014e00287a51772265465c8b57153a292c9eb8aff0586436c07080531d7201fc3f54075932a32e45ab89971822001404b87868017099c0158005003e00443d2899700ea0bc44cf88611772250c4ce88f3130630441c8800b0106027a054ca3b147e177c0c3409f94962b7453393d715fe010c3f790f71f2a02667c98c7680170e4401a80e30015025e0128a9104be2a3a03ac2f122f24e5403a8d6d155902169098324803f4dbc00f87a4804b484c0708098803f099c0128013133e2ee400f8943133a260c4cb8c110107038c60c90fb146e295455285051db202642f28b12804b00ac008801f000a014401a86971f5610fc393868d0fda1fac14683690bb6008c0998341017205bc09e80de804710fc34b8d7b064615f200fc1f5005600141c880110836007c53d8a8314da1e944cb899d132a2f64608898316ae3a2c60c9213108222640118a730a0a404c012402394f600147458a33150626ec01a808514ea1e6c16482cb1a96085c37c8c24803f1e9401580110836265c4ca8c11114e2d5c011801f0106038404b4099a1f63a440464097a42643ec03d8267011b30645149015143d021601a8ba31f56070439382ff0fd6030c14740838056106c50e406fa1f601ba00fc02b0022106c4cb88a70046001458c8a9d003e2ad2015c0e300562f5a012d4e904d61db2011c023004a32fa038cc810ecd01be879803d00cf00b40064063937a00f4018402b81c600aa01ed0fb21e63c3450f40318272230c498832906f100ae55880130003000469240218956428200fc05308e1005e19e87d3049a2faa009c0050759003650f8c0d06561db2005c0851559001e0b488070a3617d42c28636800b038c00580e314de2f5c00f8007001a004c3028005046e005c3d28e9d132e265462086df1822229c65c88c5137e2aa45518aa5146e2e0c7958afb06e2063c74c82d701b21e6c4958840802f08dc002803524c226fc5538aa91546005c559401f97ae001c00680050026007ca5f802a803f1a4c115836b0602208406e857f0afa1e945538445132e229c5518a37007a2e1a009cbd717c600c40108005003e0e44302864d17b230444b18aa707023c34559940915523f547f887a500ae207c5098105133e238c436806300ce1d04430821502021fb454482730152295451b8c27206e004a018cbe3000a00d4010801f137e2a945598aa90f4a26545ab8cb9006252cc5448d6900de295451b8a690642312c04f80f480df26545548e3919722d5c01a8aa5003e2acc2e788070d260adc0f5810902d628dc534924505fe0c840e081011cea33544b34031933a209c01a8aa5100e1a4c0548a550e9a07040f48ef9146e0f947999349177a0a4c0c784f71e562e243c986df02d61c9c4b3402197ae2f8c002860506d61a4c4038031154e00842ad83911822229c7ea8ff11e1a26fc552881f0f4a21b44ca899f16ae218410a8071151203840b98c7d06d201bc40381c9056e07ac0b58d0d1edd01c6054806f94aa40dc51b4031845608442bf90b3250a0ab431994dd02d649ea010c0051566007e3498d410e06425c037400d81c6003200bcb3d0f4a3a744cb899518821bbc608861b174a2e0a009cb8d07f6192436a400d8016007c018801f0026001c0068bd714de181411b8aa3156226fc5548aa7167a1e940678f711d3a265c4d08c410b6a2f541268249114e20ac00b920d05be480c081400d97ae001453788070722502455889bf15522a9c3d280711512003411c80830fda072415b877d06320da4060400d900e1aa428d8703001a19ac0b48231070634f417c8634803f29bc009801f17ae0084930823715462ac44df8aa5154e08e455980cf0f4a3a7432185b318821bbc5e4842517a90086537801f046e)))) (q (q (ReplayFast.packedGroup 6 0x4cec66286230806120c94d86690f0604ba00dc57f045600c410885310aa615cc039844a801f000c558800f0003000455a401380ee5152007c005072226dc0194009800a103c7f689a5005630f42d3878080072f5c5578ab10012000c31d87a3132e26744a58c1112b632540329249001e2aa45519409154e489457d8078801f14cc00487a30c7626744ad82832492265c4a58c1100ca32544d0882b133e2184007800315522a8c0098afb108a05f4470833b1a32044c140810f146e03cc67181fd03f6196c8a4805880132f5c5578ab10012001c001863b0f46265c4ce894b17b230444ad8c9500ca49245548a8928122a9c068806080132ac40048211000e18ec3d18997133a26544cf894b12b6218464a8283000614845548a89146e29a400d858b1172154c0a8809d22e5006e5548cb916ae2a94a518219084e41ec3f482691191005e002858b040500260128007955e001418987a3002e265a001caaf00122f5c00194bf156226fc5518a8900261e8c8fe8261132e267401b895b138205f2001caaf1562000c3d18997133a003c479895b0022252c31d8c1100ca32540168391001200842908aa7151244ac0038cfd0fa616d45ee4007800a004436f863b0c0a001c55283f51b0e28dc026801b14aa062415b813f03b20a1a00dc19322960c2c8b24007800a08ac36088070b0a146c00381c50c6e01141dd821280132f5c5578ab10022006c31d87a3133a256c1419249132e252c6088065192a267c430800f007e181417880210ab62a9c5518013174a48943f78c7d107220f40478a3702a604dc47488a101da0024045884880372abc00d8ab0808b1b7c360874b0f21006e3d18997129600fc0108045000a18ec1898521154e006c93c802901ba063c5cb8bbf154a0f942c281e51b8101163d1803f0042001431d899d12b60a0c4cb894b06260e441788521154e02bc40381f7056e2acc1d581670e9636c4552403f97ae00843d18997129632540168ab1155e18ec4cb8c11141e1bec37e899f128626744ad92490506283c556845915462e8415f402d8722008400887a3133e250c4ce895b132e30445ec852115622a9c5568459155e1d849248d4b18363464707805d04022102010c021005a1e8c4ce895b24c24732010c021006315fc10885530062153a016c02d17ad00f600281b1034e4bcc0d2402d83ea00b2018c22b10420d749fd817b24c238640cb82ba805b00842bf82110a9e08ac29080131546201c66d804523621492010cbd700420092015c23f20e5009655889bf15122ab4557863b0f46265c4ce894b1822256c03282831d162c542d880ac80432f5c01087a3132e31044ce895b133e250c4a58c9518222ac45568aaf146e492400791631836218c0af8ba110820322010c0330f46265c0028315155e005e1d78d248027148455889bf155e1d8401f4011859e0016002811c801728bc0824005a6de03bc071800b066e00143d189971352003655a86e31a49002e06a811d01de00340158011002600140058605002e26ec5418a77146629443d48997133a2f646088983104e007c53980350d2e29d413a80b31fb6332c12a401f8f52267c430899d104e265c608801f008600842e987d5021e1f7200bc02b00161814009800d01c6005a010cc2f008601d40108a1f0049005e55480170f4a267c4308bb9132e30440028ab51552295451b8aa521f630bc021802100ea009450f833f014e1c8c3ea4025933a209c0168a290fda405c12040218f4a267c43085e902f1005e0028ab514aa1e8c4cb8c1121f626fc008844f006a2a9c10780b2801b004c0068005150629dc51987a9132a30bc4cf886119722d5c4cb896318222f644dd802b00221a640fa800b0c0a19cc1c88a2114da484c71c80cd00d221144258a6f110623fc00b8a7320f60bd45b482ff0382075c73a818302fe349c0ab4017800a2a0c9098c2f1c722104433882f019a113c01a804914ea03c413a8214801b004c01580110d3207d41c88017144200c4029803d0f8e1e944ca921316ae03844cb8c1121f626744c188a70282001403d800d00421bdc2808767020e1cca010ca1f00490036909800515b650843718dd70042003201ec391005607d40088699002e002c510803100a61e944cb8c1121f626545ab899d130605040028a8d00b6393401e90f31e1a4984012405b8c0a14cc3e3945b153633f474e872b0dca3372029c7a5132e304487d899519722d5c4ce8983114e0504a598a89146e2aa453490db21fa49146178e8724a201a451481c1113e287c73a826b04d900c6015800b0022288400b81f50c0a0e44227803502821e944cb8995133e304443090fb0062393401e90f31e1a21a44c28215256a28d40428a3e80632a245538a692812016a00bc02b00221a640fa8673000a276457f8a4b0f4a265c4ca8ab51822229c4b18b57197245e454e82c3019a038492281731d0e005c92881c11cea1fac2f3884500d228a44408895143e075c13881831e6211c2012c89b04d60094070921300cd0096a2d83111535007e37c829d0fa6092c75a4013a6de00ac005802506d6007c009855b0f4a265c60890fb133e21844ca8b57133a260c4538141001618141c8803100a60384909807b00c600f4037886901c628dc0418aa480c728f452c8acf0086018c50f80758dee140467e84af1779) (q (ReplayFast.packedGroup 6 0x2aa4a04920f0015006600b801500020dac3d1899718221b0c5578a0f0de2126200bc0150f46265c60886c30b4e49843608ab3002e4b5c2c5854f07ca0e248cc8aae802f000493080311fd20c3c1f28388800f001400386df002a000400b9261004e028c065801b0f4a3a744cb833118221f4408a802106821164302801880430a5c002401b800a009c065869701461b7c18986670eae331405289f50f46265c60887d306624754a6e80292a5e06b200cc7a51772265c60887d1002a113c55a8aa715122aa4a0485b30101005e0038015000200d49308026800f001400b9261002a000400380190d2e032ca93866b081a100c0db81af00be02d407f809b068202240724019802a2ee400c80b10c0a00da00cc00106d60112003c00500020c4c00c8006802f498400080350d8200541c88017003600842c582110a9e0f940a3401b800a16043bc82030b4e33f200bc00524c2000401a86c1002a0c4c015804b00720ea40078cfd00ee0cc42d38343282a005c122801a8073001493285a3032e102c286823f099100ae00283131d7600c46ff802b00d6014471f933b01d6505a01bc0150f4a265c6088bd9089e2ad455392ad15122aa4a048b3d04ea0202010c7a3132a32e44cb8c1112962ee49568cfd0fa604545568a3729e62a245548aaf1c9636443cb800280331a5c14f9526802b0064010851b0002005401e80370dbe00a40a18e9d066249845598039000a1a7439081a10c4500de0028019000200dc00a803d028600a401080410a361a741b580492372014c0d090d713c2017c17c80ff0bb6215c0bd4053a3260012020c51b0d3a1d2418e8f1d00aa09fc3ce403d806e005400c8021000200f436f80410f4a3a744cb899506622acc5448c1116ae1f4401c80050b4e52fc1b28de11f4607043f7931b0bb601b470c8bf502f5010601b8019002a52fc3b080010ce61b1c86987a50b4226545448b571f4609e45c78e3906a22b8a01ec005000254549308ab300730064000803700420dac01c40378002008400c8015006e001428d869d0b16084491880170a9e07cc0d581430082102c0a291c30462096c27340378002008400c80050a361a742c58211008248c400b8231007a07cc0ee91d9031a0acc12b81ee802b001400c80210a36000434e8037005200541059193237206844f2864f00be1274026c2f904620b5200ac0190002008400a823b24c2012655980398f4a265c5ec8033132a30445518aa71552031c5574015806e162c01480390b16146c34e82110082005c1188014806f00140f183150509006600280010042146c3d28997182200dc06580290342012436f87d10b4e001434e91932372017c0b589ef100e006401f82e923b238bc15781608093001434e91932372017c99d862302d6150c79581af05c603dc17c812a806f0004010880700321e944cb8c1124c227bc3608b371d3a169c1988037005200fc34e91d90a86393c04382af056a017c71784c52a5d00fe4038169060900de00286b705de4cfa00cc0050032086c3be4021804200dca16803f004200dc00090d3008a1c947d5403f804200dca1689e9000100de0028021008e000434e8037007e1e944cb8c11141e1b7c024855106de37648c992ed08be50f4393950a80931a743a491e11e3a4ae43c6878b0572145c12892a2807f00dc010804700021a7421f90d30f4a265c6088551141e2cfc36f934b18c500de010804700021d84227803513d21e944cb899f1822250c51b8bb9006e522c36087d3156604545518aad29e62abc8b1943d0b5e43dc39f8bae806f001434e874923c241b478e92b903d210e49b3807708ca117c2aa402180021a7401b80210f4a26545ab8cb9007e001401b800100421a7421f90d3008a3eac0658cd723721a349ea89b526761a043b88775074d01163d2899718221542010c045009228840104049800a011409d869d06261d5c0248029007202540d640499dce001201dc03b03590116002869d06261d5c21f9559000a335c0bb403780021a7401b89e90f4a26545ab8cb9007f28dca798a8915521fac6c88eb90e4e1074667855e806f001401a869d006e0cc499d8e9d0a2e1b7c3608749271100de002869d06261d5c01a8ee7282a193c00dc1bb04b204ba007c7a318265102004c005155e0ebc559400380222abc0328bdc80032f5c55880011562006c00187a3132e2f6401992610f4626744ad899712c630445ec80090c0a000c0078ab307663dc439c8643140a45542f48aa71b9609dc4258fd504ea23fc27184870d99006e00486050ab64984007c7a3133a256c1d98ab30c8628148aa828301f10026930800f1562000c3d189971822283c4ce895b17722a8c5598aa7240648942714003800a003c0048003061a006c3b0803719f632a41d24037801e2ac43d2899d11e618145518a55146e2a945548afb2406010c2138f71173900265588009287a1ce46924009a4c2000c3d18009132e26744b1895b07662acc39c86431ae228148aa8283155a2a9409c827700fa1084425806911fe2254693848702fe1b343778224801f003c5eb403387022712012c02d004a1c840198013800a10442048665002500ce00282110cde155c61e80770a3208d4331402d800a08440b58355017604ac2ab9205074100963f2800480431aa409d80290522001401486a90626) (ReplayFast.packedGroup 5 0x14cc01687a3132e30445dc80130dbe1c2c67e87d3022a00542628018802b001400580030002147400782110a9e15fc0038bb9156a2a9452a8a37003e2aa2009c005001e08440018001001614743d18bb9132e304401686050a66490400b926100260054a5a8cfd0fa6104408a801980be08f46408ab529222aca00bc0050aae154c332802e802b002c0064013800a084403b8013270e14c461e82e305ca08d43158662801f001c00587a3133a260c4cb8c110722003467e87d3022a2ab42d7800f048e2ad46aa8aa4801f00445dc8bdc8017000c00380010012003c00c8005002e1c840b5880706aa1a4c02982f91daa002c00a803f05d238bc15783c706d22fc40ae4019801e1e944cb8c11141e001c007800100061a4c3d2899717b200241c886df0cd200841f280930dda116468c8011154e27cc55440178d2619a4a2f801a802b0064349822b003a005400d817b01fe1c82005c00b002d008600280210d2619a4a2f8ed50032335c0bb801d05523bdc15380d68043001434980530626024400286930cd2517c76a8021004647545fa817b286a18040a581ac804700143498669267633d420393890e9e00ec8ec4021800a0c4c66b830705ed006e349866900a6201c175823102d2013465e805e8033001434989fe801f00040038003000a173c99d869300a6017c05d92050a3a009407485570aa6102407f81230136335c2b7817680131a4c0298d411eb60af2001d2610d82001c001800f0f4633f408a8997133a252c60889830ffe2acc0048ab5154a1cac29992091aae01c2001d261000e000c5f180098d82252c5598aaf0c7a0e6a001d2610d82001c00187a51d3a265c559894b18222cdc3ff8aaf0b4e14cc31e89db009e0f94302814c8007000c930855b00361e8c4cb80190062050c0044019a4c21b040038cfd0f46265c60887d3022a2acc4a587ff133e21845518aa5155e295451b8019155a458c43181bf00860bc450988531a7d006e00280010d3e14cc00192610d821e8c67e8997129630443ff87d315663b9c55780190c7a1814027401995462abc55685a113c2458c2d787411741005e002831303ee0524118822d07150056403801d10ae146425d863502d2150a005c0050456201c18981f70c6a05a48ec800b05ee094c0cb91b680174db40c24003a4c21e9c4cb894b18220e4436087ff166e1f4c08a8ab3155e18f45038002800f000400b8035002a001c3d19261132e30445ec803328322a9c2da800a800f000400b8007002a498434b843f27e63eac27980230e49002e0008017006a00540058ab4802f005400380bf002e001c93080190091002e0038aa3154e))) (q (q (ReplayFast.packedGroup 3 0x460028003000e002400086931daa014c00586df2a2a3764a2f8011002652fc0028dd92a2a1a4c3f68727136a4b6c0cf91b503d9004e349805305f23cac6ec80fb06050046023932f058100265f2801124c20024299800728322ad43e9811515661cac3d2899d13062a946ab90a124122ee46404011801a002600280010006001c34980530012173c02f80bb01d2155c20487a5132e304400881af240a48a4795401181fe026c42b817b286a32840a59468801f149c082400b80161e8c4ce8983132e3044007839124c2004c3e987d1022a004455a8aa715663f5439592091319004e00593fc801f003c302800b0006) (ReplayFast.packedGroup 2 0x2c00894330f4a26545ab80051d3a1e944cb8c110fa2267c430899d11e6209c00080070006002ca19860517720454349876115462a945538a55146e0ce42d98057120e45941f2853b0cda338c0c783991d690016002869300a60dbca8a8de1036a52fc390945f170e262402691d903e22a2457581c11f45)) (q (ReplayFast.packedGroup 1 0x265c608800b00062ad4a1987d10fa6181408a926115662a9c395902f1b120ef4904813923f60e4c80b881d1386003a001c00d0003000c00380090002) (ReplayFast.packedGroup 0 0x4740718bd7001200043d1899d1306)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472829 : (runProg 6 (evenMask 217) (s2472829,get4 s2472829 0) p2472829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h29 h44 h45 h52 h58 h59 h63 h64 h76 h122 h125 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472829 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3307,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z975 u28 28) u52 52),Z3969,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1721,(R Z2433 u127 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3501,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z4058,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1850,Z2627⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,⟨(R (R Z1347 u28 28) u59 59),Z4129,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,Z2023,Z2777⟩,⟨⟨(R u1 Z806 1),Z3828,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1565,Z2251,Z2899⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,(R Z3998 u45 45),Z1002,Z1002⟩,Z1749,Z2471⟩,⟨⟨Z425,Z3555,Z425,Z425⟩,⟨Z1181,Z4075,Z1181,Z1181⟩,Z1905,Z2681⟩,⟨⟨(R u70 Z673 70),Z3722,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1414,Z4148,Z1414,Z1414⟩,Z2061,Z2801⟩,⟨⟨Z868,Z3864,Z868,Z868⟩,(R (R Z1613 u28 28) u64 64),(R u125 Z2316 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨(R u6 Z1063 6),(R (R Z4023 u45 45) u76 76),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,(R u57 Z2497 57)⟩,⟨⟨(R Z473 u76 76),Z3606,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1215,(R Z4093 u45 45),Z1215,Z1215⟩,(R u70 Z1947 70),Z2697⟩,⟨⟨(R u71 Z721 71),Z3761,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1502 u29 29),(R (R Z2141 u44 44) u58 58),(R u63 Z2821 63)⟩,⟨⟨Z898,(R Z3912 u29 29),Z898,Z898⟩,Z1634,Z2359,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3437,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1102 70),Z4041,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,Z2579⟩,⟨⟨(R Z522 u76 76),Z3635,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1307,Z4111,Z1307,Z1307⟩,(R u71 Z1988 71),Z2754⟩,⟨⟨Z760,Z3801,Z760,Z760⟩,Z1529,Z2188,Z2859⟩,⟨⟨Z931,Z3936,Z931,Z931⟩,(R u65 Z1679 65),Z2389,(R u125 Z3193 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3311 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z3976,Z980,Z980⟩,Z1727,Z2439⟩,⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),(R Z4063 u29 29),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1876 u5 5) u45 45),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z633,Z3697,Z633,Z633⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4134 u45 45),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2034,Z2784⟩,⟨⟨(R u65 Z824 65),Z3832,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1582 u127 127),Z2257,Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1035,Z4005,Z1035,Z1035⟩,Z1758,Z2476⟩,⟨⟨Z434,Z3566,Z434,Z434⟩,⟨Z1189,(R Z4080 u29 29),Z1189,Z1189⟩,(R u6 Z1918 6),Z2685⟩,⟨⟨(R u70 Z679 70),Z3745,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1425 u76 76),Z4153,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u57 Z2072 57),Z2807⟩,⟨⟨Z875,Z3874,Z875,Z875⟩,Z1620,Z2340,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z164,Z3388,Z164,Z164⟩,⟨(R u6 Z1073 6),(R Z4027 u76 76),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1794,(R u57 Z2505 57)⟩,⟨⟨Z480,Z3613,Z480,Z480⟩,⟨(R u57 Z1231 57),Z4097,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1952,Z2701⟩,⟨⟨(R u71 Z729 71),Z3775,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1509,Z2156,Z2833⟩,⟨⟨Z903,(R Z3921 u45 45),Z903,Z903⟩,Z1638,Z2366,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3470,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1113 7),Z4045,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1834,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z529,Z3645,Z529,Z529⟩,⟨(R (R Z1318 u89 89) u122 122),Z4116,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2759⟩,⟨⟨Z775,Z3810,Z775,Z775⟩,Z1534,(R (R Z2195 u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z939,(R Z3951 u29 29),Z939,Z939⟩,Z1696,(R u63 Z2401 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z3985,Z986,Z986⟩,Z1736,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3517,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1158,Z4067,Z1158,Z1158⟩,Z1883,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3710,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4138 u45 45),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2043,Z2790⟩,⟨⟨Z847,Z3839,Z847,Z847⟩,Z1587,Z2266,Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3352,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1045,(R Z4015 u76 76),Z1045,Z1045⟩,Z1769,Z2483⟩,⟨⟨Z443,Z3572,Z443,Z443⟩,⟨Z1200,(R Z4084 u29 29),Z1200,Z1200⟩,(R u6 Z1924 6),Z2689⟩,⟨⟨(R u7 Z694 7),Z3752,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,(R Z2086 u45 45),Z2812⟩,⟨⟨Z882,Z3878,Z882,Z882⟩,Z1625,Z2345,Z3098⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3417,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1086 70),Z4032,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1800,Z2548⟩,⟨⟨Z493,Z3617,Z493,Z493⟩,⟨Z1274,Z4103,Z1274,Z1274⟩,(R u7 Z1967 7),(R Z2724 u61 61)⟩,⟨⟨Z739,Z3782,Z739,Z739⟩,Z1513,(R Z2165 u105 105),Z2839⟩,⟨⟨Z913,Z3926,Z913,Z913⟩,(R u1 Z1647 1),Z2371,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3477,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1122 7),Z4050,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1840,(R Z2593 u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3654,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1322,Z4120,Z1322,Z1322⟩,(R u71 Z2003 71),Z2764⟩,⟨⟨(R Z790 u76 76),Z3817,(R Z790 u76 76),(R Z790 u76 76)⟩,(R u63 Z1543 63),Z2214,Z2887⟩,⟨⟨Z949,Z3959,Z949,Z949⟩,Z1704,Z2412,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z3991,Z998,Z998⟩,Z1744,Z2465⟩,⟨⟨(R u65 Z405 65),Z3545,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1172,Z4071,Z1172,Z1172⟩,Z1892,Z2677⟩,⟨⟨(R u70 Z664 70),Z3716,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1406,Z4143,Z1406,Z1406⟩,Z2051,Z2794⟩,⟨⟨Z858,Z3860,Z858,Z858⟩,Z1601,(R Z2274 u76 76),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1055 u69 69),(R Z4019 u76 76),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1775,Z2487⟩,⟨⟨Z457,Z3578,Z457,Z457⟩,⟨Z1210,(R Z4088 u29 29),Z1210,Z1210⟩,(R u70 Z1940 70),Z2693⟩,⟨⟨(R u7 Z706 7),Z3757,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1496,Z4163,Z1496,Z1496⟩,Z2126,(R u63 Z2817 63)⟩,⟨⟨Z892,Z3905,Z892,Z892⟩,Z1629,(R Z2353 u45 45),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3432,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z4037,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z513,Z3621,Z513,Z513⟩,⟨(R (R Z1292 u28 28) u58 58),Z4107,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u7 Z1974 7),Z2729⟩,⟨⟨Z751,Z3787,Z751,Z751⟩,Z1522,(R Z2169 u122 122),(R Z2854 u127 127)⟩,⟨⟨Z924,Z3931,Z924,Z924⟩,(R u1 Z1656 1),Z2381,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3489,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),(R Z4054 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1846,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,⟨Z1339,Z4125,Z1339,Z1339⟩,Z2016,Z2768⟩,⟨⟨(R u1 Z798 1),Z3824,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1555 u29 29),(R (R Z2220 u105 105) u123 123),Z2895⟩,⟨⟨Z954,Z3965,Z954,Z954⟩,Z1715,Z2421,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3308,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z976 u28 28) u52 52),Z3971,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1722,(R Z2434 u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3505,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z4059,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1851,Z2630⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,⟨Z1353,Z4130,Z1353,Z1353⟩,Z2025,Z2780⟩,⟨⟨(R u1 Z808 1),Z3829,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1566,Z2252,Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,Z3999,Z1003,Z1003⟩,Z1751,Z2473⟩,⟨⟨Z428,Z3560,Z428,Z428⟩,⟨Z1184,(R Z4077 u29 29),Z1184,Z1184⟩,(R u6 Z1912 6),Z2682⟩,⟨⟨(R u70 Z674 70),Z3724,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1416,Z4149,Z1416,Z1416⟩,Z2062,Z2803⟩,⟨⟨Z870,Z3866,Z870,Z870⟩,Z1617,(R u125 Z2318 125),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3384,Z161,Z161⟩,⟨(R u6 Z1065 6),(R Z4024 u76 76),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨Z474,Z3608,Z474,Z474⟩,⟨(R u57 Z1220 57),Z4094,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1949 70),Z2698⟩,⟨⟨(R u71 Z723 71),Z3762,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1505 u29 29),(R Z2142 u58 58),(R u63 Z2823 63)⟩,⟨⟨Z899,Z3913,Z899,Z899⟩,Z1635,Z2360,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3439,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1103 70),Z4042,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,Z2580⟩,⟨⟨(R Z524 u76 76),Z3641,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1309,Z4113,Z1309,Z1309⟩,(R u71 Z1991 71),Z2755⟩,⟨⟨Z761,Z3803,Z761,Z761⟩,Z1530,(R (R Z2191 u44 44) u59 59),Z2862⟩,⟨⟨Z933,(R Z3943 u76 76),Z933,Z933⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2390 63),Z3198⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3312 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z982,(R Z3979 u76 76),Z982,Z982⟩,Z1730,Z2444⟩,⟨⟨(R u1 Z376 1),Z3512,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1153 71),Z4064,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z644 6),Z3703,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4135 u45 45),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2035,Z2785⟩,⟨⟨(R u65 Z830 65),Z3833,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1583 u127 127),Z2260,Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1037,Z4007,Z1037,Z1037⟩,Z1760,Z2478⟩,⟨⟨Z437,Z3568,Z437,Z437⟩,⟨Z1191,(R (R Z4081 u29 29) u45 45),Z1191,Z1191⟩,(R u6 Z1920 6),Z2686⟩,⟨⟨Z682,Z3746,Z682,Z682⟩,⟨(R Z1426 u76 76),Z4154,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R u57 Z2074 57),(R u63 Z2808 63)⟩,⟨⟨Z876,Z3875,Z876,Z876⟩,Z1621,Z2341,Z3095⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3390,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u6 Z1074 6),(R Z4028 u76 76),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1795,(R u57 Z2506 57)⟩,⟨⟨Z481,Z3614,Z481,Z481⟩,⟨(R u57 Z1232 57),Z4098,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1958,Z2704⟩,⟨⟨(R u71 Z730 71),Z3776,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1510,Z2158,Z2835⟩,⟨⟨Z905,(R Z3922 u45 45),Z905,Z905⟩,Z1639,Z2367,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3471,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1116 7),Z4046,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1836,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z538,Z3651,Z538,Z538⟩,⟨(R (R Z1319 u89 89) u122 122),Z4117,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1999 71),Z2760⟩,⟨⟨Z781,Z3811,Z781,Z781⟩,Z1539,Z2201,(R Z2883 u64 64)⟩,⟨⟨Z942,(R Z3952 u29 29),Z942,Z942⟩,Z1698,(R Z2404 u45 45),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R Z3987 u29 29),Z988,Z988⟩,Z1741,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z391,Z3519,Z391,Z391⟩,⟨Z1163,(R Z4068 u45 45),Z1163,Z1163⟩,Z1886,Z2674⟩,⟨⟨(R u6 Z651 6),Z3712,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1402,Z4140,Z1402,Z1402⟩,Z2045,Z2791⟩,⟨⟨Z849,Z3854,Z849,Z849⟩,Z1589,(R Z2271 u76 76),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3353,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1051 u69 69),(R Z4016 u76 76),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1772,Z2484⟩,⟨⟨Z446,Z3574,Z446,Z446⟩,⟨Z1202,(R Z4085 u29 29),Z1202,Z1202⟩,(R u6 Z1925 6),Z2690⟩,⟨⟨(R u7 Z695 7),Z3753,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1492,Z4159,Z1492,Z1492⟩,Z2117,Z2813⟩,⟨⟨Z884,Z3879,Z884,Z884⟩,Z1626,Z2346,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3422,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1089 70),Z4033,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1803,Z2551⟩,⟨⟨Z495,Z3618,Z495,Z495⟩,⟨Z1277,(R Z4104 u45 45),Z1277,Z1277⟩,(R u7 Z1968 7),(R Z2725 u61 61)⟩,⟨⟨Z745,Z3783,Z745,Z745⟩,Z1518,(R (R Z2166 u105 105) u122 122),Z2844⟩,⟨⟨Z916,Z3927,Z916,Z916⟩,(R u1 Z1649 1),Z2372,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3481,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1124 7),Z4051,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1841,Z2594⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3656,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1333,Z4121,Z1333,Z1333⟩,(R u71 Z2004 71),Z2765⟩,⟨⟨(R Z791 u76 76),Z3818,(R Z791 u76 76),(R Z791 u76 76)⟩,(R u63 Z1544 63),(R (R Z2217 u105 105) u123 123),Z2888⟩,⟨⟨Z950,(R Z3961 u45 45),Z950,Z950⟩,Z1705,Z2413,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z3993,Z999,Z999⟩,Z1745,Z2467⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3546,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1174,Z4072,Z1174,Z1174⟩,(R Z1900 u69 69),Z2678⟩,⟨⟨(R u70 Z667 70),Z3718,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1408,Z4144,Z1408,Z1408⟩,Z2054,Z2796⟩,⟨⟨Z860,Z3861,Z860,Z860⟩,(R (R Z1609 u28 28) u64 64),(R Z2275 u76 76),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1056 u69 69),(R Z4020 u76 76),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1777,(R u57 Z2490 57)⟩,⟨⟨Z466,Z3579,Z466,Z466⟩,⟨Z1212,Z4090,Z1212,Z1212⟩,(R u70 Z1941 70),Z2694⟩,⟨⟨(R u71 Z714 71),Z3758,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1497,Z4165,Z1497,Z1497⟩,Z2135,Z2818⟩,⟨⟨Z894,Z3907,Z894,Z894⟩,Z1630,Z2356,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3433,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z4038,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z516,Z3623,Z516,Z516⟩,⟨(R (R Z1293 u28 28) u58 58),Z4108,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u7 Z1976 7),Z2730⟩,⟨⟨Z752,Z3789,Z752,Z752⟩,Z1523,Z2170,(R Z2856 u127 127)⟩,⟨⟨Z926,Z3932,Z926,Z926⟩,Z1661,Z2382,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3491,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),Z4055,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1847,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,⟨(R (R Z1344 u28 28) u59 59),Z4126,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,Z2017,Z2770⟩,⟨⟨(R u1 Z800 1),Z3825,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1561,(R Z2221 u123 123),Z2896⟩,⟨⟨Z957,Z3966,Z957,Z957⟩,Z1716,(R Z2429 u127 127),Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3309,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z977 u28 28) u52 52),Z3972,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1724,Z2435⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3508,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4060,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,Z2639⟩,⟨⟨(R Z627 u69 69),Z3691,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1356,(R Z4132 u45 45),Z1356,Z1356⟩,Z2028,Z2782⟩,⟨⟨Z814,Z3830,Z814,Z814⟩,Z1571,Z2254,Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4001,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1752,Z2474⟩,⟨⟨Z431,Z3563,Z431,Z431⟩,⟨Z1186,(R Z4078 u29 29),Z1186,Z1186⟩,(R u6 Z1914 6),Z2683⟩,⟨⟨(R u70 Z676 70),Z3742,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1419,Z4150,Z1419,Z1419⟩,Z2063,Z2804⟩,⟨⟨Z871,Z3868,Z871,Z871⟩,Z1618,(R Z2324 u105 105),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z162,Z3385,Z162,Z162⟩,⟨(R u6 Z1069 6),(R Z4025 u76 76),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1786,(R u57 Z2502 57)⟩,⟨⟨Z477,Z3610,Z477,Z477⟩,⟨(R u57 Z1225 57),Z4095,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1950 70),Z2699⟩,⟨⟨(R u71 Z726 71),Z3763,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1506 u29 29),(R (R Z2143 u44 44) u58 58),(R u63 Z2824 63)⟩,⟨⟨Z900,Z3917,Z900,Z900⟩,Z1636,Z2361,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3441,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1105,Z4043,Z1105,Z1105⟩,Z1830,Z2583⟩,⟨⟨(R Z525 u76 76),Z3642,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1312,(R Z4114 u45 45),Z1312,Z1312⟩,(R u71 Z1993 71),Z2756⟩,⟨⟨Z763,Z3805,Z763,Z763⟩,Z1531,(R (R Z2193 u44 44) u59 59),Z2869⟩,⟨⟨Z935,Z3947,Z935,Z935⟩,Z1693,(R u63 Z2392 63),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3313 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,Z3981,Z984,Z984⟩,Z1731,Z2450⟩,⟨⟨(R u1 Z377 1),Z3514,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1155 71),Z4065,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3707,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4136 u45 45),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2038,Z2786⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3835,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1584 u127 127),Z2261,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1041,Z4009,Z1041,Z1041⟩,Z1763,Z2479⟩,⟨⟨Z440,Z3569,Z440,Z440⟩,⟨Z1194,(R Z4082 u29 29),Z1194,Z1194⟩,(R u6 Z1921 6),Z2687⟩,⟨⟨Z686,Z3749,Z686,Z686⟩,⟨(R Z1427 u76 76),Z4155,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R u57 Z2078 57),Z2810⟩,⟨⟨Z878,Z3876,Z878,Z878⟩,Z1622,Z2342,Z3096⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3403,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u6 Z1076 6),(R Z4029 u76 76),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,Z2541⟩,⟨⟨Z484,Z3615,Z484,Z484⟩,⟨(R Z1237 u29 29),Z4100,(R Z1237 u29 29),(R Z1237 u29 29)⟩,(R u7 Z1962 7),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3778,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1511,Z2161,Z2836⟩,⟨⟨Z907,Z3923,Z907,Z907⟩,Z1640,Z2368,Z3158⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3472,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1118 7),Z4048,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1837,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3652,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4118,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2000 71),Z2761⟩,⟨⟨(R Z786 u76 76),Z3813,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1540,Z2203,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z945,Z3953,Z945,Z945⟩,Z1699,Z2409,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R Z3988 u29 29),Z990,Z990⟩,Z1742,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1168,Z4069,Z1168,Z1168⟩,Z1889,Z2675⟩,⟨⟨(R u6 Z653 6),Z3713,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1403,Z4141,Z1403,Z1403⟩,Z2048,Z2792⟩,⟨⟨Z854,Z3858,Z854,Z854⟩,Z1590,(R Z2272 u76 76),Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1053 u69 69),(R Z4017 u76 76),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,Z2485⟩,⟨⟨Z453,Z3575,Z453,Z453⟩,⟨Z1204,(R Z4086 u29 29),Z1204,Z1204⟩,(R u70 Z1935 70),Z2691⟩,⟨⟨(R u7 Z703 7),Z3754,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1493,Z4160,Z1493,Z1493⟩,Z2122,(R u63 Z2814 63)⟩,⟨⟨Z886,Z3881,Z886,Z886⟩,Z1627,Z2348,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3425,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1091 70),(R Z4034 u29 29),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1806,Z2560⟩,⟨⟨Z500,Z3619,Z500,Z500⟩,⟨Z1286,Z4105,Z1286,Z1286⟩,(R u7 Z1971 7),(R Z2726 u61 61)⟩,⟨⟨Z746,Z3784,Z746,Z746⟩,Z1519,(R (R Z2167 u105 105) u122 122),Z2845⟩,⟨⟨Z919,Z3928,Z919,Z919⟩,(R u1 Z1653 1),Z2374,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3483,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1126 7),Z4052,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1842,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z3658,(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,⟨Z1334,(R Z4123 u45 45),Z1334,Z1334⟩,Z2005,Z2766⟩,⟨⟨Z792,Z3820,Z792,Z792⟩,(R u63 Z1552 63),(R Z2218 u105 105),Z2889⟩,⟨⟨Z951,(R Z3962 u45 45),Z951,Z951⟩,Z1707,Z2415,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3324,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,Z3995,Z1000,Z1000⟩,Z1746,Z2469⟩,⟨⟨Z421,Z3547,Z421,Z421⟩,⟨Z1176,Z4073,Z1176,Z1176⟩,(R Z1901 u69 69),Z2679⟩,⟨⟨(R u70 Z668 70),Z3719,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1410,Z4145,Z1410,Z1410⟩,Z2059,Z2797⟩,⟨⟨Z863,Z3862,Z863,Z863⟩,(R (R Z1610 u28 28) u64 64),(R u125 Z2305 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1057,(R Z4021 u76 76),Z1057,Z1057⟩,Z1778,(R u57 Z2493 57)⟩,⟨⟨(R Z468 u76 76),Z3598,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1213,Z4091,Z1213,Z1213⟩,(R u70 Z1944 70),Z2695⟩,⟨⟨(R u71 Z717 71),Z3759,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,(R (R Z2138 u44 44) u58 58),Z2819⟩,⟨⟨Z895,Z3909,Z895,Z895⟩,Z1632,Z2357,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3434,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),(R Z4039 u45 45),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1825 u44 44) u52 52),(R Z2566 u58 58)⟩,⟨⟨Z519,Z3632,Z519,Z519⟩,⟨(R (R Z1295 u28 28) u58 58),Z4109,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u7 Z1977 7),(R Z2749 u113 113)⟩,⟨⟨Z755,Z3791,Z755,Z755⟩,Z1525,Z2181,(R Z2857 u127 127)⟩,⟨⟨Z928,Z3933,Z928,Z928⟩,(R u65 Z1670 65),Z2387,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3495,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1139 71),Z4056,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1848,(R Z2620 u59 59)⟩,⟨⟨Z612,Z3668,Z612,Z612⟩,⟨(R (R Z1345 u28 28) u59 59),Z4127,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,Z2019,Z2771⟩,⟨⟨(R u1 Z802 1),Z3826,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1562,(R (R Z2222 u105 105) u123 123),Z2897⟩,⟨⟨Z963,Z3967,Z963,Z963⟩,Z1718,(R Z2431 u127 127),Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3310,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z3975,Z978,Z978⟩,Z1725,Z2437⟩,⟨⟨Z368,Z3509,Z368,Z368⟩,⟨(R u71 Z1150 71),Z4061,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,(R Z4133 u45 45),Z1365,Z1365⟩,Z2033,Z2783⟩,⟨⟨(R u65 Z821 65),Z3831,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1572,Z2255,Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1028 u5 5) u29 29),Z4003,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1754,Z2475⟩,⟨⟨Z433,Z3564,Z433,Z433⟩,⟨Z1187,(R Z4079 u29 29),Z1187,Z1187⟩,(R u6 Z1915 6),Z2684⟩,⟨⟨(R u70 Z677 70),Z3743,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1422 u76 76),Z4151,(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u57 Z2067 57),Z2806⟩,⟨⟨Z873,Z3873,Z873,Z873⟩,Z1619,Z2329,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z163,Z3386,Z163,Z163⟩,⟨(R u6 Z1071 6),(R Z4026 u76 76),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1789,(R u57 Z2503 57)⟩,⟨⟨Z478,Z3611,Z478,Z478⟩,⟨(R u57 Z1226 57),Z4096,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1951 70),Z2700⟩,⟨⟨(R u71 Z727 71),Z3764,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1508,Z2154,Z2829⟩,⟨⟨Z902,Z3919,Z902,Z902⟩,Z1637,Z2362,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3469,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1110,Z4044,Z1110,Z1110⟩,Z1831,Z2586⟩,⟨⟨Z528,Z3644,Z528,Z528⟩,⟨(R (R Z1317 u89 89) u122 122),Z4115,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1994 71),Z2758⟩,⟨⟨Z768,Z3806,Z768,Z768⟩,Z1532,(R (R Z2194 u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z937,Z3949,Z937,Z937⟩,Z1695,(R u63 Z2399 63),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3314 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z3983,Z985,Z985⟩,Z1733,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3515,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1156 71),Z4066,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3708,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1373 u123 123),(R Z4137 u45 45),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2042,Z2787⟩,⟨⟨Z845,Z3837,Z845,Z845⟩,(R Z1586 u127 127),Z2263,Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1043,Z4011,Z1043,Z1043⟩,Z1768,Z2482⟩,⟨⟨Z442,Z3570,Z442,Z442⟩,⟨Z1198,(R Z4083 u29 29),Z1198,Z1198⟩,(R u6 Z1923 6),Z2688⟩,⟨⟨(R u7 Z691 7),Z3750,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1475 u89 89),Z4156,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u57 Z2080 57),(R u63 Z2811 63)⟩,⟨⟨Z880,Z3877,Z880,Z880⟩,Z1623,Z2343,Z3097⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3415,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1077 6),(R Z4030 u76 76),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,Z2547⟩,⟨⟨Z490,Z3616,Z490,Z490⟩,⟨Z1269,Z4102,Z1269,Z1269⟩,(R u7 Z1965 7),(R Z2722 u61 61)⟩,⟨⟨Z735,Z3780,Z735,Z735⟩,Z1512,(R (R Z2164 u105 105) u122 122),Z2838⟩,⟨⟨Z911,Z3925,Z911,Z911⟩,(R u1 Z1644 1),Z2369,Z3178⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3475,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1120 7),(R Z4049 u29 29),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1839,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3653,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R Z1321 u122 122),Z4119,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2002 71),Z2762⟩,⟨⟨(R Z787 u76 76),Z3816,(R Z787 u76 76),(R Z787 u76 76)⟩,(R u63 Z1541 63),Z2205,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z947,Z3957,Z947,Z947⟩,Z1701,Z2410,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z994,Z3989,Z994,Z994⟩,Z1743,Z2464⟩,⟨⟨(R u65 Z399 65),Z3525,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1170,Z4070,Z1170,Z1170⟩,Z1890,Z2676⟩,⟨⟨(R u70 Z661 70),Z3715,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1405,Z4142,Z1405,Z1405⟩,Z2049,Z2793⟩,⟨⟨Z856,Z3859,Z856,Z856⟩,Z1595,(R Z2273 u76 76),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1054 u69 69),(R (R Z4018 u29 29) u76 76),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1774,Z2486⟩,⟨⟨Z454,Z3577,Z454,Z454⟩,⟨Z1207,(R Z4087 u29 29),Z1207,Z1207⟩,(R u70 Z1938 70),Z2692⟩,⟨⟨(R u7 Z704 7),Z3756,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1494,Z4162,Z1494,Z1494⟩,Z2124,(R u63 Z2815 63)⟩,⟨⟨Z889,(R Z3903 u76 76),Z889,Z889⟩,Z1628,(R Z2351 u45 45),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3427,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1093 70),Z4036,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z512,Z3620,Z512,Z512⟩,⟨(R (R Z1291 u28 28) u58 58),Z4106,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1973 7),(R u125 Z2728 125)⟩,⟨⟨Z749,Z3786,Z749,Z749⟩,Z1520,(R (R Z2168 u105 105) u122 122),(R Z2853 u127 127)⟩,⟨⟨Z921,Z3929,Z921,Z921⟩,(R u1 Z1655 1),Z2379,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3488,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1127 7),Z4053,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1843,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z607,Z3660,Z607,Z607⟩,⟨Z1336,Z4124,Z1336,Z1336⟩,Z2011,Z2767⟩,⟨⟨(R u1 Z795 1),Z3823,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1553 63),(R (R Z2219 u105 105) u123 123),Z2891⟩,⟨⟨Z952,Z3963,Z952,Z952⟩,Z1710,Z2419,Z3302⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3327,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1001,(R Z3997 u45 45),Z1001,Z1001⟩,Z1748,Z2470⟩,⟨⟨Z424,Z3550,Z424,Z424⟩,⟨Z1178,Z4074,Z1178,Z1178⟩,(R Z1902 u69 69),Z2680⟩,⟨⟨(R u70 Z670 70),Z3721,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1412,Z4147,Z1412,Z1412⟩,Z2060,Z2800⟩,⟨⟨Z866,Z3863,Z866,Z866⟩,(R (R Z1612 u28 28) u64 64),(R u125 Z2310 125),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1060 6),(R Z4022 u76 76),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1780,(R u57 Z2496 57)⟩,⟨⟨(R Z469 u76 76),Z3602,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1214,Z4092,Z1214,Z1214⟩,(R u70 Z1946 70),Z2696⟩,⟨⟨(R u71 Z720 71),Z3760,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,(R (R Z2140 u44 44) u58 58),(R u63 Z2820 63)⟩,⟨⟨Z896,(R Z3911 u29 29),Z896,Z896⟩,Z1633,Z2358,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3436,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1100 70),Z4040,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z521 u76 76),Z3633,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1306,Z4110,Z1306,Z1306⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨Z758,Z3792,Z758,Z758⟩,Z1526,Z2185,(R Z2858 u127 127)⟩,⟨⟨Z929,Z3935,Z929,Z929⟩,(R u65 Z1673 65),(R u63 Z2388 63),(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3500,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1142 71),Z4057,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1849,Z2626⟩,⟨⟨Z613,Z3670,Z613,Z613⟩,⟨(R (R Z1346 u28 28) u59 59),Z4128,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z2022,Z2776⟩,⟨⟨(R u1 Z804 1),Z3827,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1563,Z2250,Z2898⟩,⟨⟨(R (R Z973 u28 28) u52 52),Z3968,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1720,(R Z2432 u127 127),Z3306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472829 ok2472829)
