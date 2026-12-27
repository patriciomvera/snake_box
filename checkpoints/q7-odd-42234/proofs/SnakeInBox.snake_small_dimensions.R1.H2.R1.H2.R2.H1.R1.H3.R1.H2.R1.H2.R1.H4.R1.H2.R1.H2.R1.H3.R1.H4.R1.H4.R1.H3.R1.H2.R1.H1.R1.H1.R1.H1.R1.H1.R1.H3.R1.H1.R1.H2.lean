import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (lf 101716168335525) (lf 125907571876035) (lf 121510733455565)) (node (node (lf 117110136316053) (lf 3375445) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 129206375243971) (lf 7181475939)) (node (node (lf 102815008792731) (lf 92369177608216) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 123159329751240) (lf 1071986469458493610)) (node (node (lf 10805829785) (lf 116561655005256) (lf 10805829785) (lf 10805829785)) (lf 16980091061) (lf 123709622509769) (lf 2072701))) (node (node (node (lf 630829) (lf 3440925) (lf 630829) (lf 630829)) (lf 102815948431523) (lf 56630687899719) (lf 53332690034775)) (node (node (lf 87421443301523) (lf 3318163) (lf 87421443301523) (lf 87421443301523)) (lf 12282388643) (lf 6241787981) (lf 15839568068)) (node (node (lf 1946378261) (lf 100066832859176) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 14698602707) (lf 139104127590605)) (node (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (lf 17114325179) (lf 9150593986187843240136) (lf 1720444884026638398))) (node (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 1035941177416278210) (lf 123710025195727)) (node (node (lf 18143619768341) (lf 3457387) (lf 18143619768341) (lf 18143619768341)) (lf 103915996995733) (lf 1695823) (lf 15503769766)) (node (node (lf 12684861589) (lf 119858847760436) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 121510599237781) (lf 131407411994831)) (node (node (lf 125906229469349) (lf 1785946) (lf 125906229469349) (lf 125906229469349)) (lf 1564849) (lf 121510733439131) (lf 2072825))) (node (node (node (lf 46730922074131) (lf 3277119) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 972891882211819716) (lf 8265145767599913156766)) (node (node (lf 101715094446217) (lf 3473785) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579116744491030) (lf 14966972619) (lf 59930565173291)) (node (node (lf 12819112095) (lf 126456051843126) (lf 12819112095) (lf 12819112095)) (lf 68723570860061) (lf 119311441748119) (lf 16778936498)) (node (node (lf 100617059377319) (lf 139653278580836) (lf 100617059377319) (lf 100617059377319)) (lf 13624713411) (lf 68725987057755) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 117111747322053) (lf 139103053766813)) (node (node (lf 954862087250813074) (lf 3539285) (lf 954862087250813074) (lf 954862087250813074)) (lf 3959857203) (lf 129207314800843) (lf 6913024067)) (node (node (lf 120409073885339) (lf 109961363914776) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 6107603027) (lf 68726792478821)) (node (node (lf 1008894837821505688) (lf 126457259802696) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100905971869) (lf 119311441666201) (lf 208915598639164))) (node (node (node (lf 1679533) (lf 3277089) (lf 1679533) (lf 1679533)) (lf 129204361715875) (lf 12027736546106405347394) (lf 53332690001999)) (node (node (lf 118208171548823) (lf 3440993) (lf 118208171548823) (lf 118208171548823)) (lf 6863008549520194945170) (lf 7315628109) (lf 129757741613220)) (node (node (lf 4093911069) (lf 123156577386536) (lf 4093911069) (lf 4093911069)) (lf 16711622809) (lf 14698569875) (lf 1067481769849749676)) (node (node (lf 55528894275619) (lf 123159664394326) (lf 55528894275619) (lf 55528894275619)) (lf 17114325167) (lf 9150593986187708924056) (lf 17114718431))) (node (node (node (lf 10134659219) (lf 3522869) (lf 10134659219) (lf 10134659219)) (lf 15906218155) (lf 44535120453701) (lf 140202833862871)) (node (node (lf 10330428900450345598984) (lf 3285391) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846777897163571364) (lf 7449747535) (lf 6913040425)) (node (node (lf 1302559) (lf 128654940913716) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 990910679573217428) (lf 140203773452495)) (node (node (lf 1026919682362613922) (lf 125359358771296) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1548449) (lf 122610245066907) (lf 3162371))) (node (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 972891882211819656) (lf 9371950412022486253726)) (node (node (lf 7969714099905612644488) (lf 3375485) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 828762948696850582) (lf 16040845519) (lf 13355938164705535475754)) (node (node (lf 14966579355) (lf 138550679928886) (lf 14966579355) (lf 14966579355)) (lf 11658900734477227884572) (lf 122609976631495) (lf 16711876792)) (node (node (lf 127005338427555) (lf 138553901154406) (lf 127005338427555) (lf 127005338427555)) (lf 14161633475) (lf 68725718605853) (lf 3227913)))) (node (node (node (node (lf 145140366901257) (lf 3277079) (lf 145140366901257) (lf 145140366901257)) (lf 828759099802173576) (lf 954875284611965122) (lf 139103053717709)) (node (node (lf 47830433718291) (lf 3490135) (lf 47830433718291) (lf 47830433718291)) (lf 3691405347) (lf 1053962173398221003) (lf 106993846205060452603936802)) (node (node (lf 120409073868947) (lf 123155503644696) (lf 120409073868947) (lf 120409073868947)) (lf 16711622839) (lf 5839151171) (lf 68726792429613)) (node (node (lf 2886000675) (lf 139651399532616) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 123709622493337) (lf 16980484317))) (node (node (node (lf 148439304618014) (lf 3227941) (lf 148439304618014) (lf 148439304618014)) (lf 1053937981860438178) (lf 118211393167559) (lf 69825498701855)) (node (node (lf 118209782145171) (lf 3228003) (lf 118209782145171) (lf 118209782145171)) (lf 31339638464533) (lf 15906480331) (lf 7449927751)) (node (node (lf 85837127663781805736280084) (lf 136350717116456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638710399019) (lf 1531274456545771588) (lf 1957999)) (node (node (lf 95119098552483) (lf 1753174) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 12765570287955625000986) (lf 140204578824383))) (node (node (node (lf 10403111059) (lf 3506487) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 114912455614661) (lf 122610245099727)) (node (node (lf 101715094462613) (lf 3391859) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163456660) (lf 6375989319) (lf 8121000009)) (node (node (lf 6375612447) (lf 139650057355316) (lf 6375612447) (lf 6375612447)) (lf 9224227824150619963546) (lf 1761367) (lf 1144045712428351662)) (node (node (lf 30239321546787) (lf 136354475212896) (lf 30239321546787) (lf 30239321546787)) (lf 1597507) (lf 8191345281055680184474) (lf 3227907))) (node (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 58829979623499) (lf 1585320401457250336)) (node (node (lf 7969822190145161560200) (lf 3473789) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813353) (lf 53331750395977) (lf 138004750246123)) (node (node (lf 8191210140627843104918) (lf 119859250413626) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091067) (lf 999917878962176150) (lf 16980598971)) (node (node (lf 1035923583082487970) (lf 138554169589866) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 46734412128323) (lf 68725987057741) (lf 3244301)))) (node (node (node (node (lf 13423018121) (lf 3162395) (lf 13423018121) (lf 13423018121)) (lf 10994520702001000833058) (lf 1026937276964864197) (lf 9298167940976811344028)) (node (node (lf 47832446984211) (lf 3490139) (lf 47832446984211) (lf 47832446984211)) (lf 12550840499) (lf 5167996997) (lf 59930162520133)) (node (node (lf 981886983818403986) (lf 136349643374616) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416622761) (lf 14430150867) (lf 130307900350669)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (lf 11732412989545260630046) (lf 136904298930377) (lf 69826438225983))) (node (node (node (lf 13825851550) (lf 3195179) (lf 13825851550) (lf 13825851550)) (lf 4094009387) (lf 127007486173379) (lf 69825364418639)) (node (node (lf 963870386017198226) (lf 3424615) (lf 963870386017198226) (lf 963870386017198226)) (lf 11363446580124630417428) (lf 14832738501) (lf 131407143297191)) (node (node (lf 14832345243) (lf 102266661453876) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051482) (lf 119311307530437) (lf 69826438291535)) (node (node (lf 125905692565667) (lf 123159932829786) (lf 125905692565667) (lf 125905692565667)) (lf 9371806279240076607646) (lf 122610379350219) (lf 2089213))) (node (node (node (lf 14161240211) (lf 3178813) (lf 14161240211) (lf 14161240211)) (lf 7449485359) (lf 114912455614601) (lf 140202699612319)) (node (node (lf 119307280507017) (lf 3375481) (lf 119307280507017) (lf 119307280507017)) (lf 11437260579666835947558) (lf 14027448519) (lf 1925227)) (node (node (lf 6375596055) (lf 117659958689846) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 1540282755446358038) (lf 203416228479026)) (node (node (lf 10847144907794660253730) (lf 128658162139236) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 6644342851) (lf 9224371956382669815962) (lf 3350935))) (node (node (node (lf 117108525670547) (lf 3342667) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 113813212455107) (lf 15101321425)) (node (node (lf 50031738707987) (lf 3408255) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136297) (lf 123709085573321) (lf 130307900137643)) (node (node (lf 1297054836638056472) (lf 1523770) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 139100906021037) (lf 123709622509781) (lf 16846250203)) (node (node (lf 2751782921) (lf 2080894) (lf 2751782921) (lf 2751782921)) (lf 55531042086981) (lf 105180088500219139439820828) (lf 3162383))))) (node (node (node (node (node (lf 548883) (lf 3326223) (lf 548883) (lf 548883)) (lf 92919941079177) (lf 117111747289283) (lf 139103053766869)) (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (lf 97318457409704) (lf 129207314784459) (lf 6778806339)) (node (node (lf 120407194837147) (lf 98966247473176) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 123159329734856) (lf 1126029664986939562)) (node (node (lf 10805813401) (lf 117661166649416) (lf 10805813401) (lf 10805813401)) (lf 16980091053) (lf 136904298930391) (lf 68726792364093))) (node (node (node (lf 147339658756124) (lf 3178785) (lf 147339658756124) (lf 147339658756124)) (lf 129204227498147) (lf 47834057990211) (lf 53332690034767)) (node (node (lf 100615582834835) (lf 3342687) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 7315529805) (lf 15839568036)) (node (node (lf 4093878299) (lf 109962437656616) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 14430134467) (lf 139104127590573)) (node (node (lf 801734203301724323) (lf 138552693194836) (lf 801734203301724323) (lf 801734203301724323)) (lf 12819292335) (lf 8265118743802991411352) (lf 17114816751))) (node (node (node (lf 3422740499) (lf 3424565) (lf 3422740499) (lf 3422740499)) (lf 11879686315) (lf 1035945575865450695) (lf 140202833862875)) (node (node (lf 31338296188951) (lf 3178861) (lf 31338296188951) (lf 31338296188951)) (lf 99517816152213) (lf 5436465227) (lf 130857387475110)) (node (node (lf 14832345237) (lf 123157382692916) (lf 14832345237) (lf 14832345237)) (lf 105015911276715) (lf 119311307415701) (lf 131407411994799)) (node (node (lf 125906229502117) (lf 136354072559706) (lf 125906229502117) (lf 125906229502117)) (lf 1564833) (lf 121510733373595) (lf 2072801))) (node (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 7969930299079227113608) (lf 9371954918371161194654)) (node (node (lf 119307280490633) (lf 3506553) (lf 119307280490633) (lf 119307280490633)) (lf 105015642742935) (lf 16040714443) (lf 61030076801099)) (node (node (lf 14966595743) (lf 128655075131446) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 122610110881991) (lf 2039929)) (node (node (lf 127005338443943) (lf 128658296356966) (lf 127005338443943) (lf 127005338443943)) (lf 14161584323) (lf 53332555816989) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3162391) (lf 1597603) (lf 1597603)) (lf 828759099802173604) (lf 125907840344261) (lf 123709890928845)) (node (node (lf 954862087519248530) (lf 3359063) (lf 954862087519248530) (lf 954862087519248530)) (lf 3557187619) (lf 129207314768067) (lf 6913024035)) (node (node (lf 102815008776339) (lf 116558433779736) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 5704933443) (lf 68726792478797)) (node (node (lf 2617548835) (lf 1638472) (lf 2617548835) (lf 2617548835)) (lf 9298010295745849426076) (lf 136903762043033) (lf 1711436585126035516))) (node (node (node (lf 13691617436) (lf 3293473) (lf 13691617436) (lf 13691617436)) (lf 129205167055019) (lf 113812943986883) (lf 69825498701911)) (node (node (lf 118209782161559) (lf 3490145) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 14027432139) (lf 1892455)) (node (node (lf 4093878293) (lf 125355600674856) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 8043744303020015894674) (lf 1135037413930401964)) (node (node (lf 29140078370853) (lf 125358687682646) (lf 29140078370853) (lf 29140078370853)) (lf 17114325151) (lf 1794139) (lf 17114718399))) (node (node (node (lf 10403094675) (lf 3359031) (lf 10403094675) (lf 10403094675)) (lf 11879686309) (lf 5436416069) (lf 123710025162911)) (node (node (lf 10330428900450345582600) (lf 3309935) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846777897163571348) (lf 5302214727) (lf 8121016393)) (node (node (lf 2214846491) (lf 1474612) (lf 2214846491) (lf 2214846491)) (lf 7010609527555859234970) (lf 972894631594852500) (lf 140203773452463)) (node (node (lf 1026919682631049378) (lf 126458870415456) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1515681) (lf 122610245001371) (lf 3187075))) (node (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 972891882211803272) (lf 1843297)) (node (node (lf 7969822190145161576596) (lf 3391869) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 13355938164705535279146)) (node (node (lf 12819095703) (lf 139650191573046) (lf 12819095703) (lf 12819095703)) (lf 12685107381) (lf 122609976631447) (lf 17114833147)) (node (node (lf 127005875298467) (lf 139653412798566) (lf 127005875298467) (lf 127005875298467)) (lf 945866985711370435) (lf 53332555767885) (lf 3326217)))) (node (node (node (node (lf 145140367032329) (lf 3424537) (lf 145140367032329) (lf 145140367032329)) (lf 828759099802157192) (lf 1026932878649893058) (lf 139103053717661)) (node (node (lf 30238650343447) (lf 3359067) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 1053962173263995074) (lf 1876069)) (node (node (lf 837756402579759250) (lf 125354526933016) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 5839151123) (lf 13429720636300764741676)) (node (node (lf 6644097059) (lf 117661971955796) (lf 6644097059) (lf 6644097059)) (lf 69823216705567) (lf 136903762026697) (lf 16980353213))) (node (node (node (lf 1433759) (lf 3227943) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 127007486189767) (lf 69825364451415)) (node (node (lf 118209782210711) (lf 3260771) (lf 118209782210711) (lf 118209782210711)) (lf 33538661720085) (lf 14027432133) (lf 7449927719)) (node (node (lf 10805813403) (lf 138549740404776) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 1531274456545771540) (lf 69826438324327)) (node (node (lf 99517145063587) (lf 136353804124246) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 12765570287955624935450) (lf 1148555359906676926))) (node (node (node (lf 12013723795) (lf 3359035) (lf 12013723795) (lf 12013723795)) (lf 15906349229) (lf 119310502125765) (lf 140202699612375)) (node (node (lf 119307280507029) (lf 3424627) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 7449731143) (lf 8120999977)) (node (node (lf 2080595991) (lf 102266795671606) (lf 2080595991) (lf 2080595991)) (lf 9224218816401005428890) (lf 52232641470487) (lf 811091)) (node (node (lf 56628540153895) (lf 138553498501216) (lf 56628540153895) (lf 56628540153895)) (lf 4765294659) (lf 9224371956933029675162) (lf 3260675))) (node (node (node (lf 99516071190675) (lf 3424585) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 58829979639883) (lf 1585320401323032608)) (node (node (lf 1269787) (lf 3506557) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 1513254010252525640) (lf 131407546245323)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 972895731106496662) (lf 17114816747)) (node (node (lf 1035927981531660455) (lf 139653681234026) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 55531042021443) (lf 68725987057693) (lf 3260685)))) (node (node (node (node (lf 13423149193) (lf 3195163) (lf 13423149193) (lf 13423149193)) (lf 10994736874783114616866) (lf 1630279) (lf 9298167940976811278492)) (node (node (lf 47832447049751) (lf 3178845) (lf 47832447049751) (lf 47832447049751)) (lf 12148170915) (lf 6241755211) (lf 59930162520101)) (node (node (lf 981886983952621714) (lf 138548666662936) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416622745) (lf 14698586323) (lf 130307900350637)) (node (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (lf 12819325111) (lf 123709622395033) (lf 210015244632158))) (node (node (node (lf 1543675923) (lf 3309867) (lf 1543675923) (lf 1543675923)) (lf 7315234859) (lf 127008023044291) (lf 69825364418591)) (node (node (lf 963870386419859607) (lf 3457383) (lf 963870386419859607) (lf 963870386419859607)) (lf 11363464594523139899412) (lf 15906480325) (lf 15973802182)) (node (node (lf 10805813397) (lf 109963242962996) (lf 10805813397) (lf 10805813397)) (lf 11584825526706189451290) (lf 119311307530389) (lf 69826438291503)) (node (node (lf 125906229436579) (lf 125358956118106) (lf 125906229436579) (lf 125906229436579)) (lf 12819341497) (lf 138003676373211) (lf 17114800353))) (node (node (node (lf 7748434236364146507923) (lf 3277117) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3154468903) (lf 119310502125705) (lf 140202699579599)) (node (node (lf 119309428007063) (lf 3408249) (lf 119309428007063) (lf 119309428007063)) (lf 11437260579666835947542) (lf 14966989007) (lf 61030211084387)) (node (node (lf 6375858207) (lf 119858981978166) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 1540278906820018198) (lf 2056403)) (node (node (lf 96218610196643) (lf 1867876) (lf 96218610196643) (lf 96218610196643)) (lf 5033746499) (lf 1810525) (lf 3416479))) (node (node (node (lf 117110136283283) (lf 3178833) (lf 117110136283283) (lf 117110136283283)) (lf 167129056133164) (lf 120410416455883) (lf 15101321377)) (node (node (lf 10404224882845128286226) (lf 3441023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136281) (lf 123709085556937) (lf 131407411765419)) (node (node (lf 1297089471455674396) (lf 136351925076026) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 139100906021021) (lf 119311441764553) (lf 16846250171)) (node (node (lf 3825541157) (lf 138555109113976) (lf 3825541157) (lf 3825541157)) (lf 11953940561512800755778) (lf 123709890978005) (lf 3211535))))) (node (node (node (node (node (lf 141841429446674) (lf 3178773) (lf 141841429446674) (lf 141841429446674)) (lf 97318121824393) (lf 125907840311491) (lf 121510733455517)) (node (node (lf 810733705035423890) (lf 3424597) (lf 810733705035423890) (lf 810733705035423890)) (lf 1466419) (lf 120410416439491) (lf 6778806307)) (node (node (lf 102814874558611) (lf 100065759117336) (lf 102814874558611) (lf 102814874558611)) (lf 12416639157) (lf 1728595) (lf 1126030764498567338)) (node (node (lf 15100813469) (lf 123158724870216) (lf 15100813469) (lf 15100813469)) (lf 16980091037) (lf 123709622509721) (lf 208915598770268))) (node (node (node (lf 1417373) (lf 3211553) (lf 1417373) (lf 1417373)) (lf 129205167038635) (lf 56630687883331) (lf 69825498701915)) (node (node (lf 118207768879251) (lf 3375457) (lf 118207768879251) (lf 118207768879251)) (lf 12550824099) (lf 6241755205) (lf 15369535652)) (node (node (lf 6241361947) (lf 116559507521576) (lf 6241361947) (lf 6241361947)) (lf 12416524441) (lf 14430134419) (lf 1135037413930598604)) (node (node (lf 1351717) (lf 139652204838996) (lf 1351717) (lf 1351717)) (lf 12819292319) (lf 9150593986187843240088) (lf 17114816735))) (node (node (node (lf 5570224147) (lf 3473717) (lf 5570224147) (lf 5570224147)) (lf 11611234469) (lf 1035945575865442498) (lf 123710025195679)) (node (node (lf 10330428900450345598996) (lf 3309933) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101716973625493) (lf 5436465223) (lf 8121016421)) (node (node (lf 14832607389) (lf 125356405981236) (lf 14832607389) (lf 14832607389)) (lf 105015911276699) (lf 121510330671253) (lf 140203773485263)) (node (node (lf 810742502202319010) (lf 138553095848026) (lf 810742502202319010) (lf 810742502202319010)) (lf 1548473) (lf 138003542139035) (lf 2040033))) (node (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 936859236700815496) (lf 9371954918371161129118)) (node (node (lf 119309428007061) (lf 3187075) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552530086) (lf 14966972615) (lf 61030076801067)) (node (node (lf 10671579287) (lf 1490998) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 122610110881943) (lf 25233924152)) (node (node (lf 127005875314855) (lf 1884262) (lf 127005875314855) (lf 127005875314855)) (lf 13624729795) (lf 68725718605909) (lf 3383707)))) (node (node (node (node (lf 13020446866) (lf 3211543) (lf 13020446866) (lf 13020446866)) (lf 792726454291169416) (lf 125908377215173) (lf 139103322218709)) (node (node (lf 954862087519273109) (lf 3408215) (lf 954862087519273109) (lf 954862087519273109)) (lf 3557187603) (lf 981897982156300482) (lf 7181459523)) (node (node (lf 120407194820755) (lf 117657945423896) (lf 120407194820755) (lf 120407194820755)) (lf 12416639145) (lf 5704933395) (lf 68726792478765)) (node (node (lf 2885984291) (lf 136352864600136) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 123709622493385) (lf 1711436585126035516))) (node (node (node (lf 385055) (lf 3326241) (lf 385055) (lf 385055)) (lf 129205167022243) (lf 118210990497987) (lf 53332690001951)) (node (node (lf 100615985488019) (lf 3514795) (lf 100615985488019) (lf 100615985488019)) (lf 31339638579221) (lf 13758980293) (lf 7449927779)) (node (node (lf 6241361941) (lf 126455112319016) (lf 6241361941) (lf 6241361941)) (lf 9150418326558640242840) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 55528894308389) (lf 126458199326806) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 51133398278171) (lf 17114587327))) (node (node (node (lf 12013707411) (lf 3408183) (lf 12013707411) (lf 12013707411)) (lf 15906250925) (lf 4899512329) (lf 140202833862863)) (node (node (lf 88520954929301) (lf 3482023) (lf 88520954929301) (lf 88520954929301)) (lf 828761849185206420) (lf 6375989323) (lf 8121016361)) (node (node (lf 2214846487) (lf 136351522422836) (lf 2214846487) (lf 2214846487)) (lf 9224227824150620029098) (lf 990909030104334484) (lf 1076488969238724782)) (node (node (lf 1026919682631073957) (lf 128657893703776) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1450145) (lf 120410684874907) (lf 3195139))) (node (node (node (lf 10182836931263069331474) (lf 3162439) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11745452199) (lf 1663051) (lf 1585320401457348688)) (node (node (lf 7969822186296669536392) (lf 3416479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855784546461073558) (lf 1712209) (lf 13355929156955920744490)) (node (node (lf 14966579351) (lf 116560715481146) (lf 14966579351) (lf 14966579351)) (lf 12685107373) (lf 122609976533143) (lf 16980599019)) (node (node (lf 127005875364007) (lf 1917034) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 68725987057749) (lf 3178765)))) (node (node (node (node (lf 110512261243017) (lf 3490073) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 1026937276696404162) (lf 9298167940976811344076)) (node (node (lf 47830836387863) (lf 3391835) (lf 47830836387863) (lf 47830836387863)) (lf 3959840803) (lf 1679437) (lf 7315693667)) (node (node (lf 981871590655615122) (lf 126454038577176) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 6107586627) (lf 13429788191944442740780)) (node (node (lf 6644129827) (lf 119860995244116) (lf 6644129827) (lf 6644129827)) (lf 69823216672815) (lf 119311307448473) (lf 1139548160517701820))) (node (node (node (lf 1695903) (lf 3457321) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 127008023060679) (lf 52232909938719)) (node (node (lf 819742003801809042) (lf 3309923) (lf 819742003801809042) (lf 819742003801809042)) (lf 11363464596172608782372) (lf 14832771277) (lf 61029808365639)) (node (node (lf 10537361557) (lf 139649252048936) (lf 10537361557) (lf 10537361557)) (lf 33539064487963) (lf 1531270608053633044) (lf 69826438324303)) (node (node (lf 125905424130211) (lf 138552827412566) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 12765561280206010400794) (lf 17114833145))) (node (node (node (lf 14161207443) (lf 3391803) (lf 14161207443) (lf 14161207443)) (lf 8707709976289488486564) (lf 110514274869385) (lf 122610245099679)) (node (node (lf 88520954929289) (lf 3506547) (lf 88520954929289) (lf 88520954929289)) (lf 34638441930775) (lf 7449862223) (lf 6778593321)) (node (node (lf 4228112411) (lf 109963377180726) (lf 4228112411) (lf 4228112411)) (lf 9224227823600260169882) (lf 47834326425623) (lf 811059)) (node (node (lf 56628540137507) (lf 139653010145376) (lf 56628540137507) (lf 56628540137507)) (lf 5033730115) (lf 9224371956933029609626) (lf 3293443))) (node (node (node (lf 117108257235091) (lf 3457353) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 12175256455500821782594) (lf 15101321437)) (node (node (lf 50031738724379) (lf 3359103) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 114912858317001) (lf 131407546245291)) (node (node (lf 53328528793625) (lf 126456320278586) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665309) (lf 999917878962077846) (lf 17114816731)) (node (node (lf 1035927981531652258) (lf 2031736) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 46734412161093) (lf 68725718556749) (lf 3293453)))) (node (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (lf 102816082665643) (lf 47833655337027) (lf 9298167940976408625308)) (node (node (lf 10256632915856673923090) (lf 3277149) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12148170899) (lf 7315497035) (lf 13134568224772871192612)) (node (node (lf 1286173) (lf 139648178307096) (lf 1286173) (lf 1286173)) (lf 16711622837) (lf 14295916739) (lf 139104127639757)) (node (node (lf 11476983971) (lf 128657088397396) (lf 11476983971) (lf 11476983971)) (lf 12819325103) (lf 136904298930329) (lf 210015244632126))) (node (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (lf 4094009381) (lf 127008023109831) (lf 105784551419033653416149022)) (node (node (lf 963870386419851410) (lf 3391851) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363464596172608667668) (lf 15906611405) (lf 15973802150)) (node (node (lf 12684894365) (lf 116560312827956) (lf 12684894365) (lf 12684894365)) (lf 11584834533905444192282) (lf 121510330785941) (lf 13503516619794991923246)) (node (node (lf 99517413531813) (lf 126458467762266) (lf 99517413531813) (lf 99517413531813)) (lf 1564861) (lf 122610379350171) (lf 2089209))) (node (node (node (lf 1220629) (lf 3309885) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 119311039013061) (lf 140202699579551)) (node (node (lf 88520954912905) (lf 3424633) (lf 88520954912905) (lf 88520954912905)) (lf 11437233557518980268054) (lf 16040730831) (lf 61030211084331)) (node (node (lf 10805829787) (lf 123157516910646) (lf 10805829787) (lf 10805829787)) (lf 68723570860085) (lf 1540282755446259734) (lf 2056371)) (node (node (lf 100616656707747) (lf 136354743648356) (lf 100616656707747) (lf 100616656707747)) (lf 6644359235) (lf 53332555817045) (lf 3449251))) (node (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 129206509478091) (lf 8302034753247350751392)) (node (node (lf 10404368998033204142098) (lf 3473791) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 114912791199944) (lf 1126030764565946570)) (node (node (lf 10805829789) (lf 138550948364346) (lf 10805829789) (lf 10805829789)) (lf 12685058221) (lf 136903762043093) (lf 16846119099)) (node (node (lf 89462576903014139050622984) (lf 139654620758136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 112713432342723) (lf 123709890977997) (lf 3244303))))) (node (node (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (lf 97318121808009) (lf 125908377182403) (lf 139103053766861)) (node (node (lf 954848893111279762) (lf 3490133) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691421747) (lf 129206509461699) (lf 7181492323)) (node (node (lf 120407060603027) (lf 102264782405656) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974313) (lf 5839167571) (lf 1941613)) (node (node (lf 15100813465) (lf 125357748158536) (lf 15100813465) (lf 15100813465)) (lf 139100905971885) (lf 136903762043081) (lf 208915598770236))) (node (node (node (lf 1679517) (lf 3244321) (lf 1679517) (lf 1679517)) (lf 102816082649251) (lf 56630687948871) (lf 53332690034719)) (node (node (lf 100615985504407) (lf 3408225) (lf 100615985504407) (lf 100615985504407)) (lf 12550824083) (lf 7315497029) (lf 129757741613220)) (node (node (lf 2214830101) (lf 117659019165736) (lf 2214830101) (lf 2214830101)) (lf 16711622825) (lf 14698569923) (lf 1135037413930598572)) (node (node (lf 29139809902627) (lf 119861129461846) (lf 29139809902627) (lf 29139809902627)) (lf 17114325175) (lf 9150593986187843141784) (lf 17114816703))) (node (node (node (lf 5570256915) (lf 3506485) (lf 5570256915) (lf 5570256915)) (lf 12684992683) (lf 1646665) (lf 123710025162959)) (node (node (lf 10330428896601853558792) (lf 3342701) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103915996881045) (lf 6376005711) (lf 6913040457)) (node (node (lf 8117414157133615939732) (lf 126455917625396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 990910679573217476) (lf 140203773485231)) (node (node (lf 1026915284316102818) (lf 139652607492186) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1548465) (lf 122610245066955) (lf 139654890193120))) (node (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 972888033719779464) (lf 9371954918370892693662)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530070) (lf 16040714439) (lf 13355938164705535475786)) (node (node (lf 12819095707) (lf 136351656640566) (lf 12819095707) (lf 12819095707)) (lf 11658617006051033448476) (lf 119311441649815) (lf 16711884985)) (node (node (lf 100617059360931) (lf 136354877866086) (lf 100617059360931) (lf 100617059360931)) (lf 14161600707) (lf 68725718605901) (lf 3178761)))) (node (node (node (node (lf 40134926082057) (lf 3227927) (lf 40134926082057) (lf 40134926082057)) (lf 828755251310133384) (lf 125908377247941) (lf 123709890928797)) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 1053955576194228418) (lf 7181459491)) (node (node (lf 120409073901723) (lf 119856968712216) (lf 120409073901723) (lf 120409073901723)) (lf 12416639129) (lf 6107619411) (lf 68726792429645)) (node (node (lf 6644080675) (lf 138551887888456) (lf 6644080675) (lf 6644080675)) (lf 69823216705591) (lf 136904298930389) (lf 16980599021))) (node (node (node (lf 647199) (lf 3178789) (lf 647199) (lf 647199)) (lf 837765199746654370) (lf 127007083520195) (lf 69825498701903)) (node (node (lf 118208171532435) (lf 3195235) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834773) (lf 14832738507) (lf 6913024071)) (node (node (lf 6241624093) (lf 1376296) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 51132995624981) (lf 1135037413527748780)) (node (node (lf 10773348923201055662114) (lf 128657222615126) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200551866551) (lf 12765570287955625001034) (lf 140204578824415))) (node (node (node (lf 14161191059) (lf 3424567) (lf 14161191059) (lf 14161191059)) (lf 12684992677) (lf 12101424440460528091144) (lf 140202833862815)) (node (node (lf 84122774184073) (lf 3359091) (lf 84122774184073) (lf 84122774184073)) (lf 846776247694688404) (lf 7449731147) (lf 6912811049)) (node (node (lf 4228128799) (lf 138550545711156) (lf 4228128799) (lf 4228128799)) (lf 9224227824150620029082) (lf 990910679573102740) (lf 1144045712696787118)) (node (node (lf 1368103) (lf 1835104) (lf 1368103) (lf 1368103)) (lf 855787295642878112) (lf 9224371956933029675210) (lf 3219847))) (node (node (node (lf 10182981046451145187346) (lf 3227975) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819226795) (lf 58829040083011) (lf 1585320401457348640)) (node (node (lf 7969822190145161576584) (lf 3441021) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 53331750412361) (lf 13355938164155175485482)) (node (node (lf 14966841503) (lf 117660227125306) (lf 14966841503) (lf 14966841503)) (lf 12685107357) (lf 999917878962176198) (lf 16980599003)) (node (node (lf 819750800968704162) (lf 136355146301546) (lf 819750800968704162) (lf 819750800968704162)) (lf 46734143692867) (lf 53332555767837) (lf 3195149)))) (node (node (node (node (lf 11275534473) (lf 3522841) (lf 11275534473) (lf 11275534473)) (lf 58827831877675) (lf 1026937276964839618) (lf 8265136760400524181660)) (node (node (lf 47832447000599) (lf 3440987) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 5436448843) (lf 6778806309)) (node (node (lf 981886983952629915) (lf 1245208) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297241) (lf 6107586579) (lf 139104127639781)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (lf 69823216672799) (lf 136903762026649) (lf 2089087))) (node (node (node (lf 1695919) (lf 3162411) (lf 1695919) (lf 1695919)) (lf 3020251173) (lf 118211393151171) (lf 69825364451407)) (node (node (lf 963857191877664914) (lf 3391845) (lf 963857191877664914) (lf 963857191877664914)) (lf 11363464596172608782356) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 12684861595) (lf 100067638165556) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 1531274456545656852) (lf 69826438324271)) (node (node (lf 99517413499043) (lf 139652339056726) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833759) (lf 12765570287405265141786) (lf 17114833121))) (node (node (node (lf 12013756563) (lf 3440955) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 119311039013063) (lf 140202699612367)) (node (node (lf 119307817394327) (lf 3252619) (lf 119307817394327) (lf 119307817394327)) (lf 34638307680279) (lf 14027448523) (lf 8120770601)) (node (node (lf 4228112407) (lf 116560447045686) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 1540282755446358086) (lf 679987)) (node (node (lf 56628540203047) (lf 126459138850916) (lf 56628540203047) (lf 56628540203047)) (lf 5570601027) (lf 9224362949183415074970) (lf 3326211))) (node (node (node (lf 99516339626131) (lf 3195211) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 12175328513094859710530) (lf 15101321433)) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (lf 31339772715033) (lf 123709085573325) (lf 138004616011979)) (node (node (lf 53328528777241) (lf 128655343566906) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021045) (lf 999917328870719638) (lf 17114816699)) (node (node (lf 1384489) (lf 2064508) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 68725718556701) (lf 3326221)))) (node (node (node (node (lf 630813) (lf 3277083) (lf 630813) (lf 630813)) (lf 129204361732267) (lf 47834058006599) (lf 1826911)) (node (node (lf 10256777031044749778962) (lf 3342685) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12550856883) (lf 5436448837) (lf 130307497435301)) (node (node (lf 2214830107) (lf 98967321215016) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 14295916691) (lf 139104127639725)) (node (node (lf 12013854883) (lf 1736788) (lf 12013854883) (lf 12013854883)) (lf 12819325087) (lf 136903761928345) (lf 210015244501054))) (node (node (node (lf 3422724115) (lf 3375413) (lf 3422724115) (lf 3422724115)) (lf 7315234853) (lf 963883583378350274) (lf 123710025195735)) (node (node (lf 1253401) (lf 3441003) (lf 1253401) (lf 1253401)) (lf 101716973740181) (lf 8707854109071898132676) (lf 130857387475110)) (node (node (lf 14832378013) (lf 117659824472116) (lf 14832378013) (lf 14832378013)) (lf 103916399648939) (lf 121510599237829) (lf 140203773485287)) (node (node (lf 125905692598437) (lf 128657491050586) (lf 125905692598437) (lf 125905692598437)) (lf 1564857) (lf 121510733439179) (lf 2089185))) (node (node (node (lf 29138736029715) (lf 3162431) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 119310502109321) (lf 9371954918371161194702)) (node (node (lf 119307817394325) (lf 3449251) (lf 119307817394325) (lf 119307817394325)) (lf 11437260579666835849238) (lf 13893198023) (lf 59930565173323)) (node (node (lf 10805829783) (lf 125356540198966) (lf 10805829783) (lf 10805829783)) (lf 68723570860077) (lf 119311441748167) (lf 1728691)) (node (node (lf 127004935774371) (lf 138553766936676) (lf 127004935774371) (lf 127004935774371)) (lf 13356277955) (lf 53332555817037) (lf 3482023))) (node (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (lf 11879702697) (lf 120410282221763) (lf 6913040483)) (node (node (lf 87421711769747) (lf 3506559) (lf 87421711769747) (lf 87421711769747)) (lf 66524279119913) (lf 123159329751244) (lf 1126030764565946538)) (node (node (lf 123705863954589) (lf 139650460008506) (lf 123705863954589) (lf 123705863954589)) (lf 12685058205) (lf 119311441764505) (lf 9372081034554964132026)) (node (node (lf 97318121824421) (lf 139654889193596) (lf 97318121824421) (lf 97318121824421)) (lf 117111478853827) (lf 123709890977949) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d82409c8df10252f763ab853290e7237c4394bc18af62f025edc1290cdd2f6603d82ca970700240288b8297af1d8c3e34bd580ae044a5e9c009087602d42bb4bd1853e1d825e7c325079d223e3c2888f11dd2f360ef86bc97970e341724bc98ef61d82447c8df111e155a5e3c29d0ec12f1628c856e8a57001c005852a94bf0b6c52f82d88ffb1ff40184bc380621ffc464882902f122ae45688aa978314645134bbf801204445c145c18b821d825dec75f091628dc1a485d89777146c3b04b098a1e2e42445cb0905691f9644587e511d21e225dcc35d0f112ede047805a976b0d5c3c44bb38ea21bf25d8c299069d2ebe14b8760975b2c9c3c44bab964e1e6a5d4c57d16152e9e56188a6974b0a843b04ba381e616c25d0c07b059d2aee0558aba950b2a140184b9f886a161c2344b9d8b0e1da25cdc06905712e6647d884f91be213a45cc8df11712e5e055830f01dd2246093866e90a322444568850972b223447688d091bb141c21083f70aae293c29847dd8eca19bc3ee88dc963f2c7c5c44b93963a23625c8c0970ab12e365c682b6971f141c2984b8d963a20fa5c5c38d0f3d2e262838532970f07ac3614b8583d61b025c1c48f0bb12e0655482bc96ff18ac3cd478d8a0e17b42998b030f192df628887ca96f717b43c24b798e121e1a5bbc50b0a1a28d25bac28f0eb12dce3b8834c96e31cc435d47cd91ce1f3251dca3b00612dbe14382da96db019415b4ad380d22b4a3f6c7ed00452b16562876496d7287446e4b698a0e2d9e034853294730c043b247cb8f9628e25b2c4210aad2d8e47187e10a652b4603482b691971de42908ad08e7b00c439e88011142232a5b0c3e1095a105a5afc51b0ba52d7602980b496b70c345acc1e504212a8e1c28aa296af12dc25986a096ab07a43604b5383d21af25a8c30d05c92d3e25c8410969b12e420b46d58daa276a5a5c9b70afa269236ac98b0daa24ba5a4cb4913121b544964b498d8e1b244914a478c12291a5a3c325030e03ba5a2c38105952d0e21986ba957715fc55d4b41837a2cfe1408212967b076c1074b3b83ba0ba243ac8cd10e92ce63238b37886215d259ac7070d412cce0e786c2966307ac1744b2f871e2bfa596c1cf05d12cae3f2888b0aad2ca63c28b27952223a2592c4210c562bfc591ca870aad2c8646f888e963f293c2ab4b1d91ee222a58dc58b0ed1218601883990ffe23244304b198c221e52264c80b11ca208a263c4c709912c5e13f83ce91470a641b582c89007228c3ecc0310fb2200a57bc52115ed2c561ef844096271df43b04b118e721e6a587c7790ec12c36088835496170c443b44b0994361e22583c40d0d412c161d38ab09437286c4214b039436221256dc39b15b52c060f286bc95d30a7c1d78ae895ff18ac3cf4afd886a1aea57dca911149293613980388fbb1f7445448f5949a23d257cc62f0ce21326264879a908323b44204af78c7e15c245bc8ed116d2bd61938768902b22b440a4af3881a1a92578c7330d6d2bbe204854695db1f7446e481991ca2062575c79f09aa1e72574c777069d2b9e01880fd0ff6206e473881a95cb0a7c1b8834e95c7164c3b44ae18a3a101c23c83ea95bf0f141a74add8aae134c3cd4adb853e0b9a56cc2c70d4d2b5e0e086a295ab103c0154ad38a0e14d241ac29706160b9a3efc7df10692b4632884890bb12b3e2018546959b1c8c0154acb833208c2564c81b11ce2032563c61f0f352b1646d8ac391da23aa3edc7db11d61e22560c57d0ed12afe1de82c8957b0c2c3b44abb8a3215ca55cc2d9146220fa55bc777074228aa55ac6250f3d2ace30f857095630a5c18282e6955719542bb484b9556212a557c7310d79212628d8848955b2aa415a4aab8fca23643b24aa789161762424c5fb0ba51f8e3f1884891072a9c4414aa990822a9e3ed8aa591b61d92551c38300552a865498764910f236c476884105711f863f08886953f0ae454ec887115a211a54dc8ed11052a661908768952f0c6454ac1c104152a4e46c8a9191ee23d2547c6530aed2a362f087889067235c4194a8b866e214e3f28852951310d45404a87911e237c47d4a858ffa21be46b886e950710343534a818a3215ec2b94a6194c2210253fc29706160ba253ec4350d8129ee144835d056929e61be802a94ef14642be857094eb1a9435184bb082129ce2738a6894e31d2c537c4e7007129b6116870494d71a0438486e694d309dc01c4a67896209240154a658962175a531c21d06a1298647688da94bf026c04c81d69177233445d4a5d80ba14ca52dc3b30cba1eca52cc1110ba5295e1cf834e94ab025c16d4a5387ee14c2528c1d305b1293e4458a4d8fca2202525c5291493149c0064a478c0e00aa522c37b145d290e1528a41854e003251fc6ff0e0a094c51ec4b1005528ee3fd87cf80461f3c3f74a398f92001251bc48b0e0528d600280230f9223943f64a3391b228c647b884a945f1c7c38e802a945b122432b85ce94570a641b5834e94530e3c3ce4a27886a15ba512c42b144712141f541d783aa075c510c00500621f3447387fa943f1fec0184a1d8f0a286e3ee88ee94330f8437e4a178a462856292800c9427077c3604a11815615ca507c1e50d812836203854a941706cc1664a098102152a503c40d140b07043524a0393ea28064ed86c513c9) (ReplayFast.packedGroup 6 0x1b8c6794cf987260e4451d4cf78d022252406c7cd101a027267ac15707221e6c26987f30ff220244148cf70b6219bc07a8cf499ef0a242f185df0fda0d6415d8beb00760bf40374cf5866605e417e8bea99e701042db4a8587221e6c2698a85085133c6455855719d619b2002c3fb000a21aa675c3dd098a14cc29880630892127c6754cef85122252676ccd901f5047e0a68041023e03ea675c3fb10ce21b43e5868b085133a640787fc99cf0a840f84ce59956132644a88f881f3053407a80f902f2132404e4ce382f21f5c41444cb899610a4002887099c30fe42984cdf8cfe22524a0c9410c4224fa66ec82302f1336e2d88533110a225a66cc81b143d335e3378af90bd628ea48fc91f05f20bfc49b491f923e0bd44904cd599aa335c4dc86331351335e312862b134d33564ea89b70c42271a669c28f05b133464e885e11385333e32d865d0071136e26d84e508d128fe1168a3e999b020c1bf82ca999732ac4db4cc9812e1572663ccc712420c0c4824cc785f60be44804cc5881e1a9a661c27104ea068a660c1e90d8532fe4b3897b195627f265ec03709c232ee38288b5045d32e627284e107d532de0b680ba996b241c6558904937f27342f089be996727cc38489e0996332ac4b24caf82d2044a656c9ed0e12276a655c38f0f3d32a627487510cc700cc333465f8cc600d432f4ca78a3a1d82652c16d016d328e1ff8462994305b405e4c9f85361d8264ec2cb05a20a6c0e34c9b95c61b5264cc9c90bc226ea47bc90f012e256a458c8b111ee1e1264bcbd30c36151a5e9c54b0286151a5dfc29d0a3e1d82469c60111a52b9605882e691ef1e1c1ae89430bc22502476c08101d5239e1f0840311bd2346003829d11a1239650d87868aab155416e48df8dfa22d439748d792ce00340ce82e49167066445948d5835a29ea469c5b90c0a22d401548d180f6233e16682cb049e071a458c8b10f09232624583ea916b1bf41248704916709140e248b192e617844b848af8a462f4a450c77d177d218e1cd8ae48047218c011400590c60012416c86310591fae43187ea8063228401847d591421f52415c8a11055200646488008fe723243f947d791921f5a3e9c8c90fa51ffe46b87fe8fa3235c3e8483191ae20c2407c8d7101d201e46b88068fd3235c3f4469191ce1a4243bc8e710ed20e6473883890bf239442f483791ca20da405c8e5101522b646f88ae912b23b4468489391da225242ac8ed10a9208647b882090cb23dc449481790ca205a44cc8ad11311d6646a8758915f234c3ac4821919e1d62348c8af0d21200645986908fff22c434847f7916a1a42098c821026100c640080308fe71ffc01840238fee008a3f8c7f100451f5e3f98022800b1f5c00247d58faa00123e9c7d300091f463e88004992b1b3449781c10d962bcc4c54a6d8ef629b251fc77b147d2e0e2948b82977f14a45df4c938ef61bfa5dec77917792bc63438af0981f0a846074c3f865630fa5fdc30f17f52b963b88ae4945b1de45164c918ee61d82623c245188d323e18e88a2984b0c646124a5b8eee296a51bc779146d2fc62568bf0991b06cc0de8230905f19fc344868b0f9300140d787c911ca20ba645c29f1825322600a80ee990f12243814c85887a1b0a641c4890df9320616c8b990f3923365c8890a918323344604c7f8406119263ec3950f3931ee00a80f098f306fc1094c7795422dfa63ac6f90bad210e46f884298c706fc35148bd91da22f23fdc1ff0d791fbe633873500621fec47387ef18c61c34385802298e71c6437e84ad0d4123ae3b288eb11b531c60b4834e98df143c4c94c6d844a0d323fcc7f9006131ae124823098d308fc15a4c678be631961b2878898c71e1c3c2836506c617c40114c6184ca098c16c4c5f872e3176318879e80cb01941b282b698b704b415b4c579486315a62cc1990699315e085834e8feb008c45087f498ab18cc287855698a7050c33e410b82160032628c5e11329313e143809705e60b74428855c989b2b0c44647cd8f9a0012434c8e710d1312639887991891312e0258135011531262ae841b0d7d311e0cc81ca988b00540734c43833e06741a64c4188361aea61fc0150b3e03ba61ec5e10f0930ee04b890a98732a1c5c84c37964e1e1a61ac42f0d7523ae47688eb0f0d30ce2cf8768986313ec33e4c2f89621caa616c7330f3530ae116834c985310b42b94c2788021a82612c1c11145308e216856e9843194c3d94c1f8a421d8260ec15d0266062260dc48707d530662878994982f102c3504a3f86aa0d3409b8a3e8e4f1c1c37f47258e4a00a4393486d91ca21b260ac7790dfd304e0f282e498230a3c1c78338981f07ac1764c0d804e00943944c0b88661b02604c16b02de29da5edc8ef115217cc5ed8788980f0e5c602c63b0f3d300e3098611005530063148671098a155a5ffc3c5077a0b925fec2cd059205040434bfb874a029c17348d191a21d625fcc1b50d452fde2848a5297eb0a24143895297e714642be8548972b05ac2bb43e98ba617541f4848e93c719fc34089e296eb2dd45ca8b908ff323943fc4bf187c2123a5f7c759172a155a5f6c3a10f652046018809d0ffe23244084beb85120ad25f4c28714a92f9e5948b7e97cb1c243c24be38e0e1e125f0c2c50d49221646f8884943b28744424bdf9496)) (q (ReplayFast.packedGroup 6 0x1ac1ad838d0c3e02ac2b8858900360c3c29080ab0aee0474173875d05420a8c04580e702e604c407985d915530f940064021915235e44c68919061e00824c6c2ff1551008601082ff13e900860108195131935e631589b1072218bc318861f1ae61fe43e7882302f219cc27889170a4202ac2b88589131535ce1c98391143d34061478d009adf16546b24d31818219ba66ec51901560bac17382a1054634c40064c518bda314244fcd490cde1fe40938cdc913b18946a4866d143e1f3c3e684970a2a16ba44dc5e10c4a2ee4593879e82a7054c02080fc90032b145dc45f982ae053c064444f89de107c227423b8bf21f5c44e404789520a241ae85f91136227c44e88190046342c11d870d107e0cec07e80010006011c366880110412a2e48f83011ade2402409c3a3007100be43e828906ba2ee43c385f1151634fc3cf88fb11f223fc409884310aa22ac15b8339007a1f3c01787f09a7f35cc43ec28906ba34fa017cd3310fa201c0178153029601bc33880c9001e13ca69fcc6711de23a442188531a7d35de2d5828906ba35dc3cf88fb11f2210c4278ac310aa0b6c5dc833902a617c46994d778b560a243158d7315ce264c561890b0a42162c41e4d7598ce286c0324ae78c5e18c4144835d1ae623bc474884310a62a4415b8339066e1e7402f8ae69ae718bc318828906ba2ee43c385f115161f3c3fa8a1f118a35cc3ce88fb11f2210c42a8d33067135ce144835d0e6e097c19b871310ae210c46a4a8b85122a2a6b8c8f3115619ba68dc5f11a3502762ae8557008a02726b7c61f0c563494493403b8076144c2ac4d3b8f9e1b8450f46e783560aea0fdc1fb057511be1c8839305120d7431787990ffa287c3e887cf1a7611bc385868d0dcd35b62be859712191b863178d49098e17c467186708d5b1b8410d469187220e4c3f98a1f103e2ee42f8835d0f0e319c1c8839305121f3c3f7823b0e220cec07e80470002000c41086ad0d2135ae4ab890b1ab2264a6b4c30f1319211e4238815018d359e47d8857177217c4633839107260a241ae8beb1a1634cc0d387cf0fea0cec50f883b0c5e086c3f7879a832b0e441c981949acb10342a34d6397d6342c6b0c1a7146906563b288db1082342c3e78a1f0c5e06526afc4070a8d34ce1448d0b056e1f5c01e881f01f9065647d88a9104a065450f4aa9955234ca372c62f032b131c0bc8670803b0a2447788e9108622b44298339066e0654372821b003a06ac07e806305752a2e685823b151620fa6aec6e50435356e03582ba9ab314842c58d229aab1434031853295bb18e456e4b238c722c8c5884d518c3e18ac493852101560b9c2bb857105420a8c2c4800d124610ec365892c93cf0bfc144835d11b62364561884110aa2ee43c38d3317d6350415b84a9034e018c29787ed0fe21f444108819106e1a3407e821b067526361c6861f0c5626cc29080ab0ae20b9c2bb858905420a8c006898d08761b3c4f34d498c5e35221f8c7f9143e34d41f88cd716c50fc603380610fda0fc43e64d4f8d0a1a0c3e64d4b8c56350a66bc50b0a1a1f32559c19d045d20f642688f905b61e7c0478ab2903b1d9446d88411a16350447188ab11b22a440d382b31aa20e4c1c8879903f91f9e28389b68fbf148412c857704f7194401c42638b1210d42b94259887a00e20fecd4b02f2335a008c2890eca236c42082b900d2018c6858d4111c622ac46c8a9111c21f7c42a879d0f3e18c431782591a9e1fe450f87e7104620f43f6881b1a6a05e407e8673067a13c40c8801104f607f212cc25904be098c0fe833d01fa1b5c40e87e900211fde44a853507b21fda6a7c76511b62a6c6a742b38eca2364548879f0c5e18c43ce88db1082350442a8a9b034e0a246aa8855153606ac0d381ad051217ac69a8b770fea287c44a87370e76097c3fb83d9066e0acc29a4d559a9a355428585311aaf0f6444a4d558fa61f4440f87fd01fa097c19e4d538ff2287c3f68d3507f214da6a8c76511b621046a088d915222a6c3cd879d0c6218bc1c88d4f8ff21ff450f87ed1a6a0fc43e88d4d8a1a018c5b143f18a160fc42984ce985b63184674809e9a97208c41287f91a6a3526263866c9a8f0ca418889049a8b338c3374d438a0e15626a0c28906b601ac15b4d3f856e048419c4d3d8dd212743774d3b903620e410d833b007a03f269cc71b0d4d2b9e12f8ae69a6f13845f84b6396c61d9269ac5ef0bd61f3a699c2ff1a170a246854b77834e06ac5bb4d318ae615c421d84370cca00cc0f847e38bba142414482fd00d22d9c440888910ca1f8c2d88333056d2a7e0348a9f16cd34be0cc86a69a5b17ac68d4d2b815603aa694c61f011e29da28bc5170fa1349e224866c9a4b14642bf8d23815615c2690c68d0a2a225268fc57f0a8d34762ef8d1b89e219b268cc1a50d45345e5e08a8915fa13a40b686649a2b0bfc3b24d1387da344635286a104a20712687c75d061e343605582e69a170d64684c1ab056903de28b851501ee2882683c31112a933c628388fb11fe22145908cf111592cae59588d89a0b0fb40d286a49a072a1c3cd4d01871e0b6a67fc6870e66225467ec8f90f3533ee273843e99e72e444b247ff8a3a101c1f546e385fe1e7c1c883930f361d4c3b288d911c62c7445585570ab20f7435a84d319ea1ff40d387ff0fa2) (ReplayFast.packedGroup 6 0x32ac6a38917089f165c3b4402f8b5600442968af906ba0a2417e8d75089e23ec47c88431586215453d82b71a162ee40178787034e017402f85db0be20e4c1c88bf31a661fb419d88370d5a22544d885111ac5113e0088af90b56113c6558965175226c2227ccab12ca0c4417e82890f3e1e6c571873106ba262c0078691108621cc59086cf14f6235415b89e5034a069c4ed805f0d761a9420d83ed0aae113c28885de8d230d7442b88ef1ace1e1c422883f19361c1c43a86910d420fb42274d7d865230ca6bdc5070aad35e618b8c329ad3161c5134d3590ca229267ac4d909fd33762cb83290ed11b9e14483590dcd2be600889818f8227da405c59710030c5c3b447df8b263592371c4df091d04c609885ce8bbf1f346b9401180221e043e344978bda20021adc3a304b10cce21d800c856714a4151876081eb178c07a419593de1a044ee4011802227d449788fb15da3452008c011139d03d607a85b0802327d43e38011125d04c60b485d681ef10ec35d409d83da1af2008c01102620acc07b879f071a32ac48b8965013a197c2bf830f19b9027628d879f05fe0e441c98cab1a2a236c46c88e315da210458e88ab06b6065404e87f3105205e40d6c671094219ba04ec9650f3613042698af902f2208c405809d1362195437140f785fe1e7c1c88a39131a236c4718841112622ac5b681ad13821f7c6b987cf0bbe19b424b85af0b660ccc07b81a717d51f7e32f84c1162219940b686d713162a244f241ad835a2074301851b0af6359465f46e38ede1cc458889e50ec20a8c150800d087600e41eec1ed0d8506b6301876f1472238c45588d9163a236c42082ff0f3e1e6c14489b107ba134c39a8af90aba030415b82b906ae06b44f683f113b50f764d8881d1ae6180c3b7851b05fe28e446d884111b22c7445e80bf051232fc206854d00ba316c15b82b90bae0d5c19881a708da1e541f883dd0e0e15644f687530dd90f7604887cd0a2222541ee855685670bfc098879f002214b414487df13020acc4e087650a1e236c46c88e3112a21044498b1d11561b8c2ab8559035a33d24c0c9c1103a14b4223898113622f045424b7783ce0b92542c6cd13c9260651c88d9163a236c44988410f3e0e4c3cd82890a1e22542ab86e30d061ad454247df85fe0a24197851b0ede180c5af8b771472236c42087df017e316c2a689810b4e103465fc6d313b5316e09a804b01092dde17f8289065e245c3b288db10821f7c2ca881c86b71e7c1c8839305120d6c0c5889f056d04c609889f4951704d42a641318c56187c0088131126626d454589e917821b5c4c74a8b8d9a24ca098c92f02620044180876511b6210431289c10602187c144832f0fbe18ac4d889818af6207636b898a8fbf146c3b786030a8e15245af85cf00ba04d4025811307c212b415b803506ae123c278ca2f0f2904c600887c709e218944e085db0262187c3b78b5f01e6146c2e7862b065e2a2c49389010eca34942bf88db1242151c2a4885518220f84256807f00ea0d5c0898795006a28bc247413185fe345446c8a310c3e18ac3ef86d70261062e144818a89e318944e0862b0c3e0a2428d84f11266246c4da82ff1a2a34942bf88d912d228c41c782db0fc7023c2b844f18c3e180c3b78b5f01e624bc17f8d1511b6238c45588d9146221544c6862b0c5e18c430f82890fc61e7419c833d06b6097c50f87f30f9e20a40bc867309e204c609889b11316334c5e087f783a627923f1c62b0fbf187c159c38f0263245c4b28d25136100464e78011004204c449741fd80d22d8a098c81d133e1e7c3f18d69138617bc2f581fc804318944e040118042004449781310566267a1f8c7170f290ace2f785eb13ea07f603482fd0f3e0e441c9879b051228e44c688db1536210415c81ad034e0fc43fa8b110e6a2ddc3fb41318262267a0c5c35b18b504c62f789f50f3e0e441c9898d026100462ed82890c3e18c4317862b002224cc4988925124e1dbc29085cf0ba603cc625818b12020c0451c806911b6210442a82b706b234d46b982b30f39062e31589270c5e18c430f81fd0f3a0acc42b8aed0eca062c48f42b3867a0ce411c825f1a6a287a0fec38f13022482008c2b30022267a0c5c521015615c40c58576802316ac4fa862f0021062e2c483e509be006c22080ab061e039c1e187de8023263469a8d73002100861978021031632ac65f892112ae35e40fe418b851218c4317862b1af624c44928921123e1d941c78a291a9a236c46c8a9b108228c46748cd318c201a45b38a1f0572062c66b4d7b8566267c2d589f5002235461c78964804300846a8892f1af3267c6b4c79f07220e4c4fa8a3907e2238c4558d489aa30acc4974d418e2e1a9a159c2b3133d2db6144835b16d90ace2d58d4113ea01a417e82891472236c42082b3057135061c8862f0c6227d41f8c06905fa0a2451c898d11b62a6c42082b9034e0fc2010c021125d26061c6830f1aa10086010881d933e07f44fa47df8a4202ac17382eb181e0a8c0f6800d0fbe10ec55541fd8f3e0e441c9898d1a8204c668a88e3115607f2010c61f0c5600844d0890b1326148405585710b121b5c4c04021804216ac4fa801185fe207400840219ad204c40104d6995da34546b48918826318ac6a08919026226ca6a0c2ff0eca29846a041318a42))) (q (q (ReplayFast.packedGroup 6 0x21271bc2cd009e2ff22efc3d30bbd38d60a2813906a138ce25d84129c6318cc3cd4e2f8b2a0212716c137022538ae122822e9c531d741654e2785960b3c19081c69c4b18ac3364e238ab613442ac4c8b861a0e6c6454e2183520a2c15c4e1f874e387618682ea9c37025c062489f913e29ea6e0c77b0e86370270cc165016d385e2108e158a1e18842ab4e1381660bb2708c639162138362878e0c9c1f13b42324b2d811e2cb2706c6330ab1382e319879e9c13143c31085589c0f17b45c74e058b9e13a437e4e038e8a195c3d94e0182f605460a781510f3d37fe18780ab15b52bde055858515ed37f6176830f016d37ee01980b69bf309cc0f84df78e0e23aa6fac0971a8537ce2f287889be314242f285329bdf17b45dc4ded84560ec41aa4d618356358220fc639083e155a6f5c7710f2937a63cf8aeb0c79379e3108b90989f074c2108c4e9bcb1cd43fc4de3872e0b6c0ac879e9bc30e5c04982da97271d945c9855a9bbf180c6eec51b0a99376e312879f0b620e34079834e9bb319fc5f74d818b3a36021ddc2cd07760b3a6ebc2f5092d11d61ea84749bab026c2ac4dd38fae216c1b34dd1904223626e7c35711d537361b5834c98bb09ac141439387263172250c49f09422e3a6e5c12f02562e226e4c5890ae109e613f82789b8f0d744754dc583c20e8c1754b6b96d61d926e1c39518c21e726e0c22b0dfd1a6656187851536225434c85309b7f18742e74dbd82de05a41a84dbb8d061a143e548e591ca0ada423c84705712e362838069171a2e426dcc46719ea11aa6dbc82111d136d62838b91149e2d9a6d9c741197536c627085d69a8f15e46a34daf8e361c640154dad81321f426d5c08105951cb601380250e5936a61f384d90889288621284271441369e1c38389005536961ef844484b709241a94247869e091c1aa419184b6064410c4da397620d4c1378c6a856b1d5415a4da18eee0ebc1a64d9f83821c6c38c82c9059a36760a0802a9b370d8c6ccc7110f0d365e342828b1129365618582e49b270d742f28a9d856e2a742994d918636228a6c7c65b0e921eca6c6c1650169098616d826105b9362e0f28315041d017e02f828d056d36262a4854b028a2b526c3cccd14f1361600a846699771d7465d4d83881207ea6c0c18701e118de31b8b109aff15cc2728b149aef18dc3cd4d758a1216c268cc0490109342e023892e94c301a451c8a61056d08de0c682370435279e214855a931b063c0d748c59a320aea42bc5070ab21b765c98764808f097c3e280468317215c47d86dc808f342c12f8d7506ba0a2433589f505fe1b4c68a898d11b62364561884110aa2a445dc8787031612a43fa88c50e26011c36ec3370dba1e72023c8db15862ee41ae87870952210417f818b10aa1b4c1c9839119f218dc4f380469aeb342c1ae89f505fe1b4c68a898d11b62364561884115222ee43c3879f0f36062c2548cf90fea1cd446287129ae323ec5908d428fc3061c3f04d2b91d221942d747e1861e34aa3acc7e10eb135b66b68a1e9007146c2fd85488c7b200c31e4d6d9a9e20826b5c7c504bd359e34787d09ac7192c6adc64700712b363908acc9ab3353c44a4d478a3215225cbc1870b0a2e5a69fc687112934ce011887e9a17342c12f4d318b1a17ec28d8d64944f16045134d0b8f8627da5d3c5f306c21e225bbc2a116ed2be64548bdb1a361fb2573cb21110a350c0608b8895a31e6c564c8fb11fe221459088ab171234c46a14a1b847e1e1a478c70d0f0d097e12f894a913b0f84256841290fb316c2a6487383721a8a373cd71177111be3f487f0883b142429843f1883a177a12fc01113f107ee28c857b0a8d069e28d86030a9100be3b683f0802300444e7401d95862132008c92f15f2004401781fb11360d7443986310c5e11bc2f68bb911d22a443ce828911d2214c19b825f067223bc42180310fe6287c41d881f003a143466b80fd034e356a237c46f10e618ac30f889b132a1b9c178887d1aed21ce3cf88f9158621ca237c46f113a1e7a44fca1b1771227617e82891aea226c573446f85120d7447d8843133e0bf456841fb83f611bc1c7861f0c4a18ac43ac965122e27046ac89b08dcf35ac4ca46e194360ada237c28905fa35d4312835d108a2ee447788f111d2210c460885314f60adc685846e83f721d444f887311e622ac4748a9111de210c1c8839303f6227437341fb90e623cc45588e915220a241ae88ef108621144cf86e100d607ea370c39107261b8446acbc30cdd227e43988f3115623a454888ef06ba0a2442182b707220e4c44ec845113d21d61ae828905fa21cc4778843056e01a44cf4873977221162f6899e907f146428d8cd48d2310342a545df8a22155a017c01115f200bc31586310c4a0d7414485df107e1a441788d3f10fa23bc4748843109e214c15b82db067200f404f8ac902a51a466a3862b0d2120fe3158d6d071e351c3b4446f80be069c23745df85120bf46ba862b0c4a26c4573857d071e2c2c4b2402f80222be401785df19ba245a41bcbb9174e19b2356c5e11771177e14482fd1aea0d744e085e111362ee41c9839111de23a4479884310ca2a4445582b714f6342c02f81a7113900be0088af906ba146c01785df11f623e44218ac31772176c14489170b2e152402e81fb056d1a466b687688bbf) (ReplayFast.packedGroup 6 0x3ee621986be9f6f271470589fe9f6b1814300802a9f6714642bf854a9f63093c0e54faf804e021a7d6c20914fa00627d5c3551f5304dc08a4fa78ef21bf27d2c6570cb200e27d1cc030e553e8625d84bd0a993e7e0e08ad70d4a12ec72e4f9d8a4a02d27cdcaa11c15361e6c38daa9f33094c12882d0993b01f418d8c9c9f2f1194230859f002d3e5651786fe9f2715bc2bb858901693cc617486c11e621af27c8c4e31f1f14842ec8a8f0b9e3e3609c8f449f17012405a4c7182de31c27c4c6c10d7609d40f74f878012001c20b802903953e16305860f00553e0e30085d6845f1c0c37e8271045d3e06137822e9eff10346b286a10d4a2f4c25e8f7d84a200aa7bdc4df07ca12327bcc00b090e08c27bbc483005617fc08185d29eeb02c41764f73836a330a7b8c009016d3dbe3a587b29e8b05947a24f6d82120d4a7b5c38d15fd34ce057800c8e2305ac02d43f98bda18ac46e850711f623e447f888516422b0c4558b8f1712155c3c287891c4a0fe409584270e2234ca7b4c8f914510b861c7828f05c13d9e050800c9ecb2eac3c24f6384be24e27b0c1e116a13d7e573866e9ebb161c7624f5b83be083a7acc0af021a016a7abc5830add2f965d58be484f3065c13c81cc9eab2a44432879f0f3616bc13284cf0e793d4e49c828f126d3d46257848e9e9f18843364f4d8a0e3d2e6db87849e9317642e7813902253d1e012861c9e8b01440894c518d8e262a4dccc51132e17944dc4f4388aa116425f4f419e7a17642e781391e7f12d430e4f3d89ae12ac27f4f3b96c217642e781390972187279cc0a90ae13cde0f082e49e6b09dc3a64f3388ce11a425984169e6305ac5394f2f802a084a796c275007139de05985709c830a3c7204ceb8ea633aa023c1f7008d364e2848d9294c30c045304d0b8f2e342a008c2ab00212e361438b8c97d30bcc5f44ae585462b9230cc1350055185630a80270c310e661b28398808f1e5c0234d938512364a685c2ab1a1500463cb801088f311e473b4b8d85e62e32265c3db099532f62748cbc91a716ec4694e038ef2380a6f6c77b1bd939c63b88e709e571cfc3614dc5861a37126d0c29f1b412ace1368ab29d8b137c7624e2b833238aa6c6c0511b193ca623384d908d52d0e5a180389c33014470c4f018bda3c02793c40d0a993c9618283a705c9220e44185309e470e3c6694f2180ba0b2a78fc76f183d3c7600381bb17f93c6e02e85369e330a943b04f178a321d8278acba719f13c4e31285e10cd93c4614f83af05c93c3e3158f0d8aba3c2e5438afe9e130a5c055830905d13c1e00380849e0b0a5c5fe8e97000e37e2781c00902253c067518b7e9dff023c6a54efd8bda2daa77dc35d11c93be603482f3056d3bde19382109deb18bc5884ef381020c7c1664ef1809a1d82777c35d0f0d3bb60e08eeb86320b22774c43f14253b9e2cb832b0ed13b963bb87609dc70a7c5e44ee1833e07ba2aac55517212abe0e78aae9dbf06640e34edd86ee1e5276dc5950a913b6611686fe951f14845474ed783ba0b9276ac00701153b4e003819717f93b4600584169d9f0a1c16e484b90960b72766c3a716a136661af8d98911f002404246738c56141c2f6888e894712a425186729d970a5c6ca4ec98a422f42763c197038d39be3be8e6e9d8b0f942204ec38c5629544288cc89d83187c550879a9d7f143c3198b6491cf101c47345f9801e17e275ec00702253aee3cf8eb982ae156275bc5f70f113ad62fa83f50a613ace3bd8bb099cf0b9c67382ea9d63023c41a4eaf8a4e1d82756c30d18252b7658e8a9115b93aae29481110efa174a754c1bb059d3a9e39d879c9d4b1dec37e4ea391f623e44428ac31cfa14c259ac3ed16693a865818df09d3f021c1674e9d8916173a74dc22f0e093a6600980ca9d2f0b340248bfc82eb05d43374e9582220d4a749c70f0f09179e2f387849a6734cc2794e918bca1e12747c7850e622eaa746c1110bad3a2e44a884d14a93a2628784c91c153a1e62181ee9d0b015402987609abf14746af4e8387da1a82740c1cf0d8139fe07880ef009202f273ec3ed166a1e1273dc4f30ce139e604085489b4b11a46d2846a9cef1c6420286fd09ce0faa565c39b060a009473a8135027628ac1a583cf0ef6099c56582c89ceb0c141654e73870a28ba738c3771cdf0a641a645558eae1552736c533055a1d926fcc2e91bf20b9a735c143169e39a600480869ccf1dec11687029cbb0b3416481411cb9399614c82c91cc70dcc1ba802a9cc30a6c72fc2cd05921a8c352814109763976129802a9cb718ac3cd855709a610a272cc36f0212051a44cc89911fd395e13b83b9006a1d3a729c5191ca539562948655021a174a729c57d0a8d145e25e81450055145628a85169ca304cc08a4e4f8b9e17443be815d0266044a14ac8930b5e35d43cf84cf02aa00f409082650fe61ff450f881f0fa2353c07d8295112933b62db85af02aa0494676485f83c61af21ccc35d06c60e6442f87ec89df346c336866f09de04a451d4e4d885e1b02725cbc1151205b405a4e49853a0a6c00682991976391e1f286ba9c8b1af435d842f03d60032721c023118e1c4a720c38f14520b643988b329b63146c6d88b5e9c7f01546524dd9850e376271ec75f05ca0ba40b580b69b5311ac6d484669c77013c0444e398282)) (q (ReplayFast.packedGroup 6 0x173c89a85d69ea743041674bf597ea3d4a89cc2e5001a079c01c5137871e255a89ac169218144ce4be838f12d144c644e84130972173a399c9e50e6627b2897c31d059544b64af82f5128944ae112870284f709ec5e0510782de441a894ca430ec1449e152800ca24b26d44a7896917d2246a87fc29921fd448e0b58038a1d743ac4db51218b723e9c2748750a207149c881506b993e41aa881c7790012122c881511f8bfe00aa88ed11912f1446e4d18507136944665dc894aa22f1cc43615115828605141675109806a4422870c30721c1444e4b78097120d444653c907aa1630a5c858510f92da2694685893c87770a741dd4c878ef2088c6438038a1bf0a5c86f51018972106444e84130a3618142ec80092201443653c82caa21706f453c82d0a21300dc1dc5103a2061762883c03502ce2fc42ec5105851e3eea881c1392203059c08950ff9cc60b3a87ec95f05f6244a87dc2770df943e63be8a5921c6173a746c77d0a523a32764c77d1d912e8653c829d174121164228788a1ef15dc2b7858b1b192afe1888297157d43d625683e1082143ce7a285d0a1e325ec4fe8d0b129943be53c82cea1db25f44ff8d0b129d43ae4b78d0b127d43a6856896f1722241a873c94b1a1625e2872c25f12fd438e1f0800ca1c30a5c16650df860a233a86ec9791df6252a868c03521a1436e1ef843e8393072412a50d9852e2d12860c04b2181435e0288d8d218203c286accad0f0d313e4f2892f1316259448b8c4f1361434e2b1843ea1a305bc0b38b5f0ba21de45f850cf995a27da866c2270345432e1d890c9876600e2863d09d0f3d431613b826f0dfd17560b781670ba317443ad85d4a187097c4bc50c1826a044a85fc6c3033e1d8285ec0ed01de04ec04550bb933e42e628389b0a16f14842b750b58ede42ce5518794a16329e4857c305059142b64b7850712d942368468998a1570c6c6d550a993b21ccc4eb50a78bda14c2852c3211f9d428e19082c8a14327fc4da862b13a5423e84789aaa13f272c31589aca13b27e44d8862b139d426e4f284211315278e4f189d90d0e275a84cc9b713aa381c4d25097936618ac4e85095925e276c36989f4a1270dc43ca509183ba068a847c62b139142362f689c8a1170b24167831f010d42267e48d64a10f0a6462d5085848228ea841c4bd1f4d3db67318f6ca10305ac0b28354a0ff059402880bca0fb18145f9438b804e00a41c54e9d8ef2149c74e4a598a52296283dc1c106320b422aac88d109a155283cc51b1b622fc42eb507787fa119425583eaa0eb00ac53c8feca0e706cc7ad5071897229e2837c58d1efd417639f905ca0db3fdc3b0506b853a0032834c069126d02be29280af0aed419e39f8afca0cb06d453a5063837a0b42830c56f0ae210f482fc0a9007141763b987b2a0b702047d94b6196c2119281bcccf178140d61519056a037406c3d6c65d0cb61eb43d480390cba196c82d81ed206e0a8481a503783da0bb481b856d1981416e151803903da3dd280dd01b204e416c1da83b704b1416e81382a30f661ae47ba501ba0361ecc7b79039181e0ccc7fd800ca0370ed41db87ab20360964006903f20b30b8c36150578542003282ac81901f5414e2ee8b66a0a302ac18782eaa09f0ed4826c3b7007102162a58bd30109412e0558d250626333c824c1e105d5411e2a680d30a8d410e33b9042a08b10bc507503d862640f2821c6750a8d41063b58760a07f00e421b8ffa9f731d247dc503d876e40ee05382eaa07302cc7ff50379c263dd47ff9035a0620032709c3b71c2540ce79686c086b70e941ad503188761b0a817c30d1fd540b61cd834ea057079418690299e623ab2534c4e902de29a2813c0b10a4a15da812c3a51025408e3a187410071408641887f0942b197405983b70066303c35c8ffb142a15da80fc48b045d407614b83071825406e0f580390e92321280cc297060e3faa80bc1ed04b215da610c775184140560a18086a02700e41da80b11e5a079c3d9800d0eb6308a808c297060e3cda807c02b081e151a27ec027027613f433e500d97fa021c805c025038d40265618c3ca00f092c14150058b223e142a4500383760b32800c1ed076a0b927ffc7490e9600e27fec1c31cba1a9a7fdcccf0a4615da7fcc3af0eee1eca7bbc6451eed3fde14e8ff5853600327f9c50717dd3fc613482829bcb1cdc6f24fef861e2b6a7f6c07d05953fae0f282e89673166c14b8f09015634345fd8b39149916d62f285b494f30dfc53c4fe98a1217745b14fe797e6394c0a084bb00553f9603f802a9fc33f842e94fe38a362d7c7f0c5cf0212120c0154fdf8eb61c147eec8b515653f6e2be8bc498db1dec1bc8c6c9fb30c543b44fd79c7a07740064fd58ee21d8270fc1e51c3e029c5078a7116013f4e1da81ed1ede1d741724fd1836a1a9210bc21719f13f3e0d982c899f71af467d86c09f9b06ec3534fc98a3226c2662c229007114f629e83870712331229ec75f0eb60b3c7e4853d159a1e527e5c35302ce04527e4c75f01060b3a7e3c36f06da00aa1bdc37b06f200aa238c471147533160158acd19892bce0da8af29f8b0e6c1724fc3868e3e0276dc0751db524b6496892b0d9a275a496c6c50da624b27e0c9df0da624ca7dfc9d10bba270a7dec2411ba53eee2838dd10ec9075e285850d03ad) (q (ReplayFast.packedGroup 6 0x40c2e84f918d0e49825c1c77509ce3e42028c0511706176425785d2a55b1bec0d152ab9d3a4aa67a3921ca54f091451b521d89163a7490e901e9a7306fc69c521b8632486a952c48911694a8e1d387b281df05840b580eea5430c640d982d096df026c5b7510d8632443294fc37d228d45a685d916912c9420e2419082a53b0c3481a82e4a5370a041e75299934626d45b4894ea52f1dd41d9800d247f14a491f529582ba00e2949c1c31f6a47ca948c4af0bb1477e4b691df19a6255a947cb5f1bba059c8605287a50e2d7a939c48924e54a369468986a3e316f48f851b3a36627c2946c9d71332471c4d5528b87624a2651f800ca50f43046ee4e0589163812900c0252401232629388c8a50b02940065283a276377267ec50719f91fae3f5886aa50319e4231527f92720c04483527d84da06740fa4cfd99de33f293dc5950a8d49e603f88028ea3138c3a852778a423f5a63ac38105920b4414d876f07021e5438e8a2f0e3e31d403b913b1edb122c0064c75821231d47b65275871a39c2939c8b514b149c65c8896aa4df416c93783ff1fed49be82d8e7920e242aa936ca79079d42de85b842d24b13f5e29385291fad2dbe17a8b6ea4d708b40d15269827604f4165526798463fda932c30d07360baa73cc5951cf146fe15291bea4c70a941a9426f84de0d3a930c2891041497e10e834ca4bb141c4ab525b800e021a92cc30d24af3b5c572800ca4ab25cc14489429daf0a8476b525388423322928cfc72461493e28d85469e2b366478a437386e606f414c82c8a49b25241ae8976a03f1de4005901ea497122c45a4fe38906399a52cc7791fc51c461538a590e2200e27b6c2991eda00aa2dfc7790b7e44aa924c1bd04a9491e0878247241149063bc9240a48b14843bc8111054e296446583550caa490e1158038947f0a9451f52419cce30ac2418fc6a47f0a9c52c4fe39f6a3f8a91ecda70f2948c63bc9230a4771fe491cc671246f21ec2795231869e0d340849230a46b0c1414b8431085a40945729138a46729e414b839b15960d34918c225005548be25387849d6f0d9475b4e938be23a4a76fc2451dbd48b62fb8dcb0f1148ae6ee859518b548a6216800ca44f4094173522580f63772911c1c3148e1e52910c9791452259290fc8c111f948762ec81391b5d28262ca8a08a43707046cf86a6a433028c006521792ca0be44974a098a3628225f1c5db17c521f69048fb510f9485649d82f512a9484e2948bc6a403146c0419200a4230d741448336a31b146c2fd918ca41f3f1c816520d8e661e72905c36d04920d32816c29f205948267da8b5ea40f0d1424285d8a40b043c01c4e95854e3a527d3c52709160fac7d384e7235d480e594879ca4033ed42a651ff8a4e174c2e7810908fe00aa0edc1db007129660888a59048e0d3c2ec8fb5223e0514257861c944b289400651fd879219f28fdc31b20e947e63af8354a3ef38d430e511f8bfa447a478c36311e147d61b18788a3e7151c2a680810b4d47c61238fb4a3df121401c4f4780523d1a8f6cbb106a609bc11851eb9d9202d28f4c31d119d479e0de8a7904a9479629391e38072043c2ec51e1a13a313a8cdce630532466a8efc92503a6255a8eec1bd0599472687f8299048a47228edcfc706a14766138826d0d85298e1bc8a62a3af0a941108354a3570c5c8d54e2d8226430471680251c4d475632886550071474e274874ea3a319043228038a39f0a643b051cd92ba17b44ab51b3a36627325c6c99f136225945c68916a3971de47024f539c5a3d4a8e4ce630699471e2838b649c0b149c0988e0522c200e26dac94b1362267c8dc89651b6a245a615c2a5185546de15291b6a38b1ccc3cd51c3821e0d528e0c4e509d21b0a866c2a5219a07a401c51bf8442068a8dec28712c946ee3998baaa37346744cf51b7845a0d528dac29906d642aa8d9c5ed133917262e48354a19b433401c4e9f85320dac6c88e9ea363399c00651af9f4e46b68b08750a357460405b4663806e198a761c28f1d8546a606683cea3331d748cc51a783da0b928d2c51b227641e45f891a3806a4302761c2f71d852ece3bc91611c0a2eca627cc4f129546868b2899aa33f45b44da519d93ee17b44e75165a2ca27a28cdc2cf05920c8c04351998ebe175c0988bd4a32f029c01c51958a4218fc2e75193a06a1d828c8c0971a01463e17280d105d946362c88e78a3171394220518980a20032555c5211555461e4be89730bda25b28c0c16d2301461684b89fca30705942bb518182ca17423f3c7e7134938163bc8e04a2ff01fc2a44e05891238128bec9730c5625ba8bdc297060e0b228bcc6b50f3545de09b8bd4a2eb1de424486410b9d45ce4cb89a912862b4c488421b86760ce412e821aa2e31ea48b34bef851e2fba8b5d16b12d9330e3af8cc3149545be03b90eea2db26a42f68992a2d70d7449e5169851e22528b3c03919820032874d0e912a545962f689caa2c70c6416651618dfa09c4381515f85ea0c04482515d92ca32ac4bc515b92ea32ac4b05159836208228abc96512960bd415b5155936a268c4a78ad31235454e5488b2ea2a300cc3a8514f821a00328a6c281034206c40cf8255078a08228a5c74b2293078c3615147837a0b228a2ceef1285450e2718bf0a2830d7419d513f8ae644f6024800ca277) (ReplayFast.packedGroup 6 0x30fe2cf801509b6199c0b68163187d4c8e25b84fea6430a040df9316a63f05644fa531d80d617bc29942958a120a523f7c7370fdd4afe3cb90c28e231df4388529d8f2e431a809c0b3202509e613c81ca97fb14845fe4ad9a57e2b6264ec37f193947fe3be91fea3971df491f516f853a45ba2dac5090b693e3e3ba8f8e9fcf122c8e54f758a2e3f9a565c2a31ee90dd61ba8acaa527146c949471182221c428bdc30522f546be3bc91aea1271dc48494279988e09e25f6c77717d92c8e2138b22a457180c9154ad98ede2b628f6c29923d9435e0b290d689fb050c27e4c9d804a32726d1c2991b45011e1558046a4c3191493051f1874a4a722ddc5bb23e128965258a24a3cb1df48f251c9805247228b7c02722dd46962a291a4a637002c8324fe18ef63f8259cc30916713dde3bc8f76a633002c7c44f4f8bba3d3a7c7c6531f1d3bee1448efaa4cf1d7c93352798b2249e2937c51924dd4a963bc92a4a5171d1c945512b8ef644aa919c77b2465298e3b88a62a2830a248a05103a2063a72852c29b21493f9e1298fe69db7147c76d50538a12414a3f0c5850fc13e8e25e8fa29f07146c7c14f958eda3e52565c2971595493e0f68258a36f180c9274e958efa3a52615c77b185543663bd91b6a1a70c1486c500389ca434a7bcc29b20053b7601b8f7889331dc476e4475893211d2735c5451cd545de1a091769ca305747284e3f8ad638fa28bc2530a2d36de14485ed1b6e2ee298bc3251e5d4c5638b86a2a6271e6c35a8fbaa62318ac616530f807a086a97ac6a125ea1a8a0acc7c102b14c362938a749ebb15c47ae85769c1f106c7074cf3a17626c448b909d19e54c262588728a5ff070c3514c3b9876264a0acc7c502b20c741938c2f8f7a4b5a409c6a1185e0faa0acc9e502b2204c97f87690b162e7400c9309260e45ee0e0917b26170f1c10953098ed2162c5ce801926064c1e4c593058d9e24ba981ce6103824c06109820f04fe07d297fc9f702b2204c3b4858b133e273c97cc9790bda252c88e835d051223bc4428843122e01a415d8d050a6d05663e28158a0eb12c4350415993ee26c44098159133e0c747eb92f925fa35e47fe8f01139d3ff614b87310e661de49558c730a4e41d42088ffca5fb0c744cf87bd17fa4aac3998ad09e03141c7804bb5976a4baa568c9cf237242745688916a5f707048bd48cd919a264a5bec51316f94aae3bc8bae9cc306ec7304fd78f7a27e26b9c1c11f3e1a2e35284011fed05664fb89b11296204c97d87c51fae35e405f897913ca267c16981588d130a242838bb91d4623bc8638e11110a22b46b98d550d121a2c3e6415986ba0a248dc898b177205644774fd7929625e440992fb0f7a1f14188869304be3f5c4cf89f925fa1de495590578ec20acc82b52fd85121ccc97e51a1a3422454581cbb916062da297ec9cf237242746788b7ea5f71f144fb89b125f3204c3de91c793f2267c406c9cf0a0e17b431588019d4645722cec59d1001056644281591a0a2e3a0acc4210a0e210c59088ad0576471c2ad86890d16018c0ac880ca5ef06ec53a52f5a1ea4bce8b08e2b0e054bc61918c32a5df26c47039172a16f04fc0b84cfd865630ca409c7c50f7a33f440989ce99fb0c7419390c29027279440989f698a327fc4da90a119f9204e62892ef163625e44cf85ed102621d65fa894b12ca245c88e835d05e601a437048138aa2430c2d582d310ea14842c385710ade42dc059843110254bbe4fc8fdf1866267c2f68979136218ac4a58917223a1b9c57388ee98a3314497789f698a31da42c38c50a5df25e44fc899f25de276c4d88f0525e218ac5fe829707f2431c8e2838d0ef23a7464f82e72312174a978c29725de2ff47a392d512f227e44cf89b10c560fe486391c5071a1de46ca8c9f203e0b9c89e8f8d095e4432977c9f918663f7a71ec24f00552ff614b85290a4e38f49688bfca5db012c09a8086a5d70a143ab8a5d059524ae367892aa5d331444f252e7801214a495e85d8a5cb097c4ba52e38eb214c296fc2511f324b7c16452e1933a26bc6a589cca5bf013404352dd83662ff2758c38d1d614b6e17882fd120921d64cf89db131646e443a894b223a0fdc03488ef110a14da96cc5210ba6173c76290f6a5af439c4fc4c5198a2276a8a8c03522a14a6694c891aa5ab12f439751dda44a0a7403d91dd1f694b4e5938b7a9e3b0a6c78e52cfa27a233a89cc3f713211e364d8899f0f1a273a7efc9db0f2e26c44cf919d1316427446e4d959b2a276c782c7971362267c4e7909d259e25926cac31d0ef22ebc2948527001a365478281971c7936562938529052e0c745fd91390912276c14b87971362267c4e783f9218e2dfc1c687311fbe3652968c19700194b3e1fc8caaa2730a5c8129138a59714849658570a59b002405a5137a26e25b2965c56f1d8a3e32964c2f112993e362e78f8d0bb14b1e4278a54a58b0eac01c4f4d8bda3d32961c723258306e435352bf948e1e440e186a69f23279485d89ed1f22252a95ec4e3091d2b666ee9201159a2b643ca50e18382438295dc603250d044e01a8009090a044c2ec52b9826e00aa915d22b249d4ade4ab893716ce241295aca470f2606f48bd52b3861202da958c4e709c60fac00652af806a00cc3a652619b5e1bcc2ff926099071dd43a28c82a4c3))))) (q (q (q (ReplayFast.packedGroup 6 0x1df400285211e323e9a5bfc7c11d921df4002852117923c6465482a71eda2dfc8d7c39d23a92dfe0028ec90f8214843be8f1919522f241538f6d1ffa19442908bc905321df478c8d1123aa43d411591af16fe38d46d74f6d8efa00142908f6d25b13ff600283271ffa30945ce92e89ffb00143e083271d921df42908b9d1ffa194432a930725d21da478c858b0aca158c00c9301037e4ca400682a7022200e4137805b06de0232993c94f12d20a1c9935329a3aa0e743be852123aa204c13f840504223f1c015826d02120d42993c94f12d2246c98fc2f317354c1e00286550ca2187c3e0899f0efa1484978cf190efa273c01c839d04564914006848b146e1c14383873113ee17b47b289f89ffb00141938b9d1d923ff4974877d000a0c9c5ce92d90f8214843b48f190b160064978839d07824bf60fa8210a5e30014290877d1e323d1c8e592e5016a3d742bb85d9001a04241ef861d097a1a82972c77d006a00cc087800d23ca08c425791da9ffb00143e0877d1d920c9c5ce92d91e8e148478c92e525e200647fe4fa7800a14843be8f3b1d924b645878fa7001a4914088839f073a232c01c52f1800a14843be8f190f820c9c7648bc9173a0a9c96c8ca91edb18740848f6d0bb14b9657d8004976702ac18b8bb31a194b4e0f08210a48349042b28768a52f1004688426f84de0d4a764cec90009423605980389853003405a8c288e131e243c391b30e1242327fec1cb26013d46290856f0ae23ff42188f509fc714842b785711d8a3f8a946c46908ce12cc27f528b86461da293bc3212605490653f8a4d106947b698389e49ea3363479bc5d91ea2174a1d6c29f075a3cda57dc32b163519c63388afb1859471e3048a47159a318a7fec5210ade15c41f28fe39b1a17626b8c5210ade3b142e74b3b81562cea646c4bb08312ece52682e896ff1df45d98ffd0bad1b8620286a0800b00144d846b18dc21e221fcc75916cd0e666468ede800b1ef40028399133e273c18e876308920a641b582cb00ba0aac19789810bda2e2444288ef13b61e14387909d11de17b43c4878517b63ef21ccc7bd000a0e643e090cf139e267c4fb85ed0f0a3f8c47443998f7a00143e089cf133e27dc3b18449073227e44f2896513b6252c1fc86b116fd0e664e7832f05a60e6c14f831115b64944047849513f217b43158d4b111a2c8456188a911f62f6c5bd87890cde2dfc57f8fbd02a209941cc40058f7a267c3e087630892001464781bb03860c7414c836b059635c44fb805d139e17b45c488811fc72a444fc862b238935c61b582990efa32a4918802b0c320e7c1ce8143177a00e247ac5ed0c561e7c47a8b88977b12245b2ca4b0bad00163de89e5133e1f045de8005139d02466b88c2c800b27e428386930e6618ac3cd88fb11f222145908ac31a962d942ab8425000a17b4422894b17120abc67840058c56141c349894f13e233fc1458287000a024448d4bbd8f7a267c4f289f9177a273a654cca91fc52ef64c087630892471c1c68bbd24823ff486c4bbd9302471c1c6876308923f8c7e39231050a0a9c8f68707177a00328f6c62b0bda3d3433986b51ec9471e2f685071d464a727fec1091b5d3f8e5258ffc99531c647f14bbd89161df45de8ca90df946c61b78dae8f1b1e344fb51a185261f4258fc507163d299639792d514c945960139164a3371a8c35284bb23364596012872aa2b7398c3be802b021247b2890ce8d001941261918f049ffb1df438c848322c246bc5d9912108f2176408891b09fbf0c847cf4f058532398c73282cb038601f40154dd999ca380c6ec80389e03091c1184d79853e0b92048c9691af2263a002cb6915a602440024eb196ae13fa3f5c0130fd60fea002c5eb000939f62f7817782ee19ba6f6c3b31bb1339667282a7022237b26ecc10f21b200cc32c92971b2b122c8f24ce58efa1d1c115928b1967122c3824b0f9e8e4b52568c79f0f360e343988a3e8d6318ac28386b11bb1272e4d289d50fce27fc4b58cb30bda0a1c7a5480d950e32aa344c28f19c9112622489f4899317b454d8ac31cfa381a224c44902b2187c26487530eaa1f044a586891396266c4d6916513d21ef44f5880d15362b0c34c8e0716f62cd44eb480d911a23e46a5915b1d621e7a344c7c113ee1124264894b0f7a1a2440689788d131ef434491c7136113264f2894b12f21f043de84c913ee20364d8899f101a27e44e78ad10f820c7497e8ffd1e012b463e092f125f920364cf87c102b2187c4e789f91fbe203461f8d95238a433c969480d933e1f044fc8297063a2ff45688b0f0e6513263e089f713621ef4264899f101a141c4ea896b0bda0a3c7a58b3525c513264e789f91e0a267c4af8507051e13245974bb595362b0c5da8894889311244fa47e586264122344c67f13b511263e2931f264e1f0434489ad1336272c4ba87530c3e0aac8b289e90f7a4b948d08837177230fc4778989110a2c8470384490aad1a263e0897913621ef433f86870556097c4cf8ca90cc6187c93b8c3f0fca27dc34489cea4ef0aac12f832726524a344ea89d3139a20343bc82b324ee1d841508f6d19754a3699489f70d1327e42f686888fcb277c846928d06ba1f92994c9df211a2c0c4895327936225e44cf87c113ee273c2838db6a64b2da448e4b27964e32aa938d2711239) (ReplayFast.packedGroup 6 0x7342e4864525e205bc3e08131021e28ac32a861f085e0fac25c920f1afa36d25c6c1cd0b9205bc08780330efa4bc47a18f010ebe2e327a1c033006a1d3c15291c2971b07342e486550efa4bc4019816f021e3c0452182a70f8200d43229335085e0f94098899f0bb63d1c6548b8d219e27dc4ed90bb1e85459e21d91288b97172c23f91da8b9307343be92f1162600e45548fe122ce1d7c2e451678efa3c6497881cd16262aa401c8fe1130e1f1483a4ffd92b23ff42ab5155936242ec2ab50758cce0ccc9974f019e020d52134c26b04d21af27f0c26d04e21af2589c4e509d21aea0e6c7c5039925164a289ab12be2fa44894b0f936e25444b58be91239272e4d29325136d2336006848b11bd22863be811111423aaa384c95113e6278434089ca839b2c3c0e6838d0e121f041cd8b1325e214842828037006a4c1c0ef8197191e3f8436a843316861cc426e8f9707da35f44664fe18a421414978930d0d4a2d0c6be83ed0e6223364fc89b10f3a23ec4428b2122aa459c8b992ef0c562332589c709054a2c4a7a1c78511de22142988cc387ee262a384cb0f25e24cac0e68b0f14964bc4384877d0b9e17647a38109022200ac0068cc3080a38f621c83ea8e13292c3be87091faa481c00648a1a5222282587c1cd25e20e7c554d32f149a29cc35e471184de1c42524c2770e9d1c2629482a71fa917063be85cf0ba6043c554932e839b4bc43e091cb039a14842e08035087a15bc2bb858b23d517063be81cd0a423c6497887c1039a1df48e585c10e12148479d934126791c2629091cb0efa4bc499b8b0f0b9e3a7437992888b8314843e091cb0efa3c6499d83330ba61c2499a41cd8efa4bc43e091cb039a17045248cc3260e002c5a68c4303be3f1c25a86d51bf710cc7cb4cc3a5e2292c0068f3b144710e45114a49806e3d1c9838a4919521a8c3508197097208c48fb4a498e8228fc35d8439001917060e68a4919860a94978877d23861d3c13885c106a9330e52492f10f821df48e581cd1e8e32a45c6800d25ca149c01c91cf266a10bc0e586d518b30c9c0f1827f04152e3635186a1266a0f7c25c8a43001a3f1c62c4a49839a4bc43e08709161e4cda384c7c10efa4cdc38c8daf24a2042471a875f0df217620e6c77d25e23aac3e081cd006a00dc99c91ef001a290c524932b0b9e14145c6843316864c1c8d5873125a2310c647835713f2433c5f389f713b61c2434088ef115a46f44a54be7939a26bc4f891b317cd2e363e08725082a4c1c6218fc7097e137426c86ba94931df48f78eab25e24c1c99592d118864ca4352840b1f8d07363e08eab0efa4bc47f0875f0a4e29240068b8d0e4a37ec99a91c30d721d3c1358cc304e247e41a685cd06d63f1c1b68f431dee07326fdc7c114922e343928fe10a4e3aac280843f1c792e369788fe10a4e3aac524800d0f821d7c3be90752336470c6be8dfb0e9e09c41a6835717194ade5b3893ea2cf473495b4b7fa68a2672524cfe10f823aac9788b7f22ce29227f0c77d25e2173c7f0934322514d164e689af0ce627c29a1c3e526693f867558e9d1fc20db4615800ca6833d1c006833307d612bc30e8e3523b208c299fc33326694cf62e9933b8ec22f44152833321ed47be01b80350a4e47bc2e751ab83d62e1c60782e509c646aa99cceab0e823a74944533796fe370401c53358d821aec13a874ea663078c3604e3d8efa4bc4521800d082a1d84998874f23f2491466181090b9a0d3425f8e3ca2cf28fc3a18038a06740cc8b35333885e4c628e1c77d0d7a07a40ce91c3007137ee72281eb1bf54cc63be86c322ce06748e14dfb981e0b943a783171bf52e3684e8b8d12953fce3408ff2a11f1da422d8210933326644d589e1211e35ea997c6c11e5a1aea8cdd19b03760032996c42f0802232283ac43f20ea29d2995c4e309be1aea994c77d1d56173c29392d126194c1e35e84e70d814be63be83e902122b34350879508160dea83ad2d10d810fa62e883e9095a41d2978c7c503b5261e3be89868dd327944f686870dd1449e23f84be96931df41378e95224d2c3651289d7880200324c3c2a7161924ae5a489871256275a96ccc370f3d47e63be924523f2174a92ec00b1a2149167558227043a47fc00652418ef229e41be84830e3208ba8ddc2251b5e1c0a51ecd95147a1a827fed25d12b13be61438ef89b2b1a9412886a096ff2dfc08791cb21b200325bfc033006a36520edc7bd00090566290877517a10016002815916fe3ff20acd2e916fe00140ac86550ca2187c3e089f9237647b48ae83270ed223ec2c58843003249dc4cf9241034a083c0ed9300a4832fd4993894b12ca4be44b9891106ba3be28ddc00516fe056432a8651062246ec92090c2a3770c443b485651b8a00e27fecb9d063a0c9c96b4c1f8ef2307a7b6c97906ba252a764c069057530a601380250e5d2dfe0028b7f0caa19447b68ec918513e9e8dd87849853161c3be8521173a3c646be8c29054e044401c83c504dd2dfe0028f6d0b0e2dfc764877d1afa3d427b6cffd23d932a625e872a96ff00143e08b7f1eda32a432a85871d921df42908f191afa30a27b6c5870efa14842b78571086210b478c8521001a44f4922839d0e2132a632a8651248a0e7401c4b7f8f821df40028521133e2dfc30f86510caa4bc25bfcb7f0f82)) (q (ReplayFast.packedGroup 6 0xc7c7cf484993ca1706365898a8a83251c1ae89e884031ef450141c9923e23ac7e040578402015c32988cd20ba146c3ba8a2d0ba6059c554405783920804329851b0eea15042e080571f6a180c8d58d951f1a14fc2b840578a361d842e785d322864d2402b92870666460a2e0c7750a361d843298f19054e003420391fe8a831dd4100865318424cf41d5843f84b21aea0e4c2010ca6146c3ba81c90e921d2c2e086010072150421f4643821a3cda2a0c16702d64b9c79b8aab00160cca21fc43f0b82180c3de82010a3607243a586530eea1d2430080391f6a176c32185770ade40e42a0934d0daa0c6488546438c06176c28d843b1e6e4d04086800d181e1d8414d934c8b83072421f82010ca6146c3ba85cf0ba622749438e5502ca2aac2b8843b001a15fc95e80290a361d8414d887c839310fc10086530a361dd461093390b822994898928f2576176c0e48fb48b83146c32993390eea4cf401c443f8402194c3de851b0eea2d3492391e5087e1d2445085c11f6a18044fa86430766043c12391d71f8e476c1428333048615dc360808f02be073c1e782ef0eca236451882dd12c9190e3a4929314e240ca2e0c7750ba617040878c3e887f194c5f64201840210fc32188cd04022124321905d22061cfc28d8a2d266d10fe10088490a361dd421f905d220644c482e8775251e23363ba873f20ba3ed4952933d258910fe32b86591982080439f88d31092146c3ba932f087e377c004848b119a175c0138cae9bbf10fc1ef8ddf236d08063dc87750402146c3b0932910924cf48d585cf0bb218147da805717aa365401a840721b640d47748ee10d8146ae9958bf10d42459451e5101a6562fc2100c7bf265221243de851b0eea4d2c2ed8fb50c02180c8f3889d261a44c488085d90d82002c8d58f6f252a08cc4fa86d50e4a07941008a792429479e3de934b0c0621243008fb50bb64ca428d8775269e1d243a589f500720eac36a8725050249b495e800b07ca08cc36081e523ce4852936cf8d0bb24a540868ee907d61ae470e9215063249b29a7d34b0c063ed42ed93291092072299cc035267107263ba87b30f7a146c392933d074e0eac1de83bf078200e49a781c926563d220e4c00711a207229a7d32b0a363d248ee934d93ea48564fb911d11de2bb490a8764a6971b5442493290f7a146c3ba85cf113a47cc2e99287021a4d2a774cee90019485690a86d12259080614083cf040209529a5c51b0eea37742a3876118b6039470f80e30552066c0cf820ea693002c0cd92bd09621a9a9a3c78513ed4cf61d48f6ea653190c36a8fa524e71d2c42f46438cae19646608643080e4cf28a2d14512e5377e28d900307be0f9489d8dde90931dd4424873f19ca3e9493990c920b94a4e5118038a2ef0db413e83ce9093146c3ba8849240a45dc8f25205880e44a28f2c775169a44c444e8a6523c945de42486570cb24ca2424d177248e212490252478eea2d347fc83af053e1d24923803890931dd45a6851b0bf621242e7810f265600e28ffc51b1e321a846ca87611f4647fc52052058eea45dc5a68bed0e920e84949920514554a4e8bb851b17da1d243ba8b4d252648142e952938742146c8bb87bd17da1d244508775169a3ed4300836d0072043c8ed8f370bb2090c1f29319179e169c0424bcf83022f3a321c6430cb2195c3de8d950d4a4cbc94981c51f4a29c442f5177a68e0e8432b8659187e1ef4321851b0cb21dd46ee85470b4e039406f80751f4a00348f7876104d2175c8bb83cea68f0e843ba8fb50c0216f48ed821d1f494d160cf86bca6874d0c1ff800ca687146c2a38601001a13fc21784609813302455453419f1a123c79b80271e894cf632b865923f14cee02682a8a6731dd43d981671e6e391c2ec5337887e1aea994d0db265d072611981c8a64b0ed43d9487d8a3621f2986c3df22614bbe004800b0552329a948c51b25214a2e2cb928aa52344ec2a4455591de2b0c590855519914a262c98f7ea4a3164c54c521f913a1c1271cce3906a1481e3a1885ea3f310fc99751f794ea34440e28029082140a60f28315205147be99583e5265d403680688cea3d71c1c35090cea3971d0c38251c392f2334c4b251ab8bb2173c09c8112a3371ef40e64cc1801600e421f874b19813d0e4d791b3163d30fe152803921961d2c8e14b8d8e9630d40064b4d87623dba532c7490ff710e435d45c9a43e1bba20cc033001a0a9c78041cd839a1724087816f171a4364525877d039a17245e8816f021e2e3486c8a2b02c605b432a864525e210645e482a7001a122c098932d14ca0f7c35286a11a2236bc28b83271c6a0f3c37a87fa94cb1f04360931907d60c9c20287691f8e18742d183cf028608140734419839a172432a877d171a1f0432280350c3e299420c841b087e0f940988f4725aa1bf4398919a883307342e48a650efa05bc0878b8d21b24bc43e0861f0d761cc420c800d054e261c63886fb06ae04c42ed89f7175a27e220cc48b07d610640984a65839a172432a877d02de043c5c690d90f8228ac322816d0c3e3d0c00682a700b631c4928824700ba05041ab848314ca023409886fd187e176c5a684b50e623e5c20d91ab175a269458f89b6a357268c58f89b4975b2eb43cd519b93f245ce3cd88fb1642455220cc4b908313d0e3be8b8d0916) (q (ReplayFast.packedGroup 6 0x1ef41008057081a072446642798da624ba0e4c1c904f2015c100840d0f7a280c32b865900721d1c02b851b1922234c026854908a61aea13cc7bd00ae08042068279119b280c0e4851b119a417451690d1155109e63de8057040210340e483ff14061cfc7d28b530019080613c8fb51b2a09e40e482010f7a23345014455806a12247a443bb87521eca13cc2010392146c3ba8e9d04f2489477842798eea08046518056840308040e48fa50e8e234a100c1c90eea09e428d8ddd2276122c1008761009a00340cd86a4858327a44a38dc712e90806100827903921cfc28d87751bba324489d804d09164d140064279839233947d2423396a600e20e4c7bf0f7a27d43de8057046610340e4827908aa280c3ba851b175e1dd402b8409267a46941ff851b0582181429f88d11e7a170c8a18bf1217e3b6c3d98fb921c611a41dd8a09840607ba468c51b0eea1764468810d1de123463ba851b0bb2015c7a4803917aa001c7dc910d03dd0b063ba91010b9d0afe14e82ca846711540e4851b0eea0afc5d78232857f480428d8775147a36547da85ce84671ef450187b90e4a09e422a80571412072428d8775267a2f0415f85db1f6a1804160874900720df41d588d10b8642fc86692e70466236c05c876502e2331c1e6924891a317640868ff485831dd499e851b0f660eac1df9293193e00348ee88d0857f09e422a80571412072428d87750b9e174c912928f1bba30743b0829b057e0b04652800d079e18642178281263111563de89f500ae31fc20687bd1406015c63f83ff04f2072428d8775267a1154951874900723cdc9a09107021a303c006445580ae07243ba87b9267a31fc7b68fb50bb6103439283ff0a362e34865874900723cdc086800d0ec2077c8a684550d81432e02b8c7f081a3db42ed87b904f207245c687750a7e46943d983bf078631ec8654f6d80ae31fc20687bd14061dd428d81c90b9e440463fc1c900ae1dd463f8f6d194540460df820a98ff1ef44fa87bd18fe280a76dc4df07ca3cda63fc1c90eea146c80885d91e7a015c76d8603267a09e439286011f6a176c85f823322060024973848f25461ecc26f8b8d07820ef47dc8c7f04a942fe005848f257a137c85f510383921dd428d90110bb23cf413c8edb0c0a015c0068113085e1d8415490452686165481c50118eea3b6c30181c9267a433c2ed80570a364044086803900961d242a592a30b2a38bc88188daa0233b6c2e1805704f2180c3928fb50bb6146c3ba876107ba40d4154819b033e2e34140914d0d824c5c22d8084971b433c5c64edb8392015c3ba8ca29d1b4abc0b387b29c5f1d946c3d15f129532261928c88994b11fc0064ca38a3649ec7704b6b8762497a13cce2f00ae07245b58775081a3db413c4b6b96d6328a13cc51b0ba63aac084827899471ef44fa4b6b83921ef45b58a030a361dd45a68bed22861d248f14b6b8f7a328c5018ca50c06433c2ed81c9248e361c4a5915f16d5361e652860313ed328e65281c900ae146c2ca854b0402015c2ca86011f6a146c3ba8bed0e9213fc6c383b3021e176479b83e51946476c7e3818101c2090c1e74d87969a00e2652c51b0eea07242e981090b9e3aac02b87bd04f243e45f8914309be3a320e4c057039210346528d871db63db66ca8fb49db7015c20692010a361dd476d8ddc9b0f32940e480571b0e3db47da4d8780ae103432b851b0eea377489d8d870012123c2588b069b0f015c3dc8d86994b146c3ba91cf039240440e4851b194a0a9c7724ca58eea146c02b8d650b2a10346ee8c5b0bae3e941d88987044e00341f287b9194940467da80571edb10346ca4edb947a44ea71ccf6d13ed15062a089749b0f103413c9165160d32962068987044e087428d88130019261e4c38ca483931ef44fa87a90391329628d85471bba165462d8e388393196432b8039194a072430185bd0c02176c329851b1db6001c14e807b00b6404465b8d8705de2a94866d0cf220540461da901121bd3b6e3de80571db64332881cac3268d43360e48ca50f7a16e402b851b0eea280c7fac3dd1de33fd43b04ca58cb2195c01c81c90c061ef46524edb87fe00345a98a02994b176c8678a0310be1af40f68b8d923e1d9446d8ac30f0a3f020e4c6590cae00e428d877503922f1c3de81c91406015c28d87750ec20a6c5c6449f894a127c33649f193e21a044ef43dd885e0faa0e4c1c900ae1ef428d8775194a3b6c77891a50a92114c3dc8a0307ba432a778c51b0eea3bc46ee50cb93ee252c8af8aa5158643541ae8978994b072402b87bd0a361dd465283ff234a00342a484531d1b42fc5014ca58cae015c74684ff0392194c28d87750a8e37742ca913b194a123c1f2800b20721d846e282a8a073005c2324e8d804e102413c41c98cb2195c01c81c91c5f146c14c8ee48393072410045cb878a0f2473f42798a36151c7178ddc83931ee41d886590cae015c3ba85cb0392123c7e38e8c8393433c0148279219a00341538111130e09bc136826706ae0f145ff820b0391172e28d83ff085e1b0c1f5826d0b953a367468caf001940ce28d8409096248ac2eb4ee98eea3a742e9844102ca2a3a770c51b0ba6316c6ee4b7d96fa225202bc7bd13ea170402b89e49bbf0c241734c79850231e2660c29f17fe3682657c2a50072089c865834c987f) (ReplayFast.packedGroup 6 0x258c24487450eea2ed24b1c0570f72125c1d98051018633944b183a71362267c4fb89cf12f200e45fe85ed0a0e252c88e8b0311de245c4428a5d061e029c0c080eb19ce31142d04bfda5560c146398bfc99cb015c1d984970f7233944fb80c300a232bc4cf89e5139e25e44b28dd70d9a252c2e0892f15ae070418c8daf0d4a39848b789d699cb280c1d98051018632be962905c97ff06740f74bb5a54a2c363828ab30d79258e826905c892f0e8424b4659a106187224bc7b91bb20ece4fa87b900a2030c3ba83b3092e0e9c3d9874d09c626c432c89e51406258c3b282ef0b821b34657892f05ce3b5c5258f8c92c7015c4bc899f0a0e236c46c8a9b158627dc4b189cd2366211488e8b8906ae0c1414b8f2092c71a1c8ce8f91060a2ed232cc4970766030c3ba83a70f664abc3dc923f0cb201443a68a0313ca17043668b0d03ba24ba32cc29f074e37f4788449793620ecc24b87b900ae267c4bc850713ee27944b28a03233a273c4f68687051e19646ef8f4b25c61c1c6729216892f26c402b80c30f720ecc4cf8775074248fc02889f7139e0e8402b87750cb20dac14c8a2b069a042424b8a028cb3359c4f644979d3e06ec0e182308767015c3dc805101861dd45a9865907660e9c951874912c626c48ce89cf12f2125c4a583051c4600e224bc49716060bfc48b8e1f125d258e5ff8038876719645a987750186015c3dc83b312c625944d8919d2176273c4f68979051e36fc6ef82f905f624bc69789169bbf0a3c3b28fbb11b62364346868f158628c458e87890f0a2e9c316835f0e16377a6dfc9ed219e276c3408f4c9a5f281461f8ad723561d7c8b284bb1b7d258e4e785ed223a23bc576894996c21d921f4c95905ea24fa1d9c65916a6030c3dc805117da1d241f4836b05320ecc01c43e993621dd406183a1247e014402b8edb139e359c4b1894900720bd4087876507d2236c7a38ca915364b946978e069acf359c5b0cb6112c9359e2f685070eca2d8c46d8ac312961e144b282871a9a01ac385870d1f761fc43468d669db7433c76d89ed0bda1e14477888515da2e243b2912d12961a041568f4c9db725744e689c912861a0454ac2f51529388e6398bfd175d2ffe1d38775053e043c1d98f0103d62ffa6efc7f10fda1f445bb809904c134be1f682a51a5e0d526eac07321c1349e14b83071f3d33961f68cc183821aa21d9c775021e0ecc1a74caf85420a8c5864ca5848a08c2314c1c1063e0b22213c4270c5131fe0848acc98e70a5c0538dde96ef1fe43e580991c4518a63148d7a952f077c9834a95850e3eea13cc27913b5194e4a389f487771b444c5405180ae014432992f080a301444fa43b180122a52028c775018631cc061803707621dd402887b913621484019933d07763cd4796826b152e41445658f4917e231fc5bb8a0298ff00dc3ba9341039200325bbc52100ae1dd47a085c70ade16a42328017061a40444094a9780ae0ec43dc877501864cf44bc83bb04d600dc0198f2d133e273c4fb89e512ca280c6eb894b152e2d36366892e8caf176c29943b187620144019803713623084796827119820ec402b80510cae2d344d885210eea030c91f8033006e267c4fb919d12ca473c4a582f50eca236c561878906ae32bc0068a950b812d363ba80c3169a27925b0c2f51295195e0618775169a339401b865701861dd45a68a02952b10b47c9405193ea1dd40618c730eea015c06187b90ca62d845bb8551133e27942838033006e0eec796826b13ee273c4bc89ed00a21a1c3b28db70d9a0bbc4a58a95125d31ce3a383ba971b0a3c34c4b778ca6280a5b0cb530f7233943298a0313ca1b344fb919d13da24bc63f8c2511b6252c3b282f505de0eb44b2462d8c5a3752028c9ed13ca1a1c019803700ae1dd446d88d922d23e4499283b5052e3cb45b082ed0a5201425b0c29705ca4acc176465793ca17043668657125d20de79e8b608caf471c97c465381861dd499e45c78a4e0f947a440c39f4a1ef432989b10186195c5a98ce50ca6015c2e384490752095c30f8507139e19642f680c10eca280c177869316ee292c955894b12f22ee46db883711de22145908ceb1af519663dc89f68caf194c4d88b530186339432980570b8e11243dc83a90e8e187c3ba89cf04ae27dc2f680c10eca259450182ef05ea0bec4a58e61099231cc920888d114e35ec6a1866d0cde026c262817317860f3c08e827d005503062f688db11b2238c5768a9b163a22ac5ed8b891af6350c336866f098a03022e3c9f50ca626c40618747013a030c3ba87470cb21d949038fe1123e1c142e3848b20d9030e3de89f50ca626c432b805704ae187c5c6844716a61ee44e789ed237227dc4f28a030d9a24bc63f888d114e236c6a18d7b0cde19b43b28427029a030c3ec8bc310fe007c2794c7f8a0e2a6c5618d3f17121e2402e8357055e41ec4a54b8d8cae21224f4c6cb13c9195e32989b113ea2d4c3a586570eca27a435e81ed03c6247a32ccb530caf196432b861f11b22c746bd841b265d2d4e02b899e818305340608bc293d31d2c32c86570eea27a44c5927314c71b5c49749e98d7a07a49978a4b085e41b24bac98b1a4e45524a3c98b0da2276a469ca470b7a298a468c997171226a2466c1e51f71080676d85d883cf08c46d041c9876a079c15082ec80af)))) (q (q (ReplayFast.packedGroup 6 0x339405e4ce7976a00546738d669b93078c13f821098e7023c050800d085e41dc2938c729b7f034c5da8325002a41cc06b82d116aa00e4050816b001a0f3c2178dad83fe1b026b3c4331a5f13d42324ce781a62ed46108325002a41cc2cd859f07fa0034672c29d18ff2d143e34c2181a60c9463f8c2105a131fe2c485950b3631fc1ab838100a2023c639c9f718e623bc5908caf9382273c641ce09136131fe5da8e1f01a60c9400a907301ae16245aa8c8303fe0f3c1d58c7e99073ee401c80a11c9a003263fc2bf017931ce4dc878898430f1c98b4bb5802a0c940698bb517db167c5014bb5a1c24c0a5d0c1c114052e0e4dc85dd13892dbe5aa8211079e0b8c0fa4b55806e00cc13f8211149a0f3a5a9c325002a31ec2348467030612cc56cca7920c600aa547c1f5006e00cc5474aab801a02f40d981dd041d2a3e2228a5d801202f2516c0a1144b06046224a158eb628262179076930f1d74469cc1303ca3cc243ac8db11b2238c54d8b1d11562e3c70a866d07da383a3d5c1bb0f53147428f800c8eeb0c74666474d8a12271a354d05f0ae1198e14c82cb1cca020c7be419f833e1d743af93070d7a1d0c3798131007111562878de6889325ec77d894c87671ea43d5817085834a9c80f427b93ee069c4ed827b14061b445e0898a84f7276c02889f90c06146c3e18965213a1b4c368892f13160ecc3b288d915220b048ae9245073a424c738827a834f069c4fa42db80a219442b19334834f069c4fb896508aa112446c876505de0bd417c894b05b624ba224c7c3139e01444fc89ed12ca187c5488b1d22ba30b48e2879b0f3e317c1b887350e6e0e343ec87fd10e21aa48aa84490cc61a3421446a98ede195432880391e3e234c52190930876476463f83508cc72c7485d89b1089215641f8868f1b5911560d389f700a227e44b2861f0c0611544a582f515421dbc8ae91c50f3e0dc4849838d159a04241a8834f054a3f8463542db87021dbc5028c2520f6471c7cf8d370ebe44ea0a7c14f029a0b6a32cc2fb0ec91156301876f0a360e0456c8795081e101c69b90790d3e2b345d0800d0262042414d8f5287331a3444a41a793ea27dc3e18a030c3e01440d389f912ca276c36986d1125e262c1cc86550ca210d401c827f03c64524398879b11f62bb43b282ef05f6084400a89168733276c4f6868100a227e44cf876f0c3e198c85d89b10d1225e41b88a9512960a6418c8c711146199c1cc81bd03663a54523915b144a12ec24c4449963a42ec4d8855905ae20820d3c51b0c06276c368898b034e146c301896513b61b444c583b30da624bc02889f90c3e198c55082c087670bec17a89171cf2252a160c60322ba1e7c849838d04f60c6445183991ce109ee301876f20661ca4124920b130e0ffc52141a78caa10d42bd827b03f62d540d383ff227d05661cb8b6e8187269489c89e080a31efc3de8050815f0a3c3408f4a80af2854709405193ea0b04061877500a205645c192a301860144160815917061ee429080570eea02bc4658a2d08aa041c32c40af815e030c3ba82c100a205645c18c21077a0efc02b87b9006a14841d98a8f0ade11242c48d8d1f162d742e985db1e8e32a44cf82cb1292236c54d8ac310824474639444981860b040288159170611241d98f8f090a14842b78a8f015e30841e083bf14120364052800d23da06d410944498582030c1d9815900a22e0c35d43b385820144218843d109102be5018051058205640618b830d76014405782c082b30b040ac83b305821484028803501861dd43dc83a1247e3e4c6c788488767014406184e717d902be21e8a0280a30b042908051018600e41d987b91bda112405783b701662a3c2b88a0314ba28242168453206a0b9c176830d079607c40b88197020636bc35440af81860b041d980510a4200e43dc8ded08921d3452e877516a62ed40578f8f1556122c0b2800d0ba6327c2ed887498e7246c993894f034a01a43548bfd87da14da43ac87512f12ed616080c300a2148401c83b30f7237b4224874d0756308452e8a0916a61dd4216906d12f22ed42ed8874976b10b42908e550ba604c400681650206120c37985710056114c9604a5d9bda148402b87750152125c5478ee92552110243ac87513ed282602b87750b524b2a4b1cf4711434b5480f474d8892280a24bc0a91b9111260618051195e0ece0618051058200e42248c210e9a0b043ba901b0582148406180570eea014401c84490f723d0461083b3092e22847c78aab0ade450c0548165268216a42e9800b1e8e32a4360846514121aa2450c3b3058214843dc877516a610ec836894b12f2273c4fb8dd712c9125e1d980c305820144290803908921ee402b8775128e10d47c78aab02be02a40b293410ba611fc2ed861d219a05140a188db0eca38bc1778cc705a20f3c0ff8a7c889314843ba816b02ce080454743b38f720b0406180510a42228486480570eea00e40878f370ba6002c7a392e48583015c3ba83b3092e0b04224873f12c612245da49638766125c0618057058211240288cae85830ecc4b18e03074e26c41d984970f72258c3ba874500a2380c1e083bf14ba0e34244805713ee2ff49528c830e0a1c1c7158ab31f02082c730891f0eca0b0435288db11b20fb454d8ac31462451470391de97fb280c52ec3b3092e) (ReplayFast.packedGroup 6 0xedc46680389e7f2acc3824f3790ca23a279acb010f9607945078a7302d60ba4799c43b20691b7e36f85ae9e431dcc0288f210dfe1bf47c080291ef53c863b980510e321c6c7bd8f810e0919de2e781310cee41d278fcfb525053ba63cd82650f3d3b6e25d85469d3f0c2c1654e958a8e152425d861886ef0a641bb87711f9639c2732c4db2519394654888651bb5393e4498a911bb5393667d83e70d81127e24f85309c5f0be40e98f229c4700a40e248d59a92235254fc5dd0a122a7a709c6871ba1340e70686331a05383e2c6860d1ac9356604c82d71ab10e6628883989c07152c25c8bf29bfb106c66443518b0210d42ba434b86a21d741a54c318c1630c213ac4351e660f8c35d86c1144e09d46b14ded934a17b44ff498f931e10744e24de78ada05b49974acb852e0c747658ab103d631ca14ac2950f35231e80383ce8f97283c21d81e5260e2c04565800d0542303c7b9908c8e270a5c8fd467180ba02042dac53313490fbe7e4854886e71474203854d0a2e1a9a157c31906e50a2e02889c0807f2b0c54d85091be61e1429882410256129c3f687d70046202443588c707de00fc03682af051619c444a403f800600fc34c83fa87df2a6c2848531094e224c1fb83ef0e260a2c036803f007a225436f85b485172a6c29884a71aaa0a2c3e54ddf8c5618844b5805112b5376628c8bf30a96103c30d4dd78b1e200a6dfc7730df93696012861a9aff0d5c5d64d2f9c8e4cac99b4ce7935226d42f089a699cb0a5c8144c73919e01248064565930e3fac2e985d70aca30fe270842a9843149c294800d03be33ea60cd1cd12d1305e0058cfa97db26a428389968fcf1f9c02880d397da034c4c94bef99a6444c16f498f931e0fdc4ef4bed81a630623c5c79f11f623e45908ac30aae1e2c4da4b8382463ef25b7c77d16bd2d4e2be8af4968f28b47c54b3d8ee20dec521834e966f451c0154b158afa14646bf8a76945b00d40b68a25962a3f6a50ac5190a960214024800913c729dc8c5857293bb02ac85e49b9838600aa2f1c19719f505de2f181768d1b26e44e289d30bba268a338cdbb0d1a1c4a145cd9705161c4c232c68f11291176995848e885705b433043c3934227744d991851fe627ba077c211041e0a040e540a59602283c1d28a72809b00541928dc901420f041e18b5b04224c5c01c80ef02d60e7c1d5859f0b3616542c480e70f8e01340e580df014a4b441e4c42f0802119206fc02b159a305a026c05d17ea069401281bf0116013c7c3804d08ca106c3b0876f19aa0f2406f894a879322348aa40df9536210415c80df05ea259206fc9a11f7e034c29940a5864a01c451640a181420c940528073188a0f2419280a500e60afa052c67116a600ac2768325002a41cc06f80a5085e003206fc3fd001902963388b53005613b4192801520e63724050800d0856289405280df00ba19c45a9802b002a13b423284b70b2a166c502883708ba0c946e4859f0856285454786c113c60b1c0ff83cf07561f1a4f1c0a50b2a11742cd8b5309da0c9400a90730b12228c164822f06ae1e36867878c88bb19c45a9802b09da0c9400a90731b92029422e89e300e6003421783fd08c92a3e3af83ea93c70e040508325002a2d1462292a1053a0604215800c88bb0e042cd845d08ae3cf425a84b70f2a1d6c71483eb174110ae1fe8039085634ba338c0a1064a01f40c18c4489db0c9400a84ed2606172e14b8f9e89db2fb4052c0a1002a2d1c2e5928d0142322400a832501da01cc5a38a8f010202945c185cb03022cf459b800d085e0f9c1f28b6f1ca200e46e2827f083605cc02e8da52602084498184ed037a0b1c1618a4d1e5a09b4015834b096e1c0450189e30f7a33544d889cf12ca267c28389e51e8619c45f7897e96df393c79f8da4966f48a42ba45cb9706028459b85cb151e0054219846909ea2dba2e5c037014232240c08325002a30847ec85cb079a429497e4c21802a0c945019303052e30fa5c1c01509b602846448181002a0c940768073168e198459e9229002a0c940508c8903022cf45a38b8318412cf60d98b3d0071308600a8325014203b45d0c07300192e0e33085230ae52aae216842b0cc319840288666814b2aac0508015064a03b40398081151e0294006842f0f822e8400a8325014203b40398081151e02940068c89030210ac01c827f262d2aae00a8325014203b40398081151e02940068aab16df00ac5a9c1bd05024c5a555c3fd08cd2a3e192807d0967060c63d41f581a62e0c29940d38a12141c4d340a583660a6c1c0908a814302940698325002a028405393031532280a052c0a101a60c9400a84b318f62d4c0528039086210ac5558007014607d41e68210814b034c5a980a1064a005413f9317042206cc0f08a8f014a48a2259c0a101a60c9400a808100e601f40668b6f227a12cc233842b085a00e405e827f25a52dbe00581b31cc22cf401c8aab08623cca259d13d07fa29e4015828116dd02860698325002a3724050803908662d4c234807309ba2c0457e80bc81430c9400a907301a602840b58181001a31ec217807d08d2119c2598bb594f24a6c01540d3864a00542cd85950b122ed483980d3006a36fc1ab838118e629e2069c015064a2ed46e48c2101a616242cd859f007210cc6738a7919ca36b41684ce596b6)) (q (ReplayFast.packedGroup 6 0x1d7c547906c87870604039805d01420c640d982c3001a1d8475785051b5a0f3c1c68f930f8a1a344cf89f7143a14ca15fc39f0699081e10381810632046c1dc8daf1f324a8405082bf006e1d047248e270ca50afe9038038840f0c6408d83b915b212c41688daf1f324b5439680a1191a1c1c15f827f03fe081c35e86c1260e039c07887310e7e1bd46d580392302159c0b581650696194c6c089f90d1a33541e1879b165244ca15fc319057e0c641e792a11c5202847c082ca9f870e7c01c4f81801a0e3414c9199151e3e0419987050e621cfc1e187c51f2727dc4fc92030e3f251c7c943c393f21a3466a879b2406267c47d8885131d0ee6013802506fe01f483d872e82370c641c0880d07861c74517871f0eda060c03e91fb05a24a848698299053a00343dc8791028e421c1e78fc302ce0ee408d848b2395421e13f8207167e059407343c38632203405087c107021cb43dc87c30f1e421c83d82cb254232343af829d0785421e40680a10f8201f456686528787420c3b0828520ee106c4a383c2a1070ccc83bc6bb25624cd25cac3330d862e54526505f9e62407281bc9fd1366340c4e150338d7a4c1c3a750118eca38f64b28c7585f6245a406c78f0f721cb44068c751c7a327c8088297053a3fdc1999335006a2c4c45750118f1e1d827a4c5770ae210d42d44e3d86321d7c2928f9f168a30340434c758f1e1e441c08319145e38f403b8c7505921d840d98523001931d651787911c7a01dc02e87b90e5a0c643af829b05320a5c161800d066631d435d87310de60fac1f68f4911f6403691089f89f971e6c4fc4f49910a267c29a850913812e560b78b949c7b481c517838106320b4416592a105320a740068333167e1b040be81ff1f9520363c887c30f721f041c0872d063238f45179207101a0b4416592a121a60a6414e800d167e05f40a3816702060f3c66a8c3903fe403436086bd08361cc48b9480d8e5a1f0471e9207145e1ee43c887c3063204d403b813b101a1d7c14d8299052e0b0c00680b918ea197c66a8c39201a2cfc0b8838d1f6e1e7a6d9d0fd0ec92cfe01c91ef1b65203671e8a2f00ee04d438b880d0f861cb43e085a50f721e3c1c0831905921d840d98a4b001a0f8c1f386bb0d821d0437a81e5040613fc1a9846b167d38f6406878f0f861ee43e083810e5a0c6471e8f9f140a0a6414b829d1fee3d2420090db26693d263af803526562c4c7a48cd5187240347db915ca01b24744b589b7134a0bec04b88569f6f23ec786cb2119e538f660692df0e51203625d84b11e1a20343af8e3d1fed20360148f0d006e1c7454b82310e4212dc25884bb004e1f0c39687c10b4a1e3c3c887b907020c645a282c925da021c6d18049205e3edc406820708d53c3639687c10e421c7425b84b1097600a401387c30b4a1ee43c7879106323c34230842f1fee2d14043804f0ec13c366d587c1063200648398dc9046200e4406875f053204c459f480d87022d14976808706a6013c89d8b3e8e5b0c643968b37097612c425e8f0d101a0e0416481b3001a14741ee83eb06661f0c3e091f2901b1cb459b84bb097a3c34502880d03be06cc0d187250dea1af2786c07b0a3e1532406c80d0e5a2cdc25d84b1001a14741ee900d01020b1c00c8e7386324c2a6d5d02520392036396831905960b2403d81b3001a0c6439682c903660b2c03d8dab166e12ec50284bd09621c1c28e83eb0a8e106c1998725192239cc3b0858f20521dec3bc8cd513f226c4786891112ba25cc4068cc89e1b3c342878557164223bc47d879f187a44ca786c8f712b625c41c78f0c9ce71cb428e8b370976281418c8dab09620f74165807b059206cc1f583331ce5356646c8b1d1522236c4ed89c112ca35644d84e738e4a32443b0877b130e1de459fc94718712cde18c8ccd14f22cda396c31905360a740068e73202240cc20384bb0e5a2b6404082c3167d40ce8088e73140a1c92808ce73053a0a6c006875f06321f048198a05181a40443948ad904a2020481b50118ebe12c425e83dd202140de39482810426082c00c81e3085e0f7435d932b0e9e014424850338632101c25d8c0d0e522b641288081167d404614e829b0ebe00341f587c3066647ca7dbc03522120f3c3e18188987327f448c89c312ce25ec4d986330a1e30e46554fa191b623645618a910f0a3edc4da4e739ce60b0c14d875f0106020403d8319001a2cfc7d0802b0502084c00c842f07ba3fd637986ba967f12ec1ff802b00322cfa7d0d2070ebe12c472483eb07ba1ae400c820e9ce73fd49038e731f423fca806c3190596443428b84bb0a993fd63af851f0a3a458c0d9800c9fe70c647cc91110e5d39ce18c8f990eda1c5c5178e730e3a300c5a282d12542198c3af829d001a38ac2a683ff07be487c360874103fe3cb40be8fcb828e059c1e74fbf8a9e153428c85a68187030c84c4fb98ef2040c2eb4a4f830e166c64449cb8fce26dc4e58a4f24e13e964d285e5138d3e4e4d085e513853e4631989c49f1f10d48a590369ab3301c28786331c1638347748d59143d3e1e12182829efb2a846554f73a276421c2eb4f6d92de0a3c4ac4f398eb63ce27a9c3091a1935962c68d649e87189462f8f419dd213ba2a9ca91146232ac2a98d009cf3065c0f747cd9f6a39e21e9c7cd19ae0f4c29a48cd876a) (q (ReplayFast.packedGroup 6 0x4af401991ee8abf0d4c137823083e709cc0f9400f801e285c3af83170abe2cec00d455f8b161464292831713b9130e1948b1a82970c9c2af400f8f8a273c3de89f90a32267c00780c78a422702007c5050f7a252c3e290651316245c31285dd00d2414c440888915362a444328817114e16bc2d8866d0cde130c0a5892f05fa003c063825f1dd2336408f50658a32148c50b832720ca4ba42afca171426157c3b4489b871e226a79bcf370b613ea61aa8fa9069944c63af90289a17342c483512d8e8a1d1c01c45698a4a148c2b4865d22e12e1e827843d170d2e0e5c189a49e172bec93b83211e1529f60ef8a7ca22b44543a78035115d445666791d2a2270a5c14e83331f1111ce3bd912888e311cc238510ba26e269202dc05b00192cce20d8b32815b02b4006474d8e9a2692373c587086a35a42748ad481f3143c31085e10dce2ee447788e91642219470480f90b61440e8d382e503d608c2880c4070d4d3a6e25e85171d3543f614f83cf21c20094121834b069a1df45fd8fef01460452870c29f1fe20b92278c76d09e10e261c480250e2e00bc6a0911514830a6c5204941927e2504315805112a1214604b82f71722214468050d1812e340a7cece65251a15bc2ba80351f39433621d906ca197002c97b50c980fa0c2416545a5880210bc1e484672646169426e8afc987730ec2ad50bf80ee0032327c72325fd1936326864ea17b14ac78c50a5a5da0b2a84cc38d159644da845c08f1a05421e2748660969326e41644a418eba0a6414e90e3045d193e327803883431df45a4826f0342290282fc4e502da00e2183c1e5060e417a81dc31320750a9e68882a7080e0032807d3070d8233ec86d925c9ffb002c00392d10d45272e4e589509c8b001c5c28e4509ce1d3a7faca170ec13fce14c83529f5f18540a34f998dfe138c3814c858e8232127c9c6ff0e0a12c424648f78aae156c31088f69f031d7c3ad83bf063a0f141948c5b069d3ad61868ada9a5b10f45898fda970717744e3498f871a2cf2010c327173a0084612894a80431f048cd832f131600844e0898f1a5a27dc755888511de2f6c3c28fbd1be5263e28488a9114e22145618893131e3ad43c28df3170616c2785cb9d00313bae5c5834e9d57262c5fb89da9d4318947b24e9b869e482c724c139005538de03c800c9bcf3f1c1a74b7386e22dca6d6c287263d204e74e8eab0019124e258875d0f1e204c2488493006e002c0f882e50f4e0e6c3bf48138f1e014497887c68def1a841858e610382367c14b8df903862af405b800d0ac2159c5d783eb0f1e1bdc4094dab9d423a426cfc297061637e4019816b03e23b2a6c0c2971cbd34ae20386a4831349a40c44aa78a4e2a9a665c77b045a498a1c8c73b07221e725e3c5e11a5630f25a5c95d195625ca28fc51f0a3a2bcc0064b27885e0ffc2304ad58ae6379c2b74a539f0a403a4c8c6a30d42070c56a478b8106183c2a4471f807207bc8e046f184a2071a1f3cb13265d081e3af8e3681c700dc3a08e9a8187030c08d872d0632038c85282070d720f9c3bd91cf0532309445182cb04a2013c7d7872e8d7312c47bd8ff487cf030c07190a5040e0c643b487c50f7a046c39683e709761ae43af829d001a0fac1ee843b0b451ae638c80290d1a42943838e272052017435c8995134625b44d2899712ae1e143128b268d731a344e085090a6622044428a9111de0f0c3c2897d13a625a43128caa87cf030c07190a5040e1f143de811b0e5a0c647f983e70592367c128872e87cf017434692070e0e0a5c14e8cbb010e1cc4012872f140a0fb44cf85371102221454888ef24420f0e3c289fe840f1ef4903811b0e5a07343bc8a4b178e1d840068b3f091604c425e90151fe5038e061811b0e5a0c64383837f14f2145c1b58daf0962038c3bc91990ec214a496e8a4a81c70ef480e836b06ae0c643b487c50f7a1a3407185510b0e081c1f389c10d720f0c5a58625132d1ae64c2862513210f9e4f089c90c4a26ea1e1c9c107ee1424298888511de1e1c4fb420793f21a3410389f70f0e23bc44289791956256c4af8955078614244ab43c394a6267a103c8fb11f222145618787131e268a071c68d01a63354071891b13fe26d44e9896922663c2c5c840e381a61e1c47788e916422a4487480e308361aec39883c3175a49c2071c55719963ff2061c11b0e5a1c1c05083b91b5e01cc1ab8a790a2e0dac25880e315f61f143de83bd203a081c0698cd50d1a030c39886bb083627e43c591330f0e23bc4748b21152225e46558ffc81871a344fb8cd50f0e2eb4477888501850f0e4db8bad1369081e3bc919918421d82071c11b077236bc050865280e70c64103807301c6003414d8fce81c70f0c103805d0e5a028408d83b91b5e10ec1f3843901c60b0c0f18c910ec21de406992070d7a00e40ff8bcf071a194c3e28cd50d1a27e43cf88fb110a14cc4cf41e38de21d82071c3c308720f941f3843b040e046c1dc8daf01421cb418c870703c61cc4378873f0e861ae401c820f04160604071828115321cbc96a84b702621c7c30f867d19a91c7e4fb89f90f3623e4561871f0f09078e35e83c307ca002c0f18eeb053232ea1e1c3c3191b1d0435d4a1d951e0b221e1c6bb040e1cb4050811b077236bc64687070e621bc4379873f0e8600e418c83c30592) (ReplayFast.packedGroup 6 0x14b422789f512f246d44a582f5050e204446d88d911c621045488a31163a22ac0ac803a8dcb060c72c403b889e27d44a580bf1dd200ec8ab82b9047a04a41b4885910ba1fe441586e4825304a4097866e80773ba401d8709025a2242384c06f100a201c3fc88270dc9047e2a8866b01f242744fc86e71316113c4fa80bf1022236c46c88e315da210454888ab17b6301c7748cab1a3634ec4bc91b512960bd4143836318d223aa07cc6e71316113c3358551017e01444e0850f0c421ee44fb85e101f2204446d88d911c62bb43848ac311262c744558c3d0f1216c4657866f0482047c40c8af8902327d43b2865305ea252c3c6c72d15ad03e602889c1017e259464583a712f2407407c894a8e131784310850f11b623644718aed15862c744558bdb0f1218b468e866f06be338a373c98b089e27a44fa464382ae20422e3c2991791171603f86050a91159e2f08ea0898703e44bc444f99ba130c3de87c5213a273c2278a9b114e220444289f9136202fc4cf90bb13022c746a58a9117b617b457f8ee915ba19bc0ab8bc2889f0ca422787c113ee130c3e289cf1362267c703856713b60fdc6be898a8acf1f043e291b9133e130c3de909d139e27dc4d88d7d0992223445389748acb0a1c4454501933e27044fb89cf0bc22a6c01f81f4862f002c21d8f8885470c5c05582a30ebe2cc450b42a3862e162c6918a1105460cce57283328547162c508843d1a4605bc5d98a7305420a8c5ca42e395524c1c58982e286b70d6c1d286c107ce0b8e171901688bb0dfc1e74333866615b460743cd82de2aa2195c435170a285c086426b8a363ed42a3854920f2102430c41ff864e012407787690b264ba2077c0490f8201447738af50afa164c2c7801901de0c8483990cf0e4a37240e581ff042609ac1ab836b13f227dc3c388e9152242748ae426b84d60a745ec426b837a3ed428d8051001a1e341358ddd1c520f7c2e791d30d7509ae7da851b0106150c0158a230a02449a0ffc51b00a20a041e38fb5206607fc16482d10eba3fdc3c68f7283972d641e0901c81df01247738af50b2600642be832701de07940248af50afa164c7738019064e03bc0e787c113ee01444fc894b039625940e6c2f3122d072e2c789cf0afa163c4b2891700a2072c76780971361072e426884f158623ec62f89ed213a1fbc3cd40ef982e03ba043c315010d02be4ae8ddf12b1021628d845d0bb2438c042404980922bec057410d8dce2bf2057c0491afa1f1497880510f82073408681e5182e012419580af04d64c1c83a81ca821b27dc4ed90cf021a1a044f641cb83ca261c13586c10b8e33ea086c9dd133e26c47a689ce815f00cc01a874f13f227dc4ed90cf16024cd44ee841b16fe1a048dc90bb1e95023618a8987173a2e9400c80879b162d6412581ca8093021c29492f1064e04343e280af079a01241098c59003200e432a8d6880930c9c2948009000e01249788051039a1f040e58029004a3d1c247808d23322e7400c8dc91eb200e2057c10d064e021c294800700924bc402881cd0f8202bc0f282a3205e082c3b48e1903963d1c2b243cd810e14a49788651087a409c2e2410d864e09fc3e283cd0782021c294804925e201440e687c104d602bc3b482db0b8a4cd401c8567021a05c22e2c0510f8227e44b289f7219e4bc40e6843d26561aec87b87310ba2176c901838f12f109ae1519028815f02bc13589f112fa246c5ba896884d709ac926445d8a52002401a8642810f4bc404380510b8a1f1422e45c580160ccc07b93310d82079488a445d8f82014404392f1219e01240e6845d083610bc4fc85a313ee2dfc7ec826b97ea09ac057445da19e1b0435d81e50e622fd438480af17ce09ac4f889a312fa31444a7426ba19e276c340916b04d60d744a18f4d127d09ae4838939230e42b41fc4087a5e201440068a9703be284c35e874f04d6021c193908e810f01449788a9703be1af43a7826b00323bda024d2f100a22a6419080490f8a021c58982db266a168c22d842f20e60032043c049010e1f0402892f10f8a0c840e685c50ba2405440b800b0a4e17643ae89871c5244341ab84b9210602ba043d2f100a211743c68027010e205a2e2c04925e24bb440b878d00a24bc402492ed102e149c00587c515321f0442985c51e760f7484185a2902f3fdc40b800c90a74bb402487c525e20c8402881cd0f82002c29385cf0eba261c7148e2d06ae00d499f80ae8f1b014423f845c80931f1402889f925e23364003829d0f1a389c024901900ba1f04867832100a207344298b9d1e1a330a5bad0a116e9330e47788fb22ba42844cf8b7b139d214e3e090cf13ee214c4778bb690a71f0442989f6976f46e43c24853939e22144ed899f0bda330c29b478d8f820144978829d0f1a14a48678321039a0d5c16383c7077a40740578b9d13f200644fb82110f0e073c47788e9109e214c4b2897918220b840798bb6815f433c72389f313aa25fc4f087e712d627fc6f680ae9c8f42748ae88fb11f22c8456190e921aa27c448d896916eb446c5ba89b48f1b1f0419090a3059a0d5c02e87c51ce600645ce878c99b30c8401481bd19b20a7453c90a299b30094014808715b1282e14d911293bb25941478978911327b44b2909d21761a0434448178642282a22ec8171c8e117240bc4e30e9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xace1c782ad86ba4b6214ec03900a214a41598761265e217c14e841b21e2443c875891f04f3141c595876484933f848e541ad998a472a0d0c1a10492466a0d0c1ad04f619143208daf02121c6c88f803904f2122c38c8fc7034109e63bc827916c909ee02887170f8d09e686c8a6914d909266d781090ef21c6c28d8fb50bae122c23941ad9b5e04240d691b1199506b63bc8daf02122a9c521871b0e2e204c0d6800d0a2e050c2948710835b204c3be8a4b0912176409c8111005611e400641798a0e2b720aec5071105049e2cd8589139e130c4d84113830e166c33e40a380721d045a140918f86028c4a58113050a0e041648b4500ba273c093899f0122236c54d8bdd0bba27043b7879513ea05744ed8a030da6046c497415d93ea06ec0e08acd125e01f403b86cd0dae005c00689e50b4a262a048c9f502260a14051894b07020b243b2815d0386070449783030dae0be448b898b012225920aec38113ea276c3298a030da624bc050880d2022261c3ca41278146252c08987b9050a0e041648b4513ea020c855807b09e2245c0938765060624bc0d981c1166e00343298a03081214742179076824f273c051894b07020a148558113168a020c27889ed00f61ee44fc82c911b22a4409389c10c4a2ad43cd91c5071a1cd40ae8acd13210576142865302ba392c6ac412789e21e044fa876f0a361e541288acd261209ec0ae839b2275044e14280a312960e0416489f50f86044c6019147038609e2089c99f050a028c4a58b450bb601744fa8757139e2f745b1888115362a4443288a702261ee44fc41138146252c1428b4507020b240938979051e25940a185db13ea1d5c1c98d49022605740e181c1148e00ac49789c1092a0c0c36b862501ea3ba4372415d93ea276c50186d3182624ba089c979051e25941428b4502860e04164838d074a3dac1d18ab50f3e430401c89b11382187c46585210ede291c08992b5193e08040e192cf0aed049e2ed805d13ea1d5c3e187b9139e27e4093839b12ca05744cf8b6305f20bec4978917184a02844a3415d8286300c301807b048a0dda093c7710bb61d5c1428b73145609140798a47180627044cf862519b5028e4fa8757050a0a24143828d12f225941b8839b10c62dcc07987c30f72273c4fc80a30bb6049c121821d079e05cc0ae8c1d007202fc68684c11362427433788a9114a2c8454885591dd2190c3cf41278bb61d5c5238c031382267c3128d75112e22145768e6c81470a141448979050e25943dc89f90f86273c1cd8b730ee20dc44fa879501461c5c4ed86d3125e322c50140a384921c1c10a828712ca0a144f6910313ca1ccc37488bf11822bb447e8a392622245c68689b0809b154433586210516427201dc5510076165485d899f088e02fc02688db11b2238c54d8b1d1156028c4b2862d035a01444e086210bba3d3c70a8b890cde128426284f3024e05e4416887e835b00ec2ca899f009a236458e82ad0146259404c8551217618b42d0808f11c622ac5188a9111b6210454d84c3088e19ac05f89f9213a32ac6bd8979035a109c4a58287263a117c2ee85eb1382126419280150c9e1b94600842302e605e40738823104a01745bb88690a6a38841fd46e5978648ea327c39518c21e8224cc5db129625e43b883710aa242ec4cf844f125e126402e86e50f2a2b3484a4499857214d42ef8d6088bf35ec5c7866f0cda177c0bc84c5104621b42144427889e27d4050831b053224bc5a2805d00fa2d8c2ed8499159a32fa0d6c5510cd642740518965009a236401d8595133e113c4fa8b1d1af642ec31685a111c622ac51888db1536111c05f8427084a06b44a580a1169906b62a8866b213a27e4143931d14be0e543fc8bc310f606b473d40a3807616544cf804d11b22c74156808f11c622ac54888db0986154485d866b061e028c050894b0f7227e484e8f6b1af638740f289e5185a27b422f897906e2218c6258c4502e6060c33785db09e1117e8bc8cee855b19ac2a88d4b195e01444fc40a3925e013446d8a9b098600ec2ca899f089e27d436986cd13b6279405182ad0c9e270431085dd10ea117c22d8b851a21193e02892d70212218a156cacd01be1a8401483ed171e176c2ee90b51381028e14b83810c9e024686480de809b130c01d844f13ea1d9417785a112ca01340508297070224bc86482c90da6276c0e180de809b252c01d844f13ea345449780150aa219ac2ca84c30f7242744fc87650b422594177899f2176013404780a70146352c4468a9b0ea22794501870901220ab414489ed0a6625e438b85db21251d460f28dc9260e00e2384c9e5140633fc4f693150e2e06d44eb86a0809b27e42278adb1b8a25e4144804d13ca280c67f89ed0eda4c5438b8e2b25e61d4437f404d83ca283c81782eb0866115c150804c898700ec2ca899f089e27d43358551017e27dc384805113821404310888d11b6350c3b2808f05de16844b28b0515b6130c4a547098cd6113c3e345a1889e27d417c82f5125e02844a540c191b203045488ee88077113c4fa898b0076298a0acc98b089e298c4fa403b889e19ac2a885a1064a1b9c07c803b12ca07940528e1d2076036458093071b92408c3a7403b81f227e4373844f00762cbc47d8aed1021047e08d8ad68077047c16985510cd603e484e89f90dce) (ReplayFast.packedGroup 6 0x379c03cc07913ed0dde3b483cb078a1f147d742b3a3da0aa62c9840d251235f428c829d802e36a213dd1f707c63442114cccf0add074e74280b882ff051c83f80e680ef1ef403b4107977e329c006407780ee0a6438c90491cc61dec38b80050e3636bc3838775063a48cc16586190f8a0d3c1c6868d1e3a0a647ef91cf142e335408389eb12d60f0c49a891d136e074c17b8554820f014c4fb40778e2e00146d787190e0e01dc04189f90eea0c7453c875f052e0b4434f854d17a6176c307857d19aa27dc594915c80ef1c5c4fb8077052e1c5c0028707063a1f144fc80791e16041a03bc717000a1c6c6d787190e0e3f7c18e8e5d0d3e29e48fd87c505961a3402e80770dee27dc3c288ef110a041c3a685b4820f01e45ce91ec80f31a3466a80d300a64574751910a80a74a743468b28800b1c6c02881a102fe014c11480790846001203cc22900a605fc0d0877900a21c6c6d780790846484c26080c3063a1da47308a4b001a2ebc245932d020e19dc2d1801b1942199c0b1814301cd08a60bf827a833f37b44ea41078ef2149c90e40798a421de403c848b243a10ec8ea80e3a3b2472a03cc77920d6307a029c0510e2e068438d822900a6146c14e82ad00f2038c4fd8391129d01e611480530a361c6c0d0829d055a3ed40bf877900a236bc3ef87610982067c154810700f248242a4907d0932199a071c0530a361c6c0d0829d055a05fc38380e312ba25cc4a189d105ea371a071c71700a6146c38d81a1053a0ab4028817f1b5e1c1c07185c50afe25e4159837700760fa2159c9fd212e0aca1bbc7651b8e23644a8893f22a624da071c71b00a63ed428d82290ef2038c0cf876081c71c6c0d08053053a3ed428d822902fe1de46d780e3001a041c03c92090a9a152420685a72006395499742ad8ef2415a029c2290e2e05fc0d08707084e11e402989fb12f627444a689a112320d7414485ed00d22c0c47289b305fa0bcc4988967034702943e5405380a21c5c0d0805321da1c1c38b8051034205fc23c822908b6014c0818779055a461c4b68939120e1e1403488ef110a2d9c29b850503450ab6028817f00a6097a0d1cba51a25040e87681a30206097c4a941a392fe269448e893512a20bf40348efa8207097c88781a3230e24e45bd806911de221442185371a0a36b2029c7070e2e06840bf822908f21c6c26087791b5e481c01c810315ea0ab42d1931b0a42307c32a8285243a17642e98a75001a40d437985db027e069402986bd02e2073c1c683771346253c4b4891b264e0bcc55c43778f0a23bc42183770f0a23bc42782d9122e0bcc4a5437792a624dc482895706ba3b22156c71700a205fc1148af50e360684260870708f2116c9038039265a130c2c384c506ee073c156437793fe4284899879f17324492156c2ad12fe37b44d2891d12a22c0c4db42ad86ee17b48cf862b05590dde3c288ef109e0ddc4a0862b015e25bc486838f05e62fba1bbc78511e622ac4748a9111de0ab41bb8f5f19691316028871704521c6c0d084c10e0e11e49038039265a130c6d781030ef21af436087310de6114c7e88a4b026217642ed861f13961e6c47d88f9110a2b0c3c29298898707948f8445b92e6250c4e992551222265c777835d00d223bc77d884305de0bf41798ec90ed224a44ae81a51e6a283c6c5845b0b4513063bc84890e823cfc9834479884e11e224ccdaf02061de47dc85d30de6400c35d40e38ef212240714479889e27d222cd2070145109e028817f0e2e2f5a1c8c97d13fe44cc4b482f50eca23645488a310f3a2abc669422980a21c5c0bf8bd700a21c5c0bf81a10ef21c6c38389f713f227d44bc894b000a3bbc008851b053a23a45a98a91213a415c8ae417f8f8a05fc1c8822888470a7428d8779177e3bc21c8cd31109227d2114c2290f8a01440bf871703421c6c6d787190e0e0e444fb89f513ca25e44d890bb08464b5c4a58eef06020a244778917164222b40c286af0b82156c2cd808f1911108e1778423125e172c4b282fb0772245a211c2f9060625943898916872308a43e2805102fe1c5c0d08daf023a1c1c4fb89f9133e27d44f28979158a1e1c3c2835f0bea1fb43b288d915220e444d8817919f230143fc42298e36447c3bc8daf0a42465431f82290ba6122c124c107001908ce73090bf059508a60bf871b223e06843bc8daf0a4218fc8ba85d3026608a4290863f0ba6002c0288c9f046636342c28d710ade19f422c90d7064a4b5a119c5710aee160422042298542307a0bfc24904521224379817f0465068e685890282ff08a437981a30492002c38d911f1b5e05fc32286bd032e29d435286bb08a2114c33e422984921c6c0d0877904522c343a09261007108a611491ca8347092438d911f0ef236bc28d917503463ee40d6c1ad0071068e38d911f0a3645d46d792791a62092400587791eee1be4379803903d2068c2a392011dc2400c35f41a38d3e067c0d142498e36447c0d087791b5e092428d8d3122ea0a74006810700f2175c6a38f7723f10a7628d87790916101c78f42498e36447c14e800d1d3a47443bc848b04910ace15989fa853b1c6c88f852922ea1de46d781070f8a175c37981a1020e447c29485d30c8a18fc30f829c856725344fe897b0566259a156c96d127a269488582ac86ef24fc4db895912de)) (q (ReplayFast.packedGroup 6 0x1a9a467c5e123e9232e3bb835491831df41aa482784c6162441348bf84be466c4bc48b9938201e4829894a914b06fc10644139f164b34209854a912f05041a548918bd21fc2445d1bd1159220e02c876090ff09dc891487b8a1e3a2a325c761119e081c027900b1cd118d696d890305ee24da19ac9790f2e35aa0a6c8ef11f6317c3f740958a1e18d404a85588253192c73b40ed80ea03b2021c6210bc2236c46c88e315862c7445587890482224c2878559025219bc44a85b1029a010c3f6833520a921d62f48c6490db1df40878a2a89bf139426f85ce90d31d945498e3090a72e64597403f8bca00fa232c29108c9205e1898816905720642b988278ade02a41f348199426285a40bc0ab141e3ccc7f548118c763aea406c297244d20061b5829906ea0c141cd8adb05ca1f7c1a5826d033a329445147df8fbe059415447dfa312059408a47cd8af210f42b747b79e620b923d5c2f5050e378a046cce501191e8618a8f348d5f001415682c10d45167681486af0b3a0a8414b8019010d1d462c384350f8a3e7457a80168e9b147c7bf471386160a5c1728a7f02d63dc2388c30b052e07ac1728a7f0e1305ac05b46f7993e0032379c597111d1ba63bc82ad1d3a122c58981310cc107160cb81c48da7148408646af80f640a233bd0352051199e21a85210c7e15ba321d323160d185661688fb164222e42ae8b2d15e1171658a854a8b6b180c85a45a59522301a2d0c1e500f60bb22cccff7059d1586240822e84eb161c54c8017173e10d455e84671f3a09d433c85191ead14f63d5853c86a3192c054835080cf17dc0338b628aab07ac056415d8eca236c56185f5245e05720a8c63102a219ba0bac63102e900fe54d803f1be1148e03f8acd0d42103c2038523005515062bd8f7e8a5712ec39545299ffe2d0a293c75b08020f72292c1c3081647ea291c87300e903fe05680ff00b5140e2c885491abe01d2279c313130d13ae2c28d22898b1ea43b044c3a62609e20fac52d03e913060058b3e893305a474644939fee4b3a114c523045111e63af8f7288b7148461043b18a460ec2213c2a11675106608584188847292c87c43e98a3617121e1c29721910ede28d87cc876b149c51141118e7e36fa03dd0452069003603d800c820b041400640ff81fe0032058c0b1001901c6038800c80eb01d4006408b8222003202cc0590019013e027800c8097012c006405580aa0032004c009011504660048118822b002408a40b9801202e2003c00702310aa60038114816b001c05a40b7800e02da05ec0070179052e1518ce502960c4479a808c83c30aa40f087a5175d07861c88297076a07841db82e7016600e47e991ed076a0edc14b82e701660aa45728baf0ee600e47e983911e3a00340f0842d202610042c083eb09261a821dbc3b71499078614b81c103c23a5c82682e6876b00dc1c88f1d052e2c140588e97001a070453281f087230a5c1548f5301563c241db83b5207e333c80b8e6103e2375400642f1886216242ba42a98ebe0aa41d382e685672d344f242a9942e14943af875b00a202cc15483af1e2206747d58c4285530aa450b851901563c7428282b324fe241c49c896d00d22d8c28c896d00a225c42f285dd12fa1edc4b942b3816602ac71f8a170a321d6c1d387b31dae3ffc4a5891705122d344cd8a610f721502154c561142e14640558f1d0ed202cc29185250ebe1d6c48c89a1129a0aa44bd806900a2270c3dc83a713f63b5c6c982fd12610aa602882d3075e235c7d4417f8862118209ec71713ed01de00287170e0e01dc099813d0f8a05fa044c93f134e0224486427b938a274c31089b482ff1ef403c868d01a627dc3c2899f19aa23bc1e1888515ce4ada09ec71713ee00743838717000a01dc09987c50d1a2bec3c288ef110a267c48b89c11be201a44a54133803a2d4c3e2801d0266001438b87070f7a27dc4fc89e51382262c4d889cf1d7e313461e41338a3e4a22081c13d0266332a00ec7191b5e00747eb80770e36439c3bd83110736483c7e3813321c20f3a044c0691b5501e6227891680a701746f8401d8e2e00143de80770e0e01e48f689f705520074383800500ee1c5c3de807923da27dc3e2805304be161c5ce8d7d077e040c1e28c2b142e0fa200ec9eb12a2271c49a896b134a179414382f10f0a007452840798f7a1c5c00280770e3636bc38c8707071a0acc03c817f0f8a185434692d70ef63f1c61583911a2247dc13d90f500120f7c04489f908460f3c0a387671b1a15cc5e48cd513ee0d24747870488471dec281868d0e0e05cc099817d23b608ac37a803909d6187c9a383c391e622ac33789ce87231dec1418c5d04ce00dc019834d0e0a19943af8b5d1eba47820bfc3291b5e060c03c801b05660e3438b80050f7a01dc38d87190f8a2c6c30a868d19aa034c1c8877b1f8e05fc1e78c4b0506099c8ed4391a216439440090ec80f335f403b838d07220f0c15987bd000a1c5c38384230b32161c03c43c38e321dec7e38c2b07861d82211c39105660e343de807707d101e603c90e487d31c5c3838769078a1f1412f810318562f241e1d29714850e46159838d0f7a01dc0028daf0e321c5c3838d7d07221f145ce8a1704be0f146158103820625ca1c8cd7d1c761d7c3ad852b1a221004006805906ee16643468cd51396) (q (ReplayFast.packedGroup 6 0x65c55f4493816e124a334c40708e5160e8cd8779000a4bd22aec0811271155638c8daf14f2136685f912e882714642be8fdb0ae605b4209448d86160a5c388864a882b059c15443f78dfe1c0c271848c86b700dc019866885b735f416ccae3064e005c26c42759d0614c2139c3111f2e37ec2179025206a469c17282e70aaa00e2134c8cd2039062e35281971a2105367eb804f930200860a6899f00f200844a5806913da013c4b282870316466c4e085091b5637c436d8758831701e4179828700d21e044bc8e3921ba17541c788430315013e01087330e6227a4188814d133e01e43cb8021129601a48cd8adb1382023c3b488a11be226c44408b1d1c190086398873300421af40e7804f12ca053403c844f0f8a0c744e787691cc215747fb8f9f125e07bc17b803304d209cc0c483cf06ae0dac422897911de0a3c1c7884f05b1008603c804f12ca00844d88097029a267c4ed8781219e09d48cd89c11c1a313474842758f2e25e43e28888804327b44ed8681009e0aac0a6899f089e1ccc13a898b07ee0b6c0ff83210ed227042c186e90a12273c971802113b90b6e227873304ea1b52027c14d0e661e5c55e804f06b61e842c38ce5082a0b6a3d0c7330e621aec0a689b1009e1e04867899f083619cc39bc7c5139d0d6e39987310d7610bc58086d4809f1ccc398809d0616398455e8297029a267c22787c5139e1574027912f077a2ac405880ad1686168a027c05d227a013c558838d06b623d44d8455d8e661cc435d844f0f4210bc2d1414d8f021e5c22787330e621f144d389b1213a053418e873716421fbc4b282970e221dd43d489750d7636044c881c308361a7c654855d0a9a023c0068439101925d6227814d0e66269c3e2831d0e6e2c843f7896515c600640e586d48fdf01e43cb89b1213a1ccc3988c4119911cde0a6831d0ed21e5c3e289cf134e42743c088ef11f61cdc8ae836b05320b2c47e8543138247ac61e47378f2e1e0439987c5134e427447d879f071a273c0a6831d15c6262c4548d1b11de113c00c89ed0e6a1cdc1698ab1052e072c3888e19234e1ea43f789db09263c547b8814910c11fbe14b87750e660c743cb87310d7646ac6c08baf1322417c0e18ca90ba225d20a6c0790f2e1ccc3e289cf134e26c484e89ed129605344b289cb115223bc47d87ef02ea0e4c2f0897912a227024e5c73300f227b43cb87c5139e269c4d8909d129605344b289d70e622c844e5841b0aba023c56d89e99602439a4e5cb710e650536398814d05e6272a4ebc0790e620bbc1888965029a272e04b884f16423b3c599855c934f1ccc3e289cf13da1cd439b8079089e2b042be851916a60bbc188831d125e25943a8894b029a0a1c4c58843109e01946f087ef0ff223cc56188ab107a1e6468d87ed06c634224cdc5dd1d5503a603a80e8930f017414c91e892eb20043bf49518a361df45e849419282146c4a885db0bf6180c7da82ad13ee1de402889f90a36329c245924b052e1cc471c8bad0c3e42747c68a7692a3146c3bc8ba5089e25446538e9d0916466465e813108f241f46eb866092a31de428d91929283146c77147a18e6203dc39945d586ba3be22c5c9790f120d5c89791188ac70144374858b25e21e8416d856311de22144a842db914215f42c181db0f02162c2c386d505b6076c8cd86a1235636548b28ca9128217446888f45181e175475e4951a3361e041f689f9133e439c29b805d128241c446b45638afa466c4bc85830f02162c2c387890f0a0d5c38385632232433c4a088d71cd61a822b1c57d233614842b148a19382162c48b857d0b0e162c3748951131625d44fc899f0c4a22844428df11172017446b83571be623cc455844b0cd9228645488ef11f61e243c28241114125d64cf85090a62220454d88851522229c47789170f121e1412089f9114305d43128f408ac7160c2be8563055a3d1c35788a092a714848cd86ae92a3160c4e749418622250401a80b31019250614b831103b606244a09025234e00e24a0c2970622466c29080370ca210f42bb8e97200e250482c84e30ba24bb47a2837f11ad2506188919b159611748d590f28dd315f42c187812371158e290857d0b06076c2b1874323aa3a7415645638ef2148435e80f70d7607ac2b1924f229e174a373ca0b183d02363d0808c86670c5489881e51b921ba4819415986c6286c15a40f9889e27d418780f913622aec69284e5204a0ccc42440f9889e0c3c07c89c100a227e40ac86e703ca0294175808f0c1b262c4fa86cb13ca283c20d855d164223ec4a8879a81f3262c22789f514c6113c4fa850f0b8227944a9894111de23ec07c89cf0b22183207cc44f13ea143c2e089e5128223ec07c89f91c6225463988b008c1b0a5c64589510bb6183488e89f692a340d40f2895107be1b0c39887bf1f9524f62c889b11f9224f24a9c50f128223ec2e089e503ca3ab4766838d1c1627e24a8c75f0a8d250659085570836283c84d493d815604a46928dc51ab523b618d88ec8abf1ddc2af493986e6070c6c4854b0596101c7fb4373859a0dcc168493780de000498744d9881a164c235846709b2190a170c09708363a0417048fda3361df45dd48e594863b9246bc2971d3d0dce1b98ff6870f300c1c3861318062b340e188d7059e44047fb48d79806070c3098acd0a8a) (ReplayFast.packedGroup 6 0x20c441d80fd0d2606a45bc90d5100224dc3bc8fe722ae40d4055827281fb1c1c0d286a313b5017e093801110aa2104561835d051227d448b80471dde1e240e6830114c2019402f823f09521f5c3f8823b056e207c4188a3916f206bc46c818d15220cec1c980fc856f2b0c777835d0f1212a4093823f10aa2104144830100ca1f5c3fa823b1c86207c41d8a390352086c46c80fd15220e4a10bc289024e2b0c1ae87891dde12a41e68895047e19ac42082b70a5e08ec0e6c12715863bbc11f835d0f1212a428a8890824f2104144835d05762fac0088855158627d47778789060212a40968127195a276c30a86d90fae1fd43f68809107624dc29780630c69049e1ae884117d600444fa8301122e0bd44b2828905762b0c11b87810f1204b42ed832f05564b5c02e82ef10aa07348dc81870fc226c410b812718f5085e1ae8ac3002208dc33b832f05564b5c77787070d4606d452586a113ea27e487a82170c1a170404789e51b8a07943579032842f2b0c1ae82370f12176c77784a913f22154144861f0c7217442e780f30ef20ce48a0821713d907360e685490b2a15fc2c8909d01f107363af87a9036a0734848451595860d743c485e91dde12a442a82890a2a16b233bc9c11be6267a2d6c3cd112908de3df82368a2b16b428a818d228108de0288236802300443dd82fd046f2b0c11b46359b76225230acd9b13b50f3611f90210dd10bf60288011802227e2179cb13079908de4e786ad1381073610a819d17960cda008c7c5002100b6155863512420bcc4804011906e21544208ac306ba3bbc3c484a900221a4c6cd8b7921aa273c03c8a8d0be627043fa87d7128220ec40f896518220e3c179921114f6017c11b802d01f900464e7801113b620dc561835d0f12176c54682fd1382146c14488411dde1c1c3d085490b2e259435181a5039a2faa17ec8370f2e0b6c1ae832f15862a343c485db1dde1c1c420828905560c444e089e521ce146c5a987a1213a26c42a6909b080e40d4156861513d90046561835d0f12176c7778707106e0aac17e8a8d0cee26ec86a851b1fce0ab44af838f002233745a9894510a626aa33bc35d0f2e0cbc5618a8d0f12176c7778707106e210415582db0d4633740d2801917d60bbc56089c100f2439c19982f312c90bf65618eef0e0e21041ae89c90d461a8466e81a5080e24445f582fd05e624a433b895c906f1f14561878123722ee2400c6e916fa26c23d0c05d11891ba634d898c87af0f5c6ab45bb8efa3ed42dd82471b1a29da36dc3ff111e152a346c08b06a519ce1f68f1a8c9701443e3442394961df42118d370bad167e3be810f14ad07460e882dc8b17165447644df8f5215ec82d81fb0a962f4c00b800d005610b43744493826219842e7448d8d4236543954457949605140a08fb90916016a229d1a7232e0b9a1bbc77d0bf6043c3228b5e8657002c1fb424f849e3672139c30d1b8a0b9c8ea902509be15da027c04f219e276c5f28be683eb1f1400e87c1063a2e7419587690b3e09cc978899f122e034c0fa829709263b2c36d883483eb33544d889cf13f225945c8888d16422a6c47d81f522ba2b444c34273863a1da42cf8b9d0656007413988fb110a2c841bb874119e6409456543778eb20c743b4859f173a1f0435d86bd08363b4c8f487a100ba034c66a868d0aae14cc4c942738eb20c743b4859f0f822e744fc83770e621aec35e841b08a6115c769827323d21e84325805d19aa1a343bd879f12f242641c78b1f12b10dde7e589f919aa466c3bc8979091a28a4057432b93f2013c00e87c1063a0cac6be8759002e0ddc8cd89790ce6187c850858b11f228a405787111596437c6399025077a4bb453f843305923b1c41b8f470ba119ce4fc804f1f9623e44fb858b9586433c5db44d9871a2b2a1bbc9f9003a433c0278cd50d1a3d944fb432ba5e23354867868d1f4e27da00ec9f90f8200746be832b063a2e7473084d901a60ddc3e2868d19aa471447d88f916422b0c33982971b3e20046fc8f71011e44f42ac858b136919ce66a8fb723890dde195831d173a13640698e610f8200744fc804f0f8a1da41bb868d19aa3e243cd841b08a623ec47c91eb16422b0c2ab878513691366195831d1cc22e743e0801d1afa27e402792f123361f143b4897906ee3e2420d845323d627dc26c88cd0ce6249448591371d86255a466c95d12522444147838f19860bdc96344d992b245b41c7920286ef1d6418e8e5f03860ddc3508273096e1caa195c4d90f8a00744fc899f009e0cac3cd87ef9382155631289ce865723ec44288b9139d007600e832b09b3466c466432b8656007618e8e610aaa007435186a10386102c2008a4114f213640154555863a39843ac87690fde3e2421784530aaa1a823f7c759063a397c0e187c50ed20ddc350827308ae32349914377863a3984205840114f200ac85f88d6865723d46be837706220cac3e290c30ef62b6c3f78e190e32483a1bbcd7d0f821d446b589790ef61fbc85e8daf1a223e24200845308e604143b48f8106ed23d600e87ef0ef623366b589788fdf1a8c3f786a0858b0b1485f8daf0d45222627d840b08d521168d686fc8fdf22cc205840107ed1e863bc8bde8eb30a5c9998ff68dd312d423146db9da631ca249c31d074a1b6c7b884928db70a5c18e82e91bf2)))) (q (q (ReplayFast.packedGroup 6 0x353c33f845f8132279a214c76511c622ac57688d90bb60a0c1ecc76511b62a6c97581d18eca23645188a9111b62b0c54d8de31b8607444d489d302f205743c48785245a42120e8c76511b22a445188dc31bc6238c45588db1a921fe43fe8a1f10ce203c1ec8927136a3bf4214850d19ae027c0e84429953614c434c83d7094e0fea1ecc76511b22a445188dc31bc6238c4558d490ff2219c46d8a9b1f7638942838b8f0c560f6425087e107f50a0e5488993132e268c2d2862b0469054e17c8965017a049c4fc80a1088e0e043b7876511b6236454d885515220a0c19b85db0f22291c22f81531326265c597896c82a728c454883810b560c6c9758de31b8610a41c78a291a022bac39887f3182a207c10a815288532c7454890ad12de25cc56e85310c561f642ef8557098621c4214445f8532364411281b7146e1a3219bc38109e200bc64e428385f2049c05e876511b22c74548838112ca27e418d8283135e267497089cd165e141c04d862b12ee0a646c88b4500fa23d43f089d885070be405e876511c622ac46c8a9112ca27e405f844721760a0c8638395072e26c44e7909d133e05e42f585ef0dc90a0e17c80bd13f202843b288d91522236c18d828300ba2d141428299112a45743438759213d0a0e5b1899e846b3ba45ed88d4824f02f44b282f90142111c0938cd5063602fc069876511b6236454d889315222f5c1c0823505321dc46c88b4500ba01f4141845f0bb60cdc468445f8ee21e54566879f1dbe49d219bcb631bb62652141c9d5170619c211ac76511c622ac46c8b1d11b6224c54d80d319aa052449a89d5138e2e0c4d289b712fe03d431686cd08bd05267be8978824f0c6c3b185950102233463f40bd92ca0be405081870b36049c3e182350052125427d85530226187c1ad82830292233405e414986360aac3b288d902922a44197836b13ee0f3c19b838d0f3e3e9219bc76511b62b0c54d83368aa71f0c11a84fb092a049c2cd818712ca0be418d82ab0ec6176c30584b90eca236c0a48a9b15860cbc230841b0f420cde3c48785136224844cf42358b3629e44808127030e259417c831b0eca052478289f913621d9446c88db1536034c4cf89c11522301c58e86331c1a1f8404789df00a603aa0a4c8d91522236c54d89b113f2052404780eb00ba08d48858e0b132908d6548823512e237c44be4235995618cc4e04149963a28c46808e0d12e1049e2cd8187125223b4335896505f21d9446c8a911462049c11a89f9180e3db46f14127830e24a42cd833701420be44b2866b231a23b453c87c3029200e427c867d0bb61d9446d8ac315360c6c3be8f050aa6017409389b51712268a2a9c29905a203ac76f907f06a5049e3be911f0bb600e43c28707195a122464381270b7e022c2ec414994f2052411a82990b3d08d63b288d911b625e45188a9110aa16ac18d828f13f234046e1838f1e4608d451443379252259417c81870b3623b433589f9063629e449282570eca23645188a9111b621542d58979051e3404791838f1452378c11ac08f15d637a407587f30062154c03e881f107620840158193046a35740a9c337067a048c0a94929863619043228039030e187c4b282f913f21d9446c8a91195624a41b58978925325e4492c39d1cde099c1e749219b963ef2480c8cd215523d63b78acd24450be646282f912c923b627d85fd0cf9162e2cd818706360b2416581c303762e848fd8a1707fa10b427d83eb095e19f205ec18724de0204855858b06fa05b452e9005017a015210bcff70ebe165410b48d39fee1d64613892c919b3fdc3af82178102085a462c0a1125d224603d88d284673fdc11946dd8dba385241bc4351032289a324c649144d209e21a858910551d466be8b0b0ea1109e189842690132a0c0df8c02900710d457e86c108c21a940cb84dd142e2b52400c29123411f8658e8d4301322a440bc879f1dd20b5c6b647a193f626d44d189ff0f4209e2183c297060d042e3508a02820308b4112810b0202120401547d583023d9c64447a19f2226d2374c3c70422084c0ef8fb08d5f1a941ef8a748d5b333c830446f8bea3382009c46f00251a2e50b8635886a209a30acffd142d16661c3854d081e101c6d385988c1b070434582c88bd3041401545c19c261d922d6cb350a6114be03f8a528953061c186859b149e005463d9321014e2224015814102862d5401c84f909b6044a1e6c4a9079914560e082b68a2301ec81544a99de606cc3d443cd81023bcc0de900486770a048ac42bb853e3f1215bc297070242ba158c2971e4909ce31291c4846f0c2c6c0421b87fe151a10bc3ff0a9507360cc86a2825b0a5c73a412789163f9c895911e824b0c6445140fd800a2c1a02fcfb50925011e0158f8515dd004611b89f9008e00444fa404795863bbc1ae87890952017c093884105120aac02381cd138203f44e781250a5a3adc10b83cd056222548ab8af7217504964e789c1065e08dc15592d715863bbc1ae87890952049c11f870710aa2104144899f04761644096812522ae450449e818d0436276c3d08802843708fc42a8ac316f21a6c10d88951076144c28887d481fb011c0e689c10f020cbc11b82ab25ae2b0c777835d0f1212a42ed8127047e1c1c02f80bf10aa2104144866b1bde319c8dc87d70fe21fd43f6851b1012) (ReplayFast.packedGroup 6 0xae41b2806e846b22a411a42938a1e3a2444a88ad072e223445388f908aa08d2148c2db003909f63e9881e84cf26b44de90d11229098e04b82f705bd074647d8b2124a61b1c48941b783fe1b520d3c8fb164227949298078832f1cc46bf41538b3640e2093c2e90e120b9206acf851a8d033e38284e11f2501f6734913c80db0c64306404586d63aca003c0070f7e001600280070b12011421a835100da29e427d807d23fa12e4230407d886a0f9a036c005000e011421a835107ce10d41a885890cce0c6c0c380a124ce15bc067875b142e0b2464e81b705523b7c76383530d8605fc62e9023024d0116002800700fa011403640cf8b12499c2c5404594f2061c2c480a1063624b4730804508023654133867924cd01b60038187000a1624050831b125a0b04036407d800e00140c380a1063613ec496840b00db16244968e6108c210b4022400780da00142c480a105f207440038a7900fa102c4018a85118901f61ab89cf13823f045628a8c800f001418d80d5000e10b40cb400786360354168800700fa00142c48573019e054c0cbcff70591054e1fe84630956287206ac00700fa00a400280a106361d8c06a81c70d16102c08b842d07d612c408541179fee054a06ac007000a0744050829b0376065c06a892d0b1210d42b991c10d861d8405487af0cc903ae0c080a901d503560dd8007000a162405081170add001e03e81d100da0014050831b0eb61d7c50b82c903760354003811704c5001e0cb8199004e2f5c0d383ab01520afc0038170834f24b421a8fff0d85045e21a892c81ab1d8c3e3865b0ad224b203ec005063601f43af8a17059206dc8fd407d800a07440d3858924de0c6c148865b199e197403e818300561e9427f80d5085a15b47fb8b6b022e09f406e8ba108d6398420b427d9fee0b440db805a81ab16242b980d51cc901f666783a90cb6162493780a106360f3c13e84ff005601f407582d10ada118414982c19cc2100402242939da2071a148c58924de028418d856f092e0ec42b88431250a00e473083a9082e13fc23580d5019e0f3c714827d18ba1eca141c7df0ae5099e7f6802a808b2e8494280ea808321541478a2919560e3c6808dc31bc613546748031008a010441d889518220cf411c8d5c84c716249338575019a0b2a0e8c051034f2f5c036c0050b12028418d8763070201b4290876f03a2060c0d380dd019a098c1339267059223d449642678b1239942168c9f1741069e3b7852107021e041688b4511ea327c7fb92671dbe1bc451b81a683a31e04002858901420c6c3b18267168a499c0d381d10c120cda133c76f000a14841c0858901420c6c3b1807d03a2499c16488f504ce1e5419b85cf04a24c22133c3810636162493382c90a42291c0db8c23174107463b783810f020c6c0d391d5066e28bc52385b904fa43ec1e7406d814200141c08589063601b40c181d10ebe0a6c7fb88d3085a2b342b986f1019a0b420e8c06d000a162418d8b4501ba03340e884db05e10746036831b168a03341c082c90302028400287b90b1219942ba8435085a099c5d0406d814200143dc83810b120c6c03681d10eb61d743b88e29059205fc14180331e72401c0b783ce8507162433283b10ade2e8421a8267837624b20bfc0372212231a036c31b014200143dc83810b121e4419b806d0ebe0a647fb9267085a15cc05486651972442425d8401079e0934394406d81420c6c3c88337000a1ee41c08b45059201f41288acd23f63b1c25d84b700da24b421a817f0d850746050800524de1ee41c0831b0f2a234c5a282c900fa185c01484b5097212bc03681d10ec6042a0e8c3810b12028418d8803086a3b1c76f86c30e0605fe62e812794920f3a036c58902fd001600287b905f22594002806d017e1efc093415397420b2a093c76511b6014428040bd84ce3e1a036c081063616544668b45120229e4204854b0f523de42a78517059a46d43ad84af25e6176c28283570eca236c561806d051e0b02036cac3112a1e244f84005824e00142ca83b706fa2402002c127017a259417c80a1063602fc22389f902a61d9446d88d911c62a6c5488a31115600140e8919f2366301c0368dc307320a0c4cb89a30c5631dc2f985f10e6a37945e1923885072a445188dc3180e2c747dd81790a0e1a3c34387d90ffa21c422f87d080db467c58e8a910eae2b74141899700da274a141c7570c562bfc16b855880db0a4c1488757180e02fc15585f7218e0e5416b87f9143e156c402806d07a507463b288e31156236446d8ac315da0a0c0e8828f07b20b061ab836b0f1225f2002c76511c622ac46d8ac315da2364223800506ae29e41b5848305820a0c3c481d1051e25f2160c76511b621542ed9187051e0e3c7be83390c3e03cc2e840058ef21d9447188ab11b22a445768447085200144c98997050618ac597879f230e0e3414c859f15a248c41a7881301162aac1fe88c8800b111c21483d907ae017416582d105320a6c7fb82c1000a1bc21ebd19f0eca23640bc8a91180e236c54d8507163a111c29a83ed094a0f5c142828f230e167c26184a103421a82261c257072a3ba401c879d0c3e12243988a6d1025128614982910ffa287c40083d307e626621ebc76511b205e45488c0711b6141c58e8a311b863eec1eb87f90fb2287c433887107f6)) (q (ReplayFast.packedGroup 6 0x84296801c809f273c2f6852d0f02013a010c3f30a5a27e44e78cfd00424bc48cd89790da6082c2f689b10a0e12cc4828cb512260a3c34c88f8896725946558a871be9008667e89cf13f21e0429689c10c4a0c9c5ce84690f361e7c010838d096a12cc6da44b593f218948ae44b3808a0dac14c92ed225d11a62968fb687e733f414883270b0e082c29687811ae636d2125c5870ea1084e8cd92f1063a1b9c60f82131b923fdc8ea824a8297052c2d18fd886c30c443de87691142254c2b142ad86c233e2024d19b009212d214ac88d16422a6c47d8b8f0a660fcc14a4049a3364bc402482ad03ca40a42ce9207049613040b682f31c39101626387f9246d072e14c85c711fa05342024087864e072c043445190a63402202cd0313810f66398908b05d50cce18887c518f23ed419942918f8a2bd414843a580a21cfc3b986bd0d7610cc2178f93073f09b45ff429b85363aa219dc0331cf240ca0edc1db2356466c56b8fdf140a45947fb84050c3a4662153cf19054e1312156d1310559092e4b18e9c84473d1c80f421f9072287a105c399139d03ae09b87de80c7018c0358a34819b146c95540758a321ee43e1857f073e033460186110c061e4c0758075218503ae3b6822522560fdc7bd848707b22f12066c519073e424c1254075864a14643b680cd0f2a151c2a483c71546100c25680750e064bcc0ce820a819b0c9428c833b0f721f0c3b68c030c22088c3c9828101d6151403a821f074a00e433290c522c24a6c7bd80cd0ae90e965e783a525dd087e21b8c1a81d70c9428c8fb301d6087c1ef8a1125dd087e94283f7043e00e465e8570842301fc108433b8eda180c1f4929109e2120c551432b978210d432a83e686270e0408d879484971f0412290950ca60c940508595049509163b68717262a1a842078407154616d41fb802f048a300a125c0150f861f045018dc90dd2092c2358b2708d2102421980390faa06040ef833b1fca31ea125c76d049611442198db926462c62125cf3d251a13741d88fdd0d7d088e3088c030c061db4111832a84230c9425940ed802a0c4c261802b1e520ffc10881dd243203b2108c20f04960842261c40909ea11aa25ccdb10cc112de4fc8adb096b07d419a441f9ca6107c5f94213863a2e743e081c115f600648bd821326060a045028ad7018614aa233cd950d4211ac2338b570e55119e350846b08ce1c6467a44ab951e290a250c2991b99125e01b80330cc111de3a586bc88c7178c351445fa436103c59b41779e0e153207ac0f51a6a05da22bc5930eb63dfa214c90f0c422442211c61f0ba2335220fcb47162910666558d291a010a86011886a824f0a840934417a06a02c46fc43fd881a36a47bf43f1945a2c52191c59706460eda1a8c35108ed0f666de866487af199451243d38052369218fc31f20c50f2e0068548876f02042ae8f790f510ec63a08704875300dc01991f8873f1e448bf8a2e873301344d843778f2220221b9c54f0a96300c96187a886a321dc50f433d8f5214640f58e4c867310ec3ff433781020c7c0e0837286430ba43d442f98ae213f468c42f1849a2292174c1df182d0b7e0e08a99064228142a1837285bb26e485842d78a2e153215ac1c11505090e3b992f30d4d08ee0b68b5c842b12ec34f90b0841b022c21142018e622c0439941b1806e0c348128b168343147c793419583620a04105416f877e3a1a092c1b3024904be097823a82c71b146d940e5958a0732042c1a1001605bc1bb810f0066146c3be8051073e21b416f8f0101ca0a7c5b792090bb208042ed86030c0211b48ed82150486311c0b181730302057c042857707960b5c1068293041649f435d87311b0e0ad40ca42d78b2606da106c20d039a23bc4798aed11561d944e882b50cdd08364fd90a10fba274a0b1c39f10da05bc3be810f01ca2dbc30091db188e482412182df0c0600d428d85d917e20db42ed81a1001600cc780829f050a05c41e7808f05de036c04281d30af61d9c00c832d041a073c0b189fb109625a20b1c1cd11de213c57682dd0eca259a06dc0db01a2152a072c2df073e21b40d0800b021e146c3be816305d204c4211847f0a9a151c16b8fc723b60094121888f01ca0f3a174c0510efa06840b1839f021e21b40b783770c063ed4302860106da476c12183cf05d21d9c3e342e982c60f3c28d864b06520c9c36d86d485bf0e7c0d0810f0a361df424581311f063ed411291da839b32b43c241a18a361df4894419593fa27bc0ca85c90f3505be08780350a361df40b781a11486091c4608fb5241204c40b682df091e106425881cc85bf1df4087834f048e120c86c8457005506863be82df034228dc70282251f690b7e203810f0efa365490482d7801600cc28d877d1f6a08c40988dbd08fe3f1a16acf1908e610620b7c77d021e05bc90482d51b2a1df4087816f241205ac28d9107080e0684521887300b50b56087816f16de1df490485451b290b368af8aac85831c3438587ec856b27444d991850c4201444e14293923e24c49648966846b06ec352409983763642037c52d0b26165c48489110bc201bc4468b21158622a447d8789119e3d0a037c2870bc20a4c28783f1083e3824316806f11f223fc56188ab18ce233c68e8d4480df02641438aff1dd208d416a87fd1086201c3e8818f056a) (q (ReplayFast.packedGroup 6 0x178461e86df0085041e7fb810683e32b0428c857d142a2f842a540e388f2038a0edd205076a290a0cbc407041905d6291854882ab27ec4b486591235038e24587791d3a377465e83df01c600e2044c003011105462538e428297061c184836b073643f2061cc2503822b5c2e58f9f0d4a1c1c25d875f050a1d747fb91110802101c73483e107be017497680191cd64c0c10785d706261aec0e791650e621cfc061815102aa442c4d089571216052c4d2415192d2246c4fd897d02a227fa0aac9f91b56256c4e1890f12e205461c7814b85f63202091cacd00fe0dca090c427142d03ee47188ab11b22a440a840d98af6422206bc5190a81034e5068472811b1dec8dd400f8f8a003a004c0092509022615083fa801f1ef40074049970e10f450b90590aed00b66bd8ceb1e9d008654888650f3e1e6c77485af0b6205542678860801f00844e7800f0416023402480d9005a02244e78021001e082c046804901b200b44fc85ed238a01dc4a580d30f1237bc1ab8979053e2f24615831115b601541f186a081a714b497880d2805b14b497889f90bda252c4d8802d009e035c3cd80fb01a7034c47740fb8e6217b43c287891bde1c1c1ab897919260a7c3bd8c2b06222b6c15d822b069e07c467e8e1881af14b497880d681b327e400780490a5a4bc404689cf071a4a7406bc8fb01a7221445c40898a5a003c02492f101a6273c2f68ea28093012429689f90042023406c839b0669012601087810a5a27e4007808d01b20c4407d81eb03da035c00e8d7d009212dc4e0808f011202b421786bb0e62028e68189b081132d0c0518731195a340c04440d7804214b44e789f9001e02342f6820b01b20c4407d81eb0ed2168c12f8979053e3fbc229921901ae10e487e81970d7503ee4fc8d790669036618a876903ca02945a882eb00f64c1c0a580a701b2372401c408d80420234183800f0042273c2f680fb11f623e44428ac30f120d5c46b805d217214ca07dc00f0a5a07d4046802106160a5c10589f901f61e7c3cd838d0e6220d4765845303d61fec90c40fb8616168c3b4408d8a5a02340fa91ec811b008418585cb001e082c4e785ed136200b467e89171592273c4d8852d25e2034c4e0820b004227e42f6929d071a20d40478d4b052a276a016c5ed1316279446e89da801f0084296800f005a4bc44508abc805b008400789cf13f214b467282a3049600b404689c106c2084c5c58aca811b00842968ce5139e27e42f686e706c2013a016c021054614b40078ce5139e27e431289c10dce0d84656814d0042273c4fc85ed0a5a1364901400f939e14b4016800f11de221445f88b8801f00b4010800f011a37fc861400f8042273c29685ed0496003c1b081cd1dc64472046c9cf13f217b4296878906ae008497889c10a1218948f6801d1296245c0e692bf20a61dec440902d10ca2e8a016c021139e17b418a8b9d001e00b43c2878904822bec046898b139e27e429692f1138218942f689e500f222e44408a9b110a2a444538af91dea3ba40ba87f8805b2bec4778885001e14b404692f1117100862968021005a273c07d89c10b06466c4bc89f90bda1e040a6812123d6354490141218242082c2968021005a273c07d89c10b0605348cd897913f217b41f6812304be446457d88ef11d222145488537145241a44824123939e27e4090820b0c3e14b4010802d01f627042c1814d25e21e048d5919b12f2076c86583171f1210445a7843d092a17448a7803904ae4034318862f0bda23e456187850f122e9c84241218a5a008401689cf01f627042c1814d25e2466c4bc89f90f0217b4090915d175a23ec47c835706ba2214561894b0f0a076c50591eb063a19cc16541218bda32c485c8ea281f7273c2f689f901f623e456187850c4a142444985af093a1e2412085b1024623fc455802d0d2604841ea802310d60fec2258f12824303ec47d8885139e142485340fb939e00b411185090bda16b44fc86251dd21e6c3cf85090bda30f45e388e9099e21942d88155143e206c4b28cab0a6600f601e812101f5088e4fc86250a1217b4440888510ca23bc3c28789048216c409185af093a1e7c3cd8ee902aa133c51d402d804200b44e0822306ce25544af86c712c10d9e4e789f90c4a14242f683f311f623e44428ac311261e140e687890b5e16c424e86d9024609047218bf713121fd433f885d115a1a24143836687e7273c4fc86250a1217b43cd8cab0e6225e41f98881110a219447785af0f0a073423687071d490fce4cd89ce8447273c01689c100421aac4fc86250a1217b4109804f0db2266c4b2888118be3d52109c8fb110a266a027c14d17560732016c02113f21e04296919b005a013c1118213029a4882109d2f104261b9a111c52d005a466c4bc89f9041632c2109c77925e2466c22d80c30ec23fdc1118fe6809f14b48cd8979129625944e78def11de210c2ea8078805b14b48cd8021139e1e042f688fb11f22c8456181cd223a113c00c821319e500864e78021009e14b497889c1003a07d44a5844f12ca0a1c28485ed122e00b403483f9153e36ac34d89da809f092c1f98021139e27e429685ed0416013c0fa833523361dec2598433085e11a43cd8ad10e621af47c9822b03dd11a6227846889671dec7c486bb0d820a940ce87310e823cb46bf82be87e7) (ReplayFast.packedGroup 6 0x103c34f923c849f2884146824e80830c2414b8da707862d22000caeb051e01040008ce8862b15ec348430b886200e2179c7911926089460142eb8742417205ec0bd079d0b960f28c85204a3ab470e90350166408c81842d787360a7c6158ff485ab10f435d42cf872a3a9a15fc36b05320b3c1658319038d0a960f1834a85430c1414b82e4852704dc1544291a38210aa090c12109d5088e2c88309076d086e3d4821b0445084e3d4821b042509ee0758354849f144c44a4235861e0a7c2294203850e370a080c22b044a040401c847d1dba17a20f1c39d1f8505ee0a7817a83130c646b9415f860a0a5c81283cf0312057c406408181020f343af900506fa0c7a0e2c7a9159e084a0cdc01b172d05de075834c82ab004455240fd8eca236456e815d147503d6192807101cd0386152926a81bb29f421a8a170aed004e583840d0e0e03742a0906f1efe164c2ca80e1140a2bcc00987171b5e05dc07a8e37034203f41c681550e7e239479086ba81fb2c1c009871701ba3dfc2c9906f0f8e2c1c00980dd01fa03845798c910ee61cfc35c885f168608d416a8cba82ef004c07080dd160e01ec0f18b00802703747bf8593002603d4472906f081a36540708b071f4606845798e3701be1f1a07ac40d01c21a94217817704061b02009c0e1160e10346ca8fa303422bcc06e819b01ea004c0cd82f301ba3dfc2ca840d01c228145838d951f46068462d8a3d01be17443bf87b110be0eac5a1419b81c210345028af3160e36547d181a10336071211ac0e1081a1a94217817704061afa009c0e1081a28145798b071b2a3e8c0d0819b002607120cdc07b2675004e0708b07081a36547d181a115e6037400980f5804e459471b876f03360f72009c0dd1efe165420680e1140a2c1c6ca8fa3034201740fb859320de150435281a50e0e111c01580df1a3212542d08bf50f8e01444b2823513f6253c4da891b13a625f44e2827b1b0e2e042878097108e03d41ac8012846b08d447788b0846b2c8457682351b0e26cc4e189d108aa246211ac7650891071606e876082ab176c3028cd51f4205543c288ef11d2213c548879f161d066e995849082ff187c66a877d1f6a328a070c0dd1efe165400b840d1b2a1a94583817701c22b34601854d1c6e066c820817f0f1e2e920bfc0dd0a823dfc2c98b0701c22b342068d951806153438b87210b2a005c0bb906f0d4a020c1968e37033622cc09d824f18b6300c3c7835302fe4394149848f0926108c61c816195424572070c0dd1efe164c83780e10eb2058464887c682ef0374837840d160e0f241ee84d72645058620686a5037603746ca8b071f4645942a68a3d07ba0032070c0dd1efe16542068d950d4a2c1c0e28d11033603847d1916502ed038606e8b0703c61af206ec40d1b2a1a94583851f046a146c0e288b30d7a1cc406e80e106e6153c7c28fa3097a186c39f816081c3038428f840d1b2a1a9411a81c50d7a1cc436088b30a32146c0d28b070e0e164c2ca82910542259c4d989190f72025c81b42a18b26163420686a50a3e08d46ca81c50d820384149859508360a844b242918b260a4c2ca858d0836146c3af875b0f8e2594538829106ae0a844fd8cd1129a227c15f897a8543146c2828fc90eca236458e85570ab6025c21442918a3614141488fc90eca23ac46c89d3163a23da148c9fb19a215944a641618ebe1d6c38385db1f0a145c09c883f04be0d4c4bf8f6512f903863af82a105de037428f840d1b2a1a9411a81c50d82106c60588b30a32146c3d4875b034a2c1c38380e1002e05842c9858d204a0bb405b908100660a4438b87b91c890a4614889fb136a271436e89d285230bac668894d113e25ea0b0c40d1b2a0dcc2a78f8508cd038606e851f081a36543528235038a1af4583880b0b2a0dcc2a78f851f461cfc3e340dd8a3e10346ca86a5046a071435e8c0b0ebe2c1c06e80e100fe463c6d7904f149103863af8b070a3e10346ca86a5046a071435e853b01ba0a84360841b181622cc28c87a90eb6141400b8f0718b611ac0a083530c861f0c8b2873f0f8a0bbc878902521d60bb40478b9281bb14ec28f840d160e03740918721002e1f0c6dc40dd8a76017428f840d0d4a08d4459851b0ebe1d6c0d28b070e0e0374233801701c230cc0b082d681bb14ec06e87bb052103762068d950a3e1a9411a81c50d7a317429d851b0f521d7c3ad8b0702c20c2c06e87191b5e093c03f813b065a0f3a06ec53b0a3e10346ca86a5046a071435e8c0b0a32146c3d48b070e9e4594246835b1e0e222406e8c308617017420686a5116636540e281a5160e1c1c1d2847722ca12347838b5708d6037416b864d18610b5e14982d713ea0bae3b288eb11b60d5c561834d11610b5e149896913f6253c4998287110e34520b0c53b0a3e10346ca86a5046a071435e8c0b0eb62c1c554827702c211ac00b807f1b5e0eac3a7416182c2059c43f805d052622cc3838b5709fe093c1a983b317ea1f0c86e90ec85473984006829485431edc2068d950d4a2c1c0f281eb038a1ea45d78f7f0b2a005c14a8083001a2824015429585ae38a211ac40d046a1ea2061c31901850a1638186ff22a2138c796424b836a3d6a111c7a90a8e15242048e370055084e3d483ca841f1dec0428e051486022c4608db1248507d646d88931586))))) (q (q (q (ReplayFast.packedGroup 6 0x1de3e089f7001e267c3e087c5019e02e43d490d90a3630ac079835713821414068807713ee082c3de89f901b6034c73340db8e0e30dc56840d393f2082c398846d020616da05cc4730172033c3bd8ca70692034c38183e101b638d454540db81721dec653834901a61c0c1f0848108da3c6406d829901e61f1418b89c101a201dc39885db0c361ed44fc8cd50b66040e44c879a81a7033c05c877b194e0d240698e35145e27dc2ed870701a201dc39887bd0f8a27e41058f6481a71dec65382990172034c2a68547026a1bca069c77b194e0a64201840701a600ac126810302721522081c77b194e02e41a080cf0b1e165c60e8767079d034e01287c10e5d02e63bd8077019e11cc653829901721bd41a582530a2e29140698403080e1cba069c54d0a8e050437940b98ef6033c2398ca71e3202e409d81030a961534069858f0b2e050a081c403020600aa0a1c59301b62704068820b00421dec0e98ca700ee1cc406785db0a7e186c350848122c212ac20d84e708861cfc4fc817d02e61e6c47d88ff164222ac62a866f135104ee3bd84730172329c14c813999ba223a06dc139146d034e3c98c03044a0d2a05cc77b019e01dc2398f1901a2008405c8141028601fc09d834b041e074c11586fb01a60ffc20387c501b605f6105873112ca27e432f817100721d043cd8267136207444c540d38ef6033c03b8473194e03442558bd309ce163c2c9844300721cfc1a240b9819e01dc239877b01720f8437d8e350a9902e63bd807708e6329c0688703067e02e42c980d3022244b43a28443151e14fc0be814681a7034401080cf00ee11cc3bd80b90b2e074c2c78f190e0604e44e08ca7067e458414c89650cbe3354069879513ee27e42cb8731136201be0378d0281a714fc09f84ab02e229ba05cc77b1e32033c03b84730e0604e48b0802501a21cc4010896517a6152406983ff1f0a04fc10580b901b627e432f817100721d043cd89b1034e262a06dc3b3225902e6068802101723b9c36a40d180ee1dec010851901a2036c23985190afa2f4c012802707fe101c1f083df082645842b9856f07d201fc8028229015213a433240db8a3211cc3bd851901a2036c0158285194e100c240829909561a84447842d08762bec49540db81a21dec28c8f190afa033c11280db0a8e2fcc0ce810394860f8489540db819e14642be80d101b60de411280290ef6040c1238a43225628dc1f2861b0cea15ba081c0cf0a3215f406880db06822f2206dc2250ef60d341a58a43225628dc1f2828281a31dec28c857d00ee033c1a986f51eea171c239834b020600ac517824d01a2079c2a58c5b0f8a0f4c2de8a7701b646a20f3c57d0a320f7c3e2856f0b7a0f4a068c57d0a32151c5f983df18b615cc06891a88207009471a8e9480ef033c3bd8021147e1ea408182250456079c52180770afa0d1c1a9802b17a60ffc20383df0ae615bc209816d15f61c7c4954353897a3b6a1a3c6fd143212045e9802a868b197c0b840778206079c1a48a430532033c51f813904561ea43bd80210f821ef43e2865f068e165c0e983450a86223c013813b02e200e424386fd095610e403b88de868b00840f3877b019e28fc3d48103044a04e452187c5068e165c0e987bd0cbe0d2411583450a9a0d4c37e8481090e00ac85b803886a7033c51f87a9068a153401081e70ef6040c112813914861f141a3859703a61ef432f87c1069208ac37c84bd095600ac09f8171007210e403b92d4868b1dec0f3834514850d1e3e088e70a8e325c25e84af0df90d163e088e683cf033c51f877b098901be2c7809700de240a09cc22b044a1dec0428a591f6a00e42708db122420d247574103819e28fc3bd8103027232cc52141398ef6329c04588c08207033c51f877b020604e40cecca700960d5209cc1390206033c51f87a90ef60a64521870507c2151c2cb888f18b6225a09cc0cf0ef638d40ce8c93145e1f1430d41038272040c0cec4bd095e1c02081c0cf0ef604e471a81028273033c51f87a90ef615242a685930cd2487a081c0cf147e1ea43bd84731f2a239c2a6854b0b1e186a067c77b033a0d14262877b033a0d1465383471e32146c20a802707ee1f040f180cf0e8201dc61440cf8ef63c6428c83a10a3627e40ce8415068a078c09c810313821414653834701e629b4067846d09ae079c66a85b7112623e4568419d833a0ef466543438ace273a0cec353074227e43e089f703c606744e0877b194e121c1a187050e061cc438385670e6d0d4e3d48472850b15f470141e78b1e19f20cec77b0a363c6428d877b03c62ef42448fb50bb229a49524021866a254401040eb804a04dc0f340218f7a0082058c777053e1312051c777033a310c07588ca8043260419a835306220aec56d808f004202c40a680a2826704d409c8bf2814727044fc87690afa028a058c335053e1dec09984c5045a0a12010c31115b60d4c3e289c113f20cd43f789cf0bc200840588cad1f4d02c628c829f0ef6329c78c80b080430c4456d839b13f20cd414f82d3065e26c4027850f0ef6329c01088e90f120d5c615918920590d66731866286a727041a9829f066a004c19e8bc913f20c4456d814d1582023c0514353866a322c1888c9a866b1f04196c9f7063f003c4cf43178a8e1bcc2a6421b9806086a146c54d0b32) (ReplayFast.packedGroup 6 0x23ec59080cd05be00747308f891bfa2592066c04d088e06da025c3350a3601dc007808725161de43b08c9f00963fda05ac077019a0cd2043c9e5009a1b3c03c804d260a02d404380ce81a301dc18e8ac10669021e03b833505be1ef44fc87c5009a003c4bc850f084227040ff89cf128225941c78086816b02d4067c077066a0c7456089b0817301dc19a87c5063a2b0410540b580ee1f1418e804d001e25e42a884210f7a27e405a838d071e259414b82e7011e156c59088fb0416013436389f90d5601dc19a89db238a117c49740b58f8a273c592804c810f025c78740778f8201dc1964085819e244203bc00f12f21f143de807716a6097a03bc9b100ee013422387c519ba1f044fb87bd13f2021c4b2800f010a439a043c20b00ee003c4bc8cab11f623e44278b21002224fc48182e1199101de043805113f24bc43e28077010e02d4105894b00a21f044fb89f925e2003c4bc82fd11f225048ae40b5810e01444fc92f10f8a01dc0438051016a1f044fb89f9001e25e44a1820b05fa23e48e240b5810e1f044fb805113f2003c4bc80b5238a252c17e88f8816b021c02889f90cd64bc4007820b16a6439a043c0b9133e1f0404389f70e6e27044f2804d001e25e44a589b100220342043cba90e6e19ac3de89f90afa2704007897912ca1f044fb889b15ea3d8a03bc57d001e25e43cb8af51ad501363e089f7063e01dc3de804d130627e4043831d1581021e02689831582003c4bc893b0f8227dc00888f9109a01344c182ef0832341a026c04d00ee1f144c240778b261da4193831d001e30ba026c04d062201da042c9f90622154477381e505d200645ad808706660f0458083d9138101be36a801d8e221ea414b8311199a007416e8baf046e26440f6840f200e0a5425882a3058e1ffc21c815e809b3374042804d0cd6003c4bc8ae30f7a0c7412f404d92ca02140078979009a248c484809705ee01bc4e0850f10a23f5a037c00f00de25e2042c32700ef2b8c4c5406f80a211444fc405f9fee499c216823b1501013e2b7823b0ae5012e24587790a3604c407140218a7a0e1c3b0828d1fee0b0c695401d99f61c4c807400f8f8a1f044fb804b009e082c18f801d001e0aac010844f125e313c4f286c905b2276a00ec3350f8a003c155804b00ee2bd42cb859300321f0419387bd13f201bc3be851b010a07fc63c8f191f6a065c7da8ddd01de21f2007c7c50f821ef403b894b191e003c0e080b503fe2702007c31d0ed227dc007801d133e164c36a401d8f7a017c2c9801c81b7066465240d3843e0862068c88d1c2d012e068804b009e034c2c3892a81a71f044fb800f133e1f1402587bd016a270466e80850efa01dc01080d301b63d44135865123aa0db410e81e30699036e04280d30efa013c010841f1fc646bc2dd40d38a32013c010829914862d742b9842d07be2852068c04b00ee1f043e281ff13821ef405ac077029a27dc6568102809702e4025899e80bf013c8f6404b8096002c203805f06463b9c688405f8096101c02785190afa2f4c2a5888f239e115c0f8404b8a32013c010805f1e32115c025928b01a202d401a816d08823f6a068c57d0a32278a025c51900be3c6422b857d009e00840258a15162a0fc405a404b80be03440dc91bf0442012c02780211dce07cc1a582530d45034606885190afa00ac20783530d41034628c805f1e32013c01084570afa2f4c58a83f1016a3b9c03f801b0a9204fc19480f080bf012c521857d0a32013c03b805f227a34cc18a854b0a9203440128605028a183c2af83d7006e08c41a583bf1581034602f913d01a215f43e087c51bb10346521877d0989017e2be8519009e29dc2b984e50882103482182da809715f428c804f00be012c8c483150b89017e09985191e321df43ef82a902d229da027c021066a017c068804f0e0e036c08680130d421a8c2078407116604e428c857d02860d2c06988730c3239242a440d381b6017c068804f0e0e043419a86a31166008400986a1080e04e40a1834b148614647ea80d3020a04ea0a1cd2d181104ee2be85190fbe012c53b8dd90cea152209cc463201e0ea40f7410d809e01dc08640db80ee013c06d810d995a260206dc04f0e0e0cd4350840f1f8d013e03b87c5009e034c4e0814d01b61dc43bb89f702070d0c4fc40db809e0cd400980d100be008415387a90a3239340f4818b081e14e43b48fc702dd034e068805f066a1df428d82a6809f1f0406d87c501a2017c19a807713ee082c0698593020601443be851b04d627e46be8f190052009402780171b721b6c2ed820c8207036c3e289f70416034403b814d004227043de89f9009e1e6c2b38ce7137e326447d89430a1e1a0444540ef98b612e206dc3350a320434069c05f0da903463e287c113ee0cd414c80770eea1ef44fc814d11fa27041a18707132232b2067c20b161226a202fcfd700ee0cd402f82df01de27043e089f71532163c2be820b029a49441908cad1dce00844b2879b11f240244d48911012e072a02fc3351dce01dc3e287c1064e1ef45608ae30ed227e400c8321019e46ac63c806f0efa23f40ed805e80df01dc4fb820b029a27044d8802100de2592067c335064e2b0401087bd13f201dc3e089f70f8a082c0a6879b11f22b0c3b48ee712ca03bc0e689c100de339a05cc00f1301)) (q (ReplayFast.packedGroup 6 0x23473382de826737040db81330dfa07a40e981d103c600e47e38c5682db1d04173416b82d61bf2085c1870b36042a0b5c1d1005504ee73f816d02d604ec0158199253503c66b186a88013061c2cd8c7b149e002417a80f085fb0e541cb8d3a854b191c21e8c850ade077c50b424b8df2121c15240718212332c0a381cb00e2074c11d410b802a31ec644824b227a10bc08540f18b12005417e80a901e200e4004814116a902a605482fd8b123222129c181179e02a412992b902e10bde5b0807685eb005427c859b18f6136c62942eda636072a174c43d10550b9e0f486fc85c3042411a42df8526072c16dc1e90407080c11b40d594a601fc06a42d986da0dbc52942d583a208da06fc38501bd002676a8008858f042411d42c3810e259417a82fb1296028448b42a98b2a0eda151c1ef039235920d0c2ff125d05fe03b82a905460ddc0d0840d0d4a06946ca8a0500ba004c06b851f1c1e1ee44a5876511b623644208a9105720a244fc91c502fe45f2154c0d7003a103450282a88547147c7bf8a070546163405a42a38516035c15682a30a1e26c2156c01313c90a8e03b82ad12960b0c4b2804b13da0a8c2e042c3850e17044f642ad81ae0074154c07712960a9e1808916803b004c00a801c85470a244bc4295941e436c350408b8372022c11a400b801610ec50b83ea852707c40f9802a851b079470e42858372043c106834f0ebe08d2141c3e50dc503d620080df030603d212ec1e5206508ce205840114f208cc16e40d384ba034a13dc5191a3d079e11381e684cf4bb406d41fb8a3215ec20681fb1f9a2f4c1c384df0052099a138c0c70ec109be92d829a83db07245e841e7842200aa06dcff304de036a07fcaeb143d02ce10781e7007102762bf857718b610ec37b4057846e44d411d40559a6e2fc48d18234801f316c00740498a322eba01bc94b00aa00dc3d1804905aa0a840f6803901662c1201bc94b00ae407403b809d006a00dc3a48b430159027613880550ed6433c04e87a300a902764a5805504e21d6c3b5809d0d7502b640e892e813b02b404e8038815b1c1c05690db23d502b635086bd085e102c35181eb038600ac85f80fe80af1e9c02a4049a09e1d243d6804880ab1ee41d3894b052e01543d68d8f0f663dbc02b803880ab252c13882a103d607b45d780ad0c9a2c1402a8a65085502b615081eb175e1ecc3a48f2d23d60f8c0568b0484e3252c39f809d0e0e1efc3b9873f02224a8c5828ccf187d09b65328eb1079107d628788db03ea1c2c804426b83d61eda090cd63024100b6310802c818318ac06041978736065a02fc57b00bd050e3238142811b009404642678b56186a126c5ab0efd04662d58118849316ac15441158b560452123c5ab092108ee2eb89c0846f173c4e042358ba62702045c08b138108c612489c0845312144e042278c122702110c5c31381042608489c0821f043c4e0421f8b9a270210cc6031381085e23f89c08423181c4e0420f8caa2702106c6451381080e32089c083ff18fc4e041f38bfe27020f8c5fd138107be2fd89c083d312244e041e78ca227020edc47b1381074e24589c083a3120c4e041cb949627020e4c51b1381071e3b789c083731df44e041b78ef227020d3c28b016900b62ee802c833b0bd41014199878a1ba20cbc30f21f9062e1058db482fb455c03b40cf9fee033a02fc21700bd05de1af82ac82e70cac68b40ed8b2a03b20b7c51d0db5011e2c6804681ff40d407f415382a611820b2c3191769058e1d18f6081b3154406c415fa04a08d20a6c5950421051628c8320828714643e6413f860a203209dc58d186104e618c8ad8826f0e748bb41338ef63b62080c22d020104c63088d82821b1c6c97f410b88023612081c5d1138103be2ec89c081d702ac3f240e382c61d94068c96505f62452067c02b217e43bc88681c6801f003c7df40cd801e3d2205cc00f021502460078090816f003c32940b5801e1f1a051c00f0b4d021600785a880a3003c501404d8a9215342bd8e3280970ebc14f877700a20134019804b05da0724136834d06aa220c09b8114809b0a7c02883af016a1ddc0268085075e0a7c02880a316a10136780804d02ed02d61d7829f0eee0144176808503ca07747808499110603ac08a4085801e021484a4087801e4252042c3af053e1ddc02582ed010a310c6d08ae904da31ac06d8ee50d4e0f8c02c4085853e0ebc02583c505cd01e602880770eca236c561867680970ebc14f877700a2012c13d834c809701443bb829f075e012c02682711ff21efc24b856b0ec101be1f186a6809b3c0411880250fbd012e1d7829f0eee014402582270099012e840804a809b0a7c02883af01463c440268ff900de3b341598077801e27d2037c7771ffe059456f404d853e01441d780a31e2205b4667830f016d012e1a6829306a900762ca83fc801f3f5c0258965066a00744e08077001e4a2c06880b90f8a25e41c7879f11f62c8404280cf0096259405c800f12f20e3c3cf88fb164200744e0845500f1012e19a8077010e4a2c068829720521f14026844700dd00763e289cf00ee0cd4028804d088e27e4007928b0032034418e897900f226c400e80b5009625947da809708a20bdc5a0892e803b03444d8805100f201dc19a80872516013422387c513f202e418e814d0f36) (q (ReplayFast.packedGroup 6 0x29846f08b9b1cfa1e6c11e87351aa504c600187c305ee1d9446c8b1d19e61f0c098894702de1db40b0861f00a203760638a7d01ba11646c68d3303a603ba0b0c13105ee058210dc23d05e905be17b876511b22a4409a41318db2000c3e1899f026202ba0a0c321046a043c01c413185ee1d944e785dd06a1046e1c087710532228c1338b44820b0c641c0876d02360c4c18a82271fee451c0b540e38aa223645488f7d14520e3c30f835c815f02bc04ec371013a13c417381ca815f1db41138211145e00ac11282fe813b0dc43b6879509e20b1c0e981e90df2290c0f18b72810711cc3b0843b009d000e05b8003013a071c10c8083006a15ec02688fb15da252418980e2809b1f0c8ae89cf015e01348be4083813a086400180b70f86020c17b876511b22a441a640a38392028a04ec003016e027408282c31541020e1c083190eda0c742788083193e041c1ff854c820b04143e1823b06521e648ae41058262017c59b409d80061f0c17b809d020904d62aa915c820b1d9446c8b1d152208ec194879916960cb44b2409d8f8602dc0b9805080071dc400182af18060c4c0284003816e1f0c17b81050006086409a894b0eca236458e8a31152225944d889170416025c7678cc9238a1e6c0e7841b222d000e3e182f70eca236454888db065e111c04e823b0652252c4e780031361027617b876511b22a441b887710af61464098809d004a05bc521805115122f046c6861f1dd504d628c857b0aa205041f7410586e21dc40828219039204d417084f0820b1f0c17b876511b22a4405b821b04760ca4398838d00a20dc451f82f309e21ea43b8836716e60d3c080816702090d9e61a8a42843715ec28c821b0c2605bc239434d92ca273c4bc804d871e0132196cf7d065905264b2820b029109e61c08eec82170c94085426592ca252c4f2828719bd055e4d88633133e0d347cd827910ae099426981570e790cce2848c6e85f3050c2bc851917820be213ec96518ea27e44b28979071e0cca01eca9b007a355413e414f8c4e053c337406380c61a5c15c42378c4608da1a8c6250a12236c46c88e301f62a6c4498a911eaa22ac1b385310b5e3ba431b83d506a10dce46d8e4f11b10db666b8a1e86cf17ac24f403d8a122a6c01e4353838e0d4a01ec8930a6600f46ba436184d6072a1afc08f01990d7646d88d9152228c46808001011e02fc06642d58eda084416a435ba20a25fa1acc10f041a08d21aac99f1296298448b4353818e2f421a6c86913610d1e27d840b068d0a962c08051010e10d4152881915a9075e4bc896523860a3c6f181d686932bf402841d783ae22521a3c1d1097d0d160638a26868710d48a48d63106d026e31d809b10ad05ae3b68a2f02d50b9e0848cca84ef071c173425d96021f2c13b825c8683071c13842e783962eba12dd25b25da368a045c1cb01150446173873f0222296c21f424f8d4205149024123881a1654091415b880e290c78b40a383a6059a001c2650f322c7454888930a1e31540ad8add0ffa21bc0018e5b0d561ad48548d97049d000e00183db19d901fe8b3856e80ab042402a854d0a8e01fc05141418a8e0ffc204814118b6096a19fc1091599096e3b8837b1486027412d8794843705042a483ef0f5218cc568414198b60cfc0a083791e0e086a19fc4f11996009410d4269810e09a4028433593f2382c4d8433393b625e44f6891712ca26c4147868110f500d60e480350a910cb6483845512dd091e550823b9c621e6c31289a880ab08ec69b8234806b071c0e4805700aa151a005c00b048e00d427088ae865702dc69380ac840708a41014329956a382c4d44327838a00aa088c1110e7e34ba191c75f03ba2d420adc15b1d71049e0f5812685c71a84631840f180642ca11bc627143d0276394802b180615240a08794809b2ad40e481c7043201345518371070a1e7c3ce861f046e08d425681d11e8a151c2a68733013a082a026c04d0f3d059e1ff83dc826b08640e38795039213c438e8109058e13840e981e31679013655a8219038e1e540e4861f046e08d402684b105c60a0c1058167159a04d42a6920d22861aea0b3c1c70432072411a8237181a227453385470a9a15fc0b38c5b1ce23d1404e920c85c708640e484f1005e04d444e854c809b08640e38795039208d411b82e309e200bc0e98135009a4a72171d20d1782082a0b3c219038e07241c6879706461e7c30f8237046a059c860854d0a9212b444e80a3154600bc9068bf105c64422191c219038e072484981e3073a0efc19180a30a920d4c1ac8c5b046a138411d43238432071c0e480b3046e08d40ed822902120d640458acd1e0e0132190c1e9046d0bc60418ad7140a103c203802b001a077c178431f886a3e22168c1b725e6015c168431d8ebe3f3c3d44317836e074438141698eba08ec11b816917a905b60dc836b02da37040f18039021e2ec218ac1b703a61bf2188c0111ed102a60c080a8827716540a68827002a061c09d8a4e85ff3e6411041ad82da0744117823b046e05a40d64221844a44ac0f1822123b50bd62f785eb06d21f5c42d42e78eee08ac3a386fe85bf16440a2854918c614ba070c1b503be03820ccc1870332078c16f836d25350b7e3bd818705260b7c0e88fc700e200aa16fc77b22c2399c01c81cb041a08da0ccc77b03d2) (ReplayFast.packedGroup 6 0x3b3a00fcd490cda19bc202801f178501760018021006a267c4b287c3139e252c17b876511b62364548803d1082238c4558a31033a02fc000805503ce1e4463180ac80ab273c4b28c5f017e424c02a8acd1a9204745e1866f0c3e082c06381008003259462f897924420e3c597800080ab252c4b28287139e0bdc3c0832f06e2424c56681830212051c02e817d04360ae2027c3f50a6d013638b81c7013a079c108808c806b0084001803d039208646b780ad00060914010817f009a00f400182450f86008402782f7154200d2027c2190392071c8498175159a15fc02a403d8042000c3e1804f139e252c4cf86250a12177405489ed007a0c3c0488cff13ca02e449790e71a2a1dc41b8829f06e502e6349820104ba1e6c67889b0807b1774284862512960bdc4b287651efa0a1c46d80fb08ca348401e40a98f86273c027899f0bba252c01080030db21c5c1a88d150eca24bc17b810f10920256990801517f21a8407a84012431013e02780210f86273c01d8625000609140bf80f905ee25943b28f7d11b225e454887710f3609cc3988105028a03dc894403b8afe00ea027c021000602b40098123081a02e2026c24502fe2124279833d141e0294171828d23260f7c3918fa3208d0086001804f009a0adc0dd8277122e000c027804d0a2a24bc18190d300ba0c1414b87c3139e3fa4010899e809b013c00180df009a021605490e6809b02144cf80df0f86273c48b894b1472236454888db117a2104180804f00060c34026809113da08041aa8b9b0f3a1e6c11e820b0c5e09744f283530d0e25e45b683311a7a33e2042c0df122e252c51c88d91522013c0018245010a4b5c04a8201158d037e3e189cf122e252c51c88e3102a236454888db15360c0402782d3000618948298ab50f363ba44cf824513da09cc1008735002624bc12f898b0bf22182054c863053e02a408488b3159a1a8a026c04d0e2e0c3408780ef262a06fc0f380de81df1c5c3b68019026a00bc037c1e7044e084469c81bf21ea104403786fd108a45442748f0301dd04d63b68aa307060f1c18b81d115664bcc104411b82360c3438b876d005e2a8c1c183bd24ae3b5c2b0411b8eda0dc416b410f96020b942888741052900860108ccd0f1e264204ac2190392071c11a8c5b0a9a101c8c94085838e07b2027c0030f8625944e7891705f6046c4cf876511b22a4458e8cf3009e317c04a894b026a02140638979021e488209ac381152204d428485dd0ee20a6472840958f86273c17d876511b22a444f68c5f11c622ac51888db117a210454d899f00061a4c8298ef91b5a067406380951452043e0718732812b08f403490530f020bd45b38d551a9214dc3a9850b0ff21ff43ec885911861f4443c8369031a11d400f87150dd9013e08d87c312ca245c17d876511b22c746798a3111b6210454d899f139e000c36c813912960e04087802f125e176c1a88095009e25e471789e4827301a477c8dad06ae04e20b0c5db17f9046e001811b00421d7413c8149925e1b3415680ac82371f0c00189cf122e09144a58a3911b22a441a6877106e2046c0e482190f2a040456687210c3e0b1c8e2879b05062dc208dc771122e252c51c88d9163a2a444b2824508aa09cc31289b11f921e6c3b0873101ee290a042c1c70702046c14c83bf069e4bb408491c9159a079c849404f838e031c1a090cd193e0c7c042804e811b08840f4808c827300bc0d285db17fa3502098c0130159043e13c8ff7070241ec0e08245071239a2082c771000605fc3e182e3028a1c8c56687211f463a5402a8d5f131e0ca206fc0df005d04061b881c7046a0cfc6f54003810e000c02840cd814202da057d02508a502a61cd8b7280eb02ac03a80a91b8a0c2a03ac4270b12285c508404d86e20e6c431829f185631b45b9822b02021db40878109039600e4517802b0dfa13a416a400380060c3444880b68007000c06680750f86000c17b92d7029202dc4138a00806b013410c857f006901d600189db00ea00141dd407593b601d44f6868112ca0dc43b8800305ee252c14380af133e3eec4d88a01016e209c04340af9296021c4f687c3139e276c19280af04321e5408284bb0da21ca44c5828104a23cba082c1c9043209ec2a3803b807626c2057c28713b61a0402880b7104e26c43b2850f1ba101d600180cd13b6000c05782f70db21f0c4e7810500ea267c2ee83510ec904164a582f712ca26c412387650a1e236c46c8265152228c42d28add0d56067439e40cd800a251a059c0c701660502001c003010d02561b88771053202741138211005608946368ff3077e4292022c09510c1000e3e18003128e04c4022810520222364548915d139e187c312820b24421ccc06381c7062629f40668227042201f409c4105808a04c44a387c3000605844ed8965133e245c4e7820b12f20e3c17d86250c5e04143b289e511b6236433f8a911462075a0b0c04512ca245c4bc82fb1ef904163b6810501ba1d0c059404582620c643e180030ee2267c14c811b168a01749768045071a02bc28485550f3e23ec02888850cae0c4a098c13100061f0c17b876511c622ac46c8a311522236c4208a9b133e273c0b086310c5e210417b89db12ca27b44a589170d020a1c0348895033a38841b6416185ee276c4b289ed1296245c143864f00d2)))) (q (q (ReplayFast.packedGroup 6 0x2e4c30f808f01160774932407592961d9446d803f051627e45618917011a1a4c4b2828701621b2c3b288db108236b446c8a9114621eac167828715863adc03488e3102a238445d807516221ce426880890ea6143428586b703aa1f22044c76511b62b0c75b8069153607f429a88950bea022441740758fe61ff441487e902f63a6201dc0c703720c341cd9257021208a4101843702c20faa016c01d007600b2021c58d0e9900ee00489170eca236458e8a911296236c008808d13ca00ec4d88e1100ea0254021873b10d101d600e81c903de3594424403b811a00742bc803a8013252c3b288db002225e404689e5003a01d44cf803f01ae2594143807113da34fc85d801d00ea0024424407183720c940c381990e3636bc149836f00e10026192800881af023400e80b58952212203ac08d003a164401d402d8f7e27e200ec063139e01bc145894b003a01d46c3808d13ca259448b876511b6236401f8b1d08aa26c4365802c81630d8c3c3823f059901d603a82b2815700fc4cf407592960074153806f074e0c3476b894b0516273c2f0876511b62b0c01f911d0162267a00ec2b300c600744e7403b8e9a212200ec06f051617844a5801d05ee023405f89e512ca0a1c3b2803511b62364471899f158628c458e88ab007621d461e88cf0f12053c3a6898b1c2e26c47e4804b04ae098466787e2809717842778623046e2f0c25187ce805b262c06b899e803b0c9403787970516252c1d38ed700ea00740258777053e0eb47f78bfb243244b401c87b3090e187c37e8707005a01744cf87e70e32483c079813d0bca3cdc3c2402d8f5202d200ec06300a221244e785e10d2600743f3899f12f200445dc8db7111a229c4778885005a26c203ac3a705160c9403a80ab1bfe414468680eb24b240fc3ae8ccf20963fec1ef818102e2126402e8ec51896046412180e7004e081412941218c4207d208fc121023d04e62f281fc826b06ac15e403f953600fc6f841338a1217940ae87651f362c8c46d81770fb504be3b288d9152228c43d5819d1bd1048e00888f9109a0a241c783111bc631846f44121833a1eac6f28d770ff1047e16085e70fd9046e3bd81c903de007c08e80390456046a08ec1b705b501ee03d8eac816b02d465c411ba396074c239410f9bca31f43fc4109853e3ad40b1908c80030004126410580021232080c001033d03ee00083b881eb00046f640ef80023062076c0012355039600091ea81bf00048b240dd8002062a069c001230d02e6000838a816b000447340a980021caa053c0010e49023600a8050808b00044ef8c3d1391010e0228e0a802b00541458043014e2724046873f016e1aec57e841b0dba26aa046c001002a0a2c02189df014e27242f080e4808700541458063014e273c04680b7139e0a2c656870f0d2a1cfc1a480431361029e3df8014813f25bc6458958812b18cc5844015802a27e200fc1b906b100564ed8087012a252c02e801500c6007c4e7820b13621d9463b88db11b2238c5768ac300222a4458e88ab17b6366c74989790f3e3ba43f68c8b12ca169417e87f909a6332200ac015005e02da00ac00100c601740f7866b039214b44d8876511b6236445b8ac3117a00445488a311b3625e464581b9014e25943c28787050e1eac1ab812f092a126c25280b7002a245c52a838d050a02a44f6809f20460d9c905872e81531a04535869d0dda1cd40d480d2814f1c1c656809f837204cc6e09023041a050204ac9db13f202543b2401580ba0c940a68a4f002a04ec6e480a701da00e204ac0631296236c5618d9b10ea238c45588d914622a440088087012a25e44e78c8b0bc2189474989651dd21f3c3d58d49143d025646d8ac31b3621d446c8a311522004445e8979016e322c4b28287033a1eac04a82a5068627b4398847114d5025646c88db1362025404ec50f19ed025635589b101232c74548850f0c6638c456e88111dd21cf2046cac51879010e021876480bb017403b40858a22021a02ec051133e252c02e806b128d0176000806300ba252c0d389cf0eca3fa446d803f80d200fa037c001016901764cf8051016e252c035805d13b501ae17b8511034101764a5876511b62b0c02e802f00c6179415281cc80bb1d9446d884115862a6c03580631b36259402e8a95136101ae3b288db00c600440438c8b12f1018e00089f680bb1d543a986850d0611bc031405586ca17dc03586b0809b0d942fb806b153901060558dc5024100f63b288d9163a2a4440880fc806b1d9401f88da805f07fc1a24021818e06e45e84001800201da00fc173016d00063dc800113f1000e06e8435041e0f9a000c0030042000400f90d3056e01040dd87210dc22e8200fc02100020014056802100020014001811f1091000601080030f8600f401a8001061e273c048801f13da0214017851100ea27941cc90bb19fd00be4e7899f040200bc47d8b2110920974052828d1dfe26c2017c79b0416205c424401f8e2e01348738095038e1c5c026810f00de1c5c087804d038e00bc08d8aa307060e141de81d102d608bc4229151210e0c8c1904001806a00f401080bf00061f0c17b89cf1296267c4b2876511b623644718841152228c44558c5f033a000402a85db03ce1e446a68d490ffa203c631892f00ba111c00f820b0c56031c04f86350fee) (ReplayFast.packedGroup 6 0x6dc0e98056807b00240128305241a0e3422e8ff1054100ee00481d305a1002e0048051006201bc16e884903e200d400584fb0e6600ec38384b11d820024081811325da373c096403b89f6102c0f884bf03b6085c222815300733304004403580120a8c195403192f20144424806f00621d9446c8965152228c45148f230d662792018c009060a3984018403380da0aca018c009142e00c418285811a4e04a400b8417246a1004940856e8063002459c8041033500b600480d9097a07ea011c053025900863b28a332321006e00d8958803f00242c6821280370e3c1478a91146232ac6e18aeb1bc618f200ac009037a06cc7c2832680230aac004400f874e3ab2004c00900ed002e0f88719068d002600487bf00150026031894b00220bdc007800b001201ac0d082a7030e006c05b401193f2252c0048015003e01d400880ac803f003c008801f21ce00b43b288e3102a236454888db10822a6c00480150d26002c33589b1122e24bc85d899f004207f4569806902ba019c4b285db073600c401e87cf00463ba4412886b0c3e3804062808f181e1b5c1fd83d1011500c61b18134805b0044016401f9296007c4fc402d801204c400a401f803e002c0c380110012005400789b125ae18cc016896502620082016c30f15b6057c0cb82bb011e3f1c0f588572432267c21c8ae0803f252c4fc801f001600440048015001e4b5c4b281b9004207240f78f190a05008614389b121761d944cf804d11b6236454a809b158621045488a3102b2370c07e401f8022002400590e7061e061c56d815f032e06e415d8fc703d607c490c81cb040500464a589f900220024007801f00421d9446c8b1d1362245c04a896480430b4c0f28b01014a3874398808f02aa340c04f401f801207dc00586ab1362245c3b2815511b623644bc8ac3108222f45488a31163a322c4b28287012e1eac5f4819d00ca02c476781cf18921e6c31c87fd0062287c419883b0f9e07640c8815d0326267c69e811b13d900464a589f9001e004200dcc8b03ca2c040528a0f207633ec98383df204600e408280b90361004600486ab13621d940aa88db11b225e45618a911462322c4b28011012223c400f4011801200543b288d9152228c40aa8979191625940ce88db15862a6c4d8800b021601c44f688f10022267c85d922d007900462c8814503de140c2a382df03be06d48df840f0151003e00782ef05ee00440d0894a8023002400581a30082079402e85790286146409490250072495c76b827f08763eb45e28fb10cf606c2007c00f0012002c4a5896513f20a1c008801b122e00b44cf85790a3200ec4bc876511b623645618a91146202c400f89ed0ef6020a00fc875023d006e007896513f200440048015001602fc00f92d7004216140c380130286146406a82d90036078c0788025043a00cc1a58249022a4624074401f8016161405f89650022252c0048015064a0ba400f8021806a267a00fc585030e146406a803b01e204dc4bc401192960a1c00480150d261544005866b005e031c091898b12f206e401089170022267c1aa8765025e01a402a835706c6236c46c88e3071a0e541cb8a9b108222f454888151b5a013c3e78a1f0dae24bc02587310f36133400f404f8bea013a00fc7310cd61fc43eb8831105206bc700818f031a032c377844d13da14dc81185db003d012e35d8bcd10be03dc62b8258804306e40ff80c70b0a01fa008c1ff03de0be46a3400f801200540d1894b25ae37fc48b8021005a04c44cf400b80c60024037828b1296012c03d82f7002a1a4c0448765018201bc4a5807b05ee012c00480890eca236c0088ac3002a0a2c055897312221ddc01689970a3202d4472870702b60ce4475878509620d5c2ed800b001e092a055c07b05ee012c004806f129602243b288db1586005414580ab051630f438385e1223a02d628c828b0eee239478c8111049e101c8808e230015022617b80150516004c3b288db11b22b0c518808d01ba004c57e84350e961b046678088811b30f43c285e5132d02260e7870712ca18541af8ece80f7012c037894b0012023403d82a7051600543b28693018101ee03783a712960024044807b03410226037894b05160224004408d80de0e9c4a5828b0012406c3ae87771d5a06843b288db1586004488e85e112e5012e037894b0516002404680b505ee0054349804b0eca030646d8ac310ea238c45589cf1316082c4d888cf187a34740908e428097002405a808d00de252c14582f70eca236c561887511c622ac46c8a31017e273c4b2898b006a17844678c3d050e267c3c4814f0afe146402582570d5902d6004806f12960e9c05a80c103420794756828d207a1d747ff829125450306004806f016a02344a5828b0eca236c10580f9015502d61d38d0f20350236037894b0516002404682f701110236037894b0516002470f81a10113005403ac0130eca02ac46d403f92b203044ab403b850e00441c7883c80130024031402d8a1204e200ec01f023a00e2004c9e5169a252c00e800905ee0c0448b80b500a100260fb894b13ca0074335808d0eca1a4c46d88d911c62a6c561801115222c7440a89790012245c016899f00d200fc75b828b13f201d401d89b121762da40ae8ad30bb6022436583fb0fd621ac065882d1c0102261e884250bbe)) (q (ReplayFast.packedGroup 6 0x4004294400f804a021c005c00f0016008a007c00f002a006c00481c10142212450286a30d5e29d407d84bb14ca29e4015932f05020eac5e7400f8012003c00080230f1a0cdc64a80d0804700040078e3d00370334004400f8012349c00a8009052e003c0284015800200540108009002a006c002c0050159006e004801b00460a5c00a800105de00a4057806f015a13dc219840b02a500a600d802580622792011c009052e0b7401291fa8043245c181892e803f1d040db81e91169006e04380158002007c71e80090036007c00a806f0142061c05b800901422b5c50281c10d5e008c07d84bb0d76395c0b2401b803e01bc000801b1c79007e0218015802a01444248009000a030a00dc081001100560048d2700a1002e06180088003018c00f876511b62b0c01087070f0a006c010802901be1c1c00f80150002002c3c3878506ae176c056800905da3bb407681688053008400a8001001602b4011c0091b5e0dfc03980c28043002400a800115ae02b200fc00900020054005878d0159005600080b68007002438380e50d46102c20081c3037608c401540018012000c0058001002606240108007074a0a2c3b288db11b22a6c5618b1d002a007c004828b06661c1c07289b112ca1a8c1f681bb00f23e243c1841b0a6230ea00ac0090312004c1458435063e1b047fe8707002900860088037002a0a2a001c00900160004001800700420a2c01187bf0079008e1458435004600a4656801480530a2c3df873f0ee63cac019839f0e4d008e21a828b1032419c656864900650086043800100061efc0058021195a3e3c145876511b62b0c4b28c3d12f2011414789cd013a26a2010c0090e7e1dcc35d8bcd085e041a00ac7bf0065000e13480088003002c0018013002a00043838020800700540008707000600863b288db1586007e3c2801b8bca267a001c0090002000c005401580120004383800b002a006c05380df0312007c00388eb06ae008c18f8020804709bc004401f8012029c0c4875901be1c1c182821504d6007c16e80ed0a4e1d9446d8ac30f0e0d5c0968117227a005c6b3813e80370024000800b036e006c0c4871b0e321d648fd801f04e200864fc89b1004225e200fc009060a0d845d7401b8012005400f80070eca236401480230cd625e400d89f88053002c017806e803f0214005401580120004005801300071cb40434001800600043b288db15362b0c00a899f0a12179413a81cc802b00240008003007e002c026801503121a843518759081610040e181bb0056072c85f823100b60c7c19d80ba802b1d9446c89db002a008c3358979003626dc4f989a512d61a041ad401b8042006a00ac00b005e0102000c003007e002c00980150002007c13e800900be3c5a00fc009052e0c1400f81270989007e0248008802b00240058013039201bc2c681ef0f16007c023808700120c640ef81948007002c35586d9009a000c00a87650096002c21a89f911b228c4548800b12f239044b240158016004c0438009001601bc2c680290ebe3fdc3c58047085e059c35d801506fa0a0437d8254805300242c68319166e3334305840909f6071400a84bf03be4ab45e6400380120134005803f036e000c0c486a10d4604343ac840b080206ec01581cb1fea08c485f805b196e08d40f9806e8007000c0434021922e00844b240038012002c01f804f0eca236454881b7009a000c01180291fee0c54398900c8053002418c8035001600a494f8292805306dc01d8029035900ee004831914f20b2401d81b3037a033a01ac009039606cc10340238eca23645488979006a008a027c009036e002c0e480a320d90136004800b060a144404382330d41012e0ab89f8807f002400280a1052e021c00486a10a4a1a8a019c0330ec900d63b288db006a00fc4ea89e112d6269407a87e7171900fe010803f12b901063b288d91462236c561800b039a32b408080d3239a02346808041018e024c0714043860e0022020c91116f6242a01ac76511b228c454888db158626dc4d489ab12b23db46cc83931d262e9c1c78dc30f9e03fa011c91d12222414597890c8017008c3df800a8047008c031402d95ae0022011c84900a2002c145802d0eca236c46c8ac3163a02344e78ac315361a4c14585e1151a09044bc8ba700462a6c4f2899f12ca1424298828f1a7e0542011c00905160c141588b0503c2023c011402d939e01443b288db001600b4004800b051600d45618c3d0e0e0ad40fd803d8eca236458e820b136225945848916805b00241458297060a2c146938ccd011e0b74016876511b22c74641403580c62124004831b007a002c1458007160a00d4047876511b6236454d8ac3163a01044e7802380122a3470483570046264a020c2a9001100f6496884909da002201ccf9f001100d60048309072100ce46d8ac3011900c600486cd1a4e24ba005c06313f225e4018800b00661d9446c896515220e3c19a4033801601bc018897900a200cc4f289b10266267a019c009060a0a5c1118ccd05ba00a4207832b008e010c2c6829c801725e4028800b006a00f401983571092102c6fb8038807b002453c8032806b1d9446c8a3113ca2594717892e8067014442480330011002e004806f00a20c1401a800b030a0dfc0f983c3025a4bec78e90bf0eca072c46c8a91007a) (q (ReplayFast.packedGroup 5 0x400d801500063b9401d87bf04da4bb401f80588007001400380090016008c663800f00020cbc3b288db15362b0c00f8005000e0024017800b0046331c0008015001e006c0dc82711362003400e800313f2057400280070012002c0118cc711d60004197800f0eca236c5618a9b245a004411c8005005e0024003800b0046331c3b288d91522003c2838b1d102205e446d8ac3153648b426488e3102a28c445e80ad088e1aac48b892f12ca27b404b8df508ca043c5c988231c02386c064806103f2132c13187990dd5000e00081b9000e02b4004801b0e0e000c02786a2801f002c4cf400d800e0014663876511b22c74679800b8012001c0a44009810e001e00280010036002c3bb8007001e00b4013800d1dca12ec1f18fc70066004c06f8008800f002c05b8019004a00043bb80070041009601780010eee006c22c801518e20baa00cc00b00a60002005c0010052002a009c001001e00bc0168027097600cc00d803901c200f2006c001001e00bc0168027097600cc00280130032012a005c00d133e0014017800b0002001c645901111b62b0c0e685e503720082006c0b70002006c01a8045000e00ac3d4804700dd002e05b802f000a00040058511001a267c80888db11b22a6c5618b1d00020cbc00f802f0002015c0e58054801b02dc000802f00161ea400d803700921024006848107b900860008015000a006c012802125da013a017c051000200a41594023800200540028023005e0104018807d15b5007e2f28df31d2237c420e82410256129c008401d80861dec00d805b009a007474d8293003e078a029c0150036001c0298ee480b700543bd81cb045a332c615821f0762078a02bc77b008601345f180b28017006c00581df24d5015600081b9000a010c02687070f0a176c2f68141003a2fb430f916d01de2e4448840438ef60e741158042809300d4024400984b60022029c31d0011013e06d8008809b05b4004404b85e20022024c2bf001101160928008808712840044041825a002201fc29b001100f6162800880772adc004400d801a002201bcb37001100d61578008802300446e94033a1fe0022018cf1d001100be1ba8008805733340044029984a0022013ca0500110096451800880470c1400440218596002200dc299001100561b58008801f0704004400b83660022003c31900110016004800105320dac18d80071e0a026431482cb004e2e84002828b0eee2adc1d081150942060405e40058012000414c836b000e18a4037814b0009001e00d808680030004003800b0041001e004800b001e001c056400f801602b40048015052e2fec00082ef001e) (ReplayFast.packedGroup 0 0xee018c00380ad001600240028017005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h61 h96 h113 h120 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,Z979,Z1722,Z2360⟩,⟨⟨Z463,Z3707,Z463,Z463⟩,(R u96 Z1200 96),Z1884,(R u57 Z2493 57)⟩,⟨⟨Z609,Z4015,Z609,Z609⟩,Z1391,(R (R Z2062 u72 72) u120 120),(R Z2749 u113 113)⟩,⟨⟨(R u96 Z771 96),Z4102,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1520 96),Z2254,Z3158⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3454,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1035,Z1754,Z2383⟩,⟨⟨Z501,Z3756,Z501,Z501⟩,(R u121 Z1257 121),(R u6 Z1920 6),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z638 6),Z4033,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R u121 Z2102 121),Z2796⟩,⟨⟨(R u65 Z835 65),Z4120,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1564 96),Z2270,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3564,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1077 6),(R Z1795 u67 67),Z2410⟩,⟨⟨Z528,Z3806,Z528,Z528⟩,Z1301,Z1958,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4054,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,Z2156,Z2844⟩,⟨⟨Z886,(R (R Z4136 u56 56) u120 120),Z886,Z886⟩,(R u128 (R u96 Z1622 96) 128),Z2309,(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨⟨Z425,Z3610,Z425,Z425⟩,(R u7 Z1127 7),(R Z1846 u116 116),Z2430⟩,⟨⟨Z567,Z3862,Z567,Z567⟩,(R Z1348 u59 59),(R u71 Z1999 71),Z2707⟩,⟨⟨(R u71 Z720 71),Z4071,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1491,Z2200,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z929,Z4152,Z929,Z929⟩,(R u65 Z1673 65),Z2332,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1730,Z2365⟩,⟨⟨(R Z471 u66 66),Z3715,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 Z1223 57),Z1892,(R u57 Z2502 57)⟩,⟨⟨Z616,Z4020,Z616,Z616⟩,Z1404,(R u57 Z2070 57),Z2758⟩,⟨⟨(R Z787 u72 72),Z4107,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1526,Z2258,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3472,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1043,(R Z1769 u3 3),Z2387⟩,⟨⟨Z507,Z3760,Z507,Z507⟩,Z1263,(R u6 Z1925 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u6 Z647 6),Z4040,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1420 96),(R u121 Z2109 121),(R Z2802 u120 120)⟩,⟨⟨Z854,Z4124,Z854,Z854⟩,(R u96 Z1569 96),Z2275,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3570,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1093 70),Z1800,Z2414⟩,⟨⟨(R Z552 u44 44),Z3823,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1317 u122 122),(R u7 Z1968 7),(R u52 Z2651 52)⟩,⟨⟨Z686,Z4058,Z686,Z686⟩,Z1471,(R Z2166 u122 122),Z2849⟩,⟨⟨(R Z895 u66 66),Z4140,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u128 (R u96 Z1629 96) 128),Z2315,Z3317⟩⟩,⟨⟨⟨Z437,Z3633,Z437,Z437⟩,(R u71 Z1142 71),(R Z1850 u116 116),Z2434⟩,⟨⟨Z575,Z3873,Z575,Z575⟩,(R Z1372 u123 123),(R u71 Z2004 71),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z727 71),Z4075,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1505 u32 32),Z2207,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z937,Z4156,Z937,Z937⟩,(R u65 Z1684 65),Z2339,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3427,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1002 u116 116),(R Z1741 u66 66),Z2372⟩,⟨⟨Z478,Z3722,Z478,Z478⟩,(R u57 Z1231 57),(R Z1902 u69 69),Z2511⟩,⟨⟨Z625,Z4024,Z625,Z625⟩,(R u96 Z1408 96),(R u57 Z2078 57),Z2771⟩,⟨⟨(R u1 Z804 1),Z4112,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,Z2262,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3491,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1053 u69 69),Z1777,Z2392⟩,⟨⟨Z516,Z3769,Z516,Z516⟩,Z1283,(R u70 Z1941 70),(R u52 Z2600 52)⟩,⟨⟨Z656,Z4045,Z656,Z656⟩,Z1430,(R (R Z2138 u44 44) u58 58),Z2806⟩,⟨⟨Z872,(R (R Z4128 u56 56) u120 120),Z872,Z872⟩,Z1575,(R Z2299 u61 61),Z3252⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3578,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1102 70),Z1826,Z2419⟩,⟨⟨Z556,Z3835,Z556,Z556⟩,(R Z1321 u122 122),(R u7 Z1976 7),(R u52 Z2661 52)⟩,⟨⟨(R u7 Z695 7),Z4062,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1478,Z2170,(R Z2857 u120 120)⟩,⟨⟨Z900,Z4144,Z900,Z900⟩,Z1640,Z2324,Z3321⟩⟩,⟨⟨⟨Z448,Z3651,Z448,Z448⟩,(R u71 Z1152 71),Z1860,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z579,Z3877,Z579,Z579⟩,Z1377,Z2022,Z2728⟩,⟨⟨Z735,Z4081,Z735,Z735⟩,(R u96 Z1511 96),(R Z2219 u123 123),(R u121 Z3138 121)⟩,⟨⟨(R Z947 u67 67),Z4160,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1698,Z2343,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3441,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1025 u5 5),(R Z1745 u66 66),Z2378⟩,⟨⟨Z490,Z3739,Z490,Z490⟩,(R u121 Z1249 121),(R u6 Z1912 6),Z2547⟩,⟨⟨(R Z631 u69 69),Z4029,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u96 Z1412 96),(R u121 Z2093 121),Z2785⟩,⟨⟨(R u65 Z824 65),Z4116,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1555 u32 32),Z2266,Z3231⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3519,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1065 6),Z1784,Z2399⟩,⟨⟨(R Z524 u67 67),Z3787,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1293 u58 58),(R u70 Z1949 70),Z2639⟩,⟨⟨(R u70 Z668 70),Z4049,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u61 61),Z2145,Z2823⟩,⟨⟨Z878,Z4132,Z878,Z878⟩,Z1586,Z2304,(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3598,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1120 7),Z1832,Z2424⟩,⟨⟨Z562,Z3858,Z562,Z562⟩,(R Z1344 u59 59),(R u71 Z1991 71),Z2700⟩,⟨⟨(R u7 Z704 7),Z4067,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1486,(R (R Z2193 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z921 u3 3),Z4148,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u1 Z1650 1),Z2328,Z3328⟩⟩,⟨⟨⟨Z454,Z3670,Z454,Z454⟩,Z1158,Z1879,(R u128 Z2469 128)⟩,⟨⟨Z599,Z3882,Z599,Z599⟩,Z1384,Z2042,Z2736⟩,⟨⟨(R (R Z760 u8 8) u32 32),(R (R Z4086 u56 56) u120 120),(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1516,Z2250,(R u121 Z3148 121)⟩,⟨⟨(R u52 Z961 52),(R (R Z4164 u56 56) u120 120),(R u52 Z961 52),(R u52 Z961 52)⟩,Z1710,Z2351,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R u1 Z16 1),(R u1 Z16 1)⟩,Z980,Z1724,Z2361⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,(R (R Z1212 u72 72) u120 120),Z1886,(R u57 Z2496 57)⟩,⟨⟨Z610,Z4016,Z610,Z610⟩,Z1395,(R (R Z2063 u72 72) u120 120),(R Z2751 u113 113)⟩,⟨⟨(R u96 Z777 96),Z4103,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1522 96),Z2255,Z3178⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3469,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1037,Z1757,Z2384⟩,⟨⟨Z503,Z3757,Z503,Z503⟩,(R u121 Z1258 121),(R u6 Z1921 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z641 6),Z4036,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,(R u121 Z2104 121),Z2797⟩,⟨⟨(R Z840 u113 113),Z4121,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u96 Z1565 96),Z2271,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3566,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1086 70),(R Z1797 u67 67),Z2411⟩,⟨⟨Z533,Z3810,Z533,Z533⟩,Z1303,(R u7 Z1962 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4055,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1465,Z2158,Z2845⟩,⟨⟨Z889,Z4137,Z889,Z889⟩,(R u128 (R u96 Z1623 96) 128),Z2311,(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨⟨Z431,Z3613,Z431,Z431⟩,(R u7 Z1129 7),Z1847,Z2431⟩,⟨⟨Z568,Z3863,Z568,Z568⟩,Z1365,(R u71 Z2000 71),Z2712⟩,⟨⟨(R u71 Z721 71),Z4072,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,Z2201,Z3052⟩,⟨⟨Z931,Z4153,Z931,Z931⟩,(R u65 Z1675 65),Z2333,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3422,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z999 u116 116),Z1731,Z2366⟩,⟨⟨(R Z472 u66 66),Z3716,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1225 57),Z1895,(R u57 Z2503 57)⟩,⟨⟨Z618,Z4021,Z618,Z618⟩,Z1405,(R u57 Z2072 57),Z2761⟩,⟨⟨(R u1 Z795 1),(R (R Z4109 u56 56) u120 120),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1532,Z2259,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3473,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1045,Z1773,Z2388⟩,⟨⟨Z510,Z3762,Z510,Z510⟩,Z1269,(R u70 Z1935 70),Z2594⟩,⟨⟨(R u6 Z650 6),Z4041,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,Z2112,(R Z2803 u120 120)⟩,⟨⟨Z856,Z4125,Z856,Z856⟩,(R u96 Z1570 96),Z2276,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3572,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1095 70),(R u52 Z1811 52),Z2415⟩,⟨⟨(R Z553 u44 44),Z3824,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1318 u122 122),(R u7 Z1971 7),(R u52 Z2655 52)⟩,⟨⟨(R u7 Z688 7),(R (R Z4059 u56 56) u120 120),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1475,(R Z2167 u122 122),Z2850⟩,⟨⟨(R Z896 u66 66),Z4141,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u128 (R u96 Z1632 96) 128),Z2317,Z3318⟩⟩,⟨⟨⟨Z440,Z3641,Z440,Z440⟩,(R u71 Z1146 71),(R Z1851 u116 116),Z2435⟩,⟨⟨Z576,Z3874,Z576,Z576⟩,(R Z1373 u123 123),Z2005,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z729 71),Z4076,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1508 96),Z2209,(R u121 Z3132 121)⟩,⟨⟨Z939,Z4157,Z939,Z939⟩,(R Z1687 u113 113),Z2340,Z3359⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3434,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1003 u116 116),(R Z1742 u66 66),Z2374⟩,⟨⟨Z480,Z3733,Z480,Z480⟩,(R u57 Z1232 57),(R Z1903 u69 69),Z2541⟩,⟨⟨(R Z627 u69 69),Z4025,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R u57 Z2080 57),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z808 1),Z4113,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1550,Z2263,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3501,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1056 u69 69),Z1778,Z2394⟩,⟨⟨Z519,Z3771,Z519,Z519⟩,Z1286,(R u70 Z1944 70),(R u52 Z2601 52)⟩,⟨⟨(R u70 Z661 70),Z4046,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,(R (R Z2140 u44 44) u58 58),Z2817⟩,⟨⟨Z873,Z4129,Z873,Z873⟩,Z1576,(R Z2300 u61 61),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3589,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1103 70),Z1827,Z2420⟩,⟨⟨Z557,Z3837,Z557,Z557⟩,Z1322,(R u7 Z1977 7),(R u52 Z2662 52)⟩,⟨⟨(R u7 Z697 7),Z4063,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1479,Z2183,(R u57 Z2926 57)⟩,⟨⟨Z907,Z4145,Z907,Z907⟩,(R u1 Z1644 1),Z2325,Z3323⟩⟩,⟨⟨⟨Z450,Z3654,Z450,Z450⟩,(R u71 Z1153 71),Z1866,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z580,Z3878,Z580,Z580⟩,Z1378,(R (R Z2034 u8 8) u56 56),Z2729⟩,⟨⟨Z739,Z4082,Z739,Z739⟩,Z1512,(R Z2220 u123 123),(R u121 Z3142 121)⟩,⟨⟨(R Z949 u67 67),Z4161,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1701,Z2345,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3443,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1027 u5 5),Z1746,Z2379⟩,⟨⟨Z493,Z3742,Z493,Z493⟩,(R u121 Z1251 121),(R u6 Z1914 6),Z2548⟩,⟨⟨(R Z632 u69 69),Z4030,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u96 Z1413 96),(R u121 Z2096 121),Z2786⟩,⟨⟨(R u65 Z826 65),Z4117,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1561 96),Z2267,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3524,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1067 6),Z1786,Z2401⟩,⟨⟨(R Z525 u67 67),Z3789,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1294 u58 58),(R u70 Z1950 70),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z670 70),Z4051,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1453 u61 61),Z2147,Z2824⟩,⟨⟨Z880,Z4133,Z880,Z880⟩,(R u96 Z1614 96),Z2305,(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z417,Z3602,Z417,Z417⟩,(R u7 Z1122 7),Z1834,Z2425⟩,⟨⟨Z563,Z3859,Z563,Z563⟩,(R Z1345 u59 59),(R u71 Z1993 71),Z2701⟩,⟨⟨(R u7 Z706 7),Z4068,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1487,(R (R Z2194 u44 44) u59 59),(R u121 Z2940 121)⟩,⟨⟨Z925,(R (R Z4149 u56 56) u120 120),Z925,Z925⟩,(R u1 Z1653 1),Z2329,Z3331⟩⟩,⟨⟨⟨Z457,Z3689,Z457,Z457⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z1880,(R u128 Z2471 128)⟩,⟨⟨(R Z601 u5 5),Z3883,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1385,Z2048,Z2742⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4087,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1517,Z2251,(R u121 Z3149 121)⟩,⟨⟨(R u52 Z966 52),Z4165,(R u52 Z966 52),(R u52 Z966 52)⟩,(R Z1716 u2 2),Z2356,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3412,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z983,Z1725,Z2362⟩,⟨⟨(R Z468 u66 66),Z3710,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1216,Z1889,(R u57 Z2497 57)⟩,⟨⟨Z612,Z4017,Z612,Z612⟩,(R u96 Z1402 96),Z2064,(R Z2752 u113 113)⟩,⟨⟨(R u96 Z781 96),Z4105,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1523 96),Z2256,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3470,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1039,Z1760,Z2385⟩,⟨⟨Z504,Z3758,Z504,Z504⟩,(R u121 Z1260 121),(R u6 Z1923 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z642 6),Z4037,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1418 96),(R u121 Z2106 121),(R Z2800 u120 120)⟩,⟨⟨Z845,Z4122,Z845,Z845⟩,(R u96 Z1566 96),Z2272,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3568,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1089 70),(R Z1798 u67 67),Z2412⟩,⟨⟨(R Z550 u44 44),Z3816,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1309,(R u7 Z1965 7),(R u52 Z2649 52)⟩,⟨⟨(R u70 Z679 70),Z4056,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1466,Z2161,Z2846⟩,⟨⟨(R Z892 u66 66),Z4138,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u128 (R u96 Z1626 96) 128),Z2312,(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨⟨Z433,Z3620,Z433,Z433⟩,(R u7 Z1130 7),(R Z1848 u116 116),Z2432⟩,⟨⟨Z569,Z3866,Z569,Z569⟩,(R Z1370 u123 123),(R u71 Z2002 71),Z2713⟩,⟨⟨(R u71 Z723 71),(R (R Z4073 u56 56) u120 120),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,Z2203,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z933,(R (R Z4154 u56 56) u120 120),Z933,Z933⟩,(R u65 Z1679 65),Z2335,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3424,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1000 u116 116),Z1733,Z2367⟩,⟨⟨(R Z473 u66 66),Z3718,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1226 57),(R Z1900 u69 69),(R u57 Z2505 57)⟩,⟨⟨Z619,Z4022,Z619,Z619⟩,(R u96 Z1406 96),(R u57 Z2074 57),Z2762⟩,⟨⟨(R u1 Z798 1),Z4110,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2260,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3475,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1048,Z1774,Z2389⟩,⟨⟨Z512,Z3763,Z512,Z512⟩,Z1272,(R u70 Z1938 70),(R u52 Z2595 52)⟩,⟨⟨(R u6 Z651 6),Z4042,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1425,Z2117,Z2804⟩,⟨⟨Z860,Z4126,Z860,Z860⟩,Z1571,Z2283,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3574,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1099 70),(R u52 Z1815 52),Z2416⟩,⟨⟨Z554,Z3830,Z554,Z554⟩,(R Z1319 u122 122),(R u7 Z1973 7),(R u52 Z2656 52)⟩,⟨⟨(R u7 Z691 7),Z4060,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1476,(R Z2168 u122 122),(R Z2855 u120 120)⟩,⟨⟨(R Z897 u66 66),Z4142,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u128 (R u96 Z1633 96) 128),Z2320,Z3319⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3642,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1148 71),Z1852,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z577,Z3875,Z577,Z577⟩,(R Z1374 u123 123),Z2011,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z730 71),Z4079,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1509 96),Z2214,(R u121 Z3136 121)⟩,⟨⟨Z942,(R (R Z4158 u56 56) u120 120),Z942,Z942⟩,Z1693,Z2341,Z3372⟩⟩⟩,⟨⟨⟨⟨Z187,Z3437,Z187,Z187⟩,Z1004,(R Z1743 u66 66),Z2376⟩,⟨⟨Z481,Z3735,Z481,Z481⟩,(R u57 Z1234 57),Z1905,(R u52 Z2542 52)⟩,⟨⟨(R Z628 u69 69),Z4026,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,(R u57 Z2081 57),(R Z2779 u56 56)⟩,⟨⟨(R u1 Z811 1),Z4114,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1552,Z2264,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3512,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1057,Z1780,Z2395⟩,⟨⟨(R Z521 u67 67),Z3773,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1291 u58 58),(R u70 Z1946 70),Z2606⟩,⟨⟨(R u70 Z664 70),Z4047,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1434,(R (R Z2141 u44 44) u58 58),Z2820⟩,⟨⟨Z875,Z4130,Z875,Z875⟩,Z1578,(R Z2301 u61 61),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3591,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1105,Z1829,Z2421⟩,⟨⟨Z558,Z3840,Z558,Z558⟩,Z1328,(R u7 Z1978 7),(R u52 Z2663 52)⟩,⟨⟨(R u7 Z700 7),Z4065,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1480,Z2185,(R u57 Z2927 57)⟩,⟨⟨Z913,Z4146,Z913,Z913⟩,(R u1 Z1647 1),Z2326,Z3325⟩⟩,⟨⟨⟨Z451,Z3656,Z451,Z451⟩,(R u71 Z1155 71),(R Z1874 u5 5),(R u128 Z2464 128)⟩,⟨⟨Z590,Z3880,Z590,Z590⟩,Z1379,Z2038,Z2730⟩,⟨⟨Z746,Z4084,Z746,Z746⟩,Z1513,(R Z2221 u123 123),(R u121 Z3143 121)⟩,⟨⟨(R Z950 u67 67),(R (R Z4162 u56 56) u120 120),(R Z950 u67 67),(R Z950 u67 67)⟩,Z1704,Z2346,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1032,Z1748,Z2381⟩,⟨⟨(R Z495 u3 3),Z3746,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u121 Z1252 121),(R u6 Z1915 6),(R Z2566 u58 58)⟩,⟨⟨Z633,Z4031,Z633,Z633⟩,(R u96 Z1414 96),(R u121 Z2098 121),Z2787⟩,⟨⟨(R u65 Z830 65),Z4118,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1562 96),Z2268,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1074 6),Z1789,Z2404⟩,⟨⟨(R Z526 u67 67),Z3803,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1295 u58 58),(R u70 Z1951 70),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4052,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1454 u61 61),Z2150,(R Z2829 u56 56)⟩,⟨⟨Z882,Z4134,Z882,Z882⟩,(R u128 (R u96 Z1617 96) 128),Z2306,(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨⟨Z421,Z3603,Z421,Z421⟩,(R u7 Z1124 7),Z1836,Z2427⟩,⟨⟨Z564,Z3860,Z564,Z564⟩,(R Z1346 u59 59),(R u71 Z1994 71),Z2704⟩,⟨⟨(R u71 Z714 71),Z4069,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1488,(R (R Z2195 u44 44) u59 59),(R u121 Z2941 121)⟩,⟨⟨Z926,Z4150,Z926,Z926⟩,(R u1 Z1656 1),Z2330,Z3333⟩⟩,⟨⟨⟨Z459,Z3690,Z459,Z459⟩,(R u96 Z1191 96),Z1881,Z2483⟩,⟨⟨(R Z602 u5 5),Z3884,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,(R (R Z2060 u72 72) u120 120),(R Z2747 u113 113)⟩,⟨⟨(R u96 Z768 96),Z4088,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1518 96),Z2252,(R u121 Z3150 121)⟩,⟨⟨Z972,Z4166,Z972,Z972⟩,Z1720,Z2357,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,Z1727,Z2363⟩,⟨⟨(R Z469 u66 66),Z3713,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1220 57),Z1890,(R u57 Z2499 57)⟩,⟨⟨Z613,Z4018,Z613,Z613⟩,Z1403,(R u57 Z2067 57),Z2753⟩,⟨⟨(R u96 Z784 96),Z4106,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1525,Z2257,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3471,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1041,Z1763,Z2386⟩,⟨⟨Z506,Z3759,Z506,Z506⟩,(R u121 Z1261 121),(R u6 Z1924 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z4038,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1419 96),(R u121 Z2107 121),(R Z2801 u120 120)⟩,⟨⟨Z847,Z4123,Z847,Z847⟩,(R u96 Z1567 96),Z2274,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3569,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1091 70),Z1799,Z2413⟩,⟨⟨(R Z551 u44 44),Z3817,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1312,(R u7 Z1967 7),(R u52 Z2650 52)⟩,⟨⟨Z682,Z4057,Z682,Z682⟩,Z1468,(R Z2164 u122 122),Z2847⟩,⟨⟨(R Z894 u66 66),Z4139,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u128 (R u96 Z1628 96) 128),Z2313,(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨⟨Z434,Z3632,Z434,Z434⟩,(R u71 Z1139 71),(R Z1849 u116 116),Z2433⟩,⟨⟨Z574,Z3868,Z574,Z574⟩,(R Z1371 u123 123),(R u71 Z2003 71),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z726 71),Z4074,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1502 u32 32),Z2205,(R u128 Z3097 128)⟩,⟨⟨Z935,Z4155,Z935,Z935⟩,(R u65 Z1681 65),Z2337,Z3351⟩⟩⟩,⟨⟨⟨⟨Z161,Z3425,Z161,Z161⟩,(R Z1001 u116 116),Z1736,Z2368⟩,⟨⟨Z474,Z3719,Z474,Z474⟩,(R u57 Z1229 57),(R Z1901 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z622,Z4023,Z622,Z622⟩,(R u96 Z1407 96),(R u57 Z2076 57),Z2770⟩,⟨⟨(R u1 Z802 1),Z4111,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1547,Z2261,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3488,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1051 u69 69),Z1775,Z2390⟩,⟨⟨Z513,Z3767,Z513,Z513⟩,Z1275,(R u70 Z1940 70),(R u52 Z2597 52)⟩,⟨⟨(R u6 Z653 6),(R (R Z4044 u56 56) u120 120),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,Z2124,(R Z2805 u120 120)⟩,⟨⟨(R Z868 u2 2),Z4127,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1573,(R Z2297 u61 61),Z3251⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3575,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1100 70),(R Z1821 u44 44),Z2418⟩,⟨⟨Z555,Z3833,Z555,Z555⟩,(R Z1320 u122 122),(R u7 Z1974 7),(R u52 Z2657 52)⟩,⟨⟨(R u7 Z694 7),Z4061,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1477,(R Z2169 u122 122),(R Z2856 u120 120)⟩,⟨⟨Z898,(R (R Z4143 u56 56) u120 120),Z898,Z898⟩,(R u96 Z1634 96),Z2323,Z3320⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3645,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1150 71),Z1858,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z578,Z3876,Z578,Z578⟩,Z1375,Z2016,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z732 71),Z4080,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1510 96),(R Z2217 u123 123),(R u121 Z3137 121)⟩,⟨⟨(R Z945 u67 67),Z4159,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1695,Z2342,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3439,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1013,(R Z1744 u66 66),Z2377⟩,⟨⟨Z484,Z3737,Z484,Z484⟩,(R u121 Z1246 121),(R u6 Z1909 6),(R u52 Z2545 52)⟩,⟨⟨(R Z630 u69 69),(R (R Z4028 u56 56) u120 120),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1411,(R u57 Z2083 57),Z2784⟩,⟨⟨(R u65 Z821 65),Z4115,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1553,Z2265,Z3211⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3517,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1063 6),Z1783,Z2396⟩,⟨⟨(R Z522 u67 67),Z3776,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1292 u58 58),(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z667 70),Z4048,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),(R (R Z2143 u44 44) u58 58),Z2821⟩,⟨⟨Z876,Z4131,Z876,Z876⟩,Z1579,(R Z2302 u61 61),(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3593,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1110,Z1830,Z2422⟩,⟨⟨Z560,Z3854,Z560,Z560⟩,Z1334,(R u71 Z1988 71),(R u52 Z2667 52)⟩,⟨⟨(R u7 Z703 7),Z4066,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R (R Z2191 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z916,Z4147,Z916,Z916⟩,(R u1 Z1649 1),Z2327,Z3327⟩⟩,⟨⟨⟨Z453,Z3663,Z453,Z453⟩,(R u71 Z1156 71),(R Z1875 u5 5),(R u128 Z2467 128)⟩,⟨⟨Z596,Z3881,Z596,Z596⟩,Z1383,Z2039,Z2734⟩,⟨⟨Z752,Z4085,Z752,Z752⟩,Z1514,(R Z2222 u123 123),(R u121 Z3144 121)⟩,⟨⟨Z951,(R (R Z4163 u56 56) u120 120),Z951,Z951⟩,Z1707,Z2348,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3446,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1034,Z1751,Z2382⟩,⟨⟨(R Z496 u3 3),Z3749,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u121 Z1255 121),(R u6 Z1918 6),Z2586⟩,⟨⟨(R u6 Z635 6),Z4032,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,(R u121 Z2100 121),Z2788⟩,⟨⟨(R u65 Z832 65),(R (R Z4119 u56 56) u120 120),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1563 96),Z2269,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3563,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1076 6),(R Z1794 u67 67),Z2409⟩,⟨⟨Z527,Z3805,Z527,Z527⟩,Z1298,Z1952,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u70 Z674 70),Z4053,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1459,Z2154,Z2843⟩,⟨⟨Z884,Z4135,Z884,Z884⟩,(R u128 (R u96 Z1620 96) 128),Z2307,(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨⟨Z424,Z3606,Z424,Z424⟩,(R u7 Z1126 7),Z1840,Z2429⟩,⟨⟨Z566,Z3861,Z566,Z566⟩,(R Z1347 u59 59),(R u71 Z1997 71),Z2706⟩,⟨⟨(R u71 Z717 71),Z4070,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1490,Z2198,(R u121 Z2944 121)⟩,⟨⟨Z928,Z4151,Z928,Z928⟩,(R u65 Z1670 65),Z2331,Z3335⟩⟩,⟨⟨⟨Z460,Z3696,Z460,Z460⟩,(R u96 Z1194 96),Z1883,(R u57 Z2490 57)⟩,⟨⟨Z607,Z3885,Z607,Z607⟩,Z1390,(R (R Z2061 u72 72) u120 120),(R Z2748 u113 113)⟩,⟨⟨Z769,Z4089,Z769,Z769⟩,(R u96 Z1519 96),Z2253,Z3155⟩,⟨⟨Z978,Z4167,Z978,Z978⟩,Z1721,Z2359,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
