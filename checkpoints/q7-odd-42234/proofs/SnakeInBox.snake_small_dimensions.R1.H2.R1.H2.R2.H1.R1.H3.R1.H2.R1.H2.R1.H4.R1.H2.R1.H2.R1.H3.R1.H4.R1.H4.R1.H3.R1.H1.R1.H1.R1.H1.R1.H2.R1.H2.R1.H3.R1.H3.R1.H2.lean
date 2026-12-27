import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2466176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419347121) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 14630920282) (lf 11476983971) (lf 11476983971)) (lf 68723839311931) (lf 119311307415701)) (node (node (lf 385031) (lf 141304224751809) (lf 385031) (lf 385031)) (node (lf 58827026571307) (lf 138551351017536) (lf 58827026571307) (lf 58827026571307)) (lf 1144019871287689390) (lf 68725718605853)) (node (node (lf 7822230220957683957892) (lf 3244349) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 47834058006599) (lf 60480119652422)) (node (node (lf 1946378261) (lf 14227767301) (lf 1946378261) (lf 1946378261)) (lf 279253966578302998) (lf 7315497029) (lf 132507057873101))) (node (node (node (lf 1597587) (lf 2040023) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187765) (lf 14564384919)) (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 139652204838996) (lf 129205167055019) (lf 129205167055019)) (lf 106115691389105) (lf 6376054815)) (node (node (lf 963857191877664902) (lf 3162443) (lf 963857191877664902) (lf 963857191877664902)) (lf 91882494649641645491191824) (lf 44535120453701) (lf 16712081641)) (node (node (lf 1302559) (lf 139271) (lf 1302559) (lf 1302559)) (lf 8120639513) (lf 6375989319) (lf 7584211051))) (node (node (node (lf 581639) (lf 8389361724) (lf 581639) (lf 581639)) (node (lf 92370185240710) (lf 131952670539816) (lf 92370185240710) (lf 92370185240710)) (lf 7084401006900703232156) (lf 977398781112287384)) (node (node (lf 5570224147) (lf 3326223) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 136355548954736) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 140202699579551)) (node (node (lf 119309428007063) (lf 3318163) (lf 119309428007063) (lf 119309428007063)) (lf 434227) (lf 8560262142083443769540) (lf 59930564976683)) (node (node (lf 14966579355) (lf 14228185172) (lf 14966579355) (lf 14966579355)) (lf 136901614280857) (lf 5436465225) (lf 110621361578709332567638062))) (node (node (node (lf 368645) (lf 17249067247) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 109963645616186) (lf 128105521160359) (lf 128105521160359)) (lf 4228341807) (lf 423388398255423514)) (node (node (lf 46732801187861) (lf 3277089) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 46734412128323) (lf 7181459523)) (node (node (lf 10404368998033204142098) (lf 139269) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270245118056103956) (lf 129207314784459) (lf 129758144315562)) (node (node (lf 106113677910169) (lf 10201735192) (lf 106113677910169) (lf 106113677910169)) (lf 279256166205636650) (lf 5704933443) (lf 62129856946225)))) (node (node (node (node (lf 548871) (lf 141303419117745) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 16107315312) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860077) (lf 14295793812)) (node (node (lf 647215) (lf 1157564759124410560) (lf 647215) (lf 647215)) (node (lf 58827026554915) (lf 119860189937736) (lf 58827026554915) (lf 58827026554915)) (lf 1144019321196232862) (lf 8389369933)) (node (node (lf 2080579607) (lf 3211583) (lf 2080579607) (lf 2080579607)) (lf 8781505959783715651750) (lf 5839052867) (lf 60479716769830)) (node (node (lf 4093911069) (lf 14630469637) (lf 4093911069) (lf 4093911069)) (lf 34088618868758) (lf 15906480331) (lf 15906726061))) (node (node (node (lf 73733) (lf 17249018089) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 131951596797976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665325) (lf 999917878962077846)) (node (node (lf 663569) (lf 3326217) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 136353804124246) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197728441) (lf 69825364451415)) (node (node (lf 13745439023113) (lf 3342667) (lf 13745439023113) (lf 13745439023113)) (lf 132503030849709) (lf 468418346611163204) (lf 16712016041)) (node (node (lf 6375612447) (lf 10201653272) (lf 6375612447) (lf 6375612447)) (lf 31339638497305) (lf 14027448519) (lf 8523751535))) (node (node (node (lf 1630343) (lf 140754468831420) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 102266661453876) (lf 26940786663461) (lf 26940786663461)) (lf 9298010295745849426076) (lf 1794139)) (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 139654620758136) (lf 11611234469) (lf 11611234469)) (lf 5570601027) (lf 6376104017)) (node (node (lf 6789122479188201341064) (lf 3309933) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 483379) (lf 8560262142083443769480) (lf 495455339820105802)) (node (node (lf 8191210140627843104918) (lf 14630838362) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 7583965261) (lf 140203907735759))) (node (node (node (lf 1286289) (lf 141304358756543) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 128655343566906) (lf 128105521160357) (lf 128105521160357)) (lf 69823216705567) (lf 14899962010)) (node (node (lf 86321931657363) (lf 3227941) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 117111478853827) (lf 15637979301)) (node (node (lf 102814874558611) (lf 10200743941) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 129207314768067) (lf 62129722712141)) (node (node (lf 864779649745617040) (lf 12080783412) (lf 864779649745617040) (lf 864779649745617040)) (lf 105016045559963) (lf 5839151123) (lf 508967238281003056)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107209818288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773132750418740527108) (lf 16912621692) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 68723839311925) (lf 47834326425623)) (node (node (lf 1695889) (lf 3162371) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 138551887888456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356162593) (lf 105181121517887267174711324)) (node (node (lf 5838659603) (lf 3178821) (lf 5838659603) (lf 5838659603)) (lf 62125695688745) (lf 118210990497987) (lf 7584161833)) (node (node (lf 6241624093) (lf 16107044869) (lf 6241624093) (lf 6241624093)) (lf 3825639465) (lf 1062963875027697860) (lf 16175177933))) (node (node (node (lf 1122437) (lf 16712016057) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 98967321215016) (lf 3154452519) (lf 3154452519)) (lf 139100906021021) (lf 136903762043081)) (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 131956025983066) (lf 3288703019) (lf 3288703019)) (lf 141300197695665) (lf 69825364418639)) (node (node (lf 31338296188949) (lf 3162451) (lf 31338296188949) (lf 31338296188949)) (lf 106114751766697) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 4228112407) (lf 12080701492) (lf 4228112407) (lf 4228112407)) (lf 66524816023593) (lf 14966972619) (lf 69826572574767))) (node (node (node (lf 79791760533807327459983364) (lf 140754468831420) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 117659824472116) (lf 26940786647049) (lf 26940786647049)) (lf 35738356244527) (lf 51133398278171)) (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 6644359235) (lf 6308986960)) (node (node (lf 7969822190145161576584) (lf 3342703) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840787) (lf 58829979607107) (lf 495454789460115498)) (node (node (lf 2214846489) (lf 16107233392) (lf 2214846489) (lf 2214846489)) (lf 1116998273120665752) (lf 132505178595529) (lf 1144046262788374734))) (node (node (node (lf 1417349) (lf 1153061708313116862) (lf 1417349) (lf 1417349)) (node (lf 128105521160329) (lf 139650460008506) (lf 128105521160329) (lf 128105521160329)) (lf 106115691405487) (lf 6241869909)) (node (node (lf 117108525670547) (lf 3244331) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 117111747322053) (lf 129757942939812)) (node (node (lf 120407194820755) (lf 12080021509) (lf 120407194820755) (lf 120407194820755)) (lf 103366241058964) (lf 5436448843) (lf 68727060930637)) (node (node (lf 6644080675) (lf 12886089792) (lf 6644080675) (lf 6644080675)) (lf 104466222637210) (lf 1744981) (lf 132507192107241)))) (node (node (node (node (lf 1204359) (lf 811059) (lf 1204359) (lf 1204359)) (node (lf 11342749859) (lf 98966247473176) (lf 11342749859) (lf 11342749859)) (lf 68723570810909) (lf 47834259308566)) (node (node (lf 1433759) (lf 3227907) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 128657088397396) (lf 129204227498147) (lf 129204227498147)) (lf 292768064398032928) (lf 8523604059)) (node (node (lf 118207768879251) (lf 3162439) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446957) (lf 963880284776317062) (lf 66528037642313)) (node (node (lf 10805813397) (lf 16912449541) (lf 10805813397) (lf 10805813397)) (lf 4362543129) (lf 6376005711) (lf 16980484301))) (node (node (node (lf 1105927) (lf 2072701) (lf 1105927) (lf 1105927)) (node (lf 3154436131) (lf 116559507521576) (lf 3154436131) (lf 3154436131)) (lf 139101174472877) (lf 119311307448473)) (node (node (lf 3422724115) (lf 3211535) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 131957099724906) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 140202699612375)) (node (node (lf 252219172996677640) (lf 3342685) (lf 252219172996677640) (lf 252219172996677640)) (lf 7084346957107568115856) (lf 114912455598217) (lf 61030211084363)) (node (node (lf 10805829783) (lf 12886007872) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 16040845519) (lf 69826438324303))) (node (node (node (lf 7379382255801213173892) (lf 8523726910) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325256) (lf 136351522422836) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4362592287) (lf 3468402267056396386330)) (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (lf 15906349229) (lf 13624729795) (lf 6174670880)) (node (node (lf 50031738724379) (lf 57349) (lf 50031738724379) (lf 50031738724379)) (lf 33538661720085) (lf 120410416455883) (lf 131407411765419)) (node (node (lf 4362346525) (lf 16912539772) (lf 4362346525) (lf 4362346525)) (lf 34638710399003) (lf 1080978823360086160) (lf 1144045712696787118))) (node (node (node (lf 1679533) (lf 141304358969585) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 119859653066816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117023) (lf 51133398294605)) (node (node (lf 117110136316053) (lf 3211569) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 7822338331541218279556) (lf 7449894983)) (node (node (lf 981871590655615122) (lf 12885426181) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228276263) (lf 5436448837) (lf 13429788191944845393964)) (node (node (lf 6644129827) (lf 14228267092) (lf 6644129827) (lf 6644129827)) (lf 1548349) (lf 50583239802900) (lf 141303419363537))))) (node (node (node (node (node (lf 286725) (lf 141303419314385) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 15704342545) (lf 93469629776035) (lf 93469629776035)) (lf 33539064504365) (lf 14497259716)) (node (node (lf 647175) (lf 141304224686273) (lf 647175) (lf 647175)) (node (lf 32438613270563) (lf 139650862661696) (lf 32438613270563) (lf 32438613270563)) (lf 1144019871287689374) (lf 6241820749)) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 5302198343) (lf 60480119652390)) (node (node (lf 4093878299) (lf 14228168788) (lf 4093878299) (lf 4093878299)) (lf 34088618967078) (lf 7315628109) (lf 132507057873069))) (node (node (node (lf 1597603) (lf 2089175) (lf 1597603) (lf 1597603)) (node (lf 11611218085) (lf 117657945423896) (lf 11611218085) (lf 11611218085)) (lf 106115557187757) (lf 14967038151)) (node (node (lf 139273) (lf 3211529) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 119861129461846) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744825) (lf 8523604047)) (node (node (lf 963857191810515078) (lf 3195211) (lf 963857191810515078) (lf 963857191810515078)) (lf 91882494649641645356941328) (lf 40136939708425) (lf 16175145161)) (node (node (lf 2214846491) (lf 1187847) (lf 2214846491) (lf 2214846491)) (lf 35737953542185) (lf 7449731143) (lf 69826572574827))) (node (node (node (lf 1122439) (lf 68726725247036) (lf 1122439) (lf 1122439)) (node (lf 95668787273862) (lf 136350717116456) (lf 95668787273862) (lf 95668787273862)) (lf 9298023808194401697964) (lf 1117012018962530456)) (node (node (lf 3422773267) (lf 3178773) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 138554572243056) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 1004422578034032798)) (node (node (lf 88520954912905) (lf 3342687) (lf 88520954912905) (lf 88520954912905)) (lf 3959857203) (lf 7969930299079227113608) (lf 61030076801099)) (node (node (lf 12819095703) (lf 14362001415) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 7583965263) (lf 140203907735787))) (node (node (node (lf 630813) (lf 17249067231) (lf 630813) (lf 630813)) (node (lf 101716705222821) (lf 116560715481146) (lf 101716705222821) (lf 101716705222821)) (lf 4228341791) (lf 122610245001371)) (node (node (lf 83417800140907063963435012) (lf 3326241) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228259887) (lf 46734412161093) (lf 7181459491)) (node (node (lf 10404369013426501156891) (lf 1187845) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 270246767524872212) (lf 120410416439491) (lf 130857655943338)) (node (node (lf 106113677893785) (lf 11274616849) (lf 106113677893785) (lf 106113677893785)) (lf 279256166205636634) (lf 5704933395) (lf 62129856716849)))) (node (node (node (node (lf 286739) (lf 9445818464107210014928) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 16643981329) (lf 29140078338083) (lf 29140078338083)) (lf 68723570860061) (lf 1761367)) (node (node (lf 9961593105864873607174) (lf 1157564759124345024) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 128656283091016) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 8389369885)) (node (node (lf 47830836387863) (lf 3277119) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 5839118407) (lf 1908841)) (node (node (lf 6241394717) (lf 14630821978) (lf 6241394717) (lf 6241394717)) (lf 34088216215574) (lf 14027432133) (lf 139104127639757))) (node (node (node (lf 172037) (lf 17249018073) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 119311441764553)) (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 138552827412566) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115557105825) (lf 52232909938719)) (node (node (lf 18143619768329) (lf 3178833) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783081) (lf 468414498119122952) (lf 15638012073)) (node (node (lf 2080595991) (lf 11274616839) (lf 2080595991) (lf 2080595991)) (lf 66524279119913) (lf 14966989007) (lf 7584211023))) (node (node (node (lf 1122313) (lf 17181941948) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 105565196386356) (lf 22542605918217) (lf 22542605918217)) (lf 9298023808193998979228) (lf 52233044189267)) (node (node (lf 10403094675) (lf 3326229) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 139654889193596) (lf 12684992683) (lf 12684992683)) (lf 6644342851) (lf 6376103969)) (node (node (lf 7969714099905612644488) (lf 3342701) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 417827) (lf 8560262142083443753096) (lf 495455339820105770)) (node (node (lf 1318945) (lf 15704342535) (lf 1318945) (lf 1318945)) (lf 1116998273120764072) (lf 7583965257) (lf 140203907735727))) (node (node (node (lf 1417361) (lf 17114718431) (lf 1417361) (lf 1417361)) (node (lf 128104447385737) (lf 131953878499386) (lf 128104447385737) (lf 128104447385737)) (lf 8523341871) (lf 122060489179290)) (node (node (lf 99516071190675) (lf 3309861) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 13490495683) (lf 15906414757)) (node (node (lf 120407060603027) (lf 10201636888) (lf 120407060603027) (lf 120407060603027)) (lf 103366442524836) (lf 981897982156300482) (lf 62129722712109)) (node (node (lf 1335331) (lf 12482723857) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 6107586627) (lf 508967238280806448)))) (node (node (node (node (lf 1204357) (lf 9445818464106941382832) (lf 1204357) (lf 1204357)) (node (lf 10773132750418941878276) (lf 17046683665) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 68723839311917) (lf 52232641372183)) (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (lf 35738221944865) (lf 1826911)) (node (node (lf 5838725143) (lf 3195205) (lf 5838725143) (lf 5838725143)) (lf 62126769446959) (lf 118211393167559) (lf 8121032777)) (node (node (lf 10805813403) (lf 16107217008) (lf 10805813403) (lf 10805813403)) (lf 3825639449) (lf 1695823) (lf 16175177901))) (node (node (node (lf 1220741) (lf 16711884985) (lf 1220741) (lf 1220741)) (node (lf 3154452519) (lf 102265856147496) (lf 3154452519) (lf 3154452519)) (lf 106115557138605) (lf 119311441666201)) (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 136354072559706) (lf 3020251173) (lf 3020251173)) (lf 141300197695649) (lf 69825364418591)) (node (node (lf 252219172996694036) (lf 3195219) (lf 252219172996694036) (lf 252219172996694036)) (lf 132503030833321) (lf 128107668906183) (lf 136904835670185)) (node (node (lf 6375596055) (lf 12482723847) (lf 6375596055) (lf 6375596055)) (lf 66524816023577) (lf 16040714443) (lf 8523735147))) (node (node (node (lf 79791760605864921497911300) (lf 2089087) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2066251531580122365960) (lf 119858847760436) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356244511) (lf 52232909905995)) (node (node (lf 29138736029715) (lf 3277079) (lf 29138736029715) (lf 29138736029715)) (lf 15906250925) (lf 3615931174303144902723) (lf 6308986912)) (node (node (lf 7969822190145161560200) (lf 3252619) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1482805) (lf 12175256455500821782594) (lf 131407546245323)) (node (node (lf 4362346527) (lf 16643981319) (lf 4362346527) (lf 4362346527)) (lf 1531963) (lf 132505178579145) (lf 1144046262788374702))) (node (node (node (lf 1679493) (lf 141304359002361) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 109964048269376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405471) (lf 6241869901)) (node (node (lf 117110136283283) (lf 3260715) (lf 117110136283283) (lf 117110136283283)) (lf 4058562945784431853606) (lf 13758963909) (lf 15570862244)) (node (node (lf 120409073901723) (lf 12080685108) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 5167996997) (lf 68727060930605)) (node (node (lf 2886000675) (lf 13422362641) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 51132995625029) (lf 141303419363565)))) (node (node (node (node (lf 1335431) (lf 679987) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 102264782405656) (lf 99517413499043) (lf 99517413499043)) (lf 95507501207548606221221916) (lf 51682885550102)) (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 131955623329876) (lf 129205167038635) (lf 129205167038635)) (lf 292766964886405152) (lf 6376087583)) (node (node (lf 118208171548823) (lf 3211591) (lf 118208171548823) (lf 118208171548823)) (lf 62126769446953) (lf 963883583378350214) (lf 66528037642281)) (node (node (lf 12684894365) (lf 16912523388) (lf 12684894365) (lf 12684894365)) (lf 8120705081) (lf 7449747535) (lf 16980484269))) (node (node (node (lf 73735) (lf 68726792364093) (lf 73735) (lf 73735)) (node (lf 319523) (lf 117659019165736) (lf 319523) (lf 319523)) (lf 139101174472861) (lf 136903762026649)) (node (node (lf 5570207763) (lf 3244303) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 136355146301546) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 122610245099679)) (node (node (lf 88520954929301) (lf 3162463) (lf 88520954929301) (lf 88520954929301)) (lf 8855234388183685070992) (lf 128107668906181) (lf 61030211084331)) (node (node (lf 14966595743) (lf 13422362631) (lf 14966595743) (lf 14966595743)) (lf 136902151184565) (lf 8781650092566125297862) (lf 69826438324271))) (node (node (node (lf 7379454313395251101828) (lf 8523595838) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750308872) (lf 138550545711156) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 8523358271) (lf 423388948615282714)) (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486564) (lf 111063963566275) (lf 876643)) (node (node (lf 50031738740763) (lf 1105925) (lf 50031738740763) (lf 50031738740763)) (lf 270246767524986916) (lf 129206509478091) (lf 130857723322570)) (node (node (lf 4362346521) (lf 17046683655) (lf 4362346521) (lf 4362346521)) (lf 33539064487963) (lf 1080978823225868432) (lf 1974385))) (node (node (node (lf 918828892453732484) (lf 141304358969537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 128655746220096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866543) (lf 68725718605909)) (node (node (lf 117110136348821) (lf 3260721) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 1630279) (lf 7449894951)) (node (node (lf 981886983818403986) (lf 12885991488) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228276247) (lf 6241787981) (lf 13429788193594314162220)) (node (node (lf 3615787041520735256611) (lf 14362001425) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738222026805) (lf 46734747664404) (lf 141303419347177))))) (node (node (node (node (node (lf 548869) (lf 141303419314353) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 15704662122) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 14497259668)) (node (node (lf 385055) (lf 141303956250817) (lf 385055) (lf 385055)) (node (lf 58826892337187) (lf 116561655005256) (lf 58826892337187) (lf 58826892337187)) (lf 9371810785588751483038) (lf 8389369941)) (node (node (lf 1677910035) (lf 3309885) (lf 1677910035) (lf 1677910035)) (lf 16040452263) (lf 5839069255) (lf 57181181886502)) (node (node (lf 6241361947) (lf 14362001413) (lf 6241361947) (lf 6241361947)) (lf 34088618967062) (lf 14027432139) (lf 16980484331))) (node (node (node (lf 873787397950718084) (lf 17047683286) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148088997) (lf 119856968712216) (lf 12148088997) (lf 12148088997)) (lf 106115557187741) (lf 14967038103)) (node (node (lf 270353) (lf 3227913) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691323553) (lf 8523603999)) (node (node (lf 1253401) (lf 3244363) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 44535120453641) (lf 16175145129)) (node (node (lf 2214846487) (lf 1105937) (lf 2214846487) (lf 2214846487)) (lf 35737953542169) (lf 7449862223) (lf 62129856929871))) (node (node (node (lf 1237127) (lf 141304224653501) (lf 1237127) (lf 1237127)) (node (lf 95668720124038) (lf 138549740404776) (lf 95668720124038) (lf 95668720124038)) (lf 9298023808194401697948) (lf 1117012018962432152)) (node (node (lf 5570256915) (lf 3195157) (lf 5570256915) (lf 5570256915)) (node (lf 3984766962290204688420) (lf 139654083887216) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 4765294659) (lf 1144036915530023070)) (node (node (lf 119307817394325) (lf 3178861) (lf 119307817394325) (lf 119307817394325)) (lf 3557187619) (lf 8560226109437932765320) (lf 61030076801067)) (node (node (lf 14966579351) (lf 14362402902) (lf 14966579351) (lf 14966579351)) (lf 136902151184553) (lf 5436448841) (lf 132507192090831))) (node (node (node (lf 630829) (lf 17249067199) (lf 630829) (lf 630829)) (node (lf 97318121808009) (lf 117660227125306) (lf 97318121808009) (lf 97318121808009)) (lf 8523341883) (lf 14899962058)) (node (node (lf 83418980732527781374738436) (lf 3178789) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 11953832472922519257092) (lf 15906709701)) (node (node (lf 102815008792731) (lf 1089553) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447589) (lf 129206509461699) (lf 1941613)) (node (node (lf 725166411895472272) (lf 11275477032) (lf 725166411895472272) (lf 725166411895472272)) (lf 270248416591036442) (lf 6107619411) (lf 62129722695761)))) (node (node (node (node (lf 548883) (lf 9445818464107210014896) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 16644186232) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977645) (lf 52232641470535)) (node (node (lf 1302673) (lf 1157564758855909568) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 131954818023496) (lf 58827831861283) (lf 58827831861283)) (lf 35738356260913) (lf 68725718556749)) (node (node (lf 5838675991) (lf 3309887) (lf 5838675991) (lf 5838675991)) (lf 35737416622125) (lf 98530627489893313900199942) (lf 8121098345)) (node (node (lf 4093878293) (lf 15704342533) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 15906513101) (lf 139104127639725))) (node (node (node (lf 303109) (lf 17249018041) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 138548666662936) (lf 2751782947) (lf 2751782947)) (lf 139100906021045) (lf 136903762043093)) (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 139652339056726) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728433) (lf 69825364451407)) (node (node (lf 31338296188951) (lf 3211601) (lf 31338296188951) (lf 31338296188951)) (lf 132503030849705) (lf 468418346611163144) (lf 136905372803273)) (node (node (lf 4228112411) (lf 11275395112) (lf 4228112411) (lf 4228112411)) (lf 66524279119897) (lf 16040730831) (lf 7584210991))) (node (node (node (lf 40134926082057) (lf 140754468831420) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 109963242962996) (lf 26940786663433) (lf 26940786663433)) (lf 1564735) (lf 52233044189259)) (node (node (lf 10403111059) (lf 3162391) (lf 10403111059) (lf 10403111059)) (lf 15906218155) (lf 5033746499) (lf 6376005665)) (node (node (lf 7969822190145161576596) (lf 3244399) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 417811) (lf 1663051) (lf 495455339819909162)) (node (node (lf 2214846493) (lf 15704580202) (lf 2214846493) (lf 2214846493)) (lf 1116998273120764056) (lf 101553901283135817486237712) (lf 140203773485263))) (node (node (node (lf 1679505) (lf 17114718399) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 136351925076026) (lf 128105521225897) (lf 128105521225897)) (lf 8523341855) (lf 14698496154)) (node (node (lf 117108257235091) (lf 3162411) (lf 117108257235091) (lf 117108257235091)) (lf 4228243495) (lf 13758931139) (lf 15839592644)) (node (node (lf 120409073885339) (lf 11274616837) (lf 120409073885339) (lf 120409073885339)) (lf 103366442524820) (lf 1053955576194228418) (lf 68726792478797)) (node (node (lf 2617548835) (lf 12483436602) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 6107586579) (lf 508967238012370992)))) (node (node (node (node (lf 1335429) (lf 9445818463007429755056) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 17046839422) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311901) (lf 51682885648454)) (node (node (lf 1433735) (lf 3195139) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 117661971955796) (lf 129204361732267) (lf 129204361732267)) (lf 292768064666533936) (lf 6376087639)) (node (node (lf 84023517438318590189256710) (lf 3227973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416605737) (lf 118211393151171) (lf 8121032745)) (node (node (lf 10537361557) (lf 16643981317) (lf 10537361557) (lf 10537361557)) (lf 8120639541) (lf 5436465227) (lf 139104396091597))) (node (node (node (lf 1351813) (lf 141303956185273) (lf 1351813) (lf 1351813)) (node (lf 335911) (lf 105564391079976) (lf 335911) (lf 335911)) (lf 106115557138589) (lf 136903762043033)) (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 138553095848026) (lf 4094009387) (lf 4094009387)) (lf 141300197630113) (lf 105785658223678075989245982)) (node (node (lf 252215324504653832) (lf 3227987) (lf 252215324504653832) (lf 252215324504653832)) (lf 132504104607917) (lf 119311039013061) (lf 1117024664621220008)) (node (node (lf 6375858207) (lf 12483354682) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 14966972615) (lf 7449960527))) (node (node (node (lf 110512261243017) (lf 69826438225983) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750325284) (lf 128654940913716) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823350956091) (lf 52232909905947)) (node (node (lf 46730922074131) (lf 3162395) (lf 46730922074131) (lf 46730922074131)) (lf 12684992677) (lf 13356277955) (lf 51683221176352)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 12175328513094859710530) (lf 131407546245291)) (node (node (lf 35736342732825) (lf 16644104312) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399027) (lf 941365585509941392) (lf 1080995317913600174))) (node (node (node (lf 1417373) (lf 141304359002353) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 116561118134336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117051) (lf 8389369947)) (node (node (lf 99516339658901) (lf 3309867) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 14295834821) (lf 15839297700)) (node (node (lf 120409073868947) (lf 12482723845) (lf 120409073868947) (lf 120409073868947)) (lf 4228325415) (lf 6241755211) (lf 13429788193594314407980)) (node (node (lf 3422871587) (lf 13422960712) (lf 3422871587) (lf 3422871587)) (lf 103366643761306) (lf 51132995624981) (lf 141303419363561)))) (node (node (node (node (lf 1597575) (lf 6577340466) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 105563317338136) (lf 11611185315) (lf 11611185315)) (lf 95509714830349899919622172) (lf 14967054551)) (node (node (lf 1695919) (lf 3326211) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 136353669906516) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421881) (lf 6376054863)) (node (node (lf 118208171532435) (lf 3227975) (lf 118208171532435) (lf 118208171532435)) (lf 91880723694654925561987088) (lf 963883583311200390) (lf 62129453998121)) (node (node (lf 12684861589) (lf 17046683653) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 5302214727) (lf 9298240007368015970476))) (node (node (node (lf 188423) (lf 8389492828) (lf 188423) (lf 188423)) (node (lf 385063) (lf 119858042454056) (lf 385063) (lf 385063)) (lf 139100905971885) (lf 136903761928345)) (node (node (lf 1812127763) (lf 3260687) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 138554169589866) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 140202699612367)) (node (node (lf 88520954929289) (lf 3211615) (lf 88520954929289) (lf 88520954929289)) (lf 8855301943827497320592) (lf 128106595131529) (lf 59930565173323)) (node (node (lf 10671579287) (lf 13422878792) (lf 10671579287) (lf 10671579287)) (lf 101716973658265) (lf 1712209) (lf 8523735119))) (node (node (node (lf 237585) (lf 69826371108926) (lf 237585) (lf 237585)) (node (lf 128104447402149) (lf 139650057355316) (lf 128104447402149) (lf 128104447402149)) (lf 69823350956079) (lf 423388948615217178)) (node (node (lf 46731190542357) (lf 3178785) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 1613893) (lf 811075)) (node (node (lf 50031738707987) (lf 1089543) (lf 50031738707987) (lf 50031738707987)) (lf 270246767524986900) (lf 120410282221763) (lf 130857723322538)) (node (node (lf 87045020344130017658339344) (lf 17046757502) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638576115739) (lf 5839167571) (lf 62129856946281))) (node (node (node (lf 253969) (lf 141304358904001) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 131954281152576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866527) (lf 51133398294557)) (node (node (lf 6641530511650192507012) (lf 3309873) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 47833655337027) (lf 6644359207)) (node (node (lf 1286173) (lf 13422362629) (lf 1286173) (lf 1286173)) (lf 3422871575) (lf 7315529805) (lf 16175177963)) (node (node (lf 11208532131) (lf 14362484822) (lf 11208532131) (lf 11208532131)) (lf 35738222026797) (lf 414377900465750036) (lf 132507057856689))))) (node (node (node (node (node (lf 286727) (lf 132506789224625) (lf 286727) (lf 286727)) (node (lf 24741763391523) (lf 16107044881) (lf 24741763391523) (lf 24741763391523)) (lf 68723570860085) (lf 118761551593620)) (node (node (lf 647199) (lf 1157564759124410608) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 117661166649416) (lf 58827831877675) (lf 58827831877675)) (lf 1144019871287591070) (lf 6241820701)) (node (node (lf 47830433718291) (lf 3162431) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 5302181955) (lf 60480119423014)) (node (node (lf 2214830101) (lf 14362386518) (lf 2214830101) (lf 2214830101)) (lf 30789681332246) (lf 13758980293) (lf 15906726093))) (node (node (node (lf 1089541) (lf 2039929) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 128653061865496) (lf 12148121765) (lf 12148121765)) (lf 139101174472891) (lf 14430036119)) (node (node (lf 401425) (lf 3260681) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 131955757547606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744817) (lf 52232909938767)) (node (node (lf 18143619768341) (lf 3260747) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783085) (lf 44535120437257) (lf 16712016073)) (node (node (lf 4228128799) (lf 1187975) (lf 4228128799) (lf 4228128799)) (lf 66524816023605) (lf 14027448523) (lf 62129856929839))) (node (node (node (lf 1368199) (lf 17181941996) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 9298023808194401632412) (lf 1117012018828214424)) (node (node (lf 3025491222364862709779) (lf 3227925) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686315) (lf 138555109113976) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 1144036915261587614)) (node (node (lf 119309428007061) (lf 3195245) (lf 119309428007061) (lf 119309428007061)) (lf 3557187603) (lf 8560262138234951729288) (lf 58830516477995)) (node (node (lf 14966841503) (lf 14630469639) (lf 14966841503) (lf 14966841503)) (lf 136902151184537) (lf 62127843418185) (lf 132507192090799))) (node (node (node (lf 9887797121271134814212) (lf 141304358887647) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 119859250413626) (lf 128104984289445) (lf 128104984289445)) (lf 69823216705583) (lf 122060489179290)) (node (node (lf 83418980840616371454885892) (lf 3195173) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3154468903) (lf 11953868503918561476612) (lf 15906709669)) (node (node (lf 120407194837147) (lf 1187973) (lf 120407194837147) (lf 120407194837147)) (lf 101716973625493) (lf 129207314800843) (lf 68727060930667)) (node (node (lf 864779649745649808) (lf 12080021521) (lf 864779649745649808) (lf 864779649745649808)) (lf 279255615845777434) (lf 5839151171) (lf 508967238281003088)))) (node (node (node (node (lf 548899) (lf 8892402629997261095088) (lf 548899) (lf 548899)) (node (lf 10773096719422698307588) (lf 16912449553) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738221977629) (lf 52232641470487)) (node (node (lf 1433745) (lf 1157563659344281792) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 136352864600136) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356260897) (lf 68725718556701)) (node (node (lf 2080563219) (lf 3350935) (lf 2080563219) (lf 2080563219)) (lf 35737416622121) (lf 113812943986883) (lf 7584161865)) (node (node (lf 6241361941) (lf 15704563818) (lf 6241361941) (lf 6241361941)) (lf 4362543157) (lf 15906480325) (lf 16980517101))) (node (node (node (lf 565253) (lf 16712016089) (lf 565253) (lf 565253)) (node (lf 2751782947) (lf 139648178307096) (lf 2751782947) (lf 2751782947)) (lf 139100906021037) (lf 119311441764505)) (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 128657491050586) (lf 1417261) (lf 1417261)) (lf 141300197728417) (lf 69825364451359)) (node (node (lf 18143619751945) (lf 3342673) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607919) (lf 468418346611146760) (lf 136905372803241)) (node (node (lf 6375596059) (lf 12080021511) (lf 6375596059) (lf 6375596059)) (lf 35737953443865) (lf 13893198023) (lf 69826572574799))) (node (node (node (lf 79790579942186610048679940) (lf 16980476092) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 116560312827956) (lf 57727649128487) (lf 57727649128487)) (lf 4362592315) (lf 51133398278219)) (node (node (lf 84672462880915) (lf 3211543) (lf 84672462880915) (lf 84672462880915)) (lf 11879686309) (lf 5570617411) (lf 6241787937)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840803) (lf 58829979623499) (lf 486447590205374506)) (node (node (lf 35736342749209) (lf 16107044871) (lf 35736342749209) (lf 35736342749209)) (lf 1116994424494424216) (lf 132505178595533) (lf 140203773485231))) (node (node (node (lf 1286277) (lf 17114587327) (lf 1286277) (lf 1286277)) (node (lf 128104984289417) (lf 138550948364346) (lf 128104984289417) (lf 128104984289417)) (lf 96114251527134608856825886) (lf 122060489179290)) (node (node (lf 99516339626131) (lf 3195179) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 14295802051) (lf 15839592612)) (node (node (lf 102815008776339) (lf 11275378728) (lf 102815008776339) (lf 102815008776339)) (lf 101167217803412) (lf 1679437) (lf 68726792478765)) (node (node (lf 2885984291) (lf 12885426193) (lf 2885984291) (lf 2885984291)) (lf 104466222637226) (lf 102157552558725185994768402) (lf 508966138500743216)))) (node (node (node (node (lf 1597573) (lf 811091) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 51682885648406)) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (lf 292768064666533920) (lf 6376087631)) (node (node (lf 87421443301523) (lf 3342661) (lf 87421443301523) (lf 87421443301523)) (lf 62125695672361) (lf 927851487757353094) (lf 7047028777)) (node (node (lf 12684861595) (lf 16644087928) (lf 12684861595) (lf 12684861595)) (lf 4362543145) (lf 5436465223) (lf 139104396091565))) (node (node (node (lf 1613957) (lf 1153058409375531192) (lf 1613957) (lf 1613957)) (node (lf 3154436131) (lf 109962437656616) (lf 3154436131) (lf 3154436131)) (lf 139101174472885) (lf 136903762026697)) (node (node (lf 1812111379) (lf 3162383) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 139652607492186) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 122610245099727)) (node (node (lf 252219172996694024) (lf 3342675) (lf 252219172996694024) (lf 252219172996694024)) (lf 132504104607913) (lf 128107132035269) (lf 1925227)) (node (node (lf 10805829787) (lf 12885426183) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 16040714439) (lf 7449960495))) (node (node (node (lf 6198790635083801870468) (lf 8523726942) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174991453258285064) (lf 131953475846196) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4362592303) (lf 423388948615282762)) (node (node (lf 46731190509587) (lf 3195163) (lf 46731190509587) (lf 46731190509587)) (lf 15906218149) (lf 13624713411) (lf 6308888608)) (node (node (lf 32437673631771) (lf 3219847) (lf 32437673631771) (lf 32437673631771)) (lf 33538930286613) (lf 113813212455107) (lf 130307900137643)) (node (node (lf 2214830105) (lf 16912449543) (lf 2214830105) (lf 2214830105)) (lf 34638710399019) (lf 1080978823360118928) (lf 1144046262788145326))) (node (node (node (lf 1679517) (lf 141304359002305) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 117660629778496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117039) (lf 6241869853)) (node (node (lf 117108525703317) (lf 3178801) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 14295867589) (lf 7449944103)) (node (node (lf 837756402579759250) (lf 12483338298) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228325399) (lf 7315497035) (lf 13429734148749316948012)) (node (node (lf 6644097059) (lf 14227767313) (lf 6644097059) (lf 6644097059)) (lf 104466155389082) (lf 50583239802948) (lf 132507192074417)))) (node (node (node (node (lf 1335443) (lf 2089209) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 109961363914776) (lf 12148056227) (lf 12148056227)) (lf 95509714816837451367415836) (lf 14564384967)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 138552693194836) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744829) (lf 8523604055)) (node (node (lf 711652314142883974) (lf 3342663) (lf 711652314142883974) (lf 711652314142883974)) (lf 91882494582086001678942224) (lf 1646665) (lf 66527500509225)) (node (node (lf 846764701413228692) (lf 17046741118) (lf 846764701413228692) (lf 846764701413228692)) (lf 8120639529) (lf 6375989323) (lf 1957999))) (node (node (node (lf 319495) (lf 8389492796) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 128654135607336) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971869) (lf 1117012018962530504)) (node (node (lf 3422740499) (lf 3293455) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 139653681234026) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 140202699612319)) (node (node (lf 119307280507017) (lf 3277151) (lf 119307280507017) (lf 119307280507017)) (lf 8855301943827363070096) (lf 128107668971721) (lf 59930565173291)) (node (node (lf 12819095707) (lf 14227767303) (lf 12819095707) (lf 12819095707)) (lf 136901614280873) (lf 5436465229) (lf 8523735087))) (node (node (node (lf 237573) (lf 69826371108926) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 105565599039546) (lf 128104984289447) (lf 128104984289447)) (lf 69823350956063) (lf 414381199000682522)) (node (node (lf 46732801155093) (lf 3211553) (lf 46732801155093) (lf 46732801155093)) (lf 3288719403) (lf 46734143692867) (lf 811043)) (node (node (lf 10404224882845128286226) (lf 1106053) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 252230719546621972) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 106113677910173) (lf 10200743953) (lf 106113677910173) (lf 106113677910173)) (lf 2287666513556575436826) (lf 6107603027) (lf 62129856946257))) (node (node (node (lf 385041) (lf 141304224751857) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 136352327729216) (lf 1400875) (lf 1400875)) (lf 864796144299262110) (lf 68725718605901)) (node (node (lf 7822122132367603810436) (lf 3178813) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 4899528771) (lf 7449665575)) (node (node (lf 2214830107) (lf 13422862408) (lf 2214830107) (lf 2214830107)) (lf 4228177943) (lf 6241755205) (lf 139104396091627)) (node (node (lf 11476967587) (lf 14630469649) (lf 11476967587) (lf 11476967587)) (lf 35738222026781) (lf 50583239688212) (lf 141303419347153))))))
set_option maxRecDepth 524288 in
private def p2466176 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x310e26e860898831d944274c3f846a1c1261ec5e10bc62bda61dc9a312c6028406a80dd15ed30e61a4881c986f116c1c1489592ae225261ac1d916072c0c0454c33821a1862618c2bf0572126a617c10d070d30b62e587e698570d041c24c298ea21d2c2bb8552984f1ecc5f14c2583a6116424c4c2381b60d72610c0df1711306e60d8a14983f076c36b4c1d8a0a306e41189fc98330fec24b4c17885a212a60ac3a706860fec1ad4c138d2619a2608c8ab00cd303e3b3883c981b11d425e4c0b8bba302606f85f895c32b844564afb889a0fba449c89315f5301e2828614980b10444204c0381be0d72490c287051a196c32b815902ba15442a78af690bb115442e444592aa2482221c44500ea110a3cbc8830f2d2dae21d8b6a980316342c586ec97ff1e644234bfd908e1e643cd8bfc8f2f211c3cb879517fb01ec21d884a97f70ea45fcc04d02712fde556862d15412fd62d985a710252fce21b836c97e31a4c42d4bef866e12e25f6c7650dd92fae34a86d297d308ac1c14be788ca2e825f2c02f00521c4c5a44be388b621625f0c7a910bd2f7e4c08bdd971e26125edc69f17af116c42d4bc981f218125e2c8bd129e242a000c10d00012e9e1158706972f089439286ee97071b6c386812d8a0a1c02000c001025a26541d68b7e96ef089439288c18efa1bba001c599174d0006096899512e2000446089790742261401580291046267409c800317362662001c1cb025a26541d0800312da25e45c1885910b61ea44c88b7707f21b2c4204b77876e2dda5c1c02d005211341bf846512ea108425e84bb06160edc5cb493b92aa24ea000c12d132a2614081802f00562f5c4bc8001133221dc441899d13221ea43868b6306fe1c0c383885716f2205c27d869312fa17ec314862b130100060008b8296f300bc014871917892dc6017802b1791225e210836a800708d45bc4001805200ac0968995074204e44bc810912e20004001837f08ca2de44ba896d00c3108402fc3b716c1000e030805f0006216442d8b710f7e1ecc45b88b91126225c47f88ef05221b2c420841b06920f9a5ecc3b7066e12da5ebc12d132a23061d0802b0052076c09c489f8116227c460412d821a04b25eac7e30dad2f4e20383e297a3172c36b4bcf8bca1a5432d4bcd903617ea5e5c4d50a2d2f2634285fe978f1ef442b4bc58b9614ba5e1c6930dad2f06216884e977f109c4254bbd8f2201ea5ddc6a310bd0006086800097731d9441f4bb789ea1bb25dac79510292d5e3ca8b5697672e3c4c04b81805a00ac5c04bb18606027a000c00113092ebe35186d7174f166c42b4b578f2e01ea000c001174e0e845ab4bad87f20fc25d5c7b30e112ea6278860291ab255446a4ba7805600a409c4ba5838e121a5d1c85b0b4a216246bc95711ad0006086800097431a7c42d4b9f8d3e2e763d48856973710dc4254b998f5e215a5cbc25312d92e5621683f0972713dc3048b9186d21bd25c7c02f00562e225c6c2250e561bba5c5c6db0e052e262ee85fa970f10044204b858d6e159c3374b6d8f3601ea096c821130900060008985025a2e144bc844d02aa00b4015837b10462674232897515d22db25c2c45b1707208c4ce4b41805e00ac5a04b8186860d7a5bfc02d00562df61a0835e96bf11d45744001930a2d7c09681ab00012dee34c885a96f31c54016802904ad000602f8001104626741c1834902be235c44b88b916e325844ac885b10b216945b84b77866e13025bac3b706d52d7e0868b5e96e722e45b8c7bf01152dbe1e2833704f52db61af897096d710e403d4b69805a00ac1af4b5f846a04b41be837f130a25b4016802b16be208c4ce8b63132221643d9898d0efa1bbc1af822512e12d9e27a860296bf208c4ce8b6316bd2d961db822504e92d8e3d4885896c308941b54b5f8e4a26425aec4f50de52d6e33a884096b3140c3804b57904226525aac877108d2d4e27a854a96a31e144244b4f8f1e211a5a6c50b0c2a16943804b4b917624764a9891c969314142954b478f6621625a2c5e50d4e2d0e28586149683177c2fd4b3f886e1302479c8db129e23ca59ec343080e0d6a59dc7710ee6019a59cc4f70c020dc421a843300f52cde2ef881c966b1bcc377858f0f2601ea599c6f30dde163c27c4b3185461d8a597c16d02ea05cc5978025052e0a7403d8559013d2cbe0b681730aba158c03d8293013d2cb62c482cd00f52cae11a8702965316244234b2782260444592c23b047a2b8e57180109647224c08988b701152c861f6866e963f03442fc4b1d82ca0fc258dc2050de92c66068835e962f05d43344b15821a0e12589c23507052c464308848961f11f41f84b0d8dea1bb43948228961711ec1fb4b0988622bba583c75d0ec60b642c4807a960b1f3c3ae4b0391722c060338aff912e22b257ec7a10e052bee448801095f315a43b04af78022019c448895511552bce57988b695eb13ec26d4af392aa24aa578c2cd07dd2bbe3c6878b00f52bb62b38aeb8d7a1992574c42107e12b9e232885895cb104441f450f8a1e158c26d4ae3811622544ab88b895c3225c56fc8b901152b7626b875a95b703e43034ad989ea2b5e11286f295ab1c3452b4ad195a22b3a569c70d15352b46568839f0736089451a4ad1871a0dac567c3950736292a566c033019606540bb808d00f5) (ReplayFast.packedGroup 6 0xb241f74dab895a34f46de81229b332a5412389f7130226fc4fc89831b321cac6ca8821149e2a741a083951b8e208c5508dd1097212ec185833706622a6c3d487e90fda1d942de8dab144237144248a9e9b8b0e543d48dd506822164236846b1b89375611d86df0e0536ae395863300aa078c6d5854a9ba327e44c183f9084e1094211835b1baa2a7a6e3c8211b8e0c2c19b84ad1536208c55087a90fd21d9442788869b8f1cac6ca8a4f0682208454e83951ba227e44c18dd71b8e2a6c6dd83f9084a108c1ad8bbd00f608146ecc4f30de1371e41089f91b8e1f6c4434dd78e56208454e8d95149e0e541a089f9130621dc54f8dbb07f21094211835b1bab01ec10284f3107e1d943784dd38f561eb45e2c08b178a11ba6e8c63300aa053c0a880d1096a0d7c102827c9b9f0fe4213842508462a7c03d85d3107e1d9440a4dcd9b5a0fc26e5cdb71b9315843324af395e6022a6e3c4271b75370e15183ee9b770fc46d684b69b6f1a4c42b4d99952a091c4e089f7130226fc4fc898302061cac6ca8a4f0682208c5508821153a36ec1ca8385070e11b4235822b047636645108db7153e370c1858dc5066e2a6a6e2c7a90fd21fb43b98003011622e44ab88ad11ce2cec10780db06bd370e25c82751b830fe46dfc20506b53666395811b0c66015408c827b04f20cac10c809f004a144c6cc4dbb8e5636545278341020636ec5108393070e08ac6da89c11a7a047c6dec1bd07e136ee6ca8a4f0e5618cc02a8821153a0e541a08387045609ec13c84b5040a2c640a94db989d61bb26dac3f9095a36d26dbc427097634f40dc811e9b6b0d6c10282749b672cbc3324db190462a526d7c821152936b60db819303c936ae279807a9b53072c36b4da78a0a367a6d2c19307e1367e6cf87009b470fe441f4da18bca2a5a6cfc8170c3136764fc8983097e12dc44183f9084a108c54f883f00f61d942e9880e9b372ef440a4d9989d6151a6cbca4f1b2b089444b4d9382d20fc26c8c4f30dd9363e1fb83ef032e2c1a6c6c38d072a293c6c5c421096d36261608b00977b1e4c5de491992aa24626c3c34908ca0f8a6c2c84b090719a433282d9032e2ca403d4481890602642404d838a0a186a6c0c10d0c3535fe345884103121b4a359c46d0d66216a6bec301054d35ee34e86d70b2e18526bcc07700f211026bbc5cb0f421c3c6bac7670fcd35ce1b7836b033a03fa6b8c6db103935be534840114f52cce59980370de535b62c685d49ad70d246b4c44f0705359e10c86ee9763011c5d84d65806600dc3034d638c5a18126b0c9d5013d357e40f8823155135764aa88b69ab7135c2b64d59806606745ab4d57806600dc3044d558f3e2caa6a9c34306b532c643b8cb09aa31e7c6354d4f86361fba674c0b1015613ec2828ce89a9b08d43834d4b8f523412693c6371a4d33962268ce49a931b6c3d98b2a9a7f089437a4141889a02bc056846508b627b44f88427096e050469f4d47844a09ca6a2c0df0bfd350e3cf875c9a83113442c4d3f811a269c08f8d3d819a0fc269dc7a1140934e60ed86d89a6f208c50a4d35816202ac4d380910a92152c274851c9a6714146374d31816202bc3cf88110efe1ecc5024c5b815e02b462d4d2f97b627c2659c79f196534b611a8d2b809a095a694c79f10b1349e3938b529a4b1a645eb4d238bca301a690c5e50d2a18525a9c0b101562d4a68fc699197134763d48d0a9a371c3c0964d19991e282268bc70f1a2b14142e585289a271a5465c4d118e462eda687c78f016202bc43f8d0d8e422052685c69910ad342622a88589a0f11345b14d05903e285259fc0af015a0eec59f4d0386fe1c1a680c385164e0e0a658c395196227a245dc8bb011533fe3cf8cd7025933f60868cfb8a0a186267cc5e50d2a301a67bc78f18f133d62f28695192d33ce39289e499e3179430b4cef8206185a676c5e50d2a185a675c08d134e03e4079811e99d3150c4fa4ce7844a0f42672c1030709338e05680ab078218ec6654ce18bca325a66fc7650ddd3376203884099b721ac3ad4cd9846a0e1a66bc7c319ab1b6c5024cd3973a2822668c8190e05333e3eb875a999b18bc665c0f902a533263d08cc78db61c02662c34106b5330e07983709983123c3694cbf879603e41e84cbd8f3e215a5a5c50d1696022a65dc0df06bd32e62e586d0996f20845064cb5889a216a659c7a30eb62812658c0af015a0e341cd8b3f13e132be1fd83e2995b051c0a080ce995708d44f24ca98bba301a653c5dd192d32960688c849947076c3694ca187f2210264fca15046a30da64ec2350636096264dc81f141932662ee8616992f043430b4c9586361fa2649c79f101d32462ee85f6991f1e8c42b4c8d89f61512645c4dd0bf5322634f8c7a990f0fe44274c858bba17e2641c0670aa611144554c81869231fe2ee881c98fb1a6463dc7b310ad31e643a884898ef31c450a4c7588aa31ce0ed849698e321d44234c6f904227f2636c7b30e0131ae34f885698d31774633c6850bf1319605780ad011e023425f881f0911318e0868c6186920e1262fc5cb0fdd3176282870498b7113423284bd084e27b262cc7b30e05315e3cf870298ab113c1c182490929314e07c837098a3179c4494c4f8d261992626c44f0709312e1a8881c98931a1441e4c478d261b4a622c88310a1)) (q (ReplayFast.packedGroup 6 0x1b4429488550dfe0e0a455ce0513ee26044df8e151156255445b8d9510b2215c23586a3011536564c089f71c2a22ac4aa88b7068238144df8e130f7a022a489c6b3153a2f1454d887d1542220c54f8e05066e27dc4c089bf1226216442b846b0d46022c45c8957115a36545278341072a386470a8e1f1082105c03383f90afa12dc0e586d89c3f1a2441d80671c3b0b041ad49138d662a745e28a9b10fa2a844418a9f04c62a147028337091627dc4c089bf1b2a293c1a083951c26386409481cb096e0fe441f884106ba0d6c34486cf0582019c45588b112aa253c45b88e1011607742d1812f0a5904a61a083951c261e7c702824713ee26044df8baf011622e445b895712aa22b448988a11c2a1d94392880f0b7a1b5c36c88550d1220ec70d838506ba04a40274e1b8a5a14bc26284e69c331a2c70bc4191081385641f883d0832105c34480669c270bc417783829c0b11b469ec6a510b52b865708b3a978b2f143598263150a34f42548e049c23036c20c835c9c0b214c3ed8e05110d383e2358b02978b098c5428d3d078628841db8a4f06820e3424583d313ee26fc55085cb10462a540868385070e0bb470786a10d3a2f12707c6d70c3607442808bc49c1b0d041ca8e0b883238044204e098f522a82703cdbf0de138060c7835c9bff325c40d83869a7b34f45508263150a381c69e86b30fb637fa69ecd3d04c62a144e089f9130621dc54f88230b962a546f885051aee14b42948a99009613746c782a10546091413d830b17da317a69ec263150a34f45508e011c0f2a7c2138e058b961ea462087e69c0727044fc89830dae1a4c34c8a970cca19a45978d8e9c031f6c3598d3d1bff20e444348b380ce25044594d3d8d662a741318a85138227e44c18877153e172c4118a950c7e37c42828d771b2a14a42968a99149e13740258d8f06820e5415082a3048a34f4185826718be37f63b286f49a7b09cc102835b06be0fe40688d3d029e36ea6f8c9f7130226fc3cf85050e0e1c046cf88170dba185434e8b269bcf1d9c41f4dc18cea2a5a359c9f913060f144108dc10e52207c55086b315360cdc25c8425084601ec19b8a951aa23726406858d10251ace4fb881f1542208454a898313f20f146e08bbf153e1ea439488570d6226fc42c846b0d66022c45b895511ee22e44ab88ad0d522a5c349848b048e26046ca8a4f1bce1d943b38b3b0dde2a640be82231b9201ea6f3c7e9107e105c18e4dd189ba14a26e7c1bb097d37064108de7152912c61a0810d07260e1a132c103070d098e13283c30962098c54d83370e6227e46e78db284c73704132838d07860edc52784b1068227e46e8872b1b660c2c1318df09b9f27e44c18dce9ba31cac6e84dc1848e122c28f8265071a0f0c51083b7149e12c46e08aa10f3e1ecc3d48a9915360cdc3988dfb8efa20326e0c34107a627dc4c089bf10a636ac6d8810d070e0e141768dd51b3e142c2848dc1034e2f126e0c1370266014c06988a3112b22540084db39b9a12f26d5c79f10e2208c3498a95021a0e1c37f861a896309941db8a4f06820f141e18a21071a0f4c258810d070e0e146d98aa11b5631aa6d9c265071a0f141db8a4f06820f0c51084b1021a0e141c384a907a627044fb8981137e27e44c18dab10c60fc41f781551b3e14242858dc10bca36ca6e0c10d0682185c3508b2501a6031a258c72b04ca12a425889c113f2260c54a8dc110460fc41f78dfb154136ce6d98a969bf7342c54b8b2f1bef313c42b4de18cea303a6e0c82315421ea454d879f138227e44c187b315321df458ec75d0536203c15085d30ba201ec58e809e9b57182c412848b13ee26fc429887d1bc22a6a57fc31d00ce2bfc47c491592a624526ccc2e305c20e0a132c9f913061cac6ca8a4f0682370451083931bee0cc413283f9084a0d6c03d820509e61bca132cd991b8228840868d95149e0e4c1a082650e5637dc1988337153637ec54e838704560cac4fc898309760fc41f781cb032636ac03d827909e608643768787054d37ee40f8b9f154137de6e0872b04ca27e44c184b9097e1094211807b09e61bb43798dad03ca1e1c10c83f701320a9a6e0cd95149e0d04395826513f2260c02a8db5153a0e546e0832b066237dc03d84f30dda1bcc3c3820504320a9c1ad8df987f20fba6fbc42503c612ea6fac0d106b9370625c8dc104f937ce4968de992ae244a6f1cdcd097521364268a9e9b6b1ccc5dcc63d106d2136213884c84cb366430583d313062ee46f48a9d1b6a12d425683f11b2a293c1a083951bde37b4510810d070a0e1c412872b066e2a6c185860b091627dc4df88530c86378c6f082651be3337c3f44def819606540804ded80aa05226dacd991bd22a745dc89f913061cac6ca8a4f06820e546f68a21021a0e1c115827b1b6a36ac0e584b69bdb1cac02a827d04f6081410c822306be0d6c06883f902920fbc0f182fd054e01ec3c38d909bd7109c4434de99b32379e40f88851bcb2a845cf8a9a9bc737843f68d9f0b7a13ec2a44de19ba61bfc0da861a9bbf08041f74ddd854e0fba6edc0550c7a05426ebc675107937160868a209b57012c02a8a21021a0e8409b4bb99b32182c4e08dab0e5627044fc89831b8a2a7c69e83f9084a108c03d84f317721bb26e3cda3096d37162138d3d896e34f40dc81229b7b) (ReplayFast.packedGroup 6 0x3f207fc03301fd04060198100867702bc19d4339815e0ce219fc0af067d07a605681e880af010c02b4059808601620f2c0ad03c9047e022811e824301140904243808e090a091c045024513e601b84f8867b02bc19e41e7815a079a120c047048109160238244845300d41144dad815a36b26e6c0331bdd356e2c38d5a9b771b7436f88918022083c448895511c93676163833c9b37076c1d284969b2f01e42254d9391062efa45bc05502a104a60948475154227044fc847108e6027c22688590f3e1ecc45b8a989b1b1e8c42c4bc58ace19925c2c69f10bd22de2268ba110b62a5434c88b6965f16e42d58812963b20342d68814916f2a5c2b38b8507da1d8a455c5670b7514e61c98b14825314e454281290e1627e44c1870f0e262a6c54e8337078a221425c8425084601ec5de8c011029213623588588fe705b433447dd80aa054a29cc1290e1627e44c185390fba1094211807b0fe62a7456983370ba6366a3f9c70b116e2a6c19b85d30f2220523eec539025227e43ee8a9d15a60cdc5e247dd878a213425c45398a7204a438589f913062c7454e8ad30fe622ac3ee83f9084210942118a4f00f60d042798e068fbb04a458e8a9d0a722b4c3f9870b138227e44c187dc9173088c13e47dd8dda1bbc45c84f3044601ea29cc5390fba2a14094870b13f2260c387871315362a7419b880d078a2ef421284b88fbb1f7419b8b2e8fbb1f7421189f91306109403d853902521c2c6e48b2f953604a45698a9d116f207c4108aa1173e2a523eec5390fba213619b812913f22b4c54e83c51b6a378a3eec5390fba04a425c83c5153a12f43858ad3101a1df454c86db1b7514e629c8337153622dc55087dd02522b4c4268a9c91731bb437784eb0432364c012453982522c7454e8539115b1c4c54248ab871a0e546cb453982521c2c4fc89830a72109c21284a9095e108c03d8d9d153e0fe43858a9b1be2379c54c453991562a8458e8a9d0fba04a44e089f7130226fc4fc898315a6220c54f8539071a0edc52783411c32216442b8e0508d61a8c34c808b152e22e44ab88ad1c2a387c3b28841082e019c3b68a9907de1d6c59783f08a7304a425b8ad30fba1c2c4e089f91306363454c86db1b76203c2e985389b7727e44c18765177a064c1f9827f0e9514e625b880f0a72088c6dd807a8a7309f429c86f09b1b1df41f7875b101e0a8414d85a70ba6027c0ef807a915721f44554b1d90f62a843ee884d904231ac54a47dd82521f7419b8a9b1b1a2132489c19309751f7609489130f3e1c2c58e842513f2260c211807b1b922a6c3ee8e029b1b207c7044b1d922612e41e184bd13f23732489c79f02521c2c4fc898312262a6c19b8885153a2c741fc8421084a12bc2118a4f1b1a01ec1a08bbd101e162c7034e239c321ee404588b912ae22b47118e14963b04a44898a9b110a2a743898b1c9c471dbc3b68066963b2a144898a9b10fa2a8458e8e0f8f662a6258ec9131536220c54f83370f3e04a438589c113f2260c58e8765167620f433a8a9702da0fc26ddc1e31b75380e1fc8427107e2a7a6f8c7870eb6161c37649139c1222de3ed88ab825221ec426cad315391ace0e083f084c7179454a4129916e37c44268a9b066e1acc54e8263150a04a41e18a21076e293c1c688ab122537c65df8a9e96771e043c1807a909b098c542812907860edc527838d116e091c4268b3a9b671d943f44dab85760ae41ad4d5d85360fba426c7a9122504a63598a9d122622dc1318a8513ee26044df89f91306213454d8337097212fc1fc8421084e109421181cb149e2a7c03d8341072a04a41ad883f0ade0b047028e1910b22ebc7074ae19aba022a426c6b3153a098c5428913116e27dc4c089bf0b9636ac5278341072a21343f387ed0616366425c84bf084e072c54f86d70d462b82426c263150a172c6d58a4f122622dc4fb8981137e1e7c3d887af0f462a646d9830b0fde1d944268ae19c0a38645704db3897e072c7014dab922622dc4e089f91306108425c84bb06160cac19887ed0fde2ba43cf87a30eca06dc0c98a99013e01ec2ad875a978b12e41e18db297870b341534913954222dc1318a8512260e341e183b71442293c1a08dab10462a540868da696770d04510848b13ee26042e587e70fda1d9415e8d99063a23e44ab88ad109a384459d4913916e098c5428913084e2a7c5e18765178a2a6c19b84bf0396208c54a8df10f3e1f0c54c8cc78a0a331a6f8c87110221a4c2de86d6978b098c54286b3153a22dc4898427153e2f0c3b28bc5149e0d041ca83f906b6081421189f91306109403d88230ece2a5454c8df10eb6161c37a4bc384c62a1445b8bc315360cdc6d184b89c431f0c3c08d958ac21d6a5e1c5cb18be1f9c185879f097e21c40e58bc2978b22dc1318a850842244e25c84bb06160cdc0e58a9b0b961fb436b879f0d2621c245bc6b3153a098c5428bc515360cdc43e888315422a7c489838d07860edc5108a4f115722ac70c83411c0a091c4fb8981137e22dc42c885708d61a8c04588b912ae22b44738e1f1082105c033857d0b021b64297812b025e0e1c1af81ed041d22de1a08e05153604a445b86a30b36168c368852d107604bc1ae48b78682384c3cf87651c322a6c4fb8981137e022c45c8957115a387c4208725082e203c03385bd0b02))) (q (q (ReplayFast.packedGroup 6 0x29741d58a131db63b645624edb87561c5436d8cb90b961e8433987ed0e060c5c76f4ed986861e3c37782051db20d6a764cac9148e0eac1a18ec90c563b6a764cac9148e28544cf873515263b243cb8a829d930d0c1d58a1313b626747648a2f0c5e3b6a783c1d90da53c160e88f0395c22442780c62f0c053bfe1028c149dfb13d477dc62b0c053be63398ef78b8a1b4277ac1cb09793bce10286ee9de308143784eef8de61bb416b82289ddb1e3c4054eeb98021752774c31b09293b6e76d86049dcf100c772c20d06b53b8e4108e769dc30c6c4da4edf807e0d0c5b4822f049222646a98405115d3b7655c85cb15153b6e30180d10dca0d7476cc3f910a13b5e2ee8d709dab16f43684ead8bba3ab2769ca99191e2a6a768c671181239ca465c4e501c6232c48b4ecf8bca35c2766c6710bf139de7338e771c5e2b2a73bce77155a2adc52e83430bca3b2c6b88abe9d971e144234ec983b60fec6cd89b50da61b5c2288453062a19dc33985c116053b1e1a48d709d8b115442d4ec388ca2c4a760c31b0746125275fc3c7106d3af61c88b129d7711941c24eb99186039275bc7210ddd3ab6756881c9d6b13d45494eb38e363ac618d8c5e9d5f13bc26d4ead90ae205c37c86149d571ecc5574ea986221fb2753c46908ce2c0a752c5e510393a8e1fc835a9d43049c3694e9f9c5e2ada74ec45517413a6e0ae8af69d332e845654e97918e22ba74ac5cb0a593a4e05480a50dad2806500801d0032006c49b4e9189ca004448b4e8989a217e42fb80d90a4215e47444e8f86862072746c1a5017a05fc0af4e8b908e212c21d8aee9d1313944888e878dbe224a742c5210da13a0e46888ba9d03077473fc89d11c1249e0ee8555124e238273ec69514c939ee529869514a139e654b8695152939de7338e2e9ceb19c46424e738bbe19c436886d3000622c447081dd02fe196a738c3f91aa539be3698baf0d062c0a736ce6d07620e9c5184e6d946a0eac5254e6b873e0e545184e679cce39a634c869f1545399e5568695156d39961a483829cc719d45594e618b5616d42a44e5f8546363a72ec5c90b862c0a72dca6914f6396622783e29caf14d429d880e9cab03ec21a836c9ca738bc5564e5187420e7c50b4e4f876a013412d4e4d8cea2ada725c1bb03c939265de807b09ee1bd2723c301060a080a722ca6d1c5e2b22721cb3b0eb5390604e85b10ec626e41524e3f8b6a16c426d4e3d945235dc50f4e3b838a048262cc6db18b138c67178e309c732afc5628e378f421d2271ac1c102ed38ce048808d0d8d38c65eb8a5e9c5f119442d4e2d8b721f5c715c0990d8d38a601a803306dd389e04b80930d8d38963fa87fb0eb5387e0e2812280b702ac02d4e15845a0e1a704c0f70c09381e00f82fd054a01ac00c4e03821a28926cec33b05a62776163875c93b319d449b49d5903a1c14308c611070d27463ae89cd8dea26c60ff89b09393069457049c5889e0e5c24a49c189de26f62b484da93731d6c1668762936b076c1d7849a93630b2411449ad8692113c1cb8b1293532b7427b856b0eb500964c98024934f261c4d849a5930626b24cdc97b1351262e4cd89a692cf265c4d2495b933e256a4abc98f12ad25564bf895492a725cc4a9494f92d6253a4a3c96f128d25064bb8940926f262c49b409f92ce027a49ac967126924ce4b28932808700c4021403992ba00e2487c027121d257e17a8d9c80b700c402d40578062015a02cc03100b101460518050809f028c02740538146014a028c03b00a1013e01d804e80a700ec029409f92be027a00ec01d013d006e00d809e8033006404f402593a200924d8c9c5004926b64e08024935326e401249a793b200924d2c9d50049256e4ee802492af27340124955937a00924a9c9b10049253e4d48024928f26b40124941936a009249bc9c9004924d64d38024926726940124095812a0092049c093004901260248024808f011c01240438086009201cc0390049243e4ad8024812f025c0124045808a0092033c90f00cd0046487801091c7243c47148a9921e22a2465c90f1195022e4a0808a9163253c458489d929e227244dc94f1135249e4a7892691f7253c47d48a7929e229a45ac953116922664a9889891d3254c47448d192a62342463c953118d22964a988a48bdf255c2f7493192ae251a491c957124523be4ab88ee91cf255c47348c592ae231245fc955117d241e4aa890691db255447648cd92aa23322f7c9330bdd22fe49885ee917b24dc2f748b5926a17ba045c8bf011522c645e808a80cf22d403348af915e019a44ec8b100cd004644e80109137226c00848999132004259cc0371671374e3d48dd2964f00f45934b25807e2c926ddc02d1b752e0e3d08b8297571b6c5d54db5879236d26edc3c91bb537be1ca8b7e822b00f408a4321814e0c8218fc0a7063d0c8e053832283bb02940ee40e580560392073c02b01cd0c76053831c842300b41084213805a084a107c02d041d1436020850c89cb00bc27244e7805e139a028c02900a1013e014804e8b9b02a42e640538052014a071c02b01c5378e1dd88969b3b02bc6ce4b3f91022cfa6b6c0b11ad92f2e0248bca8bb302c42ec451d8092147228cc0490a31146e024851a8a2f012428b405b8086016a2edc0b10bb5175605885d48baf02c42eb40fd8066) (ReplayFast.packedGroup 6 0xd0c3248acd0ae20d7c1048f5e9efb08041524f4f948a0e443248a451e9e3c345634f4f941e275c7a78a8108aa3dce5b98c149e9f2664507848b13ae04947a78f5b8ae22b341048b731eb611a423388551cdd34c60048d311ee53dee1fd8d9a9ee7291c7b98f79935a2a0a7bbc5dd15593dd64108aac9ee728544cf8bfc9ee3113c5414f6f91b2236c44c889d0d0613827b6c6c90a513d3e23282529cdf3d3c0ee8e6e84a70d0c1af80df01b215c45668b6910b2216c35286a31eda3d645708adf1142237447b8c1111ae383c0ee81610db20f9c2e285c903e6014419082529edb0b9417582ef04a60f9c12a81610e3e236445280509ed7028c053825a85070a0c1f24f69941a265c3cb8f678f522b027b2c2e505de09527b1c2eb16053d7e7ad8b7310aa11a42338bc71eb12dce42d86a30d4a21645668209005a0d0c7af820d005a383c5b94f5f9eae3d7c2f085f71ec3132c40e4f5f9136226446d88bb02c20bac1f34f5d82aa0f8a7adcacd10ae216435286a308ce3d6657088bb15be304470784e111323d5e2f180d90bf113862f084e10bed3d561a1835d01b2274c5058e83870a384c74181149ea717dc7a8c4dd0de93d3e46e88df15c2383c7a6c0030da13d1e06c85fa9a632b9c7a38d31108d3d1e1e98f470d263d347a5cf4b108d3d36034806b0882212a7a5cf41090523ce0b088f305213d264108aa69e8f0f4c7184f458e423d0e3d48a7c9a633d045fe8d310f0a28243d18a049e831e143c7898f0f46264a79fca7b0f4629f279ec82114ed3cee3f487e70622397279cc69f1e6f208451d4f3585321d72799c3fb1e63074c24b4acd8686101449cc0e106b91d0e0048743159a24e45654047803a0064023493992723cbe1a18ae710aa291456383ab162517be2f7881c9e5b013412c4f27825e0962764c74b0aee1d4249cca45158e1c5454f8a450756216c233846910ae249c3248ec9141e275c1a18f2712720d6c1ae82091e5a1ecc7978bc715bd3cbe46b88ef05220f9405b81609e5b216c233846910ae283c4eb818f0302061c3d983e50daa0a4400188ef15bd24e642d846708d20fe420289389e4f1e7c102835f01a21ecc55e89b10eba1bac304493990b6113442b8bc71502266450789d70c922b7c5708b0111ba1ecc55e8f270dea1d943be89391586072c2e484bd06161fba793cf27153d3cae3c486f49e4f137427a8939152207742e28eed809a14ba764c3ab141e275c22a885910b61694352817e959b0f4c566899f142a2a84425884709060b645fe87851d921102566cacd1dd93c8e2e487e69e37077436a4eed930627e47768693090505fe1a1845507f605fa6c2c8c501c92b36425884705b2355c1e98f230d263614334866500da02445668f1b0c113c8e4238d5707a6216c22a8f2317fa1e143c78d199a322812791c84b108e0b646ab89f10882120c0cb819d0cda18242d88f1b8f0a356a1eec43b16d62ca42c7866d07ba18223a1c0090e862b2c786ce2f0d3e20845554daf8f522b0a49cc999141e1b4c36b857b0d23019c49c86908e871d0c50a8ee715411d0e3a18dae82ff0d741f184951b36125c05b817f061e039446388ba9b5f3bb434f8dae8907212c24188469ddb260c4fc8bfd1d8a29d23a1cee710421d0a773c84b108e0b646ab8d850f0a1e6403d8ec9832e067433686091d5716c46ad47439096211c16c83d300d227f42208c5b17410f760658e3480133b240048a5d14b6293c52986710bbe1a6432d865710b6215c1ee881d1d961d0c52a4db78f3e36da73bc6dd1ce71b7c57140838f462b9a004c3431d9239dc004899d13b6284c5238acb15422adc2ef867110422b241d5881d181217e42fb892701c2036426580830d2e1a6c7398c151aa60fe45a88abf0dc6226c44988e1182207742bc86d89ce7137450989db133a081410486f30dea224c44c870b0eca1e143c78c1111762afc56285790f4e1f9a041c4cb0cae1b442b985951822111444986e30aa900261a18ec91cee3c6c78680090d321a943518a971312271c4ff8ab51e4e2b7c45d8ae111ba23dc041881d124e383c60485f70bf2132c07080d9160222642bc81f10db230540ee4e0f8d0e1a0c5804927875615c61a18ee68107229454b89ff138e26241d58343102e17842f18899041230541af8d5301c2037c2fa840303ba2c0436c85bd0b8a15c42e48a8900a22ac4190872304a63b2c77681f3155e1e7c3a840099c1e215c0048ab51d963aaa004c85b08aa119c2348e9310ae0d0c2ef86711e4239cc40e86570bee17e4369800901061d0c2b980e1124d383e54f88571d96383a786cf0d1e453ca63d48ae69e4f119c42c87bb1d962aba792c209041a30f2791c3d310423912790c6710bbe302278fc5e10bc6224a78ec6831ded3c6e1a18a45147228f42ef8ecb1e3335c451f4f179d8a292a78ac5ed11313c4e06886049e233b1451a4f0f9042290a786c69910422aca76fc7a30fcd3b267648edf0d322ad47658aaf1dc71ecc5734edf9d923b8c564899d13b6284c5238acb156e297476586970d362afc38a8ede9e171b842f5881c9e13077436c4edf86861b6c40e85ed0bd63b6438187b711762264146820903f53b66119822f15c53b267718e771c5e2b245238acb156e29747658343157e1b6c40e85ed0bd63b2476c8efd15253b6e1fd835c9db3)) (q (ReplayFast.packedGroup 6 0x28e43348155135625b44f186a30d4a119442c8f7387ce0f8c15a82eb1c1e2b7a7aac6c90d461a9434983431eaa0ea47b98a9f130227dc4df8a9d124e05fc3348a7502aa2dcc4418a9b0e36401c42c83e70f3e1e8c13f8a990f0a1d72803c8551fea1f9c802c58316013dce1d486cb01be3dcc05181389ee70ea435186a50c920204563899513a63dcc42c8f7b14fe220c56087b11ed33da456f4f738102274c4ca83a90d463fd47b4c5711c1d3d5635186a50d260d0c7aa8a9f13ee26fc54e83ab124e05fc3348a7502aa220c54d846515ce399470983e70f4608b456f88ef05213d563248f552006282a7aac69f0d461a947b98ac7132a274c232839115ce3d541fd840314fe383c4418adf0f622b02141c0091c5e0d0c35286a30d3e0a0c4f1896d1356290c51c8e6b08ca2b9c7ab8e831cca384c06f8c0915be0d7c0f68f8285071a8c352864906863da41d48283153e27dc4df8a9d124e1194573817f14ea2dcc1c28e651c26220c082822d15be2a6c46b88ef0f46058414883e6850719247ad8081158e11941418ae681031a8c3528f8908ce02027b4cf69153a400e1d58fe89ed33d6c34f86a30d4a19247b98ac708ca0e445738f5507f63da453f4f7386861194129803d007e0e2a129c3ab17023dcc1294f8584120d7a611c7850de92dce1a1840518450a0e7bd8a7f11062b043d886930c923d6c040899513a61a943518adf0506274c1d480df1eb62b7c4ca834306be08247c2408181be0ea435186a506863e240408b7306bd0a0e1a18403181219a47c1815505053e2606f83a90686249c5c0835f04123e2401e803b02694006027852c9fff2a7c53a88831fbd3fee749885710b611547fd8ffd958e3d9e53f88831ecd3fee42d845508ce11a41d589271ff22e0473786d30da2275c4db81dd1106237c4e785c916013d6e05480a50db1094e1d58f5b04a53fe61d58acc9f470eac7d14ff7881220fc15b83e09d531ec47544ff588d2119c56f4ff38b8214042964f8d8da61b440ee857d1cfd00260048a5d1f1a3fca75dc3491d753fce0048feb9fd629727f8c85b08ce11a4420883d0da23d2c204857d16053fbe31c8b669fdb08d47324feb94b228c47358fe986923b0a7f3c5850ba93f862008c729e4f27a400c801d0036254a784c68515be2b847c48b0111ee002c00787710afa160419086d90bfe1c5476c8f2689a73d2c5708fc511ba15f478440098012134c7f08e4d19b93f8626980091fce0e447f04dc18d0a37027f0c4d300123f847f3cf0f14793f964108e669fc3134c0048fe11e1e3f264c489ff1f913f8e4108aa29fc33c3c7d9c9ff138e26247d94fdf8f522a6a7cfc5551252019c4d080109e1f19d466e44d39e1e291c1c88f9f1e1e291c324800909a63f6a7eec1ab017a05827edccdd080e0d0c1ae80d10ae22a8470c8a13133a1a2430488af09ea231c1f18a931f5202dc0d581a301ca013409b44d39f3e3c3c26980089fb31c2c37944d39542291c7e78ac90c92101c66e8e19107e1a242694fd78362069c09b4fd3836a1d0634e8ade89a7284c4ed899d0686354c2b8835d041222cc06888f51ac618143048aad0c7618dc26e8a2f1526034c7d885e709fa134c1f281ad1f51134e17482911f7e1d042694fcf880e337470c883f0d12101c55083431426276c4ce8d530ae20d7410488af1166034446388f50c12137427a8a930e3e3f3c0728fb1009a14ac26884cf10393f3e05b80bb07ca20741748fbe9e1f3e7c00484651f9e3f4c787885a9fab006c4a34f0f8d3e28ec7358f0e9fa7216c35186a51c3226ac4b689e31ec7101c66e883f0d120d0c6a983e110b20b047b14fcf87223f3a7e8c01b12cd3f3e7da8f9d90b60d0c34f8b691f9e38641a18f9d007a0e127e7c82113f53ed63248fb51f9237bc4ca4f9d8d461a9466e86890ae22c047ce8ade9f9b3a5c0724fcb93ee26043248a9d07563f261a1840719ba38641f1885b0d121a947d44ef78d123bda7e3c0b50bd2185a7e2cb0115be1a8c7a580031f871a2474086d69f8323840ee4fbf8e7e0a427dec02b0052000409a4fbb8ac217527dcc4f50de13ede3028a9c9f6b0d0c2038a0b13ee028c054835d01a2182426e84f513e61c7c2974fb399ba1a2470c846708d20d0c2038d530ae23ea41048b0111660f9456f88f50d460a4471188569f47115423384691f453ec66a9857104122bda7d7c57116013eb62f480bd0c2d3e8e2b88b0115be1a8c7d14fab89de180a7d4c3430ae20d7444e80b71f4f236c0b04fa58c5e37d66fa86049f47237c56f800303ba1b5a7d0c1a70da53e7e7a680089f3b21641a1840705d60f827cdc8b311ea0a427ccc8d518211d163a282909f2f20844e14f9586862b341ae80d902c13e1e2d186148d631ac45e34f4d8d0a33727a5c6a31e991d0e5708f8715bd002600487431e9629721eec84710960f742414f8d88ca3e327c9c7a914ad3e4652a87a314ad3e3e06e81389f1b216c7c5c69f104229427a5ca5b1f1627a442c885b0d263d2a7c5ca5b13d225cc22a8bfd14953e265708adf1c1e3e247c185f89f13037406a8f879822138444a4f5f8d3e32627a7c723101934c60d983848e8700243a18d31148a2b2c7a78f5f14593e167078c091f0717842f188949f0313743794f7f95c22b7c45d88991822383c2704f5f81be0ea44cc8a0f13ae) (ReplayFast.packedGroup 6 0x234c1c386131e6f02d408a4eb589ba13d47e58a928e8f02045648009111a2b1417581b515960fe420280810e8e2b1258cc20516311d1e5238ac9124e1c6c50989db133a3ffc4278abf0eca1e8479d46618c5e1812175c081148e0eac4ed899d06860bac1ae80d10cc232e454984f50e8e28bc31c86068e8f249c38d83ab16e61b4c36881d1025e3ce4348c2ed05c60962330c081148e0eac1a182eb06b608241ae89270be2284c4ce82831d6a1a4433988af1166231c47a80e50bda02dc40e83e50cc20ba43a382908d23291c38d85f115962854509899d133e3da4348856f0af62dac79b87e69d6b291c1d5828306860d7406889270e36284c4ed899d01a63ad43398fb11e1b17ac36e881c9d6b17c4509899d0d2215fc2bd86091dda3ad2175c08105d628bc7868cb91fde2a4a786c08107f2291c49385f11596284c4ce901b1e1a40767ff8abe9e1b0f5c1ec840506864074786864f1ae140767b486910aea1d3280dc08105d610141fc8a47124e3cde1788acb1426276c4ce8fff157e1e9479b8673160240662318ade9e6f122c2f88a1313b62674348857b08c63c42175c405148e0eac38d89271426276c4ce82eb0da632e436881d115263ce417882ed05c63cec12a8765040a13d437a42eb87ae0f6420283f9148e1c6c4938acb06863cdc1754fbf8c56181279bca13133a19cc45789db1ffe2afc78587a11e1a193c40e86e30e7a226479d80d30362031a786c661102e1d42175c40507f20eac38d8927159617c450989db133a0d0c7b486910afe15ec36b87e70fde3bb40e882f115263ffc27a8b67157e182431587a501a22ab41758ade83f307e47df40819e1a02042328f36a02f161c3364f3797423cda80ac6ef0dea1c9c27c4f9d8752300a786cf0d010211941c88f9ca027179c30a4f3d862e1dcc3f44f3981523972788ce931e5e1b5a786c0811e1a3ce47868009010229144408f109e1b02040048f3d1e1940462ee8614a01f2e745614f3d910221fc79e4f1b95be22c470788e11e353cf68078b9d0d3e3cf422a8ec0a01f29f422a8ba11e913ebe1d48b731f5d3b061fd8ec0a01b07445814fcb8b963bb27e4c3f918821fa27aacf550cc93ed627a87231f671df43764f63918e0392040cf630102290c1c88fb31e9a2a727d9ca431f6a3c3c5594f63872a02047d989ab12da278c232885b17461a9470c8f629f6702047a68fb308ca3c3c7e58a969f67020471786991f6a3ecc7e44fb58be211947da500b8dea40264d88760a00f26c437750038d0e038464245f39e4a17cc2e486d09ffb17fc2fd86831e493fee47682909feb1b4c36881a503ba172473f4fa388aa3dea7b5c5cb1972062c36b4f698b061a422e3c5c70ed21f9a040c0811c5d3d9e026852a9eab07043364f1b9cba3c6a797c1dd11622382737c6d70af61b4a175c35f0412094409a8107112a179c40e84d10c2905fe0ca80cb01f90206040834300120f4c0bf8a43158e119442c82eb1ef63d9a700c1950c110bae34c8ab30d3e2aa43498a2b072218bc737417f9e5e38041d68b7317021a7c35186a50d321a4c040834300120f4c0bf89e3135628f451d8e6f0cd218ac0aa8a371eaa21641f383e3056a0bac1fc83fb15be022c4278a35160223f43b288830b8a0c7452087190fdd3d564d589e30d461a94233845510aa022c51a88fd110629042e587190bdf1f9c3f682bd063905fe70083ad0d461a9434c80810be20024493846510b217bc4e389ff02fe29e44418ed18f522ac22f7c3ad0d3e1a4c1a183d31cde19a40aa83e707c60fe41fd884f0bde029405189fb027218ac1ac89f30e3e3daa2f7c2eb0d2619943348d570d3e1a8c35285ef138627f456f878f11de2a9c3d18aa5052215a457781eb02d6269a2f7c2eb0d3e1a8c35286990be218ac768871b0f463a5456f88ef0522002c00781f90bdd3b467688f55139e220c4db4f55809a1c7c1d686a30d4a022c47e83211da708d412c4e95808200ec74a89ba9da329cc4418a8c9cdf355c30186050cd219940688195019605dc26b858706ba026c04683f90ada2bbc4274e0181020d0c7008e6f1489380634c83431c0228f4737c3ab1d85380680186930cd205543328d570d3e0f4c4f28a3b142e18bc30186051b0e135c2c380f701da0fe40bb884f01362bbc2b6428386863802129c6df1039020600482830102216c234846708aa094c4f189ab147a28e42ef8ed084a7216c22a846708d2215c12983a91cde2a7c4c089f7137e2a7454b8a751106249c54d87af16e63fd45808e5d0ce61b42737cf211ffa2aca129c85b08aa094c54f8a7511062e7454d425390b63fec33886870d0626244e389ff1f462aca040c6990d4a1a8c4c489c713fe28f455a8a97156602044938ff904a6119c22a8ff5116229e470788e1110607745588e5d0db10a0e00482831eaa216c22a8e6f148a28d44418b9d148139be42d845508ce11a442b8e6f07523da454f89f9130626044fb89bf153a29d4493888315363b4c3d78b7315be2c042b78b6b1fff1e144274f698752216c22a846708d2215c7fe8ac7132a274c5058a7f11062b043d78f689ffb216c23384691d262f1c7c44e6f90b6115442b8e6f1ffd38062028e009cdf215c42d84550d0e3ff442d845508ce11a442b83ab124e2e047498e6f13ae26dc44187a9139d3d561a186931eaa)))) (q (q (q (ReplayFast.packedGroup 6 0x20c41c68acb1bea1d9437790a1145e043484f90a9878a3364523509f840a427a850c8311bea1d94377820515960d041c683c721422a0a6facacb1d4613741a08821155a20cc1c690af145e37d48548a82a15f2b2c1e390ad95ca2a0a855c16d0cd937d66108aa1082237d2854c821155a0d041c683c7078a28bc523810d19b1429e26a851ca14b1a746c0509f950610441a0838d06b5426e18f849a9d470d04418838d1d462b2c84d83c71506427c850c41106b53a8e418882d071a427c42583411d45426e4198a2f21364282851c3f107ee0b2c22550a1868220c41c6835f213f0814379509d87e20b2c1fb509b81a2037c3038aa0a13306c46e9428f85ce07cc147509787e20fd417f8bc2a12b0894377509386361c6c3f65091870a41fc22c8ae0a11f20641ad508d844a1e243c3836b06de067403d508980824222845c821141542265809082a10f20741c283830dba04140848b24a10b0ee444b411f837a047a841c5a1210306d456f507f870a0bb41c344fd8bce13f430c507d8e5601542a3507b957e2bf636d8afca0f31b9c3748590a0ef13c477d50758036007402250738d5a2f1a39fc73f07c941c62f38894a0df177c6b8506d8152028c29789f2a0d71ab442b50698bbe196a833c335102141961908254a0c7179c40e506187c2417e0f782b3052141760f8820ea0b7081466f50598f52411a82bc2d10675415633f86811d4d414e46a8fdca0a30c4c24a504f874a300a826c6e31131412e26e904981a217ea823c0a9014e1fb2822c46720652db63cc8b6ca08700d401b86f4a083010401e8618a07f2b8481ec8a100a140ee12d825705c20c8281cc4e30cf217da81bcb9d1d8a29f281acf29158540a62828f8b8e02205c30a424b9fb6092c52e8f8b205140ce3d88858a06340948168c11205f1a243b8883ca05b1a2c815c40b108140a61258e2f14b940362e58cb91dee1b5c345900ca04f35fc77b8c10a04b1024811c773107d406e160883ea00f096412b82b906413ff63b7883e9ff304ac12c4009849629740048a5b1fb622047c58f169fd70ebc0ed84989ee70d241c28e830bc602d405e8f730bf13f6e1258fea9f9f39ac1258a311fd229727d7c6df045e1c0a7b6d0070eb93c4e3348eb582fe1822125c0090102291c12583911d6a3d345504eb59e26291c7b68ac90be2284c4ed899d1d6a2a0c7e7863b17ee28bc350869d1f5e1a2466e4faf9f5e2b7c2288f7a9f9f101c1a18df49e27291c7b68ac9167a0814203834306ba3f3c54985f11426276c4ce8f130c762fdc5178e1101a6337434490211f613ad67b68ac9110a2b147b68ac9167a0814203834306ba03447e78a930e3a181431d86091d6a28ba7e7c72716b93db666e83ab1e9a19d47e78fda849702040048acb1eda092a7c4c5050a513dbe45288ae9edb291c4408a8307f621fc562831b138a291a2f9c1db01c9134636881a90db1092e0408acb148e2b2412583ab001217cc268888315060fec60a8f6d154208144418a830f1e3d4c1fd86930686177c55b866902aa39627b6c6cb203513460408acb049617cc5648aa1001213444464f518b9216043f34927840a3d42268cacb148e2b1438d8ff9124e0eac50989db133a0d0c7b784d1157e3db406c8f891ae2291c50989db133a0d0c2f0884f1ffa0fe43b48fb09edb321c1ae44d18756285450989db133a267c1a18fff07f22dac1ad835d0ade081406c8f251f621bd440e84d109ba13cc2fb8f6d15253dbe2458ac5148e284c4ed899d06861d943c28abf1ede037c06c8f891ffa207437186e1112a226446f88af0b921b640d481dc9ffb1a4c50989db133a205c2ef8ab70cca15343a7874905160a342d28743036a34c27c4c5f51f123e56371881c9edf2afc5628a1313b626741af8ffd1ede17e440b8f250ae638e27b7c6c918ab1e843f345f38102291c56480090be62a844ce83430756220c54183fb06ba03647fc8a13124e276c60a82091ede08143c783d3109e35e462a8abf1f121b4c36881d31ea6305410483fb1ff2249c1d583430bbe3c947ca85bf07c611447ac4c558dea1bbc3fa872315ba13e25fdc5df0bed17ce5238ac915422fec7fc8927075628544cf8343111a2b1462a86710be62adc1fc884516d60d6c1ae820901b2284c4ed899d20462afc2b087610cda09fc0aa83e498ab122c509899d1fea1b4c36885c9113a23840ee81a7070917ce7ff8abf091628bc7fc8927142a284c4ed899d133e0d0c42787650f321e6c03d81e30be6034406c819f02aa408c1468c5507cd408e7c486d10b92304478f88931f3b1b8440e4f898d0617d4457881d1e371b8444c4c558e36284c4ed899d08c2118c79d87a51e3517ce7fc83ab1426276c4ce834306be3ff42f98d7097f73fe449383ab1426276c4ce834301be3e741af83f907f63ff45418883158a1c6c2f98c090d063ffc4578abf122a213c40e87650dc213942e58bfb0fce07443d287a71f11092e0408a4715920eac56583430012092c4418a8307f6315460a502189fa404a80fc1d9031e1b4a80dc44f092d092e12580811592291c1d5834316253f2e30380d11ed32c6c1af474786ba13dc175c0d10c11092e0408ac9148e0eac562871b0012223450989db06860bac0da874706b60d74068860909ba13d454985cb0a5e14a475a8251049616843f682f11162) (ReplayFast.packedGroup 6 0x15fc879c41d18c72274481409f802a0f0c1738427072a0d0403880330062027c0a48c63094a0cac25a83ef16a20a9a7b9cb271931318e00a82e7084e00c401a827304560e0c22683ef05fa09125f7c88317dd027e1e182e7084e0e541a0807100de00c400a8013006a040c1c28387089a08ac1f883ef04e606f417a812302f20a9c04f89778d6e2f12173c07312ee0b9c63190f312d6267c00b80150026259c4c590fb12a60e5487a846512ca25740138ba121d221645d18f72a1eb0054009801721f6254c1ca899f08ca0d240198031134a02041e183850206053c3178ba1130d43ce4cf8013002a005c4c58967074211941a48037006a0e0c879878f0de21c9485f50f3802e0054009899f08ca43c65b1802498c7004c00a801705ce262c87d895318c60e4c4b590f11f51318e63190f1806e00d441786f2a19b1a7c6544c63802a004c00b8073133e3ea44a78f8d12ee11946314fa9806600c400983c71042054c0a781e102453e860868f8d9042269a70fc68d10790b9e4bb8017002a004c173910b12a50b9e039899f12ee11941a4896512ba00cc013803506de0dc41c683f9108240b47fb83e11c0a2e8c1c1868918220b9c570487b86de12741b8417b898e154a039c013002a005c039898b10f6207c4b38693006e00cc411898721a244343688953068205ec35f86bd013e0b7486680150026005c4118987221a254c3498fa882f7004c00a8017131643444ae8027126e355c2f28983103a3a2430a407380e643e487a4073802a004c00b887b1046261c3498073129e043401b8033002e00540098c99219501ce00a8013002e43ec4a9834110f61a4c039803700663e3441189871c3e3e840bd809f05ba43347d4c34112ca257401386170c2a044c08886c184a6427a0bdc0150026005c87d8953068221dc349896512ba00cc01880270342078436081490c2e18541e18111128e212c1fc842706b625dc104817a9f4321dc00b801500261af449b85e51096109c72090da9f1b0054009801721f6254c1a0869312ca25740188027006a208c4c38383070a08ac11e82350476044c088909f12de18541e182730d82179c195809f0b262c9243dc073006600c400b8015002600d48788953068221ec438844d08ee11e440f882312ce261c09190f9048a0e0c1c28235021a25bc4b583c304e612940a4487b802a004c00b90f112a60d04429848b12ca2574019803110ee21ec43e898b12ce009487c8fd91f52442c4a08823130e43446078957221e0a847c68d651f42040c089810d12d618e44bf8cb90b96183c36c90f70396374c0a48383078642fa7d0c96512ba0e147d090f31ba6142c6cf4fa18d423e827c6c013002a005c4c589830bba3024881809f15da24dc7c691138d2a44460898616a21f0fbc3ae83f90eca210a885c017002a004c7a690ce9f53005c00a801310ee262c1a089650062009c01a844d08ea128c2538383070a25dc115840719ba40b413983e30d1219d44a381ab1f5143c6019803506de0dc4878849d10e101ce0198017002a004c01a881f12ce01cc4b988232216261a886c033002e00540098035221743e41b78371076e0ee42108947129e25dc884c235021a441e1a48386a1fb2274481841aa1e300cc01a836f09520dc2039c017002a004c03990ed9046269a039d0f121da3f6400a80170026207c4b38395068243f44c1886100e505ee230909e80e7005400b801308f2026c245806f2206262c423884b07f2109c1ae80df12d607840399105126e05ec34a8617020621ac0e451058d7e1992039c01700e61d4c2b651038342005c00a80130d0a3d3460489411f1a1afc880c1730cd13e3600a8017002624dc34a8f8ca1ff199449b50fd903e06843cf8d6521ef25940138dd521ee25ac31c897f2052141434e86190e021c1c36e8b26a1ef005400b801312ce182c1ca834112ca25740138125021a325c322907f070e186434e851f046a427c57080d31142014c09a4fd9806e00d47ec4f8d8026005c00a8965004e27646bf8841107a0b0c7c650f392ca2574013907f070a22c4570890b206211ba360c017002a004c35f86c121ed43c687987cf131e11dc18090f0a1f700cc01a843706e143e61c683951c5225ca87bc9370bca261a87ac81f132d43ce04f87cd131e005403882a710da43c68768017002a004c6b88349068225044b990ef88420fba876c0370066005c00a8013104643344c350eb85f60cea799c4531e6543a62348d3c97771ebc5dd50e79b321fb2872c49903121252871c5790af63242870d0df092e062c0c38c84a1bf06440c68c84a1bb1fb424886d8a1b735c44c750d9880e20fa86bcadf21ab11ac7098858a1a70a843ae50d1802e00540098685219f355c4d250cd8bba432e30489a4a19308d412a50c78f521fa24e2c31b138943162828cc8a187054c0a781b903cd43063bf875aa17f08d44a350bd8b6219b285dc1bb03cd42e63d08700a16f1e243c3807aa16b08d436e838702222262859c3c1216303e41b650af87f20dc2854c50521431c5c382509f8a12142c5714ea3887a10fc03d4df5905a37d47518a2f0792291c11a8ecb108e1e3c562871120f53a8e6fa8ea310422ab4416838d213e2a0c0868341142a267c6268a711096211c21784310b1e01ea84fc821155a04341a0838d215137d61a08821155a)) (q (ReplayFast.packedGroup 6 0x2cd60098b34961b004c586407b802601ea583c013160d2bbe0098aee9613004c58451318c7203f2897c639029544b62c3856a867b0b4419e5129832e05da893c4f70c1144660098b9b10ee256c89280250126025488c8941091244a4893912b225a020c4ab512d92b61d743cf8ae6a2570b241525127886e449c1b55129a24e10dc1b58013224e449421b8095126a0b5c1b6822516da0cec0cc84b6a2332e6c43b895b224a009421b884f0f0a44643d18956a24f004c5cd887712b644940128437012a128c794894107de213c3c28bc2a24b220c5cd5123833212f2890c437223f220c5a8511d872a33126a3c3b71a8d42062cc9080a2370c6c7f55119802602545e18afb95f6216288bc69f0da1210e2088842a22b18642d08616a21f08cc7b28702a21b043409950d18e5e20da4b9c04d12e53f6620a8681108138a6357885a986312ec25b8805110d25ee2f2897a933f16f4185880e932716f42a2497b8d52185a4b9c4ff0a5525be40d8c0892d7117c58149658d52216a4aec6b90cd10bce3428c9083eb1a1442040378bba186201ac6dd0dbe2262019c665006316e43ad4027834e06a442d401585da005200bc1f503da0d6a00ac2e10929004e0198017002a004c01a803112e625ac4c9837107f2009c4b782f30eca1e3c41f898a804f00c44b98033006a0dc41fc8e29133e00dc4bd896512ba009c7ec8495092e0c541878235070620641c487050e0606948688c310b46062c2c18b02a21708b444c5103869a178c40e4c31802e0054009899f1c5200c44b98e65128220fc61850d1802e0054009899f1c5200c44b98e6512822104618cc3113153b9636c85990b9925ae01b897b1c52267c0188973006600d41b7837107f2125424b831b03b625bc1de896a9c5300c44b98033006a42bc00b8013002a00dc4bd803112e6113c4a08c31131643444204d5790660dba618c033006a2d0e2168370933f00c44b9838d1c51265e33d8840930f177c33d85f893070c6c4bfc5cb0fd91b062068ee4806300dc4bd838f06823e8401b897b071e0d044cf89871aae260c49c8f8d00620e141c1811102c608ec36048a788f60fba360c5dd12ca25740138f5905cf1a7484f861482c710341ad80c785721252018c99f1aae00dc4bd838f0682261c4c185dd1f1a00c44b2895d004e031c088837f02c61b0430a416392ca25743098fd305ce32444ae802702c61b7c265889482c73f6438240c7806e25ec1c78341133e261c49c85dd1f1a25944ae8027070e326430c86951fa61a7446b8163018e0b9c64884c516490b9e4b280270d96383c2068c3106b5031e06c80c6849f0d0466c4071881e01be0ec84968063267c4c382e712d60d0401b897b071e25944ae8017002a004c22783fb16862694018863912fe125c0ec81d31aa60d747328385092a02d4124824f1b32039446188c915c2229c0278ff2806300dc1a9807100de0f4c220897b07f6113c4cf898705ce25ac1c780330062125c0e5899702952d0e01b897b071e0fec6a9899f130e113c73281ed1f1a0d0449c85dd12ca25740138495057236647ac869d168535963178606933f0b9c4b58017002a004c4cf8d65134943fe3428c04933f00dc4bd8823133e116c1738341071e25944ae802721fe381442d885917461b2c709849715be103470750ff8c160d044b2895d1eae381442c90ed97463a0a86dcf6f009d35963178d64a19f23a410750bf8b421c02585c2a11615410e1a0838f16253ea620884949f43115c11e83829f1b0d041c7845902260e1249cc40f1271093e185822b006200d4385824f04ee25ba60cc38f089e30624cbc60b068200dc4bd838f002e00540098103024606f41c281c3089e0fc44a042e7802e0054009899706a600dc09283cd068225ec1c78031006a076c1738383093208ac1858273217d0b9e0098015002e00dc4bd845b133e355c4c182e721d93d062088c02932f005c00a80131f1a005c00a8013219e0b9e086803712f6027e0ed838f01be04ca039c4271102212a01bc0150026005c86780150026005c01a82e7013e265c6f1895300e6253c1c980df006e25fc7a08729128e01347d081349e8300dc2f88017006a2cca329c235096100de01b80350e4e1bca039c09f132e01cc4cf86530c7a18d44bf90cd130d194e04f8fa9132d15ee442872d106d027e1738033006a027c4b9842106e1027e039899f002e0054009809f128e194c2bd898a931f1ee4570457b872a3f641a08965006e005c00a8027002600d411a838318b211ac4ab86f50eca1df441e883f004a106420b87a90fce215c383857b2111194e1a090db0ca61d948214653a086207400b801500261e147a0898f0e92215c2a686530d2643fa86dc037006a205c37a878521b543ee23683850366216a865c0b702bd027e04f90d1219543e620b9022a1ef11b40848384a197027c01b80351bfb37f441e42f3806e00d439286f0813f091c1738073133e005c00a80131316109c04f894f05e6264c441884a85e7004c00a801707a6122c01b803305e6432a87ac69910b6196c226815507e10bce1ca834112ca009c06f8c0306be0afc87a82f30d0e1a0c87942f39c0a0afc7a582f3114223fc87b81d7083943de36c81390b96014a179c96512ba009c78f8ae103da07bc2358d991c260bca87ac0df12ca009c60485fb0322) (ReplayFast.packedGroup 6 0x349c4fa4c1b93ca268c050896319c6283411a839f1a5e1c14383883f107a206436f8d4b0d121a2c1c38383160222bc0d890b51ac6306a697c39f046a268c05089631a5e27f44118a15107a381441f86890d16352c5808d6310ae216423590829ac7268c05087bf0f7a2b7a6a5c2bf05760952697c4fb134602c405580a112c6184428289f509ea150c31c89e1192e04343508387071220641a5834d23021c0a671cce31a4e27d46978d4b141134be39080b1015e023c048881f1056492a671cce31ac62824390881f104220dc50a89fd110a34ba6b1cd2713ea352e2e58d4b0fcd338e418881f13ca338c6b18a09142a208492bcb9f13f9358e05880af011e024440f8d6313e22214925c81510261df43ec4d63871a279469389f513c201340ed8139026e03440868d6313f9338e047808d0122338c31d8f2724ae2824390924b1d7f221475f52578c76349c4fa85cb1a9e27c41e391e898c7318c20f525588ea362a929c68513f203e4304525195ca3c9a927c2a30eb949366d184c0a4972b944f852498c721812923c01f020131862278c60a48b113c7f0524388423032920cae1247f142c852523d892e126c171831ea477125c24d8b0105c648e647c831ea46f208c35089fca46b21dc5cd5233868647ca918c341070d48be0848136a45b104c41f522b8a2e19a2914c427109d489e3518bc6a1af38641d689a30142258c41e868916020d0487b90d6a44b170c3d787e6a4470d0405780ad015644741af83f901a212dc6728148a4431d6c3ae865d2436216c717844d15d227b2908c1770cd119760aa808f011a02442a6865d2422280290fc437109d48761dc90b08a730d0429c4c658982109c632521b811e023404886930d3228049088668a433160c2be86d8a42f0aec18f52159602484e4518050a42315a428b520f905e180a906c665104238ca905c27b048a02bc055827d03fa09ea28bc08d00d2145c00f82a302ed145e047806b126a05d415244d989b2145a904c77f108d481e5ed89fca40b1ec43f652038eca2c6a900c18b092d47fe068835d01f227a28fec6931c5d47ee20891f986820d725fccbf9063d47de2f291f58d52301a8f9c2eb06b947c6340867f1601476e05880af015a20f4420876507f220448ed84bca3df10548f6c68f108147ae209883f057a126a8f4c8212325032605680ab00d2054c0a880c90201479e1cd8388a3cb268c050896320270c4c80951e38ee60c643f44ce9815a02ac6748c850c320344081814aa3c32c9438251df8dda1bd41348734a3bb195c41e854d0eca1d6a8edc44d1a514766416836ca37b0e641a091bca3af20642849146a3ab1ec442651d38826408a8e8c773107e0aec3f44f878b4a3e1a8e7c21f06e1473622e87bf10b1472e3548b9c97db13745f651c98cf62fea8e3c823173a28528e2c401107d470e07f8370a383104c24a51bf8b3216943f351bd88b62c528ddc5690cc946e63d88adea36f0c6c24d51b58fae1d728d9c54d0cc946c65c189f4a35f11545b151ad81be27828d5c85b14292f361d68c0301be2f32766c5df1d9946a60598934a34f0af424a51a58eca1f8442783f90929468e0ba83f49a8f02bc055808f048a0e7c1cd839513ca27c46a389e8a34303b4322519f8cf620f28cec3f906c5466e3428c0ea3331c3c616519782ea19b28cac24504ed303605780ad1819464e05680ab011a46227c2c3451f09464623587b110bd463e86f8b00a31b1374376518982a6054406481229a6b0ed4026813499a7182c05880ab23121a7c67989f51a6a27e42ee861509f615243918cd299e7268c05880af0142258c2828c070c363e2c40b85e90bce1e7c3d487b30f7a216c3828a09140a06c43be8ed919e6203a69ac60b1a6a1c8c27a8a0919d2462e3d48f8aa31302c405580910e161c4c8bf89f4a30f19a450051858b9a1b5a8c1c66514014606178909ea2ff1524853854aa2fb1ea48bdc45b10bd362e05780ad1b1545e63c384ed0eb616dc26d5177866e20328bac43b15dd45ce21683ee8c23206c308517194e23524534516f85461d828b3c36f06d606748b3516d86d645ae214842b00f545a61b7836b0dde1bcc0ce858f22cf0b6403d5165913e254232ec6750d321972582c2a11609458e15083ef060e1d72819c2e32065458641e88410ee2102c608515f877e0f0402b515d884a05b40cf4f158bd63c528adc19302f14566425884708622d5a8abcaef087e212a8aac6090dd60dc28a9c88522a612ec0ef807aa2a7221419a84b8a2a33bdc36886d30b820624581514fa05a1a248128afea29b21048a5c6cb092d452642c8ba3004e0b9456f5147a2060d2c44c514580ce252c3bb514381e603ec0bc50bda17a19a28a0c9e10036007400c894ea27f0d041c78382a27b17243419116a277076434386d2a273067407e51378f42295289aca31149626b452451339fda2992809c31916053a8e26290128027004c7515075802641d25b6c01316d942de00990b6a11b004c84644838026120a023c013008d0f7600983dc9c93004c7244e8b80263a2a72fc0131cbd025600980949c4f004c7134e438026390a049c013012501160098044812f004c04b4049802601225dec0131779363e0098d8e9677004c59d4d73802635ca5abc01316ad2ff60098bfc96d7004c5b5479780261e5a596c0131659))) (q (q (ReplayFast.packedGroup 6 0x323638c831105c2013c1d689a312c613fc38188190dbe083c449865d81a60d7a269ca0d1796268c0508963142a38642698a090b961dc43b987191732435c60886a515c240cc90244d3941a28545e5876506a6122c4a680b1015e023c04680910e2646e404089ed09a61e7c90388571a16476c40a869314021a1437487d90cd227e4332865d02ea13bc12182031269134e1a98a0d142a02044f689e507562f2c3b28839129a02c4057809100da203c64689fd242a1ecc502875d0eb62b7432e82a30ad624d4671866910b6189406783411c0a134c068883b06b948565e58765011e023404888571a161a4c50086651ab6486c3ae520797961d944a6808f011a02443cf87f510b2215c685844d0d2628043328d5b24360fbc1fc86ef23ff081488e51b9942a2f2c3b2894d016202bc047808d01221c94407879f10ae342c3498a010cca19a426b86ef043224d40ba8ae713d946c66ad8664a357023c0488a150fae31be3ae921b0eb525364a686ed227a28246378a0d0e32172c66a8a050eca31528c5cc55141134163498699230531be6828c6e875f01341d7825aa30f28246798a149ecb26c41f74d05929a1bb489e8cd51412281462dc70f218925363858c5b13fa2534506872114123414282869f231533ce34f8c8e929b316c4fe870b129a282467990c5140a1bd466ac7650f0a3352679c94d104e147c39a822519e60244047808d1a5b0e547934cf398b627f4385894d1412209c28f8735044a2e0c5028269040a323450a8091011e023479380af015a44741fc8fff14222cf420889ed13e211d425b494d98b627f4282870b0fb61c9489e89e5073e323437a8205046a268c4b187050e0e205c40c86db0dbe3e1c7b287c1216a2532646c69f19e5316e6468a090e421c9450689e5073e3234504913d0e4a27943858c5b13d21bd41028d2d046a095c4118a15230e20641c18c37089a11944f889ed0772362a8c3cc59140a1bd410f808f00d61c0c382879f0a4a1d743ad82a524361b449298a111a6f10b47ff4d2da27a1bd41028d2d13c1316e6468a09227a0d0462d89f90dea2c6658c860898b72824390872513ca08d41a08387070606c469b89f118b62844342882309a728445e589f1089a0d4c4d180ad0142258c50a846b1c3221041fc82c31862134c09283ce98b744f45aa888318b6285289ec7650f1e335269bca090e4a279411a8341186e34da65bc79f19ae1c0a646cc8d196d33565e58a10991b209c2e587db19aa1d946468823142a22344238a11222f1d9c3b88773222e2812646ccd50eca32345088767140a1dcc3b885cb191a284469b91178fb6023c046809110a6435c34986991402199490d91b4a1af2e644d180a112c635fc36b88571602009c8dc4b998d462e62646c7db011e02445aa90b90fae323285ccb55142a023c0468069012201b45028c8f0d321a4c50086690cca213c2b6842719d300840bb4cd58b961c2c8c34c8d811e01ac3c2875d1ffe1bd40ff842705491d06319854a88070244047808d1e4e3d5c4138bcb1422302c64889e119d228243a0840314291d0626e860b0be2268c0358963222e44f434f85cb191e3a8c50284e50f0a244437a8c8d112607ac114440397962844048808f011a3c9c60589e119d2282464884dd0c1617c4413840313e242e46468cd50e8142e65e58a1113ca1c6c18d87e921721e1469d50b98f3e1bd44d8875d1a7533a664884dd0bba182c2f888270f1e1bb4391863f19d1426605089630e360c6c6a78c5f04b6438c90a474199221374048808f011a3c9c60589e10c1617c44138c8d0f0a1e3c50287411411323637686f50e5609a431f80c88e831d0464884dd0bba182c2f88827016202ac3868ce92172323431f47418e5646c2201cc8501c2324460589e10bba3d5c4d180af015a02844b1848b10ee30344f68343103a132c84c83f908062d4442484c1097a28143c783c3089a1b8c50489e51cca0e1444a823102261d047fa5099868613741ad82050dea33563c28cd4981b21dc2138c0c9a8f207c41092071429310e0818f5e97972f2c62489f89837037c1c9835c97972f2c5068c1b011e1ca405780ab1a8e2854621920a9a8f2f2c64d4c43878a27c46b18bd69797023c046806901222f2c7938c431bae28046a380fd02fe20fc86c8ae507f227b44f88b1707e21a4c22684752355351e6218091011e02345e58f2713c2182427a88270c0a19144118a15107e105c91390d69887306c92c8c1b188608646a382050122023c0468bcb1e4e494491189f098870244047808d17963c9c60d89a3015e02ac0508c4301a247fc13e82730e161c94395822b141227d42e58341072a1f9c1ae83870706101c2089098a3ff0e341e189f108220d048ff4c439836310c92cc3c313e24946048808f011a2f2c9284c43983602bc05680ab02a609f431786390e161c944fe89f5141214142e58c430a512f2e60d82251796492e07c8ceb877a0dba5e5d24b0c06306c112924b13c21814068809109ea2f2c41f83f906d60e341db8ceb13e2076c099810d13fa18a4411869317ae2852925cc1b044a492c3008da306e1492e60d8225104e1bcc38587250e5628244fa86450b96461e3f387a91a6d460634a865699c7023c04680910d261a648c34c1b93ca338c60d4d638d3e31ba697c45b227d338e38a8717141a) (ReplayFast.packedGroup 6 0x187e64f89f1016202bc65b89f90c3e13744118a1519c642544f28715046a31645028cd7101e44843cf8a110e061a1440b85f699af208c66b8a0899c7023c0468091227a33545048a051ab61ea46478d0b0d26460a30fc00313ea02c4055861e996f000c77e89f4996711947324c9f800627d464f8a11196632da30fc54b0c3e151265bccb713fa208c50a8c27140a335484a89e5193e284465b89fd1046213c50a842d08b608d473289ec993f32dc4fe800313ea2f2c3b28ce3212a1bb44f284dd09ea27e434285f71046206c64f4ce397961d9465b89fd000627d43918a09199a28144118cd7a356471a65bc00313ea32dc5088bcb0eca31dc385872b0e462794504831b046a095410286f509ba13d417989f8996f351c506808f011a024465b8cd713f2177467184dd192217ec33880d1140233fc377837119aa0fe42168d5b13da19b422783491eb933fe11286eb13ca213c1fc842d13da2f9c4e28a1518e22822671c6ed0de644f41128a0913ca0c6c38d8caa99af32dc00189f509ea2d4c304863901a22784662c1db221932de00189f519671c2c395872313ca282418d8cab109e0fe421689c513d931de5e58765000627d43768c7709ea27e2655c76519aa34ec3f44c9b8de6412c1b74c77979630d63428765231a324228bc01f043e35ca269c41100130e3c66240038a2e2834004913d09a621e450a80af01621c84407879f00062f8c4f8494d81a217fa28bc94d13fa208c00189f10a2e209c004913d016202bc50a888904a220424a6c517104e000c004913d016202bc4a68a1511123544408494d8e2630d42828c77129a1c1263bc713001202bc89e80b1186a203c3928caa929b002489e894d011e023404888170db6301c50286930d2a2b743ae922b140130d667f80088a2f002489e8c77000627c4004913d129a023c0468091186a213c21689ed1d8a342434986990f3e280433286691ab6135c28b875c986b002400189f1011e02340488f27186a1c944f28c8788b6410a61ac0091a1e283489e86ef040a27a260ecc8706b527a642783f9223909463cf8be280132824128870f129a000c0048c1d108e22342e584dd13d130765048251129a30742778a15001202440368c9b0ad632cc61a4c9b941228446668a0517961dcc3b88251129a30742778a150012172c61a879f0eba145c67190d6986b094450a8a11186a283442b8d63142930d65048bcb0ee61dc41288a15000627c42e5894d09ba02844b1871910b2117486e90d70d1642242944c1d929a01b428f84f909ae27e41288a151412172c047808d012230745008c35140a48345048ccd142209440048003188b22344234c35811e02444a68251001201b428f8c4509f1307634c86710da1094664d8a090e32172c4a684dd04a125760e98c348013282466a8a05001228344ae8823170627f24aec009141a257450a4009903e32da001c0030012307489e8cb799aa2814410918713f9307600180b1015e30743908885102930760018a09183a28146668cb7142133363b38bca983b25340018009183a01b428f84f90122023c3eb809110421d744d48e33245532de4408846983b30743b2913d19aa282450285cb0e1e462a60ec94d0012000c0478091183a22144408a0914222f2c3b38a05188b1f5c56e4c1d8006134c50485cb129a137438789e99a6614a2269c0b1015e3432004c81f0007253426e8a0d0006002450485cb0e32094660e8528801300244f4894d09a613bc1288a1117961d945068003134602c405780a1011e01ac4b1887d1022205438992430f3e335c3e186e90e4a27b41548a0513ca1db43b7902d0e0232dc7d78c1109fe08ac44982032351134e1288a110006253426e851f011e0234048806d13f213e434284d70bee17742ef89fd14021ae433242518006134c5064003941a28544ae8a15001227a41288a09000610dc6224003942a2534047808d012228440018a051ab61ecc6828856800728541288a0923722794128800913d2333400188570f3e488276fc8410da60b0c01391508007000c5e5857d0e6e268c050808f011a024434986a50d321b2450088410cca0b0c90d87770eba25143cf884d15c133365068713001227a4245894d09ba147c05680ab011e0234048806d0a523bb4281850513c227f41dc8c8d14023b7c349866509ae333427c4edf9346028442b86d71afe1efc0138f2e991b1a6433a86d084a300244f485cb04a2284488b8bca84a310dc7ff90b8801328341a982511422134c50a895d001232345044009942202c4057808f0122220c40888150e4a00243ec89ed084e2d42646ca1109a628543d48a1109a628544ae8a11142a42e43ed91ab10ad25763b2913d19aa282450285cb0e323b7a269c71316aa44f42698a0919aa34ea269c765227a30b45044251941a02c40578bcb0eca134c1288a0910fa1c4c40888150e4a279411a8cb684a32f2c3b2894d09ba024403685cb0ece1c64502852904a21e7c3ae875b15ba15ac28b850512ba27f2128c7190b96253426e8bcb0a5214bc3b98771091602844b191db197220ec3458685204e22cc44e8b010fda23ac47e88c91146323418e83ab1dda0944902c35b06c60d1c07251db97961c643b987710b961fb470c87190b96253426e85290b4214bc4d180a112c622cc6088b0111d6228c646923715c1)) (q (ReplayFast.packedGroup 6 0x2f2c3b28c0d13f21a14048808f011a187c7938c0500d70244047808d0c3e3c9c036806b07262782035c06d071a000c4fa806b141a18f48f4406d8122023c046861f1e4e000c4fa806b141a349c4fc872713e205041e389e1068201b45088bcb0eca1bbc1028cba80db01ac50689f100da22045df89ed103e187c125414180d628344f880af015a0504508888118c9050600189f5104224d44fe406d80d628344f883c5188501ae4f88091011e023430f8f27000627d4035806d05ce2794395814113f213d45a98cb70c72303437989fd13c244f466a8205075a2824502879d19e62854304887701a246744254141800627d417389e50e5627c4048808f011a187c79385f104ca284457b8a0902820e341d68cb113c22854064863324ad05064f8800313ea0b9c4f2872b04ca2844048808f011a187c79380af015a02ac05089630ae219c4341868714020d040a0820504fa09dc37786f3078608ac66a84dd1ab627841c18bcd089a0fe415f84bd116621dc4828665142a47f420e41418122023c046861f1e4e0d0400189f50e562bdc50485f1015a0d7c1ad8cbb01a20fe44f0884b1ffe0f0c0648877140a37b450a87a3028221622b8c00313ea1cac048808f011a187c79380af015615c4102827d0de60f0c26e8d4513c115c6048808f011a187c7938341000627d405780ad12de0d7c1ad89e101a20fe41e18ded19ca12da132c00313ea1cac048808f011a187c79380af015a02ac5e586850eca15c41a08c6f13c20f0c13e827b040a08ac1af80d104ca37b2637c091011e023430f8f2701be32ec2ff820509ba1bc2621c00313ea1cac05780ab011e482a2b8c091011e023430f8d2c85cf0b9c2b88c43142125be048808f011a187c793896f1975310e5e58765181a27e4048808f011a187c79383ab048e000c4fa80b1015a02ac03580690dde1bb411484dd003e040459f8c7701be27f44f086330a92189c0a54c0d80062edc4fa457185ce0244047808d0c3e3c9c1d5824713e2000c4fa8af7141215c44f68c0d10ee310c27a86f3109608147384c438122023c046861f1e4e0eac1238c0d16aa3354502887713f2212c1fc8d53040a1bcc26e882313fa0244047808d0c3e3c9c1a1835d01b22b344d180a112c632442ee8683103a1b847d84c0d8c3e3f3a57bc0b1015e44f444188148ae327c460687db142a0b9c123861f011e02443eb8571140a33547b645718f521c6c18bc6db16550b9e048808f011a187c79383ab048e209c4f8800313ea268c05089630e161c8c50482e7142a1f5c7ed87a913da2bdc50884270ae227f465b8fff109e27e4502876519561b6c6478c590fce48943a483110d4a310c18b8e5c98870244047808d0c3e3c9c4d180a112c603843438b3f1eae131c76c4af7979633343b28a0518de215a2b8c00313ea1c8c504861f19e6334c502853b19aa2742173caf7000627d4048808f011a187c79383ab048e209c4f889a3015e02b405580a112c60f3c11a8341070e0e0c081844d0362310c5088877181a12f44f683f90ae2118488e835d0412034405a814b225e18cc4fc89fd01c23d642ee82e69887000c4fa872314120244047808d0c3e3c9c1d58341046a0e1c1c181b110a61c2c4d180a112c62f2c3b98c430ee2374c7d78b2b0e0e1b7470c8067115e2c0448f90b512121434044846e98870244047808d0c3e3c9c1a1800313ea101c7a6835d13f2034461dc4f50c112bde4f88c3b000627d43918a090122023c046861f1e4e0eac38589a3015e02b405580a100d601a44b1823506820e1c1c18103089a06c425b84bf07f221dc1ae835b1422112406880b5041a08245e583d302921dc46e989e11656384436e8af69877000c4fa87231412187c1238827142a3f6c3d489ed1a8202bc05684b71bd612fa59fc091011e023430f8f27134602844b185fb0bfe206c34186871e4a0d7a30fc61f167e279230fc61f071a000c4fa80af01560894395827c967f2cfc506839f0c3d2cfe00189f50e4e20844fe8d4713e22cfc66b461f800627d430f8c9f13e220844fe8b3f142224d63938c768c3f327c4f8800313ea02b40558a0d0c3e1c2c395872313ca282449a8c43196e27e491a8a11046a30ec4f086330772054492a8103220e27b261dcbcb0ee61dc43428c9b1f5e2cac40b86dd187617e264dcbcb0ee61a144d180a112c61eac3d687df0da21b640d481d71e11310e64f89f10c3e000c4fa8723141224d4047806b13fa310c3cf87a1140a33543ae8c9b09ea1bd410f82a508ea362c1b38608993727f4621879f193e27c430f800313ea1c8c50489350f42281466a875d0f5a1eac39589e5134602844b189f90bba08d464d83b913c2325c08686a10c320e1c45d85090df2451a64dc00313ea023c0359255054a087c28b86f50a76464a621cc9f13e2187c385800313ea24d439589e5134602844b18faf046a2cac3838819216a142c1c383830362043445d89e108c20ee492a89ec926b000c4fa87230e5627943858a09142a1ea45958a09142a1ea436d8857140a33548d5461f941a327c4f8800313ea187c4fe8ce3142a334c67f84f509d627e462186430bba24d41dc821f193533fe30f89fd0d3e1bb489e8cd51a31338e506861f13fa327c4f8923519af31dc5084c43941a27e44fe8c9f13e202b40558cd30c860ee40758c430291) (ReplayFast.packedGroup 6 0xfe45ad51578ad234ca8a9c3f906d9452600e80190036269a8a3c3ff1e7144f645080529a570ed46955137859e0cea895c21f06dd44861138f6d0de9445e3e390dd865a203a4c7c7bb131d435e07a836c99831a7c342884119822e82868c67b0cbd432e40287fb05b5401621a843300f53ea6334866502da158403d418b88223ea424b8ae5180a0af48a4818b200931ce1d98c72a17310bc6ae50b787420e6c50e50a1944e0ecc53d4b538ce22d4a84fc2190de5085e10b836a8f2b212c423879500254156822909f20aa1ebc835505588d2409482a8ae122c1427e822902510b62e8c3578ae115be47c48b0509980ae150a632c44f18c9423614f801aa1071b6c747508196da213a83ac3f5037e05e2825c425084601ea821c431085e01ea7fdc84b108e10c45b64b5d8e562d727a0c8751e8132fe1b58cbf06e13fd616191a6818f0afc0634fe7872e0d2c1168c369fb70a5c1f74fd5871a0dbc7354fd18f8a1f1c00c4003800645d27e7c00322a53df6001915e9edb000c8b34f5d800645b27a0c00322b13cbe00191688027000c0094b6d80062db2792c003216d3c26001908c8907000c2414ee780063b9a1eec00307b939260018e489d17000c7454e5f8006397a721c0031c85006e001801a8033000c00c401d800600725dec0031779363e0018d8e9677000c59d4d59800635625abc00316ad2ff60018bfc96d7000c5b5479780061e5a59cc00316712cb60018b2c966b000c59a40578006015a02cc00300b101ee001807a960f000c5834aef80062bba584c00316113c1616190fc9db317842f18b249d13066c8584e71800600747e84e5d81a60d726b0c0030d7a1afc6b04e4f8006089484a86f30b1e459a720cac508b629f2719cce51c2320641c34c65873631926fac00322d537b62278c649bd7000c577875c9b17000c03d8d7b8aba19926b1c003003a3f52359c1c70d65354670d8f050dad351e28185c10a5934ee49a88ae9a671d843ad8301054934b6001801b003200744a04d2790da1d6a68cc44f1a1f0e6c6804d0d85fe0a92682c00322ae211a67fc00311023a2a672c2352141338e1e2888521a1335e0118565054d33560b3866899a708647234af7837a2bda666c1c7196f06fc3344cb182da0fd2655c29b0eb9327e3d98a5493db1cc44f64c9b8b861f9a63bc6db0e9131be2098319092931b614788ed182131962008349170e47148128e6507c60f842c181850ece304400a81f31ff5313632f8657035e432a08ec11d0125310e76a8812981b169c7f34c03822e024a5e5c1d31e712ec616a83ee97130d245244b538d2a1b4259fc38f18992bde0668176942b292c50c8a4914230e649224a0d8006006483a4a09a26e295a502c1190202054a4fec66513f3169c2c285d683d3079c0f4819900aa053a4fac0030036007400c898a93e3015413e49ed80aa09ea4f2c305008f000c02349e19b8220f24d1c8171d112416123890492df0eb4601408186a602023e9c003032a01ea3e8c7d1013a1f4a4b1ce931fe924d640c9146920b214c12546c18e2a2caa30fc041213d16be0168f248103214c0404571807e3b622abc55722f113660528f2e89230e947a0440387461b02132c5b91c8107e638f8e4e82831b6c636411f81524202064c041210502c640f8df4815f0adc0fc40ad85fa3df2055c5af09b102860ff912a8123033408f408f8a8e16a42a5408d8006006c00c801d133501ae0018bb0808f006c0234069953e2b2c7af8aaa800701ac245861f000627d4034870b0e4e1cac3918a0d13ca39b4504831b195608d412a82050dea137427a853b019101b611486f480d301b4508806b09160244047808d0c3e3c9c00189f5015e02b4055838f0682050450680690ae227e449c8265024a18cc4fe85dd1f1a02c426e85fb1922034434184030dde1d9489e8a0901420d6448286cb0d9e32640818149079609dc115913f09221c343f7490580d635ec8f2849a81430244047808d0c3e3c9c035838f1f1a17741a08939134602bc05580a112c60d6c20690991c1e279413b822b227e115c2478d7b15bd100e048808f011a187c79382050dd63072058c091011e023430f8f2700d60e3c0a08a0d00d2000c4fa857113f2099431989fd1f1a17741a08939134602c405580a112c61bcc3768545040a1d9489e84fb06b6100c5048615081a1a0c707869d0d96479456f8457093115c60358091011e023430f8f27071e0d0400189f505cf13d458c86f284cb01ac245861f02820f344f08091011e0234793838f068202bc05580df19760814379827d09ba2cfc4f240698282000c4fa8b53016202ac2a584dd019201ac048808f011a187c793838f0a920d0424580af015a01a48538c43079a189c0a580d102020d7c00f8205232903260358091011e023430f8f27071e27e424589e507962cfc06491ac828301b4508806b0c3e000c4fa8d271a1e28240a082050dde09944f0863d01920f244f2831b0e2232aa132c141040a1bcc26e8091011e023430f8f27000627d469389f901be09943188b8913f909960a082050de6000c4fa8091016202ac2a48821214d0506035806d14220244047808d0c3e3c9c00189f51a4e27e41a0838f028232ec4f04141800627d4693861f0c7a03241e489e51a1e2824035831b0122023c046861f1e4e0e3c38890c880db))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae400e801913ea452417989a4893b2c5c97686648903120424f92f5093a4c6c244809d1ab6199441086c6a56b208495a516b94da2aec8b58ac6a65b2afc5498ac517062ab27b3ca8b147e2a947b38a26a6572af46a48a44a65321043428a991bce2a6a993cabf15962a4c6bb8ac4a6474c9c9918a50a64f0d04040932594d24a4c6b853239492295496a8a4ea637127497a8489013a356c24086e9089a19943368693242221ec98d885b262329c49888acaa643216c98e530595764c14563531da63a2b2a98dc6930e4a216c98d531f8db642a298ecabf1542466c562413f827e09ca8b8d17114654c6e538834925794c665368ac9120a290a7c8cf9114b94c5e2c384d709f14c565658b63158545ae560916b14b14c4e3d48a6aa6232afc562916b14b9127624092f50dd2482c22684dd0e1611dc156931109ea13dc8d68155242221b4411881f10de219497782450cca356c2d392ed02d601ec833873506620b6c24e8273259a012c1a08b4914b2293452a8b8314a14c4697a86e9089a1374411881f10de1994334858709ae055490884f90e561c8c934929f1faa4bbc89982f314c64a5c5275133a26628ea977d00506e112069778480a61f29b452c834307c54c3616d807aa61729940408a50a6132a4c6548aaca60f3dec5165305951e35dc560530381de033a7b3c5051ecd4c067de8968a5ff2afc3b38ac4a5df21bc97752fd95322a545428c5b15354bee9498a6525f3325c50d52f794ee29cc62d8a7ca5eb026c6ad92b8995f0d0c65752f3954229c455f8aad14ba0d0c76b4b81970225d2978cb4714f54bbe3348665037e356c04e847ea15308d485452ed9ab6135c04b52eb872a2972974c7b315794b9e5328c5b14c14b961de836c8a6f14dc2c585d4a5c732a455452e18032009296fc23515f94b76567838f14fd4b6e1cd8a74a5b30d0c63f449f908e127c42752d7832e2bda908c0cb24214b561a48ed6a4d349a456352d380ee01e4223520ba416333400d82ff00d61ba410152d1948228a43298aa6a59f2b045478abb18b62aa2966d2b1158e4b2e5488abd15562e0c56152b1a56229ac5e98a56a5930c0c963c29d04054b1623d847d00354b0e42d88590f5249ea960ca6d14c625bc50d52bf860e0bfc3ae52bd948e2b2452e83ab1626291a95dd28915914ae60e381bf0ccd4ade1258a6ea42306540bb520b8136482c04e921109114ad63858729049629845388a65251a29a2957d2af14ad31765568c5d15254a3e5658c5915794846908920b013a026c00f8aed217a05dc03a8195032e064c154928f256714ec302529786862f4a947c6e9251e207c94b8734a5634abc5e98a6114ca316c53452af94a2295462d8a4c96932a345a48aa6a52f080c432826104be130423f5211a416027404d80230dd24a5c2ac85670b6213e43959210a55b1d9c3f452ab829e05440cc8100a55329ac53e8a571ef628a2908c24324214a9e2ee8f4d14a14a9654d85dd154d4a8e40e926725431b6c54c5211803e080c154807524214a7e5638ac3157a291494ec7a125371b6c360529994c229949498c06a52f482c04d809d15d6122294acb6b109d4a4e53285dd14c54a4635e866aa417027490590bd07da1ba4947c72524b14a362828140996b1a4c65a528b894612844085289968e2aea943c7b315754a1662c8abaa5070ce44448810a417027490590bd07da1ba4940c72924b149fe1df8216a4ef2a4493b8ac2a4fb2b2c34f8aaaa4f72b1434f8aa6a4f3141455252779556316c55e5275a4da1852939ca9315421a1465c5271958a316455c526f821a38f671e8a26a4db1414546526b813a49661218202a4af49ac556520ba4b2026c3749257217a13d427b83ed07d205b4101807b24160b6c1988734a4af496492b86b7104949a69348ac0a4d70bcc55052699576466c54e52678d0a17da92bc6e924ad4996101872b0485498e34f8aa8a4c3213c42384271119497e1b58371077a03fa92cc81f24b1497654a8aa723362a9292dd043109d49663749259217a13d427b83ed07d205b439a820300f6097c16d52598dd21af492bc09d24ae1cac121820307da19a292bc02309f2161c332525594b6295c52a919b149d494e1a08b12a4a32b94922c83d0d0a29d2921c43100f548de29a858b09f1421e0b6819d07e939de843881d08d639da915cc3301c5488e5928382a44305b441086690d261aec312861d003239c4911922107e1488e00c804307f237d40cd819d1e4e18140a58341134a25bc8a050ab8536486c855807aa44332d47c7521b8ac21e1c3ad521580f61584721520d8eba1e0459d8cb19bea32c2905c303090d481e0de80cd024547f603b8079089140662309018a3e308941db8372a3d31e8436d870d0e0147960e886d3036604da8edc233238f1edc3815065845e41927c7c01b1f1d46e61a48371085a29c28d6d0bd1ab619b28d5d0bd0cda356c30451a99022202c17a82c70e4a0ce28d3cc910bee177c551519d80f6401486b51958e4a393a8c9c7e723172fb429451878c5e2f2286dc1d903b6436a74dc18709b12f2e5e5849882b3056474d4ee987623ba26b2c0f91ac9460e43a8794a2f30b0c8a851758ece325279dce1921f23cea8b6c8d502bd45ae2038de6a2d32dac428516785f220427c7c019003a256a0eac1d51f1d457e47488aea2b3) (ReplayFast.packedGroup 6 0x2e2489180cf020638ec0f19189071a503454f8c991555448e0ce9122a81b040c71d81e3097a0fe40fa8cd91471502e07792ee90d32bb495184f30cd221a443093bd0eba501403d9409a79e4e42a02c07502d6500e04a82a49fab4ccc9fe8fd515a24e3434282f326ba4d227eac3f9033a3f549ffc1f5271b27dc4c08a9b14ea37b453152a78d0a2a52434caed1046120443887cf0032006c43489f499b7336c33252a3a62e127c9f6801aa3fb1c8c3e193bd093d405e35e9017131509c624093ff04e2137441186e923fa14ec29e872b09e64a7c994938d1ab61af4334921125de2e249519293254e101c52753ef9ab6027403a816b0552080c976538d87f2199433693b10d26218c90392ef271a072c36986851076298c86c8a4ea71b12ec0a583cea3fb4c5c27c87350cca19b49d880770d7a218c9f7939123fa0cac25c84bd078636b2138c88f280e208c374940304e214ec29e872b253e50149c654079ab64f1c35e8870a80b199433693b10d26055490383710796053c50a4271a62e13e431f92770e6a199433693b100ee4e3434990bb02aa2bdc1b882711429500e1fc92d309f21caca00d329253d4ffe41186e90e461c9498b84f90c7e016c332866d276201dc2c586930d7a05549c88af70f96218c408832f25a6079c1b8814b266628549c653fd94da4fee5218bd3935a29fa50acb8925f628546b88bd3254e4fd29fcc44f14f94fde088861ea7eb113c53a53f3a70a215a9f8c863108d4fbe1db836e8cd705dc84685b90cd54ece9f68561277a1d7414a93b2a7db1d6c1808760a7d71ea49f4ce2f14d54f9e14a8095047e080a9f2ca5727c70e541ae53e18f9e4ef404a53df95862aac5cf8acaa7bb2b0c565939f16c54f6e10a8202a7b329bc5738acaa7af44bc0a783c303cd4f5604c87d7275d4f4e04c87d6a7a329ac66e8a56a79f1f3c14a875ca79b4e440b88092a7973cd403d53c984420daa9e3c5b31ab54f1622d8a5ea78729c45658a5d2783101c1f253bf8c0a4ec42b393bd27660a5400c8f8f1a5a251c4b3824b179239447f453bda11a1d729ddc1c5019d4ebe0b38171275e01ea9dcc6bb10494ede125885714e14ed65418c6b14ed4ece03d82a501e202529d8c665038219b29d7cf3501254eb69088370a7572aac6038a90a7530f941f3933b089e2a029d3c893204d2e261a08b88a72f2a949cb8ba0838307049084e59869239629d2c6110e094e8e3d99396a7430e7c51f539f88ca29ba9ceca6f1dc62af29cdc24105560c229ccca6f08aa2a0295dca6d14fe115495d539794d2115453d539594da119495d5393865e20429c8c01902ed4e3e6d684bca66729bc5638a4515020e7c2279332a71b35bc9c5c1f515314e264318810a70f21649c2c7a90f662ae29c1c3bb06d94e0653d876714f94cfe26b8761257e2b741f6866f038e4cfa9bfc69f15494df6735937b90b2327c5a39379a4a628fa95eca5d06824af29bbc0910c514dd63b0875d0ace1e7c42c8f8e91571af43e688aaa6e71f0c3ae5371980a2aaa0e1c1c314194dbe96f8ac0a6db1e8464a536b84964da65198a4914ca194c50d530ba6162ab29b3cc6b14c94d965368cdd14b109c60a5827102994d8e1cf8b1297fb22045fe5361849629c29afca87154a35dc553535d970e29da9adca9f0bba2aaa80bc095202d4d6666e935794ae303c52a5355993e2b9a9a9ca9f19222aaa242c09b09094d466078a68a69f29940868a1aa69b40148f8534b904614629a4ca63252617da9a3d00506d54d161018094a687298c5508081149d4d0643b8bfca67f16e400e533d97ce2b2a99dc4070802292a999ca6f1fda29128b3c30722cd482e802836ca1e329bc54089ad1489121604e8488890311349058481090a1ba495f90f109de3334999933b2662025c99c533ba6664afc58b8fa90cd2025c14d83e90eba0b6c3fb87d6a66721bc99950f189024afc242920b089a4cec87881c726624cf42759320a67b43c40e38481257e4cec905844d262e1d6c2dc801d267143c699d8481090a482c22691bb162e19944ad93170e4643c299dc86f090a11f423a8481257e1ba4905844d09ba46ec58b8665134a025c4cd8561262e208c80a872b134e39c44a385dd07362c4c2fd834101a23c9c99acdf506e14cce7d4829b10da1d72242c48509de482c6668481257e4ccc132844d266a4ce600c9320a66b3334240920b10de4cce95f8669266e05dc03a8d0d0eba21b4244448589024afc90584dd2666071c132801d093e13cc99a89f5108e4a542425335838e006400e8693089a4cd480bc019003a269435c9016a667120495f920b089a13748dd849f0a7614c439584f30e4e1c8c65b9337008a251c4b380250c524ccc7ff929507f23ba44cd5337978a0062999c9a51316405e17989a6893f4c5c24f84f890d346ec4d280972292177426e9266890b21a4242449f80f234ca240c481093e213c1f4842f0862405c03d449fa4161204226849f09de46b424e817510de4c865f8895aa61b255c01292df128d127e90586e909024c3497a844d093e4ccc24e869326624bb499a84ed0cda0fb41f4816d00f60b6c19a9320a66b216c4ad5333893e4bd4243530d813a0bfc17c8d5b232e19b404a83e902da13b49865331803216c48cb532fa4ae2b2a98dc9a5134e32a44aa449fa5ea137423d849d0d7a)) (q (ReplayFast.packedGroup 6 0xdac1b883d101ea03ac03d8fa7052a3302066c4f31cb614c429d86e90cd218a4066804527ff423466040318ace00c29ecc69f14c94f0e54093439d8a2b2a99bca5d074e2a0a8a7d3d52421381e1d3818a9bd701ec14a832505b50b46168844881b737ac09f86e909ba1c2c70387350cd613dc8a786931c8a1a4c80283f90c9241b49ec860501b61d7413f82cb00f605f499b93eb133a4bac5b4cb8914e22b145658a5d27862da405b835ca66f4d0c5c4885716924cdc5388ac515964f0c05b8b6881b71a4c5c487370c921e7c71685b91cb618bc3eb89e500b20b741958273071a215c5a4933714e22b145658a5d145e40c406d8b3d1cba23b482f8b68a7b32e241fc80d1033a1124165875d0f3e4cdc9a1c85725d54cde42b835d14b9453e802824709160fe433286690ace05549ea819724224e44224860505ba0cac15782cb104a1d74317879f13ca0164139838d17122d24836934310824cdc42b8a71158a2a4c8a7897ea68729bc565939f07c54cde41f88410b064cdc42c81b50d161a8c608908915c200fc383533794e22b148a786c90fd94b5e42b8aad20522a4a335d31709f2127c3ad876127da01dc00f866b01361f5a703cdeb027e381a6f5d2d3027e1ba426e870b25ae1cd427c824708864b4c1fc8737104a396c6f580f319d60dbc302838d0c3a19a499b819705ba111c15782cb0eba1e7c9a18a6d15ce2b229a1d30127b241b441f88410b061a2c4598b0111fa25243bb93431c6229c49a2cc6515054d0e74a906d0d921fb418e914d019206d42948adf17322a4a6f5d129217a37aa973c0951f4d4b5e969813f0dd2137429d853109ea1cac999895f1cb64b049fe86b708860fe46f5862500324fb433180cf01d639449ff52c18cd24b5c3144e5b81364f5435d86689c0f0fe427a872b09e640149a181f5256d37ae660908d0596500a660c75d13ca4d143eb495fa65e4b0c29e845514de298c6608a648a7b29d454082f314ed04fe09f9341108e213c6388deb12be502441188630cca161c6ad80130b262e2489480b302aa0fe426e870b0a7a381c9608e5b20da4b9c5308a65170629aa973c3e3281a113c2f38a769c0f2e247038d711571381e5c4906d24f2381c973540f98b6299293cca8b1dba49e42944e07903a396c370940c8a7b14ec29e84f50e56381aa04c6690cda1af46ad4e0787f244d45c48155032e484490381e71c0d37ae09f884710c637aa9fdc3e527df0f849f0c1ad02c137ae09f884f108e19a433281970b0e01ec16588611bd54b065478aa91a2a2b02882c0b50a0613fc5924e0782964b041f193f527f24fec4b78a17138a287215ec7ed057a1f9a66dc3e507c60ba4148425f94ca4a9c66e413f890204fc35f873f12be1cdc04c86e909ba1c2c88286690b0e059c0db8171275e01ec049879f0eb20abc411886104064964115826104be1cac25f82db09f20fe4221836f01f2381c66d92cd95862aac68a8a909c0f2a3c6f68aa899b742dc9808cdb14c229946f6c5050e0d336e836902d107e21042c180671602252c3bb8e951bda399453b8a7308c23f4c814495f8d7e026c8d8473f8d7e026c88286690b0e356c3e193ae855b00640b593cf00f509c62088a5e84df1f0c438413f84e213d427b86e909020ab4576873f1046336c39a895f04de00643e793cf27660cac3ae807b0c0a381c0b5813e84df1c2c24086e904e213d4156873f1046336c39a895f15da1374091826f0cd221ac9de8cad804a269c68a895484df48440bb8605032e064c137864492bf2bb444792cd00321f3c9e793b30eba21c4056860512be198c09fc645195a04fc06752cda7c23e9e738801b1a5a27d40468025121e24cc6324b69a04a20fc42083e507c2160c231889d1f4d2d265b489708e7f09c41568aed0a6e1ba43e193bd0eba1cfc3348863102246a419a832f05491cfe3e1875d277a5014a048e48855b09c427a84f70be21ba424084dd0e1646b40aa92110c0a1cfc41187350c8a04946758b8922d641b49579277072a37bc96683c3055a1994431891300f605dc1578331016612e41fc883f10820d742c1940e9227065c48942ad8e1649dc26e906d0e6a1ba42408d5b013a4fbc03d8177055e0cc400f80b3048a0ab413982db00960fe45a4883f10820d743b8940f831e3f329f7c6e9032e064c9f7825f096d4b36221837117124b34a07927684df0f0c0a4826f096d504e43384bca81f503ca08ca6914c235dc535540fa7f24cec6f38e5a8e7f09c427a872500b646b490886050dd2120439f86b90d7a191429b886310d6481c408941102d6503c1978d63003645244aa931f12ad504672483292721503e0cb819306e239661e581488e7f13d4392805b235a484430281550dd2137438586651ab6501c411809d0b2621f490382430c8a4fbc724817703ce007c0598149055a0e3486583f90e7e29bc72c8a808e7f20fc420906d0e7e205c40d92a30bce396ca068a61215228caa06c3e307ca113c2308463051a25e44db8ae2a547299453b844f22651cfe951940d0d921cfc6038a60a81b1cfc7c48a608e7f0d2472d873f10394a8e5328ec7154947f600d89f524ce26927ead2df147121a654a8c07150909c6374848109ba208c1388aed23fa4a8c29d853d0e5613cc66d88690d26218c4358663277a1d7480b8019279e0bd403d8fd52816) (ReplayFast.packedGroup 6 0x465c26e866510d61af44319017102246a400d932385ee080a98ec7c3242914660668bc109024c248cb851924be4b5c98e525fa2de025c8fec75b27da1f5a28cc0cd09024c248cb8bc126461cd437484f900ee497c1fc858b09ba1c2c411851923fa4ca496651fd91564fb48b789a5134e024c2ee91fca6471ba439584f31bea4cd41f783f10fa60a6c14b8967128e4c2e4ab929d00494c262c38df50dd20fbc1f8933502ea1f4c14d829725d938ae04e8e2a85974ec430240cd8596033495ac829108d45d69c28ae6a29f4c245505035a06a29ba335c0811e52295a316d3612616092c5308a3314d6141411a84478f521c1a136d38504d90b2e33584f7019a1c9c3948721285e0b2c22392b5229e18ec316936aa29f18144108033229e19a402d86c7037607149b583c702a1111e165866b09ee033439387290e4250bc385844722ea4cac565517598ba45d40409322a6d34ec48d68d5b268f026c90852b58e4e4ad28baca3314e229ac52f8a690f5245d2223c821088e18ec9b55323946226b45254447806618148a7866900b620c489a86c7037607140a8936901023172165c66b09ee033437482cb07764d1a165c66b019a1c84a1782cb1ef2111a969ca7b135a28fa223cf55088d3de69f68033199d0b2e066942f0dd21c8433584f70596356c04d844698bb29c47bc8a46888f46b4908882f0c090b2e2b3882f104220c4302836b01f6453c2238669059638b43ae466b819a1c9c39086e9285e40543358727262e1ca4374870b25a6317439393170dd20eec9d8836ea5a71c9c394870b25a650c462ec82126463172a18d3b106e150be40f80cca5a34b4452b542d94de298c1798a64a54f4a9c555542b8d0a2b0aa14c7ad15c1509e9968a6ea84b2b9c53651af94de2b2c56191af1501508e66e8f2914b9508653a8c9114ed50760f083cea8173374528532d908209c699d827114913e9e5358b8714f9313e0498fa6827f21843ae40cd827e50740668847109e502c6278a6d15762b243d9932d09ee2daca0fcd0914fd4cb65648abb262e4cb495dc79725754cb6560866523731a4c6474c4f827e50740668847109e1c2c62784f700262dac4468725277d313ea0586e9262e13e403b932d0e4a1e5c6bc8c4f148e2a0c1d893b11ee246e4589532d911a10dc25484af25ae0fe45388aa114ba4cb41a1896f0cda4ec43328a2f15ee18740a64ee9a4c63ba4a0f8a329dd302045258a3108aa3ba2a0fca5f08b63ba2a0ec13f019a211c427940b283a1c9433584f716eb211c5ba884e9a5309fc694875ca83b211c427940b07f21ba426e870b0e6a1e5c3fa8e250eba161c2b393170596004c7248197033a19a4302906d049629845198a711492297ca0e862f1436116c6cd541d94e225d434986c714ca068460390292042141440b85e90f7a50662b88704a81713cc3918b7596d62232066c13f09ba1c2c0668b750e461c94a058825283a505c26e8825283a4ecea0c87b327655076509899d13b629c45648acb148e2a4c1259187073e08d41a48a2f16260134695846308c2351c12c852f15be40b415c85c51601506e55f8a4715264c7c556540b96ea1c9439180cd027e1ba4385940b282e502c98b8c4f989e31eca0cca69262628faa05c4dd28164d82a0bcabb1a92290a62ecabf148e08d462e540b95962a8434285ff28162102a08d32f189e5032971d2e31539503642b87b3276b2af455282f315314e2e9c58abca637006498d53a390ae4e8c42d4b75819a04fc9da940d16ea4c449ced385273a2164232941096eb505c27b86e916ea1cd2a0bd417270a5052a0bd345159150369da931d281e5032a0acae7278a21625bad00516e9503e34980db9c5e036c534540da62e1992a05c3f901a20dc29a2ca13133a29c456293451595500e52f8ae514914efe1259170a76f2bdc33453b58e564b9c9c2870b27672b9c8b8536781a204ca973cac515922afc94e8a46a5af4e146fb526394d6020452b4f719ee229c262ec6db18b94236537868514c53f469c28ae71eef29a4530940f14d5396e9318ac89c971d9c8e24deba65a2b224bbcf771541257e9f5885681b7323c53540cd827e1ba4066872501b613dc01989771bd61d749de895f0cd200cc3638deb0eba18749df48b5916a22ea6f5c7c71fa2006c6968f8f1ac64c4c4b3497781b613dc09f80cd0e4a1c8c3748977275e37aa4bbc09904863d54385879f0eb225dc33486930d764b5a6f5d3b90cd125de0b882030125257ea028e49052a4e4224fd1a90eb909b69da8d0926cd036e0668723262e127c3ad87610f8a3d5484640cd827e036c3748481019a1cd433584f7006625dc4af888704da20946f586690c3a18140cc807b1c960cc41e184b89bd748443308dac84db30c413684bc92ef257c6f586c712ee187400c860527da03c49d9807b0eb20bec16d4deb92be19a44bb801902d637aa4bbd3ff25cd257e72d8824819b0334019c5670065033624086e9027e036c395895f110e13cc4bb80cd0d8e18949db801927da198c067940300f6502c0748199079e30c2a01c29527ab0c9c16d53b7a7fe256c4a08967128e4c4e1a4839f1d8525de04d809927aa1f5c6ce84bd037619a2066c13f019a20924afc4f5027e13744af8977027e13cc26e84f50e56257c72d80db0dd20334349940326c2092c98993b6a807))) (q (q (ReplayFast.packedGroup 6 0x12044279017093a3f6ca215017903e1a4c3908e278e4e4fcc9934cad9d56465c4ab919712b61c2c3948cac9bef31ec51f4cad9a92251a28cc73f019a32b428c8b170cca19a47d4817307d60b5440f87210ace4ffc3908567012a46d228cc73f256a14646564d5d833a428a28cc481019a1cfc28c872725064c5c2c38663209620bc851819d0c0932b60668481195a33066ae8fa8995b1cfc40f8cad0902033480b8f78995b1c8439f49e5a63a37dc90a473f93ca1cfc066848109ba1c2c374803319821c943958e272506161c94186631b7a32b4723d2830cc636f434983f705360a8403d819d1c8e4eec9984e47804a2e744ad4e27a58e4884656c6b91c8e32b2660c6e913ca1cfc06684811c4e33043919285258f0a8c6ef8202a50b00cc9428693202e50ea942c6930f861afc35c8e47277a269c4a389550a0a339440b8c0699831cfc7138fff00661ba44f280cd0902137439a84f5198248868fe90178cc60fc2713c9e50e7e0334240901724424a0c2c38e26a50719b41f58760a44300cc06687c30eba14dc14d921510c6109424f50178dd2279439f80cd0902137439a84f509e6410c0198cc123fa389e3318dbd00660fdc14d82a100f648840ce8e2727761b1a660c6bf1c8e330480b4e478d7e05d458593309983397c723801a93cb146439f80cd1f520a6c240870b0dd24a0c392872b07de091c33285670cd205cc7d4829b0eba27943cf82af162e0fe49f393db198239c4793803912aa208c4d38505223a369c38081111b754a0e066873f1f520a6c24083ef0e7e033433285670cd205cc7d4829b0eba27943749453162e0fe4211944b1336262c94184f503ea2692941c0950eba1cd43e1895b08b64dd2885c23f061141ee3d98a3e9bd70ca49c44bcd8f9621f49c9473f819a146426e870b0dd2442c00f8deb0e4a1c8c02d873f20f61e5c42783f9085e10c4724944321764c5c080866d1eaa0fac101822b26461b1c1e5943302a649ac9428c5914aa2a645e68a26a4d75154564507b8dd2442c6f587250e7e1c8c066851909021c2c83d8eab0cda3d54935829707de108c41286b70a6e2224941526b82da3aac26e8e4900f6162c99792c70456377ca2b926aa65f1a4c35b940d265d515e0b6805b08960fe434988252866189435b9283095e12a40a8936b28ab29745508a2f068225ba991c09d048549ae55d8c5915911cfe066873f20f61af44318537250541ee33294431ab60a5c9354deb819a442c28c848128ae498437484dd26461cac83d94430d263aac3368f5502da01ec27b9455258e1adca068deaa8ab08fc41286b7008d510e33286690b0e49c60b6807aa0f71c2c14b944b07de08ac1fc842328aa510c9388b9d20f5510e5679443270a21645c5945988b629eaa21ca13133a276c52e8abf1596510c5c553238dd21c2c39a84f509e651643498eab0cda05b403d829707de108c9f99322a8b31c2c334816d00f60a5ca2583ef04560fe42119323270a2e2c9c55457819a442c3748519090250240b994570cca1af443192c70036211c6ef823f07f21cd427a9400a8af50240b6882303d61ba426e870b0b0e356c03d809d0b260abc14b944b24b20fbc11582470e560fe4217842328aa2b3c95792310682447401e8383041e06c4472906d15c2115c1788b8b14f5515655d8ac12613379c563510b8dd2033428c84dd0e1612743498eab232e19b47aa895312ae05b4a2a87250e46251c4aa93090db624cc48780390d263d0435c83411316269c2829017103a39246bf85e90bce0abc3828ef7221622baa2ac0cd093a3aac8cb89570d2651540128c8f12b55156066849d09ba502435f86b902ea05b44d38967004a255c5c1895509ea13cc80b944da89a01eaa29c0cd289a3ea2a28cf8f289f2f5c046543ba32e50ec3ad507195be17a4838544d885e213aa25c297040551265498aad19fa28baa23c3411ae151165cf8ab884bb09741844f1b9e3622eaa21d443158a4c1454154438f4621540c58a7ca883309c539543fa8562a6a982c4111bcd497698293b5259a49741798a9b17062a12a1cc07b08463f6a8dbcab914f646dc51f4dbd85460fda4e4cdf51b7a4cd228cc519019a272437484f710623d724e4c0cd0a3227243009438a87b108490e543b8f3e215c4ad54398dd213dc99a49c98a32181407980fb01a22f240668bc1090227226bacbd714f527266ba870b0dd213d427b87251c923d746fa82af071a0fbc14b829b12ce255401c890f1266262c24e894f128e255c34986db009a34d48138d4723b6272409c4d758e1613d427b8df500f60fbc14d829712aa262c01289570b961e846ba5437821a360aa1ac69318f54c2663d895a8a33033424093090a3214eca19882f0c7d50ce30e8664a8630dc40a3836aa51b2b2c5558abd251a2a42a17c23f258d50463428a98a6d731ec9c5528380364b1c72382f7102135ce3ec92828a3303342409309232e1ba428c87290e4e40546f1805b00ee19947aa8821106242ec8c48d72a6472b2c5628a4715062afc97f936ca58f4b1c00d4df78f3e215c7c745198dd203342409309232e2f0426e85190e461c9427c807700f2162c8e1936b1bee504433286b726461f647238094a64722248d4928310224c8c04a4df7a32e48548b7879f1bee256a8e1c421210a470a9b5c73f0e4613e42c586e9019a) (ReplayFast.packedGroup 6 0x4df4a0d85f10db62b2c5238ac913b6267450986930fb6192430586b70d763e3c16e8d7f1dee0e7c11a8ce51716168c27f879f116a3594517804d1a56354412c85bd06160ae44088b01111223e42458320a6fb1c2c52386db1542476c56589db133a284c34983d31afe3bdc3428841107a1b4c3b79151034e074c7828353257928562388a14986330c458d87230e4a1c2c75ac69310ae216c5e387b3140626345458aa5147e40842828d831d6a301a7fec4171ff930c658d80cd18623b7e30e860298631c8c58d8693186135ce20b88409863215c3d9885b10ae0bc474989cb131a2af45458a990d0a3b7c6244b1b8e461c94066870b26fa30c4a0d8a47157e1b6c56491db152617c4324860b046a339428184ff116a359458d8a2e916b291c11a8ac9073e276c5098a5d257a0d049188d710362030445a4c31a6fa1c8c39280cd186235cc946c6030c1203e43224d738e164a34332854d1ae6280c4c68a8b154a28fc5d0869f0a0a1ac46c18c0720423ad60d888170bd250626b9c6db0f661d243b787b3028231645a3876d18d6215c17689fb130a294470c908898634df40668eb5162e19a4332860928761c8c9be80cd1d6a3594385872518622a2c51f8a27046a2c6e58d8d2a98633ad45a3844d162e4df40668d650e4a1bd433486650c1205b46d68d7306ce0da46184eb5a6fa033475a545b95c223dc1904eb58cd23c0475a543b8dea089c10f87d30aba259a9bed43b09161c8c39283d30e164df41a9945b142626745508abf148e2a4c56582350d0a1b6c420883d0e0a1db4782818d031217fc29086d8a8b72c5c332866902da470c113821f00f615744a38d4912ad4df6a1d848b0e4a0f4c385937d142626745508abf148e2b2c52e86db0d0a3864420883d23b60b0c3b68b011212516aa31c209068a08bc0fd545b9592297452383ab257a11bc1a0823503620e1a9bec7250e16505c3858725019a4df22b1c563012d4df6995937d28b65042a30c56300394df637a89b1265621041fc83ef089a4df2a2fcd7d235151765508a5d21fe2a0a9b5d2a726d550ee39280cd162e1994334816d28761bd46b9c227043e01ec2ac855d0b0a02546b9545b98b2515e3429388a8ab39b4a26545387e20fd417f82a6879728fc11a83caa89b4bc442c8c9f168e280c4e5898d03162af2a1dc6f5136250c41f7844d2875494e5228ac71502296c1d89252a8774af494492bd26f72b3c9bd543185aa112aa16c39f24a5508616a83f2a82700740b9866ea81b2a4c4bf8ac4a7ff29fc2088a58a7cf1a7459353db88ca3dc29eaca6914e2309c52f4e5980b639629ddc01328614eb651d831715494d269a48b8728414e4e6078aa4a71308d451c537594aa301453d536b94a2301453b535397161c1c2828a8aa65f1f0c56e53238db61c1297bca81184e2af295ac049008a18a28a7c33520960b6a894ca4725be2afa41ad04b07e51f4625e8835096d0c965308a37135a29ca0a5d353064a303c9da40cd819a135c0a592b50fa219927b3ca6f1556320454f4e3594ca43645284e27a5ee29ea3e8c14b103e033426b87d10e7e052c3498e269bd710841dd8c2f87de0bd425c425da096097403d4a15865e12f23e8c7210297033426b814b0cc914f689493ac87972a2c51f8d2b144d052e06684d70042052c1e5866d1eaa44a44274481a746453a1e5c14b019a135c240870b0e7e1f4435c83cb142a137427584ef064a14f49da942d1c964b3250ac4d71eaa1af400e8023004219b471a80750556064c8948a1509d61cd250ac2610656504a29bcc2f14410f2e3e886bd0a6e033426b8f55003a1ae439f814b004219b471a819322524ec43498bcd09ba1c2c37484eb09de1c9402d863f02aa0dc490393330796054450a8f668fa31204066814b09ae1cfc011802109ae19b471a80750556064c7aa912909ba13ac2778deb0fa14b1e64b8a2e8fa31a4c3e88735265e007413093a3264d098619584b704c20c226f5c4ef0046008426b866d1c6a01d415581931eaa44a434984dd265e00746f593a314e22b2c942caa1242a2a0a940ca7f242b1a145c34deb8e4a0cbc25e87f52429052e06684d70cda05b40a584ed2899052e06684d70e7e19b40b68f5502961af435c801d0a6e37aa92ec10d2461432e5558a9f0bba4eaa6f5c4dd09d613bc276807b1bd61c2c92e4deb8f9637aa6bac85b1aea323c7204325953650fc6488aa684bb0a4c9ea414b819a135c39f814b0fa219b40b68f550d26120426e84eb09de13b439a932f00f60074192825d07f24dac993414b819a135c39f8f550cda432c0a5526b88b629fa865c16d0902432c1f588050fea008c26e84ef0e4a4cbc00e921584820c228daca8b153232a4552425d8526097416d50cb89ba1ba427784ed265e01ec00e8293219542ee1cd839f1469405e17a83ee8297033426b866d1eaa1cfc0a54fdb85260fba2d5c5ab0b722042656c8570f6635d20a5c16d0d26008426e86e909d613bc39284ed00b601ec997801d05260ca416d83f91bea108c08085370d8e42ec408861d0c4a052c3cf885724d51cfe7aa803327da007228cc32b2215033639f80cd0a323f6c65686650cd21274a218d5b07d60b5404e9280995b1cfc40f80cd0e7e3f6c28c8eab0cda32b41f58f550dd21ca492c8821013a1b1a656c81f19593f6e28c873f019a)) (q (ReplayFast.packedGroup 6 0x1f6c3858edf14e22afc36d8a93148e2b244ed899d1426506c3058349073e08d4589846308c2113c6b88b8b19ca0e1c3da84ff0182406404588bb112a23f4468828d03f6081c08a83211e593b7e3fe87250e163b7a95ec7d30cd14a461cf8a32a4bf1b940664edfa7664e5275aca551a9228c24f4ccdd14b91ff640289e90f0e3c943fe816d1bea3b7a3fec80513d23c943c487870ffa3ad28d9c45b15013ad60b68eb520963b7e336875707e93ad63b2929115f61a4c7d44afb90b6215c3d48e4093d327a43fe88050dce1b943858afb0e563b7c8d9879d00ee16248cb8eb5238546ce21082cd18ee468c23984710486512c986850f00393b7e8d9879d0b123b7c97351b388520b341f7844d270e4b9a57dc9e90ffa201437386e50e6a018457d879d0b124c9c76fc6650d2635d275ac6032866209257dc07900ea448421482cd266a0ef48d183ef01fe11344128edf270e46cc56549e9900a2bec4f487fd0e564b9ca008eb518ef108c5784afb8ffa2bec3498c7727e62b2a63bc3d3283231da57dc7fd100a2bec3ce85890cc92bee4f48423100a0b348d182d300ea1ff439a86e515f6182430180fd0786051444384c095f71ff439a89e9100a1d94385812915f626645078acb157a296c561938506821f9c42b8b631ae216640da8ed915f92bee40282cd13d21ff41e98c7708464e1457d4eb58f3a162496b49e9900a1ff43b283d313d21a4c6ba8acb18ef4ee452e49e993d22b045638abb27fe379a4f4c9e925ee2b2a4f4c6650a9a2b3c8d99385289a31dca2c47fd900a1b9c385877d0e4a1c8c3c98791177a1fec3fe816d13d2412c3f9925f15d2514c359847100361adc75a941aa4bf412c0b6925f038e11c433690bd003a15b292fc4b9097a078c1e749e98fe627a499a8f5d01ea0f424f4c6930eca497c93589e925232b2c541928995ca2972935d26b1591497e95e9455251141e64038a909a83141460387050bba4e2245ad1b51a824e2445a937f20224a9a6a0d1b50db61c1445ad41726d6210428288078d0a2a12401c7230e4a201406686f5116a087c401847b08fa201c575d331162d201e2b18d409007033437a88b5043e089c391880515d637d421090791006164440388630cd1201e6fa8559043e05d40b983eb100d41e6402907907ee517c2c2866ca0f305d40b983eb0ac6201e3918725048235043e580950612157440390789a8300746b1895712aa1b6c41190a9134d2baea2983ef02ea05b4153856300f602542ae84db1046146a45ac0cd0dea1c9440289b128d208a445a8aeb10fa50c40b6886507ed2bae114801f1362350423d847507d22bac19c92910f92169c4084d4183fa0fdc0b681732862497c00d86bd1a81497e3e5832f061122d692f88b4a8d31c944d8880505aa08748d1856307de2bae226847b08fa39c22b1c56315d539c67388d63285a3c9aa0bca910a0a2aaa9bfc841148a2a449bdc6db19c9497e43283ee9a831f2443848b587ea0fbc0b6847b08ea4b1403d83390f92173c4084805819a22d440286f51782211c7b28d4126f63ffc218807b0ac2465c92f537b85aa3ffa7b2c7250fea26c43ae4805916a201493049e99cda31eca2c8f64900b22d406686f5040a2f044028a5d13d22b22402c7250e162014a0b5221998e2aa2402c725019a22d437a8bc11362488410e81fd108e213c40187f5100a10c403d85910ab24ce422683e917e219a29bcc85b168e4dfa99cc3f7061205cc00d5221916a2f0406688b50dea1e5c3928e47089a4dea7b2d37914a9391e11482d51ec931b66fa83f0916b31b445a9469006247f42b48e47089a4afc0e3801b2671391e01891fd0ad215847239220a8d3033445a8c6d0dea2c5ca34821d1f5151a60668d41012e02543eb94218eba38e614d8fa89a8315a426d875b0b6e47f2636c8b51a822b2c1e993b914ba033438586f5044a291c55f8ac50f421b6c97f899d1426303c6f38e390e963cf438181910aea31b29dccabf158a1e8436d92ff133a284c3858c0f1bce43e471c874b032215d445988f5051e2bf28d9cabf0db64bfc8d98e389a8322d4a0c8d41019a1bd410f8227116a51a4112821f162e089c9c286690cca05b403d855d128e4a6c4ab4d7b8a22136a6a0c8b5270a50646a093b9019a35eca1086f5043251a658b896728cf19a4332816d0aba01ea6bdd3b928424c84102821928ce0fdc1f7817502da0fe403d8d7b223a254aa33cb170cd205b403d82a71af60252a32cabd19922b0aa10d3b9019a088c37a54198d264fca9dcc8b5277250069c28d40a7734c8406688b50e6a4ee4114801f13620fbc1fb819722620fe4a0051318c1244c430153b993624e1416a8afa8a1f143c04b5321819a1bd24f2c4231bbe512a45ac0cd0e161c9439188b5163630c44f28f8f152605cc9908693038e1aec6de8aad0a0a3e2c603879f12ee1d7414d86f5251a08a2990cb1b186244047c74bb19362508411449e5976222d439280cd28321bd4113821f27721a4c6188b1b003a0064990844d13ca05b421583f0a8770ee48ce5419939a36dc3ae537da202434e00c8e70976322d40668bb10dea089c7d44d518bba33ea5d8c8b518622c6c39280cd0dea26c43ae879f10b211348808bb098631f1c8694bb19362006c5d882289637159c3e2875a916b30c43918a930e4a2afc58d80cd0e16) (ReplayFast.packedGroup 6 0x15842c84fd1862a4702774c5811079311620c91ec92d747bc4b54b758d1e437c420480583b21b623fec59f02f518362d0860d099e1432254c70b1a911016304863902fd0c8603c9120839b1ecc534415789520c8492f87fd02ae1e1440286f516324d841118219257634ca0abc3210ffa055c21b805f09520c843fe879725cd055e25483210ffa1e5c5628abf0f42122c4ed899d14261c2c52e8b7514e24d841a182470e562a4c2e585c7281a0af46648afd0a060b8418e88f711f22b84580840502ae07341f181b50dad2dd625483210ffa1e5c5628abf0f421c2c402876525ce1cac3f385cb15251ff62548ac90642497c54187fd0f0a201437a8a71040a2c6460a8a5c8ffb1ff4190925f16ea311411286f516da10fc446884a9b6703cc3044c4589522dd43958a93157e1b6c3fe8ac50f422a0c56489db133a284c3858a5d266e332457e84ff0a0631145388c151d1e0d0c1fd81ed06ba005405d889515be118c6094c458e1620143b28c2c96eb12a43fe8ac5157e1e84541870b148e0c6c6d987fd188a0c823fec4a906421e3c40287fc96333f447ff47fd8e4a3172254c32124be1ff458c84a90f0a1bd45ba8ac114da1ea47748219044634cc2b09295283d3ba65368ee92622092a774d41f14d92dd692f832109521e1437a87fd16323ba410c82231a6615845ba4ee9a4be0c8425487850dea1ff458c8ee925824c4621b8ffea5831e144d887612577158494a4ee98f0a213c1fc8ee91fa30b543c2821f002615846994d3f95723b743f344a98ffa4e1458c84a92849304e1a48caf167e06ac05e8b2489531ff458c832124be12a47e882251a7e1e6460983b71ed93f463fe8b192001304e9c28c1289531ff49c28b190642497c38590010e5612a43b28b6d0f32304c5b5938518264e1406d93870d2611347cd8fd10c1206543344fd1a70a3f443348665032602ac3f4830b096e0f0c32393769f372b9c53544a986421ff458c9001270a211c4278c13095e10ec254940f109e19a4395925f15ee3e6c301860902fe18bc7e84f9b8e56497c6e68fd10cca02ac9608647029209ac37a4c1395ce4f525b4c54d0e912c66190880516da05b43fe8785270a274660988568ffb0c8492f878f100a1ff44e886f5044e087c6998fff0ac2004a4e8c9d106421e3c40292ba93a30c843c788050e4a27423fec3210f1e2014392925f0e164efc3c786f51eca211a190c32116322b2c3fe8a711592497c9a28b691f362d2c5648a5d25d6480a7cdd34515962b1455f92ff0f421b6c9888225076e1d242a68de707f24ec41b94b698ffa2c64538834906422b249a28acb158a276c4ce8a130c92291c973839f0e6e2c4c231846116d23e6c3d591df95c240c28cec68f0d1a30427cdc235073e29c41a4870b070e1b046ea86dd158a29c44ed899d142640c44498105145e0ee48ce4b69958a29c45658a47073e40941a48b1308c226745098a5d2846101c86c8b3d05061dc41048f9b16d12c6658c832115821ea43fe942496970edc5a5519da4be467256dc63915b52d2e1128f090de92c663fe83210e162c6428f872b23be2d2a8ced19d257b1b9c3c38f6ca33b1bd48ce8227043e159c699529b81ea0dca8cec6f523fa089c2b0919ca3bf2b9c9f5885506921ea49b18a40a06b1b743804b4b94d628cc94887a90d8220645a55001a70a45d46944fe9873e29043b38a3e9a5328cc94d8a6896332c643fe832124be1cd4112939d0dea1d94792936b1a5240d41128f2b0dea1e1c3b291c515ce4fac7a18693257a4d32694ca6f1892298a58cc7fd06421c2c58c851f0e56498c5c48e6b0cd62d2e4d989eb14661ea4360823523aa43ec42b86dd070e1c1c30985a116952c661908fe90ffa34a458c4daf914a4002694cb8908ca21647c98daf080e43643b28d2896331ff45c48b189a0714146818da696330c843fe8a49072a29ac3d488570d263fa492f91df14c62c6437a8f2b0f0e19a4a00c7d30c11477e3fe832114d61ea4524885908b6297c2268a6f23be4ee63b28c48a3bf0c8439a925f23be1bd41028267223a0fe444384b89fd31ff419089d10e161cac7f45203a1b2480c59e4fe9a2ea3fa29d9c39514994e561ca8a4e9fd34e145378a6114d629a43b38c2c93a31c2c9d943218ffa497c39283210efa27445388a471fd21bd4113821f1a6615842b4807b12b605ac07780cf02062b241a4937f846a0e7c1c34fe9959629c4392877d24be29741a184070dea2b245238a5d075636fa4e8c3210efa1c943fe925f13a21bd4113821f1a6615842b4807b1fd2290c536896702d603bc0678103104a0d2411a811914564cc61ce83869fd3497c4e883210efa1bd411387fd043e1c8c3928fe8929f266c8ce894e9fd31c2c41282051a6615a42b0807b26623fa44a3834908ca05ac07780cf0206046472883849fd30e7c699856100f615a41028fe926614dae07d8608a66329845198941252205ac0778235019e209408c8257009a286a4e8c7fd06421df44e88ac714b229b41a1840708ca34a669483e09a8709fc6a149d18ffa0c843be872524be1c2c4e8530d81a615c297bc40706860f8296bc8bb1dbf1b7c85a49d19dbe27445734edf971239ac5a489b313d628cc524823516260e1c2358edf13a31e7c4e84edf90ae1c0c7d7870701921b7444a80b51ed10c863fe87230e4a)))) (q (q (q (ReplayFast.packedGroup 6 0x208c3fd88710f3e1fc43fb87c30dea3fb4a9788710f921f0c3e5879f104621ea98ec1b703264e4243dc20510f64c749a4843506ca12fca448668a69312f425c83b91b5a19a298ecb891cd6463c420835b2a55463e1fc931d2a6521ee9d6947d064a4d2443d918f198e54029a4ccc72a113fb637a928d1fda19a43048603242205fc0db951ca63b12f4a0e84b89fdb0c949d68205251a2e24735860901a20d7c6638a548ff7055c41187230e4a1c2c43e931d0ff64ccca3694df28fa3fb443d918f211a1a149fa518fa69220f4420802f0a0a16041618d6f0db6331c8f687051a821edc9c4918f1fa521eea6f887b211a0d2485d853690f7210443d83f901a22b4464295369fdb055c43e87250ff654a499947fb82ae1c9492f872310461fec37a928d1cd62e24102887d1fda1824068835f1492113c5254fed82ae497c3fd86f5040a21f43928b891cd61824068835f1fda29244d68a30a63b497c0ab87fb0dea1fd43ae875b059207fc2b4931d280a19a21e5c72524be055c38588232a620f2ca97ca6f157a291455594e58db6275243dd457064a2104a9c8d6f0db614145c38705046a28ca29bd5351dae54da1e5d52f02ae5394411844d0e461c9492f870b0c7e0f2ca988537091611e423b86690cca4844a30887b044e087ca9c945f02d600642ac807aaa730d4c420953907f20e341b65539a8ae51f45d9883d10820b0ca9a876d0db654dc86f8c7f069243f2a9bca6327123992a9ad511147e20645895457a2660e7c51d4537a4be54c438588230e4651f4226872528da537c29b9457211914de41e884126920fe41618d6f005e160466386db0f6e1ed48f68ad11fda350490086a116050f2e38588230e461c9492f844d0a6e2e2473583cb211a480c1c1823514610f2e2268e6b22662e2423b84792a62016c41e88410eca54cc3e486650dea169c10283ca8a6f39b4a96932c8797204494584a523120f2c76b93890a6d54ce79384071a5954c63e1877d2a4554be92f9526a63f2af45228a91263e2aaaa2bd0bb0692515c1c1552982ae21f4392925f1cda54a4a96d08d240654ae3428a4eaa53055c43e932caa4f19a43049525837e4842a91d2bf2a431d74a8fc0a10de954760a384beaa3730c459d816d16154ffe9ff883ea96f159ca5b55199552545e54e85dd187229b2a8ac5e90d422c92a89c1bf1f75544654c8aa5190229a24eac39f046a0d244ea550f8f6a1c141a4881d0bce17a45938b250d42360a6aacd5510e1529e2f385e9294d51f6a3e89f2aa1b0d2c1a6950b8226187a738c0191ce1542655e8a5514f654046025507a83627baa82c7052a070df440e5501a8222af2a7fca811556331451654f7a9ee2a92a7ec5e70bd22c92a7dca85150e4b6452654f9a8c215b2838c343074e0fec799881d002e41c2a7bca7b198a289aa7ac82302ad53ce026831ea9e32a045378a5b29df0fec1d39232a9db0f0c25f54eb88f6397c04a5403a80653a699d883e9f773eec33454db80320074a6d4fbba4221822693cd270d7a1752693c7c310e2349c58d8fbaa9cf32a454f473f8ad21cfaa72c86502ad4ace959807aa9b7536c4c5546d952241e4a3654e3832e0dc2a70c4790d7e21c2a6fcaab254e537653b8b8714c9536e4a08b871335536623e92c5003a00644d24119a8da2a42022c11900893fb652f8fed1469535e07b9248a9ab01541e18633255513463d687df09a22b7aa69d3b10c11534640d8938a99f2c2442554cda5b22aa2a64c6052992180aa65c8a9122d34061cd84591a0153260bf91aca98f309c51354c58ac23de22d6c9f90bae16b43ad54c395ce292217ec29b2345080617e8201048953062848b26a97f2b9c53254bd8d3e45eaa5dcaef109d52e62eb8542a96f26e47d454b5a79201eaa59c56f27a952c61ca8c2aa95f0e8451454ad8546080aa55c6891079066e0cc819b06d952a650d8a1d170e28b2a53c23b112552963b28ae4a947178c07154a1882247ca428c88310a213040f18b56a93f18e45e44c4b9e3e312c449539d8f0251a2496cc1116022b8449681d327395276005834f03de526e1f083e508a60582a4cd4731f1e256c15091a2a86350c41f8549785fe0fc28d5c7c70eb935664259209108e2d5c6ac8197235552560cb8668a9270a3c61454919c5e298aa47c155195d52361fd83a70929522e532834314a152260db9390a90f0afc41f5485a5d2215aa41c6450c0552066c18bc7180e4084a3fc817164e1c1278bcf17149151f605480a313f61414296547ba1b229b261ec5ff0bee038461e547988524f22a3bc409107d51d6a338956a80319a43328561280151ce58d94730035455e0119156a8e71f1c9de4299842a0a6416d5471809e14ba4a9c94119ba254aa37c569137151b6530946b970e29caa34c56122dd517e34289a4a8ab32c42b08760996332c403d544d9862006aa19d16f1b861584825496b88ba25aaa18c47108e6434a6bdc5691af54ace9b580fb256550960cc860485d70bac1b15423a6d601eaa0fd04b27a90de61bc881ca83702940538498a83300646b15243a7aa42e4921502b8d1e40aaa07c2f50ebd50366fa93d587e20fbc0b692c0a77f004c427539d8b9a1b629a2c84103121b62973c6a30d4a2b7c580868b082a2102960c29b00f5480620a9201108147b6020803f0e0947063df884ca243) (ReplayFast.packedGroup 6 0x411c60788af122a544436e84e499ab50fca8086650a7f1d9c29f49b984c20f2c1ea8cd51eca0982401c3d524be0f2c0ab872b1006208c4dc480384c20f2c1ea880319ab1f5404c8d5890071cac1ea925f0796055c4118803137349dc66a89b89ab3497c7dd49538c8642621eac3d50e5609840ab87cf0f9a1e7c38589531332275c5078a6f13ea29140d08faf104621844368aab1aaa0d241cf8235162642d438384610a1622ea4a9ce8707aa1cac13081570f9e1f343cf925f07961c2c411886110da358c3a986f5014244dc57c8953043e35624a9ce6b2a5a254a6b1cd2d003a006c8a48019121e517c6b1893300720094816883d1e7a3ebc3b88349073e1b0485a88ae9d0f055c92f82610f9e0f547dd87530dea02843b08561080a089c959440596ce10143344953a65a463c42043d5a4be0f2c39a88ab0e16091c13094f507aa497c0ab87cd0f9e0f2c39a88ab29ea146c4de89530ea61bd410c8d59812605c433447539e4a1d4c0b3866692a7006c00c895328be08946fe48aba8020a7e1118f2a84c30f2c130829f11561cac94f48ab879609845618a91053e2af4a7a8b83155514fe2a68e36853f497c1e5829f0e6a14cc130829f148a0e7c11a8a6f0692283c4eb8999153e53d45898aab08c611842ee83870222207429bc6dd0dbe225430f8fd30c2914ce2998fba853f09840ab83cb24be1c2c123872b11561764a7a851b053e0f565488aab0a0a2b0c2e58a0f13ae266454f80370226043408892cd0a5a539c26f804f0d3a2c944508e870e090a7e33491211f7509861e5870b0a7e0984395829f1a5253d46ac9329205a052c41e8537081200bc2c08fe907aa4a046078a03139628fc55295111dbe22ba6acd43f2a021a147ea4537a8ae34a441e8fe9069214da694cd2914d61e84534429f82ae14fc130872b29ea2bb492f9079053e4234332866923761584865809924220ab43b286e71ab1432ea9087650dce3c9486c8167032a4bbc793429f907a21043b283f90eb61d74a9086f50ac215a414a829f013226c4156807b012a03bc1b680cf0772048283cc53f07960984395815724be223c43895230eca1b9c41f925107f244d4334952506e10986130853f07961cd4a7a8cd524be26e266ad43f20f24a9c62d9500937320f43b286f5044a3fb2130d25f02ae0f2c45594f50a3626f429f873513722d2c130847908ee254a130c15724be0f2c29f89b904c20264a908cd51e49098692f83cb0e6a055c45594f50a3626f45a589530cca19a42b082ad1e4a1d5c0c9819704c10ab69de82ad0129254e00d801928be254a4dcc88f10e2548c3b2883f07f22b44624938c915702742b389b90ec61d6c15287870046176c9a588aa8a7f055c1e5925f0a7e223ca9388708a7f055c1e5925f0916208c8bc8fbb0e56497c385853316ce19a433286090c72059c0b8854d1ca205fc980853f00f616242ae86f5043e024a29fc3531ca20abc86582270d121a2c37a8765107e14fc94083491c6e280c4e58a3f154a22bc76f89d49c6f1b6c71b5281954e2ae4a728a408a7f27ac87e453396ce19a429f8533224145e60ab88031046122c1e5925f0e16176428d947d251a19a47dd8b8902aa068489092af25620e5490189b314d629845328dd31a0544860b38f25138244849d74803a4be200a865c83d0eca1bd41138feda6b24d449e849b98ace26e27b2c5b30cc934661a48d189c4306342fc4d59a1b24bbca954c39a54a30e2638c47708f227d25e9ca6b238a29f2401c09b1f750f2e0ab872307962a3c4018bd30d261ae47f692e297a7055c63888038e460f2c547815710061ae455485050d7e1af43928a4310c6127c9bd8aba90070f2c53687251486055c401934117a5200e1e58803153a29b439187251486497c0ab870b1ab2208c55485dd1c4208d44d68a7f10f6434ca70879f0f864d4a710ca6d0f9221c4a988ec71575356640183cb158e2a74536815710fa4a0245ac8751ab121ee3e5847710e1200e1e5815724be200c55d86db0e462a3c3928a43104642a455448038e461f0c3be95310dea21c4411928d1ec90f2e392872302ae1c2c1e587f11c421a4c35e86bf0d723fb486591b510061e445de816d10f611ec1f883f91bea412c45a487b803600748a4801910f62552865c7230efa546ca26801d26353fb60ab86b90fe21c8c392925f0fee200c5de86030c1203dc3224e219c420f2a738cb17012538860ab8c719a4e31c40ab8d27139a200a693c7f3177927363e187fb8efa50821e5c1570fe2055c1e587230d721afc35e86930e4a497c38589cd0ff6432c24f91b5253251f46938e211fda39c416e9179263e21ec83c531f865e210441e83f90eca12f425c8bcd0772175403b81e4a2f326144e192a7150e515c420883d08c645e2738ce7122913fb6226847728ae39c600c94e51ac538868da8e7120f221ec9534d27a36a51b443d94de893f1f0c3be8e211a4e1d749de849f20ce35065e682a48ff71ae43fb931f0d721afc35e87fb251a350430486030c8a051c0a280f7097e12ec19a84489ce3210441e86d12a661d942de8bcc9a83113423b8e708ff71ae494687fa8fef1ae43e1877d0fee1d724e6c15710c60f2a43dc6db1a811fee736932d28062e2441d91f322691fde94689cc8797055c1e587f18f1e31c21e5c7230e4a497c0ab870b0796)) (q (ReplayFast.packedGroup 6 0x120aa5cc8d502c137166e28a9481ab208406a533da67a1c5c3878a40a67b2a343888a369e5f39fc112827d04f20cac12240d5903e54449ef881f2a2203545538aad0f5252fa06ad51127d603524a7c81f1542253c54a4c518bd2314273fc21f1e5d253e5f38a6281ab052ca5c933d0776207ca88848b14e225dc5508ac50d0a556c06a8a2f1cfe46ec420883d07f21d941b6836b0dda03ac113821f09e6253a73fcaa10d0a284c4ce92731cfe2a4a06ac3491426276c4ce8685103a321481886dd0dbe03544495511a9724cf440f9510a81745d4979533da81629bc555881f2679553655e86db1ecd502eaa6881f2816557e532955da7d629c2a05d40b2a9a207caae93eb8d3e4fac635555d95423d3452e555ba5fe3122aaccbe715415536a5c814b103e5534aabc77d0dda54fcaa895530496555650d8a63211a4a4c6048a48aaa7221467183370a6a2052aa8c63d1d7d55365c4954d2649502e953940aaa9b052ca5c881f110a55341e38ebf0c7a553c19b824aaa9f1994334931717ea1bb47758bbd1026244c18387d8aa9b092caa5c885066e0f14332866917ea36b46ad84c10dda065c5de55498782393aa9fd53f2011551e1028008aa53116ca9450098efa1bb4377931720115516a928399143152e6a5c8a8114de207c565927d1d89413e1fd8343209d550e3be86ed0dde4c5c113821f1a6555063be918da31a0bcaa9fc77d2a7b1bb4377931704460864699553b844a33aa73fc5cb0d421b6441e902d204a07743b88e7eaa73087c5995537a62e54d69f680a10ec152e640f94b9103e5224a98c685170e54be53b8be715055226a448a62aa5b42349964fa39f4654ae342932c9f4729d45508a4f1f4628827f0d3f514ea28841cc8a751fc22882a94c38f0315549e27d85bd0a81548e2279522aa4b0e3c1c98a1caa470d241cc8b14aa3b0b5403d551b8eca202aa88c88502960eec41088370cd21994a8d9509200a15842c485852a21546e32080ff06da40142b085890ba654462ac880b102a0bec3ec40ff8196065407f550986da051490881bf097553d675d8a46a9cf2c7c1b654e594b62e1c525530795962a049cc9306a9732994a4aca7117b6297aa44caa1152a3a7453a531ba4fa4eaa403d31b14d5052e0a5881f100e052c410862d8e421ca4393870b0c5a20a45ffc84b17fe004a096c12d15254d664408b9aa69333cc534485d8f521a7c42e4b85950629dc7a1846517091e5643f8794900f052c40f934902961ca4393880726b21c2c3164c13889e304aa26d0d914b950762288536a803498c56253d395861ea456553cd81364f4a9cdcaa127232ab46058a2e900f497c403920f02954c9e024809729714b869c287a1157d201e0a5881f100d4af600d92e0a4eb4b4c53448078296208495e814b0e4e4d6493b92bd02961c9c9ac932724ea4dec3b38d77100d4deea228aa4a4eb2a9c952927b24e94af60a593591042052c394872700b6497c418882f23760c8495e86f5043e34cc2b3856126f601ec04c8095033603bc0b591890242033a403c80710794dee3eb9520a6df207c53853598e42052a9a9c63b17914d465328a63219a29829a5cbe714754d26410814aa5c72a842998c6aa5632a842998d08a44311945314fd5993e2972479ca8b0f662a4a299ca990f662a8214fc39114b1052e0ab870b0796052c14f8ac1157614cc3958a8f10460aaa299c14b14860f2c14f870b26de2aea28cc22305b50aae3d09220853f497c0a58a6d02ae0aac9a08a7f053e26b4521429f8f0a1bd414f82191faa34ca155c14b24be055c8dd8aed0cd219942b082ab0f9e434c0b8816725610aae1e585190e6a055c33285610cd22bb48dd814b158e497c15586e71e4a14cc0b3816b153a14f434292e28a33055c33285610cd22bb48dd88f30296497c28c87cf21a6059c14f807a8a3315841558f250eae059c0b590d312ce11dc28c52e3a6ca2b1a479d25f0296055c47987cd0f9e434c8dd86690cca05c40b385612563259c03d821d1e5523ce0a58a7f158e29b40ab91bb15da19a43328561238a1d94155d3af055a434a0a5c14b02ae23cc155518fa54a2ae48418a569ac7295460a8a7a887b28fc36d8a3914764b6451842ab8296055c1e58d632682497c24186690cca463c9718865256221140cb843d00261bd419f8d8b0ab2087c12082ab06124f32958c84f16da1b9c958531f8c124dac5b68b919722213a98dca7d135a2902971c6650cd2120c9a0925f10ca4acc03b8075032e059c0b5833f109e1b9c971856d013a158c1549258a5c7008c9cd9460a5672db442786f505aa11028c7c157029619a40aa83cb1ac653d4241934124be1cac8c782250dea2db442292b1832a0dc294fc1db144d4a065358a6114d24314532518f9c4e0f5422783d5255e32bc713517990ee120a865c01520e142d61cd8a7aa1331e84553507994be29946628a1a9fd331fc53b4d638296358c3c2925f0dea2c644d887611fab15847cccfff0cd20b54743c19700f5358e0a5815724be1e1414f93410dea08947ff9495088135667cc8fdc91e7218424142df892a125c16f81a311e5335643b8e8a9373113c04648038ece38da1eaca6b14c229945c18a6884c30ab4334414b87aa09843cf83cb0e16200c39a851f137253d494f8cd50296210441e802f0b020b0c69492810816) (ReplayFast.packedGroup 6 0x23045fe8fa314e229a442b87a914d61c84aab4fa3903e23047d192990d263d348becacb27a6215a81bc7a914513e8e1a98dcf8e42092c597c885078a0cdc59786c7038e373a460c81f0d260d4c7d18a5f14e223048be8a6a91832d3c4604fa3903e38ac36d83531f4638b4125903726ba2a9455587290f0a432c827c0a10eb940de40f83531f46092ca4486db0d264c1c81b95610e5209b4a228abea06f0d4c81b904ea60f52249ed92d91d313e8e40f86db169e0d4ca44824b0e5e3e8cab0953f1e9a2af27d1c3531f464c1a96cc3532a5512064098d6d1019097e24886930902097c40f92d9155a2e7455352d9903e097caae92d9103e097c94cc69315362e74550425f8d26097c5328a63194e286c94c93c3878e18f42bd53258a0a54b212fc797103e4c9496c825f15554c96aac8a94a553006400e9324890312443498481255229ac52f881f22fa29c2954c49109024f0c3498353103e092c95495612ae640dc5565573a06e55a66548a92aac318f402a87331cc21b1c0e281bb1bb54aa61a9904f25521ea4ab9552d8032007400d8954a7871a4c40f903715414c9600d89a4a4131e8454c4481892254b42408a6f10fe0d4c9048b8926491206248952d0d260d4c40f824b2ad24f0c43f8db52ac21202ab4ce312ad12d3e43f8b4eaa5b20e41a9952d103e3d34ac3535d90724a9c9ae55878d2629d4ac2cec51541560e91886fd0c3156069d781671e4955fe198822313e155f6279807a87473044457889311d203641ae83610746083a711c453195d124606a8a9d14da052cabe86db157612447f088390f0a388c37684f32529559644988dd122255942bc85cb09c955f606a94cd953a53345364bb58ba62ed2abdc0e10d0e17e272ec0e10bf1124606a8a9d14da3d3406a8a6d06a612440a58e5d1c4709b45634537902e14da3ddc7bb1c45458681291609a071c4c68153d780aa4f5a961c8532585436e05290da9a571c7c69552df8e224b7a868c5df21a14b863ed92e0a4470e140898111244541c601f90709fe33a4c7f851519d2645424eac71513a9127e58d849e9aeb214c6ba53d78c724f5a4d1c041134554261dc9508a64f010c993545b814e516a617c471185d436e01490da9c6708d471949738e2e25ca482c353120908e636f82389bd711c46f5514f80f2453a4e4c0791391476e36d91da967f0d0459f5579874e01c2a75c7cf29d5518e36f9462a80b05b4a0253c186864f027c2c3ab1f094f6e1e993daaa8b122caa2487b90fa21ea3fec5730ff94b761a992dc99af027466b417b8ae605ea8adc1b722b544b626b912caae32c046088adf0472224a4f8c3c313e155962ee8c090da21b6435081dcaaab3d442724f3188a63cc2a9ecc15040a0e9c79983430e1a0fec1ae80d9138627ec4c292b121962a947478cc915fa17842fa8017112a246c56f860d0b861b429c6c0a5014e126a865c7850ddd2b361d383fb137e27dc4c08a992542332457e850b219512462488acd01aa052c52c8a7f1cba4e3496e8a58aa6f1a84a0ec1d30da508e63d682390e054e361fd92f386861e146dfcdbf0ddd4ac63d680150e053f363d58ade9cbb03547e68a9c959b230406a8e5d256254dc9588acd242a296a566c64906860fec1d38f4d1332275c5078aab06ba2b3479980d90bba0d0c63f86dd0dbe226c46d8161283a32ba958ca9f14ea293c1d3938c9cbb2a747f08a58983b1bbc1028c1c8923124472e877f0296559291cca7f1592396c7624e5d892239745328a6919121fc45384fe98f6e08f45c54e5d8922397491c8a4b068629ec36d8fe8a47348e422a8b47272d48e63f892f29f9b2aec36d94cd14b139762488a750fe24ac2248c8c1092203543ed88c11f9a3972460d52d14dd124639b8491024a0354324953d118254da58dc77d1635230691c814b1fc2305410288c0aa7b2a7454f898113ee29d452783a708020d0c41f8c05205a0d6c1ae86890582227460888db119223b4a4e80e5297f02dc66d4fcd824a03547e6923906863d345558ed715793f867a68ac69f9b2a7454f898113ee2a5453a8a4f15320e9c86c840106861db43b78d71205a0d742f48fcc89230354aaa84911fc22a7a72ece5d092352fc248953795023d345254491892248e6a958a5a9cbb2a7454f898113ee26fc54a8a75149e288454c92a1074e43642008c7303b60d0c3b6876f08a220748168e5d0bce126c5808fb1247112461a18490a97f28b47a68a18892312441fd896f158d035641080d484db1e1437695370ddd035606a826d2a7a207c67f94bf2af255c45328a5f0f5252f2abcca6b14fa55de93d8ec4aadf1e1437684dd19fe55bc7948a6314ca286c6108a48aaeb0fec00455739a124b6453b5571a7b64b0aab7d2a914d554f613680d5029654f4ab6c78516321bbaa9ec81f01aa09b40a593612ada1e14a9e556d8f0a559637686ef2a9313cc7cc426d904209b2a05caad26932afc5628c5b152509b60a580d5297e207cab288812692502c1368ac52a9244a68948711148d502e5c49325297e207ca05499389f6264aab5c8451bb2004a9a4c82101aa559440f8881297e55a49c28ae714ca4d245355569955a29c451795231505559e11386eea55329f422a92a8a09f28bc52e904f1505559624180d4aac74e147cd556190fe4822a88c815163a1752a5fc0d510fe))) (q (q (ReplayFast.packedGroup 6 0x44a28b2c075044e2cd2894cdf500f605b4a29499b8f221bb48948791133544a62c384ed232e256a4cdc6ed0b0e13b48cb8bdb133540de738809f01aa40dc866d1291589427696f8a46a06f1a7c6ba4d1b8db6346a7e9d38518d539c64138031013e3f4c39093430efa30c4377821f206e50346fa933f090e1acc73850378ac213b48cb899b17b6256a7e9c09f104e00c406a8daf281a11347a28fd314ea2a6c51c911b14413f4e7e98a7d173e2a0a7e9c5dd1fa61a7ca5e8c97206d3f4e5628a2f2236291a7a2c3c1177136be3c394c4977337d47ae836d044e03d403d497f8e4e2ee22d4c7871961033637a80cd0ddd027e40f809f14a229dc2d487ffa54e4dc22d4c09f155a29dc413803108b616a45a38aa48b531e147ff873f25b2410a24fc70f12fd027e4138031013e16a424f87ff1502207c5418f4517d91ffe40f87fe9a9b3a4c368859b22ca1f0261ac4110f5a4e3442187e10fbe1dcc3b884950da22c048208fd295bb36bc45d47ff893e209c018809f0b521ffc56e8bdb14ba2b143908685186a210a56ec8270062027c2d4879f093e17749e98acb24fa1c849748df126861df458d8c310dde2b743ae89f509f226c48809561161b325c51647ff8fb61eb43d587a927a629743428a1313b62674a9b884315be1dcc3b89003160116a63cf8b4f26421ffc56293850f0a16a23ffd3210f3e1e843d492e1253216a63ff875b0eba4c5c14d82a31619027e04f8c6b0b511ffe3c293ea8a974274153409f903e1ffc04f849f0a9614148668a470e2e35322a5c49f0a964d74a5e868510862a4c3b287272319152e04f88270062152ca5e8a470e2252f45238a93192a1d949f5c72727cf1bb4279925a813f207c04f4c2188ae0c4c24c409f813e1ffea5e8a5c813f127c3ff809f103e1c3c2a590ff26b9152e5a78ac524f6390442f409f903e127c2a5809f27d5152e2a5849e8fff127c3ff881f1841367e2e5941298434334509899d0a0a4fdc3838ca927ce367a3ffc49f1842207c2a5d4bd0e521774549863d0ffe2b2c5a7854a8fff20e417984dd0ffd504e80987eca6bb2b2c93e917a9843207c9f58c0b18421a0c0ed83a501be091c9fb935d02714faea5e8a2e8b53207c541454b8a9613742fd80d127d5152e02a907d0a9616a460085d6a7ef142481a53eb87920154ab0863d0cd2481c0a7535d80a6532c272535191262444aaa53438e423eca3ffc7290c7a36d402a888b0a961ffc376532190e63fea791c7711e45127e53a881f093d4c1e34392f983ae1b4a96cc56128d2465c4d34805900a2c0204fc10d013d4a4e1a0845b071e488a939c3130fd13f3e23e923896173f3c0ba8b0aa47305cc6de91af81321afc7f08e70a02b11ec23e808c9fc315a4a094fcf8f9e0a84a7585690ec53d3e23d94d89d33216c42b844d0f3e397a729c34118fd127e5ed8aa0867b044c9fb40d5877e1ca47274031806203545648a6d1cb638ba06ac0d500622aa453693412a2e1b6c55d833d15822b1c54e849f0d26373e0a58bec8c5b0edc727449f93a6282c4ca86df0dba177430b8111112640c2248c72b1c9d0cf643e87c31636538424f90d284bf089473f826481ab00c412f8a5901aa1b6c55d833d0f0a2c64990956c867b29fc5368a9d242a2b1a132c27d04f20bdc12240d5aa3200c619e825f092218b45fe80d50d261b6c40f8031157a45f41dd8dce8063097c19e862d0922394c40f80d51c5a2ff471586db04ca4a9c552883d0eca00c48fe952115ba1d742b080a1202936768028c8186d6089ca1d426581aa1a4c13293eb190109967168e2b07761c9c73f93eb157e393c6ce82651be21b1c80281c7037612da729c25f067a18b42488e53102e0eec34281f507f2539a729c81f077603549508dcf8efa2c6c39086ed0d8e550c27981c7200a3f3a4a7cf9318d518b6248881f0c5a557c9ac881f0c5a0354349917d103e03543498e53103e03543168693129e2fb43938c81173a30e2640d27315892fb62ee8685107a2fb42fb462d903e03543168a7114ca4a4c349935127864be2316c0d5103e1a4c7298c810c591e5664b93c3145918b640f8aa101aa1a4ca48449181aa1a4c524849114ae207c5ce8a5c8923207c6e7433d9d320cf436d80d50d26097c3ca881f1e9e1244316956d27462afa248c49125b23f849f58a829fc348548d74f4f81aa29745278fe104962954316826d2ac255ba3cac0d50d26207c7a787952472124296cd35d155548e6a97953126853d3e5278b4f1fc10cf619e8e9981aa1a4c40f8b859c6229c219ec25f1e9e48e440f80d50d260cf457d8aac90bb4b7c51a433d867a097c06a8f4f2472207c3499307170a217462e433d84be03547a79239103e4b6474c83bf01aa38ac31682251cfe091413a833d06d54c1e57d8ac4a5b31a4c78b4e99903e3a6295dcb2715f948e606a8693103e3a643ca8f179e2e297274cd3db24723a64555523999024d727f0ca5b0d0a53927a7c0d50d2629d440f9584892329d455080d50d263b1212fc25f14da2a7424893070db62aec91c8f4f1fc21e143cb8031257647f27a7c35326822b1c3429364893f1f3c43e832f0efa3d3c24f523984be4c1c36d8abb14da2a74248923927e24b6456353f18f0a4fc2983c25f29994a663c28abe9f472e2463f48c1816220da12fc49104be1a4c1a986db103e) (ReplayFast.packedGroup 6 0x1b6ca878f8aa9c71af42ea86b90d26553c3b28bbd0dd6538c16e94032a61553e3e58863101554c64cc8a0f15562a4455e8a6f14b62a0428287130db654267c590710e09502630486032762191407b9370a0e31ed48384daf8c12180c32280f71b5d4e9e3e5887d065e1202725c2f7103e0f2c435886305ee1af4775880b0f222ef40b6940913cb1af40b6819d0cda4a64a66856c853b006c14e92c507dd0bde40f86b90d260bdcaa192cf13ca13749b4925f09ee46b430281550c8a218c725927924ea0f5293cd0052a1149d61a48af1140e273c4c88aa7151a2ae456195211b061b6c143828d0222418c9d34af186922bc4a98870d0f4249e2725d2cf2a96393c99e8807259a389c93a8e4b07a9393e1de8e4eaa970f5493b92af1c4e113c94b55318e1a4b346f383e3154a340c545552195864f0452b4af18e1a4b3420392ae93cb207c35c9543259e0bdc94686090c0619140a2814701ee218c43794a105a312ec16884be85ef1afc35e86b9103e550c96782f724be3aac27784f7235a465c0b6807b134e087400d829d258a279437783ef15e21f624d3c957004a269c62d895485ef207caa186b9251a21bc43186090c0619140768147028a1af428d86bf294212ec25f83f905ee006ca9842f7a51a548417a82f70406081488e92aea9432b3c93b92af1c4e0d04a5055318d7e1af435c94cd2a624522a90c6090c06191407695210129550e4318ee687bb21dc1ee553fa59e2b3c8fc92aeaa6354b4a97c95717060092a90c4db0cc61574a8cd04b07e1545e736835ca9d72b0c5228c951501539e332809d0132356c7dd54e5907a2b0c65c8a90a9c329bc6578a80864f108c19384b6a9b3314481351a1a342180aa67c5d5101d4626208835c83cf079c8c450a7a14e162aa66c6bd0d7e00728d7d1af16163c9ca5bc6bd0f9a52daa12c019003a010a0f3d42503cd46be04d91aea997006400e8024937326e469654c581da181a998c349021a08d49984843a9d2210c52454bd877e51e2a04d4090c1152b689180fca93342a4282881718652cce5998eef045201e427c454b8a960fdaa4bc29b0f061d726cbc0771b2d52465438a8d19e62a2aa44c09d013651843325485962e199424e8049008627e42a253e78cd205b45b693e695e337d4578879ca8eb1b6c3a55237a46e2b2a9c9caad27262972a22c83d159550ce6b3850f09d6025aa09c27f06114fae1508d8e816302c452e4293962e0a74149946701294f7e80284330ac21e1c699539d87f24a629c9c539145d4e3602c827ca6e34cfc376936d8b1201ea60dc34118354d763c48fa8a687009c24b533f8de60b5c3764fe19fc205cc58b8dbd01253f8604c809b1fc1256e07f8370928f256c4aa894712ae4c8638b8d48a63726344e58a0316054b8e52d834114b628b494fc3931975027e410809ea533525c1fa523794b62a046438a44a013205440582fb06713f4e49785cc9bd717842ff8067122e13926f1c22b040a09da6d7cbbd0dd9162e2a485470b16175a634c8e5041d097e39483bf04bd1646427859120852cbe1c78c2a8fb30b642254795a99e211a04fc81f022e027c41380310f2a378c210821f044e1f6439088851bd62cbca29912902ea1e444d38c0189da1bb2597c227043e2c6c9a1877d267d1f6608b809f104e00c43ca8bfd15564a9c5539393155a36bc9ae940c8f2b045c04f8bfd15564a9c413803114a21e5439083410fb22cbc51d8391046a21041fc8383089a0fbc1f889b102da2cd23ecc72116364d0c3be8fd318621bbc8049149136240dc239817310691e565fe8aab154e4e4c6d78aad26ba507a08bc09f104e00c43ca8de308420eec10f822718d21c84442881f1bd6045ca29912902ea1e4460086ed101613b404b87d8822f1c8441b8227043e2c6c9a1877d264248dc405879f18d6256c08b949898d3207c04f87950776209c018842106da378c113806125c64a6404f8bfd104e00c43ca8de3044e0eec210836d25c64a7c0688c68a5c710846d793d50fa6113423984711bca2e847c74de58ace19b23cac81f013e37945fe882700624db497187950e422fb2597c09f110a1c8419b83c5165e552caa8954e8f2b177493e879526354db63908bfd16364d0c3be84dd18621bbc7e99009136240dc275904b23464dc417992a926da26929b8c9f513164db623994329fa7221439083372aa63bac40a4de5903e379404f882700623f4c094929995362a6451c8aa10e224e2462c4fd3813e2ff46f28fd32ab62b2a6f2c81f1bca027c41380311b5e412c9ea9299089a4d7452e8a471d7b0d0475e535d889a4b0a94cd2990e522fb294cc09f17fa4f7a4cdd239235e452204fc81f1336027c5528aad184e29da04fc99b155a209c018809f14ee116c961872116364d0c3be8e3b25324594377933fa2924c8408b89a6a64313b499f940c99a333441c1529f959649f4a4251b794f64a7c8db52d98e224db295ccb1728e948361a688989c770a8c94c920d0f8a006c0b983f5273a37d208bc175022e38ec1b486b31f5138ee0ba80cf1c762c5a08bc0eb022e033a94cc7c70542483291ccb0b00364b1491c499b903e266a81bc7911b2139c603b80750f3932c610f94ac9337209c018809f1ce240dc39091651336008c10f8b3500ee10ac0b68cb107e20a74243809b0ada4ae24cdd1651336)) (q (ReplayFast.packedGroup 6 0x236c82f8161278117063e1871328fa1704736c9791bf229da2e0c71328fa500c16e8ef71cda26144e18a6514a240b460a83a705823ccc5808adf0b82140c2944e6d8eca1c4c28285290b7a4cb4407911710761b3c1858e6d0935481e4cc8a0f152237e455550718d7e1af435c86931616533483851e185a21af417b881f116a1ae428d86bf0d2626f49469071079650228d0c095220b46843045071961648e400c952d2292023479389f5068224cc48780390e2614141d3841106b6301c40b883f0e0a0b040f694d885ef207c35c86bd0a360b4417b8a8f1ac22aa45608b0b0f9e141438785cb14da14b429484dd20e24ff4123928d069229fc2278ac71416265452c8cdd25ba1a2434590251602228c1c2810d009d41c63048603137a4ec4322856101da03dc04a8aef27950bde35c881f05ee4a3426e82d12a8641c479a87130d2651f4882910b0c8a181407d925f1e4a4252885c0f92a75441685d880725462de46fc5071903e1ae435f86bd05a22c2c91c94cd003254b48a480250e263fb628285cb189f374494642f7989e550c35c82d105ee3cd434984dd1cb1313e40f86b9189e520a79ac97d151a2a444f98a7318ca2982627c2d10d721af428d89bd0d7e207caa182f729a615847f6860929e203b407b940300f61d9479a93cf189d3fb63e78d2d011a53bc79342f78d7e1af435c8693161648e4a6680192a5a45240468f2713ea24cc4878039004a1c4c2828d83074e0d048c485cb197202d40c786891f16185481087ab0dae205c0e982f69cb31c4ca3e8acf17122d246fc8a77154e29945288b3f0b963ccc22783fb0a5244fc882835c9bf31c4c2828d832042301c2948f8b0182044c40b859b23c1369e386871315192fd630293690c052bc6282810d186613f46d38817103617a43d58705162a0c9e22c8b2485ef474cab842d19046207c19382f7259e2bc443e8df905a21994334928d26d2161c30292790c890b46193881f14b2207c19382f717ea4b3c5788df914da21f443d83cb158e199416893c71ab6169ca8d90d89bf3207c43e887b08ea324e43887c926f92bc640f8327259e0f2c5788c9305ee207c3328669251a539c9b485871ab64f1c302809b0b4e442c3224c93903e0c9c96783cb05ee19946d785871ab64f1c2d38c9300f62ef440782cf1669324e40f832717ea2bc453682f70cd22b1c96783cb1b5e4da430286450cca29fc0b5819325da481c8e28e590eca359a578c327103e4b3c1e582f70cd205b45788dae97eb0c9c17b881f090621d441192ce91730cc445c42218666088413e444b8b7a324a1f4d32d1332283c5558a91157a2a0452d8a6f0db61c4c2828cc70e0a1edc83843279046207c1f483cb064e0bdc3348665089637e443e920705a24da46ad940717ea18142508337094a191402d814885a30bdc334881f251a544c43e88b50cd221c43e4931d1f761824301816702fe051c1684df98896207c1f483cb064e0bdc33486651bf24da49e38d5b0b0e026c2d386050c8a3fb4885d1651c9e01ec19c816b101e1bac29e4fed903e112c6fc82f70cca356c2c983e9116a0f2c334815517123fb48858a4d1492294452a8713275253a439d8cc6a2172b3c5c48b4924de27ac5308713221549bea749259a0b62cf2885ca6514c229a452f8f8d0a0a1b6c6b894fd0e093fb65408a5b14de113ca704df9903e0fa41e594090897207c1f483cb05ee19a40b6844b15e31274a218bbd134f0874377444b85ee1994334816d103e0fa41f6c3cb26e10fa6411832705ee19a40aa8665103e0fa48bc83ed089613749b48d5b0b0e164c3028645134e401490e49a787aa49d45788a07139e264455c8ac3154e54847f686890d420a1c145868b1605112e17b86650cd20c9c1f483ed02963eec0b3937087db11d458b816d02e651844d3801b0ab250e21f4c32705ee199440f844b111e0fa41f6940725ea11fa1f6c2f707d2112c40f866902aa4a34aa543e98896389c40f888f064e0bdc332854d0cd22c5c0b6817328c2269c00d85b30ab221c403d844d07d20fb4a50925f043a2b44377820324b21d941158df91c9e4cd4068927707060e24a7b88190e9249bc84c4df9a27e4aba225c81f064e0bdc33486650896052ca0493690c0a19142c392070fb201d40b5819305524bb47138df9043e4eea6fccacf1712396410c8203045635a41ea47d996da01ec42782d50ddd112e17b8483064e19a43328b1702da05cc225886528c20fbc8218559229254b400d952e88970fac596884e864f208c17b8665013a356c04c8fbb05ee199404e8d5b103e4a34225847710f619a458b816d05261824301937102fe1cd40a3814506560c9ca3389a719a6442a225c8231bf2207c1e588b505ee199404e8d5b013219a49468fbb0f96027423d816d05260fbc3ec844b1b2e0ca4a674df99046207c6fc82f70cca02746ad94a1a51a52826fcc09d05ee19946ad80990cd2207c30486031f7603440ca80cb08f60a4c8b980fd0c5e11ec6fc953e9c97074c80942f79c960bdc45a86bf0d7a1ae440f83cb29c6434c5638a6d274e29fc6d784f70baa553c3b291c4a9c70bdc40f83cb1c961ae435f86bd0d26538c9d394cd2a1d538e17b881f0796392c45a86b928124da48d684ef09ee1afc35e86b90d26538ca87d149003254b400d8d2d0a0a1c4c4ab890f1266) (q (ReplayFast.packedGroup 6 0x40b41a188d511da19a4a4e815519b5228e08c884305a211fc6d3947d114606843cf814b11562b74a74876523761994334856102ce05c403d89a701252b764ba89b314ca29ac5248a5f1ada3c8c34e8e191b3d22ae08c884305ee207c45582d0914704642e0884305ee0b4423f87cd0296023469689f51e4e0e9c937447f90860bdc40f888f0b8204644388cb708fd0bde08c814b05a2120c33491bb0cca0bdc2b0816715de21849d7484382320b447d48079108611d421193d490870b442e08da710861e7c3e692391f9e46bc00e8019011a0d0401c88232a5a51f48a48def20524fdc681869d1a1d210e16881191f5201d479294208b83208c2e0884302320b443e78b0b013202748dd86650cd23eec2b08be50559210e40f82d10f9e046404c8b0b0296208c2e082f705ba223c79a88711b4e4afc3b2947d1086228c5e991bf15ba47144bc89b714ee40c4578c6a115c12b764ba89b314ca297c2e585050d423acc1cd8af115b9228e6d38daf238a25e44db8a7714fa40a46c190310f562c8a421c82305a2026408c8b0b02960bdc6d388a28b830b4458582dd0232369ca3e884322f217046c4897d151a2a444dd8a8714c21a8434e91de9b13170408c82d1108645e46d3947d16160b7472c8e35154e273c4c88a6b14ae4f44350869d205a101c86c868915be362488e4e3585a21f3c5858099013a04648dd86650cd23eec2b084dd055a1d942e585290a0a38d272cc0991147139c96645c182320b4442191790916369c585814b05ba17044518955949a29849d9925921b1228e421848b05ba04648bc8da705a22c2c04c8f111f75210e40f8da728fa04641688b0b02961f3c04c82f7111e3cd44388acf1712113495f8b490eca228c45594e9136629945358a5f149255e4350869d0a0a172c62f8843202615fc29448ab9b4e4b3499984dd1155228e168811901322c2c0a582f71e6a3964273c4dd1f750bde7dd84f71f32432a08cc1190d7a207c17b8d6109ce2b041e593a689cf207c17b8a8f0b961c3c1688d61161629b435c8aa90a0a046466a8ac7141626542f8852909ce13749468a5889cf0d0c3fb85cb19ba1a2c344870f0a0a14a481288af122a139a3fbc6dd20c50bde1688119103e1ae435f86bd0d260bdc3e183cb10fa4e9c24094cd003254b400d9149066e24cc4878df909ba1fda17bc6b90d7e1af43498da728fa0bdca6680192a5a006c8a49029121e00942828d83180e40843d5947e85ef0bdc45186b902320b4458587cf103e1afc35e928d09de2f949de895501e6181432293df24392f962c78f250dd603ec97748a38d261ae440f811905ba0b4458583dd05ee36bc946848b1b4e1704a3e84dd17ca26144e18aa71dee40b42e590250dae14a42978b010a06228c56f900d034e013c123945697cb369c5f24daf9b4e29947f68a6a9383137494642f78d72369c08c86bf0d7a1a4c16882f707ba36bca668d2d003254b400d91491e4e27d477b902d1266243c01c80251b06301c81089c1205136be16887cf05ba046435c82f707ba122c35f86bd0d261924a3e85c11b5e25f45468a4d14c240c481684070686436446a87650e7e4ef44aa80b30eba3dae13f93fa9e634f841f24daf8d261ae408c848b05a20bdc1ee82dd1b5e3c46a3e85c11ada13745f2898513862a9c5288ef7205a172c81286d70a522c042818adf034e068c94b4be5a8fa2f946fc4daf8d261ae440f82d102320bdca3e848b07ba0b742e08d6d0f9e1af428d86bf137a36bc5288f1121b136be16886b90d7a146c4de8693103e046417b947d09160f7416e85c11ada1f3c35f8be50a0a301c40b87051b5e3c463b293bd234136be86c883f1dee40b452b84090b96317c296824d15fd35b64ba89b314ca29ac5248ef70a0a360c7c58c0720423dac4e0c5cb0f56205c2f486d721f20694ab845c193ae2a445558ac3205214146c18f6b0b961eac29686d7034a04ac26c42f789161afc35e86b90d262c2ca6680192a5a006c8a480390e2600942828d83021a172c0898f8b0f561eb47b58f108233207c16886bd05ee1f0c08c8d610d720f2c4e08a8f155214142e08dae93832a3c38b8a43065a1df4775880e8b83137454783cb0efa14a42de880f05ea1d7208cc2d1103e1ae417b86bd0796478426e81190d7e1a4c6b68e6d13820064a96801b229251f42e04e6d8e261c543be9095146d27064e087131cd9270616886930d721afc40f82f7116a478426e8119240e35b44e08a7314c247143b2947312aa03cc302864522160c92736c6b90d263a4c8f084dd1cda207c35c86931d260b4435f82f7116a478426e8119240e35b43e183cb13823cc43b29473012a03cc3028645221641c451d83b1254541c634985051b0614a408185bd019e203c331940e9e6347144ba8df914c935b6168881f05ee1af43e183cb0ad21cfca6687631ada0bd4575c8631025270635f86bd0d721a4c585923915d65334a969149126617064878df88233478426e82d10d7a0bdc40f83cb116a1f6c35c851b0d7e1a4c83889c1240e046469680192a5a006c8a4808d1e4e54cc499890f00721c4c2828d83074e0d0c41f835d016a35fca6d8c150a52408477b82c10d9e3ec491d41198e6e192416e85c112fa27cc5398a87149a29841d383fb0686500c7988d7f023230541ae868905823f1c459889d11ea) (ReplayFast.packedGroup 6 0x527c9b58db31df6182403d80d102ee18447dd809304363caa308c119103e05cca0690d308ea210a0bbc099161605da2ecc4e705f9143e96e8acf14b1139e308811909ce4dac30493b10ac20b4c03d44e78c22143c35f86bd01fa207c301863909ce35844fa8d2d1e4e4504a9983430bb1139e3088609276204642b085690a1e1afc35e80fd103e1f3c431886f116e03c4273807a916f182406886030c7244c489c809503324ef43b288a7079e12ec9fe8b891cd653c489a90d92312297a453c72b213d228e1ca83a11431184635f86bd0d721a4c08c881f161648e46b094cd00324524499890f02322c2c91c80fd114646bca4f861107424502451c119161603f41ca86118c06182431c80d12282325c6c0910d0bd2133c308850b03a22c92287c1190c12143c9d8856111464dac57793be91473354959819d1ffd143e431879483cb4ffc563411981fa13d428781e502324dac0a58803a6e21992287c0fd09ea143a2acc22304e9143e08c82fd880a03f214ec3c3116d079608c80fd103e079427a936b07ba199414e854d15762b044018ac6853b04640f280fd09ea2c5c33286690c1205cc287807908520bf414e94f88a1f05cc3e985590b12143c29fc21f0de9143ea3392b9012a0094a4286db0f421cac360941887bb2db45e042fd88f63f6a168c293114d079608c80fd09ea079214ec09d01fa13d4287933f043a0a5c93241e58cd22c5c0b69130823304640f2829d01fa13d440f8abb1582182416893b10a7e2b1a14ec11903ca207c07e84f50d7a18249d8829d004215b41ee916a853b03f435e954305f9079640f86b902322aa46b080fd09ea1afc23d829d15b64dac51581e50c1203443a98a7f0842228c1f7475383b60e64886429d903e04646b08ac1157603f427a8b670c1218e40bf929907f2550c984411981fa13d435c8b670c1218e408c936b05a20a749d8854d26e21cac7288753154a29a45139109147d1d4e46f8803154e29ac3a98a4091bf2aac5228a6f0ea71b6c4ea429d82321afc07e8b670c7213d49b581e51b661af43a984750842018414e83ef11465334985941891470bd443184bc8ea7046435c82d101fa2d9c31c84f51b664dac30480d10d7e1af4421847b0ea6198c1f883f706d22cb437a4843a292450404683a119891d4e85b94f7216e53fc3a98aa71452331453e47539bce0fe414e80951d5e13ec8f442d181fa13d498f411981fa13d430480d116ce18e435c817f0cda1534aa182d10232295455e8a69144e0d0c20385d9875a47ca08cc1190ea61b6c2ec47539586295c2038a6a8bb32e243d08e370ea21d9c5558a5b145a29bc1ca83d716290bf627a860916ce18e40bf866d22620bf403a8e710ada2edc37a80230e5608a2168c0fd09ea18245b3863902fe19b42ec954301a20b4494c45d98d7e1af407e94cd00320bf42b645c19aba0fc21eec79907b915fe0e88f388a7b37d414e451b8afe15e436843dd87ba35e4427447f80ae151217ec07709e244c2168c3f90233046452a8a571bce296a08cc39523f103f616880fd0f86046423f814b0efa2c6c775875d02e31bbc40782f5014103f640f80fd08fe04640a582d105fa46ec33286690ac2059c0b8807b1e4a269c4b342fd903e03f45478ac10b961c3c4118aa90a0a0bf2273cf25279d0bf608c847f103e03f417e8a8e88ff03f4168881f16160bdea5b8fcf21a50ab61568f250dd605ac29e40fd82320b4440f80fd0f860f2c17b847f0efa2c6c7d98df10dde1d749978669055a028223fd1bb0cca19a42b0816716764eba17bc2d102322732169c2271e5503f64118da701fa207c168811905a6052c2e088a305ee11fc0d0947d09ce25f454689bb150e29846329031069229cc28d8a1f0772487473f93de8a3704341d0907f2481139e39b89c128fa139c553899114d649b46fc902d0a521b242e28841107a10248a244e7a8fa139c74a8b790b9640c429485050a062b843d684610fce515c3b2909489cf3454532447fa29254b400c801b003a141401285cb1b4e0bf6273852885ef207c168811901fa0b4c0a5956d1b4e270496642d381fa170408c82d11f5201e421493d505fa11f46d394b724720074012882305a204647d4842900f24f5423e94b72a5a172c40f91490a0a313a07ec82308fe122c42182f70232052c2e082d110a6228c07e879f0a36369c16989551b4e06843cf814b0c9217646d3947d0ea62a9c52b93d124da40a486c86c923151d4e81685cb204a2de43f390310ee224ec58088df0b961f9c3b291930dde1414281820514a21ad459e86d7075a07722ecca6514d614142e5852909ba1d4c37642d395222aac1698ac28a371e7c0a5952d0032006c00e91491b4e0094169c5050b96464a07ec8431146207c23f82f70232052c2e082d115ba11e416980fd149a26f453040fd9b4e146c2ec80fd137a295c52885cb0a0a14a426e91210cd126f686c87650eb646ec3348561275d03f66d38b890a3629945358a490a0a172c1ca852909ba03f2169c14b1b4e2b745c4851b14b64b3426e839501fb26f4332866923e6182430191050ac24c740b383f90fa603f40a393af05a612da56ecd2d13ea3c9ca9990d91157416c88e48a395da0b4223fc8230232210c17b82d108fe369c3cf87370c9251f4451897d151a2a445398a4d14c240c48f183fb182a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x142c5c7804105ba1b6c7b3868505e61b4c420851b0e7635fc64287ff834a049c26c473b8d0a44eca9b8ae1082630421a8c98113ee26fc54c92a114ea298c54f834f880235fc8e2876f0eda304429e881d0c2a0d441a787fe8a7b235440d85e918a20a34a4d428587d207941e580fd1e820a1453f8a9d158e43fc29e8a58850b03f40f28f4107d20f2c35c828514ee4a9c5558c050a7a2942142c1e507d20f2c142853d8d7e1af481b91650a7a44a2142c0fd0d2607943ed8f410e7617741f4851f05ba404464c90411d260a1434282f30da21b4c28d85970b9a0694579428583ca3d0407e86930fb61cec5c790110bba41047498c9907d2147c16e8abd14b62a0436d913b0a161424434811102262c9c14248698a12142c1a383450c3e224ca9b81d312561a0c8c2473b930227dc4df8a99254229d45278a9f08220e9c41f876f0eda35fc44e88b31822232447e873b103a18541a383450fff1424449473b903617a4628835b06ba082407281db24790fa607e86b903ca0fa48c187ff29be192407e86930d7207941f491830ffe00c439d85dd180e51b239dc98113ee2a5454c8a7514c62a1454f84010e26360c2828f8b1afe20fc434873b0ede206c1f29053204d1ffe07e81e507d2460c35c82dd0d26237c4c289c314ee2a1c9538aab10821b4c20981d322a10fa635c80fd05ba1a4c3ff8031137a2704a98868507d127063f881e4937b26044fb8a9515324a8453a8a63150a293c38985052a111ffe07e81e51e821ae43ff88df83ca03f47a086930d72237c1e589bc8fff29443ff8a76937b1ae434985dd17da4eaa46fca9d130227dc54a8a99254229d454287130a0a3e2c3828c0720421ed41934265a022537a0f2c81f0d7203f40f28031153a2b0455d88631ff6466c56341e58d72079407e8265154a2a9c46f896687ab2a1c3868aa50db64eb4112872b2ad6213c3b283d492cf4a9c6078aaa87db44ec2e58f1d093e140c1f648b78bc6178478f8f831132246c45b850d0b861b4415e8683115d22de2e58f1d057a3042132c1e501fa0b7434988b70e162b4c3868da70e2a29041128991140e177430b9011192e044c0888a290c3e0ef402a81eb04c922de0f2835301fa0b7434988b71532272c5018a7b0bba185c8088c072276142c4b348b78d7207941a980fd05ba1a4c45b8a9b140e273c9528a7d0db62d3430b9011180e44ec4b3c5091277325c089811115be23146f480e30bf6146c27248b78db622dc3498e931275255628487a10bba41045c7881d06a20d3c449861f1186244408580e32aaa17ea49dd0110bba185c5c78610916f03f434987a11f16142c28488b691bf218c5ff48b793ee260457e85d914ea27dc4c083278bd2206c1cd8327244522d661c8a6a8c232d343084843969a4aea308c50925750fb672586d683cb03f435c81e51576296453f803115824c143088ac68653142428585dd071e424411d8f8d1222187caaa8f4683cb079455c8a570682210a142c3ed0c3e2b7c142832890871ae407e92a51ae10fb6285913b1f1a044430f8adf03f6082c194ce0f1602438c36841e581fa1a4c35c81e50a3e0fb44218329130a27ec4e18aa514ca294453b86db06860e9c1fd90831e9a0d742f185e1155617d480f953d0da21cac2e48fb108790ca638683ed01fa1ae442185dd0d262e3c80890411d260ca453d8a690a16142468c43298d260ca2421ca9514ea293c5698acd14c50fb638680fd0d721a4c74983ed149e29544b88a0914a24fdc7c58b8b0a163dca1f6c0fd0d261ae416e83ed15322a9453d9003074e184454c85dd13962634a808abd0da254dc61a91e31e710fb635c83ed14ee4c143088aaa87db0fb434982fd993240445c78e9305f918464318ffa87db03f43498e930d7219244c089bf152a29d498287a115fa33242858a9f27ee0fb42eccb270c2d0fb63d093f7074e206c1f6840f203e0d721f6c7a1074e0fb43f487e71c6e0c642e48c8287db1d943b4876b109e30441fc801718a10f563f4874b0616504a194cc9905fb2bf428594c083cb03f435c869303ca00c46d383d5231e389c95791b5074e0fec1a1811905fa0d7465c85f521050bf636d94fa83cb1ae434980fd10c63fec92a92fd259e0d04965935f0bba35c48da4119952a2a6c8628a8481fb03f427a8119103e0f2c7d981e509ea03f20f2c2fd26d60794332881f07da046217ec0fd09ea0bf40f2c0fd02321af435f81e500321f2c4218eab0c2213c48d69197059605ac03d83290bb2395a437c05504ed184608c86bd0d7e079400c80fd108613c48d6816b00f60ca43088eab0f960b2c29a853b15d5210e0f28db303ca1af435f8019023203f439187cb0042007c308860901e24ec45de856d0de201e42e990dd045118460108119116a03f40ba919708f60fc42b685d30b122f346cb41e581fa13d40f2936b023203f45de8d1083cb03f427a86bf0d7a046407e81e5299a006c02494250e4615142e9856d0cda380489841e58d7a046407e872316ce2edc3799037267e18e43b28bbd0c1205fc336856d004608a419681e510fa11dca5641e58c12034440f8119116a1ae44f281e529e22b3c41f933b20f1046607e84f50231176616c82d719850f3613b827906620f32273caab145a296c1d6925c82ef0f3413a411989ce046407e8aed2376199433485610bb2) (ReplayFast.packedGroup 6 0x2cd4111807a8b2b27dc4c08595149e210c40e834b069a22ac4f2c61f139b18641be870491571a848884843873627dc4c085e7274a4e241938e4f0a1642945104595882222ac5724293953227dc4c08a9b15a61d9c3d08c0f265238dc3f487e727ee1a2434582bb0b2a320a142c1e5050a177424182931086052c9a0826114be27067638a7a908707942418293050a177416e8b0b05a227bc4db897914fe29f453d870d0db61e845c1884292ab10bc64c42d1884e0b42149c60b03ca0a4c0a5826112aa29ac55c86db01fa30e2130c099013a1f3c3c28df1279e455c130495581fa182c1428293006207940a5848b05ba27044aa89cd040a358c11292d2939b02740f291b10de525562ee9041171e1c3436d87a11706420c6648b4d27ee411c2178617227625524e0c0fd0c160a142ee803120822e3c38682dd13d64a04534851f0db61e84421cb4d27ee10bc42186168d732e3c35c8ade8d7f369c3868715087a2902149c1e509160a4c4308ffa885f1a8444f8adf122e555464886c9057a383a19fc5c71b3d0a4e7fd847b013a2c5c1688431108a10bc14994431b161bd404a81fd2672086419f428581fa0a149a08a74850b0794142848390ea120a142c0fd0d7e07940a582850d3a2a744e080fd14c655b48658eff149d270607e8a9b153a2b4c53189bf13ee260454c87a10e774fdc68c46bf81fa2a740f28b0b08f64a8435f8ad30e7526f621682d08e7703f45858a9908f61afc54d87a117062a1438180fd271210f639593e6850b03f454e843d14ea33543cb8284887b1cec07e8a9d0c160b7424587f108791cee07e8a9d03ca2c2c23d86bf0e760a1453a473b81fa2a740f2847b0d7e2b4c54d8b0b15321e847c5847b0d7e2a6c4fb8981153a2bf42ecc5090a160c9c2ec46bf8f9621d443846b9a1c21ae21efc3fd092a0ac41ef46bd9162232403286830bf21d0c07181ed18291ae6a0d901316020ff424a41e5903e1afc35e81e50036533400c86b9229203f43498d610e7627d4a2f886781fa4aa400d80190092243c01c804310ce237c01283cb0bba32a42fb952d09ba3b542a248df8bba1c3465c85f71d46146c6428c992022325c7e386d30226142c0c384d904723a42433c01b00320124499890f0072177402185f905e632a48088fc70da254dc26e8ea30a3654b428585bd0a8a1c2c1e580251d22139411c8f028e7707946b080fd0d7a1afc95486b92292006ca6680191266243c01c86930e76009464c90110a16142443380fd2552460c79383950682488c089811108ae14dc63f473b8d7a1afc39d8867a682023239dd4cd0d7e1af400c801b0e1a03f49548933121e1ae48a4869319320444808850b0a12044c5928afd12ae00e468c8d2d0f0a3fec427904310ce36521a8c5dd194630142fc8d7f05e621047e386d101c615e42098e9683cb207c0f28b0b0d7203f439d8cd508ee1f3c16e869311be29949538aab137a0d4455349bd8692270c4c28d7f107a409436886d30eca3ce43ae8463034609fc1f348df91be0794585873b19aa1a4c24582dd12761ffe34285dd1afe32148088c9920821b4436985970ffd24ee507899914de0d2419ec5dd103a1b7c808833d1931237e0f28b0b0d7203f439d8cd509160b74349898113ee26fc54a8a9f14c6237c4098a9a91bf03f40f2873b19aa2a7c23b87cf0d260d4643e832f07960d42409c3491afe409481888130a162b8408984630c2e529c1c548138c36360408989631e723f0a39dc0fd0d72204c34981e5161600c439d864901fa1a4c35c81e5161600c439b82df29be0b742ee88df13de26dc52f8a8106923d343fb82651afe142c282893b0c2d237e3ed82dd10d20994020850b0a122e3c7498d1890d326cc4f58a6f211a0994285850505e654dc368889f0a363f4a16fca9514ea2a7c531840127ea0e6c1a492011fee0f841f18e6503e63eb416f473b85ba10f4132804129be3a4c2ee8c991952142c284873b14be2a047a6902d12751cee5c78e931a322e3c5358a6f211a44ec17995370da2146c79c873b2045204e9f881e4887b2a5454d8ad314c60bf653a89bf13ee26049fa839b069239941c2823b0222044c30f8f8b0c2a1eac2f38d1883cb03f404f81e508ee1af435c80fd05fa00c419692690f9621f419783cb1b9220348258c7724e250c217ec6b903ca11dc34982fd087a1e5c3e5887d065e0f2c5558351901a204c3b285bd06a110f607e86b905fa2a940f28aa72682259a17ec0fd03ca11dc16e869305fa1e5c3e5887d065e0f2c40688130eca16f421e88692a021b42434c5dd171e32648088e932a1a35c221eca9f06a320fc36b83f91de90bf607e81e509160b74349828506a20bf44e78ab9287e2b0c36d843d0e2a2904308c5dd1ae2321442080d107f20d548f88ad4887b17746bf8c85169a32643ff86d285fb122c17e89cb2a02321464c90110da6049c28581a51d350bf638682fc87d32e3c2ee86db0c210d469a081e4865b21dc5df428581fa19244c089f715324a8454d8ad30f423e2c285850926822a7c3b38d7f181e379c3a492ad0d120aec64141e5903e079435c80fd07960fa4142803106a2537c07e8a9514ca29dc8c18a5117120fec227896f26c6288c21e8055182a44fc1968de286a31ae407e82850d2619244e0835104ca3264749886914f629a490a8abc90d3)) (q (ReplayFast.packedGroup 6 0xc047a0833e87bb1c248eb8382867f079435f43019fd23d042ee88ab171e1b6c5038ed7069a0d2c4f241d581fa19244c089bf254229d454d839b2306293c1a08f4114c6113c73289ad1d1e0fecabc8163291a08f418f853d11ed046607e8119153226344e58a03154a29ec85a85dd0e1a22ac17e81d514d20d24227873b2a46399468c8e1321c20cfc00686bc85fb142c1f441d581fa2a643868a7b05fa37549fb81d5047a115c66841d58bba22ac50189cb131a2b7c45d8895126a075488142fd81fa2a642ee88ab0e1a29ec50189cb131a1f6c3d68adf1176231417e8a0907ba113445b86ff0df6540c30c42fd868231fc0eac6f9067904663ed80fd03ca04640a582fd130a270c54a8a6514ee4264180834907361c3452893ad1ae217846ea8cc915fa3e0c115891b044a0754185849f0fda170c28642fd85fa1c3401b83298f42411c2ee86db169a4fdc57e8b83171e255217ec7db130227dc4df8a6314ea2b4c3d0873b01121a7417e41198fb603f409081e5023226144fd89c3152a29dc84c839b0e1a1b6c3608a3b19922bf4115823d04ca0fb42c9832914a210b41128b4306d603441de8a2303b604cc0848adf1db2383c2fc432994ee1f6c84c870d01fa2a541328dd50db61b0451d839b138627ec4c2812103ca0d0449c83291eb10fb68809148865303f454a839b138627ec4c281a108b230948a494b1061604240d98a2307da2a1c395886f162e08642b1426586321dac3f441198e1a046407e8bb304ca177401b832913de1e8436d8cc713650ca607e8bb304ca17743d086db198e2d3419448b7a1c21774455838307120d3449a810d01c617e42fd86831d46469480986c90fdd0f765ca816d07b909962168a7515fa4e24112826486531e8482388b68233079408c85dd171e00dc19489ef0e1a2e0c3d086db13674fdc57e8b4d12ab08f4593895486531c340f28119006e2e3c09083290b261e848238b83116f33249fb8afd047a2b72434d047171e1fa43f390e3202510f63958b170cd250cc0b68b6c86532e3c2ee91010036006400e8f2712660d045c187a10db633249fb8afd169a08f419441198fb603f456992df023210f451c4329964e0ca235cc20501991846102825489072b84449811122290fa634e9010867f0d2422785dd1c263e1c35c4037808200f401b89c2855b1c6438d8a36850b076c50f427588fa4b14a65426596860dac06883bd0ea62882130c4e31605048640f82651abe0794142826101fa048443d82651046537a090c1e504ea1f3c07e8261050a099404c809d0296208c4c289fb152a4a9c5558a65154e3d346328a5114ee20f46f88765277a4f3c376833f237650ec03d82ad02424c0a1eac98113ee2a7c5318a9914ea10041a4839b240220fc3b6876f07c635641c2427583ca0a1407e826504c2208c13a434f94c629bc534919b14d509d6168887b29bd09860f28285090609d40a58260867f46ec04a427590460a1413281e514ca052c13a43018e1a332436d89c313f62614a9e8343074e3ccc49c8503067d09d65528aa70e1a03f454a8afd0456332436d9099275a0d246ea881d268229dc1cd830114a22ffc11281d506160bec17c849f07a907564c289c31f06246c4fd827504ee0ef402580591446147c0ea860d116d0c061a4881d0bc227ec4c2953d0a06304a142c1e5161618441428b0b04ca03f441182d1954a259c5534285904607944de82d1159e0a14132848316160b744c289fb13862a945288a77154e1b6c84c870d06821c049d68939087a2a1c2e583ed0b8e140c15e90891a620cfa142c0fd1b6209960f280fd0c160a141328031153a2b1c58592690796349c8c6426581fa0a140f286490602052c1a785dd15d621ec132868507d255045c389c087d321ec3ed860b05ba25d44d989eb14be21a434e86a111760bcc26e83e91f6629a21f4c2f30d0a177436d83e91ae2137c49a42658bba182c16e8a0f1332275c5378a8106920e6c22795231ad20e1445590e10476044430f82650d3a2b8445886bd11b630441efcfdd07bd2bae32480fd03ca0a14180834f02962fb42ee860b05ba2b0c507899913ae22ac49d869d15be1be47b34adb873e0e541d08a4514b6393c5164813806e1bfc1c346f98d3a1c3436e86df112a04446a880370df210ba1a7c60b130227dc4df8a9f14c6204c43d8a7527ea10041cd914d05be1b6c1a74813937e27dc4c082dd153640c463288130d3a2bc2566c39b22990c060f28b0b060218461e5809d0cd219940b68d5b26e10fa61a88c7f0d3a1a841a6834b15be225442091ef09c2104c4964301959a0a1458583010e1a1c54561942b157229041f4861114f90fa60f28285161611ec56683010e1a1c545208ac328561c2c2458c05111e295c438822519a61274379430181fa0a145858acd05ba0c041f49501157a2ae441e88410ffe1dc43b990df0d421a7498d43e9971e17741e983e9140e2b0ca158d711082321441e90df06aa1db478243e98bba1b6c5a687a1170633249fb83e886030a1407e8b0b159a079423d82dd0916223c438879f06020fbc1fc8adb27152b7621785d895b74fdc2ee86db198e2d3438083e9158650ac42043e98bba41045c79047085e0fa430b4acd850a079458580fd05ba192454f92a105260f2c43d8a750b2a1c4c38a8a85147240dc334816d1087) (ReplayFast.packedGroup 6 0xb5c03d450b9cce325a241d43b145d10f60d381a5070910be1de849087db074c5ea8c2487d30e6451543df8f06277440643d7803a4af2043d1d3010d0d4650d8c1b14910ca63898a72810f1c341cd808685bf1db43b788ae8527007400c801b12ad021e04381e58ee2387a043d1ef0bba22bc0438935103214244e6414b8e1a3152043c5dd18fe1b7436f83dd010e340208cc1e129d903f639185d4806f207c411803681af13742ff403781fa035c018811903ca2f1401b412182c207bc1f24037823203f414980d70242079401b814b05be0ca44c289fb13864a9c5558a65229211e41a48f4d04de29445538841107a40c43b286ed212a1bbc26e8a3b28ae08142fb823507ae205c0fd8f1e865303f408c80d7052600dc19481e50242373c16f433fa04a46748b0432983ca04840a580fd05be27d4638826f15b60ca43cf8df1067d0ca656182fd0e1a29bc1a48999141e4fdc1949222867f2b0c17e870d034229bc1a489d71332283c3d6881312762b7c081810d0c261be4516870503c22c9c0e484c32b010ca6561870d27ee0bf453789d71332283c2308d03085e24ea16fc98113ee26fc54a8a9f14c64aa40d0847904de2b4c54d903105be1eaca1442df869237549fb8c510906224c11e846102220e2a01bc11901fa0a4c06b94df01fa07940a586490e6e0b7c5f68a8114de2b6c01b426f90fa09ba01bc5dd171e00dc17e88ab0692113c6b4941b21c20e1411e823b15be044446b83df1efd0b7e54f82df14c629d49fa840115990bde1029574852704640f280d701fa052c3c290cb04da55243764275889e506a06bc11902420bdc08c812101ae2bb44cd40d78232079406b886d04ea159c590876284eb035c23e8475089a03f4149812102323d3c4fa8019003a006c80a85dd28be219c487803912660ca41cd86a10d3a09d42fc870d1922438463783e90f5a2b7c37c8594865311f44fa80fd1e9e0bcc26e83cb1f65035e08c8aed0526079458b81191fc203f409092a913ea007400d851d121e00e4a2f893310ce0b443cf87c313fa00943868c9109ba32149fb8dd501a2035c0468351283e3c9c3c38b4b08420db437687350772254a06bc70d1baa4fdc6428c910736478c19490e101ae340c9a843298e1a4fdc7a8869d0d42367c1f48457085d0b4671c8d8e8527079408c87951f52219485c411981fa0a4c0188293067e046409081e501fa11d4934887d19250a4e19f80fd023204840f2832902960a4c54a8aab14ca0b441a48f4d10fa29442858a3b0e2a4d8c22688710f3e4eb2149c1e50652052c08c833f01fa192414983ed08791afe4f881fd83fa091221ec1e50296048407e8a9f2542298c21e850b13aa28e2285c337076e2d9473f8244887b03f443e8a4f272a43644ea8765147245dc59e82050cca4f1c378429385260fb65f6954c86530cfc08c812103ca03f423a832905a221f443887c907d90ca632480fd03ca046419f86bf08ea2c5c0908329087a142c1e5887d10e21f248d88d270dd9142e23a80fd0e12142c55c443d81fa046419f864903ca1afc1948475162e048421e870988422ba41f7816d2386087c11382a6887b1a143ed85dd16e232149ab8c4521f220f401b8f5b01b20d043b8881d006a22ba194c475024207944eb8abd06522b0c43e88710f9210f2194c70d06511afe23a8a95254204a41498a3910fa1c546aa46bd872a29422b1c39514ad142e34285dd0bf200ac9ab883d006e3d6c1a08f5701c21db43b78c7f115e1b8482643dd915e304444c8483022241fa1eac16107c90d468018f572aca324219fc33f02322aa45638abb01fa2a743428c91107a466c26e876515820f2c376433f81fa0464324833f06a20f2c1ee94df07aa2fb4285453d844a1bc21eaca6327ea0f52285ca9f14de4b5455e43dd81fa046419f835107960484429864907ba26144fd89c3152a4a9c5558a77154a0e6c36d9103108247bc41e83f908261d943b688af00ce304446889430a1645242c987c90a7a2b8435a8457047a328c08a83888a7b074c612899f0db1142e0b98b0e87bb03f408c833f06a20f2c1ee80fd06a22fb40f28abd0a7a158c38a8713148a142c5484595873643842ee88ab05fa2b7c46285948ac7177445582fd141e00dc5c781e51fd2158c56f4595971e177463f910306960d0430f922a8ac7349c37684dd0bee383c15794428a7b04840f2843da20227d21eec3cb01fa07941ee87150e2628e4542843d0a172c5c6939432887b04840f280fd22024aa21eec0fd254203f454c8a75153e3fa42ca43519536281c4e78991154e29f455c8ac328561b6c1cd835118fe1a74350834d06964ca48f7883d08263dfc3b688af047a115c3db83dc867f1c3407e8119067e259c552433f81fa04643ed888f0c920a4c01b8b8f0652280ca808abd14f642d49da82fd2a6e0cfc22690e118de0fa43d688bb2636138449a8d0e87d34fdc7a88d3b1a1d0cfe09081e510e23d943ea429385262a7a08cc1e522f20462180d0e51795075616482a6823303f408c803103aa3d0456041d583ca048408c80fd00624df40ea8aba855708941de836a83ab03f401881e505561c4438781d514850aae07e803103ca4b7c52182ab03ab10f45474119823207543f88ab883ab04640ea87f1154d075608c830103aa1b6c07e88b523063e8a180c11903aa))) (q (q (ReplayFast.packedGroup 6 0x1b141e183f906b60d7410280d104e612ac0a446c58036007400c86c5131645041e18f27096a3e3c0218047181e2f84573894107de320c7ff82a697c312d47c7801b003200748a083c3181e2fbc0128be1032a24dc3cf8c930f46119414989411b1e52eca0283f097c31a942368be0981f12d47c78e05096a11346074c93896a303e7c7834107060e1400e801b003224cc01c885917422e8c74180c10df62072362d141096a3e3c793801b003a0064024893300722834362844d10b22e8442d8ba322921a4c352862906820e0c741862f0df6440c4d246c5896a3e3c793801d003600644998039068243ec36289412a66303c573846517ce0d7405b90ec8d8b45041e1801d00360064021804707de1b141538c8386620b241394c0f803a006c00c89412a66361a362c01b003a00647938195126e12d47c783ef27aa158414d8fa90d2632f48554195896a3e3c245801d003600640218039141a192434c8b7b0d8a215c22682f1068243ec7178941181e45041e18c831316109c1f8915b02f206540a44c838d3219d470c8c579e9613643694c0f868243ec5bd869910ae0bc400d801d00320124499890f007228347908cf5159a26948a486290c5654b48398b9d1df22b841eb8c110f2e27d42a3c6751ae512d636390d30036007400c80490086011c01b8a01096a1c2c60783d7066e09ec1db83c30e263c9c8a0952d1e42269427a85470c5633d48a444b5896a31c4a968037140232ac50680371402007400d801900860a741e181490c6618e406891491cea269225acc712a5a011c01b8a01048e1b1c869801d003600644998043121e00e4649914112ae0f0c7938341072a320c068835f06ba208c10282bf22921b0c1398d2119da2d1425284b50a12044459388711b76315a641cc71190654b2649c03719262802641c03714021cac6418caba282324e67a8c6e9907283401b8a0109161b1c869801d00360064487803912ae1afc0f193d729aa0cdc4d29149004a19c434a88de98e300dc5008cf918df208c8a44c0f8d8e1c348694947968a1c342f28c070a0a33ec3558c0e82b7056c71146c7903e006c00c801d128e00947c787a910421b1c8a449479042452440f8f8f128e2f6c0464c0b8cf617da4a3c81f0e42011c00e801b0032010c5b78c0b1e4e0eec7c78821229231c4a968c6f066a320c04f8e550d8601ec3328561128d320ea9691f7140131c6023801d003600640218b6f18163c9c41091490776221441b8f8f278618dc8a0809f133e39a464b4c6f808e007400d801900862dbc4109149110a3e3ca0c87170a0a08d46a4870705261e7c6fd4b6f8e5e2dba605cc0b18de0d4c00d801d0e422cca605cc6f013e280400d801d003226949e186c5228219c460591490c624ad2637d4191042452463788b72a5931be442949922820f1c31d8c558e4220da627c01b003a00648a48605256a180c34984f710463e3c7178c7b12820a4ca28904b10ae216c5ce879f089a0f5ca4b87d307e1164656d80970126025427a859100ee01e43cc89bd0dea1caca0c822922322f0404689ad1281164604b8093012a13d477d9149004a01244998043121e175c99385450c6e18e4385872b228226cca0c8a010ad634846768b450a12041c085857115fa0a4c3c286f50b2254d232cc6d10da6353456f85c911ae248c74685550cb130e63c48caa986b179c7ce49d1806e3e3c2268d8f053627446e5807a93a300dc7c7816d13a13096210801d00321e7c3d487b307ae0a4c609921b27a9304e574817900ee15ac3be875a901318ec02a8db50792079c04d809922fe20244f681fd83fa09f2607c111164e1c1c38287ad1ce52fd655086851595037606e85f897cb0fe44cb4bd581f64552241c3b509052f4e5fa8ab693cb27fc01b8a128dc3177c4cb883d0bee0b0c0c685811822227403388c9122e252c5e98bd501c60d544f286e110392f5600684e497a7177c2fb858109be1ddc4f280e3017202dc40e873d21a127962fb85811eae27944494bcb801a02dc86890690b3e15525e2c28b07c12efe565869915692d365a68a80970739345654b65955619d45514b4d959649f45eb4b21945a2ad467a8aaa92ef25dc01b899f9642267c54a4b359ee24f6c9e24b2d9c062a8a591c45b14f12c864cf8da09637288c6518a76961f027419c4b0b8b460af2579c2350a061eac3834af1a0860fc2576c63b29892bae04f8ab695bb089c03d4adb8f1e3442567c4ff0a062b8a566c67725f127f6262850c93e3370455a8671153d1b86370877693cb0d147ca877693bb299452484b1143507160e286c2938355fcabe49bd80f62db46c846c798d63e3a35fc3c300aa1afc13d46c38d8600dc36347dd83c61f724d9c03702ad25564cf89550bf1267e2ef85dd1545266e5588ced154d254e338869512a5264e6e0884092cf157c26d495780aa0f0c3958f2e92ab37043388ab480d7027404c832b04f601ac25b465d875a0d1c32e49539922348436884dd132524ee1dd8e54916f18dc5b348b581f60f0431d8e8902a5223e5498a47104251245568867902e42a229ac8130dda027417d85351015204e3768b1d102a14d629a8eea8fab399c65c47838bbe2ada39dc3bf0161045e08b8709911a3fea08bca8303b604343058399022e18dc9b386048df329c4305844f272516561b68f5d01f6) (ReplayFast.packedGroup 6 0x24cc4878039032a27d411b83d300860f3443e802513b24b7c6378d2119da17945a283a302261a5428484938f5a19621e6c1570d8e02341e683f9092610441028cbf1e4d124e20a8157283208d436390d3073e1c546a580371402007400d80191266243c01c825504ae0c6c187848d09264d8c40c89d916561c146eb86d90b464864292892c879b00dc00e801b003227644204237803a006400d89410d8e434c01b8a0102ae5064499890f007231bc0fbc39f046a3994230846306922d1496b89d480871b1c86980371402055ca0c8715003a006c00c8933121e00e41cf8235008607dc0128c6f0bca0e8c3cf87ad046e11349b1838910320d2c1a6950b2a090e8e11a839f0e2a1c0c40c8387070606c436e87071f5e340c08681110c3e224c81e8690846f21c441186c283ef00dc0ab801d003600643be87c313521d74a4b875b0dea15ac2c28229235211d4609404382ae506411a86c721a606544fa803714021c5414986db1fd22e2c38285a303ee010c23a83cd0682208c40e85e52291010e1fc81570d8e007400d80190086283404684111e4e32fc113945322b6450c1b683d1230e44bc992914883ef00dc500801d00360064499890f0072210441f867f0d021dbc4118b0122922b7c2f29112832b007400c801b0b2231c4a964157846e07dc36390d302ae0654046913f047608f4a5880471f1e007400d8019006e2804499890f1f1a044430f8d2083ef006c00e801903ee26940238f8f006e280479382251046492c8a491410bca043467d8b5d2a5908de0238c6f1f1d07de0238f8f006e2804338801d0032006c1d189410692011c7c780371402065404686c721a60e6c11b85df02ae24cc4878039103a17dca6d865b0cae132c732854d0ae607dc36d815905260abc3c28d328747011c7c780371402177c1d1834109550e8e1d180471f1e00dc50085df095717e40688f27044a2d0c1b88ca113e90e8e0ca808d074630144fa43a39072011c7c783d3032a023436390d3073608dc01b8a010bbe055c00e801b003224cc4878039127217dc40e865709961b7c0b18573096a0e8a11bc01b003a00640238f8f006e28042ef86c721a6055c0ca808d1266243c1cd85f90bee08dc4a08c61069239940d980b5103a132c59286a718dd08de36390d3032a02341cd80471f1e00dc50085df0bf2034400d801d003212ac4c5815707a61b1424b8495030e06a411b80c700123c9c21684e0846f011c7c780371402177c36390d30bee0654046839b02ae007400d80191266243c01c875f046e304445788d515c231346cc84c712691d7e0238f8f006e1a5c50046c587a61b1c8698195011a0e6c0238f8f006e28042ef85f901a21b140238f8f006e28042ef86c721a60654046839b0bf206342558157003a006c00c8933121e00e425a8697046d1b161fc8157032a023420682bb1e4e1264270d2e503b6450211bc5df0bee13842b9865f189a02dc0d788d911ae226456f8935046e0e0a25ac5f9031a17dc499890f0072318c6088341227e3d5c40e81f70996224a255c0471f1e00dc50085df032a023400e801b003224cc4878039130e17dc8f78b87107a21041618581182222bc46a8445189a131c2cf89350aaa1cf440e4157808e3e3c637844d008e3e3c01b8195003a006c00c8157131612ac4dc8f271a6e0f32255c195011a115c22c80471f1e007400d80190682065404686c721a60e9c01b8a010bca24cc4878039103a1b7436f8b4515be2254088958282af06544dc8195011a113422b845902ad0f3600d80191e4e152c0bc8075085637720abc195011a1b1c86980471f1e0e6c01b8a010bca006c00e80191266243c01c8b4515c2055c1fc8413082a0fc4608815505a319fc32f85771079055e00c801b003a065404680471f1e00dc50081571e4e24cc4878841107e1a0433f87651822474c5cb83d682af24cc4878c050682104457286810cfe0d6c1608c10808f06540468bd7032a0f34168879f0d8e0234429801d0036006402180470d3224dc0ab8487184e1ea414983d70efe1d6c3ae856124860a9405082c704ed0b463cf86c721a60234429801d003600644fa944f0d261a6442a8937090e0e6c613914d052610041688940879b06545f1808c832b12d47c78019003a006c0ca83b700860f344a084651dc62dec14989371696497c79743cd80c2065636390d31e4e0e5479384b51f1e007400d80191266243c01c8195126e0d0425590f70d8a25041e68423084e412c1fc89f50ade0d6c41f8e190eca0b04608875f05261eec42c885708d61a8c570475f8ac23ea4336869307d6215c3cf875e879b007400c801b096a3e3c793819509561b144a0893717c20f3414984b51f1e216425a8f8f10ae11343498cc0879b3c9c2558be1003a006400d84b51f1e065436386c5128224dc0928043008e1cdc42c844d07de055c15382c907992f8625a8f8f17c21ecc1494be18d8e12d47c783411c26007400c801b032a1b144a0893721ee24cc021890f0072011c5f0844d181e0f5c19b879702ae27d43de82771c322b84102835b082e52cc6084c0f896a1ea47c74be18f3e216c3498b630ff60f5a362c34121ee007400d8019126600e45738ebb08ca2dcc7328e1317462b7c46b88ef1fba2d1c11d83e71b0e0ad414844ab9e4e0d0400c801b003a010c50680472282)) (q (ReplayFast.packedGroup 6 0x25dc04f850a82af208443f8487154218dc0ab8ba90025121e41085f1090e027c73344878be22204541809f156e19c42438ca3145d121e02a825e83d317c4245809f10422ab42438db510fe33bc31e80550e664aac6ed802103d2026c28e858a890f2adc338939114b906fe1fa83ef037e121a4fac47d08f600624ecca83158a27462e58d3881e303c404949b986824a7a4d4c6a523bd26968dd8b170125262e15183f492831efc2338858926f487407c900509e2181a453c4f5114d24d637786ed044e13dc03d4933945e1e8c513492d8ab60062493c47307dd243e68682ff10df11cc00c4849886a03d48f8426784ce130204ac7a31581024e0498094812f0edc72a90052969025604b8095003120a66eb8ab68faf33d455b478d8b0a1d6a3afcda3033d07f6397863b00b207f413d473d953a19ec55946c590ae2b220bbc86f02ed0b1e163833a8d630d2453246a78e2a28d232cca83006e29e2315c8951f0613142fd45d78e7a195a2cfc03d007e48c22cac85705e2216a2c8c72b176d146e2ef91f489c32a345148db514810c563f0849a8437482454d4157903e0a4c302821b013648440ab421b8c0a03ec18a80792166175c10d836b27920b5c02b8849105245fa10dc60501f60c5403c85d71efa20c48bf41578c0a03ec18a80f3096a055c93f821b06d60eec42790bd0f1a399c6ba90cc862b01ec18a884e896b13a430143d7813a121a1d7cce114510a4e1d78bc10f361e142168293182e023407f9453105a145a1d7c42d23b2305a18ac58f0c050a4e60b8bc1085a20b42ca858f046f20ac30142078c0618142c787d2811b10b4425842d07820db407a90b1013e03ac046836b03fe0b244408873040e02641538aef02ae01ec04d887f0abe333a103c1792532121c1f84157812e025404986c6811b10b483a9172809339842c54043875e249c77640398d323b12012c68d003b1db441e401b8a3617da00cc6c721a6055ca0c8025011a0ec438a80431f1e006c00e8019009224cc4878039141a08d422d8fe7071230dc40c881b069a2f5c2b988590e0a1a4c30981b30f7e452456f88b10c52225446984ff098a0454a96862b134a17dc7f583151c1d0096149801b003a0064103898b046e250421380431f1e00945b1911f07ad0096149801b003a0064103898b046e250421380431f1e447c01287d70f5227446858a0085271b1c869815728321c540218f8f1a920a4a11bc1570032007400d820713164464793804301023e3a103c4b50036007400c8237134a1b1c869815728321c540218f8f121e00e4103885b073e08d49b183890956206449a9505098a499a103c0431f1e138442b87bf0036007400c8237134a24cc487820719320dec19e42078d8e434c0218f8f02ae506438a84e1178e215c3df801d00360064499803908da2b7c11a839f173a12d448e88d1046e2694245890f0b221c14881859f10363e0c2f083870a1a04540268d2b04b2081ca2d459f8d8e434c0ab94190e2a006c00e8019134a08d4382890f0072207449a84c528be17da2c8c9a5121e00e440b88190dbe1b741c38899016a517c2fc44e1896a006c00e8019046e269436390d302ae506438a80431f1e243c01c88551f5e0e7c11a84ab1656206436e8387113202d463344b580863e3c00d801d003224cc01c84e110b22e8c25a87bf128243a445d44e180863e3c0ab94190d8e434c38a801d003600644998039046a11ac2368573117512d60218f8f003a006c00c89330072216442d8b4717461e7c3d487bf0d260a4c1eb88bb0d5e1fec49b42378d8e434c0ab94190e2a010c7c7801d00360064499890f00720e7c11a8573046e20641a08349069a0d2c5958f2712821efca1e9141096a226445d846d02120e2225ac01d0032006c11b834912820d0479386c721a6055ca0c82350e2a010c7c788190e0a2cac27f85092a5a45243158c25196a4ad211bc6c721a6055ca0c871500863e3c11a8573073e08dc00e801b003224cc4878039103a4d8c87d86df0dba11ac25a88bb09c222622b9cbc70f7a168438344e1a292055ca0c86c721a608d41cf8387020a45043178c4e896b43ec76f86b1117508de36390d302ae506438a8817096a08dc2678c3e896b206c0ab94190d8e434c060937e846f1b1c86980431f1e055ca0c82370526206c00e801b003224cc4878039096a215c5e3885b0f3e1efc226839f21f638bc45d89411132363c612827f28c63c9a25ac6c721a6055ca0c80431f1e12ae40d88170e2a2cac42a9362846f010c7c7815728321b1c86981958e2a3522021c0371402055ca0c86c721a61c5400e801b0032010c4d285df032a262c11b839f046a19c42fc80d1095644642168b43011a081412a831b19ee0f5a255c01b003a006402189a5006e28042ef81570ce217dc26e819513163c9c1a08d7105261e141e686f50ad601e411443cd8f0a402a0cac6c721a6055ca0c801b003a006402189a5006e28042ef8933121e00e433d8987132e20f42fb818d05861604580819512820e7c11a8e6507b24064868859f0cb5065600d801d0032010c4d2803714021b1c869815728321c544cb8987031a19ec41e82c3121e24cc2ef85f70b0222cc4a48c11088a2354457891500720f4c62684c7126a13946b8877715e61552021c0371402214c0ab94190d8e434c00e801b0032) (ReplayFast.packedGroup 6 0x269c0b5809f26d603ec3758d570c090fb61f6908c8b53113425d43eda38a49120b5c7650efa3c941f68785134e2bb44d987890f0e16a46878ccb02d613d49b5416b806e20fc1fc8bbb0d2619a43e9816b06e2087c0494d0f934e00dc3c2877d07da3c943b2883f07f22f543ea8bbb0d2646ec686c99b0cd1332e2758d7a977720f44af8bf4967300dc4d38f250f0a2fd49b580fb0dd62ce43024aed806e1e143be83ed27b9269e3c2877d07da1d9457689a7177600dc9ee4bbb806e2eec53887a90e1a1f9c42b86c910792eee01b90d914ba26bc4b889e713532e74351904513512bb63c2877d07da1d9457689a79586269c5354aed8f0a0fb43b28aed104200dc5dd8a71289a2b2a5ddc0371e522eb65388b9f14c92bb652c947b158d269e86c8a5689231c443878a4309222a3a4cdc16b01251d5e73f80ef06d91ace5318cab1cc916a601b88248a3715a427794d287db0fb428d809e87db0fb49ae8f250eca20fc0b683f9175a071c6f292990031146e9ae8f2502da146a1f6c5a90f0a1df49ae8f2502da2b0c56383ed153e146e33690bd0eae0fdc84381c70c0a187436143ed941e275c01b8acb14b62664349817d0d660e548c8899b0d06146c22d840d22f62eec70783ed15bd146e507899907a605f4540851b057e43ca28dca5b072a0d04971851b06bd266e1a086d30da210f42e18f39081a0afc4dc84d88d671a4c50789d7006e2b2c4cc817d06820e54359896f150228b41ae851b81a2146a359c3a708b60d040049191227e2eec24b816303da074c7ac45a99e4a05b43c485a90eae19bc792816d0f0e37d494c86b31bca00622d4c5a928a924be38a8a4091c71a649f948b5903617e21e0c69920d106e63058695037249ea17ec60b078218e49528a9b0a3e122c09288ab05fa00dc55886950ce22d4c6908c850da6438c2cb85cd030e0774471892e90bf11ac709885e85fb182c93d8ac51c5e29ac1e086391536023456090111336044495288ab116a147c2458125140e273c4c882fd0a122c944d38a5712ae421452082050e2a0e8c12b87bf207d269e305927b158a281c4e78991068255ec911846b15c213644958e6f2309266e3058f5f133600dc562497f89d6024a17cc2f9226d22d60468ac1073e0e54520895714ad1ffe2ca87fe91170e7c1d18e3319ca044c40b88191dbe3e1c70988ba8a37078c8ae44e18312064436943c7882e387441f43c1951a49b40468ac10c16281c4c88cf9156200dc562927b0e265202046c81f0782027c5588a9b011a2a347a4851b15890f060468a8d10422a9c1e08cf915610f061e0863b078e13bc27b881f104249ec9a98ac51c1201ec2708f2527e5138606689a705aa088c16480932346498a1e3c3c1078e497c55843c790422a9c0468cf915190f0631d8602837300dc558414f81f20f0402d88b5029e13dc858951d06dd053e0a783c10c76332c0dc8aed1aca048a046c08d078e25fc046888115861c9c45b882115362fb4553408d811a2ac44108aa7103e2b147208964811b13846da808d107200dc44544e1903e290411a8a7d100e02347208727227e295c7a288b709e62a6c04f86ed15621d948cf408d9e922b0c53e851f024a023452b8d0d09c20e3c11a8c0f14ae0d0461b4d0d8c1621cc562927b15f502363058a7d011a343453588732aee2b12686c08d1b6a201a681c4750975340654d8ab1158619d450389cf13221b844aa4cef8c0618148d684f10fa5223e01b809f01aa016c44788b50c7603e486144818e5e0f146718885066e18dc0fe809d0901336e525845b14b908de11b809e99a72a0c5238eb1152533166c693968883067416a8369088108de6628ee7046e4da44158604846f08dc7734ccf8d3e1b5a662ccc51056180c8d6816d09ee2db492d4cc59dce027a181c3030485330e12593612802298468f8a668623292c52e8f9317c5098618882611dd91f3e3e687cf0031055e0ab8aa099835514a928a4a997b2e845514cb7947a177c51c4cb5955a179455b4caba4422a82067c0cf01250d461a88a62992711e425e4c8394e20d0c52e47838f062a824c1c81313061bba638c723206d31be4d986ec98cf13bc37a4c4fa02e0cea229c45108a60ff48a34c3f877a4a6a612c39d162515fe369857f0da12f865288e7b0d3e00dc52e47d5804654e2142c28514e51e6e393879b0faa10fc5f04c13838e1b0a607c81f1589260e29a82cf067103be07780928f371e6cab341d18e3a260a09ac3a9026e04d40e8930c95bb2b741b54be18782435a5aec77d1d6d2c5e25d84c105f20cea579d0431ffd20a64148aca941b1bb437795351362230689685b30eb9039e09b8139016a039a43fc7c50f8e00623eac72713790f5e4b28aa68137026c1eb41778e6205da39dc9f110791be63ae87630b1215aa28ec6150c321a54701414f8c760f0407c814e8a17260c54141e99506076c73386d280870c6c38e8d4f0eca010a0f3caa1013e1f540abc671156d045e67c8ab681631ccc0ab8a5d03d22a844108637118221fc44080b1022e01540f3809b214e180a08bc1e9154218dc399815714ba23044408a8310fe20845568a2f0a16045c37c40b182ae02c2285c7d7155907a639d85f1013e17c4410897702ae297455b8e670ce207a454188811b6a4e6a0abc733077e208455681571b6a20dc5178637090f)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd4277809290cf2ab44338cfd155916ce3ae87610b6615aa6eecb2310b1376e6168ac495d72bac55088b726923dd268dce67180d042e085810715c52bae5758acb157e2b146078ddb1526208468d8aac9bb702c48664aeb957e2b143b385f115d620f26e7cde909c9303e607881f25c1372e3d08a8a981f4e146074dc995861e8455e4aeb8cf62baa4ecc9d91525370607780ce9b770274a174db5882e406c8474db393ba2b844c7906a97872f0c1f945c182fe170232cc6950d3e19626d7c0e5001652fa5c8c5550cad10fe5c88b6d01f610fc8aa4b919b6636bc5c84db38c1236be27b93be9b4b2f045ea8b6c9b471a547508cec8b7f1a5c33985bf0da101b603c879900d936864118a509b2f336c42c4d95a70e116c42e94589b231a04457464f8c9e38da6c5c7ad1f99070e18381c29b1314146198ce5142d35ee51280df152d35ce70287ba8d571794355810b0c2d35b633d86e09a7b144c2a4445f88be34f26b4c68b1081358e282950519f52dbe22f93428af708ac5b743db8c6e15ea0d2c8370e5e053a05fc6950cea210416185e50c2e13843698f5b103a196c0d280bf18220f6c8b64d618ede31ec5a39089028135763408e169a9b1aec35b8018978f0d2c7ca495d8da21b4c2be895c900b1eac3ef880509a117ce05d85f2975b2f1c3de90be970b0e541a090fa93bb1abc22f885a87932c4c40c8b2a80630f24018809f14ce207c4108a7123962992018c0310792027c5338a6b1a9a277440f93c31709277641083c9013e299c6a692fa90f319c4689403180620f2404f8a671042299440f8a71166a2592347c8210c8100c60188a611042299428283c914c6027c53385df1866286a1e4c3c914661a3c5358711046a22dc530881f104229c453287a91bd91a3e40f868f14920f245198821116e2994530814f0a0a286c9a7839d1c651a3e39083c9146608d4347882114ca20dc50d9499116e298241bc63b1d7d1a3e52f8b35227d0f263478837077e29241e483c51436297c8de936e906f20dc4108a651aba21e44429494906f22dc39488371042207c06a863b14ca29c402c8bdb13ba297c1158bad16de29aa018c8271aba1c849e18ebf103e2084530863b14ca00c47338ca914c535566aa8a6e9abb29ac40f8821175935665308cf914c91bf640c86fd070d355e2d282e515c135564ba85df0ce217e4420818d0bee20f42c089eb0586304446a865b016e057c0d186d29aa313946f985cc9a9b207c53886a90d1f208453240dd8d1e037269dc0d1019d25ae3468ee9192100968f78025182225ac4c788589a631ec4687c45d10b11e9e35280270da51b8637089868f4b3c9449a41af835e06d4987474d8e9a1d3c3d387a51e352f161a48899112a22ec80c8bc499c33a8c2724cc39f5603b2627c5cb158520269e18808864f179c19343ed90720fb24aac5f112a92efe4298afa9667206476f497f86a6545a3ebc0371ef11246386849082eb2f6c3eb40f39cda369a049c0f3012505a60b4809282df05bc04940e981d2024a076c0ed012503ae0758092820305d404940cb8196024a059c0b301250086010810082f300840bc401f803e05e2091c01f0245237e5228d2b152121a651e867b147120d63748542905b19c4a0e48298bbe40e2249c77d0f0a124c0b588230e7519e62ef86790af217da249c78502d61d545558493145a338455a44938f0a2aac3be8ac309aa2b1c0b58ab51e4a1d54249848b10522aac2f294d7275520a64eb8999153e27c446f44938f0a1354563816b0eaa1df455a8aab0bca2b0c3868a0f13ae2664792817d0eca1cdc5408d251a422d1467693ab1156142468c8fef156a34842848b450bca283c4eb8a9f13e2124c43447d18d56044c64c4755956a1a54555473b977e45f226ac8210efa1e140b5881f09aa1d946eb85db95622adc2ddcb9f154513565618acb156a472c555408d811a28a2188c0d1130d077e7c988588327207c3c2819302d61d94414885b02d63f920c9c311103e1e140b5873b0f123c943c3877d089a34c44bf87d11986412c6e18c4f1dde2ccc98b84d50326343c41684b68327176c4f887650326077c41a82a10eaa1b1c2dd869329c9343e3c487870efa412c6e184bd1dde0cec87582f5262e1d8a3e8c97f1a621134188881f0e7605ac3c48f250f0e1e143be8cc32096313c6d287d0998727c4661497f8e4e1134188881f0e7605ac3be882112fe343c9b0497f9e4a1e1c8258dc307e23bbc0b4897e9a6322dc3be881f0e7605ac3c28765267a34c456193d3185a2a42698cd311a76023441092d09a7720f433a8b9f1fc534c65c1883c86231e1440f873b0efa1d941888cdb1a4e42b43c2881f0eca1df40b5873b0622349c6eb8b22862348dc1888a4b1d7a28d2188cae5062134b67a188589a4f46cc5654bbb94f2177c53a4b4d902e2caa184c2a106112c3630b8c07021a287a39dc81f0e752bb6354845b14ed1cee586878715da1e146fa8821169a05ac792876517aa1cea586c78502d63c943be8765127627c44108e67107a45f2359d3890d652bb60b587891e4a1e1c3c2877d0eca2bb47b686eb26d60354410899f177650ec73389f1107a2c345554d0f9cce257a17cc4c105f212ea5ddcb3518ba269c41083d695db0354410816b0efa0eec59a8c5d134e0f5e1eb8ab0934f1ea4a0a416b9e4a) (ReplayFast.packedGroup 6 0x1c34550851f0ee61d9c3b88a13133a276c52e872703f233746228a2f182222bc0ae88d5088a245436c81a90fbe26cc13486ed24ae17fc61e84eb01a207ac0808261808a033a098cac5159205145508bf500862b2c09787730ee2284c4ce89db0da21b4c3f287df0396098452e8267145e4c1c2bf88af122a09a42fb85ff1036049c098907e84d3147caaa84cb098a1c02133c043028a2b2c97f812f17ea1d9444389570772099c26e86ed0dea26cc17c83f91101099e55092570bee17fc319878301a20534665912b00890986550899d1426147c0fc8c4509161b4c4b18e81034e52c20fcc0df0bf231146f541a995422b2c55b8783130e1a5c62685f7098e15520aec89d03523f02097cac915262b142e587190086221c0a28acb03f2137429785290ee61d9c3b887650916284c4ce89db04c220ec65c86d90d2616840d48189182222bc44e844515c223a447081dd009a04bc52385ff154213bc27b809b156e08e427f820f1e2a224c2aa865d0cbe057487e409b81360332130c14515961d9444080cd04c22fd44204261840a2b2c0a292ff158a2b2454988810086221c0fc925f0b961c6426e852f0eca0984102804d148e4254133426180862b24517826104cf447452e426187721e9421a90b083f32b2c3b987710eca07e46378b8283f32b2454985cb0e322b2c2458a13133a32e436c81cb035221041fc8189115e227448a88e103ba09a45508719142626744ed86ed0dea08141338a47009a07e429685a104c109a64ce85f11c361bb437a804d148e099e1348266828b2b2c41e875f00862e0c4d986ed16721e745fa875f1706180c0a28a930c723bec4d98609008616242c6866d29a619942f5817f0b6a018423f45eb9eaa1b0c332414597ea1d7c5c186030c122b2c344868b0d0a221c021848b15922b14509899d0e32172c62f8ddb05ca1e7c2f58079107e0fe415d8aff115e091c48a8e1b009a28bc0a38145162d17ae5628ac911222ce439f85ea912326cc3cec6ed267e1e723afc88700862b24562944517062fd427784f709ea2a4c38c8ddb0f3e4b842f5c7191596317c1858b39019a1d7401981ff0592243c03d9123133619a43498bd103961d7a021cac5150617ac0218a931122276427a8bf5288927665658dd7156e26cc5728a5d107a2fd49b586f30f4a089455f92d9148d224602185eb15962b1497f8acb0ee61dc43b28a9315062b244488aa117ea27645c38a711366301452e90950dda291c26e84f30bee503440d844d26c527665fa8aa115962a0c509899d156e1e0c42085f70802105460888af130e235448a8c4d098e1392448cacb0ee61dc43b28ac9142626744ed84f50b222edc37a8a470e1626cc10283b106362adc5c18841082a095440282332126170c79c869b12b9010e2f58a8315922b1428f88910eca27a452e8043019a1bd455b8b8309ba32e44ec882d1cce28bc285d1871541010e56587730ee21c642e58a83142626744ed8225148e142c0218a2f141a2fd44024a0d81f218248c384dd1f122ab24f4cacb0822551c5658411019a2202448c5eb15962a0c9448ac90bd62b1438c851f19a62b2c6eb8ab71366393c56485eb158a1c6428f8cd3044a2b2c6eb8ab71366317c1858a83142626744ed8059145e09dc0ed89d9045637943458689237e404c0d981b523cd17ae4468bff0bd520b63388bfa8e131a6c41645eb911a1c2452e8ac914e22a0c60a8ecb0e12223452e936115924cdc4f48aa114e22a0c56282471dce2adc55f83fb133a276c970870d210617b42f582651716005c44849e9848e29c45418ac9158a26744ed8c150e1a27a47658abf25c2420c1328f1f18d127a60f68afd1d962afa4e2c89d115e236c44c84c71899230636885c31f3e195a440cb8310822b2a434c5610f164a0a3cdc189031a04e2393c9e914e107a63b68d6083270b540ce807a813708641118d0d00f501ce0a780731042027c73393f280e7027c039809b0e4e0eec73f81930dde1bb411384f309d640146f6807a81371c9c0f4407380e61c9c04f809b03d313540f4409b829e4e1404d4073813e2084039409b9b2a390442c4073829e01cc9c2809b10b22bb4591409b80e635d40a7407383261c9c37786ed044e087c43484f300f613ac04d80731bea05a41f8407380e61e6a434c09f225a47f23cdc031013e053c8788b351a5a201c20089c510d22e1a1ebc0a1013a44b20f4c6ef0dda26c427984eb0b6501ce410809f1cce053c39381e907ae01cc6ba43d7a1961e144d886ed11821d82039c07303d20a4e125803083d31c9c14981e92ada08da0f4d3590e4e0a4c0ab8821029e2cd466283d682af432c3c295350dda44b427984eb013a02842d9414f829e1c9c6fd8aeb116e38743778dd11d962204506879b05262c645178157104207a2506cdfb029e1c9c5758dd11c3a1bb427988b715e6027c5064dd1829e22dc6e84e1d9bf6064c5754dfb829e22dc5a78dd195962a840a7872710422fb45564867955a399c65a92c6890f121c556414f948e2a4c4338dfb029e297452383911ba22d3c56583410e4220dc5418411294a36fa700c21d00f537465758dfb029e2974523839110422a4c56285cb0e3a0d0431d8aad032614146e88fca9bf720845498117955a027c08b4df389ba308a6f6c0ef270537965e88ac490cf28bc41088669bc7)) (q (ReplayFast.packedGroup 6 0x21049758282815f021497b81ef0241001e05784071082001c1ca8282800f436420388410b060214160802d00ba0d0c44e88af11b623a40408247000e0614090800b0189048604290d90582101c420858300ba00b486788ae800f001c10740c5a1d20482057c07d21b2101c4208583010a00b4265805d0686398c3248e19015e01fc40e8085005a436420388410b060b0402e889d11b601f41a983d31b0e03140b081af1c5d02be1a980ae830b021486c82c1080e21042c1802d00ba12746c8408580ba00d4203884121b2160c1a183610056063c0c29145010a35c20c2c4071aa60e541a18ff7099601f42328ac8810b0d0c20383611082063c86c876501a2354c03e805d07a617d405d80850ede0adc7fb83e5035a0554328816111b2231c0728125075a0ea455d8a9d1566290c28d89b31f6e03345db86690432191431280ce810b02ec2fa818f0b0600ac44e88c90726039201ac07d00ba101c1a190d91082379c87c8583010a17c401a86490d0206146a983610056227445988c911ea36bc1d68e62830b00d420384cb1bce43e442090d90b060174340802d116623d4174865111d60d0c1a9881d015e417201ac4cb06a600d4057c247049500d60578035080e210487c8de7030902be1e98353107201f426587db21b21d942038841010a17c42c190f91bce01741a18995156645ac98c873f0b2226cc37786ed0906081427b8fb706c2026c0c7889d1166232447a8daf024a1874322408580ba01f4233899509962a7419f88ed11aa3114564873d080e210486c8343120a0f541b085f501b2021440e80af07c5119e39e84cb21f2101c6f38841006a119c5508905030b0f540c293c105d207bc86788f087ab00b486c84071082160c87c8de700ba0d0c44e88b300fe236c47588f5103a083c17480c507a9119e01a802d21b2101c420858321f2379c02e8343188a0cfc45988d511da23ac174808506ba0eac107800b07ab07bc9f74085988a101c42090d9068617d406c881d02c206b40424035880e132c42090d90b0643e46f3805d0686354c1b083ad0056063c44e88b3115e236c46488f51b5e17d406c881d010a02bc4ed8034815f119c23480af07a9021697b9297010a02ba39ec40700fa132c42090d90b0643e46f3805d068619244cb86810e7a2a844c089bf113a22cc45788c911ea241424e8d5306c20eb46d7449d880e210434090d90b0601741a1849d0f050ba6203834307c64f04174905e8f0701fc40e475f90462a9a393c82314ed1c762f28a768d73274c4ca8ae28b6b1c948bb44e98b6244b437a44cb806e01f402e840710720d0c86c88410b0627c47318f0f1312386426582df0ede231c4748c11072a2cf41ae8d71001f03442f891f30176137427a860501ca2a2409286450c1622fc0078973041d132e01b8f0f1c3201f420388411cc620e44f88aaf09960e544c48407108243642c1876500ba0d0c59e835d24060b0405d84f709de30442d988d51ed5132e01b840710823c3c70c898900fa398c41c89f10be243642c1805d068620741ca8b3d06ba480c6da807f09ba13d445988af228a2a2447a88c70e3a172c7768dae893b194478a81ef27810e462e58e1a80ff0b048af905c80fb01fc1c8849d006e053c04f863b145e132c5758393167a2844102807d1505132e01b809f0c7628bc20384d5019a08141c98d52899313dca88449d80fe101c40f883911010e4603f840710720d0c40f814f0e52436442087650dde08141b080d10c0a2fd203fc39121b21d943908ef30722101c86c876500fe0d0c6a9836101a222dc1a986090c0a13dc31d8cc10e422214a8883370101021604281608723101c42990d90eca01fc1a183d316b6020439488210bb6120c30484f709de0e4404d86ef1c5a38ac827439180fe101c4298b5b1042176c1a190d90eca120c3048d8702aa46b203fc09f080e264a03ecce30e5e0f1419b863b0c6e4e3202ec39101a201744fb807f141643643b2849d167a08143778729010201f224ec39313be18ec302439180fe282c203834306ba0d84102839113c643643948cde8907034435c836080ff43643b2839500ba27dc59e9203040a137427a86ef0e1641b202ec05d19b901f640f8a1280bb17c433d89ff00ba027c505405d880e0d0c02e85f527c501761a184070cf643643b2882713fe017406c8361040a26cc64586f080bb0d0c40e90d900fe01f402e848311b223c40b080af2781120e1a1881d1342258401a447f89923d8210ac037169e053c31b8ce315062b2c3978821155a2024517810d0732284453894bd14ba30ac22690a302fe181c2748101042a512c115923084431cbc9a9805904410d5638a8a4684d304041fa4267873e291a0fcc49d1d5619b20f5c355116906a63f98b6c82bb170c34b86d0828b13c48f94131820a0e1a097cac5028a04bc0988765176e26cc27a8efb17062adc565899d155a399c65a8d7f0cb61dcc3b38771017e1b7436f8fad118104c60978acb028a2b143b987710086122c5648a13133a276c5508bf502621c340ae81a913662adc3c18881130e1a6c2fb818d115e2c0448a8d8b04d106a61a98aa10eca122c509899d13b61bb4377909509ba13cc275821f044e291c2fb85ff090601ec40b881b0f06178442080d102fa266c7828c11019e312c0818e1482bb2b24565876517ea) (ReplayFast.packedGroup 6 0x21040fbc04700762ad45228aab133207da1dfc4211a050e8e023803b07450ea62fb847f0b0213921c5c03b0b2a35fc62b436194ce3554531435794761c6c5534299808e2e3c14c433f804634ca174c8271049060e1f083e703063f7215bc47107de0bd425b4299a1be3c12020c39f12ae010401f8a390772209c1b5836d043e089c06880f501d650ec6388a4105324a4424882b713661b9c51e89871782291215bc4eb0dda4dc47928a3f15ea332214ccc7114820a647948a4685330d241e98037196e3c643c3855f2a69010601f8957086e29141fc81f5147100fe31c8936807b1c64616403b8532270c41089d30532270c1ab803b056e273a01dc03b072a0e6c1cf89af136e06144d5403b807a00ec4d5403d807e00f41c4923108b60cfc4d7403b8e2a0ba401f803b0082096415b8bab0e0e0c2c4e789cb0f3e1df440688110e4626ec2de852c867f06144db42e9808e0ea41ea836109160cfc17489d3007e00f44ac8041056e47b43838cc913b6205c40c879f139600dc43b89c713ae19d46eb88410eca1dc43ad854d0cbe060c78283d907150ea61b089cf07aa0cfc4d7803f007606144d58447088626ec1d48205044e0efc23384eb09e601ec3ab838d04ad119e1b0887d13b60f540208fb30282272a1dfc33f135e110c4dd836118e240121d4c44313760d8419f89af077e0ea2223c04705d20d844e7888313ae21f44ed83d5007e256439189b31376271c34c867518b235fc41e88411df20b0c8a243a9867e26bc1ea836b071a0ea2221c36110fa276c1ea803f007601042958bab09ba3ecc4e543d586c20cfc4d782e913a61c2c38687130e2a273c4dd89ab044a0edc5b083bfa00a1e446ec43a9807e00f470891ec86c30ba44e989b70532270c01f803d23ce116c1abc82313b50cfe17489d3072a167a174c2991f2d0b2e1ab884085330a6401e8041006e276c34f861a856f00fc020870d088d0a664e385e520810a0e1a5920c84eb266c067425f94c629bc4cb8a66844311f41f783f102ca06bc5778b110eb5085667a8a8683cf1c2c37641af85460a6c0b781650abe01ea090c883108d045e4418e8a818b04341c38389103606d464b4029808e00a47b78052815f011c014803b1605011e06280472115029e30484f700260dc2052c337014d028e3958ad8808f02944f580af13e6045c50989e513d6208c4fd85e5008e27bc01b83490146278c6b88a030e5618b40ab89e70996283a023c04704e9045e05289eb008e1194a8380a513d602bc4f9882710a6209477e89f7022e281c7ad8685035d02be09089fb104602bc50941858e4a18b2057c4650e26011c5738e650dfe02ba052c185014906be3cb8a0e830b11340d789ef08ea284c2398117140e2d1c501887f292e079a053c3c313d90296052818513f6208c5098b471406029c50790b903cf3a4c5bd86931f5227fa0c2c8270c162094429818513c9029e7498693014e27ec4118f5b142619d45a3885916c627fc501879f0ff6281a0d7c047283506b60b4807a814b029450989e5104627ec0c2c6951d25053e33d8c9081532ca482140a5904e0294054845b13de1b5c349869913fe26cc334816d0cca053c63b936c829f1994334816d0146278c06693710446510a090c7130a0a02ba062c9fb1d26029e34a869f13c9011e023839b13dd011e0238a07014e283c06288771426045e3869058814f011c503870d014e41644f240c5872a2e6c4f34047808e0e544f34047808e214c4f280c5014e283a062c87d1735029e33a8f5a808f011c1d089de808f284c05389eb0146278c4ab838d08ca04848028047141e031408b8225187d011e19b888317de130424281e303c217540238b5722cd048650980a713d6119405189e312ae0cdc1c68077022e0314507843710a1045e05189e30e162ef484a40c5814a02a48368ba10db213744fd86851aca27da053c0a300c2278a051c0c514161c5405380a3073e3b4a039c8b700e5031605280a91042207c4fd8ccf142502c686587850dda54d42c393be815f028c054852c810b40cc18e407d9dca1b4a02ec07d00ba2bac562814f10422ab439484d5116e1bb454984dd1a2d01f6410814f013e2a8402e8ac5155a399c03e81e7152602c45f68aca80fb053c399956880bb017404f808500ba027c55b8b4f15422b2c3ed899d13b6284c0928d6c80bb053c02e8ce315062d3c565872f00fa2f2452e8411071e0d0441f87651b7d01f603e814f00ba338c5418b4f159628bc05783bf010a223c5088cef28f229c2057c05d00fa5324042407d829e01746718a8300fa02bc51781751ee902be03e8ab7029e1cbc4108aad1cce20246918a92810b2084433407d829e01746718a830c0a01f453882cb0ac215a40428a2f03b6306452e80fb00f60efc10a8220810b338c5a793531c1203b42218b3b00f60ccc14c407d80ba181403e8a2f1c122cec39f8033186203b436382a302e633341fb407d80ba1814068814f19c62a0c41087531559017603e86370c7601640a7805d04be297203ec07d0c7a18c42438a2e80fb1a3c5498635022d0176517899d142617c431b8bf7152600b6282810d072648c461984fd286e48fca8a400786a6132c1258007048e0214016805d080e0d0c5ad90d910820b042c1889d11b602bc090800b03de3cc2003c4cb000e01f4564840706a6))) (q (q (ReplayFast.packedGroup 6 0x2b3a31dc0470076251a31bc0470076381a19ec04706790c9e02383268bb3011c2ec43dd8076011c1ee46358076011c7bf430180760c0216fc04705bd021e023803b010d18c60238df88c4b00ec628461f8076011c6cf461b808e2bfa2fac047252517ae023803b2a5116be01d80472025134601d804709a116a602390fc8b3f011c01d8d188a6f011c01d85368b1f00eca2d4571808e00ec973456d808e00ec80c41598076011c0ac418b808e00ec0c5454b8076011c79d45418076011c4c745358076011c73b451b808e3192288c0470076415227ec0471e0913660238ed889ab011c631449d80763c5208fc03b023d124601d8b328913011c01d90908193011c0644487808e409a241c04720611206023861e88ef011c844446780763c7a223c0471c1d110e01d80471eb10fb601d80470b5d0f66023803b1d4d0f5601d80471f890f2e01d84d8878b00ec0238742877f00ec79c432180763fc2183c03b008e3a0a008c03b00210b5e01d889a85ab00ec44a42cf80762262166c03b11250b2601d804715bd0aa601d804711750a4e023803b15c109d601d8047113d09a601d80471161022e01d8047011508de023889c843b011c4594067808e019a103c047115d080e0238b008397011c60841c7808e15c20e2c03b008e374a0ddc04700761eea0c9c03b008e24820b5c047164d027e0238b248137196453b4033813e22dc410809f006608dc0b5809b0eca1e4c16c82cd05ae49dc0c9836b06e220c41dd933f09de072a0c9c821255e064c86c80308327208440f805d07de03362269378813705ac066821d059e089c1118033013e207c02e809b24be46b427780cb02021814018882b102619aa0b5c033013e207c02e816b0326033404d925f235a13dc277807b0fa6266c0b681670c0a0864018882b106619ac29a89830912244a0c9c03302d6208404f8193235a13dc27786eb040e01ec41588330c76266c0b681bb1ab617aa0ddc81f00ba00c42328b89013a12141548913040633045f44193806605ac410809f103e01743048603105620bc419863b0de63c4c0bf86931c5619b485e80190b1215b40e381bb0326008c2a584bb274505ae04f816b038a19b48d6858928450716410809f040e20bc4198e7f038a4dac3049371019617ac71f8664838b13dc3758f6c82d7027c066821f0136497c8d684ef133624d204dd20f0dd900ce410809f02d60334134873f006617ac2b0807b013603ec10f827513360714334409b9042027c0b58269006617ac2b0873f019a026c03d881f04520a4c7d4816d182636f2134c16b019a207c11182270592087416a8af904d20a4a0fec48119c60f1419b87c70c6e07f217cc54d0cad026e04d822304320714331807b01e2033a15bc72104bf2ef449a41cb81264da440f81bf25920fba0ccc8850e5a0eec40f805d18e24594802807b10b64e0c0cc85a8829b1084493414387da20f209dc047007614144454049869229b2020c7630b621be201fd49f0082255c28f81cb009200fc1fc9005084215bc01d89f110822ad44cc8a9f14de3b342ef83491e1a20742fb813b0dbe02d4748413b90820e1c11a8a44807f0ee41b5813b039600fc31989570772209c10f84f30532144426d8c710b0a150c1b6814305f2208c443413b87723202024c82713660ee4024825f200a00fc31983bf07960f540a683d900320adc221813b065e12dc183832121ae01ea190c07528de33a43368d5b0641110e1e5900507720db4908866887b31adca4443d5877239fa1e5c11b0d7618a21dfc03f0c660ee441383be84bf01240e58827006e00fc3198957077201e4638888702762c5c210825f077f14440a689b31cfd053607580450299097e03b93b70c5104f6023803b06922b9c71784651d76435487d85a51d06022c06080bd11ea20746c383e7056a1d12024c827007e0ee402483cb027a144412f83b918e2482a09ec3cb03c218cc1dc813d065e0efc2e985490a82050c2c78815095e0db21dfc1e305d3459403d413d9a9a00642e886330c5226cc09e854880930ee401f8827009204ec0f189b306da40142798802827700fc6a68693006e072c413888707720f54413803712be04ba024c8270c660ee40a1813b13660efc174804887ab108461743bf936618cc31482e98a22097e73f80ea83ef03d484041cba43e0ee45f980f516d900fe1749235007d01f643b884a807f0104174803f006e255c1dc812506a6122c28f89f103ee0ea412f81cb089a11dc23c801900fa299c532869506c101f601d80470b261f6c4cf851f069239941c291331156044411e8ae112560efc031818900f90efe023803b15c2230c26c80e30da617e41ec41cb806e097c1fc887d13e212ec25c81cb03c20cbc00c87c9188e21c21d4c87d006e0ee42108b5f08ea0efc48981e102f2007c14cc0eb06d907de01b89f1091634040fb829906c2108423a83ef058e12dc0e586d2858f0bd41634299808e00dc4f8899f06a6122c3aa8299130a2a5455185f9132e27840c681e51e090a6601b89f106a6122c1ec8841107a079414c41f7808e27c44cf83d30692097c0fb8755107a4094205877107aa0f645c783a887b31a5454b43d5808e0f620fbc04707a6097c1a489f1133e07dc41e902508161dc41ea83d9930a2a541d4c067122e0ea21eac6171766258a12fc9f104be) (ReplayFast.packedGroup 6 0x1cf2478c8f10cfe19ec4c0820291e3262454b868d0405238622c843d092d23563f086c7034f12540d3849a9183478c381820703da433a23cc47904dd184e22d8ba317ae1c548e688bf26c612ac1548819069a2344a828613022922fe11a91e691770a4c0e5839f1a950ed61da8f2c916f0e6c1a0835d02c652c46cd8207016a3d8a459c39b08b6452c5eb48b1868241fa457c08b11f9227e71d89a4900312dc40084ba91370eec11a889a8b831704302401d8d12007244ec2cf12490c0e05a83848043008402242418482090c18183051cbd17f6017802b0bf9226e2c78258913340445c789a316a5225626e894c912702dc0c0815e9123102c1ec488f82de0fc2445d05709752216610829289af135c37640e181b203843a148818526066a434cfe90901219e23c81188fcb0e6c53e47d78f0a487c001474795922a4c5178a47046a34aa001c8670e8e1e5c00187d71f26342c52947d78f2e33fc3a3800304322b0468e8ab280073ffc0018b6b0f2e1f5a3a3c7e50e8e219e3c28cff19aa1e5c9304837840613423f2ccff136620da3ebc5610fad086667f87970f0a20dc7ff873507f22dac27b8c23040a54d410c855f0c12034407688a306c51d1e66a8cff15922a4c55b8c8314ba33e455687e5145e0eb47ff83f90e8e2daa3f2c62f0fca213c30184f716d5214607b87dc906f1e1437684f716d63ffa3eec3c30fb909161228201235520ce10e88fc90631b1c849482f8f5e0b22415c04f114a0aa2413c41504052086166819a903f208c55146c3813a026436148159036273204bcb4b09ee025a409c6951449199e34986671ccd202648e82a8900b019c48b47938f261552401c44503951de610e89490ef11fee34a8a888fe733d46af47e59c122bba3efcc03019d06e60dc8aa68f7703e4972479392460b223c1d0092a222c3c2ea43db89ee0f6a39dc08b11fa0c7a390c033158d1946112872b1f711936a9a86f48c83110437a45db8e463ee22bdc4f50b220f32258c49905761352248c1d30b5d00163869225191e1c342488b63036a09d449482c90f5238dca3a883f107a064415a85750c9a080c002855289231ea43f482e118b10256607809487b71e4437843bb841a105c88e42b7933a1ecc4c6429f95760e5452a4095812a2aea0fec7ad24e507e61ca835a834b0f4c0d289b31ff6211482188690dda07e42768100834b29b47fd8845208606942c38c6e834b410c7fd884528d22aec3328037286a2b2208ec11d019d066e3b7876d039506665548e5b0d2a00dc55941759cd60a7c521408d843e4212039c1d903a652e40e5404790320e7c1d184911c260aa2019c81f00ba1e0c023807300662f6c54040338066011c0ba8a79011a0494039881f1042399c0d2805c82eb01cc40f8bdb00b90236046881f008e01cc02e8bdb14390236039881f008e00cc0868ced02ea29e2039c81f008e00cc4108e6700ba2f5c53b4047903e00cc02e88211cce01cc0928047173a0232023c073024a20843c18047155600cc5b28aa30fb606644c28651152906660398721106d03566c7829b27d60fc425d891303c2390c496807a80e72084023819b14a206644108783103e00cc5b28e67154e32e406a8073150d066641080470336294440f80331cce06640fe8821008e066c528864112760ada0fec8851042011c0cd8a51077631520cdc0471042288c0198aa303363c8445b8a948337207c02e88210066011c551878315563c3c018835316ca399c5438cb9154e31ec42b8aa50f3e3a64a4b819b19c608a45ae419b903e01744108033008e1e0c7338b6514462a1c42b879f18f62a9465c8aa7072620ac417864103fa310c51d830b046a013438b8258808f1e0c023819b103e00cc67c8a9119ea28b49e1873a84a7094c1674047808e207c02e819b0bca0f6c787803110820fe487a43db8cea066a0d2c6750bca22ac1c5419b903e00cc4108e6700ba066c54b8ca7144a06949e18b9d156106966548a88833700cc023881f104222dc54485db0e4220dc5128059293212c42bd8a3c808f207c41080331cce011c52983bb03361e4c1ed8a89034a14146c08a248f2700cc023881f1042399c4cf87630066011c54b88210336207c73393c3194e28920cdc033103e20842ed4047903e179401988211cce325c40f87930336011c02e87a90119011e40f80331042399c023472d99ea28b20cdc7bb07761cb4442881f00ba31c48b2900500f6066c25d844d12c91eee40f80331042399c02e88570bca207c3c1879f0f762a444798675103e00cc4108e6723b91eee2f2881f0066208468d47938bca207c01988211cce1e4c3dd8c0714991eee9e18cf514311e4e40f894f00b91e0e5a7881f104200cc733805d17fa2efa3b1cc0715111d3616b88da8e8b095c12c82b90b1d1d0e16681ca8e7f0a4c0e5428389ee412a023c85700b900ee01d8282805b011c01646b9808e1ae203fc04700fd1cf602391448e67011c740472f8076011c4e247298076011c6b6410b8076011c08541e9808e07a237cc04700762012373c03b008e2572370c03b008e36ca363c03b008e362a347c03b008e35ca340c03b008e26a2335c03b008e2f12331c04700761d3232cc0470076355a328c03b008e1b82012c03b008e0092315c03b0c55114e01d8452826b011c09a457f807615fa31ec03b008e)) (q (ReplayFast.packedGroup 6 0x299c1a481f1156a00cc559824900822abc4c48f29156e208c551894d147a253c589416588420104557886f1b8643bc57482a1035a28040b28e4283f700cc55993130f3507c60209311155d01060798041154607c455a81fb14ce2f9c4b041fb83e22ad40208aa3182e364c43b8ab119e62ada0f8c04115460d4c4c48249003a07c4123806114ce0d2481681ab186a0874475821304321b8c146823b03f5086681681ab03960d2431283dc83e300cc5598249008228f40f88a89007e2cb41168bc7043108b640d8cd8843301040198ab303e22a2401f8aa3115614746b88989069a21a20f8ca3d0492010455181f1043208b428088190692299c2658d888a03010455188ab049200742458989186a0f7453384cb144a14745968c97162a140483f8e691215132e2108839077250f41b68a9713e232921eec8ab205a06ac1ee422d803a010455189891036267c2f385e90c4a0b54116943d14ce40b40d581ca845b09245518a25165a2c54026907f1fe63f5c164421980820d2c11686e303f60e1c40e828d10c507c651e824900822a8c1a9820509961f4c11681f1070e207410c8863965a267ca1e8a668fa71f344c48d710422189447247cd8ede521a265c03315660d245338421210a0dc45128b2d12c90866019804115462acc4ea8a3c83571dbca3b404190462adc02081ab030a352451e4041808206ae55889590106299c03088fa82ef180c4f840f380662acc020870d156101060198ab30e2a1e6a01ac0d101f21d4c512401f806a010466a8a79003e03cc53380b714a6219468240f390ca1e52020cab5006a007c0208a6705464b1423a87cd14f22cc461c875d0b1201ec3b287d3107e2b941fc91cf14a501061248033156600d400f844d09960d245299363070a087c0bb8a3c806b007c2268ab7006a0a8c5b18ab110b21e7c3be875c806b06ac533401f8082007c10c8a67006a294c079821f10462a8c4318ab510d6249c558826f172e29e44d68a3c90c71e14431486b956a249c37a84dd09ea34545444035816e29e466a826f156a00d45584219804600cc5598dc31b7a0fe40cb8f250b6613dc27882190de9007e0118033156606ac5338e5f1b8636f41fc8197003e3c942d993cd00f213c47248219a3fe294a0d5cab703562ad4249821910c7087c9df84f71845086655b81ab156a0f4c0198ab314a6092c05b88a7043229e20d5c033156626240038a5321d2489c4a0829309062ac43be8b97262628f2079c03315661c2c4b980f3114e28f2020c86b0046397c0208a6703fe06ac431869310463a7a431caa3138a13a43ad41ab94ce1a4c74f886319aa34140d58a78938b1d945338ab5107e43641fc840114a60dac53c83b9076e28949988a3c938718f438049bf839e042409949bb87f23ffa4dbc205219126ce18d90c8935f1cac37641ab816e294a0b0c44f07f60d0449c8b3f1ad60d7400b83e301b206ac0b0881d11b226ae2f082ce89e32e4c6fa44b5896a13c23e9c7d3033a03ec4c589aa82d71c4c6c185050db6408466387050f6a05aa435cdb710d62ada4d5ca53016e299a2d9d2c10b6526a61e28a52934b2ac4019870d1565268e1a090d4835f06bc3ad49a1835a1d6a0d7c3f1035b0a8414d81af0032156c66b81ac932700cc5c28ab29007200c2a9478da3aa0b222c6c58d0f19263e3cb8ab090df11c44374983954628945968dfe92e700cc38a8ab292d70cdc1db84b892cb034469a4961a46a2ada47dd2df14791e6e0c28a3c8e771e6c6b4424980662acc124839f147909260198249156620e439d8a9713e208941cd8a79108220f41fc876523e2225437a473b8066092455983a122162892124c03315660e5452941ed800e299a0bbd24b02ed068e22c82c882ef208c5964127831a16a205bc44f07f600cc55983a7092e0d0c1ae8187024e3b040b18c1507c232bc0f781a3016e058486788d8824f2ac41fd834307a600cc55983a71832113c0bb88e1182a0d746b58c6102c6125400a8249016a049c0f6417794ce0fec0198ab3074e0d0c3ed8177089e23847d093630d3a058c39d849482ef299c0bb860b00662acc53383fb074e0d0c3ed8c1506ba3ccc2278d6b18c2058c24a8f7b0492005405a81ed822a0c7c47d88d282ef00cc55983fb06a6113c1a4839b09161f6c4c48aa3182a35ac0b18495040a08ac0f68249002a0c2c51e831f02ee23dc312876291e31b7c16743c586820f1c0198ab3156e0d0486a8b85188a17c44c489610476259416488f11eae0f124b2d227156d25864c4803315662adc1a090d5170a311491892270be20a4c1648269039623c4469896b107a3d5c2c08d4502292576346895d180a294a4aec03315661a342458823156e20f40f287650b022ac42fb8b97103628f4591936292b3208c55b494f88c627541d187ab008d253601b8853076e2d2c112809706de137454b8977209125260898385036a3262485c46f04d2242a4a3ca9f180a29d2202c693080a399a278c6030c0a13c4078807a87171e9c1c545d78cea195c2a785d69277479444045d78cea375c2eb80be926f19d465c492d8dea0bae10282ea924f1d94792883f01f642ba1f9c2c707e5249627b904b1b851f66302860301ee13dc3ec43219afe1b4441e8841064215f427e40a998f202a48604921a0de2a72487c83d108247bc16189058b02) (ReplayFast.packedGroup 6 0x410c3b283a71cbe0d041ae80d127d62c1c3ad83eb0ab6157c2c380cf003247cc6018d7a838b1bf430c407f80fe063e1fc8765109e2ad203fc0331566000c53c83a70e262abc55a8ab7031e01fc03285830b8a160490c8d390da214bc29481d30a0a168435a893d128624c44548275009e0c3c24a82f121261dd20c7c0331566000c53c83a70e26147c3b2898900e20764226849b06160b8c0ab8ab10b962f4418a86d9036a063c1ae8819068a0d1c4e141578f8621d443888110b5616342ea407f800629e44c487790582002200fc00314f200cc55983a7156e2624208800f003e301441f868b0d121c4c0ab90f90b96080c46a9093223a01fc4604157800629e460286890d16104441f898909a60b0439e401f81e62abc00f800314f202dc5338a8915ca1d940ab4165868e0b3a0abc35309ea164437a82291c8e21b461c400f800629e44c48e1915ca1dbc16f88e9118e066c36d80f3000629e4208803315660e9c1a0911d23f6003c40e40f39072000c53c89f1180900b601686a3059100b60dd8856800700b455a8003084e03cc2268475156e2d1c7ff8aae81e700b455a80f30006109c4118d93156e2ac43d4885700662acc38683ef04fe3ffc55786db156e1a8c55787b310b23b243a8814117160bb4266855312460322079c003005a2ad46c98aa3005a2ad400180f3155e32241968ab681e72ac40168ab50006109c2dd8ab710ee2d42070c7030e0e1b742864003805a2ad49a0800281ab1ad4134893e8083208c4cf4003805a2ad40208a5314ce0d0c0198ab3156e092c0018a890e56055c55780d50e1a2ac4441878f066e2ed48b440d58f661b6c40e870118f62504874922710121832001c04100662acc533824b048e2adc001802d156a122c28f871301aa2abc1368725128243a49138ab101161ea42e588fd0bdd031615e831c8007299c0168ab500824d040628003155e03567718ab6818b00b455a8efd26822adc7338b9d131d00b60208a5303da00b455b80f30d4a00cc0628ab101c22a5c06a8a89244e01045298e1904922acc245898923820b240b28859089a071451e872503e22abc00e8ffd040507c600f877d1f6613bc27b85b302d254620e2c2c90e2608d41dd889b0e0e080c292804d0d1205ae1e586d882cb0104529834100662acc3cf88550f664d8c5578a3d0efa0cdc39281478eb6303440740f381c22a5c0628ab1005a03545448ab7244e01045298e19049226242ca8ef713260d0416483c70405035655b872309ea3ecc77d8aaf1cce31ea016c2490082294c4c488231546059401685e90bce1a74350860f013e48c2016c16500662acc12488231546038454b804114a6262401680d5155e05ac7f78a88805b2a8c2f485e7131228944c18539247e00b411a823b013e189489e8fd681ab031455887c3292e038454b801f0082294c1a08823154611d443e803304922acc4c480f3151218c426e91f30c0618241fc814701a905960208a53018a0d045588823154611d40708a971ae22abc00f826f0f861a4c3b18617292e2cb4079c639096903860b2804114a6092434280f30be22624420841701c2267c41183c482cb1a1441e8581234e208c1248041135103160198ab30082294c0628a97107227c40798c450e1a26244f081e521f2080c0e5813101c2375423340e1903a17e436f86dd01c104c63d584d081e707ac42040c58082294c1a0804114a600cc12480c5048e03cc70c898921f204c41ae8841107e0d6c344807f040e072c40e88c711d2003a098c04114a643e470c87ad0f5626240988771107620da098c04114a600cc559824921f2091c386848b131220f4344861b18be2a2439582e681e70314123803315660104529870d091603cc79190f91c3200cc559870d0492262430d82e105c63342079c03315661c343f4849f0eca164454440c587a628f40198ab30082294c124870d091626241a092df046a0eec1c18387155e06c400f81c51baa1b0436e8e0d0a961d943b88207059e02cc05a84ef1ed101062458033156626240f88ab5049203cc0fd83d302622ac40b2943d144a010451e8235018a208c55b8e05244e1ea45ce86c10e0e12ac10cc8190dfa05be0828534818b08d45128033156626245518b2d02de0e8c06281c4808305940208097155d05be58a83891032206c1a5834d102a08f4455848082cb04c455881fb07a603cc0f88ab500662acc124848b13122a5c4f88061147a08d40b288231546267c26583a31c0622ac0e2838882cb08d455a80331566262455b8e05244e47545ce884103ca22ec2558e20826307ec0208aaf02621f0c411847502ca2a8c137899f07521a4c64b8a2482631f6c0fd842107a603cc0f88ab50492010455783530916262455b8e05244e470414982c90552086400f943d144a05943cf87c510fe37544378ae91b5a05bc5ec84c3147a0b5401d8235026105960208aaf003e07ec0b2877d08421d6c3ae85a70aca06b40498ae925160db210ccab5152e27c4624884104270b0c47f89450836018c3bb41fb94ce084c558821903f62ada10cc21314ce07c455a902d008226244118219152e27c40fa91a7107a1024482421984262ac44118aa310fa299c1a481f1156a09240208aaf003e086490e8a25165a2c541c3844d046a25ac51e42198f8610d48028433160e2cec2c68d408427))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7463388a74835328ec54381d1154d06967fd81fb00ba1a6400180330d2606940d4884e83f74d044398a7e806300c4536405d80ba2b220fbc5510a9e1d0a0dfc205184506be8b181be834f0c6c38692b10936069c0ec83bf106103ce2e5814a814f182405384f70dd64efa020ce5f1b1e1df427881ae806b1c343d58c9a805b0a4c75c400f8da218542cb86e68007003c0018aae801f01045298035001e2ad2009c411074e301441f868b0d121dbc0c5820308be117401640038006004c6ee804114a600d455a80f30026214c019800311121e7c76881f38efa1d7468881f18eb630348d440358006004c6ee8013006a1a7c0198ab3000629e40208a5308be473491382a911a20a4c47b88e5074e21543d483411a5e2cbc589816304760c7c107849906be076c79b4035808200d4533801310b6215c63d8b9d089a1e7c5578ab11d321dfc3ae90c1035a0fc4821858700db37c4392806c83430a4c0d080b79afe39bc0e540418082000c59180128083000c53c801308be0104512803510b621645d181f1016e2ad20f8c00314f2076c0198ab30766004c4c4914d0826126417281a18ae202e690c94aa816f000c53c81db00662acc1d983531072126424b82e50cb20aec47b88ff1256107c031818d03221b643f18bf90b99010601a8a6706a6004c0198ab3000629e40928b23008220e421680b70f7628f422f8612816f00cc559800314f20e6c01a801313122a5c22f8bd717b621645d180b700de17e434386cb0d0612c4459406f8342230c05c80e3031a01ba05cc0b90605068646682931e6e0bbc1c440b79036178c183404180662acc0018a790736004c5918989156a32f405b8a9713e231244ae87a7240221042098bd71746010205bc00300262c8c8c38cbc808300942b88d310e7900d60198ab3000629e41cd8041000629e401a8ab5002611543d38d091d8a2e84039879f000629e422a898903b631d424c86d907fa0ffc18582e50cb216f41df81cb156217143c78a890e46203a039cba3069204f40058306808300d455a800314f2004c22a885b000629e400f83ff07fa0fe405b8a5308aa214c4c48e670d4a1a8c3658d0909320b9432c82c9118623dc2238a97230e28940738fff1dfa2abc5448d8d29e5007e22a914b1d89004e00f8013156a00d6124800314f22624200883f00e6160c5c3401f8082007c5298ab7000629e44118aa3006a007c5298041156e299c4118aa30342449c6fa41a1800600cc559898906da0dc41128a3d03420f42020c013156a0924019801f14a62adc0018a7913122a5c4f891ef108220f41fc841303e203441b68371044a0f4409280410bee16040e58207118e038c05c80b51046122488a8aa283e3208c4aa41a1827649245444013803e294c0d08a6703e2004c2b783f900662acc0018a7913120e6c039c349089e31841f083e3092e125415880bd00e507c655b81f1144a0aac51e8003135a29e20f8ccf7156200cc559800314f226241d981db03e228f411283711ffe0344557844f1ad6318409c89bf18421264115810500960c2c4d282770e562a2411d863d199107c60018a79089e446a0d0cab7003e294c60b8875156200cc001842d14f22acc56881a1144a0aac51e831b0e3626dc21681f706e107b638d825a834300cc5598003003e294c2168da5152e29e45688ab7182e21d455883d31072262409281db03da068415d8499089a0fc407f8b4319ce0db20f6c00314f2076c092803315662b4424b8ee1089a28f41f8822512b506860d086870d0613520d0c1db18421b644e885c30b9213540c685ff116a26fc23f8dcf059105161488182821f004445e407f909e0fe48f9401f803e2ad40018a7900662acc1d38ab7131201fc087814515621c343d0876b0ed233241a08d71099e3fa496f8dd5031e030405d8b2f06ba1164207848d077e1fb20c7c2cd11ca072c107840f223905160018a79016e3d04533410f8682000c53c8033156602dc53383a713123d04558870d1ae21e840a5810f0b92170c00680bb06ba38dc132840f1005043e36d870d0f42052c2e485c31c6e1d2c6648afd099a154c0f9889c80ff007c55a800314f200cc55980b714ce0e9c55b8989155e01fc0548ab10e1a07f40a2844d08f611f40388a010b260d04597913f02c608ec087818f103a0c9c40f418f8dba1bec16687e70b92072a087c70d0182043c40e83bf0df61f9a0a2c01f156a2abc7ff8ab7000629e40198ab3016e299c00f8ab5155e02a4558870d00fe07f41fc81450f3e1f3c64a87e70fd206842e183190592239c88e8dd5041d05160018a79016e299c21890431612000c53c80b714ce397c1fc8b070eb60a841f5855b0abe161c00c80331566000c53c83a706820d748f980d10fbe35ea054c7c310ea1dfc054407f955e007c55a800314f202dc5338ab70eca01fc544814515621f0c43a80a8828b000c53c8033156602dc53383a713121c340c78145089a11ec23e8d9b00e2125424b8ff514020c4c3f081d30b260d046ea8b2f0592110c1ae80b51b0905160c780331566000c53c83a70e1a2abc55a8989188207b43cf87cf0342051440c8345068e4ac43808481103d05160018a7900662acc05b8a67156a410c2b783a713120d6c0f88145152d07c616089390ef107b655a800314f200cc55980b714ce2abc0c78c410862) (ReplayFast.packedGroup 6 0x19dc2d740af8b961fb418982bd212614b42948f5121b62f4436c869b0d2e19dc05741078b961b5c77c825a801f09dc0078a4d19f23682007c5e902ee11745258a57094a25c413b81c70096041c1c48a310636208c5288be10bca09640f68d2119da08cc37f9093192a0b0400783010cee06c41df438984ee18642f48a4b00aa1cac50c81db104629445f08d212a4e1b5a083c1c7009617a4525845d020e015450c81db027203444118c3b0711071e13b85e9149618642a181070e56208c5288be11a42254c27d8a4f0a8a18e42de8c1f1431041e25285e91496295c22e851f12e209dc518831b104629445f08d2119da2d14284857b0c7228640ed911b136a1aac6518acd020e1b5c7378453038e19d46a584d48af729442f28be1149e0e243388ecd16a617dc89d8679024a3f1c4654543904609dc25281770bd2292c52b86190c7e28c45288be11a4213ec2a185bd13f2353c84986d116a61d9450480e90af6293a31fc2770e562d9c52789531b41186626e84f5105a293a2f4c823091625c413b8a5117c233d467685e914ae4d0452d80e91bae35fc42082c312c517a613b804114aa17a43cb8a5a8bd325c45288be10bad044e08980468baf17942eb439787360e5c1eb43238d2a17a2042c0850645134626891b68c2f1a2c783461590322052309c69f0ffd0c0e9278302800b1d9c00241798c9205e2001c66d0005183e334800282030404001460d9336000a0b3c167000505b60b6800282e705cc001455d8aba000a300c6bb0005159e2b380028bdf1adc00145698ad2000a2b0c561000517a633888988bcf00ac39745d5872a268a2e6c67b1795170e9f283608b8319d45c345bb881222422dac3d312bd16ce46f872089cf139c39045aba8ae0a922d3c725108515e62bc8d50876b1c7c1da4399873226fa2c6c71f1dd9042e000810a8b0b1cac4e0457184ee2f4a2b5c63910a10e3e1c791fa8acb02646dd455f8e5655fa2adc7e506c10d5e1ab82a48a971e24ab345398d7a0a92292d0b506d114769d982fe8a1f4e540d64501a52200c2274d2eb00b913468508368899737bc1e744b596f20f3a258cad30359129656a8176892b39ac1eb44918cca000a246c66f000512266448a5088f71c3438142f1901e202c1978314808b0114178403380664a1a23cc03312410a7e019829e88bb00cc2874175806605d20ccc033033110ce0198746808700cc021412f806604ba024c033009110c601986b8883f00cc722441b80661b12207c03324a51006019926a87ff00cc8b543eb80664d921f4c033197d0f8e019931887bb00cc93043d180660f421ebc03314850f3e0198994878f00cc53f43c5806622321c4c0330c850da60198aba86cb00cc1e7436180662b0218ec033110d0c56019888885ff00cc54742e780661912152c033155109be0198646835b00cc54e4177806629620b8c033145505460198824829300cc39a4123824600cc020805d0d32000c3498ac7153a1a146028b8714b2227c018412380822f5c02e4037806e19d400140e98cea296a050d417014102a601b800304e22d6a050cd211555016e01990b707d229fa020c0a102920c5415087c30efa1d6c020847d0032169c43291a8808300cc050814902460c543e1877d249e1d6c0d6882301523ecc37a87230e4a016c5d883f106ca10ac1b490c3008218fa054c0a10292048c05483150f861df4927875b035a208c01b8003265e161c2d983f101d20fe4067810302a221041734151814202a44118037000627c45b28fb50bca33c467d87fa82930c543e1877d249e1d6c0d6803708ea21f42da8b5f04de2ec42744123814202a418e88230f861df43ad854d006e000c42987370fb642dc091897713e2195c98087551cf2026c48785f6824700cc18a87c30efa0284927875b035a02a44118d1103e61914432860307e217042c38df48143048c1c4831d10461f0c3be875b062a00dc00181490e461c94606815101421bd42c3931702e209bc43e906725161134728807b1caa44cc2f28b0d102614e45f041718f861df43ad8037062a0524391872502460c744118003216e055e1928cf92545054601987c30efa1d6c01b831502921c8c6068123104619142a68003013a0bfc17a8bcd225a055c590860302ee0ecc1b041498efa0522091c7c30efa1d6c18a803702461c8c0a4c6ef07ae3eca091c7c30efa1d6c18a8c0d02e21f0c3be875b181a0e2441183150e4a016c1e2826f10fa2f3423c90672516204405082a5094a1bd40918151262e18040a443c58f861df43ad8823181a153418a91a910ea0f1401b8003078e195c2f294dd15550f1e01b800316ca179433a93aa878b00dc00187550cea0ece04d8b871cf90e2641187c30efa1d6c18a80370b621b0c896951e86c300dc00189f106c2195c2ef8bbb170e2a7a18ec7c30efa1d6c2a6882307120c7418c43898f861df43ad83270e4600dc2c285a709ae15aa193c82300662a3c01b800315520664691431d862a1df43e18875022e46a218cc033006e000c55485e503322b1c7318656862b1df49b9430393421d72178c0e9019d0bbe3e0827512a10b9e6768aaa85c31f2c00c42b19a5a2a0a142c42d1b4909fe44584be84ef00dc001425b83b212420ffc68f18d507560ff81d4849329dc67a8a1c845b285c67a8a3a83f71b4436985cb0509)) (q (ReplayFast.packedGroup 6 0x26f22d0c7a90e1a1c0440e8b9d0bc217742f185a10d4a08ca270c6430921125638688a30c6605d402a845d071a1cac2c2907d011e13ec00c832b174e09ea010d24700411226244830b0e1a431a244c38d02ea117445180550e5601ac35f4305814a1cc419b83050d7d10163988337013a1afa1d2c16d00050c6627082c3040d042e388870d07ad00d61a980a3063200d4125810b074a04bc9f9927d000a06e21d2c765074a0eae1ee9360874b4fcc1ee93d8806b028c18c84f5006909360ca8a40806b00d4085d37b157d00d609a810b006904d61a983ab0929042e3d98746806b4c0436d8353080a291c5628aad145e00d438a8faf08f64fdc3f491db0216093409a40a3814630ec27a872b0de6081456b80d11dfa2df4007810c81473bf47f780a30e5613d456b83a508ba4d042448a5d14ae2f845ce44898ed60eb45178b9f14510e9677e8fef01461cac27a8ad706d205dc0b882a5074a0f1c9a08c8900b9043652a848914b9028e77e8fef014630ec0bf810d025e1cac27a85910f3a162433393f2880b10149f944538cde0d82086c2771dfa003c3b1810d0bca2a9455384530c9e20f2086c7751dfa003c7f783411ae22a94513810d038a20723bac00f1fde1bac1ca800e8ed70a941d68a228ed33b3c532476384ee2aac55e87558bca511a3a3d2e115891d0e43783f089530b3425447358202183a397c05904f51c6e00380308e2f01341ce82588dff00640b983f08dfb11ac14946fb984a05c2375c39302e11ba64d683c68daf26b41eb46c59d9e0a92355d32107ad0bc62f28cfc81870bc402e80c306d21b6c13b88230d39110622086088303177c32b90690aa213940c088048d3b3a9415244c99a221c9419b84c90dd9179e1b68371044a0f42178c2f10d5515164298ffb078a50d418b44d78202213c6009042862f1c946b3860f0202135c24842f18eca1514914831705e20da40d6854500c205dc390876d0ede0f3c6228203168e489c702846b05911516019834b95ce00c2178c0c305e20f5c4298401046a1512178c3d706d208d462c869d07ae1c5c17f871106c21c2c2f3846b08da113418b81ad06d20f3c3b282f102ee048439086851c2e066c913829285e3122c018836910a60c5c0d683cf0eca0d4c210834b0d8a473c1b8822721de0fc489281d51afa1c84178876d0ba601ec0be816d09fa265a362c3670ddd0d2e0188421062e225c1b6834b18e22ee234ec03315cd15161e3839707050c5e06183690eca1aac2a2872106260c5c018869d0e161c9435ecd4907ad1a7642987210d3a0f5c12589351caa0e34761469d830a001c0bb43178a8a1c841898369006631f43b286bd07ae0c5c34e46bd8eca1c9435a8d6702021aee42b86b98d26183a18bc717062d1ad627786ec8a8b1aac3b2922900621aac42983690eca1ae44238883109e0d8421b8b6b049613dc30486030d6a05c42a28f0105fe316c15246b5824a05fc35a860e8d731a6435586b78f2e4fca35ac5910c3a0b9a355c369184e0f1a34ecd1105fd1a3e1fc8411109e1c8214bcc05078d030e14b80c30cd3150c02e46659a1200c232dc42d0c970db41b5834b81fe1922061c82304ee030c334817086330a942bd805c8187030c0d68297078e0da43b2804906820d2c1a68177221603e4142872106261dbc688831900ba0c5432d8d650c95196e27b93350dd2089c3c1464b97b60a9218cc721079e09dc41181990c2e07dc18c40c3852e0da4061864a8a8700cc26ac40110b1030e4118297078e06642a1805d04ee19c440d83690cb6195c89d87090aa2012406183cf07a6057c01d88d889531dac3b481ca852f01243b2834102ee1084427834102ee0a5c1dc842100c21d940468299177213b437683d706d21c8418983a90952017214bc4d500920d040bb806107ae10841a6834b09160da41e7876517821c84189866504ee017434e868f0d16066c16684c3052e0fc4001860f0b6221ba14bc16d0202087c7248297229d1a7613b805d0d26183c254816d12691a3e1a083cf064119960b887f30cc919a667a82a48ccb122c024834102ee1d945e087210cea0f3c33c805c89ab06b41a08177009210840b886690cca208c26a4669868205dc1b4834d069609dc02e8c7b0d261a943518b470c1e11ac33446798d320c82337ccf3054919b61b092df06d119a621880ff0986473c0804665854a0664653464b88022d1c02e464987ea4a640ea46478f721a8c42b46458a822162321c6010bde006231fc0310c3311542f3cb4706d116ce5d082a4838312440e080028b5f3aac6ad93470c1d15ee64483688a8b18e45d4454386d2322415244d580ba1a6463d836883a707640e9873e88a7114c55342ad855a290438f8a8c88a72a943b38aaa871316cc516431386d21d9c1b041c78ce6071a119c50d1236247c16a823904e902a62e58bd10c961b62007c00f046602a200ac6db002a471a12dc6db0f6a2d62054c7f10bd202a452d4233801e010452a86db0fe2296c11987650eda1dbc12d8a4f0082295436d827702ee208c5288d110bca2934180c7131ac5096e1e982770bbe19ec4118a5118fe32442fc834d06962dd42f3423394b609dc074883c83db104c10141078dda1bd439589b0815f172c84987e70fda0c4c0578503020e1a6c15488a503da096c0ed8f5128e107b636c9219038f) (ReplayFast.packedGroup 6 0x48609080e904ee1c8417f836110460a9433a8d12866337543818701047a18f208fd1d510ae047c42c429b8662108c14d8518824313a4074836102ee059c22e812106ea1a94351878d01d205dc3908361079e10ec3458689072910ee07481770e420d841e7883d0ee21dcc70c820286eb0d8417f85cb0e420f3c70c86d50d120dd41cad0f904050dd61b082dba3aa3814417885682431c8470c8361024a122c09086a50d4647541e5412186c2049424591d51c0a215c3d783ca81db184c52840e9872a003c52e80ed1f2603a41fc816708ba0e3416d812100f6078c1ba8859089a0c7425d437588760a7c4dd80e882430e540078a5d01da3e4c252837502420a7a1bac395001e297407685631f26129407483f912e2375479491c110b22924226837508da370c23d87070ae60aa436e84fb059e02cc276896685b705d41ca800f14ba03b47c980e907f201f422e833104460b6c21d829f0536530a21dc395001e29740768f93094a0482076c0e907f201f40b3817508ba0e3419b80ed0e161c4c28e8055060a157c35f806b101e078c2e9807a81db0e540078a5d01da0a7c7ea812188762e2a076c175072a003c52e80e902ce11743ed807d024a091c24587370e4a048452d92271c0a470414988a1009e12142878fef0d6a3ecc6b3851d01da137429585050cc214e2242c27512960a4c62482c304261ddc816844b8796486221dc37510b107d63ad94970ac201ea074c0e902ea0e540078a5d03ea1c947c941f581d20e540078a5d1f26059c0fa807d0d6a05d46b380ed01d21e7c1ca800f14ba11741c68337101e16f4304866109ee29445f08da90f0503a62258395001e297421d8a5b108203a442b81f50e1605d41ca800f14ba01f4349860f02aa361c52484498d6a359c39a443b88961c2c03e845d0f2e213c21d844888970e540078a5d00fa11745738a49089648a452d444b872a05d40078a5d15ce29244b8807d048e11742458839107e210442c88571c0a03a4345846b0d261a8c3648293010a066c3078a57053e0ffe0b9887f060507d61ca81f5001e29747c983fe8893158c0b3817508ba1c6428e855f13790ffe03e839503ea0ffc52d800f14ba2b9c1ee8a48818b172c062849e83eb143c1ca807d08ba04840fa8a5a87ff07d4287439390ae112c368432b88d611b41ea416791461bac0bb415382ee0d0434e407d80fa0e540078a5d02a6059c3be8f9282cf054c03e8395001e3f520a9c07d1146054c28781671fde14720b3c167053e01f41d0839508ba0ffc0078a5d0f1e296c5de817d0eca122c3bc416782a6143c03e88a30eca05d422e877d1e4a158c2b5803d0a39054e03e839512e205d40078a5d114612143b2824708ba122c1c685f102a61df43c38f250f0a158c0be81e314b61e2428e80550e5600845288167089a0ddc232897b1492412c03586fe82a7054c0ba83930a3a1cac195439380fa0e540078a5d071a1174451844d08ca29241c98bbd03c6109440043ff80fa0e4e3b2803d0ac50cae03e839502ea003c52e8465149217c4451848508ba0e341c98563065614e401081e103c612521c9c055066e2ef435f81e3084a01aa195c07d072a003c52e829f19e6158a0a9c07d072a059a010c63300aa0a742898153003200840ce806a82cf003c42c8a5c80fb12140ba845d071a05dc1c9807d0f1e2ef439081710e22078c19b87651b8d01f603e8177072605c4242876502ea11741c6866f063a059c0f081e300323c941958721107e0ffc1fc886f0971059e337807d063a1c841b084e902ee12143b2817508ba0e34224832b0032130425d816708ca00c4212904b1e4a162414f8c8f1bae1a4c24841679b1a216c1b486930d32059c79244c18eca21bc86c80308893130425f82d9089a21bc42d84490d261a640cb860e82cf059c307471190de1c6a337c07d09d21e1414f845d012a0d8424581a48a27046c14e41a58106215c0d28030853b18cc14e407d88ba01f43b285128a9301543958740890b1d9422e848500fa1c42289c7210913375c13b407d96da10ec03e44858ec61d940ba845d09d212241b08177072605c424282ff0e563fbc287876b0f0a0a7c04a866f013b015404e85130c661afc2a4830b0b7a1faa3b5c76518921c82242c4890ec61d9422e838d0ed63c943c28721063a20f433a8567074a000c24289128ed71d8c244836102ee0e4c274845d071a0a7c04a876b1aee1c823b5c3610b9605c45b681e310b21e643b2876b06161faa244c7630eca11741c688a3072a158c3cd81e3091214743ce87851f2200f23cec5cb0e32296c18e87ef06164932244c79b072a228c3b2845d02ea15ac28784890f0a312452d4489914611743cd81e30ec6158c27487651ce210ec244479b8ec6158c1ca84e916da3c9452d8005053d1e2638c883f03ca1fa48ea82bb0c351dd62b384908ec71d943c78bbd0f221df43b184e9053e05f40ba872508ba0cdc04e848b0eea228c1ca83a114b61afc3bc851c8f072e845f3844d1492412c25b477992e2327c389801d107e51d47f48e05056a0f523bac38d02ee0e4c0b881e3168e1dae2268465096e412c01847638eca1c4613b800f072a375c39042e190fa0cdc8bb8b1d05c1199e7ff84910ac22daa327c16d0c1d021635286a310aa1fb415e9033115e02122f1c699071719d41c545dd8876))) (q (q (ReplayFast.packedGroup 6 0x14641fd85bf00e2162477c407f814e0054007845d013601fa08bc35701e742649d6407f802a3d0403f80a7001e3bf405184f504ee2d9c304863901a20d0411684af25be35c4059c5e5154d01fe053801508ba02cc053845d002a003c2208f4107a603cc3b2897d151a2a2c6d38dcb0db6052c2e4826500fe2bf2079c7651e820a144118aa701e62a92059c00f01371e14220407f8eca2db43a5817d051e01b647681ca802b0054541806d0a7a00540368a5f1506029c525845d01020d0c03f878f0e4a307203fc3c51d96045c349840480db00547fd83c50f1e01b46888a7280db00547fd83c50f1e2a0c053807f1a162dec63e879f089a29ec72f884f208613dc036407f802a3fec1e287130f1e2a0c0538a4b12f211742b1884f14f64bc4821922718b231ec0a082ed036a13dc15484ff02c90056242878f1a22126c0de84850f1e1f6c053845d0be201fc29e899d152629c49b08c830e260fec12387251ace0d7435a80b31e1a30540ad820521962afc6b8801504b60aa404588c7059e23f40ec820b213501fe24d81bd090a1e3c053845d109e0fe46bc809b152629c49b08c830e26305479982470e4a01fc10290cb033a125455f807b02aa005412d82af07ca0aa40f790ce8137029c0de849b090a1e3c427809b1af2065c34986010c864e8c43f875d052a187411f41979af20fe43078491032e02ac57b86290c5e169c59a824b18e6286a04dc45d1702026c7628a6114ca1c4c81490210f7a17d2069c0d3020a04ca0b2c07f068a059218fc163063d126e0de84850f1e029c22e8441909e0fe482184f7125906f60538a5d0936292401c849b090a029c3c7884f07f206f427a84410bb506f652e8a4908aa31cc50c8f170d262f8430784910c5e198490881bd015618a224dc0a70936349452e449b814e158c7ea8d9714b9121602183c51d963fec24d84550909126e5348a6b0f46342c42b8693022d071e0ed89d1038e126a228c45120a1069e16a82cd034e31a20ecc1d90be516fe1fd88e100e22f1c78585bf06ba2cbc05a866a8ba7511c1b445cf8da61b440ae85c903a516c61a0800e8b5f076433b8bea8b131954657409b8d262f8404d93d90c1e1154a47456b82da0fc22b1c795078a1dfc4278003208514f634c8e30800715841ff800282ff0b9c0bf84950c0514e60b684950c12180c07b82e68a57180c3ec84f70dca496a290cf29006106760ce8197092a182228eca7b191229da28cd3f914d507060e086048a2733b408180cf02aa2f3a287ca1b19ea2992274cd2119922a92257ca270ea62a9224ac0031d56183a242c119008507060e085af0c0511f623e8178883714840a544059d8a3cfc42b43b1966a2dea1d3c69919590e963208608850b33e413b40a7814e0a1407d8b6d277e213c27b8640872f2a0c1d88a4687170a9474e8030860b0e5c85d83c685b31e5c4298765109e0f741fc8b6b14d213dc91942cb8dce0a7e34d82c88347115c0d14071874e01c445b429d8d2a176211fc07b0c0a06744274217847e1a6410b423f8e6e1ada10bc27706c201746478693092216241ee83748237466417f411996f6046408d8b6b10b6216434984910ac24e120b3c84f29761e2c0b683a50b6221bc578415383723634552411b9ffe4e1a08cc853078a2fc408bc84710960b64248860f16523a1a074c7250a79024e10b8092814b15843b0408f86062ba203ec0e90236066408b827709d205d422e808f066e01f40b381190e62029435f823f10ae0914019411982321e7c074811b0332045c13b885709d10466074811b022e09dc27482a502ee0f3c08c829f03fe0c1208cc0e908ba023c03e8167023205d208bc0e902361174047829d0e42045c14f86db02a50a7608d817508ba023c074807d02ce0494245829d09d20a94354838a853b0cdc43e88670e4a0b8208dc82301d211740ba816700fa023c14e82cb09d205dc08d81198e4a04620e4c5690eb5046619b8119101d046e08b87210f3e21fc3e2800703c2046c018886f080a07240b9869908351016349841a8233045c390833702ee303420280770b9e1c6c19b886f1c8621fc3fc8118880b3034a8887f90eb50b2e0748177059600c4003830581d2023c22e872111061212165c0e9011e11741658d930e410b2e27480e9011e030c14f807d02ea1c946eb8c7b0d2620f4342844903590a760ba845d011e0cdc03e8167071a1cc4182880f080a174c010c7310abe3fbc03d81e3004104860f08512811f1254074808f00ba048413b87210a1e19ec0bb82cb130d04860908fef02cd023e074808f053e1254390836102ea0484051919b0a1d027604e8020811f03a424a872102ea048403e808f0e562edc342850e811f12bc24a812101d201f40b3817508ba1cac5db855f0e420d84429805502ee0e343d48cdd00622164226831d03321a64319829d03c6161403d808f098315848fe429d8976109414e44af81d212ba24ac07d08ba125494a44af973a0d8224ac45d090a01dc074817502ce01f4090838d095e12540cc44af81d21174242807d10ee0f7420f4495a0ee0a74257884e853b18cc02a8a050539121603e884686eb020c018412186ea13a409080e906c201f479483dd006111ee042885888771ea43878737018630b2211c6870d06107411b8902872b1a0c7a885fe86eb048403e8b5508b9) (ReplayFast.packedGroup 6 0x298a014c1bd03a2045c0148a7b14be4b5453b4029822e002c13b81d10bbe00a42fb84dd015e1f6c3c780e9060a4a8c34a8d2116a63a1475181970af102be3848b41015e2ae45528a690e1a13a414e813e815f2d042ef8d7106921ac4535870d015d045e0e88029001609dc2168cf715a23b340688b43040a08943248155022e2ae451f870d046a095418d8a7a822f2f3c08b41d18052002c13b8853002a2a6453a81bd018d027e54c8981153612c410d815d15fa099404f869b0b9d031e1cd898112ee2a545e386951156348467685af179e1b4432b81110b2e15440fb82d505ae0b240d18ff5018e0a0446d830d058a0ff40af4029801609dc3388028815f1b6c1bc402980161fc400a827703a20d4c4c08a99153619dc339839b09621e8496f8265015e28e40148207150a231c2178a2103b6039a0dec823001506768c1800a816319c4040c6990bbe1e9c00d85f70cae165483984c70f25002e0de800b01020a5400a819d15062a8452e85df0ce217dc26e8c231f660814391872500120bdc1fc80b0833b06f40408015033a25e453a81d11496177c34c8f57068238bc3d3881d01661b7c36e874c837b0a540058b77060a020439b87db002a06f45418aa1148e177c33885f70e1213746118fb3040a1c2c39182351526095c12a85230a4e0c3c38382ef0da106f60408015037a067453a81d114be177c21690f4837b02049ed8b7a833b349404040b18fea2d42040c00b052a0c5c058819d02ee01f41e3805d00620fec040872525e5067600a829500160c5c058877f033a092c3928d6704da1bb463884eb0b4e18343078693037a38bc54141bd802a0a54005877f062e02c40ce824b0e4a359c13686ed09d631c42d3860d0c1e1a4c71781bc833b11745c48b35052a1f6c00a8a7112ea297c5318c37070a2e849b18fa117ae059635186a509b20672058c77f1a0a02c40b28e24862f0a54005877f0006002c14a877f07fe0c5c57892bf17490c5e3bf83ff0c1d0bbe2d282ee833b1a8c35282690116234c47e819d03b61b2c79b85f880371a0c00d400b801619a20ecc8d70167177c1ab400b8016005405983b103b102ce00580b3157e349453d40b380160a543c78015062e2a842ef8d71068202ca18bc3a7001505866928a7481ab1c5451c400b801629ec55f82950fb651642928ba101aa29a4a0a8ba308be0d24709807305264d8c0ed88f7033903560058295157e516453d8ba1154a0f9452a8341062e4d8c51f400b8db60e9414a83c5133a2a0c1cd840514ba0c9c0a8800b02c229c2005c60b07360d047d0899d01aa0c5c5238715049e4d8c2018b2b08b21ed416482a90886111c4688ca30016045218bc78f062e1c946b3864309ae4a641fc8009092a3bc206ac6930862291c38a824f165606cc2d280d488631e3c18b4405852a1e3c1f28b9718b90f9614a878f17810f1614a878f078a32b46138a4b25e20d0459a881d0a8a12ac51a43c5852a1e3c6138195172e28d21d2c015068b2a841a28a7487170e6c5414379903a18548818bc710d10d5e2fc889320d10d1e26c8378868b14cc5f14295852a0f147654327a9a255ea17bc7850eba1d6c4d8931718450abe2658970852b010c9c283c51ff65052142c34307f6418460a423f8bbe19f472e422d8aa210c20b9c17300b907665508abf14e2177c76341c79c8250b452041c5806210bc36b41bd94e202c486582f714b9069e1a08e531e1a1b7c16781110389005e6c6844d002d067624c9217092d065e2cb8599202105ce3d484d482cb15849df413f873635aa059cbc114b9029e00c81730c1d01fe151888e807305b4840401796da21142b54015814e00541e380170fe200e427a80b306c2030c1b480a325b20f5a01cc015064e005e00b80390f0a3b2c68883c48073005402e83c70066199400b8ffb15b60f1200bc01500ba0f1c03f80310072029c00a83c700fe00c400b8ecb078a1e147ff8d79074a13bc09f81650dd20f5a0b2c7850e4a169c8658d670c1a54d43078c0d222e190a09fc38b00b901fe00b801500ba0f1c6928562802f005402e83c70c7e005402e8ffb078a0da417f878f18fa00541b485450d550056053801500fe13d400b80b38f0a3b2c083813e802f005c00a807f0fe229f453d80a310b901fe00b801504ee29cc67c8726802f029c00a800f08ba01fc0b284f50fe2005c3c28c230b22079c1028c1514d626cc5194017802a05943f8807f014e003c13b845d014602cc00b8fbf01a22e2476d8a69253a28ca00bc0a708ba005413b800f00fe05943f880b3014613d45c0819706860fec60a835d01a2181c31c84d11e161e843868afd0db635c413280170bda069a0cbca6914ca28cc3b487a10e1a16bc96c8345068e4fdc25440b381462ae4535834307f625fc0688d711f7e02ca0b2c07f014e0054007845d02ca065c0ce88230e1a2e0402082771ab20fec60a815b08a20d7410290cb1846052426e8247038e06f454341c784ee172c29785290a06071c415419d801e09dc1a1882314c233e4a45419782ca00540208823032d059603f80a7002a003c22e816510462e043ed82771eee0d0c1fd815b08a20d740ce81bd8d2a17946908fc7103a1b7c240419d8e1a2a1c13b8285015e1e845524197951a0a145534165814e0054007845d00fe09dc2f88b890fe226445358ab9151a)) (q (ReplayFast.packedGroup 6 0x15841e64081820e347454d8081157219c42ef869914ae264471783410f4e2f1c78580b2810334740838a9b0ce21cdc04040638c5e093201ac00916d610e425680a50ac202b4a9a8272802300445148035153604340318a570232054cab14119801210dc110819280c72ae47028a9b1322306c4dc85d522ea0afc06f8f210012122c41c842318123d5c7a585ff102e178414982a904ea23fc4a282cf125210740f7817b00c61dec3a7410d806a00445148a9b0012034c9888a5681a726ec60d4035802200240c78119084e113401a884f0ad62db201aca290742238c00a843f14ae026c9314011802200d4069810d11c640040a9c009086e305c32d84a307e205b45b683dc821b002498880d3806a0044125810d02a61a4c06980391a51054e647820b1531043600880350496034c7ff816707f20d42069c0350022092c34c885703b23f7a01ac43f01a6054c0bf8035021905fe0a980d305ce06f40bf8604837b342c3d18933032f33d4552415381a600447289385020e3bf41568263191e1a4c01c808322e1041e47180d380121e1412b87d709ea041c3ae879f1c5a342c333401182b6091c004848b1072004415780d3032e08cc34c869f0d4a1a8c5f08aa514462a540a9846b01061e8c06f8c1b13720a4c13a82bf11ca24a4211820f0bfe1b8c0f787fd0ea1065e069801100fa091c004848b0146524438c938526f2098c1188c8e81a7004400a8d1d02ce065c0de40918bba3ffa00ac785001216443eb40118122034c47182330d2600e400a870d0122034c119869300fa238c9c2826f040a00e45c4801119762b9c50d426f8122034c119869300fa238c1579385048e0024245803917124e1c04285c90b96099439586ef0012122c3b28b6d0fd205f41718dab0c3509967948a6084a7128c2ac40398012109c01c860e815709bc055423384a60022069c091270a182c03e82470012122c77e8da7055e04641318c8f17321a9404285cb0d9a293450f80d319920d0411984cf0a69098e0048a5505b234fa129c0db1c5e082c094409184ae094c048820504c5094e5278f9315ce094a131c07d068226ec1ad409184ae1e1461190cb0e5609bc98b91fd0eb61e7c2dc85b71a160244314425780123bf43eb425383b2059c52441c180e62b9a0c0c1810c5e0702126c2fd154d08c62e580848437086c518422d8c86029a0ecc6990ce238140ec82da8443177c33890f484373e4c360420b855e01f4004848b1072323c5138a550682217c4b78cbb260e0afc211857e83ef2a6c7948a6283a70afc21140a78eea029a0ded3d925f5065e57385b510aa4b0a048c091091902ae248860f01564dda0b3c009084e059a0c0c0db03024f620c9c69901b5059e0b3864f2975063e535818188ca04620b1c1b927d1005600a8a5682b70024014c43700bd006e1268ab8802b29540418a4880232a646558d8c8017177c1314009801600a40078277002a00440048041037a0da2004c01b001609dc00a8011035a19c40ad800b04ee005400881ad0bbe0f1c014800f0bee065c004415b801600a40078011078e006c3c2868e8037002c014800f04ee005400881ad06820f1c03e8939079e0da400d803107f6113c1ae80d907f619c42ef815b07c20a1c146828b03261a5c31a401b8022002c014800f04ee00540d683c700fa0d841e983410ce20da40c0835d01b2030c1e7801b0e12057400481630566082c22b822d0cc50606206801a818f080c10e81a3059223ac1c18231041d02ce0598f570e99006e2ef83410ce224e41e785f718121c240ae8f570bf2006c305811511ae080c2a78c4c803719c42ef85f9079e0a940cc8d1300360602016c0c71531004600887f10015004600a80290016003c008802d14e904fe19186df013f0b5408a402d84ee1c9c1a0832318fd0046014800b001e117413b802d0bbe19c42fb84dd1e420c9c0fb8b4900221e1461181e7040a0d6c04f867102ba103476680d90e123e841df844316a61b646ea848f060d027e0058029001e07dc22e8277005a177c33885f709ba2d240088c23040a0d6c20683f9182a1e140f387371d9a0364384832710a629ac7d08b05013e375431a85930442006204fc2ef00361b4c368859b03a500462ef86710bee3b3406c8709064e027c0ae870d0022207204fc13f157100b600a80290016003c22e81f704ee3e8404f835d11c236c42d78695168a33d47e3802c813f005400582770052003c22e81f716923e8404f89bb1531027e2588a9b0e6e35c478587a125be17b404f82651baa19cc0c741f7805216c400541d1822a071634d843d0da5045646782c9022a22c209fc3410e1219c47908b410bbe3c2c5e3881d05aa0b3c19188cf11b2045459f907f027e02ca0dec34108f1004636e86df05aa004436389171ea2187c272419d9e1a094a0cbc4dd037d04fe34b829e822f0f4432540298016208c01482a5001609dc00a81ad0bbe0f1c0cc8c9702e2045c09f804106c221e40e282fe827f002c13b8029022e01243628368822f10b47ff8029001609dc00a81ad0bbe0a940cc8c9702e210b415583d7033a19b2057ca392542086c36040298016208c0058277015e177c0148785022e19c42fb84dd0c9a308c2a68225060a460495141179a6e00a2057c00b10460054005802914ea260413b8a951a422d14284859f1a6e) (ReplayFast.packedGroup 6 0xe22156c009201d048e004812281430024050429f8012509a14ec009128d0a560049416825f0024097428d80123722145c00926290a1e0048c4e850b002469342818012511213ec00926b509e60048bf484e70024a32426f8012139a136c009069d09ae004928e84cb0024a75426380124f4a12bc00929510956004840e849b002493e423f801250fa11cc00925d108ce004932a845700248464221801243c210bc009273d08560049398841b002495b4069801201a2105c009133107be0048abc83cf002418e41d980120c520e9c0090e4107460048a80837f002452d41bd801228b20d2c009153d06760048ac283270024565418f80122a420c0c009155505fe0048a4482f70024537416396d212420a9c163009621bc2f7815282df33b45f58e8d179d026e103903305da247404d4047808e20720b3c16f070d03ce0049399168e03ca0b1c04b2a32056e3c0800282a7159c24640b38d3202ca0a5c6430919051611d814482371abc236885a8233443c1278341046a2c4c59581b106b609546a587b50b1d041e004872c81e700245408a6f27320a1206dc77101b319fc41e40c5818a202a00ac2af000e005206bc009150229bc9cc834307f63424762948d16de0b9432c88f7063d034e3ae83df101a0bd419c40c5981a1d6a059cdd70cea1d941c940ad911e0062054c9dd0a82343c370409f854208b204ec5df0339026e24f80e0812b489c1644083800e298a040c5ff01be47041e540738e661b62035c5eb078d012e0b68b3b07fd00e61578728805312442b48734802b18dc52f4011832a2a82004c015087e002400a84371ffe004400a803900ba0da402580310052020c1b0404b802206b400a8c17009601cc02e808102aa02540358152812b19c41e04081801210dc5ca86490946225a00ac0092682004400a80950f0a02041f1409580220174004848b06d200a41b0809503490206914800880e70cb4004404b9b26002201ec56d162500460148010802b0054014c797001100560048011002a4d0402e4015802a004401483690022114a01cd235001100a64298011002a0a941b081992396059c20f401580121e5c0ad882300220174014809506d2030c0bb83610012005401e82ff0e5600e41e182170abe01ec0f1809c8073004402e836106ea004402e81ad02e23c841b091b9007100f6008836908760d8200ac01100ba00a404a80c306c2005408d4029802201741b087a91a16059c290401b81e62a92008c0092682004200bc215143d00460088ac50036291c0048017086e4b7c80e401b801200a400b4015802a028a00bc011158a005c55f801b213900d606b86f28037006c0088017157e2974562899d0012122c12383c3006a2a843a3870d1fd22bf46ea822b007a2a4c395805504f209ec102830b1f92447201ec5cb093e171c06282bd11ee186c233957a806b006c01a80170022028c05985710c5e502a01ac01b024a004400b8abf14ba01f4562803d006a427201ec341133a2a842ef8ecd0ce203647858bc7103a0b54191815d03a100d60088017157e29741a0807d158a26740518a930e321d1c6b88fe91992375405485ed087a18f200dc011002e2afc562909d002229745178017158a2674123801b1542306c06f89b9057e1d1c3868dd5072a083c47288eb08ce55ec10e401b848e004452e8a2f002e2afc03e8ac5133a002424580a315261c642e587471fd2052c24f82bd0b8e1d9430d83dd16e629c200bc0110f0a0eac00b81250f0a004452e834100fa0024245801507862a8400d81070f0a211c0b38011002a2b14549803504d9006e1a08ac5133a08fc2ef8ecd0ce217dc06c815d038a137437681e70e562a4c2e584df1a261b6404f82390795005e03e801114ba28bc0698aa1002a026c9b040118022005c004803f007a012c156801b00d6002421b938504ca3104616406b80120ee45dc879907b9012e0048029002d00f60049311002f02b40408011024a01f400b8a57153617540398e05024a002424583dd007a2db47a5817d07961b4c3498038807b295c1a0899100fa0024245883907a6109c1ee8b6d03c605b40cf80d10b86074c1af4017807a092c0258d290012109c056803d0496012c03e80810022122c41c83dd16da005c0be81e302da263452a8a3f1532067c1a080d106ba0d7c7c2820d084610747ab85f91356240201ec04b015a02040088009007a01ac06d86930d3e0464319860f092237344fc87dd0b0a152208ccaa501062992035c0810022002401e80550e560f0c025807d084e3fec1ee8b6d03c605b4035819f01a2005c52a8b7d040a09f413c84a71bbe2f0a01ec24700960024245803d021b036c6d3826504624e1a01ec009015a04a421383d300fa0abc123804b01020044245883907ba1d945b6801702fa078c0b68a5515163b740cf83410e3200f43f780d106ba1ec415d861b0846024627185fe802f005c7fd404b80fa0204008812502ce012c039ca6b02c611943058e2f0d4a01cc7cd404b8102059c5c4807d015a0044025824b14920244083cfff00120fe45b5835b09e606fa048c167029209b2025c0090786012c2af872b0121012e0b38785108e09b413280358b96012c01a8ffe80971c2c025826b1be614ba056c0111fde02040568011030202ce1ee852b16da18bc29c40ad801200547ff8b6b09ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1d943d388411e960e4c1fc82c30d2603140408a550db62d1c00e91c1068e16a413a8c591756063448f871313fa17fa040cc490d0a21041618f4b0f4e2dc4622802316e21a1439e858101024862062c04b014f12342b387428043122c0068021008a029c52780ed037d029e1a180070302093475681a4808b298c0bd861314c90086245800d004201144b88a4f037e292452a868518920c840d5876d0d4640b41ec8b46808b011400381ef042e2d1a022c17b12ea008c5344021866e1c940068021149e06fc524868501661e9c9138941011609a447a88db028900863be873700420d0c00381a50162489c874894104d2236c10b8ebb15ce350c0c140218efa1cdc3928a6304563ecc3778d670162137411185ff1a66037c98b85670ac2286c1e18020801b00340bb805d008a0f5c0538c87078d029e0068177008a092c018805d018a0a940cc80a70af5031601880f706d2074c0bb83cf0045029e3be885701e6216a022c045057a00c40a881d9078e074c77e82d70e4a1df47d986b509ee0312022c05d02a20acc1e781d31dfa01141b480239c320472006c7db001a008c0538193133a29745418a4708221c54420868b0d122b943b280c7155a046455f91db033604b4549850504b64c8c149822f0d421894603412d89ea1c8c1758fb88233064c5418ae50eca26740ec87db0e6e07cc39e8d110f3e36d409640c783262a0c5728a470e2a10444ce8efd15260d0426983bb11c2082439e825b018d029e011800d049604640a380a7033f147422d9378814f07640534147801a092c011811903b2029c77e814703a2309c0f74147995a0abc0a39441003a1b6c3d98b470e261c0466d8b8b1c323ff41768476828f2954a2c863714f5029e0f9879f0f8e215c3498699014d04660bd827114be22cc420410f817e375a011c02302a103069ec897514ca28cc42b81cd0efa344409d8a6080470034125802314ba28c452480f70e2a3ad2011c60b091600342f887db0046064c4ce8a4726c21c5477e8a931c32051c55f86db04b6476c12781190682339410482e31ae213fc060810e82d719d449d8dd6828f064c38a8e19133a1f6c39b81531bae151c39e824f0afa160477b81030b1a14a43498a2f09f618bc3144023801a092c011820d02fe1c5407b80f19a9207ba011c02309961d9470c883f107a489c20b86891c0a470439f4023891603c407b87db0996489c70291c1052625140118dd70a8e323463e857d0eed04767fe801d0376072a011ce19244e0d0470291c1052604740118c671c8e11349b18b47147d047608e86f509ee094c12e8e490486190ca258734823b08144d8911d07f2105c0e583f50ade04040b68e0081ef054c34c877d16f6215c079ce99089a1e7ca4b83030452392421283f081e31f6c4ba8a330e2a38640ca922714d21df46888a61046a38148e083bb0592080c2c785c50d121c5c0b5400d801a0542038c79f03e500561268c7b03dd003600681d90e4a005452e81bf1496007c08e8c271f66295200fca4b037e2924138801f2659005600681d90e4a00540c981d1244e473422f808b11ea03cc1428c2701ee07bc3be80f0802b003477e85f10fb600544ce8a9315061c4c1a08411223a382c602883f05821a2410180710e7a096c0d14015801a076400a8147023b3bf427b84ef018a03c43b28bbd1bae094a078cefd09ee13bc06287252a220ccc03d83a704a50316392877d018a169c6b3887f02d203c408e41478e4a3ecc65686930d32051c3278bbc828f359c35a86f1040a0aea00acb35002900363928337001a29740cf8a5118d61e7c64f877d1a22051a0cfc00d037e297419b87251dfa293438980b3244e4704702808b04ea09a447a892911b605141e9815314aa327c36d8c590282007427f855318521d243b7828e828b06fc5248b8926aa11946598ebb0e6e3fdc0a240bb84760a4202cc1ab003a080a006c3370e4a01640c9800d049a31ec42b81ef0f3e1df47d9880f1a2213742de818f052a1c4c294400d80b2064c10583370e4a0d040cf8465042e11b42358efd031e011438981ef04721b6c3238d0b0e062074198808b04ea003405d88f5125230a41ae82b5051d067e07b84f5168e21640f7879f0efa051a07bcfb3168e07ba02cc15103fe067c19b8725008a09ec27b80f700b2132c1008abf1526386438983411fd2096c1718253177a359c16d951085c7375c33a81c511010b6e27784f72096094c08083f100f6128c45c420189de13dc0cf83370e4a08045de80b304a705b424a4201a0960cdc3928d672a2202cc08083f525320fc41008253054d03de2d380f70cc109ee392827a85770404304844901a2190c9ce836284f71bcc102860901a22df2022c3370e4a1df47d982db1ace1ad427b82452096169c0b4804507e20164251827a83ff3bf40a8419f8e4a07fc003897514e2298415d8fb3033e137453293d90c610aee1a0897514e229a40e68857244e382c00e86a505763ff40e5419f83fe1c943be8fb305b61bbc6b386b509ee08142d3800701e20cdc538911d01660fe4306819f048a1984259872e83ff1c9427a8fb31dfa132c0038a7114d207fc53242db8efa132216cc48903a50b5e0618ae4858b19d45e742bf85f21d6a15ec00703a50aee2a0884d052506ee70281bb10ae216435186fc85671c6c0e940098012) (ReplayFast.packedGroup 6 0x3841a081c5047a0a4a01cc05504ee02f40928003007204a40318b67151a33e43af40bd80aa17a413b81250042182c5c485e904ee01f40018675055e375c6ae854727a237840e2815d0ee23c34033820312520b2408a855520fe17b405e865e80ab091c0928003091604bc06c80550416098c0df819d01121c345b1818f068211b423588570d463fbc16480851baa04a43648f570b421b7416a40558916049406c83d3000604bc123805512e23e4c2528a5718d6215c5b18a511e46021411885bd0d9229342a4883d108218cc5b384dd09fa06342ff8a4e81cb080c30d811f0fd90156001812f0916049406c8151055e091c092848b000601546d3812b01ca0484094412b9c3243e43d48b631e460caa090c07d0be2000c6d38e19055e04945469227068238148e082a905260f2c4528915009e048405c83d51c36105c36488408243121c20b8fa480ab3864157812509161cac02a863316ce0484094868510821e9c20b80e503ca0f5439982dd0db200642de8d3c81cb1a1442084171e961e9c6248e19055e008c8e0844b0e790366001812f01ca036410b80f396c60672072c00314ae3ca452440d99712000c097807d000e0abc535870d0f522d8c7058f2321f20caa010c02102f606041a186950bca2074691818f06463fbc0d2402181b21cac02a8fef0042001c4a98a648113000c0ce870d025e0a1c14580850559000e03e80890006003c02082770fb603cc08c80e5024a0924091c6751809046613b81810eaa07ba072c2770232375c6ae876f0eda0abc01c800d046e0d0446480e50bda35c2072c3411e160b340728bc7071e1c72078cbbd1bb201ea044c003001e03cc0448277054a179402085d2816726345528a8b027628fa044c0f30006003c02082770112002c05987db000609dc020800f01e60464044800b288d02260788003001e0d0413b80f303021794020808881e31f6c00182770082003c07981190916214c078812302561d946eb412b90fa1322091c0d907a6007c08ec6db0cea00742a382af1aba043c1018a3b12120d047f481c508de2c4a078c00304ee010400780f301e21f6c00182770082003c07981190db60abc08e8d5d068235c42f28a3b0e2a476c11a8b2b0e0a168c171411d914e11d439182770cea375c420876507f20b8435a888e8233263455286750d2a17946eb8d7f0a8e195c2bb873c81ef01340b540f39046000a078c007170203b65348a6501bf1a542eb40d9800e3562010c021149d031e2c084130e7903165398a3514f61c4c6a440b3a88e07ba056c71314c102266b881ee810720f4420840b128207a2040c6db02c501a651c81951531007e38a8713146d004e989817e801b066c06c81ca80070034001824b0026074c0bb805d035a1a1414b81ad03a602cc018877d03a61a1400f8015018d007e2ef869910ae1e7c15f401580960054212904b03ea15843e3814a802b0224062832f0c85004e0068015002651740c940138fb6003400180150026092c00f828504a9007e3428069053d0056001800d0fb6122c00a8aa10326267413c8a5d148e4d8438a8c45107a210416183f903d6007c55f801d1ae2476c0cd820308ce0fb447c9064802b00340018015010208340df817f0e2a03c439b877d0162012c1a09363089a02b43cf86ba81030034001801509161f6c3428b7110820fe4041808114620c840ca86930d32031452a40818fb6122c04040d7832a285a041c685108231241618f4b0f4e2dc41258a3314921c540ca8e190e7a160490c85f70bfe205c06f8359221e0f2a00ac48b0fb6293c0d2898114721c5470c9227271247045c283bb24620a4c0e5858f11ba1a2412c883d243204ac0ee4003801a005402e8003078e048c2a14003835a074c04180030167030c6244003866e074c392877d0166000c063c1990b66215c226879f015902ce34c86850725000e3be80890006412a044c04b018a262c2f78643048a21bc3e383088107074c34283ea802b003400a8aa10326267413c8a5d1e9a3d5c6028a7115063114140884105860fe40f5801f157e1b6c0cd82df1ae2241c2228467013a178411d8383246206c423780890f6e0a24614401f8fb61cdc39e857d0b021b442fb86930bbe031200ac7db001a005400f801300d2020a04fc1ef050a2d1a041c7db03a2027c1238082813f2f6c0c0408383a247340df820b0c160a1442d83410706059459740698fb61a146248b710f4e21047a582c300d2292c8f791cd004a0a4c39e88c30b0248642fb85ff03b6528a034c68510820fe41618b7121fe31143098a7700d2008c9ba40698fb61cdc058873d009615f42c0898b0da217fc34980d101be123450e856904c1004e52781a5130229d414e92511c32489c2088013239a117c34482930e7a230c8f582c103b6481200fc247003e0084a9580d68043020c0d24015801a027c0108129066e122c39287db00d20054309808114a101a65ee87370efa02c40598181049a01a45d0859506f60cf2059c68510820e4c1fc86930189027e010800d013e04a2056c04b1b7a1d743ad81f503920a842b384250159027e30587250166082c0df9227013e07bc36d8c7b168e1a941a090d5068e207413a8c591756178448f87130a19027e39b877d0162012c35c88570f3e027c3ae40b38c160f4c19b848b0fb602cc624868516e2)) (q (ReplayFast.packedGroup 6 0x3e33a8678800f0d4c001c003007209dc0e98007078e048c0074003800e117401c800f04ee008c0018063041606942ef83411f42011c0c08b451292069c1544003800e117401c800f04ee000c031820b033a0d040238181023217940298493014e063c2c8817e80c700e400780230822013e5ad82768047001c22e8039001e09dc00181d114fa25e41a080db1c1643e4103802300c629d2011c039104600e4007800703a2000c53e845d21f20d0470582771e1a036c4bc8a770bca014c0538a7300463fbc50e4047904600e60018007025e00e40e983cf00d605da01cc003025e001c22e804f023e01f412382af0072011a08fc007000602e614280f280fb000c097800708ba013c0e390f916fe2bec70c86a523aa02da027c0070006336c0ef4047800e000c720818b14f900e65b18b9d036a43e470c80471a6202e2003c07d000e00e413b800306c205dc0e98675023e013c1528d1303320a940d685df03a60f3c179957b1bae1dc43b98067122e338208fc007007209dc02782a5023e048667a8170823f001c01c8003009e0d8413b81d30cea0a9468980959fde0bfa027c8230073001c001805d06c21ea408a8003000e02541f183d703ce05dc0e98039009e06b43428341046a0d94420838307f2113425d84b91b5a0fca027c0390006001c04a83e307ae0d840f3817703a60d941a082350706113477e82ff029235dc1b4804f04fe36b46de83f105063bba027d3eb05420bec1fb8dad097d00e60018007012a0f8c1b083d700ba05dc1e781d3068208d41c1844d0072000c003836103a63fbc17f8d7706d218bc7808925009d0256003805d00060d843d48095022b31ac1524095800e074c1e7817700060d8402e8115007306b401c8e0523aa025208ec6751a3d0456003800306c23bf417f870f0b96091c02e87a9091611ec42b411388d238a2013c027245d0246346809081cb0e44488891705262c2c03340d99c26439a05ecb71130102e687c8e19016f2e64164902f0405029e11a83a3103a1eac0898386813705ec1318ae70325014e786863a80470d04101870d0046014a01cd0f903ca3114101402184ee0542003c0030042001c10581bf037a06741d68341007205fc11a826f24620424082809b1046064a04dcb9d244e12ac29a4039800e00840de848b048e00e4044c27719ea0216411818080a7087410388eb013500e6001819d037e0eb4386812f04c60a2c0448b9d08da11ac91380850d3e0aa436688a5123a014c01c80e0800f001c01088a30006029c4b8800f1432295c52e8a31173a086c11a86a50d46205c40c8166814f122c0108007016e09dc33a8853014e228c06d883d10821dcc20c8407055e087403382370406243448f88db026205bc41180b8816f029c4518003025e042c3d48b9d16c60abc1a086a50d4611ac70582c921f23c8c10140a79146000c4c88a4114520d041dd8653154e029c05ac823025d029e11a8387020a04249b187150ae611ac29a82930b1e12ac7fc80b68137083c32e82ce804708ec6ea838702121b1a003c0230bd209dc1238021114619d404d82af000e386487c8dd71bc205743b8821d00ce08dc103820311d624a446d870d02620d046ea8f0d093a083c2aa8c4d06bd026e01182770042000c5148cf50ebd01567f4825b05c5008e12380211146000c245812f00463e4c2528a1914ae31ac42b8b6308da11ac35182930552228448e8231010a014c07086cd00730dfc09b4023800604bc123848b00720abc70c802321f2011e38687a916c63c8c23580e48047000c70c82af2382489c1a080231c0a2ae4164805504061a2441e857d191a011a02ac417107e0b040fc40478ade1a24825883d0eca15f414d86d100f61a4c0b680a68073000c0978247055e001c535870d0f52470470c90f91e460392010c0210072082c0df817f026a0d0411a9363070e06c402a8277013606042f28b45008d026e01c8021104601560df813502fe000c0ce92df03de124c1a08235070e040c9b181b10216082c0978263244e475442b8dd516561c1c1648693049a1b7427d82d50c5202d43198b7d02923bca01cc48b0042049402a85e9007209dc33a885302ea20f442080db0ee61064203809b055e08740338203121a247c0988115017305740858a3b068208d49b181c501c211bc6cc849e8137008424581251046015201cc12500aa09dc33a885302ea000c4c88a4100721c541a083bb07a620f4705882303720474368857d0e790156001812f000601544b88f93094a295c5188c6b10ae2d8c11a86a50d4611ac15482c9123a3cf479180e10406172c345934480ab01543d48c6b02161ea45b188570d4a1a8c70c90f91e460abc04d83d480ab05d4001899114821c541a0823526c60eec705846d08d615cc1e582c90172080a01cc00714d50086092800300fa015413b85e90072082c0ce83411e1a008405e81290bbe19c47ab881d02ba071409f40bd84ee208c0c08fef19f2063a010c27710460082031c67b1eae0272027ccc30cc100e605e83d300aa17a413b807d048e0494001848b0cea00e41578d5d1bae151c4208de102ba1dc40338237040e080c0e58917123e24a446d88a5009e036409480631fde369c1c88a87022b1a544b18cec81b3177c76681eb0bee313423f855480c7182c0ae85f10c5e2d9c6d383910262) (ReplayFast.packedGroup 6 0x55a076c0390156020c00082771fde050c403867516b6036c4118bdf25460ecc5e7810f06323eb436e88f08157020c0928039000209dc245806b0156375c07480db0ee6033c33a902d02ba00f425a85cb126e1b6434d8732807b25f451b8349040600f2074c99101bf1ca454d40cf92ea29ac53181e5008d02ae001803900d6020c0a483b9000209dc0018e7f1bae2d6c3b283f90d6a0a62041c003000209dc05682252216050c3b286f509ba020c8e480aa815b000c000827716b60fe402f40398072000402081ef0db605ec1a4827710463a940c0408599f2021202cd06f0349015e13b8107010900e602b8039000209dc02c80ad0cea2e1c1944059800200e406f80e900ae09dc067805881d3000413b82490cea2e1c28740cf84ee3bf407481430eca033a06fc0570072000413b87130cea037ca3580ac81bf000c21780598e2a28cc2e08a3480af0004020803900b2015c0008277260203b42e08a7b01be29da074c67504ad026e000827701d219d44208b87205a35bc04d8a7281d3297c5348a611bae3fa400e876f0cea2d6c12d88270595033e001827701d2137404191c9142229d2041c22b17f6298a02cc039000201040418057016202cc00082770db64a8c02c83248163000c3928e4e8157170453a40a7a32a000a041c003085e00e400080410fb609dc04192a30cea2d6c6eb85e50d2a33b46b78d710cae0df439c8b8a8107000c0008277024a461c33a8083170e25e43948a74807300e438a8003030a0004020827712da28fc06f8823147501ae01f80028073000c03581850002010413b80570a1e4c040008277205a029c0cb80df0b5628ec11a8038814f289c06f8a22813b096c8ed80f681370d2402a406b800604940c28001008209dc01f809d004602cc36d806b069220742f2898501362a1a04ec00100821f6c13b8083013a2d04394409d93022a645428349013740b402a408392ea1ca4531406b94ca298402cc5e50601015e41180018002015c0c9821501e6000c02b8193000208845bb82392829015e000805700b226745388a830a362b1202cc05700022cd41588b6314d62644035405780ae000402c928514e10166000805700b21c540418a39146a485451940838002050c3b2806280b3000402b81d9166a050ca0a8b470eca1e7c02c80630d661a144208d6f03e21d72031cb9700050166000805703b250543cf81430eca2cd45a3872300b21acc342884101a635ba02cc00300022ddc21781432602018c02c8a7b14ea1a14041406394be29a453191cd23de07a202cc45500d5015e001800100ae29c45418b35069228449b18a2f2216291a02bc001166a07645a388590f3e07cc0e682b700d629ea009c1a5032631f405840018002026c0018001032605ec0c280128003015c000812e80af000c0008a710fb606145238057154208d41a48715133a09e49b18841107a1184231840b081200e439e857d0b021b442fb82ef169900e602c932300722e2a02bc003030a1f6c5238235069226749b1846108c6441c02b8aad022214dc4ea4057948e1c5411a848b00463bf45178a9308660ed402682b91a8e163a000c00102a1009e12f80028003009c0008ae70dee32ca022c40903961cf42dd86448003182c013804500ae044c031895f0d5a0d2457390d51d76048c7ef82a90002041404e40638006015c02280270fb60614359902b0cf6265c8cf85df081217f42fb858101061cf202bc003008a009c031895f0d2607dc0969301026e029c03b8075086a033c624876500be015c055812b02921bb2067c003239e03fc30740ab800601dc2d680751a6615a42b380ef0c1a4bbc06786210c4e20d42c540a7814e02aa09bd3850d023e6a053c0031e4a04d4279853f014d04d6001807b0a960b4c30785310a764dda096c00303ce0ee48ba811900ea10d407a81e323e22c5a08cc1191e4a047a053c0791e4a158469940638006009c0c280632602029a095d317067e13e2053c941205a029a031c0270c16049403141298efa047c6ce412388ca070208fc56127da138208cc003200a2b72073c36b0005029e87492270592235c47780592626029a05dc2e900050116022802309160196980800f800e003a022cefd004617c4305802709164c0405d80c100c601143408064818345d404bc097000502ee00180231dfa4c042f8860b09161f6c0c28063008a01960038941205a43a491382c90526235c46288e711de37a402c88f7014e013480380e7045e02ec03284091c361b3c42040bb800e084481d40a7a9ea3f741a4846519660f9c7fb80ba808b4c4c51b4027814e009c060848b0089030600193d9173a29ac0c280c0814f000c38a870d146606145354027804e029a05bd0070ae622ba053c00714c625d4245822b189221043d382c3014e29ac0f285a9031a06242fc88b50db2205c2e585a0814f001c001922709161f6c0c28a33032a084c8e08292804f000c91380231436122c77e8a61004e2d8c42c885b14d61efc3528185052628cc47b807d809a08d480340278046286c4ba848b004e29ac2e58b9d046201f475486a5009a1cec05b407d8f524742013c003244e122c3ed8185146601340138691046a1d12035cb63170e01ac8e28b471fea160c39e406b88aa4802031c13d047632ca023c007132e049c4c340398b4615b2011d1870005))) (q (q (ReplayFast.packedGroup 6 0x5b407a91cf212d00960a88007002202c485d860b00ae1f6c09281d90046017c5d188590f3e028429992f120f60adc47991ef1892117c7e880250e7a01bc04840a18efa037a02fc07508b6001c00083d3146a065462486850f4e3d2c235805f108101d622d8a7480e731b40014057802200047f787db024a01ac02b8fef0002004403586750fb60494022c04502c101ae00181d9085e01ac3be803f009602b406f80eb0fbe21fa035c0030e4631c48b28df500f605b407a91cf28a5015e4ce8729154101162ef8044807f000c02582a3131637d43c080a48023000c000842107722ee404682ab06da01dc075801104ee0ea45af847502f243bc0f082c7096d004600183b9000210841b680d1287a00440d280571d9a00fa02bc00300220004a1e81a5077210841b680d11d9a000c0008421055601ac00f8011032605440a982328023004401f848b024a178c097403f80060ee4000842106da02340758bb90aba0aac03c836b09da136c09781e7162e30bc0f09137003212e42ab85150199004600183b9000210841b680d1287a122c09287db007e00444c38980807f000c000842107722ee41b6808d01d613b42ae84db02a2188c2484039952628dc0ca8a8a802f054c0a840118e52003c55040018002005c008805a805f378c00140118002005c85d801700020384001910b044a00bc001801104ee19ec000838d10820fe41888372805f005c96d8000802f000400b8e51002e000405380030002005c01c80c1007e03b400882770cf6177c28081250916015c05085f7126e172c6eb8841105200bc34d8773081601ca02bc2770cf6177c3ed80458bee00bc39440398006004400080f904ee0e3433a91531081005e001801104ee00040228017019e02f42ef867b044a17dc26e8dfc802f000c022801104ee255c05f8057002e063c00181a50bbe06741128ecd0ce203449a68f530eca1e1c1468c2c802f000c05f8957002201141128823024a09dc0748039002e137437a8765109220f4792867b25f9005e005807518162f7c00b4075950a053c543405780061c2c31640458006004413b80012216025c0c28075295e028c41183a1069225a45118a1f144e30d431d4011800201141c58011134e156a022c001008a015c72840ed873e28da060c39f147102861cf8a4080af01140088001014e099c280848b01da015c09640758142000202bc3a10bc50116008812f000201144af869f00ae0e845114057800600440978001008a0e34067805712be1a6411280c1017a03bc62481190eca01dc03a812b0de90306008812f00ae091c245809701820434535405780061cac316404580060044097895700ae4b0c232804480af000c008812f221603bc02b88491e49015e001801112ae442c245812f01ee015c077895f0d26089437a931701e6047c9e6848d24224d3207bc217051503ce008812f0eb603be8ba826c81db099c1cf934a81cb370400140a7873e05fa008c011014d03861cd81d0814f000485d838d014d037e3ad875d01a615842b380fd2351033e1d081bc8023000c0088001073e06140bf40bd87422882008c01102a102861d08a1a808b00049ec8a6514c2216c1bb8d828023122c00080bf1ca2049413385e3017e00047288023017a028481687db21d238bc35180cf002220f4022876d27410046a088685002228e2022c83d008a210206ccd9d0005033e00180011ca20e3409440bf830a000a056c7231b7102ae2e887c5101d02860018001030a140202fc2930425015e02b8b4100bd024e523871f1525020e0038841024e17fa02bc9811542015c531405f801e04ba02bc5111535014e5ef80de807b080c9094039891600e200bc017152900e653180cf0cf61dcc41e40178692014a000c0170002020c02b4017800209dc00b80830072208c01e4055971a000a01ec67504ae0ecc6518b1b14ea368c6424039802e020c01c800104ee19d40558fa703f6208c1d940178072017c0008277002e375c0419301091619d45ad82c3019e40b405f815d01b6080c056803d1a26208c0504017800617c4041805f0072369c980800104ee19d46eb8b5b0eca0fe4161805502ba1dc4049814901b21e94411817d1ab2005c1018d13014103666eb87711bc219d45348a3f15163b7471e902d0692013406c81c501ca14b2049c00323e208941db8c670125015601c805f000209dc6d38dd716b60b0c041930114d62a34514902d0692015455c873d012e15f42c0858d1481017e0418039000209dc0558dd72602000c28f848b04ee19d45ad83f90586017c067902d017e3784241815d0ee224642228203040e2454386813101c24fdc2f28695172103860ae813101c24e242ef85f713fa40d427240bf9536177c2fb83491ae22412055c003000209dc33a80830072375c5ad87650586194477e850f260240b4042877102ba080c05085e50d2a34845e780bf0cae133436f8158814315b42d5408583720ebc5534083800209dc04180a1015602140c740ab800610bc11040a18006020c01c819d0e1a05ec092800104ee122c05081a50ce23b340ae803f0692063c0e282870db203640c383ca8143000c041800104ee01ac04dd1870141020e00181250072000413b8083015603b46d3814901de1f540a180e90eca0c9425a809b0a9634cc3768587025503be0018277230e) (ReplayFast.packedGroup 6 0x3cc1f883ef02da4b02003c151002a001c005804500ae26745178abf15061b6c8f78fe92206018c03487b50e0237542ce850710421d22034c2930592066c41e883f0d1a07b2031c00b039e11641cc8069092d015e02b800b2602014c031406987f203440a340638016531a02bc97914f64bc436d8c59175a11b41a3404580160004008899707f20c440a3401582a2005400380450689013603c809301dd0116003800b00023bf400e83d1008a28bc5238a83152610cc0ed804d040a04e40688118808b0314005930100a6289c6a48a16803b01c4392806307b62ef407180fa802b05443be8143000e002c00083d3002a4c0400e8aa1144228e48e683d1271201d407b8fe717ae30dc2b9885924023f4445f8693095620641a6879f02060424a82830304d20aa4164863d11b600ec1018a8502be130c2b782d101ca04d200ec77d0286001c00580011a220044120810d003a4564034401d83b209440f940158efa050c00387db001600045418a35143a29d4688801100d629ca003c00b0002018400a87db0916011402c803926020f4c342807d107a210428f82c3000e291c55f8235003a2e2c99180f501061ed426281d70af21b62003c6851e961e9c391800109161f6c1e98c71238202ec149817d0336001a022c0150002122c3ed80170073002c980800107a619ec2ef89970e5220f45fd80dd0b0203d200ac15109160004030801500b2015c00593010fb601fc0228efd007201340059301001e1cec04e8abe80ff3bf403ec00100c2122c01c805900164c0403e8a47157e10cc026823523b600743e6873b1066401a03ec00100c2122c1e9922723823814149808b04ea23dc47a892900fa28fc6fb907b0db631640a0869302c613fc3b79492802b002c980807f002a2a8203fc77d1a22002c980800100c20284120810d002a01a2035c2352382046c02680b680d310cc033c205005e032200ac77d0002122c007801502a101660058a2f01ae289a02bc0691541014e0ed845f23d62ebc8e681a080a30284091847300fd01160078a468087000401ec22d005b11c4150812c804b1604023401182b6012c07992990459002e016803d00160604021805300220384012819d03a2082c09281fd008a05fc132813b193a1eac028818e808b04c4012800b008606942ef8053033a01ac0388137008a03f40c780ed01a207bc139841b0bf5014e005803d03021d94022817f008600440708025033a0744105812502760e8c0c787ad0f563274028cfef00a2069445087d105250116005800100d601c409b813102521bd407e81a509ba4c5c27680d101d617ec2b285df09c209f201ec82300160044012803d0339010e00880250016067413b803d83260a145b1402d804a369c09b80298e1a24ba010c03d1939002e0088025024a00a401080430cea002c0168dd700a62f7c42087710ece1dcc0228057024a17e40c68067040e24a446385cd0179015e0088a75152a1be41d14045946a28e40438a3a805b0084016404384ee00a40a84021805204c401080251fde052406f86751bae21043b283f90d6a04ac2898011004a375c33a884105862a9c53b89850352036c37c4029804a02d401180290cea00041e98dd700ae21042ef82c30bf217dc2fe8b7b031a160422d8106805301140118011004a09dc0218029270a02bc42c8c4908b64e02014c001008a09040868011004a09dc0218bbf0d2600a202bc02500222a6c03a8b62808b008c016c025000201ac09f8071026e04a41fc80fd107e21043b2823f0dea1d9c98b84ed282245bc0754025804a09dc01680450302179434a80b102fe01040f7820b0e2a1b6c11a8c070746063c3da87b71fde1c1445582a900b2142401d402d804a0104008827710a61f6c092804500ae19d45ef8729005a29d202bc02504ee00040208045002202c47f780b30db6007c33a8dd7003a21043b783f9028a19240aa8bcf147629dc4c2882700ad000e08b8002811f023c00141478bce000a0a2cc530005050e5bb8002827f0aac001413d89e2000a09bc42f0005001e00382128263442c001408d811a000a096d0ef000504ae8e7800282532ee400141278eae000a091c14d0005047e2a5800282330dbc001411396be000a088c7a5000503ae0758002821f2f54001410d9962000a083c0070b5104164e4800281fb33ac00140fba66a000a07cc3e9000503de28b800281eb001c27e40f39bea000a077cf5d000503b6784800280c3018400140e9912e000a071c0fb0005037e07c8002819b2ba400140c986e2000a060c36d000502f600380e2814f10a400140a58856000a050c4210005026e1b380028127089c0014091843e000a038c225000501be1db800280d70ef4001405f8772000a02bd1db16561ed416540459046009601280450006004c7f7809a808b00040588011004a05fc035818f0e3e017c0ec8193050a08cc42c879f01bd00960018057004a2a4c0588a47133a1f6c092813b155a0114394850a808b00944ce80571526004400080b101260e5c523813b155a08d4541805f00462a8413c91ef107a21041fc82c3008a2afc00e91db04b60b7c99182030dce0b2427f80c9036600ec1c0404583b2012c61880df035e190c3ac848c804b000c01280110fb607640229187033e01c468540458022049433a804480bf000c3be8bbd0856)) (q (ReplayFast.packedGroup 6 0xa942f28fef0332002a009c823001d004600780010006025c0d682770cf601c40378ca101cd003e000801105fe003c02e8003023a0022007c0010012004417f870f00ba003c1b486bd00020024007836900ba01841ba400f801e0542008c009000201743d48d0b0002002402e87a903fe004400781148023001c00180010626004a007c009000201743d4803d00020d2a004c00700020d82003c0030002001c13b86750082030c41e4007800200241e380071a4a0172005cc9702e10026002800300020174245800f000f0544000805d0012001c0088542800f000400483c70062001c0008009078e00c40a186d680130004004800b02a60052005c0010012002c00ac0c300270004001800d989206b2005c0010062017457380010efa02fc1eb805d0f3e1d6c2b080010062119402486fb00be0362004c001004605c4000805d0012005c1b480c3006631ec34980808013000405f83d7073a08d402e8cb30061001e000861900b9001600083ce8007074c000c0050002001c13b80030e1a1c54389819d02fe063c00e81a50ce2006a001c001000e09dc002800b001a00a40208009002603545f280028027003400280090016001c01482770e16004c8ac81468013001c00280290082000400580a1022611d4411887d025a002407f80c903aa1b0c43d400980160024000400d800e09dc0028071002a003425885df0cf6265c1fc8018801b00146d3800100c200340514015800e09dc00a867b0bbe0004030800b0069006e00382770bbe01c40128019963e032200ac001000e010400e800b00e20014385802f004a032407f83f113ea1f242e88037107a1d946b3880f0666514a003c0050002001c0c9870d0e2a06740bf80610286027a003c005002a00a403880070962369c342884118920fe43b280c9112a26ba00ac019000e00143ed801b003e035435380270bbe19ec01c803b0bf221040158415002900ee1aa800480730014385800b0002047c3be8c71015a03cc03d83d1024d009e00c80050036001c00f80390076000400280d5003e210441e83f90eca02b401380050e16002c00080d101fe17fc3248f8080770004002870b023e1df4025803f18e202b461881d900e601ec19c80d301ca2c740e14039800a1a1406a40358bf203445f28146805f22b40024025800a1c2c00080a7014a03c200dc007028601c400c80050e160d1400d884107f2032444a86f2803700640038685068900660038019000a000403080d5003e00a401c848b07a61a1402c8fbd108220f41618765015a006c0128bfa80370004050801b004f04ac06481010126514a00dc0010142002c07f801b0c9203a200dc0050e16034404d8034803300140008061003e00a4050870b005a047c120877d18e20434056807b024e01440b48019019a12840554007800a001c006801b1b4e028c014401b800a1c2c000801d003e13d4304801381c6009a006c0050e16002c0008111014a038c0a34007800a000403081ff003d00160058007037a02240024007800e002c00080050036016c0098277260200bc0a380d101fe261c1f88a2114ea2a644fa8fe91fb2018c2c98293001900be1fc804f0009004e002801b000e002c017803b002609da017c001003a00bc0798791027900be000800500160f440268277028e03e40718091005e192423e80ca805f09dc1f783f1054e032c04c81788037001c0028041104609dc0058013810a001413b800b00b6036c1248fd923a64c0411b88db0026072c031867503b605744424013801600041e98a230cea05ba003c01b0072001413b848b0026001c06d800100160f4c6eb867526021dcc42080f5008e06240c68a210266208c6e2401b80760004030800508ea04b400982c7005e044c0aa8277058a006a01dc823000900be23a8113014200bc04787cf10c206dc649402f8142043c79240138002001423a812d022602840058041104621f400980ff025603240828d7d03aa1b0c4384013800a21f4020800108ea04b4089800b001336b405084bd142a0cd40ea80c901c63922002c00b000a06f40c9820b0002033c0048263055a0a2c142846d00c205fc11a84ab0d8215cc10c87068013002c00281bd0012069406781930416000400981d1050a47346138bd700c621645d182a9059207bc3cf849302860c0c927817f1fce4d8c45f84ab10320d3401d81032a0a18ac2618d3a802700140048193000201841198013002d00260028193008602e402180050326002c000801d07a208cc000801d02fe08d40058493048234440868009040a00bc08c4043800a064c02182631a1600140008061032608cc000802d045a0542021c005000201840bf823504d60004030817f046a028400584930482344408680670011001600280390016016a01cc001001601847284015802a010c54c401581520036006819b2459001e01c8a9a800b001400a800700020f4c4ce92ff157e2b143a3883d107e2bf4a3a8e3723a20644147857500d900160038015270e00142268044800b51640028e40808b000400580a100c204b406682c703ce4e3a00ac007025e00540a840438cf6265c8cf80c717f5005600a800700861a645df4043891600540058064802b001c0008043177e1a4c02280531a0e0052029c5610f0e13048b7848d0aae0402022c00b145226440298a7c802b) (q (ReplayFast.packedGroup 3 0x208c00080050012000c3b88773054a09dc00583c7033233d430b80208027000c0008011035a4ee402a40118022000416c800e80230044000801304ee357c67a8cf9012a05c2009c0090002002c1eb83050216017420087a9079100460008765026201540b882ff001e09dc41182f10549003e000800902e6002e0018001000e002c189800f00020b62005c001001e09dc0088013054a002c67c82fe8017000413b800b054a0484003827700be0054050811308ea00b40468129009a0304065833b00ee12dc0f08178802b000400180310092375c00080050012000c3fb81ad0cf61dcc3b88b370dbe05645e7400b8002) (ReplayFast.packedGroup 2 0x2000c00280110019001600380090002001417f870f00160f1c3b2800f07ae0c140a4831b046a1844377400f800600043b28011035a01c437a84dd001e472413b40058002000c28f8011035a004c00782770cf620f4000800907ae042c0058305001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466176 : (runProg 6 (evenMask 217) (s2466176,get4 s2466176 0) p2466176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h48 h50 h51 h58 h61 h64 h110 h114 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u112 := (R u48 Z2435 48)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2900,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3998,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1485,Z2158⟩,⟨⟨(R u7 Z293 7),Z3303,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1008,Z4100,Z1008,Z1008⟩,(R Z1582 u91 91),Z2339⟩,⟨⟨Z472,Z3601,Z472,Z472⟩,(R u71 Z1152 71),Z1751,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z3917,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1343 27) u155 155),(R u6 Z1924 6),Z2782⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u123 (R u121 Z3028 121) 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z4021,Z882,Z882⟩,Z1508,(R u123 Z2206 123)⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,⟨Z1045,Z4122,Z1045,Z1045⟩,Z1618,(R u48 Z2389 48)⟩,⟨⟨(R Z525 u91 91),Z3661,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1187,Z1800,(R u114 Z2684 114)⟩,⟨⟨Z686,Z3939,Z686,Z686⟩,(R u27 Z1385 27),(R u7 Z1976 7),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z948 u91 91) u115 115),Z4044,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1528,(R Z2271 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3390,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4162,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,Z2427⟩,⟨⟨Z563,Z3756,Z563,Z563⟩,(R u57 (R u27 Z1220 27) 57),Z1846,Z2710⟩,⟨⟨(R u71 Z727 71),Z3958,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1417,(R u48 Z2016 48),Z2830⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u123 Z3242 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,Z4078,Z986,Z986⟩,(R u27 Z1545 27),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z440,Z3472,Z440,Z440⟩,(R u7 Z1116 7),Z1698,(R u57 Z2505 57)⟩,⟨⟨(R Z602 u5 5),Z3899,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1294 u58 58) u154 154),Z1886,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z771,Z3980,Z771,Z771⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2072 57),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2905,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z4008,Z847,Z847⟩,Z1490,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 Z297 7),(R Z3313 u112 112),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1017,Z4104,Z1017,Z1017⟩,(R Z1586 u91 91),(R u48 Z2343 48)⟩,⟨⟨(R u27 Z480 27),Z3608,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1158,(R u51 Z1760 51),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3921,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u70 Z1941 70),(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 Z3083 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z4028,Z892,Z892⟩,Z1512,(R Z2218 u105 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3359,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z4129,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1626,Z2394⟩,⟨⟨Z529,Z3670,Z529,Z529⟩,Z1193,(R (R Z1820 u44 44) u164 164),(R u114 Z2688 114)⟩,⟨⟨(R u7 Z695 7),Z3944,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1389,(R u71 Z1991 71),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4049,Z952,Z952⟩,Z1532,Z2276⟩,⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4166,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1649 1),(R u48 Z2437 48)⟩,⟨⟨Z574,Z3816,Z574,Z574⟩,(R u57 (R u27 Z1229 27) 57),Z1850,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z735,Z3962,Z735,Z735⟩,Z1421,(R u48 Z2025 48),Z2840⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3247,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z4085,Z992,Z992⟩,Z1550,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z448,Z3491,Z448,Z448⟩,(R u7 Z1124 7),Z1721,(R u114 Z2583 114)⟩,⟨⟨Z612,Z3903,Z612,Z612⟩,Z1312,Z1895,Z2756⟩,⟨⟨(R Z790 u112 112),Z3984,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1457,(R u57 Z2080 57),(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z870 u50 50),Z4012,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1494,Z2185⟩,⟨⟨(R u71 Z303 71),Z3317,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4111,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1595,Z2354⟩,⟨⟨(R u27 Z490 27),Z3632,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1170,Z1774,(R u51 Z2654 51)⟩,⟨⟨(R u6 Z653 6),Z3931,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1377 27),(R Z1952 u110 110),(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 Z3087 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),Z4032,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1517,Z2257⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z4136,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1631,Z2399⟩,⟨⟨Z539,Z3697,Z539,Z539⟩,Z1200,Z1828,Z2692⟩,⟨⟨(R u7 Z703 7),Z3948,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1393,(R u71 Z1999 71),Z2815⟩⟩,⟨⟨⟨Z163,(R (R Z3210 u110 110) u122 122),Z163,Z163⟩,⟨Z963,Z4053,Z963,Z963⟩,Z1536,Z2283⟩,⟨⟨Z421,Z3425,Z421,Z421⟩,(R u70 Z1097 70),(R u1 Z1656 1),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z578,Z3825,Z578,Z578⟩,(R u57 Z1235 57),Z1869,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u48 Z746 48),Z3972,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1426 u91 91),Z2043,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3261 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z997,Z4089,Z997,Z997⟩,Z1562,(R u48 Z2330 48)⟩,⟨⟨Z454,Z3521,Z454,Z454⟩,(R u7 Z1130 7),Z1730,(R u114 (R Z2590 u113 113) 114)⟩,⟨⟨Z619,Z3907,Z619,Z619⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1909 6),Z2767⟩,⟨⟨(R u1 Z802 1),Z3990,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1477 u89 89) u125 125),Z2117,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2927 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z875 114),Z4016,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1500,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),Z3321,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4118,Z1037,Z1037⟩,(R (R Z1612 u64 64) u160 160),(R u48 Z2385 48)⟩,⟨⟨Z504,Z3642,Z504,Z504⟩,Z1178,(R Z1796 u115 115),Z2664⟩,⟨⟨(R u70 Z670 70),Z3935,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1381 27),(R u7 Z1967 7),(R u114 Z2796 114)⟩⟩,⟨⟨⟨Z88,Z3158,Z88,Z88⟩,⟨(R u51 Z911 51),Z4037,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1522,Z2264⟩,⟨⟨(R u1 Z376 1),Z3384,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4158,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2420⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3749,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1210,Z1838,Z2703⟩,⟨⟨(R u71 Z717 71),Z3954,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R u71 Z2004 71),Z2820⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z189,Z189⟩,⟨(R Z976 u148 148),Z4060,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u27 Z1540 27),(R Z2298 u173 173)⟩,⟨⟨Z431,Z3445,Z431,Z431⟩,(R u70 Z1103 70),(R u65 Z1679 65),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z590,Z3895,Z590,Z590⟩,Z1286,Z1880,Z2742⟩,⟨⟨(R u48 Z755 48),Z3976,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1431,(R Z2062 u112 112),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3295,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z4093,Z1001,Z1001⟩,Z1570,Z2334⟩,⟨⟨Z463,Z3546,Z463,Z463⟩,(R u71 Z1144 71),Z1741,(R u51 Z2606 51)⟩,⟨⟨(R Z628 u69 69),Z3913,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1333 27),(R u6 Z1918 6),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z811 1),Z3994,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1481,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2902,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4005,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1486,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 Z294 7),Z3305,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1009,Z4101,Z1009,Z1009⟩,(R Z1583 u91 91),(R u48 Z2340 48)⟩,⟨⟨Z474,Z3602,Z474,Z474⟩,(R u71 Z1153 71),(R u51 Z1752 51),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z3918,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u6 Z1925 6),Z2783⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u123 (R u121 Z3037 121) 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z884 114),Z4022,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1509,(R u123 Z2213 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3352,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z4123,Z1048,Z1048⟩,Z1620,(R u48 Z2390 48)⟩,⟨⟨(R Z526 u91 91),Z3663,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1189,Z1803,(R u114 Z2685 114)⟩,⟨⟨(R u7 Z688 7),Z3940,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1386,(R u7 Z1977 7),Z2808⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z949 u91 91) u115 115),Z4045,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1529,(R Z2272 u112 112)⟩,⟨⟨(R u1 Z385 1),Z3412,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),Z4163,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,(R Z2430 u112 112)⟩,⟨⟨Z564,Z3757,Z564,Z564⟩,(R u57 Z1223 57),Z1847,Z2712⟩,⟨⟨(R u71 Z729 71),Z3959,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,(R u48 Z2019 48),Z2834⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3243 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z988,Z4079,Z988,Z988⟩,(R u27 Z1546 27),Z2317⟩,⟨⟨Z442,Z3475,Z442,Z442⟩,(R u7 Z1118 7),Z1704,(R u57 Z2506 57)⟩,⟨⟨(R Z604 u5 5),Z3900,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1295 u58 58) u154 154),Z1889,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z777,Z3981,Z777,Z777⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2074 57),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2906,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z850,Z4009,Z850,Z850⟩,Z1491,Z2170⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3314 u112 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4108,Z1019,Z1019⟩,Z1587,(R u48 Z2345 48)⟩,⟨⟨Z481,Z3610,Z481,Z481⟩,Z1163,(R u51 Z1763 51),Z2647⟩,⟨⟨(R u6 Z648 6),Z3922,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u70 Z1944 70),Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 Z3084 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z4029,Z898,Z898⟩,Z1513,Z2251⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z4130,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1627,Z2395⟩,⟨⟨Z532,Z3689,Z532,Z532⟩,Z1194,(R (R Z1823 u44 44) u164 164),(R u114 Z2689 114)⟩,⟨⟨(R u7 Z697 7),Z3945,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1390,(R u71 Z1993 71),(R u51 Z2812 51)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3207 u110 110) u122 122) u125 125),Z141,Z141⟩,⟨Z954,Z4050,Z954,Z954⟩,Z1533,Z2277⟩,⟨⟨(R u65 Z399 65),Z3420,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4167,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1650 1),(R u48 Z2439 48)⟩,⟨⟨Z575,Z3817,Z575,Z575⟩,(R u57 (R u27 Z1231 27) 57),Z1851,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z739,Z3969,Z739,Z739⟩,(R Z1423 u91 91),(R u48 Z2028 48),Z2841⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 Z3254 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z993,Z4086,Z993,Z993⟩,(R u27 Z1552 27),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z450,Z3495,Z450,Z450⟩,(R u7 Z1126 7),(R u114 Z1722 114),(R u114 Z2586 114)⟩,⟨⟨Z613,Z3904,Z613,Z613⟩,(R (R Z1317 u89 89) u122 122),(R Z1900 u69 69),Z2757⟩,⟨⟨Z792,Z3987,Z792,Z792⟩,Z1462,(R u57 Z2081 57),(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2910,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z871 u50 50),Z4013,(R Z871 u50 50),(R Z871 u50 50)⟩,Z1496,Z2188⟩,⟨⟨(R u71 Z308 71),Z3318,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z4112,Z1032,Z1032⟩,Z1601,Z2382⟩,⟨⟨(R u27 Z493 27),Z3633,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1172,Z1777,(R u51 Z2655 51)⟩,⟨⟨(R u70 Z661 70),Z3932,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1378 27),Z1958,(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 Z3088 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 Z905 51),Z4034,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1518,Z2258⟩,⟨⟨Z368,Z3378,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4137,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1632,Z2401⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3699,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1202,Z1833,Z2693⟩,⟨⟨(R u7 Z704 7),Z3951,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1394,(R u71 Z2000 71),(R u51 Z2817 51)⟩⟩,⟨⟨⟨Z164,Z3211,Z164,Z164⟩,⟨(R Z972 u148 148),Z4054,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1537,Z2287⟩,⟨⟨Z424,Z3427,Z424,Z424⟩,(R u70 Z1099 70),(R Z1661 u161 161),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z579,Z3854,Z579,Z579⟩,Z1269,(R Z1874 u5 5),Z2729⟩,⟨⟨(R u48 Z749 48),Z3973,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1428,Z2049,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3291,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z4090,Z998,Z998⟩,Z1563,(R u48 Z2331 48)⟩,⟨⟨Z457,Z3522,Z457,Z457⟩,(R Z1132 u151 151),(R u114 Z1731 114),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z622,Z3908,Z622,Z622⟩,(R Z1321 u122 122),(R u6 Z1912 6),Z2768⟩,⟨⟨(R u1 Z804 1),Z3991,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),Z2122,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2928 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z4018,Z876,Z876⟩,Z1502,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z4119,Z1039,Z1039⟩,(R (R Z1613 u64 64) u160 160),(R u48 Z2386 48)⟩,⟨⟨Z507,Z3644,Z507,Z507⟩,Z1181,(R Z1797 u115 115),Z2665⟩,⟨⟨(R u70 Z673 70),Z3936,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1382 27),(R u7 Z1968 7),(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3178,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4038,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1523,Z2265⟩,⟨⟨(R u1 Z377 1),Z3385,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4159,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,Z2421⟩,⟨⟨Z554,Z3750,Z554,Z554⟩,Z1212,Z1839,Z2704⟩,⟨⟨(R u71 Z721 71),Z3955,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1414,Z2005,Z2821⟩⟩,⟨⟨⟨Z190,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z190,Z190⟩,⟨(R Z977 u148 148),Z4061,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u27 Z1541 27),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z433,Z3446,Z433,Z433⟩,Z1105,(R (R Z1687 u105 105) u113 113),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z596,Z3896,Z596,Z596⟩,(R (R Z1291 u58 58) u154 154),Z1881,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u48 Z758 48),Z3977,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1434,(R Z2063 u112 112),Z2859⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3297,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z4097,Z1002,Z1002⟩,Z1575,Z2335⟩,⟨⟨Z466,Z3548,Z466,Z466⟩,(R u71 Z1146 71),Z1746,(R u51 Z2607 51)⟩,⟨⟨(R Z631 u69 69),Z3914,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1334 27),(R u6 Z1920 6),(R Z2779 u50 50)⟩,⟨⟨(R Z814 u145 145),Z3995,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1482,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2903,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z4006,Z845,Z845⟩,Z1487,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 Z295 7),Z3308,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1011,Z4102,Z1011,Z1011⟩,Z1584,(R u48 Z2341 48)⟩,⟨⟨(R u27 Z477 27),Z3603,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1155 71),(R u51 Z1754 51),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z642 6),Z3919,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u70 Z1935 70),(R u114 Z2784 114)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 (R (R Z3050 u91 91) u115 115) 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z886 114),Z4023,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1510,(R u123 Z2215 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3353,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1621,(R u48 Z2392 48)⟩,⟨⟨Z527,Z3665,Z527,Z527⟩,Z1190,Z1806,(R u114 Z2686 114)⟩,⟨⟨(R u7 Z691 7),Z3941,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1387,(R u7 Z1978 7),Z2809⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3199,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z950 u91 91) u115 115),Z4046,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1530,(R Z2274 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3413,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1079 u150 150),Z4164,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u1 Z1644 1),(R Z2432 u112 112)⟩,⟨⟨Z566,Z3810,Z566,Z566⟩,(R u57 Z1225 57),Z1848,Z2713⟩,⟨⟨(R u71 Z730 71),Z3960,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1419,(R u48 Z2022 48),Z2835⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u123 Z3244 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z989,Z4080,Z989,Z989⟩,(R u27 Z1547 27),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z443,Z3488,Z443,Z443⟩,(R u7 Z1120 7),(R Z1716 u50 50),(R u114 Z2579 114)⟩,⟨⟨Z609,Z3901,Z609,Z609⟩,Z1306,Z1890,Z2753⟩,⟨⟨(R Z787 u112 112),Z3982,(R Z787 u112 112),(R Z787 u112 112)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2076 57),Z2871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2907,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z4010,Z856,Z856⟩,Z1492,Z2181⟩,⟨⟨(R u71 Z301 71),(R Z3315 u112 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z4109,Z1022,Z1022⟩,Z1589,Z2346⟩,⟨⟨(R u27 Z484 27),Z3611,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1165,Z1768,(R u51 Z2652 51)⟩,⟨⟨(R u6 Z650 6),Z3929,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u70 Z1947 70),Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 Z3085 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),Z4030,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1514,Z2252⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z4131,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1628,Z2396⟩,⟨⟨Z533,Z3690,Z533,Z533⟩,Z1196,(R (R Z1824 u44 44) u164 164),Z2690⟩,⟨⟨(R u7 Z700 7),Z3946,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1391,(R u71 Z1994 71),(R u51 Z2813 51)⟩⟩,⟨⟨⟨Z161,(R (R Z3208 u110 110) u125 125),Z161,Z161⟩,⟨Z957,Z4051,Z957,Z957⟩,Z1534,Z2278⟩,⟨⟨(R u65 Z405 65),Z3422,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1093 70),(R u1 Z1653 1),(R u48 Z2444 48)⟩,⟨⟨Z576,Z3821,Z576,Z576⟩,(R u57 (R u27 Z1232 27) 57),Z1852,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u48 Z743 48),Z3970,(R u48 Z743 48),(R u48 Z743 48)⟩,(R Z1424 u91 91),Z2034,Z2846⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 Z3255 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,Z4087,Z995,Z995⟩,(R u27 Z1553 27),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z451,Z3517,Z451,Z451⟩,(R u7 Z1127 7),(R u114 Z1725 114),(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z616,Z3905,Z616,Z616⟩,(R (R Z1318 u89 89) u122 122),(R Z1901 u69 69),Z2761⟩,⟨⟨(R u1 Z795 1),Z3988,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,(R u57 Z2083 57),(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2911,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z4014,Z872,Z872⟩,Z1497,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z309 71),Z3319,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z4113,Z1034,Z1034⟩,(R (R Z1609 u64 64) u160 160),(R u48 Z2383 48)⟩,⟨⟨Z496,Z3635,Z496,Z496⟩,Z1174,Z1783,(R u51 Z2656 51)⟩,⟨⟨(R u70 Z664 70),Z3933,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1379 27),(R u7 Z1962 7),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3096,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4035,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1519,Z2259⟩,⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4138,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1633,Z2408⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3701,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1204,Z1836,(R Z2698 u115 115)⟩,⟨⟨(R u7 Z706 7),Z3952,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,(R u71 Z2002 71),(R u51 Z2818 51)⟩⟩,⟨⟨⟨Z187,Z3231,Z187,Z187⟩,⟨(R Z973 u148 148),Z4058,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1538,Z2289⟩,⟨⟨Z425,Z3441,Z425,Z425⟩,(R u70 Z1100 70),(R u65 Z1670 65),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,Z1275,(R Z1875 u5 5),Z2730⟩,⟨⟨Z751,Z3974,Z751,Z751⟩,Z1429,(R Z2059 u112 112),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3292,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4091,Z999,Z999⟩,Z1564,(R u48 Z2332 48)⟩,⟨⟨Z459,Z3524,Z459,Z459⟩,(R u71 Z1139 71),(R u114 Z1733 114),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z625,Z3911,Z625,Z625⟩,(R u27 Z1327 27),(R u6 Z1914 6),(R Z2775 u50 50)⟩,⟨⟨(R u1 Z806 1),Z3992,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1479 u89 89) u125 125),Z2124,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z878 114),Z4019,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1505,(R u123 Z2202 123)⟩,⟨⟨(R u71 Z313 71),Z3327,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z4120,Z1041,Z1041⟩,Z1614,(R u48 Z2387 48)⟩,⟨⟨Z513,Z3645,Z513,Z513⟩,Z1184,(R Z1798 u115 115),Z2666⟩,⟨⟨(R u70 Z676 70),Z3937,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1383 27),(R u7 Z1971 7),Z2803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4039,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1525,Z2269⟩,⟨⟨(R u1 Z379 1),Z3386,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4160,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,Z2422⟩,⟨⟨Z558,Z3752,Z558,Z558⟩,Z1213,Z1841,Z2706⟩,⟨⟨(R u71 Z723 71),Z3956,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1415,Z2011,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z981,Z4062,Z981,Z981⟩,Z1543,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z434,Z3469,Z434,Z434⟩,Z1110,Z1693,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z599,Z3897,Z599,Z599⟩,(R (R Z1292 u58 58) u154 154),Z1883,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z760,Z3978,Z760,Z760⟩,Z1440,(R u57 Z2067 57),Z2860⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3299,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z4098,Z1003,Z1003⟩,Z1576,Z2336⟩,⟨⟨Z468,Z3550,Z468,Z468⟩,(R u71 Z1148 71),Z1748,(R u51 Z2610 51)⟩,⟨⟨Z633,Z3915,Z633,Z633⟩,(R u27 Z1336 27),(R u6 Z1921 6),(R u114 Z2780 114)⟩,⟨⟨(R u65 Z821 65),Z3996,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1483,(R (R Z2142 u58 58) u170 170),Z2898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2904,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z846,Z4007,Z846,Z846⟩,Z1488,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 Z296 7),(R Z3311 u112 112),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z4103,Z1013,Z1013⟩,(R Z1585 u91 91),(R u48 Z2342 48)⟩,⟨⟨Z478,Z3606,Z478,Z478⟩,(R u71 Z1156 71),(R u51 Z1758 51),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z3920,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u70 Z1938 70),(R u114 Z2785 114)⟩⟩,⟨⟨⟨Z35,Z3052,Z35,Z35⟩,⟨(R u114 Z889 114),Z4027,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1511,(R u123 Z2216 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3355,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4128,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1622,Z2393⟩,⟨⟨Z528,Z3666,Z528,Z528⟩,Z1191,Z1812,(R u114 Z2687 114)⟩,⟨⟨(R u7 Z694 7),Z3942,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1388,(R u71 Z1988 71),Z2810⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4047,Z951,Z951⟩,Z1531,(R Z2275 u112 112)⟩,⟨⟨(R Z391 u137 137),Z3415,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1086 70),Z4165,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),(R Z2433 u112 112)⟩,⟨⟨Z569,Z3811,Z569,Z569⟩,(R u57 Z1226 57),Z1849,Z2719⟩,⟨⟨(R u71 Z732 71),Z3961,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1420,Z2023,Z2836⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3245,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z4081,Z990,Z990⟩,Z1549,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z446,Z3489,Z446,Z446⟩,(R u7 Z1122 7),(R Z1718 u50 50),(R u114 Z2580 114)⟩,⟨⟨Z610,Z3902,Z610,Z610⟩,Z1309,Z1892,Z2755⟩,⟨⟨(R Z789 u112 112),Z3983,(R Z789 u112 112),(R Z789 u112 112)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2078 57),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2908,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z868 u50 50),Z4011,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1493,Z2183⟩,⟨⟨(R u71 Z302 71),(R Z3316 u112 112),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4110,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1590,Z2348⟩,⟨⟨(R u27 Z486 27),Z3613,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1168,Z1773,(R u51 Z2653 51)⟩,⟨⟨(R u6 Z651 6),Z3930,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1376 27),(R u70 Z1950 70),(R u114 Z2790 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 Z3086 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z902 51),Z4031,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1516,Z2253⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4135,Z1057,Z1057⟩,Z1629,Z2398⟩,⟨⟨Z538,Z3696,Z538,Z538⟩,Z1198,(R (R Z1825 u44 44) u164 164),Z2691⟩,⟨⟨(R u7 Z701 7),Z3947,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1392,(R u71 Z1997 71),Z2814⟩⟩,⟨⟨⟨Z162,(R (R (R Z3209 u110 110) u122 122) u125 125),Z162,Z162⟩,⟨Z958,Z4052,Z958,Z958⟩,(R u27 Z1535 27),Z2281⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3424,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1095 70),(R u1 Z1655 1),(R u48 Z2450 48)⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,(R u57 Z1234 57),Z1860,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z745,Z3971,Z745,Z745⟩,(R Z1425 u91 91),Z2040,Z2847⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u123 Z3256 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z996,Z4088,Z996,Z996⟩,Z1558,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z453,Z3519,Z453,Z453⟩,(R u7 Z1129 7),(R u114 Z1727 114),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z618,Z3906,Z618,Z618⟩,(R (R Z1319 u89 89) u122 122),Z1905,Z2762⟩,⟨⟨(R u1 Z798 1),Z3989,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1476 u89 89) u125 125),Z2086,(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2926 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z4015,Z873,Z873⟩,Z1499,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z310 71),Z3320,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z4114,Z1035,Z1035⟩,(R (R Z1610 u64 64) u160 160),(R u48 Z2384 48)⟩,⟨⟨Z501,Z3641,Z501,Z501⟩,Z1176,(R Z1795 u115 115),(R u51 Z2657 51)⟩,⟨⟨(R u70 Z667 70),Z3934,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1380 27),(R u7 Z1965 7),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z909 27),Z4036,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1520,Z2263⟩,⟨⟨(R u1 Z373 1),Z3382,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4139,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2419⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3706,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1207,Z1837,Z2700⟩,⟨⟨(R u71 Z714 71),Z3953,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R u71 Z2003 71),(R u51 Z2819 51)⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z188,Z188⟩,⟨(R Z975 u148 148),Z4059,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u27 Z1539 27),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z428,Z3443,Z428,Z428⟩,(R u70 Z1102 70),(R u65 Z1673 65),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z583,Z3868,Z583,Z583⟩,Z1281,Z1879,Z2736⟩,⟨⟨(R u48 Z752 48),Z3975,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1430,(R Z2061 u112 112),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3294,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z4092,Z1000,Z1000⟩,Z1569,(R u48 Z2333 48)⟩,⟨⟨Z460,Z3545,Z460,Z460⟩,(R u71 Z1142 71),(R u114 Z1736 114),(R u51 Z2601 51)⟩,⟨⟨(R Z627 u69 69),Z3912,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1328 27),(R u6 Z1915 6),(R Z2776 u50 50)⟩,⟨⟨(R u1 Z808 1),Z3993,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 (R u121 Z3026 121) 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z880 114),Z4020,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1506,(R u123 Z2204 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3328,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z4121,Z1043,Z1043⟩,Z1617,(R u48 Z2388 48)⟩,⟨⟨(R Z521 u91 91),Z3651,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1186,Z1799,Z2667⟩,⟨⟨(R Z682 u110 110),Z3938,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u27 Z1384 27),(R u7 Z1973 7),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z4043,Z925,Z925⟩,Z1526,(R Z2270 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3388,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z4161,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,Z2424⟩,⟨⟨Z562,Z3754,Z562,Z562⟩,Z1215,Z1842,Z2707⟩,⟨⟨(R u71 Z726 71),Z3957,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1416,(R u48 Z2013 48),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,Z4077,Z984,Z984⟩,Z1544,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z437,Z3470,Z437,Z437⟩,(R u7 Z1113 7),Z1695,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z601 u5 5),Z3898,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1293 u58 58) u154 154),Z1884,(R Z2750 u125 125)⟩,⟨⟨Z768,Z3979,Z768,Z768⟩,(R Z1449 u157 157),(R u57 Z2070 57),Z2862⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3301,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z4099,Z1004,Z1004⟩,(R Z1581 u91 91),Z2337⟩,⟨⟨Z469,Z3598,Z469,Z469⟩,(R u71 Z1150 71),(R u51 Z1749 51),(R u51 Z2613 51)⟩,⟨⟨(R u6 Z635 6),Z3916,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1339 27),(R u6 Z1923 6),Z2781⟩,⟨⟨(R u65 Z824 65),Z3997,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1484,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466176 ok2466176)
