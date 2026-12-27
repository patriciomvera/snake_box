import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2205238 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 203416228479026) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 3375485) (lf 125906229469349) (lf 125906229469349)) (lf 516143) (lf 14967087323)) (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 12482723847) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 6913024035)) (node (node (lf 47832447000599) (lf 3178801) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026328720) (lf 16643981336) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 120410282221763) (lf 108807751488355205487591464)) (node (node (lf 8117414157133615939732) (lf 3490135) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119913) (lf 138552693194836) (lf 66524279119913) (lf 66524279119913)) (lf 6107603027) (lf 139104127639781))) (node (node (node (lf 1597603) (lf 1925307) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 1089543) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228259873) (lf 68725718556749)) (node (node (lf 270353) (lf 3326223) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 16107044871) (lf 4094009381) (lf 4094009381)) (lf 127008023060679) (lf 128108474179749)) (node (node (lf 13745439023113) (lf 3359035) (lf 13745439023113) (lf 13745439023113)) (node (lf 29140480991253) (lf 102266661453876) (lf 29140480991253) (lf 29140480991253)) (lf 6241755205) (lf 128108474212521)) (node (node (lf 14966579355) (lf 3375461) (lf 14966579355) (lf 14966579355)) (node (lf 34638710399003) (lf 131956697071716) (lf 34638710399003) (lf 34638710399003)) (lf 121510599237829) (lf 62129856929839))) (node (node (node (lf 1122439) (lf 16980484285) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 13422362629) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97322144410151951708749891) (lf 6376087583)) (node (node (lf 5570256915) (lf 3490073) (lf 5570256915) (lf 5570256915)) (node (lf 3288719399) (lf 13422362641) (lf 3288719399) (lf 3288719399)) (lf 57729796874249) (lf 13208364209366475784230)) (node (node (lf 10404368998033204142098) (lf 3195205) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (lf 6376005711) (lf 13355938164705535475786)) (node (node (lf 2617548835) (lf 3457387) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 1540278906820018198) (lf 131407411994831))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 16643981317) (lf 101716168335525) (lf 101716168335525)) (lf 97926681079912863791333380) (lf 122610177917086)) (node (node (lf 83418980732527781374738436) (lf 3211559) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 16643981329) (lf 16040452263) (lf 16040452263)) (lf 119310502109321) (lf 62129454243913)) (node (node (lf 4093878299) (lf 3244363) (lf 4093878299) (lf 4093878299)) (node (lf 104465886920854) (lf 116561655005256) (lf 104465886920854) (lf 104465886920854)) (lf 16040845519) (lf 68726792478797)) (node (node (lf 55528088969251) (lf 3359091) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 119311374647496) (lf 13577312605488510795824)))) (node (node (node (node (lf 286739) (lf 25233924152) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 3473789) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341791) (lf 6241869901)) (node (node (lf 1302673) (lf 3326217) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 14227767303) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 1876069)) (node (node (lf 84022336846697872777953286) (lf 3375413) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 102265856147496) (lf 3557187619) (lf 3557187619)) (lf 1053955576194228418) (lf 128108608659625)) (node (node (lf 4228128799) (lf 3440987) (lf 4228128799) (lf 4228128799)) (node (lf 8120639513) (lf 128657222615126) (lf 8120639513) (lf 8120639513)) (lf 6107619411) (lf 132507057823949))) (node (node (node (lf 172037) (lf 68726792364093) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 1089553) (lf 100616656707747) (lf 100616656707747)) (lf 1441185969646010416) (lf 139103053766869)) (node (node (lf 1319057) (lf 3195157) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 16912449543) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 127558718357668)) (node (node (lf 84626873552489231146975240) (lf 3522875) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11363464596172608782356) (lf 119858847760436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13758980293) (lf 136904835670185)) (node (node (lf 8191210140627843104918) (lf 3506533) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455804051482) (lf 131956831289446) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 120960776315076) (lf 7584211023))) (node (node (node (lf 40134926082057) (lf 25636487230) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 14362001413) (lf 57728185999399) (lf 57728185999399)) (lf 111063963566275) (lf 778319)) (node (node (lf 10403111059) (lf 3244315) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 14362001425) (lf 4228243499) (lf 4228243499)) (lf 12101532530700077023240) (lf 131407143297191)) (node (node (lf 120407194837147) (lf 3162439) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835947542) (lf 136351656640566) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449731147) (lf 13355938164155175485482)) (node (node (lf 2886000675) (lf 3342701) (lf 2886000675) (lf 2886000675)) (lf 4094074925) (lf 122610110881943) (lf 1080995317913600174))) (node (node (node (lf 1286277) (lf 3252619) (lf 1286277) (lf 1286277)) (node (lf 101716168335497) (lf 139271) (lf 101716168335497) (lf 101716168335497)) (lf 125907571876035) (lf 6376005665)) (node (node (lf 117108525670547) (lf 3408169) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941189365801) (lf 11274616856) (lf 26941189365801) (lf 26941189365801)) (lf 8560262138234951729288) (lf 57731273269289)) (node (node (lf 6241394717) (lf 3260753) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813337) (lf 126457259802696) (lf 31339772813337) (lf 31339772813337)) (lf 5436465225) (lf 62129722662957)) (node (node (lf 55528894308389) (lf 3506547) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429913260) (lf 1794139) (lf 132507192107217)))) (node (node (node (node (lf 1204357) (lf 16712016057) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 3383707) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 68725718605909)) (node (node (lf 1433735) (lf 3260685) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 59930430971941)) (node (node (lf 118208171532435) (lf 3506485) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405331) (lf 119858042454056) (lf 3691405331) (lf 3691405331)) (lf 1679437) (lf 136904835915977)) (node (node (lf 6375596059) (lf 3375457) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297257) (lf 125358956118106) (lf 136901614297257) (lf 136901614297257)) (lf 6107586579) (lf 139104127590605))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 11274616837) (lf 127005875314855) (lf 127005875314855)) (lf 1441184869865881632) (lf 1135028616763703500)) (node (node (lf 1543675923) (lf 3162391) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 11274616849) (lf 12685025453) (lf 12685025453)) (lf 1646665) (lf 61029942616135)) (node (node (lf 10330428900450345582600) (lf 3408193) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916265447589) (lf 131953475846196) (lf 103916265447589) (lf 103916265447589)) (lf 15906513101) (lf 61030211084363)) (node (node (lf 270367) (lf 3424615) (lf 270367) (lf 270367)) (node (lf 12819341499) (lf 136355146301546) (lf 12819341499) (lf 12819341499)) (lf 990910679573102740) (lf 7449960527))) (node (node (node (lf 756683911430455428) (lf 210014103650366) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128457) (lf 15301640197) (lf 57727649128457) (lf 57727649128457)) (lf 46734412128323) (lf 6376087631)) (node (node (lf 46730922074131) (lf 3522847) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 15301640209) (lf 7449600047) (lf 7449600047)) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 3375433) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091751) (lf 117660227125306) (lf 105015777091751) (lf 105015777091751)) (lf 14027448519) (lf 1941613)) (node (node (lf 87650737709102135901454371) (lf 3342703) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8389107741) (lf 122060287959190) (lf 62129856946281))) (node (node (node (lf 1679517) (lf 3318163) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 196615) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840344261) (lf 193520355377184)) (node (node (lf 954848892909928580) (lf 3522857) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3288703017) (lf 13422362648) (lf 3288703017) (lf 3288703017)) (lf 50033081294923) (lf 66527500738633)) (node (node (lf 85837127663781805736280084) (lf 3424597) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8120639543) (lf 138551887888456) (lf 8120639543) (lf 8120639543)) (lf 7583965261) (lf 68726792429613)) (node (node (lf 95119098552483) (lf 3408249) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 51133398212635) (lf 132507191877809)))) (node (node (node (node (lf 1335431) (lf 2072811) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 3506559) (lf 56628540153895) (lf 56628540153895)) (lf 105015575691422) (lf 8389369941)) (node (node (lf 1695919) (lf 3211535) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 15435874311) (lf 7315234859) (lf 7315234859)) (lf 118210990497987) (lf 13134568226422340206628)) (node (node (lf 963857191810515078) (lf 3424567) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1482805) (lf 131952670539816) (lf 1482805) (lf 1482805)) (lf 7315497035) (lf 132506789388489)) (node (node (lf 86441664369572614550798358) (lf 3490145) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136351858475176) (lf 136354072559706) (lf 136351858475176) (lf 136351858475176)) (lf 1531274456545771588) (lf 1957999))) (node (node (node (lf 73735) (lf 2072797) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 12214255621) (lf 127005875364007) (lf 127005875364007)) (lf 6644342851) (lf 1826911)) (node (node (lf 1812127763) (lf 3375385) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 12214255633) (lf 15906349229) (lf 15906349229)) (lf 57729796874311) (lf 13208364209916567371846)) (node (node (lf 50031738724379) (lf 3522881) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366442524836) (lf 109963377180726) (lf 103366442524836) (lf 103366442524836)) (lf 8707854109071898132676) (lf 59930564976683)) (node (node (lf 270361) (lf 3178857) (lf 270361) (lf 270361)) (node (lf 4094124077) (lf 138555109113976) (lf 4094124077) (lf 4094124077)) (lf 47834326425623) (lf 110620845065368920025317422))) (node (node (node (lf 630801) (lf 2064632) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 15704342533) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530505183301) (lf 122610245099727)) (node (node (lf 46731190542357) (lf 3195173) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 15704342545) (lf 11745452199) (lf 11745452199)) (lf 119310502125705) (lf 66527500755045)) (node (node (lf 981886983818403986) (lf 3490121) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104465954168998) (lf 128655343566906) (lf 104465954168998) (lf 104465954168998)) (lf 14966972619) (lf 62129722712109)) (node (node (lf 93469629776035) (lf 3457393) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665325) (lf 119311441764553) (lf 62129454063665))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (node (lf 32438747504683) (lf 12080021511) (lf 32438747504683) (lf 32438747504683)) (lf 8412634141899923931268) (lf 6778806339)) (node (node (lf 30238247673875) (lf 3260715) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494582086001678942224) (lf 15301640216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12175256455500821782594) (lf 66528037642281)) (node (node (lf 12684894365) (lf 3359063) (lf 12684894365) (lf 12684894365)) (node (lf 3825639465) (lf 126458065109076) (lf 3825639465) (lf 3825639465)) (lf 132505178579145) (lf 132507057873125)) (node (node (lf 125905692565667) (lf 3506553) (lf 125905692565667) (lf 125905692565667)) (lf 516155) (lf 12765570287955625000986) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 155655) (lf 2039929) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 3391869) (lf 125906229502117) (lf 125906229502117)) (lf 516127) (lf 999920078253801626)) (node (node (lf 647199) (lf 3178761) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 12483354682) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 47833655337027) (lf 7181459523)) (node (node (lf 47830836371475) (lf 3211569) (lf 47830836371475) (lf 47830836371475)) (node (lf 1080961228892078224) (lf 16912449560) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 129206375243971) (lf 132506789404901)) (node (node (lf 1302559) (lf 3539287) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 119861129461846) (lf 66524279119897) (lf 66524279119897)) (lf 5704933443) (lf 130307900350669))) (node (node (node (lf 873787397950718084) (lf 1794235) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 1106053) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4094107697) (lf 68725718556701)) (node (node (lf 401425) (lf 3424531) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 16107233392) (lf 7315234853) (lf 7315234853)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 31337759301653) (lf 3391803) (lf 31337759301653) (lf 31337759301653)) (node (lf 33538930286613) (lf 109963242962996) (lf 33538930286613) (lf 33538930286613)) (lf 7315497029) (lf 136905372803273)) (node (node (lf 12819095703) (lf 3391845) (lf 12819095703) (lf 12819095703)) (node (lf 33539064487979) (lf 136354743648356) (lf 33539064487979) (lf 33539064487979)) (lf 121510599237781) (lf 7584211047))) (node (node (node (lf 1237127) (lf 16980353213) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 13422862408) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 6376054863)) (node (node (lf 82814444134824463330082835) (lf 3522841) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228259887) (lf 13422960712) (lf 4228259887) (lf 4228259887)) (lf 12101532530700077023300) (lf 131407277777095)) (node (node (lf 10404369013426501156891) (lf 3227973) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 34638307680295) (lf 126456051843126) (lf 34638307680295) (lf 34638307680295)) (lf 7449747535) (lf 13355938164705535475754)) (node (node (lf 2885984291) (lf 3539307) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 1540282755446259734) (lf 131407411994799))) (node (node (node (lf 1286289) (lf 3195139) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 16644087928) (lf 92919941079177) (lf 92919941079177)) (lf 97926681115943859833552900) (lf 122609909481630)) (node (node (lf 83418980840616371454885892) (lf 3227943) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040583343) (lf 16644186232) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769540) (lf 62129454243881)) (node (node (lf 6241361947) (lf 3342667) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 117661166649416) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 68726792478765)) (node (node (lf 55528894275619) (lf 3391859) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 136354006221012) (lf 13577312605488242360368)))) (node (node (node (node (lf 548883) (lf 206716307046456) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 3506557) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228309039) (lf 8389369947)) (node (node (lf 1433745) (lf 3178765) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 14228185172) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687899719) (lf 59930430972003)) (node (node (lf 84023517438318590189256710) (lf 3391797) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 109962437656616) (lf 3557187603) (lf 3557187603)) (lf 1053962173398221003) (lf 136905372803303)) (node (node (lf 6375612447) (lf 3490139) (lf 6375612447) (lf 6375612447)) (node (lf 66524279021593) (lf 131955757547606) (lf 66524279021593) (lf 66524279021593)) (lf 5839151171) (lf 132507057823917))) (node (node (node (lf 303109) (lf 208915598770268) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 1187973) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969646010400) (lf 121510733455517)) (node (node (lf 1450129) (lf 3227925) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 16912539772) (lf 11611234469) (lf 11611234469)) (lf 7896134315035445444742) (lf 129757741613220)) (node (node (lf 10330428900450345598996) (lf 3277117) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363446580124630417428) (lf 125356405981236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480331) (lf 9150666052579048063144)) (node (node (lf 1318945) (lf 3539301) (lf 1318945) (lf 1318945)) (node (lf 11584834534455803985946) (lf 136354877866086) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 120960776315028) (lf 7584210991))) (node (node (node (lf 79790579942186610048679940) (lf 25636356158) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 14362386518) (lf 26940786647049) (lf 26940786647049)) (lf 1613893) (lf 778271)) (node (node (lf 84672462880915) (lf 3277083) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468971) (lf 14362484822) (lf 7449468971) (lf 7449468971)) (lf 12101532530700077006856) (lf 130857454854342)) (node (node (lf 102814874558611) (lf 3211591) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437233557518980268054) (lf 138550679928886) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6375989319) (lf 16040960235)) (node (node (lf 3422871587) (lf 3211631) (lf 3422871587) (lf 3422871587)) (lf 4094074909) (lf 119311441649815) (lf 1080995317645164718))) (node (node (node (lf 1417349) (lf 3260675) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 1187847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 193520355475536)) (node (node (lf 117110136283283) (lf 3424553) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719401) (lf 12080021528) (lf 3288719401) (lf 3288719401)) (lf 8560262142083443769480) (lf 66528037642341)) (node (node (lf 4093878293) (lf 3342673) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136309) (lf 128656283091016) (lf 66524279136309) (lf 66524279136309)) (lf 7583965263) (lf 68727060930637)) (node (node (lf 55528894341157) (lf 3539315) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022429913244) (lf 52233044189259) (lf 16175194345)))) (node (node (node (node (lf 1335429) (lf 16711884985) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 3408255) (lf 56627600613411) (lf 56627600613411)) (lf 105015844192430) (lf 51133398294557)) (node (node (lf 1695879) (lf 3293453) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 14630838362) (lf 3288703019) (lf 3288703019)) (lf 98530627489893313900199942) (lf 57731139018789)) (node (node (lf 118209782145171) (lf 3522869) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840803) (lf 125355600674856) (lf 3959840803) (lf 3959840803)) (lf 5436448843) (lf 136904835915945)) (node (node (lf 4228112407) (lf 3408225) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280873) (lf 126458467762266) (lf 136901614280873) (lf 136901614280873)) (lf 1744981) (lf 139104127590573))) (node (node (node (lf 1351813) (lf 1711436585126035516) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 11275378728) (lf 100617059360931) (lf 100617059360931)) (lf 1597507) (lf 1135028616763703452)) (node (node (lf 1812111379) (lf 3211543) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 11275477032) (lf 15906250925) (lf 15906250925)) (lf 44535120453701) (lf 57731273252903)) (node (node (lf 1269787) (lf 3440961) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 136351522422836) (lf 101716973625493) (lf 101716973625493)) (lf 14832738501) (lf 61030211084331)) (node (node (lf 2214830105) (lf 3457383) (lf 2214830105) (lf 2214830105)) (node (lf 855787295844155546) (lf 138554169589866) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 7449960495))) (node (node (node (lf 900799099506311300) (lf 16980582641) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 89462576903014139050622984) (lf 15301910628) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530505150531) (lf 6376087583)) (node (node (lf 46731190509587) (lf 3424547) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702695) (lf 15302008932) (lf 11879702695) (lf 11879702695)) (lf 110514274869385) (lf 130857387475110)) (node (node (lf 837756402579759250) (lf 3408201) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091735) (lf 119859250413626) (lf 105015777091735) (lf 105015777091735)) (lf 14966989007) (lf 62129722712165)) (node (node (lf 11208532131) (lf 3375473) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 118761685827734) (lf 62129856946257))) (node (node (node (lf 1679533) (lf 3326211) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 1105944) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377215173) (lf 193520221159456)) (node (node (lf 954862087519248516) (lf 3162411) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 62125695672361) (lf 14227767320) (lf 62125695672361) (lf 62125695672361)) (lf 58829979623499) (lf 66527500738601)) (node (node (lf 10537361557) (lf 3473749) (lf 10537361557) (lf 10537361557)) (node (lf 31339772715033) (lf 117661971955796) (lf 31339772715033) (lf 31339772715033)) (lf 7583965257) (lf 110016382146554406048989228)) (node (node (lf 99517145063587) (lf 3424633) (lf 99517145063587) (lf 99517145063587)) (lf 4228341815) (lf 52232909905995) (lf 16175177961)))) (node (node (node (node (lf 1597575) (lf 2072795) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 3539327) (lf 56628003266595) (lf 56628003266595)) (lf 4228358193) (lf 6241820701)) (node (node (lf 927837191354318982) (lf 3244303) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 15436144742) (lf 3288703013) (lf 3288703013)) (lf 127007083520195) (lf 13134550210374361710628)) (node (node (lf 963870385950048390) (lf 3473719) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339638579237) (lf 136350717116456) (lf 31339638579237) (lf 31339638579237)) (lf 5436448837) (lf 132506789388457)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (node (lf 136351858458792) (lf 138553095848026) (lf 136351858458792) (lf 136351858458792)) (lf 1531274456545771540) (lf 62129856929895))) (node (node (node (lf 188423) (lf 2072765) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 12214902838) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033746499) (lf 6376087639)) (node (node (lf 3422740499) (lf 3408153) (lf 3422740499) (lf 3422740499)) (node (lf 8707709976289488486564) (lf 12215001142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453641) (lf 13208364209916567371814)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442524820) (lf 116560447045686) (lf 103366442524820) (lf 103366442524820)) (lf 1695823) (lf 61030076801099)) (node (node (lf 10805821584) (lf 3359083) (lf 10805821584) (lf 10805821584)) (lf 4094124061) (lf 1540282755446358086) (lf 132507192090855))) (node (node (node (lf 368669) (lf 2064624) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 15704563818) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 46732801155093) (lf 3227941) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 15704662122) (lf 12819226795) (lf 12819226795)) (lf 128107132035269) (lf 57731273498697)) (node (node (lf 1286173) (lf 3539273) (lf 1286173) (lf 1286173)) (node (lf 104465954168982) (lf 131953878499386) (lf 104465954168982) (lf 104465954168982)) (lf 16040714443) (lf 68726792478821)) (node (node (lf 1351717) (lf 3482023) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 136903762043093) (lf 13577312605488510992464))) (node (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (node (lf 58826892337187) (lf 12080701492) (lf 58826892337187) (lf 58826892337187)) (lf 8412670170696942895236) (lf 6778806307)) (node (node (lf 47830433718291) (lf 3309867) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849705) (lf 15435874328) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 62129453998121)) (node (node (lf 12684861589) (lf 3408215) (lf 12684861589) (lf 12684861589)) (node (lf 3825639449) (lf 128657088397396) (lf 3825639449) (lf 3825639449)) (lf 941365585509941392) (lf 139104396091627)) (node (node (lf 125906229436579) (lf 3539321) (lf 125906229436579) (lf 125906229436579)) (lf 4228309039) (lf 12765570287955624935450) (lf 811091))))) (node (node (node (node (node (lf 286727) (lf 25233924200) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 3416479) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341815) (lf 1810525)) (node (node (lf 647215) (lf 3211529) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 13422362631) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56629748359235) (lf 7181459491)) (node (node (lf 47832446984211) (lf 3309873) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 98967321215016) (lf 3691421747) (lf 3691421747)) (lf 129206509461699) (lf 136904835916005)) (node (node (lf 2214846491) (lf 3359067) (lf 2214846491) (lf 2214846491)) (node (lf 3825541145) (lf 125358687682646) (lf 3825541145) (lf 3825541145)) (lf 5704933395) (lf 130307900350637))) (node (node (node (lf 1089541) (lf 138554170359994) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 139269) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 3825606689) (lf 105181121517887267174711324)) (node (node (lf 663569) (lf 3490067) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 16643981319) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 129757943210180)) (node (node (lf 18143619768329) (lf 3440955) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661720085) (lf 116560312827956) (lf 33538661720085) (lf 33538661720085)) (lf 7315628109) (lf 136905372803241)) (node (node (lf 14966579351) (lf 3424613) (lf 14966579351) (lf 14966579351)) (node (lf 33539064422427) (lf 138553766936676) (lf 33539064422427) (lf 33539064422427)) (lf 119311307415701) (lf 62129856897103))) (node (node (node (lf 1368199) (lf 7449862207) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 14227767301) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 778327)) (node (node (lf 10134659219) (lf 3162395) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 14227767313) (lf 7449485359) (lf 7449485359)) (lf 12101424440460528091144) (lf 131407277777063)) (node (node (lf 87421711769747) (lf 3293509) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (lf 5302214727) (lf 13355938164705535279146)) (node (node (lf 3422855203) (lf 3178861) (lf 3422855203) (lf 3422855203)) (lf 68723570860077) (lf 12617996332616565440534) (lf 1080995317913796814))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 16912449541) (lf 128104447402149) (lf 128104447402149)) (lf 112713432342723) (lf 6376104017)) (node (node (lf 83418980840616371656237060) (lf 3309863) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715651750) (lf 16912449553) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7969930299079227113608) (lf 66527500755017)) (node (node (lf 2214830101) (lf 3178833) (lf 2214830101) (lf 2214830101)) (node (lf 3825655861) (lf 119860189937736) (lf 3825655861) (lf 3825655861)) (lf 1712209) (lf 68727060930661)) (node (node (lf 29140078370853) (lf 3424627) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 136354006221000) (lf 13577312604388730732592)))) (node (node (node (node (lf 548899) (lf 206716307046456) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 3539325) (lf 1368103) (lf 1368103)) (lf 4228309023) (lf 6241869853)) (node (node (lf 1695889) (lf 3195149) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 14362001415) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47834057990211) (lf 59930162520133)) (node (node (lf 84023517546408279781031942) (lf 3424565) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 116559507521576) (lf 3959873587) (lf 3959873587)) (lf 1053962173263995074) (lf 132506789404873)) (node (node (lf 2080595991) (lf 3277149) (lf 2080595991) (lf 2080595991)) (node (lf 101717107974313) (lf 136353804124246) (lf 101717107974313) (lf 101717107974313)) (lf 5839151123) (lf 139104396091597))) (node (node (node (lf 565253) (lf 208915598770236) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 196613) (lf 100617059377319) (lf 100617059377319)) (lf 1441185969645944864) (lf 139103053717709)) (node (node (lf 1712273) (lf 3277077) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 196625) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 1062977070777794724)) (node (node (lf 10330428896601853558792) (lf 3350935) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464594523139899412) (lf 126455917625396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432133) (lf 1925227)) (node (node (lf 2214846489) (lf 3359079) (lf 2214846489) (lf 2214846489)) (node (lf 11584825526706189451290) (lf 138553901154406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 118761551593620) (lf 7449960551))) (node (node (node (lf 79791760533807327459983364) (lf 210014103650366) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 14630469637) (lf 57727649128485) (lf 57727649128485)) (lf 46734143692867) (lf 6376087639)) (node (node (lf 1220629) (lf 3522845) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 14630469649) (lf 4228243495) (lf 4228243495)) (lf 114912455614661) (lf 130857454854310)) (node (node (lf 120407060603027) (lf 3227975) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579666835849238) (lf 109963645616186) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731143) (lf 15906726091)) (node (node (lf 6644097059) (lf 3285391) (lf 6644097059) (lf 6644097059)) (lf 8389107765) (lf 122609976533143) (lf 1076488969238724782))) (node (node (node (lf 1679493) (lf 3285391) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 1105937) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377182403) (lf 193520355475488)) (node (node (lf 117110136348821) (lf 3457321) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695688745) (lf 12214255640) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443753096) (lf 62129454227529)) (node (node (lf 6241361941) (lf 3375445) (lf 6241361941) (lf 6241361941)) (node (lf 3825655849) (lf 131954818023496) (lf 3825655849) (lf 3825655849)) (lf 5436448841) (lf 68727060930605)) (node (node (lf 88253503491431971867082756) (lf 3252619) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1135011022429847708) (lf 52233044189211) (lf 16175194321)))) (node (node (node (node (lf 1597573) (lf 136904835801273) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 3441023) (lf 30239724216359) (lf 30239724216359)) (lf 105015844192414) (lf 68725718605853)) (node (node (lf 1433759) (lf 3326221) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 15301640199) (lf 3020251173) (lf 3020251173)) (lf 98531217785703672605851654) (lf 59930162274341)) (node (node (lf 118209782210711) (lf 3359031) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840787) (lf 126455112319016) (lf 3959840787) (lf 3959840787)) (lf 5167996997) (lf 128108608430249)) (node (node (lf 6375596055) (lf 3440993) (lf 6375596055) (lf 6375596055)) (node (lf 101717040857256) (lf 128657491050586) (lf 101717040857256) (lf 101717040857256)) (lf 51132995624981) (lf 9298240007368015970476))) (node (node (node (lf 1613957) (lf 1711436585126035516) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 12080021509) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 1135028616763637916)) (node (node (lf 3422724115) (lf 3227927) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 12080021521) (lf 12684992677) (lf 12684992677)) (lf 57729259987013) (lf 61029808365607)) (node (node (lf 17044376608787) (lf 3473729) (lf 17044376608787) (lf 17044376608787)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (lf 15906480325) (lf 59930565173323)) (node (node (lf 2214830105) (lf 3506535) (lf 2214830105) (lf 2214830105)) (node (lf 1548349) (lf 136355548954736) (lf 1548349) (lf 1548349)) (lf 52232641470535) (lf 7449927759))) (node (node (node (lf 237585) (lf 16913465584) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582308) (lf 15435874309) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55531042021443) (lf 6376054863)) (node (node (lf 46732801122323) (lf 3522851) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 15435874321) (lf 12819243183) (lf 12819243183)) (lf 119311039013063) (lf 1908841)) (node (node (lf 981871590655615122) (lf 3424585) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107859607) (lf 125356808634426) (lf 101717107859607) (lf 101717107859607)) (lf 16040730831) (lf 68727060930667)) (node (node (lf 11476967587) (lf 3408241) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 999917878962077846) (lf 62129856716849))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 11274616839) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (node (lf 7583703085) (lf 14362001432) (lf 7583703085) (lf 7583703085)) (lf 58829979639883) (lf 57731139051561)) (node (node (lf 12684861595) (lf 3490133) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136297) (lf 119860995244116) (lf 66524279136297) (lf 66524279136297)) (lf 101553901283135817486237712) (lf 110016824881924623630434348)) (node (node (lf 125905424130211) (lf 3449251) (lf 125905424130211) (lf 125905424130211)) (lf 4228341807) (lf 50033349713947) (lf 16175177937)))) (node (node (node (node (lf 1335443) (lf 2072763) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 57349) (lf 56628540137507) (lf 56628540137507)) (lf 4228358177) (lf 8389369933)) (node (node (lf 1187857) (lf 3260687) (lf 1187857) (lf 1187857)) (node (lf 4094042157) (lf 15704342535) (lf 4094042157) (lf 4094042157)) (lf 118211393167559) (lf 13134568224772871192612)) (node (node (lf 963870386419851398) (lf 3506487) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 33538661834789) (lf 138549740404776) (lf 33538661834789) (lf 33538661834789)) (lf 6241787981) (lf 136904835899593)) (node (node (lf 10671579287) (lf 3539297) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 126459138850916) (lf 1531963) (lf 1531963)) (lf 1531270608053633044) (lf 7584211051))) (node (node (node (lf 319495) (lf 16980484285) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 12482723845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644359235) (lf 6376087631)) (node (node (lf 5570224147) (lf 3424537) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 12482723857) (lf 1433647) (lf 1433647)) (lf 57729796874309) (lf 13208337187768711561254)) (node (node (lf 50031738707987) (lf 3490115) (lf 50031738707987) (lf 50031738707987)) (node (lf 101167217803412) (lf 117659958689846) (lf 101167217803412) (lf 101167217803412)) (lf 5436465227) (lf 61030076801067)) (node (node (lf 10805805200) (lf 3391851) (lf 10805805200) (lf 10805805200)) (lf 8389107771) (lf 12617996332616565440534) (lf 132507192058063))) (node (node (node (lf 630813) (lf 2031856) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 16107044869) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042086981) (lf 122610177982670)) (node (node (lf 46732801187861) (lf 3309861) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 16107044881) (lf 16040452267) (lf 16040452267)) (lf 114912455598217) (lf 57731273498665)) (node (node (lf 2214830107) (lf 3162443) (lf 2214830107) (lf 2214830107)) (node (lf 101167352037526) (lf 136351925076026) (lf 101167352037526) (lf 101167352037526)) (lf 14966972615) (lf 59930565189709)) (node (node (lf 24741763391523) (lf 3506545) (lf 24741763391523) (lf 24741763391523)) (lf 139100906021045) (lf 136903762043081) (lf 13577312605488510992432))) (node (node (node (lf 385031) (lf 3514795) (lf 385031) (lf 385031)) (node (lf 58827831877675) (lf 12214255623) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172895966150788) (lf 7181492323)) (node (node (lf 30238650343447) (lf 3326251) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833321) (lf 15704342552) (lf 132503030833321) (lf 132503030833321)) (lf 12175328519692063703115) (lf 66527500509225)) (node (node (lf 14832345237) (lf 3424599) (lf 14832345237) (lf 14832345237)) (node (lf 8120639541) (lf 131955623329876) (lf 8120639541) (lf 8120639541)) (lf 1080978823360118928) (lf 132507057873101)) (node (node (lf 99517413531813) (lf 3187075) (lf 99517413531813) (lf 99517413531813)) (lf 4228309023) (lf 12765561280206010400794) (lf 811059))))) (node (node (node (node (node (lf 548871) (lf 206716307046456) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 3441021) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341807) (lf 6241869909)) (node (node (lf 9961593105864873607174) (lf 3227913) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 13422878792) (lf 96218878664867) (lf 96218878664867)) (lf 47834058006599) (lf 106993846205060452603936802)) (node (node (lf 47832447049751) (lf 3162419) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959857203) (lf 100066832859176) (lf 3959857203) (lf 3959857203)) (lf 981897982156300482) (lf 128108608659657)) (node (node (lf 2214846487) (lf 3391835) (lf 2214846487) (lf 2214846487)) (node (lf 8120639529) (lf 126458199326806) (lf 8120639529) (lf 8120639529)) (lf 50033618214979) (lf 139104396091621))) (node (node (node (lf 73733) (lf 2072701) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 1187845) (lf 96218610196643) (lf 96218610196643)) (lf 11806195463340117327904) (lf 121510733455565)) (node (node (lf 1187977) (lf 3178773) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651620) (lf 16644104312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127008023044291) (lf 129757943210148)) (node (node (lf 31338296188951) (lf 3506491) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464596172608782372) (lf 117659824472116) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432139) (lf 132506789159081)) (node (node (lf 14966841503) (lf 3457381) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455804051498) (lf 128658296356966) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 121510330671253) (lf 62129856897071))) (node (node (node (lf 1630343) (lf 25636487262) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 14228168788) (lf 26940786663433) (lf 26940786663433)) (lf 13624729795) (lf 6376054815)) (node (node (lf 10403094675) (lf 3195163) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 14228267092) (lf 3154468903) (lf 3154468903)) (lf 12101532526851584983048) (lf 128108608413863)) (node (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835947558) (lf 131953610063926) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6375989323) (lf 13355929156955920744490)) (node (node (lf 6644080675) (lf 3309933) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 122610110881991) (lf 1080995317913796782))) (node (node (node (lf 1679505) (lf 3227907) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 16912523388) (lf 101716705222823) (lf 101716705222823)) (lf 117111478853827) (lf 6376103969)) (node (node (lf 99516339626131) (lf 3375401) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 16912621692) (lf 1450033) (lf 1450033)) (lf 8560226109437932765320) (lf 66527500754985)) (node (node (lf 4093911069) (lf 3211601) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813353) (lf 125357748158536) (lf 31339772813353) (lf 31339772813353)) (lf 62127843434573) (lf 62129722662989)) (node (node (lf 55528357437477) (lf 3473779) (lf 55528357437477) (lf 55528357437477)) (lf 851282596235411612) (lf 136354006204616) (lf 16175194349)))) (node (node (node (node (lf 9518817198302440767492) (lf 16712016089) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 25841275035683) (lf 3359103) (lf 25841275035683) (lf 25841275035683)) (lf 105015911309487) (lf 51133398294605)) (node (node (lf 1302663) (lf 3244301) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 14362402902) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687883331) (lf 59930162520101)) (node (node (lf 100615985488019) (lf 3473717) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405347) (lf 117659019165736) (lf 3691405347) (lf 3691405347)) (lf 1053962173398212802) (lf 132506789404841)) (node (node (lf 4228112411) (lf 3318163) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297269) (lf 138552827412566) (lf 136901614297269) (lf 136901614297269)) (lf 6107586627) (lf 139104396091565))) (node (node (node (lf 1122437) (lf 208915598639164) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 1089560) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969377509408) (lf 139103053717661)) (node (node (lf 1204243) (lf 3326229) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 1187864) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 1892455)) (node (node (lf 10330428900450345598984) (lf 3375425) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363464596172608667668) (lf 128654940913716) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832771277) (lf 61030211084387)) (node (node (lf 2214846489) (lf 3408231) (lf 2214846489) (lf 2214846489)) (node (lf 11584834533905444192282) (lf 131957099724906) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 120960574849172) (lf 61030076833839))) (node (node (node (lf 79791760605864921497911300) (lf 210014103650366) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 14630821978) (lf 57727112224777) (lf 57727112224777)) (lf 55530236715075) (lf 52232909938719)) (node (node (lf 29138736029715) (lf 3359007) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 14630920282) (lf 7449468967) (lf 7449468967)) (lf 119310502125765) (lf 127558852591782)) (node (node (lf 102815008776339) (lf 3342663) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579116744491030) (lf 116560715481146) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 6644129827) (lf 3309935) (lf 6644129827) (lf 6644129827)) (lf 8389107757) (lf 122060287959238) (lf 1974385))) (node (node (node (lf 1417373) (lf 3293443) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 1187975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111747322053) (lf 1585318752055590944)) (node (node (lf 810733704834072708) (lf 3506473) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7583703087) (lf 12482723864) (lf 7583703087) (lf 7583703087)) (lf 1663051) (lf 62129454227497)) (node (node (lf 6241624093) (lf 3391829) (lf 6241624093) (lf 6241624093)) (node (lf 3825655833) (lf 136352864600136) (lf 3825655833) (lf 3825655833)) (lf 62127843418185) (lf 68726792429645)) (node (node (lf 88255274378863047984037892) (lf 3375481) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022027194524) (lf 51133398278171) (lf 16175194289)))) (node (node (node (node (lf 1204359) (lf 136904768684216) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 3473791) (lf 56628003282983) (lf 56628003282983)) (lf 105015844126878) (lf 6241820749)) (node (node (lf 1695903) (lf 3162383) (lf 1695903) (lf 1695903)) (node (lf 4094009387) (lf 15301927012) (lf 4094009387) (lf 4094009387)) (lf 98531217821735768159698950) (lf 13134568226422340206660)) (node (node (lf 819742003734659206) (lf 3408183) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 92484965266054652776169490) (lf 128654135607336) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241755211) (lf 136905372803301)) (node (node (lf 6375858207) (lf 3473761) (lf 6375858207) (lf 6375858207)) (node (lf 136351858475188) (lf 131956025983066) (lf 136351858475188) (lf 136351858475188)) (lf 51132995510293) (lf 9298226494919463764140))) (node (node (node (lf 1105927) (lf 2072813) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 12080685108) (lf 127005875298467) (lf 127005875298467)) (lf 5033730115) (lf 1135028616360984732)) (node (node (lf 5570207763) (lf 3277079) (lf 5570207763) (lf 5570207763)) (node (lf 15906218149) (lf 12080783412) (lf 15906218149) (lf 15906218149)) (lf 40136939708425) (lf 61029808136231)) (node (node (lf 50029725442067) (lf 3506497) (lf 50029725442067) (lf 50029725442067)) (node (lf 846777897163456660) (lf 102266795671606) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 59930565173291)) (node (node (lf 270365) (lf 3539303) (lf 270365) (lf 270365)) (node (lf 4094124085) (lf 138554572243056) (lf 4094124085) (lf 4094124085)) (lf 52232641470487) (lf 7449927727))) (node (node (node (lf 368657) (lf 16913465584) (lf 368657) (lf 368657)) (node (lf 89464347790445215167578120) (lf 15436128358) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 46734412161093) (lf 6376054815)) (node (node (lf 29139004497941) (lf 3178789) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 15436226662) (lf 16040468655) (lf 16040468655)) (lf 114912455614601) (lf 62129454243941)) (node (node (lf 981886983952629915) (lf 3457353) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642742935) (lf 126456320278586) (lf 105015642742935) (lf 105015642742935)) (lf 13893198023) (lf 62129722712141)) (node (node (lf 11476983971) (lf 3441009) (lf 11476983971) (lf 11476983971)) (lf 95509714816837451367415836) (lf 122060220711062) (lf 62129722499121))) (node (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 11275395112) (lf 1400875) (lf 1400875)) (lf 7822338331541218279556) (lf 7181475939)) (node (node (lf 17044108140563) (lf 3244331) (lf 17044108140563) (lf 17044108140563)) (node (lf 7583703081) (lf 14630469656) (lf 7583703081) (lf 7583703081)) (lf 58829979607107) (lf 66528037642313)) (node (node (lf 14832345243) (lf 3539285) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136281) (lf 125358553464916) (lf 66524279136281) (lf 66524279136281)) (lf 132505178595529) (lf 110016824881924623227781164)) (node (node (lf 99517413499043) (lf 3473785) (lf 99517413499043) (lf 99517413499043)) (lf 4228341791) (lf 12765570287955625001034) (lf 16175145169)))) (node (node (node (node (lf 1597587) (lf 1925339) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 1105925) (lf 56628540203047) (lf 56628540203047)) (lf 4228325409) (lf 8389369885)) (node (node (lf 139273) (lf 3293455) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 15704580202) (lf 7315267629) (lf 7315267629)) (lf 127007486189767) (lf 13134568226422339960868)) (node (node (lf 18143619768341) (lf 3522871) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661834773) (lf 100067638165556) (lf 33538661834773) (lf 33538661834773)) (lf 7315529805) (lf 136904835899561)) (node (node (lf 12819095707) (lf 3309923) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399027) (lf 128658162139236) (lf 34638710399027) (lf 34638710399027)) (lf 1531274456545656852) (lf 62129856929871))) (node (node (node (lf 581639) (lf 16980484317) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 12483338298) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6644392003) (lf 778331)) (node (node (lf 3422773267) (lf 3473689) (lf 3422773267) (lf 3422773267)) (node (lf 3288719403) (lf 12483436602) (lf 3288719403) (lf 3288719403)) (lf 44535120437257) (lf 13208364209916567142438)) (node (node (lf 10404224882845128286226) (lf 3178821) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366241058964) (lf 119858981978166) (lf 103366241058964) (lf 103366241058964)) (lf 5436465223) (lf 58830516477995)) (node (node (lf 1335331) (lf 3441003) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 1540282755446358038) (lf 132507192058031))) (node (node (node (lf 630829) (lf 3162371) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 16107217008) (lf 97318121824421) (lf 97318121824421)) (lf 97926090784102505085681668) (lf 122610177982622)) (node (node (lf 83417800140907063963435012) (lf 3162407) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 16107315312) (lf 12819226791) (lf 12819226791)) (lf 128107668906181) (lf 66528037642343)) (node (node (lf 1946378261) (lf 3195211) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552431766) (lf 138550948364346) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040714439) (lf 59930565189677)) (node (node (lf 29139809902627) (lf 3539313) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 136903762026697) (lf 111225344864161882050265136))) (node (node (node (lf 647175) (lf 3547567) (lf 647175) (lf 647175)) (node (lf 58827831894059) (lf 12214919222) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172896167501956) (lf 6913024067)) (node (node (lf 47830836387863) (lf 3522861) (lf 47830836387863) (lf 47830836387863)) (node (lf 797232803100295312) (lf 16107044888) (lf 797232803100295312) (lf 797232803100295312)) (lf 113813212455107) (lf 108807751456828358694338600)) (node (node (lf 14832607389) (lf 3473751) (lf 14832607389) (lf 14832607389)) (node (lf 31339638497305) (lf 136353669906516) (lf 31339638497305) (lf 31339638497305)) (lf 5839167571) (lf 132507057873069)) (node (node (lf 125905692598437) (lf 3219847) (lf 125905692598437) (lf 125905692598437)) (lf 516151) (lf 12765570287405265141786) (lf 679987))))))
set_option maxRecDepth 524288 in
private def p2205238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23b2623c3c3075123b64768c4692eb15cc33848ed91da32b461a8363070a28c41188a5507e225d4532885314ba33dc6378a0f148222042ef896d19f925d61f8880f144e287c0128cb5147a0ef44ba8a450bbe014c520848b1a4a22045078cf69a4b00b4013892f12a210b426382e70db609d41008a50996b0fc43228cf7141e22044c8866d0c16208c52648ed91da311e1bd8a3491db0d8c40b8c3511da0e1451848ed8daa00b40138cc50e2629046238a5490f726b450889508003340408080ff01ea28e400088130372009c014813111722204507835b07e233da000c1b9004e00a409888bf10f623b445e8879132a24cc45c8881141e28e40158d25146a339c1e68a6510a62974322884b0ce2211c1f88401083615ac3d1835b000232d2692c02b004e32b461a838f07e2083440b842b0daa0ed412c833904ca28c2680ca4901ea3404093836f06f6349451c8a3507e232b2692cd250bb629142ee8a41101e0d8c1b7837b070a28e451a8a31186a325c6948a5499c333842cf4d2b92de28144c94d29805a00a46378a5d10a6299430c859f12da25bc4b8888110ee21e45078993140e2124339882f10561e642b283b50ea21fe412f833898df00b401385730dc231ba693ccdf12a934965138a1f06de0dec1c28a39146a28c46568c35045a174c2e8855d034e026a68fc4430959340668f83f101ea0fe41ff8a3d147232b451a81b919ce0f346804d238f6a211a68fca4901ea00b401480271a3e176c2ee8a45148206e409888bb117a22fc43b887910f625bc4ca89570b3e1864532885314ba15cc33884c50c7212042eb4d1f949203d468f4d21871e205a68fc029004e06e409888b91102283c649cc930ba1347665b88b89a3706e40984d198f1201d2478c87f11e1345e3bc87f891d727d44754d159096344e63289a09a2334244174d0f98ee30aa686c649109d315e016802b18ad342e23986a48f1f1e343c74d09978e2432680c81d14c9311e680848b188e26d24bac61912ea32c2683cbc712e134163d18d038cea1ae2680c6d5041a08c4394871f14aa2904528848b19ff19d435e4cfd9962291267dc6750f461b5c35d4cf984621b3267bc645109533d666b88e899e306e46784cf389421b2a678c3890052009c66a4cef846231f2676c66d19d7211c674cc651321339e0158029004e04c41978ce599b222ea671c2df013533864b8867319bf21e44ca497592ea20bc43e8a0a97e72fcc5074cdd99b224c22a1c543108d336e460887d13f2202266cca051215335e50289a28f1f1e3c03a4cd5901204c4669c9f919a3266c4604ccf8f5a1b02666c915142224ba665c87913e5332648088c593fa2312663c9f313ea24ca662c72918d9330e425854f1091330604381411132231e4ff88c6997f13fc2244cbd9012319c4254cbb8b7615344234cb98f52211a65bc881141e212a65ac39104a628c2659c39106b532c60168029195f15fc2ce4cad871e0d6a655c3bd105d32a643d88ec994f11ac2d44ca58f2601d2651c6190b3d32864f88c9f940a280a64ec60b10ee280c4174c9b98ca242264cc5db102d325e1c88c9584620d7261dc02d005230ea649c639109532465f08908991f18fc4254c8d8c721742622cc4504b1289651288ec9917196c2eb4c8984020ce2643c9ef1011244e43f89129907320c4b74c859216320e43b8c8193e2202263fcc67101131f61c6835c98f721f44ba4c798902174a63bc59d134f269c4ed897298eb0cac639c97513362442638ca0512dd31be3d184cb109231944a84c6d8726205a635cbff121d31a64248c6793de31965088a0e98c712043674c61985a27ba62fc9f318bb27d44eb4c5b8c1620ba62cc4890d71315e33a869a944b276c4fb4001944a000450e8c55810e089444d8c5393da238a628c3a7124322044904c4f860e313601580290655312e2508c38988b31144764c4988e613b2623c4c712b321f44ac4c4590f627dc4064c43892216ec2a786b8988325f44fa8a14987f1284367494d93da253261ec4810d7130ee2c0859c987317642e94c379016302e605890a986b0e3c1ae4c3389421c443674c31919623e64e688f8985f0c1c1e18326985b28444d64c2b88b61a6a614c6750d31309e2ed85d0984b0c145078a15110221e4484892f12320ca4215811f0691308e15f828298431aa435385350f1601d260fc6a90d4e14d423b4c118abe304260ec6770ea61d0a60dc22b0e261b3a60cc6770eb61d0260bc6770eb62f4c3a08c159402304e50889ba98230b8c04d4c0f935a28444734c0d9346302e50289f09813041c0828bce980f0d1c35d8c05923626ce4ed89b2980703342cd4c01819a0caa5ffc87b134d2ff6080834897f7116c2cc4bf984320d1a5fbcbf312f12fd643b896f0b352fce440896c97e322645f7c06117db21944464beb8f361aea5f4c86101aa2f9e42f800e97cb03745f1c00f00c2217c4fe888a97c3284448a4bdf8dd61a625edcbdb112d2f764bc888113de20125edc9fd12c92f664d686b897af10144244bd58eca2f4e1e6882c97a312842e74bcf843a087c5e6c00f010e218c4ff8898979722640434bc990562f1e43c8a06978b12845e1c2310d9d2f063758806977f0dc44044bbd977a2e8c5d586d717692ef65de8b9d0dbe2e825dec6d90dd62ea25ddc031018e05cc0a9808900e9) (q (ReplayFast.packedGroup 6 0xe3c55d810105ee04bc3f2813598ba22f2069c1db0156029c0698ad7026a2b8c389881304e921c62ee85db1586116c563413581a62b5c4d181db15b602ac053813510e209bc106823104ea2b6c34489a310e2242c56f8363157602b4055806700ca20244f78881122a283c1ff834710920c343cc8abf0ff220743cb4dd38f321b2a5f8c3ff0699242e33b87530dd61a5a438c6770daa1c3c34b875315bd04d60698ad71346076c56d86770156029c22586930d2a21c456f8135157608c4137826b0e2a0d8c1c68ac3101a2adc6da844f13e627e40f18ac710f221f44ca89d71182242a4bcc3f106c1242e5578a6b144e02740318a2b0ae606e43f287db0ce619c4177879f0c0a16bc06680ef025602bc0ca8bcc826b112c56b813512f2242c561486393fe218a4bcc0ad014e1c5425084e692171a4c40289f310f2275c34a88e38ae6233e3ce87da90cb06e421841358d2620144f9887913ae27bc44088cf0d2a2b5c12181db14d6289c05580a7013a2b2c485820d038209bc38a8ac308b2113c2b987e50fb60a6c162879f0446237c47088e310c22194434888b10c6226c030800f010e06dc08281350c8e0ff40cc490b95961a4c40289ef110225e448a890b02022aba5ecc3ff068d2f3e5f88086928b0a6c214490b9596242c32285be92171ffc1b8834a91fb20b4573487183b6034c56b86930156029c387826f04ea08c41b18abb101a27bc4408a0f10e121d608085c090e32b6c34a89bd0cee02b4055887110ea1e6441b87f890eb1d0c3a0884710922f5c14a81c305920a0c21b85150c9218fc47e84f910ea258a438cadb0d2a280c4de86770d12289c05680ab013a019c0328ae70f2e20ac416861f0ff21484150879900c21d0c4248bd71126070c164828310e223ea46cc2a1053610c2069cadb0cee376456f87530f361b5c12189a303b629ac51380ab014e027434b890b15c620144f789f313f2220443c887d135a275c46086bb0d721f6c3ee820d038210d428d84b30a7e0a6c13580d306c62adc0f6838d11ae236446e8aaf157621844328871179e217c4428945001e013c22f80d10259242e22586d70d5e242c561845b158e176c565848b0ae61f6c4e98a1117b1242e05680ab014e02340458a6f0bba1ca4137827509ce0e446e940d3848625bc4858a6b144e02ac053809d100a27bc4f9888110f224544d689d70d761ae43ed87dd041a10d428d84b30a7e09ac1b18de510ca218c4468941001e018422f830b01a61614194816f0b3537961608a6b013a2264470894b010e088424983fd020e378618283489bb325bc0ed8adb0cee37646f0881315c620144f78881135a283c6f28ab703c607ac3d6824313c626f45358a270156029c04e86bb0d720834137872715861214244884710920b340cb80871132226c432886910c623d44af88e3001e0884185840510020a0c2c88de78e921d0c28c84f89bcb2b6c6f0881315c620144f78881141e0e3455d8de38f5a35526f0c6770156029c1358275041a203c571880513de22044d68ddf8f5a1aea6eec39304e9376e06b83289bb3076c05580a70daa1b6436d869304ea2b8c56183930bbe177455b8ac71596375e5578caf81b632ba6eac1b9025d2f3e5358a27013a03e407e8bce9ba7090401084ae9ba30df418383b7064d373e38a86ca9b9b08c41b04dcb911601826e4c36b1575371e3ce8ade9b8b0f341be882f1b8732844044dc1979227ca6dfc8771406369a6dec27304622aea6ddc27506c620226dcc57f1b6f036c2cd4db58de236ce22d86969b6327c44024daf870620226d6c87714062f4a5f3c86117cd36ae24585ba9b5327e463d859a9b4f0f344174da581b60ca26d1c45b1b431a5c4d38598939f021c3dc889f131e273a6cfc27d050217e42fb8139027a13dc2798be29b3b0fe4426495d93fa25721f5c4450a5211f21f4c3eb00de0fa26cdc1d306aa0cf26ccc82f140222045078bd69b2f08c41394d958a6214b43524d938f7e08d43664d9197461f3c3768bbd09422dba6b2c4a91ac9363e0a486029b1b14cc23b4d8b894e362436585d70f7e1ef408a809a9b13008425386cb0d9e1efc11d4d878a6611f26becd7d1b0e2c2c3778b669b0f1bec3768b129afb35f45d04d858daa00cc01a8a430dea360e3548a529b030dfc6bfc049026135f65b686f5163135ee6bc8b690dea2c526bcc6db0dba2c2a6bbc81b0c7e2e626bac49f0d9535ce1f9842a9ae30df44044d6f981a20126b6c22906b935ae50a8d69999620124abc9db12ad359e63488049acb1ef43654d6386c20fc44254d618ea21a926afc63b0cd935762028cf69ab729643ad8a509ab30b142174d5798e227c26aac3ff1091354e10686cc9aa311cc2d64d4f93421e8c6a6c881141e21426a5c20d06b9352644089790b75351e4158d4598ca28026a1cd250d7933c636a871d0e2233c26a0c6a5107e16a269fc881141e34f63228d389a770f3462d4d3987fe212a69bc48b0c8a33dc69acc410b7534ce4fa897c9a632fdc2dd4d2f942225e2696c2f704b934a60008a2c9a4b30b44d04d018daa1c2c38b8cf199e2295267ec72510b533c662b8a50996b080438d86a69947122c35c4001800233c453045438a82150a637c02d0052328a1a2c345085d22860438875114123b6427842f0faa19c2000cd01020228e407a8001024e) (ReplayFast.packedGroup 6 0x2b7c3fc8799037221824ddc871159620ac5018a0710ee21e44c98971134a1a744458ac70bbe2b0c25e89a38c8a19aa445c57f0b3521c62ed8871158e1a7430c8bde90c32b6c06986770c8a211c50788811322268433686710d3a186425e8ac70bbe2b0a211cadb0cee034c573806700ca1a243cb80ad01561a644d089a3134a220443b8879141e22ec4c989d5140e37f4415816f0c32187456385df0bb62b0c565880f08462b7c6fa87f8884729ac513809d0ae626343ed82c5053a1e7c030888b10c2225c0dc8423010e04ac0ca86708bd706bc338429795ce019c03286890f2e2b6c33b8d6f0cee289c05680ab013a1b5437586f30db22b7c5598ad70ff21e641bb880913de27c444088771376283c4d18a0318321d0c423869d1bfa20ac21b8515052e17ac2a3816f00c213e44ae888a86ef02ac053836306ee36f26b7cd6f0d31388e4068c0d0d31388611b86d29b9b08dc3674bdf934e167a460cadb1c3a0334069881d10362afc567867714d6289c04e863f11822b7c3ce8dcd158e211c5078881132226847108bdf15c538862ef8ac312eb06e44ba4dcd8b02181c2cd896d110226144dd8d9f1839230633b885315c60e240dc880913de27c44fc888110ee21f450789a31182212c4238d390d3204ac1f887ad15761bcc07a8ad71b9a2aca70fc3891011387656d875b0ea62b9c56f885315c60e2470dc8091c3327bc70bc881141e385640e881b157e2b3c709c3f9191d38460dc842a9c1f286c49cc42b10ff21fc49c4e0d8f5a1ae2701c79d10d937d63cc886d8c8a211a069cadb0cee076c0698877117624c44d7886d15c6380c6fa8ab303d22adc19e8339019a0ed47068acb155e0e1470080f502022aec1ad83f1049706e41c281310496109a706c5dd15862abc705c1b9009238261c281309c0b076c19e4e0390da204c5714df58156029c1358275041a1b54392871315be2fac56b4bc7978e26926f7c38f067136ee2b987da931b15cc3f2496f8156029c1c8827490db034c43b89f110d9241e36c880490db076c05580a70d262acc40286d51b751a4e3798804862f18142d740d395b6280c0698ab30d262b8c6fa8317155e07a455b83b50de60d8c40589f310f224cc6fe8ae707ba2afc434c1b910bf0fe42154317955e034c55981e9156e076c19f869315c6034c55986f31bea0d8c40589f910fa230406683171a35189622c8696873f113c24184c6862f034c55981e91bea21a456d869315c625bc3798363101627e443e88c1019a380c08080fb13e621e44ca893303c2079c50189e31346261c33b8a6b144e027412581251bde10bc18b839f15ce3814400888b0b0f162c5f3439f8b262b6c5358a27013a209c322866d0ce205bc28e806111162244430886d10be24ac4c6800f07ae18942c383a109ee17fa18bcadb144e02741cf8abf062e241c430888b1c0a381e40e8ae69c0b19dc3ad83d10d2e20ac29080609c070d8c700c1b9025537de0808df387e60d224b7c69310d216cc2f148699bea1a4c0698ab303d2280c0ed8adb10d22b1c4b78ae70eb6379630c882a92df076c4d180d3156607a40f381e10d2637d44348ac7155e2b8c379896f15b6018c5158df7019a03c40578df314d6289c04e8de508aa003c42f88611116018430d859b1bf716046fd4de59bca181c6fdc81b159d37de56d89a30d262b8c0698ab30de6076c0f481e71bea21a45638df3155e0d8c55b8a6b144e02746fd89f313f221e443e893311820cfc1da8df707ba0e6406880d9157e06e41a08061085610c444583f70496218409788b1021921a65578acb15662b8c37985930bb22b0c6fd89f313f221e443e8933132a230443483989bff181422585ae9bfb1d6c416486980920d8c55b8a6b144e02741a081b9026204bc06680b1067e0ed4215843103260bac08688b1116a218443488a71136038c043816d0ad219ca6fdc363101937d66fa8aae9bf3160c2c28be29beb034c55986931bea2b8a6fbc3b51bdd37d637981e9156e076c19c83b51bb237ba6f9c6770eba117434b4def871606e440689f313f221e443e8933118210c46f6c24b0261379633b86970b3e16643ae8dee8d27034c55981e9156e268c4b781db15b619dc34988131bca2b2c2ee8ac30dea37b26f7c58311f937966f28ac70bbe2b0c37a8dee9be304bc48ac915142222e26f7cadb0cee37b634b875b0ea62b9c6f4c85315bd37962bf859d1bb3033419e469381a62acc0f48ab703c2079c4f1896f03b62b6c33b8a6b144e02740318a2b10e22b2c3498ac30bbe2b1c557845d08aa15fc47e859b0c360184445886110be003c05780f1067a0e3c55d8311100123f65358a27013a034406c8be28d271a540698ab303d22adc50181db0d262b7c40988fc98bb214c3cb48fd86720ed442988fc8d27034c559845b158e2abc024844f08b221c456586950d2607a455b81e103ce280c4f181db15b619dc2b98dd91bca2aec62e8de906722b9c1ee8abf1bd70c344004c5d837231726f4c82d076a0ce26f2c08914de0e3c19e833901d60ed408c8cad11fa022c0448de49bb32abc5658a6b144e02743ff858d001e217c430888b00c206d462e8aaf1596076c045808914de376455d833d067203ac1da8119105a32b45738de587ba105a6ecc373020204bc45c88bd110221e448a89d7069609143f24c5d86c6))) (q (q (ReplayFast.packedGroup 6 0x3e264168f87993e27527c2c4710d493e0e3a887e49a331e2c68c4f81810e225c480494993fa25227bfc6990d3e19e422f4f7d84620d624d8c9f513621aea7bdc6ef1b793de6186840507513dde11b83609eeb127c36744158346069c6134413882a02542094e298dca122c4028e290b853c6650389950c3e3c644174f739d1e2f5a7b8c7fd1e1e2122789cf1313613dbe25585510abe1fe27b6c41118213dae317862d00e93da63038f678c7e38c27b2c6430ce214fc2dd4f63834e105a7b0c5730f361b843aa87da9ebf1b644038c610d793d7619e833902f603c27adc3bd16b1307e60f80350d51368e33a8da29eb30db47abc30d1eab0fcc1a34da18b0236824f1c9e31001301e33e8c069ea707d43534ce3808a338a7a8c031006a16b25fdc58117f53d3e38b86ac9e9b33941944f4b860e0c1459b4f498bb616aa7a2c1e91e8a399a7a3c1a30bad38e633a8677174d37ae6f58e391c39225e4fe88969e8b31ac1934f43888a14227a0cb990bbe2d92692c6b91a4a1a5a79fc031006a16ba79ec087021222744e688b69e770c1c19349a78b32269c34d4f398ed21a6279bc1b9155d3cd63918ef49e671d6c4154f3185ee1f925e4c697134b2f244d24eab815a029c240848b1d553cbe36b86969a2f02b405587bb1a2d3b7e2ef8ede9e571d947954f2d9a0e16624b8c9f512e13cae22d85991e4f2f244b848778fb621dc4ea49999cca3b9c3028aaf0c8a06e433689991336286442583f91e513c764fa89a49ccb3b9c40d8e649e2b285445ec9f511793c3e7878a169ccb399478e8ae31596018c03385db0c6d39fe1ff8f149ccb3b9c73f8acb1cca2abc55d8f27080a3ca64118abe9e4f174407a8ae7157606e41b78823157e0ef4186842b199a0d22792c2f7085d3c561828da706ca3c52791c3cd01b60dec6d38a0713ea25c448683290ffe166a732cacb1e3a2b8c7738e7f00c6019c30286370bb6309c2e781131cc93ab638b88169ccb2b9c2ed8aaf0372022c0448a6f011a3ab4732881710b61c9439184ad004208f41ac8f219046105a732cad700c628ac537808d071e0e4455b80ef1566369c2d68a070896347c4fa8edf134a2b4c33a86dd1cc93ab60458089145629bc2538023046e208c55f841719560ef41fc835914060d8c5028eac9e3f27d44aa4f1d9e063a2a78dc5d917a13c660b3866c9e2f19f43d68e4a9e2b281c48c8348923f24ec48f4f1393ea3c4650a88489e1f26cc35c4f0d8faa10ba785c01f094e045c2eb4db38cea1d946d94f09903e2b6a783c45b0b3d3c161f888489e07206c7734f018f362b6a77fc5731dfb06e43394efb89163be62dd86b91def26cc4bf4ef5815a029c537808d09d613b423384ae9de7319c4234ed99db2212a778ced5126938de36a87251c6d3bbe3d68ada9ddb1b5c6828e4310953bae3b2882b140e27d44f986eb100925f6415897d140d3ba605680ab0ea21d6c3fc87bb15b53b9e0318067107218d276dc6d50dca3b6a772c79910913b8e1f883589dc31c14366497d93ea25f42dd4edf8e3a312276ec7a315bd3b6e6248ac29db3319c4034ed78f9e2172624c0ad014e312276ac9db13b138de71b86ba9da715cc2614d57900a355c2cc4ed18e0e342a767c2011d9b1c243544ecb87f22122764c7531d853b1e3d1848b1a6a211a762c10106de38741ff8e3b06913b0e33b86989d830d2460483469137226c0434dc19b82201275fceaf194332844024ebd8e061a9225cc4b90cd53aee40c8ada9d731c6c5594eb78c7e393a75acce90cd93ace0dc866d19be20321bbc38b06ee2aca758c99b13313abe3aa882a9d5b24c42154eab89ca2b0a60acc150e8521de43b8a0310553aa62368ea78d4a1b0c2244ea581ea170a751c33f03b61a62688cd11064d3a860dc8e1d1d3f3a543364e9d8c0a20ba74dc3c3105d3a661da882e9d2f1b544024e959a5e2642749ce430d7d3a460448a6f018a045a747c7db141f283c746ca1113a53a2e40188589d1335144174e8790122b8a742cd45108d3a0e6b588469d0332b455b4e7f811a022473ec6010cc139ee1e68e798cda39de4178e75993e264a739c79b1ce319f435c4c7981ea31e2737c305064d39b60668e6890fb21f44cc4e6b825a03d42e94e69889616b2733c1e9185139960f4869a9cc71e644234e618f46211a43cc9b110f2397e50a88469cbb09143ee4e5b8ea21a5a72cc6f71c92337c4024e57932222064408a0f1a71395605680a71ca7128438885dd09d539462ee88169c9f06e43364e4d81b60caa725c2190d7539262b9866a9c8f0ffc69c83471c8b285448cc9f51231390e50a8e4193ea26c271fca1918f6166271ec3b7075121f64c6887d13b938ee4c0899b123938e64bd8a0513c538de10c8ab297ef15fc245845b0b762fdc2cc4e35815a029c0468a6f00ce28ac257847d09cd38ce1c48aae9c630e240dc88090cda337e66f89f29a6334c44454e2f809207a46964e2d8daa1c1438b8ad715be0864715c2f704b538a669789ee9c4f1bf44054e25819a036c19d8ab69c3b04042df4dbd85ee1f7262ec57f0b312f7e05580a70722365a4ddcd2f121123063ce884690e31204273486198ba1fe2211c39106b90a5e55780cd01a61a2403380651c3a23045738797052e2b8c2118adb0cee034c4388acb0daa02b405589bb0c322b1c2ef8ac30dda) (ReplayFast.packedGroup 6 0x198a32fc03300620cf232ec65f012e19727fdc1a502313d1623384e49ae71bbc37c8ba29a0b2aac583836f15d12aae1c2836d15d92a9e3aa8765173d2a8e57b8101167d2a7e54d86350b512a6e2d6817d0b512a5e089835a9527182c4c24a73803a29ca547cd0910592a2e0388152950f011c02286d28b7316e41a54a1183aa2842541c6f9100d29fe1b1838f15fe2d1c0dc8d7294f707a46174a778dae2c52539c0eb14df0cf419d8a6d856a081a533c5df0e22205a527c30706f207a41934a2b87e60db42144a238bbe1c7440b4a1f83720e142184a1185560812502c1e7185127fe1828ffa93fb1b747a249f58dae3412011ca5f004527b652589ec93d7291c4f549e9947627a24f3ca6713cd279653189e493c7296c4f149e1948627824e6ca371399267e517899e9337295c4cd498f94a6263a4c5ca331315261e51f8986930b293c4c2409b9456026a4c0ca2b130125a65148968808300bc0204037944200da496c02512590146017805080a700bc029404d813e0132025c09f0095013e04f804e809b00e4026404b8072012a027c039009d026e511809a8037006c04d40198032026a00bc0170135008e551802293db2a3c01149eb9516008a4f4ca7f0045279e555802293cb2a9c01149e3953e008a4f0ca870045273653d8022933f29cc011499b9536008a4c7ca970045262e53b8022930f2a0c01149859526008a4c0ca6f004525a6536802281230244011408f811e008a023c047004501160228022808301040114037806e008a496ca1f0045024e04980228087010c0114061925a0182007c92d001d22264968888915f24b44574087931e021a437c98f10dd22464e6889090e72734439486b939a21aa4afc9cd12d1219e4f6886691b727b446d48b593da22d2455c9ed1155221e4f68886927b27fc4af48f593fe23d2454c9ff115123ce4fe88f291bf27f446f48b193fa22c2452c9f5114907464fa81d0818727d4061493b940a278a494ca05130d248e50289229147284445148ff94222612153c93b054d227649d889c833324ec0cc4171927605c246ac93b1251230e49d88c28883266c220489593362252469c99b131523464cd8980900327ac40048cd93d22002452c9e51001228e4f08800913f279c4004687933e1a1a220c93d08810a9e47f82a683a3234c0e8489d91aa07420ccc8d1033105c646681708187228c0614895914a030a043c89f010d224644e808680c32254030488f911e0182439c89100c1003e439800e90df21bc007486b90d6003a433c867001d30961b48c249a4b19d46924da38db6368a716c36d1c59362e00d8d8a9b13006c6c44c09807630227b7c0471edd36ce3708db29e17006c7854f5f8cea3d7a79ac5df1e69333e33e8cce9edb011c7b64f758e0e3dd2733c6dd1ccd042e01d810a85f3028c17c40e180520382071c02901c507b601581ec83df00ac0f7410d80760432084c03b0211088e01e8222844300f41104225807a0892249c03f0925125e01f8496892b00fc24a4461805a118222fc02d08bd0136013804c8097009c02540e5805203922bac0a50ae9013e013804e81bf00a406f4d8d8e3a394268bc7031a2d347e0238d1e9b0f00d46c64bdf8e262f7a2bec0351b0d12be02384ae8957011c25544ad808e12b223dc03508f515ee056857a860702b42be40ef806203ba078c03101e10bfe05582fe837702ac18140a9815206ea028c04100a106f605481bc80a701040294c238526308a608c0471821045e02181168233010c08c411d8086047208dc043023508ee022823a88ef00d423b40f3806203ca180c0ab0601082e019820a847f011411f4241808a090211ec045047911f601a847c88f300d423c447f806a11fa104c0330411081e0198206840b00cc1024f438a523d0a1f5c03507d53ff638f88169ff71ff418781ed0d313fe60dc837b08553fde03983ee9feb285467b4ff3941e21227f8c4b30fb53fbe3788d689fdb0d1c72288489fd7110c36749db99d219c24e0c9db13813fa613184e698c708346314fe798fe21b27edcc65118127ce193890d93ea24324deca05137922664fa89f3101122367ef87b1010e22644ff888d1fb61d8c3b080609fcb11c43564a039012280c4f8477f8efa1dfc03a4fe382da20ba44bc897010d39c62458e709fc3159433844638992132c21a84629fbf187c7eec3d5105d3f6e416882b07aa0f4c30e80609fb30b4416783469faf10347eac64b10953f4e06b83d50651224e030898f11253f4632685890b753f3e3fd86969f9b1d544164fcb8c162dd27e4c5731d1e21b27e3c2e704e927664ec89db132d3f16182810106d20d2c71d85c292ab27d44aa84c89f133e243ed4fc3918235147574fc19ac21f6a431c863001d2fb60308bed1205250e4f689429f7f1e643d18cf316f13ef616182c1068d3eee06683289f731ffc70e4fb792ce25064ff89409f6b1d4c5bd4fb38aca12042754fb18f323ebe24086ca9f5b283c3ee4fab8c1620aa7d4c6050cd93e9e0808af29f4b35144164a03940a280c4164e838c8a3a0a7d1c21d0d021aea7d0c63f1f3f1eb44234f9d8aea2f6e5ed80869f3718fc7414f998932174a7cbc44b0d353e56173820d04e53e4e45c812e9f1f12047c74f9188963e3e2b284e49d1b1f6c4d6ce8d1359141628284489f1b16245ba4f8b8fba)) (q (ReplayFast.packedGroup 6 0x1eac1d38773124a243453d4c51860e31428b0d06101c1457e758866ca13f187484f515d816216342df515b8f5a2eaa8acc5690ce1455e0668f48a2ab176c57a51538e6e0a12000c029004e0004096515188e616a28a7c1df17c545362c680b90b7d452e23685a8a2930c1c6fc832910e602cc84bc8cb0281321664290968e7b0624336405b860e281c500890d114a24841d483a7039e1cf4142805b03ca050406a832c98a337e414c8c511211451e06e832ca28b0c1c874832901aa05028a1c58501aa166a8a0c9b3113d32ee32a8cbaa27f15342dd513d8caa34d469151018c924402897c897225e2f2a89dc677165d44e659887a3165944de597879d166144d606c8130a2671c346795131912e2f2c8629131224e36a2898c0d901a244be6e5845110c544b633d867910c544ae32290eea25343146db91278b06161443151258bba1742891d06f094e307a890c8971796226c4338dcb218a1142144c1d70511447e433818d1192050288ec91714260d2442580f5191944365f0892118ca0d1c42588491fae0844324910c8d0f1a1c6e8511b81ba03546e5888f17ce221c109804d04b144661db90f0a22f445411b85d70cb2439288ac23709524392889c09f01460972888c45b0dea16643fd8c2aa21f0b1416782548d0f20244f78c6510961924325884913e23364874892318e2077c0158307221e248c63881e503be07a401583070c2e43141df8893179624ec3d987b705961a1c21c83a7064a1672887d109221a160c2cc84391275443643588671196226c0a082cb075d442e44b8bcb1b96431422e859ea213161406a8da888a3160c2288598a20f413405c83a8a09b0d247ec904d021544165808aad14e220244f88923075233041d3510388961aaa880c5430cd543fe50a890d1bf243a41838c4d143621fc509892319960fe41db90ed08520ea41d38f3b06520bac12681c301aa20140a08aa511f32324465886711f243cc14250fd88b61a7a87dc14118620a1287ccba10f3a2e7a87bc5dd09d943d63ee87db05da40a2879c5830d062292878c0db1ff2337419450ef8afe16fa876c3b7036210aa875c10115d143a618383c121cf037419450e58036005c02250d9963a43645dc50e38652057c1d450e18e8614643a450998d521a940e99098a1bf231c47a8285075a02cc0a050dd8092132a86dc7030d4d43661c08ae515522e041fc907719ee21244258b8f0a9e18e432590d7100e1b9c37e8bad1e362dc286bc9f113f63364491887f219d43563b385710fb5419e33b87b320cd433e18383f9076e433a61bc1e90de630dc79d50d383d21a7a83bca1b10fe284c4918a15121a0c1c1fc83b720ed43460af8cc185963302867c329075210a47fc842b0166057417580e11156226a83ac0b320e936a66d48808a07f183c81f50cd8f761b2a865c8d51435432628d8672a18f110c2eb50c58c36185c5f75097870237e6183909698eb230c4db43bf83be07946fc42e981b631d46db42a7887e284c4948a1b1b3e1a1427984f50e6a218c5f38dcb17960efc0f282e9054d430e38286a8a183160c2c28be6a17f392457f50bd8c7242ee07a8c26a17316444334ed987f20e1c76c50b7913622d408650b58eea01844e450b38092226c26484cb129a42c621a8496a15f0a1447c88ac95ab2b5454c8bcea15b1bf45b34dd580923752855c4b30cd542a6341858f1275429e10b8213179942961db8328a147372c850c609213f15b4335509d8702202284dc6a90d4a426615b82049b2b36542bd5097877e42560f28326844b097412d81c1044925264a4893ea1270bdc50f509185ee1f8a847cbaf0ae62daa827c57f142a28644b88d33209e2292846cd2b0b3135266a489eea1173ac43355089924a26246cf83a6a10f1e8c6758e48a10b112c0ed86a8916f21ac45b50839882211a840c6070b3541fe67b8ff920fb21fc50d507b8e2e1a9a83cc2f706f210a283bc32907523fe4215815d0166061483ac14101c222ac46450738cfa1eb449d8a13108d41c62af84aaa0df1c14365506d85ee2632835c46d089141a62a8857aa0cf1a645e5875d17dd41962048407179d418e09e8be2a0c322ac447505f8ae6132282ec0a5014219c282dcb850c762e42567cacf0036005c00c8984a09f3ac42dd904f0cd54166230800f128d413e21e853f0b36166406a84b30a36413a82bc3071275415647f8c131b3e1d0a81bd037027d414e43388c8a0a319d433d9044a09f118449f894917ce1a0424a504d916a226a825c20d04b5412680090479276284a822c03f0a8a1254821c00f129d410630b903f88ba166281ec675127540ee5ba863b16e540e61fc8a4f1936212a81bc8c7179540d61c3837d1609293e1db8a4ea06718fc3228b82a0630c341a3502f8b5a110c2e9502d8c162e62815c5530aba13aa814c5710ad62f3a813c1010b8540965a2875b1681408e04680890cc1408623a86aaa03f0b7417081d8a03b08d4369501b8e1a1b2a2acc55d0ab2112280cc0470086174a80bcaef20022bb280ac1b90cdd377e33e8ddea027182c5ca5005a00a40461fc884aa01f40045a388c1168940363cd8740a01738e4804c75b0d2d401e1de8dfca00b34e459b50038cee1a5a553caa7175e1d6c5d05001880a212a3e5c57300921322361c65d0ac2198404a81a50f961b0c2e94fff812a) (ReplayFast.packedGroup 6 0x23e41fc884b143621fc8da8ae891f30a9c86c88f917020fe41bc91951605437e2bf85ba9f7f1c446794df9821e0d6a47cc30710a623e47df83f9076e0de417b8429126624c4497890d124631941948f3b1bf20ea442588491986057c0ef81910c7e1eac3ce8a91159a437c5e54fbf860e2df45cb8aa114ba2b748cd863f0b02181c1fc83b71426248c49483a71b3e20645d748f98bd23efc87f8a151426286c491887f238223e28a2c94b092523e6486830716fa2a8452e83f9076e0de4876842906523cec1d483a71bf20bac05981df11f2451287fc5e9060e2bfc808864b07f20edc1bc82f7109210a43d5879d126624c448689231bf20ca479d83a9074e02cc0af81df21f53efe1bf90ff236e0dfc7df83f919ee21243cc87a3232e24341db9195149e3cec5b98b7916ee076c3829122a32f24cc8da4fbf86fe0fe467b88490f4646545b98b790e223efa5e8c5dd17a143fe8cb8b7ca1b30c1c2c990ff21b22aa45328b9b0c7e0fe41db8379109628545098a1b121a248c43f8f3b065237e41d383a9236a10a40ef8139027a0bac8de51b191fe264286cc593054e214c86c91b1142a284c50d890d10fe46fc8e0c3f920f30edc83c51bf92460c1c5cb8aa114ba0fe41db8379085610a41948f3b07520e9c6fc81b705d602cc0ef91bd81c2229c4798be721520a128d8d0d907f2212c8d6c63f15ed466e7098b96a1b30a9c8db90d8a2cb154418150d986fe214c1fc830710962124661863f0c962a445668b97076e46d486c87ab1266224448688cb07820ca40678140a1ff164c2f483f9103646bc581884b0c96330c4248ae5155217a4183837f076e46d486c89331262243449183c1065245941d350cf8bbe454284ec5db1e9216a48cf80ef0886180c038881f0aae1422153c2a72073209c42c4c858ef21a92343c86323110a9e642909d16360de481c8c85213a2dfc5708aa514c22ee458d8a1312522854486830721d2433c3438b990b02181c49d85f70bf204f409d82a710322ec2867cc852072427458d8b7f0bd243fa857d16f075142768cd8a14a07332142c990390c7e42748d85039990a46b484e8b1b17722e648db903917560de45708aa50b26286c43f8a1312462854720890d060e37e41fc83b721da433c1d483a708523cec1948085027204f40ef824d048a03846ef90aea0732c6c50a890d10ba0edc1bc90391e762e8c0ed91bb8e061e1c35351a98c1a46a28dccbb10cee2e8a8dbca1b10fe46d61fc91b3876e3fe284ecc85142a332c6d7909d15d146b62f48593190a46b48d8cb1b235f0de483b51ad942a332c6b851ab8ade1d5c3ed51a9827217e2642cc852021469e02484c6a34b068406551a38ce2147433651a184721b4a119c23306b1467e0b980c701dd32166428d771771436618383b71ff20ea486bc9231261321631f8c850b26436431f90d7231b206c58850d7a31a0e0c40486490c9618fc642859310362a4456690d6a163012426490b10995417e01f803920be2a128cecb651e362e4a8c6cc8516061924325863f0b26206c5488acd231a2c42882c70719e53306183832907520e9c06a81911981321664290110d0f18fc5488acd16222dd45cc83f90d0d32168829011190a206c58e519b999640d44044ddba18a2f2a642c6490c96376c64251918a4a2fba642c6490c9632148c8519989021322642d18f155a185c30d864b0bd20c1c1c08c85213a27c466c8923189e372c46283f90d0e000c0a08e3c8d0f0e0484e89f119b21a1a882d10520220c1c8cc8b1b161a0e0c6d780db13e2336485251998c92192c6edc37f23322b145448b7f21ae36ba1e0c3070782376a8ccc37f232f0fe48cac3072231464e05280a1013e19cc0989109917a2652882d10516362c348088a7514622ac4183864b0c920fe44249035076e442440489f118e233644918dd121d20e9c0e18295059644ba882d0110c9619248829191958a2a245bf918d8702435c404510587f22124882918d231f206c5dc51058c92192c2f4830716020e0488483b7220946361c08809181643a2642c3811909462e1e2882d05320e9a8c4c409080e2f2a8c3c569090e13228c2c7711409460e1868df2a3030fe48bd517f8a3e2f3a8bec6d50de61bf45958d0b164545ee1de8e10a2f32adc00b801b003227328bbc11f0cd945d664f8e9a9f9718647e551738daa1a9a8b8c60b0c7e3a6c6a2884a94d313ec4b1806114d2003a8b7c18d017205028b6c193031204ba8b5c6750dba1a6a672cce50261458e00c898aa29302cc0704ce780322792628d0e3060e0f0c74d882d0c3a3144673884b142a284c50c88bd121a248c7588c4d1e760ca41d483a703be02cc82e8bef111e224c8a44f4d92460ea2673ce9b0cce191431c8605060e0f0c6739163013e2b247a48c27155a033407a8f4d025d458e74d86670c960f0c4168c510c3a438c183916310e6000c01d80391196050453883a9025e22f449250e3860e0f0c8715149a292259c45588fb0102020c0c6818501c20a143aa8671025e01242ba4ce799ce28b2871cfdf140e2804486892121c545a67ef8d091fa5459e324864b060e0f0c8b18a07140224344908c6506520ea41d3884922cb033c66051638c92192c18383c31d3620b430e8c5117de224c5e589c722c6212450a8a13121a248c8a483a8a2c70c1c1e187b30596)))) (q (q (ReplayFast.packedGroup 6 0x22926d9c8490b6b083477144b387a61dc441643438cf60c2449d41978eca19d436b87a31b6621240cb86b9135e390464f89d7105a106c3ee41978f4636cc424926107e2211c36b86750eca00fc259854b032e275c4ea8f1d1c82332c64f8c290d2e315c67d882b105a10d4106852102de0a842b78ff11296124c2da83429fe3148410681c119960fc44a0886308be16141a1c805114a2b841a1831d15722ad472ec38f06b115be01f856e832f1e8c6d988470a9612cc01f884924c2065c36b86750eca48043ed88a1129e397434b8bff141219944154e5d8a9610d432284929b671e8c36b86750eca28545098a171e3a390464f8ed518521a5c62b8cfb1cba20ac416920105420704290816f112623745e981ec89671e8c36b86750eca12cc4238a15142e3c7476a8ff10d2d12ce24584810f461b5c31c84b324022b244eb8f1d199636cc562880515c249662ed85ce89671e8c36b876524b21f742598c5713422ffc6328a091092106c4165259807e1e8c36b86750eca275c4ea89d31e3a327c6328c290d2e315c415882d10920a8422c816f24c215be5f79258896700fc3d186d70cea1d943ed87dd0ade12cc34b89a117fe31945048849105620b4930925924c705bc14e8beea4c31e8c36b8765059a0b0c67d89ad0fb9497e1e1861124bb0ca4639859aa4b7067408b52598a96495e0cb8bcaa4ab0d24166834aa4a708c41c88270a4a3033c1858328a49f0f341bd890d1e3a0cbc19380d7019e1ff418486990d361dbc3b8844f17c52fae33e8beaa49b1bcc403524b88de438a924c0190036010a343c483090e1a1a328c6511a45491e1c08c36a48b1eec3665243806200d42d852418ba6157468f523f889616a291ec4751d7948ee052809f09962b0291cc651108d48de22590fea46b16042fc52338ac21f32605c0db1b5e302c194523186f6038214ac1c3052a0a12917c6eb1625071e0e381eea44f1bdc402517383b645ca492c925142a489a916c12f2457230c4c152298eca1f92913c3a70e662122912ca151a6643ba911ca0111fe17da910c8d51419487e09e813901c148762ce921b98f623326d2c37b1b4948662bf8b0ca42f13442218478a42b1bbc76452139c8234cc8f84ec983d23b22908cc730b39483e42388c10f462e9a906c90b2417344c4605209889603342ce520797fe227a902ced50fb5480e01c803d152a07a412c5201814a028c3f151ff880e1eac4244ca58f2232928fed11303d22b4239fc3af0e7e17fa8fdc781006600d435551f9807e00ec2e051f78cfa24ea8fac06112d52fa65f48dcaa3e711743b390d2a2631d4c34b49d1949e2e4202dc05b160a274489891f50c7218fc3228b29164e47dc65591f3141947de3028619164a42762ed909d0b9d47d61fc8b051096286c8f9c87f23d62baa8f8c48b23df1ae43fd85baa3db1c2c40b51eb870a46028f4c82710b5479e8f091e51b9618743b5882aa3cb187c1e3882ea3c7265478c909f1b9547861e291df8eda20b28eecd3312e243bc08f888a9cbb33ec3b28e5d185145de4b88d331d62222c8bb90eea3a739d44155131a072274602d8b3513a2214c59891d32261475e18a83a8a2fb1c14353513187f2212c50d887f160a0bdc575910d870a06e421749d180b62cd45828b3323ae016c599903500b627445754f69843240c24e8c05b16662cd48be8b25101227ec43f89f919a227bc63289f7136627c44918c71156a29e451a8b0510ba1f3c1fc8f69037221a44258cc3109233dc21783bb0772192c17591311796228444d8009001a0c4c463894f13a222d40a0910d09260ebc0868281039e072409787b904a21af28edc7690fb947660f09130a3ab1a0410986baa3a311142948478a2fb016c5998b0522fa2cac379805b23aa2c128bec05b166640d402d8b33160a45f48eb8b22a2fb2ccc8e88629107e2ca48be863f1db147465998c7f23a1475e37e91d59db2474e40d863f1651474623990e3164e0fe467b51cf8e2e216a8e6c1b91b01472e5f781b105d62f2a8e4c71d08e61aa2443c887111d46fe43f899ca207076c88151af8896464e2c08598a2eb120c8e25153836e05b4336514788e6438a87fc0cd0b5d438e2ec85a89803076c60050778c5216aa83ac62922a123e60e79152854f2434194405b80b60a9c58683f921fd0a9e02d88f9054e0fe48b88b1120ea212c67b8639161e2ba42ed85cf06f645ec84e89310c0a45d283ac59320ee0dec5744c518ae62c2a02dc8f907860c1c62883f922e241d487186191d3628044908c650752212c6618849032229c4556805aa1c72bcc83ac3c3060e438c1bf917120ea41dc425405b860e280449083a705960ea4503890d237e021c4488bcb11f6232c02d8585224e05040ef9146a2d31a9c355871d08ed438e30c90e322cf342474d507586fe41d4183916922e229145449166a1c70dfc6d25075958a186406d919298a323e41e182a7060e164c8d7863f0c960fe48e4837921c631445038a01121a248419490750751472631f859306fe31441bf91c7941a21fc8bd4f0f8f6a12247878d22a35f164c1fc9171235e212a8e2c58b0b75470e64f911ca37f00a4015832ca13b309c7a480c5213946f669985c4a3373a6c73a866aa32f182c74d5195814a40a28c6c705102d43fe57490d986f6465247cc8f9163a436431f918ca1b3) (q (ReplayFast.packedGroup 6 0x4cba998c1cb03820c9a997c2c108514cb640489f713663b544f889bd19b2005400880131d9a266c1218397068228a4017802500664cb40118d831406279c8fd8a5b0f3619f493d87dd0e821d0c35d82e705de0bd40e4820d044209ac6298513071a23dc447899f139a0f0493c4ecd806a00cc766532d802a004c00892e50f0e280c4f3532b8622161449d5329946e4c7e018803325154c7633985410ae94c0696d833e947702c45f14597889a2f8a1cbc015002600441cb89e5260228ec98e8bbf13f621fc98f43978b2e0e5c51b80310066204c19e5327820243ba2cbc011002600541cb8a371476165c1868987264a279c98e803100660ffc19f92c9076a20bc506887f085606e45175325806200cc1ee833e8b2f28ec1ff8597263b0e5c51b83630cbd165e1cb8a370062005400980110066165c48c89332639165e00a801300224c7c4998ccb25824c7c51d8347041a0d241cb8a3700620054009801100660cf419f8393076a262c4cf82190202295c4f68c331ea2290c6c28597148d4c8e308882e8b2f012449b8eb112663c7c45e8015002600440dc81312646279c42980230ae643742cb8672a64724c4990cc9f259220ba98fc397146e00c400a8013002200cc98ec33f076a10ac0dc899ea6371604308859a872f0e5c5175319942a34f298bc2f7262b15cc3f15095879242524a2c3c9128a0c9a989c22f0da14c4640d8984a61f214c52f4887910e012a986c8db03dd4c2e2a586b8a6130f341ff830506ca285450d9307921a246443f8327068e0914982c3cd0851453e182836507fa041c1a441e583ca453a873c3cb21cd4c0e4048cc708554bfe32a84870b7545fe3ce8848991b1c4c40b483584e228ca1cbc0150026004464689e514760c641cb830506ca00bc01981b91b5e27bc4fc89fb17c2334443f883513ce45fc1a3842f041a0b9c135898b048e04c406d89eb258e3cfc4c286051ecd45fe0088013002a20d44f38a3b07e620744c34fd38c76387241ac0150026004464689e5147636bc4fd887f13f23ac44f88cd9193e06e41828365079a3f4c1938ff911b20fec1fe92c9037228a451080251c6220d4339854122fd323651d83ff19194be61e680db0c324bda878c64322b132360088013002a32344f383cd037228ec182836521e210ac4f5893325f624645fe8a4a991b004400a801325f227b464685dd14864c0497d8a4701b606e451d8365002a004c0088853101e204c01192b313160bdc6c0842f19a224da646ca3b06ca004400a801325f227b497d8a4726020c1487883cb0792214c01180db03724bfc07a80fd01f24c0c9828c8d0cd94c1651d830506ca28a45108025132a26444ce8971121a2464632887f06560d1c686842f03820bbc89753039452288400a8013004a004430390c5130a174c2e8855d0c72196c04d82bd20522f2c3388ce91a194c061ff8a3aa5ff004400a801325f227b497d8a4701b606e451d830506ca04ac45c8be125fb0ffc1a452fb8bb63d4297cca3b060a0054009801125f227ac96389850b1218ec76252f9947604040dc830506ca28a401280db0afe04ac45d88b918e233645f08d2f1b720ca41a4925521de170430b861b079215ba97bc329121a4bd65038da6a5e704b448a834aa42307a437a9210a5e31e7460e52ef8f62225a976c03500661b5435452eb927e220c02680db08bd10362068349032a212a8efc3d323bd4ba620680fd06914b9e22c851d09854b9601a80330e361ab2971c131097e15d2963c03500624b1a495c87312554b8648f834aa4bf160492f473d8c8e1cf296fc1070b7d4b763028f3e9b071b5401a80330dd6360a92fc0db24bd4b6e1da8a02a5b3197c51b50ed87ee43b27eac4091fa934363d48d0ca5af10bc0b38428a5ab146c28e8c5ca5a74b4c215816902ca222a969c16f02d6222a968c7a90c92211a967c799109d4b361de882ca59718ec7245295806a00cc94a4fd988163f6442452c9802a004c00886050c323cfc4f552c78c5216ba961cc9f258620aa962c7bb22654b0e638893b0d1a1662960c80913c94afe2508a569c471bcc0f48e22a57b430446b81eca577256449b52b98d964ade36787bf04754ad633c867b17cd4ace035802f00664ac6138827505a60c02908c45b18560cac3fd92109f170f3417b87a31f154abe1bd899ea55b186474d52ab879a0ca2954ced513192a3e5478328a54f281c4164a2b85ee28aa952c48b1ce545966748e4880db00d4017806d09d2459427652a3837236e4950cd2b0cd939d61e686731cea20d294fca0b1d62393a94ec6bd01fe429a94dc729102d4a666398598a52f117422a8be2a52b1d443b286ab14a54a4e4518a00a52319f477c51bfa37e10aa947c64520094a361c588089d871dc41e788348f0b07ac76147838f0a1e0c03a528b876a0cfa944c5c11def3bdc35e487b90f61322943c2190202122c374804910ea25fc4c18ca91186247c12d812f08420d32942c72309d94a0e247849117994a061f183e500e949fe06685aaa4fb110c257527b8fb6317c4035279858e0724141527784021a9a93ac2f70df21f8a939c3cd06f207a493452718dde19dc3ce869724df3dec936ccd713a949ae1e881b3086149a678e890d0d32499e3fe8326a4cb0e3c61a8359018a104408c52618a2a117a903d2070d2d3fc633d8ee38612) (ReplayFast.packedGroup 6 0xf241e5888ea2230034529845508ba07a45148a21004a036c975911b053e0972869c00d14a607a45148a21004a0cac84a80db22352fa60068a5303d228a4510802508b630ac88890d30ff61ff433d86790a4a1674873909517d13b2695780150026004463a89e50daa20344f78d2f13ee32a44f88cd919ae00345298835148e0e5c3e791fb13161cac0f482f71d92293c12a89e3130e08341ac8411081e026c3e092e4a3f71f3c95780150026004463a89e50daa20344fb89b3072e47ec4cd931106b200349158a52a623005400880130f9e47ec4cd89f713660034529806b005e00cc7c5826b2457083467d51fb872e01ac017803323f5442e30c933898eb28bc63a8a4b0c8a20d4523857f002a004c008933b13ce214c011865f139a4abc06d81b92546186c8858671262204ac915912aa623005400880130ae627842b286450cbe27341cb92af001a294c01a802f01ea03fc1ad835d07e2083498889331a6639042dd8cfb0902295c38884e6a62306e451080251ff210bc1e482ef2329442e41a8a4718ea292c32280130022005432f89cd001a294c951861b0372036c99d89e710a6008c1cb92af145228840128995132226744b888bd18ca21fc09580f501fe0d6c1f88ff9085e34341e482ef221531d600a801300224cec4f388530046197c4e68397106a291c957800d14a6267c06d81b918ea26544ce88bd1c8221fc09580f506b60d741f8820d085e33ec17b8a5724a628ca63ac0150022004c4cf81b9106a291c32f89cd01b64cec4f38853004631d40088013002a4cec4f38835148e181c9884c75a55e00345298035005e005400980110cda19cc31c85650ae627842ee84ed09ca1744388848101ea266c0958c7513e94cee0098011002a197c4e68835148e4abc30c8da7140e25c44cf9339a5f2490e3ff8db6906b005400980110cbe273441a92fb1496267c0dc86452486214c4f392c91cf5490e00a80130022008c41a899f25f6292c0dc864510b64b1c4c293390cda19c430285732486177c4f053398b120e5c4ca89911a6631942df8a93266b03d41f8835a9e7f100c5e74a938c9a212a41ac0150022004c4f2899f0cbe273401a8031106a2a4c5258f3f13ce4b1c4c2863b062f0c5c7184f3fa55e20244f88c9f1d674b246d34a938026004400a865f139a4abc0068a53072e0d6c1ae83f11d66279c1e68ff91266332c40689070de6295c1188a32906b00540088013133e197c4e692af001a294c1cb802f00664cd44f68a9307e20d5c75989e7079a3fe44998ccb101a1b5437988349d674abc0068a53002a004c00892c71ea23cfc4c285d90c0a290c378863f1d652a4e00880150026197c4cf81b9266e27e47588a9313ce4b1c79f89850c0a4cce31f866c952727c464f8013002200544e693331526369a99bd2af001a294c1cb880d120e1bcc52b8f7d14654cce1e6800d14a60054009801113e2327c999533581ea00345298013002200544e692af101227c44f78c9f1a5e4cb44c292c713ce0f34999cdfd103e278a996c5890c7616fa957c363002a004c008865f255e2732976c61918b9494e1cb802f00661c4c92952e5872e0d7436980f5090212a452592d98afe17028fdc2311efa3e2c13550c3867a28da0c4c1890316212a7c5c2d506013b366e18bd2801b00d4019800d14c63b347c58a5f0f0e3d3a7c5c0150022004c0068a632186266c76691fb14b600d401987cf0f364b64356875125ca4acc7c552e5806600d496c86ad0ea23b348fd8a5b002a0044009800d14c6430c4cd879b072e0e447c5c98b0dc60bdc7c587dca5b3004c0068a6321861c7c38e8a43002a00444c586d51d9a47ec52d899b0f3615cc17b87e31f17004c0088015001a298c8618f8b07e23b348fd8a5b13361e6c7f9529585be08f2861c0350066430a7c5c03500663e2c35452798372036c0954f8b9d9a47ec52d80150022004c4cd800d14c61c7c38e898b14861b541cb927905ee08343cd85731bbe26b43f14ecd8026004400a800d14c64b644e689e725ca008c76692950daa1c7c382898b1f16266a972c00d14c600d401987170d514b661cb803100660e3c19e527990220d62766c03500661aa26c1c82d11eb327c49845f38f3a3b2a006c5f314ae00cc01a86a90e0e290c00a801300221c0c355800d13164bb40098011002a1d4401188f5101a27dc76a906c8be700d40199333002a004c008800d13164bb447a880713ee3b544f88c9f1b06008c17b85f30fba1e6c4f191fb105a279a2f9c01500260044006898b1b06008c17b88f525da00c401983b5067e27341e68a8313ce27dc8fd8ed50be5360e00a8013002200344c588f525da00d401880330d561d443c389e7100e27c464f882d17a60ed419f8a3691eb0d8c1c092d88be7296c3cd87dc801b004c00880150be627341be800c8be70e5c018803304430e3419e400d802a00440098ecd133600c4019880913e227dc4f789bd13664cb41da833f139a0f341e483cb076e279c8fd8a5b0cfa08840118d830f36003435d42218f0e4b92006c0150022004c4cd8a5b0cfa319451480250d7249e4110800d039607243a190e10e92228c3a88dcb0a8a4b944ae802309f217cc907422184860e5c1a088f511c2088293cc2cd109123d6514802511ea2fbc93c90e0a65b00d4019932d26671d44355532f859a))) (q (q (ReplayFast.packedGroup 6 0x36c0dc8a63117625ec4c98d8113c219140258035005e16ec33884810aca139440a84e6862f01a4525800d14a60054009801113161b740258397006a00c44f58317071e27344cf85af1ea207a40dc86050bbe290c2458a2113ce4b1c4c285890c763a7c2dd4a21802a004400983970096267c1c789cd001a294c5148a21004a493c97a43178022005400989eb00d2292c18b8985258e279c00a8013002227944cf92c90c8a38c218bc015002600444f28035006218ec18b899e833304ec1fb819889fb0bc40f38254888301a4525857f001a294c00a80130022262c36e8675120e27dc4d989ef1a5e310c4f88cd713f24abc5148a21004a17047af86b901fe03ec10b90a717961154220893d0d2e146439884fc94f71b74245845b234d298e0068a5303d2335c66c8e6722d60cbc19582a507964baa034c06910460e5c0068a53002a004c008898b00964abc51f8a63146e0e3c4f2899f120e27ec43f817110d1298e51f92af001a294c5278cd9002a00440098171133e27f6498886880d329ec51f806902e30edc9944069802a004c008898b130a29ec51f89fd001a294c33a804b255e0e5c5318a37071e01a44f2829f120e27ec43f83f9085101a600a80130022262c4c28a7b02e2003452986dd00960e5c1c789e500d2291c2c086071aad2fa6024911a80d301ac0348035006200cc9724171947e27f40068a530cea012c9578397002a004c008869514c628dc1c7817113ca0c4c109890713e227dc49d8ca90b022fa44f592b313c1298e0068a53002a004c0088a4f060e30dc48488a314c6160497d89ea82e328fc1cb800d14a619d4025806b00d200d4018801500260044019838f13ca267c48389ef13f605c44f592e58b5e0cfc42183ec93fb003452986dd0cea012c9578397002a004c00889fd146e0e3c4f2890713e2335c6148a050d2e078498f800d14a60054009801100960e5c1c789e5120e27ec4f7899f0cea4abc01a80310066280c4f3833f02e227ac42185ae82e300345298a29144200942c0845d08aa228c18a8867111e184c09c81b301b205c24fec3b7060e27f2635c9ef18ca323a53dc011002a004c02592af072e00c401992e514f628dc1c7932513ca4c044f34a7b802a004c008898b001a294c53d8c6b1ccd4b960088015002626140068a5313161b7495792e5139a29ec4888cd918f627c44068a6325f6267c523908181b6160484052e580220054009800d14a64c944f3875b25c929ee00a80130022262c957800d14a60c640f48a7b25f6267c52380db065e0f34988c81d13cd4bae0068a53145200942918e2388aa0cdc6e54a7ba55e00345298015002600444f2890713de31940068a53002a004c00889e50cea27344c58e2314f6279c40e8819147e296c1fc8c7494f7003452980150026004453d875b130e4b9641089e2a57f04541b052b38bb23d4293ac3d501ae0cba923c6551a4548ae0cb8022a1a734cc89550c383d248443fe8c2a98eb1eb44244be98de23d7c25b8258906b159417387f88cbf113c33c869a866f2884012830b06122f9a025c0310066012c5218be92185026e40c89e680970054009801118ea2794025833700464acc4c592af001a294c375880d13ee3b544d9865f0902026c4fa92bf13d9197e01a802f09ce159493a87990f461b2c52b409b906a291c2bf80150026004463a89e5066e008c957800d14a61bac40689f7136627bc6978397090227d42e08a5701ea127c1ad809b21a50cde19b8a3f0026004400a865f139a0edc1838c7513ca20d452392af21a64cdc4f88cd925ca0ca2869ca3f0026004400a865f139a0edc0258c7513ca003452992af005e00cc1f88809248e27ec519887f04ea11461738428866f012c01a8031005e005400980110066114419b89cd245627b45f489e121a6026c2bb849d09cd434e00a8013002231d44f28835148e4abc1cb933706b627e466890d281370e5c208840f01352fa602580150026004463a89e5106a291c957800d14a60e5c01780330de2116c40689f119ae31c466c8be9146609c4118899b0cea36d461581e303d64444972c0db145d48ae2288013002200540198031066e27340258c7513ca00345298835148e4abc1cb802f0afe20244f889ef19ae31c466c8d2f25ca290c3788be9146609c4118899b091648aa972c835148e0054009801118ea2794957880913de34bc2bf804b072e4b9424085c1245603d452b835b06ba08e424f841101354b962d98035005e178c274527981ea44aa915d2af001a294c1cb85c11ebe352e07a8d4aa3f708341384451876a11440098011002a4c944e68835148e4abc00a8013002231d44f2880913f621fc4fc8cd121a60e5c1ad83f11ff228ba869c0150026004407a9279133d3b2664f8e9888a300c4019806b00d20cf41f7404b806200cc86192af002a004c0088c7513ca1b5440689f712ae32a44f88cd918e2335c0068a53106a291c51080251d92297c8698a330e4e1c3c521899b08b619d434b8c2b0546078c88880d501b603748fd851f0a4a11442658be71106012a8fdca29144200945f78dcb110a2f9c025911b890a131a888ccd918e228a451080250b3a167c3ff90c10a4a439c6e550d38daa00345298a29144200540098025002207a45f489e10e1a266c733916b08ba1154869830b06122f9c4339111065e) (ReplayFast.packedGroup 6 0x226c5e588cb10ce44b409f831312753e7631f880513e227bc4fc8f9b1aae24a46328eb108ba116c91a884b220219ac0c782d11f3940662ff85f7031e058c81b4f8f9e3a2434933869a9ed71c3c7b4c22f0d9918963b786249ecf2aec00c8017003627a24e1cf1b1896069408b48d58cee1d7c13e8747075623544e14dc39b8620bc7aec66726053d564248cc303120b145e54f5196be3d545a54eb3805a00ac34f4e67945a2ab44494e2f8d9a1b2c24d8237008d388e995830f10cd36d603089c90ee5361606e8c371a56222a4cfcaaf0032006c00b899e9a330c14652c365068d31de2b88617134530de0db861b0cd930860d18118950f1e6c5974a6394be0d1c1a4821902022bea52fcb871ed22d4252dc2f5179d295e21a91c4801b00349404a53801a4922525c00d19491e0e0068782948f003488a4a43801a439251fc00d222d02460068090811f00340474043801a010a049c00d012501160068044946f003480c4047801a011a519c00d150d28be0068f6a9453003468c477f801a1dfa502c00d1eb91e3e006878e93cb00346104075801a01d2485ca6b013a289c44cc0db0372009451081312252221402748838a6a11e242fc64d108d1fc615883008a83226449944d582ea054a1cbc00d072d0e6e2a09256872f1e643d18a87133505c619d833f0726081a04dc5731ee501b695489348097195c201884e806b19d40198031006a012a034c5c10a9616fa018cc29140a00c2025d0a71796095414f8bee806b085c88786ba8067079c018c1e117c500960f1830906550056080812a8027036c5194011a2ce30ba006ca2f0372012c1cb8025146e00c49928a3f02e24abc00a801300220e3c4f2800d14a60e344c586f3101a27ec43f885e8063009451b803100664a2c00a80130022279c0068a53255e0054009801100960e5c0128a37071e27941c6898b0de6203499089f0805f1dc41e7882c804b004400a8013004a27ac0348a57255e00d44f3802f11d6332c9608011002a004c4f5800d14a6494c4c5885300461bbc71789e10bbe1c44036402f805e004400a8013004a27ac01a809a866f067408c402f80220054009802f076e261c0088013002a00944f58035262100be0068a5314b624cc008801500260c640348a5700964abc19b802309aa27941cd8bc113e227e466b8cd1005e242a395c64d118100be1cb806914ae08c44ca893300220054009802513d64abc017803303723fe421883f105ce0d8413780f50e2a04bc52184bf25ba19ca26ac01500260044929909313150cde0088015002600944f5803513ce214c4998319072e01a452b804b255e00bc019839b04621c3c13782e710c900d618c806914ae012c01a8337140e2f4a19bc04b00d2295c18c8035255e0054009801119964b040068a53002a004c0089253131649cc6c285df1ea100d60068a53072e005400980110ea21d943ad8a5f13c61eec01a806b8e1e33e201ac7bb072e01ac00a839b25f61c2c86686cd04720bfc3fc8f6f09aa3d42012c0db001a294c95780150026004401283c91442336449889f10e56262c1788a1e804b036c0068a530632012c9578a29002a004c0128011066e090c0f4839b006a25cc4bb8bff12260cac19787fd07960f344f387f1001a294c34d86ef261d00d6957806914ae036c19b804b0632090c1cd8883006a1672519c6f508b631dc8614883801a294c0f48015002600443ff857f065627b44878a3317fe48445214035866e012c18c82430736204c06d800d14a64abc19b81e900d2295c025831904860e6c00a80110026116c4f08711110627544748035005e13b42b28a4714be442c4e64a47801a294c0f4806914ae4abc17b86ef0fc609543cc8d5294671c4401a802f0942177427449cd90a6279a441c00d14a628a40128c7119b20cac19787ff079616743f8c45d1c450cde0348a5700964abc1cb801500260044519839113ca1cac4f889f919a20cda395c015002600441cb804b072227949578808866f28cc06d800d14a628a40128c7119b20cdc19590e703c6220c6388cd7072e08c40068a53006a00bc00a8013002200cc2ce91110ff615fc34b8db513da1b5437589e1094209bc2738a5f0fe21b42034c04b255e00345298397002a004c008806904860e441c689e5133e273448389f113f231c466c8cd10e56291c06d8a21066e0cac008801500260e5c0258069071a27341c889e5133e1cac523800d14a64abc121890713e231c44fc8cd119b2036c510833721ce335c36c867503c6292c8888696949700345298a29004a220e22e845b17de22140278d1a866f036c0068a53145200943ff859d08ba116c22a83371106372c02781b3026128861e481eb065d1fde2458fd08e57004400a80130e562614025839700d2267c1c889e525ba3d9a395c00d14a600540098011072e012c034839113ca241c4f88c9f071a27349638eb313cd110608a865b0ba10c5e07a836080d301a45258015002600444c5800d14a600d401783170b2615fc51089e5120e27dc4f789f912ae34bc758899f0bc606e453d89e1088216ec7c78670888300540088013001a294c4c5806914960c5c51089e5120e27dc4ab899f14f627842c985e30d5e00d4017863b0882120427284e90fee1caa510c06914960c5c2bf8015002600444c5804b255e0e5c1c789cd133e)) (q (ReplayFast.packedGroup 6 0xbdc11241098e7a2b0c0e28ad706ee04843818adf0246319436a86870e122acc781880d13ee32a4535809d030e042455780ff0092226c107c2ed041e096a0c3ca6b013a040c44d87ab0802213a084c1c515ae0ddc090870915663c0c5358a2710c622cc39e8ac3038a2b5c1bb81210e062b7c0918c6506ea1c2455986d50d0e29ac04e880d13ee27ec654887f021203fc024889b0f560bb442782cd04b504260848193030e3c921bac1c515ae0ddc090870315be1c2455986d50d0e1cf45618a6b013a289c083810506ea20344f78c6517c234bc241864522ea048c2058bcc89070dd4108440b88161eac4274211861e08445ec412398ca32e2090c3770daa191440289ef18ca34e455d81c515ae0ddc36a8ad3100a27bc63286450e7a27c4561868718e227dc65489571a5e0484563884b07e227e466880f506c20d6c106823106c62acc55792a90092096c06684210261048607a857f08b64bfc2cc859d02da2abc091810101fe048455d84cb0a3a29ac04e8a271096211c1f882d106c22f2c106823117de13f455943778e7a2b0c0e28ad70d0e0ddc40489ef18ca34bc4fb8957195227c463885b3011a312456989990de219142418ac7108e1e6436584ab088616a2241ca6b013a289c2bf845b0b7616642ce8481090605b48ae8aaf0202048455d84cb0a3a1b3c1068231156600cc12c4c498e7a2b0c0e28ad70d0e0ddc40489ef18ca34bc4f88c9f14d602745138dd715ce3124322884b108e064c3cc82d125821d44501882b02de4b24563857f0c424bfc5e583cf17dd4b268a585b3011a4b1a960c6450b66023496086a508da4b1e25586caa5832b1c2bf8faf9f5e16ea624cdd715ce1cf456181c515ae0ddc40489ef18ca27c464f80ad0156181441587510c8a211c3cc87f918922b7a93ec44b0d49375e0e28ad706ee20244f78c651bae1e043c38eb995b6380c56f4dd78e7a071456b8377101227bc63289f7195227c466c8c710b66022c044808d0d4a1a9c22581db1d7245e46eb8ac708da12ac93e80cd06560c1c40e8abea4fb022c044808d20ee2b3c326923f9ba6211a784c0db155d3ae635381db0d4a0ddc561806724ee07ec55986fd1d7211dc2218aaf0092096410686ce9d7311b44c080eb0b5641dc7734e59889635844154d638ea21fe2343c687038a2b5c3228d630b86120472c8dd31de539660e28eb915ad358e39e8ac3038a2b5c69988d1142a27e440286fd1566211c3cc8cf9177e2aea343c6870daa19145ee85be989318143228e588d0f19140e28ad70daa20144f78c650d0e0224045808d0b122b3c3818adf11823c22343c6d50e7a071456b808b0112023432288051de627bc69785c30b7e4cb487787fb0b1a2b3c563868715661c3c56f879d1e111a1e40289ef18ca2664322884b13e2335c2d48ac315a629ac04e8a2708961a6c0f086871e511cf60e28ad714d602b40538a2709621cf4569864518921b5438a870d100a2acc56f89f113de335c6978d630b8616fc77984810ff616342c587a909ca1254225894b0d3607844314d63838a1cf462486d5100a27bc63289f119ae358a781c38b155d358e55780f515ae191456980ad014e040407f80fb1576358c78184e49ac71b1c6b14f038e1a2b7c4608adb0daa112c4238a6b013a289c3d587a9179644b434b87651deb20645734c49838a1cf43228ad315ae29ac05680ab014e027451384eb09da12042258377101227c44f78cd718ca34bc2dd85c30ff616342c580f5108e212c3cc83f105a2064c557902715760d841188ab30de61a5c34d875103c21fe44318adf0f522f2a39ec1c515ae02b40538707189213ac56384810e7a23444fc8eb986ee202239ec57f0c8a16ea1bbc377155d07162d980ad014e48fc322927d13ee27bc4d98c651a5e071439e8ac31dea2b1c2bf85bb090213ac38c8e6115bd1cf66978c6514d602b4055809d144e122c6d585c322221fec2c6858b0f321e8c3d687b510961af456f8adb03261de48538eb90ff1071656981c50c0a3c0c39e8ae69deb1abc2d98ef50e3211cc56f8eab0f46444293ec5b3100a48fe35780ad014e023436a86e524fa2b0a0e2c645038a2aba714c8670326226a0e2cad3120e27bc69789f118e24b0491f890713f23ac44f78c6513e2335c66586d90cea29ac04e808b0112289c04686970d360a8c0e28acf10362b9c43681971e321dbc9238cf70f6e01845f7896b1796064c0c48e290aea19c20e2c90713de34bc63289f10db219d4535809d144e1624549932d1f3624ec2dd82d101fe03ec0e29282a583022c044808d158e15fc2dd8eab08961664959c6190c0e2b9c957c81b159d1cf63228a6b013a289c48389f113de27e46658c9f18ca3ac478c882b10da491c67b87710ede1edc39e8bcea55326642d5527d89d649f4276529d877a2cda940c7530e8116e63ff85b8a4af2cdc78b8b58a4a7286c43f8428a4930d7494a835aa42305f46c3801f01e1435e86b83a6a2cf0cf419c817b22cd47be1ec83db00e9471619e83390d4e1aa40bd853522cf0ae403a51298c8a211c2dd854d0929446e3898c6ca22f20ac417876b078e372a88acc2d1a5e44442dd85c30f6a1fec2c5858d253944466168d2f23dd443e1c98050a1cb176c2d450c38a6e05fc03a50b98b1e42e281bc9290bee48d44258549031e02cc0af82d11122) (ReplayFast.packedGroup 6 0x29c9b18ae30de61b645598ad7071a365a9b1c6d5071e205c2ee8ac30db61bd456b8bdf15653fce33a86ba8f2f1e5c1fc8ff3157d4d8631f8acea6b70dec8854ff381160224046881d10462b9c5678ff30c7e3a126b3c63f108d1e5e6b38ae30f2e2b5c33a8375155e212450a8a131436390464f887f0d7608349ad935f903a3fcc573535b8116022455f8417236a397455b53578c0e19b23cbc3750f2e2acc5ef8d6715c51e5e1ba868900ca090c4248a151426285c6658c9f1daa1a4c571879715ce3ba44158bd31ef620b430c8ab715be0ed41de8ac7071e47b419c833b157e176c10381d324c93ba63b28adf0e163ba2960c75b0cee37f434c83b503b60ce27f9c08b01120234410882315b62b3c3058f329d77022c044806500c60fb420b833906b21f5e0e982068f2f1a241ba824310922854665869315c6022c0448065103a2afc20b805b071e0d6411b820710760ce21bacabb0fae2acc1b6879706ea2b8c92689ef18ca4b026f4c7691b9527fe1ff86750dba086478986ba86eb1e5c1ba87d715662aec1ff885315be20644ff875315b51e5e1ba8abb0fae2acc1b68797142a332c9268ae310a62b7c3ce8eba93631e8c6f447979c2a0dd655d87d715660db41ff80ad0156022c044808d15ce1e5c7f987650eb62b7c56d89b10ff21b5442c870b0e462b5c561867504320dd43da87b726b6285499c9356a6b70ffc535809d144e24647208bd9069a1af41878311090a219c55780fd11350dd6385837515ad3fce3cb8ae70fae2acc55d83ff011602240469355159e3fcc56d935915be4d6c4248a13193e4d7641683bd1e514d6e05680ab0f321eb43fc8ad70e1621629acc79d13fd3fce044808b011a4d6c55d49ff9fe63dea3cbcae70d12019403389ff0f2d3006175889693ff2aec044808b011a1d449ac49b18f321eec4248ad7142a19d436e821913611f5e55d8689015a02ac045808900ca023403387d715be27fc3cc8c0115c61c943fc88530ea21e5c9adcae726b34d549abc81f159d4d563058d4726714d3e05580a704ea074c1394c0195761f5c56f89ff0f320dc440489ef18ca27c466b880307fe29ac04e8a2718022b5c33a86d90f6a1edc3d68adb0ef61c9c5618e1515ce18947eb8d39112e370c1e783d11b954ce631f8d38a177111c256477b815a02ac3fc877b10b1300605680ab0e1e1fe441b885893ff2aec4ff8ae306e231fc96049ff95760ffc42487d715be1c9455d83ff0156029c0458a151426286448c8d33193e3ac485d89ff156e0e4c13a827303e6090499c934f159527fe48c890d133202ac0538365060a34644ff9355041a2b1c565826f18023d2285dc9190e4a0ffc0458089011a18e4322863f15962b3c9ab917906ca0c144ff834921762b1a9abc72518da214c2ed882315ce2b1c55f861919554d561b2830517fa2aba9a7caaf06de3ee45fe534d9c3a2aba99cc6891caa4d3c563885315ce2abc30c8e4e93ff246448680ab014e0d941828d19041a09bc0ed890b9c9a2aba3ebc7cf10ba2abc9aa8689269a2b1c55d83ff14d602740458089144e02340dc836f0fae18e4324864b0c7e2b3c4858933132a10ac217829d05de2f2c86286730ae640a456183cb13fd242e55d836f12323c7c48585730dda116c26184810bae03d41a4830d1e51242e48688bd12e2090c561890b13ff1ca42ee8c6d156d1f5e1b781b904860ffc04e8a271a72285450c8a1b1e3a2464758887f186e19c4215842f0ae215ac14e87d726721f6444792e911b627fa476c3ff130634cc43f8995142a23b29aac689269a2b1c55d8acb0c8a15fc5578e1d26a734cc98c534d8f9e2aec9a68ac30ae64d3c5658aaf0c8a0ffc0dc8cb726a32644338534f9332019c87285db1e9211e42218e910ba54d364cc8abb07fe02b4053808b011202342ef8cc50e5245e42758365060a216c2408aaf26962b2c7a48e91184e206c330534b8c8a2ff471d9026a69305a42155347879a0c141945345841a08c455980491c554d0e42581930b7d4d062bf8d56a67f0f4499ec623105d4cee31084570b314ce6535809d144e296e1778a5aa66f1db417a87dc94f729ec245932ba22a2542994c0ff0cae16fa89fc54f227d32ee6978c6519754c96535809d0802100c5e5532183f60cfa98fc40126231edc424530f8df634b602483851a594c0e50a8a1312e2327c980ce590b3135862258d60a5f7369c97acd072635464e3089192a5d70f3c21452e587fe2ff296ec7ab17952f0e3848bc2a593105c65652c19aaa2aea954ccf9156547d619e80c514093f8e0d7866c9ec30a7c2144c0d900a303434d4ee78c523b9a792c0ad014e11cc2734e37900a27c464f8caa9baf1d6c34c4cb999b2327c1ea8fe3065d314e8fa857492cf259c2ba4bc98eca2f22624c6111055218605680ab00ca019c430473d8c8a21e2343c7cd0ff1147647a842a890706e475a440b9ec218644ea8c9f1d5d0dde2b9845b0fb649b434b43759e2638da112c619041f116c5e441c59276245c5fe41878b12411c54941218ea23b32084c1c515ae1cf456183770daa04843848ab31e0620344fc88d1021219148ba410986ee1b540e28ad702421c245598f03101a27bc32283770daa1a1c0e28ad702421c245598f03101a27dc65483750e062b7c39e8ac30212314c5358a27155e03ec0248867041e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c76f8ac3156601244cc8bd3140e22f493f8130844b19d4112492b83aa081a1ebc92b07ad42de1e69273254d3b766388cd71db93f3e11483589e6b10ac21882c305f13b368bc83831d993bbe00e81d314093b767e785989d770c141a54e35813a289c30e861f10e622b40714d438cf6070434c4bc5819a27161da833a936324ec4bd4861a04e2b2a166c849059a3fca3bdc01f01dd0dd6721884e852f3a2442440d3815a02ac1ba82970f32034c3bd8acb178a21845ef839115ae1e8c33a89b115be2b9c39287f912de1d440ed8699102e2ffc2ed8a091bca2b1a430c0d306ea1dec5658999052e1a240318ab310c23d242ed8d4301de0e3c71a8ad723da271271ac38f0f5a26c456d88211d75350e4cc90e501120234033801f022611e46138e550cc22b5c40f8eee90c31dec56580d3052e1a2405680a700ce2b1c6a18ad70f462b7c4308ac30bba1c8c94284eb088611f2430c0d3052e350c56b89b115ce18643d68adb0f462b7c33a83750ef62abc5658385178a1e6405680ab0092116c10788610ea2131c3fc8481101e022404685cf103e19826a1c37501a61dec557838515962f1414b87991f7e2b0c024845b10c24374263857309022b7c53dc70b0d9521861ba80d3155e06e4045808912a6256c64f88c3026204bc06d80f526be4b2455b477b852e034c3cc80ad01561914557877b1586350c559886117b62b1c56f8a7b15ae1c2c42986cb0ff22b9c24087510f2d29ee37a864514d602745138a7a9a871dec56180d3052e1e641ba80ad0156029c5ef839115ae1e8c33a86db09162b7c392896f0ff209cc0ed8751041a350c34c486181a61dec5618aaf037219142d98375052e26643cc868914d602745138ab3070a012437a8bdb15be218456b848b1bdb445445c8951026248dc26348619332022c044808d0e16218436584ab0886007c41081190b52105c409835a97b71bd4024838503720bdc2b98671132a265c4758f1f1daa097486e869513191dee2d980d3052e1e641ba8bdb0ef62f7c3448a670e220e3c02d8abf10422074430885a97b72abc0dc864506ea0a5c069808b011202345638ded17b60e3c8bc805b25462afc30c8e069bdb1e6405680ab17be1ca456b87a313622b7c57387f90c321d446e3d1d30cd92f6e5638aaf037216cc1ba829701a61e643448ded0e222f6c56d88611b8d37b60448ad70f462b7c3918e35003e00846acc11924912f6e2bf86450e221b2c24085bb1a66265433686191de9271656f879d15b625f640c885a8f2f19142bf861912f91dee56b8f351db91dd644b84fd880633da069cae301a62b5c36c880513f23ac44f88cd70cea2abc0dc87750d2e13f429090c889fb2b8c0698ad70db220144fd887f155e0e240dc89f119ae1dd461488d913f2334414b87b70f6a1e8c535809d144e13f43258845010e225c217842b120a372c17c816b1bd913f657180d315ae1b6440289fb10fe2abc1c481b913e2335c3ba8c2911b227bc63282970f6e1ed4535809d144e1dec27e8dca8ef7034c56b867515c61b6440289f119ae1dd434b8aaf071227e47588cd1052e1edc3da87a314d602743bd8bdb037219c48a992e28ef72b8c0698ad70db220144f78c651add1dd657180d315ae1b6440289f91d622abc0dc838913f621fc4f78c65052e1e8c3db87b50f5a29ac04e816f10b2209c1508775138a13f66b7889685430a7c152843082df149428f867281a72b8c14b879906ea1e5c40289fb10fe38cc0698401058a3cdc21740d382de2b2c57180d31c660dd414b87990f2e20144fd887f13f23ac466889ef18ca27dc4ab8ca914d60274150884b198618e43258087120a17442e78aaf01ea12840dc812f158610bc215804909fa0a7417c42a195c60dd414b87990f2e20144f88c9f07f24d7c55f40d3955e2b8c0b78acb05422b0c1ba82970f321e5c40289fb10fe27e47588cd113de31944fb895719520d040dc838909fa2b7c069870f15660124098812f016235bc774877b08023562774c64922b135be32589418806212a3bdca6b013a42da27ec1b906ea0a5c3cc8a6b013a289c3d487ab0ae64d1433886730da6192c4228481179610bc21592e724c50a861ba82970f321e5c40289fb10fe27dc65489f118e229ac04e8a27094233cc89985d90da61c5456f8ac7155e083455987a90f560e2417b910d09fa095420191d882df2b8c1ba82970f321e5c40289fb10fe27e475889f119ae29ac04e8a270b661914084877b15be1ea43d58d6f155e06e41c48e310bc619c42c985710faa1f4c218842f02de100c992902912820a847bf4d6f8b6612c42f2477b95c604242d98375052e1e643cb80d30e1a1792069cae3015a02ac3fc877b0ea22b6c06986771add1e5e36a86f325510a5e1ba87970daa2f145658ee915c61bcc36c86f10dd604245598ad713322b0c56f8cf90462178c3dd86cf052e133c2d74ee986ea1e5c5e28acb0c8a022c044808d26ca2f7c55986f50dde2b0c56f936322f2211c4298a1315ce327c7748bd2a6c719141c78a6726c54d961ba8797178a2b2c3228ad70dae1b6c56f8ac31e6a4d8e5638853155e2b9c0dc86191d6a21b25e2c6d50d1201949b18bc515c64d9456b86dd15660e444b7934f04114d965e28ae317be395455986f515852f1636a86f30db21bc45598ad7178a2b0a9b1c6d50156) (q (ReplayFast.packedGroup 6 0x47323b6c6d51ad21db2712c3b115cd1db62b98e250ed728540458089011a385457387550ed61db456d8e33103e4d82719ca1525a22654535809d144e3c64338884717de062496e4e2593ae15cc36a87db0fca034c56982f715661c243d18ad691c74c0c43648d9940e45dc50544b98df6238a1d8ce971c66281c6658e871c66281c69988bd12e23a5c46c84b9158e1864413806500c63c2455d838f1c4a2b2c2bf859b019a0cec1f683b124f232b2712cabb071e255455980d315a601940318d8d155e2b0c0dc8049026204bc71280f507da0ec46564f099d2e38cc5008c65141a21fc0458089011a4ce45678823157e0ef44348aae9d2f236425c8ac70c3220ac1b180d315a602ac0538a0719963ab457183871566080474b82749d5b255471acab3070a2aba46cc08b011202348bc88d91bbb0dec55748d991b212e456386191e4d236646c8abf011a022c044917909722b1c55780db263638d246cc08d011602248bc84b9158e18641e183071066281c4868f09065116e61de8a2a8973034c56988d915c63b7c56185b9155e0234045808912aa45e438f899909722b5c8118f491596122c2d7846d0c8a3c949a789811d5a03d42e18ddd12f536fe6df897aa04716e446c8ae312aa018c55780ef018a3ab4792c08d011602244aa917907222aec95383cd1db70ffc6128d389d5b0074046808b011216e446c8ae312aa45e40698ad30e3e12e405580a71ffa09cc2ed824115960d6c1f88cf71426377664f882b1b923ab455f495581a62b4c38f80ab014e377246cc08d011602244aa88d897771924691495581a62b4c5dd84b915ae3b6c4aa4e3381160224046882b0c164d745674bbb81a62b4c2dc82011776169419e833f06c64b6a5ddc0d315a616e410084b915ae1aa436a871b0e42201456f8ac313ee15cc76a87a30fb522064408a00897316e40698ad30e1202ac05384b9157e2eec5718bdf15764a9c8008a13193e372455b8ddd840237726e4c3c310592eee2dc80d315a61c2405580a7011602240468bbb06c609d41398201046237248bc4bbb877a280a25ccbbb0b7212e47198acb1d222b8c084c5e502113a460698ad3011a266474885af08da26042558c1a9d23034c56980631d22169476780ee9d23034c569870900c631b40774e338b72022c044808d0b6639944118acf2046182c7198ae317be3a4225cc08b0112023425c85b31cca208c56790230c163b345718e339056281c6658e3310113b367a480c5184d12e600f8bbb0b72034c569808b0112023456584ab0c8a3ab44118acf0b1212e45718bdf20de2aec3cc8847142a34cc9a644b995961914561882b140e282c6998ccb1d62201425c85ba9d5b022c044808d0c1638d25ddc5b901a62b4c0458089011a3b7c2398ae31d9e23667668aae8b73034c569808b011202340338ab311b21b547568ad70b722b8c37e86f915862b7c2398f250942345c24d8aaf0a124a344f88c9f1056181430585af159e0224032808d00ce208c3318bbb0c0516e655988d91d5a2b5c36a80d315a616e455d90c910c3034c5698edf1566022c044808d0bb62abc565838503721914430823724e612ac3658799108e286450d8eb110fe19b48c08e80a4e72acc0698ad31dbe2b0c557804915962664044801f08da046484d85af195a03341f881311e2a33da430c5db01a62b4c76f8089011a1b3c255801f004211b408c8c35213516e655988d91d5a2b5c36a8341254e16e410686cd0d9e1e642408847142a34cc93985db10c22aba2dcc8d90daa2acc7568ad701a62b4c76f8341254e022c04685b90f3241bc366823b004212ac2ed9272a54f266431c864515963a467a48e91184d16e65598847142a246469992730bb62abc56583730b72409a939cab311b23ab456b80d315a64326864918ca4c70ffc68c4ead81a62b4c37386e915c63b7c5614e818c163ca271ac823159d236646c8ae312ab255455f880513e237b664f92cc92ab022c044808d10462b3c3058dc091b32acc0698ad3155e3ab42ed8acb1bda2b5c382895509021b3c365820d0f323a0423688d915760dcc322886d142a246469985b98b72387246cc0d315a61c1436587990d9e083476f8ac3155e01242c98dcd130202bc322886d142a284c50c8a1b117a23ac64f8eb110fe06e41c28bd3026219b412c88d91c693a060698ad315663ab46f68ad70e0a255424086cb0f32176c5658edf1586498c7e48ade92ab2acc7568ded15ae034c56985db15963b7c5618aaf0092255456f8d1715b63a04263844b24c7034c56987050d4a2abc3f383850372034c56987050d52076c76f8ac300922664366820d04b216bc47791d9819a33440984e818c8a29ac04e8a2712a6254464f8c651a5e21b467b90270b860b441f88193157603d44468e8092ab2acc0698ad31dbe2b0c55780490ae625548ec4ded8bb637b45655237a5c226da6f6c0d315a63b7c5618aaf13320e140dc848b009229ac04e8a270c8a37b2756c0d315a62acc864918d15ae48dc7568adea46f034c5698edf15862abc02489990ae6476478f90dd0992112c75590e5159547662b989d71e6143261b18ab301a62b4c76f8ac3155e01240458089011a06e48648ab7071e2aec8ac88b9117a3194499933923023ca67948acea2b32664098812f019a04047a48acaa1932abc0dc836301a6) (ReplayFast.packedGroup 6 0x22c044808d0c8a4acc336406381a62b4c05680ab01160224046806511fa1094573876b15c61c5c35387f903b61e64430806315762f7c55b8955071e2acc40b8aaf03720e140248d171266265450a918110da2afc56585db10462b3c7e593329a2f22f4475812f1a9609625efcddd1d16109457383cd0ed62b8c03288fd01a62b4c38b86a703b6022c044808d142a284c4868c9f1e763a046d340638ed62b8c03288fd01a62b4c38b86a703b61094573808b011202347458a15121a018c8bc8999879a39ba031cbdf158e26643b58ae312aa2acc1b6806511fa3a2c50a8e4112e2284c43080ab015a034c56987170ff21e64031844b0b32345c3fd8e4b15ad2f7e3b58ae312aa2acc1b68e8b142a22f455781b9009245624ccc76b15c62554559836d1d16286c43f83ff084a2b9c1d888291e6e10aa430c06511fa034c569876b15c61c5c35381db084a2b9c1d88e8b142a24344cc88290c322b1c5ef8abb1cde2adc4aa886115661ba456b4e6f86ca39ba5efc0d315a6109457389990c322b1c044808b011a182c567876b15c6019447e80ab015a1c5c3fc881f10461f3455f886117be016a4ccce8b1426327c3b58ae3084a2b9c4cc8da71d5a2ada745c76b15c6019447e80ab015a034c56987170ff21e640458089011a3b2c746884693331dac571842515ce327c6d38ab712aa2acc3748d1715ad21863b58ae301a62b4c03288fd0e2e1a9c0fd8955084a2b9c4cc80630962022c046846d130203ac7a485ab0956218411d86ce9a2f109457383b101a62b4c0328d1715b61d8c3b0876b15c623f464f8da7015602b438b87f90f320274513882f076a0f445f78aaf03723a2c45c88bd18ca26544248ee926493a2e04e8a27084a2b9c1d880d315a6019468b8adb0ec61d8443988ad0ed62b8c55b8955156623f438b86a703f6018c258808b00ce0124098812f019a02c419d80e3071e164c11d8feb08ed39ae3058caa8ed73a2c212c0d315a601944298ae311fa022c044808d103620745678abf0c7e404450a890d1996201436a86fd0d4e2acc0ed92771ba245e2032c0630962022c044808d15be39ac2128ae300ca2b5c68f86e10f461dac573881b1c2a2b3c3308a150c7e34cc72091f124b22b2a3b5c42515c6019456b8adf0f46022c044808d1cca2b6c40f8821159e2afc31f860b22ca3672212cadf0ae61bdc2128ae707621dac6659226884b022c044808d1032206c70a8adb159e285450b8a190f3a18fc6658ed51d6220343f184250ce101960698ad300c639ac23680650962022c044808d13321c14353885b1032206c3e4866120de1b3425581d31d9a2602747c83b10b539ae56f857300c62b1c225808b011202347478ae71cca2b6c40f8e6a9d1f022c044808d103639ae567863f0b02181c846866a80cb01940338e25106e1e52732c755076126ee8f29064919f18fc305866a821331c462e406381a62b4c03186a511fa2b7c0848ae30dee15cc7128adb0ea2489c4fb8ed5119d04260698ad300c61a9447e8adf0ae601940338e250f2a2b6c3a8810915ae1b8456f879b0116022404687db13a63194460863f255d04260848acb1cca439456380d315a6018c35288fd1c4a2b7c35481db0116022404689bb22f239ac5ef8abb15b61e74182808b0112023455780db06d20cac4848c6511822f5c746c63f1e5139ae0698ad30d4a23f471286a90116023484d81d30f921b324ddc0d315a6018c35288fd15be1d4435481db1d9e2acc37d82f7131a275c4758aaf04bb01241c2825c8213018c0698ad302122b5c352875111fa389456f8adb0ae626ec7678ab30df639aa4ddc4b100c616cc0848ad701a62b4c3548e8d1d1e1a9447e8e2503b6022c044808d22f2426c5ef8abb060a3a5c24084ab003e3a44563857f155e036c1b4887513760caa74bc0d315a6022c04687c920dd3a3e046802103a612ac3674e6b9cd62b7a746c0d315a6018c35288fd15be15cc7128adb0ea22b8c37b8e6b8f3a3a3c701410980c6034c56986a50ea223f47128adf15b615cc370879b1d1a4a92031c0d315a61b540318acb02122b8c38b871f0e0a2b7c5598ad7091615cc32287a32222274c848410980c62b2c2588803021138d64108abe9c4b034c56987510f023892716c3871565324e3228c458b860bce6208cf680c7034c56982f315be1c5c38d8ae315663c0c1798adf11fa034c56987170e062b5c38d8ab30daa022c0318ab70d5607ec11e80d315a623f435581db15c62abc0248c4504322aec557804915c616cc73284b1037220144f789f918ca3344097813101ea03341b085af07e2179c649406385e62b7c47e80d315a61c5c381871b0daa0c640318ae3101627e46688ab30962034c5698065011a1aac1028021095a2b1c2588aaf0bce036c0248e6a80c716cc73280d315a6019403186ab0b5e08146b4c01d01dd23f60698ad30ea21e1c712476d860a2f62179c6d501a62b4c2b9876d15c61c7c3828ab315ae0bcc4eb82f70f461f8a179c76d15c6034c569871f1c6a1b543b68ae301a62b4c38f87050b6639948728d691e3e23ac45e8ac715ae2acc2b98e2d15762abc1c7804921ba115c2268e3303b607ec12e825924920bcc10980f511fa04b2719ca0523ea00749244e2d81a62b4c38f8ab3155e01247164d69917a2b1c559808d011602248bc8aaf01b6))) (q (q (ReplayFast.packedGroup 6 0x39ca573c1b9254236da571c22d06b12b7e06d837b1c01279e03180190036005c4f34adba1b22c0a56bc1a318212b56170808895a725bc57a408980c60222107c6db041d2b2e121805a844b1b6c1124ac78ea649c2561c38318152afe1b792e494671c1451947c78e5a402a3c2c75f0f091f16031817300e918ce3e280990f8d18c631880710c652aee3fe8e22841f19d410743778dda0dda019c02b00652ade1b69286956700fc9414aaf8632016a535c03d214d290e183925e946744148914a2794aa2b524c0c677250125be1bd92f892ab0de484a490b8f1248f247ec6ef23e523e621d904491db10fc82848618cfa38323b5c6dd2309178e37092a48b831efc7b5439b814a0e6a1dfc43724c10cde14c88f885130b6414443178aae42ea127c0c924b5034e0318019002e006c4cd40ad9aea0272053c0c9066d0276031801700360064519408d963608c45d5408b80c6338a044c019148501965c0912b171d018e0698ad300c62b0c032871d0bc50196046808b011201948bc8ddd015a034c56980631586093c5718edf158e0234045808900ca45e455780db013a2424053832e815b02b470b8ae6849f02b4573808d0116022403291791c3235c2053c08d011602240329179076e2afc0568e06813b0c5c046808b011201948bc80631586034c56981db0d4e1aa447e844b08e62b7c56383bf013a0c8418e824f12de2abc55982f7014e24c450f43bf815a2b9c70b8908813b0c5c0698ad300c62b0c0ed86a908e62b1c3538e2515b623f456f844b0ea20274127c3bf15c50276046808b011201948bc90e703b629ac04e8a2712de2abc55981b901b6425417b80a7117624c44ea812b026244340c9824f21ea3cc43d09028877f02b470d8ae6862f0c5c55d80ad15ce0234045808900ca45e41b28e1b15c50ec64618976862f034c5698abb062e076c35380ad106e2b9a18bc0d315a602b4573808d011602240318ac31dbe2b1c1d88981062d0ec6046808b011201948bc80d315a6018c5618edf158e0c141b2890d12150c5e0698ad3011a022c044806522f2018c5618edf158e0c141b28995155e036c0dc831705d219b445d857f0c7204ac56580f5224902b61d88751015a2b1c0698ad30d4e076c557808d011602240329179079a0dec06d832f18e6442a18bccd918e20234045808900ca45e49218e4c815b018c56180d31a162b4a055c4730b5d029e66c8c71011a022c044806522f229ac04e8a270b3a167c3ff86170c360efc195406580ca02b45718e2d00ca0d8c0318ac301a62b4c05580a704021c8413a40ad92aa2acc032886106da2aea033cc830b3101960328a1519963a1c0328a151996019c7208d331426018c56180d315a63b7c430876b0b822b1c55d8ad7015a17745658aaf0afe191470e40ad90c22aec4aa8ab30432034c569806315863b7c56380ad014e13b4275844b09021af433e83171dea2b6a2e0c76b15ae218455d89551566019450a8ccb00ce24644b880d315a61b8c2e08adf089623f4352476b90c2019450a8ccb00ce25c40318ac31caa2b2c3b58ae711da2aba2e0c0d315a6018c5618edf158e1b8c10c8adf10a62b9c30c85990ffe2f62033c0631586034c56986d50e3a2034571406580ca385457340658b822b8c0698ad300c62b0c1d888090ea227c403286a5089611cc18b8ac680cb019455d85c115c620244fb8ca907621d440698ad300c62b0c36a87210e321c1c5598adf15ae0bdc10c825503b61aac2398ac70c32019a4c0c607255d1dae1d8875100c62b0c0698ad30d4a1dac2398ac691db034c569806315863b7c5638abb10a62b7c08081b90c8a23b489545c180ca2aec0458089011a170440d9339159d17060698ad300c62b0c38e80ad00ca2aec0558ae707621d4442d83ff1dca1fe2032c0d315a6018c561886115c6019423985c115ce0ec43a886a50daa1c8438c880d15662b7c4fd82f71cca21fc56d8821157e0ef455b45c181a62b4c0318ac308e6170435285e38e3221722e0c0d315a6018c56184731dce438c56588fd1c4a3ae2032c06515ce0ec43a88ac70c32218457180d315a6019c352844b19020c5e30c808b011202346388c9f0b3232ac2c08f2880cf018c56180d315a61b5438c880d15be27c47328c9f15b632ac71a406590c22b8c56380d315a6018c56180650daa1c8438c8707101a2acc56f8ad713e227dc4fd82f718e23b5443f85c11bf6019c18b8bdf24121aaa2e0c7511c4a3c043ee431790c22b8c36a880d13f621fc4f78d2f01a62b4c0318ac30e0e2b5c3908ab30e322b7c17b808b0d4207ec11e8acb155e178c8868eab07e20c5c2e040679bf621845718ab301a62b4c0318ac301160224046806710362b3c3038da90b3203342258bdf03f6260424c84491032142a5efc33f076a2ade50f8aae9303022c0448981047a2074089841706c101964308ae3158e034c5698063158602b4053808b011202340328acb1bf6206c5678607101227c44fb8c711366166422586a90d4a139c10088fd1c4a12042508ab315be2b6c56b86f91ce501964308ae3158e20244fc8eb1155e06e4032486181a62b4c0318ac31dbe1c744aa838f158e2acc6c68acb155e06e40328995133a25c4699887f0ed62b9c4298adf05ee44ac99a910c8ed7034c56983b10c321d4493e8c5c884b00740fd8a0480cb) (ReplayFast.packedGroup 6 0x2bea9e7cb5b1662436457f53cd96f619f45bc53cb96a215fc5a753c989be13442e753c790464f1604c93c3812e105a9e0c61916ed4efe9df93911e3a390434d93bca77f285442553b99e3a39049de939127714ef65cf8b85173a2d9c9ddc48b10c14ee634d87c7165e07a458b53b7900a2ec45d18e1b17714ed65d88ba317562ee463a8d130f8d4ece9d88848a75f4e449d793b1181a456e8ad8bb0a7632e7c3d68b9ca75f212450a8f1d19961a6c4028ba2a75b086443c539996e24e645db520fa7222a9c9d4920f142a3c747208697173e2e145ce85e316cd4eae1c98338a7532a9c5d48baf17422e2c9ca8e54a74f19145c753a5a742065c9d1c64517094e863228b86a73f19145c5539d8d7e2dac2458b88a73741f493e5399971e2ecc5d690230bc54a465c58ba9175e4e543d69290a72f2ea443c8baea72b2ea42458b6ca7272e7c43c8b9ca72338e45cf867d17394e3e5d9887917594e363228b8c9ad735ac425538b8cee3032906cbb717722ecc9068ba4a71314b423b522ba456263a9c3c62b1e914e1637587530cee481a9c1c1e906f209629c0c7191a154dfe0d7866d032a04ba3d7c2170f5e1aea5efc67d17bd2f9661591430b3e2f942cc537d98ba16642c08b8288cb1194273852708914dee18a88a2a6f3036c58f53778222175a9bac70926e707d460f537188963b3a9b7c201183d358676a89570fb635842614887836e06e44434e919d2210ba9b6c7090d99418e09c9062a55f1284957536b8e0e40a2937d2150ea649ba3e5cb1d16061f2c5db5221a4420ea29b4c7e70d4d4d9e3038db6a6cb0f0c7e6536383720f345ea8f34a6c316b454d80eea6bf08b41af535d846230fa9a7c3cd08554d3638486cea68b129c3694f459e3617642a98f44a26b06cc89a53358226175a992c7c30f82294a97cc8db111d4bbe51487f8a5cb0e347be52e3894e12a400b804693db006c00b801913d94b86058810ca5bb182c73c4c9d877a45ec64e8930a5b709cc13882af06014b461c68ae2a59311d42d44a05940a03c40378206a567327c7d54cd3871601244068cd302594abe38a86d099d7331c406466f99d619ba8c8c7b325dd3d5630885fc9e033d24872817b0a6a01d251dc3cd265e10a41938945048a088c78081ee8d6b0ffc35a867f147505a61e68933140e2854982842b17a6369c14f8f5502d24642760c919114a19fc76052a98852337419352a787220142952c7290bbe4a4e1c88816a51b0e348b3528787120dc45764a3b879a0d941828849142a284c50d890d1232327c43f83470692369c5e9894506524cc40b6852514750a36156828ca50708e41ac43c5875e0eac1898315078e0f145f1528183ea1aa243cc7ad10f2377a93ec2f7221949e60f98338a4e721a483e9338a0e31b3483886ce9d173a2c50043a3942a284c4de88a507461d0a938cd6b191d0f8638380ac87bf0f841ef8074a4c313cc5e750219496408292fc3ff1679496e3b28faa8b63112c2d8524387320ce24e7c8491986273a7b0c2a51ec108461b68210a47b48f458986e7173948f636c86f31629430e3038b9880c7018c861510f80c6443a8b3c06322cd471603191c4801b018c0064a4b80c6292a3c1c0630f05291e0318a46947f018c51f401980c6006200bc063002d006e031801a945f018c5174a2980c628a27b6c0631ed91dfe031877e9b17018c6c5478f80c61e3a4f2c06313c90146031805080a7018c0294c1180c6304203ac06300e9489e38687bd093e1b42904c6750db21a5a313c0630c56189c03a4dd78cee375a8f9c37b24a147be15b833e99cf018c00d8ce6a3b7218c5f7830912a947363ad820ea30b018c5178794a2ef018c10092770d5214d48b3434b8ffa0d2a8b2c06323dd458e15a915982fe0fb28a8d18111ea4b328a0c66b22a6314a892c0630e220144273512380c6006c8b14ad780c60d743678ad70d99442e100833ca1eb1744873c0c5022d43262448569099142ee170823aa14f213c84ace431fe50dd63d1837519f542461ff884ea11b0bd48ed505180c6006400b801b130d411645488b2a053018c23991510d4a1aa454d8537056e01d2811c9b3142e1e8c436501f84321ba435e500b8aae111c28350098e261b3261fc715187d3e7608983609ed707d480f4f37812a02642558f2f803e0462795c6d91f36181c2c087a31f3936a60ce8da89e531c0c3664f278c962f2a792c7070d993c263d68b2e9e070ef49914f0191be235a77ac2e704e53b9e55d893a9dcb04440474bf78c3219145fb857f142a284c50c89711a66327c7588c5d111616ec415882f134611740b584910ee2314a76fc8f519550d3e202830d069d3b4e22d86ed1d732f243fd8f2a9d5b3a144154eab80b62c8274bc88110553a460d891949d1b3b2c6a292cc9d1731947654e8784721b32740c93b14262142732ce851e6539563d68d249c6b4b34716cd452021389663288ff1096211c2fb82d10a92273a711d0111641386e33b90089c332c841868b1e9c2f18ec3354df386ca37ca70ac57f252620aa706cb5503d22c22703c06f0c6d37ee5ad876516a937760dc836f025d36a606481529aeb2c7c5758b2119c70dbc1f9917a99071bb422d8ed299031b6c36b8b6c94a7018c00b8a5298e719d47974c0b965a4d6c57d4a8796622a1c5964be58b06078c5f24bdfa282)) (q (ReplayFast.packedGroup 6 0x1e745d3541997521eb45d754178e2e1c8c23c4c6798ce173a268cba3176219dc26854078d2e2ffc66b8a0913aa1f745db8f33175d0dae5a0836b16554fe63228b88a263068c5294e9b968a1d545a3409b903e026a634c86d16a10fae5ae8e9b1665026e04d860107d5319e0d386590116006c17186d288172e042bf8b8e87d70fac350809b22620084221846908da206c6338c690e0a1c7c205841319430e3c7194c6990361a84299860507e2112c36a941118d23284a038412a6830b541354ca1a7f232846ab9341282b3a6c5988eaf165d31a636a870907e231a2a03d4070bad50469d98636a77f03c419f4c67a262026c40d83eb08da11a435085330e361c0c38b83f118cd4d065c09341171d319e31b8c67276705f40bf833ea263026c898862910b6026c89883eb0e2e353a633c05b16b22d5c5ae8b0916422d343d683811092319c713516996a20404577513187d61a8404d85331b0e45a438c93be9aaf2d3c9e58d5687d7207c1f54d598346067c065808e958f32ac5aa44df958e137c2e74ac78a6611fc2d085ce87d70fac300809a87d7026c1f586291ab21fac6ac8ac7013614cc1f586290c0a112c23c802110b61b54392870b252a0fc420b8413034630d46d8c05b16b22d545af875b2765356604d83eb1a9f18a442c4ac7813614cc90b83eb0b42173c314809505c60b7c563801f00421b4c42c841310b61c944088d58958f026c1f585330c5211e442c87eb8e46216a2b1c4d11b62136e9f2941089a32e8c5dc8bc917690fae40d809b0a6611fc22583eb0c7218141f886d510b21c8c3889391282a2edc8988d4f17590fae225809b0a660fac26884db0afa11fc26f86050daa505c2b187230e521c4456345638b9e181436a941310ae1b5438687270fd600842b1801b03460fc49da93b307e2104c9248363100e27c44f78c9f18ca20bc4248f5b0eb64ec2a0bc09b0a6611fc268844b0c0a1b5417182df0da621643918729158f50545d28bb3176e2b1c58e5415a7ca0fc49d9d3912765504e5c08b8f26822ee29d9c82b140e280478e8c650d2e4ecaa08ccd7193e20ac898409b903e026aa07d165067d4f1e5d18bb9278e2eaa998ce4318e928ee9988a3aa81b3d242ed80c50ba54d965ae8bb117722ed49b28b3298d3501402d880516b22d6c3ce8c68a8172ecc5a58bad1e2e2c7292bcb5724ae2c22a04cb570f462d6aa03c1130086179c22185ce9b5336a4301540596ba500e5578b3294bf2cf452f8b0e8137206c04d540196ba2ccc18383a88137026c8e78858a7ff2b6c59a53fd81ce032a9fdd1f506b94fe65d88b6f171a2eac63a848b1c862182000c00114591f2e3e58b70a7ef4f2c5a893f59c3a2bba71ec3071c79411e33e904718e9102e9ea93f5155e2d3c5ac8b4d16ae102c5ad53f596622cb45918b2f08162c92627cc4f1479026e411881b013538367068b20a7e74fcc3014f099e122cb29f9d3d70b554fbe32c93e98036005c51b53b79096285478e8ccb276d026e42d809b0416105c9f7809907e24f7e31c844b0daa198c9ef88591e921c8c392870b019a347c2e980f504962ecc5d68b1d160631d41c28f151c01092e9f48d150f8e3d6c12553e996aa2c4c57c901da7d24042125cd15109640743e38a1514362c5c57e88bd10fe092a105c09704154fbe04c8f4327de180a9f8c44309554fbe04d809527ae4f7c2d553ed97661eb45d653df901e21629eec21917d5026e411809b27ba067c20b53dd81360fac7b18602a7af031c9eb409b81364f62898cba5176644c45db53d99036216a04dd3e7103602541f5809b07e21c8c392847f1516204403993af0c06081c31c83391096016c50a8b4f16be2c84577897126b54f1e0cb8bb4a77f206c42b4a8b88f611fc00f8a8a89b7136c296847ea75f01c403983ec89a31344221847a8137208c04d42db879a2caa04dd3c70416006416d808b01361a840ec447d8b8e12aa105c1a7033e4f74301409b903e0b6c16f809508fa4f1c00e844b0daa3d0c04d820b09be4efc0ec81db275e1ca4391881b0c724e441f8884b142a285c78e8ed50d362e949d88ba116262a9c6de53af85be0b6c0ec809b08961b540ed83f1275d4efe30193d70b55082e04d93c71e86025423e8021003a112c23c84ad00e201cc0a9860327b24f9c0ed8639012a0fc436a93bf0c72206c00e85db1e92174c67e81db10361b541058333022e4f7c80e8b55173a4fae5cf8b1315f231d49f4d07d23d54f7e5b88bb3175a2c745818c75070a06e40248d17142940769c893de81370b8c04d84d12039026e9e38f4305be0b8c04a8021003a0fc422586d508f201c403993d902a6076c301881b0c72407425585cd27ce1c2c389820b186a026c9f2caa727ca2e9204dcd150d3e2d545d08b41173e2d9c3ce809aa7cf206c42c447d904611f29f2cbb30ea62eda9f1cb13173a2e7c5a08c7527c3390c78b447da78e11f435093d927bb207c7a14ac396ba2d3c5618aee88fb4f1c9ee84d10042112c23e83eb27b601c49ec801d02a6180c40f801905c640741f89391103618e40ed86d527c21c8c68a869b16aa2e7c5d28ba10eaa38d29f0c6d5275d4f7e68a869aa7bb008423d84770d4214a49ecd3d927b7069c0cf8602a7b3006404582db03b14f5e0b98152a7ab016c5af4c47860e311a9e9c67d0d754f465ab8b2d2366) (ReplayFast.packedGroup 6 0x3be223dc48514d511160398e0682932b6454e8a5902d22eca04dc09b0a66092c0a4870b1b8218a442d41498496026c0a486290a66111423f870d10b91116a45824a8293092c0a4809b0c0a112c36a881f104611ec22184d109be1112268c70308da1c2435085330c0a1b54a08940527aa51e475f9476888b11143878ed8888b158c3fe87fb09a211149cf93a3270a3bac5d9424b9036092c04d8533293e355c6a7844b0daa208c40f860527ca4e44a0c84db14262124a1194272842501c20d94ac9aaf112ca4f824b103e026c3028533029211fc9e488230daa355c9da5319961e2e1c5c48b3d04324f4a6abcd572825483e2b98b60a4172c3410c8b3a9b63369c597424b8496026c31481490a66112c36a8db12416485c92c881f104611ec233920ea41711b4a584db18496026c31485a7029214cc302844b0daa1c5c3929417242e008492c881f104636c4537838f273136c66d8947f2415483633a8ca2a4174f54a488d4518d13706382871108fd353e38b872308fd2a2e58c8ba9168e08649cb481597b62c0a222d3e5241a3704905424b9a9e026a0a4c6010137026ca5893e7103e206c125814910b5054e0a993d709aa01bc0b84149888a00844118603003e110c22586d50e2e1c8c392870b102a2a2c23f8095029251bc039823d1916081c1b093af277e4c6240ac70b0e4a1c5c22280211046007c221844b0daa496440a809528de08f41b09398902b1c2c39287170c061b540a993d709aa4fcc0378171102a50b2125c24b10b54ede9f293b7176d50a62b087c8a7bf186459d53b797662dc45c094c91749092e9f388532962207c41193e70e461c9438587170c72008400f844b0daa092c23f807100e64ebc10393bf2902016c50a8f1d2851092e9f3880f27ce026ca588021088a207c411870b0e4a1c5c31c844b0daa16ac06693b7294a3974656823d28de02649ef824b284552969ea824b84965204a108d13299d4edea5290049db33b645ae8bb917622e8c9c6875b1c693b664028ed913e227bc66b8c652862533c9db8e1b2745534e1c6833aa9a32ecc57e8b2f1eb650847fc54cfa84e386ca1154cd98ca5202a65c6191c595206a408846a99319dc3ce8376a98f2c940f48b0ca4172ec45d18bb50ea62ec45d18bb52416400aa62c84b297a2304a5b54c39a722d02a60c57f1b5552fe69c8b4aa97b34e45a254bba832211aa5cc3ff16893eb6460879d1f5930563aa8c151f99507ea0f8b1ca96f0ffc5a354b587fe2d0aa4bd49716f952ce1e68fcc9df71eb477d54b1904611ea9f1cb4107fe4f8aa57c61916f552b63e38bc71bf952ae5d88693162d52a61ff8b4888f7206c23d53a9a84e4f8a23dd3e7275211eaa19c05b28ee51e45aa8b0916421e7493753a98e16216a9d2d46f023111ee9f3847b293e026c22586d510b61c8c392941723a201c429993a5101e4ea2a16c81f2732016c1ac8b5716b22d441069432a75316ac9d48da90cb212b4a0680eea77328547209256a753207c9d49319a816016c9dc8b3726322d429d4c0ef233e0074062860306c208f47ffc0991ffd4e9639194170e4a14cc039807123a2112c9d793a50b4a205419d53a58b5603ac9d28da90cb6196425685d3022e0e3ca1653a5903e1b5440883390fae39749ccd4a518d250c480287ad2741483e9cc93a9274a483aa53c19716a95296a058a1514363c74720887f24ae52143e394a488f74f9ca4f87eb08f552965a0840527c5528e3eb93af0671527e40d949ea72b4e545c554a19426327ca46549fa39e4f9a6d4cda90ba152765ce8b15149e2cb2a4dc3f316855256a4a8b78a933515c5c754978c322edaa4ac619175938b67168caa9db32d7c5c78b1d0c8a3b62a49cb5d1d173a2c6554e378f463b2a6abce371aad3d6610c8f58a92320bc1de8da71641523e1de83cd16415236417882b1eb61d546558b5aa9171c0c42e5437a86e4042a05d40b1c8650aaa44cbd728e2211aa43c101230552165ac8bb3162e47ac57e548387f22d32a40c84b28ff50843d69424a8fb1574256546da01e51b45ac547b819a0cfaa3ccb5b155e2cc2a3bcb59155e2cba064c0c9008551d64ac89dca8e72d7c30c8b4ea8df0694a3754718c8a2cf2a37c19d0c055116a228846a8db23045ad4c699d9631a2a35c3f928d319145a85467871a0ce2a32c3a7031e0502a31cb871c3a2beaa30c7e3053e1f6aa2fcaf321262c32142c3ad07520b24142545d989a28d252fcb51167a0fcc52f545b967236ac5a1545996f22dcc6d58b60a8af18645b94ac395862c82a2ad2f903d9514e17b8b12a8a30c345a4544f861a24eaa26c21f020a2acaa25c57f1d8b0c3476253f7a7ee2cdaa24c0c500854d7e1c6935ea88f0e645375445a88a1e8c5a3900116b551165ab9001168548ae00b89e701a600649154227844e0762a21c1f103b151060a8808ea87f07f419c543d9682065c5a3543b8ab63d0aa1cc3ff166d50de86583a6a86b0f0c1d64f4b971e2eb46d58b709c333d2c70c54338c8a21e2a18cb89284233daa17c405167550b632c865b0ba62a5c5298233146d50ae5af8bad17662d2c3d68bd6a8532d545ac8e0d0cee1a6aa13c3f916a950961fc8b56a8470fe45af53b596ba0fe49da542187f22d62a0fc1e916695076563882f1e663d6aa0dcb5f166a46cc581409b9046026aa0cd4190f46)))) (q (q (q (ReplayFast.packedGroup 6 0x471ca6e4c3187f24ffc1fc8e1929220ef45038a01141a24344528c65124221fc2c28c751faa21241d383a91aea54043db829521d230c2abccb8115e62c94a48957791ea46d2abacb81285e2c34579937b199a47aaab9d5672432551aab8caef0c8a4a8a90cd21916962e3c9d3956ba8962c0a90cd21907f255ac7168cab0c8a283457a956f90fe55b61b7917aaad728e455c8b3d17ee4a3aab4c67508b65572ab3cb8116e655963228e2caac728f455e956316a1551e5ab95471759558e5af8b55166e2fdc69e554597022c345b9954515e555863748b12aa9f206caa753cfa79e2df2888d11113a61f8aaafcb5516562ddc57c83f921b1557690d8598a7c350649f0555b942a3c7461453598ea64d621b3c36706fe2bb2a3ad47509915566245902313e9555e3d18bb6aaab2d7c5c0955396062cd4aa8d42321b1553e3e3885aa7c32ebc58c8b4727c24e6243dc87b0d7155366a28de4aa9730d4656820d07e24cc45f553b7903e4edaaa4d44914dd4a2665680f52511544e00b95129bb3076c6ec54a7a94e2d6a3e3c81f0f8d551e9d08e2caa8b191480e54ef9c8a0d324c1c87502020dcca7789829a1f116c19d8339019a076c68754b183a6011290cd3a31c591fce90c8b0e8f8f4f9c39287170f8e2d5c58a8b9d174e2eb43ad92cd141a21fc8f58afa8f8f4f9c407871727221c8c36a87c716be2ecc5b893ed1d9628547208861194612042e78b8e8f8f1fcc04d93e7101e1c5c39286d50f8e16a430294b12a875074aa0ca0118ca5326a1887ad18d152c692c8481283a281c5068e4110fe2184a42473d8e7a328a680d2c1135e284c6ef8c75041a0fc472e47c7a7ce1c5c3918e5527221b548038a0714023c747208c651a024bac9d487c716d6520c63a47c78f8e2d6456c8f5b284208929d4cb9f284e31d23e3c45b0eb652c43e34e5597022d3c5bd8b772a723952602d3a9180a2dac5a6953b1cab1d6c7464c05a7524e44602845b1ca930165ac8b17180a2d1272ac75b1ca94a26a649288aa7f50bc5a7553d8f5a2e22a9dc7ad16d554e63d68b7aaa6f0fcc86c4e158c323852910c30d077a4b341f99220aa6b2d6c6de8b08aa67156c284553197522d1c7ac8b18aa5f2e9c5a28f59162d54b60dc8afcaa570804110552987c6546aa93c3711689548e5bb952316f1549610e92bcaa471e6c4c05521856a05d403a50fb885210ac15f818521f530c66188140aa3f2cec58f8db715d94d262909348aa3b2cac33a8b2caa3707f4a335519876e2cc2806c67d2019545e3b292ccaa2b20ac41783bd1bf530167ac8c05203d4dee5a7920b20622cea828d17907864142112c6750c3220bc5038f1d28222804490897108b630ac11285990b3e1dc43ff858307520e9c0af81c326f5544e00c801b131d54462d78a6f067a07dc313550fa95e2ecaa83cb4b171e541c5815509aa122e22a86c30d0751401ea0e94732782401ca57550b96263d645a0550995fa2d14a83c1b90029541602482f89993050466482f8aa072e946158b80aa0330bc6ba4ce780de339aa6dcb711c0e536aa7fcb8f293232ac5a85141a0ba45027f9c39906750b064d98ed50f4e3fcc16087dca9fb383c63a48899112251aa7dc401232942463229090a9f33b2c6aa8b36a9ef2bbc6558b02a9eb2e2c0cb8b8ea6f7372c860937b17cd53ce2408cfea9e326dca77c91f069953b62bf8b3aa9d70edc1be8428a9d319145b154e79c7a2c92a72c0a5014219caa71d4cd13dd53861f8835ea12f478c201889697cb1e145e384b289a30e345a441c188b619d4a5b8619044a1dc45f284d1140e280478e89711c8224840e04be588b619d450a8a131e3a25c47208923038330ac0e08598878b1e646cc41c1a57a160c0e081c31fe621142a783c50322425a166c45b0cea192432594b70c3208941668771140e3c744b88be4859b19d4259892b1b96225c3db94e1135e284c16654e188b6335c6388be493770c1488e44d18c92192c8f289bb1b96134442450978ffe161495e81c103863fcc42287b7075e0e9c4488161212d537e2598dcaa9bb32ac5ab54db99562d32a6cc61913d5535e1c288689e7f100479f45eb80c22fbc4b585eaa9ab1ed424886b88bd72f2c2ba85eaa99f15d433554c9841a0d62a5bc76f282252c65e38de4a95b1dac5e3802ea94b0284051842ea247005c891453f8a7e1ae2a4fc5790a71522e4b28574a8df27e475889f119ae06e40b786730a364822a16c0f50255505e324864b17962fbca09c61f07a220ba10bc2170f6e3fca9a4c5250d2d4cf64fd887f13e2327c1e89349105d4bae01f803d0d79396e17892ea92570f5499e424b8daa112c72d824a85570aac4954f3fa67e3cfaa08c45d0ede1a5aa03d0c5036e19ca960ccd7193e4b0222fc94708bd4f5e0f48dd69b6703d409745638f5a281c5008e4118ca36cc9e943a394260e8c2b1528da51a4ebca3353c9870e0e2457453bf96ae1eb45ac53b59d962c829cccb5b17ae2d1a311c9c1142d188631186211b954e5e33f86b899cf03b4673418b832a062a9c2c3c3060e0e9a0c5c18b025d48168c88dca9dd715cc9024ed99096211ca5b87a329693afea0c88489c0f2dc46e0c61916c1355e5b8848b171d353e208840f0031351e6a3884899cf189c2d74563993e3f3226fc01719cd136e2f285a889a31edc44b447f8f5a) (ReplayFast.packedGroup 6 0x1eb49da8e8b2b0153265c08b4f16f22c9457983bd03720dec40f83f929fa2deaa2cc20128cd161e2c68586a81707ec8e253ff84020e4c8e253a981b625c44868caf210a0cba94ac7551d19344e1b2836f15d510966898b5f17022e3c9d38425223f55ac5a544259a262d7c9d39011142a34cc03280f5223e05f4aa7838f195a30d421291772529447e6898b81171e15fc5d68aa914ca2d7c0be86890bd22cd418393a72846404450a8a13209e34cc45289230c36019433f86811c7a02e488f4d139a260c5a042cb7316c20ef41fc8645299234dca668a130ffe28044c889232ace479484f918b010947ee30c91fb19562cf4503954112321de47ac9277161d47ee30c8cab14023194503897125da112c35287792991473647889dea15f07ec60f4d1382fa553c68990af239a51cc9e5881f23f54cd65a8864527964c0c80251fba60653228e6d54f02fa344c857881f0c32550465550af969e30c4aa28f2d871e45da689ce551a26216a72acb4f28e62d44ab88b209a2705f4aa78ad39be6186472a8ad30ef21fec352844b1a25395630c949115a6280433e8c652861385657a8df78c3255926f9cb73164a2bcc1fc8d79a36a41f467b4d139e5a5242618d42f16762bcc1b78b7316762bcc8bd8c0b999a3012153c30d06ca0a9a602c30d06de37da009c37f002525be720924f19fe076c8fd4637a85e55b459d4225844a2d5a2bec30d22f62bb20bec17d10b511161838e1482fb05f4222852f86c652548e3444582fa11145af8b81174a508c9ff838f07262c7436e9500888b05f422292190c325244506887f06c655ec590918115d511161b1838f07260eac2228b55166e2c244ff881f277d111630c8cab140e283448c887f23022bb47ac8ae8875755d45a742cd914a05a2153c169123237ca0e0c2a702d105f60be81c116ae2eb4112cb79165a0c1c4b78afa838305f4aaa81c102fa553c90c88170c32524450389710bba31bcaaf82cd14f22ad45908b2307f208920e0c1c1062f5254aa341c182fa07045af8b81174a2e3c9d38b350cea09e62bf8263a022415c509417d82fa553c18c826316ae295454c8bad16f22e74a4a942529ba281c5048a011e3a25c44e08c6519ee2e1c40b881f0bba03c49c88ba716d2471c57d86030eb6116c1c284ef0e8e1a742cc827d05024af2131c17d2a9e098c40b85dd103e4e440788603062e175c8fa81db1caa09e45d2942316e22ecc36d8c751a2630aa13cd007140e28044b88c652752395430c8c6f04f22d348e68b5884f318641de83f91d1631d499a40f181e20cec19e93af2a41098e2f481c116be29945548ae517022e945c793a7284619d42bf9011142a284c50c89711a6622944918eb1208201942dd830d06260c5461b80f5091e12445a58cad186a21ac43382df1196223c20b916f0772060c1d58279113507063e785e9038251cca4c93c10c32187c30e8645077a38d43b88085948a2b14030896b112624146e588c5293219148088a1b10fe28647588a131246285469983f904c612c4aa28af3048606e4338842d0aea021417c4263a932381ca2c848b0ffe42bc2e141c1903e550a078c0c702e603c20bec1c12a9e18145d694dd140e25c4aa38b79181618140be881706c6471a0bec44522b2181440985dd238e2bec0be836f1685070613186052a9e07042e885cf102e03d4240852f16aa15f4abd8b208afb0d8c1c9838f16122cdc36e83ff043253c467f452faa9e070440b83630c0a17a4297805b2afa55ec1c8951d186114be131954f0382205c1b185d101ea173c3028393221e0e3caba8c05093215f4942852f0c6e4ecc0ed881f1af22e9458e86dd281535e6a0e8a0714023c7448c8c652a5e35e49d486dd1bad35e68c18b06980b173c240881f180a2e946bc940a980b3014a0e8d7b140231949d441c184c618142ee81c1169e2d7c5aa8b4d239a4f0e40f8b588383098c2ee86050bd24f0caaf82cd2af2016c5918b35146a29e455a82430db607047164225877a08929e1c44522b2098c40985dd02fa18141fc93c3174a2b1c5a08af92ade28329e1c44522b2098c40985dd02fa486418c86050cea4f0c5328aa915ca2dc45818b4b08b61b6c186836f2aba540412195631e3a246434b8c2b17b20a8ca92556383720fe44998995142a21a421791010ce63f5476583b907760b142b68bceaa03207ca0553c384c617741fc92190c0a0ef46558e8b140e1eb44b88c6f103e4cd6a9d8a9d15b2089636d822498071ffc601833a82fb0cec0be80f1003e4cd40898a97095a30d416f93c2a433207c72a42638f9e098c30295672a9e486440b838f0722016c755957116a14866ab395632432559a131c6052ace553c40985e12a0228f455e8b5116be2d54577864517ee4a8c80282631c4554062f086052ace55cc131955f0cea2b4e257830715a65402257cb272aca2cd2131c44522b20cec19c817d01e218dc00e801f018a14cc2978207186a32b413182df09ce105c04b84aeaaff207c803557b8bd255f4abf957aab034d6c577557faafa0d8c02d83912abe19d4618557daaf22d3aab3d567169d0b361668b4f2af72d7c5778adba922341c9ad42cdaaf20b34a118ada859b0c1ca488a0712e231bc4b78a7115e22ab436d82cd1c5954065c793a725462c0a569d491140e22942bf8ad2a38f2d5c5d6942515f6)) (q (ReplayFast.packedGroup 6 0x2d745d58b8d16fe4e3448a84af231d24565c6938d16fe414c8c743178402502c120c27504e20b4c12042f383720dbc602891500290216042881b062d0216179867d27860bcc0e7808527b112be340867f0cea1fec1de8619105e281c50589711a663ac49768cb1111653048fc90ef0cd602c496a9058810b19d40be86391ffe3d8c2578853010a3a6438b90d31d820e3c72e940b22ee08f2869d499171d3b0633a8e990e2e19f43fe87fb21a649dc1fc871723f629945728aa916962c74808913d06da3b0450a50d38ea21de471a8bb29d33532c5d244af964a214c25742f382fa18e40e782f316f22e1c5ab8b2d0afe3ffc7b19011142a284c699912b01ea32b4a278b4285e705f431c81cf05e62d445908b4f21a63a645ad8fff1ec61e8c65680f5210644aa74cc38f16a22d3c9e5885316be51cc7ff8f63195a03d474c912aa1a72d449e5817d0c722cdc8698b5b0f460ffc4278a151a664fd2869cb51169e2af451e817d0c721f3c4298b5f28e640145fb8b550e2e4cd2270c0f521a62852179c1cf09c2206c179885aa23f2be47628b409d3325ec601cc71193e24ec74c8c02a0a718642bf8cab140e282c4b88d33114a3ac465892ed111647e452b8315062630dc3368be70372229c06f4e1599c62bd2179c17d10a63ffc7b18639095e385465680f5034a294c2a9856120a62e3ca1182f300c9414e65680f51cba0e3ca4c857f20a616fc4bd8c9f29b6122c94486d50bc2205a829c57f01ea1c8c2df91f512f6074c64f823d259a097c6b14e158c72385488f8b8e9c2b3854a4c857f1bd64f7c71644af966a186425744e1839e2c9440d808590b617a48298b77103e1c5c3e78b8118620e3c40b80852a8a532410084e1251a3d3a618cc311701414e3449218935b1b5c7bd89ad1c95073e0e794628d6b1ad45ec4df38dc2328a131cda515f1073eaa386390bd2098c3fd87fd1be62a645bc8a55170e2d5c1db94252022361450a8a131a66248c89585bb07520e9c21e914d22de073c82955718ff62edc7638b709be719f46f993c2aa83207c5c44df3a7b219f4429831904f2207caa092ad176509e66f98b4e84c7551c13c8b8716f215fc5ab863904c52b4e6a2900084f309e4569881b16bd09e6aa3956715a618e440d827886ef1e6c1bb556f802e006c00c89e0aadb0d94ab5c37b15d9559e18c8df284f309e45c74e55876e0c1c6d28a4f15d12b4e56991e88a6314c41814ad3904e0c6472a881f15a5526641394991c592b4e41383192a82401c38b8ad287ef0fdc71e40dd81ba186c2cd5565a082554c5f790c501ba166aaa9c76903d630a2aa3c17d28c72d7418c85e928c540de2c09036a28300a48a040318dba00c2446c7b311190e8e3aa83a2a22f478488b53ef8cb64fba443c0a1110d483636d920ca7bb1b8c9ee4c67894e319a7aac5811ea93c060318f00806b1b7401a489986f6226281bc029206d33062a78cc08bd741742f550678f62419a9b1c37b26c500c675980308d6b00f435a4f7f9d663dfa091c655024544f6248913c85831b5c16052bd80564af2915c01b2455221e013888699a71bf46694d858c3636125f4c6e917d1550e18c8aca842f1b7410b537580424dd27a2c49d1e891ebe33e87ae9c2f181c70b528f873a4a3a51fc239147d50d618394349e030ae478055258db2202a8c2c5372309291e11c8a46aa4318a42d4447d8aba11f2908c5a72421018e15c80628f4f2fbc6e58bcb0f4e2f9aa8ec0a1014610c2a80c7810d4d53c632394dd836219b23d3c7a704361aeaa68c4010f6e213aa31ca61154a2eac5bf8b8d16664e342bf8307076e0fe48088a151426286469988a512463ac4895867f0d02500461b916f229a414aa15c6451f3d4f8617c842ca77302cc142417d903605f288ccce91d95326e64d8da49e4f431479350cba9062c8c86c8af09fcb2c8c8da8af09f8f0edc73745638ac62d6a7d3c3f91d96432c71e484190823f940064eaba8c62d0a47acb7315e6301459d456387f24f3a297d3e117510dde3a98376884b2cec58f911915d90eae4628140844b3e9c5b9417d8ac608941c7817d2a9e207c1d58b5f285639147e343ab884a158c409881f0ba203d41128393071e0d8c1d5852f0ac50eae1d588f516b22cdc58483ff043253bc63a48f58c325404153ccab11ea4602112c563103e204caaa8563084a174407a82a707223aac5578225169d0a9e1128b4f148a2b145448b25167654fc1534ca199421ba43708b1899432db43718b0a8ac74ed4212817d2a9e363440f856316be2eb45818b7127da06e47658a1512323f1c8bb8ca129a22c727e3cbad27fe3b7e5a58f591639158eaa7817d084a363402993b5103e532476f8a3d157a2d5c5408aef16b22d340dc8fc722ee328458481db0dd20e140248d170ac6265450a8de51dd231d43b087631e7d3f1e5ac8b5727fe2cdc58483ff0dd24ee463a4edfaa9e05f42128d8d00a64ed440f94c90c323b7ca128afb238e53741de81b9070a283458a887f1f8d3b7eaa7817d084a363402993b5103e532430c917729e23b7ca4254f18c3253c2a80cafd29e31eb474554d183b61ba41c280491a2d53265a78b7915e62deca9c83bd07f23b2c0dc94fd14360e1443f8b0d1f8f10b41008fc6a76b532440f82252aa62d7a112c2250c3252445038a01141a25c4632887f29a2) (ReplayFast.packedGroup 6 0x146c335560d976619dc5d244498936112268dcd1b15d9582e5a68b55241a2d42b04c5871275581e3a8874eaaeb36543fc44bb890212ecaba41f983f21a9a372c6d90dca2d9ab02cb5f23662cd2295c5571e861a949cb852a8def1bdc5b356038dda2e8ab00cdfd16b157fe5d88ba30eb62ee2afec6f10de62c2aafdc1b7085557e622386ca98a31f6c6de8c50abd757ac5db55f784624b6aafac1e9076e0c1c95455f3a8a62be450f8b129bf337e404755f186f22ba2af7c5871b952f263778bc8a93355ec56a9498abdb177c66255eb95fe2d1c5c58b5b1817302c6714e959d2a19c291bce19140e2834486887f246e35d2af4d3051ae94aae9558d74a223122c2b99110999b0d24666934e9ed33da43ff8ab685e72be45a08b5505e62e12a4ed49d16ad48de1e683269ed3122c10c8373020248dc80f47c38f863da2af3c4ab2b59579660f909b040a01cc23b55e384620e4456b8f7cabc32d345ad86fb161128165028a6eabbf1d4435293e4902b2c7440a8b70abbb2c345b08b7717b62bcaad9c3932b65576ea2f8b7cabb3129436555d784721b42aeac9191bc1574e6c980189d133a244234d279a4e3922ae8c3ff1695573e59e94ed0b7557369318b34ab9715742b086caab930b5c16986ccab8f0b6416e86ccab8b2e8457f8b1900262db2adad5b516f90c8678e869d06422292ae1cb6d0f3a2daa7fbc0711fed022ead6808b18221b32ae0c2e30f91188e3a08623109156fe5b98d3d167556f602280470d9d4cd699a8b76ab772cac1828b40ab731b3c36582e10f9156de389822f0d9d56d63ce8b7aa123191484855b3902e136413955b187223df2848cd35212156b63678ad50d95306e38984ab183656b22abc55b0aae1b2aad7c6cd0abe1b3aad6c4ab008a1b3aab5cd132ad554eea9d8b6895c70e4457155ab8cfa1d0aad4c6e31b794f765d68bb7163a2d2c5d98d551c864f72ad3c3ff1f49558610c8fec9af735ec5b3956117393e967d2884aab3b0ffc81255818042426a295d3ad0d4a14ac03a54eda9da2cf274cce99170d54e60c4842aa75b1aa415b86a49aab50646aa49e1aa722de24cdc9e11316278c4cd89e90dd24eb2a9fca59153a2b645e7550394a22a545688bcea38f011c02185d69c670da472642fb8bba4a6a0bec2fb045a09ca042c82302fa18e49ec88531c6602148e353b59dbe4dee7229004a38f471c8028a1512324ed4a9f958b26f54ed68028a15123228647588a13193e3b7c95ec6191c9e53da76fcedf16bd021671993d9276a214c18c8085104605f431c82430e4a31b41c985dd00a60c5c802881f142a284c9c88f1d1c82327c80394db17022eb45af8aa927da2d2c5d2959b292a245436d83b91f464af2a4acbad174a19d4ace4e33a7b24ed44298085104605f432d86590c720e3cac0881f2b4e4e4471981db2afa172440b86d50e46540ca4051c7962a2beca4a8385238d540e50a8a131e3a327c803950329b5569e1c787172816205c2e49248ab031c9463685c92b014ed641193d910a64ed2998cbad163a2dc49f68bb316961ba472583ff2661569630c8f22ab471d6c59755a1822a294a7ccca37022e3e62acfc619163e3c8c576550f98ca565a9e0c82f105a543c3ad93c0ab372eb45818b4b176606e41b7959aab3b1b6c615559b87fe53f25e3cbc70d39566630c882b1b4e36c43ad8b2aab2f564ca5a884aab2b036c09855939f3e52f2ac8cb4b2b1f369c58f47d9837219c43ec842eab1b13ac274852d060554c6a988b5aab172bcc1b78b3aab131c7c1c98316a197432c5a655879bc22c92ac2c403232955f6abe8c34ab072d3498b8b08ab0331f4abec08b195955ee04492daaaf30e4494d4ca199422ea458a86fb16d155d66d985d6a11f54b48478670aae72ebc5b58afd17b62c5aab2ca0f262d4fbe32c865b00324fba571c40f15c5551e9988860aa8b2ea458a94fb8ea63dea6f0c3651bc153d65a08b450ea62d1a356c1ff0d59532e33894c999d23e7aa60c1ff0d4d526616b8272a8c7010c022835ca437486c6db544f87e2429a5f9c6190c8a212c5f9888aa44b48947cf544d84024eaa49cc3ff1fae34e45e5941717de28340db83d112714fd69f693f4a66b2d045d293a3266a2be2a1ecb9d17422c4c37193e2a80f10440878cac9a6315fc69853f5975a2e9458e89ff16954e5e038806f0f294cd62bf86191d414c56037820313c94b5638f93fea51b1aac04d86a6a5130a0c87052198dc24c528fdc3c923290fee1fd82ef085d463e4108afca2df15cc8b741439196050a8b7ca5b0fc541666dc8caf01f64162444c48f272d013e027888908c1453e38b8c84a0b3185c82c50d39c9e2baa35ac30506ca1ad416648fd880653ea081c7cf10b5037636b86450cea15fc77c848f09223c744b88d331c82554c47e956501ba44ac10b91d5111e2f2c0818866836b06d4336508d932a275c3f182ef0842192c3248bcb280e296a210ca1513ae26542108670a0a706c43384421909e10843f1404b932a4174025489992e222f44868898809719d42bf86d71df212444ca89d7142a31dca68804b112e42346e540859006208c042504986ca2464699914f1a320d24a2685ba859b0c141ff836505993b066a28da69d3353d45c24cb1a87a2d2a48ac30d209112be30c8c71193e396497641cf8e4245da042c085039e))) (q (q (ReplayFast.packedGroup 6 0x11e2086c5db102e0d8c08f8ecd021a242463283cf16062d2c59a81b907fe210c21543cf821a2434503890918ca047c2ed881706c63b34066811f0bb6205c1b18243079e530c2598d3917a6369c51c8ab915da1dbc30f8bed26c5043608f85db102e0d8c0668ecd079e216c3e78053048616cc08683cd16062d2c0dc830507fe0cac21781db05ce09bc1068bd912322854421410daa3a0ca419783052b760c2c0f58a7d16722bb40dc8ff91e6a100c20089011162225c0868ee9221204aa1e7ca79146a2ad45958b23166a2bac58f81b907fe34e42158a1514320f3c1e88f1d117a3ac4098812b0ce219b48d184bf01f213044148dcb256a1a5a766c92f18ca3b3469c8b1e9d9b24dc758892f18ca24c464f8ecd060a56ec4258a7d14722ae45a58b3915da56442598403080206e47ef861d1dd22f3a766c0cd126624344978c650652210e1e694be907f386441f893303fe243458f90a5166d20fe8028a15121a1ab4a11941a8d5b3864955411f9072047a180c63f1c9107fe4978c651266246480290bd25f9047e0ff88430bb6205c1c8811f20ee014c1b18c6d10a643947a4881b0d5a20fc22184a908f201c403980ef1d9a18e43308095060209bc106881d10323864a628a151436246443f8bd92d0520fe2e985cf034a59f2356c2610d5a3fac23c46ad80e201cc077801d041107fe42185db0d5a11d4236883f1e92439c0ff81f500ea03a451b50e7906e1a9a41fca2f107e530208fc5db1086205c1c8811f0d5a11cc92088391e92429eb4090e69ddb246443f96868d5b210c8728a2f107e1ab208fc8430bb631b440b8391287e0d8c429968b1872309c240863910322074b449005214e3bb450c80cd023e3ac47d485aa9ddb511450a8a1b1c8221fcb4683f9222e4e4c5958eed16615a365ad8b5513ea2d5a9c9d0a7288a28544868e1927255a1e70c9686ad1703d442185db18da205c1c8836310a6206440e96899c325064a7c8a151436246443f9687a5fa5a0e58f8aed236a2cdaa1fc5db2cf65a0c92052178c0a4392421c84310724392853cafb15f22bfc57783f91dd9347e31f8b9290871c4c40887290e3e4904b4190a71a3e28bc421943e9a3f176c39488110e26490408981151a3e173c7a480ed242e0034a1f8074a42f14d4235809b103a518c3308fcf01323d8a68fc4431a3e011c04c8fcf103a105a853c7290e26490438f96830226429c92c921700e218b40778f48a14f176c38f872910361c4c9209683022a204436a88530c72198404c90a7107216aa9c9c37b2149429e089805301de01c403784790602008440e820904d6083440c93932832429cb438afaa14f21e4a1090a6ad0f50945968b57109a5a1683e91b2a483176c9208c26ad07176cb3e9681812e0694b3fcd1f24b159f687381170b56007c3168478acf716b49b080c5003e51f6613947d0ba541de4e18c4b1e36031408890770cc240ac2b08269255d59e639288169bd31d9c6f4419b833602a2b3bc0212ceb074c8385673901e1a92b38c787270159be0ed832eacdb07a4377876524d151566c082f101ae2fba6a1c48509122f320dac60d0369091661487dd1a860a6c1229454a187430c5bf566b9f962e6c3038b80acd3336449d8343065e0c2cb33cbe70796372ab32d2b50d061dcab31c34306121dcc342893a83830f340e05661819a29bab2fc7132bc5597640e8b5aacb7116c66b8c7121fa59666ec859ca443283c7654235967a48845a8409d8c06363c0a6809d046a56f2b2bc5570a113e160d286629e7b22844a7857f21de16ec79e800b0929139e24d846909cd357e03a8a4b1f0931865c08b8f1736181c6af49078db2241c6308cfeaca75954b29859aacab16042bf8b82aca73f2c3038b9aaca307cc114827088cb126c232564f9efa08c456b43f585d60fd488648e58e0e1a92443c97318e2255c4c984cb110e19ca321c60b1d41021e11188e111ca218c043858b0c8612342dd564da00a3514a485307879a0ffc6d38169260e2832b25c37b07fe2afcb24c91902d1591e59b8dc9163d3f4e2c48fd2ac8b0dbc580564384061a9ab13ca530112589ab20c70924ed58fe3b08763111d278e00d80170032278a6a9cd53068d58f622384aaac773bc493e4745937a1d12b1cc78b0ff158de38186caac6b2da498b8b14ab0f561c59d5633a85e495288bd49b27a118868f08621222d58c60eb823aa4ab2c948d98af280d3223c6e5886700d2041492a52d782820eb25fec01728c52aee9698c9f18e215fc8208ec308aa21cc44788ad15760d245fe810501bd3a4696b8e90ac5f0bd43ac87dcac2f08c49b652d9807e00ec96c8a8c80d3225c5f3810500d11d1e2b981b915e10a0e1418746ac070054579522f9ae62ed4b0b8ba09ae735cc9178b1a8def1bdc5da8ba10de22db237bc6f72c062dba37bc6eb0ded4b7e4f281ff00e9191e32392deac5b529452d8bef077210a2b15c3b917dd58a638295acac4f45e463e91228f871c4c3e1562596964f7c65556238de22e72b10cc31169d38c630c8e30ac3f2ba47628b06a4db49b44c653138e2a4c4ab0ed20f16f948f691e8806ac370abc3fc5237a46e5242b0ccab523fa2ac2b0bc6f3163157ceaf98ba090cb219457751ef80c647bab0acba51a062eb2940c7212501584e38393ac802b06e41b78014ac2326f4ad5560f8a42) (ReplayFast.packedGroup 6 0x10ac72d82eb07a224e489085852081366648c85b31b1634141de8cab20ee0a9c6cc8a01061a460c5388aad18ca248471681951986441a618caf32b160a9c5a74abb9046362c04e9473157622f448c8f1f186218dc49883bd193e207c9e04c318e1602742058b03163a2d2c5c08ba5155606e4818820d1866381c19880490dea131c2658131090219942ca90cd2c1a245255dcd8b1266285431b8b4b17022c0c58e83f515522994572819f1fae0ee46618dda8c6f186431b8af2881730c457a840b1046214c6188aed2cd6027476683191a7a0ffc50a8a13143625c448c887f14e22ab45168af315f22c0c6828c5d1576166a6fbcb771e662dea618c40b10460274429966b1d9a40cc3f9c1b90cda264463287f31a722cf23f9c1b90cda26446328993193e26544b893351d4229f451c8ab916762d2c65d90411d863cfc67b440b90a6027420596210fe62bbc57a8df716051fce6c587f30c8a33dc50a8a131a66327c9fb8e1d2c491fce5c7945716a23414153440b9b1653b43f993cb10a6102c826837318621864153504d88163b342f493cb29da1ffc8268b732b7e2ddc1de836d0b1a191450a8a13143638d471694371232248c43f875b0ee2187c10890fb0751413620593cb0ffe15fc2c2861915922a34a7f8e8b1c5a0db450386490c9624648264f8d8c9a437a7bcd29d16953bb659d8b73044a2dd49968c4110913b36766965516e538be64f89231ef232425f6cbed1b170fe4a1c4bed97da362c5a58e8d166d362e3188917193e248ca868c9196aa58045af4bed95aa18c448c8a1529f12b568128b4a8c6340c48b4834c8b8f2e445cd875b1729141e5518b8288e34c6c2ce833196e2116c5d240a987fe2cfa04ec09d03f6436c05487e72c6d0b7e5a583ff274e3474a8340a9890202740fd90db0f121e1c3a8870b28160e3c1b189e52766364c01088130fce3ca410681d7015228cc0768f4881534ecc05480ed0b5502a6354844b183e0f840548823281e051cb359033019a40bc1f8884b142a28644b888bd1a663ac42cf95cf2c062472054d621023a0fe405490311696454457640a9922e246464f8a151bca4e9c802409d8e16027400f8ad50152348416f906f1c5e129c2f042df813a1f9c6c540a9813a0b7c253809d05be110c767870b0d4a1f9c794823b012a083451487510d52214c2408ad517da47b41b18331066602a42e3882308e22d2c2838b8e88e3588430c8de520ee11c450345c78c62060409985c7171e2cf49aa8b8285bf1c2cb1b8c9105bd2fb6385809d17da2b542f04ecdacaa3e325f6c46909363b3c16f4ad5813a1c2c98a890b08da01d43528a9b01da204c4c1c5af00c60cea48ece4f15e9171e2e38b3f16ea2c4457b965507fe260a2e3c64d0b1216ec4bd8d33125228542fc8d39167618445a5450796062c745c094230afe260a238c9191a663d5c5778b51279621d216fd2b72c6d067e5818b1d29ae2d7a08ecb51169e1e5c5af409d90a6027438595bd25aa4c5408e8097012a067c038814517da03d40d181a5021e08ec36686cf0f321eec3f3953309560a2c3528d0b205e133cb10882523da363c1b1860520ee31a450a89191a66460c8958b50833f047404a809710a6027438595bd25aa4c5451480750d4a11c429484ab219a1b3c11d94071d9a209208ec09d0e1656f496a931502ea067c08e8a2900ea1a9423893f11ede026417f419f8d9a56bc3df801682eb58dc3de9628823b1c2cade80e700e2214c04e92d50d9205d41c7823b023a0264ae380cb0296053428388250ef21d3a0bac6c901ce01c442992d50e164c548c6833b22ca05d48ac80cb033e02b408e82df2505067e255847d0132155c30182ff104a1de47b7409d8e1656f46b2819f0b8e56b400b808b15aa1284ae495c72aea1d443c38a290ef21e240739657013a204c2e5833b02ea032a04ec70b01ce128456a8a47041a47b41b18eed01ea093c2e6902f104a4e1c04e860520ee0ffc1a68917123a246464f8cd1126652948528b4f1bca2d7a852d0a515522dc458180012ac542961de883097e353e450a891917e141de5a58aed054e2cda817c3db07653bb606585d1029a19822e3c70b1aca4b5498a809502220bfc7768bed220a3654977419f8e1656f436686cf0f321efc9718111186a2fb451486a50b8e112c0cf4bed828a4ff22e3c70b0d4a128442985c717da47b22e3c1110bb6204c2e3847700e206f40d4814f01e1067e08883f1082610540cf881d1046032cb3580cd205d0ec61d88130a05f212450a8a1912e23ac42cf8b751d6e2bca776c1110d9208ec81793769b171eec38586a528761efc3de92770886006c367823b1a423bb46c58115205f069c6564feb8b4a3562776cea908d21782766c10f02a232b406593db01ce14cc03a4c918fce49da5f6d0db1aca07ec19995bd17da56b400b84a10f7e5724aba4bed822246942e84a8f8d9a1fe4ae4823a91631c946364843927e251c44b80610a9a5182356c3cd151d12fe69c83ff2baa28521e7ce19079e18e461380f5097e52443028f49213a033435681ff107f18fc59f46adad0e324435644bf940e3bb450643cf8bb620fc06685ab0c0a5932086cb0316962cd45af81ff236903be2ed80ef0b5616b42998479003e110c8178117034a173a077c5db021a18e492c8c27018a4d84077844300e2)) (q (ReplayFast.packedGroup 6 0xd743de82372bb201121a3c01503b31c2caf140f1802a0e3c429966b10461c2c690809d2c9e03c40ec85c90cb628fc1ae40f18e16181400a838f10a659ac41180f12c9e0274301881f0aae0d1c1ae8237140a007cb2b807329450d1e1c7809d0e160314ae9823703463972062ca6f018a28120ecc38f1ffe3d8c72e8cad046e552400f8ffa802b0274385801518da214c0ec85db2cd6208ca3983472afe283443f8636868f00541c988530e1631b40ec85db1b5259ac4119473061a362c2ee805315ca29945548b0317020dbc0dc86170c363c444248fd70f3240241068347123238bc7a8c81f17653c4650a8a1b123221fc7a88f95085d38be4998a1510d221241dc92049b534f7c5a541d990a602740ec8b3d169619143058b3f10462cdc71a881f15a9076642981d91b522fb4581860b10462bda6d4cb8f0c16208c5c14a8fa74e050a0ecc853013a2a3c57a8af916062bbc322860b1c6a2bdc3ad81d8951f2a3c6c9cb5117db19140a1c1431a792a3e1b78235170a2e3c305915117061d6caa042359a7a391460241d9903e2bf2072cb03163a2d2c5cd8b71171e06e47e98049020248b200ac6050976214c04e870b01ca47b41b1801516062c745a581b9046a36247a490e5019a03ac0768a371386364c5b891d11aca279c02481d902622e6c3ebc8b9048f319499c423583720ffc9d38b8f196e040467b892f11722854217812f1232091c1a640158c161f5c00a9033167e2e0c57b80a91096050e50a89191a660b7a00ac6050976039430f861d0c161f5c0a191ed221e1c2c429809d0b5616a4066846708de207cb2b88231b1614b424082f3002a04cc3018639151e08d4802904d142a3de46999026846b08d45774a8f96a208d61de904c802b0bcc6c582350c8a413400a83bd15dd08d65c4875b0469005667b8645142a413445e80151ef114b636587ed09d5050e8f683630e16164c18c8a8f0b5616a40a180eb1eae56f20a1c5ab019a47b41b18853013a1c2c0108d9320e2083441182f30b52220c23c80730a5a0bfc3fc87990f76208c6c594f9142a284c50d8919193e21fc31881431ef237f2547cb3f01862e0a3ebc60509760394305870b10a602746c48f4921ca03ac076844b146e270c6c9888323a211e46b280730a5a574c17f87f90f321eec0ec8b9116222d942e390130dea400c78e80a91e210766411865b1b51050ea4288231729039625d8853013a176c2ef81d902860ac430585db0d5e34140728b3d160e2bb459f8645203a208c59b40e58c3a187c2ef85db0b260c641ff80c3170a2b245468a49161e45545b186f500920394332864901f224cc5038e5b221a0baca0b40f9809206e445e89191e3e04bc10884c921ba42c407c8435208503960dc884b142a22f4a3d813081870ffc69e8645142a286450d88bd123234cc758887f0002417416f8ae914e22bc41088e5b22ea223c6e588ab10ce161c0728311020a453406142df9f722afa158cb03163a2d2c9d38b8f16e20ffc0dc836f0092040465b8f92828712ec2ed85df0e161814429809d03b60ac401092b9040e12042218447094a0a4403982b70b5e15ec0668a8f0f321efc3dd801b0306050c5818b4b171e0dbc84883ff0ffe4d2a0a1c5db1006182c0a190331545050e2ed860b0c3a187c302882305e60b7c09986030c7241dc4148f5b18d219dc50a8a1314323c744de8eb10d3a1d0c82e802d074a21cc0a142df98d228545098a1b1a66327c43f94850eb637f411a8f790c8a170c1de9168856341c43eb81d3055e0adc7b792b883b312ec2ef85db013a1c2c40981d9066a0ad453787d7051b008483841d98e16181425d88530bb6204c04e8a73067a033416f80ed076a177c3058e2f20ee56f431c90331b26208c40f828d275e0fb40ec965722ce0ac410686031ede04cc36587990c8a2fb459e836f22a938be38580212572129422386050976204c04e833d10a6176c06682df076a177c30590770c7240cc301881f104604cc9d791670af62a3c3cc864518d22cf47178a12a0ef176c4018aa31046207c6c582f3209b212c7d28a1b0eb621fca424aa3967e2bdc054836f15450b7e5818b4b06de0b7a7abc44325712a8e7a08b8315ee2c445518049196e06e47c94aab96762bcc5a7927316e912ee429840b88162aacb358e072cd6027425d8aed15f22bdc31f93551c5a1d6c8c78aee89773414b35809d054e06e425d883f166e19b44c98c9f1056208456a44bb8372014425d8d9916e912ee1ff81b918024ce469c8cc310922a445268b91159a2c4425d86731326267464f887f10563b0c217876f058a24e225dc639159a293454881b90aca394c5b280490dea116c2b684bb141624dc761941705d610ba25dccd112b212ec2634c01942a284c50c8a1b12e2327c758887f18de4cfc415866d0ce65394217851f054218fc324864b1b962a446008b109c0f2c0c5a58b9b1bb706e46ccc63f15773ad499c4aab813a102c4118abb103e36645038a1529ee50745728a6515522c745a58b5f155634e431c956317a2536a6ccc9191e3e36645728a6515522c0c58e8b4b17022e945af960d06de084418688a51eae4ba4893820d042a30cc5e58b71066215a402486f50995366648c89711b1630c46cc900716aa28f459b8a81157a2c245778d05042206e45008a0d18ca21fc7eb8cc3221a) (ReplayFast.packedGroup 6 0x2d7ca118b711552299457286490c961ecc8c88bcb120213e4670859f0ada25cc4bb8bff118621fc51f8243053610b4426c3bb2c550a6e17c829f05361a7227cc8c7160606e45af94231552299457285e9019a034406c814109f21664aae8977061a21fc19d8b4b076a593c0cf44f9927a1ffc2c1912705020ebc4938eb10ce615b45f784f9077223523f9c09d10a6030c385804507b213bc40f941d14023194503897123da03c42ee80530cc61fcc5778b4d16aa06e478380cd109a53e442483f1195a3df472e8d9b0189213642289c5105e283443f842d08560b9c1b78385166e365c58447f390a60f64385809d008a47b406180f10c92192c27785dd00a6198c2f48cab07f20ef45038a01141625c463289211d6253943bf8a7115f22bc422d85990b3e3b2c3ff8585075243441d3477f813a214c061870b008a32ac506887f14163ac45008c65140e25c478e83bd07f20f648f685dd00a6198c0dc91eb19c619cc216856505ce1dfc25d8b41167209d422d81db0b323b2c3fd87991ac61a723bfcd9716162c4c7838ecb019a1e6453782370d99198e5c08b4f18622bcc65583f9077a0a9c0dc8a0d070a21fc586842d0b9308c477a44ef81e2191442980f1274e1c2c02283d916a22bd4153836f070a2cf4af18b0e87b303c4061885323da011404e882320661774410820705e620ac5038f1d12e218fc5ba8b6517222e54783845b0cee0334702869c85e718fc5cd42078c7e171a078c09d10a6030c02280f117022bcc0dc866d1326327c6558df710422d3a078c09d008a47b442980f105e6081c63889711326281c336866b1056147c95e809d008a47b442980f105e625c4503882f054a31c44c9905d12da23fc63288231042171ca9685810bee13d47998731152a294479f884c840f027402291ed10a6030c07882f3040e0f644119653019a0cec1da8e7712390f667168b50840f1c2c04e804523da214c06180f105e617741ec859f040e03342778a1287b30f64411866308b62be42e48b908cc72bc45b285c983724c6c33680cd132613be764833a87b30f6422d8af1253e536a1eccaf9253e2b1a103c5990b3e1604066884b07e2081c8028cad1efa397454b8d9b1409081e1f8882306760cf405483d91efa13bc10342f3971e17745818331037219b44ca899112e231942cc90110b020ac65af82ab90462e6a084c10912f503c604e804510a6030c07885b3055653b43f98aec85571c2c04e804510a647b406180f1055616cc2f082b10cda06e45798e2d15de13bc17992e5046232545718411244e294a277c23709ab2b5c1ac42f3818a29bc65680cd07e22fca158c0c3013a01144c88c651326327c4178cf7076a0fc419c8f7d1cba32b40e980c4855716cc5818b4b170206e4336899512e234cc445806521be033407a8481067a0cec6778dcd14d903c62d98341266a03c45478b0281e30d0415581431d2e34f44b88af314264bb42bf868d1805030e06191ed0bb6214c02280f120664e9c3228b3d22aa0dbc0a9c2a710462d42078c0c323da176c429804501e2054c0ecc2f31605054e02291ed0bb6030c078809d03b219b40a98a13193e32ac0dc8aef15f23ccc410952c82a7401467b8153104602a20a9d33902a50766022809d1326264464f8c65200a530c67b8f33104252e2078cb3d1cae2472061c1d910061c2c18c809d008a47b44298a670bb603c4061903309aa2e14587915516c624741c2804903721bd415844d590061c2c18c809d008a47b44298a670bb603c4061903309aa19b40dc8af916062bc457b8ae90dea16242778a07142a144e417841d109513be3368f1d1a6616ec24090ab219a386ca9644d5932a264445e8d3318ca212c1f88e5d195a08dc07a8a6f265a03346d4447d870a0d1e0dc80490cda0ac64ca88bd1a2e05766ec8130818740cc2c98aa301862cf448e80e599d24ce2061d0330b12341407282ab1a6616ec240923f142628644948eb10bee17e4336866b0a2605740dc80c315d90aae4ca8a150cda34f40a9c1b915d903c68f6870b10a6011404e80f102a61e643de87bf0f760aac01082b100350bce5478b4a856329cc2ed8a6714de03342d188230efe362c1798849142a284c50d88bd193e21fc51f8f3329090aae53385db14e656f483882372cee208c15883391b160ed414b415394e6176c53381530d9a1b2ca58847d09560ce404b833d104613542d1860282a7176c01086cb0d9a110c25282ab0cc629cca8885a31046054c30142ab94e6176c04a823b0efe168ca8840f1a3da176c533870b01e257e42ab92c681e302748f688530f761e6453391d109de544406688231c01011604e870b0c0a0054690838f10a603c453385db068e29cc2e480970556208c40f877f09de01143cc8e011e8643fa700c5db1c01011636686cb046e111c0224e0198d228545098a1b117a26f443f9485147e306457c8b1323d62d5251fcb03163a382c5b8477fa74a4f6c65642ab802a0e3c04e80f1068e29cc2e4870b1a42176c42990330c6e28fc56b8411046e011453780ed104a43343dd877f088e1d3c1558289055a0ce251fc38f1cba32b411b80f514de033451f88b918ca34bc4238fb10b8528fe6d4860b160628fc58e4da995ee2c4451fc3851c0118de5c7860b1705172600a838f013a03c41a38a730e1634842ed81192afa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c242803481e3006400d801713d60b344c7845b09622ff47b380470112214c4f394d91336261404288230da203c44c390510789266e2c089e2859b006400d80170962011c0ba8717010a2b3c166917927fe358c8a78bfd0036006400b863f1335358e00c801b002e27ac0238175010a2b3c5fe885313ce18442c08f670896278e2cc824712d90b3600c801b002e011c0ba8085159e27ac166861113990b3600c801b002e273400c801b002e27ac0238175010a2b3c2c08bfd1ece034c38b83cd059a19f460f89e303b6453c737844b25310b365fe8f670036006400b8969125a00dc1664a378bb628da5fecbfd133e06e45298089186a45e41bd801b0032005c429881313ce28dc4f6836107e233dc83e934e97fb006c00c8bfc93870ffc1b28305038114ce00d8019002e20245df838706fa589c4f444f1a38e27b2205c39301850ac677483ff085610bc14e83fb0ae619c47938672802b005408680851046555488d8015021a208caaa80850816216a086d66b1c0d0056086853310b61c2c8f682b1002a16aa086c10d043f22c442d410d89e2076458181b916960dbc1ff8ae514ca2cd40868305073a216c3e78717102e0e5412189c3175a358c48c95cd1bc2087410f80f5184e18e46c48bb327da566cac9867d223a0f241e58a1b137a21fc21782f91202240c479928917dd362638b914f205249026b1cbad16960ffc50a8c7519fb20845d944f189e22eb464689c310b52aee67e881689e32e9433a8b4b166a0d9458181d9021a0e7455d821d043e208c182836507fe2b945548a6517360bcc99c911d127612fc6128929017a42e407e83c90796232444d888f027e182427885fa95772d2c1ff95cd1232285499c8c751ea22e6a299cbad03b214cc55d8bad0bb62ecc9ee867d0e2e40a49984abb90424ed440f82f28a672eb45d293f510422c7436e8b4b04324ed476f8639123649644d994f2856307642ed8817160618145a589c3056201441ca8d890b5a027429984791e36394c31c85651cae40524e1c36316062d2c1c981d90bb60ac42d5810d037218144118b9b05e62aea158cb4b0e1600541c98b35060a1704121836316061f3c5728aa91aca279c0dc818307fe04344118b9b05e64ce425f8a151432286c07a89191d6221fc6258ff9085e2dc414e8fbd05f23ba47c0410d96962cd4182810c802b00540758394802b2d2c58e8363160603345728aa914ca0e5400a81d90372270c5b88049026222e445e8c652ac64ce415841d983b22e3a683cd071b4d17362e681a52b5934f6ae595ad034a174a618c5810c0e2fce31f8ae695c703642cd4ac7a06e211a551c0c3071e12ea547c5730dde2f6c86e895b1e3e21fc4eb927d108a4c5a036c3f90dda34347ea91ff14b6225c6e583b90ed201b42164a738dda2dd422d8b9b2cd63ae2536c39305f528fe6008c74940b41bc85d86ce938b014427649279786129c11887092b5e585c7ce95bd1eee3dacad048d596a218c448c8ff49103455c098477f87223ff218fcc9f18e21604991882b0b320a940b585231b9621cc03088ad128e272444088d501be0c7c3bf96651275235600580b525861182440cc710b021664291892908b611343b9877f01be02d4059893b0e6a3d523bfcc710b32148c8a1966317cd1ade00580b31eaa48d42a384fa8b933d242d684750c6914b68458a1889f3182c3038b4b023e2cea0b8c2f70dc215cc02481b90ce626544cb88eb1e3e3b5471584c90d6e48620a9c7a30dc21cf432287fb1d8d050e41380c307260e3c022809d081613e40a985c902e22e1457c81431681054e1b186390c7e191478d8b8302a62bd20b8c0c3071e01140b88aed037219b44c98991193e3194799877e82e3030c1c785c90726209c20584f906c601143858881105e3ccc1da877f142a286445e89191d62198c3dd86cd041a05c46c5863082e3177c061910f071e0d8c04e870b0a5a007407588230b5a16ac0b885330fe701bc31a452d8d9a14b424d94b1067e033441095088eff401441094bc8b93030c1c9838f104e102c27c910f1ca63c6c2508c4b138615dc0d28e7d281913e604e804501860e3c1c98827081603c44118363104217243bf8af715da13e457e477f8efe20fc81281b91b8d1dfe2e488270efe2d9458885c7037201244158e97140e18e481988bd1b66309a3bfc63f2672284c50c8c9f1d623ccc331d52d0cd9172657c8b911bb62d022becfd315f113e63ad935481e3030c1c9838f104e102c1b180451b1603c42be8a011416283427c8c651d6221fc5778b4d157a2a0451e8b37161206e48868e5b0ce63ba442482c50ada24e22bec045013a207ca0e44f99b1628045068c9f18ca21fc67b857d09f22bd48aa911d15d913e66c5917a81e3030c1c78363008a03c457b8aef09df18fc71640f181e218fc1538b5287b3280414dcc65200903c624190048187214c07883d9018640cc179863f15ee1dfc5a9419f9bb23c1a061c4ef103e1c2c0228853018602741ec91ed01e2177402986630f9e192c32487f3174a2c0c5b883312c1a2ecca118b5f03720a6c46a84f912ee172443f819e89f32d7ca118aa915ca3c1c2cc8ecb09f21ffc5098bcb124609fc1d345c992da25dc632887f17ae10b42e48b4a91ab2d7c1da833b019a167c4b6897718ca230c5eb8a3f2c9e2d2a14dcb030372) (q (ReplayFast.packedGroup 6 0x31145794fbd96f22bcc0428b752c3a31160dc863f2995139e32280f518890c0e273849b060615548374fb98ef241ea7dac63b1d893e5691093169f27283c4234f81a37e3bfa7b4c1db1a2d3d9e38e8d5e9e8716a47a186029eb70e3456b92e492df1b6c4b74f558bbe40a23f5c7eb102d038e09781310162038a7a8d5af0d9e41c49f895808d8b008400e94b10d8a1a9a3d2ca2106560094197830b07964a5a29fc6d70f4a14fc3ed4f4795fe2d1c5c58101156d3a5e5948b1f164e2c9432686111d2d114e431845317dd3bd617b86ef04a92f1625495cb24b10ba617b86fb1e621d4417449f581861ca467792e5046247d40d181fd082e3e2c17195b30da1258633a845508ba00b4720858119f61e8c4fa88a525d6211c0e58a13142e24a44de8ed5246a17dc90080bf0a8a219c47b896109f61d4c7d68c1d1b3e308a122c6d72aa61da412248b78c0e2fea238c995132625c464f8471178a4c8a21fcb6d16e22d9c0cb8b68839b0fc4ad8418d85f6014a05cc5811b6e29c451685b30bba0becabc83632a3e3bd418284bf142a284c72388a5125207342fb85f9087e063405c88b702153bd669c8ef49e4f2db45fd8ba09e231e8c42f4ef5967e2c7c5768edf8b022b9a764c0db03724a842cf4ebb96522b9c57b4eb996622bac77f8b229d4318fc7564e7d82ee01d2074c0e9011d38ce1828e329cf74bd46244e77871e492404a81a3047a39722cbc5812636166499d80d901a2165a72dc60b1caf488c7d54e55903e402c3a74e2fa5b60254a4c41f188e64a02069c1f101a6510a70dc49b08ce138a705d4931771381e2e985cd0b9d38162d591ef2309380635386a5040611d403a4df78f3a2bf26f0d5cb2b59376e5c680351731376636695af0f91371e3038b3e8bcf175c2e884a10bcd294e0d38f4681271e745da40918b12294a047c08f0126024400b4ad396022e645a48b5d171a19343bec5891d89149e415864d15a50a263dd80730efa1fe429388210e9e0a249224da984621c3c9224da396fe18445cc4d9b8f7e1ef400b45b7963e2c8470c85b71145358e24f901a9a6b3a245dc4cb795f21bbc5744cb597221bbc5884c638c1639ea619cc7f2001306e5a8830d167930462d485ab08de03b403a45b798ca2f8480085b72305302600f936097fb1e1c65a4acf83a608ea55bca9318824cb2529c64d1a6a2a4a51bc1e300120094193816b22c127b6b0b892704622f0c60881a306b927ae378880493d300ec01e8ebb14f9279e42382d11095278e2b9860b10ed11fe326847e93a31bec65489571c56318c263499f968e2d0436b8b42931f2c5c1c88b4484c70c641db832704c63954a63498b93a22c42131c26316ed26165c2911f16a925a629a85a8925b116c578480f996e26422eac38f067514ce57d8b8716f227345a144f195f62ea44ba8b6889bf176c25087111e36108e815958c878b181c72483979a562fea174c25d22064372154cb670ea62daa125cfb516ed02ee37993d681131d84415401b8ffa0c24185886714d6226c3db86ba8033162432690190b7610ec27d40178046137c29989ef18ca02ec00d8019002e294c0448d39109625e44f440d3855209ba05dc01b0032005c31c864509e1011e3cc874e8083181c2c082e8806f212483e9304806b4cb4326908280470e5cab78019002e006c01a8023008e034c3d183c5002e006400d8035072e55bc02380d313da19140118037108e1b5c50a95131e3a25c4699880f0082267c70e8f66808f1c44ade4037878a27b432283972ade1abc4238a151e3a0104720803680830f144f680350032006c00b804700821fec2bf858913d626142ef958d0e3a263c915824b2a4100de1e289ed11121abc32283972ade006400b801b006a008c4b4892d006e294c0448847227a28545098a171e3a25c46998ed50b7e175435d8c0913d230d48bc880f131e43541a19553127602ec211835d17ce448c1b18dcb03d259a406b899e901f294c0448c3522f200d400c801b002e011c020871d2b1a267c2ef89eb010a420456745d5aade0f144f680350032006c00b8047008224b401b8a53011219d434095130e3a56342ef899f13d6387482c89e9186a45e21cbc3c513da006400b801b006a008c1cb815301a50e5e00c8017003612c41e283971836262a1cbc019002e006c01a8023008e58a44c786ed078a27b432283972aca211a1e2c3c5101e17547b383c5133e1774ab780190036005c51b89eb006a008c4f180d3010a2b3c30389e722460dcc0b849e78032006c00b89e7006a0104abd49e790260f124f1c0170032006cade45d58032006c00b9463078a267c00c801b002e28dc4f58a53011230d48bc80db006a008c2ee956f0ae625a44968391224606e417b80490df6360445f88bd1daa255c4998995131a4c5c2648a1f24fa19c40b782a505a20f2c2b743c580324fa201ac01b0032005c1e28a37006a55bc00c801b002e011c52980891866177404286610ba9273608093532255261e7b487fb156d00d600b8019003600d451b83c593da267c5fe8bed1ecd0b36182964a81e318ec75040358032006c00b89eb01e21c2c0428acf059a263c0698bfd1ece1c9489189cd0b020db433a845b0036006400b8969125a00dc30889ff1b461664ab487b50ede25b44b98971062231946168bff1952281c69c901f267e) (ReplayFast.packedGroup 6 0x32e5818b4b166a2e04a9b8b5e81730f346d38a0712e22434737951e8083010406588190171032e010801f05f6177424c83910b9e174c0d28f988173047c42980cb0562214c08f871f0196021402092d501e610cc08880b90ffe46942c0913b237e2e5c5268a91159a036c2b986e10f3606e41bd81330c2e186c0ca88bf121e265c56f8e4d0ce203d40ed8639218e1aa20cac79b0dc2160433e8ed5136627046b0962f17d612246e5895d218207246f34133837215cc77f8ce1132a265c45e8d61096e04c205cc71f023e214c065808525aa044407981330332065405c8af683332cc45438b291646181c2b986e11d7216644cb844b1daa3f020cac1b92102036c1bd8b9716ca16743cd85730dc2112c35287510fb6275c45e8e41026212dc739413398e2264c4bb88c312e63b5438f811f10a6032c04292d5022203cc0998b97149a2a445668af716ca2ca43cd8adf037215cc3708eff243219c48d58d610c36152c0ca8a5a826731c44c988530c0e04cc57f830115e104ce42992d518e2264c3038c311d7103ce57d8b9317522de48e38b6901e6181c0cc404190320104099881d1109010638f811f26e6010438f8053019604cc0c6811f0482076c40e8aab08ad0106020811f0e3e098460f4233819a54aa099c81907220bec08f8853019602140998b6915f62e4c5d48b79174e15cc0dc863f0c0e1e74337413387220104114808f152e0fc440c811f10a6032c04294191092285450c8e411d6204cc5cb8aff16fa18fc0dc93568267010440c839105f6083408f80cb010a04cc5ca8b650dc22faa099c04110320e4417d820d0196047c429863f211e2fac62286e10c0e393c57840418e3e0104429839105f6014c13992db05aa08cc7ce808e8083207408f8853019602140c684570266023c4428041168e2cfc5768b1f167213e484081999a563bfa099c0cb031a115c08f871f03ea54043ec8c1e80831c7c065818d1a26207422b811f10a6021405788851032044402081db183d010670c8133172e2bfc0208b308267386466e8933033224244888c7b24460fcc88b81330cfa44ec45141999c320bbc726819899bb25c4486922305de0fcc86c819983322c8a555c853010a50646c594f9279e28544b8890d20b12216065818d08ae20643ecc853023e362c9e7808505f60d8c2ee8e192d12044475f80f5142a286450d85d10ba63904758887f0c7212049e8907310c21f648d2418dab120e4c0c64457823e562c065808515562c92158cfbd16f502e608f8853010a1604303908101e62bfc31f908701722bc2088cafd172a30c459740f395f62e4c9b38b2c8197207438f811f10a6032c367906f2b6e2f0c10690a500a6206415994291c32044460f81db1036362c85993cf18e2336482c958b01e5044678580972b71032e429811f0e3e12842538c1f03b6080406584a91dc2014c7178363072203cc70c881902220bbc7268b311646206c0ccce191c9a2c8458f83f30ae606e45948607056219cc32080fd03322672177caed15d63f1c57742b18ae63864a2e81b91c9a44ec55a8a7916422c7c5948b2f0c0e19cc4428995132626741dc83bb12e224a443f8599085e0fec22b922114b618f42fb411189422444668800119b224c4758885301e604445ad8abd15022d3459b8aef03720ac2088c799022104ce66c8931076e5474876891119a2000463d8909124224348d993cf255210ac1d38a7115ee469457e82ef05ea06dc1408607211218f4897411199b224c44848c6517ae5a0a079cb25169e0edcb198cdd1e75032e250811f0e3e129c60f820103b64dd40478853041a08c4117826125c63ff4088881b103a20dc6c58e19279e59cc859847718e23364491807101e6488c06590590266539a82cd223219615cc82c8af7165238cc59f522396a62d3c5779081164142ce48b89312d06344c5ec4d0d8df6284c4a985731a1a42ca910c4f524c148165c58af517b62c3a77bc48b1dee36aa7fdc35b06b23fec00e823ca3ff18fc5ba51c7972616045bc51bf96ca16045b051a595e6160457b518f81fe29aa8bccb3d0b122cfa8b4cb0b161e36ac58a51659b162d4457a8b27167a5a1469c4985970a26142c48b90a2c351545e5499b8c0e266a8acca4f19ba46d28a1c6072ab92aae5a783b7155544ee59485811649448e8688677155e2d62890c3f916a5447e48681e91e7649a4883cb090dea2d32881cb1716164eec58750ff8196023a212ce19084a2cda868d13b1655010e0878042a1772d1499c8b94a1630e4c19d50af8c625a0a6f5cb4f16e62cec9e68deaa14b177438884a117a215847035091909a2f2a845cb170eb62c4a012c0251442599c197492d925a2bca610ce5d184230d283dcb5b16aa2d345478b08a0ef19348084f8187f2384c70bd07d221921f643e8efe910b06e41b78f80809b0db41f982f71322239c4978e1729e215ac2b8962d110a2f2c026821504a514b62969010a0b3384c31f86070a5941463228b269c7704041b98e1d1c76460a812c4812049413602982b387260804b2082750566080495844238846173a821c5dd0e3a394c25091050aaa56327cac6fb1f2940de01090aea0572bbc5848b4d1a0a05c2812c79920dd404e241901081cf039c04747938f26590a801c4cd27113fd637d93169fb73f6c4c84c45810a2dd45bc8d8d2c3a))) (q (q (ReplayFast.packedGroup 6 0x2e5c5c98b6502a62e0a078c60b0b1203c285fc6e123e142ce5948aaf16a542be42390112811429606d8e7aa12f4c0c423508995e246b485f506d819a4c6a82ccb0720da2ce2811c2f7200f3e1c4c64ffd83722c0a755ceab28b616fc6d5810115e132761f98c9d15d13f1e5c08b75169e32745794fc18c9a497a7decba916ae2e4c58a8afb1f4b0bdc7c04f9d8c7e2c427a3cf47172d3e666e48de516491f063e0958c9ee756bc7174a97952e3f3c0474df3a74e2eb4aab8b8f16e255c48118df29e872d340a98b509e431b8c3708b1b039e2dba0a6c14d011d3c2ea058eb981ce0cea113c1f5044d35262bf8d491011019e2bf8066815b005c3e080ac9d4316cc9cf4e85a37a2852737c60b1d4108fe0e9823e9bcf03344e1476b8cea08641b6882f140e283478e8e4110fe1dac7258cff085610a42a681b7239536c6b248d189b4317e42fb815f086e2f8a6c7ce4517f1358641b86a499bb2ebc40d867722862e5a652c81d28f127ce0b483cd13e531a66d389c3184718148ab4c218042129c50241a7834e022a604c71108492f46303845b0dea368249fc11f10b5190649f894711e6225c5f38061184619044ddc5912351263e40b881b239d1fae2ef87ea91071abc9d880851106176c2ef953d2a761b6c087488390361abc042824311060e4c1c880150d5e3c241b187ad153a2b6452c898f15fa54b4a5c89c317da4d3c0668b8912623d2464f86051b61220eb3c93d88edb11149d8881b27da1d6c3d693d90e4a09e43b68b870bb616dc40b8f0906c60e445e98b43296a327c4dd476d888a206c9f693b10f5a1114322875b1c6a208c5ab410f888a54ec40d93b127da4e443d687b50f6e043c7848bd115f9043e222953b09161edc3da87ad10364ec49f693d90e4a4e44121839300a62bf43b68bed005e2d140be88830d7a08346108c351cba043c79048838c8a26cc7208a171e32220a5e8c48b0c8a090c3b68fdf0966220c50a8f1d1a6618942e180ff2a7d220e52c8ad9153a191467b90971e3a34cc31285c3032654fa3b6c645140e28046998e4118ca170c81386bd19ee03d45a2898f041a5382356c5db0b6e59ea300cba716d61cf45c445b78bb622c2266cf9f10c218e42409258888b206c622814984f2034c2ef80530bb6206c0a48813088912966cd86d0888b1c4c146885a8293034c13c820d0462177c2ed881b026611140e881511036176c0ec85df026611140e885db10361db448b8919193e28541e6882d1a720ffc0a4875b274507460998b4b15aa28e453e8ab9168a2bb458f8b4116722cf4a3886770f661ec40dc8bd3079a281c5058a0d1f4a24346998eb110fe100c8f99175213e19b421891911136187c6e5886703d60a4c18481d0851b09cc138828d05fa0822222c81b0bb611145a58ad5163e51c47428bd2888b176c1ff8fed060a05465758bed164d034e222879904f21c4c646839106c6446c40d801510b61ef406986ad02a21b3c2db907082a308340a886391d0a208c6c58e191fda2b54b2342db905e36c473282da82a308340a8860510462f44a4841518b56467c7a140d3888a1c4c40d8c8d10b61fb406982690d9213aa069c71304f2111440d8c8d10b61fb470d90a50fde366c1c880150f320d8c88d86cf099a208c069815109a61294137860503b648da069c01d26c250ec23784d301a6189c6c78074899b1c4c13c84451036323442d87ef072200543cc836322361804252c5a90b56134c066882304de076c6348e19142a286c486887f065635d2222c279191a0e441b1881b22361c4c25284451106005c21286cd0d96083411582670936206c00a885b02a213343fc87511046362c5e892cd11aa591a5e8cd8b140e283448c887f215d054604781510b5216b454d9449037a208c30084130351220e24f86d104d213ac2bb885a894b09e4356844509491ab6646839122361c4c07744a584f21c4c64683911036446c00a885b06c61b343658267094a025c25585b7a7e23022252c0172b96155c2528f6f10461d444418e1927e616b430280cd29221ab450090d10b6e2c9a222c22f201110968528cf284f34f640428279194a10945e892af0cb6366a212c823010a3374b2f8d8b1036014c21282e7088a0d8caaa9007141a21fcaf4442580a6329466e808504f2597c389827306c6208c6c58e19103655548038425193e204c88e4ca59046021466e965f1b16386440d8ca4888b208c0428cdd2cbe362c70c8713103611141388ca5841a55548038a07141a246443f9683194a35d2222d3d9010a097c3f7900884f3206c66e88232abe55548038a0714023194a1886770eb6111413c8d612b4a2c9a6b0cc6512e24d6c3228e22888b2bcc5778aeb088a2bd2689cd8b1a8d337640d8c7b810a3116205885a98631c143c94bf596b22d6c5848b4d0f3a45fc5078ff497d72d3c5778b37139a2d42555d17f28612a3e22d8a8e950f0e44646491196fa587459d95b51ee5243e25386ca87cf05ec15a833507cd10869098420910b1bec17b875324da48523ecc30509f30de498344b786f22f541e6966d140d126638f937288af3f2c97d4301ab4a2bda177c40522e106565818b81032a2dc2158d1350c262fd445d4261833257c4575419986f60e145824195966a2c740098ba48267344cab58b1e82232c0c6db8b8081e72edc5818eff16e1) (ReplayFast.packedGroup 6 0x19b2056c223015a206c5cc8bb51636215c7d28b00815b1b541118bb516361b8c5d586fb16de04941138857177208bc40f8b991b4609245a480ad171a1934716424996fe16045dc86d504921e643e891050a4e2e32124d30317ad08be5dc8857176a2ec43ce9294815b12843678cf305c23734056874b022a294c35386a50bae0d6c1998469034243fa113d40310ad088e0928b7f0daa215c1ce8bb504462eac3d186e116de089c40c881f1772368c7054227976a2eac3d18857176219f411381cf24ee0e343a88b491d963a341868a151772229440d85811731089e5d58bb10cfa2ed43d18857073a29845528ae116660c1c1138bb926ca1d541e18a071412280460a88a5138231941409127201a52ec75f85472311089e183881b173216044528a151d95088e1218689024a2dfc36a8857073a29845528ae10d5e088c36786cb17860834117879916922f5c1868405142a284c7f68971123234cc64f892306c60d3c8bb80f51666089c5d895b928524d94879853b0bae206c5c68ecd173219340c38107020a1a144338be7113626e413f86ff074e0c8c86f84b50b39089e40c881f1772368c1f54223824a1b5442b839d0446206440f8bb91732089c5a4824922ee0bba124c6d506c62c041ce8227103e2e6440c8bb916fe2b4c52184a1094e4dbc599422790322ee440f8b7f2c9e0e34a478b011666036c89742238d5e090c344812516fe1b5442b8a61154a2ed45d8879d044612c425086ff171a26e42bf82271692593c1b1838d16022ccc76583b727522852113c8df0936127c121830d080a2f5c50a891921e622943428be7049202bc1b1928103ea08ac269827084472ed45d8879d0d5e090c0928b7f0daa215c1ce8a61154a2a8c11385b3094e1d3460f80af1692076c100830d080a2f5c5998a151426243448c90f3193e248c4948e3326ca206c5cc858120ae1a1443188b311c20ae4085834f041a088c15e8dd88573194c09d873e84931abc6a98fed0f920af41114227976a2ec43ce848110ae2e342bf822716922f5c50a8d3310ea2c02113c6af048633e4046855f0571049636a8bb504922dbc37b86e10df62eac58d8125044e33e404691430abe41c49f884471d4e1d2c15ccdd92b823cdc1b04227971a215c1ce8bb516921014113848105722ec43ce8849142a284c48c8d33193e0b7440d936522ee0d8ca438b0085bb2e347e88b9885732e3440f80911731089e42b8405061a1b3c365820d0f323fb45eb8363142a45dc48c8d19166504965da824916de1bec58d86e117561bdc36a8857078e1d345a48125044e34f42e74227976a2ec43ce885717ae284c64f8a151232101425484a705724db4106903106c645dc1138b3285731f247b582b924ee023c70242b98f92025442b830d073a2ccc9b2881b057219842e842b981ea0d24113c3691601049642b8b49080a2ed45d8879d16de2c042b982b916660c1c2688d77201e0da450a8a191fda246478f8eb1041a460c7248671269a4db46ec8605024a120425382dd044e131422586a50b5e03a4525474d976a2dbc37d8b1b0dc22eac37b86d519f2450c493855f2b811346599839d2aee4d9215cc2011d9e49dc2d28475067e20f415c8794878f1bec58d86d51032207c5dc8b99205a18fc2b98e49233626445998c6522ee400426842ef85de2cca124c6d504922ec41e38b8d0bb240a45de8c4b1e3633cc0d29324878f09245d8881f173220645dc86d510ae0e745da85b3078e11cc3548ad3205a1d345d58f110dc6284c58d8c9f04020faa3a6cd0b0e961e0c3a684730892585c7928e8700b608dc05680ed0a2f010c0a2c14521fd0f1e1248bb1103e2e6432688191772215c5da8ba30eca38d2124c72d078e2e349c68248878f1b545da85d920522ef46c88f1b2b9656e2124cbb50e5a1b544608a15142634cc64f824916920f1c2398d0b275a1aa48c285af0a2e08040fd80ed0666014404780751e4211945d54517993e1cb442b839d16664d94183881b173216242dd8481280a47dc5e18baa878f1cb436a8857073a2ed45d18bbd1ae619dcb27838d16664d94183881b07f2061c5cc4249976a230450989bd193e285448c879d0e5a215c1ce8a61154a2b8418691571732206c5dc93650eaa09245d18ead23c220b433b92f118320f1c45282810a2e57ba124c6d508e61aa458082010202521c58d8249069d455e1a085b3073a17a4569514397561b5437d808d0d9d215e5ae881d10ad44ee33a8ef687630ec42cd50e98ae62eda3d3d2eb0f4d36860148da0998343a4660424580be09120ffc34103fd36c61b28db08563036415849f5a54a27d25f8c34117e1445e88b8b56999b0c146664bf7832e2fda696cca11a593aae2d98eaa8a7f19d429f511f8486447a23fc67d08fd26b633a89ac9e431b7c7904f5780423d5a25dc40b09750dde33b83768933008424c4aa380424dca0acc6d72aa503ae2058aa2811f03ac047414b8296023a0a2c145011d053e0a7808e8227044c04740c7818e023a057c0af011d007e00f815882ab007c0aa401d803a056289ac01d02a9045e00e81168233007408c411b803a046a696cb1515f62da46968ba882e30e140b8512f97322dfc5dc92f5264543b657f8ae920f22bba868c60729b942965938b83214a2bd2865cc251091431e31d8573259619c43058ffca183)) (q (ReplayFast.packedGroup 6 0x2d5c1bc86e9147a2af4540848b0dfe19145a991150e7e28044c8892f0c3e1874878842b08061d323e8cb4d0f2a2c240248b570dd20fac0b58a3d157a2a0484d844b08da157c5a8848b0c8a4cac263455f822649022a8c79502d6177c239871d00a213b427485510a621fd468543eb8f2a05ac5ab855f16b60fac3e885df144611cc38e910f10af13b427485510a6314c468547d196122cdc1b686e304322d348158aef0c0a01244c381b91c562d4447791d91e910fae5ab87951612157c5ad8b3716421e8c1f5455f8f2a2c2459b87d116420db46c5816b0e2e2d5c10c88570bbe288c239910f229e13a446a8b590902157c66748578f2a2c2459b836d1b162d5c10c816b169a1ba457788d5009206e42ed855f24ae362407a8df106991f464298b5f16ae1e545848b3704322cdc51e8abd1502362c6d847958f2a215c5a8811f16be1f441e78b5a8fa31f441c98b2110ae2d4408f8b5f291e1e545778b57166e362c3d190ca90af1e545778bed166d1f463ca8b3702d61c7c64c85268f2b05ac3bf8391254a1e0e57785db16a219145ab8b4d09161dd45ac881916be207c5a981b90dfd1dd67cf8a151a6639042e18d4b199d1d361bd8bd3269e0a842008bce8e7f19b44c88c65103e520237fc60b08f91bde92085ac88fb18ec74f87f682d705ac23e8527166d16d66998e410b76170c67f80bd231d05ae23e8b5102d6214c5af8b5705ba2d5433a8a3d157a2a042da85df15de2d3402986450db6122c39e8f0f0f6e1adc6998e410b76170c8ba8cff017a03d407f820d14d630d45848b210e4a0e444b746b7940e00bc328c645142a1dd48f145b582d6214c35b847d16a205ac5ab82dd0c8a214c5af8b550dba52b437b8b530b1219441c787eb169a34dc2da913a8def090c0b58b5705ba11f45a8885316be1bdc1c78d210f8e3ffc7b18ffa8def2d54a5686dd048628f455e8a8116423834a4790b706f21dbc2a3890d1f1e153e736832e8a8f19145038a151fbe491c27e89e7179d11f60b5885316ae0b742a38b530a9e176c23e86b796121a2e1c88aba88fb2d7c305863f16aa1b74a568651071e1fac577847d169919461218b5f0c162d5455e8a8116423834a479491216e0de46888a0714021dbc3ff830b061224347c788ff1b420cba2a7cb5502d6214c5af82dd16ae0f3c58486dd0a9d0f3e2ed8853079d153e2a38b530c7e2d5c59b821905ba176c5aa854f01ea174c2408cff1366285c802454f96ae2cdc10c8d8b200a0db4a77454785ba2d540b5885316ae151c59b854f16121b7410c86510f8e18e443c93c28ca3176c40b83631b16157c67f848124b2174c31c80f529de40122afc9b71366247c50b834d217a40122a7c5db10a62d7c1e7c8b102660f3a2a3c2dd0bb605ac2a387252525151e16e85db16aa05ac4298b5f16ae19d458486dd103e2d649df875b0a8e439422586971a4a268463284810b9e18e47cf45478eb619d4302882b1cca281c31c8e41187a49620b5cb57294e2d7c0b5853d90362d4a293cd9315dd05ae31f8b5716b61e8c4238a151c8234cc48c94a716be0b745aa8aef02d6047c5a8960b05be4a9459b42dd969e02145a9858115de181c31f81b915ce19b45908995132225c463282dd215d134631f86070b021b5c7888a1512e225842cc44b59036114e5a98b5716b62c2437182f70f460f1c50b8ed50fc6560c2b2871d0bbe11cc4e243eb86f20c141ff9560878f18fc85743a3969a2c845af8bd3140e332c4f58b5d12320f34389814916b615cc3768f890f32402467c83c682932d345038ccb13d62d7448c868902920e8c5a941498e262c840a48da9248a0f1e59b8e19041a0d945ec43a394163ac43058eb715dd0c8e2a782c5112d0c7e376876903ce43f2170c5dd198a014438884a1084505ae5ad87a316121bbc17b8a3d1502211c50a8a171432286c7208ed51d6221fc10b95350fc606d493e87692b09020e51e85810c0e166c417816b0b3220ac2918abd054a372c4ae88c50bf217dc0598437027e020c0c781850e6219b46a6899085bb160430385990896214c5af814316ae0b745a6845b16aa453c5ac8aef0372532433642dd8b02214c5af84b10c161f3c51e8abd02862d5c16e896d18e225c447f8993140e3c642fb866b105e20ac28c853d054a314a16ec85316be160430585990e4612c43e782dd05c2280450588ff1d6217dc335960f086e14f4177c4611f6e15d2170cb5516be1604305930085bb214c5af85810c16166498d859309621f3c51e8abd2082115416e8f33267e3b0c6e588c512ba020c4948993142619448a040838b0217e42fb86b7027e020c27d42dd969e18442c087cf140e2804505897111fe3ac498d859908b6117431f85f90bee02cc0af90d10cd604fc29e857512be232a15cc64b031219b2124c64b1fc508be638831f2635089e89686990d2e078c22942238f0638020c3c6a71c02080c07685ab0c5e189c41241258bb240a2056c6d510ae2ed40928b7f015a2e8c37b8bbd1ae6088c5c68187169233e4b278799071a2c045998ecb076e0c1c64d41878afe0c3420281871732207c40d8bb117721e7433b83a31091061e0c38a930cee1a2c5098bb1193e20646248bb884471284679935d187e1e645a4820d061a10145eb8fed142a286448c8eb1069e03d42eb8b010c7237840938c8b2186) (ReplayFast.packedGroup 6 0x2c245908b5515de0dec091820d064223c4489887f055a3bd45af82b7291e49d450083270ffe0d121e4cb4d220e493a1a2c8ff15de011c590837b029a05a43578a3d157a2a0443282eb05e23fe431f84030bee48847124321808e2c245908b551356283415b885316b64854176c81916b1048e0918a0d133a286c15b885316b62bbc0a681691dfe2d3438884df0d9a2d443cc885e856f011c590814d1b4e2d7a091c04716422bbc1bd814d02d2244c1568b5f0246523c5ad832f064e499c3859245019a1ffc5ac875b1066281c88f83210bbe39a2156c87f11e22bbc0238b2106f6214c5ad82f7261e2d3443283cb0791088e38285df08e613a4276849f0a61048e25b8b5e81f3076c8e4404781f20e4c8878363008e2cdc0b4812316b6214c0a18b5e82472bbc0dc8b09029a05a43e782f717da2d4426f8b4d2bc2012477f8995133a22f4475887f025e0d1471540f982d2299c5a680c316b615cc5778047166e053407c8b090e26446c2ed8b51134619144ca89911a6631948138fb110d903e6577804702d2299c5a680c316b62cdc1b986fb0ae605a43578a3d1502362c5f6927d024603e44994047829a05a41c780c314ce2d6c111844b05da1694076911b231a2c24af08b5523a20adc6f783b510762d7c6fd8bc9106219dc5048b591daa4ebc1f6953522ce0ab402342b782d20e3c11182ed0b4a299c061911b2bc22c24690844b16b6053422982b707d1114e11182ed0b4a05a41c78a670186446caf08b091a4203b42258b5b029a01d429a83e981362d4c5778b4d0ae618fc69390dc85db05a41c78a6700a62bbc11180c3029a0cec19e82b505da1c4c9728f8b1b2d0bb65a68b5b0ae6112c58495e121ba255c4cb8efe844705a41c78a67169a030c5ad814d15de0bb42ed8b510446082c2d780cd011e0c941188b0907d232b407a80490c8a39244ca88bd070a04b21f4c169071e030c5ad814d07e233dc6748efe864b0e3c1ac8c3503463cba105c38f046e082a111c169071e299c5a680c316b615cc2ed8b51029a168c19d833d076a05fc15a8627145e2d4c5af863b0cd6264c64f88310eaa37ec5ac870504450bb65778169071e299c5a680c316b605343578abd1502446c8c68b092bc216a42d6883916be37ec4158a091416327c76a8eb1064a023c11b8359186a0fc40d181190b66263412482ed1a190c960b4838f231a16a441c8b5f029a030c6fd882b140e23ac5778a67169a446c58480492bc22d6c192820d070a38aa192cd21071e030c1ac8c3503463cbc2538c6724b21b0c369420b86b230d40cdc1a3023105362298b4f02d20c945ad8045029a082c2ed819a8417053459b832516b6214c5af8453169e05a40228b210c0a28f455e8a811bce16aa0cdcb51166e2c844298b5f147a2af454082cd15dd05361928b5b10a62d7c3058b5302d201143858453169e18140a685db213a196c9f78d9b1d0d05362298b4f064a2d6c0b4870b10a62d7c30e861f008a2c843028a3d157a2a045a895e3161205342d785a9019a177c5778b4d0372360445d88b9117a327c6328933132a13f4774874c829b05a41928b5b0e16114c5a78605008a214c5af860b16a6578c40f83e90896118c8678f51046e12d423685a5041605340c0819b21fd082e2368475219e1c2c51489e500ea0abc4098f6f02ea082c6fc44b582d2114c5a7832516b61c2c302885316be433c02295e31ea208dc5a68b2116120de4a4785ab019a2bbc0dc914b1b0203a445d89e519b259ba231cb5916be523c5aa9123192238343ad8bc6864b12d4192861d0c12118a293c93f0a4d12d630f860d08c714f45af43eb8df63cc2192c7cf08a62d3c1928b4d15de0f2458492a5127e364c59b43c995de06e43e781690e22216c5338a3d1502090c17b805109be2d443228bed166e0e3c59083c908c6159433883eb103626543cc8b531a6616247d7446382d2299c1c785df0e22216c2768473103250ca1e4c2f7037227744ef8eb110fe19c450f927d079223f21f5c7e30fc21bbc3a88ed116a90f5e0e98204864b12d42298b4f024615cc25887cf02d22bbc02981b9064a1c4c49f8b510c8a2fb43388b3713220e4463295f71c061f0c5ac43258ae612c43e78a3d157a2a0458495e12b063cc402487ab064a26744ad83eb09920f1c4218462864b0e1402482f70372230c478887f02624c3c50f82a1064a20a41eb44b588a62d3c2b984b10f9e18140b489d713ba3c7c7588aef037219c431c863f0c8a2d4c5a885db21ca427492c844b22361204af084c2824712c43e787a902465784ac189dd1d623ba40dc8aee824719242b987cf127e2bbc5a881b902464d42229c5930c0e14f4a3943eb8c96414a1e3c6ed0ae6296c8b787e50f56225c6f442dd870a012465489d1210a4c3a0b4c16905b908ce31f8eb5078d05ae119859a8107181c7248995132625c464f8929010505a61f5816b0aa205a41c784530e2e1e0c69044538aa20fac1c7816b16ae2d6c2298f430bb6263a229c79508a605aa0b4c79502d205ac25a885a82d32c842a88b4d0f2a2c244298b5f291e05a42ed8aef0e7e2d420b4c85316be523c590816b0e2e1e54584837916ae15445a686e9147a2af45408aef009206e43e881bf0e7e2d44b3d9241089603d409788bb117e22f466c895702d247cc8648be9080610045e6473f8372)))) (q (q (q (ReplayFast.packedGroup 6 0x1fd641185c68f8716243058dbf0b7516f62988453104e135c1818aa70f8612043fa95ff0d1a0c8407a8453104e1cfc02388230b8e18ec2c4860b1b7e16f23fac0f5101227bc69787d18c8a170a3e1c531104e135c1818aa70e1a1b2c367879906aa03d42298827154e191477980351012171caff87eb0a7914c6553870d094237343e181150a611f0e41384a1033a312c2eb85d307da18e42ee8e312bfd135e55388270ea2135a3e0c06b154d135e0be839110b105f611892270e1a3df464a81a3002e366c16a817d2626135c3fc47958f2a1e96404838903391e564f78c652746211a32dc6e52c45196632d8659002d1e0e5ce875b174d1cfe5578aa7104e0e74392878308a61cfc2e386c304f11cfe39f837b03391e0e3228e2d104e182c2e38445073a06748db94808e7f2a9c392839d033a290c1f686c38bb6205c1c883ce8d1b0e3c06146579c8a35721d8c0db0761165e4b888a5061e165a117c611045d154639885f68a7b0214075882304f214d602d8046835f2e7c3b0876315a2294455387cf1e3201846e5896b035e150c2ba41af95a22a545cf8671035e464443645319b36243c0894527894e12a408a95d3022513b63d89101173e3fbc4ca44878c8a20244f789f9199631947588f19213e121c88084ec890f209c322880913e2327c41493c10a4a18144f78c65108e27dc4ab8803096216cc30f84ed0a861ec42438b9f0de2130c22584da89db20244f78c6513ce13f425bc4b5173e1dc4a9f44b58ec61d6ca8144638cae4d0a229cb890eb62e121f6cb7b0eb62dda1f4cb6b0eb62d9a1e4c73d17090c0e181908b070a0672190d5a316550c0e58e83851605067657e875b15f105a60b4819d226905a6064819d02a90536a468f292839052669187b5261504763da8c588107194c4a04047829214f40418047169e0c8459b8aef0b0217a41818b55023a048c5ad814d147a2af45408363071e0e445908e0d24462c2406d89770dde244c3d289a68107011c5a785810bd205a40418aef0e22205c2ee9033060605a4041871106422cdc0918047169e05340dc8ae70cda2c844ca838f05c2082c4b895e32cc2166a181c08306422cdc0918047169e05340b48aef02920c0c59083c916a616045f943c9903605221d1c0db08ad0e6e2578992868b264c727408382d20c8459b965f008e2d3c5a6808316aa116c091907b15dd064e1c889ec810705a45a6812316b615cc1908193166e05341cd8b5f01062d4c40f8b590f3a1d5443b83a31a8d020e0918b5b169a011c5a7863f0105064e5a6812316b6011c5a7814d02d22d443228e49132a26444b88d3318ca317486f845b09022d546fa906e823b064c5a6811d16aa05a438287fb06422cdc0918b5b008e2d3c0a6857307362d7c98183450c7e19145a98b51103e2d643aa879d22fe21dc1d1c3f1124e57821a2c12316b604745aa87fb03262d340238b4f029a05a4382839b16be4c0c460808306890e6e0918b5b169a053440c8b5910362d4c31f8fdb1c91064e0b4811d16aa1c143fd8321166e048c0238b4f029a1abc55e8a8109622bbc0a48303164236dc0c98b5120861774953881686071c14618838f22ee3d9ca05805100e20f941818eb8823b0c8459b8169023a597c584411d824619dc5ac86790cf61fec1908047169e05340b486af147a2af4540824307362d341d18b510c8a064c2cd811d132a26446998c65197644ac8ae8cf713ce38a208ec047169e05343fd816902460c8433b8b5904860e6c5a683a315022af43578b5107921a3422589a30aca449424088190239064e32287fb12da31c46328d2f1976264c0c943c98c8a1fec2cc896d18e2319469789932202064e8958cf70326279c33681b91e790e8e38885dd09423efc02887c08737048c5ad86ef008e2d3c0a6845b0ae616644b9895721ba2bba190c3ff024605a41cd87130e222fd40238b4f169a1c145aa845b13360c821cdc14915de364c1cd812302d20e8c2ee84a1084601441348c3e8747048c5ad8aef029a2d3477f899118ca0d046c5917f05d90e6e577834102462d6c023814d102e362c5f585dd169a3bfc4c88c6522fe4ce41a2cb590643207c5a9414990b6048e577885316be011c5a7814d02d2050c56d8b20808f053451e8abd1502011c5908aef06f60524584832110a62d7ca4781b91b4e281c5058a0d117a3ac443f88651ff20bac09185df0ce619b45a6856d28aa0e6a091c14916122bbc0238b2106f605a4190885316be523c0a68da7141a21fc43282eb1ff2282c7588a07117a06e40288123147a2af45408403068a2d3477e8ee90ada45821a2c4731da21fd4942432196b605240288b0902d2048c3828aef029a088c5a682b79dfe0ab616e8996829305a4091870515de0524429804116a22fb459b92a50462585c1c880531ee505260b48aef008e2c840a68b5f291e06e46d38a0b141a3ac443f8ff90292176ca34866c82932a1c6c54123808e0ab45af948f02462c84577814d02d2369c506887f1ff205249528d8a82932d7c5aa83a3029237ea156c12315de047c5a88bed166e0e44091885302d21c4c293964f166d048e0918b53055a283440d82b6855b048c5a980471c1a2c245aa8aef16420dec48982ad16be0adca478a07065e033419085df0b5a112c40f8462864328f455e8a810791048e0238e0d00a2) (ReplayFast.packedGroup 6 0x209c04d85c7021e114c25885db07da06747e5858103720e8c190838f08e24cca1a3c8270136171c25880bd154e0e3c458908b060635ec31f860b068e067204dc10f08a612c405e8aa7104e02142ed809b0d5a16b48458303019a06740dc8049026222f4499918109ad07962ed8d212cf5026e3a8810f08a602f40428827029a127c5dd85db1ab608e404d881706c6149c56a959d03ca31d44248933153a2b643db8f611271149e05e80850bb61d4404d88270d16147e69084ed80b6135e4118046893f28540f288bd021e114c05e80850bb612c4413868b21160c0c24f84d72481127e413810f08a602f404285db142a07943458303211622f42d680cd033a06e46bf41e5817a0214087845309622a9c07788272b3a2b547208919029a043c22980bd010a176c9c8908b0606086480f8c79069903be39285b701dd043e413810f15aa2fb40ce410f829a209c08785c70dfe06e40ce410f8c8a043c190838f029a122c05e93911ab606743ba8a9d15b22e7c3b886db0e7a3c3c3db88830ca2422c78f85b500920e7a087c14d021e1b6c5cf81e50722122c3228774821f07940a6848b0b6612c405e9391104e13b43ad86010c8a043c3e185c683cb12c405e908b1af6079401e819d093e13b60a680bd27224ec439e449f829a356c11c875b0ee207a456c924f0a8d121e3ff8daa83cb191405e84b11af6209c181908b029a122c9c886bd136e23c490183192c3226d446889af19b2327c1e68d5b04723bdc8ba87ff0b1a0c9c19481e502da369a16dc7631f3e31d42b78860848f18547ee414d8f0602f6413814d2bfe02f456a8aa7048e171c30593391426327c6d381430641091e5538827029a57fc3858247017a2b540ce8bed08a6176c40b844502860e52123c827029a57fc55380bd15aa0fb4075853d2b32171c0c5c247140105360c58827017a2b545df89ef18ca0dc40a6418b904e02f456a8bbf03161fd2103cfdf0641062e31f860b13de27e46658c651d623c64880818a829b209c05e8ad5040e0c3420286af101227c44f78c9f17c23f640a6418b84723f5c24f414d9986212c11c8aa70f9e192c25b805523ca062c0a6420796b2062e3ad8b54829b2a744e740bd829a114c41380bd03160c0c10384872bfd08e63b78761173d081e553870b05b61b2c553868d0642062c0a68453104e1204322805b0f861fd4023418b85b61f020a6c4ed029a062c08a83610462422c363835b09020b6c05e8aa7104e081c346819d06421cfc0dc8813008e208c2e885c70c72318a103c11506c208341ad8363154e1d4441395ff1c4e27dc6548957033a1bf4024825b106a13220c5c18b029a13b42548481017a2a9c4138a47002e0d841ac82bd01ea149c1b186d50e161c3c0ce95ff211601247138cd313ee27bc4fc895718ca3344264812f22da147c2a182388317053427684a9090202f45538827040e291c00b836106b20af407a852706c61b54385870f033a57fc84580491c4e334c4fb89ef13f2255c6328cd10992330c425812f0a3e062c11cc165096d081e5538827040e1a340ce8321079a1cfc7fc8047104624c42e38c9f1a75081e0a6811506c208c4845835b06c602f441395ff1c4e27bc632884b0472208c1034239904e57fc0a6811506c208c484580bd06b60d8c71389ef18ca330c0c189fb10fe27c464f941d267a20a4292858a829b13b441384a9029a005c2088aa70a6221620a6c3f105b60af411c840f0d9a2a9c413870f029a1c2caff414d904e0c0c84582db017a389c4f889ef13f64cf464f8c6510fe053466188290a4a54e425b45318d1a048c39f832089db2a9c16d882709da29ecaff44ed954e0b6c276870f04621b42276c0bd05b6209c84583031c4e27bc4fc8ccb18ca334475884d70bae468431c86591e32211c4f3909f1096171c201860b09da12da26bc0f51baa067224fc9e7096d0b6e4138aa7093e57fc6cd82db08a604543cc80bd0a620c84677908b06061bf47138f9b09ad14c6413849f2bfe2a9c6cd82db08a604543cc8dc506fa182c40484d78b8e27bc6458c650d9225e4424449f954e366c16d8453022a1a340ce83210e7e011c20883610d92174cad285db07d90b6e553849f0d1a0c8441387990c8a1cfc43680471426327c16d860b0fe9127e41385b30f3202f4aff87950de23a0a05ed039154e02f41f48577093e135c386868d0642067402895a509d6177c1f640bd87d214c42298aa70e1a02f424d86cb0f3216f4346864510da284c50c8c9f1d620674acc81b907da19c42ef85651c3516f64138aa709361c3436595ff0a62114c3cc84d706063f9a05ecaa707d21c3405e85bd1b36575c00b45bd833a209c2de8321108621d4aff86551b5d21d6553873f0245210e553870d0a62114c41388230d96171c3cc864d0c160f3474445bd954e1c346e685bd104e135c181868d2bfe20244f88c710caa053c41185c721fe023c83683ec8cab060c2988453104e135c181908b13e2327ca0e8525105227ec43f89ef18ca209c648901107f2195499e858b88520bac25b41af829e0eca05ec48107d214c4229882709ae0c0c845819d108657fc40489ef13f2332c6328d2f19a23ac400086451a923c642e185bb035e417401d80bd0ff6162c3b8876f0de600cc030845f1819210e2988453154e209c34683210e7e011c32288338f86)) (q (ReplayFast.packedGroup 6 0x15cc1f58385037201244eb89d5117a327c017906101c50ff617b8499070a21f45428b6514822d9c92d8a071412283478e8ed510fe375c798927d143e49ac0ed81e7076a46546f783fd20b1126657c8af715e2496c2b98f8707d51226388941888f70e3c36e8d0088a71c14610444f8e0a1a921e4c5db0bba0f242298619089d114e7e58823008e021441386050e26597c9ef840518f6114c40f8445093235946ca847b0f322f5c50d887f0c32495223dc81f088a17043898d65002e1964794890f1466510412f86030ff21e24b2b4453904e3f2c63d8823008e0214b2f93df080a525c2298fcb1046011ca57875522fe35147cc4453903e3f2a227cfcb1046011c0428dc1161a016c0758b7d0df6207ca57875512210f2641385db1f960214b2f83c9010a0fb6346885a87d30ed42ea43c989da3f2a1e0c79d130100de1bc82eb08021ecc01b43a38106225c8c8923886cf038400493b8868f11cc38e85df10ad0c8662584a109d60d543f686d08607426c35486a503a61f9c77042cf8f321f5482586d2858728bc1f18a2f04060cfc51782030c5e292c2d386aa85632c1c7fa8b38851b35540d98a1285070c141ff91c317a508e61719130844f16240e2420786ce2bac1b98b1e83a32bdc06d8b74833b1c4c67c410f941e217a069d391173a4ec41e48b6680632d045a286770136034c087819d072a2c1c0a18b4300622ce42ef81d119ae327c34b882b089618142d440318062074650989af099a50ac59e40318cee29f455c8cd7193e06cc34b862510562cf4a38844f0c3e00c42c68efa8367335c64f86971056112c90b419d821e0d8c0698aed14fa28e455c8b4516821f3c04d824307262c7c1e6867703722f945e98a071412283478e890d24d2270443f869723e6078c7fc8f350862240448182c311e62f9c113843707820a0a087c0d316822d1433b809b033a1c940d988170bb6177c0878b3c8367026c5a080d3033a1c9441391ed0186299c22285db163e014c59f9033051a0f34305820d03a23a220cecaed1a0a2c1c85b819d01862c7a0cecb43168a067459c804914722ae485b8b1f03724b0445d8953135e284c09781312192377c4308d6f016211ea087cb391686043c5a2419d8e4606ca069cb4101a6067458386f50dba2ce45338b42833b034c36a819d0367177c40b419d81a61b545a28b41104e2ce402986db1686205c06184450bb62cfc14694710c1608340e88e6481a72d04576809b06c606741c98b1f01a62ce436d8b43088a2cfc0dc860b1f5639d45038a0b098222f4758812f0cda03d431c8c2728e1034e5a0819d0bbe026c1c98b1f17a6283443f8a0118ca12c41e68aed168a1f3cb418ff901a63e7c411883e81a71004201824314fa2ae45a28b4110062d0c38080d313722cfc8c8889709ea305a0cec395160e1b740a18b428247153c34e410f8f5a1cf205ecb67161642dc591409b833a026c1f48aa7104e043caff872303660fb42ef81b9017a18fc2e38239104e043caff8aa701360fa40d983ed03720ac405e863f0b8e177c391881706c62b544118123061a07fc67140bd81360fa4413810f2bfe177c5538723102e0d8c05e82070cda20a430585c7059e56747079596859f177c11cd2a50a3d081e0a6809b07d22a9c413810f2bfe1c8c05e82391326264464f8c6513ce565c6b78bbb096e348410342b1904e043caff8aa703660fb40dc809b07d205342ef8723017a4e446ad823908a619145f68ad5254a3484845830306420ac42b294cb0ce22a7456c8b9f132a264c4c8899d0dba07a44868e41193e319443f814924ea13f43a642b1904e043caff8aa701360fa40d983ed08a62fb456a92a50e46177c690805b008e0c84028864509d6120441941b381360fa4413810f2bfe06cc2ee80bd0b2602142e38611154e1c8c1d1863f03720c843368d212a1e26420d9c827021e57fc05e8593010a171c2c086112722114c32683a303722734190866d15aa264c1c78c02823b162432780ff0b7d043e0a687a513de319498f89f1193e08e45dd8d6f021d026e41384b1017a026caff865b100a27bc6328d6f029a209c04d95ff13de319498f84b1017a196c9c889f7136604744f88c9f0472043ea0984b681fb1af416786b88137209c08784530136171c1a38ad5033a0dbc07e8321079a0c14158858107da176c30581b28563209c56a8321060a02f49c888a5140e34ea07ec827068e2b5404d85c7021e114c05e939101fa176c1f682b11f9616041c98c0314264ce207ecaa7116203f20d9c82715aa56748e1882e81fb209c04d85c7068e182c56a819d06de03f41e881b32b3a11c628e882e81fb209c1a38ad5029a422c10c819d06de026c2e3823908e22e7c3b889ff2b3a1edc3da953f0ca603f4a778d3888e302f42588d7b068e1d6c9f142b1833a422c0248827068e2b541b7814d0136171c05e93911ab608e41f685810c220ac424f8b9f152a2b443b1963f1b9611c422684891dce26ba244c8270136171c1f68611029a0d1c56a8d5b0b02067411c908b00920dbc158849f15a202f49c88a95173e1d8c2cb8989096235ec80f8e4b0f5e122439884b70bee06442fe447188e2557224fc75b0ee2116cab48a9d15b2372c238c599061e0c444b98be712ae2fa21a3c19d08e20d1c19088270136171c30581b91b4e282c758933288e3) (ReplayFast.packedGroup 6 0x2bfa2dacda702c60fe418c839d048651e4a599079052a24bc04087ab18ca05042f68d9c8b2f327c5e98da70a4a248c1fc8c4702c60c1c8c58577078633649c285310052223c455889311ba372c05980cd0c0a164c7a480e106f630bc0e1954303de071c3b28aa12c122e2a298c329065a0de41bd802b03862bfc4498bd50a6115de28a8ac50aee2b8405180a119b2327c1e1830707f2369c2168605125e31942cb80cd06520dec55645979e9233dc564457780b2015403c807b00ae01dc2bb95030146028466c8c9f078637241be8dd108621a44675458b8bde24ea2bbccd9193e15dc5668dc90ea20df461781db251915de64f91968a2b327c95641c78d1e071a21cc4390bee437c28a88ed0a8a11844a484948adf207c222454f8ad618f4335454b9e36312c0d281168a8f317c3f2453d892615142a585f68a6323740f742db8ec20b6a234c2b502f601d21ecc3d92a29039e42380e71091104e82d8af916824c9c5c242e5841a499210bc2170f6e1004789428f8ede2694a08423f8c7e2e5a0ddcaff168e30145c540e79f8202a2026c85b103a14d440d871d21ce1c7402684691ac1013640e871d0f2620640fd828f1ece0f94073833b0baa06ec1b184131b16076c0ad8047096208fc7a38ecd20662aac50a8a1918ca22f448c8d331d62000447a92d9009a181c5888b83167e38ec57b423f80a21c742ee84232086127411f863305ca005c0a2cee502890136819905d0cda24740dc961f15da013457b45278e3a216c3c08d0a89d31204274451f8e2e28a4700451d808e0f0c97b44ed92b6230c275c1b9070a04ba260d18d013a0e52087c10f0fc512de0288346893f03fc07d8bcc85af06746cb82d72bed122637d931707d709544ee431f8b32112c22742cf903a011a084c10921bd0ab62ef936a84ab0e1402486fb037215cc66889591d6204c486e8eff03bb03346ff411d9c9e2bfa05ec11d15fe07745a380bd17da2e2a05ec11d23d22edc40d82cf04aa04748f48bb710360b3c05e94190c7e07745a38baf0f621ecc57f8add14ba2a8464c893f06c601441ca94c509be207450a8a191436570c02389191d6221fc850830d14fe4ba484841dd823a47a45db8aff10360b3c0ee91372cba09ee8db8e1283bb04748f48bb710360b3ca0c80bd055a18fc5d787b10f662bfc56e8a5d1542207469080470bb6177c1fc8e1320262e2cae18a15143618343048589156e34cc0f380f501f645d444b8bcb19de30d44318dcb16320834342827b0626077444e42ad823a47a45db881b059e095657f95b5103a011c303863f2025079e27e8c412651047642d879d28321e6440d81e71bee0c7c0ce80bd0f3a206c0f394191bee0c7c1a0952d059e18fc56c8a59153a1ea43d586af162e014417b8385055a137c2ef8b891a4244dc11190f90dde04744998995142a287c33881b509fa47ea08ec1e90b1223ac6998ff104aa047462a42ad8f3a2c5c6fb94192b8655cc87c82ad211d0c7e85d8b452972286c5f6887f171249f449f8b1683cf206c16795b50f3a50646fb952d0c7e181c3368991133a319443f881d297a5084b2f927d162d02f6a0c871307d61e7458c8aff070a1c44ae18049063e079c05e881b059e1c1487c863f03721224a628b47142a28645f688bd1d6248140988c230cd90bc64ca8a1505e11266916932c89130fac3ce8aff28321c44ae187131632012405e881b059e1b5465281b9070a20741c780471d1e384c19c8f6914290faea0c8713017a206c388870507d643e218fc0bd1036506438290f90e221c4c1f5879d063d0bc631f82f1074606d4851431f817a206c16794190e0a1604ada8589171618fc57f871316322b74550858f0b221fec87c86d5103a011c8098e130c0a18343048a1521ca00cc78e8f96859f2e5c3ce8b9483cf56d416781e7063e2bf20f3d5b5059e02f40f39137103a011c18687fd28321c1487c87112b86116c38986d50f3a2bfc58c8b47071e343c1da838513fa0ff666b8c712cb21a6a18fd4190e0a43e43888b6b08b61c4c58b8baf0ffa02f436a8013009244dc40e8047061a2d141c78d0f076a50841c282f7085224cc4988f1f2cb61f4c26542cfab6a506438290f90e221c4c05e881b07fa2ebc54e8a5915b22e5458b8b6b15fa116c1678cd718e224ec18f859d0cf219ec06888670b320364307888e859f50643898b170e222dac57e80490e0a43e422d8baf0daa23a44a984cb098e12041c282ce87fb56d4a0c870521f21c4405e879d16da116c66e43eb972a18fcab941e7ab6a506438287110e2602f418c95c5103a1e74a0c871328ed03ce3038f26817b4f64a0c870527ca1c4c24486d5017a2ebc5d98b9f16d62c5c5ca902324b502f6a0c870527ca1c4c24486d507d603cc05e8b1d16222c2c30581e71f5502f61fe8499017a182c5c8888516510ff617b83fd09332e945b8888516690ff605e90071d5d0fae57f8bb716da2c645d08b97070a06e4024867717a23eac3058b7d140e282c45e8eb1025e19b407a86391d42309c5c540f3a8321c1424487130daa1e840798b1d16222c2c589860b24b6079e5058eb11dfe2ba2079d3e507fa29945728b9b174a2dc42b983eb13ae27744ef88eb1e3e3ac443f881516064c3c079927d03ce1834304856f0f950ff618c83fd0c16187c30e8619159a29345b28b9115ee))) (q (q (ReplayFast.packedGroup 6 0x28405280cd059248ec264869509021b4c3cc8aad0fbe04d409842c9819a027c050895b11860b2219bc05700b201dc03c807b00aa0a8ca8186d50486028c04f83c313ee32a44ab961904b6444c10681db075a2b741b58337067d0f0e02b805900ee01e403d805505464934a81436b876a0daa1d6c6d5013e02943dd870d0da64664560436b9782331ca8e4367903e2b3219bc0cd0daa027c050880b065b27e466882c982622ab2151c7050e0e2b0438186d505462b7457080a3013e029471389f71daa32a44ab91130996076c2258f830d550a8e382838715c10a165cd8fd1171d099e9f69614838f4c7433641639342280434c882d03b60ed49d540c19042362a05bc0eb10b5020664f8dc9078620bc29280b7054600ac0e3857712460c1c1fc9385188e070c0b18893138e030449d85ef2a860202060c2a30d1e1cdc3b94081816e327c6e482a3078620bc29285770056224c47d888f11b621cc4658923060e07bc6fe828501820504040818f0b1505f6245887a816f336418383c3065a00a479d81c70aee248c64f8dc9105e14940b682670d1202dc19b88731b6a232c456817d070624ec39b83a7075a063c0598367028105f62bb81c7193e0f0c4178dc90a4a3364183832d0052099c344816d066e36d405b80fd124605f45a4893b080a0daa0bec0fd154a15dc0e38c9f078620bc6e4852519b20c1c196802904ce1a240b683371b6a372c05b875105923cec1b1892307f20de49c28c47208e2c6c14080b31756023438d8be702fa27b4219907086d71cdc9c24337860e248c64f83f9231502de66c830707860cb464f882f02da372479d80fd0aee248c2ca80b7066e1d8c14c918b075a063c2f78141119222ac07083831762207c5cc4337816e16540b68525005221cc456923084cf336418383c3065a327c417816d00523cec1338595016e48c464f83c3105e3724292857712460c1c45388ad118a21cc14c918b075a10242f7814084cf336418383c3065a327c417816d1b9214940148f3b01fa15dc49d82670706033c5528ba3256a537a133c3071276327c6e4809b0e5a33641e1832d105e05b429282c900523cec0e380fd0aee248c18c826717462a546da836b0532462c81a8da9075a2e7405986810cfe21ac43788cb115a23ec19b8367a6460382133cc9f078620bc0b68dc90a4a00a42bb8923060e12cc1a188731126232c45688fb06ce0a1430882668593071c66c80fd1ba22ed20e3c0fd0aee248c66c8c9f07860c1c6e4882f1f9a477c29284070b26111c2f48615038e3cec196802910e6224c45688fb06ce0e0c81641c7888e248c64f83c31f9a477c4178dc90a4a15dc30a802b112623ec16485ef11ba0c1c18c893b1596071a223c3191596111c2988c9f1b921d941e1882f23be3f344918596888f0e7418c8827193e03f43e78b99103e4d92203cc9f0aee03f42da8a6116fe188447988c5125612ac1e1882f1b92248c66c83072a86111c203832c8b6b12ac64f8dc90eca477c1e18fcd105e248c29895430b2f111c0b194350592070c98688f6888f00ac64f8dc90eca0f0c417852523be3f342bb8923060e21cc44984471196237447d893b03de0b2406081c328c9099e64f892b078620bc6e48923060e165406a893b0282063c1334531993e0f0c4178dc90a4a477c7e68577124633641838f3b065a0e0c014816d10e6224c46588ad11f60d9c203c59501aa24ec1338337880e102419b92d684cf4e146238267066d12ae64f83c301fa20bc6e4852523be3f342bb892319b20c1c2f493230c2a368c5228a8910e6224c44788ad11f6550c2558f3b065a0e0c1b344ab993e0f0c41786151b9214942bb8923060e12ac298458b852a4e12164c3c3060e0ea4a1a82c9052914c6223893a8a2b2a945308bcc895717bc85c81c32869111e15192f9038d069eae581a685ff0214b35427789161dd2133c081028103f64918c9f060e2f4c1fc8da70ea24e1462382770a62165c344809b0a2a099c07e8b79010a19d42c58b7481fb327c5e985970d12026c40f80fc8513205c2d583631f7503f664f8da717a61d4449183f9270a09dc29885970d12026c1338c4701fa1a2466c830706320e744c5949d0bde40f207ec531073a03f439286c281fb14c41838c9f1b4e2f4c3a8892307f24e1413b85970d12026c1338c4702c614948c5857719ae209c18c839d206618dc8088a15143634cc720887f05124a949e88fe509161b6c3fb867501fa170c7878c5715222bdc07f8bce8513404450d887f142a34cc48c88bd193e2f4c49183f9270a165c28a83c31bfa369c62381630a4a0c1c8c5857719b20c641ce956d2d06000416f914d146e465c87d4267904e0e7438587bb248a43343a7881f088e39542ab807305120b4c17f8da904ce59ac1e78a670955165e64f8bd3060e248c1fc918b1b4e14942bb8c4702c633642cb8c4d112630bc9c288dd0386550c0f745978632098464f8da717a614c428a837b06ca1f3c49183f9188e058c2929385060e462c2bb83c315da399c5388af315f228b43bf89c71b9645543b98281124a1cdc2c388a48a63327c6d3892307f2311c0b18bd30a4a4e14183918b0aee33641e18531005202cc449888f1b96237447d88ab118a165c2de8bd50b6a3cec1bd80e11e0616540a08081066e24ea2dac1c30b6a07ba2decb7d1b4a) (ReplayFast.packedGroup 6 0x512416c83b3104605cc0aa412985462ad403b807900ae01ec02a805900ce289c051809f126624bc49b88eb18ca3ac409486d50dba2b4409a832d1a42076c55c821904a50cb603b807900ae01ec02a805900ce289c7dc953f05fe378c55c42ff871e4712094c8eb117a2ad403b807900ae01ec02a805900ce289c051809f0142444c12d81db041a086455c838f186a0cf407a80cd02522ab2151c07700f2015c03d805500b2019c513824306320de41e6951d126623ac15195030dba5862151c2a315b20f341bc951d1262327c49988eb104e01dc03c805700f6015402c8067144e3ee40ed91130dd22b0417f8da685470f341bc951d1262327c4998f1f11d6209c03b807900ae01ec02a805900ce289c2558751096a369c17f8ac10dd2444c0ed82a31e9d0bfe30290cf05fd0486778842e8177119c2d440678242019c57080bb03b6015c02c807700f201ec02a95030de60e02033c06700ae016403b807900f6015409095030176076ca9f8257065a1bbc56e885315ca12d44298ae5028612ac55a432d80ae01ec02c807900aa01dca9f80a3014a444c47488eb19ae275c6eb8ae510a62b7405e87530fbd095e1c28aac824302ec0ed80670146027c052812115820cb45708705066e2b7405e86fb06d6095c10686cf090251d49004337865a2b8419b80bb03b6027455a8121075a101a19bc09d066d101e3828ac10146027c129820d1dc21b3c240809d156a214c5728705013e02943f386a5079a112ca8e89331e3e13121d6c85315ca23a464f80fd157a208c69d8acc865b048456086fd0176076c1c041218242090c05d83ad065a1c1c367901b0f32366c3df8acf080e2b241068ae103b613243268acd10462af476581db0146027c22344c98146027c4238447942a23ac1c38252880f02840528115191630e42f38acd158a18e4303866e865b1c1c42982ad20de2b94562832d084a2b221d6c1db04860eb457082ad00990eb656e87070df2028c04f86cf0d9608343cc825706d7473490041218176076c121836b15ba04840268ae10df20e0640289f719520e02090c121055a2b821c0c38722250dae2508ac909361c1c05d824302422b84429809d15ca0ab4562832d0d9a42640e986a32006586c102432d8c3215fc3cc88e2824312840908ac8859303d487f4121955a191482e838b19be202205dc05700f6016403c805500ee019ca9f82c9156a0cb4570836b15ca02ec0908ad081770e040f486f3017633d4889412180ae01ec02c807900aa01dc033953f065a2b841648ab507020dac57283ad15ba048486d43ad8146029437c8755088d0dae1648ab5065a2b841c0805700f6016403c805500ee019ca9f80a3013e02941b586d5075a2b7420387071582201c4fb8ed51952255c12d820d099248ec240844b0d561d443ef87990da50dae1b58add075b0e0402b807b00b201e402a80772376540c0f486f307590dae1c0805700f6016403c805500ee019ca9f86f906d6101e03d807900ee016402a80572a0647f467a9214865b0cb4572885315ba019c1648ab500ae01ec02c807900aa01dca9f840713ae3c7490a8ad10e0a439a196c06705922ad402b807b00b201e402a80772a7e0cb4255c3cd06f2360ca8e432d80f601e403b805900aa1d448be84b48593019c1968ae109560cf419f8363076a2ab4a8e82c9126a2b9476a8143080e2b72164c32d15c2019c429881d15ba2af4203838513be21fca52839b059112ae1968ae100ce12ac2038add10a6050c572440780ae01ec02c807900aa01dca9f87cf017a101a255caad019a027c05089d7117a3822203c0a3014a1f8490087510ea61b543538ad086cf0ffc55c432d870e0cb41b3439b876a5472196c0cd013e0284196880886cf0e1c40489fb10fe4a2ca8e42a3889648ea09ad05d29ca19141e48ac880cf04d440c8ae507362b841c382a315a20dac56e8779190a436c22581db075a1bf456092c527022b2456280670c220d9a1b5c0a3014a1be41b58a8303b627dc3538ed51f050a8e1cd8ae110322b9405180a50d261bcc4fb8ed5054648a456e42a381460e6c5708387013e1bcc09a82a30d250e6e40c840715ca028c03d807900ee016402a80a500ae050c56e84ab0736540c3b287e513aa327ca8b925b157a132e4118acc873720645728407026a050c56e824307362b0455682b70c160d9a1cdc143073512ae40c8ae5080e04d40a18add04861bbc37d8ad115820e6e028904315920ab4562861907365392223c5471505101e55a82431042101a204c82115790f0e3bc83c31909101e5578abc87871eec40f874f0a52402c866436b8df20dac54143ad900e0dae512911285930fcc16442a393ee32a412d820d248904d640c813500ae016403b807900f6015415195030daa028c572838715c21c2c3888add15821d944c689d5193e496c1b3433786f22ad2164cdef157104d619b8ae10e162b7415186d50486028c05081352c3223bc65488eb1d6224d44eb82c8826b0cdc570870b15ba1b54051809f026a083412d88ef195223ac758893513ae028c05082c9885e4804422905c826b0cdc570871115821c2c56e86d5013e029409a88ef11d625644eb84c909021b4c3cc9200826b0cdc570805700b201dc03c807b00aa0a8ca8186d522261b5438881db0e162b7409a8811067904d656080a3013e)) (q (ReplayFast.packedGroup 6 0xf401c803f02aa33fc4d789b7193e23c448f8da72706498c1e48a750d1629f20aac003151a00ec36a86db0dba2a1453a8e51072229c453e81b907fe0b5a050c005152a000c546803d007e29e40508aa102aa1eb454e825319fe1b6c36e8a8514da29d2129c8531552000c54686af007a00ec4d789b71366327c48f8a1710422a048088e1319560d3c31c8a91079229f43e38d2082ab19d401e803f0d8226cc50b8ecb108e011c31f80a48143001454a803d032e1e8c67d8aa91366207450b8ecb1501001e7208cfe800b001c00280a1007a00fc02d804702aa333c4108a9c82ab29e455489af193e369c30580a590462a42050c00714f2001453a803d007200fc4298aa10f461b8c1bc86bf181e38aa003c00514ea00f401f80071552214c40e8aa115021e8c3718e931d95001e0018a8d0d5e001c54880850bb629c40508811131d02860018a8d0bb600f401d803f193234841b18a7d07fe0d3448d8919136624cc6679181153a027e4108046800f18fc0028a75007200ec5388007071e29f43eb84ea800f000c5468a71000a29d401e8d8d150a1ba443c8a9d1042407454040058e3e00149ff8a78800b000c54680051512010455495a514e100160208aa90e3e00ec2ed8c990efe0d8c53e89e9060a39fc48b83cd0c0a33641444003813e02945488589014200f401d803f0c9a17144bf88d1136627e46678a9d00062a9436f86e70db22a8453a8a950ef20552001c03f007a02945488589007619342e2897f1366333c6998a1512f624a464f807f000e00140018a1d1cc22a844298aa90c1617dc2fc82531f5620bc3b8876f02c229a2129c0a51522162401d803f0c9a17146998a1512fe26cc7308aa110a62aa401e8ccf12f624a464f8a1d0479027e0528a910b1200f401d8a1d007e027c554863b0b8a25ec4bf8c9f125226cc67f86bd0d7e19f43d1823d80aa182c7d5882f0bee17e4152851902c236d204fc09f154a214c55080a5152216242d9803b007e40cc7428f10813f02945488589013d055693b8d7114f1029601e803f014625fc4d98ccf103e2a72051c645007600fc2e140a1807a00ec01f86d501422a5467f89b511a21f42050c0a1154a1b5401e803f0e2e1c74550905f12a230b469786bd0ff647e2050c80327ce2a442c486d5013f2f748fc407b8e0e128467984e30aaa381a03cc5f90742212a03bcebb16e9019e1188f5a80b32e5c4298b9880af1aa42218c1e804f01540138039179d015604f8067159201dc03c805700f6015402c8a270142029432294cb06ce2b641fc840880cf027c11e8ae100ce2ac4051836307262ad4556815515ca047c0428253159905560338ab1047a2b840518393156a0e4455c8305155a0d8c1e68155126624c44868c9f065236940668ac51d3a3d22051c23d15c2019c55880a3039b047c2ed8aba8147027c11e8ae100ce2ac45628085159a181c0e68ac1014653945688995132601044b88c9f15ca4c6c9918da7019a0ed48588ab4839b08f4570806705f62ac2051c45b00ee01e402b807b00aa016404f8a270db6019c0528607110e2fea04fc067156208f4570809f0146311455a40a3847a2b840338ab106d62ae40518ac9039a0d9a1b5c0a31592027c572823d15c202841ff8365269e24c449780fd18ca2af454984ca85af0d9466640a3813e2b940338ab1047a2b8438980a101462a1c6368ab9156a0c141ff836502aa0f344998471121a181430c82891589028e572823d15c2176c5568ac5016e569455a409f80ce2ac411e8ae1014601ec03c807700b2028402a805710a62b7404f82d7158a207455e83f906ce2b2402082fb2cbe540c5608ab9155a116c376836f24764aec21743678142029432289db19ed0b5e0338ab1047a2b84389893f14ce2ab4564805317da0b5c55c409f80ce2ac411e8ae10146027c050836307260e4455a8aad15720ffc182842f126622f448c8abf1592047caca8ac4865b0b0c2d78475001a0cfa151c6eb0ea649ea11ec23d15720a8c1ff8541294908f61968ab5054620244fd887f2a3a05541db823d15c90cb6556806715620a8c04f80a1065a2b44a9580cd19a90cb655682a3013e028419680f5066f336c097432d955a019c558838d0546027c03d807900ee0164050805500ae33bc513952513f2334409880cd06760a8ca9289fb10fe0e6a0e7c38d039d0a8e1c48aac82530ed4644406782522b841c3807700f2015c03d805500b2019c513812915c21b9c051809f0142201c4fb89f913f632a4668887f04b6083410c8ab9155a10bc1f88db306c108f640e8abc825304a4572885315ba019c11e8085159a01dc03c805700f6015402c8a270dc61e8c90089d318ca359a11ec23d158201dc03c805700f6015402c8067144e04a4572885315ba1b8c05180a5155a09544ee87e304af206405e4253813e028456285810c0e0ec211ec07700f2015c03d805500b2019c513812915ca214c56e86e304861e8c90089d318ca08f4568804d0bbe41d42938acd0c7e52ea11ec07700f2015c03d805500b2019c513812915ca214c56e87a30dc648044e98c6513ae390447582430d1219d467d8e4b041a2ae411e8ab506f2586211ecf051cb904a609491e882ab0f34a8e412984ae0a8c55a8067048604a4a8e94a5076a0ef41f88abd06ce04d66f785d51cba32b40e9823d1cee) (ReplayFast.packedGroup 6 0xc02a83c68647015400183228c23015400186b68c03000c02a8db08bfb015400189f28bdf000c02a87d88bdb0154001876a8bd7000c02a8c68848b015412245e780aa2132012c055000600922e2c00300aa350a2e1c00300aa2b1a00dc0550006006a036c055000601b200cc055000600622dec00300aa4a5a043c00300aa021a2dac00300aa270a0e0c00300aa0702166c05500060b32034c00300aa01a22d4c0031d21161e00185868b2f0154824459580aa1e9a2c5c055000642322bbc0552169012e001804a8adf000c02a889881bb000c02a80dc8aab000c02a86b48a8f000c02a8a5a8a83000c2f545318006015479f452980aa000ca0b452780060154831451d80064ad227dc00300aa464227cc05517ed13b600180551c49138e02a800323b5135e02a80031e55132e001805520311326001805520a9131e00190b8898b015400191148067000c02a8032897f01548f344b580aa2aca259c055218912ae02a800320cd111e02a80031981102600180552311101e02a800320c90f1600191948763000c437400f8006003a1d6c00310c50e6e00188668703000c5f34373800601545e5436b8006015444d436780aa000c44b434f80060154448434b80aa21ca19bc0551125018602a806085af0154447428f80aa2fba144c0551b95094e001904e83370154535414d80aa000c446412d800601546cf41099c864832081cbed15e102e65a38a391682267c02a80030cea1e8c7888a15142e3c7472088a51fe23b540ac8889061643545f140a580aa000c89e864d0c22217c4258f9f13ce020c4508963014a34c486f810912f6115456340a580aa000c33a864d0c221ac4247828f09f6395c2fb877111a6282c79f40a38dd2328a050c055000629245938b0f171e1f6459e407f80aa000c5958b412b76294458984f9174901f6afe90ad162500fe6eb8ba517025834198869a807b0d740cd835880772e6c5d28b810b020cc44d3403995fe3ed45c54005a8a22d72001ca7100062a941c480048007000c69780a101462a32001c8b9000629f4538803900763772001c03f1172000c54c803d150a00e401d807d14f20e3c53884eb14ea02dc40e89f480fb00fc54488b900762b7c538403f917200f4542803900764a9453a84eb14e100f653880a1151a19140508a8d00fa12c401d803f0b8625fc4ab803d14f2417c3768253152900f601f80a1151a00f47e28a7d007e0284546803b0b8634cc50a897f12ae01f425880031532417c37686fb152a29d4731961680fb01540508a8d00062a645508853155201fc03e803b143a00fc32285c312f634cc64f8995142a427c43680a5152a050c78c8a7909662fbc1e689cb1bfa1ee2052cc9f10a62aa40018a99013a029453c40a18172028440d8a908143000c54c814d14e202e431f88531542028454a8bdb078a29d408f8a888173028454a80b90bb617745388a8515522a2430c800315323b4c55081432b4a29e205cc0a11552000c54c81031542050c53c80b9152204b42b78a74825b028454a8003153204b437a814d98122a12096c0a1152a000c54c814314f202e454890b7103e053205cc0a1152a000c54c803d007200ec305863f1b4e12fc5038a0b14fa23ac7588a8714e2014453a90152706159437a8e531509028605080b9071e29e40018a9914e2064c53a8705084a2a1401c803b09d622ec45f8c9f05ba2a844298aa9014b369c07e860b014a011a05cc0b9152229f401d812d0c7e12fc53c412d81420e4c53a80031532027455082f714e20d8c01e803b07fe0d3448c8933221902e653e80a106c6000c54c803d007604b405c882317e104b640d8aa901420d8c53c89e9122e03f426b40b9813a207c05e40a180062a6405c8a79013a028454891e910362aa205cc00315321c1464c80a11522208c5408a711512036c18380b914fa064c53a881b06fe2aa430c851c817300f401c803b06d24bca050c00315321c145388c991512363454280390076028405c897312ee255c461825314f2036c096836906fe29f40c98a7484a7000c54c8039007e027455086fb0ae629d49b884c48173181c2c08003153242042cc8a79089602747678aa10df629d2050c00315321c1464c8a890c0e16045388d8d007a00e40508a7d0172254c4ad8c7111e242042cc8a7908963b3c3548a7503b60dcc12c40b99512181c2c0800315322a143828039007e131c82f844b15421aa442980c303b62aa405c8a788143000c54c8d8d150a1c1401c803f03260284263905f08962a8422780c30fce426479440a180062a640c98a7514e200e401d84ec800b00e401d81b9066d000e0508a7900062a9401e803f04a62aa40028a7d06e23d7c54a82890dbe1b9c5508bfd14e90a260018aa5000a29f41b88288800b000c552834f14ea1b9c0508a7904a62aa416b8a95069600f401f8005100d0d3e0508a7905ae2a541298aa9040220eca33434b954a0e1c53a8bfd10b90b5e0018aa5007a00fc483428980062a9401e803b100e27dc4f789b317c20d2c9754253800640e20aac5d91aa10286001803f007a2a941be8859101200164fb89b3199e206454e400380062a3401e8039007e001454a80a102aa2a840cb86d719f62aa44da89b712b223c448f938324c629d453e811f07222a2417d8c83150905560508005152a214c5548003151a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4588838517362dd4b3595a5054e2ca402380eb172609d415981fb04ee0e3c7289249170640cc07a8821244a2e52159c0f916222bdc1c2804f10b606e45ba966b1736569459480eb172609d40ed82a7008e1c5c5268b65206e01243748277071e492468b80f5140e28540978821267e379445f8b9513661ebc16d4277809e2e6c07c8b11070a0a9c02381b90152300463a876e84eb1c5c07c804f17360bfc7dc80a9147e2e5207cc0f925aa2ca2120c2010e3e0e4c138827505a60acc3f88def048103e607c8b75009e0c045cd40f981f22d9438f804f17362bdc2f583910ae232645948b8320660f3483f83f1224220845ca8f7d04ee2e4a2f5c0f900a6013c5cd81d11652194cac441d195ee2cfc1b780a9149a0c141668b830bb6470c2f540f9809e2e6c5268af70d8a2ca41bd8773167e02a418285b50bfa03e40e847738d8a2ca457b804f17364a94ad28b748d8b2bdc38f804f17360e4caf68e51191259ac81983b50bc706e473c404f809e207489086c5170633dc50a8e410ee61c7c1c982010bc6210464445e38e3e0804a808b951706214c401805916ca178c8268b928ee7207489086c5170633dc50d887f10060164588927d15ed1b16027881d008e200c02c804116221b145b282571f291b160208853009a0b0c867404f90060164594804f00822c4412b84b716ca3fd44ef887f23820b3a25bc04110a61b14026425790a6095a027c85304ae013c5c98b83096e1c1457b8bed2bc62cfa25bd03310a6200c02c8b11108e285c76a8ff5096d013e8198b831652214c40180590f46013c58882f70dc6444425bcb65096e0132027c80300b21e8c5c190330d12090c3b98b3f0efe397c57b837b037225c445e8d330f063d045ba81d1254632bc098861714ae013a3c1ce411a6642fa3b9cb8317da2bda3b7c8211729138e1e681b91cf2187c30e8a071402282c4868d3318ca3ac4928917513ce35bc87884e306e51dae9e9939c8eb759d435343c38e060f0a3a7d1a9236206d22e6d1331e36312c38687bd0b9911fe245847e8e9b06e41c284eb25c204c23a2c27f04fa185239fc5df0e3a40a239bcb3915e2302c5b14721975a2bec80e8b148e1f18e430190328e03429c92046fd929a0daa37ccb451d3636f44eb89d31c82319426646eb811e39dc79746e7ad02490236fcf4921ca0334a1692408da7214c08f95ed27291b464ec8dba8d8f1984b3f46c5823e214c25b46c384321a02360c0730fe51afe0f982208d7b023c2d546b7a0e21f9c754463181320254af3421595ea25d45b1410fa90e18c45168af715d2083410a8a2b05ee1b341dc87990b52043a2becb910afa2d0235ac395193105460a88b1e8d63011c1fc91b521d91ab6316878d08de527a351c5e706e51a5634a86ef14ed1a5658c86dd17511a4e253906a8d231e64b0b40f195fe2e2c5cb80f1168d1a3e57d8b9301e22d0a342cb630dd22e1a341caed167237545834681a67239145ec467f8ca2562233dc7ef033919663f386c486ab0d5487f465580de58e415789e48ca7080488d83931d9e169419e46518e3615c61c691768aa7384c584453d9aca366c74380168a2f09fc140849e89cb20745a94093817a024a249ca550f5a2962204c09b1055024e0498bb085eb0d741ad820d289d0a4e28b8a4682cf20ac8f280bf8ec61d8414440ad817e20745ae8d77173229844918929137a02b43a190e10e922dbc3ac84f709ea059c423831314323ac4724860d0be2101c1d740bf9aee1a0c34288c1142624a4056816716dd02b65cc89bd183a2e8c63887cf015a298440e8d7716ba02fc5d584090ad615c4249875114961d0c0ad86830d0a0a4c17a8fac8527149c149449397323b444728b7f218646ba204cd77017e2eac4de8c1d17461f3c0568847142e286476a8eb10fb61d4476890c30cd5059e5cc87cf015a15cc2048bb90926059c8d5875709e61d144ea44939f265182204c755205a21da0b3ca61103a2d7429381cb09ea0a4c30691a90ffe1644460866f075a284c0b384091e990a4e14484070702213c18a8a1312460eba0e5c5ff0bf6131c30682d6817f1f3c0568f9f142a39047398481142e3b5450989bd125221e4357879d173212c40e58ba3278e1d4c1e08c1d21aa14fc7d684f703920a4c24984e50b66173c2ec80be89cb1f3c0e580ad10f23e7c50989bd0f3a2e8c60e81c917320f0427b8753142a390450b8ed50a7e0b0427241cb8f9e02b47cf8a151c8239cc50d887f1a6621e4106879d1732072c5c6853d16362c047e98ddb169203d41ae836118fa0d8c1f88b330372194229ecf9f142a39043ce87cf015a2e34444867d29aa47543d784e5971a2984580849f1bb5072e25884810b6602fc23981250bb230e439085cf034a19842a9805109c902fe7cf8a1312522e645308b7f218648d42c085f720e613dc05f81cb0a7a003c4a744938c72298440d881d173219745ae85b30926252c1d689bb051d1946a7e83cd236a2ee440e8b5c87570eac144402f805e4cfc144464fa29e2eca320c39b06d518ee0818b628c6f0f2cafd4633964e1624594462f87020a22312cba110a62e9228ac367051108be5938b290fee2c8a02ac0550a29000e0018055045d127e0018055093d0b6e02a82da8747000c02a83a285e3015400182f08c43000c02a86408c2b01540019220878f) (q (ReplayFast.packedGroup 6 0x2e4436e8a4d00962ca440e838f215e138417a404b8f46361406e804a805f2bdc8198593100600bc02c881d000e2c44023912127364042017d0331d9a59ac42d80eb00ed001e07c965f01a200bc5b28af701f21c4c429800716ea2cfc4e68b830bba0bec25085d30846173c0d282690cc21584957402f81f21c4caf180d115ee06e44018059000e2dd401786170c3600dc5c88a4d167e02a41b781490c92192c2a38121078d052605480f90e26034457b81b9000e2dd440180590ae600dc5c88671132a264478f8c6519063ec442740f9972603e4068880300b21e8c0a489a118ca3b2c16741499006034402c87a3000e2dd45b28af7005e186c01b8b910dae19d41218a4d02922ca41c9881d05f6011c8908ecd20663b2c1ba8e811426285c18983151daa0ff412285bc82931e8c30b861b0dae15bc0ac8a150b160a242b5866510965344201836681f3200c0688059000e2dd401b8b9117260ddc06cc81917290346003966b005d001e57b80d116520e4caf6805301b2001c205871325ca365c16a95f6800f03640688b290726067c0178605006e2e445c986750db603e45c1848b000e08840ed85af08961a6c4d089a9185a34bc4ac8cff098608343328ea51869001e5c980d1165257b40298393033e036407c8b8302922e6c245803717221b6c33a8a4d03a21c94b289033011e1cf478783250f6e001a0e8c0d1165257b486080f9806e2e445c9811f0b6e2e6c0cb8b9681b3034459495ed005e181407c80d9170606be87287011e91052640181d100b103e659f80d116520e4c0cf871319322e0c28380f91736207411a804681f300dc5c8840b172e1bb438987651f921e6405e88210d9603e402340d1835e2e4cb2f80d1029106be0688b83035e2e5c0e8c037172255645b292a501b106be0688b83006e2e4433a8a4d10a62e6c81982cd079a2cfc83f839107e210040cf83590db6122c7878007841a001c30840d1805e1814526811f0bb63d245cd80cd0d1616d459f402f81a22ca40178b75035e214c3928b9b079a369c5058a0d1d6221fc57b81b91ff202a41c88c99206619b20d7c02f16ea2e5c8f48b9b023e2e0c57b802f16ea00dc5c88bed167e0e440cf95592cbe2e4a0cfc80316ca3d0494d412f8bb6439454d863481a300bc5ba8037172257b45b280d1023e16dc5cd8b97025e3bfc57b412f8eca474a068c02f16ea57b45b2803717222e0c068885308162e6c8198b9315ee06e45f686db091638b43368e79167e011c4ca83b51c8217541728cfe81a32e5c0178b752bda2d942b991e91736207402390330a5900be57b812f165200bc5cd881d008e200c02c8393006e2e4452680d1191a01b45b285dd13ea05265c180d997da2cfa036c1b908b61bb42b98eff19c2264c4c880d91dba31943b3806c81a304bc594802f17362074023880300b20e4c5c980d117060bec5b287a322323bfa068c0d10b6640ca068cb93005e2e6c40e804701a2285480840d1900600bc5cd8059006e2e4436b8675025e2ca41c98f1d12e203445c182fb16ca067c61540d19c8234cc4b88f1d0dae19d4526857f18ba222c87790411886115406680d101b203fc19e859503b63ce2017c12f165200bc5b28cc50bba2e0c01b8b91206605245c9840b172e05d63b288d9105505260978b29005e2d9466285dd2066164c7668393006e2e4433a8c03068900be0978b29006e2e445268175172e102c5c98675041e1b6ca5b8771035e26544c989911c82327c6328149005e14c46b788490f6e0d9a0d7c20f0ee21b6c33a94b70372116c1248e4f1dd206bc2cf859901a203642c1828907020d9c20087b70436425442441af92da25c46328a070a5214c49884175806e2e44413859314e504be06d80371722200c0978b651e0e31c44c98d0717363bfc02c412f825e2e6c06d83190b2600dc5c8837b02ea25dc638891310fe264c51081af1d9a40cc75d41af86f6200c02c8a4d05f609241c881b9167e02a41fd86730c6e0f120bac37b100604bc5cd8059096200dc5c88243149a36e45c182fb072215bc0dc80a91266265450a86731e1a2122097c0db1a0e36e42cd8b830ffe0bec1b183cd25ed03e620284811925013e49b825516c900de07c8b1115ee0e140278b9b10b606e438b8275006e02741568b2906062d940e8846d009202fc3a8877914521f9c5e988250d9a281c11b88bd01d2052c164812e817f1c5c156809d21b628441e18825017e1d6c11b8bc50a7a353c95f40bf813a436c5088205056a0abc05f8411035d02fe38b81750a7a3dba01bc27515ee013c07c82771726016c0238b9b16222ca44108b9510b61c5c01b875117a6281c5008e4118ca50ac5c184cd024a1ba45b24037972606e40278b9b04ee2ca41e680f916220e1402d8047056620845ca94fd080619f43d6803710b61c5c52693810d4a2d9423a846d00921ba439e8b830abe1b9c92081f90d8e03d403a853b09d6056c1b388bb017e36b2159ca4d167e02a410c860084ef2e4c027885b0e2e06e407c8b11070a09dc59f80a917da2e0c2ed80f9162208641c282b3123239047ac834d008e03d441085d3172a120466742b381f22c441c2804f173624cc50a918118ea1dbc023427797262c444018a4d071e348464c940b24923d045c1903301ea0124374848b025e131445c4275809e216c38b8af70372) (ReplayFast.packedGroup 6 0x360406680d70b5e12ac3028cec848b22ec45f88b919b232a4632832704ba106c67b420f809212641554193868205ae00a85db03b101ee32b9182808b05ac5c7807b16e24e9c0ec8045175a355c0c9882117664fb43ba942b0722285458e86e92425064e03d816b008a2eb46ab81d916062e3c0c993a7008e508c8088c93143603d443f96050ae20e3ca059248808b083c7fe816b160601ec5b893a71046011ca1190111432286c758887f0cda19c4b02804521d1083e7fe816b171e01ec5b893a7000e083c23e866d047e2eb2107c0071ffa05ac0ec8b03171e01ec5b881930c0a083c2b8885b071e502c0228b1d24920e1402480f50931083e003820f1ffa05ac0ec8b03171e01ec5b88193166a0dec13d8b5f048a09a411f95e31ea2431c58e823721322edc02485a508da126405f80f51452052c87f4269800e05ac5c78b03166a09ec5af858900f64e9c5d68f4b1a662854a158cfc848b001c0b58b8f16062cd413d8b5f0b12083c0ec807b16e2064c3bf885b163a09145d688210dd211fc5d94245a2961dfc7a880bf0b5608dc0748a28841f05ac0ec8b0303264e9c5c7807b17021784690820e847f26544c88d3318ca3f44812885e832705ac03d87170e0a37cc5db416b90b6064c04e8b03166a1c5c0b581d10bb60054220853c83a307445c0416b90b62c0c0c9809d166a001c179816b170259ac76f416b90b6064c38b8d6502d6176c00a8e070a7a129c08a8415017e3ddc1b08a2901d20a4a0f2c81f1735064e5818bad02d62c7442d87171ffa08d41c28193010a176c6908b35103e208c5d9804728460edca7e419390b61c5c03d8b7102d62c745d686e9000e064c2ed81e51a42490459a80f504f604845af88bf117220844d98c65099a2eca0c9c85b0e2e0bcc003816b163a0e1403d8b7100922e04b3585811c9e2b9c4ca8b3505fe0e3c7b4416b90b61c5c5818193046a0e4464c8b81010a00bcb3582f30b02393c5738995166a25c40b54235802a176c10dc0850219064e42d809d032600542ed80cb104604320cfd66b05e6392203dc85b033e1c74728821b071e2c0c59a873f170201ec22582212cd60bcc76442218e3a1094042407b8e7e067c2ee871d04363ff472892a700f6453c87b808527da1594b3582f30cdd086e0cf85dd0029067e0ec819f055a086c1c78b3507222c0c5c78b81274e4a8c02d966b10462d7a10dc19f16062e3c5338b8110b64e9c04e820f966a4a8cb3581d190465544023419f975a2e3c7fe81d10bbe02145c08c61033e26544c8897118ca216c62e942b0896193a0e8d3a703b22c0c5c7871d1a422cd4814808517024a8c0cfc605219e59aa0acc6d7135e27546818fa30a7e0eb48a241498dae19d449d889f17be233490389af13aa2704160843511a63e8c29f962f0095048e16c96308243012427540f9963a2cd4a0f837f04b1028e819882710b6208c02380a328e203e439281210286414407e89171426498ca44820d0f3249149b6876d27f1048605194711046011c090905101fa24c43228e14824303e404280a31046011caf680532b12207c9fc809b0eda3a3207cc823008e028ca38830d07f2209c42d80f906da016c0a193a104323d647f689191266207c3d694848147028c40f93f88147048407c8823008e0fe41de86390246553c04293a10cfa1eb463a8a151426390464f80811bfa41449d1838f1446502ca7492491cee1ba40518f2f2a8e47543d78a49015e192c2e241238242208c023882710b61a34557905082430484b2f80848243209c42d8823008e0fe41de881f0e4a4a9402993f902464e8463a8a13193e02046fe812082470e44392867b1b2d04868288f2d274503e63228b0e80ef01241fa80770e99037611f87a31a3d0366251850481a303342d840c38ffa0c24185869b001e117a03bc8b506d501660f183bf001e251a025c79b201a56ac86a87dd0c420efa01bc271055e09ca003c00700ee011c02d8af7006e2e44401804b00b22e6c5cb8143172601dc02380071622293480e94ad042e0e14054c2a70c92192c30e861f0a2901de401804b00b22e6c01b8b91005e2dd40038b1100ee2ca40f48379079a20845ca85c70cee37f485b8a070dea3c744868f41024501de401804b00b22e6c5cb814317261dbc0038b11006e2e443d6847b13fe2cfa025c7cf0096216a027c9d513a6327c63284bf1faa0d9a025c04f103a012a027c00716220e1457b404ba242011c0258b3f000e2c4417b8037196a2e44526804f17261e8c10b8ecb142e286c76a887f2b521f8c3b485a8809f4484023800716220bdc01b8b91009e57d4594404f805e2dd40038b11071e2bdc533804f24f9012e0038b11006e2e441ff935901b100be025802f167e207402384051032200c02c8007162200dc5c893591729012e5cd85932cd600bc59f80371722001c5888a4d015217bc594885b09762e4c33a86dd13fe52dc3d685ed172a0ef404f402f8b2600bc5cd8af72cd6001c5888f23070a0a9c5948047071e012c061885a80970e3c0038b11006e2e445c986dd1a021dba017c02f0096207402388531006016457b8007162200dc5c883f924fa24bc6328a8f16ca0b8471b8b928097001c40e90b2805f40cc5c18037172229340178b9300962e6c27c942b19ee2e54410912080972e4c40180590f46214c0038b11006e))) (q (q (ReplayFast.packedGroup 6 0x3b7a009c015170202140038581008a2e94b3582f300262e3c00d8b35006e00ec0328cf701ea0fc465695d0803700545c08013171e0214179966b000e16040228ba5175a19d418c803f163a507c36e89a708aa2e045328b030222036c90d896d1a6230b469784912652006a01fc0151702004c5c7808505e659ac0038581008a2e9401b803b00ca33dc07a95d107e232ca009c015010a0bccb358b81000e16040098ae71605004e00985dd10b61c8c59a8d21046900ee50c8eb1142a00545c0866d23ba2c0a01bc97b1a6631c450a8c5d0b3611542e14033942624a450a89710c26166c0af85f8804b020c4f38372802700545c0803f000e160401b804506622dc45d28a651606014c0198b35032a004c06d859d12da25cc4bb8c2d17fe21fcb2f8bad004a525433a86db06120c2c0ed81eb063a0c6c01d820d19f633fc35d84850f6e0eb42e28903035a100c17c842680770e441ac826b07e21142019c037007601143468ba5002a2dc401f8033000d00ee01b838f16e200545c0803f000e16040228331174a2eb433a86db07fa25ec4c989af0fee2e3c01d93fb23ea083467f84810bae59ac31c8ffd0cd900ee01f8b71002a2eb40228ba50db619d40ed966b007500fe01b8b71002a2e040228ba51046011c02e8b35060e017c58e941f0dea207c5d9803f1356244c581837f1c99017e04282791b52216a02ec037002a02143468045276d00de00a8037021900ce0198bb6806f005401b8823016e032a01bc015043500ce5c0966b072e067a012c015170201145d28bad010a19d400385812439005601985db004a0052019c1d9004b00cc5c78037004a2eb40228ba50bb6216c3458b1d0dba01447fe87231a424f5402e805f10422ecc1338fb32995017e3458ffd135e26d466b8eb11fc2017a02ec5db10b61a2c3918d2127aa208c179403780662e3c2ed868b163a2c0c5b88049006e18e41799259184e03d427588bf136612040128bad008a2e9458e86dd103e099a01bcb0300662e3c2ed868b163a0e147fe8025175a00dc7cf80cf109500de50a8a19117a3ac47d486de806700945d68045174a01742ef8b710db6191433a8f0f0b66355c029885b160629940198b1d0e4a00dc10680c2806f0e442d9803d006e09c41048c351cba0fc427340c3804a2eb40228ba500ba177c5b886db0c8a19d49c78ef70b120792019c1b90db619141c28049098a264447388b912a2468c0908131073e03ec07f9153033600cc12c405d808a2e940128bad10b61f3c5818a651ffa1a2c58e86dd042e0174061899118ca50ac67b80cf97662084a1140c396061a2c58e8385004a2eb40228ba50dba3ff432285b314ca19b433886050aca017c5b88d570092131445c8951026203448d3405f80a22c740128bad10b601145d28723250a3484225941f22d5017632289a1135231942628eb109fa122c02f402590b62c0c0228ba50e16030c58e805100ba1bd45b885df14ce00547fe8363071e0c8459a941f274e009406685ab019e18148af89a8819f030c0288045174a2c7402e86f516e2216c38585df002a2c0c7fe8a6706c60c841c78b35283e4e9c8ac8b5f004a03342d6844b01ae2e3c53282750b56181434e866d132226744108c6510fe2ecc27e884705421d74013c4fb051100963e786f5171e033c5b8813104a200948d18995132224346998c650656211c3ff87990b76120480d4025971e033c09580ff01f604c48ac8b5f14ca009450a8a19143624346998eb110fe0cac1978a21221a1ffc1e584011eca1502012cb8f14ca279c1228671132a24346998823065e288401282850796123401340cf917222f4632899509fa279c02f40c3acbe05aa02ec85b0e162c0c0228ba514ca090c028819316961a347fe8b350332507c8ac8b5f00ba176c64c827506422dc4061865f0d36112c22c85ad153603343bd8d691b0202bc45d8cd90049030e581885b03262d2c02e85db0e163264121805106422dc4024868d008a2e944d489ab19a223c409080f901ea08342e881a706c1017642d8ffd0f9e4e9c10784b100ba26844d48c651d62279c6b7805f8ce2468c122405d94ca01145d28b0310b6090c028819316963ff43468b350332507c9d38b8f041e177c2c980c3019e3194258915916be1f3c4238d6f04d2017c02e84ab19f909a66b7884713ce09143388995121a255419383cb05ae12ac4a185771efd09162a18244819f2644484867123462554193832b0aca0f2c06792850512112c28e869a818712c43e787fd0ffe079c134869b0d32112c29192850186159474a8a5684d326844d48c6519763ac44f38671234609161b3948a841f2c0c42d8b8f274e064c5a5868d166a01145d2915916be090c0cc8ffd14ca2dc410780fb04ea09143ff830904d226846328d2f1976279c8ba849e84d32c0c024885b03262d2c3468b35008a2e948ac8b5f0486507c0cc8ffd14ca197c34d839b08b220845d9878505ae035c6728024848b064c5a5885b0d1a2cd40228ba5160645645af8275171e3ff41218199283e4e9c5b8820f01fe2994134824484eb0114410960c84d301244d489ab19a2256475888f1122636048c391a322a609744aa828f05d60dca122cb03171e216c0c98b4b1ffa0114346824303322e94a0f8b3522b22d7c9d38b71041e03fc532869b089620845d98785048a) (ReplayFast.packedGroup 6 0x124c0618009036e39e2004c0251152369c5058eb1140e24341e680a500120c241948e4f01c1030e5dd87b1174d02966d38a0111fe212c20189e7079a00941b588c7098e17e406a92f7061604fa03fc827079a000c55d868b06c6034406780a50c72028c2e881af01ea181473f883f00fe216a052c003079a03440528a15142624346998c9f1b4e18140d785ab019a4d1c1948b431672121c59e40a58186029402340d1810a2bcc59d91ff1db5033e413885b0d160f3406780a30186011c39f88210136569c01840cf904e1ca442d868b15760d8c1e78821024a026c14180308113187404440c3904e0c641ce805b01fa1a2c5099004816326bc50984cc80ff208c1e74079a4fe16d202fc3ff0c0101762ab963c80af02c41a4404f80a2443c885403f8cd624742b2887121bd00be2be8b84800747a43e7802d0c32013c003863f1c5a011c001803f063218fc30c80cf1096279c0418057132619b4880841d06d64c8c455802e80af186402e403f8d1a160430c871726060c6430c863f1c5a011c42589e701060fc401f83b52646282c0178eb1114e44041b3403fa89a04d2017c581140e2804505897111fe3ac42cd85f91c9e30dc05980de8007186402780070c7e38b42c091e90b2600fc01786190c7e38b402387cf146a01145098a191d62000a022c84710423c2201fc619009e001c31f8e2d008a01fc041803f008a1abc30c804f000e18fc2c091e90f9e2cac5758e4f1326264464f8f3309d901168f4870b005a186402780070c7e1604af180450f32425a022d1e90e1600b42c996371e52120411b90990886400caf286552266081486d87510089013e8f4802d0c32164c4138085104603ac023805b1d161a4402f403f8c7e160430c8593005f369c1e68a011d12319447f89e7010617dc2fc854906e6231c06a8456805b164c016802f1046011c0428619007e03acb269491291e0fe45038a01141a0a5c486892110fe04cc2238d74807f164c061802d005e207c41180850e0a186441380bd007e577c689403f805a00bc40f80bd1046011c30c844b007e50545038a0112e231942cf8bd726f22bb201fc0570c92028c31c8593007e030c016802f103e02f40428705104e14ac411804725aa40dc2298a0508ee361c25485110c06510400b82bd00f24e645eb8a3916722d1474d8b07009e12e203cc64b0c920d9c30c8a15142625c464f8c6f105620bc8f28167054a54fa02bc02d005e207c4118619294251b2016c0c30c32160402b802d0e0a4c0a016c61900ae284c64f882b0c7e160449485f70a3220bc15285f902c228647588a151c82030c344807901a200b421b8061128e118472490ab119e2ea411e84bd10c1034602b8a1512e2464a03cc057142a25c45098581018618642cc87170c32327c72c40578c7e1604061861900f2015c2cc844b1db2453cacb4057807e030c03c863f0b02164c30c8705108e1e6483786cd0902015c0e980d10ea20c7a068c63f13ce211c42585810c323eac72d8797140e2804505854911fe3ac42fc818f06e6231c06890010b360356059815f027d03463cc86af0c7e16042c98a3916722cf4724890f0b322d1c27680af089a03ac39d83ad1dc62c7a03cc63f0b0218644b6897111fe281c415882f054a17e40b085f70a32212c42389e700f2063c3988549008e2084a9f40c3807e186406a802f1046030c0238a0d10fe03940688b4119c62be2072c823008e2ce46718af081a3186401f80d5005e030c5058eb11402248450389711046362c02380d108b64404a7c8fd50b32167c3ff8585077a0ea41d3815f0596035e0a088c706e5035606886190c7e530c06a8bfb18e225c44c98a070a2619b206ad3391671034630c8a13193e030c03f80068187164c41780851046523c075951480ff186431f8e2d00fe011a01fc03f23d21f3c2c98085000e18fc06180cf8c3228545098a1912e23ac461d80038cda06e400140c3a00a029641095968143208404d407f8c32284c02ecc9f10421022022c797214900fe388803f104e164c30c8045009a03ac02e80a3014259342bf84af10464c0c4bd8007108e3ec47c6405d8e2212848828a050cb21b3a022cc090e2200fc25888270146216c35788270b26186407580a100fe59342bf8823000e00dc7c6932d090234a4866809b0812396c74b8e7b140e03547f888f8807f01744118007008a00fa02ec03f0b26011c07e8a1300ba401431f802f1812021202ec03f255a281c4b8859301fa284c18c861901464004a76951e807f00fc2c9805d010a208c0238c09014602940758150814b1864061857f014a2bb480b8af9061a4b0c50940c397162cf45c290010eca5532052c61928962d1c0ba8b4080bb001c30c8827014a017442d40a58c7e2bac58f80e51c9d0176003803f0e52164c0758c6d072617742c086190b2614cc02e9339142a284c6998c030cea104a02ec58114722d0459e84f9014900fe2c9861923d200fc03280070c7e01745768b1f03720e4c0948e7880cb0884042809d02a1017630c863f2672284c50c8c9f1d624c8c72783b5289a2baa01fc593007e08840038045863218646d3818b2b3d00fe18c86191b4e5694acf8a011a7e2bd201dc1b90c0e366200dcc1311461d043a18313002b13dc279827d0c5d004e581885b002a004c0758b3517020744003966b05e6)) (q (ReplayFast.packedGroup 6 0x16ca348088826b02a43838d0b022228a481485df08e6426c07685af00c63fca054c7071a1604443bc8a290f0e11ccb0980a9026a426c0768ce70b5e20940bb8153205e0d442088d9b1e51054eae3828a826b1c1c6858111046e1f9c79441118e0e40a42ef885c818340a42ef885481132d745908b5f16b22d445778a3d011102e67ba87071e4a0b8c685874b0fce1f22054c70709aa11ccb0987070d52342c118823707ae01444c180ed011e119403a409f86ae2b5a02ec32d0b4a1aaa018c0311696214c5a3805d107e04d202ec16700630444060805d1686209c6588031168202e45838aed14723414a568217013e02a480e411181720174060873f16722bb40888b3d1686122c58386e9009228e4a388d05037213144c888b912a219b468d81dd234d044602e8111168602e458381530e2e2d1c3d1816110423414a7c8f791b160bdc929416180ba2d0c0a98717168e1e8c0888b4b01722c1c060873f16721ba437c4153818202e464c83950182017439f813f248203d40d7921119320d8c0a991ef2c85054e30280b901821cfc5768627107e06e434191090cd904fe64c85db2cf616b419986a88223030405c80510222048e42983468223214c5a3805d16861e8c05c8b070dc603045768b39009215cc0888123035e1fec0be8b3c82472ce44298b47018201745a18111035e2cf4a388ec68223214c5a3805d01822d0c302862902c103060ba805d81722c1c576813f167201745a381110e0a2d040608a8f167504460a98b3b018304fc59c80b9160e01745a386fb15da09540888123126e53d4060927c82a701745a380b9160e2bb409f8b3900062d2c40e8d8b151e49f45a082dd1269017602e80b910a61c2c5a5800302861ad459d413f80ba02e43888e51072a04fc4298143169504fe05c871100ba39441708394825349f41d0909280bb04a45a5805d28e204d605c8b0715da20746c5939b200904a602e87cf0335017659e947100ba025405c8b4710a61c2c5a5814300062cec02d804710462cfc8bc860b025213041568135047e3d443cc866d213208ec0e98e89035616842d289e5076a051c0c04129968e214c5a5860b0286000c59d805d03061abc018872d09da2804ac7405d80ba2d1c05c8b0705ee0144576819b169604fc59d812909be2cf440e8b371b16385c9474129827e2cec02e8b4701722c1c0948b410dde066c5a58aed1672044440c94f4827f04a45a0805d03362d2c5a380b9160e2bb409f8a8f167104fe02e8819168e02e45838b410dde2bb440d80bd02d653d46e38dbd163e27741708eb128e2393a094c05d03362d2c5a380b9160e2bb4382881b02462cec6e382b7009a2ce2091c0b903362d2c40c80bd168e01441118aed01722c1c59c83eb0561017605c88530e16366c5a58003167604d40189245219a048c0a183951932299ca388b3d16720174b038128826b214c5a5800316761c2c05c809d055a242c8378f2920d219541eb90db0ea2214c5a58003167602e426085db167a51c41568b39013a04a642980b9160e081c58f8b4b15da28e42718bd281732bb405c813528e22cf40948b4710a6102c5a58b1f079a06e473c860b000e208c0c7412995da04d459e81291696054c59c813f2bda2c7c40e818f966e362c6bc413f95da04a45a58135167a51c459d881d166e4a3c50c8eb1027e393a0a9c13528e22bb459e8573037219c44c88c651c064a3c04f8b44826b02e45768135168e214c2058b4b163e000c1e681b916760f3c4118b3f107e4b7209ac0b90f9e24fc59d8003169601045a08aed147204d458f881d05c22cdc59c813f00d904d657681b90f9e24fc59d8003169601045a080db026a2ce42b9845b19c2371c4118b371b16436209ac3191676000c5a58041168202e41218aed147212c42ee84a10ade173c49989950c725a0c72788231b8d02e60c78175032604d4af685df163e02e403f8b4a81732c7c30290cf167a2d0c429881b167e45e430680b8826b2bb40c9947103722ce409a8853168e15cc338899118ca3b6209ac193167a2d0c59c8053031e05d45a5860b000e054c5a38725032a0e4c18b8134832b2d2c5768b1f079a41fc4118d8a8327063c3028175023e06640d7418f82ea063c5a581930bb606540c78193169605d42db819b82522d1a0ccc1750bb62d2caf6819580fe2c7a0c9caed0372064c0c78b4b02ea51c459e866d132a264c6998c9f1d5657b4ac74193831e2d2c0ba81930146176c03f81948327064c59e81750bb62bb40dc818f169639e41e68195843e2c7a0c9caed0372063c5a585b322f239e44118f78831f05d45768853023e51c42418ed882eb2cec0428b3f0006371c57681b91696214c40e823282d72d1c5a280bd24dd059e40d8b4a82c320fc843413f9036371a008cda71a120042052c3cd1c6a3a243d880a480230f346888011065e1ffc18485f90bee3a240af8549014904d640f803082531f3c8f441118ae609544ee8f30821b231c06a40fd96922c045ae8b7f17322ccc1b48a4281f315b433485e7085502266d7838313e227e45018fe7193e32e475883d30f661ec43ce80890a8103ae279860f0bed03964fc8eb113de319415c40cf9096211ca3f80cf0c16208c00340cf908e0f3406787ad0bc62bea067c3cd2a5a39e2061c31900fe016c0238261000e208442383cd0006) (ReplayFast.packedGroup 6 0x5441828bd9041a0494031936d269a56bc02993f11c5e204c6a04125801200c4099882110a602f440d80e7142a24640a8830517b2286c43f8a13137a34cc4868007005e0494097c5891fa6229433b8afc824b0c146268b8917162bd460e83c107fe251431b92e9058e1852085cb8917162e145b182150ea61bb436840e1817a2be457f8afd15e219dc3a986ed1dd6227a067c15f0056033c59288271046001c00480312cd6062c6d340cf904e02da02bcb2506ca561c31b80571ff20384822810a818714dc4b440bf8b1226c42df40ab96463fd4582400990460022052c17f07dd0026004802a81432c3c5b18ff51715011600988530d2a18945ce86e3162500460b981771e9100260088009000e208431f800701364acc50989930c16211c9d88663000e182c7998a01141631947588f9f1c9e2bea008c821104e216c09b80110e2e3d52008c0070c7e182c38b8009026e0114328839119320042022c0070c1604dc38b80090142176c09f8d21248203d40228a15142622f464f8da7160a2bac0908b22808b1c5c69080070c7e182c00480c30089028609b8717001202841c7940b24921bac19d83db0a3d00a650a80291431028600480070c7e182c008c0111d82033a008cb2d008a31041174009904e001c09b800900c61c14af1882123d21a3400880a31ea208dc84c846d017e1d443c58a2901d2052c1aa90ff0c1603d404f80ab076a20c45038a0b005334cc758932d1239004609b87051042242c05495e3024a14f434992bf017e08dc3c58f01029e02aa004c821000e02840b888271f56282c7588a01140e243409b91e92cbe164c1ce812f014623fc63282610c16434c30583cd005200440528b13170a2e7c2c48008814b182c0f481e3162e2ba40da80a4825f04dc38585db024a04bc6cd87bd257e1b2470341258e1604dc64c8411081e0d440928022825f1c2c48781372cbe01442ed8c99064214f43668237029e04bc23c807302e904be09b90e5025e1b040bacff7015505c641383ec826f208440e88230026000c003966b23fe000c5bd8fc316fa000c57981b91cf219b41e68991164a31940a18fa116f100266d383cd06f228047448c6511fe1ec400485f90bee0044012813709ee077c1d6403f807e181c48e416b932a26446998c651fa23ec44234167961a2df45b0817115e505962c0863f210e2c8c5738af082c3181c31f83910e523944336891d23ba134457c403f8c0e217c50a8a1912e234cc7588c5d089600fa0afc003005720740094029805200ac1974153808e2d720a3c4f709e618ba088c2fd057502ce14e80b281cb0d74777924881670a3c4b340078166001c42c40d7896a0c2c08840c1a3460a2202bc0b500ad02ce2728007173203040a380071732035c5cd880913de27e44fd80e518ca3ac443f8ecb202202cc57b879907f229340dc8869085e19cc1dc83bb05ce0b141918565078a0a245cb856d0f0e2d9438c87f88167001c5cc80b3101227bc63290111d9627ec43f89f91d62051c07289f116ea0fe45268b9115ee06e4434842f0ce60ee41dd82c506460f14144890108ba05bc17c86f31db902ce0a380d71736001c5cc83f9101227bc4fc89fb01ca3194758887f1d964044661903301662e4457b8007173227bc6329011206618e476589fb10fe27e475883f9149a06e4434842f0ce60ee41dd82c506460dcc14480f928de4672059c0b316522934161914716ca2bdc0dc8efd085e03e41628372828f035c5cd800717320fe465e80071732051c1dd83b90c0a02cc1fc8a4d0c7240cc322864b0c92199c40489f113ee27bc4fc89fb19ae255c6328cd110fe3b2c21782c506460dcc1b588a712020a24259894d0a4a14845ba8af701c6054c5c8920917263c6c5b286f126924b9c33c849682a720648a38b9516ca45fca82414787f231fc7ae901081af0fe40038b9901ae0ef46e18cbc82831bf424a41358b0e235a092c4a9094902ee05d86bc82370f343008305147504462c6893a81fb329c35e40d7800e2e64060c38915ed02ce059839d224102ce1db800717320df406b89fb10fe10ac18389f119b20ca40b280c120f210a44a28dd1124629341d38e3d0386061405982bf21f6050446488cb11b60d2c1a781ef0ace1e7c15140c1876e0c1c1ce800717320df489080c11d96404466180cb085610a40c48323114e035c4f88cd912460ca42238e3d036e06e48a440d7800e35c45cc40cb876e0c1c4998931121a248c19483a71c7a0b2c0c880b302be035a060c3b7060e0df450a8a1314362434665892310fe37441948807074e38f42158945085209340b282bf030a02cc66440b982663f1c065800302663864a4780fd158620244f88c9f01024c8c59440638e0e342c03187790f020302055c1530765018e04487071a1611ccb098063230a02ac0f880b900e24e5c074881b0152112205cc707205211ccb0980630bbe357c42a40638e0e342c0448a2900c611cc3c3890b03e2584c0a985c10172044408d849b01d202ac31588248237022438384730d52342cb1b934d0fd23fa2088c82301521124074814b21fe068c1d940b99b360f82054c5570a15018e0bd80630155022638390290bbe049423986a903b6342c3a884b102221e1c5148779015204d40fd81d503a6046c9138089104602e4ae9865d028e0ecc0bc81a88113)))) (q (q (q (ReplayFast.packedGroup 6 0xc340ff8ce315f501e60018b790bb600240238d21165a4f4404089308047214c009807900de1c5c00480471932016c1c7802280f3000c2d98009008e2c340428b611f961ba46558a071416283445e89191e3e3ac443f8f5915e60e1402490c926fe01da037c8530026000c004804700de2c340428b7916c22ddc7e58cab140e22f44868919149e3d645928031071e039457980f5024101be429801300de2c5457d81b9070a002402391eb054e24cc30288bd0dbd01be4298d7b001201bc4988a130162521440f80070012384c023406f8012011c1fc8c9f1af60024023801300de207c735800680df0024023809b272206cc9f54023804600c202cc0090a69013e2458090809700240238031061a298c8c190eb14bd00ae57f83851631008e1a08d050012011c18685db080a447464f8341035e18144298013001232ac02340118bbe0132004c15f103a208401580130012008c5bd88230022278481d966b1cc90026004885300262084015868900dd002640e8011001200ac34480231d310026015804f104201649ec808b0dae01e400380bd0b26008c71c8009002200c42c4881d0026028c02595ed02c634bc755404b8b121b5c7d58a071412280478e8e410f06229476a89c1058223fc62b8c7311123e8c18293370a7e012c597408b802200240188b8b17da2bfa03cc02b0d12208440e93e480b3008c0158695104200240088059273e2a2a02cc04f005620740cb8012809f008c0088b87001200c45f68afa805700ac004803107fe026450a8a131436243448c8c9f10fe02940278059060a369c1b283cd261234646268999128a046c3028c25043a15540f78079026a455202cc00900220542027c059014a208404d873f001200c404c8a1500b2208404d8e410046004402995891a0a013c05e8ca12632028c045404f8012208402c809b004600c40299589002218ec4118009013228540118059014a208404d8011000e013c3478b86809f390400488211a66004401880c30fee54f402740c39a661ba405440a58006002401883ff1042008c4f0882300220024776404f804600240088821006200b402795890e7e4c645f6810315fa39c457d40998046002400888210146565a04ac685161d022e699891907fe3aac16f87ff15d22fe457d402d81da147a008c821002200b4429801300df026c02cc00900624d5409f402d80562084008809b00b200b40119391001200c4a1e86950519016641080bd005a004401180090062057c5be8b79161a2ddc12589ac805b0044016811f00b24f640038821017a004c04d8e6e80b300440168821023e004c04d85db001222c4099806f027d00b60af801116ee008c5bc882116f6291441180070b660024018802d017a2df4125808b0dae12c42ee8cc5164a0c140a4858f0b22056466b89bd18e630a402c9522811720845be824b017a2ddc0118b791046001c5b086db13c600aa016c0111042002401888530026026c9aa4011812a022c008882300462084004809910a6004c01691ff16f62de45868b6124161ba443c40999046008c40e8097802659ac001816716f102560088023001201040c6801300062c941e680d08117004401180090bba022c020818d0026000c03f8b24811736341b180111046001c0118821001200c440e80132cd6000c5228b7b16f22c344f08e6f23fe3e8436187631d12284c3ff830f06220f4449481470bed0086429804c8023176c008846d0b5a0024411802121ea15643304021802211b42ed8a9b0b5a1dec411881d229600844108095082a025c61381a10115025e04a8823153620742d688210012093c045c6350d82030c14586ab066a0eca008c0230012004439f808b022e025c0d284ad24b1022e2ed947c80df008c00485db104200c41418f091cdd004600885db00462084004808b28923b940aa85ad0b560294037862b02fe1b1c04c828b08320eca052c08b2892208c2ed881d0b91022e2ed8023184e174c2ae873f095900462ed80230022031c06481550ded0046008882302d244d40d08c2680470024067802301de04dc3a880a5029e018c382844f0d4e11d42368a1102e2176c04583b3029607e43e28e7d0b55052e052802301de04dc3a8814f019e1c143538a110012018c227846d02e2022c1d9881d1046052c0b9408b978a105404541738bb6031c2e441718eb63d44318823a829f04dc410814e814b04dc41080a5029f026c01540a5826e1d440778023019e018c382844f0d4e11d42368469056a08141ef875b014a3d2209bc137027f208c0034137826e214c009813f105628046328009267200c209fc13710a6182c0094137903a216a078d3d9000d03be40e80e78026050c42d40a995d23f4c5874023819e20840048023103a446c32995ed0816004c2ed809b088a028c00392b30c1603c44c9812e8047039c0548c09019e1c4c2ed800910b603bc4858d651046170454f802308da4b7c074822b03ea4da49b640e981d20512097c66b0e8e19b2054c8230152039c41080090062004c003809b1f56282c7588a07014604bc0038633164e190c575412f860a34cc003860b005e2474092cd33025d02a600380cf001200c43898821024a242c0548137041a04cc0a883050d0104de03186b71e51049642d80e7819e00240998713104200c4429881b023e02f40738a151232) (ReplayFast.packedGroup 6 0x1c31f8009008e03748578a15143225c4758812f01e503765be920f0a5903461c78011006e021440c80cf8012011c009966b00060ef46558a0d10fe033c17d8e510e46576a067c0030012011c6558a0b1d622bcc0dc80a30cd9031e00980b7814600aa01bc0b72bda004439f80c7006e214c40f80c98012362c009804700620c3468280070c7e1c848028d8f1939031e05b838f10321faa01bc819103e00dc00940b7903202da061c7a3215e285450c87831d62085205bc0130022216c01c80b7039a008a05bc009008e004c1de80a3016e284c64f8c5b103e001a05bc0092022011a025c013000e0044004804701461c8450d887f14323ac450a8d330c1624742c487f722d247ac578402b8012362c682802a80730024008836307260e3c0118d8b014600ae9bd804a8023039c12b803901ce214c008804105c2206c0158077800e18fc0048047108e286475880770c0e404c844407781862df201dc1cb0c1217ea015c705001220642ed8837030d004601c80e710a6002402380b715fe297417081b916da004408f802b1632012440d800710322ebc7c0863f05d60bc480988bd0c0a2202008c0e710a602dc57f8b7d0022597c018803b007d00460738853174200e41708b6d16fa116c0088d7d00562c6440d80070c0e03cc57f804914ba0024023897312ee31c44ab88c310fe264c86e937f07ea04742b4837300ee0fcc07c40c396c23e5458640b78072039c42982e1018e030c40d800710a6002405b80468187039c40d80070072214c17080c30012011cb2f803117ae18fc50c8eb1016204bc0dc860715e5031e40c80e68187039c40c8009008e039c01c811f10a60b8440d8007016f18fc05b89d318ca367205bcd7d18a20aa42b987e328a61d4cab9409d8e861d143a040398022039c01c8b0f15ea214c5c58009008e0bdc7c0803f9036001a01cc01101ce214c5c58009008e29241c9803913ea2bd40188c1b007e01a2048c36f03720fec351886880d30dbc0dc8d39142a286450d89191d6221fc974867123460fec434856b0d4500e601c85e1223500e60738853002257b401c803f903640ca01ccb8b0012011c10a899118ca40046ce80310f32067201bc009000e182c31f83d8805f004c0018009008e50bc7e34011812216cc0178853006e1c143c980c30bc2357c1f280691912004201bc5b3005e214c04e8ecd000e19140048047006e2df401c8607006204741c7820b132a25c444580f3019a27d453740378b6600bc04e8ecd000e19140048047016e00dc5798ec500620e3c4fa8fa5161900de01780b70e22030c25885b30012011c04e80071d9a19143578607018e00fc887805109b2374c4fa8037265a211c0188d29020a284c48a899b125210e2063c09d000e181c3228af902d6393a01fc09d000e16cc0178ecd0c0e1c4432285b3006e05ac01f8fb10b75030e4298069102d02de2d9802f10a60024023809d000e19142f0911b2bba181c0978995132626744b88d33125221fc445937d246a033405b892d08b604a458540b78afa0fa4af940b18ce219b4303920e813b206c048c02f016d022640d801280d319142d98009008e0d8c1c9838f0062362c808830d00f6285450c8a1b1a520894080810712e224646998eb110fe15fc86f8aff15d24b4c48a8c77042228ac21e83b900d100be05893d9001216cc02380070122027401880b1005e194c0448819002657ac39b90c7132a2674699887f0b7202a2017c09d0062001c2c480090c8a16cc0238d8b1aba28545098a171432246469989291daa3ac40dd802f1fa646a451680c30c76428497f8647078d030e003809d006200240238d5d142a34cc7e98a1b10fe24642d995ed0e22341465b810e813b0244346897c8123001c2d98009008e024404e965f071e1a341058a6714de02f4066808f08660c9410680c315fe033c57440c3817a030c5898ba109122d9a061cd7d017a191400480472ae606e4061802b163229745b68049026222fc45c8ca912ae34bc12c825b230e4cb40f082eb093d030e0dc85890ea631444eb89d513ba3c7469989bd1d623acc9968f650a2e307204ec091000e16243228009008e00c404e877d0185027600480910c8a16cc4c28031000e011c058877d15fa031c57f4091800e162432285b30012011c329809d011202f40488031019238740548aff019f3e5457840c98c8a420a048c09d017a1c140488cad01ea00d2048c00907e24f1404884812b71031e5748009008e0c343e78753017a3dec09289d6818700240238031061a102caf680e08163214c0a18012814b29bc3759248813340440408a1281170e3c0118ca10012011c0458b1900562bfc5b681b900920fe443483b51bde076c68b8a151d9642bc75f881f01b9022e1c7806f0012011c0458b0b15d215cc0dc87a31d96286475886710c723e74042954f1931022e0378009008e01e457887a31f2901e60048079008d01be0118009008e2c545d4806f15f601e61fc927c80df008c5d48ca10012011c4998931126a3b54b1a80bd00de2cb40408819002501be47588bd00de2da458a8023071e2bec6968385037201240ae406f962a00c41b68009008e526c0118ba905ee01bc8868afa80df0024023830d125e07fc63280852672001a011c009008e214c009800300de1c5c0118b7919320d8ca1280790062)) (q (ReplayFast.packedGroup 6 0x24d4475890d1e3e3b541748262805700a40108009005650940078b2d0022002402393d1126624c448680810026047c028806f068e5272015c01110b60084008965f00a2137c007881b103202f401580070c7e004400480470d6241f46ce40358052004400780091752597ca3c402980360e44010800f0d5e002402381cd164a0214003827b15e500860108009008e011404280071d9a00dc18390332ace404401a8607142a286401488a51d6234a433a82531239011601b8009008e597c5574039acbe006a01bc00f20a22c9c0108b250012011c808805b142a28646998eb1225603d464b8085000e181c86940218022003c00d92a52cbe00dc0108b271662414459186e10ae644e421040218022003c004804700422bfca8c8b8b07f241fa010c0370036597c9528021007e002402380110c7e030c13d8af0806f006cb2f800f165a006cb2f80358012011c5c38afb284a35e2016c527007500ae5828b2315d62cc41f580aa80230024023800f00b6214c00980030012011c0078011164a02041fc893124a90046008965f0012214c00983cf0055004600488530026003c008801b004200c470c81330056176c0ff807f1ae900ae0078009008e028c04c81508043003c0048013291e011c34592a50bb6028c0108a35165a2bac5918b271c460fe40dc8d370916284c50c86ff0ffe16346498c9f12463ac407f91e523160ea484f83aa8043002404c80468037003c02c401190a6004c0048047010a59ac2778006801f004400780210726006c016802b005f0734058402d803600840088009008e214c45885b700260f24042800323fe38b200dc021001e014c01b80110012011c011801b10a6004c33f809b1c69006e01b801100120084011948114323ac450a8d33001e02f49ec8007005602c40168b6916da2d9c5b1843f0552320400d402d82161fdc278402b80420e4c00780530e3e502c120402381460224819401ba722090c18c8009008e19142c48ef90da6122c2478af114822dac5b3874f0b12008c18983150762006c46e89a113a61a64b1781ec8047162405f88a501fe26fc04e40218042004c008800f0056008c05180370012011c05b948100721c8450d887f290a00b404a877509162bc48f58b0a805b004401b800f0042004c0158023007202dc00480a32902284c50a8e41143621fca42802f008e1c843d6804b010a1dac960820d01a630d472e8325005a0bfc05393c50baa3e148b193af0a12180a017c6d50e2e4b049de402b90b600860048047004200c41868d05006e206c003800f0022214c65080bd1b1614bc31f8fed00ee3ef4015829b043206bc4c88ae91616181477f40219036214c00880091f7a00dc40d80070c7e003c0088853194202f400480472022285450b8a1b1a66390476a887f0116440c05085890fee4a4403c8af0801f00440078035005e0e3c51180850042033a01ac00f0e3a00441c995ed191208040428841019d00be0078319006a214c39f8065005d00d6028800f10b6048c026400f806e004400480472722003c5ce8afb006a00c4a4d836f008a2c5404b88530026026c8a84097974e02f45d4963b29f501160048047061a0e4caf682fb010a471c0e28b86806b004401b800f174e2bec5ce8a5527220024023838f006a57b417d808516f2471c9d08007019e181c7278853132202f45d48753099100d61c78011173a00d400980030fd62de201ac011162a00dc5d38853017a2ea40649544801f004401b93910012011c01a8007001e164c00186070b02004c42980bd012e0e3c05280e5008a03140df8eef1cba00f41f881a31ca2105c15e863f215e3a0450a8a13062a3dc478e892919e248d42fb813b0876151432040a5871e000c0098853000e181c008800905f640cc8578a1514323ac40b0811c812f00dc01a8007001e000c0098853017a160400893910012011c018830d114a285404b839305f6522204bc035000e003c2c08037006200449c88009008e0c34400891f119a234444f89b31146268445289d70006004c42980bd00a2011404b952f2a62542c5ef80a90ea61f6c34b84810bba3e4201ac037002200240238085103657b42ef80130fd6026c1b1838f0062362c063830d1bda4472007c5e9001e00d406885df1a421b543918037017a0e3c2f480112722002431f90af142a390435d86b9041a120461a8e5d278a068c330925902320292068c38f006e2dec5798b77161a033c42980bd16fa1d4c7bd80c99de201e201ac00f071e17a401b80110012011caf682fb16f62ddc0678b732076214c4f080350eea2df41fc837501ea1accaa5400f8bd200dc0088009001e0e4caf682fb15e63b3481d8dea801f00240238031061a17a40088037272212c468280d114622c4c5748b1707e6032405e8b190d2a1d4c603821d044e05242c78591001e05644a38cd7137a1a5c1df89808193214c06440d18062002402383f31a0a00240238031061a00dc0088bf9122e246c64f89b3012e39ac0094097a722209c42980bd008a392a01bc0370022021404b8819005f004c01780032b15025e0048047002200dc0428007012e214c009966b00062bcc1de81b90c7e39e204bc0d1002200dc04b80b1810a001c00480470162037204bc0d1002200dc04292d51032025a058c63f0c0e2bcc5be83f90372203c05840dd810a) (ReplayFast.packedGroup 6 0x343528e01030e11b4785803500b203a429e40278042009c1fc81b929fa31d41dd8a1900b63ac40b74061820a012c07c8039001246d41fc83b7126224bc4918c65074e1ccc032884e80b71f3c026805b054a03ba02dc3f9004201343e7802701de21a414c90d6804f004c1c2865100ad002601d804b0052002402b807f00b6040c0dc804d00c20fe41ff84010806054c40e810100721d543b180e101c6264c64f882f0a520f4401340e383720384339866d22020914322852906d6012450388b5117a1d32070ca131432327c75885290cd9018618c8593070a06e402680ff02a6207408080390eaa1d8c23883d105ae0a2403088ab01c225ac50a8a19117a3ac40718049038d03fe1c281b9009a0a9c01c80ff1432286c758887f02de0422081c05b063201fc2c980290012015c1c2803b0042012c02685250206054c1fc8109125e041c632804918ea00dc031802282130e140dc82a124fa45ec21583bb01dd041e0dc8933125e22f4632813101c205b445380e2810318fc09f405b8056002402d8153103a0202080c761019f207401c407f801e00ec010802f00521d4403f87030d4a112c02087ff00ca0404067859880ff1f3c01780290012015c1c281b90ffe00ec025804d0046041ca7e8c75054a28545098a19143625c464f8eb110fe05bc21782eb021201fc07741098c3214a4727410787f20416081815281e30fe4069400981f200ec01087510072002440e8153000a0c1c01582010586519c02e92c90019002601c800901e200aa004c02f007600e401481b90ffe008402687512c820804001881d02a600141fc8ecb2a56519c50a8a1b019a0ed4006897110fe10b4288859b053e186c00480ee8207207402041018c0e00fa07fc065109503e6413804081e7404406940f1860e034a077c06113921dda075c6d50e0603aa040c04b00721d8c01487ff009a0c1c184830b02a604fc305863f0102051c2fb892911a6264c5098a0b108e09240a6408180721ffc12383d51402020447f855081d73c5c01140e78c7e03962c09072804f009c42340e19ade13ec424407f8c362b8a01dc68900fe00ec01f40dd8096008c00181092855036e0db81b10a2900ee344807f0076034e40e81528077036c1fc804b0ebe1d74026803b1252248c31f87b10f661ccc39880dd0c1a0a3c1b9813b0bfe1ffc1d7403b937a24a41fc863f00961d7c3ae87530cee01344278a1b10fe034c3a480e104fe0a04306803b066e0e94482802910d206e41c293e081a724a449183f90c7e012c3af8677009a1ce407291a901a617c41d783150626051a069c63f07f2248c0728929073a17e40698e8081cb1ffc2fa83ae81c31d242fb82810b1e00b206ec7b10f661cc42fd813b0272145206dca131c25034e0a983130021034649480d109ee17da068c929127648d41898526819f34ac72740cb80961d5402240c98c1218342a340c78e1a135204fc353013d03162f48660803f17a400f401d8bd20072061c5e90a1902fe2f4850a817b17a428740b98bd2055a05bc5e90cb9001e31480068163140400340ad85d60bc2045c81b011500ce2c080328157146c17740a98b0203aa053c38b1afd02963de8d62814718b492540a18962196a04dd527009502662219002812f0df41c48aea812b06e41c48671106a10c2001c00322b50246001922e811b000c9c6408b800602b2044c003288d0016001800480ab000c02a4087800646e2042c0031c1502060018d3480ff000caff407b800652a203cc00309b501de001940080df000ca55406d8006490a034c003011901960018d7680b3000c1cc405780062c6a026c00314c1012e0018bb0808f000c5a4404580062ed2020c00310b100e60018bb8806f000c5b7403580061792018c003171900be0018b7e8057000c599402980062c02011c003175500860018ba280370dc4619401380064a1cb228b488023000c5308b5d176204f409c8146801f000c42e40099dae000e004800300450026010800f00120044001916480230084018802906ca002402383b707e6006c121800f1c3219146ae807b142a284c50d8d29020e04147238923010221fc99783a70026072440d80070b1234cc00840298042003c00181508023165c043400380360024023800f004200c470c80290056362c00180130022158c099802f0082557c01a8a3516462bac03680690c36185c324864b078e3bc404840358012011c007802100623864014802b1b16000c00980110ac604cc01780412abe4364496899b01e100be5928a4516c2495457983b7126e06e4034827b184a3ac477480cb1d95000e01080310012011c6c5802b0b66003c70c8003291e2c9452283650102070448b89311426103402b402b802224fc00d4029801e0024023805b0052004449f4029804200246c5800f1812021401480b9096e557a014c0110012003c2b18021008e362c70c8085000e18fca228a1b10fe445c92a87a30cea16047404021801e0024023802100521774abc805a805300a42c98039010a001c3038021001e00bc03781650052164c0178039001e098404280070c0e160400880090056011a017c0290006004c0108041072200e4008802e80572bfc598951901b60c1c92e4029804200440078009008e00a401a802b164a2de418383b72cbe3024579826128be2c345b0961d1266))) (q (q (ReplayFast.packedGroup 6 0x54c434892f18ca384c01f4017806e00a400b8021003e00c401a80dd03720014009881d007e054c0458e130b5603d450a80cd19de22f46bf8056803f005c0108005006e00a40dc8013103a054c03283f9003e03340138057009234740984027819a012c121838d00d20d641ae807b278a08e407a934502563c54a40401f806e0024a6985af067e015c22581db0dea345434f4017806e00a40dc800500262074328878702a6015c0328049003e16ac00b8034803f033407681311c0222e438194cc802f0fe4032803f0ca2015c3c38037005206e4004804b009a0cb42d793210d4211b470080e9015e056c02f8023000619f4a7e86e91f02188c14e88790426051a002c8190096011c1ff8017010e00240268013005206e440e803f00ca00140a99005142a284c50c8a1b123226f4758887f25d210ac1dc83bb013a13ec06040179032012c007804700261e1c40e8005007e2ff499c868100ae285410c8e410046010c0138e0100b220ec7854013809e4f2403f862d00260d8c40e801f0146014c01f803d00e2005c1f8809901fa027c3c8820100b9027e9e48363010a49c204cc1f30195005e1ad92d1022a005c7e780fd011e16942e58cbe810b1b54b2780a080e30e24578403d80e21afc2d7846b02262a5c87f8d590171007e1b18013009e4f2403f862d010a00f404f81cf00e206f406783f101320d7c9af8229011e034403880b109fe007c05b81a9002d026607a8099007d027e7be8c950e2a027a067c38915ea2be457d86450db235aa04cc38915de2bd4045c3f9156d00f63168035007a03f2042c0cf006a16aa03fc04f06c6003419d833901da01d40fe93c8809f004c1b18029070a015ca94804f001a01d4076833a809f0d8c0098029070a015ca948a2f00fe0cec06783dd009d01fe1b1801300520e1402b808b010a03d4677807f0672206404c80d9103a0d6c1ae800f278a08b4132825f0af21a1a06cc0710f1e003a04cc029103a013e027815280ff004c014838500ae54a4517808b010a03d41b1883d00fe16946b680fc80ff0f740a983e7076a0d8c0098029070a015c045808501ea33bca948a2f024e013c1fc80a30062023467b8a1914363ac443f8671085a15941738539001e1c9c03f87f9045a08a42ad808f0a061f32027c013011600841fc8099006e004c045808501ea0e1402b8cef0046013c01f408b80520e1402b952b040251640769021001902160428057070a00a2042c3630026022ca948a2f019e03b403a80a3006200f4047808501620346356800e819f0cec2d7846f001900f6114803c811700840458099806200fc00980370052014c1c280572a5228bc40e8013013200a41c2805706c6033c19c881900f6076c02580090c7e036408a806906b24f1420b823905aa4d14139802329021b54aad4069841a034403440d999de0d74011820d01a31b6c43c40cf80260264014838500ae0d8c00683e7019e18fc065808f01a233bc1ae8023041a1b6c43c88190095034602b811501a20d64968820d00d2005c36d887901b2012a068c3572682105a065c22901963f3a067c5a508d603f454b822901970d7413581a305aa105a04cc363067a0cec15a83dd001a0f9451785ab0b5e00a4235838500ae1afc54b81131fd602e487f408b807e02160788ab6802b1cb4004804d0e8200543a1406b87f221440358a1304fa5842040c467089101560a9804b00121d0c13f8741009a027427a80110776475c02a407f84d609b4393805280f749e404740738b12217c4f38463225244fc37e406b8b020fe44288a13125202a4068406193ce0e8a02fc7030a79010e38d80eb00ad00ee2258ebc807317dc8d8866c805b19543fc825f07ad009e3818f570d49002601d804b004e00bc03080430056017c0a9806b0ea2008400480730406436c35586a7019601140498707007200dc23b80651c9210cc4c9802d007d002601d804b004e00bc030805f02a601ac010804d0012032c022809300721d643ab8065007e160403d8993142639242a7884f006e101c383815b1abd01ee01f804d125204b40454009807600240258027005e018402080210ea21c0c352844b00d6019401f85810b3225b447f85f70e6a5572035c6190c0e00fc01c405f804e00bc03f805f0c32033a02fc03b004201843a8800f0e061a942258027005e16644b68027005e002409f863f0b0201ac0254043801e00ec0258009004e010c02f8153005e01ec03fc581027d01ee0408057005e01ac4b6890900fe149430d807a80ff00bc6db802880f71f3c026861912aa03ba035cc6511461cbc423405f955e010e0078061007600843a8964100561c2402680430fde01ac02386cd041a097c02f91bb0071010e3a8803b0042009c030964100561c24017800900fe1e646cd804123763d4c35281db00f608c45e1844300860d8401483f11eda43640a9407b80421d44b20802b00f604cc4248a15121a0c9c1db80d280ff1c243fc86a5013258da030c023004e00bc025800900c2054c073813e80c3012c0048027005e0184011806501ca00fa030c39d0006009c01780390c320212016c7570eb2022c39c804d125200b40454027804e00a2016c2810059016e01b804d006245d48508526804f03e401c803b00420024025875100c200ac40e8153001e009c01180632c8246ec485870303f6) (ReplayFast.packedGroup 6 0x3c3e78001002a2dec2c0860709ae13b200ac9ef18ca279c42389f11252003c3e783a30f62259400a80a913f23ac44f88c710c0e22dca67401593de31948088001103a2d3a006c63f007d002e11880c6801348d40868024800f1604025867d07f20024026806b1d0221443098313062a284c4de8014800b160481f4001800a011c40c800d000200ac004804b103a054c18383f9000e008c0018ecb0cfa3e9c3118a15114a17d401f4007801a20740a980010056001400b803f000e0d8c099837913da015a003c63f07f200ac1db8037000e002c48591bb0e06076c6b2857b07f20edc1838327255224241738c65259e1fe2005c009008a024c4278a15142e243476a8f3b22e636ea003c63f07f20edc3c380450126213c5098a191436248c758887f000e002a00bc00d103a054c1fc800100560edc183804b0062023467b8a151426286469989231d6201dc1d3827d0502016c01f400d903a003401f8001012e321c6328016801b00040028063001e1e1c48591bb007e1c0c04b863f101227bc63288470f321b3436590690059002e01481b9009a00dc01e81b91dfe0324218400782760fda002c81d00020014015815307f200fc31f884b143621fc8da8028800b000440e803f0c7e002c04b8593000a28545098a1b121a332c491887f189e387c577830707f20edc6e88e3d29d60ca41d381c3027a0afc90f88a711e60e048548294800b001c40e8005007e18fc42390050f32003400bc819008500366258f1b094204547108dcf018a044c0288f448017025c63f8e22800b000404b881d000e12c440489f113de33646328d2f007e00146478d67189e509c1688845125240440418b511fa2162489f834300160034039400b801610ec265400d8cea035a003c81d007e001c006401398ca384a006c00102a600ac13d8028800f000440e803f012e001c5a68c7f1c25001e000881d007e025c31f880913e227bc4fc8cd718ca3ac47098e23214228f45aa86f105da279c42380610f0a1ec414480db0c1a19b2002cb270c9a388a000c03f000e003400080a30a220f741da8005002620244f889ef13f227ec00e892918ca34bc758887f0032007c3968016803f31940518d670072009c3cc88450e1a1e3404a4001800e007c01f88190026001440489f919a200044fd887f13de319466583dd076a00d4635403d8ad218f4338403587e2010ca41942107f24b945778865015a154a00bcd6707f2005c2a68fd116a100764f789fb18ca21fc708801995ea41dc5774017880610041fc837316a224f499680fb0031001e40c8035003a011c00b8007145e01242ec85ad08ce0cfc01e81f7022630e42e890ff093a06840624049802e001c3028035000a004c40489ef13f231946978eb11ace01243cc8fd1103a010c240901b004d005e01a801d001e011c0028013007e20742d585af099e005ca69805320361e6463f8d66803b20e401a804701da00740518075000a004c40e803f009e546c00785cd00a748f44f78c650085013e0768035003a438c05180750bb202ec0fb854b00da003c3c7872705fa04440eb828704de137426987f92466173a00ec035000a004c00f801d0c0a001c51785a70b46546c028800f103a20244f789f918ca34bc758803900921c342748fd0809318fc48e4047ace2003a00ec81d003e00d40028013001e00fc40489ef18ca007401cd48128d6323a00ecc6501da1c34052806700a200e4040808f003a08dc3878e630d9900e605e8465017d00d60098035000a0b0c51780392a3601f440689f919a2000414880070c0a20744fc8eb113de3194647863f2202520c4f390a101b619b201ec33f03ee0cfc0fe80888073004c0028035000e207400b4035903200140098809007e0014009801f103a00d4007803d13de31943c38039019a0cb499085af0d4211b4700814500be010e31f9480807b010c406804313f23344000803c80871b5403e86e5071a019c0428b68807b27bc63289f71952332c01c80cd29a60cfc0ed8e130aa62d645778b4d015a097201cc9f919a227bc632863f2902212c1f8948325ca00e201ac03f103a007c0028013006a16ac076800f0f1e003c01a85ab01da033403c844b007a452c23a8187011e030c36a8703003a203438794e2807b31fca188c8f284e520c3788809271627e40ed8cd128ce00e61fc8b0915de06e40534027804e2e245c585f316a1009e3268a93202250843958b5a803f0014009881d007e005e40489ef18ca00466c58c8e800b20640048011000a28bc1f18017008a0b0ca8d809100ae0bdc003804b0c7e3eb200bc011000a28bc1f180290372546c02b82c3010e008402580070c0a0024009863f002e12c400f80310b12079c3368039132a264427b84f51a6631947e88fa113ce050200fc013000a00240088605000e28bc1f182c30042021ca8d8057005206e431f80170b9a18fc025802309063e8200bc029006e012437a866d132a3c7445e8131019a3a8a008c00f002e59c404384b10f9e00a40dc804d002620740a9803f00ca0fe4008803119ee162450a8a1914361d3c6998eb110fe468c7b2867110d202cc217401182a60fe40258009009a17342ec8023000652042d580bb182253f43118a13143203340df8291077613dc49189bd028e004402a83150b2203dc44a40178052004c00b83b507ba)) (q (ReplayFast.packedGroup 4 0x34a005c02f0b02181c3c38ebd103a112c0a98599002625b2004c81d001200fc00780050f0e1f3c000800b0c0e00344028809012e1b543448387002215c458b40118c0e18fc00b400d8b0227c44f78c7118ca166401d804280172d3c7098a1519960052004c03f001e0014000881d1b161a243e78009002228545098a19199624a475888090136160431f8607001a002c6b5400d8b02323c3038e3e80132cec5a7863f00350016002803f0096021c000802f0c0e160431f800900562b9c0144009800200bc30385810c7e008400787cf063203cc50a8a13143200cc4b888a512523ac482088b70b3617dc7278018800b002401f800d001e1f3c000800516ee2e7c3038809100a005e2c08017142a284c50c897112523ac42cc800b8bee19ac21b84f5097a02aa002c009007e003c0008015000a01bc26b880913d62e9c1b1809b00162daa002c0090002003c006803f002a387c2c087cf0cee181c40489eb06fa005c50a8a13143200cc4b888a512523ac42cd80050bee006633580b509ea15d406f88af12d5005e3038581108e212c04190110f62107c012866d118e26544c989711252166c06a9234802b387c5794009807e00344f78c65108e27c44948c710002020c808801516ee2e7c30385810f6200242cd401593de319401f8083001a) (ReplayFast.packedGroup 0 0x8220640048001007e003c002802f0c7e002c0118003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2205238 : (runProg 6 (evenMask 217) (s2205238,get4 s2205238 0) p2205238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h48 h58 h59 h61 h63 h76 h122 h123 h125 h127 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2205238 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z886,Z3873,Z886,Z886⟩,(R u63 (R u32 Z1543 32) 63),(R u125 Z2305 125)⟩,⟨⟨(R u7 Z295 7),Z3341,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z3951,Z1022,Z1022⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨Z484,Z3545,Z484,Z484⟩,⟨(R Z1213 u96 96),(R Z4029 u76 76),(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1883,Z2672⟩,⟨⟨Z682,Z3722,Z682,Z682⟩,⟨Z1390,Z4121,Z1390,Z1390⟩,(R u57 Z2070 57),Z2784⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,Z3897,Z919,Z919⟩,(R u32 Z1595 32),Z2346⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3390,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z3971,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1780,Z2583⟩,⟨⟨Z529,Z3589,Z529,Z529⟩,⟨Z1277,Z4049,Z1277,Z1277⟩,(R u6 Z1923 6),Z2689⟩,⟨⟨(R u71 Z727 71),Z3775,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1431,Z4149,Z1431,Z1431⟩,Z2154,Z2810⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3199 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z3915,Z950,Z950⟩,Z1661,(R u48 Z2386 48)⟩,⟨⟨(R u1 Z386 1),Z3437,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1116 7),Z3991,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1818,(R Z2620 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3633,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1322,Z4070,Z1322,Z1322⟩,(R u7 Z1967 7),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3806,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,(R (R Z2194 u44 44) u59 59),Z2844⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3318,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3933,Z979,Z979⟩,Z1716,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z443,Z3500,Z443,Z443⟩,⟨(R u71 Z1155 71),Z4009,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1840,Z2653⟩,⟨⟨(R u6 Z641 6),Z3665,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4102,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z2004 71),Z2761⟩,⟨⟨Z849,Z3833,Z849,Z849⟩,Z1517,(R (R Z2271 u76 76) u112 112),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3877,Z896,Z896⟩,(R u63 Z1550 63),(R u48 Z2331 48)⟩,⟨⟨(R u71 Z301 71),Z3359,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z3957,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,Z2541⟩,⟨⟨Z495,Z3563,Z495,Z495⟩,⟨(R u57 Z1225 57),Z4034,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1901 u69 69),Z2677⟩,⟨⟨(R u7 Z694 7),Z3737,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u32 Z1394 32),Z4127,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u57 Z2076 57),Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3178,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,Z3901,Z926,Z926⟩,(R (R u32 Z1609 32) u64 64),Z2361⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3413,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z3975,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z548,Z3596,Z548,Z548⟩,⟨(R Z1292 u58 58),Z4054,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1938 70),Z2693⟩,⟨⟨Z735,Z3782,Z735,Z735⟩,⟨(R Z1451 u61 61),Z4154,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2164 u105 105) u122 122),(R u63 Z2814 63)⟩⟩,⟨⟨⟨Z161,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z161,Z161⟩,⟨Z960,Z3919,Z960,Z960⟩,(R (R Z1687 u105 105) u113 113),(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨(R u65 Z405 65),Z3445,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z3995,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1824 u44 44),Z2639⟩,⟨⟨Z610,Z3642,Z610,Z610⟩,⟨(R Z1345 u59 59),Z4074,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1974 7),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3817,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1492 32),Z2203,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3322,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z985,Z3939,Z985,Z985⟩,Z1722,(R u48 Z2444 48)⟩,⟨⟨Z454,Z3509,Z454,Z454⟩,⟨Z1164,(R Z4015 u76 76),Z1164,Z1164⟩,Z1849,Z2657⟩,⟨⟨(R u6 Z648 6),Z3692,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1378,Z4107,Z1378,Z1378⟩,(R u48 Z2016 48),Z2766⟩,⟨⟨Z860,Z3840,Z860,Z860⟩,(R Z1529 u96 96),Z2276,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3096 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3881,Z900,Z900⟩,Z1572,Z2335⟩,⟨⟨(R u71 Z309 71),Z3376,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,Z1763,Z2554⟩,⟨⟨Z513,Z3569,Z513,Z513⟩,⟨(R u57 Z1232 57),Z4039,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1905,Z2681⟩,⟨⟨(R u7 Z701 7),Z3758,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1410,Z4133,Z1410,Z1410⟩,(R u57 Z2083 57),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3182 u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z3905,Z933,Z933⟩,(R (R u32 Z1613 32) u64 64),(R Z2376 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3422,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z3981,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1799,Z2600⟩,⟨⟨(R Z553 u44 44),Z3615,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1306,Z4059,Z1306,Z1306⟩,(R u70 Z1947 70),Z2703⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3787,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,⟨(R u125 Z1458 125),Z4159,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R Z2169 u122 122),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z970,Z3925,Z970,Z970⟩,Z1698,(R u63 Z2396 63)⟩,⟨⟨Z425,Z3467,Z425,Z425⟩,⟨(R u7 Z1130 7),Z4001,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1828,(R Z2645 u123 123)⟩,⟨⟨Z619,Z3652,Z619,Z619⟩,⟨Z1353,Z4080,Z1353,Z1353⟩,(R u71 Z1991 71),Z2753⟩,⟨⟨Z814,Z3825,Z814,Z814⟩,(R u32 Z1497 32),(R (R Z2219 u105 105) u123 123),Z2860⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3326,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,(R Z3943 u76 76),Z1001,Z1001⟩,Z1731,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R Z469 u76 76),Z3515,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u32 Z1174 32),(R Z4020 u76 76),(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1854,Z2661⟩,⟨⟨Z656,Z3710,Z656,Z656⟩,⟨(R u32 Z1382 32),Z4111,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u48 Z2025 48),Z2771⟩,⟨⟨Z872,Z3859,Z872,Z872⟩,Z1534,Z2285,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z3885,Z907,Z907⟩,(R (R Z1585 u96 96) u127 127),(R u48 Z2341 48)⟩,⟨⟨(R u71 Z313 71),Z3384,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z3967,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1774,(R Z2563 u58 58)⟩,⟨⟨(R Z522 u76 76),Z3575,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1269,Z4044,Z1269,Z1269⟩,(R u6 Z1915 6),Z2685⟩,⟨⟨Z709,Z3762,Z709,Z709⟩,⟨(R (R Z1426 u76 76) u96 96),Z4137,(R (R Z1426 u76 76) u96 96),(R (R Z1426 u76 76) u96 96)⟩,(R (R Z2138 u44 44) u58 58),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 (R u125 Z3187 125) 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z3909,Z942,Z942⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨(R u1 Z379 1),Z3432,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z3985,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1805,(R Z2615 u59 59)⟩,⟨⟨Z590,Z3619,Z590,Z590⟩,⟨(R (R Z1317 u89 89) u122 122),Z4065,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1952,Z2710⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3793,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,⟨(R u32 Z1483 32),Z4165,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2185,Z2829⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 (R (R (R Z3313 u96 96) u112 112) u127 127) 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3929,Z975,Z975⟩,Z1705,Z2419⟩,⟨⟨Z434,Z3489,Z434,Z434⟩,⟨(R u71 Z1148 71),Z4005,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1834,Z2649⟩,⟨⟨(R Z631 u69 69),Z3658,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4085,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1999 71),Z2757⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3829,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1512,Z2251,Z2878⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3333,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1006,Z3947,Z1006,Z1006⟩,Z1742,(R u57 Z2496 57)⟩,⟨⟨Z477,Z3522,Z477,Z477⟩,⟨Z1186,(R Z4025 u76 76),Z1186,Z1186⟩,(R Z1874 u5 5),Z2665⟩,⟨⟨(R u70 Z673 70),Z3716,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u32 Z1386 32),Z4117,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2049,Z2780⟩,⟨⟨Z878,Z3863,Z878,Z878⟩,(R u63 (R u32 Z1538 32) 63),(R Z2299 u61 61),Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3052,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z3874,Z889,Z889⟩,(R u63 (R u32 Z1544 32) 63),(R Z2324 u105 105)⟩,⟨⟨(R u7 Z296 7),Z3351,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z3952,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1748,(R u57 Z2505 57)⟩,⟨⟨Z487,Z3546,Z487,Z487⟩,⟨(R Z1215 u96 96),(R Z4030 u76 76),(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1884,Z2674⟩,⟨⟨Z686,Z3724,Z686,Z686⟩,⟨Z1391,Z4123,Z1391,Z1391⟩,(R u57 Z2072 57),Z2785⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3150 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z3898,Z921,Z921⟩,(R u32 Z1598 32),Z2348⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3405,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z3972,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1783,Z2586⟩,⟨⟨Z530,Z3591,Z530,Z530⟩,⟨Z1281,Z4051,Z1281,Z1281⟩,(R u6 Z1924 6),Z2690⟩,⟨⟨(R u71 Z729 71),Z3776,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1433,Z4150,Z1433,Z1433⟩,Z2156,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3200 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3916,Z951,Z951⟩,(R u65 Z1670 65),(R u48 Z2387 48)⟩,⟨⟨Z391,Z3439,Z391,Z391⟩,⟨(R u7 Z1118 7),Z3992,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1820 u44 44),Z2626⟩,⟨⟨(R Z604 u5 5),Z3635,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1333,Z4071,Z1333,Z1333⟩,(R u7 Z1968 7),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3809,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,(R (R Z2195 u44 44) u59 59),Z2845⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3319,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z3934,Z980,Z980⟩,Z1718,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z446,Z3501,Z446,Z446⟩,⟨(R u71 Z1156 71),Z4010,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1846,Z2654⟩,⟨⟨(R u6 Z642 6),Z3670,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4103,Z1375,Z1375⟩,Z2005,Z2762⟩,⟨⟨Z854,Z3835,Z854,Z854⟩,Z1525,(R (R Z2272 u76 76) u112 112),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z3878,Z897,Z897⟩,(R u63 Z1552 63),(R u48 Z2332 48)⟩,⟨⟨(R u71 Z302 71),Z3372,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z3958,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1754,Z2542⟩,⟨⟨Z496,Z3564,Z496,Z496⟩,⟨(R u57 Z1226 57),Z4036,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1902 u69 69),Z2678⟩,⟨⟨(R u7 Z695 7),Z3739,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1395,Z4128,Z1395,Z1395⟩,(R u57 Z2078 57),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3902,Z928,Z928⟩,(R (R u32 Z1610 32) u64 64),Z2362⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3415,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z3976,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1794,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3602,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1293 u58 58),Z4056,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1941 70),Z2695⟩,⟨⟨Z739,Z3783,Z739,Z739⟩,⟨(R Z1452 u61 61),Z4155,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2166 u105 105) u122 122),(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z162,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z162,Z162⟩,⟨Z963,Z3920,Z963,Z963⟩,Z1693,(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3446,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1126 7),Z3996,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1825 u44 44),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z612,Z3644,Z612,Z612⟩,⟨(R Z1346 u59 59),Z4075,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1976 7),(R u125 Z2728 125)⟩,⟨⟨(R u1 Z806 1),Z3820,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1493 32),Z2205,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3323,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z3940,Z998,Z998⟩,Z1724,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z457,Z3510,Z457,Z457⟩,⟨(R u32 Z1168 32),(R Z4016 u76 76),(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1850,Z2658⟩,⟨⟨(R u6 Z650 6),Z3696,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1379,Z4108,Z1379,Z1379⟩,(R u48 Z2019 48),Z2767⟩,⟨⟨Z863,Z3841,Z863,Z863⟩,(R Z1530 u96 96),Z2278,(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3097 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3882,Z902,Z902⟩,(R (R Z1582 u96 96) u127 127),Z2336⟩,⟨⟨(R u71 Z310 71),Z3378,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),Z3962,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1768,Z2557⟩,⟨⟨Z516,Z3570,Z516,Z516⟩,⟨(R u57 Z1234 57),Z4041,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1909 6),Z2682⟩,⟨⟨(R u7 Z703 7),Z3759,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1416,Z4134,Z1416,Z1416⟩,Z2117,Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z3906,Z935,Z935⟩,Z1640,(R Z2378 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3424,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z3982,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1800,Z2604⟩,⟨⟨Z580,Z3616,Z580,Z580⟩,⟨Z1309,Z4060,Z1309,Z1309⟩,(R u70 Z1949 70),Z2704⟩,⟨⟨(R u32 Z751 32),Z3789,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R Z1475 u89 89),Z4160,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2170,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u128 Z3301 128),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z972,Z3926,Z972,Z972⟩,Z1699,(R u63 Z2398 63)⟩,⟨⟨Z428,Z3481,Z428,Z428⟩,⟨(R u71 Z1142 71),Z4002,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1829,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3653,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1354,Z4081,Z1354,Z1354⟩,(R u71 Z1993 71),Z2754⟩,⟨⟨(R u65 Z821 65),Z3826,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R (R Z2220 u105 105) u123 123),Z2862⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3327,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,(R Z3944 u76 76),Z1002,Z1002⟩,Z1733,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R Z473 u76 76),Z3517,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1176,(R Z4021 u76 76),Z1176,Z1176⟩,Z1860,Z2662⟩,⟨⟨(R u70 Z664 70),Z3712,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1383,Z4113,Z1383,Z1383⟩,(R u48 Z2028 48),Z2776⟩,⟨⟨Z873,Z3860,Z873,Z873⟩,(R u32 Z1535 32),Z2287,(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3886,Z911,Z911⟩,(R u32 Z1589 32),(R u48 Z2342 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3385,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z3968,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1775,(R Z2565 u58 58)⟩,⟨⟨(R Z524 u76 76),Z3577,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1271,Z4045,Z1271,Z1271⟩,(R u6 Z1918 6),Z2686⟩,⟨⟨(R u71 Z717 71),Z3763,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1427 u76 76) u96 96),Z4138,(R (R Z1427 u76 76) u96 96),(R (R Z1427 u76 76) u96 96)⟩,(R (R Z2140 u44 44) u58 58),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R u125 Z3188 125) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,Z3910,Z945,Z945⟩,(R u1 Z1653 1),(R u48 Z2383 48)⟩,⟨⟨(R u1 Z382 1),Z3433,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1105,Z3986,Z1105,Z1105⟩,Z1806,(R Z2616 u59 59)⟩,⟨⟨Z596,Z3620,Z596,Z596⟩,⟨(R (R Z1318 u89 89) u122 122),Z4066,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1958,Z2712⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z3801,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,(R u32 Z1484 32),(R (R Z2191 u44 44) u59 59),Z2833⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 (R (R (R Z3314 u96 96) u112 112) u127 127) 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z3930,Z976,Z976⟩,Z1707,Z2421⟩,⟨⟨Z437,Z3491,Z437,Z437⟩,⟨(R u71 Z1150 71),Z4006,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1837,Z2650⟩,⟨⟨Z633,Z3660,Z633,Z633⟩,⟨(R (R Z1371 u89 89) u123 123),Z4086,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2000 71),Z2758⟩,⟨⟨Z845,Z3830,Z845,Z845⟩,Z1513,Z2252,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3335,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1011,Z3948,Z1011,Z1011⟩,Z1743,(R u57 Z2497 57)⟩,⟨⟨Z478,Z3524,Z478,Z478⟩,⟨Z1196,(R Z4026 u76 76),Z1196,Z1196⟩,(R Z1875 u5 5),Z2666⟩,⟨⟨(R u70 Z676 70),Z3718,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1387 32),Z4118,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R Z2059 u112 112),Z2781⟩,⟨⟨Z880,Z3864,Z880,Z880⟩,(R u32 Z1539 32),(R Z2300 u61 61),(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z3875,Z892,Z892⟩,(R u63 Z1547 63),Z2329⟩,⟨⟨(R u7 Z297 7),Z3352,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z3955,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1749,(R u57 Z2506 57)⟩,⟨⟨Z490,Z3550,Z490,Z490⟩,⟨(R u57 Z1220 57),Z4032,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1890,Z2675⟩,⟨⟨(R u7 Z688 7),Z3733,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1392 32),Z4125,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u57 Z2074 57),Z2786⟩⟩,⟨⟨⟨Z35,(R (R u125 Z3155 125) u127 127),Z35,Z35⟩,⟨Z924,Z3899,Z924,Z924⟩,(R u32 Z1604 32),Z2354⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3408,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z3973,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z532,Z3593,Z532,Z532⟩,⟨Z1286,Z4052,Z1286,Z1286⟩,(R u6 Z1925 6),Z2691⟩,⟨⟨(R u71 Z730 71),Z3778,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1436,Z4151,Z1436,Z1436⟩,Z2158,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u63 Z3231 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3917,Z952,Z952⟩,(R u65 Z1673 65),(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨(R u65 Z396 65),Z3441,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z3993,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1821 u44 44),Z2627⟩,⟨⟨Z607,Z3639,Z607,Z607⟩,⟨Z1339,Z4072,Z1339,Z1339⟩,(R u7 Z1971 7),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3810,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1490,(R Z2196 u59 59),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3320,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3935,Z981,Z981⟩,Z1720,(R u48 Z2437 48)⟩,⟨⟨Z447,Z3505,Z447,Z447⟩,⟨Z1158,Z4011,Z1158,Z1158⟩,Z1847,Z2655⟩,⟨⟨(R u6 Z644 6),Z3689,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u32 Z1376 32),Z4104,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2011,Z2764⟩,⟨⟨Z856,Z3837,Z856,Z856⟩,Z1526,(R (R Z2274 u76 76) u112 112),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3879,Z898,Z898⟩,(R u63 Z1553 63),(R u48 Z2333 48)⟩,⟨⟨(R u71 Z303 71),Z3373,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z3959,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1757,Z2547⟩,⟨⟨Z500,Z3566,Z500,Z500⟩,⟨(R u57 Z1229 57),Z4037,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1903 u69 69),Z2679⟩,⟨⟨(R u7 Z697 7),Z3746,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1403,Z4129,Z1403,Z1403⟩,(R u57 Z2080 57),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,(R Z3903 u76 76),Z929,Z929⟩,(R (R u32 Z1611 32) u64 64),Z2372⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3417,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),(R Z3979 u76 76),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,(R Z2593 u122 122)⟩,⟨⟨(R Z551 u44 44),Z3613,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1294 u58 58),Z4057,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1944 70),Z2700⟩,⟨⟨(R u32 Z745 32),Z3784,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R Z1453 u61 61),Z4156,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2167 u105 105) u122 122),(R u63 Z2817 63)⟩⟩,⟨⟨⟨Z163,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z163,Z163⟩,⟨Z964,Z3921,Z964,Z964⟩,Z1695,(R u63 Z2394 63)⟩,⟨⟨Z421,Z3458,Z421,Z421⟩,⟨(R u7 Z1127 7),Z3997,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1826,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z613,Z3645,Z613,Z613⟩,⟨(R Z1347 u59 59),Z4078,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1977 7),(R u125 Z2734 125)⟩,⟨⟨(R u1 Z808 1),Z3823,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1494 32),Z2214,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3324,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z3941,Z999,Z999⟩,Z1727,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z466,Z3512,Z466,Z466⟩,⟨Z1170,(R Z4017 u76 76),Z1170,Z1170⟩,Z1851,Z2659⟩,⟨⟨(R u6 Z651 6),Z3707,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 Z1380 32),Z4109,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u48 Z2022 48),Z2768⟩,⟨⟨Z866,Z3854,Z866,Z866⟩,(R Z1531 u96 96),Z2280,(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3883,Z903,Z903⟩,(R (R Z1583 u96 96) u127 127),Z2339⟩,⟨⟨(R u71 Z311 71),Z3380,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),Z3965,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1769,Z2560⟩,⟨⟨Z519,Z3572,Z519,Z519⟩,⟨(R u57 Z1235 57),Z4042,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1912 6),Z2683⟩,⟨⟨(R u7 Z704 7),Z3760,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1422 u76 76) u96 96),Z4135,(R (R Z1422 u76 76) u96 96),(R (R Z1422 u76 76) u96 96)⟩,Z2124,Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3907,Z937,Z937⟩,(R u1 Z1644 1),(R Z2379 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3425,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z3983,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1802,Z2607⟩,⟨⟨Z581,Z3617,Z581,Z581⟩,⟨Z1312,Z4061,Z1312,Z1312⟩,(R u70 Z1950 70),Z2706⟩,⟨⟨(R u48 Z752 48),Z3791,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1481,Z4162,Z1481,Z1481⟩,Z2181,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 (R (R Z3311 u112 112) u127 127) 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z973,Z3927,Z973,Z973⟩,Z1701,(R u63 Z2399 63)⟩,⟨⟨Z431,Z3486,Z431,Z431⟩,⟨(R u71 Z1144 71),Z4003,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1830,Z2647⟩,⟨⟨(R Z628 u69 69),Z3654,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1356,Z4083,Z1356,Z1356⟩,(R u71 Z1994 71),Z2755⟩,⟨⟨(R u65 Z824 65),Z3827,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,(R Z2221 u123 123),Z2869⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3328,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3945,Z1003,Z1003⟩,Z1736,(R u57 Z2490 57)⟩,⟨⟨Z474,Z3519,Z474,Z474⟩,⟨(R u32 Z1178 32),(R Z4022 u76 76),(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1866,Z2663⟩,⟨⟨(R u70 Z667 70),Z3713,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1384,Z4114,Z1384,Z1384⟩,Z2034,Z2777⟩,⟨⟨Z875,Z3861,Z875,Z875⟩,(R u32 Z1536 32),Z2294,(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z3895,Z913,Z913⟩,(R u32 Z1590 32),(R u48 Z2343 48)⟩,⟨⟨Z315,Z3386,Z315,Z315⟩,⟨(R u6 Z1071 6),Z3969,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1777,(R Z2566 u58 58)⟩,⟨⟨(R Z525 u76 76),Z3578,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1274,Z4046,Z1274,Z1274⟩,(R u6 Z1920 6),Z2687⟩,⟨⟨(R u71 Z723 71),Z3764,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1428,Z4147,Z1428,Z1428⟩,(R (R Z2141 u44 44) u58 58),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 Z3193 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z3911,Z947,Z947⟩,(R u1 Z1656 1),(R u48 Z2384 48)⟩,⟨⟨(R u1 Z383 1),Z3434,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1110,Z3987,Z1110,Z1110⟩,Z1811,(R Z2618 u59 59)⟩,⟨⟨Z599,Z3629,Z599,Z599⟩,⟨(R (R Z1319 u89 89) u122 122),Z4067,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1962 7),Z2713⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z3803,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,(R u32 Z1485 32),(R Z2192 u44 44),Z2838⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3931,Z977,Z977⟩,Z1710,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z440,Z3495,Z440,Z440⟩,⟨(R u71 Z1152 71),Z4007,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1838,Z2651⟩,⟨⟨(R u6 Z635 6),Z3661,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4087,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z2002 71),Z2759⟩,⟨⟨Z846,Z3831,Z846,Z846⟩,Z1514,Z2257,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3337,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1013,Z3949,Z1013,Z1013⟩,Z1744,(R u57 Z2499 57)⟩,⟨⟨Z480,Z3525,Z480,Z480⟩,⟨Z1202,(R Z4027 u76 76),Z1202,Z1202⟩,(R Z1876 u5 5),Z2667⟩,⟨⟨(R u70 Z677 70),Z3719,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u32 Z1388 32),Z4119,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R Z2061 u112 112),Z2782⟩,⟨⟨Z882,Z3866,Z882,Z882⟩,(R u32 Z1540 32),(R Z2301 u61 61),(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,Z3876,Z894,Z894⟩,(R u63 Z1549 63),(R u48 Z2330 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3353,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,Z3956,Z1031,Z1031⟩,Z1751,Z2511⟩,⟨⟨Z493,Z3553,Z493,Z493⟩,⟨(R u57 Z1223 57),Z4033,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1900 u69 69),Z2676⟩,⟨⟨(R u7 Z691 7),Z3735,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1393 32),Z4126,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2075,Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3158,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3900,Z925,Z925⟩,(R u32 Z1608 32),Z2360⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3412,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1079,Z3974,Z1079,Z1079⟩,Z1786,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z533,Z3595,Z533,Z533⟩,⟨(R Z1291 u58 58),Z4053,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1935 70),Z2692⟩,⟨⟨(R u71 Z732 71),Z3780,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1450 u61 61),Z4153,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2161,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,Z3918,Z957,Z957⟩,(R u65 Z1679 65),(R u48 Z2389 48)⟩,⟨⟨(R u65 Z399 65),Z3443,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z3994,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1823 u44 44),Z2630⟩,⟨⟨Z609,Z3641,Z609,Z609⟩,⟨(R Z1344 u59 59),Z4073,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1973 7),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3816,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,Z2201,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3321,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z3936,Z982,Z982⟩,Z1721,(R u48 Z2439 48)⟩,⟨⟨Z453,Z3508,Z453,Z453⟩,⟨Z1163,Z4012,Z1163,Z1163⟩,Z1848,Z2656⟩,⟨⟨(R u6 Z647 6),Z3690,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1377,Z4106,Z1377,Z1377⟩,Z2014,Z2765⟩,⟨⟨Z858,Z3839,Z858,Z858⟩,(R Z1528 u96 96),(R (R Z2275 u76 76) u112 112),(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3095 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z899,Z3880,Z899,Z899⟩,Z1571,Z2334⟩,⟨⟨(R u71 Z308 71),Z3375,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1055 u69 69),Z3960,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1760,Z2548⟩,⟨⟨Z512,Z3568,Z512,Z512⟩,⟨(R u57 Z1231 57),Z4038,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1904 u69 69),Z2680⟩,⟨⟨(R u7 Z700 7),Z3756,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1405,Z4130,Z1405,Z1405⟩,(R u57 Z2081 57),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,(R Z3904 u76 76),Z931,Z931⟩,(R (R u32 Z1612 32) u64 64),Z2374⟩,⟨⟨Z368,Z3420,Z368,Z368⟩,⟨(R u70 Z1095 70),(R Z3980 u76 76),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,Z2594⟩,⟨⟨(R Z552 u44 44),Z3614,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1295 u58 58),Z4058,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1946 70),Z2701⟩,⟨⟨(R u48 Z746 48),Z3786,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨(R Z1454 u61 61),Z4158,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2168 u105 105) u122 122),Z2819⟩⟩,⟨⟨⟨Z164,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z164,Z164⟩,⟨Z967,Z3922,Z967,Z967⟩,Z1696,Z2395⟩,⟨⟨Z424,Z3460,Z424,Z424⟩,⟨(R u7 Z1129 7),Z3998,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1827,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z618,Z3651,Z618,Z618⟩,⟨(R Z1348 u59 59),Z4079,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1978 7),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z811 1),Z3824,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1496 32),(R (R Z2217 u105 105) u123 123),Z2859⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3325,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3942,Z1000,Z1000⟩,Z1730,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R Z468 u76 76),Z3514,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u32 Z1172 32),(R Z4018 u76 76),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1852,Z2660⟩,⟨⟨(R u6 Z653 6),Z3708,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u32 Z1381 32),Z4110,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2023,Z2770⟩,⟨⟨Z868,Z3858,Z868,Z868⟩,(R Z1533 u96 96),Z2283,(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3102 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3884,Z905,Z905⟩,(R (R Z1584 u96 96) u127 127),(R u48 Z2340 48)⟩,⟨⟨(R u71 Z312 71),Z3382,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1065 6),Z3966,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1772,(R Z2562 u58 58)⟩,⟨⟨(R Z521 u76 76),Z3574,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1237,Z4043,Z1237,Z1237⟩,(R u6 Z1914 6),Z2684⟩,⟨⟨(R u7 Z706 7),Z3761,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1424 u76 76) u96 96),Z4136,(R (R Z1424 u76 76) u96 96),(R (R Z1424 u76 76) u96 96)⟩,Z2135,Z2804⟩⟩,⟨⟨⟨Z88,(R u128 (R u125 Z3186 125) 128),Z88,Z88⟩,⟨Z939,Z3908,Z939,Z939⟩,(R u1 Z1647 1),(R Z2381 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3427,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1102 70),Z3984,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1803,Z2613⟩,⟨⟨Z587,Z3618,Z587,Z587⟩,⟨(R Z1316 u89 89),Z4063,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1951 70),Z2707⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3792,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,⟨(R u32 Z1482 32),Z4163,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2183,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 (R (R Z3312 u96 96) u127 127) 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z974,Z3928,Z974,Z974⟩,Z1704,(R u63 Z2401 63)⟩,⟨⟨Z433,Z3488,Z433,Z433⟩,⟨(R u71 Z1146 71),Z4004,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1832,Z2648⟩,⟨⟨(R Z630 u69 69),Z3656,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1365,Z4084,Z1365,Z1365⟩,(R u71 Z1997 71),Z2756⟩,⟨⟨(R u65 Z830 65),Z3828,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1506,(R (R Z2222 u105 105) u123 123),Z2875⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3331,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3946,Z1004,Z1004⟩,Z1741,(R u57 Z2493 57)⟩,⟨⟨Z475,Z3521,Z475,Z475⟩,⟨(R u32 Z1181 32),(R Z4023 u76 76),(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1869,Z2664⟩,⟨⟨(R u70 Z668 70),Z3715,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1385,Z4116,Z1385,Z1385⟩,Z2043,Z2779⟩,⟨⟨Z876,Z3862,Z876,Z876⟩,(R u32 Z1537 32),(R Z2297 u61 61),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z3896,Z916,Z916⟩,(R u32 Z1593 32),(R u48 Z2345 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3388,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z3970,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1778,(R Z2567 u58 58)⟩,⟨⟨Z528,Z3579,Z528,Z528⟩,⟨Z1275,Z4048,Z1275,Z1275⟩,(R u6 Z1921 6),Z2688⟩,⟨⟨(R u71 Z726 71),Z3773,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1429,Z4148,Z1429,Z1429⟩,(R (R Z2143 u44 44) u58 58),Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3198 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z948,Z3912,Z948,Z948⟩,(R u1 Z1659 1),(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨(R u1 Z385 1),Z3436,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1113 7),Z3988,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1812,(R Z2619 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3632,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4068,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1965 7),Z2719⟩,⟨⟨Z792,Z3805,Z792,Z792⟩,Z1486,(R (R Z2193 u44 44) u59 59),Z2839⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3317,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3932,Z978,Z978⟩,Z1715,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z442,Z3498,Z442,Z442⟩,⟨(R u71 Z1153 71),Z4008,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1839,Z2652⟩,⟨⟨(R u6 Z638 6),Z3663,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1373 u123 123),Z4088,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2003 71),Z2760⟩,⟨⟨Z847,Z3832,Z847,Z847⟩,Z1516,Z2263,Z2882⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3339,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1019,Z3950,Z1019,Z1019⟩,Z1745,(R u57 Z2502 57)⟩,⟨⟨Z481,Z3534,Z481,Z481⟩,⟨(R Z1210 u96 96),(R Z4028 u76 76),(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1879,Z2671⟩,⟨⟨(R u70 Z679 70),Z3721,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1389,Z4120,Z1389,Z1389⟩,(R u57 Z2067 57),Z2783⟩,⟨⟨Z884,Z3868,Z884,Z884⟩,(R u63 (R u32 Z1541 32) 63),(R Z2302 u61 61),(R u57 Z2928 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2205238 ok2205238)
