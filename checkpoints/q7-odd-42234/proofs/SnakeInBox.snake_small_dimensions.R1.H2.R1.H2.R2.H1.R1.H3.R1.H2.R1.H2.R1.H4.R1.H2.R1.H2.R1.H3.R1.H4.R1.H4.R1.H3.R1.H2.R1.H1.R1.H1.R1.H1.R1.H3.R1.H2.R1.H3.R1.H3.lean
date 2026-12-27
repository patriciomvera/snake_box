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
private def s2205238 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326223) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 13422960712) (lf 100617059377319) (lf 100617059377319)) (lf 55530505150531) (lf 6778806307)) (node (node (lf 647199) (lf 3375425) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 138550948364346) (lf 12684992677) (lf 12684992677)) (lf 128107668906181) (lf 66527500509225)) (node (node (lf 100615985488019) (lf 3457383) (lf 100615985488019) (lf 100615985488019)) (lf 31339772698647) (lf 101553901283135817486237712) (lf 139104396091627)) (node (node (lf 4228112407) (lf 12214902838) (lf 4228112407) (lf 4228112407)) (lf 8389107765) (lf 12765570287955625001034) (lf 2072795))) (node (node (node (lf 1335443) (lf 3359007) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 16644186232) (lf 57728185999399) (lf 57728185999399)) (lf 125908377247941) (lf 13134550210374361710628)) (node (node (lf 401425) (lf 3408201) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 1269787) (lf 3375473) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 1531274456545771588) (lf 7584211047)) (node (node (lf 270365) (lf 15704563818) (lf 270365) (lf 270365)) (lf 4228341791) (lf 6241820749) (lf 2072765))) (node (node (node (lf 319495) (lf 3522857) (lf 319495) (lf 319495)) (node (lf 128104447385737) (lf 100067638165556) (lf 128104447385737) (lf 128104447385737)) (lf 98530627489893313900199942) (lf 13208337187768711561254)) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 797232803100295312) (lf 128658162139236) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906480331) (lf 59930564976683)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416639145) (lf 47834326425623) (lf 131407411994799)) (node (node (lf 29139809902627) (lf 12214919222) (lf 29139809902627) (lf 29139809902627)) (lf 105015575691422) (lf 6376087639) (lf 2031856))) (node (node (node (lf 1286289) (lf 3473717) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 119858981978166) (lf 837765199746654370) (lf 837765199746654370)) (lf 40136939708425) (lf 57731273498665)) (node (node (lf 14295670933) (lf 3375457) (lf 14295670933) (lf 14295670933)) (lf 31339638464533) (lf 14027448519) (lf 68726792478821)) (node (node (lf 12684861595) (lf 3441023) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 14564384981) (lf 811091)) (node (node (lf 125906229502117) (lf 15704580202) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 122610177982670) (lf 3547567)))) (node (node (node (node (lf 286727) (lf 3277077) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 14362484822) (lf 127005875298467) (lf 127005875298467)) (lf 55531042054213) (lf 7181459523)) (node (node (lf 1433745) (lf 3506497) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 125357748158536) (lf 3288719403) (lf 3288719403)) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 7896026205551422750854) (lf 3359083) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835947558) (lf 5839167571) (lf 132507057823949)) (node (node (lf 10805829787) (lf 13422862408) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 12765570287405265141786) (lf 1794235))) (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 89462576903014139050622984) (lf 100066832859176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8412670172895966150788) (lf 128108474179749)) (node (node (lf 1450129) (lf 3539273) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 126458199326806) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 132506789159081)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 1531274456545656852) (lf 7584210991)) (node (node (lf 2885984291) (lf 16644087928) (lf 2885984291) (lf 2885984291)) (lf 516143) (lf 8389369885) (lf 7449862207))) (node (node (node (lf 1368199) (lf 3260715) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 117659824472116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 128108608413863)) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 128658296356966) (lf 3557187619) (lf 3557187619)) (lf 15906611405) (lf 13355938164705535475786)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 1540278906820018198) (lf 62129856946281)) (node (node (lf 55528357437477) (lf 13422878792) (lf 55528357437477) (lf 55528357437477)) (lf 4228325425) (lf 6376054863) (lf 3219847))) (node (node (node (lf 1417349) (lf 3408183) (lf 1417349) (lf 1417349)) (node (lf 3020251173) (lf 131953610063926) (lf 3020251173) (lf 3020251173)) (lf 12101532530700077023300) (lf 66527500755017)) (node (node (lf 47830836371475) (lf 3490145) (lf 47830836371475) (lf 47830836371475)) (lf 11363446580124630417428) (lf 14966972615) (lf 68726792478765)) (node (node (lf 14832378013) (lf 57349) (lf 14832378013) (lf 14832378013)) (lf 1548349) (lf 136903762026697) (lf 2039929)) (node (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 6376104017) (lf 3227913)))) (node (node (node (node (lf 548899) (lf 3211543) (lf 548899) (lf 548899)) (node (lf 8486322024707362447494) (lf 15302008932) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 117111478853827) (lf 59930430972003)) (node (node (lf 1695879) (lf 3178821) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 136352864600136) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 132506789404841)) (node (node (lf 14563844233) (lf 3178861) (lf 14563844233) (lf 14563844233)) (lf 11437260579116744491030) (lf 6107619411) (lf 139104127590605)) (node (node (lf 10671579287) (lf 14362386518) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 6241869909) (lf 208915598770268))) (node (node (node (lf 565253) (lf 3211559) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582280) (lf 117659019165736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47833655337027) (lf 127558718357668)) (node (node (lf 1812111379) (lf 3260747) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688745) (lf 138552827412566) (lf 62125695688745) (lf 62125695688745)) (lf 6241787981) (lf 9150666052579047833768)) (node (node (lf 50031738707987) (lf 3391859) (lf 50031738707987) (lf 50031738707987)) (lf 3825639465) (lf 120960776315076) (lf 7449960495)) (node (node (lf 3422871587) (lf 1187847) (lf 3422871587) (lf 3422871587)) (lf 4228341791) (lf 121510733455565) (lf 210014103650366))) (node (node (node (lf 9740205138888510980100) (lf 3178801) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 128654940913716) (lf 32438747504683) (lf 32438747504683)) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 10182836931262867980292) (lf 3473751) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691405331) (lf 131957099724906) (lf 3691405331) (lf 3691405331)) (lf 6376005711) (lf 13355938164155175485482)) (node (node (lf 2214830101) (lf 3416479) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 122609976533143) (lf 13577312605488510795824)) (node (node (lf 88255274378863047984037892) (lf 14362402902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094042145) (lf 778271) (lf 3293443))) (node (node (node (lf 1679533) (lf 3522871) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 116560715481146) (lf 4094042157) (lf 4094042157)) (lf 12101532530700077006856) (lf 62129454227529)) (node (node (lf 10256777031044682629126) (lf 3375461) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103366442524836) (lf 1712209) (lf 68727060930637)) (node (node (lf 1302559) (lf 1187845) (lf 1302559) (lf 1302559)) (lf 8389107771) (lf 1117012018962530504) (lf 206716307046456)) (node (node (lf 56628003282983) (lf 11275477032) (lf 56628003282983) (lf 56628003282983)) (lf 13356277955) (lf 193520355475536) (lf 3260685)))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 15704662122) (lf 31338833174565) (lf 31338833174565)) (lf 125908377182403) (lf 57731139018789)) (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 125358553464916) (lf 7449468967) (lf 7449468967)) (lf 58829979639883) (lf 136905372803301)) (node (node (lf 972878685320429716) (lf 3342701) (lf 972878685320429716) (lf 972878685320429716)) (lf 104465954168998) (lf 6107586579) (lf 1957999)) (node (node (lf 14966579351) (lf 15301910628) (lf 14966579351) (lf 14966579351)) (lf 1135011022429847708) (lf 51133398294605) (lf 1711436585126035516))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 128654135607336) (lf 92919941079177) (lf 92919941079177)) (lf 56630687899719) (lf 61029808365607)) (node (node (lf 3422740499) (lf 3211601) (lf 3422740499) (lf 3422740499)) (node (lf 7583703085) (lf 131956025983066) (lf 7583703085) (lf 7583703085)) (lf 7315628109) (lf 61030211084363)) (node (node (lf 87421711769747) (lf 3252619) (lf 87421711769747) (lf 87421711769747)) (lf 11511308765289750364200) (lf 120960574849172) (lf 132507192090855)) (node (node (lf 11476967587) (lf 11275395112) (lf 11476967587) (lf 11476967587)) (lf 105015911309471) (lf 139103053717661) (lf 16913465584))) (node (node (node (lf 368657) (lf 3309873) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 102266795671606) (lf 58827831861283) (lf 58827831861283)) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 99516339626131) (lf 3440987) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579221) (lf 138554572243056) (lf 31339638579221) (lf 31339638579221)) (lf 7449731147) (lf 62129722712165)) (node (node (lf 6241361941) (lf 3539325) (lf 6241361941) (lf 6241361941)) (lf 32439015923739) (lf 999917878962077846) (lf 16175194345)) (node (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969646010400) (lf 6376054863) (lf 3416479))) (node (node (node (lf 647185) (lf 3391803) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 126456320278586) (lf 7315365933) (lf 7315365933)) (lf 119311039013063) (lf 57731139051561)) (node (node (lf 14429642899) (lf 3506533) (lf 14429642899) (lf 14429642899)) (lf 846777897163456660) (lf 5436448841) (lf 110016382146554406048989228)) (node (node (lf 6375612447) (lf 11275378728) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 51133398212635) (lf 16711884985)) (node (node (lf 88858040197222780681601030) (lf 12215001142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1613893) (lf 193520221159456) (lf 3211535))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 14227767313) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 7181492323)) (node (node (lf 647215) (lf 3408193) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 116561655005256) (lf 15906218149) (lf 15906218149)) (lf 128106595131529) (lf 108807751456828358694338600)) (node (node (lf 118208171532435) (lf 3506535) (lf 118208171532435) (lf 118208171532435)) (lf 34638307680295) (lf 132505178595529) (lf 132507057873101)) (node (node (lf 6375596055) (lf 12482723845) (lf 6375596055) (lf 6375596055)) (lf 8389107757) (lf 12765570287955625000986) (lf 2072763))) (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 16912449553) (lf 26940786647049) (lf 26940786647049)) (lf 7822338331541218279556) (lf 13134568224772871192612)) (node (node (lf 663569) (lf 3424585) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 138552693194836) (lf 16040452267) (lf 16040452267)) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 17044376608787) (lf 3408241) (lf 17044376608787) (lf 17044376608787)) (lf 1515577) (lf 1531274456545771540) (lf 62129856897103)) (node (node (lf 10805829789) (lf 16107044869) (lf 10805829789) (lf 10805829789)) (lf 516155) (lf 8389369941) (lf 16980484317))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 102266661453876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98531217785703672605851654) (lf 13208364209916567142438)) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 131956697071716) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14027432133) (lf 61030076801099)) (node (node (lf 981871590655615122) (lf 3473785) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 52232641372183) (lf 1080995317913600174)) (node (node (lf 55528088969251) (lf 12482723847) (lf 55528088969251) (lf 55528088969251)) (lf 4228358201) (lf 6376087631) (lf 3162371))) (node (node (node (lf 1417361) (lf 3506485) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 125356540198966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 57729796874311) (lf 66528037642343)) (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 14966989007) (lf 59930565189709)) (node (node (lf 14832345243) (lf 3473791) (lf 14832345243) (lf 14832345243)) (lf 11584834533905444192282) (lf 136903762043081) (lf 811059)) (node (node (lf 6641602578041397330052) (lf 16107044871) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4765294659) (lf 122610177982622) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 3293461) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 14630469649) (lf 127005875364007) (lf 127005875364007)) (lf 55531042086981) (lf 7181459491)) (node (node (lf 1695889) (lf 3522881) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 126457259802696) (lf 3288719399) (lf 3288719399)) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 12416376981) (lf 3391851) (lf 12416376981) (lf 12416376981)) (lf 11437260579666835947542) (lf 6107603027) (lf 132507057823917)) (node (node (lf 10805829783) (lf 14227767301) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 14967087323) (lf 138554170359994))) (node (node (node (lf 73733) (lf 3227941) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 102265856147496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8412670172896167501956) (lf 130307497435301)) (node (node (lf 1712273) (lf 3162443) (lf 1712273) (lf 1712273)) (node (lf 1450033) (lf 128657222615126) (lf 1450033) (lf 1450033)) (lf 6241755211) (lf 136904835670185)) (node (node (lf 32437673615379) (lf 3506545) (lf 32437673615379) (lf 32437673615379)) (lf 3825655849) (lf 121510599237829) (lf 7449960551)) (node (node (lf 3422855203) (lf 16912449541) (lf 3422855203) (lf 3422855203)) (lf 516127) (lf 68725718556749) (lf 25636487262))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 119858847760436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 46731190509587) (lf 3359063) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187603) (lf 131956831289446) (lf 3557187603) (lf 3557187603)) (lf 1695823) (lf 13355938164705535475754)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 16711622837) (lf 1540282755446259734) (lf 13577312605488510992464)) (node (node (lf 55528894308389) (lf 14227767303) (lf 55528894308389) (lf 55528894308389)) (lf 4228325409) (lf 778327) (lf 3227907))) (node (node (node (lf 1679493) (lf 3424567) (lf 1679493) (lf 1679493)) (node (lf 4094009387) (lf 136351656640566) (lf 4094009387) (lf 4094009387)) (lf 12101424440460528091144) (lf 66527500754985)) (node (node (lf 47832446984211) (lf 3514795) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 16040714439) (lf 68727060930661)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (lf 4094124085) (lf 14564368585) (lf 25233924200)) (node (node (lf 30239321546787) (lf 16912449543) (lf 30239321546787) (lf 30239321546787)) (lf 6644359235) (lf 6376103969) (lf 3178765)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707295297670) (lf 15435874321) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907571876035) (lf 59930162520133)) (node (node (lf 1433759) (lf 3195205) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 138551887888456) (lf 4228243499) (lf 4228243499)) (lf 43435877294147) (lf 136904835915977)) (node (node (lf 14564139157) (lf 3195245) (lf 14564139157) (lf 14564139157)) (lf 105015777091735) (lf 5839151171) (lf 139104127590573)) (node (node (lf 12819095707) (lf 14630469637) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 6241869901) (lf 208915598770236))) (node (node (node (lf 1122437) (lf 3227943) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 119858042454056) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56629748359235) (lf 129757741613220)) (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (node (lf 7583703087) (lf 125358956118106) (lf 7583703087) (lf 7583703087)) (lf 7315529805) (lf 9150666052578913616040)) (node (node (lf 10404224882845128286226) (lf 3424627) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639541) (lf 990910679573102740) (lf 7449927759)) (node (node (lf 3422904355) (lf 1105937) (lf 3422904355) (lf 3422904355)) (lf 4228309039) (lf 139103053766869) (lf 210014103650366))) (node (node (node (lf 13490266249) (lf 3211569) (lf 13490266249) (lf 13490266249)) (node (lf 58827026571307) (lf 131953475846196) (lf 58827026571307) (lf 58827026571307)) (lf 127008023109831) (lf 127558852591782)) (node (node (lf 10182981046450943836164) (lf 3490135) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840803) (lf 136355146301546) (lf 3959840803) (lf 3959840803)) (lf 7449747535) (lf 16040960235)) (node (node (lf 4093911069) (lf 3441021) (lf 4093911069) (lf 4093911069)) (lf 34638710399003) (lf 122060287959238) (lf 13577312605488242360368)) (node (node (lf 99517145063587) (lf 14630469639) (lf 99517145063587) (lf 99517145063587)) (lf 3825606689) (lf 6376087639) (lf 3318163))) (node (node (node (lf 918828892453732484) (lf 3178809) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 117660227125306) (lf 7315267629) (lf 7315267629)) (lf 114912455614661) (lf 62129454227497)) (node (node (lf 10256777044238822162438) (lf 3391845) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 103366442524820) (lf 62127843434573) (lf 68727060930605)) (node (node (lf 2214846491) (lf 1089553) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 1794139) (lf 206716307046456)) (node (node (lf 56628540153895) (lf 12080021521) (lf 56628540153895) (lf 56628540153895)) (lf 13624713411) (lf 193520355475488) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 16107044881) (lf 31339370061863) (lf 31339370061863)) (lf 117111747322053) (lf 59930162274341)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (lf 58829979607107) (lf 132506789388489)) (node (node (lf 972878684649324680) (lf 3211631) (lf 972878684649324680) (lf 972878684649324680)) (lf 104465954168982) (lf 1744981) (lf 62129856929895)) (node (node (lf 14966841503) (lf 15435874309) (lf 14966841503) (lf 14966841503)) (lf 1135011022027194524) (lf 68725718605909) (lf 1711436585126035516))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 131952670539816) (lf 128104447402149) (lf 128104447402149)) (lf 47834057990211) (lf 61029808136231)) (node (node (lf 5570224147) (lf 3260753) (lf 5570224147) (lf 5570224147)) (node (lf 7583703081) (lf 136354072559706) (lf 7583703081) (lf 7583703081)) (lf 100344827939109294114947140) (lf 61030211084331)) (node (node (lf 102814874558611) (lf 3375481) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974313) (lf 990910679573102740) (lf 132507192058063)) (node (node (lf 11476983971) (lf 12080021511) (lf 11476983971) (lf 11476983971)) (lf 105015844192430) (lf 1135028616763637916) (lf 16913465584))) (node (node (node (lf 630801) (lf 3375413) (lf 630801) (lf 630801)) (node (lf 10994520702001000833058) (lf 109963377180726) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1646665) (lf 62129454243941)) (node (node (lf 117110136283283) (lf 3490139) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834789) (lf 138555109113976) (lf 33538661834789) (lf 33538661834789)) (lf 6375989319) (lf 68727060930667)) (node (node (lf 6241624093) (lf 3359103) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051498) (lf 122060220711062) (lf 16175194289)) (node (node (lf 99517413531813) (lf 15435874311) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969645944864) (lf 6376054815) (lf 3449251))) (node (node (node (lf 385031) (lf 3440955) (lf 385031) (lf 385031)) (node (lf 90673421238059478307651620) (lf 128655343566906) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 114912455614601) (lf 66528037642313)) (node (node (lf 12282224791) (lf 3359079) (lf 12282224791) (lf 12282224791)) (lf 1499191) (lf 62127843418185) (lf 110016824881924623630434348)) (node (node (lf 2080595991) (lf 12080021509) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 52232909905995) (lf 136904835801273)) (node (node (lf 88859811084653856798556166) (lf 12482723857) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734143692867) (lf 6913040483) (lf 3244303))))) (node (node (node (node (node (lf 548869) (lf 3195157) (lf 548869) (lf 548869)) (node (lf 127005875314855) (lf 14228267092) (lf 127005875314855) (lf 127005875314855)) (lf 46734412161093) (lf 6913024067)) (node (node (lf 9961593105864873607174) (lf 3440961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 117661166649416) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443769540) (lf 132506789404901)) (node (node (lf 118209782145171) (lf 3539303) (lf 118209782145171) (lf 118209782145171)) (lf 34638307680279) (lf 941365585509941392) (lf 139104127639781)) (node (node (lf 6375858207) (lf 12483338298) (lf 6375858207) (lf 6375858207)) (lf 8389107741) (lf 12765570287955624935450) (lf 1925339))) (node (node (node (lf 1597603) (lf 3522847) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 16912621692) (lf 57727649128485) (lf 57727649128485)) (lf 8412634141899923931268) (lf 13134568226422339960868)) (node (node (lf 1187977) (lf 3457353) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (lf 1053962173398221003) (lf 136905372803273)) (node (node (lf 32437539397651) (lf 3441009) (lf 32437539397651) (lf 32437539397651)) (lf 3825655861) (lf 1531270608053633044) (lf 62129856897071)) (node (node (lf 88521290514576) (lf 16107217008) (lf 88521290514576) (lf 88521290514576)) (lf 4228309023) (lf 6241820701) (lf 16980484285))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 109963242962996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497987) (lf 13208364209366475784230)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 136354743648356) (lf 3691421747) (lf 3691421747)) (lf 14832738501) (lf 61030076801067)) (node (node (lf 981886983952629915) (lf 3506553) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622839) (lf 1540282755446358086) (lf 1076488969238724782)) (node (node (lf 55528894275619) (lf 12483354682) (lf 55528894275619) (lf 55528894275619)) (lf 4228358193) (lf 778331) (lf 3187075))) (node (node (node (lf 1679505) (lf 3522869) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (lf 57729796874309) (lf 62129454243913)) (node (node (lf 7822230220957683957892) (lf 3440993) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782372) (lf 13893198023) (lf 59930565189677)) (node (node (lf 10805813397) (lf 3506559) (lf 10805813397) (lf 10805813397)) (lf 12819341499) (lf 14564384969) (lf 679987)) (node (node (lf 8412490009117514285188) (lf 16107233392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5033730115) (lf 122610177917086) (lf 3178761)))) (node (node (node (node (lf 286739) (lf 3326229) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 14630920282) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926090784102505085681668) (lf 106993846205060452603936802)) (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 128656283091016) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769480) (lf 136905372803303)) (node (node (lf 14563860629) (lf 3441003) (lf 14563860629) (lf 14563860629)) (lf 11437233557518980268054) (lf 5704933443) (lf 139104396091597)) (node (node (lf 12819112095) (lf 14228168788) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 999920078253801626) (lf 2072701))) (node (node (node (lf 172037) (lf 3309861) (lf 172037) (lf 172037)) (node (lf 89464347790445215167578120) (lf 109962437656616) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1630279) (lf 129757943210180)) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 131955757547606) (lf 26941189365801) (lf 26941189365801)) (lf 7315497035) (lf 9150666052579048063144)) (node (node (lf 50029859659795) (lf 3539313) (lf 50029859659795) (lf 50029859659795)) (lf 8120639543) (lf 119311307415701) (lf 61030076833871)) (node (node (lf 6644080675) (lf 16912523388) (lf 6644080675) (lf 6644080675)) (lf 4228341815) (lf 68725718556701) (lf 25636487230))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 130857454854342)) (node (node (lf 46732801122323) (lf 3408215) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 136354877866086) (lf 3959873587) (lf 3959873587)) (lf 5436465227) (lf 13355938164705535279146)) (node (node (lf 4093878299) (lf 3375485) (lf 4093878299) (lf 4093878299)) (lf 16711622825) (lf 12617996332616565440534) (lf 13577312605488510992432)) (node (node (lf 55528894341157) (lf 14228185172) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 6376054815) (lf 3252619))) (node (node (node (lf 1417373) (lf 3473719) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 138550679928886) (lf 7315234859) (lf 7315234859)) (lf 12101532526851584983048) (lf 57731273269289)) (node (node (lf 47832447049751) (lf 3228003) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608667668) (lf 16040845519) (lf 62129722662989)) (node (node (lf 14832345237) (lf 1089543) (lf 14832345237) (lf 14832345237)) (lf 4094124077) (lf 16711885013) (lf 206716307046456)) (node (node (lf 56627600613411) (lf 16912539772) (lf 56627600613411) (lf 56627600613411)) (lf 6644392003) (lf 6376005665) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 59930162520101)) (node (node (lf 1695903) (lf 3342661) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 117661971955796) (lf 7449468971) (lf 7449468971)) (lf 58829979623499) (lf 136904835915945)) (node (node (lf 828750302433935496) (lf 3244397) (lf 828750302433935496) (lf 828750302433935496)) (lf 101717107859607) (lf 5839151123) (lf 9298240007368015970476)) (node (node (lf 14966579355) (lf 14630821978) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 8389369947) (lf 208915598639164))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 125355600674856) (lf 97318121824421) (lf 97318121824421)) (lf 47834058006599) (lf 1062977070777794724)) (node (node (lf 5570207763) (lf 3391821) (lf 5570207763) (lf 5570207763)) (node (lf 3288703017) (lf 126458467762266) (lf 3288703017) (lf 3288703017)) (lf 6241755205) (lf 1925227)) (node (node (lf 10404368998033204142098) (lf 3473779) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 120960776315028) (lf 7449927727)) (node (node (lf 6644129827) (lf 1187975) (lf 6644129827) (lf 6644129827)) (lf 4228309023) (lf 121510733455517) (lf 210014103650366))) (node (node (node (lf 7379454313395251101828) (lf 3244337) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 136351522422836) (lf 58827831877675) (lf 58827831877675)) (lf 7896134315035445444742) (lf 1071984270166769830)) (node (node (lf 12147925139) (lf 3359067) (lf 12147925139) (lf 12147925139)) (node (lf 3959840787) (lf 138554169589866) (lf 3959840787) (lf 3959840787)) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 6241394717) (lf 3473789) (lf 6241394717) (lf 6241394717)) (lf 33539064487979) (lf 122060287959190) (lf 13577312604388730732592)) (node (node (lf 125905424130211) (lf 14630838362) (lf 125905424130211) (lf 125905424130211)) (lf 11806195463340117327904) (lf 6376087631) (lf 3326211))) (node (node (node (lf 253969) (lf 3326265) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 119859250413626) (lf 4094009381) (lf 4094009381)) (lf 128106595147973) (lf 66527500738633)) (node (node (lf 10671546515) (lf 3424613) (lf 10671546515) (lf 10671546515)) (lf 101167217803412) (lf 5436465225) (lf 68726792429645)) (node (node (lf 2214846487) (lf 1187973) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 52233044189259) (lf 16712016089)) (node (node (lf 56628540137507) (lf 12080783412) (lf 56628540137507) (lf 56628540137507)) (lf 13624729795) (lf 1585318752055590944) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 16107315312) (lf 26940786663433) (lf 26940786663433)) (lf 125907840344261) (lf 13134568226422340206660)) (node (node (lf 139273) (lf 3342663) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 128657088397396) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 132506789388457)) (node (node (lf 972878685320429704) (lf 3285391) (lf 972878685320429704) (lf 972878685320429704)) (lf 101167352037526) (lf 51132995624981) (lf 7584211051)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 51133398294557) (lf 2072813))) (node (node (node (lf 73735) (lf 3457321) (lf 73735) (lf 73735)) (node (lf 101716705222823) (lf 136350717116456) (lf 101716705222823) (lf 101716705222823)) (lf 56630687883331) (lf 13208364209916567371846)) (node (node (lf 3422773267) (lf 3293521) (lf 3422773267) (lf 3422773267)) (node (lf 91882494582086001678942224) (lf 138553095848026) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027432139) (lf 59930565173323)) (node (node (lf 102815008776339) (lf 3408249) (lf 102815008776339) (lf 102815008776339)) (lf 12416639157) (lf 1761367) (lf 132507192058031)) (node (node (lf 93469629776035) (lf 12080701492) (lf 93469629776035) (lf 93469629776035)) (lf 105015844192414) (lf 1135028616360984732) (lf 2064632))) (node (node (node (lf 368669) (lf 3391797) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 116560447045686) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120453701) (lf 66527500755045)) (node (node (lf 12147990677) (lf 3178845) (lf 12147990677) (lf 12147990677)) (lf 33538661834773) (lf 7449731143) (lf 62129722712141)) (node (node (lf 85837127663781805736280084) (lf 3383707) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834534455804051482) (lf 119311441764553) (lf 16175177961)) (node (node (lf 125905692598437) (lf 15436144742) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969377509408) (lf 122610245099727) (lf 3482023))) (node (node (node (lf 647175) (lf 3522875) (lf 647175) (lf 647175)) (node (lf 11611234469) (lf 131953878499386) (lf 11611234469) (lf 11611234469)) (lf 128106595147913) (lf 66528037642281)) (node (node (lf 14429708439) (lf 3408231) (lf 14429708439) (lf 14429708439)) (lf 34638441930791) (lf 7583965261) (lf 110016824881924623227781164)) (node (node (lf 4228112411) (lf 12080685108) (lf 4228112411) (lf 4228112411)) (lf 4094074925) (lf 52232909905947) (lf 136904768684216)) (node (node (lf 100616656707747) (lf 12483436602) (lf 100616656707747) (lf 100616656707747)) (lf 55530236715075) (lf 7181475939) (lf 3260687))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 14362001425) (lf 127005338427555) (lf 127005338427555)) (lf 55530505183301) (lf 6913024035)) (node (node (lf 1302673) (lf 3473729) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 119860189937736) (lf 1433647) (lf 1433647)) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 118209782210711) (lf 3178857) (lf 118209782210711) (lf 118209782210711)) (lf 34638307581975) (lf 1080978823360118928) (lf 139104396091621)) (node (node (lf 86441664369572614550798358) (lf 13422362629) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570810925) (lf 12765561280206010400794) (lf 1925307))) (node (node (node (lf 873787397950718084) (lf 3178789) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112224777) (lf 98967321215016) (lf 57727112224777) (lf 57727112224777)) (lf 8412670170696942895236) (lf 130307766132933)) (node (node (lf 1319057) (lf 3490121) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 125358687682646) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 136905372803241)) (node (node (lf 50029725442067) (lf 3457393) (lf 50029725442067) (lf 50029725442067)) (lf 31339772813353) (lf 12544200348022960848916) (lf 7584211023)) (node (node (lf 2617548835) (lf 16643981317) (lf 2617548835) (lf 2617548835)) (lf 516151) (lf 8389369933) (lf 16980353213))) (node (node (node (lf 1237127) (lf 3244331) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 116560312827956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 131407277777063)) (node (node (lf 84672462880915) (lf 3473749) (lf 84672462880915) (lf 84672462880915)) (node (lf 3959857203) (lf 138553766936676) (lf 3959857203) (lf 3959857203)) (lf 15906480325) (lf 58830516477995)) (node (node (lf 1286173) (lf 3539321) (lf 1286173) (lf 1286173)) (lf 12416622761) (lf 1540282755446358038) (lf 1974385)) (node (node (lf 29140078370853) (lf 13422362631) (lf 29140078370853) (lf 29140078370853)) (lf 4228358177) (lf 6376087583) (lf 3195139))) (node (node (node (lf 1286277) (lf 3359031) (lf 1286277) (lf 1286277)) (node (lf 3288703019) (lf 128655075131446) (lf 3288703019) (lf 3288703019)) (lf 44535120437257) (lf 62129454243881)) (node (node (lf 1237015) (lf 3473761) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 16040714443) (lf 68726792478797)) (node (node (lf 12684894365) (lf 3539327) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 16711885015) (lf 203416228479026)) (node (node (lf 8412526040113556504708) (lf 16643981319) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6644342851) (lf 122609909481630) (lf 3211529)))) (node (node (node (node (lf 548883) (lf 3162391) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 15301640209) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 1433735) (lf 3424579) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 131954818023496) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 14563942551) (lf 3457387) (lf 14563942551) (lf 14563942551)) (lf 11437260579666835849238) (lf 5704933395) (lf 139104396091565)) (node (node (lf 14966595743) (lf 14362001413) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 1810525) (lf 68726792364093))) (node (node (node (lf 303109) (lf 3162407) (lf 303109) (lf 303109)) (node (lf 89464347826474012186542088) (lf 116559507521576) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 43435608825923) (lf 129757943210148)) (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (node (lf 3288719401) (lf 136353804124246) (lf 3288719401) (lf 3288719401)) (lf 5436448837) (lf 8855486620552901755048)) (node (node (lf 50031738740763) (lf 3359091) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136297) (lf 121510330671253) (lf 7449960527)) (node (node (lf 2886000675) (lf 139271) (lf 2886000675) (lf 2886000675)) (lf 4228341807) (lf 105181121517887267174711324) (lf 25636356158))) (node (node (node (lf 9740061023700435124228) (lf 3522861) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 130857454854310)) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 138553901154406) (lf 3691405347) (lf 3691405347)) (lf 5436465223) (lf 13355929156955920744490)) (node (node (lf 6241361947) (lf 3391869) (lf 6241361947) (lf 6241361947)) (lf 1116994424628740264) (lf 122610110881991) (lf 111225344864161882050265136)) (node (node (lf 88253503491431971867082756) (lf 14362001415) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094107681) (lf 778319) (lf 3260675))) (node (node (node (lf 1679517) (lf 3506487) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 109963645616186) (lf 3288703013) (lf 3288703013)) (lf 12101532530700077023240) (lf 66528037642341)) (node (node (lf 10256632915856606773254) (lf 3309923) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 101716973625493) (lf 8781650092566125297862) (lf 62129722662957)) (node (node (lf 14832607389) (lf 1106053) (lf 14832607389) (lf 14832607389)) (lf 4094124061) (lf 16711885001) (lf 25233924152)) (node (node (lf 30239724216359) (lf 11274616849) (lf 30239724216359) (lf 30239724216359)) (lf 97322144410151951708749891) (lf 6241787937) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 15704342545) (lf 26940786663461) (lf 26940786663461)) (lf 125907840311491) (lf 59930430971941)) (node (node (lf 1695919) (lf 3162439) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 58829174300739) (lf 128108608430249)) (node (node (lf 972865490509791368) (lf 3309933) (lf 972865490509791368) (lf 972865490509791368)) (lf 105015642742935) (lf 6107586627) (lf 9298226494919463764140)) (node (node (lf 12819095703) (lf 15301640197) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 6241869853) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 126455112319016) (lf 101716168335525) (lf 101716168335525)) (lf 56630151028807) (lf 1892455)) (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 128657491050586) (lf 62125695672361) (lf 62125695672361)) (lf 7315497029) (lf 61030211084387)) (node (node (lf 10404369013426501148690) (lf 3506547) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8120639529) (lf 118761551593620) (lf 110620845065368920025317422)) (node (node (lf 11208532131) (lf 11274616839) (lf 11208532131) (lf 11208532131)) (lf 105015911309487) (lf 139103053717709) (lf 16980582641))) (node (node (node (lf 237585) (lf 3260721) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 138550545711156) (lf 58827831894059) (lf 58827831894059)) (lf 8486430125394151096454) (lf 130857387475110)) (node (node (lf 14295408787) (lf 3391835) (lf 14295408787) (lf 14295408787)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 6375989323) (lf 1941613)) (node (node (lf 4093878293) (lf 3506557) (lf 4093878293) (lf 4093878293)) (lf 33539064422427) (lf 118761685827734) (lf 16175194349)) (node (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969646010416) (lf 6376087583) (lf 3350935))) (node (node (node (lf 385041) (lf 3359035) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 125356808634426) (lf 7315234853) (lf 7315234853)) (lf 110514274869385) (lf 66527500738601)) (node (node (lf 12282159251) (lf 3457381) (lf 12282159251) (lf 12282159251)) (lf 103366241058964) (lf 7583965263) (lf 68726792429613)) (node (node (lf 4228128799) (lf 11274616837) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 51133398278171) (lf 16712016057)) (node (node (lf 56628540203047) (lf 12214255633) (lf 56628540203047) (lf 56628540203047)) (lf 111063963566275) (lf 193520355377184) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 1597575) (lf 1597575)) (node (lf 57727649128487) (lf 16643981329) (lf 57727649128487) (lf 57727649128487)) (lf 125908377215173) (lf 13134568226422340206628)) (node (node (lf 270353) (lf 3375433) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 131955623329876) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 136904835899593)) (node (node (lf 972878685320413320) (lf 3309935) (lf 972878685320413320) (lf 972878685320413320)) (lf 855785096552431766) (lf 46734814781461) (lf 62129856929871)) (node (node (lf 270367) (lf 15704342533) (lf 270367) (lf 270367)) (lf 4228341815) (lf 68725718605853) (lf 2072797))) (node (node (node (lf 188423) (lf 3506473) (lf 188423) (lf 188423)) (node (lf 128104447402121) (lf 138549740404776) (lf 128104447402121) (lf 128104447402121)) (lf 56630687948871) (lf 13208364209916567371814)) (node (node (lf 5570256915) (lf 3342673) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849705) (lf 126459138850916) (lf 132503030849705) (lf 132503030849705)) (lf 13758980293) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 3424633) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297269) (lf 52232641470535) (lf 131407411994831)) (node (node (lf 1351717) (lf 12214255623) (lf 1351717) (lf 1351717)) (lf 105015844126878) (lf 1826911) (lf 2064624))) (node (node (node (lf 9887797121271134814212) (lf 3424565) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102815948431523) (lf 117659958689846) (lf 102815948431523) (lf 102815948431523)) (lf 57729259987013) (lf 57731273498697)) (node (node (lf 14295474325) (lf 3318163) (lf 14295474325) (lf 14295474325)) (lf 33538930286613) (lf 7449862223) (lf 62129722712109)) (node (node (lf 10537361557) (lf 3408255) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 136903762043093) (lf 8892402629997261095088)) (node (node (lf 125906229469349) (lf 15704342535) (lf 125906229469349) (lf 125906229469349)) (lf 1441184869865881632) (lf 122610245099679) (lf 3514795))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 136351925076026) (lf 11879686309) (lf 11879686309)) (lf 128107132035269) (lf 62129453998121)) (node (node (lf 14429905047) (lf 3424615) (lf 14429905047) (lf 14429905047)) (lf 34638441930775) (lf 7583965257) (lf 132507057873125)) (node (node (lf 6375596059) (lf 12214255621) (lf 6375596059) (lf 6375596059)) (lf 4094074909) (lf 50033349713947) (lf 2072811)) (node (node (lf 127004935774371) (lf 13422362641) (lf 127004935774371) (lf 127004935774371)) (lf 46734412128323) (lf 6778806339) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p2205238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ec4bd80e7005e00b41a2897f058a0ba442d87e312b61554639c5bf18e12e2e1c08b8a98e30e9c3d74c6f8872172c636cc2118d72da42a24c3b9282233a60ec5cb17f72c8c2a24b9b92ba232a5a6c4ff118a30442f8483b90762f0c0738b9b0eea0d2c073897112d600a4610895b0fc623044788be718d2262c4d187bf01c22d34633811b0a76120c02a4bc38696039c5cd877d163f15b44c58be7163e30825cdc39d074e2f944bf483b931e0d2c2b3877d01ce20ec4bf8be516ba0e740f48beb130e31ac3db89a3173630ea41dc65901ce00bc0158bfb074e1edc4d18bc312ee0aec1198837107220ec41f87e30fb21f6c3ef895b1186221445387af183a0f725e1c6590d421a54633899713360c1c2fd872117862e1a623cb5311e12fae32c869f0d26311c5f54c6b8cb200bc0158c6312ee08bc41c87d911e61efc634c6590d1a1a64630cc611335319e32c86a10d2a265c4cd8b870e4223dc3d687dd12c52fee631897717f61efa632c19d02392fee32c802f00562fec3468699045e311e4cd8c47132d318e35387be98c32e1c4cb4c5f83be1a74317470d872e0e543864c5d887218f25dac2c5176930262688c088e1b1c340394bdd806200b45ee4c1d806200b401585bf0bda17ac294898b0aaa156c2ae842d1839200604287d71001316e1bb835c96df1964018802b17f21a544c38b6f1335150e018802b106e20fc3f187df12b6229c3d7854308d931661ce8c2098af230c4a888e2973700c401584ff0cca2e6a62ac2e90eca1492629c3f108ad314639987aa989f10b42ad4c4d930e312e27f847098930cfc3be4c47983e2e1a622c70900e5310e4a3822f10831f844204c41928220ea61fcb9111e130f60cd82a5077d30ee4cd86490aad30e61768c3798561e5261ac5cf0f652e1e018802f170d30ce20f862c8e1f1c343874c2b95ea217a5b7cc2b08722dbc4814c0f8b46303c5f34c3195ea2312617c721185b17ec31e4c2b8cb207a410286ab0d42266c4c38997087230a62fd8640984f2f9c4c54c258bf61c8432d863e984708143274c218b961eba60fcc05107130762358986983711343264c19840a2eb260bc7ab182b2e444704c13854a0262608c7db11c9303e46487950fbe255a58fcb1f12b5303660388829817173c2fb8c0989a61eaa5f5c02f005619643558bea980f254442e4c0592a223ca387c70f00e5300e395864497fb07a45ad8bfc98031f6c49f485190a2205e4a4881697ff24fc4a0888497f71a343538bfb13352ff64cd86ab17f707cc4bb4bf98d562e625fbc7af09be1eb25fac085026a1fe440cc94b10312fce375865b169d2fc63b78b930f5d2fbe2a284dd0f552fb639387aa97d708bc4bb4be7806200b45f34be9884201ca5f3c5090a492f9619f831a97c70dc43ca483d8fba20f25f0c76710b625744974bdf8e2601ca5eec5a30a512f6e228855a97b31e545ebc93d17ab25444a74bd39722216a5e8c55f0ef92f3e1a18bca979b08bc59acb3512b52f2e102831c96c700c40168b62979316fc3d74bc7805e00b416282e906122f16587885a978723cc31f8bc18fb223f25d4c5fb17512efe2e287ae977b16fc2aa4b85970a20f25ddc5df0ab52ee60ef82f0976f24ec3b748658fc221925d8cbb111852ed61748bb390ba2ec63ec8baf927a1dba5c0cb930edd21de42d87e310ee2e025d6c33b06392eae3ef88c8975300c4017802b0c4223cc3ec88a108da2e9e2168556974b14945d1c8f71252231a5d0c8c911d6218a5cfc8a1173b25444614b9b8e4211c43d68b91113d2e661a4877c972f2ca44304b958f5a2e4e49d8b9192ba256a5c7cb5312752e3649f894112492e2e2ca8794971310dc31e4b878bf618825c2c92912852e0e49c883297030dac1ad4b7f86b62df63f1887696f725c44b583b9076e02625bcc2c716ef00bc01682e896eb11345b04b6b96d620f25b9c41f091d2dc65b6883e96df11b45b6c7df114d2dae3ee89430ee52da6467894112c12d9e2268652913724e444d4b65885a18f25b1c50b0a492d862ae855696bf1dc4598cb3110b92d7619f831c96b71134349865296b32074424c91d10912d5e163837705c92d56162832703e60ba4320885b16a7257447d4b51881218825a7c5fb0c3d2d36070834b0f4e0bca5a5c55f0aa92d26144825a968f18c431784c70e1601ca5a2c6310c5e131c2114b3b89d62cea5a1c5fd0db21b2a5a0c1ff0d2a194a59fc5fd0dc21b2259ec94d121325744844b3b8552026259cc5fd0da12cde47d8b3592ba20da599c8f31663254449e4b2f81da03ac57e4b2d90da24064948900965703242914b298fba23da593c4090a412c960f9830896472c7c4654b218fb221741734b1f8fc62302588c013039a2c4258ec7f91637017c3e487ec96331c6c31f4b178f8a033458ac7c300252c4e0098b1180be1f0c4a487ea961f25744334b0996121fda586c8cb0fc62c2e49d876a9613252445b4b0791f618f2582c3ad0f592c0e3758b0187021e4a57fc44d0aa52bf60fa81f715f7004c04287c712961fe257cc7f901092bde3c88af58fb6254a579c34102392bc607f855695df1134576c2050ca52bae337876c95d3036c29b4ae783a60bd2572c0e10a6d2b8e196876e95c3198c3b54adf866e28a256ecadd158a2b3432d8ad695bb2b7455f866315852b7632e866f1595) (q (ReplayFast.packedGroup 6 0x29404d8a09035607a40d382470d2e280420383fd09fe1d543a5826f051e1c7c0fd882f106220cc3e287c90f9a1fac3e387fb00be004c04281a101d6048c2e683a5030d06ae30c876b12761f8c46588670ed206fc05480a7014a1f4c07381ab06460ca4126811513ea1a5c07085708357186c30c876b12761f8c43388cb0fa624fc3ed8885121617f40d58827874e0c223fcc1a10fdb2c7404241ab842a26c44b882c5060a06ac13a87d784de0f5a3e9ca090fa6172c2a347d38eca0cb418646cf837e032c50a8619015202943488247049a081419189f90ee624ec3f1895b1432186c48585fd015602a436787d30e321e743af47d38d961b243d587ad160a09a40d4829304b60f9425485cf0b8a213424e87d711651b3e50c861b129e242c2fe860f12e202ac054809b00ca018c51287170f221e4c2d4875f096a09d438c805f0d961eb458287f303520a4c12d87d3109506ae0d582cd05a2073c41387c50f86210c00983e50d92328c36740cb943217f46608a1d0db21c6c32d88f3037e02a4052861d0fda28843b5893b127e1f8c3ed88fb124a18fc3a681e9034e09bc12180cb068e27d23f6c3f90cb618dc3f68a01081228142af8a09087213fc3a5892112ba2c1a3f6c0ab015202940458089136a158c3558247049a12241a18cba81970854461885d136225c405480a501361dac49d893f0fc61f6c43388fb124a18fc31e874b0e9a07a41f184af08ba133c12183230ff21f243e387ed1126004c02f840d0596032c28782e702b6148a3fcc28b1362026c3fc8831113202140fc8441074a03b4663c2c5061533060df8a190bfa3304663877914421dac49d87e311f6256c66689f5038a073439582151262242c4d889710152029404d863f0c7a07a412386a9140210cc21b87ab0f5a0a5c0c280850ff21fec3e487cd0f8e21144568833002607e416583ad0ece096c28c8ccf8da21b2c256849c999b2864663877914421dac49d87e312b60cec4fc8ccb8e562322664c19f074a0f72663c5fd01520294121824d03d21dd4510876b12761f8c47d8cc58e5618fa661c3490499330632e865f144232fe2b78a00997b0dac1ec4cbb8426009422c4cb986660b1c1b582e4996f1fac02f4cb5865227e2659c38106661e54658cbd70edd32be57b893e995b1f644a78c9899570934191876e995319d4653c4090c39329649e876a99470a5412d4ca1927a327e3ec894f16012e965d2861c962b1f1458a4c9d8872151264dc9451756148a64cc3810f29325e2048c958c3a2e8c2904c93810a1cdc3ff88df123d324612a82590b0616040948131093612545894c8f972e187a3d8c3a30f6122ae4a488aa991b0fcc25f8428991706dc18a82f499131e544a687e312b62c12643c2050495081e39e82070c9d321656287470ce22b742268a90981f114c6074c83898a108a640c4c5085131fe32c80370072262433c8c7d8c62266263dcc7b151619e451b4c7b8cbe19845164c798f02171455d4c778896193263ac5610aad319e199876e98c32ccc3b54c5592c2312e600876a914b24a44524c39972a1daa613c9430ed5303e39d864c97d70c845e3c39d0f5d2f0e36b862c975307a432b4b7b83d20c225b7c3ad18412c7e4cf86e1132d261e14783dc91f32e7449e48c9874e1eb2453c1e90c9d20ee20f85368fbf232431187df11f1150e47887210fc6256c3da43c983d20c72000c543134e000441d8659066225dc35086950d561a9c4cb899b130e268c5c388f30fb2248c39084ff0ea60f24633486386021e4241dc32301e6263c3be856d0ade20ec4c5898711861f64471886313561edc4d184ff163e172c1e585f690c70e04607430197222532079c5670ef900064bd8543134e000419188630eea1964073897112d600bc015802901e625fc5f28b5d03d20c044d188a712ee0aec11688390fb2230c4798bc300aa046c0708c26914f1dd45b743018d4e2ea2079c65906020cac4bb86a10d2a2fe44cb899b130e17ec21c8b87188e1902000c98f134e150c191897b10c61dd432c80e7005e00ac000896916f625fc0798be516ba203c0f487c510e60ce410a8ba913460aec1168839107e1f643ef88f3114e2f0c4c389a3006200ac6254bc38cb21a7c3498c6097531dd4073897112d600a43528055023a046c0b2818d03492dee32c80e7065625dc350869517f2265c4cd8ba9130d218e3be85671786263a41dc56d184d150e4d38b7b107625ec017802d0a8615b42b7898b130e2f9c62a8c3911921f644d587df11c61edc43189a305da13fc58f85cb078e17da2a1cc7512fe2f1c41d897b0efa31dc3db89a30cb2039c017802b06360c741ce81e918ce2fac4bb89870a8608ba63ac83b12f600bc01682c505d2216c626c7e312b62ff25e3c83b12f600bc0168345069a1ddc4bf8977058a0ba442d87e312b60e9c5e387ad03d207cc38c864f13352ff62e58c7096f7269c41d897b01ce263c2b38c7516f6262c5fe8c3913552ff65bd898b18aa1f64450803100561edc3be89a30cb22ff46264c55806200bc016885d1186315261cc3810b4630e25bdc031005e00b40158b4b0aae1df421684e90cb22ff44c3846d11421f6442e82e916f60b144bf4bfd97d607a45fe831d12fd2dee5bc898316f60c6a63bc02f005a26ac3df838118d22e5c1764c39805e00b461c4c758ace) (ReplayFast.packedGroup 6 0x19dc247841f14213546070811e9a9f0c043ca4d4d8ede28826a5c3010f55352639086631a8f31543d54d458116021c2c585e49a8717cc3ca8d4197aa238a69fc0a7014a03fc69ec345023934ee38d8d398c0618f269bc0e7174d34d616282e49a5f03246974d33814e0294191832d13f203fc2b0811c98eb03fc63a4d31878e17ca697c3f90a6d34b60e58b4e9a571c843d547db91fe1f6c4b087aa9a53085c3a64d278dae1872692c67b1a3a30443b547e38fc6256c6384d238156029422686930ac61232690c5630ef9347e0f9863e9a3b13fc2f84bc183e61d9c31f8bc11261346e1d38c71061234664b0886b928221aa68bc9611a2b250447f4d1383960b945cb8b509a2325945d585209a1f03fc08e4d0d80ca01842de4d0b865a27e2684c36b06b9341e4668951126134162848439164710242a28b230a4133c605380a519df0c8c08e4c11982224fa5fdcbfb19f5334e0e582ec997f19643438699142a28740f98c61857608c25e2c42d090d23de5cd893a91e71a043b848cb891a28023cbc3f90f2e1e42461c2bb0e991fae28485208fbf2f1418547dd815202941a18c868d9f1c743d542ff819628642fe80c90d9e28943ef8a0505fe159c2b78a09140214242048525118e1f7447b8cef0c450bfe5108a1901961f7c50285fd05fe28242b28a010f8b19d46308b5085ff288450c80cb0fbe14f42b8845b1432032c3ef8a050a120324089860f015602a405289b500c625d43e286590cee197467889f1142a092c0db820503ce27e42e580d5004e111c24483f90a4a230446187e30fb2232c4ad893d0a8e308417f876e8f8b281428485fd136225c404d876b127624f43f187d91196256c46188f319f6149430f8cbf0b4a100c372805f0fd61f1444b85cb0f561514397872b08851f7e06486cf144a15b42b58a21140219d467b876a8d9f17f437086cf140a15b42b58a21140219d468046cf8d9e28842d1879112a61f6c46288f519f6334c50446cf8d9e15bc5048a010b4610243ef8cfa9a07172c2f84cfb8a12148a367c55f0d9e281431185a319f53406630861e99ff1dcc599861e99d319643468ce9142933f6104865299f72e8c2944cf98ede33de49d87e312b633d63c1878113fa2834679c3a3177d33c605480a50cb219dc12689f099df1b6465d4ced92ce222e1ec87e18fc2222a674c43919cb1cac31e485d8e3a048a426c7190247172c3d540cb943217f40df80cb0fb223f442e8a2119d233944f881cb13ea048c17a82f101920da41c78567144a2824370856d0ade281450085090812168c2928c310f31048e2fe81bf19ca27c40e589f500c601844fe8ceb0192159c504856d0ade04345028a010a12102429288c10fc624bc42689f905e20c6c091839899d706fc17a4ce990ba1de45104ce7859a0c2a672c0a9014a090c12681e90cb21a9c34a8a1d1632285257acaf511e9338e19f82f099b313fc3a54cab89fe1d52583c0a9014a0d0c126485d81961f6449e885c90cf19743b5485d837e02a405287c313e21dac32c8caa8f8719dc3b547978b1e14e2065ca191262253c06589f1160e28843e1879706d219dc1918771127e1f6c442893b0fc6219c0e589f50bfa336419e89f906d20c8c0df885d071e1d944fe839f0612085c1eb4797819627c43cb81cb13ea33760df80e105ed3356203861c99a3144c58a4ca3873e0c2a3e1c1bf019627c40e589f50f2e038417a4797960e288466880cb13e219dc0e589f5038607244a7893111e6230c50c8a05197e17f45028509037e1f0c29085230c36032417a82f710ba0da43cb8a248f8717f428489b112e2026c2d185a5144a017c3f587c50f86217465182f108060e3c00989fd05aa1d9a42ec113067a0bdc42e89f899a3032c4f88b07144219dc0e589f50386072447988c3143217f45048cd10646158419e8cd3140a27e437086e30c363354512893f0fb6221466e89b112e2026c2948521016a143400987c30f8a1fac02f81a102ae0e9c1ec4ce18dc2337e2d1879099b7142c66d4cdd8b22336e3c08a0c99b3289466bc6e10f253356191877299a715942b08a0119522812668c0cb13e22c1c5108677039627d40e181c911e6230c0df8a19136225c404d85650ac228045028409197e0bd40648ccd8a5214942d28cc18a1a143c5894cbf8bfa1b8c205861c960f032c4f881cb13ea23cc46181bf143217f45838779198228242b18a010cf232fa660cca3140a15a45008679143217f465fc61d0dc21b645128cbb8f6e2872651c5090a4a2c7606482f4960f32fc204856d140921761c789fd109b0b343b341238112021c1c783be819706fc05480a5019628540918a210d2a1de412646cf8ac6157c50084091409048e0658a1511e606fc50c80a9014a048c367824703d208141268a190c1e23cc36787d3143a0c8c4fc80ab01520194031876f12761f8c433895b074e0c243d682cd0e3227f43af87830e2d20ce38c864c90430e9c18747d38bfa1b64337861c8d9f17f432c86910c3a1b6450e4123819628540df8a19015202943678a1d024627e410287cd8682090a30cc39d0641048e1fc8a1502461f3430c8a008f8f252c3e347cd8156029434b844d0911186630c876b127e1f6c492861b0f9313fc0d5c71d0e95048e30c876b127e1f6c492893b0fc6208430d8a15042a06fc4d889710152))) (q (ReplayFast.packedGroup 6 0xb9442fc94110bd242e4a8890a9cf3250449f876e9cef107431a494f8ede253c49e47f78fee021269cc4391a7139d62d483890f2939ce14d8299061139c61da8e6f8ba21eba3f9c05f11be1fca736c5d30a221512735c7610c3939a636d87929ccf165454b4e3f9c7e1d2a732c6cf060235d2731c5fb15311f1e3e380129cc310b43d585bf0ab5397e06482e69cbb22e4449c94b1125396e36c8a9c9c8b1bac7224e598e32395e216864c9cab35643a64e5380a615bc08e4e518b2a1e424a7c951129e1e4a6a3c5cb1a8d07d60fa86070c7d393e2e28e4d8e561eaa584c50116120212725c5c51a8d39262df85529c8f06742fb4e4586d21e4a6abc74b11f7355c47d4e438a222a5a720c74d1c7f1e4c71ecbd5124538ee20e862c9c731b5c3aa4c458e16311244bc949112d38de102831891ff250447f863e9c6b19cc4614e33859a0eb41ae4e3184120c821dec19703362d2a1ddc3bd01260eea717c66908721dac47b854a9bcb254c47285a91bca1e52716cd5b160938ae3b18ddd0f59377e6ef88fe9c53115427084eb0ebd389e1dc8b3a9c4b16e42db80729c430d1407f8e21023a388e23e85569c4305940d2818f0aa9387e0cd83be9c3b13fc38d86650db61d2a70dc65d0eda2e3c3204e1986e229ea5a2cb45007218c264bc5fb192d385e1958e15859a0e7c1844c958a163252498c9310ecd384e0ea862e982701246094e11806a00e429b4b278a162c9a707c6990c69383616382c514b1382e2af85349c13065c2ad4e078bf617f456447f792921fda251c3f30945381655d8569150d311e31e8c470c39357601a816b0e1d341e3b38d070a891c364cc870d1499343601a80390a7133a66e688cb0f792e8e04280ef0ffa247440a4b9f858e0b9257bc52117461882467c65b081211a45cf852091973734686856d15ee28742c78db51a8a232c6868ce90d32285429e8e03140210e451280ab0152029c05285cb1aba1d7c38c812312c218b44a0852f119e152c07381169abb1b5c37f8a190e56218c0914ce98a7a380c5008a25142a02ac054808900c6022c0328a110bf61e1450c87170e8a1b843af8d5d19d1380e3528dc09bff1b843c84af79b6a232c50a8dff15ed37de0f486409baf0aec3aa4af7944a36d42c78af71bae23f257bc8cb142a351457b8a01087234346da8df70a7a380c31e86031ba92bde2c78d45119628545128d0d1bee14f47018da9142217ec3758e051ae60fe447ac61d15ee23d2702ca250dd6232c50a85fb0b1e35146868df70a7a380c6ae863c9c07285432c86651b8228026b9c0ab014a10b421c8d729c03196c30e4dff8e3637526d4c5691b5123164a088c50a4137e63758df89bfb30c42904dfb928223126fcc4090a4237d657b88c49b5b254c3c848cb91961e146da47d98e961f6449148cb9a8a36d42c78a191196196434386950d1a1a4c50889f1143a28042fe86d91b5a16cc5028509192d36b636c85fd144a19642c7879112a6250447a861d0c3e10240e5895b9b762812465cdad143235146da806100ca163c4658a250b7a256c4af8951129e32646dd495b9bea3082465cd451b6a02ac052858f0b66281428487b7143a1c742e587ab12c2256c4a0895d119e23842a28d1d085a232a6d6cdad1bef0184032856d0b7937d61d18df29bd3250447a4dad8f6e35146da85b3140a1dd42848a190112022c50e87430b961c746d6864c9a8b36d43c08d449bbb37744b14d459a8a37a45108a0900c201942af85bc9bd70e9c6f74d458b1e36d45128deb13f23514504855501ce37d44fa878913fa0eb46f74df59a1a37a46b78a209be71e244fe4df185760f726f7c2c519320c946f04deb941237a4510806100ca37ac2de4ded8d321df26f5c55f1a7d35766ae8790914725044514de99b9a35526f3c55d15fd37960a985f29bc7180c3958d1e9bc3254c435830a90e322344384ddf928225843d64ddd920218f26edc0ff13f137662fd86eb194d375e4a8894f1aea37563c28a189ba710242944dd1873a1eb26e7c3a713f137363c08db49b971c6c50c4dc983960ba26e3c4391b8b151431e8dc3920223426e0c0ab014a26d4045848d091e104422c4dbf97261eaa6d2cda50f5d36f632d8c2f1a2e1eba6ddcd6f13e936e6375879112a6250449f866f0ed536ae3c88dab12a536de05580a90dae1b843af8739143136d603080650f3e16ea6d3c6590cd2369a6d9c7190f5936c61ce83189b5f1a1c3274dad8f5610b46354dab9282233c2a24da98d3e2dca6d3cb73140136965c9876c9b471d1c3e04b73815602945b94da192c61d4c493c929124d367e27f846891f31dac47c85209b3b1a246194d9b887234746b085449b33077c6cbc68b0c6136561d187ac9b271b646c64d918e4210e46c7cc6b0f5536362fe861e9b171d8c1844d8986162cbc18447fb8ff602126c3ccaf0ed536166ba8d8397ae1daa6c0c6850c5935fe07381149afb118c2f84d7b8efe28626bcc69d13e135de60a85f291d323ac4744d758db61e426b9c487140135c659e86ca8fb31f644a787909adf029c052834b0ada35426b6cc3705c935ae2c787949ad30ddc3ca4d6781ce151a6b2c3690f29358e32c876a9ac32e6c4704d5f9a2e190a6aecb53129921963ca81cb12b221941724d5b8e9635664ad8d5792ba24826aac7690f79354e05580a50cb2) (q (ReplayFast.packedGroup 6 0xb92782c5190a2e04bc57d4f0385761d4a780cad109fe2a32767c50912c225946fd8c3b1d9e208a77fcc570a413bf647485f09df71c8460b8d1c9df3083401281b716893bde5b487aa9deb1a643174ef385760cc41eb4ef185ce0d741ec8149016205cc777c13501a6201c40d4eed8c061cac45a8eeb92be1eaa774c4eb08a93b9e343864c9dcb0aec6554ee390862c54304825c9dc3037c29d44e189c21412158c2b10ea53b7e30f8af90dc62c6a76ec3b1075e1fb276dc0d30f9e202276cc13116253b5e40387ee9dab13fc2374ed38146027c2fb4ec3911e160c76185809da32a9c2e08ab2941b283400f801b003a236a767c8e90a8a225c2f84ecd881e004c44a489787d6133c2918521019a117425788969d970b1c45a4ec997ce14242c8858109aa3ae2763cead02653b0e2a285471d8605ec45a813305923b163e5881a9d8717ec3008eba912f103c4488897162a181c2214ec190261fea75fc9ed1d7b22d44af4eb98c0217fc2fd80430a4233ec20480cd1d713aee02184d51d73110c009889c9d6f168475ac40b0a413ace2fd88b49d632a5c2e08a949d5f0e8c4b78bd30f5d3ab640c8af89d572be440280d0915b2be4456849e9d5314442a34c0b8be6302c2d087ec9d4f0cdc1998a269d4b3a94197833514813a965138329145125be1b5896e9d4717142e58aa49d430b341844e9f8b2a2aea271c4e309d2123274ec4fd09ee1fb25ebcbd719ad3a6e53386e114c53a6604580870bc90a8e15182a703793a5e347864c80d701ac03385bb1a193a5602580470aad33163018cc4985f30bc749c3a30f5d3a464f68a690d9e299a747c71b0d913a367038e8b8dc21872710c37119ad30be6388a5896c317f430e49dd93ba2b443708ac293db0eb43d749e98126179a2f1c037006a0bd22f0c5e3012a17824f2c091011a179a4f0c6730cfa2b1202ac0a500a9277636d86eb1581276629b816d0a612756082831a936b00844da49d180de05024e6c04b0092195a13ec1b904f9272633e876c938b0d1452049c183962d5a4dec65b146d26e61a28a62936b036c4d9c2f505e60a040f249ad8ad22656349877c92df0b1c19881cb05c925ae2b5877d01fe38845b0811b08ee14da4aec39f06560f5a4a8c56912971a7c3be427d84fa078a4a4c1c9169d250632d8c2e804f26940134939932224e249bc98d126d24d64c08934926726b44994931935224c2497c9a1125d24764c4891c922725f448948ef933a23ba476c99911d923ae4bc88ea91bf261446f48db932a236a04cc9750131235e4ba88d691ab25cc46a40458066011201dc96d007521fe014887e80ab00cc02a4051813a0142027c09d009d014601e8050809f00f4027409992de026200fc01f0131007600e80988037006c04c402793ca009a49cc9d1004d24de4e68026926b2704013493393da009a498c9e9004d24be4f08026923b27240134913937a009a477c9dd004d23b64ec802691d726e401348df938a009a46dc9d5004d235e4da802691ab26cc013408f811e009a046c08d004d012e0258026809301240134045808a009a01dc03b004d21fe4b58026812302440134047808e009a02fc87f00bd004e43f801290eb21fc43a480d90fe2032042c8df01091f4646f87d0917b237c45e480b91be202a3f8c91d0fe11f5648e87d48f9f24743e748bb923a22ea458c91d1161215e48e88568c1b24e430647cb92721f2a415c9391055204e49c8812900f24e440347e992721fa2469c94b122522b64a588ac908b252c4224829929620a2402c94b1009210e4a48842905f2524417480f9292203a411c94110450fbe4a083ee916b254449844bb92a212ea0aec95102b9223e4a888d690f3254443c481f92ba207a446c95d11a909ee446827a830f22340c3487d911a21f23fac8eb0fe9213e47588da904b23ac4694767926e1d9a411c9330ecd207e49787668fff24d43b3460d91da18323fec8ef0c1912ee45a84ba87df223c1f7427b909e09ea0c3c825030d1fd6411818682bb207c0ae40858ffe02123f8c7fd0109017e3fa805e8fdf1fbc02f47d58fe2017a009c7d500251f463e880128f9f1f3c00947cb8f96004a689c6791a25311e2fd8c46992f197c64b4cbf865632fa597c03f165d2bf60208afc9c53012c7144dd98cca376270dc5fb1c351c36383870c9c0715a47014c038c06300a713c04b1c4d394e1a68e529a5b198469640f1807e03c215ec0a10579034e01680d2839f00bc0e741d1805e0742077c03f01dd07ee02081fa83f301040fc444180861102221c0430885103e018840e881b00c4206405180560142027c02b009d1406051850081a300b40684d3f8ace34fa629c04b18a5320e01c8c828fbb1a543ee4c818072320222cc04b08b11156025845488af012c22b44278072109a02ac04500a9141605585048a0f02ac28340e5806a0392160c0a905812d261338b489677012c59d421180920842106c049041904260238108884700e421142c381520b0a0d2c0a70349084e0248212841f01241074429807210a2212c039084910ae01c842a83cf00dc0f341e5806e07920f1c03703c5128e25f84a2991b00e46464e898d421df2743cd590f593a1622e874a9d0719d46254e818ca607a473fc3091a321eb249fc961128224fc4334929982a17da487c929121d39f6029811e9cf7) (ReplayFast.packedGroup 6 0xf5c1ec835b06ba0abc15a85ed1092279c57c8819026a3e645d08f96909315cc7608f11026a24f44a1881d180e229448088490fe22e7c0218009007a01044e7822504ba11bc66289c71eee276a598c3350ede2cc47aa4bb3866a2eca7eec3790f2609b41ad42b18e520ac27edc3b1075e2be227ac4f5086a11ba7ecc6f712913f5e1668ca29fab0d6c1af82d502693f4e2b58faa9fa33e6c2b38a41059a2ef27e7c9f50036007c00e89129ccf168c7334fcd82d2047a7e5c6590c5d3f262ca85c51ad23f1e18087ae935f127c459805f135e004a7e2c17b016e04d27e0c5fb0cc218827dac01d11d52dfe05880d29643007449849c19f6a29aa3efcf4f058e0ddc6b487930b4e2dfc3ef87af12c2257c4b2885f10f223a45bb82e706ba02c47698ed68fbf35a42c78769058e0ddc2e58fc10fbe27044fb8a070abe382c5de80c916411f7e0008b770fbe25fa4e0c5d106ee1e4c5bf8d690b4e3d3c16389c10faa001c01f89bf103a0c2c09a88691f8721e41ae4fc18b9616fc7e08fc31e3e281a7e1c5cb0b7e3d3c4e08f1f139d3d3e16383771e9d3f0678f898e9e9f39d44a9894d10be2df47a74f379406262c2b982c706ee3f043d7896112be217c4358bd510f20c2c6b4835d02f6169c79b4fc19396280c4c58573058e172c4e08a9517aa3efe2b38bbc9383173c2e882c706ee35a43c985a716fe2c6c3f98af9122e27043d6896112be217c43c8f3706b9270616383770e620a54394835b0df221ec42f89c096ff0b1c5bf4ed79dae034a789c5a71e253ef62a58545017603ba7ddc5bf0b963c7c5184fb9815e14542a34fb78e562b327dac5bf0b963c7c5574fb38192382a7d8c6bf04b93ebe52e8f9b15293eb607f811a9f57107c2984fa9973e3c247d3c1c116253e9628a80b70a8d3e8e20c85309e6f0b1c78482e70faa02c440e813497672ecc79b4fa182ee17ca02ec2c712a6253442f882316fa0d741ad81b50d8a097402e81c7026a03341754b7f9e1209b45bf885a9f3f1b1412e4f9d819e0baa7cdc5671e393e661638f5505ce033409a4f978a1e03342914f9592021ffa5f7c5d917dd3e4e26e85449f2317646358c509ed7173c7b54f858fee3e1457c4f8f94a61c845274f8d94a21c745294f8b885a11a27c4c68f18353e1e2048f7f11f1339e2b2855501ce03fc6738a409f0b32dc1ff87c69f0718042ff87c69f03172c42b4f7f8a1a143c3e342618bde11c20ddc1bb04c13df642d8c07172230843d78ab10b7e159c2aa8bbd01fe29b25dec86912be0c2c3d780e717790dce1b98cb89ef7033c0668cb70fde2c547bcc7e903da01441174f7781fe3dd62b2844d0aad3dce10484531ea13dc620485249edf027405082328ffb102433c85210ec22d421f3c28f053208aa1b9c76f12762e443d785cf0ba21eb449e8c071eaa21e45ce81c1005e0b1c7b78879173a071c0e081cb005e0b1c2d08f3906e61fcc57c88b50e621cd414a87fd07ce0d6c17185249edf3b047b7850d0a420f9c45a4f6f8f9e1f2c40e87fb026a0a541b14f6d8fee2be465b8f39081614a2760c50f019a326a1ffc50d07fe148227cc2c713ce287c27c885b161e2df4185851f016e0d7227cc2c71eaa0b9c06689e7143e147c27c88688a3f0c2c7398ec101e113e643c835d17ea0d6a113c1cb1bf6228c600876f13ce287c5628aaf01fe156c2aa842d0aca2a44113852107f218ca113c02f06e6147c27c846b044e11a27b5cc090be13da64b0885f1e123d541638b7712ce1f844af887918020e8c1b584bb07ae0d741ad8b9f05ce0abc11281a9019a1dac09a89e71ecf206c40e87cb10923d6412e4f6593f23d8e69f8a089ec311742fb4f5f881218925acc13516b209727aecac30e3a2b027adc5fd15553b8e2d0851d196e3b8c4114f598a1a18244114f57981a0b9a249c3a309261eba42bc5090a8d12ee1b5819f07b1124e4b0885f1eaa259c3f0895f10f20b1c1d1836b1d5a0f5c1ae835b173e0b9c04180b1035204d440d881d10561f2c42b87d503a2100c15e85a109261bb427e84ba9eab0b1c1ba8f53819e0b9a756c9670fc2257c43c896110be0b1c1d1836b06ba0d6c17383d7016204d41448eac9ea3007c00d80489e9f0b9c0a5835c9e9b1b2c25686d09e1b18c431681b71e193d2e40c884504ba0d8405881349e931a143174f47927a251c60388790fc205227a2c6ed09fa1d2a76fc5fd0e623b7a0a4c2c707460dac0a44b5f839619dc5af8b9e9e87072c3124ef192ce1f844af887912c2217c16383a306d63bc25fac29517e90526173835d07ae0f640588149055e034c40387fa9e8302c47774f3f9e760d7264dcc9b0edd3ad62cc8eb49e7b1ce43264f3b90fa259a79cc5a50b422c6a79bc3351e130b1c78448c585d20fb63b0851f0c410dce0e081c719810ab620488c484f70fb44af888f12ce3244305849509321af43e38b15196e2be41b981c7055a09ea79ac6870c613cce286850f16293cc62d08f129e5f16fc0738b4a9e5b14643e54da587460cdc6d246fb8df6017c48c4f2b84ba21244044f299426276c3f64f2783963c82792c68115113c8e22e85f09e43301460386211a5e0ba278fc5611e3b03fc2aa4f1b8c123c6628b88b49e2f07c40f68afa9e2b164c789c4f90be13c4619a876e9e1f18c43168f0d8506078a785c0ff06353c261b98f07838e)))) (q (q (ReplayFast.packedGroup 6 0x3fc7bb894b0aae28dc51a842d1b79202e61d885f06d60b1c28485451f4a215c41183eb02f606d43e387cb1022206c07783251f311ee60a48a3f101617143dc480b8a3605240418a3f07461edc51d89b712ee0b1c3d7896112be259442f8c3b11d215b43c08a331d5a28a41a2880b00aa28b427f8ff114623c7c78580ff0aae0ef47f64ead858e0dac1d1887906ba04c4094835b064a346c5cf82e7052206bc1348fea901715b44f88345132a252c4b58a37146a28c42fd85111169052604182c702923d2c4f58a2315461efc1d1836b06623b8c2e285d10b9e172c5588f7d1016159c7aa8a6d1d5a2c145de887909f13b8e19883a306d626ac51189eb058e3abc3d78ac712c2257c4b3869910be21ac43c87e11e123d545cf82e706ba0d6c1eb81c101620abc10b8ee31d423b3c5368ab1068a03ca7b4c5090a893d9e3498c1a9e970b1c3db8f671ed20e8c1b5833105760f5c44288831102217c43c8b9105ce2e7c784835d0f5e1eb45fb814b038205fc2e287290e3a274c5058f4b15f13da61638a9f1572278c4d18a1b1ed21714285859107460dac4af8879111e0d6c6488fe58efe2b427b3c5731fca25844af896710f21f847f98f669fdf226422049958ade265269ec0ff0ace34f27b3c85f058e2a7c4f189a307460dac19884bb07ae0b9c5cf835d06b63c2415780b103823d9c7cc4fe58ae60b1c7f28e930ba20e8c1b5833105761eb41eb87290e3a2214441885f10f23c241738b9f06ba0d6c058814b03822d627f2c573058e2a7c4f18a1b07460dac19887af18421eb45fb85bf155a3e6c2b38a69177a301c43c8f5509f12bfe2b18afe82930b1c28d81491fca27ac4d58abd0b8a0e8c1b583310f5e25844af896710be21e43f08fee9fe314442a385f701ce31927f2c51b01061edc7f2896112be259c42f87e11fe23fce1d18ef386d63bca7f8c879058e2ae44f189a307460dac1988fef87b20f5c1738b9f06ba0d6c78481a1055e02c40e08feb81a6200c4218b151e3609727f2c0830f6e0b1c7b483a306d60cc415d87af07ae16fc2e28ea3110a2d2c4358f1f01ce0c2c5304f6999e62ae20a4c0830a3615cc1d187811fd2288c4f5851b058e1ebc6108bf70b7e1744558855f1696039c78f8a6d064e0c2c5de8f7d161e21e44408148901716fc2e5880a9e5715a47d5480b9f362ac2041c08306e71e343de427b8dfe18b2113c7c71fb5020e113880b147a0cc4041822710162a8450f89e7134e2b6c51e895f111e258442f82c71eaa3cac1b98abb0a16164445a85810b0604c4097827b0efe2b4a795c2270106202c51e8aa10ae63da2608cfc506b9202e60889608107089c28d80830b8a202c7f54083844e3f944058a3d15b62aec7f78acd0662287c4f3851b12ce1f844af887912c2345442f82c71e120e8c1b584bb02920d741ad83d7173e0b9c041812902620704112821701a633147954fef947a258442f87c106d60cc47578b9f158a06fc7f1c6850e0e18ba7efc5971fbd216656985fd1589202e11389611802202c7888a3e9017089c4b08c011fca146c7f18a3310b2202a7f6c4e90bc921667f6876a9017259c3f0895f10f2258442f82c71d4e0e8c1b58cb906ba0d6c1eb82e704de04a40988289057a034c40588589fdb25e44f886590cf619bc5168a350ad6107c318862d05061e8c3888ee100e53f8e7f182269fcb15cc28d82271fca3fae51e8fe986623bc27f3c4ff1a3a05542fb4fe592c230046334fe392c230047884fe189f61b743a54fdf8252160a113c2271d253b563978fde966317dc25885f2923f082c32b4227844e31e456d47b98f0228ca362c043007a3b544e342278b96173c2e885bf044e0b1c59889eb144628fc3dc8ab1066a3c443a38f1f127a24ec5368879161e0eb45828e730a3e0c2c1848085017602dc0f9891f116a0d8c36287369663173c2e885c50a361e044e98a0b166228ca7efc1cb0cee3b7a7c2c68918352fd630085ff09722c4a27cc2c705ce0d741ad80cd02fe2fd2113c2271d260dce2e289d3141628cc54b8abb07460dca113c2271d2613e43c08a3e98233004753876e8bdb12e458d44f98b9e174460885eb0ae617b427c80a1143e27dc19a8f11075a251c3f083dc976710b423744f98b96173c2e884f90b9e0b1c19a8bb31e2224f449d8c07161e2de479c8f85075a26fc7ed45ed8bd2172c2df88491e2217b44a1809d140e229407f85550ab6159421689ff0d0211ba2f6c5a10b4a17442b982c7066a2ecc788893d180e21e45bc8cb7102e0e8c1b98007026a3422113c2271d260b1c2e885cf0b9617b44f789b7147a28bc5148ea50ede0eb45828ec112762c3c28f45ed8b9e174460885ed0b96173c2e885731fbe13e653583ad064e2c141b584f89fbf0b1c788893b161e0e8c7c2c373007e010418889be86e70cd4788893d180e0dca7a3c1c105d1089e1138a3d145e3a4c4db897713de0b1c2e885cf07461eb4753836b1d821dbc49e8b9d180e21e465c8f5506b606a413482951f09089e74985d10b9e089c608ca0313962a84598c3351e8e1dba113c3a3044e17b6051809f143e17e46088f10844f17b442f822706623d52113c5ed18023c4456d885f0b9616fc163836b066225bc3e08b9f05ce2b140df8707044d17b62f68b3110931e0456d45ed910a21ec2e585cf0ba215cc163836b0662) (q (ReplayFast.packedGroup 6 0x31425afc33516bd413e39c864ea09b155c2748c52a0970fe4298504988423602823c0a3013a11c44ff50458baa1eaa821c50b0b0509a60d4826904b9363e39384351b1d41063378a34a07f06b40e8503d8cf61daa81dc8f70edd3f2e0df8fcaa0731bac3aa503792c230ec42b5035929a22342c0487d90fa2562819c1310252034a818cbab0ecd40be2fe8822a05b1424517502b88ea0fc421250298ce6364a813cf83103d409668a8c3b2025364e0e58d92a0471eac367872115911f4e3e99021987e1b3a80fc3f90192149280ecb290ffd406e01e804113ae40660e5822ea02f028c0508752a02b0ebc5efc7290f591c463888bdea01f3dbc0e58a0ea01737a430f46c786c61b1c2c450038e0a00dc01c86329fff010c01f85489ffb180c45a4fd180be22fa7cec5890b0204c4094859916250dd616383751f392c5e58b8cb69e13102c3768f428bdf1b6430e412b92de2aca092c35100ba289c092812b1e120e8c2f785bf0b8a172c5258a491ffa3ffc5f18bd51f363f427ffc58f0b46291c2af8e0b169614c42a980c101fa037c0858141201a16342728c529ffb0e8c80185630f5a154c2268ffe9fa33f441958a408bdf0e8c1b88a270f5e25844af89671bd221ac4518d1517aa1f845f187930b1e168c2ca86d7148e292c8018a450ada14c429a83f901ae037c805900f0bde4034527877d0d323ff452650138872404631e87610a89403e4fa897d0cb219e4526862f0832108448981d700e5402e2c7856d0a620fe452283a3144e1c6480585ef201a3ffe527872b1ffd4036346877c8bdf0c8c4e283d907ae3a842f7821d08e1402e5228a270cb219e43368a4d149e18b4773864f0c5e10840db81e304fe13843af500392be2f545f185951496168c523858f06e23cac5268cd71fff1e145284ffd8bf63f0431f821704320f5a784c1251d3b1e343df4dbd86f234a465b85a70de21e42694c5a906f61e52673c8e51bca3c4c65b437986f225ae37987928feb30943758d29169d04ae1b9812580ba295c67387b714a63ff451382bb07461ebc4b189271ffe400c1958a4106460e8c15d87af12ce1f844b1892712be21e44b08d151bd225944f989bb12f629142b7899501063c245278a4d0e4240146de85fb1e8a309471a8753043207c437784f71f820f8c0958a47024a067c1ed836f196e3ccc58a82d51045049627b81f11d3a3c5c1b7812505aa0d72095ca4513e626ec4fa897b0a3625ac2068a4911221fdc58a819f025603a43fa4fff87461ebc4b18927144e0aec7ff90038cfe13fc8018752a0131a1c3174fff87461ebc4b387e1144e0aec1ee819f07ae0db41b78963124e258461d8c4113e626ec4bd8a4520063ffc52390090ea613f474e8b1b0fce014411881ef03e227144ca8a4ea01319643338a4f132a27141668d1b03d2194c5ad842d1ed229227ffca45057627cc4dd897b1ffe1d4c27e8e9d16361f9c028823103de07c44e289ad149d3ffe15d89f3137625ec3338673149e29344d68d9d138a1b5c1668d1b0ea207bc74e4ce780ba295c5138a551ffe017452a8ea700ba291452a876f12762c3c5c883a30f5e30842df8ce71491401e377874ca00b181c0f6863ea0071c743bf8a50a0030fcc25f84249fff1a046d28ffd8f0217145254ffb8d321efa7fccb1b033e0abc57c4ff78d3e107c3184ff58fd21fba7f4c3f91f77142c2904fb188623faa7ccc1a102b217ca7a7c55d0a613d2e05780f09e6f158429a4ef18b6614d24a5c1b51f61052642f82e6810715bc4a5405d81060b1c0a4837700ba27bc4db8ef1145e168c6b48953129a217c5be8b9107463f241ae835b0f5e30845fb87ad02fe0a542df8a3115f220647cc83251f3628a2778c05d02920ddc04182c707463f247a58a3b1de21ebc61085bf14622d2c0738fbb14520c941858def161e17ac44083d89de328cc28d837712be3bc45ea83230ada1df434c8a3519ae3cda7a5cfc914663d2c3d6871d1e6d3d2e519837712be2f543c986db1e6f1e1451c47df89fe28b202ec14906ee020c16387df07463f2479b85a31ad2254c4a6895910d62df45c887e106ba1ebc6108bf70f5a05fc2df8f4b00ba02844ae8fe89e6f3f2454b83311de23d3c3d78c211e6e16fc7d74f4b807e01044e783111f3626fa02ec2c7129a2df41ad829506ba254c42f8f4b010a1fc457c884b103a01742878f7f026a07047ce4ff18c5e18cc34f84229fdb30ac6b44fe993ee3e6c5034f4198560b9a3efc14906ee020c163851b1fd217142e883a306623d3c3ef8953129a217c5be82e71e820d726eec733086e37746284fe98a360e8c7e48fe90f5d3fae28985449efb2f545de4f4b805a00bc1754f098cb21df2756cc3b0a9935066b48d410be125de2ca8d689017028c74e47b98a962e6c44f44938d0e1df20a4c083058e052451f89ef136e0e8c1b587b9145e124c2df85c50b9e172c51885671f36155451480e7064a2ef41858c0710f221c47aa84f912ce1eb2249c36b07461edc51d89b712ee27bc16387af12be21e4447835b092628cc285859119221dfc51c449387461ebc163836b12be21e41ad835d12c226dc4bb89ef0ae6202c51884930ace0c8c1928a291f3603fc75685df00aa046c08e8ee382ca0692249c2c706d60e8c3d7895f10f20d6c4b387e112c2217c5cf84bb04d2124a756c56f068a) (ReplayFast.packedGroup 6 0x7cc4ce8631133210240e5864f0e321ecc4b089671bd237ec42f87e1216e3c1c5fa50f190de21ac4128961193a15143d9899d085a1c6432a50ef869e26444c083a7058a0c940f4830921db21ac875c96117f943a6498876f1f8f313449d406b8032005c00a87830f1224cc03588db1f8e26327fac2bb09fe1d4a783c37d1e0d1f5e1be87d705c937be1018654869f260400c8017002a0d3c2b389311c2226341928def0edd0d3e1a780fd00ce00d4019811720f61552739c5610a6d0d3e00c8017002a0d3c70889369bdf24ec5c88981074e14f41928e710f5a2fdc7398dee9d83168c64c4e7393020c9449d8b0f058a39cc49e8c07074e25cc4b680290a3e2be40668f3906fa0b9a1a7c981074e0b14192897312da006400b8029002a0d3c2b38def12621dbc49d894717222c3c3f08e710f5e1eb45fb85eb1ce60f6457c837d1e710d3e00a801700320d3c4998981074e019c0d282c5064a00d4019811701ce0c2c43589610f5e17143c088da9bdf14f4162897312da006400b80150ace24c43b78ec112762e445878e710f5a2fdc28f434f93020e9c03381a5070234343ca8def12b21f841a74f879fea013a708c5611c2120a641581d0869f260419283d9033e0f5c29e82c505ae25b401a80330032005c014801501ce045c08a85670aca15841a789311312263410a876f1d8224f449d80f1180e2c3c40882e5061220a413781a721be3e1c0e850e790e2251c57150e587020e9c162832512c2259c871c85f10d61f841728309042e43827e3c59b0ba63f1c64c50e187020f5a1d2c2c5064a0e94076830a9f4f071c7d34f5386fe3d4a86fc2ab03d200cc01b8659043e091c4bc50dd8ede2ffc1ec50db8bb210d42a24cbd864a0e7c65e50d98e3a1eb25fac97312da00a43f5862517ea188286bc18b0211435634a877ca1a7100c3e550d1970231c2867c3a7130143361d3830aa1970b9c42f89531931432638e8b42a18f1cbc3fb50c5807200dc32c8630876b1f940284183876a0c2c0c187ae92d702c40994387870e25aa861c8f70a91430601c80370d3a18d2855c039006a42aa7d0c5cd1f4142fe076854698fb196401c80370cde31f285ec76d103e24ea85dc369129d2f062f1897c89771c6c3018bc087430e8425d4e6f876239ba61ac727186942e61ee815307ad12c625784b10fd542de85b83d902aa054467d50b782b6055c67d50b58e4e173c3d550b38e321eca6c7c5d91b1d42c61b88792a15f170468e4caf995e1dba841c039006e420a856c3b31ce61eb2686c019002e00542c785a31a1a24da855c5b30a71184e5ea86130f213e2639c8f888c272e7445a86130a4142a63b78930a14f11344ce4cff8cee072c67f50a581ce428e0ce8114a143193484fc6530e7a083284ec11f023603f40d25093839625cc4b680291e12424c5a8509b8bfe180458a509980d200cc01b8249049a0a741614e4187020aec3908e409f5b00d40198faca12f168c6b450958ec21492849c5ff0c022c4a848c38105cd423e4a9879292bb0aec4ae508d887234ea845c11f0236062c0d24d9b8a12366a844cc151a392bde20481cb15ed421e355877c97432e8429050858816100c58950838dae1bac3198998a103207c4a64ec98b9614244b680290b222ff4767896112be37ec61d8823111e3b242a2507f833a17ca83ec6031b8941ee0c781a4a0f3172c61750778dee0e0c3cd4d8d839a363283ac34b20e70384179507186d20bda837c5491b87370c320506d8d4a123a835c43d087e2bea834c395072e01ca833c0c90a6941961f88458a0c71d2c5c6876c85230a440d7825aa0c3077c317505f857619f43a9505d87020cc40e58db09bc30e9c1628de11601416e33985fd0e3a187482cce351d0b30144914db19bd2217c30f8b118ec60b92449c7b11ab238d2254c4a908191fd680e861c8bd3180429fc2c9104513ee0e28b10860707a46d842db870e1bdc3c942758c020b2445a42718dd617ec32d87210fea1eb4138863d11fa34545ea89250f260f143a642718e421fd43d69059073a1eac32d85fb0dd6010c13884db0bd224944918de91a2a30045ea8b4f0c3a2e1c61287910f260f8c0f484b502b609d427d83031132110429f82da860712d40f481a718020e7444987c7081a143c16dc76b1046287c18182db13ee27cc6ecc33f063113ee02184fa8bd31c843fa87ab09b609c402187ad20b2061432d85fb0dd6405c3a58801113a376430e8b2912aa17a43c84dd989b60f8c2e584408feb1c8432d85fb0dd625844af89631bd234545ea8927169e18745c38c250fea1e443c9901704ea069c25a815b0fe620b458081ce84e31c8432d85fb0dd609c43d5896112c637a44938e850c3909c621c842d0e42196c2df8271202e281c4928de918023764501876b143e415e2af855284e31c8432d86eb20ae1d341388b8711e22ca45c889550f5a0f143c9505780861c8432d85fb0dd6249449189211bd22f545c88b4f0c3a2e1c3c887930f5a09d4203815b20b213ee58d905684e3010c390865b0bf61bac3a5874d09f6117430e88f116522e444aa87ad0f221e4c82c905702b609c458d50598e42196c3758297051a309447d874ca0af136c0c28af8a0ab08141a1824897d314d429b816f17d12c663018b18a0a719dc3b65051803a007c0234227886210d411345d58baa))) (q (ReplayFast.packedGroup 6 0x8760358035006e073e19d82f48023006400a8017043a23bc01a80370ede24f44a1893b121624040e7836905ee244c1c0837d06fe0dac49990031342180c137802718fa1c6c008863e84df1c1c86040118032005400b88ef1342180c5c88973005218f4148826f002206c40d786cb1e9a1b4440f86d7196e135486088ab004e12742bd902284df085403582fb04de20c40fc4291852e1eb2137c9730052211458d82911e99073e01c8037039e098636b8632848f0a5c12341a78362069c172424785160f5a0e7c76f128624044938019002a005c10e88ef00d600cc01b81cf004e31f44a789332006268438d86030e9a18fc15581e90f99087601c80371b2d073e00c8017002a4304383824680d725d401a8019002e005401b806b12fa2fd47e3893121d226940e7899905ee0da410e897921821b5c3868247929e24ca10ec019002a005c12388ef00d625f401a8037039e266417b8369219e26047e3893117ea25cc4b68029218a1dcc4a1893b128e240458787e107ae0f6415a82af03e60c243b1830f0c8218fc0ba90f7043a13740aa84b90fd9091e0e7899921d2269401c8037042f1a1431841cf8032005c00a8fc7126243a44d290cf17ea01ac4be8033006e1dbc4a387e121e60f5c15581cf123a085c35483470499085e5fa90cf0032005c00a8fc712621dbc4a387e121e60f640e7891d04de26441eb821704e62514474897312da00a447582af0342067c12387fb0fde172425984b90be1091e00c8017002a3f1c498898117ea1dbc49e8b9d12762c3c86789470fc243cc1ec8217039e2474130826f132223ac123898d0342142433b8943107a01ac4b680290fd2201c02880d10a4a186c201822f03d61f2a137c5650ef5098686789810032005c00a877b17ea0b4418580eb0aca24e2111c2d10a1e22d210bc019002a005c0e7891d17ea433c4c08fc712621dec3b789470fc243cc1eb82ab127a301487489a5043a07a486f822311d6085c0f9861f133a17f4347892f0e72253c328893308f21c043af42478ad61dea111c033006e1aa412341cf97ea433c00c8017002a3f1c498876f128e1f8487983d7127a30148748675039e087414582610446101c312861d034e085c2fd81fb057a2e0c42a42618032005c00a8fc7126243cc0e7821d03d219d45fa90cf0ede251c3f083d7055624f460290e9134a00cc01b826f056a2d3c4bc899d0d22091a111cbf5219e006400b80151f8e24c43b789470fc243cc1eb81cf043a0a2c33a83d91286229449e8c0521d225cc01490f502aa2c6c42984f5057a263410b8f5e843b260400c8017002a3f1c4988bf50ede24ec58790cf00d625f475088df129e42a20e7c019002e00547e389310cea2fd486789810ede251c3f090f307b20f5c49d8b0f1286229449e8c0500d625cc4b6802904e643ec0aa84b90fde32dc415821d061e0c240ba876305a20b3c3e583fd0c42073c11182af08e211b426787f6843b25cc87d84b900522fd48678019002e00547e389310ede251c3f090f307ae09cc1ec81551636214c33a8943114a43a414584f5057a263410e840904c143ee5fa90cf0032005c00a8fc712621dbc4a387e121e60f5c139867512862294035897d006a00dc87b90f5080e12cc238821d12f243e61a382f4a1eb006400b80151f8e24c487990f70cea2fd4867876f128e1f841ec83d71286229487a84f5126d43de4c08019002e00547e3893117ea1dbc49d8b0f127a2f54867806b12fa3a8446f8795215342a449944f583420a2c0cf90e912e625b40148cb716361fdc42982bd043a384427a8990a1eb006400b80151f8e24c433a8bf5219e26043b789470fc243cc1ec893b161e24f45ce8c0512e625b401484090a5214840a887650a1e14341f687ef0612069c3e550f380d625f401a803720e143c62fc84d10a0143be0578b12a12b102484a8ca8a1d3006400b80151f8e24c4867898117ea01ac4be8035006600dc571893b128e2c3c3f090e906d20f5c1ec82ab057606744bc8347022a090c07381e9061d343621c85008ef7005400b801900d625f44c0877b059a237c854893317ea00d401b82f505ee34341b4879512a630043b7834b135143a6035897d006a00dc17b50a9806a00dc1c782f68ef726041d3877b17eb01ac4be83230bc51dee035897d006a00dc3bd8871128e1dbc5fa477b8032005c00a877b110a30048548fc780d625f4764c035006e261a63fc59b0f292fd64d4898786960bd23bdc9810616039c035897d006a00cc01b82f706d20f640ce8116869f142c2cd852280d7260401a80330032005c00a8325058a0d3c4c883a70ef6261c18580e7022e067463f89670fc232f403588de930f0d3c4c890ed13011dee1a789910b9626041d382c5064a25cc4b68035006600a43bd8bf518ce26a42b6856f131a26242848ec910d221bc4358b9d180e2094474888512c242dc42b90db1e621f5c3d980e701da2c6c08a8af9033a261a764c0150032005c4c082c5069e26443bd8bf518ce26a42b6898d1d92236c1d38325006a00cc18580e7022a067463f89670fc232f43c488de98ff26041a78bfd13212fd64c0834f1f8e26423bdc34f132226041928019002e005487490ef069e26442e58981074e0b1419280390032005c00a80370ada15bc1a6877b131a2624475850918fe43c4185830901d6) (q (ReplayFast.packedGroup 6 0x266403582e1123a0b8c224897d06360c6449e8c0712de25e410083b48893261400b80150032178c489836b00d2043c498801113320a5c0198037073a1dbc5af894712f21f8412683ff85560f5a171c0690032005c00a810f12621f344c68297007200cc2818489085a1124225899111de14243b788f707fd026603583b9076e0262170c0690032005c00a810f12621f344c68297002226640358033006e19d42048773127a251c6028b9d180e1f8417089790492081412688ef055617ec6548b51038a073427a82e30ef6214a386c1150d5b039c7c043ff852e00444cc806b0a92386c1e4c0e70791019e3e6898d052e006400b8015021e24c43b7893b1736019c07383ff12e9019e0358067006a00cc18d83b9034a04521ffc0ff00d501a601a803700d205e21dac0fb013101a614b8019002e005408789310cb21dcc4a188a5107a24f46038b9d180a00444cc87cd131a25b40148069134a0ed44bc86a90d22262447784090bf618745a88277038a13d406680cf0d5a12cc25c83ff08e22c543f2804e8d5b25cc4b68029163632dc3f38b15009e10cc23644f5980e2e744b9896d0052149429487651e6612e47a98cb6876b1964008899912e625b400c8017005200540e582e1123a1a3c4778d2d1f82102c20184f505960b2458a87cb076a0bb41be837f0fdd0ed600889990806102c0e5897312da00a41da8f7b0af709cc11944f5802226640e5897312da00a41748f071ef50b860088999039625cc4b6802908122d443fe8f430ec21d8c30085ff097214947a98f07162d01a614b8019002e005408789310cb21dcc49d8b9b128620f449e8c07180a00444cc87cd131a01ac3a3806911d61ab40e582bb1b2625bc115892f11be07a418c83b9076e026439f870c80d31d1c14b8019002e005408789310cb21dcc4a1890100d60b8447780690632004427a899880d3006400a80170e8e0b844778943120200444cc8069006600dc203824309eb07a461242e180d601a401980370af5043e00a80170032215449985e3122600444cc87cd131a00d401987b7004e13d44c8850905c215bc08787751312045484c84090ce2039c4758f81119a30145ce8f430a4a1bbc066909302b2148242ac017002a00642f189130f9a26342d18c9912a6255c61d88e910aa13d449c4855806a00cc2e58f81214a17ca3e6c7cd10a926a6073839d063526062e987ae90ab006400a801710aa24c24bec29700222664035877310ce19dc4ce8e3712f121560088999002e005400c85e3122600d401982e10ac22644633893d12762f545cd810f022a039c3f488db215624cc1c08cd70f0a24ba3f4c5110b82151a087c06b00ce043c0d2818d06350b8603380350066422a14bc019002e005419182e1126e1fa449885e3052d1fa619187cd80ce00d4019856d21150b861708953187630043e687e889eb215403542e185c2233427a87e993521fa44be48558ace3eb23f4c017002a006419185e3122601ac033803500660cc44bc87e910a925f6191806b0636039c07f89759f02264242ac069006600dc12182490d4e101a429c0111332197c2fd806b06360c6407380ff03d22644284843920dd21162d187ea8fd30c5c08a818d03490b8600b801500320c8c2f1891305c20cc447542e189ea26a419182e121320c8c00c8017002a178c48987b71d8224ca170c0111332006400a80170fd223bc2fd8b9d180a0c8c4b9896d0052196435386ab004e26242048b510c3a09dc37685e3122607141708ccc8fd301ac01980370d2a41523e6c323002226640358033006e219c4ce87cd12f208146b182488f9b00443e189988ef701ac01a8033073a0c5c85183da8e1b01ac18e865701ce10b422989910ca314242a4457b840a38dc203824289eb0c8c01a8037066605e617a897c82ef05dc0bc87ae880f0a7c16142978666244a148ccb11601004601c8037002226a41488297134a1c1c70742978032005400b80111352101c47782912006268401c80370e8e1c6c27a86350dae15ec84c82968af700dc01c84f50c6a1b5c14890031342006400a8017002226a420388ef0e3601ac1a1829791d6199c15d82970e9913d600b80111352101c350869f1312006400a88eb0cb20a4480189a111de1c6c27f82bb0ea60a5e00b8015003200444d48407052e0e741489003134223bc38d8e8688f30a941074407807200dc79a4297807200dc31882912006268400c8015002e23bc00889a90d421a7c47589890cb201ac14b82bb03d21c6c27f8cc511f61d4a148c017002a006400889a91d92244c4998407004e0a4484186590d421a1c4758e4111dd101e00889a9007200dc34c8630852f1ddc18c4291807200dc31842618f2608765ea8882802308744ce8037007218c434489890032005c00a86850c66004447590c5002e005400c86d7004e0a443b98943124e3b9210ec039006e098400c8017002a004447590c505221db44a18927127a2f5414b8027057608743a6871b125e400c3c98932843b006400b8015002223ac14b802705760a448628035006e0da417b89130702272449989432006249c10e42978032005c00a801111d60a448628039006a00dc31986d70e0e24cc3b6893d17aa1e4c580836905ee25f2148c323066a2f02137cd7f0a9108764d0871b0e99004600b80150032087448983330021) (ReplayFast.packedGroup 6 0x35cc50a86590ed624ec5c881c3010e02240458511141a1a1450e86cf1ba9070e32c86491ae6285404480870116172c3b58dbf12762e6c2a585470fd2215c3b08515141a28140e189f10d22287438e8dd483871dac49d8b9119d2172c3d7893d180a070c2984227866a37220e1ca01142226c404d897107f218840e182271be519266b98a15136202ac052897108b6373450885cb1b9e196434b868f0ed627c450e893d127630145cd86490a96151c6df842d0ec214542898727090e110c1fc88990c42070c3e346499ae637346e786590ed624ec5cd8b91127a301c5ce8c05014e02940738cef01ce28543478a1d0d2e27c432c85cb142226c405580a7014a026c044808712e2022c08b80c90c9227e407680eb17d60fe44b98487085a151428487ab140a1ca439380e115f23f3c00b87c697d70324044808701163b1c2928a0501c22fac7e74649814a029c08b80c9023a1a5c4f8865901560224043808b0c920cf42438fcf07f22fae0e58e788c9319245f54ec79362026c4b887610a261eac31087290e4e070c57d4dcf9ae637342e58a150a7a02ac0528065091a123c21683f1085239043b7893b17222e6c2a580e70f561ebc38c80a7014a045c06b899d1b9d390605480a7014a0224043808b0646047408f80c10212038446b82091f9e092c19a89f09b9b35cc50a80ab014e02943448b73091a123c502842d07f214246e688cd104a2e744a285250ede0324191811e9b9b14242e585449ae714f405580a51c82172c7a18943127624045c88b9b1b9a35e45008d73140a14242a2842d091a1a6c6958a1c9af32e6c5c889b1015602a404d8971087232742a58ca70ec2145428987190e421cac39987af0c82287450c81810dfe3c5c6bc875e9b9b2844763858f1b9a3b245124d738c6e14f46e0869b083e28746b98721194d3d0e29e876b1c8318dc05580a5011619643348e4114013b1e2e58a1110ce24ec5cd8943120224f45ce8c050cba1da479685fb2096188476385fb0c6e14f40e281cb13e23d0c21c8a011b821aa43e04f4397362e444d8809b12e215142a58641194e145428982990e6630843e58f3583021fea796c089010e022c50285090a8a35cc1fc85210b4616445128ed58f022832764c5cb1362026c4b88867127a24ec4a28c0117aa2e444748de50f22048c04c8c210dee1bd439a8fa10fd93b1e4fa8e9581c214d273cc6210ec60ba2720c48d20ca123a712c37114b1323e33c81cb191e25ba708c6d90d91365e52c8de314f5364e18e84790635335617a82f102d633521c6c2f107170e2c1c680729aff0bd4178862f0c6205ac2638cd5850a01ca5efc5cb0f56151426e8442851b0a345ef4ccd8d2a2e62653cb531736404263ec84f12c9311636c8ca697eb157c2984be9899205bc0394bc18a2e3cb25d4c88f0b02410c3d784d902fa02c40a5829b0fe21fec57c881d0f963e0c09982d311692c262e2876b127a24ec4a28e4b11f2223c5c888e90816102482187af1ed617c40be829b16112d7e2c4858102fa053c7634b119bd2217c5888620968f1bd466a49e593f2007400d801f126927366588795134b17ac86e49a18f5a2fdc0bb828f15f12676327864d088e0824025422384460b3c3e5499980be246437c49918c2a2c424c6c71917512626067897918ae33ea458c49f116220724c2c2c5064a0c224bec4fd0b42340a4bcc1a10b4a17ca4bac2b90fd925ce1f18fea80230044834496d80224142388c0110e2125260088be8926300447b9491380223d42047c011011d23de00889e4811b004404640478022011a048c01101210126008804890ab004474a404b8022012a429c01113991ff60088e248f9b0044622470f80221c3a3cdc011168d01ce00880728ef7174c3d545e38ad6045a27dce791109043e008810e852f25843318c4a821f1c6439089cd11dd01ae2ed83ab0f6500d61c0879a8053102c20184fa803317ec0148019006600d200ccb4f1292006201acf1715f208ac1398b1a806707c41f3863e8053072400cc1c31625005e0e282c905d100567f68b56802300444cc806b12e625b400c80170052005414b8033068a0cf41a08931122623ac0e586770ee624f449d8c05111e2e445cd85e3134217f467f86e10dca24cc01a89372156384446d8ea31322392c3f487af0a221ae40c085890b02053c76a4035980a00444cc8621006a0fb4067810f1169178e00a8019002e00444cc806b00660cf4489834111d6072c1a28931052e19dc3b9893d180e32e43c388de8a071bdc1c1879289eb1a4461144498f6e24ca01ac011133225cc0148b9d180e0ba4176876506fe14942058034876b0df40e682ec85c710e473642e18bbe155215ac2b5039208aa0bcc93b17222efa087c011133225cc01484b7006b100c01a8cb681331764628406984e2009a033cc3b1f0100e639587ac806f0ff42ff8620806b25b401482cb05922c52019c035006e00cc4c482e102f100ce00c8017002a043c498806900ce009c84c88eb052e00444cc866f0ee6250c4938901006610b404c8941214e24e2019c03900661224278905f0e321c84326899c81331f344c685090032005c00a810f1262019c01382970022266433787731286240449d8b9b00d610b44a08549133a039c225831b01321122033c067130a005c00a80190bc6244c08789310022))))) (q (q (q (ReplayFast.packedGroup 6 0x27d41a4824d0496074c1098fc7141235bc17f8a04a1071a9c1d38089010e022c2e585c51412283484187e51f9d420e3538b990f6e157c3c48a25140a27f42d18be285ff30ec35380a7014a14243f285450a8e27d421680e717320d2479e82ff02293f1e35389f90fca27d42b38b988fcb21ac05480a5130a07a41a6824a809f1d1c3e087470c1e420c502804f069a159c7f68b9917f21efc32c86951402285439085fb16e61b646bd43b3987643aa027c60f2106281450485090b9608544fc83a7013625c41a683b30ade280427f867108123f1c46088e11242227c3f285210bee11c472b804f0dde3ce43f34fc78b962e445cd87b3193a151438c8a15085a1a5432647e589fe172c4d8809b118223844908881113e42dc2fb897d08e211a40cf804f086a1f947e387f70e521d4a841d069210615b41a683b2a107232c05480a50112018c0328bf50abe382c212802507e2155c08580e10efa079c34a8213048541a62b4905f8d5641561a6877ca0a305541ec504b81920b9c07089f4a04f0b1417341818f5e06042a350118a1223e2801c3850b5b16b43ca45ab8b5610142904fed814e0294030811f023a03040724feb868a1df27e8c32d061d3f1e4d8809b12e225d615989749f7707a44c24f9389be3e4a5f7cb9b17222fba7d6c9b101360ea41d58af89f070ea439a87ac9ef725844af8dfb17aa3dce5e185209ea732647a8cc31069d3d1e2cd8fba89a3134426f874a9e871ca457c4f178d162bb2778c2bb07bd3b2646489f89bb7308c4f84cf1865a376c6784ec787520eac8634e5787a632aa720c27307ad2cce3b58b330c4136d62d98db49c3b1dac49e8bd517c537c6370861e9a17029c0528323022a03dc6854dd58dea1e426e7cfd10a0122e645c850091eb1bac47a4dc98b361e426dfc5091b8d35ce2e587da843b08741ec4c458ce23112692ce1d0b462fb64918bd51ae92dce27f84090e963a1430e46498b46183620488f48a83144475e89808767029c05280871b9d0a4636b8290844f02a405282050682092a0e1c68916e505d63248a010386039c692865919e21dcc4a2882502ea172c7d841758386039c05380a51b7e349432c81c301ce33c43b9893b0b96349432c81c301ce35cc50a82270d1627c46788773127a301c1d98685143a183c4d88089010e25c40458b910d9e05d42a08fcf17da1f2c30685150172207a2a0c9f901ce33a20bacd73142a34941138685143a0c145c886590386039c34589f119e21dcc49e8c07076627e42a0817517da27d4674c0a7014a0cf408e4bed85923d1a2a0c9b1013603a43fd872907521eca0bac1c301ce33c44d889710f8e20446b98a151a4a089c3428a1d07661a2c4f8865903861dcc4a387e101de06040ba8df0876735cc50a8d25044e1a1450e868b13e219640e18649140226c404d897101da03ac197877312762e445878b9b0a82172c7d8830507662bea2a0c32f0a650ece1d987290f6514ce16781eb104d0c165c88bec844f349432c85cb0ed624ec5c88c7103860c142a087651ae62854692865914221dac49d8b9119d2172c324893d14022e744a188a51736372450287af0f560a6c0c08c070112021c04589f91baa3f3c72084d30e4e11a450e83f90d2214cc4f880c9044d39064d8809b0ff6204c7de43059ae62854692865914221dac49d8b910b96192449e8a0103862e6c3d787ab05361c640c08c071362026c044808712e2022c86d854515f21fec2168431060a27e46ea86571f9e081413a89f10f960cd40e580af05960ba2182c9b112e203ac18290269bab349432c876b12762e442e581c30f5e0e74073833d063534963248a011ae628540e180e719e21dbc49d8b91127a2e7429e808b1a4a284467485cb1b9228143d587190c9a11541f885309b93039c05380a50a1210246e44d258c9228046b98a150386039c678876f12762e445cd893d17aa26c404d89711a4a28946ea85cb0f5e1eac0c087190536390436b894f0f22056c72b8a050a1216ac86d8af907062c6a72bcfa30a7a022c72b4e418b9614f40458e410c5a106472bc4550c99390650285091cae15126eacd25144a192450081c301ce33c43b7893b172224f45ea80ab0152163c3c886d70b961eac38c875f17d62872692c1c301ce33c43b7893b1722349438287071b9b286442e8a1c9a4b19246b98a150386039c678876f12762e4449e8c07173a14f40448087011618b431783f9037e34947e78dcd140a106422a8dd501920ba4163878313f93756044808701163bc450685d3106720cc3d54dcd814e02946e64d258c5e18b41fc80e7014e02940ec8d25140a37362848dc98a4a36fe06481169a4b106446b80db0a6a3bc46da41c38c9228046b98a150a7a02a405380a5010e070c692876b0ede1a0419189f10496047c08e82051b99349669285cb1b7d34966e48a05038619245008d73142a14f405380a5010e1c64692876b0ede1a0419189f11846373e08f811d1b9b03040844bc387f22f0c3c84dc9838635cc50a85cb1b92152c2168dcd106636fa6e6c649140235cc50a853d0152029c05280870ed61dbc34083231c8227c41258023040a042408e4dc98c9228046b98a15187620944b089450ed61a044f887ab0e32308c57189f89a4b24ec677cb9b1f01070e0e186590b962c342a34beb8b1e172c69241c38b96) (q (ReplayFast.packedGroup 6 0x123215ac6370a7a029c0528089010e022c2b68d6f1c061df408f811d1f9e280435380c901ce0e0421c89f10a960cc40e588cd180e0bb2028c63b0fed00de01b8a090b9628840288a150cba1dac4a288e9009e0bec0f387330e6a1c8450e87190e5628643808943107a24ec5cd817505fe0ad42fb8b91070618ee1d58c20870726c404d87fb1002204c45f8d0d1f790ad632e89b1013625c40d0819f0ff61fdc4098cb71f7a18ec21c8a010d5227c419b82b485ff19743b5894511d224ec5cd89b101362cc40cf87fb10263ef421c8a010ad6281428485a1081623e201bc1e700a2285439587211442013c07f803719e20bfa01bc04f01fe28840288a150cba1dac4a288e9127a30140f387350e6617ec04d89710aca15845008a050f8a32a401b82770f523eb44bc8f3116350bfe32e876b127a301c60285fb014e029404d8089010e25c40458117023a33a406483411f9e0ed44f881cb19fe3f0417684b706fe0e0437d405180a228245108383009e079c38c82ff0ed624ec5c8895b0f5e16fc78e495b9442013c0f3871905fe1dac49e8bd50746256c4fe438380a22824510804f03ce1c6417f876b128a23a449d8b91128620f44d8809b0112021c4b8808b0aca280407f8561140a0e0c01b839d0f520eac4bc831b06420c8c19e834103d23f3c4f882b50396302c1e6822a806f10243b5893b172224f45ce8c051362026c4b88037212a14a429285a50ec21ebc5fb8b510ba209dc7b6403788121dac49d8b91127a301402789b1014e029404d8089010e25c404580c9022a0cf41a08fcf13e2072c0668b33006e18043d78bf70f9617443fd43839442013c0f3871905fe1dac4a387e1128620f41d48729051e28741c1869113e20cdc1f383d7037e072c1b489f50fcf0cf417846b38ba2032e1d587ae80a3288402781e70e320bfc3b5894511d224ec5cd860f0b96032c50e87270e521acc50081750b96013c0f3871905fe1dac4a288e912762e6c4a1883d013625c42b58a050a1225e44be8545085a193432b869703d227c419b82bb056a08c458d87e700a11ace50e82fb1362026c22d84ff0bee067c3fd88131f7a10b43268657040a1aca065ca2102ea013c0f3871905fe0e0c3478a010b96013c0f3871905fe1dac49d8b911d2630844fe878707520eac0ba85cb0ed62514474893b173624f460281e7009e0bec4d8809b12e2286406585fd0e5e2ccc30f87fb0dca204c76f8fbd03423d821c1ca21015602a43af87010dae286406585fd1a010bfe32c86771bb5079e02782ff0cb2079c51086770cba27c41138a1483cf013c17f8aef1412172c04480870116079c3ee89f10cf219cc5008a1d07063f3c3d587b712be28945ea8db716010e0e19f899483cf013c17f86590c1e018c50a86610cbe27c45008343160e0e0c0f3856f17f12bbe32c860f00c63a1c5778a211e5a285433089f106862c1c1c181e69e5b2bbc51087dd1a4627c433c8a0095df196433b865d0cea27c450a8aef14013a1e32c80a9014a3a1c51086770cba27c450a833b190d3a1e32c833f0efa158c500865f0cf228543ee89f09a7f17ec31f42ff85fe0e8c69f89fc9b7717145064d3f8112021c04587830f1228945068e870b8a352a243c5c50f550bfe17f8a150bf630e45108d3f1412172c3d989611bd237ec61d8d15202618f42168a01141228542fd80ab014a3cb450285691b82121c35583f913e218840e58dba9e5b28042e5851b0ade3cb269fcc39144234fc0274fc78a7a3d924adc7831d0e289217fc04f05fe27c43ee8c3914410bfe3d6896112be30045ea87c314420bfc5128db70f222c042d1895a9b6f1bac50e868d1b6d3b2637085fd19ae187c1b481bf05e13a1e044808701161e1c3c48a19141a16546ff4717836e079217fc60f009e08543d6896118021f0c5108089010e018c3c189fd077e049419f8319041207943d082f0809f27e402789f106561c5c17f8a2120a624ec5c88ec89af71bbc65b48ff874e17ec33081f31bbe18fa17fc71705fe013c4f889f9074e1edc50e877f11fe1b6450c471785fe27e402789f106561c5c4b08c0120a628843db8a1d0e3a35ea65dc72119751c5e67a82ff93f2013c4f8832b074e02ac0548089010e022c51287171d0e1bac3708a1d14320bfc3af87bd0eea1a343bb8a1503e6424c4b087e51f8d424e1d380a7014a21ac18780e702393a1e38b8a25009e27c44fc83a70112021c0458b47141a3a1c50c9083143a424c3d6895f17aa42663c983711be5424e05580a90e321cac3af8a150d1a1ef2841c71d11fd3a1e04380890116424c4fc48ff9d0e38d238bca250c1e018c032871713f2021c044808b0dae420a17fc7190e721eb450a89610bf61984109c1f311fd013e4fc860f015602a4044808700c6022c032804f143a084c38c82ff14421a9c3af87b70dae1c5c849ca2521072d1c7e3c78514192d1e2ca88630fc90e0e05480a5049a06dc12542ff93f2013c50e82130e320cb43b7893b172224f46028769074e26c404d897105fe28542fd865d0e661cd43958a190e021aa45008cf5144a2d1c7388c710fee27341c18385196d1f962e28c708e0302ac054875f0e021ef217fc0ab01521a443af879d0f79084e4fc821314420cb45c08ec8842727e41d387ad009e287435389f9074e02a4052808912c2257c5ea90830fca) (ReplayFast.packedGroup 6 0x1bc61938f6486cb196462583648d5b070c512436589fe0d9404dc9610112021c0458cf5144a1b6c37886f31432026c3c28dba8137258485a88e51362026c4b88de50bee1eac58d81771e850d9649284ff0cb21d2c3aa803714220aec4f8868b0e422852137cf7b0245090e33f87c88387090c6508953180235346508953187637ec13781c3140a168c3c6806300c21c344fc833f1f8e2824284852301920bcc1cc83650d5a2f92386c243194225345c88bd50112021c045870d14121f941d38a0d0f1227f41668fbe8e1b3284626894c848709bc0e18a050b461e441918037142202a405289531802090c510833713e2077c6b1824c8487254c61d8dfb0646029c052824313e20cac7b28cfb01921c32137c1c3140a168c05380a50112021c0458fcf0f320c8c3e28331064a00d44f889f912a63d943ee8dfb18763fb42b7850919f6285450080c9087209ba3e2c08b0112021c7e7833314411e663cc81c3140a168c6fa4799838628142d18dad0f3227f40458089010e3f3c61d8bb5038628142d18a090fd6142401b89b112e21e24751879105fe25cc4a689570f8a207c47488971a052ed629e885f176a28840458089010e3f3c05380a51eca159c162838105ce032408b80e71bc11e665da8a21011602240438fcf038628142d180a7014a0ddc163879912a637ec42f82e7019231442848a090ace047c1a6805c98a30b1c1bb82e7019a2d5c0df8f550b4600dc50889b1013625c429083f90c621a7c3508a0113e216ac1fd8fa8976b070c50285a3195d1e5e0458089010e0ccc7e7421f80c2090c07280a7014a021c1a68fed1a0204520e1c1c314421e5c10f47e3995a23323cbc037142214b63508d7c848700dc50886a1015202945da41fd8b9e31420e1c03714221f8c10f81c303aa235c06b8d0b1951070e0458089010e14b47e787e30386285410f80a9014a1e5c06480d711ae32c412181fd13f20b14194876f127a301c8484cb1806e284419181130682369c4fc876d07020b1449e8c0720951e5e3cb8323195332c40458089010e14b465447978386285410f8037142202a405380a5023e09342b0856b0cb21a745048a010ed6287421c893d128613fc5ea88a50f2e11a265ac0e121f114b601b8a110a5a070c50a8da71b6d3286044808701161e442ca9099141914b601b8a11043e077c650852d05ea0bdc19190ba994300dc508821f03be070c50a86310cb21a74351876b143a28044a184ff124e32823f1c037142210643f1853d1a8a15842984ca18e421d2a3f1c037142210643f1853901c200dc50884190fc614c40e18a150112021c0458fcf0ad628043348ca10ed51f8e01b8a110386087c3f186a30ad637023f1c58f0386285450086691b0d089e3f1894c8387087c01b8a110d1602a405281c313fa089c51087dd13f23a1c4f6895f17aa253c4fa8bb583be330a4a7c3770f25089e10f803714221a2c05480a50112021c04582270646093412581df040a32d47e7422786e2253a0e1c21f006e284434580a9014e029404480870116070c6998d531442089c4fc81091b56093408a81bf03be03247e78329176936ae044808701160c8c1a38dab129d354e2b6803714220d342494d33843e00dc508868b0112021c045853d1a8a1e245068e990b2a34cc73e8a2083870224043808b038614f46a28789141a3a642ca8c9f144234ce3c88953180234cc3b74c9f9c1603045a541c38386087c01b8a110d160224043808b1412327c3c48a0d0a22354c5108d7d8ada41526a9ca090b9628043c8895312ae30ec60088e90ed635f42a24c9f8112021c04585951bb5070e01b8a110ad6070a10fc9f1193e087c5108681140215ac6a9421f93e2327c6f98a15006e284410f89f90ada0d14249421f8ada27c464f8df3142a00dc50886591d0e380c0f4864f0e321eac4b387e1043e088404480870116124c1a58fcf074e4382701cc9f0cb227c46f98a15006e28446d482fb1d0e02240458e6b0e323b9c327820d004a1154638855f12c221ac7014e87919616fc2e58a091cfb382c2af877d02162d2a735c7ab12c221ac2b68e0393e2327c6f98a15006e284404480870116124c1a58fcf1bef0e9c4c24df3806e2844335866d144236a45004ddb8f12283264fcc9f144236de6db89fd0ed624f45ea90b09b6f0224043808b0f1228342ca8d869b570e047e74c9f993e27c2686cdf31419327e465803714220224043808b1ade15b47e78c9f143a1a6458083810662254c42f877d068a27e429a82c52095327e0458089010e35bc7e78037142236a450084ff1bae327c49146498bf61922680c567021133c607387e8978b02ac05280e7021a2f142a44ce98b1e168c5028cbb81c214e2654cb011f9d302e1c0905d211d2c1e5ce8c05160d2cc61a3856b01c239f2583ce6b0a412bbe162830c92b710242d188f48f8b172c5cd8b911362026c4b8876505960b2461087ab17de151c3e5829b1e691bee68a8df683cf345c3d9404f9a9e1eb201bc037009e079c7b142b58d1a19320f3c04f03ce00dc38c8345056a285437d8a1d0e3a2864380c77f0f7d1bee05580a90d1a1edc3af864d144a1b5c21682ff140a0e0e2b6900c85ff172c28485a31b550ad60278037068a172c29e81e70156029404586370e4232ec50e8a25056a28142d18d05140215bc352906d20ca))) (q (ReplayFast.packedGroup 6 0x22c5ce8bd50a422f8c2858d0c814f017450080371422196434d8773143a24f43588bd514322f8c3cb40658136288450280371422017450080a70cb21a8c34d86890ee627c450e8a15127a250c15d8b9d124e0fdc66d806507a6122480f863287ef1b5c3568dcb0e990f4e504809b144219643b989470fc224ec5cd80371422017450086890d4627c434d8a1d0576022431481d9041e0cf46c98bc505e60c641b4839d07ad019666d809b144200dc508805d14020224043808b00ca1e0450685911936148406483f9091207641e9844507ee1dfc2524489867a0bd21e9c089010e235c1078783020a0efc19040a78136288450280371422017450080ab014a0224043808b014e282466d8781141a16443b7893d12862e74480852107f218c4316848903be1bc4356842d089a27c450e8a19142a19f469d40a781360cf45028a210ede24f45ce893b1736142402e8a010156029c05285cb0a8a215c21680e70912407c08a409b806e284402e8a01067e020a031c3810f91017603186f1006e28441e98a210d3218bc0df809b144a070c3cc896110be1f143c785a3140a1d144fc87c900ba27d23e4c3251a691d1601b8a11013628943e285a3140a021c044808b0b2a28341e98a2100c61bc405480ab0d321d7c3c287890e8a27f402e87dd02491f163cc87c512bd1e661e98a2100c61bc405480ab006e284434c875f0e320224043808b1b2a1e643d5405d87a6288401b8a1100c61bc434c862f03b2232c02e841911ae036c2b685348f8b0f4c510809b144a2f5464c89f50f2a0da45ce805d07f235bc1a58a0505e6032429443d39aaa026e01b8a1100c61edc51086f10112021c04587810f0628344fe85c51d26258442f8c010ed61964340862f13e206fc8308cb91f9d018e02e845b0112021c0458a1d0f8a026c5108063142a314c332872107a628943c08cf5141a17944b085c518763454809905714110f4e04d8a2100c6285450e87210112021c04586b114321e143c38a0d13fa17142ca90890f61026e50e84ff0cf60f4c51281c30136300481e43d38112021c045877f0f0233d450c8a0d12c2258c4b2871d0b8a300449388e90ee61d4c1e985f680c700dc508805d0f8a1064031845b0112021c04588cb0d0e18bc3df877f0f021d0c2f28ee70c9e11540db8c9f11ad1f1650e84ff00ba28141fc8089010e022c3e48a250d6228643c287c48f930224043808b0f021f1650685c50a16164477f85f08e1b067c3fc406380c60194356879d0e291ac636d81c2846f305468141ab8b8a16542f84061973a1faa02ec0371422017431686f1143a0184510867b09fe1ab450c86d7207a250c49381aa80c300dc508805d0c5a1bc450e84ff00c60194356871514321b5c0308a150cca287438d8089010e022c3a5892117221b3c2e28ed480c3018450480371422017431686f10d5a18c4044808b0d621c343a1864f046e03ca3ccc5c51a191c3601b8a110c5a1bc435686310112022c78781b70e86193a358c05d00c2282410fc56702eb0d2c3be406180ba00dc5088061142a18b436b86f10d5a287450c84ff043e36644f8867f02e9087e22d805d0a7a018450a8037142218c4358870d0c5a1bc4356808b1e1e1f743cc84550046354c10f4799806e2844044808b0e863b9a386c08b004a06dc22a865282eb05d450e46b1806e284402e862d0de2287427f86ad14321b5c510867b02eb1c746ad885c80c3017401b8a110c5a1b5c37886ad143a286427f86650e36355c846405d806e284432c80611412017451086990d421a1c50e89f1142a10e427f85cb0e42329c4908f0280bb0184504865908b600dc5088089010e022c3b486b10d161a1450e870d143205d42b88beb19763f3c02e87978f0e27f2386ca090ed624ec5c8885c8d6301845048659006e284450a8799143a1ac45858b53211a286431986ad806e284436b87050d591ac63cc876908b61ac401b8a1103be1e5c0308a090cb21c3450a4799806e284434e80611412285432c83650e1b00dc50885cb0ee6250c49d89011af10d9619b89f0865f2da46104061806e28440308a1d0d321a743428a2113e21bc41b28323066a0cbc4fa89f901fe1bcc31981b71b250d960308a1d0de200dc508869914421a1450a869d13e21964044836513ea18cc0ec820f0de627e40f9803714221bc431981d90116019438680e701f2235c3b8894312762404587830d0ec60b3432089fd085a1e1c3c484a507ed1c363b88943127624045c88b0f0e1a1d8c413470d8c8210b4639855a8de703fc19e831c86cb018450e86f1006e284434c86850d3a19641b289f905ae28843b8893b1722116c01b8a1100c6022c31981e3004a06dc22b80ff0642156c1ce8bc88de300dc50886d70e0e1ab21b2c0371422287434c8a210cb21a1450a877112762c3c34e89f103e60b1441340618cb200dc50884ff06ca2884350868713e22854030892505761c843a9406186ca288401b8a110d4227c4030832b1f8d01861b28a21006e284435086870a7a35145fa80611a2a21ac6208dfb1eca14f46a28bf5140a00dc50886a113e21a1c50a81f30cb2029c052834b0ace047c08e80c901ce0c343b187650c8214942308cbe80c321ac50a89f10a7a116c05380a50112021c030808b1f9e1bc47b282c503e60c340738567022e03942ab802308ad) (q (ReplayFast.packedGroup 6 0x24e600f801b003a24e26f8c20b1262156a6bbc24b049209fc1614c1780aa04723b9cbff0ee517d660b85f49a631cc486346398a12430c3b545ed8b96168c2f687950c721dbc49d8945172223a46988c208c73172c1e183cf1aee30822f6c5a30b96254c4a6895718022e44474876f18420f2c2f945878b36161a0d3c3a70c7218140d34155870222144a9896121c20f645808c9904e626840aa85ec9bc321ac41186051b1130361eb8c0d05c9376e35585691b9b0d0c3be4b738b22102477f8b72834f0e0419282c50f5a25844af896710be21ac5ea87e106120c2c64c8b010fae0b9c0d38159097243ba6e5c20b063137060ea86308fb71cac3ed8cc498ef193c7748652872731dc4a6435592c2257c485882306aa1b2a1c8c393072201ca6ddc4950fd936de3758e5099271eb45fb8c929b6b09e47204533865614ca6d9cdb3146a19ac55f4db38cba19dc51b4be98b222aea01bc03717d10e3601b838c9aff00dc6bf4011806e0042388c0370e21252601b8948926300dc498401d806e007200dc0370035007e01b801e8ffb00dc3fe47cd806e1f326d6c0371c4d357601b8d5c8e1f00dc387479b806e1e6a59dc037167501ce01b80729b571a3c39d844b0ca936a64c08abc9a1f0d0468745b1806e16d42d880729b4f059c8394d9f8bfa37c26c6c3411e1535e614182f6964300dc00f8b209adf00dc3fe871499ab00dc0ef90610c62131c66a4d638ec60c321c5c0370715356e1408d5782de0e626aac28505060be26a9c5f11f32373a6a6c037003e3ed24fac037063a194c4fa864e9a8b0a9c1064d358f66345c69f4d338e42079c6124d23874e1eca686c2b9200d342e01b801d0036007c46f4d01900a204267fc037083e3eac316863113b21324141807299f324044b18721024533de0f9866d0c81128627283f5094133d634a864e96cf1a5c5b34ce9820a0c82151c1d505452c2632e8e4b0b22142c3908b089433064450c4ce58db6294266dc6850c9d330e3958a5098db14246364cbf94aa0cb45204cb186e231fa081c103011932be1918ea0995b168c2e58d050a1225844af89651bf630ec5ea88e90fd633ec2a287910f2a340c2058157087e1bdc6e74311875a0b341884ca991ea1d846fc4ca39a961e42650c1251485089e1138790993f067c4054c9b9b2a0c048584c7797223652639c20b0c9d314645a895f0f6931166a58dfe986f13a40434c1d8e56311a609d0b117d70c047494be1972222343d787ab0b020a6c26c8c92978b3a4c5214bb58bfa3a2a5d8c4390cbe311a5d7ca43059a29025b9c5c10be12c2e1928ca2944b29dc0e58a2a94430c941988a28943b29f43758a76943303140a04a158ce210246cf496d806e006c4b64a118bf63802504c0fd0aa928160ce8e5294033e5469d49fd834a0594029811a93f32f844b74933806e007400f801b126510a6245848d098610a24fac197167527c61538065806e01924d8ce670f2125c62848eb88c1b197c30644bb8cce12ea4adc2150249192632f864892971b6482d49138d6a3a3246bc6e51b19232e01b815f00e5225e2888ec290a7142c7ce42238ec6088a306c5fb0c191fe63388b728fbb19c44ad4029805e00a23e2c04320d51e6616b81248f2f0cd467f474593363ca2378c5fd1c211ac61988f068d5b1c2482444a98ce63c22252c3e91d75123e3018ce4888b19847ec43f78cca42321b2c5fd1889070e1f284a8837709b44a540ab854206ea053c037003a006c00f88ee814b31dc045c0370036007c00e8852811328f41028acc810f00dc6094065803a244a02ecaa31f022ac201bc0371422017450080650d3e1112032c06514420d940524065814e28940458089010e01947e78cf718cd029605289f9014e28940458089010e01947e7832519f22882052c037142227e405281bf0c5e029c3ce8a24814b00dc50880a7144a022c044808700ba28046d48a0507ee019401b8a1100ba28046d48a05014e289405580a50ade3fb4247848d069a0fe421689f1038628546918a090a1230743f541c38f6e287415d808b0112021c0328fcf058a0c9433381f3045620dc5878826814f022c044808700ca3f3c01b8a1103860e0436b80a70c5e28140df85a3094a27e461b87c8894b070c36b80a7140a168c0458089010e01947e78365196628821b2c05d140200dc50880a9868a020a053c05d140200dc6198a1080cb01940538a2106ca0194191805d140200dc50880a9014a077c351824c87a72ec4290406580ca25846008d4d014f00dc508805d1402026e1a5808280cb019467a8a2480cb026c51080371422017450081c30ede1b5c49e80650c5a0fe420f83d31409019603289f9013628843b78943107a070c36b80371422017450086590d461a6c34489f1143a285415d81f3045606fc319841f140a168c05343f78b223b5204dc06513f20224043808b01361e043f28a0c813700dc508805d14021a7c055806513f202a451281c30dae1efc1d38db30ebd019601b8a1100ba280404d8a2100ca107c1fb8a2503861b5c31686590d361dcc50e893d0d622f5450c878713fa33a45f143f7806e284402e8a01083e0fdc31684458d361f021fbc03714220174500841f1b6a3d3c50486f10d5a3732032c065144a070c36b8a050b46026c51080371422029c31683f9175e0f4e2d18089010e) (ReplayFast.packedGroup 6 0x30fa84cc3a314f540460e58a569fe312043ca8dff1c310c4e3c483129fdb3fb4390871d15913fb6565872b15a13d6e34c86a5084911fe5628ad30bfa11fa715c61d165230144aa89230e9a2b646ff8ad08653298c1948a4c9b07172c5554d259eb62a9a652c19712d9320653386db14d10c4e3c2831297b3048c5394b9594fe35a452a48f997b21daa189d0990b160c4a2ded0890f5d0eee551850915610c4e189862921320fe432c88f907e2104c20c8781190216f434386a11a4a163c1ce83bb067e1f9c17a83691f3603245ca879515aa2a8c5498ab1159e2b6439584390a1238ac5004b9592a625346fd8b910a52329454e45bd8f0218a4262858f073a0fe432c816d172a360c2de83ba9b0743bc6c1852b1fda35a45298d7514a12e5632c868b073a2e522dec0ff0ab505b60b685bc990323e484c8781062610642098629098a1a743428699073a32027f6caa320222ac2652c039153532062de8c8102db05b40b782f691f3426447c85b30f7e426447c83130d321d62640c12514f629e453f8a2b148629bc39583350f5a2e4c47948f9862618a484c84c519063fc434d90b68a5729c483688f889770b3425d43138f0a0c4a240cbe314ed11d623a84810aa511d6262842b0a56154a189d09908ea16cc64085ef19020c4c84c84c508ea16cc2c783f9084a00943df86590d4e1a3423c839d077e0eec0cb8b5d191b049453d8a7715021b847f64c81a13211d43acc5b30f790c4e84c84750b6a14ac2d9852f01261d6420887bd077606943df86a700aa0c4a3acd09908ea13142d984250f7a17be35287be8a8711fc65284efa14a440a23fcac515b623d456b44758f024264262842b07f211d42df858f073a19643de86a50d26381c8838ad90bde150c567447587f242642628c8d08ea11fc640842b0902163c32c910b09de1a943558693221113be2a9858f0cb244143dd86590d1e1aa43ac802509de007c0cb839d187e3fb41ce83bb1b260c8c3b6893d12762f545c887950f5a38643708fd8a2174264262842b08ea0fe42c7865905520a9432b87bd0d4a1aac884d107158e2b5456c894b147d441e852839d1fdb381c7f6510595462ac48088ada9fdb1e444a9894d1bd22e4430e8feca20730145ea87910bdd42663c2909898731c8461c50bb958a2b6c85d8acca203345c01c4e4194fe2b4c56d8ad71c8229525cad0f7024a1dac53d8a7d0e3a2e5287fcad514da2b3c6f18a3e9b2f29e46cb8a2aa1fb12fc1f98422a1f729e43908a7c943328642c650f794fe43d63cc8a54a1331e0484c50f394fe2954163835ca13342647fd87bca1df2b4c5488aaf159a00e421c8d17091d34261638d088627045c189811e9a4b423c877879914e229ec5378a791a4a29f2877ca53149e29145288d25148d2de65bc8982a1331e2484c50e989460fcc04850998f024262867ca25148505060a0858c9987330c5274141828214d2860c01f00362152803c7af12c237a46009006a1331efc84c83bf2182025c1dd85e7219e1ef4352868d18a62bc284cc0952131430604b84a32182163286fc3f108a9430686080930282433c29a50dd95aa1cac56750cf8eea1ef247bc85511ed431e4af87aea1831e2486050c586660c9453550c1a18243140c9c193077d43168608c8d1c3e16320a0c0c30281430686090c28bdf2b1c56a85ef15b1430e3c087bea18342a41528093012e323435289d10eee16341dd831d01fe179a85dc27115ad42de3c087ba93a3109c215802313a111fe23f84c308550e660378071073111d623a83f1084d42d61c08a4ca15718a40de454f8a9e115284cc19b032642642c650a593ba429456350a98f021ef2853c94b15b1429656a86d915b1428e51a8abf1582298c01c8d171bc542663c284a2a1271ebc3d68f950e423e72848c19b032616320a0c15f0281423e0928a8098b70b1c62d40e5823604740b280e4a11b2a7c2848aaca0fb2a743018a9aa0db29cc2848a70a0d7120423a8552a0bb025c04a83bea0b7168c54c504b9bd234548248e07203d41265608aa7157e2a24811c439091d407e310891314a2072c51c50078ed62b4c5628bb515b530fe5698ac5159a2b6c01c8c3f12253fb67ec87ac9f6f3edc5694fd995821cac55f4fc783e61f6a7c3ca931f0e2b627dfce0713ba307481189611bd2345430e8ac1154e2afc1fb8a889f7b0d241784c1d93ba2b2c5688ac3155a3d8c60e4fb58b962ac27d6cf9d04e23ea62e58aa69f3b172c5544f958b962ab27c3cab115aa2b3c67c83f69edb2ab45658ad11ec61cac83e4f6595961f6c5684f63959610e45474f6195821f6c55f4e079c0e2b043018abe9e9f172c5574f4398aa1eba79acc3f0c391f4e56c8adb15aa1f4c5634f2d8986108a034c06911d93ca633786d90bfa1fd2784c1cb066208ba619c69b186528063018a009e0f1fac290850b15493c0e16a881e9dff032408f4ed983aa2d1276ac5611d293b0e2b08e9901c214d426287fd00223aee0ed82f89d7306847c34e9981c239ca64fcc9f07b93a36345864e9d1704a476c4dfd881237f2743c68919fd39f681486d920b121f643e835c9cd732dc40b81329c830ddc7344e27840a2d9a708c451009536b61c083d88117114c6d683b70772022a701c9f10ca5380634586529bf3114432b47418e821cfc4b64df590561fba6f9c33b1c6d)))) (q (q (ReplayFast.packedGroup 6 0x18f2882c5010be143de0f4831899bf1bd47948af595ea337a835c44515ea140a828c09f01420f726a6c01b1a99412e267863ca03f22dc2804ffb8b9e174457c8b1b1f7f16a41c287949eb707c439a8d3e9bab251c3f0893d17aa0e1482887948b5b010c020864087130e242d64d278b4e3752189c65907f2349c1894f2988161bd430e4ec78f563b1c3d74e2b9e7206842fc4de3980a2f547644db986fe0f621ccc1cb1b3d0d564af83550731361653c872b14f52bf61668d09161605ec05b8afc989729f45828a68987f243c4b14bb598962432590c0f7008d218e06e82f88fa7181431e44d189a2136c4928d15091d1d661bb82c706b5189e31383128a871ebc3d591710e4245ba295cfed0f5913be549847f8b462a0a23ac2c5148a448c513442b952610e4558442783e6378c1628b2d104d0f1643187ac87332f5473441e780362c820f2c381148d05b60f284c5062605b434687d30b661efa0b6c31303ca05b42d984c503ce10ac34787c083cf444c189416d8626079c0f2858f07f219643c28789084e0fc40b68475073105b634284190d1618a4262858f0cb205b487b908f2276361489c439987321a445da43998a861d8c3b0847f07323e547d48f291b722b52189c781062607942628ffb0a561d641fc86590f121e142c790a51c0e3fb4277895f0f5a43bc88390991c560f14875452b87f23fec189878503ca163c26281e7085641ac3c486590a5630fa646c5cb152914ae2959104983b13fc54149d1945e07cc52e441199322942189c31303ca16cc0f384c507f219644e88c8d2056415c3c28789084e104460e4c8d883245124e8c31303ca16cc29781e7098a163c1fc86590d321a9c7ad902b004a415c3c2878913a20d2c4d949d1991a44f44e84b618bf631724e8d08f229e0c045ec47d38d0e1a4c21547598d321a94215458b98ae1faa1f9ca6f145a2a2c70b8a5a873342943e98d8716c10c4e3ac81e483cf162c0f2c313228a42a43c2878103ce1efc1f980250f1216341f883f90cb21a6435286a70d1a407c4e8842b012644c4038820f17760794190839922a23efa80fc68d0d4e1a9434c83f3004a1e241f883f90cb2415c80f80932262083c1908fbf204315b474a501f8ada05020f3c1e70f7d36968528da515b1401e27687429f0f168c52e4da595aa2a4c5519021158d079e85487b7228a1e143c490a90d4a1a9c34686990b7e00941fc865903ce10ac038839903ca45448a0812512c237a488441e7a1521dd485491450f0a1e2434686a70d4a1a642df83f107f219646d28e9515e2079c8258961228136967038f87185e43fc4b08de91d2a407a0f3cad515262b3c55890ef0e56079c69c4bb5976a29fc56d8ad3158a3d3c3708c12976b1dac6d2893d127630145c8910f2306401c5da8fa8a2b717f48ad8cd6a307441c5da90eea3032e448a0517f8b462faa8a0d1410f5545f636c90218bfa1c743fc4b6195a62b1456b86d915a62b1456b902116c145ee6388a62a2f3142464e4adf865a2b7a8bbcc7114cd45ce5cd9172a2eb3fb43d55173993a1d843204e55874e299a12fc6cf0e3a39520dec25f0379352e7f68d4a9ae31b6c6b88e68a023404451f5171874e29a28b7c3a714c945568aa8a9ea2db242c36551458f12109a851ca63074e428a888c5a3153943ae4898af519ad400656987c314713eb61d38a6a884f1e042134f87a20e428a213d0a91432109a6cbc125227244ec53b8a2b14861c7473e4a198d1a1efa213d0a9084e3fec18983f90cb21efc35286a71eb6400403784c51f0e1dd429a87851f5a28642ee85bf08ae155c07f8c2f024a258468a8d969f5b1e147d68fbfa1fe04948258a5921d629ca7d6c785228a07a4092911093d3025c4f44f879eb60e6483a4c1d9f0e30747d68fbea2d72b3c5638ad9147e29b48b4c72111fd459e1388a76a2cb25846174427a1523fec2f784269ff71e047fd51639a3226128b0c9611bf614928afc95f17aa45227fdcffb2151286650c8554a2bb2afc51b896f149d456e57a861ca2b3454c54d5157a23e2ac28aac5a315b1454e2d18acea2a30d2c1784beb97d62f8a6d2ca81156228fc2e58da49c3b29fc1c9c39317c514ae70e852a9c2f07cc70b514f8f2a0dc464c8a42a29b0dc41c08a42a29703ec4b651498f2a1e4470c86db17c629f2889c6850f81442e8898e92a1ff43fc68b910aa28f2c1489987aaa28b0c640858320a2870e8c53751418f5e44f689e9098a27f01944b6831ea27b1cac881512f8db61d32748ce91225e29ea89dca7d0f32294a89cca7b0f322942062c0c5008d33966728a52a26f2db4495511194f629e48888a72a26b2a042d18a70a263066489851338b96297a898c1910b1944be3678a7c97b336545ec512d8746172c539512b86760bc2894c35b02fa04d2893c75304e61d2a778cef1146d09761b0835d05260972892c84514e5448e21c8cf6a2432a6c54a8c9d1505447e2d18a94a23b0b34535511b859a22d2060c0c1008d01a600d8933014e00740345119827e023288bc1db05e144561d38a58a2273cec1ad4e0d86ee0d825d7ce0d175d44462e587daa21f2aac84c8c20a21b0eb452e50d795020eb453649b5823e26d486b811aa2172a045678ad514da1cac582510994ee29ec86785fd0c41441e1d18a76a2070e8c53c50ef87462a0261fca7f0746) (q (ReplayFast.packedGroup 6 0x46044af8765129a238443c91e11a523c4c7ee84ee9e7f3cfc8fdc5a323f62f8c52f89531c3221ac37f8e1720c228c28fdc5a323f62f8a8fed15923fe473c8fe51ffa26a29cc8a785cb12a630ec71051fd8ae604941a6877d21fa168c8a7894d17221e145ec51fb929a2e444a98dfb108a0fe431686ff17b143f61b88a95148e47841d185cb0b52169c2778c21182609b44af88790eb13cfe54a91e10b96163c79f8c1302421b5c2c690fd0c5947e6420892ca1f3077c87c51f783b22d128faca730b9641b47bd8c2ea3df3dec5ec5159a39e45642b78174a2b30d7c8ac91e5a26a29cc8a785cb129a2e440548c2ea2b3473c092856f20a944f61a68082890b10b4278848486bf0d7c3df4eeb95623ed477550ff8ade1df21afc35f23de43fc1918acf22b2440c89e8bd51f36159c1a58baf177a299287fc35f23ca2b1c87f91f3869a423a87fc33f069228fc33090fea3cb47bc1af834b239a168c8a7895310d60c8c2b3855501ce47945218fd7138947be1af874723de30428f8c82302a947be8f78a8115462b1c5588fb50bf61424749896112be208c76582cd14ae0cfc53651ef869647342d1834d024a477c6504149829205528f6c32517790d7e1af90eba39e03ca1afc35f18234564875435f86be30445408aa3158e2ac47da8a570bf647ae284910d9d263b2c4af435fa39e0d7c5679159220644f44a68b91184203cc554435fa39e03cc1af5099850201ca1afc57318222a044d589eb14462a8c5638ab11f6a43bc2fd85091d2625844af89651bf630ec411887911d23adc02e8545059a0b4c16a897901ce10f421f8a6d17ca2d743e787cb054a20743f783bf1f8a0db40b8835f04a21fea608d1cf0ae6426489a915720b6168c2d485a70b960dc460986f70efa13be4c58a03196e205c8ab85cb1d26257c43c896118760e8c2b7915709de448421c87651822152a84cc78521313cfe2d18f87221a0b345fe83711e7d47a62b39054a3cf1e1453d50ff8f0a43fa595c76516560bca8e6c7852399477e8f0898313f629cc540906d14ee172c656914f0f5630844a98735075637ec61d85e91f2e1f142a24c8f9492477c52b46498f0a214223fc47f191e197c32451e586464794540914f0702254c42f8f9b069a2ebc51282e4a3cb0d3409251e1a3c229c28f1c5fb081240c28f0caa3152a477e2e58beaa1d729e48758acea3bb19b451a51cf8f02473a467c43909fe233a8edca4d0db229428ecc1051b25329e65389210ea540c6818852093f317ec4fc51d78a1231ba841c6d92105475653b8a2b22d2296289fc31b01f644fa89bd13708dd2bf61cf8afca3a710e467c894093f30b1c4fc51d18e422b628e7c75d0f7d2c665ae8be503d20e748808b18a35b345461d8a950b96404a6d2c7851b4941be5f280e720dd459e00d91aca1ef459c53e475d8f0a1d72875cf9d17d526d6070834b0ada26d2816cd19061d35ce0db8048991f3ea45f5447f88fe462c5f5464986e20e8c637898f140e273c3248a94922740b4518475da1521a9c34c86a50cb2381c3ba875d02da244c53c8a37157e2b245458acf0dc20dc464790eb149e10245728a9a922742a43ba86991c0e1a9432c891315022b5454990dd1b2a258468a848f18ba10b42a98ab092271d740b690a90eea1a6470386a70d4a196448985310b1e35cc84ccff11c3325345c88bd9a21e1cac5ec4d73a0ae10b47f889531a2a123c5468f1f21ed31a66b98c5c95eb378c47e895f198a00e40f4839d1bb1244e85486990d4a4734703865910a2254c4a68de91a2a2e4463485ad15ea244c54691430071244e4898a7b142e386484c864895eb2b048838038922710243708af5122547365518a71153a2a648e386e1193543de53d8a391e52299a837d0f720dd472e8868a70a3931cac55551c78e562a728e2cb2f185142c61938a548053033c014487d859a0dc4858839f10f9470e53e88c3145547065658a691c2e28ea8dfc1df039d46f61968a66a3772a6454d871b0de12d661eb83d9051205cc5ac51b986d6294a747c6031d1d46de0c68197023946d637590b0a3671e443ca8371143946c6846911b14d13ca670b8b2d19ed3c0e54d915322793a8653889d11d422972685cfcf06ee342a324c5fb0b461e544a98de91e5225345be8dfb08122d4432485210a521bdc3b2850d06ba0d6c0a581a91e05284e50991afa30e27fa670ca9519c22ac28d6c01d003e23b28d5d1ab151144468888ad4a3572afc54c9179154d388653c8a7314de41b464e48519fe244d482d8e2122210af609a8851057946a65679179154544c654984ef2261469e558915717c629ca6a9ced31aa5469607c8046a347240449387251a7e0a2c3a64029819a00a2676cced00713bae2848ecb1dd5468668b8940a33f172c691519d9b2a232452c519b8666293a8cccf1d0de63c2c2ee85df010d35566aa85b0a32f05940b382f2a32b15ac74a4f03996e3ccc7818b14972f18845cb87c8a3270b1c40f51918a1229725d3c0ff174d23166028c07118a22d28c7c36b06660f5a8c6ca73058e29228c5c5cb15094626051809f0bf1461e051809d140e10e4237518597223a4a62acc551d25460e19d8a6a99131c646444cc18a5214840678cc0a2a30b145de514581aa43e289ecbe314f144c65f18a6ea247168c49b5113a2de1eb2884c733087e) (ReplayFast.packedGroup 6 0xacc20685d10b9e2be47158974881b258449288e5081a17da686c19f0bed323e377880a881b1ecc1e6875280d72394769806a80671c8464786ef0dda0aec198865b0bf637a46208d150c4200cc4a09109200a0f8c2068891112a1fdc58a805f07560b2c1bf8c0c991f41646964c118ade417a035c5fb0a12196c6e2843f11ca24944b0897d23c201ac3fb8d0d196d0cbe3b48789065d27a616283a7064a47c2424c34521fd180654a8aa314ba2ff41808c988bcf03b40758afa89df0b3475f44b18b462e745ea8bc3108911fe3518cd4865f0cbc2f38a7f159a2abc5508f4f08fe12c4424447f955e3d3c550847f10910cbe19787811821138e300909b0f9632dc40d836d1f8a38ca197c32f0c06479c19785e709c6430a258c6070c0a17ec3b083710b461e544a989571bf630ec474884517ce33ec8bc8fff10ae17c405784b11d99138e2fd835f0b7e27a470f84e30f6e13bc647869920de378419f8dd923023354107506fa1fa2ac26f0c5fb191e1a6430187630ec241bc83083a30d3247ec4d58a2313d629b451f8e931f220cac6f08960a0df1b5c37f8c1315a9323e8bf8ac689c7291c3db8c8e865f0d7c2df85e7065e2a6c5548a79149e14244f48e1f1d2625844af8c3b1f02039c5f2911b14c90cbe1af85bf0bce0cbc5398a4314e2138c8378a7d13d2387c3908be501ce3bdc7c0506f867e29cc538906d0f6e2a0489a89e91c3e2f94073906f1f01138e5398a7113f6260c836835f0b7e29648778a7d0e420e9c3d98961187634547c08e210a8a10fc21e84e3165e28ac333863ea1df29cc53889fb13060d7c2df87470f6e2a0489a8c2f195a29dc34c91f4a1d7039c033c06712c10cbe2f390eb0f020cbc3df506f919a35965ce8bd5116a3594595447f8b4614245f1895312ae37ec61d882311d22f9c4228cfb1ffe25cc16a82d312f22c5440180d0865f0d7c3db89e91c3e16fc647910d17ca039c23f8ab121de0cbc02e447f97ca039c6ec833f21fa142487f8547119a2f54898843920de196432f877d08fe460408691bf041d44362df910d069643fe35290fea21b0e8c8868ab123ae2a4a886d0fd1ad20b347c38bea991f295c2d18c8ea1d7179c523878109df1efc1af857321d62a643c286991546443419f877d010613ba886caa30b7e3a4c4b0886b14ba0d2c70b8a2f09c613bc74450eb8c1e473247dc65b1c6a23ec68f45e78bce43aa762cb6922f1069e0d3882698bb199462e4d698a1222d44af8e928bcf47642df85730bce1d843b18d6913b62a6c4cd8aa914f20dac8818e93131225844af8c3b10f23e042a2835d06b60fac7d28fc5036a3b1270cc76115b236445494d698c06479c86186030ec21edc16b8d690f0a386484b8ad488ff2b1c82d847e9ad329c454a81250746138c6378a828bcf47642f38aa91536142453c85bf2219281618089ec8bcf179c6b487811501179e8ec91df140a35a42df878123c9138e2b780530d56138c2f38199031e394a8f5c51d05cd37ae38d8deaa2b3006c00f801d123928162df82d7153e0e8c749896112ce45643f08a83140a3bcc2b78345210e28ba76dc3250f920b9c0e28edaa3bf35a48ef87b71501477e8ec91df1ad216fc3db91e5a3d62ac28efcd690f6e2a8a6b4ce9d0f1a0b5c3a38d69226a47fc8f291de9ad31e146b450fd8f1a455c5f54d698f1a0b5c70c91a7024a0d346b4878d1c32214416b81250ae643f47444d698a1235a2903c0cf0b4a148a902ceb724062c6c79c80cf0a45480e37781cd169d47661af90eb94fe0b5c2b990ea9753142c5d44d53805a354a1aac6db06a9233e28488ce9dbf00848ec4eb9813e3ae25b0c65f16c13b0e1a38ec28b0f142c2c340198cc200625d4c02d175113e626f84f896e71cbc76f41a78082069a4d0c50916e5176605089a088eb1d8c23a43058bb20c127c8c43f1f21468e32d91a2884f0cc42134069803e01a275cc02b1d7126262d28988a3330b5c4ad4f5b8cc23d6a83cc35120f1420619e91989c1b0b1c7064d6f899235ba498c20b1261153e2d98530850b13a42a74037850a00da6b4c2c70b4642046b45201813e02841ef51fd8e0a18ba8f9c5cd23df067c2f951e187521cd43d950eb934e279c5668aa1155e29547a78509058e0dac1d18e9312c2257c4b28c3b104621e44748f810c0a181c87989791f8a3e947624f9b8b96393279dc0b104b92c2e840914e86bf1e041af4a218746365479d8d08940b21ac5d78a4714ba28848ac8b0b197a2a0c0738a049cef1e9473b80109443291c5108ea09bd71b643fc4b2d902e04d23bccb2d0c850d7e875834b21d61de48f990eb06be15540738f9b069a328409291351bd629628e4d1c90cda199451d51c9951e199c51651ad94da385c51f50eba1d60d7a668c51519a146060ec8d7ea2b31c8433291ac9b17199c0f9832b1b16347a6c4c1df069235fa5ecc6db19350d7e1af8bd915022b3c5518ab10a123ed48778e9318de2584549886b1876151421e843f22b23624536515997b22b3c5588aa30a1243bc6378a9301520d7a6c4ca2313d626ac1668d890646020a79fc1bf05f12f6660887bf22b21e1479f8a730b962f645b48e209e7f473c1af915923fa1e142b98f3f067e1df48c084ee902b205407751818b4646048e48392a303473c28485a323dd13be54a8a8306e20e8c2e58bd918de))) (q (ReplayFast.packedGroup 6 0x110e400889d0a12215c2a28ba3001e110a71dc0730e2238ea942caa117d24a0c2914b8f8cba219c5c78c28a507142c2848aa4a50338dc10289f49d731a2431640e381c60d2c2b68da7023d20d64638b9d114a238c2388eb90bf117260fd8831106a1f1c04285130b9210ec2a24301985e0c048a750e387020e9c64c815521c6256293fc86b02a924fe49f8e4ca1a30cb48684f358bfa1b6479a86cea4fb07843174bad92da01945d6527b8d164182497c6e70dd21fba453c01f003600744974309914e0c2231ac3f90cb218d293cc01f24791b3648586cc8e171c2c3af524997aa21e44289248a4ef1a14326472595163fd451b41f78e4a07da93ac1f3046149ce09a8360a2ff006c8bf527186660cdc52384a3145d327e85c8c9ea49b077c1a382f084471914184843d044534fe15c86df0e9907de0fb8d3ea17f08147464651808600fc32889ce856f1b7c15b874c8c73010c01f8639139d410675c847093c327848208a3c8cf719ec56b8ac30cea2a3a33dc67b249a2a4233dc66f0cf507763cd81dd00e517362e690bea4df17f4683526d8d0e27c25d6cfcf175a3532935c03f1745305e3ba8c16a4d319d455f4e859d0a32aa38ac4ff086a32ac38a85f69bdf1a5c6f75267983a2a7a932c27f0ebd498e3e68c32a4c30d0402982be9af327cc80789ee806f00dc6bc4cbfa18a32fa6e0c6a31b81497e0ec8632967b2cf459f525d921647c225ac4b5095e17c292dcad50bfa2b1a92cca6f14ee2d8453952578b1e32ea668ccd1116949563b2835ca4a7015408a5249a492295a928c1d70c5d493e32e866915111c560cf897489470d1c66a428389ca128c3168715050519ee33d8a88a49b19c4562524b99ae29ea924cd091501491e5698ac50dc22b6a922c6750cee28b2921c2031d19230e0d083d88fbf1d2c46187dea0cb072c1b582c718193d0683284c29e070e047814035870200d416283251e8149066688cb697e737a45f94165834a05940b48534a47f035c29b4d558ada3a54070834b1aaa15b41a58ae502da1df2653c43909fe329a8aed15d14f148f622a89f0a4772d1478781e300e2108a91cc205068648de4fa8e36a46b29bc53e867f145548ce36b862d214948c61a58994a32f465c0d2522f90d6331a103c2070039353e6a787aaa45b0e9c536522b89d213b4326521ba4362a7a8e6d1cd14d948a6547871d151947361d391cca40b29b47c39204a44f27c40438b3b0c9d48961548742987f1b2461f87aca4472a545fe8a5c87673ed45588a6d07661512910c0490096194a90fca4d058a298a300c601148d4876329864d054e1d0a90dc71d153948661d38e7ea33f172c8cf5215868638da8cfcc6b233d2d0654c8aa71f523da24f8c65313e21932273c69508aa2d0490a44e589ce139432652178c9e13ac329521588aa012432951f18c061b2a8eec667118547365638ad9147e420c56a51cb959e29b452b8a3f23a2477c16291c783e639fa75ec2c51d7931ee63d8a8923ba2afa8d6c3a71d3513060128f0e85070a0c31684c100e546468c88a5e9f8f05dc1ec42838c620a0c31648c99fda2322781c2c5064a432a77fc34d1d11352e6a58790923b471c54d48ef923a23ac49788ef126a19b47e34ea1933e277c50b87ec9c47265c4eb8a0f0fd9328602580470ab512062b1908686bf03fc1a291cd1e150afe15f820104950cbe3c4835f0b7e430c1978ca10f6e388c8f884810d32087a240c21f0d4a0154617896112be21ac5ea83f31d42159c1a584809d433c0c5674481985e2594474895f17aa25844358dfb235a12048e58a2f14ba0cac75044818b4612042f98409033a3bfc29451ada35a2a028f8d0c324260cba650c32f0f120d7c2df90c31c461edc909908f024a32845158a5921ca30ba711d0c3065e484c71191f0a4271a9c8f451f1865e01542b391f0a4231b84528520f820e25b2906c7950f264444370905aa3d70b141c083a7064a2ef45ea8c07116a47ac3ca520b8b461e4464c84110dc22932904d17722de1eba8bbce4d22ed4816536850799322902261c48d0916130c28351c1a38229f2699d1cb1532274469951ff945629dc47f8a58a3f71aac8f44e238ac603fc1a280f31c4647c28faca6f1fea28aa8f8d08101fe0d1476f80e4a3cb0d0c84351c9a3922b2c51b867f151538d671a8ac8a3c335647fa5101a202123a71acacb146e1b6471a51df864a0cac51351dba3b6294a663c325198d47665318a670db229a28ebc5f7182a3932886d10d22de44347268e54a39b021c18e517f808e012418e4d35873a34d281bd0371c993ef60ef8fbc91170e9c7388c7115f23fec58d895903420e1444550d39bf6208c29082d1059e434a898c2d10f95446e55f8ac3146a199c851510d9fda1eca87ec3b902022f925fdc50917f503d606a80f5018d1c263848e3a8e2b01bc0368714a1df01b40f0879aa0df0d2c1c6505f8d4236221c6c38b071a0bcc0f080dd00e54166319816d0c5d3f161648ecc9d7f172c2d185091932254c4a689571bf630ec5c888e91f2e3ffc7c08c7123e63b4c5d14e2b89fe25d43a947d3887a1f4a6f0ca8d0cda28e26e2c69904f5069e1628325034e27a2696c7470f7d10fe32d85cb0bf614246e2843d087e37a46fd8c3b1a2a480c2549205240e3e047ad90050fde2be4074c0e90f950ace47289250ea6) (q (ReplayFast.packedGroup 6 0x23a47b5812318423b4c14d839d097e488c5f28e37191512fe7d0853d1ed221143288f23074e110a248c68d020201241c1923109223fc479e842d17d612fa030c061119912fe29e8a7714de29c48368b2289231a34024810107061e541b482f301921e1c6ab8cfb17f623042168b9110650ab66d5896c832727d418c410d8f2a0f1c3d74049855a0cfc1c1804881eb2ac42ca8aa480930ab43db868d020248e47638789067e312407a810d063a2f94024820b032503d69188c490ace0cfc17a907513650126624856722ae48c47638789067e163c18e8be5041608241ce8e1f077e26cc2c680f501921e14248804907ea193438c84bf15460eec0d19161184112fe888905b167a2142156c68d097e47a415646498f0a2b52156c4bf0f6e1a345cc81010ada3b1c3c49135122619241dd83b31f6a10b41564649897e1edc3468b990ada3b1c3c481010b46488c4af8bd50c91244e7c38a6c897f244c25f48f797221f9243ecaab0dc221f20a0d0e911ee02343c48140922715b40b044d387e242820b0c68d043e0582156cf3d24b613ba0b0c9130f1204043db8ec7083a3a8c0b08aa7152a297c9188c71150a0ab44b041618202244c3c48ea30f6e38944df897f13ee29745318a6d14c248c40b08a5b1842048c20489a105360eac26988450fee37ec67389530a0538965fe816192ca23a44af8bd512c230ec6fd8ec702021074346834b246201542a385450be6039c216819d1e7a0454064816107162a8c6abca991bfe2a72489c101122648c46ab4913974a244c3db83bb083a15cc83691910eca389454a922315320dc419585150b9625844af896718262fac885886b10f21f8437086f70b5214cc5ac835c9c4b0eec83687650a12143c2d18a07139e469c1c98beb0656254c2e785d110d6147a6abc1010d1a1edc6fe8ba50b9630844b0895f18762f542a2842d1e7a355c428925b09de2a026fecab1154e447c54a8a851bfa469a636c5cb18d936662e98f689aaf355c7128a6c82c3113c0b0441d883a4a0c54a4d5794ba298c5338a2914b629b43c586790812456a5d2c3a32229267653b924b15011e2e74d8a6c889f2acc55e86e1156d0e2e1a7852503472a4c2048ac682c32a9420e8ab3152e28cc55b8a870bfa102433c8ba4827f0e9c530410182021a341a5918082031a34080802302c20cfc91c81a31dce336c4ce845107e2113c10580550c5a49e409f87cc834704043ab81a282c304041c5845102020e2c1f88160897f0d2c806438b8d1a49dc948838a82c31a3408080231b3218b43e6875701ba336c10680930212058220ed2831c850e2e84f927682c30d2c918919724a50406346922102c2040409c80f48203058404980950f6e105c346922120be43bc3e680730c5a107425f84551e7a194c10690fd02021e2a0b0c4170d1a417c877828502c21f34039862d083a437c714809705810a1693b873b24d905863469221082e0d2c06c806f0f6e417c34690ef09260bcc1c581611aae026c22a8285012e13942c682c10f161bfc7145091a33a25844358820882f1a3410f41a38d1a18b439e873b20c243bc1f88413082e007c329805500e6083419f813f81f6068c06e81148203040409f8be5018e424406c84c500e54a463ab90609eaf1a9c5cc4189858a3d5a0b3c16703120692917cc71074e48bc4b051db8b8a29828ecc5c51a3943364408b91110a21ac6178f2f2199444e7c591e8a21b1e743174f5786d63d5c65e502b94fa29dc4a08a789f171edc2af86a10d561ddc34a8ec31f1603fc78f8c75209a13a44ec854f20f6179469e83bd047e0c7a7c5c65920561ff45fa83f9209a039c3bf8e07221a3e2c949510d9fda21b4435890112c244342df9057085a18f48894f8b9fda4a448ec84ff124a24844518b91221a16fc7c59056a05719642af902b0aae154c07385bf0efe3fb4886896112c621ac4939291252647668ec8a4d23b6298a949d17114a6331c53451d9a3b23362948ca4514b6476e1d38cc6a3b3476c36c91d91caa331a947c58f17e940ae038902b0f3e2fd288bd11700e541362af904d16954a3604a819918a7314c82b528b8d4e1df291fc56d247d35ee3768d7aa513227c5cd82e2a21307840395075804a3f960db8c769d931c1c6194db1839619cc3758db097d32fa45504ec79cce2af42c88aa29acf11f402a461fa136182437c424184ea0b2437c860b116905261c0814884770d14070856d196a1df411d824106324a2408f412d8f7e04b47f241eda0ea03843d38011083614ea0c3c695247104b61a285110b8214f435a8d67173a4a1c3be8659025a28ec60890d51ed904b629e8d67173a4a1c1a28c050efa19642fe81ed0c3e14f46b38b9d250e2f541a28c050efa19647648ad9111e061c2fe81bf03920bc409684a70021322e0868dd9191626ca6b3c95f119a14442e087af073a359c5f241878a2217040c341ed8c1e1ad485286e30dca14442e0853d0bfa2e744479287025a061e7ef878314f904b619f85c11346278c50d82150d6a32dc3f7812d24624a2c61d89611d8d04b62e089a313c6286c8ba8fed1eca2b2c4b0896703d207b40f88d1506320c7488487d3073a039c3fb87cb033e04b40c3528b867e01543f480e717ca0474944d1b7232d4a1e2b9856f0ada2a3c54f84090b223c1a5d1cd591b2921f652f887d14e5) (ReplayFast.packedGroup 6 0x3c7407f8d0f031e27f21f3d0bf0c3e081478b8b3b032e0c721ccc6750ed50c4e01f804115de26fa142c7ab05361eba11fc4ff0b2a1f6211bc50b0ba6371a109ca6914c6196c532412b825628ca0f3c4c70a61050604b83c0821f2aac8418a30814f0cfc17940699a3a019662b8b268097087c2b38dfd0de603fc11f8d670ab1011654486d91519007e72d8a98803b19dc1cc401b8e36477200cc01903ce2eb449d8b91008a007c00e801b12da019463887af0c3224d2022c01f003a006c2df85cb194100ee0f987ad1cfe25843b18212804f1fa42e98ef68033043c8ac801d0036007c00c802700d2029c390801b003a007c00c810f22b201a4053804b008a00ec32c814080d31a4c910403b807624e42e5810f22b218dc3d589611bd201a468a823680d300ec49c8019003a007c00d804b008a1d842848511126e236c2b484c30d3e23b403483130a9d08de01d89390fa6172c087801d0036007c46a887f12da01943d58f9112c230ec2a382370c7e2cbc49a8345063908de8ac8019003a007c00d804b008a17ec8b3869f028315bc261410f807624e400e801b003e0064013810f1916029a087c01d0036007c22d803b021e139c475410f803a006c00f8019004e012c93688ed0ce200ec49c85cb021e47843d5403b8ace00748604019803e007400d80191d5600ea00cc01d003e006c02580450032456435282370ad2122c14288db02ca0f9c3c2814087cf007c00e801b008a25b429785e2850b007c00e801b046e00648ac86a5008a012c2b4848d09e23a6c4f287e512ca23a40d58448846f24e400c91590ade007400f801b126e012c022801922b21a9474d89e50852123414284f1065e28342c882370fc900ee00c9159003a007c00d804b12da01945ad8563065e17942ac4019803e007400d801910aa459c01d852d11d500ee00c856d0036007400f8eab1272012c42a9167050a029c21c86991d3627941d381f300763ca467b88df120a21c44c28fcf15ca1084837403b83e619b41958439003e007400d88d510fe00ec3b087630c0e180c3028827114e21b443786ff107a2404412862f0c86152486d81bf07ce179a42ac60f00323a6c4f2801f003a006c2b6885512721edc4998bfd118e1a9c82a48c78036007400f80190ada215474d89e5008a35344da90e51f9d006600e801f003624dc5d0868d065e283447788ed014e3a6c4f286a71a9a1124285832b0bf6102400f801d0036235443f803b0b3623fc64b852123c61ccc37a88c1118e37ec1688b9116a62ca441e895318e233dc80185d7086600625d0c01d003e006c49b88ef11da102474d89e5009601943db8933224627a446d832f0f12195423188df1a1632224f4c50b174123be00e801f0036116c02582850d320cbc50689e91f9e36247c38dc51d36007c00e801b0b8a23ba7c3c01d003e006c49b804b050a0cbc5068e9b0f6e24cc2cd850b13ca0fe45d0c52111ee23024f4c01d003e006c0258285065e283449b89e90b3611224f4c01d003e006c224801d003e006c49b804b050a0cbc506850b1d3627940538699070227a43018b45114e06fc6e287c907f22e824f4ce9b13ca007c00e801b11aa21fc01d89e89dfb1a3479e4eab8abe215274dc345003e00748bf4149874e0c941628148975b007c00e801b0ede2b8c19b8333175a24d2650cca112713a261a484169c871e1c56a4c6398c61df2324c649157903e629b84c51c15011e07e80f9040e011a618cc31193127c62a8819913e12c5e91589f10332155a2ffc3310576072c1d38c71058a346c4b08c0d03d637a442f882306fa0dfc25482e90bfe2c5a5d4cba90f5538a620b833f02c138962af834b01c6038484e4dfd869634f4785818d232d32a63388a9708122af47638ca89ba70d242404d459dce33a66a286528c3f3c5c22882050d16485c85f8ce9244238c4151920e8c270d0c744458789321cb4364424197aa2e742858c7f0f22148413c8157096e32dc3ea805f1012225448c85870c26034416e82410c3e22d2309c00f0166184c2074587973a142c29084b7111e10241fd86f90482034405980b1116a1af42c34241973a148425b8f9704822c526abc00f0162161c82184d7093d16ee7058537084216ea675c1a1029a0f7a670cefd12c932365328721090d322e390866518d2172c3b08d90967b15b40718d551d323a54591c4c50b75118e1a58417882e0e0c2318c8d16461edc2318fb5020201241c182d724623ea42e885cf0b96462c50389cf234e29cc6fe840912a625341d183710eca143c6fd8b9116fa36541ae835b0a52052c14a8eaa9647118c1c187b7201a012408087891d46158c3c3883312261e444a98de91bf6171454b8a8715662adc6e984090bfa032467586229227171455e48338b8a113a231c3830d1a118c419821f152920ce34687b70706118c4198dfb12a6244c10f91a692271a3408087b70706118c10f8dfb12a62a9c6708787155520ce346810100921edc2318833082e2a9c48987891e0e10249188a8492272fac5394833843e2ac2248c7891579118e08087b707061a34024853d246212445518ac707762a4c0d187eb1182231c5ce8b911736223459488e31d263da42f88a81085a118c3c48f3d157a496c56a87ab0b021ae430e44918202012480683830a7a18dc2488953129a255c6fd8c3b1722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a7c3df840913d2179e3c08ab882ab0d7c5348a53058a159c50d89e313460e9c19285e709262b0c8718ad902aa0e045de885f17aa38443c98a9f132247aa871cc8b21bf1e0c89d45e7869a0d7c2b385e69cf705541c08e7a8bcf1ddc2f38ab90f1244ea2f3ca3b14d2294c19283a7058a2ef45ea8c070bce2b0c0e587c922760e047d9c78315b1179e2b98a6914a60c941628a1b13c6268c4ea85e70986384456c877f0b8a1f94825896101ce21ac2aa88270bca07a404988da9c2332640a4858f1f65179e52985e72275275601284511a89179e5a281bf0f0638443e445518d2611342f38c1a86bf0d142b38f1d15e20d7c4ea855086bf159c57884531e3a066c1af4e1187022b622a8ce110aa238c286dc6931b1132562c884090cf232525a4d1130f7d2246448889510861fdc58a805f1692171c860c5191fbd352e36d8d4aa1430384845509f8ad217ba775d28b21852d0643e8fd90f024374370872b21861a9c04a8eeb1552157c5a0877d19860c8c1a18b0114ca45bc5ea91509dd721f43c090dd1fb21cac43e85cb0dc2304c3c48a789ca7430c3538d7d01292d062af8f5690fb214404a44118f2a104462290b490a315b4300c34d21a90256197834d132a0cbc34a8eeb0c02308c04a4601840633d204ac095065e1a5400c922b065e1a543c480950032430c7448781174a3bac60792170c9a139442881e9085a1802428cba52492257c43e8e52812b0cbc1708eeb0d2a1e243c090c31d1202542df8c2f12be2f54428920524b62a041dd84ee812b02545d2864f0c9a07a4216845507ea2d04300c1210b1a163c300909f12be2f5463691a6a13f2ebc5d2910f1ca630bc2fe8fb510a22c2c4a9919110d6261442e4b41974a4924466895f168221f66178c2110fa3ed2775c32f0f121e0438c90c31d121cec0c38eeb05c3159c07e82e09dd746744af8bd510a23baa6c4cd89183542765d283c49dd7496c5518a811dd6295a842ce890f7d41be5428aa720de2aaa83ac4ff19c141be8be8aaca0ab049481a504b94d248bc529503594f629f45158a6f0e3a43646ac82f8a04b0d0c86a4ae786922b9a811c4510c994036812840c9d0b19fc15d86d91d0a40a2805d00b0f3207cc515500b8e42486201dc637144e3e3c1d3803a9feb0b147e7c33121c53f3616283a7181936c61988b03070236c44a94f539cce3d4a7e4c3ad1f913f062c887a49f0f03248df4f798d4247a26ddc4991b753d8e16387669b8710e46e18c9c9ea3146c2c88b2711822e445cd8cf31c413cb62e28a969e532ad42858a9a9e332a1c2858a829def2acc2858a989deb2aa43ed8aaa9d7b10244f4486d90da240441e8869180a17ec0f98cf703963c242308fc093f32a9c5398a49146227e45544eab953229c45178a9b13f2291a4f4c59113d13a6e525850b148d3a0651582c7144d396e1d18a749ca730845534e1d947228b48118a30818f031c0464e0994ce1f9455b4d9b9552174c55a4d898ac61a4c2268aff09da237a384d00b12491a6e34d87089ae728e43708a3499d333a43264ce199c23a4a42ec5cb1491019e033885c858710b41614d6f8b82366a6b0c0dd1f9931f663e8582974719fc5d14863804a47da3d2c5c51df50b0e38c8ee6849b077c93d87110f4a218a088c42d043e2ab41a591810f063d8c2498ee70ca6343c15382c30efe487404a83bf17ca351493d81df049a1e940884d4d81ba0cf417940d981b20232687c71324f911ce2398f2c9a1710b470042f98cfe3fd2088c11105f132a688482f099431bfc77a4ba397463fd2645c69523d132266ac87aa98d7081434892368c8f0cec4fa8df28bdf17bc3be44c1a42e194c63b90df09810ed601280211ae6191c3174017876a0ba400b82ed05960dfc8424c3d8cc21fbc7bc908480970d1478586f3187a012a391c65b0e46412c3a54141812a0502113ca4b1482292452385d30b36089a200c7c708022c6a62fcebd18e1305606f816f0a6927f62b6834b01c2046a261c4532456415a22cc56f00a61aac0728e53004627f404a8459098522be2fd8403081600c468a850b184a1c844a088230b5a1eac0d8895f12c6223c48589272086160480b80bd09aa1f2c42388af093e1b6412f8b4319222d225d6cb271df623048c28a7c974337ec5b4c591164d2cee55c8b2f99522aca594c39d24292bbe5658a8b00d22afa574c39d1c6d2b964d189e3112e2ae2502caa50fca2a1460a8a04941b1c843bd48b1a3e617c409984cd1161225e16287e513d22624917896112be3b3c20180eb1876102444b4a059a3a2ab24f8ca83152e2a5420e90af1ac232724f2ca4522f229224b6c5c5194524e60b18072926f09c47b18c28926b3d446e44933867e364c0498197041e3762477c595206a3942250c78509421b52476c6051e3123ae70e8ada884b1094574808c91bf155c4f88552806f14d401b8d6e8e071c0c55948db8c9e485c3a148d58b222982381c66f1571131e0cd8e0881231c7456b408f8a22131a046c08d0122023c00c44bd8f22174c50240ab8e7201c4381875f097a1e1c36a80ab209d231e1028691209d229e550859b15751cee39e873b003121fe5598673146521be5c089ec90ab0cf478545e78e323a022f1c70718bd15660db820c89cf26045b487e8898f174c635898088930714006801705ca055c76b442980a6) (q (ReplayFast.packedGroup 6 0x364e27f8ad889c700b427144f99eaa13e267cc2fb219903961af80e495cb0c945724cad85f6424262ec271195925c65f3897097630c947e647238bf61c8a47dc5fb11f521b633c886c83130c940c444d3804a134a0b0ce8902c12eb62fe8dea95e7009476c45878c06161a0fbc65b2405050e7448e2881b7196c0fb408d81b6023209dc13b011904e609c808c827b04f40464105820a023206bc0d70119035606a808c8187030c04640ad815a0232011c02302850086010814295cf16448f74a8f9ab233624fec05315e526d655e85c11561268e3329012926f292c3cc8a7491631eac74990fa8f473dec3d5473f94523b9452d45e78576101671e8caa87a7327454343c9824a29620c5cfb5159e47445588a931c3233e462e41118a120f4a052c0190e7e029207bc18b153e03dc54783c90ace2ab4088832f1572164456584391cda23345ce87eb080a0fec2e08c3b12c223944478bfb0b82164428590430b0225e47268e93016222c21e4c11103160cbc55c8a9f01ee2a3c56587bf079229a42c885c50bce184c56187831759179e1e48a69068a04440c5832f1572171454f859101ee2a3c565805501ca2ab421c82e317f630ec06488e520fe047a1e4c7bf0222062c1978ab9153e03dc5478acb05f645c40ed87e513d22ab44b0840910d62b0c7bc87832381039607f834500aa3b7c6fe80e483b7174c762898083171efc2f381db0316294c1e48a69064a0b1407b8a8f02222b2c3d182e3155a47a449b8a3a8f4730ec4b087e483b7076c0c583c901ee044453483a714a60c941628acb13462ab428885d313021e8c4af8a3b0d423acc56149a3a09a039c2e2904a884b037c2da853483b715b42128ad90a9e2ae40c58a53079229a40ed8a3b064e0b1408889378b8a1e8a262c0c91e0510960ed8a3b0316294c1e48a691436278c4d184250b1e3fd2212c18b14a60f24534856d1436278c4d188650a75076e0c58a530ada14c42968ac302222b2c2fd85370192163c1e48a69058a109456c91130a9e2ab40ed8ab8884b062c52983c91e0629a20edd1710a81062e2b680e10a6e03dc1e48109031603841a5856d196a41cc57381db011a105460a8072831715b40108023247e451474a81df098a1092084c0e10696015407181091c4a26d4210907321320bd2084c9fd069615b46a8818b247e3a6408443c9879215b449b8aad13b23c741a2877d01ee41ec3df8d3d1f16015249bc0f702220f242b683450efa196429e87bf1f2a153c55c85110efe3db21e4c56d068a1df41e486290912294c08880f7102a2ab43138ab90a221a8432c85d30f3229f43c38f6c8913038424443c9822203dc40a8aad0ada0d143be8659151e2b2c56183c90bf63e542f38acb0a2231bc1818dc287932b0c08880f7102a2ab41fc8a8f15960f248528fed17610f2607b81110ada0d143be8ad91586205455687870791205607f904c87930f242df85d310290f265478acb0872197c53e83a307921e1455c43c98a2226044b08c3b1a2a15341e489369acf3ab44b0496d8b2a25b2666c2c50bf60c9c3308f26979b07cc193866120312196064814889bb0cac43244458bf607cc195879512a625646f48d150fc2111468f8c2907b20f5c26e81a11ff12b9693f898481ef3a7407b48c586560b1466644e38b0616040a583e5162503de0888ad909c62ab48fd8a3b01ee294c10f878314fa012c53482cd06561e8c2df85c5102b473c55c40f795b2138c55691fb14760cc416b856f02221e0455c85c5102a0b1453480ff068a02a407b879d06360c7407280f315860e740f4804d0cb2072c5e687ae902b2b640888781157217142718aad23f628ec198856f15961e8c07f834501521e7418d80f315862a7c1ce86590bf6072c46290c68f472b2c53491710a863464592479d81fe0d1457888151ace03ca271cad9025a138c529412d8a7a15bc0888acb01361e0c5618a7d0bf63e54749895f03da0cbc8d8812d1571138e16b856f09c6479486f40f7804203dc6c944e394d20b140888acb0a7a138c56185fb22e215042f344e38ade04445658eff015228ec53491711f2a07cc8b187ae82ab367420f87a31dc21c42088c7bf02aa3e5408888c117221e0c7498a7c8223138c0aa8f9515ca1dd47088ac30f7e1e7454f8a5324620554556878314fa0e8c749878118da258455c8111187633c2708cae502aa138c3ce8a9f14a648c45478aad08124a1c3f58ab90f024552572c15509c61e748468a9f14a648c4547834b155a124c86a8ac300aa10243f5852522aa0324845839705e51e76529834b24620554556856d10a23554249805515722b0c09689b489c705542718ac315ca430c5568ab9153e2b0c34387bf0b221fac1fc879d0c592b9616b81550ada2144249834514d20b142498323155a2b940f490ed104d2b963438cff0981138e16b84e3153e214489d8e9d1f65205618d811d023646dc06f81a489c7138c2048a8f05ae0554556899518223e541a2913b0f3229a43c48ab90b222b92271c155155a142416b8a1b13c6268c290852502b203347ca8eb70b222ae43c48a7d22760b1c8dc83a31d263044636896112be2a3c2188c3b0bd2208c43c8f810f9e0d740bd84e3102930c62d18c31108933360e58e7a90cb0e04162886482ab436c1af8a690ace2a3c0aa821f199a1a1c02a8ac31c4a) (ReplayFast.packedGroup 6 0x29bc4a98c01073229fc435860f0852102c53a44298d2a290c43e88c7209e104e52c8baf03d20c94413440b92a630041cc8a7f1bf61654593885114e10dee3fb88dd0b5d0de626f828f0fed0d5633884090dde0ae458389231955072633886ef03923d7a184c77f15010bbe28d850b0b221484291898313f61edc540846305de29bc20485ab14ee1a64184821f1c410c262c8850b119a30ec5ea888f11ca37943ca87910b0617cc13c80b102e639aa177c50b0f6e2a0422d85950e8e260c4fd846314f20bbc4608b9d1bf6223447189531bca16042f887950f2212b426682791b9d0bbe3db8a810a16165429086a508b61d1c1778309129a255c44688e90b0217c425a83e5099a0d3e2078e5d0a010c2653b8a810a1616547b942ef8f6e2a0428585950a420d3c28d845b0e8e260c4fd8eb708060bbc6ff900320ee32dc40b88ab0612223c471895f0baa354a184c50b0b0616046ab81330102127a177ca710b36142c3a38953129a255c6fd888d11d20d3c2908409081617142c185810162052c57385f10266133428088bb10390b7e2df85cb1e3e29ca153c5d102ee17ca120cb9d04820d3a151c3410407159421441ff8596033417441fb8f6e29f20ccc6730576332485c8c9f0fee35ec6eb40a581be1c443168421083213ac03940898aba33fa01bc6590f762b5c01b8aa101122b1433d8add13c2029455781fb0a120b341d6819915761e143c08ad315b61c742fe83550f5906662a089810bfa18444af8ad317aa1dfc6e48ada814b306c7138b670e3229ac0f48b0512c221ac18880e71ee9022601b8aa10cb21eec56b8089147a199c33f8acd15220664052877f0f02343c5698abb1c761c74285814703fe29ac16683ad160a25844af886b10463d6443c888f0c160c241018aaf089a33a4329918103d232ba101c71d160a259c3f0895f111e258443589a713ce287c2e9895d065638541b681ef1b76214a0ffca911a1e38ec1cb8d4c814b19640448ad7147a199c566867f152200dc0cc87bb15b607fc3c28abb114e080c53580a5155e174c5f542039542142c56d865904061c643a48f85097a2aba101cf7b160907fe56d87bb15ae2b4c38e8bd8814b11343298c1b054e33f405286d3020e131c317862d0ab60c6c1778413032a031a0ccd0f50f75022601b8aa10cb21eec1a88ad701122b343908665152206643bf878515b6229c475419995ae2b3439087bb15a6180c0cc847f20c20cec36b8a6b1b2a326c166896115b6208c3c0850b157506665668ad30c062b5c39087bb06a2269c4f38a1f14aa0b1c0cc8adb1c821b6c1bb895312aa25346b88823121e2e4412c8f7f1d1e45d429584d71fb5066616387811576142c41189611b29022610a860f006e2a8432c87bb06a2269c4f38a1f0c6e0224329864d1e2e07a4101871914d62c1416683ad12c2257c73f8dfb10d630ec5ea887906460c4466a80e714aa0664569921d200e39047ac84cb0ab61e04557841d1576174c2a080ed01d6182c3e58b150ff6241c12b868306b60b7c7b4845f0a4906663bf878515b6229c5ca40898f76022432c837b14d61dfc56d87851576128c1bc40898c6e08543078037154219643dd89a713ce2b5c569871d0112116c2268683155e241c284819903f70dec5354199905e111c2258215059a0eb4582896110d63d64411860b162a0a8c05683231b8207540ff84770491022656b8ad30e3a18dc10a8037154219643dd8351134e279c57981990a7a11440448b45015a29ac0ef82cd075a2c1452a896112be21ac7ac8bd510f2223c72087811576142c765860b0f8e2044418830901e20c440f481fb050e236a184c5d7025e1b1a151c637061239fc3a1828703f5066656b8ad30e3a10b43dd8351155e0dec5358b0512c2257c61d8bd51b32187c55d40378cb22b5c0cc8a910cf6199433f8acd147a00dc151837b86824a02151c7bb06a22b5c53583ad054610b41bd8ad30e3a1eb44b0895f18762f542aa861f8f02128c7204555955e39b455d44eba4a2035a1bdcaaf0f0a023c55d42a38f760eb416686530c9a07a438c8e7f160a0c8c4b08cd510d6261452a403795ae0664548867f147a1994566867b0cb21eec1bd808914d6158401b808d962e154a01bcad715a61c743dd8b0512be2f542298451006e3a3492181ff0032040c2aa819501ae031a01bc743054613ac830808d006d13ae3a182a301261eec1a88e410f0246942f2855481132b5c548867f147a1994566867b0cb2308c044861f09d648921bdc67f147a19643bf878515b62aec74f85c509fe34746a088e114aa2e4466a89ed23050de67e48a54833319641bc8ad306f62abc2ae8cff15ba2dd46f38c1b03321d021bdc6591c320dea09cc139018d0dee1bc8ad30f0a2aec2e9877f15b61eec56b8ac50dd6304a1bcc6b506f62abc7a7837886f7196456b855d19fe2b746428de7245648721bccad70cb21b3c4af8bd506f229ac70c86b50cb21eec1a88ad7158a2b744f085fd25020cec52a8e41058e1e041d1854115750de656b86cf12be242c5ea89610e3a19643dd89a713ce287c1668e1115761e0456d86db1c4a2b1465183790f2617f48648b3f06f6208c12c84ab2481389632c8e189c231b3c4b08e11158a38662b58cfe9c231444166902e81132b3432c867f0112194a3ddca7f0f061eea6f5c5fb1b85))) (q (ReplayFast.packedGroup 6 0x7bc1bd4305802e3324442886b104e0e940f48b5b14e50b7e0db81e28467116c3a38017082629c44289235046647d438e870114f508ce2098a71060a13fc3a3898313f6270c492892b125a37a4620885f187623a43f082ef12ea116c2098a71002e21442b68a2b00aa48d4184834506be0b7c2498a730bee29dc0ce8d51023e047452190cf0192039c19882331cf211842a54309802e104c5388851145629645d281090656290c81a90e106110c1622d87470e4e135c91a91f512421c9c2e78b911a46296400b830506be29ca26bc851002d104e28d859103f644d2177c5d11a1903a633884ff12ea38ac3aa87290fee35ea00bc2ef01d21d1c00b841309ae026c52144d794560bbc00b80a914b203a42148a7881d3005c17780e9065e29d4538898313f6270c53e87b70b8a2a042cd80a9185e117e120895e85df0bbc53e845f14de03a41978a7514e229e42668a73082603962b380e489533e1c29142ef81d20cbc53a8a710f6e2a042cd84a90b8a0bbc4608b9d1bf62e4447189530f5e135c2f944a994de03a4538832f14ea1edc540859b002e1a6422f8a79229e254c61d82e3068a03cc539445f81d229c41978a750a16005c53c8a590b2212a45218baf064a140c53e87b715024534585845f1ad9140e53780e914e20cbc53a8fc114f1135e1e38c7e899b16446b744a994de03a45388a59065e29d453c85c51f821f9453e89611bf60bba22fc603037e328453d41ff833a34f2074c0e9095207fc00b845f0f7d12a62b680170d323fac0ffc0e9002e07fc266810883ff29e40748a2b03fe29f452c8a4308531c8421441ff83fe290c00b84a9099b0d2c4a844a981d207fc0848a4283ff1edc5408a7901d228ac52c81f314b2260c4fd89c3174a2b92074c52d002d02668268536802f02640ff8a77002e13345379069145603a453c8a5903e6198453985cb130627ec4358d151eb612a429980ed01d61f1461444cd83fe29cc2e5809914b229e453b85fb130627ec32f84391bba03a461d8d150a963ec48e240e983fe29cc2e591650133005c2b6809880a3254c28185cb12c20144673409981d21edc2aa81ff14e603a453c80170b961edc5408a770cc241ac04c8a750a22133419f909f14de0c0e63783031bd502660748a79002e07fc53987b71502355453b906b0cc208544c189fb1386290c867914d18160cc437a809910be2c4425ecd2f05d902662e5895312c239d404c863b050a1fb20ffc0e90f6e29e400b81ff14ea12f42af84d70aab28ac275c34318c5135e54085c514ee1984835804b099b0854540859514ee27ec4e18a43219e45348a78c0b066235b44a9894d0dea1d9416582c910be2c4444684e305d912f653b80e914f2484c515866103fe29d42e28a7914b207cc00b855f14ee12a40738557085a30a44808963185d12a653c8a5903e62e94617832b205907fe00b8a7701d21edc53c81ff14b212a4515866103e612f43ae85bf0fb6479a25ec55f0efa0c8c5d284bd185210b482b85570b7e039c8168c2e897b2414480887112c60c3c7978c2e83ff005c2af80e903fe1a9c6e641ff802e157c53b80e90f6e2a0453c85fb145619843c28a7b1b0a1b840ff8bf507f2187462388f1172210b42a985bf1c9907fe37085fb0b1e1e4462289530b7e34545b2905681d329e487b8a8101d207ee3c08a7481d329dc53e8a7921ee2a042e287210f56258468a8963124e259447481fb0b2e40ac216865b1e8a30ec00b898313f6270c0ff8a2b23fe470c15d8f5b200a31d4377875314e6202c3f787e90fa603a20fdca790e42196c7a2898313f6270c2f985f10342067c27b897503fe1d3451586ef1eb6202a096c5c50b22142c32d8a0d12c237ec4578520802f0cbc5388a750a1629e453b85fb025a005c2c885c50fca12f462f89611456290c6fd9169043e2c9c53e86a514dd005e096856714f229641a28017150243dc87f921301c9005e2b387b703fe03940258017148504b653c832f14e229d453b8983138629cc2e981fb14de15bc0968a59068a47943be90ff1456196453e88b10e420aec4b0896312ca345449388e91eb6470c3a98ae712f2323a096ca7914ee29c41978a7503f629bc2e9850b0bf60bec6388c5f1486133454087b703fe475409644cd94ee260c4fd8c5c83f7174c2fd865f1a0a36fc2cd872103f62a0225ec34d08261a9c25e8a71098f15b43be44bd94ee104c2548a75069a171490990ff1ea229ba209c1ff095229d454085950826254c2634413895229d453c8c3b097a104c53b44c7a29e1e448d981df0dae122e350862e83ff12a453a8a790f6e07fc4b08c3b091612f67bc8a7305c63044537448b94f212a453a87b703fe258468a8a7d0e4229dc8158c25085a07a424591fb222629bc5d08a7089170d3453c925900a615bc355848b1e82025c6bb44a9869a0cbc2b68eea88ef3554197445f8f0229d453c8a7d1456199c39081ff12c6249c05491f488530cc416283a7238d005e53e82d714f20cbc53a81ff12c2005c6088a77145602a41988a59175e402a0ffc5c51161005e538845b14f229f432d85fb0c1e260c4fd89c31bd2310442f81f7182228ac5128331095207fc3108c3d019e005a209ca790c1e43dc540440b94de290c5408b0112a630041cc8a7f10d60e0434a840b14fa13fc3388e3f0e3233d461184128817) (q (ReplayFast.packedGroup 6 0x257c5ea84110b2a19ea2edc78d13ba14f439d87190d56491c2ed86751a8d1aae1b9804909b91a0e1eb82af0b5519ee3c4844e8c7714442ca87e30a8918962e5854a88f713d44ee429f840a36ac3478e371796065c00c873b053e0afc6f7847b0ebd176e3c685db0ede102c07d8c1906660dea2edc93b17223ea43d54533a49e49a2289c5df0bba006226bcabf0dc22b2222fc79913ba117c909855488bf0ddc163878d0b962fac2ca85a30b52113c43e8e0708be1e2c27789ed0a2a144c4b0885f0bb61b844ef899f1db5117e5f585a30a0627743538343098d104e19f8416844734645b7404f8ed2283c4cb89d713ba1d1c3c682230f16013c1a686250a060cbc82d844f08be1f92111c22313ba1e341a286250a060cbc227859b09ae42d47ab841289af3f646a785bf1e3a3b42027cd730f1a491c55f878b009e07cc1a5837b0f1a1e2c507899713ae46b457242418b360902111cabf1c0e2b0437386e9141e275c3c685670ada15bc82d85550a060cbc26e85cb0a1210e422784d70a662fec46688d101662e744478901108a160427186b903621912027cfd9157e35cc3c6878b03e6491c3128503065e113c2cd8e070816283c4cb89d7158246b48518039009e19644b0895f070a03cc4358d15125e088c2aa462593ba0e0c55f8e070ada131c87f86590d4e13747ec90a318d21e74553461f865e050c3c480950c23049400b45db941e265c4eb86d70b1e416c2b685310a6a3a540b680c906f605244dc877c8baf0d042eb404788a2114c02345d781fe2f2a2d7c72f1ed62b0474188e488d3172c3b7893b128a30045c888e91bca3c4c2348f6b0b5d11a63c685cb0ede24f45ea878f241a12e42c7894511d23b4c49d8b910f562e6c4a188a5180e16a42d7808118121cbc5f78435133e2b0428a854b0dee19d43f7846910260fe430d80ef1976018c1bd45af8ede24ec5c882850c7616ae2d38ac10dee3a822d3c6e90dc2388a0c0c5db0301155655586e1154d14ce20e90310ece102441284d68a072a743708a9889bb2a343708a8889af3b448d5440b86464294205925b147e0cdc1958331248e1e2c52b841721fe2b3c02a8a9318f6038c551832f1bfa43747518dbf156112fe7638d0488170c8c8528d7308160cdc1958331248e1e2c1bd8417082743fc02a8c7b15122afc7038fd91bfa31a4553440b9ae60c8c85286e1066e0cac19892470f160dec20b90ff1592378402a8a8d08160e742098a9d01c703842b680e32115104e3708ac90a360cbc2278dfd03b62aaa205cac91c0e376442a81e9155610e432088fd180a2e7420581bf0e2e0a045a890731539102e17a848901920cbc54e841d1ee10dee9088a4c83230dec0c8802086f703140c880228613452466d8ff082ab17c42f984b30e19032e65b8d7b039a189201ac733171100a62eb80ca802f005c0148a59006a01261a28994806b00a400b8a5906be29bc0fd8a7d02aa29c4024801714e6172c68e88e511c237ec61d8b910fd63da4204842d14ee21347734029874e07ec00b80290d2a1a4c81a815514e229bc3438a77081227a43c28a74805307ec53e8049002e00a4521821f246229cc53784ff1a0631344704029806a0c9416282fb002e2e942a880291502005c17d8ba519160b5c0fd877f20a900d60aa8a7114e600a454080491306270c3c08a751d46225a014c2c505ae07ec53e815514e201244fd89c30f1a0c2453b8a1d229a0c945818db1006a35b44a98a2b005237ec8928a7705ae005c86d840a86130b1416b815514e201248a683250f2a35b44a981bf1bf618c41fc83090ace1fac53943098092260c4fd89c3082507ee0248017130627ec4e187b7150207ec1bd810114860c24209ceff1fea28aa1bdc01706f6118c521437b802e0c2453b81fb0f6e2a0402484dd0c0228aa184c1fb002e1a347f58a5883f715bc3db8a81002e1a340aa8a71009218dc4fd8a6f0ace29cc836830914ee07ec4a9894d12ae3dec6fd8c3b11d230845f785cb075212fa184c7b7150205545388409108a37ec4a981fb8f6e2a04024801708c6453a0f7c77f14f505560fd801710a215b40aa83450706124c5218a7714fa28ac1848db11501055600b8851145607ec521804914b22ebc193837b02aa2a0426e914d14ee35b40df8ff682ab005c1bd885114561edc53e8ba50576055453b81ef0ce613dc3938da1186905562b6815486f7005c4288a2b03f6290c52c8049130627ec4e1837b1fea2a021bdc7b714b2005c42883a70efe40d20f7ca59074e005c4288a2b0f6e29f415d81fb14860c9c5d7898313f6270c53b90cf17620df43c08a750fca17144b189671a36249c3f081ef033107ee00b81fb060b2144119d231021107ee00b81a5867e26b4428856d01c2015408d80e31aa203ec0d24049882629c42b6823314b207ec53e87b71502104c53880170092290c2c7898313f6270c43285348467104c538856d002e07ec53e868d1fd507ee18282330b4e164c0fd43058b52165c0fdc1fb150108ce3a3823314de0c143df43098efe365a182c017082629c44d6832310a248c41a28a2b14862ebc52c8ba505760c1418484f70e4e30d44b189270ea61d4433986d71b3a29da184c017082629c44288a2b05761e344c189fb13860c241ee83d70bd60df458d8af903de346a184c885110221ac5c888270fca) (ReplayFast.packedGroup 6 0x11347c2868901fa154c2768e0287072f242ad403b949e289c5298667007505d6464817512bd006e1c18a2914ca299c6408bed00350e0e1d38fed0a560f144b086db10d634545648d8b14710dee16283a71efa2c0201dca4f1482477c01d430fa45a472a154c2a91949087677c84c083f707a46d74175980a2f5430e879107f24a3a0b6c04f0ada05b45318a670bfa05d40fd821d06460d341a58a29138a0e0458081cb12a637a442f8299897a188a10ec38314ca30443308a2883f743fc1a6834b1452302c4e2417582da298c0278a5b02ea0d341a58a29138a19e4605417582da296c5318a670bfa013c1c18a650cbe1cac6348a5f242604245148c0b148105b62b6804f068a0e0c3be90ff1c0e1964353805501c601440b6856d068a1df432c8cc3149e31a43ce8a4882db15b41a2877d0cb2013c58089531a2a05b45608abf20922e9c247416d9602254c68a856d068a1df432c8c0b146e1e7470e4051951228b46058a44809f1e344ee805109ba05b4923804f10921e2a027c78d02da491c0fd804f0dc2285c4ef805109ba2c7c1d3817506f623146088d7282eb1e340b6924700a213742b789dd0d4a05d20f8c347214105b622f81f112762e447c1893d17aa10440fe86b302d907c60f8850300a213740fd878d0ed61dbc5718db306461e2c2f682030aa907c602884dd03f61dac6d9876f06460ccc1bd856b1662014c0708da7211501463c6845b03f6014492385330ed624ec5c886b308be1e34028924712762e447c1845b03f614cc7038943120200d449e8bd5082205b67df85aa823b190414c863c82370cf48394063843a1e52028c78d02361e2c0b6844f00a2155422d81fb13ba013c2b3806306f63d5c0848ebd0a05018e22f81fb009e197c02885550ace1e3408d878b1c0e277408e83f90812186c2818063242614dc4308d73019220f45aa8461179904761c0845f03f6013c32f80510aaa1e3408d878b1c0e27745cb81cb242635ca08dc11b00a2159c2aa411b80a2155422d89dd24263c741a280ff00aa047408d818f1dc505b6028855503f60cbc0b689dd2426157c3ce416d83f60cbc028855502da2fd42d88265061e117c58f8411235a07c48bb80390f5a254c4ef8a170e6a3fea0b6c6d700a215540fd832f0f1a117c18781fd0abe2c7c208816d0efa0c8c234878b235a07c401c87ad110a277c50b87351b6a222a234c1fb065e157c36b816d0f1a13ac624812508171e2400b430f92c207c4028855503f60cbc22d881500a215540fd832f0abe25840f8895f17aa2fd42c78c9921020dea0f8c0510aaa2774909878d235a1e2c68a886b08be01442aa81fb065e157c7038d73081607cc67b8d37061d014622f81fb1c0e1e3421c80510f1607c422791ad1842258468a8cf71ca635ca0f8c78d00a21e2c22f84390b9639b461d896118e1014622f843908b607ec703878d00a20dec19f81f1089e14447368595119a359428180e3047601520f8c05106f607ec23b405180a2117c21c878d0b96394c31d844e80a335cc22f846903e201040fd845b18f61e3420583811c0e2c7c02786e10396285c2e58ddd00a2217c61d82e50eca3272234c5cb03f6116c63d878d081635cc22f84391c0e1904482884120360b5c6bc8903104a23f46038bd507022c7c2088dc31f621d9428a82e505ce3e9c0ac8c9888bf07ec26b42b58a2242f20fdc78d056a491c22f89dd03f61e2c3468851098e35cc1a5837b024a439400b87e50cf5117e3c682b5248e27740fd878b0a06050c30f920b089e0c2647b894c856b0c243c681fb0f162b8c49d8b91065a0ad2184c78d03f61e2c571867b0b8a165449d894518022e444748de51ed60c2215ac78d03f61e2c22f82cd075a18dc3b7893d12762f5458790ad05690c262088e710bb50ad65fb87af082227743a385d10b56015c69483090569117e53d83098dc229da15ac9df192507ee0fd85550f1a1aac15a840b061211a492344118dea1b9c560430993ba1a34208864d13ba104c1bd82b503f615543c6842d0b96049431d867b002d0ad6208847a83f70ad422881fb08be041c19082051ae638c418486ab06be041c18d83230f1a491c479893d17aa21541bd83810746267409e80c70f12035c2278c7f0a05117e0fd845f05690c260fd82b50612117e49880ff06410c261af81fb020e0c841028d7306360c8c355878d248e23cc49d8b910f5e0c243c4883286131e3492381fb020e0c841028d730d560c6c19188f312762e445fb8171128e1f8449e8bd51fe237543c784b90d0507ee15a878d08a60c2400c83b913ba07ec3de4309873a1044143820b076e193c4ee878d0d220c24346924686131e342058d7308221aac479893d1276251c6ea8bd517221f841848bf70f1e12e47e385aa83f7104c0fd845f06f516be18b8656856b2774208878d0b5e0ad492345af93ba10442d78691040a19522d7c6ab08221e346b9840b11e624ec4a28c01172223a407f855b123e16fc2898de50f560a1478987af089e0eac2ca85af0b55176e14285aa88231e344ee85db248e1cec2088555020e1c64355864b06f630646b9840b0d0223cc72586188c971e342ed924713ba1cec2088555020e1c6465983330b2a1dbc30cc44f12762eec5c8864b0c321eb22edc41106be1552208c9dd0bb6104c1bd878d0e32172c22f8123002e)))) (q (q (ReplayFast.packedGroup 6 0x253c25c802d031221e416382db04ea1f543f9881d1012212c23d825d0b3603d21c3c2c1180e02ac65c8ad68583062443c8c0717aa0ddc163894f0f2a39a41c384b90712146c160859f07be0bac01687d50fe62024425847a87bf0b0443c8bd506ee39a41c38795129e12e40c4859f005e1fcc42584a10aee20b416382d7116a256c369438987be0b065ea894f0dd60e1c1bb8e690f2a21e424591990582053c70684a1035220a442342c1805e2f544a786eb06ee1e5425c83871cd2062443c82c70faa1fcc160881d105a212c45a81d1094202fc0d4912881eb2f541c483770f2a253c43c82c70a3a033445a813502fa03d2245cbd506ee1e544a784b9070e39a40c48879180e0b1c175802d02b21f543f9881d1012212c23d851d019a22d407a81bb875e0ec40dd927281eb1d6462d80f503750f7e5ea83770f2a253c25c83871cd2062443c8c07058e31fc2cf898b13961f543f987ef1012212c8cc83df08f60baa1efcbd506ee1e542cf894f0972062443c82c707be122a272c2690eb112861bb82c706ba3834149826889170b0445a44558bf62a9a1fac9e7134e2bea1efc577178206a470642c184ee37d4369429d865e3b1a11ecb2503e61de207ac07f026902ae43c8bd5058e2c041d18c990dae1d6462d824f07be122c307804f0dc202ac07a8a9b065e17ec3868a9681eb2f54580848b0c1e013c3c280f482571df429a83231cbd03d65ea8c9916021b5c43c83a30eb2093c1ef848b0c1e013c0558c5b01ea183c60382c705ae0d44095915d0aee3aca07ac3df24260f7c3538bd519321e3475180f503323a4c4b0886b09162f5464c88790746316c0a78b0109721d641638fdd0312301c1bb84c706462ddc5ab8991062632dc0d48cd081571e343468739209e3cf436a878507ea1284272807101560a74160823d1d8e484c4d6845489172f5458082c710f20e8c7ee8c990972062462d814f180e122c5bb87f316ae1d6441681a923320742245c3df06460cc4370848b145e28d42b68dec89172f5464c8b010dae0f7c370832506461e34353848b098e2972245c0f31822131c54c8ec7065e3c5c85f850307e23ba21efcbd5193221e41d18c5b029e2c0425c8759058e3f740c48c0706ee0f7c01680b10fe61fbc65b884b100e205c0698cb10a3a04d403f81bb11690f7e17382eb066200bc0d480f70fe62c0c32a4189980e2f541bb82c7013e02843708a0307be287c58083a31932062436b83db0b1e286c4408b031722283c37880c905ce0bac19881bf091627ba0c4c6e114060f7c50f80a1013e301c5ea83770f1a2c041d18c990dae0f6c2c788811722185c4f786f1019206244fb856d09d51bc67058c21140d185e1d1807900ee01d402d809f00ae01641bb896f0662283c5ab81bf19423d247508ced0e890f7e02d805700ee01e402c80750de2388c050809f180e2f541bb894f066632e41ef86170ee51c362bb88b48de3301c5ea86f11416253c36b833316ae06fc82c46f197aa25da370cbd5212d1b4e30a903e88db1a0423644798de611e478546c78f0a21f22e1c4f70b8617c2355c76b0d072e343aa467b882232ea2e3c5c715cd136e22084d509b6160232ac82d03a1192e6e5913e82d70a040b580728c773d6c39a83a91bbd187e54f8e65153918763df85e78f06179a242c7eb07f217c42428f688c3325944748961187637ec3f58be712fa25cc7cb8fc51d9d179e04d86108bb736dc5f989528b631a3482744bd81c212f208bc0c9031e045a085c10b209915562168e48898b12942c044b58a420fe4281437d8f06005a030c0611ed107ee2b48e8683330d14263405181ee1efc3c085551fda01441be85c50e4e1ca438e8719098e21441918345069628e45338f8d03320b147ae81fb1a350df63c085550e4e1ca438e8fed0e32486c2c8837d155612d402492291e0242bc4d088e51eba30ec773842d1cd912d62c885c50a16285c4ef8e0914ce39544b0895f12ca27a42738c3b111e23a425a897301da22b42c0437da4361e042aa8fed0b22171438e871906be3d9c7049089245101462d88fed0d2a1314028869300aa16ac3c1913883330cc40e582bb142e267c4ef8e0914ce39544b189671762249c3f0837d033116c638e80f68aab2ae438e8ab6898b486c0288783002e3fb4349878101ee1c7455b85c51e02164467044058ada059406b811687170dac6064051a1863fb434390a50d2a155432c805115a22b545608a8d14722adc2f38db680a33fb434390a50d2a155432c80f70716014451f8a33145a28d451385951ca217f43ee88f512aa255c51783f9124e23a48578a3106be39cc262873e80a310142d880510b2a2acc7428a4a880b0aec20285b1958e2a4c7428a56880b01442028d7487173fb434385550d2a196402a838b147e28b451a85fd0fba16ac517438ba14a01541c58abd158e496c5498c950b562a8a1c5c2bb00aa0d2c2d589b112a625546f48dfb124e375c6558c1d150e2a2478c8d9f037e2c741c545ab8696038a2aac6931fd914be19f866115e914ae34389d48a071a1c31644ed8e3a1bc226ec697190d135e01487f71a62411225ec2f503c22524179447b81a6003479d4469941a345c61244619e1e18c431681b70eae36ba208c7fd072a1ff40f082f70ffa07842dc87110a5e18ca1e2ca2905f2296a07ecf750aca) (q (ReplayFast.packedGroup 6 0x36419b876f128624ec41e8b9b045215240f480e7088e336c09c873a81bb11345038509085a00740df80a1013a0cd47888943127620f45c88b9b045215240f480e719b61c643d6839d060e0c844fb401d80b201e402d807700ae01d40888ea101ba27cc1788a1f0652288c00e8291141d007619a81cb0cee007460f8f6e8523016403c805b00ee015c03a81111d420bc450f80dd13e60cd41948a2306c2286c1488f4886c30284051867d0db60f52194c0dd13e60bc450f833500b201e402d807700ae01d40888ea10142027405183290cb20d8450d83650d1227fc3b68943124e20f4452823103d211bc823842d07f218cc36b874f0e32195a194c32914360d8619a805900f2016c03b805700ea3f8c71181cb0cee0d82194c33500b201e402d807700ae01d40888ea10cfa0ca41b2c07900ee01d402d805700b2388c8078c1f20510bc61788a230f6e286c08880dd13e6016403c805b00ee015c03a8ea106ca24946f49029141e1a1c88642f1822203744f9805900f2016c03b805700ea3a84178826187020cc4130920085e301e403b807500b6015c36b90090b4d037606e8a1f05e2261a1b2c05900f2016c03b805700ea3a843a380510142028c3a890170dae1b6432c862f141d0bc608880dd143e016403c805b00ee015c03a8ea10142028c1a5899501c2105c4ff8a031436014433f8753124a37a41b28a0f0d0e35fa06ec05900b601d403b807900ae03747118677022211ec5118ea10f860ddc4a383690fc20bc419184e487bf0e9c4fb40dd88f6288c1ef805900f2016c03b805700ea044475084a11afe0c8c1948a1b01ba1e6a250c0a1014619643428a1b0db61aaa23dc33707be016403c805b00ee015c03a847b1c461f0c4a387e109420bc4272c33d13ee0e9c82844a186d2480223dc76f1286229406e87110c6618bc1fc86590d12411a1efc3370ede251c3f0907124010dde5eb876a85830da43b9920084f70fe482341979da6172c2b38a068223065c3bf8a2306ee287c19b82c1141e0ca450d86ff04f63d241fc81bf06c21a044ff8f891866281c50181110b360baa194c0a1014619f419489c9037e250c31789271c710b061bb8a1f0efe288c05080a30f8619dc4a18927058240e450d42c181420ddc50f8337013a19dc0cb82c10f850dde3bf83771446028403c807700ea016c02b80a300b2118c50d83df08f6388c375875512462f548da8db713f6122e3c48a0a88f70ddc10a923100aa11ec2d58a0288f7065c3bf8a2306ee168c8c488e3043e12c450343df86ee118c50d867f246227fa1eac68313910dde4f982150f0e0dda1c4c1cb014202741988228870f1e1c4fd43778f3227ea194c67d065227221b0c76d06532e147b742c1928620f4118825d83d2413a0cbc77f032e016402d807500ee01e402b825d1c4619640508a23066e287c3468693143627fc3758cab12462f546db82ea83770cc44f941978582287c3468a1b04ba196410a80a1013e065c6bc883f107a31044748887124a06ea0cbc2c1143e1a3450d8659014202740cb81e9046220fc41e8c4111d2221c49280a1013e06ee1ee90170f523b4a0cbc2c1143e1a4c4ff868d1436196404e80a3032e20fc6208b6d124a11bc21686570e32405a0cbc2c1143e016402d807500ee01e402b825d1c46196410a8f6f0cb21a4c0df81970eee0bd20cbc9ff037e065c0dd90470812042450141bb819222845ce80e11406102419441978142027404f80a319c6376419f8b5d06d20e740cb81bb085a11bc45487e107a90b0602c805b00ea01dc03c805704ba388c32c8215014202741c38943107a22946bc82311ede07a40df837714360d8416082f6870f016402d807500ee01e402b825d20a6388a1b0c36906c10dde32c809d01461ce43478657176627fa1b0caeb17fe4802194c5250a160bae3c28a0a85830b04064865901461dc449e8943180a2e7449380e1140642544ff868f1bae286a160c6590c361dc44a188a5208e1a3c50d86eb0efe288a12ec6870d1227fc342865904ba286c50f80a1013a028c4798943124e20f44528f6f08e206fc1fc8e390c6509763438337143d06ee32b8741063906264e9877b139d0566334876a829f43c42f940f59d46121205fc34d01c241cc74a8d550a6e305459140b582861efa03fcbd5129e0ddc3ca84b9016a09dc01782c1031221e416383a30eb2316c0d4814f0fe6245c05f88b50aee466403f40bf84ee185435f86f880ff02d45ea894f04ee0ddc3ca84b9031200bc3f9884b0fde20ac3ea881d10f20b1c0e88cd704ba02fc09a807f02fa139205acc07058e0ddc175802d0582062443c8bd5129e1e5425c815901ea183c05a81bb0faa266440e8809116a1afc1ad836102fa02c41c4813483770b1c43c8bd507463f7205acc07058e0ddc1758bd50f2a05644a7818910f2147405a81bb04da3f741b0817d0aee3bba0ddc0b50a3a056425c802d1dad03d660382c706ee0bac5ea879502b200b407a851d016a034c5ea83770f2a253c25c818910f20b1c4018809102e1f541368fdd06c20ec42bb813481eb0b1c45a8bd5129e013c35a8c0706ee0bac3ca815909720e1c0168b9f058202ac0c4887905ae03d456289d713320ca41368fdd1d4e231c1b08abf0162181c30287cf0fa22074404884b03760e2663f80d281eb2f541bb879502b2) (ReplayFast.packedGroup 6 0x418a04ec0a113ee02741d384fb20a1028605089f3013a1dbc4a387e1240204e41b581111445028604e80e30142027c0518945128e23a43f085f707ba0e7442a85cb140d038e3b7809d866627cc19689f700f201dc03a805b013e015c0518059013a281c2e585f711ca23846008b91032e1d143b5865901c5065e00e89ef178e37ca071c09f0146027450385cb0bee2394600833313e60c8c00e89ef10ce3354507409d866627cc19689f7064600744f7807900ee01d402d805700b21bcc1028745013a19a410189fe813b01d403b805900f2015c02d801d13de0cb44fb833313e61bcc102874503d221541ce8c271202331450b876b12762e445df82ea803b038c50f833700ea01dc02c807900ae016c00e87450142038c50f866b0eda251c3f0809f07ba01d403b805900f2015c02d801d0e8a028404e80e3143e19ac0cb8a230eda250c41e823103e627dc0f489470fc20e7409c89f3067a0c620cbc07500ee016403c805700b600743a280e3143e19ac5b580e3143e065c4f9807500ee016403c805700b600743a2866b058201d403b805900f2015c02d801d0e8a028404e80e3143e19ac11881f313ee3dbc0df87e6832f08543cc81118f0627ea071c0e314461edc50d801d02220cbc505807500ee016403c805700b61d143338721202e24845c884868223038c51181110f02282a088c197042a063c08841db8efe01420c7c0550b55044608889f282cb15b478f8d3d031e0592088c19713fe01d403b805900f2015c02d801d0e8a038c51187b71436199c0888a072512284a088c19713fe01d403b805900f2015c02d801d0e8a038c51187b71436199c04e80a3022211bc2168c75085227da088c09f014622a4452884111ce04442fb89f70b7e3c7a0cbc0e314461edc10a81970c3a283a0cbc07500ee016403c805700b600743a280e314461edc50d87210cce405c4908b91124a345462082150c1e17ec6128d1f03d227dc0cb89f3066235e20cbcdd11bb1038e0718e9c82730e04900411180ea01dc02c807900ae016c00e874501420274193927481c701d403b805900f2015c02d801d0e8a0854050809f022227cc09c8323065627dc87f89ff00aa19b40718a03065e282c0cb8c7f12a6256445187e107b60e7442a9186832f0cac4fb832300ea01dc02c807900ae016c00e8745042a0da41e18ce303b6281c23c81b70de504e608889f3003a085409c920120a20da41b8839d13f60f7c011cce3014e37645f281b7041e24cc06082a106ce1e240af8022827304444f9807500ee016403c805700b600743a280a1013a2214440888918822e4447481390cb219845078197044231240df89f703e608a2110c07500ee016403c805700b600743a28ca11d4206ec66589f683770cfc6bf4139914631044f9807500ee016403c805700b600743a280a1013a08c40f481f313ee0cfc87f86f3235d044603a807700b201e402b805b003a1d1410a82d706620e0490088851882044471186611af1044609c8a1707020cc4900888317aa2214620878d00ea01dc02c807900ae016c00e8745194206fc7b7866d13fe044464c413987020cc4900888317aa22144518c410f1a01d403b805900f2015c02d801d0e8a098436b85a7193204444ff866d1ede06fc13d8e0e8223163c795829c81b3106433d401d81b2044450f801d037e016402d807500ee01e402b8e230cee09ba088c11100b2016c03a807700f2015c06c8e23003a06fc7508139037619cc50d87b71446169c3db8a2308c609844f941bb80b201e402d807700ae01d475080a101463dbc41c8c41180a24946cf8a230f6e286c02886d90e9d04e602c807900b601dc02b807502223a8406c8e230bfa00740df80a1014604e432c868d1436014436c87090e9d04e602c805b00ea01dc03c805701b2388c00e81bf02223a8409c8839107e30144748ed30376367c51187810b8a282a0ddc3230ce619e450d90ff13fd04e6191805900b601d403b807900ae036471181390ce6088450d8389082e27ca09cc01d037e028404e822d03d20c8c02c805b00ea01dc03c805701b2388c00e81bf02223a8404e80a30ca6193c2168719027211bc4ca89fe8273028405188a1114630144928d9f0ea6288c3db8a1a81b300740df81110142027405180d913fe04e450f86870376286c028867f052208b40f48653085a44dc80b41bb8272287c0dd801d037e04044f980d905e20c1a0ddc10103750c1e34389ff0142027411481e91b5e194c216810113e61edc5118687013a028c3ab862d07020fe49008885114611aa178c7b7144620e45ea80ab13f61e245c58a0a827303644ff8681003a06fc13740d981b2085400e82f102721a243298e970e321cf42ac8f77140e07a450f81bf0652174c505878913f636540df80a1013a0c1a194c0a1013a1eac183c96118820cdc11441398d121edc0fd8ee71446280c09c8d89140d0bc60df821505e2187450f42f194361a2433e80a1013a194c32681e90e3208b4148d1f9202d036600e81bf042a036450d861d143e19f4137c76b128620f419b8f6e81b3113450384470d12007410a80d9143e1edc0808a2303f6280c09c864f1e1a06dc315847324ca078a09cc5a30a121c6413740d981b203762b58e8681b3280c2268a070a12007434d8447085a06fc050809d01ba27cc0f081d900e6))) (q (ReplayFast.packedGroup 6 0x24ec587803f1041019e004833713cd002e34b844d0aca0232004c00b138e00244e7800713b6010401f8067137e48c44dd82c5064a43b418640678016271c003804913b5002e00489cf0016019c22d800713b600fc0218851136e19fc2e587b90d89002e00e8009139e001c4ed89e30f6e27ac03e807b007e25a402185cb0a96233461d8bd511ca258478981230016275c2318de513760b6c58d83811236335c39b400b97aa1edc4f5800713b6040400589ba80cf272c03389d7081200244e7803f0256278c3db89eb108a33bc460412b808604ac50a4067837626ec4e58009139e01f403d806713c61edc75f89ea80cf1d1c00389db0012273c4e5803d007e010c27f812b08d60fe428187bf00ce1c144ef41bb800e276c22d8041007a04044f18203037626dc15d867f04622dc436241bb800e276c08089e30d0e116c020803d040626dc15d832b0cfe26fc36281bb115206fc420822c84071a1c251412b913e2e6c0954009840600243c089d28013001c4ed826104061edc4f1800913ae001c4ed8041007a19c41af8c8b137e26dc19587e5166a3182101c00913d6001c4ed8d2d13c6118c4dd820313a608a436389b6845300244eb800713b608a433c8261a1b6271a114c00913ae001c4ed84631376080c4e98c0b0f0a117a101c00713b600fc2e2922f06be26fa004c009000e0d7c4ed400b993202ac2ca8203002d002600589d3137e00fc00485c5245e26ea004c34b0011002e4df80090646001c4ed8041007e08a40058789195908a63c089eb00120c8c4dd831310d202ac205400b82021e140284009800e276c34380f2800f002c4dd800713ce0104021822913d600244df832d1c36275c13086630cd6278c2f189b684c3001c4f38009137e0cb41304009800e279c14889b70cd6002c4dd822913d609bc4eb827b0082010c004876c8523002c4dd826f13ae08a44f581df0f4244aa13dc9e7066e26dc2f187c084df001c4f3804100862e3a130c00713ce010401f876d128624ec4808b0f1ac616b2114c00706e5083e1d38fd08223157441d400b800e010c02089e706661ef43b7800992862404601877f13bd001e00389cf008200f4021800913ae002c08889e304e2196c61289eb120624145b6884110e23c246fb89b7137e444c1a189cb090228544e34111801600244eb87b7000e273c020803d008604446148905108221c47848df70ace26dc27589be8223197c33089c7182226da005c00913ae001c4e78041008626ec00589e302221cac4ef820f1852197c33089c71ba626da107c7b7000e273c31b8041007e2414480887112c61e1c4e18e9319e60c442df89d30ace26fc3ae8c48822317ec02080430c8a24044b18d950f56005c2e28202801700244eb804104e21c8461289eb12021e0c4b18d9513850026004800b022201040218125002e083c601878713bd083e4dd89eb11fa2f5464c859504071e244e94111801226ec00589b7008200f402187b713c61c8433383310c862cdc6304009801626dc0208043001227ac3db878313c6270c39086671abe3652004c0090b2a168c4e98d551395002631b800908ee274a051c787002d00262e280a30d321a7c00489e28147001c10f89ce8017001c7bc89ce80133bec4e340078146080c4e985110222010401f80430ba6153446888251202251460189df000e279c331866b0cba278c4db89d70dfe083a003c0430082080c4e98511007e174c2a688d11202300c61d8961119a223c5ea807d0016002400389691a56278c3db89eb0b2a16042c182291ca21e5437b86f5029a26ba114c20313a6144401f80430ba6153461d896111a2240469589e30f6e27ac0208c03119a223c5ea89690441028e10189d30a22010401f89690086028c4f585c10a9a23344688bd5111e240461486410c86180c3908221803a165472887950b02160c13c84ad029a2662051c0a313ce1edc4f1820313a6144429e803f00863a8c6b38a0c8147080c4e985110145083e8308c671375080e0208043032e23444808c030f0a277a0cbc5cb007e010c2a54111808200fc02186590222275c6148903104a1892088c11113ce196402080430d321a7c4f186c5113e2d4c5cd86410ec23ffa095c53d0ca104463b490a913a6144432c80a3961a3ffa04fc2cf226102762c183530f5d01e62c88a9480ef0814323407595721edc55d40639166127a02dc3bb0765016631883f11689015e7638ab1136a2a8c0d1806080570074015803d0fd90076031801d140e01d403b805900f2015c02d8745013e028c2e591d70222285c1d18386803b027450f801d13de0d3404e8a1f003a27bc0958139a226157c631412b80c6027450f801d13de280c1978a0b027227fc0958f79141d04e604e8a1f003a12044f7412b881201d403b805900f2015c02d80630e8a197c00e80a30b2220d45934063803a27bc04e8a1f032e018c84289f280c7027450f801d13de04ac4fb8063140e2ca4088412b80c6281c0cb8a23013a287c04f83a7064a36b4441888101562e444fd89810915018e0cb8a23003a27bc04e8a1f0d2a027c1019025173227dc4f982c5074e0c9409c8381110a018c42f858f0b4604ac5014203813a159c50f4197803a27bc04e8a1f0f0627ec1d181111916281a088c09f0146172c4948c2081c7104429c842100220bda050c66f0db2) (q (ReplayFast.packedGroup 6 0x2d0c5628747006e1eac4b18965124e23a43a586d71b3a2fa42f842b79fbe117a0a9cabb0e8e00dc27f82b715b611040a98fe10dba125436689228883322489342b78db63a7c3ec429da2da248a0a9c9a70f0629fc1a9808d093206c42cb8fdf0eca146436785f504c2257c0a9829d1f8506c60c48291045e1ecc16a895f10f20d8a046c5890b0a0c1c2cb819681131d1c01b8e4d12c2345469d842d12c6249c4af890b111e1f6c31b871d1576116c0448ac521761b642768b431e8a1c8c12f849b035e099c220808d0a7a154c2ae81b0811b1d1c31b808921761e0c53f80371c9a257c485871d158a2d0c55d888f134e2abc288812b1fbe163c5f4808d232a2952044c747006e39344b08d151a761f6c0448aaf056e28f4351860f08b6128c52a8e1915422fa423742b79c9a258468a871d0e8e00dc55787d3157614444b288e912c6249c4af888f187637ec80282b709ae2a845f492850fd625f48218fa50895135e726895f111e18dc3a386b5134e15ac7d5858f0b06160424a835314fe1e0c6a58ada8113116c216853d036202243518a3d03e631d453541b19c9a257c4478abb134e2a845f490430a161604776849b017a06c426d8013113911062df89a70f021e0c55d85e114fe14f4220889904c243040c644a19d4a28f48588a6a890b06840cf8b2d031111662f190b6885323a424243f5999a21a21dbc7691d46150c4b0886b1876107421485470002039c411896511d203dc1db91210a8a0f4c2c890af0b8629144b08dfb12e2060a1e9c3d315690ede07b84590c3a00ec1fa85fb076d10a67518aa515522a545568a490b220e9c6638429140a039c5188459869a116224fc37f1185122e7318a9a88ab11545544481845e062223fcac30f6e2b1a23dc21703110ede20e899b1b362a6c1db8a3687eb2afc51a8429149901f686e807c813f17ec2a04007800e027a00ec01d07e911be00386188483001c00e8240819700740654155800e00740aa446d800e007426b446b800e0074448445f803a001c6dd40e9800e00740744379803a001c1bc444b800e00742714449800e00745724447800e00747fa4445803a001c2224443803a35ea200c01d000e100221fc01d0891105e00e80071f4d102e003801d17510f7e003801d08850f56003801d0b910526003801d02910f0e003801d1f9d0ede00e80070bfd0ece0038c9e871300740038714870f00749354383800e3b32159c01d000e0aca035c00700d500ce00e800700650dde003801d087d0dce00390d2834f001c00e81a686cb007457e4361803a001c6604353800e00747454335800e426a194c007003a34c218cc01d18b90c4e003801d17c10c4600e800716110c36003801d16bd0c1e0038bc085ef001c2ec42f1803a36f2175c01d0f890b6e0038f32859f007479c42c1803a001c5b942a1803a001c27c429d800e00747ed4291803a001c76e427b800e202a137c007003a147a009c0070025098600387c6847b001c00e8f048463001c3e5422f800e2c52116c007003a2be2114c007003a1fea10bc01d000e1fda107c007003a20020fbc007003a1fc20ddc01d0fa9017e00e805e832f00743f7418d803a2c6a0c4c01d196d060e0038ece8257001c00e8c908177345c5b0408d803a001c2fd8721141a25844b18de91a2a208c2f4892703ee1f4c1658f451625021621c8bfa80fb28fc5368acf152610ac336823c80f70074003898f149228c45588ff514bd019e00e8007149a298c90f8997146a3f3c5634043a48a3c9451a40419b3e2b1c551925b0346188201fd11d14fd00f600e800710f20b3458289ed075a3f5c856818309be147c04280bb016e212c45a8e3306c609ac7cf400983362822003c00913ce001c4df803d008200fc107403d8012279c00390e7137d001e00489e70256273c03d89b7066e001c4ed8041007a010c0338f77138e1a04479808d00f904ae00489e700f626dc19b903b032d02364a181bf107a2294630846d13c60fe410b407d8012279c020803d0d02310c479406780ce00244f38041007a275c8298677128620f480d822f137606fc244407b800e276c03d90bf0e321a2c2eb834119aa26ec00489e706661dbc49d8b911b2a06243c489c280f7275c00389db00fa00244f3807b138e19d400489e701fe273c3b5893b1736065a03dc00713b6081434b807b08960d044fa864a80fb0d045e5407b800e276c34b8aec80cf01ec03389b7139600244f3800713b6010401f893b161e2e6c32885d7041e26fa03dc067136e272c00489e7000e276c03d89e3207a271c00586390ede19bc4eb83230012279c199847f137501ee03389b70012279c00389db0d2201ec4e3876f0ed60c8c33a89d7066633544dd407b80ce26dc00489e70ede001c4ed86910012279c199832d137626fc1028c1924c236ac8a540678012279c0338bb70012279c03d867713ae1a044e389cb000e276c5cd80fd0ca101ee4e5800913ce18e400489e7066e00244f3876d1396001c4ed8041007a24f44a18bd5107a08bc0df807b1376406c63089e31fc63b044f5407b80fa270c03d89bf12762e441d187af0b7e001c4ed82150de603fc42a833d1eee08242ad8df1031a015422880d5022901f603d89bf128620f449d8b9110aa001c4ed8041007a0e741db83b90032318422989e30e7616bc1c1407b8082) (ReplayFast.packedGroup 6 0x37a442f8e05053109c63b4813f00ea2af455c8463156a139407a8a33049a2acc395852f11fe298209fc747027e1efa0b0c92312422f545c882f11cde085a09fc049152e05843c1813e82c303d4519833109a2292a09fce5b002e04fc53080f514660aec126887f1566264c0b08ab50e4218ec6ca896312ce249c3f091dd0ea61bbc1d941619cb6005c07a8a3305760934559816120ca292a0b0c049034a2a5a09fc0f51466093455983a721060f4a024c13f009229843c18017075a1dfc3b4807501ea28cc1268ab321062ada09fcabd0a363b1c0248a61049a2acc07a8a33132604fc2238a4b0f7e058455a85fb0cc223fc66f872b088a2adc1b880a28093146c02482b3157a03d41268ab306be0d140798ab504e22ae435280e485670124159878300950ace07a83188093093455980f514661da45528ea300922a1c2048679056601d479a83d286331e0c49b42b3849a2acc204851b157a3b1c6828c3116762ad40a18a4a80d737ec61d842880933a8c552824d1566264c0248ab500d62af418c8f9b18422adc3c38e5a80d72ad43b480750e421edc07a8a33049a2acc330899300d6292c3c1833f116243ac12f406b8e4226241bb806a81eb0d541fb869523d20acc54b8769069201d427f824d156603d42d085a507ee1a544c98aa5083a3a8c27b813f081a238449082ef1b1e03a227bc18707ed10365c88b9b0f6639647b443f786aa1da41a4807505662a5c1268ab3156a2eb41e9c77f156d0d261598ec701e90ace6be86a7056503d607a8a9706920df63538d7c869303d454b82b3849a2acc55c8e9d157a444c552834d10a20acc8e98ab485671da45438e05210d03d61598abd06922ae435383d3156a3a245258c9912a6255c6fd8c3b11d20df4543856f001603d21bec2b3157a0d2455c83d3156a3a245258c9912a637ec1268ab308123c1c290856706be1d841be43d386922ae435382b3157a093455989930bf60f4c543860d0cbe1bdc37a83f71496087c5528ea31a090fde2048c9912a637a46fd8b51038a0d821e9c34915720d3487f40f581ea2a921bed1eb14c10d261a4835598222a1a1a4c2b30a36093459742b3849a2acc3b4807518222a1c20482b3156a322c7838ea316990ace1268ab306aa13fc33889930bf6233c3908aa50ff2159c37682b3114628542aa8efa85630ac46ac901485f302a42b3861300aa0594072424d9326093455e82f914660df455c869907ee0d240808a4b08c20fe41e98a6103320d7c54b8c3115490f4e87284490f5a07a438c8cda86930df455c869905f228cc1268abd156a10341e9821f01e6292c1a28348881b0df455c869905f228cc1268abd097a06641a48a4a87a7093455e837d15721a641fb8aa51842257c5ea896118763a8c763841d19320f4c04d8a4a87ef0e7409f8345033203cc54b831b154a039c7c084b111990df61268d2c8693264c530813f03e6112217cc2f920be292a17cc52d152e1a841268abd23d22a9420e8ec71d4632644a68b9117de0a1475f424d85f21e0c72d840d154a30844b08d1506fa1a841a481df049a39dc5dc424d8d42077c8fe8ab706922a943b48075150e0fdc1268ab486fb0be43c180170ed201d4519809b06f910363c180170ed201d47bc8a3309ee0df654384ed17450be63b48075149610347bc8a3309da13dc54382f9125a1f847f9837c89ef3de42f344ed8f6e076a206c7b703b6103455a8ea3154a292c2768851083a13dc530813f058a0c94691919f12c210b44358b7b1c0113de343923889db3a8c3db876900ea28cc3d58963124e0be4276440d9d462a943db876900ea1c842068a330576199c65384ed8c3a2a1a275cd151876268a206c4eb14c21da403a8721154a3a8c054852d150e2a5c33284ff22f230ec20644eb8ed201d439086371d462a946918961227a14b461d841d07a513963c38ab6838f071c0c441f984522e0c0fc44e39fca18ba22fc25704aa117a26fc5690d3e33fa26dc89b0451135e946904c897b15b41a584bc831f43fc0c744d1831e07b62b481ec89571794629449d878a29a2225ca8f1c9d0ed607087fd0f4e0ed2220c1f3052d0ed61a38eba8677025c049923c821f043c5534315862a19cc4de43159476198456542fd81c243e214ec719217d0a5e3f28d19104d0a4e3ab83b4851b0c54063428b80da1c2c13f879a84d71a7410dc33b19a9083e2b5853a830b1e0c53a40058cc60014301872109a21eac4b0895f1a2a242c31e84d51d1d001633182970d9e2ed4331828b051a06141148b83041e22cc11687211d1e47c4002895312aa34546008927198a1db43a682fd035e086c0fc40058f261e440ad826b095615d40c6800509390a363318c388517180c390828b12c643641468293053a44ba145c721124e24043a6828b1989024602880908573013c3c8409181222b4a12fc31d063607a469a41b183061eba0a9c7911a52022637486e7031100de044878314fe31e455d89a710f2223c48580370d963d343688a910dbe126c24c81530f560b4c4b288e91a3a165c2bc829106c5022663c86090c161b3c4af888f006e054c54840379576242c5a18ac5173a1d1c01b89a70f0631e453f8089159a110427b84fd08961b5c38886cb028e182430581b10572097a0d8c3530361112e55d8d9d1d722a845f48fe8888331e40448acd1216))))) (q (q (q (ReplayFast.packedGroup 6 0x11c5638187159e01940208a9300662a8c0238ac71d8e244c682921315610256563803315260104032807480af00cc551804724b6010403a8ac71526015c51f8679012a2b3c86e8237156203940154095812a015c51f8ad50056011c0198aa303462b1c20990a6812b2a4c0198aa3008e2b1c02b8a3f0cf2496c02080750a16295c7638af680af00ac0c3802b0686011c92d804100ea2a4c0198aa3158e2b3c86e865f046e2ac42b380ff1e3a16fc12f404180562a4c0198047158e0cbc3c4801700ae295c163805b147e404433c878506be0eec020405b865e025446387be80af00ac019832f0826011c6d2402b808e00cc55181a315262b1c53681c900b628fc2b38ab10776015c1978789002e032c0a1802b15b1032e02b8789002e016c09240578392159c7da803307762ac40238ac71526016c51f867914da2a8c03a8ec700ae34142168acf00ca050c3468a5720223cf4162804080cb019456c405b83922a4c0198aa3008e2b1c2b38ab11f6a016c567832f097d016e0e485671f6a00cc1dd8ab114da011c55181a315262b1c4d5869500b62b646c9867113422af43c4801721ae0404277840d01d623c446088e1066a149475b8fe71006032c068405b8d2a00cc1dd8a6d0286295c16281fb1e7a10b402d41fb80662a8c023887d24b63b1c81841c983f607243008a3e839329b402380331546068c0e4878913d201d2020cac715aa496c80e804080cb019455141c9839207ec5368017008e2b1c0e58327058a2a4c33c80331546068c1b5896f1a262c4442d925b110a2c3c7f98e1515b207a42d841c983f600cc0238a57028608746d28abc8057363c5588ad90cf2364c7da8b6f056225844b28de91bf6228c61d88e903923adc23885cd1fce00aa10eca5703f600cc0a18ad915262a8c0238ac70ae601967638065049907ee5368033065e01d40238aa3034627a208bcc09042e407a080d0d709ce430c55e408784463f5a042c569210d00ce13f803280fb3c7457885bf085a46843d540338202423c3c48047158e04048088a57010a01f41a281990ada146c0198f1d15e203fc78584e9063a066c043403380ea2b3c32c8a3f008e2b1c55889b50a2200cc1818a928067011c56389ab08b61a9456c8a0d00662582080c085159e01f41a280471aaa03842448075136606dc3798b5d1bb22ac44da80e7073a14446d489611876153484f842a810b01f450c819880fb021403e804702020424352916a820328fc5368acf03e6011c5638a57061e37dc352886d15250216119807d0d1a011c8e68787211d01f65368a3f0ada011c56384c7245a0c8c1a58a5720220b1403e8ab1010a2b3c86d8a930cf22ef46038f2112de0bc492d4085858a0fd4592407d898e0d2c5368047064634b456c8125150228fc9168a57058a12442208541052e2b3c12e925a808f011c55881fb022e01f453681990f7e2a8c04281432472118409284c107f22a041048789247601d476383f10fd63b9c460871917221dea042c04707762a8c55881fb15263ed4567832f235231bc7c880751d8e233461d83a307560ea4042888f11ca08b42c188191f3225aa03ec117008e3ed455881fb15260bec1d3810114ae01f451f8d7d077631c402d8c6f12c210b4567886b1f76194a080c047156207ec54984bd0f7e0eec0808c6f159d01f6195821505f6045c02381fb14ae0b1403e8acf09821efc23081e909a60a5c19d8abd043a15642b684250f3501f652b82c5065608541d382fb008e07ec31b844106ee01f20c5c8e511c230ec5c88e6d05861dea08bc04703f61a64343818b15b1011e3df83ad0202295c0fd835500aa1a642b3835f01e629b41918461058a0fe4023807512261f9414b922f12c207a4073885f19b61cec3ab8f4913d206fc55182e9022e2d2a023c35f0a56159c34c8c0f0202015417088df040e011c202923a875b0d5451f87bf0d3207ec5498acf0cda087c0798a5706460d1453682c5084e110432443778f0a2af21aad2130f7d0d266fd84a8849b3b1c4898d1c83f702a4536922d0136295c1628c11147e07ec34f8d21064604945408789049a11042a88ace83f70d241bb810103f602a4307913d1f6a29b452b82c515462ac44d58bfd024a0d540c14377a27a18720fdc1fb06910d56763878915010d260548acf14da15bc608809b010628fc1878a57064607cc1628297157a0cbc2129262868f15bc7f543198cb623f44918c2d03ea1c8c1308fee831f196c2fd88b50ffe28043b387f511fa248c48791a307c6213c0fa87231a7e063a178c78715010ace241853a815702ac7514299819a033c24040ab8f1a1efc3c48017053244cc15986a705e2118c42e80ab10d2257c6fb914703d21c648278e8d1682360a178c78d0f7e0acc3538d7d065d0ace3c480170f1a1efc092846308ed0a663c485bf0532473c0cc832e85330a643c480170f1a1efc209879910b90a6614c8187065d0a663c6827f86fa1efa138c4ff1515092e1a08b21063909261d1854083e3014c1a38d6103e1070e0e281c3002622520c7c71b1d1e47c47a2874d08d6070a09fc24904fe092a07ac5c50b7e3a8c54b8f1f14c101d607a8075002e049409f8ab900922a5c07a834b031d01d63b4813f00ea2af41268ab300922a5c07a8a3304e2292c0e5833107021e1c55b844f0bfa335c60589530cf2) (q (ReplayFast.packedGroup 6 0x454c0118acd065a0cdc5328a3703be44ac66a836902a7196447c414d8f06440a0a4c1431536052455a8f290b2217140a68acd0f6e026c56585bd151505362c8832d066e2efc5328a37069225820a4c143065e2b3419b8459146d050e17e84bd146e0cdc5664133892a16642c0410d928a23a449d8b91054d040649d8b0f172224f470a81eb007902de0d08d42813b015c4028c9912a6217c1c0807b001a0b2406982e680f732644a6888d0f5e0eac142838100ae08a440c83070b06033486582cb0265019e833814880cb0e9c224405d815e0c2a02dc2c5074e47b2018c031005a149a02cca5b151628b425d8a8c808f02a454240239d3a1d1c02385a300b601d42e28beb002e016401182d70b8a168c03d87af050a00a402e88e30be63dac1e3822918fe201c032405d8b460172011c4130a16168c34c8f7b05ae168c2e28beb002e1ebc1428029073a008c1b48c7f12ae019447488031ed6085a011cfbd004501962858953129a255c6fd888d11d2148c2c189790162034202cc5a300b601d42e28beb0a163a7428d806500b2168c2e28beb002e1d1c4bd80670482257a033c7ab0f0e330a032c5a300b601d42e28beb013a01943d7839d00ce027402385a300b601d452685c50a160bec4e28f0b06362924073806b1f01027674e868d008e168c02d80750b8a142c91c809d0e321e8a04ece9d0d1a011c28d927719b6082478683f1015248ea02dce9d008e168c28d878d065e1e240a18017024a0e4c14e805a80cf171428585a30a36016664c8381129a353c5c8888d050a00a42c0858309b208b440c80cd1ea5012633c8af6808f146c02c80490f12005c19785a3008e050c0928301242602aa023c51b00ce016402487850f120cbc34385a30f1a014402392332139011e04e80ab0a36019c02c8049065e1a1c3c48017008e47a40924047813a173c05585bf0a36011c033805900921e14028832f0d0e1e341418789002e417c431852b1a8a108c6418453094e163488c8019050e02dc6258b0512fe296c5338c811452058412140b78ba2173c10b85a312c2257c6fd8bd517ba1e443ca8d2902a609e4750409d80b201243c287890b46457c748405980ce168c2858059013a1a1c7bd409d8b4601644af8bd50f221714285888f0b0212b43ca82790b0605344b288e912c23454033860f013a02dc01883e500be22542078d1d1e4606ac565822108ca123a05bc05912c237ec7a3409d80b225846fd895f0a16019c2d185210d32168c5ea8bc280b3171428580670b46027402c852107f2150c6e2920880b3011c033809d0b8a142c28d85a30d0e1eac38c8ee70c9e10b402c81b7016e1b5c25a40b78b8a0a143d587af0a16168c72888ef05fe254c4a6895709b22234474858302fa08b440c80b713da148c066c0b1029604ca05bc7190c6e1714285851b12fe296c52f8d1d204614845348313015a0fec0a186c304c214fc520409d8b8a142c2d188c11bf622344a987910f2a09e42c1814d0b0212b43d787ab050a02740be86b909b2005c3c38ea0812b296c5938a6280cf011c3c6851b0b46025405b8049065e1e240338017174a2f546108101019a298c55382cd0ace2ef419280b5149904063c48ba5002e0cbc3c68a5b150a0b342b38bbd064a02d452240cd8b46011c05b804900ce255c474894d16fa254c6fd8789174a005c04a84091ed6467473785210a521d94287837106ba0d6c0a58295019704d440c822c816f02542d185c522f602dc5938b9d1bf6238c4a9810d0be502de3f28a5a812b168c4af8bd500ce019403a40678a361e541978789229a050c8d940658b4617145f58065002d011e0238e9d0e8e146c19780750b8a019c03dc96112be37ec5b1824080cf30bc3c3920880cb168c4af805d97aa1e1c15c40478d2630443c6851b0b46011c30e814300ba02ac03d83010a1212c43c48f7b119a01d43d58e591b310176349844d1f0a35141498652808f436c3498c1108b61e3405587bf0c6e1e3428d85a30ed2050c03d8067060214243c4807500d636643f4842d00023cf402782b911de089c49a8953019a17a425240338936125412a8480805700ac019805d1822011a02ec05d005616fc57f8fb480670174015803321b60eea023c02b0ade1efc019805d0286295c31b86a51546011c563809515621e64540878900ea3b1c03240958f7e00cc02e814314ae00ac0238f8906be496c62f8a6c80cb116c03580650ef60a140c08c711f260f7a02ec03315460cbc03a850b00561efc3528047158e3b1c48980b71562032c52b806b012a017461080e7073a2f9491640cb80662a8c05b8ab1065e244c76380750a16011c5638acf0bf600ac3df86a518be01ac04a8a6d00ba30841a289a8816f00ac60880cb05ae00cc1978913154601d42858acf211e02dc7768e42816f02dc065c02b0f7e1a9410f8a56816f00ac3df86a5058a0d1c5364095805600cc551856f00c901ae4668c3b173a25843f585230806102a032c96100d62592030c95f111e25846fd859d0a46052c2c1405780520a1411640418a161fac4608b911736223401482850fd2160c05b8386805700ac1a2806500aa0254020856701fe3c2c5788f1d063a46dc61b404180ae010402380331546068c5498ac7156226d47638d0500c22b3c2168efc812b011c04a40658056010403a8a930066) (ReplayFast.packedGroup 6 0x156c228808b1e160c847188113051a04f4498403d81660172006c18500ea2aec0508a4b01462af40068323065a0cdc5308a3300ee00f40378943127624045c88e930b7e3a8c07f86f30ab630640f4877f085a2ad46018ab680df073c03a8abb0ed61964251807515762acc38188670732357455a829f150d00f603a8abb0142292c01e806f03be2acc07a876b10ce0e643818ab5150e1c3c14f407780ea2aec0508a4b249a2acc07a876b10ce196403b8ab481eb2acc03a8abb0142292c4a1893b12022e4474985bf1d4603fc37982a30ab630640f48a87085a2ad42998c28807b00446a69116801b047403a8abb0142292c0518abd0746264c07a8a970ede24f449d8945128e04345ce887917222c3c47487e11b2a3a4c610803d001a298419e81010342052c253815107ae0db40c4832907a505461d182f707a220640c682671fa9052e19e80111a9a32a2080c3d907ba17e41b4836d06de0de41798189019212bc294403d956601d455d876f12762e447498ea30b7e0e8c6108d95161e0474086893d0142292c0518abd001a298407f86f3007a0cf40808ab501ab08244d98bdb01a9040601c83d2807b1bcc0f480ff00ea2aec60c8ab5189e386a006cbf7059a00f4006826e81eb028c55e80751576028452583a30a361dbc49d8b911d26308475180f51d860404519411d80ea2aec1d18bf100ea2aec08e836d0b1e028452583a313263a8c2e885cf0bd61dbc49d894717221f846ca83dd051e08b41678ed5152d04761d18b81134a3a4a051c3a300ea2aec0518371139a2fc2079c6ed0dde0684242844306c606bc11740b18a2a22d2051c0751576028c19b8a32814701d455d811d0162028c55981df00ea2aec079878d1d8e44ac1b481530945028e058832300ea2aec0a586590cba2ad40a88a611be6028c60c415180ea0cb455d414b80ea2aec0798a970f1a3b1c05889930ed624f44a28c05173a2f5447490771b0e1bac37a879506460da41c283cf0296017c20488bf029d052e290852901923cfc1f640f380ea2aec079811d865a2982079c0f3150e01d455d811d157240f449e8bd501620c8c17e90731c8a2aca08ec0b100ea2aec0798a87064609ac55983990cea24f45ea8de3156e231c55a85fb01c241cc65a8369037e2ccc1fc8d6b0a7103ce05880cb8ad607c48ca40b180ea2aec1998a4a814302841a88e5a81430dac03a8abb066604744a387e107b20b1c49e8c0705ce05440658ef307ae1f5c65c887913260d6c68481a902e602c41448b59026a206c40e882b037607dc0e884f30e3e0282065c36b058e0d4403a8abb0666396c0798d951d262fdc06583d907ae05dc1bc8803023a24f4603887905ce0a8468481a116fd047603a8c671575032e1b582c7110a220c42f887905ce0d6c684829502fe02c40a580ca81e70dac163833312c2257c4b3885f180221e43f08cb905ce1db41ad8d0907b21f5c1eb822502a20a240b980b10579028e18b89f4812b19a469c40858bf630a408e81f880f701ec0428a4080f701ec3bb809501c2355425e8a6114c6028c119810914ca1a940f68a6905ea29b40df85da8147025425e8a6301c201ec3bb86590ada1a9c86a8a6914ca17ec74a85370b1e0ed41fc88f514d9021603d8777012a15b405186a10d4e021486a8a6314d2296c53281a314da444c8e98a5e814701ec3bb80950ada028c4a88699092629a453287bf0e420f144908b91191a01d4313854e814728a416b807b0cb2298c0798a6d1816028c3c5407b812a15b403d877c81e728a43db8a630efe29a453380511cf9028e09280a2812b03cc5318a5d004629b43db8a6912fe0254532832f042606dc39085fb14c223548ed8a5b0a163234608896112be258c4b38a291bd237ec68a88af111e249c3f082bb200a252c50886210a4e30944a085830b023d143a986ef0162086426783e919d626ba04aca5d004629b407981ab0f6e29a44ca8a5b09fe062c53088d523b617c462b809483172974011878114d903ce0d58a5d004629b40418a5b036e1a1c0798a5f0f02008c53687b714d2298446a818b215d06de52e802314da1edc5348a65065e23548ed8efa83570c8c1a58a41069a28a452e802314da1edc0db91db0356296c2f38a63039629a415d81c9148228a452e802314da1edc2f38a630ed21e1c0f541c9948229645d28baf071501ee0db81c900f61efa0e4c1c90ed20d2c520834d14521edc531877f03d729a453380911cf907262b6879f014b029429a41b7869a0d2c3c483c8835706ac3c088d48357116c3db8a691a3a239c49381db0939005664c8c2b002901ee3db8a6d004629741be8a2914c225fc2638323069629048ed85950a0e254c4a6885f1722223400a807b0396298a03dc1c1037e1edc536897f1942299c9048f490f361b5c0a383811826353c397807a802b0e046b6801505da1d9416485830b02353c0a584d900f5068e3a38e9c82fb108433d4161903203320a4ca4710aa2a520a1c14d159a05240a1876f12762e445df8ab5127a2f543c08acf22a62f8a0a6c09b097a0cbc5458a9b156a008c2c885c5159e1e0c3db8a7920ea2b2a0a4d1030f062b3c0a48acd097a008c54d4149828645bc881839d10aa1e0c5678aa9067a0e342f68a9b0ede41cc210893d06d22f5492b87948287050c0a681488287050c54d8323159e))) (q (ReplayFast.packedGroup 6 0xefc02a842d244a46dc3ba864c81271e040af40738f0200aa036c1a50609019e3db801b0ac617ba027c1990ada00542d580e1091201540538d5b0565008600d80551596008402780671bfa293a033ca37002a005c1b5833103fe3bc2027c01b1596472400a80171106221c493872500a2013c527807f0efe00aa027c02100aa37f2010ca3700f60cac00a801700362b2c0108ff3149e0534357821e8043005400b82cd110233e45c8832f0fca003200dc055002a005c3db802b0046013c34c8021153628dc4cd8bd105f201ec00d82cd0b1e0f0c59e8a4e80431edc0158067009e1a6400a801717a2049419f802080cf008c00a8017145e0cbc7338be312a621ac70b80e500f5013e3db802b0046015400a8017009e28bc1978a9b1532399c5f1895310be21ac4b78e17148e37f403d404f8f6e015459e803a8043008403d403b802a1842010c015002e0bec08481248037157c29a810b17e9005607a801500f600844b0895f10be21ac61d8d1517aa00ec036807300360b1464c832516ee163c2b6806680371e1c02786d7002a01ec1d3801b016a293c5248ce50a5a30cc51391df08ea2c92039c02112c221ac61d803b00da1e1c25e804e80db1e1c0278023002a01ec00d80b50f12262c54d841d1d62069c523809b2241008605a801500361e1c055920880371e1c00d80210f6e00ac027803b802a01ec5a38172804303d43c3801b009e00ec01080b51c0e005403d911b062a05d201dc78700a2008400d80b5002a01ec0808a9f153628bc54c801f11f5008600d8021222600ec861800d0f0e0144015804f12d900ee1be80218202006c54c80b515361e1c54e898b0f12003429e801500f600840288a9f003e00ec32d845b0ac62fe452382c5031e145c28c8319180a242c5088b4f038646ea01dc787153e007c0288a99016a2a6c3c4800d1506197c11f80f48043006c3c3801500f61edc015804f168d006e00d802101e9006e00d85671dfe1e2400a807b0136179c0158ec70046262c5178447148d00862b38eff0046005400d80b5153627445178a83016a008c54d866d0f0e2a743c48f2d0fb5006e2af801b004a10647d18537019212f42968f0f0d321e0c29684bd0b1e0084015401b802a137c00d8f790211006e036801b03ae06f43c484df0abe02d400a852d0422025c04984570bca154a00dc01b00da1e240068783005602d400a855f0f0e01ec039842101f2052431980c90c5a06fc0ea869900a203dc01d82c512da1b6c51c83270b8a0ba45e991748077339404c4021816a005403d8f030075006e0368789001a1e0c01580b5002a137c010855f0f0e276426b852d182a037c02a85350b1e05a4255811f064605041b381b9013a1b5c3178699003603da04ec0b5002a157c3c3807b06f60266661896c80db00842af80b50f0e005404c80c10206044429b8535013a01b42da816f0956025c13183c106cd027604c80c10f12157c3c185ba8133157c05a8b4b0aae13a426f84568043157c05a8021018603140888098804302743c48191004206545a540b5802a02d40a9816302da1b5c093816b01ba1a1c281862f0842106413e817f0abe062c1b3813b24a2232c49c85348277049c0a9816302da1b5c0b580b50d0e18bc13e801501ba140c20c817f03160d9c3c18789027606120c5c4c3077a489a0c2c55f018616ea0bfc4e3098205de19d820c82d705b43c3816a824f05b43c3812702d7013c07a412782da1b5c0b18153016a037434385030c5e108420c816b0502078c1c884e3024e382a0b6c16d02e71e24006416d82da1edc01581730f2225345c880150fca01ea0b9c16d0f6e1654015416d8f061efa0b1c78302bf118c3df415390a202d608080f5016a291c3c68789001a005403d8ec70612326205ac78d016903c668080f080f30854006807900f610746388961187621ac2a380eb01da1da400089670fc2217c2c88a47058a1f241928c5f1bee054c0d6824707a9054e31b83b700f5052626481e681f3157c07c412782de0e6a00ac01501e9044e089802b0f6e01448ba8f611eca3bd44b18469124e38d2089c02b0f6e0c5423f8abf0cce28d204ec15f02c6382a00ac78d0f7e027400a82fb0f0e05b204ec78d0f7e005434c8198802b1e1c08987830f12005401580231d8e3cb40118a9d1cca2a7c07290db0ac61a9448e8c4903ca353a00ac3510f12044c3c1802b00463ac420e8a9d145e262c0068ec70c3e0054523833f08c62a6c7278961187643fc890401599320e04198894d1a9e2e44446872f013a160c2c0801500ae049c24d81c104c101a65568aa7152a01e40348a8482271e0c089413d8b22003208ec5911df61c840138a8482270d0c3df8c6b0056008c3df87891d8e044c54c898b001a0d0c1a88a9b1e5a047409e8d270f2a41dc1c2818d0292258461d921321fe054620e91208293175402b413d92a6253461d8b910f5e0e7418d80e70fd2052208ec3811932353c6a1894d0e6606845c8809d07961eba089c02b00461e24796802b0046044c35087891d8e353c91c87871239044e011836907023ef4523410d887a0e0a080c02301eb1e0c01540b1932e196c5c340a3805a00bc17640a1802e29fa045c49b092a120203ac18d1171003600680750f7901de17582cb016101be1d486b30be63dac1e68217038e08aa02ec0ff1e3a) (q (ReplayFast.packedGroup 6 0x9c03d80010042292442e801b14a625ec00a8017073e004c5d78bc51a36021c608896112be258c4b280eb148a30ec43c892711d213fc8e98d1d0ce23ec47f385f7149e2144523859118da3cc407983888043000400a8017024a3de400a8017006a008431b832f001a009c03d803100022ebc00d81250b8a03dc617872112c2257c4b291e91bd221ac68a887911da23a432c809d0c7e208c31e8f191dee3a6c21b8b8706c9008601a8031003600ec1978a9b004200342c885671dfe1714577403b9916004a01ac01b1692004a018c0150002005c8fd8124804f000400a8017004e00c42b191e5024900c6018851b004e039401380310a3600d4197800d0b22006c7bc856701ee3c742df8aef0e423bec03e8a888063009c01d803106be2a6a018c027003600d40cc82f9068a00c409c86ae8077004c1a18027003604e454f872105f2159c03e8a988063009c0cc816508fa31d2013c01b00020054013803b065e107407b8031152a3ac40228a830152304475540459b222a6a018c02700760cbc0068591003603dc0008015002e00c47ce812519c230441384031804e00ec197800d0b22006c07b8031008a3a8c77d4045802a009c01d832f083a00045428047182227e2018c02700760cbc006801b01ee005400b80310b9613342c88e93025a11ba01dc031002a005c0c38798806b061c0094031800221745248027148e005400b8e93024a258461d8f8101ce2f3c5278c1113c9009e00d80010026376c0c3802700622924529885d148a199427f8f8f201900c600d80f7002a005c16380270026061c6ed801b1afa14b432c87bf0f0200347518e9312c2258c6f48c3b1a2a249c058803105c6450c04f8a8880631c845428455154e288401a8f45025e04a407440278026061c00d8acb0026376c00d8015002e2144296899b1f3a2aa45458abf09fe1efc1d18e9319c21e044b18965001a249c474808f0b26165c177843501d1007e1a9806c8037005400b8001024a1edc0158023002a005c000837d148e01fc1d1895f1d2630842df80ab1f5e159c02d40138076000600a8017004e0d2c00087b721fe00ac04d8023065e3b1c54d8a8317c600344a98c3b05c62a54909801a8003000400981ed00c5004e013800118220d2c04180131c0e03dc00a8017065e003400f80230a161714277807b0096044c8ba81e912c22d746ec8c3b01ce0e747c0810e803f009c197800d0696000460880830026014407b8015002e2a6400f8a2f0b8a224a000c01300a203dc0138015002e026c197800d0002164454d8a83153a41f43328031043e026422586a1003d00c6541841d152a3ac46e34001804e026c197800d0026014407b8015002e1da4022821f006210740278ea30f56050c1d18ce1023a183c77d896112be3c0427e8001150a37ec7fe8c6d0fd60b4c16a810c808b009c02286af0cb2026c197800d002603dc00a801700d22a2c5418a8d1e32016407280470b962c64073811c80d3009c02286af01360cbc00680f70f4a009c0a640458cb21a8407b80b509fe004c04d8027065e00340538051002a005c03485c50f6201ec4b28e2d11d2011205ac02701360cbc78c80131c0e003400a801700d21714277807a814f014401590a5004608fc541409b8b5615b402a809b017d023605580731d45019e3c2800c80c703842b6834b098e16ac00a848320e60bd46ad853a80632a6c75889f08027005400b8013097a1e1400685c50efe019a009c015002e1ad4013803108ee304400685c500d201ec617896112be258c4b28c3b1a2a223c49388e9011a1edc07b809b009e087c32c809d09de145c28c850b1e323bdc794898b24ce1c8406d81f51bba449c7a2823d0026018c036409d8916164468e8aef0bf62a2204dc3b52041013e006841d009d02360138477001a1714608834b0056318c01185670ada0542034c02708ee00342e28c11002a005c025823b083a013c3db8067811a00aa027c5c5002a03dc458806912c230ec89091ab0b2204b4577403180ce00c43c28ea30efe005400b802b009e02367638bea8063019c00a80170696009c018802b015630bc4af8bd50f7e43fc084832f1d8e2f8a018c015174a01ec0138067002e0d2c3db84d101ee424c197896112ca003420e8ea31bf621ac47484ef006211542c88d1d09ce33ec2f983f301ce03240ce856f0231019e1a5802700ce1c02018cd331535009e0af84ed004e00c4343821e80db02342c985848063057c3db80f7004e057c00a801700da087c9188c8b06be196403d8b0512c2257c4b189651bf6223c49388e90fbe01143c2800d01321644018409995062e8c51740318b8a142c68e904309de00c47ef8a8902620cd422140458f02007c022800d0b224762049c6cb08be1b22013c015002e009c0af87b7155a024c5189231150a076c5d140978f020032049d231004e01b454a815f0f6e080c3bf906e804f057c036853d24621edc07b834b0126107400685cb002a005c3b4802700f62e9474984ef011e139c4b0895f12ca0fac21680e7000203ac076886b10f223a404b819d0132194c0f48e150efe487426583cf013613f42c98d0281370b34719835b036a08c41a982510451026634a8c16812f17dc2f985911839009e3db877f24620d2c00a8093001a01443bd802712c2039c61d8b5d17ca3064736820b20ba) (ReplayFast.packedGroup 6 0x1b94371807b0036223c43c85c50e5e1cc435d86b90206165c0c6822d025e16243b283628037183c04e879f1216223c43c83a306a2171403c86e50dc617f403d87b312c2006c368810904b2165c036835906ae03e407d919500b1006e44788790746171403c86e50bfa01ec360810b1fbe006c2bc836305aa0b4c045401b8b8a0e8c43c810b111e0d442c1801b18a1042e3b2857f06c50426368858104b2145c00f41038e5e1cc435c8585025e04a423d4101911e21e47ef812924a903ee37186e5032e06342fe835b06ba1b0412b8259025e0d4c183822d07fa10bc1f740f981420e8c37286e30bfa01ec02682c701f203ec43c835b1a121aec2bb8c5081f703dc05040f9874603d407bc95f19e503d61638879111e0d6c684812b04b2145c1a9401b81420b4c00d40f3911e03cc24d858081e7223c45a904305a60d4a076ccf1063503ae03c80690db2011a074c0790db601a2072c6030e5a2e2206fcadf00e60cac03e40db8d1e064a062c6f3054a2152035c5d300d5000e1648002804f16a401340c38ae61792060c573028900362d9800c817f177c00640b78bba0032012c02508a233a2020c5d3008101ae288806a806f1e0401b4003800610fa030c50b00c102d634e81dc816312bc1a740958a1604ca016c02d0531019e19e8478805f00bc20b4053a37a01e2015c3f108e500161998ea701560c8c0338a4910ba025401580b1148a014c05a8005233502d634b8bcb017e0afc15640b180ce292404a80b480cf3a9c05582a31d4e02ac0588a451b1a3a9c055832301fe2f2c8cd8669073a02dc216815912762e448808a51177e019a05bcea70156080419180ff1796466c2ad851302b205e400640b1815602c475340b59d4e02ac191853d10ba00ac05a8a4f016e24ec1cc903d149a294c39d90be816f2e4475380ab06462ba43d740b582b238bc49d80e71722316418f40958a7a217475380ab03d208148cd8095148a19a421c876b128624ec4809172812b3a9c0558205233614f442e8005800a3524529402b815603ec191831f0056466c19980ab07722f144b08c01012a466c199800515c2294a015c0ab01f63a9c1918bca800b02ac7538005233600ac3c182a31492217402986a914862f141d1896112ca30ec60088e910ce293405b8a4718da215c21680e7091a27f42788e4680571594524856b148e142442e897b0e8e116c05582fb0efe294472690371dda3e444b08965017237ec61d8c0111d23da44338979087a1e0c52182d304c208bc408880301de03448f982ef0a4a16841a74005816a00142b2856b01822922002c005005503062f68a46800b1e1c002402b815600ac5e285bf1e3a2172015c0b5233625844af8c0117aa453c2d1858f00563eac52340bf840a137409f84071c6d02560ac8a44800b294405a919b012a294c6728004812b294405a919b1d4e02ac66180bf14923e6c2f68961148e34546008095005602dc52240bf81fe0a8c52286690ed6250c49d89011722398424740b79866107c2b589d90f9902d652b833300b502c607f8341063900060008fb68157000465f40a980021282053c0011e9d00de0008036807f000401f401d80020072051c00110b1027e00088ea813b0004923409b80023eb204cc0012189023600090f2810f0004800408380022702040c00118f101fe000857080fb000451e407b8002269a03cc00115a501ce0008a6a80d3000456b406380021ef202dc00115b501660008a9080a30004557404f80022a82026c00114a9012e0008acc808f00045624045865a21ba01dc6b3050a085a01ac5090b461e546a18953129a067c6fd8c3b17222fbc29185471f7231c4018c285070d00ae3b7886706662932013c385016d008e754851101723e943b3884f0b0500861cc8a5a803700044d38a7f15a604c4094808a802f00043e040158002368a009c08102690006013807b0046005400b836b000222144a98961197a33cc74985eb0f2a01cc006400180420234010801b00622ab4013807b00460c940008015175e21ac41381e9002e3f5c073802b06d6217c5cf81c5039a06fc1cf82e7007a032405188a3002627b44b3834d0fc20e8424f8cbd07ae091c7a5827b033a0aac6088811022a09145428401009a19642384031804e01ec0118325002a005c1cf801b06d62dbc4b387e107ae0aac65e819d10be028c0158b9f039a21ac1d28001175e209c12380f7093e09ec2e581e91fae039c0df82e70192004c010834d023209142b6869519c20cbc03c402b8056009c03d801b00460c9400a801706d60e7c0098215004200045d78aa715863ea44cb8b6f010e346c4b0895f12ce03b40758c3b10f21f841ad8247035e304454483d50e4213aa015c02700f6005400b803113da00ac4b0403180420232015c02700f6008c1928001002a2ebc435882703d2217c00b836b073e004c4f6896700561f841ff402b8d42005400b834d048a06fc5cf40238026008400d8001002a005c529885d006200d46088a4d148a14b427f8a47004600ac3c0813d19c100c6013807b00020084524885d002a004c5d78031149a2f1468d89610a5a30440f48c3b148e27947b48d0b149d00d600080211492217400d8a530026085400a8c11148a13fc3388bc523a625844b18965149e228c49388e910a217dc5238e5708123cc437790408063)))) (q (q (ReplayFast.packedGroup 6 0x1a1416b807d009e160400c80fd0152009402c8065240e14847cb85230be2119c017802d08ca15ea01dc07f10b620dc47088c1008e1a1416b807d009e01ec3d587af0e321adc35c8f852046193c3b3805900ca07a44279207006a40c42f8858108ca0064054806e80731d1c027807b00a2029c284803b00fe2304470885b240e00d43f58039030617c47d087ab050a045c22e86b71a0d00d63a3807b0b461ac401a407f9722207c35b87aa80db00ac3cc4065808e1b5c25384230c5900ae0158016807301ec02880a7036100ae0188013008e1b5c93d804d0d1601ec015875b09ea01cc32781e9046a01947f1805a80571b5c0098047001200c4345800700561c640318fe31c2618b40df8039040a3c5c1f8824a8073011c36b927b009a026c05587ad12c2217c172836b011500ae345875f0c5a00ac93b4031809600240278079000e00c405080b702e500c603c80070012013c018804b010201b404b403186a20004004804f00b6168c04f401f8dba1b7c01b86c100f6223c00f80368013004c023807900f600c402d80090096000401c896112be21ac61d8d1510f2020404b878301420e8c03f858f08221ff42db85b9009a09943cc836b01ea02d436e806880ff01fc7e9805880ff180c03d82e300a215840528e950cb2013431e8cc501ca10b4219836518ea01ca004c03100b6004c023800700f21e0c3cf80a100be01341b583a301ba016403d8081012e01fc00480511302023c4af8965086221e444788e906b63c54360826d003f096400f40098ac23cdc63a8f1f01fe3e8c06b84531c620024061407f812e0204050805f009a0dac1d180dd00e602ac749829712c2257c4b2896703d230ec43c88e90fc20d6c0468db5049e096403385611e6e3e8c29880a52156035a033c05900f601447d88f1506a5017e06e82fd01c205f406c867b0822038c79b814b03b218a40bb8c76807300e472683a7010501762e28172804f1e0c02d40158746022a003c015000e013c009804700c61e0c05082c7009a006e0be814a802b00fc3c18062800f00c402d80070b22025a003c0130062016c013804700f21b5c00a800704ca09cc13b826d0dbe01a400d805d11822e4404087ae80bb1b7c03487650dae14841fc8d810eca14841fc852301921b5c025803912ce1f846da832305b2013492f8b2b05ea0e3c0ef8067007d006e3b2876300f20e7404d83a907563c2c6c680ff10aa0c8c03e8321009a07a416f82c905963f8c02580010036230441b85210c6a08aa00dcb9116a624240fe8c030da20fa400e40158eca12cc25b8521173a238c04085f0800f017c02e80150eca01ec37e80351222245c48c891511a6068400d88bd10ea25844b289671bf623a43f085230a4225e40a781570ba2173c1fd83d907b608b400382af067101763b2807b058e0b2c00b874700ba00d44b08dfb240d017e03d839d0746026c1d483ab10aa013400a82cb05921d943b186fd006a24449038843045e0ca410b88c104b6125c48486d080631e340314027804e017c026801300b6029c018896100ab3a4c045403180b6029c02887651876151c3c180b901ce014401d805b014e146c02380a1007e0b341d18e93067a052c018896712f21f8400a805b008e01ec03480350bc61a6c139827900fe015463283da80bf016c163808a806301443b288e511c230ec5c88bef030200c201dc4b3097212dc2c58d02806b017c48c86fc804f029c028807900f61b6c37486e7004e022402f81bb032e22fc404803b070200d201dc5a3004e01ec026803b00e60b4400380d119f62fec5ce84310876238c882403b8b4601e419e80bf02461cbc01d40318eca014405380310a8d02fe3b2876312c2257c6fd8bd51aca148c3ca82dd009902763b285c518fa1eaa02ec2d700f600e43d686b317ee1ebc00d809d00961cc404c85c503122064167805d019e0dfc09b815d110502763d687310d662fdc11640138c1e0274009808a816f1714036c50b1dd90176026807b0f5a2fdc00d87190e6202640c4806d1b71006e35983290f59006602e80190e7a31ca009c60f013a020403c86e30dca183c04e80eb003603ec1a885fd02060424009804d021602dc6f98c190d22081482e81070552081c6fc8104816f0d440624019817e02dc00c40c5867a215406286f301fe387c06a410b9ad20142009c1090dca1b8c2fe807b021e004c39787310216014428488231ec621ec5d58825240e215c0c68291045a05ec1b1410b874621dc0864013821e042437286e30bfa01ec08883a302260464287850d02161ed40e2896112be217c43c890b06ea0d8c02f81bb116620740098cce823317f462841138bfa142c2c88048822317f403d80510a1249bc4118f6318a224345d58b39240e1354148410f8746096435d86e50dc617f408540498bae01f40248f7700b104364b785d700f9042e03d8c510f6a0b6c4b081891bf6217c2d283750c360d82084c0730bfa13bc28580968207183c04e807b00f217f4372801b0dc603ec00080970a1616444118c5111b20ebc1d882b70b0103ee03c85fd0eca01ec04080971d261644079895e8037183c04e801b012d03e602680730156409a05dc0790096000405d8f9a81ef0e3c08d40998342067c23d401b8c1e0274027801b01171e0c050406d809a026419884f500f9006e07b83a300f2) (q (ReplayFast.packedGroup 6 0x14141d1836b058e0b94606885b05562e44859875e8023001c03480910f6625844b1885f124e2e7c7e58cd8801f17141d1836b058e1c4c38387fd01221ecc4b0885f05ce032479b400b80121e0c05083a3001a01341b582c700f201440538c2112c2257c4b28c3b10f223a4046835b04aa0964033809680131e0c0048097001a00145db8b9100290026006800301ba005c38386ad1fc6025c34280050b8a1dbc49d8b910f561c64327864d09c20022001c7830006003428d800b009a011c05083a3001e14f404b85c50f5e258442f896f00fa0a8c0558020801f00340058783012e1dfc013400b801a000c3c1800f012e171400880050a3600644b0895f12ce217c60088790fc22de43b6800b058e0e8c1b58cb91a12463c173835b035204c414490331006210c1178f1b04d1002e53b90530cba28ac0058a788033000c3c1800f012e17146178f77002b1dfc0184011800a2e045e2400f801a00143c1800308b61dbc49e893b180e2e445cd809700222efc2438b79220e0a6c3d4888f1d2600a45398e6d0a223e4c13a800f002a0092007c00f07d20c3200ac5fb00ed000e3c18015001a025c00c8059009a011c0508003064602ac198807d0bae158457880ff1e3a012c21684e9018633cc32f85fb0336258437d831e8007000c02c402d972233ca001c51b001a14f401080a105f617141d1804d058e146c7578cf3024a25844b289670ac22bc42eb885f1a2a23a43f0842d00961f5c78a83a10cbe17ec6ee8003010900862e280a1074601341b58c2f00e600e44b0895f12ce48bc43581010fc202bc01683a101e100660068783012e001400c8a6f170233ca00cc00d0f06025c00285c50ede24f449d8945180a2e444748cf3178a3c544c18a770cea07bc14287ab0032235c39781890132165c2f940158efe025c3c1800d004e001401a876f127a24ec4a28c05180e21e45c888e916f200542438bbf221e0a143979143220e19d446b80210b1e00ca010c783001a025c01380050ede24ec5c8910f006a24f46028bbf220e450c33a88d70bfa121c397871910f200546178285180e2de44a288e9005e005c01d80c909ea04940108a250f2e334c359815502b60b0201dc6750a720fe431081cb09ea008201cc0f900e623dc42d4035949a29145248a430cea174c62a402f8ede24ec5c88034804f013402880a101460b1c124402194623a0415a40158ba629cc692836b0746464c2be8026802329242e98bc4801b0054006802f002216dc76a80210ede24ec5cd8b91067a0e3c04b8179073a17140768e9314e500de7648016806b45048968bbe80673c5404c85f2806317148a0402f8236008600680150f06025c3b7893b1722006e5d28bbe801b1dfc00d800d0ffa0e5408d401b801a122407080f7067a046c00d8f3705020044028803300b2011c050800d0176025c01080e7183200c2006c77f00e60e9c01780a3006a003401b80510a821e0c01f4037806a003403987e512c237a43fe8395005e028c00380471d320fe466e8622806b01e401780a3000e011c039807b002a3b5402880a717fa25844af886b1876223c4858783012e465401f80a10a2217342a28059104e3f7c049842d131a02ea017c01700e600543c1803f012e178c14b807d03e6017c02540218746139a00ac02f0b6e0084191848901c2046c00a81d30a72105459080c702ce045411c824a802b00bc2db80e10066005476a802102fa03dc0218337146228ac2e58c548067106c107402f8042004408d40158042006c191801501ce122408d8281005e00c638b831c805f0384010811b09120a043fe8397002203dc00a80e705f60b5c10a81d3067214e44398415101e02b406380ef02e2030404b4015802a0144070832305ea0bcc14087fd1e6d005604b801509cd008619180df1d8600c4010807300a20284019839f09ce025a010c0df1d860c8c01880cb005e0082019c0e701be3b0c1918031019600bc01083230062037c7618051014241e45c9803280430084196893b14be29645c8907880670c8c01880df1d86032c070802f004201cc0538c7112be21e405082f306d2004471985b7024214e420a82f503a6031a018c38f20e50086196802114c500be17e80de805b00f4069402b8d6a001c03d86c900661b2a00fc3a30f6a007c4af825524b9009e8c6835d14e50096288877b050a06045ef8f9309b5007e28583a30f6a257c447809501e50066142846c80270fe46c0400985161d7c11a82de800f004c03c8009009e00c400c804d004a028401386d7008e001c03881e11e9218cc31780e900d20244344805b00b2108c0408d1d07c2238c00f8096800f004c03c8009009e00c401280a1004e011c03d800701d201a4048805b0dbe1b7404080970a1600ac471895f1a3a170c3d9805905221a240a38e3a8057025c03d888f025600da003c013000e01e4004804f0062018c02386d70d0a18b41fc80270102025c2858521118222342c086bd2061009e2d18591012e016a012c009009e009401585a3004d00ae009804700621b5c00b86850c5a0fe4004804f0a422304004804f000e05cc2e2850b00fe01e200cc0170062004c03c8007001200ac03680a1009e0064012c50b02e5006602e807d0072013c03f88c111c220dc42d803b12c2257c7ac8823111e182c35e80190972169401a4019808e) (ReplayFast.packedGroup 4 0x1dbc3b580198a16007c4b0895f12ca37ec44788e90a4200462c085f107ca126423280b08013003404b8015002e000c00c8009010e0c443b7839915920c8c0298011151900260068003002e005404b80190a161d1c2fe85910ede0e64199801f12c2257c4b280611bf6208c44788e90a460024010c5810be202cc24c850101a2203445f401f8b22142c3d587af00523a4c39783cb00ae17cc40c88e511c637ec4478523019a410a00cc7c3003228bc1cc90d1150629741a08010801b025c00a893b17221eac49e888f173a000c0148e93003e2a6456085910a161cbc0068522803f24ec5c880970052005400b87470006007c54e850b0b220c44189401f92762e4414287ab127a223c00b874708da1cbc45b801f012a2514474893d173a16445b49104803f24ec5c88e9300061e0c5384019953a2a6449f8a9a802b171404b4011840a036a007c04f0b22014403583df08120102006d04302c2015a005c50b00f2180c1d1800700f6007c62887b50b3a0b4c16a895f121600aa004c50b1d69000e00180370efe0024006804d000e01e43c180a1058e0e8c005804b000236543018a21187e2584411857f012d002e00487830142003402680030016025c007832301560cc41f3807c801f17141d1804d06d6016400780110d5a3f8c34281bf181e))) (q (q (ReplayFast.packedGroup 3 0xc027809700f2011c0518017000e1d1c00685910a16171403c807b009600047278eed192e02744b0895f12ca018405e8dfb121623a475b85210b0e47c42e385f1080601d40d9825300390036001804f008e003417d85910a16171403d8637002a0134024805100d63da4011800f12c2257c6fd85e9111e2da4262400f8b8a1acc3d582850e5e003a00ac003009e164428585c5008e005c3a382d700aa25844af896500c237ec411888f11d23adc5b480210a4500362c8850b0b8a01ec04d80730f5e13bc4b0895f12ca37ec1b9888f11d2148c40d90430b8e0332004c00d012e005400b87470006002454c8ac10b22) (ReplayFast.packedGroup 2 0x4410d8a38802316442e28018801f142c49e893b173a2e4429080130061003653885c5074633cc7a189610cb23004938876e8013025c00b800700061e0c5d2860f0e8e002400d896112be2594600888f11d21dbc029850b0b8a164400680111e8500362858bbf0b223442004ca5d14e2171402240078012)) (q (ReplayFast.packedGroup 1 0x2c0454009809e142c2c887071b021e0c1fc80a10a4200b446040058f06002404b8017000e1c1c3a38003001a1644007876b0ede001432c860f066e) (ReplayFast.packedGroup 0 0x18c3bf80050006025c00b8007009e1714004804b0002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z527 76)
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
  have good : Claims4 f s2205238 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z929,Z3992,Z929,Z929⟩,Z1699,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z296 7),Z3614,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),Z4088,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1839,Z2667⟩,⟨⟨Z512,Z3789,Z512,Z512⟩,Z1330,Z2034,Z2781⟩,⟨⟨(R u7 Z703 7),Z3910,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1494 32),(R Z2297 u61 61),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,Z4010,Z960,Z960⟩,Z1736,(R Z2565 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3653,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),Z4120,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),Z2688⟩,⟨⟨Z580,Z3826,Z580,Z580⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2138 u44 44) u58 58),(R u63 Z2811 63)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3930,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1537 32),(R u48 Z2340 48),(R u128 (R u125 Z3188 125) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3515,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z993,Z4048,Z993,Z993⟩,Z1768,(R Z2618 u59 59)⟩,⟨⟨(R u65 Z396 65),Z3707,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1210 u96 96),Z4148,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1941 70),Z2710⟩,⟨⟨(R Z627 u69 69),Z3861,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u76 Z1409 76),Z2185,Z2845⟩,⟨⟨Z847,Z3950,Z847,Z847⟩,(R (R Z1585 u96 96) u127 127),(R u48 Z2383 48),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3568,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z4068,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1803,Z2651⟩,⟨⟨(R u76 Z463 76),Z3758,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1283,(R u71 Z1991 71),Z2758⟩,⟨⟨(R u70 Z667 70),Z3883,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),(R u76 Z2253 76),(R u57 Z2926 57)⟩,⟨⟨Z889,Z3970,Z889,Z889⟩,Z1640,(R (R Z2429 u112 112) u127 127),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z939,Z3996,Z939,Z939⟩,Z1707,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z302 71),Z3618,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1113 7),Z4106,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1848,Z2676⟩,⟨⟨Z526,Z3801,Z526,Z526⟩,(R Z1344 u59 59),(R u57 Z2067 57),Z2791⟩,⟨⟨(R u71 Z714 71),Z3916,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,(R Z2302 u61 61),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z972,Z4033,Z972,Z972⟩,Z1744,Z2583⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3660,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4126,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),Z2692⟩,⟨⟨Z590,Z3830,Z590,Z590⟩,Z1379,(R (R Z2143 u44 44) u58 58),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z798 1),Z3934,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 (R u32 Z1543 32) 63),(R u48 Z2345 48),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3522,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z4053,Z1001,Z1001⟩,Z1777,Z2630⟩,⟨⟨Z421,Z3713,Z421,Z421⟩,⟨(R u57 Z1225 57),Z4153,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1951 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3866,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,(R (R Z2194 u44 44) u59 59),Z2860⟩,⟨⟨Z858,Z3956,Z858,Z858⟩,(R u32 Z1592 32),(R u48 Z2387 48),Z3320⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3574,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1063 6),Z4073,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1820 u44 44),Z2655⟩,⟨⟨Z487,Z3762,Z487,Z487⟩,(R Z1293 u58 58),(R u71 Z2002 71),Z2762⟩,⟨⟨(R u70 Z674 70),Z3895,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1481,Z2263,Z3052⟩,⟨⟨Z898,Z3974,Z898,Z898⟩,(R u1 Z1653 1),(R u48 Z2437 48),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3424,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z949,Z4002,Z949,Z949⟩,Z1721,Z2542⟩,⟨⟨(R u71 Z310 71),Z3632,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1122 7),Z4110,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,Z2680⟩,⟨⟨(R u76 Z568 76),Z3810,(R u76 Z568 76),(R u76 Z568 76)⟩,(R Z1348 u59 59),(R u57 Z2076 57),Z2796⟩,⟨⟨(R u71 Z723 71),Z3920,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,(R u48 Z2330 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3500,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z976,Z4038,Z976,Z976⟩,Z1748,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z373 1),Z3666,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1170,Z4130,Z1170,Z1170⟩,(R u6 Z1920 6),Z2698⟩,⟨⟨Z599,Z3835,Z599,Z599⟩,(R u32 Z1386 32),(R (R Z2164 u105 105) u122 122),(R u63 Z2821 63)⟩,⟨⟨(R u1 Z806 1),Z3940,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 Z1550 63),Z2360,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3545,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1006,Z4058,Z1006,Z1006⟩,Z1786,(R Z2643 u113 113)⟩,⟨⟨(R Z442 u12 12),Z3721,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u57 Z1232 57),Z4158,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1967 7),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3875,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,Z2214,(R Z2883 u64 64)⟩,⟨⟨Z868,Z3960,Z868,Z868⟩,(R u32 Z1601 32),(R u63 (R u48 Z2392 48) 63),Z3325⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3579,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),Z4079,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1825 u44 44),Z2659⟩,⟨⟨(R Z496 u12 12),Z3775,(R Z496 u12 12),(R Z496 u12 12)⟩,(R (R Z1317 u89 89) u122 122),Z2011,Z2767⟩,⟨⟨Z686,Z3900,Z686,Z686⟩,(R u32 Z1485 32),(R Z2270 u112 112),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z905,Z3982,Z905,Z905⟩,(R u65 Z1670 65),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z953,Z4006,Z953,Z953⟩,Z1727,Z2557⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3644,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),Z4116,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1866,Z2684⟩,⟨⟨(R u76 Z576 76),Z3817,(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2083 57),Z2806⟩,⟨⟨(R u71 Z730 71),Z3926,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1531 u96 96),Z2334,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,Z4043,Z980,Z980⟩,Z1754,Z2607⟩,⟨⟨(R u1 Z382 1),Z3690,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u32 Z1178 32),Z4136,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1925 6),Z2703⟩,⟨⟨Z607,Z3854,Z607,Z607⟩,(R Z1399 u12 12),(R (R Z2168 u105 105) u122 122),Z2833⟩,⟨⟨(R u65 Z824 65),Z3946,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1572,Z2374,(R u128 (R (R Z3311 u112 112) u127 127) 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3550,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,Z4063,Z1022,Z1022⟩,Z1798,Z2647⟩,⟨⟨Z453,Z3737,Z453,Z453⟩,⟨Z1272,Z4163,Z1272,Z1272⟩,(R u7 Z1974 7),Z2754⟩,⟨⟨(R u6 Z651 6),Z3879,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1445,(R Z2221 u123 123),(R u128 Z2890 128)⟩,⟨⟨Z880,Z3966,Z880,Z880⟩,(R (R u32 Z1610 32) u64 64),(R u63 Z2399 63),Z3331⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3591,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4084,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1830,Z2663⟩,⟨⟨(R u76 Z504 76),Z3782,(R u76 Z504 76),(R u76 Z504 76)⟩,(R Z1321 u122 122),(R u48 Z2022 48),Z2776⟩,⟨⟨(R u7 Z695 7),Z3906,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1490,Z2285,(R u128 Z3097 128)⟩,⟨⟨Z919,Z3986,Z919,Z919⟩,Z1693,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,Z3993,Z931,Z931⟩,Z1701,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z297 7),Z3615,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),Z4102,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1841,Z2671⟩,⟨⟨Z513,Z3791,Z513,Z513⟩,Z1333,Z2043,Z2782⟩,⟨⟨(R u7 Z704 7),Z3911,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1496 32),(R Z2299 u61 61),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,Z4011,Z963,Z963⟩,Z1741,(R Z2566 u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3654,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),Z4121,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1901 u69 69),Z2689⟩,⟨⟨Z581,Z3827,Z581,Z581⟩,Z1375,(R (R Z2140 u44 44) u58 58),Z2812⟩,⟨⟨(R u76 Z766 76),Z3931,(R u76 Z766 76),(R u76 Z766 76)⟩,(R u63 (R u32 Z1538 32) 63),(R u48 Z2341 48),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4049,Z998,Z998⟩,Z1769,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z399 65),Z3708,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1213 u96 96),Z4149,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1944 70),Z2712⟩,⟨⟨(R Z628 u69 69),Z3862,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,Z2188,(R Z2856 u127 127)⟩,⟨⟨Z849,Z3951,Z849,Z849⟩,(R u32 Z1588 32),(R u48 Z2384 48),Z3317⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3569,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z4070,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1805,Z2652⟩,⟨⟨Z466,Z3759,Z466,Z466⟩,Z1286,(R u71 Z1993 71),Z2759⟩,⟨⟨(R u70 Z668 70),Z3884,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1454 u61 61),Z2257,(R u57 Z2927 57)⟩,⟨⟨Z892,Z3971,Z892,Z892⟩,(R u1 Z1644 1),(R (R Z2431 u112 112) u127 127),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3418,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z942,Z3997,Z942,Z942⟩,Z1710,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z303 71),Z3619,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z4107,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1849,Z2677⟩,⟨⟨(R u76 Z556 76),Z3803,(R u76 Z556 76),(R u76 Z556 76)⟩,(R Z1345 u59 59),(R u57 Z2070 57),Z2792⟩,⟨⟨(R u71 Z717 71),Z3917,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,(R u125 Z2305 125),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3491,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,Z4034,Z973,Z973⟩,Z1745,Z2586⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3661,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1163,Z4127,Z1163,Z1163⟩,(R u6 Z1914 6),Z2693⟩,⟨⟨Z592,Z3831,Z592,Z592⟩,(R u32 Z1380 32),Z2154,(R u63 Z2817 63)⟩,⟨⟨(R u1 Z800 1),Z3935,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u63 (R u32 Z1544 32) 63),Z2346,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z4054,Z1002,Z1002⟩,Z1778,Z2639⟩,⟨⟨Z428,Z3716,Z428,Z428⟩,⟨(R u57 Z1226 57),Z4154,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1958,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u76 Z1417 76),(R (R Z2195 u44 44) u59 59),(R Z2880 u64 64)⟩,⟨⟨Z860,Z3957,Z860,Z860⟩,(R u32 Z1593 32),(R u63 (R u48 Z2388 48) 63),Z3321⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3575,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1065 6),Z4074,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1821 u44 44),Z2656⟩,⟨⟨Z490,Z3763,Z490,Z490⟩,(R Z1294 u58 58),(R u71 Z2003 71),Z2764⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1482 32),(R u76 Z2264 76),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z900,Z3975,Z900,Z900⟩,(R u1 Z1656 1),(R u48 Z2439 48),Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3425,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z950,Z4003,Z950,Z950⟩,Z1722,Z2547⟩,⟨⟨(R u71 Z311 71),Z3633,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z4111,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1853,Z2681⟩,⟨⟨(R u76 Z569 76),Z3811,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1354,(R u57 Z2078 57),Z2797⟩,⟨⟨(R u71 Z726 71),Z3921,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,(R u48 Z2331 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3501,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z4039,Z977,Z977⟩,Z1749,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3670,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u32 Z1172 32),Z4133,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1921 6),Z2699⟩,⟨⟨(R Z601 u5 5),Z3837,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1388 32),(R Z2165 u105 105),(R u63 Z2823 63)⟩,⟨⟨(R u1 Z809 1),Z3941,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u63 Z1552 63),Z2361,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3546,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1008,Z4059,Z1008,Z1008⟩,Z1789,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z443 u12 12),Z3722,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1234 57),Z4159,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1968 7),(R u125 Z2728 125)⟩,⟨⟨(R u6 Z647 6),Z3876,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1431,(R (R Z2217 u105 105) u123 123),(R Z2884 u64 64)⟩,⟨⟨Z873,Z3961,Z873,Z873⟩,(R u32 Z1604 32),(R u63 Z2394 63),Z3326⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3581,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4080,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1826,Z2660⟩,⟨⟨(R Z498 u12 12),Z3776,(R Z498 u12 12),(R Z498 u12 12)⟩,(R (R Z1318 u89 89) u122 122),Z2014,Z2768⟩,⟨⟨(R u7 Z688 7),Z3901,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,Z2276,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z907,Z3983,Z907,Z907⟩,(R u65 Z1673 65),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z4007,Z956,Z956⟩,Z1730,Z2560⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,⟨(R u7 Z1130 7),Z4117,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1869,Z2685⟩,⟨⟨(R u76 Z577 76),Z3820,(R u76 Z577 76),(R u76 Z577 76)⟩,(R (R Z1371 u89 89) u123 123),Z2117,Z2807⟩,⟨⟨(R u71 Z732 71),Z3927,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1533 u96 96),Z2335,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,⟨Z981,Z4044,Z981,Z981⟩,Z1757,Z2613⟩,⟨⟨(R u1 Z383 1),Z3692,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u32 Z1181 32),Z4137,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1926,Z2704⟩,⟨⟨Z612,Z3858,Z612,Z612⟩,Z1403,(R Z2169 u122 122),Z2838⟩,⟨⟨(R u65 Z830 65),Z3947,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1582 u96 96) u127 127),(R Z2379 u112 112),(R u128 (R (R Z3312 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3563,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1025 u5 5),Z4065,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1799,Z2648⟩,⟨⟨Z457,Z3739,Z457,Z457⟩,⟨Z1274,Z4165,Z1274,Z1274⟩,(R u7 Z1976 7),Z2755⟩,⟨⟨(R u6 Z653 6),Z3880,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1450 u61 61),(R (R Z2222 u105 105) u123 123),(R u128 Z2894 128)⟩,⟨⟨Z882,Z3967,Z882,Z882⟩,(R (R u32 Z1611 32) u64 64),(R u63 Z2401 63),Z3333⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3593,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1079,Z4085,Z1079,Z1079⟩,Z1832,Z2664⟩,⟨⟨(R u76 Z506 76),Z3784,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1322,Z2023,Z2777⟩,⟨⟨(R u7 Z697 7),Z3907,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1491,Z2287,Z3098⟩,⟨⟨Z921,Z3987,Z921,Z921⟩,Z1695,(R u57 Z2490 57),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z933,Z3994,Z933,Z933⟩,Z1704,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3616,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),Z4103,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1846,Z2674⟩,⟨⟨Z516,Z3792,Z516,Z516⟩,Z1334,(R Z2059 u112 112),Z2784⟩,⟨⟨(R u7 Z706 7),Z3912,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1497 32),(R Z2300 u61 61),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3467,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z4012,Z964,Z964⟩,Z1742,(R Z2567 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3656,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),Z4123,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1902 u69 69),Z2690⟩,⟨⟨Z586,Z3828,Z586,Z586⟩,(R u32 Z1376 32),(R (R Z2141 u44 44) u58 58),Z2813⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3932,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1540 32),(R u48 Z2342 48),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z4051,Z999,Z999⟩,Z1774,(R Z2620 u59 59)⟩,⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1220 57),Z4150,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1949 70),Z2713⟩,⟨⟨(R Z630 u69 69),Z3863,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u76 Z1411 76),(R (R Z2191 u44 44) u59 59),(R Z2858 u127 127)⟩,⟨⟨Z854,Z3952,Z854,Z854⟩,(R u32 Z1589 32),(R u63 (R u48 Z2385 48) 63),Z3318⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3570,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4071,Z1057,Z1057⟩,Z1811,Z2653⟩,⟨⟨Z472,Z3760,Z472,Z472⟩,(R Z1291 u58 58),(R u71 Z1997 71),Z2760⟩,⟨⟨(R u70 Z670 70),Z3885,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u125 Z1458 125),(R u76 Z2258 76),(R u57 Z2928 57)⟩,⟨⟨Z894,Z3972,Z894,Z894⟩,(R u1 Z1647 1),(R (R Z2432 u112 112) u127 127),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,Z3998,Z945,Z945⟩,Z1715,Z2511⟩,⟨⟨(R u71 Z308 71),Z3620,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1118 7),Z4108,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1850,Z2678⟩,⟨⟨(R u76 Z557 76),Z3805,(R u76 Z557 76),(R u76 Z557 76)⟩,(R Z1346 u59 59),(R u57 Z2072 57),Z2793⟩,⟨⟨(R u71 Z720 71),Z3918,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,(R Z2324 u105 105),Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3495,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z974,Z4036,Z974,Z974⟩,Z1746,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z368,Z3663,Z368,Z368⟩,⟨Z1164,Z4128,Z1164,Z1164⟩,(R u6 Z1915 6),Z2695⟩,⟨⟨Z593,Z3832,Z593,Z593⟩,(R u32 Z1382 32),Z2158,Z2818⟩,⟨⟨(R u1 Z802 1),Z3936,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 Z1547 63),Z2348,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,⟨Z1003,Z4056,Z1003,Z1003⟩,Z1780,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z431,Z3718,Z431,Z431⟩,⟨(R u57 Z1229 57),Z4155,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1962 7),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3873,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u76 Z1421 76),(R Z2196 u59 59),(R Z2881 u64 64)⟩,⟨⟨Z863,Z3958,Z863,Z863⟩,(R u32 Z1595 32),(R u48 Z2389 48),Z3322⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3577,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4075,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1823 u44 44),Z2657⟩,⟨⟨Z493,Z3769,Z493,Z493⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z2765⟩,⟨⟨(R u70 Z677 70),Z3897,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1483 32),(R u76 Z2265 76),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z902,Z3976,Z902,Z902⟩,(R u1 Z1659 1),(R u48 Z2444 48),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z4004,Z951,Z951⟩,Z1724,Z2548⟩,⟨⟨(R u71 Z312 71),Z3641,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1126 7),Z4113,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1860,Z2682⟩,⟨⟨(R u76 Z574 76),Z3813,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1356,(R u57 Z2080 57),Z2803⟩,⟨⟨(R u71 Z727 71),Z3922,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,(R u48 Z2332 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z4041,Z978,Z978⟩,Z1751,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z377 1),Z3672,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u32 Z1174 32),Z4134,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1923 6),Z2700⟩,⟨⟨(R Z602 u5 5),Z3839,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,(R (R Z2166 u105 105) u122 122),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z811 1),Z3942,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1553 63),Z2362,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨Z190,Z3547,Z190,Z190⟩,⟨Z1013,Z4060,Z1013,Z1013⟩,Z1794,(R Z2645 u123 123)⟩,⟨⟨(R u76 Z450 76),Z3733,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1235 57),Z4160,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1971 7),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z648 6),Z3877,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1433,(R (R Z2219 u105 105) u123 123),(R Z2885 u64 64)⟩,⟨⟨Z875,Z3962,Z875,Z875⟩,(R u32 Z1608 32),(R u63 Z2396 63),Z3327⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3587,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4081,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1828,Z2661⟩,⟨⟨(R u76 Z501 76),Z3778,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1319 u89 89) u122 122),(R u48 Z2016 48),Z2770⟩,⟨⟨(R u7 Z691 7),Z3902,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,Z2278,(R u128 Z3095 128)⟩,⟨⟨Z913,Z3984,Z913,Z913⟩,(R u65 Z1679 65),(R (R u48 Z2459 48) u64 64),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z957,Z4008,Z957,Z957⟩,Z1731,(R Z2562 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3651,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4118,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),Z2686⟩,⟨⟨(R u76 Z578 76),Z3823,(R u76 Z578 76),(R u76 Z578 76)⟩,(R (R Z1372 u89 89) u123 123),Z2124,(R u63 Z2808 63)⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,Z1534,Z2336,(R u128 (R u125 Z3186 125) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z4045,Z982,Z982⟩,Z1760,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z385 1),Z3694,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1186,Z4138,Z1186,Z1186⟩,(R u70 Z1935 70),Z2706⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,(R u76 Z1404 76),Z2170,Z2839⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3948,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1583 u96 96) u127 127),(R Z2381 u112 112),(R u128 (R (R (R Z3313 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3564,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z4066,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1800,Z2649⟩,⟨⟨(R u76 Z459 76),Z3742,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1275,(R u7 Z1977 7),Z2756⟩,⟨⟨Z656,Z3881,Z656,Z656⟩,(R Z1451 u61 61),Z2251,(R u128 Z2896 128)⟩,⟨⟨Z884,Z3968,Z884,Z884⟩,(R (R u32 Z1612 32) u64 64),Z2419,Z3335⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3596,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1089 70),Z4086,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1835,Z2665⟩,⟨⟨(R u76 Z507 76),Z3786,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1327,(R u48 Z2025 48),Z2779⟩,⟨⟨(R u7 Z700 7),Z3908,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1492 32),Z2289,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z926,Z3988,Z926,Z926⟩,Z1696,(R u57 Z2493 57),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z937,Z3995,Z937,Z937⟩,Z1705,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z301 71),Z3617,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1110,Z4104,Z1110,Z1110⟩,Z1847,Z2675⟩,⟨⟨Z519,Z3793,Z519,Z519⟩,Z1339,(R Z2061 u112 112),Z2790⟩,⟨⟨Z709,Z3915,Z709,Z709⟩,Z1499,(R Z2301 u61 61),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z967,Z4032,Z967,Z967⟩,Z1743,Z2579⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3658,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),Z4125,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,Z2691⟩,⟨⟨Z587,Z3829,Z587,Z587⟩,Z1377,(R Z2142 u58 58),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z795 1),Z3933,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 (R u32 Z1541 32) 63),(R u48 Z2343 48),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z4052,Z1000,Z1000⟩,Z1775,Z2627⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3712,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1223 57),Z4151,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1950 70),Z2719⟩,⟨⟨Z633,Z3864,Z633,Z633⟩,(R u76 Z1415 76),(R (R Z2193 u44 44) u59 59),Z2859⟩,⟨⟨Z856,Z3955,Z856,Z856⟩,(R u32 Z1590 32),(R u48 Z2386 48),Z3319⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3572,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1060 6),Z4072,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1812,Z2654⟩,⟨⟨Z474,Z3761,Z474,Z474⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z2761⟩,⟨⟨(R u70 Z673 70),Z3886,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1475 u89 89),(R u76 Z2259 76),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z896,Z3973,Z896,Z896⟩,(R u1 Z1650 1),(R (R Z2433 u112 112) u127 127),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,Z4001,Z947,Z947⟩,Z1716,Z2541⟩,⟨⟨(R u71 Z309 71),Z3625,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1120 7),Z4109,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1851,Z2679⟩,⟨⟨(R u76 Z560 76),Z3806,(R u76 Z560 76),(R u76 Z560 76)⟩,(R Z1347 u59 59),(R u57 Z2074 57),Z2794⟩,⟨⟨(R u71 Z721 71),Z3919,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,Z2329,Z3178⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3498,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z975,Z4037,Z975,Z975⟩,Z1747,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3665,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u32 Z1168 32),Z4129,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1918 6),Z2696⟩,⟨⟨Z596,Z3833,Z596,Z596⟩,Z1384,Z2161,(R u63 Z2820 63)⟩,⟨⟨(R u1 Z804 1),Z3939,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1549 63),Z2354,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3534,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,Z1784,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z440,Z3719,Z440,Z440⟩,⟨(R u57 Z1231 57),Z4156,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1965 7),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3874,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1423 u96 96),Z2201,Z2882⟩,⟨⟨Z866,Z3959,Z866,Z866⟩,(R u32 Z1599 32),(R u63 (R u48 Z2390 48) 63),Z3323⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3578,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4078,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1824 u44 44),Z2658⟩,⟨⟨(R Z495 u12 12),Z3773,(R Z495 u12 12),(R Z495 u12 12)⟩,Z1309,Z2005,Z2766⟩,⟨⟨(R u70 Z679 70),Z3898,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1484 32),(R u76 Z2269 76),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z903,Z3981,Z903,Z903⟩,Z1661,(R u48 Z2450 48),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z4005,Z952,Z952⟩,Z1725,Z2554⟩,⟨⟨(R u71 Z313 71),Z3642,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1864,Z2683⟩,⟨⟨(R u76 Z575 76),Z3816,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1365,(R u57 Z2081 57),Z2804⟩,⟨⟨(R u71 Z729 71),Z3925,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1526,(R u48 Z2333 48),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3508,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z4042,Z979,Z979⟩,Z1752,Z2594⟩,⟨⟨(R u1 Z379 1),Z3689,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1176,Z4135,Z1176,Z1176⟩,(R u6 Z1924 6),Z2701⟩,⟨⟨(R Z606 u5 5),Z3840,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u32 Z1393 32),(R (R Z2167 u105 105) u122 122),Z2829⟩,⟨⟨(R u65 Z821 65),Z3945,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1571,Z2372,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3548,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,Z4061,Z1019,Z1019⟩,Z1795,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u76 Z451 76),Z3735,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1269,Z4162,Z1269,Z1269⟩,(R u7 Z1973 7),Z2753⟩,⟨⟨(R u6 Z650 6),Z3878,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1436,(R (R Z2220 u105 105) u123 123),(R u128 Z2887 128)⟩,⟨⟨Z878,Z3965,Z878,Z878⟩,(R (R u32 Z1609 32) u64 64),(R u63 Z2398 63),Z3328⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3589,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z4083,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1829,Z2662⟩,⟨⟨(R u76 Z503 76),Z3780,(R u76 Z503 76),(R u76 Z503 76)⟩,(R (R Z1320 u89 89) u122 122),(R u48 Z2019 48),Z2771⟩,⟨⟨(R u7 Z694 7),Z3905,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1488,Z2283,(R u128 Z3096 128)⟩,⟨⟨Z916,Z3985,Z916,Z916⟩,(R (R Z1687 u105 105) u113 113),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z4009,Z958,Z958⟩,Z1733,(R Z2563 u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3652,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4119,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),Z2687⟩,⟨⟨(R u76 Z579 76),Z3824,(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1373 u123 123),Z2126,Z2809⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3929,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1535 32),Z2339,(R u128 (R u125 Z3187 125) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3514,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,Z4046,Z987,Z987⟩,Z1763,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z386 1),Z3696,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1196,Z4147,Z1196,Z1196⟩,(R u70 Z1938 70),Z2707⟩,⟨⟨Z619,Z3860,Z619,Z619⟩,Z1405,Z2181,Z2844⟩,⟨⟨Z845,Z3949,Z845,Z845⟩,(R (R Z1584 u96 96) u127 127),Z2382,(R u128 (R (R (R Z3314 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3566,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1035,Z4067,Z1035,Z1035⟩,Z1802,Z2650⟩,⟨⟨(R u76 Z460 76),Z3756,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1281,(R u7 Z1978 7),Z2757⟩,⟨⟨(R u70 Z664 70),Z3882,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1452 u61 61),Z2252,Z2908⟩,⟨⟨Z886,Z3969,Z886,Z886⟩,(R (R u32 Z1613 32) u64 64),Z2421,Z3337⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),Z4087,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1837,Z2666⟩,⟨⟨(R u76 Z510 76),Z3787,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1328,(R u48 Z2028 48),Z2780⟩,⟨⟨(R u7 Z701 7),Z3909,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1493 32),Z2294,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z928,Z3991,Z928,Z928⟩,Z1698,(R u57 Z2496 57),Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2205238 ok2205238)
