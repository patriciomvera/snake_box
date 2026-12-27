import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2476559 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773452495) (lf 155653) (lf 155653)) (node (lf 55528357404707) (lf 3473789) (lf 55528357404707) (lf 55528357404707)) (lf 34638576115739) (lf 1794195)) (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678565896) (lf 12886007872) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823350956063) (lf 68725718556749)) (node (node (lf 100615582834835) (lf 3195179) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702695) (lf 10201464856) (lf 11879702695) (lf 11879702695)) (lf 13624729795) (lf 59930162520101)) (node (node (lf 10537361557) (lf 3359063) (lf 10537361557) (lf 10537361557)) (node (lf 11437233557518980268054) (lf 117661971955796) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 981897982156300482) (lf 13355938164705535475754))) (node (node (node (lf 1597603) (lf 13577312605488242360368) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 1187973) (lf 125905692598437) (lf 125905692598437)) (lf 35738222026797) (lf 1540282755446259734)) (node (node (lf 1450129) (lf 3326221) (lf 1450129) (lf 1450129)) (node (lf 58827831861283) (lf 16644104312) (lf 58827831861283) (lf 58827831861283)) (lf 106115691372719) (lf 6376087639)) (node (node (lf 3825410069) (lf 3522869) (lf 3825410069) (lf 3825410069)) (node (lf 35737416605737) (lf 138549740404776) (lf 35737416605737) (lf 35737416605737)) (lf 15369674949) (lf 1062977070777794724)) (node (node (lf 4228112411) (lf 3490145) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136309) (lf 139652339056726) (lf 66524279136309) (lf 66524279136309)) (lf 14027432139) (lf 59930565189709))) (node (node (node (lf 1122439) (lf 16980484285) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 14362386518) (lf 56628540203047) (lf 56628540203047)) (lf 95509714830349899919622172) (lf 1549304248285167640)) (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 12886089792) (lf 4094009387) (lf 4094009387)) (lf 9371810785588483047582) (lf 140202699612375)) (node (node (lf 50029859676187) (lf 3309887) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691405347) (lf 105565330604086) (lf 3691405347) (lf 3691405347)) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 8191210140627843104918) (lf 3441003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279021593) (lf 136354877866086) (lf 66524279021593) (lf 66524279021593)) (lf 5302214727) (lf 139104127639757))) (node (node (node (lf 1286289) (lf 17114833145) (lf 1286289) (lf 1286289)) (node (lf 8486322021408760414342) (lf 17046741118) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 139100905971885) (lf 14698504347)) (node (node (lf 117110136316053) (lf 3178789) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 16644186232) (lf 15906218149) (lf 15906218149)) (lf 12953559217) (lf 761937)) (node (node (lf 981871590655615122) (lf 3227975) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973625493) (lf 126456320278586) (lf 101716973625493) (lf 101716973625493)) (lf 1663051) (lf 16712016103)) (node (node (lf 1335331) (lf 3506547) (lf 1335331) (lf 1335331)) (lf 136902151184565) (lf 16040845519) (lf 62129856897071)))) (node (node (node (node (lf 286739) (lf 1076488969238724782) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (lf 11584834533905444192282) (lf 6241820693)) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 14362402902) (lf 128105521160357) (lf 128105521160357)) (lf 69823216705583) (lf 139103053766869)) (node (node (lf 118209782161559) (lf 3522861) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226795) (lf 98967321215016) (lf 12819226795) (lf 12819226795)) (lf 55530505150531) (lf 13134568226422340206628)) (node (node (lf 12684894365) (lf 3490135) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091735) (lf 128657088397396) (lf 105015777091735) (lf 105015777091735)) (lf 1679437) (lf 131407546245323))) (node (node (node (lf 172037) (lf 2039929) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 11275378728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 33539064504349) (lf 122609976533143)) (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 17046757502) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117023) (lf 6376054863)) (node (node (lf 101715094462613) (lf 3473719) (lf 101715094462613) (lf 101715094462613)) (node (lf 91880723694654925561987088) (lf 105565196386356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56630151012419) (lf 61029808365607)) (node (node (lf 6375858207) (lf 3391845) (lf 6375858207) (lf 6375858207)) (node (lf 31339772715033) (lf 14630649946) (lf 31339772715033) (lf 31339772715033)) (lf 14027432133) (lf 68727060930661))) (node (node (node (lf 1122313) (lf 69826438225983) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 15301910628) (lf 96218610196643) (lf 96218610196643)) (lf 106115557187741) (lf 1558297154291458122)) (node (node (lf 29139004497941) (lf 3195163) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315267629) (lf 14362484822) (lf 7315267629) (lf 7315267629)) (lf 35738356260913) (lf 140202699579599)) (node (node (lf 50029859659795) (lf 3408193) (lf 50029859659795) (lf 50029859659795)) (node (lf 92484965266054652776169490) (lf 125356540198966) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 13356277897) (lf 66527500755045)) (node (node (lf 2214846489) (lf 3309935) (lf 2214846489) (lf 2214846489)) (node (lf 106115288719541) (lf 136355146301546) (lf 106115288719541) (lf 106115288719541)) (lf 7449731143) (lf 1135037413930598604))) (node (node (node (lf 1417349) (lf 17047716088) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 1187975) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401697948) (lf 6241869901)) (node (node (lf 7822230218758660702340) (lf 3326245) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719403) (lf 17046839422) (lf 3288719403) (lf 3288719403)) (lf 12953460897) (lf 1585318752055590944)) (node (node (lf 2214830107) (lf 3244363) (lf 2214830107) (lf 2214830107)) (node (lf 101167217803412) (lf 138550948364346) (lf 101167217803412) (lf 101167217803412)) (lf 58829979623499) (lf 136904835899561)) (node (node (lf 6644080675) (lf 3408249) (lf 6644080675) (lf 6644080675)) (lf 106115288604825) (lf 7583965261) (lf 61030076833871)))) (node (node (node (node (lf 1204357) (lf 62129856946225) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 3506559) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015911211163) (lf 14832804037)) (node (node (lf 1695919) (lf 3178761) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 15301927012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96111964126363120197550110) (lf 139103053717709)) (node (node (lf 6715326495144419672198) (lf 3244337) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 116559507521576) (lf 16040583343) (lf 16040583343)) (lf 11953940561512599404548) (lf 130307766132933)) (node (node (lf 14832607389) (lf 3440987) (lf 14832607389) (lf 14832607389)) (node (lf 104465954168982) (lf 139652204838996) (lf 104465954168982) (lf 104465954168982)) (lf 7315497035) (lf 129758144315562))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 12214902838) (lf 1368103) (lf 1368103)) (lf 35738221977645) (lf 5839167513)) (node (node (lf 3422773267) (lf 3391763) (lf 3422773267) (lf 3422773267)) (node (lf 129205167055019) (lf 11275477032) (lf 129205167055019) (lf 129205167055019)) (lf 140200551866543) (lf 52232909938767)) (node (node (lf 6789122479188201341064) (lf 3359035) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751766697) (lf 125356405981236) (lf 106114751766697) (lf 106114751766697)) (lf 12027736546106338197510) (lf 13208337187768711561254)) (node (node (lf 12819112095) (lf 3539301) (lf 12819112095) (lf 12819112095)) (node (lf 35737953542169) (lf 126459138850916) (lf 35737953542169) (lf 35737953542169)) (lf 15906480325) (lf 68727060930605))) (node (node (node (lf 237585) (lf 1720444884026638398) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 15704563818) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021045) (lf 1558296054712582170)) (node (node (lf 83418980732527781374738436) (lf 3490077) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 90673421238059478307651620) (lf 15302008932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 11806208975238779502624) (lf 1144036915530088606)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834773) (lf 136351656640566) (lf 33538661834773) (lf 33538661834773)) (lf 14027366537) (lf 66527500754985)) (node (node (lf 4362346521) (lf 3441009) (lf 4362346521) (lf 4362346521)) (node (lf 106115288719529) (lf 16912449648) (lf 106115288719529) (lf 106115288719529)) (lf 14027448519) (lf 1135037413527748780))) (node (node (node (lf 1679533) (lf 16913465536) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 11275395112) (lf 26940786647049) (lf 26940786647049)) (lf 35738356244535) (lf 51133398294557)) (node (node (lf 47830836387863) (lf 3260711) (lf 47830836387863) (lf 47830836387863)) (node (lf 3154468903) (lf 102264782405656) (lf 3154468903) (lf 3154468903)) (lf 5033730115) (lf 6778806307)) (node (node (lf 2214830101) (lf 3440973) (lf 2214830101) (lf 2214830101)) (node (lf 31339772796967) (lf 119859653066816) (lf 31339772796967) (lf 31339772796967)) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 6644129827) (lf 3506553) (lf 6644129827) (lf 6644129827)) (lf 7084382990303170461848) (lf 1761493) (lf 69826438291503)))) (node (node (node (node (lf 1335431) (lf 13577312605488510992464) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 1089543) (lf 99517413499043) (lf 99517413499043)) (lf 103366643761306) (lf 120960574849172)) (node (node (lf 401425) (lf 3195149) (lf 401425) (lf 401425)) (node (lf 58827026571307) (lf 15704580202) (lf 58827026571307) (lf 58827026571307)) (lf 106115691405495) (lf 1135028616763703452)) (node (node (lf 1253401) (lf 3391797) (lf 1253401) (lf 1253401)) (node (lf 62125695688749) (lf 126455112319016) (lf 62125695688749) (lf 62125695688749)) (lf 125907840311491) (lf 129757943210180)) (node (node (lf 2214846487) (lf 3375457) (lf 2214846487) (lf 2214846487)) (node (lf 1515577) (lf 128657222615126) (lf 1515577) (lf 1515577)) (lf 6241755205) (lf 68727060930667))) (node (node (node (lf 73735) (lf 1711436585126035516) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 12885991488) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311901) (lf 991317)) (node (node (lf 1220755) (lf 3227925) (lf 1220755) (lf 1220755)) (node (lf 1053944579064430763) (lf 12215001142) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7084410014100092207262) (lf 69825364451359)) (node (node (lf 828750302635278472) (lf 3178813) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 14430101703) (lf 131407143297191)) (node (node (lf 14966579355) (lf 3457383) (lf 14966579355) (lf 14966579355)) (node (lf 66524279119897) (lf 138553766936676) (lf 66524279119897) (lf 66524279119897)) (lf 5436465227) (lf 110016824868412175078228012))) (node (node (node (lf 368669) (lf 17114718399) (lf 368669) (lf 368669)) (node (lf 127005875298467) (lf 16644087928) (lf 127005875298467) (lf 127005875298467)) (lf 106115557138589) (lf 14832853147)) (node (node (lf 99516339626131) (lf 3522847) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 15704662122) (lf 15906218155) (lf 15906218155)) (lf 12953575609) (lf 6376103969)) (node (node (lf 102815008776339) (lf 3293509) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 116560715481146) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1044949476048404616) (lf 66528037642281)) (node (node (lf 725166411895472272) (lf 3359091) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 136901614297257) (lf 139654889193596) (lf 136901614297257) (lf 136901614297257)) (lf 14966972619) (lf 62129856929871))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 12214919222) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356211759) (lf 8389369941)) (node (node (lf 47832447049751) (lf 3424553) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 119856968712216) (lf 7449468967) (lf 7449468967)) (lf 6644392003) (lf 7181459523)) (node (node (lf 6241361941) (lf 3391829) (lf 6241361941) (lf 6241361941)) (node (lf 30239992635415) (lf 12885819456) (lf 30239992635415) (lf 30239992635415)) (lf 129206375243971) (lf 61030076801099)) (node (node (lf 93469629776035) (lf 3375485) (lf 93469629776035) (lf 93469629776035)) (lf 9150449853405299277976) (lf 1794263) (lf 131407411994831))))) (node (node (node (node (node (lf 548869) (lf 140203773452463) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 3506557) (lf 55528894275619) (lf 55528894275619)) (lf 11584834534455804051498) (lf 981902380739608722)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 97318121824421) (lf 14227767303) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148527) (lf 68725718556701)) (node (node (lf 118207768879251) (lf 3244331) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 136349643374616) (lf 12819243183) (lf 12819243183)) (lf 1630403) (lf 55531981545509)) (node (node (lf 12684861595) (lf 3408215) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835849238) (lf 119860995244116) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1053955576194228418) (lf 13355938164705535279146))) (node (node (node (lf 873787397950718084) (lf 13577312604388730732592) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 10200743941) (lf 125906229469349) (lf 125906229469349)) (lf 35738222026781) (lf 14967038151)) (node (node (lf 1712273) (lf 3162383) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 16912449543) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691372703) (lf 6376087631)) (node (node (lf 84626873552489231146975240) (lf 3359031) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 62125695672361) (lf 139649252048936) (lf 62125695672361) (lf 62125695672361)) (lf 125908377247941) (lf 1892455)) (node (node (lf 6375596059) (lf 3514795) (lf 6375596059) (lf 6375596059)) (node (lf 35737953558569) (lf 125358956118106) (lf 35737953558569) (lf 35737953558569)) (lf 13758980293) (lf 59930565189677))) (node (node (node (lf 1237127) (lf 16980353213) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 14630469637) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 95509714816837451367415836) (lf 1794139)) (node (node (lf 29138736029715) (lf 3277079) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 14227767313) (lf 7315234859) (lf 7315234859)) (lf 9371806279240076607646) (lf 122610245099679)) (node (node (lf 32437539397651) (lf 3326271) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691405331) (lf 116560447045686) (lf 3691405331) (lf 3691405331)) (lf 127008023109831) (lf 130857387475110)) (node (node (lf 1318945) (lf 3457387) (lf 1318945) (lf 1318945)) (node (lf 94300641436780481776877592) (lf 138553901154406) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 6375989323) (lf 139104127639725))) (node (node (node (lf 1417361) (lf 17114833089) (lf 1417361) (lf 1417361)) (node (lf 8486322024707362447494) (lf 139271) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 139100905971869) (lf 999920078253801626)) (node (node (lf 117110136348821) (lf 3195173) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 16912449553) (lf 15906349229) (lf 15906349229)) (lf 12953559201) (lf 761889)) (node (node (lf 981886983818403986) (lf 3342663) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 128655343566906) (lf 103915996881045) (lf 103915996881045)) (lf 50033081294923) (lf 136904835915945)) (node (node (lf 2617548835) (lf 3539315) (lf 2617548835) (lf 2617548835)) (lf 101716973658265) (lf 8781650092566125297862) (lf 69826572574799)))) (node (node (node (node (lf 548883) (lf 1144045712696787118) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 3408255) (lf 55528894341157) (lf 55528894341157)) (lf 105016045559979) (lf 5704818709)) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 14630469639) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216705567) (lf 121510733455517)) (node (node (lf 100615985488019) (lf 3522863) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452267) (lf 100066832859176) (lf 16040452267) (lf 16040452267)) (lf 55531042021443) (lf 13134550210374361710628)) (node (node (lf 14832378013) (lf 3211609) (lf 14832378013) (lf 14832378013)) (node (lf 101717107859607) (lf 14227996756) (lf 101717107859607) (lf 101717107859607)) (lf 5436448843) (lf 131407546245291))) (node (node (node (lf 303109) (lf 206716307046456) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 12080021509) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570860085) (lf 122060220711062)) (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 10200743953) (lf 129205167038635) (lf 129205167038635)) (lf 105015911309487) (lf 8523604055)) (node (node (lf 101715094462601) (lf 3506487) (lf 101715094462601) (lf 101715094462601)) (node (lf 91882494582086001678942224) (lf 116560312827956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56630687883331) (lf 13208364209916567371846)) (node (node (lf 86441664369572614550798358) (lf 3424613) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279136297) (lf 136354072559706) (lf 66524279136297) (lf 66524279136297)) (lf 14832771277) (lf 62129722662989))) (node (node (node (lf 9739988966106397196292) (lf 210015244632158) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100616656707747) (lf 15435874309) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472891) (lf 12765570287955624935450)) (node (node (lf 46732801155093) (lf 3244315) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 14630469649) (lf 4094009381) (lf 4094009381)) (lf 35738356162593) (lf 140202699579551)) (node (node (lf 50031738740763) (lf 3440961) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 126456051843126) (lf 1482805) (lf 1482805)) (lf 14027382921) (lf 57731273498665)) (node (node (lf 4362346527) (lf 3342703) (lf 4362346527) (lf 4362346527)) (node (lf 101717107974313) (lf 138554169589866) (lf 101717107974313) (lf 101717107974313)) (lf 7449862223) (lf 1135037413930598572))) (node (node (node (lf 1679493) (lf 139654890193088) (lf 1679493) (lf 1679493)) (node (lf 31338833174565) (lf 10200743943) (lf 31338833174565) (lf 31338833174565)) (lf 9298023808194401632412) (lf 8389369947)) (node (node (lf 7822230220957683957892) (lf 3162407) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719399) (lf 92369177608216) (lf 3288719399) (lf 3288719399)) (lf 7121298999747529801888) (lf 6913040483)) (node (node (lf 1946378261) (lf 3293515) (lf 1946378261) (lf 1946378261)) (node (lf 103366241058964) (lf 139650460008506) (lf 103366241058964) (lf 103366241058964)) (lf 50033081278531) (lf 15638241449)) (node (node (lf 2886000675) (lf 3424633) (lf 2886000675) (lf 2886000675)) (lf 136902151184553) (lf 12396716465226540220432) (lf 61030076833839)))) (node (node (node (node (lf 1335429) (lf 62129856913489) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 3539327) (lf 95119098552483) (lf 95119098552483)) (lf 104466222637226) (lf 14832803989)) (node (node (lf 927837191354318982) (lf 3211529) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 15435874311) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96114251527134608856891438) (lf 139103053717661)) (node (node (lf 7895918115861830975622) (lf 3309873) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715651750) (lf 117659019165736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758931139) (lf 130307766132901)) (node (node (lf 8117414157133615939732) (lf 3490139) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101167352037526) (lf 119861129461846) (lf 101167352037526) (lf 101167352037526)) (lf 5436448837) (lf 130857655943338))) (node (node (node (lf 1351813) (lf 208915598770268) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 12482723845) (lf 30239321546787) (lf 30239321546787)) (lf 35738221977629) (lf 991319)) (node (node (lf 10109040946669330530323) (lf 3424531) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 129205167022243) (lf 12080021521) (lf 129205167022243) (lf 129205167022243)) (lf 140200551866527) (lf 69825364451415)) (node (node (lf 720660063086346376) (lf 3391803) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 797232803100295312) (lf 126455917625396) (lf 797232803100295312) (lf 797232803100295312)) (lf 13893165251) (lf 13208364209916567142438)) (node (node (lf 14966595743) (lf 3359079) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023605) (lf 128658162139236) (lf 66524816023605) (lf 66524816023605)) (lf 15906611405) (lf 68726792429645))) (node (node (node (lf 368657) (lf 1720444884026638398) (lf 368657) (lf 368657)) (node (lf 127005875314855) (lf 917509) (lf 127005875314855) (lf 127005875314855)) (lf 139100906021037) (lf 1558297154224209946)) (node (node (lf 86321931657363) (lf 3522845) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 15435874321) (lf 11879686315) (lf 11879686315)) (lf 11806208975238511067168) (lf 1144036915530023070)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 138550679928886) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15637979273) (lf 66528037642341)) (node (node (lf 87045020344130017658339344) (lf 3457393) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288719513) (lf 17046683760) (lf 106115288719513) (lf 106115288719513)) (lf 14966989007) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 3162371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128485) (lf 12080021511) (lf 57727649128485) (lf 57727649128485)) (lf 35738356244527) (lf 68725718605901)) (node (node (lf 47832447000599) (lf 3309863) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243499) (lf 105563317338136) (lf 4228243499) (lf 4228243499)) (lf 6644342851) (lf 7181492323)) (node (node (lf 4093911069) (lf 3457359) (lf 4093911069) (lf 4093911069)) (node (lf 34638441930791) (lf 125357211287616) (lf 34638441930791) (lf 34638441930791)) (lf 12175328513094859710530) (lf 61030211084387)) (node (node (lf 11208532131) (lf 3539321) (lf 11208532131) (lf 11208532131)) (lf 9150449853405433594024) (lf 1794261) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1597575) (lf 13577312605488510992432) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 1106053) (lf 125905692565667) (lf 125905692565667)) (lf 104466155389082) (lf 1761367)) (node (node (lf 663569) (lf 3244301) (lf 663569) (lf 663569)) (node (lf 32438613270563) (lf 917511) (lf 32438613270563) (lf 32438613270563)) (lf 106115691405487) (lf 1135028616763637916)) (node (node (lf 1677910037) (lf 3424565) (lf 1677910037) (lf 1677910037)) (node (lf 35737416622121) (lf 128654135607336) (lf 35737416622121) (lf 35737416622121)) (lf 125908377182403) (lf 129757943210148)) (node (node (lf 4228128799) (lf 3408225) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558581) (lf 14362214486) (lf 35737953558581) (lf 35737953558581)) (lf 7315497029) (lf 62129722712141))) (node (node (node (lf 188423) (lf 1711436585126035516) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 14227767301) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810925) (lf 696345)) (node (node (lf 10403111059) (lf 3277077) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 12482723857) (lf 1417261) (lf 1417261)) (lf 9371810785588751548590) (lf 69825364418639)) (node (node (lf 828750302635262088) (lf 3277117) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 15503843527) (lf 130857454854342)) (node (node (lf 12819095703) (lf 3539303) (lf 12819095703) (lf 12819095703)) (node (lf 35737953443865) (lf 139653278580836) (lf 35737953443865) (lf 35737953443865)) (lf 5436465223) (lf 139104127639781))) (node (node (node (lf 630813) (lf 17114587327) (lf 630813) (lf 630813)) (node (lf 127005875364007) (lf 16912449541) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472885) (lf 121510733373595)) (node (node (lf 117110136283283) (lf 3178785) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 917521) (lf 11879686309) (lf 11879686309)) (lf 12953575601) (lf 778321)) (node (node (lf 120409073901723) (lf 3342661) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608667668) (lf 117660227125306) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 127556637982856) (lf 136904835916005)) (node (node (lf 864779649745649808) (lf 3391859) (lf 864779649745649808) (lf 864779649745649808)) (lf 136901614297241) (lf 16040714443) (lf 62129856929839))) (node (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 89464347790445215167578120) (lf 12482723847) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356211743) (lf 6241820701)) (node (node (lf 84023517438318590189256710) (lf 3457321) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449600047) (lf 125354526933016) (lf 7449600047) (lf 7449600047)) (lf 13356277955) (lf 7181459491)) (node (node (lf 6241624093) (lf 3424597) (lf 6241624093) (lf 6241624093)) (node (lf 34638307581975) (lf 136352327729216) (lf 34638307581975) (lf 34638307581975)) (lf 129207314784459) (lf 61030076801067)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (lf 1531963) (lf 1761475) (lf 131407411994799))))) (node (node (node (node (node (lf 286727) (lf 1144045712696983758) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 3539325) (lf 29140078370853) (lf 29140078370853)) (lf 11584834534455804051482) (lf 1744981)) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 101716168335525) (lf 14228185172) (lf 101716168335525) (lf 101716168335525)) (lf 34638576148511) (lf 105181121517887267174711324)) (node (node (lf 100615985504407) (lf 3260715) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040468655) (lf 138548666662936) (lf 16040468655) (lf 16040468655)) (lf 1663171) (lf 59930162274341)) (node (node (lf 14832345243) (lf 3424599) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579116744491030) (lf 125358553464916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1053962173263995074) (lf 13355929156955920744490))) (node (node (node (lf 1089541) (lf 811059) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 10201636888) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311931) (lf 14967038103)) (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 16912539772) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200686117047) (lf 8523604059)) (node (node (lf 88520954929301) (lf 3408183) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446957) (lf 100067638165556) (lf 62126769446957) (lf 62126769446957)) (lf 8412670172895966150788) (lf 61029942616163)) (node (node (lf 4228112407) (lf 3539297) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558553) (lf 126458467762266) (lf 35737953558553) (lf 35737953558553)) (lf 14832738507) (lf 68726792478797))) (node (node (node (lf 1368199) (lf 139104060407996) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 14630821978) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557187765) (lf 52233044189259)) (node (node (lf 46731190509587) (lf 3424537) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703013) (lf 14228267092) (lf 3288703013) (lf 3288703013)) (lf 1581121) (lf 140202699612367)) (node (node (lf 50029725442067) (lf 3350935) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959840803) (lf 117659958689846) (lf 3959840803) (lf 3959840803)) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 35736342749213) (lf 3309933) (lf 35736342749213) (lf 35736342749213)) (node (lf 94300641405253634983526424) (lf 139653412798566) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 7449731147) (lf 139104127590605))) (node (node (node (lf 1679505) (lf 17114800321) (lf 1679505) (lf 1679505)) (node (lf 8486322024707295297670) (lf 1187847) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7084401006900703232156) (lf 1810525)) (node (node (lf 6641530511650192507012) (lf 3227941) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709976289488486564) (lf 16912621692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12953526449) (lf 6241787937)) (node (node (lf 981886983952621714) (lf 3162443) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103366442524836) (lf 12483166266) (lf 103366442524836) (lf 103366442524836)) (lf 50032947060803) (lf 15638257833)) (node (node (lf 2885984291) (lf 3252619) (lf 2885984291) (lf 2885984291)) (lf 136901614280873) (lf 1712209) (lf 69826572574767)))) (node (node (node (node (lf 548899) (lf 1144045712428351662) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 3441023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105016045559963) (lf 51132995510293)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 14630838362) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823216672815) (lf 139103053766861)) (node (node (lf 118209782145171) (lf 3178801) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 102265856147496) (lf 12819226791) (lf 12819226791)) (lf 55531042086981) (lf 13134568224772871192612)) (node (node (lf 12684861589) (lf 3359067) (lf 12684861589) (lf 12684861589)) (node (lf 105015642742935) (lf 136353669906516) (lf 105015642742935) (lf 105015642742935)) (lf 5167996997) (lf 130857723322570))) (node (node (node (lf 565253) (lf 16712016057) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 12080685108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570860077) (lf 712789)) (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 10201735192) (lf 102816082649251) (lf 102816082649251)) (lf 105015911309471) (lf 8523604047)) (node (node (lf 88520954912905) (lf 3522871) (lf 88520954912905) (lf 88520954912905)) (node (lf 91882494649641645491191824) (lf 117659824472116) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56630687948871) (lf 13208364209916567371814)) (node (node (lf 10805829787) (lf 3457381) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136281) (lf 138553095848026) (lf 66524279136281) (lf 66524279136281)) (lf 15906513101) (lf 62129722662957))) (node (node (node (lf 11342651529) (lf 210015244632126) (lf 11342651529) (lf 11342651529)) (node (lf 127004935774371) (lf 15436128358) (lf 127004935774371) (lf 127004935774371)) (lf 103916399665325) (lf 1558297154291458074)) (node (node (lf 46732801187861) (lf 3277083) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 14630920282) (lf 7315234853) (lf 7315234853)) (lf 11806208975238779568176) (lf 1144036915530088654)) (node (node (lf 50031738707987) (lf 3473729) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579237) (lf 128655075131446) (lf 31339638579237) (lf 31339638579237)) (lf 15637995657) (lf 66528037642343)) (node (node (lf 35736342732825) (lf 3375473) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107974297) (lf 139653681234026) (lf 101717107974297) (lf 101717107974297)) (lf 100949364644900102929465414) (lf 1067481769849749676))) (node (node (node (lf 1417373) (lf 17047716032) (lf 1417373) (lf 1417373)) (node (lf 31339370061863) (lf 10201653272) (lf 31339370061863) (lf 31339370061863)) (lf 9298023808193998979228) (lf 6241869853)) (node (node (lf 1237015) (lf 3211559) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 98966247473176) (lf 4228259887) (lf 4228259887)) (lf 1597507) (lf 7181475939)) (node (node (lf 4093878299) (lf 3342667) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 116561118134336) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829979639883) (lf 16712016041)) (node (node (lf 3422871587) (lf 3449251) (lf 3422871587) (lf 3422871587)) (lf 136902151184537) (lf 14027448525) (lf 69826438324271)))) (node (node (node (node (lf 1597573) (lf 62129856716849) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 57349) (lf 99517145063587) (lf 99517145063587)) (lf 104466222637210) (lf 14295802005)) (node (node (lf 139273) (lf 3227913) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 15436144742) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96114251527134608856825886) (lf 1135028616763703500)) (node (node (lf 7896026202252887867526) (lf 3277107) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1450033) (lf 119858042454056) (lf 1450033) (lf 1450033)) (lf 14295802051) (lf 128108474179749)) (node (node (lf 1302559) (lf 3178845) (lf 1302559) (lf 1302559)) (node (lf 855785096552431766) (lf 125358687682646) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241787981) (lf 1941613))) (node (node (node (lf 1613957) (lf 208915598770236) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 12483338298) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311925) (lf 712729)) (node (node (lf 10134659219) (lf 3178773) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 12080783412) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551833775) (lf 52232909938719)) (node (node (lf 828750302635278484) (lf 3440955) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 864788446912544912) (lf 128654940913716) (lf 864788446912544912) (lf 864788446912544912)) (lf 14430036163) (lf 13208364209366475784230)) (node (node (lf 10671579287) (lf 3408231) (lf 10671579287) (lf 10671579287)) (node (lf 31339638497305) (lf 15301738596) (lf 31339638497305) (lf 31339638497305)) (lf 8707854109071898132676) (lf 68726792429613))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 1089648) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021021) (lf 122610379350171)) (node (node (lf 99516071190675) (lf 3408159) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 15436226662) (lf 11611234469) (lf 11611234469)) (lf 11806208974138999439392) (lf 1144036915261587614)) (node (node (lf 102814874558611) (lf 3195205) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782356) (lf 139650191573046) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 127557309087940) (lf 62129454227497)) (node (node (lf 106113677910169) (lf 3482023) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184567) (lf 138555109113976) (lf 136902151184567) (lf 136902151184567)) (lf 16040730831) (lf 62129856929895))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 57728185999397) (lf 12080701492) (lf 57728185999397) (lf 57728185999397)) (lf 35738356244511) (lf 68725718605853)) (node (node (lf 30238650327059) (lf 3375401) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449468971) (lf 116558433779736) (lf 7449468971) (lf 7449468971)) (lf 5033746499) (lf 6913024067)) (node (node (lf 6241394717) (lf 3342673) (lf 6241394717) (lf 6241394717)) (node (lf 34638441930775) (lf 126456722931776) (lf 34638441930775) (lf 34638441930775)) (lf 120410416455883) (lf 59930565173323)) (node (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 9150449853405433594008) (lf 1745091) (lf 110621361574202983892762670)))) (node (node (node (node (lf 1335443) (lf 111225344864161882050265136) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 1187845) (lf 125906229436579) (lf 125906229436579)) (lf 1548349) (lf 6376054855)) (node (node (lf 1187977) (lf 3260685) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 1106032) (lf 58827831877675) (lf 58827831877675)) (lf 106115691405471) (lf 1135028616360984732)) (node (node (lf 2214797335) (lf 3473717) (lf 2214797335) (lf 2214797335)) (node (lf 62125695688745) (lf 11275206696) (lf 62125695688745) (lf 62125695688745)) (lf 14295867589) (lf 127558718357668)) (node (node (lf 6375612447) (lf 3440993) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813353) (lf 136353804124246) (lf 31339772813353) (lf 31339772813353)) (lf 7315628109) (lf 62129722712109))) (node (node (node (lf 319495) (lf 1711436585126035516) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 14228168788) (lf 56628003266595) (lf 56628003266595)) (lf 68723570810909) (lf 8120868889)) (node (node (lf 1237139) (lf 3162391) (lf 1237139) (lf 1237139)) (node (lf 3288703019) (lf 12483436602) (lf 3288703019) (lf 3288703019)) (lf 9371810785588751548574) (lf 69825364418591)) (node (node (lf 1269787) (lf 3309885) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (lf 15503909063) (lf 130857454854310)) (node (node (lf 14966579351) (lf 3359083) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023593) (lf 128658296356966) (lf 66524816023593) (lf 66524816023593)) (lf 6376005711) (lf 130307900350669))) (node (node (node (lf 630829) (lf 140203773386943) (lf 630829) (lf 630829)) (node (lf 6715398561535624495238) (lf 16912523388) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139101174472877) (lf 14967070923)) (node (node (lf 99516339658901) (lf 3211553) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 1187952) (lf 12685025453) (lf 12685025453)) (lf 12953575585) (lf 778273)) (node (node (lf 120409073868947) (lf 3162439) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447589) (lf 119859250413626) (lf 103916265447589) (lf 103916265447589)) (lf 127557309087880) (lf 15638257893)) (node (node (lf 864779649745617040) (lf 3424627) (lf 864779649745617040) (lf 864779649745617040)) (lf 106115288703145) (lf 14966972615) (lf 69826572574823))) (node (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 89464347826474012186542088) (lf 12483354682) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956087) (lf 8389369933)) (node (node (lf 84023517546404981246148614) (lf 3522857) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 91277957943850287122169894) (lf 126454038577176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 13624713411) (lf 1876069)) (node (node (lf 85837127663781805736280084) (lf 3473749) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835947558) (lf 138551351017536) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 129207314800843) (lf 58830516477995)) (node (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (lf 34638710399003) (lf 1761427) (lf 140203773485263))))) (node (node (node (node (node (lf 548871) (lf 1144045712696983726) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 3359103) (lf 55528357437477) (lf 55528357437477)) (lf 11584825526706189451290) (lf 6241820741)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 101716168319113) (lf 14362001415) (lf 101716168319113) (lf 101716168319113)) (lf 69823216705591) (lf 121510733455565)) (node (node (lf 118208171548823) (lf 3309867) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 139648178307096) (lf 11745452199) (lf 11745452199)) (lf 1613893) (lf 13134568226422340206660)) (node (node (lf 10805813397) (lf 3473751) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091751) (lf 126458065109076) (lf 105015777091751) (lf 105015777091751)) (lf 1053962173398212802) (lf 13355938164155175485482))) (node (node (node (lf 73733) (lf 24831082546) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 11274616837) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 33539064504365) (lf 14430036119)) (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 17046683655) (lf 102815948431523) (lf 102815948431523)) (lf 140200686117039) (lf 6376087583)) (node (node (lf 84122774184073) (lf 3424567) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446953) (lf 102266661453876) (lf 62126769446953) (lf 62126769446953)) (lf 1630279) (lf 57731273482279)) (node (node (lf 6375596055) (lf 3375461) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023607) (lf 128657491050586) (lf 66524816023607) (lf 66524816023607)) (lf 15906480331) (lf 68726792478765))) (node (node (node (lf 1630343) (lf 2089087) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 15301640197) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557187757) (lf 52232909840411)) (node (node (lf 46732801122323) (lf 3162395) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094042157) (lf 14362001425) (lf 4094042157) (lf 4094042157)) (lf 35738356260921) (lf 140202699612319)) (node (node (lf 50031738724379) (lf 3375425) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 119858981978166) (lf 3959840787) (lf 3959840787)) (lf 15637995717) (lf 62129454243941)) (node (node (lf 35736342749209) (lf 3285391) (lf 35736342749209) (lf 35736342749209)) (node (lf 94300641436780481776779288) (lf 15704391786) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 6375989319) (lf 139104127590573))) (node (node (node (lf 1286277) (lf 16980582593) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 1105937) (lf 1384489) (lf 1384489)) (lf 9298023808194401697964) (lf 6241869909)) (node (node (lf 7822122132367603810436) (lf 3309861) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 17046683665) (lf 1433647) (lf 1433647)) (lf 12953526433) (lf 663585)) (node (node (lf 1286173) (lf 3195211) (lf 1286173) (lf 1286173)) (node (lf 103366442524820) (lf 136351925076026) (lf 103366442524820) (lf 103366442524820)) (lf 58829040083011) (lf 16712016101)) (node (node (lf 3422855203) (lf 3375481) (lf 3422855203) (lf 3422855203)) (lf 136901614280857) (lf 7583965263) (lf 69826438324327)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856946257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3473791) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399583387) (lf 1531274456545656852)) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 15301640199) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823216672799) (lf 139103053766813)) (node (node (lf 118209782210711) (lf 3211569) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 105564391079976) (lf 16040452263) (lf 16040452263)) (lf 11953868503918561476612) (lf 13134568226422339960868)) (node (node (lf 14832345237) (lf 3391835) (lf 14832345237) (lf 14832345237)) (node (lf 104465954168998) (lf 138552693194836) (lf 104465954168998) (lf 104465954168998)) (lf 6241755211) (lf 130857723322538))) (node (node (node (lf 1122437) (lf 16712007864) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 12214255621) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723570860061) (lf 8120885333)) (node (node (lf 3422740499) (lf 3358995) (lf 3422740499) (lf 3422740499)) (node (lf 129204361715875) (lf 11274616849) (lf 129204361715875) (lf 129204361715875)) (lf 140200551866551) (lf 8523603999)) (node (node (lf 101715094446217) (lf 3178809) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783081) (lf 119858847760436) (lf 106114751783081) (lf 106114751783081)) (lf 12027664488512300269574) (lf 108202919607636519910162470)) (node (node (lf 10805829783) (lf 3506533) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542185) (lf 139652607492186) (lf 35737953542185) (lf 35737953542185)) (lf 14832738501) (lf 68727060930637))) (node (node (node (lf 6198790635083801870468) (lf 210015244501054) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 15704342533) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665309) (lf 12765570287955624935450)) (node (node (lf 83417800140907063963435012) (lf 3440925) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 11806208975238779568160) (lf 1004422578034032798)) (node (node (lf 10404224882845128286226) (lf 3522881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 12214730806) (lf 33538661834789) (lf 33538661834789)) (lf 15638077637) (lf 62129454243881)) (node (node (lf 4362346525) (lf 3408241) (lf 4362346525) (lf 4362346525)) (node (lf 136901614297269) (lf 16643981424) (lf 136901614297269) (lf 136901614297269)) (lf 14027448523) (lf 1135037413930401964))) (node (node (node (lf 1679517) (lf 17047683264) (lf 1679517) (lf 1679517)) (node (lf 31339370061861) (lf 11274616839) (lf 31339370061861) (lf 31339370061861)) (lf 1564735) (lf 68725718605909)) (node (node (lf 30238650343447) (lf 3227943) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 100065759117336) (lf 7449485359) (lf 7449485359)) (lf 4765294659) (lf 6778806339)) (node (node (lf 6241361947) (lf 3391821) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (lf 58829979607107) (lf 1117020816129425576)) (node (node (lf 6644097059) (lf 3473785) (lf 6644097059) (lf 6644097059)) (lf 136901614182553) (lf 114912791199888) (lf 69826438291535)))) (node (node (node (node (lf 1204359) (lf 62129722499121) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 1105925) (lf 125905424130211) (lf 125905424130211)) (lf 855787295844155546) (lf 121510330671253)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 15704342535) (lf 1400875) (lf 1400875)) (lf 96114251522628260181950494) (lf 995415378645057692)) (node (node (lf 7896026205551422750854) (lf 3375413) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 26941189365801) (lf 125355600674856) (lf 26941189365801) (lf 26941189365801)) (lf 15369543875) (lf 130307497435301)) (node (node (lf 2214846491) (lf 3318163) (lf 2214846491) (lf 2214846491)) (node (lf 104465886920854) (lf 126458199326806) (lf 104465886920854) (lf 104465886920854)) (lf 7315529805) (lf 62129722712165))) (node (node (node (lf 1105927) (lf 208915598639164) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 12885426181) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311917) (lf 8120885273)) (node (node (lf 10403094675) (lf 3195157) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 12214255633) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551833759) (lf 69825364451407)) (node (node (lf 828746454143238280) (lf 3522875) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3691421747) (lf 12080513076) (lf 3691421747) (lf 3691421747)) (lf 15503777987) (lf 131407277777063)) (node (node (lf 12819095707) (lf 3424615) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119913) (lf 136354743648356) (lf 66524279119913) (lf 66524279119913)) (lf 1695823) (lf 110016382146554406048989228))) (node (node (node (lf 368645) (lf 17114718431) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 16643981317) (lf 127005338427555) (lf 127005338427555)) (lf 106115557138605) (lf 14832853195)) (node (node (lf 117108257235091) (lf 3490079) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 15704342545) (lf 12684992683) (lf 12684992683)) (lf 12953575613) (lf 6376104017)) (node (node (lf 120409073885339) (lf 3227973) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 105565599039546) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 114362498449544) (lf 66527500738601)) (node (node (lf 106113677893785) (lf 3539313) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107875993) (lf 139654620758136) (lf 101717107875993) (lf 101717107875993)) (lf 13893198023) (lf 69826572574827))) (node (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 12214255623) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956091) (lf 6241820749)) (node (node (lf 47832446984211) (lf 3408169) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243495) (lf 117657945423896) (lf 4228243495) (lf 4228243495)) (lf 6644359235) (lf 6913024035)) (node (node (lf 4093878293) (lf 3375445) (lf 4093878293) (lf 4093878293)) (node (lf 34638307680295) (lf 128655746220096) (lf 34638307680295) (lf 34638307680295)) (lf 129206509478091) (lf 59930565173291)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 9150449853405433495704) (lf 1745043) (lf 140203773485287)))) (node (node (node (node (lf 1597587) (lf 13577312605488510795824) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 1089553) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026805) (lf 5839052823)) (node (node (lf 1319057) (lf 3293453) (lf 1319057) (lf 1319057)) (node (lf 58827831894059) (lf 16643981319) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117051) (lf 1826911)) (node (node (lf 2214797333) (lf 3506485) (lf 2214797333) (lf 2214797333)) (node (lf 62126769446959) (lf 136350717116456) (lf 62126769446959) (lf 62126769446959)) (lf 15369609413) (lf 129757741613220)) (node (node (lf 2080595991) (lf 3473761) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813337) (lf 138552827412566) (lf 31339772813337) (lf 31339772813337)) (lf 100344827939109294114947140) (lf 68726792478821))) (node (node (node (lf 581639) (lf 16980484317) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 14362001413) (lf 56628540137507) (lf 56628540137507)) (lf 95507501207548606221221916) (lf 991257)) (node (node (lf 1269907) (lf 3211543) (lf 1269907) (lf 1269907)) (node (lf 3020251173) (lf 12885426193) (lf 3020251173) (lf 3020251173)) (lf 9371810785588751483038) (lf 122610245099727)) (node (node (lf 17044376608787) (lf 3277119) (lf 17044376608787) (lf 17044376608787)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (lf 127007486173379) (lf 127558852591782)) (node (node (lf 14966841503) (lf 3391851) (lf 14966841503) (lf 14966841503)) (node (lf 66524816023577) (lf 15435956326) (lf 66524816023577) (lf 66524816023577)) (lf 7449747535) (lf 130307900350637))) (node (node (node (lf 9887797121271134814212) (lf 140203706269886) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486285992611741450374) (lf 17046683653) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139101174472861) (lf 14967070875)) (node (node (lf 117108525703317) (lf 3277089) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 16643981329) (lf 12684992677) (lf 12684992677)) (lf 12953559225) (lf 6376005665)) (node (node (lf 837756402579759250) (lf 3211591) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 125356808634426) (lf 103916265447573) (lf 103916265447573)) (lf 127557309071496) (lf 128108608659625)) (node (node (lf 864779649611399312) (lf 3473779) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115288703129) (lf 16040714439) (lf 62129856897103))) (node (node (node (lf 9961593105864873607174) (lf 3293443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678582280) (lf 12885426183) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956079) (lf 8389369885)) (node (node (lf 87421443301523) (lf 3162411) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 128653061865496) (lf 11879702699) (lf 11879702699)) (lf 1614019) (lf 57731139264549)) (node (node (lf 10805813403) (lf 3490133) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 139650862661696) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 129207314768067) (lf 13355938164705535475786)) (node (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (lf 33539064487979) (lf 1794243) (lf 140203773485231))))))
set_option maxRecDepth 524288 in
private def p2476559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27644134d2b88b60d9a671c53b0e75334e669891892432484697882a99c3185c2af4cb984920a4250ac24b072526b612c8392917b148430c488b890e33f2444c47d10992216420871a8003222c52b8001073203b401580290786221451b886710ca296c52f8a53117a28bc6818a33067210ac1ac891d111226b469848bd873a32e45134885875e1db451343c581fa20ca1e1c399105d03f664e89f8800328ac445839914ae00046958399105e1d14076802b004e33845178c850462294c66f8885144d000652b888b073220bc6718001142a0f1451b8d3701fa0f0c45e89f5125d34de529886514be0dd43b08d311a6e292a1e2ca5711160e64515882f0e8a338c076802b004e000450a8ce1145e03f464288bd046221d449783c514a62216193827b11ee22144d48d318e8a1d9c3b08d3499c30e8c66f8a26997b1e5440f488b94ae222c65e8ce11a5728dc4328a5f14a61aac41787450ece1d845238d2b1495338665e882f0e8a1db43b38761144e294c5238a4b192a33ec69c4cd393fa23da65ecd3d1456338c511802b00520f6c1f683ef105a28bc51b8a27066e0d5c48b8919111e221450388f71292334c52f847d197a2134118823b0fa61cf45254cd38056009c529832704ee0dec4308d31099925fe3558d409117295c51f888b01da20bc669823119c20e4c517488b99c6288c69e8a2b005600a41ed8a2f066e0d5c48f888b12fe00b401485f1147617e430786671485350623e884e9a7f27b44c249819412260269ecce314460f9c076882f19be1d846698a27149608c411d8c85145d34ee1f3882e9a7300ac013874f064e0a0265cc7450ed21d8c69c8a4714960dec37587dd19723252691cc7d134d334e3a287670ec2348c6694d359a6a292a69cc7450ed21d8c5238a4b192a34de3ee89ad109a22245074d239496348c5234d35992a291a699c07f092224fe45489c7127d34c621a8a5a99e716f46794d2f911a27ca456c44506c9220e03f8883115934b621584049a571f7464a8d21109534a6350864c9a4f1fbc4254d25879e20ba671c63519c5348e67d8c9491fb223447e48f993da23e2690cc9d134d347e0df830d097d34761ec8d1b8eda20ba68cc1f31805338e6718a3e9a2f343c41b4d158d5a214a64ac02d00563252689c5210e3134462528cb29a1f301c48d4d0d980e25ea685c7dd1a131bac3954d078dd61cc2682c6eb0fba1d1c3964d0389320e42680c2530e7933fe257841499fb1aac4274cfb99da23da67cc53d0e7533de186809299eb33bc4a44cf38b7e212a678c9390881334e01580270e8a1db46694cef93fa2462676c9fd135133ae61088f499d30fac4174ce797fe1f746504ce5924628244a34ce18462320c6704887910e27aa463c9f5118d338e2f8863b14753386525876d0476289a66fc76d194d337642785cb1099229603f8151114a23264fb88c899b7112c20a4cd98f521d1c63d4cd78fc6212a66ac4510829334e13e8a2699a327bc62a872c999f0f3c1c84ccd884a20da47dc88911f5332e413891714122762664c7c700e5331e41b8cc593d2330e4fe89fa9983327448b4cbf83e6135c1b24c5f84fa317c5034cbd805600a419b835706fa308448b4cbb893e306265cc9a90e5a32de44289b4996b1a944274cb387920e42649cc9311f532c63e9873c995f2234490445d88ba01ca656c9e913fa24641ab4cab87960e4a654c88b12fd25f64d689d512f925e64fe8978994f0f944174ca58e16328e626891c9943213464fc9e7193b28245034c9b98fa279a64cc9eb13da274264bc66b106d3256375870a992727544f748ef93ca23ba648c4031263223c4984c8f86723236015802906ad322e290855e991314f439f4c87914e25864f2896098b3316448c4c85879e0e4a641c53d0ec21cfa640c8cd120b271c4824c7f867210ac1a94c7d941226ca63dc6eb0e1131e60c8869b0b4a16cc3c84c7788ae01ca63ac2e9054531ce4b289f512a531962ef8c6498e3200c2ef809298df0acc3c94c6d8dda1e5c3c04c6b849a1d8c39f4c698dda1e7c3bf4c6793f226f650489bc98cb0c440494c6384f231864d98c5f941223d260ec5f30bf2307262ec5f917b5316e4d48c5993fa27a262bc92918ab27544dc4c5383f61c7a628c4b30d96217a627c0c106ad313644489ac989703cc1bf4c4984760df2623c5b30f1930b6007820b185931163468072988712c420d4c4188aa306a61fc78f0f260b8c2d38072987b12cc2094c3b83f607e261cc0bf02c130de452889980be21e643c8898986b1f543964c3390ea031c618c873001d30be0078c2d80be21cc4fa8896985727d44394c298bf2309e2f98bda984b0df4611c9e7184328244914c1f8ea61c2260ec86117b5306e3e187c100e530662228414982f121c4264c158f52304e21a883498231b245ed4c0f847e0904606c00f00fe21dc4fb88a49817229403f4c099066301e44389fe980b13f43c64c038bf617f40114c01849a1cfa5ffc74d10552ff629e8bfb84a61cfa5fcc75310552fde10b8bf58e8a2fce290871c97e308541b44bef87662d025f6cb4117d70ef45854be9970e1d345c54be797ca2d041d98b2497cb0e841d38b2897c72f8c5db8bc10e8e2f3a5f1cbe317621d345da4be38e921d4c5df4be18c662e525edcbdb17bf18e45eec63317012f6e5c6862d1739) (q (ReplayFast.packedGroup 6 0x2b1436486c101262e0c197866b1d06302274fca85158a28f43e987d510be2e24364809305623a1274ec5071d2b149c74a4e9b89c6105274cc1ad02fe076274bc5071d2b17942ab4e938f5220d26ecce931d2a2e324d9cdd913653a561e88d1a9d270f44681882917b60424748c63f15e93a3e0aa84149d1b206c745c8351d13330c4e74e878a3e1c62742c41b0826060c61f4e8387320e84595844509d53a063ca88228f971eec3c747c98f9201c43e54e7f831e39a44224e7d96da218c5c78b8b0fa62b0c54187451cfa2c443b2876b170e2e1437587a90e121c1c3958819103613bc2dd82c5065214bc486895d93ea257273ec7450fa608ec5c3875d0fee2e145c487a90dda206c13487089cf71c2438786ef0a1d39e637587dd0e5939de129838e9ceb27b44db872c9ce71d546cb4e71867e121c2024e6f982e2134736c477168139ae12c83969cd301bc03687cc897b14ec39f44bb897a023425d4ddd9bba305a711c8251c462132733c7331ccb26dc4f68a0d109930e62098419095a30e2731c4ad18c9398662c835285131a4c3488072850f0a24143855e9cbf137c26b838e9cbb01bc03884649cb70f6c0848e5d0272153472d4e5d830e076c0d883909cb718ac1c8839310b6347a72cc1bf097d395e3a4882b19361cc272ac36906ca06340734e53894604141c84e5196c610945bb4e4f8746393619f8e4b88e20df24edc9db104d392610b871a99ef011467b4e4786720cdc59f4e438412390c6e045838cc614142c14e458dd61bb45de48a393ea228a721cca306a5390627e85829a471cac69187069c7f127c4384e3d86720d4a71dc4af072d312e19b8c4a9c731e7c4194e37864e208a71ac7470e0d25ee4f6897a9c5318d45564df59bea261671489850d1238ce3168ac49c63301c3844e2f93da26aa462c9ed1189388e7118a0e9c5b38545684e2b8f52342c6f288329c532b242fc89849c4f1bcc3f38dac925b25444964e2398aa1caa70fcaad02122ae2708c82910d1383e1f484ea9c1302ec20a498580c2019434b8dfd130a322a6e1c0a3013a29a4042855d0abe14542a24c9f993e212a6dfce11109d3386705894c930b26146fe4a078e8e342c6d2884e930b382470f8acd10c22ba4352886715822b7442180a3013e02743328e0f141a282c50389ed13fa28244c2898f128e193409e8dbf1b86149c31080ed0c6a2ab409c8133105a33826e1c0a3013e02742ab855d0c2e1db4558832709a620b409d8dc29c1f383c67e4e099c3e2b344308ae90d4a219c5608add1c12388c1cc80a3013e02742ab855d0c2e1db409d8ab107762ab2711cad10a4e388c56a87470fba342c712cda51095388e1cc8e218ec220ba70fc06100ca1a6a70ecaad1bae2ad270dc24d0e793316662882a9c3311bc1c74e178eb61cf270ac7671855384e3ee8adc9b7f11bc23b8dbe9c23327c4154e099c122b8403080650d2e37c62f88df09c1f11bc23b8abd1b321052704c7671c11383650788211c1727544e94e0980c2019461586969c0f11dc4264e058f2e3802701c01d0042180a700c6ed0e1137fe412837c914f229c03f49a1934626826fec5f1159137ee3cc883298cf319c3c04df993d22ffa6fbc639158937d603280610d3a37ce2f9869a9be318cc5644dd7813e02741f38dd69bdf1e5438d4ded883a20da6f5c42b106d322e3198ae09857028c04e8c8a91b7003c61588da9bd31f744254c0997f21ea46044de7909636943994d6f8dd635ba6f2cc7d13f1378e412872c9bc320dc1048ddf940a32bc1a94ddd9032376e5038dd9941227326ebc0e10275375607e88369ba703f44254dd1981220aa6e7c82f07aa21b26e6c09f013a372e08483db027137263ea86f30e55371e19b83529b8b04f432643f387e603841fb4dc383a22ab26e0c20918f536fe20a8abc9b7b09a440d4c878a5e321c03f4dbb8c722b826dccad51b6f028c04e8db58a7a1d842ae4db387ce36c631d8aac9b5f032c1ab4dad84761cb265bc23b104e1cb465b89da9b5711f46a08da986fa369e506892793da249a6d2ca0d1b4727b44db4da18182183a6cfc1090271367604f809d07320efc09c8aac9b370c9c13f4d998102018461c4d97864e206a6cac0a1013a0f646a74d938fae212a6c8c60102bd363e69087089b1b10744224d8b98b61c226c4c86115c1361e12c87429b0b096439f494f88ee32d2446c88d129d360e3f3872a9b031aac4254d7f867e0dfa603cc07135535f61e783649af7028404e83d9052935e63f3872c9aef03cc6bac47106fd35ce3ca88449ae31e7c41a4d6f84761cc26b6c6ed0f4214343834d6b883a0d926b4c8410825359e37687970ea61c1a43bc9f710ed359629e8558986f30dc03f4d6385960b1426a4d61866e0dfa6afc1cb08f6134a6aec0c906a9356e20f84ce9ab30ecc19c841f06a5355e3b2873a912f225c02f4c09981227aa618c46f082521d643a8c309aab10d441b4d5381960d526a8c29d054219343248147029a15bc2b48c2e90a311dc428496593ea2592234c4fd0b461492233c46900da119a1c5c1f307160da2447c83713f2223c5038c169a9f094c149445d88be11726a6c5ad0b521c626a5c2570e7d352612b873c9a8f0f441c74d458a7a2f8a6a1c5af0a4934f65ca8747172d34e638e8a48988b1a3c6224d37907634be4fc89d9911e) (ReplayFast.packedGroup 6 0x300e0e883b1099d27ee0c8869d123301c423645438a861d0a489cddb109924462be878c85070a0c26c8913171a244424f8b91150a2b1424d849d012612645a1846f12321d7c73f8ed916560cdc4fd853b13d527ee29d8ea493d71cfc11889d386fa270e6d3884c92332e144898b8b0506136448884db09322d0c24f8b91150a2b1424d849d012611bc48c49a98afa1fe43c64919971a2a1451e853b0eca3a944268a0d13da27ac5fc83ad17b6246457a4913850613644918911850612645a1849f172211bc4888b8d12262e1476c8b8717162fa43ee89a89227244c5c549b7970626ae2fc8b8092272e1c141849f17221f744888b8d0e9212645a1846f12262cac1d089a9994220aa489c911050613645428a3d115a08546018bda92232e1c14184d909322d0c24f8b9108de13141338ac31476219c5c58b8f0fba21345068a0b141e27b44fe89d5135626dc4fd89d31d9a1f743a38e790dd61ea463d8d0b04821c1c41a82cb122513964ea89c285073c2c14184df09c233a45c68a85147a2f6c48c8e90850733a45c6891117161d4c5c28f0b09ca1d145428ac5147a3b1477c832f135221a474787bb10160a0c25e871d049a145c76a49a9947a2b1454289110e8a13947858ce9171a2e2c3a98b851d8a3be4198832f10c61fdc1418e8f13521c72141c21705063b8439f4ec599d23b1277cc4eb1df221a474787c50f8e3c2277cc8010fee200c0498ef9035a1cfc20b824d1de23a3a780c04d02753a3e38c871b1d1e147c11080729df71e2c38d49a98a3e1f3a272ca3d150a24443a284e5135213845628f0089cb26a427289110e8a2fa44178b8c9d1f1c6438d8517042e3a3c0114ed987320e8476c49a999d23bec4d4844b10d1246e4f6891a93533c2c6748b8d12221d144d483e91e0a2bd2780c73d04a23c024d4cce9171a24445c58753170a26a47854ef78d662e0a4d4c9110e8a104c5628ef713523c0c0268251049a0a5411082b69e1733a45c68be9122126fe4fe89be9e1301cc0eb89a89e0f0fac7584f058e7614f431b8b809e070a4c02689a89e031cf439d8eb91dc314ec29b8ee09dff1ef43c685a30e313bf63a2882e9df724443a28865171a2fa439d853d17b53bde77b8911158a28f46748b8d10d21d4c5c287bb108a104c3c685a5055601cc0c2841499d324443a28ce89df314ec04981ad08293bde4888745150a2b144328b8d17d2217c39e873b04a214ec0498ef583721052779c2ab0825228e451807e9de30b6415b4eef8cfe10f441b4eed85f60be41be4eeb891e3ba6357884e9dcf032421e83549dcb05e41aa4ee19dc2024a771c1f508253b867708414913f017c4cb889e9dc305640114edf8f2a1c7a76ec79910693b6e3358b829db339fc5954ed793a627544cf4ed5804602fc20a4e8b9d162062769cd931da303f46fd4ecf846203b41c04ecd9d622e12765c6eb1709244e2778912927f24fc03f487790ee003a489c81b10320ca42c989130a1e25664cb89589d9319ac6fd48798652017c43c890e92af27944ab4ec78fa61f7467c8b86922324441f58ec5971a0fa47484ec38562104a4aac9f712a93b063cb8b889d7f02dc0c080ea9d7b07d41164ebb809a04c275cc1f708253ade6ed881a9d6b013409c4eb38cd620ca758c76b105d34660798af49223244430d8bdb1a3220ba757c76d17b53ab616a84129d5721945ed4ea98fa6217a68cc76d1222186c5ed4911950a28f45c08911170e14f43b28d189d4b1f4c39d4d199802300a491c765105d24663b2804d052a34641494911924624644884dd9847e1bdc39649198ed639fc5958dd916860cdc4178b8d074220ac4f489fd12323a947484ea78fbe1f8403f893f09293a9602681370272030427483571d3307ec14a49119222346c7488b8c9cfb1f9c42549b98566104a4d4c4151d3213aa488cb8512462e0451e804d026e04e40c384e31a362e3427481d51bb22d0c2628a85158628ec5628b8b1cfa2e44434891117f20e845958c1901aa104c0b088ad03ea0b54622802300e6211429a85130b5a155a488c7dd0dd6099c4f489ef1d4a27f44ea87ab0f5a26a44e989b91cf2342c11882410a4e0a2c0fd870b0a0e13bc287855712ae17944f2882112220ca273ec13903aa04dc0c38dd91686218c5c78e7d07422cac60c80d51d4717e40b04e7d8f522fe46048ea50cd61f4c7538b829247248c73e4c4f883a07ec1a949238ed620bc5c68dd9168603b47488e7f16561dac026882f171a0e84415833713d2279c4fe8a091232248c1c0823105260a4427481fb189e04ea74fc5170e313a6e3cc8b889cff088c4564e7d9a362e347488b851cfa2e0468d8e83171e112c081804d020e2a1451e8413082a300c2fc82b302c239fc0eb813a9d0720c44344e7d9bb22d0c68d8b8d0dd62e04262886317162e3c3d48e9f15ea0eb441589e913de27f44ea89a913a626e438481fb1d061f4c40d872d062a0bac1188e7d05193a0e6ec8a8518a2217c0888e8301763a6a74fcb8b1bb22d0c083804d1d3e3a8a752c6eb13d227bc4fe89d51352274c4dc870910361cb40fd8ea49d4f1b0442f4ea39716218c5c787a90dd63a8c38481fb115a2cac1d0882b13de27544e989b910361cb4752c31504620a2a751c7a9135226ac4fe89ed139e27fc750c8190dc220ca741c863171e2e2c6ec8b43150a))) (q (q (ReplayFast.packedGroup 6 0x1a845964f6797061a845c04f6597321fdc5cb4f618dde3d82660c47714fa33044274f639192302a7b0c6f118193d7e4a885729ebb3d741de83b316113d7658783b716513d6e7ad83ab076e2c927adcb0907422c2a53ec41f14f93d667ac86a50d562e4a7accba10d422eba7abc33f06f93d563358baa9ea71b24365801a9ea3174c2ee855c9e9f11c421284cc9e9b2c3c3aa8b789e970acc7424f498c662c4a7a3c5e90bce30da7a2cb9917362e5c3ea87809e87038c22c83669e832d343cf8b489e7f06e40b04f3d8cd62eba79dc5230e3d3ce6185830f03f13cde12b87429e6b2d445b38f1d17ad3cce04885d90f2629c415a4f3183a21ba26bcc6f31af13cbe3358ba69e4739b47914f2d88ee121c5a04e6d909e3c747364f279e4e2f343cf8bba9e573c745a78d9316993ca63ea877e9e4f2f3478f8bba9e4b39143cf87069e472d5c6a08b3e9e43268c4c68f1f8dda1c1a785cf0b178e1e7c5da4f1d890e213a6b7cbbb16462f146b78b549e3717844068f19811a1b52368c03300620da2366c6d1011e1b3278bc08b010e1b5278ac1bd02253c4e28e85569a173b5c6854f11837a045a787c7550eb22eda786cf0d16160e945754f0d87760e8c5774f0b8f321ea45d94f0981be064c2fb81649df3390c77c87a90cd62e8a782cb4915222c92770c66b172529165228ee110653c0e08683909df3390c770c835085619ac5974ed78c6618fc57b4ebd8c66278a73cc66b12e12a1600e8a849c8737ac41987a91661342e5ce8635160533a659686331671336e21587a91522343c41a4aa980de057a552c047008a1d0a550c6eb126d2a763c68a710fa129a60fa8a6895331d644154a9595da0f6c5924a91841231fa546c78d14e21f442d885b30c312a263a38b18950b036c540c36906ce0b7c1144a45948a20ca53ec339075e29e6104835294eb11c41d184cc94e31e3416c879294db07441dd84d494d30b541134a67867e11c41d1823b06fa297667284cc948b19ac5ae4a21874608ec13f86350095286e1038c7a942f1ba476b882294130cdc73c49fd8e96390a4fbc7471a15008e52a802293c729044f149e1947a27824efca3913bd277651889dc93b729744ed49d594b227524e3ca61138d268e52889a2932f28b44cb4993944a264a4c7ca4d131d2636524898c931328a44c44973946a25ca4b8ca4512e127d624c8cda81272884049496f944225ba4b5ca1f12d501060178040806f286401b4945804a25124f6c0331d79279617f8ce8809f00bc027404b812a00e402540939436024a00dc01b0125006600c8092802f005c0494023953a008a4f1ca8900452786542802293bf2a0401149dd94f2008a4edcaa5004527565508022938f2aa401149a39532008a4cbca750045264e5368022931f2a54011498d9522008a4c4ca71004525ce53e802292e32a34011496f94d2008a4b5ca67004502260448022810f021c0114047808e008a022c045004501060208022806f00dc0114945942e008a045c08b0045010e021802280bf251402f400f928a003a4a1c945128523a64a288e880ff265c03f487f932e21fa4b3c99712d522764e3889c9103271c440487d938e21f2478c9c711e121ee4f2887a91cb279447248c193ca230245cc9e5117122564f2889492a327dc4b3490193ee2402471c9f711c522de4fb88b691ff27d447f48eb93ea23aa469c9ed11a522a64f688a8926f27f44ed459f93fa167a059c9fd016524ce4fe898e922b27f449948a194122282485ca0913190bf64a882fc85a3254416841ab92a206aa0bec95102f924264a889369167268c45948af934622ba46cc9a31325235e4d189888b9b27542e6482793c6209a46ac9e1104d234e4ee882691a3277c41345cd92e617322cfc96f0b3d233e4b8859e869324541a442fd92160bf2168c90905a106ae46c81aa9167235c0d548b191aa06aa0bec8d302f922be468817c9157233c0be40b3916202ca454c8b30165228645780b280ff22ac03f489d915201fa02fc8a100bd226e44d805e9103227402f400f9102003a43fc87f001d21f643e800e90f721ec0074e2b8e8e38aa753c7dd1d4d348e3758d22981f00f46074873805621ca72bc6eb1cad398e0238e629db31d7425e4ed587de3ad2766c3d31ca537063a58dc098e3011c63840fb807603ea196c09906590cae04c832a83a7025c0e940d180520342194c099065108460158210841b00ac106420f8056083a122c03d0489090e01e8242848f00f4123452f807e14ba298c03f0a61144601685108a1f00b4287404b804e012a2f5c09b0bd5033e01480ce9d8b1d9c4174ebd85aa3af275fc3e1115933a60508ce89cff0f7473f4d958ec636526a1c0351a85151602385448bdf028c2f740e580620392074c03101d1039e01880e681d700c4075433381420cca0eec09f03b9013e020804e83bf027c0ef4c75857a31d20ecc09f03b131960238c648223010c08841138086044a08ac0430229098e022826284bb011412e41178086045a19ac0a1066908be019822e83b7027c0ed4261808a0982132c04504c9097e022825e8a4b00d4292422d806608b2114c033045108ae019822a844f00cc1134ea580623afa720c5a31c8111a601a84689d1f085410f82b690e71bac37a86f7001e083c43989f511c139e64128341041a1c22674c2d30669) (ReplayFast.packedGroup 6 0x2eac30f84c516060ce449b8adf153e295c506891b1f6a17dc2fa85cd13aa2d440f0856a8c3f19b483045cd8bee17d44ea81e117561c8c52b8a0b1266283469f83fb07a6423c844866501da19343248621029a13e47b7456b942226845058933141a249c507848706fa0dfc11b861f01ee03e47a3856b0cd219247e684f911b515ae44c8897181621d43f1856b0b99423e2fb85f513aa2b8452c83d31d9a096472f838f108a13742508f090032306c76c908d97921bb45db50898bee17d48448392a11711dc83bc41f180540c6818864f141a221c1db882b0c6617c43ac8b9a9daf17c476b5061828e193279ac64d0b1e194a327d06107f641dc427884b08de11dc3278f3516f62f3c3ee8bc120fe2c0c1e985f70bea0e3c844c25913a9420e068800b014e14c431050819266194a83fc5f10232342a327d0610c9e17c47ebc633173d193e830864f20613f367a38fd6991f074c44e88de8c9f41dc83085f30c7e41fc1db90810eb220ac4f489f119de24cc4d08fcd0c9e17c4841464f991e212c3f18d930fa6213c23b84890916416444e88df0c6617c45648b991726290484481670cda051c60d864f0ac21e32844cf471132074c33486e8a10317c4840508784aa0e3a842c181016e0392841c633158d42068118a86a0ff18cc836507d8672107c601840520f724544a450798be62eaa83bd07120c141d62f88b9ea0e717cc58a50718be641be2f88f5888530ce4214506d8be22e6a835c75d19f1418662e906920c241b478e8b4315ea213c23b8b6d07a611bc835506d909e11dc2378f1d0c722d445818b7b07a641ae7db8bdaa0d31a945c1863917553b963dd8844885310a477250678b3a2262832c6391685418e3dd871ea0c318ec31f8b8c9abb0ce42148d5c9fd30ce47f4505f8c722c4282ec2970f1d416e21688350586100a82cc48b0912302a82bc7b514353e7e19f8f9ea0ab11dc82850538be233a27b0c9ff13f2242c3268649029a10042e28f6111a54146212904f83a2133a826cab5002e006c00c8996a0973d5c59250498c662e8276dc6791db5411e5fa882aa08b2eac31990438be22e4a820c66b0d4a37ac07e884ea07f2e1c3ee8b8a94c715cc4b6805f14c6003a81ec19f015a0542354c1a90d52302a81dc6eb0e961c2a81cc1a1203940de00c8988a06b01ec152503386b202a40684c9180322752452c91508091fb67778d0f1dcd1ede35686af067210ac3db89ff13f2246c4988c9d06aa1014201884d018622923dbc6ad0d5e0ce42158deb106a19f46488899113e302c4e287b7109a2834505891b122a407420247b7867210ac3f682f50fca100c3db893512362a42648c339192140be355902ea06318cc817c5f1162540b61028358a0571aac814c5f117391e961ea8ec48acf1224245833908561ab442488a7181621ec44c8fdb0ace1e9437c877e8eef1ddc15250278a421c82812c109026d408e3198a9ea04338f47da901f83fa30ba80ec3391f6a0d5444080a9119a05423bdc33913fe27e448d88d31262101420181f10ef60a9402c820502a2031c1ac4c919f6a0b0c6488916a0371dec152501986723f8c1aa80c702a1405e62a88d0a02b1bb459a5013966e1f745995011966a1f5c59b500f8de21bbc43b500d8a0e1c72805c1f7056940262fc8b9ea00f03340638897113621d4802c895046a012c13e4fe9883e3fa2801cb7f08e22d52800c9d9134e1c227ffc09501320a027fec2ef05f209e27fdc88712693dde1bf8eed1eee03ea482c8cb119a21ec4828feb0549373655c8aad1b9a2b227fcc7dd16e932060a88c8105493fde5da87d717653fd65bb87d716f13fce3768b989fe30fb41ea8aee9fdf17a43744fed9036206418e8f469fd71be44694fe98196300c67a83549fcf107c0e584ce9fcb03cc5754fe3867210a47f0c0cd06a93f7e00d801700893f763c085910f0d3f6e4648901054a101c05481509fb31eac2f488189faf074c3744fd584121d5c490c9211c793f4e104870e914b0bd44524fd18fae305a7e7c315104119de33d867711313f361db8fb586723ed27e5c82b0eb22e2a279c7dd182d0c5e279851085a313e450589331426354437d85690ada1dd443b8875112e302c2138205062e0b422c5c4f919821bb43788877001e23744b681d30dd2162c2dc85729f93236c0e94fc787320f6c1bf8b0a9b7f11dc1de8dbe9f8b09a47ab4fc395a62a4c61b4fc194da29d458383db16a93efe37c89369f7b08e411a8c0c993f327c4154fbb8e3a1c6417082269f730c9c2664fb782120e427dac4271f6708141a94fb192ba254a7d7c32714d93eb646986490c9a3e7437a858b0b72051c7d5c57312ca225a7d4c9351322354420148c390fa230a7d3ccfd18063e964468a129f473c74243839d0476369c7ab4fa1864e0ebc2664f9f890e0dfa7cec6f30fce3e6e49b8f999416212a7cbc8b501a13e563ad873a9f27037c30c4f91863a20827c7c48b091230da7c6c0d110fa22ea7c5c33f1ee53e260a68c2e9f0f1bac3768b610fee2d8a7c2cb950d422e8a566cacd0036005c00c89709f070c9c5334f818a22003c4ad4f7f925a0df27bec339126d3dee48589bd1aa21e027b1cf63029d3de643d88ca9eef23044534f759e3a3dce49b8a0a9ee3074c44088de9edf00fc2e085311edb003c4b14f6b926e1bac5cb4f69965e)) (q (ReplayFast.packedGroup 6 0x11dc5378a27155e0ce44278a0d1416284c493891512662234202840321160a5c5758e83162a199c0a6814b11a619246a881f10ac213e458d8877117e1e443dd8b170dd618b458c80fb1f8e3882741c62d154317e4589458b826e04e40c381da8ad70b44817860505a217345908867161e11dc5378a270672213c5068a0b1426246c446908b15d617cc58a858b0ad62c2a2c5c339083e11dc48a8405029a051c201839b1b5638f41aa82f103d60afc7df456b87b638847628b1915422c5a168c5cd0ad60b445c7858b10d9236e1ed882e8b17296c551833911b62eb4352866720d228345058a110c76234c49989a1160a187c324864d07da05340a5858b1d05236e46d8a0b0c762c141f68339206240261f68e209f4718b45cf48dba012236a660c76119f1236e8168bd08c9f3f7c085839085a30ce4433864f11b60b4423b841f075e0c9c266894b1292251c48d8915193a0d5471e8fb5080a213c4268cdd02d607f40d186a50fca1f5c5458acb1fb6302a168c33916da2dc451b8abf14fe1a943338cc1141a282c50888d31266268431d861f0c9219342b0814d02960b442c58b7716e61eec3b3902b0f21330635283fb10963c8c31d87dd20522bca482c3db1c41236e19c8b8b17522a6c5298adb16f24254352866708ee107c5058cc1122a24cc5da84031aa2192414b8bc70ac21eec3c8464f8c86193c46d8a0d1416284c48a888d120a42645b6907514160ce48498fa3073241ba803c95f0a5d3e8e5068927213a283448d8fb5141e382c6d1892711f238bc19c900716823e8c1be8b750462320c80c509d95e61f745ba8761196220bc11883db1eae2d02849caf306723cb41ed906fa12620ba80cc62d16dd13de27b8530a00f2bcc1ed8a7f157e28dc41787450ece1d845b98b7504121bac7ec89f706ae1c2c27790068cef302c44e867711be3f32482c91b06722e2c54d8a5316f211dc20f83af1fce13341aa8e3d080a100c7da831b015207f4482901891b7190c19c909d11b61abc355906f08ee107c1d78327109a13343f287d71296252448d89151f6a0d5471e8405080602a40b581fd1901236e46d884ea13b2de423b8cfd1d8f17e45cd464f876a193c7638a13111a422c84dc63b16d93b1e1da88db19fa21343ee906f1fd22e045c387611d8d236e23b8f2d11b641d6355906f8bf22dba46dc84b0fa61f745ba87610e7a1cec12c85370c02277a327cb8b16f211dc7f4456b867218142f9856b1546296c5d686a50c9e2df423b841f075e213c5068a0b1426246c48a888d1c7a0d547da8403080a422c26681fd028e053418d8fbe8c9f236c50685cd0be615ac5d6864f160a0fb419c906e91b717342f9856b175a193c58283ed17a21a9446d884a8c9f41a45068927076a0ce4327848706fe03cc83a464f8c9e41be7108ec51786425c5dc506997a21a94816cf1d1096193c46d4d5d876a35747da88988ad718142e6886720d240b45068a0b1426246c446906f0ad6426623b8fa1883e3e822b5c60510ce282c506891b14262234837892706722dc457990991e5a2d041ce837d1f6a08cc3528a7f157e28dc5058933141a17c45b788d30c3e15aa84cc86707b620bc710876716ea2dcc84bc6eb11a541be48a83391536294c5bc8477083e0ebc26784cd06aa38f420284031f6a073c18d80a903fa3efe06888b511fe21d47df82a4a05b40b423b906f109d40b62e68867212a41a41fd8b7115e61a94425902d1e4542565d4894f16f1424623b884ea0d31734433909120d1424e3b0876716ea2a845b9509194262234845908f8be218d45b750898a4241fe2af87190ab616b483ec5d10bdd41a61da886720fa41a4796507d8672213c4268cdd0d4a1abc5458acb16e22ea420f908b20fa1f944a5889d123623346ae835501860542834c86708ee2dc451c8b790d4a212c3e987dd16ea3884416873d04b217d42fb8044a0633b145e18aa1177140b63ee902987b638845ba50098d5640227e4c339084e40b2741cec51771236e3ee8e211785193e1ea886716a51736741864f0b9a3f2458f8bd520520ebc1da88db18ba41a246dcbcf171a2b7c54f8a57163e283c7058a0b12660ce48188bc10e9e1f745ed85f91756199c49b8f9d0c92193446d86f70dea053402e8323001e20844b685e70ae5418638f8a690f2140c65c68adf153e295c58f8a111342282c499833918ba2eac33389370c3e19243268561029a052c168858b17922edc3dd87910eba40ae534871aa05317343278fc9171a2b7c54f8a5717aa2c7c50889a1141624cc506891b06723ed47f1902920d22eac333863b126e19243268561029a052c168858b17922edc3dd879114d21c6c43784c511b61d745e050298b9a31727e5c639171d3f26506888720be0edc31c8fca8b9b1734818902a9f5b17cc5d645cd8c9e283c7058a0d12360ce42f99031163e2f5452c8ae1175641fc2e68bc1179e3eb43a787dd0576109c102832305120d6440d80c10f5a22f45db4fad95be2a7c52b8bd5141e382c5058933122a21bc5e784c50e9e1f747ce89370c3e236c5e486eb0dee1bd43328669176e225c44f8ee510ea27143dc841d029a3fb4245840491b728444d08a0b1266283449b861f0c9a3eb437b86f5029a052c7e486e88b9b41fc58f886f179e40a45818a0b067224dc46d839d0b9a2d4246dca0b1266) (ReplayFast.packedGroup 6 0x2f4c193841f1026227667789491139204e591886716fe2f4c19383af083e0ce41aa80c10be62ebc45e8665107e23744a489471266187c3028ae7154e297c40948dd964622767e08ec490270ebc20f8e3d03fa07ec19c8355064e242c4ec864d0c92053427c871b204221f43a285e90b2222ec50b81d101a11fb644689a48b9b016c5eb85cd0f6f18e45c8477b8bd2166c40c4777814e03ea2e6c05b0b9a2f5a33bc2ed04fd173602d85f120910c5e2f98bae83e307c43bb42d187aa20ba137c7af1031016e2e682d100b609bc58886791bd627e464e8b1d15420c5a2b5c63b15d50c5e42587d30fba2c6466082f58c5a2c4a137c05b05a209bc820907284eb330c492426f80b617341689071163a11dc587848716160f541378deb13f2327442587dd1c422c62137c66b20e5016e16885cd0ad6016c820842b04de19dc35786ad0d561edc33c8deb13f23274426831704ea0ce44fc893108060bd403f889d120e23343bd47b784de19dc3559041136d19de2158339109e28345058a111236330c48a89a11fd237ac7778835080a416c83a867d0cf21e5444d8b8b11721ea45c2856703f640ca2b3c7670e3509be820842b067209bc42785670cf205a42f5cd0f1bd5159e1da81d306721fb48208a3b15061eda137c3b503a60ce43f6842b141a282c48d8cc3122a3fa40b48c7f1f6a37ac41a840508062e2c0fe867d0f32227c80e89072069016e418805b10d905a61da8d5280b7121c02d86a50d5605a47f885eb136e09d41378317951617e45434275959617e4563426f8d4a1aac18b8339085637ac4ff891b13f224c450084e51c16212433b826f04ea1ec419186db103d09d619c8deb13f224c4215848b019a1ab482c88c90d4a031c0a8840713fe246c7f48a0109ca159c0f888d284df0d6413a826f04121b6c41090988cef0ce42158fe90d4a31fc1aa8fb51fc607f406385668bd719e44d58eda82d310ac19c83b503a605a45418679019637ac14dcd0f06a9074e31d8ac282d30ce41da87ed0d4a10ac0b48deb13fe28044fc891b09ca24c47f48c7f06aa3ed4522416986720ed43f688490d5a19f433c86d7147635745c5405b890e10ac7ed8ff1207227e45018c9d1342212c83a805b0cd640a44fc8c9d10960ce44ff891b1fd2280c4d0890b126211dc244848b02d2187c7b088d30c9219dc84e84f90ef201747af905882d3212c48d84770912122c19c8b8b1b261f8c849405ba07227e464e884b205240e450189a120ea27e464e884b126227fc69f891b11f211dc2448487091610ac19c805b00b201741028fc903a605a4063862d11ba416444188a7191e23244ba889511de1ba40a8804b0bd6101c3ee832310260a6c123827a91bb1f8c18bcec7175105a6244848b171605a45c141d38912122c33c8edb171605a63f187dd20b2220c45b89630bf2420c5c0405ba072280c4d0907513f232744258339085627fc48d8fe9126238bc84a816903a6016c066835904120c5c84e9058862f25ec4aa88d3062e183a0e9c84b067210ac48d8fe908ee1224245867704120d6406388d3201e237482c81d30b7e1ba233bd09d0cee42620b4c84b06723fa423b848909162e2c6c987e320b22274480895511be3f3402d81690dd2204c4078ec5170a082473d50958cfe425283acac30cf241d284ec7e321333b145da50958cfa19e47c787e3171540e62158deb106a19e45c587a920633b145c24fdb890e10ac19c83b51fb627fc4fc891b193a2a441aa884b01962d0c5c58b8507aa1f747418b869fb70ce41da87ed091210ac6f588350cfa19e43358a3b15862a0c5c587990f623e3c44f87e3120e212c5068a0b1236245463f90391fb515ae168883110da41c42b5502f86461ec440d4fe9805200ac1ac4ef98be22b1a6aed0591f1e357419187b1123a382c40f4a45818607f42b3456b85a217342f9856b1fd240bc5228a0b19863b1477c4a4585a217cc522803f00762a2c2f8866b150e37ac4ff8fc79a7e1882522cfe910961f743f1884f0912122c6c985cd05a217cc2b5902f098a10ac19c8a4513fe27e4501891b1262242c4d090311f8e41d4849d059120225448498169191d424e37485e911a6192427c8572a0eb026c04b86e8a06319ac7e34a4587f637ac7778a450cfa19ac3d88a4315963e3a817cff107da121c8208af89fd3173416885f30ad62a6c5808ba907da19ac6f589f9193a3fa22b5c3b5205e336c818856b1416330c6f585f10c6a3b822b5c3b506721fb42b5884ea0df19ac6f5503187f620b41ea9031141a282c48d8cc318fe291477c906983f637ba818cf1d168e2d243358deb13fe246c63f81fb17e540be19c83b50fda2ea433590411bd6121c4fc8b4f193a0f542b5c56b109540b604d8f46a0532a6c3ee8e21152505a602c833902e205a41ac8fdb880e07f41524fc78912122c302842b067238845258ad320b2228c76289551dfa2ec410487a91f8e27fc4fc8e2f123624c473d870906b2017402d86f11fb53fa656d8a53109e122424583391c423b145df8bb51a4e1bac4518d2f1f8f10ac6f58eef106a19f43da88969d071d6c417456b9c423b147418a9b0ad53a0e66d87dd176115ae215833914a62b6c5df8bb51a4e27f482c87b30f6a2262168c5cd05a22c842b58b111d062a8635286ab15422c527dfc3b11fd13a0e4338b0f083e)))) (q (q (ReplayFast.packedGroup 6 0x42fe27d8544a17b060c23650bb882a0b5c20d50b9866e1d1c3758dc113fa08ec4d3843518fa3084396838106fa069475350b7884a3e0a64cc819193220aa85ac2f103d60a8a859c41508320c2477850b184461c6a857c435075e082485350ad8eaa1bb43eb8707215739cc7e6cced139d38163768fcd1c09073621c81cd09a942a61bf909308f6228a853ce2f12361c24852c82506a521464288ddb1ce5428e25784129f5716342874e2b9f9a1c1a616c2230f7e1ef41b28369031a01ca3bac933126e193432884f90eea1adc2c88faa921f080c61647b588761ed441a46078de20cec49b43298f521bac3a387dd0652212c303872b1c56368c4e8861d8dae2062303c7dd0652212c3a386eb0f52171c48789d1139e38bc6618707106613bc303895f0c3a14ba303c59912aa181c287509d879e0e3a6dec03f2139243e3ee83291096171c01f884d214606a43a386eb0f523f2440c888312c6243c3838c4d14021b5c419490f8b8e13bc355852e86531f743a386eb0f5228345058a0f1c5e368c6618e0b18f61c1c64a8d051b7a20cc41a8fc910360b2c0f1859905d605ec44c889f121e239c1948c130419427644c909ca1471f743a387a905ee0bb468289b3103542861ef88aca13f06d4088509d8b8e42560d48c0aa1270dfc17b8380a107030c19e835498ef3d0c63b4c358de630d283ac757105541ce00c801b0085416e35b8d269fab0edc7ea5053806200d430c4f8f8d6e212a79acf351f1d316662c8354a097079415f82a4a0931d4c58b504783d2083a81cc7a9104540d637a88d2a0671ea440c502b8c120d52814c6730cea3e3a810c9f912161922484c90914093fee18f84cc9fe31bb44694fe98eaa38161048e049fc7212c6c987dd17793f6e2018ffb10553f3662688d09f93026c04c88209f8b12247e0c7e5109933263e28cc89f7b3ffc1048ace9f6b38bc3844f618dda27627afc8a31e8f22440254efd8de624da619cc33112d3b1e28687ab1fa5367e3cb87069aa70edc1d78b7a92eb0eec82a416984d613320a1c169167a25d40a148dd9522193c44b867d0f5e20ca327c67f085e20da0a1c143106221b40b48b3711ba2cf43278b08952310b4503c7b11069193e327884f141a283c71789271b46382c6cf8a911d8e2c9477e8b33047636f46a98a069dfb0cfc710839907da354c1bf8aed046203cc6418b2c9d8f2a44327884f141a249c6cf8a0f1c16368c71783d51c422ccc5038dbd9a0a1ea46de8c7a9523193c4278a0d124e1d143a78b3315220e641f683d51aa62bb45928231067e0dfc39f80f30a7a2cb26cfc7d30fba2ccc3b0873d0462354c7104d5d8c5a2caa6a9c39907aa412a327cab314e628ac237848b090e2c941ea8a910c9e212c5058a0f1986382c8178d530cfe3fb43d48a069aa73b14721464f956a28b43e987dd16661d8439e873b04b2096c29b853b0c9e0112548c755140f3b14598414382d22cf459d88dd10ce2cdc0a189758d4a1aac59785f91659050e5848b2912ea2ca41cc8477064e213c509888d141e382c5058915141a368c7178ab314e628ac7108ec51dfa2ccc59887dd134a281c3758fd91a0a39cc410826b0f5a40ec277814303961344211889710ea0d1c46941438bce08e47a38fbd0846050c1a38404948b1d6c38d497588ee213c509888d16120c9c26981cb099a108421189b7141e382c50688f9156629cc5158975148a2cac548874f1666388454a833f1b5608c46418aa18c5a2cb2522c327156629cc5158a45152320842f48f471132224c025827f046e08e454a8e21166529161938ab314e628ac3a7875516662cc471085cd152a1e5419f8dab103e08dc7a34975956629cc5158b090fca1f8c4ba8c0b205a2cc444c87550f56208a4dbc3bb03a2134a46ec1691672237431c8b2a935708ec7ab49a58dee08d439649758fa61f5c3ee8b351666237e3dd875d20561e3a46ec16920a51aa623b904e8b9b1d74689416980b62c8c2e6842b0d522f5c0b4839917a623745dd87a9106a27fc7178dc11c422f1246ecb230d522f5c0b488bd87323b120b4cb2302d22eec45e8a9082d305a445eccaf140a37ac79e86790be62e420b4cb230d522f5c215833918fe23745c8867902d237ac58389ff140a249c4468ec507da0f6c45e8b7e91bb31fc0fd8b230d52204c5eb48bd96aa23742388fc4863722640e5831b181522764d086e890271d9c5f946a988560edc7ea863917762e443548deb13fe246c4438c7f03f6411a354c639172217cc79e45cd80b62c8c5738aa714be2f642e6886716fe2f4c20f83af064e204c44e8bbb041229f43aa891d19de382c47d8949050209e453a8a6d09aa3f04266804905ee2d5458381c3039e1b7c6cf882317421eac3d688990d5122764098b2310ce2dfc5e98327075e107c44e8cef12921b7426a489d90262c8c4338b7f17a60c9c1d7841f067223744a5892720e22e44316816917422c1c3b38ec507b62d542388a671eae2f141188c8890272c8c4338b7f17a60c9c1d7841f15ce297c4098bbb041229f43aa891d19de382c47d8949050229b426a81cf0dce208c02587ab0f5a225444d48139646219c5bf8bd3064e107c44e881317222c8c4338b7f17a60c9c1d7841f067205a4583862d11ba2e844a58ec5124e0f6c5aa847106fa299c1188c831789204e591886716fe) (q (ReplayFast.packedGroup 6 0x10d426650d9856e106286ac337073611ec07c837ea03f081480f4fe188663f826adc39b08e2356a049c30b01261ff415b50538fae21326f9c1af022d35960088015002618d44f185f121c934e63048a39146211f486a4609802a004c008860914b234e488b406b80ce01ac6f990529a73182452c8d651a7229826dec62d148134e66de8d3914913b7e3b090de9b7b1d9c86c4d39802a004c008802321b20ca48704a1f853620d2304cedf006200cc3048a2d088a0daa3bac25d0e85182676f8a311aca298400a8013002234e44c4860914921dd44ed80350066287c526875d0e39287e1d08a511056279c6108c9d13de31544f48cc3066e287c01a801500260094008803304760df4246871f0f2a20cc41a8023087a10ec3ee8c9910961ccc2ca8dbc94a300d401987450e391dd619b8015002600444c48609149200d400a8013002200cc38f871d0f761d140118a5122061d74526460987f618243ba893904121d5c1d08337098a20ac4f489ef19da33bc47d835706a605dc220805d058e0b3c14090eb1fa61bbc88dc9531122012c065850e8eeb0044009801504121d5c1d08337143e2864012882b13d2279c6778933193a30841ab8353034e1dd487586f10dde21d405480c7014e278484985f3114625c4352884b0b8a194a3bac177098a287c01282cf088224f444f87ab14a91826104875707420cdc50f8025105627a44f38ced198633bc64e8c210f6a0d4c21e8775112e18240d3c48f06fe069c42747758f663f4c2cc88328c130e8410483370eae20ac4f48cef06a610f41ab83fb118e18243ba91198152053a3bac3a1105627a466187b5004a0cdc6778353087a287c41980150026004431c89e10eea17cc4b846098742082419b8757105627a4677860906ad34e669c8e792231281e21d8a06a217123c077837e9cf300540098011221639e288ccd3914620e8400a80130022008c6048a49006a00cc3b5871c9a730054009801113b634e4788510f8d4a213c326846f1d4704f420a493b910224ea69cca3107420054009801100463a8c69c882a9d470fa4018802f026e279c6108edf089628c41d0833700ce0044076837f08de10540da8ea3022d3b7e5188d65146a3b7c88c911b144a0054009801113aa276c31c801300220054887899707422984243833f006200bc4f0805b07d244741bf80ed026d44765308927141a41c478e511b802a004c008863f13a944660088013002a3b7c88bc86713b5443634088328c13005400980110cca182482989e09dbf35945308a351462121c00a801300223b7c4cb904112e2442c6f589f9193a33f42fc89e2a217005400980110cf217cc4f0510593aa0f7c788c63f132535966b2885b1e2143de2e2901d89e215c2788c0110026005443189db1aca28c4033886513aa443476f8023132e34e441589e9198644144b98f111e7e39e46f684149e2335940088013002a218c4ed8a3110ca275488680231dbe265c69c882b13d2330c8828973006200bc360865f14823c4420a863709c6137c87b4d659aca28c40098011002a3b7c4cb886513aa008c8868d39105627a44f38cc319de2454610901d10bd441600a8013002218e46f589e10be639e280ec0150026004443189db066e287c0178025006611bc24f84d909b60df41bf8a35046210ac6f5864f0516101433e866b1312067c80e4d659aca3b7c516443f910224ec21f4edf806200cc1b484df06d53596518801500260044882886513aa023c01a806b00660e8488589e310c6276c01185ef1aca20ac4f48cc30bf239e460488331dbe29226b2c035005e1d143a68d65149934e63a2803500661d4c69c510b802a004c008886513aa186c00a801300223af2702c7551c09442631c8a3ca20b28c4885830b0ffe200c8849104a22b27644f351059462442c3ff8a51002a00440098803131e008c18784a706162924432910513a9334611d83ab19a22a62885ca3100d2004c04988010ffa0adc8859109802a004c0089109131d444e24f91118896104a887c0310066116c1b5510d87320e843688a2ca213294400a80130022008c034803500d600cc431886510b21f3c4ea91090e421d34881876b1451442e885886514b1442e04987fd14a20054009801100462924400898f00d228c415b826510b24412884c0150026004488451058fa600540098011220a442619f833712e628b4883c445082544163cb87470de600bc01988d313b2440c4e889e71452206c5ff831507320a2a881c7d50de632da880c305066543fe237869f10bd3f9e23a8fe69a2b1f8c68a411d823a133a87ec4d302e6133287dc7e30d5a212a87cc7d310a543de0988a249ddb0c7c776881aa1eb093c2508394a1e71234776884ca1e30ac43c7411d838603b4018802f023a04cc51250ef88fa0df2876c60d06ad43ae3ab82091b17362c41550e980ce00c4017813b026e041c0ed50e78dde1bc443a50e58c7628f2812c031005e409286fd0df0045438e1938a74a1c31d8452650df8652263a86ec2090eaa0c9c853894b0999436e09d8137035e076a86cc035005e01ac86bc55b20fa157a86ac86114c1434e286850b185d43460db84b8a19f06cc0ed4e0184163802866c7bf0f7a01ca865c3e7219303841b350c78a0617442a250c58a5614b460650c388c2118c03950c1925a209a85ec2df2179) (ReplayFast.packedGroup 6 0x28248544cab802201140218cab072e0e4c4c4846f079a0c9c4db8992a24f0e641df836701ba264a52cc86314b13c460088c3113aa008c3dd898d12de306c3ca8011074e2fe44f48ced0fa6118c3a98045008e1d0c4c78c7b03f60dac06e8f10a24300441d38bf913de382c3a981670086010401b89451932206c7398325131240b4077899307c6037409b4c3190c230c288fc36706d60f941144c31802201144b78c1b08c6008c3e087c30f761e54044804114b20cd488f8365186208a288fc01108c6011c020808b07ca08a41b580e30a4a17bc2ab511d8c5a2782618c76d052529664e38a5910ce275252cc011131a0114021875314b230c44ee83c9072530c6008898d0ea6011402389e913ce33b464e8c3112e6305c3e987dd0e86263a618c46318620f74114836b030234e626c8cd498630044231898d008a01041b388ad030207ec1148cd518f6136c4c7876505252966415863907323d0c4f04a41802202247788c31109928960f582448d7b1af42408852943710d441e490f8a1a142c487402598f6286c012406b84723ff4396402f840e00960ff8c2e802b0f4424c8e768027080c19d8356802300540098011005e44b40178025002a004c008863b0c5a28944f183db1a7100be00a80130022278400a8013002217c475e8a4100d600bc52c45eb8bd631fa035c0150026004475e806b14b100be0128635144a0f6c01750f18ff643c2884c1b5022543a63598d92a19f1d54857493f8862082c1ad4497927e125a190c321040e09e2827c82d0abd409620f833913f93ece08783969ef310f4064835a9cf30ca40114ded84be0c3c8904dbd8fce2132033c5e50ab100c618a84cc805f019c018802f21b53596359884e80d7219c0354d39a04a0092530c6f50dee21ea52ac5e10f1929463fe86c510bd06760cd819d109d0c0e1818334949b0f4c0848d0294930c3412f4a39864e10d47464a31899a20d4516ccc3129128a619e89368da31f5440d409385ee024a31ec1ed03c60d4a049c2eb099901a61a189368067029c61740258022004c00a8025145a28c4034833f12e600cc4ed8e79012500ce01880330c1311441b54093802200540098093004a28b43048a39006200cc51489ff140a221c446863d14b20da41b583e507ce10743684a29804a28b40188033106e10741b54069804a28b43048a39146200c400a8013002200cc034847112e60dac22889db1cf237b40128a2d002200540098609147200c4019836b083a0da404989ff140a221c446863d14b20f941f386d19312264c536832714a901a60348093804a28b41cc86d080d300945168609147200c400a8013002200cc0348927125a252c4f980930c7b00c40198025145a0da400a8013002220ac5248a2907c63c42034ca31002a004c008837f00d2252c4438a4d13aa00945168031002a004c008803306d218f451283e3131220ac524c75714a2292231eca31002a004c00880f30c7a449c4f14a4d94620df4118837f004a28b4018801500260044019836907ca0f9c4c48993047603cc5268c8313c504763378836812729641b4836b07ce1074827899280d328c41bf8025145a182451c803100660dac20e811c804b182451c8a3100d2298423e8d39004a284c4468092804b28c40128a410c1228e4034897f14c134e60128a4100d229843048a391462249c506897e812728c46b28a25066e182451c839b00ce00c4017837f01da024c0994a3d88623eca51ac43106a6286616284cc92e3447445340938386076c0d881ad143101a60088015002601a44f080251482024c31989d4812721840354069804a36f201ac6791bd500963048d65144a024c083808d147228c41cd834b00d2019c01a8031005e00540098011006604cc0e190cf036206b43158527004a298442f87d312e2356c50c8973083610547bc82b70f1611b44f787f70e3e34e462a898f14922f8c6844971812635945128107005e00c409981b100ce1824867802514c2217c2f88a3d0022005400985f912e2199c0d6808d147228c41cd834b129625244438cc31ef228d46f589db10c244b27bcc06900ce005400980110836105415b846d0fee21840119109131d28663048a3914620e6c00a80130022133c6ad841d223d00963048d65144a024c08385f1147a004400a8013005e00c409985f912e2199c0e1819514620cdc51c839b1432009423e86a51a8228345058a131236249c4698933111a3f841bf837d03de19243268d5b09f202b47bc814e8127004400980150c1228e4518809314c211f403381db1aca289419b839b006200bc09980ed06fe249c506884f0d4a17e44b840939aca2894304806703b643a4049512d8c722752895c2b1083544265ff89d4a1d300c401786250265024e04990e90be24422892c8e5041d43a64308a588127182403381db069601a400a80130022276c23680930c1235945128031005e0054009801121d204cc076912513aa44a631c91278be22782892c609147210d46b28a2514620cdc1cd8015002600441f7898906fe249c4a58fb90045024e3048a39146201a400a8013002211bc23889730826024c42f51239292330c6aa4f7f904e08ec7bf5121860e1e3a88fc41512e544764778244a22f0c442604c438562310a872c43508fa0cdc1cd8a0d1426246c493888d06a60df4870c26921bf))) (q (q (ReplayFast.packedGroup 6 0x20404286331599287650e8477157a2224237836f1b322b1431691a8959b2b242fc8acca35708bc0fc51a9a3522b2270ecd810c7637326ccc5f11b312b365668dc38d4a212a6ccc889010217cc2fb85f51b3225bc20d81f7071e0e5c1ed8112994317cc5664a1d943a2b543758ca115c246ac56486ab10a628345098e2f1b462234395852715922b5437580a3013a18b45628add1b86155c3b6850715621c2c1938209136e38728d5cca115c222241b7861b235337342f891a8943b222450e8ab11b2a2b84650cca11b3b20ac3198d9c943b21345078e0b143a2b948dd91aaa36f1e7c3768d710e1210740fd83649beb07cc1144a1d909a283444391a715c2284c4468a0f1c1637d40418081010a287455e91b7083a114482683af1f722b728dbc8450f2a46ae7398adca34f0ef483a4a1d9112211c133814312270f3c71048899572469c55883a3143a261456a891315c241d44f38c9d111129963d68896930b11f4375874b04763994396491395ba287455c847d1226251c64e88530d5636dc5644913a34e2ac41938a1d236e261455c83a308fa133420e88450f2a244a50ed1a71562384c56a8add0eaa46dc55c91a715620e8c8d58a0d110e41d45708a13111a283c705898508fa299450e8add064e1f948c289b721fa134c2668e37155a072c816843123362ad28dec7610e7946ae55c8081010602148d691ab159946de57291b723771ea456e51b98fae244a8dbc0810106021455c8ae523662b348d38ab1074611f456e875523560c9c5058a0f1426330c705888d106638dc37284d29227244c73951ab92fe46aa8dac23b1ce946ce33583c5235946c6050809d052a07cc14951af852a0a4c0f9822ca35b1a946a0488991122ae28d5c5f9159137f66fe8ac4a34f1314423886f234e46ac55683ef19be01828d5d1a7235318ec56251a78eda20bc1f78aad0c6a37f28d2c6450efd468e21a833706a9468633a86731131467e3418836a33b141c3074061813e0274030813b027202d4075519b87ce388263bc31f18ed46663d883251035465e0768ccea32b13048c9c1f708354646065835aa31f0f4473b518d843a0daa8c5c425106916f62de85cb103146260fd8c7a97f71d7c5fd4e1f864e13526cec3a71b3a0efc70f8ac8a30f0da405a8e54a30b1e544088845083a13328c1c6e509a937de3cf8708985730ac6fb51818f5245dc383517f9b461caa8beca2d099d45ee33c8dfaa2f3273c6618dfaa2ef31345008832a2eb3dcc6b251739d7209728b8c48d0fca214a18ec48d0fca0c7411b82fc869321f41a4516f827604e405a8116a2db1c2c4128356a2d7157485f855ea2d31514280878ca2cf1d7c3e8516588a2104a8b1c7970efd458659f8b6b1c4e2d8a83dc39314920e4253ac471067e29d483d8402a2bf0acc3c8515786d20d940c69156a2bb0d948adc44d089e01ca8acc36906ca1c6c38e818d0b62455e1718072a2ab220c4e551538ffe217a8a8c2ed1f81329e3b18ca6a29f20cc41b87af085e225a8a6c3e507ce013a8a5c8d91421452630085ff13b9451e2d9819100e53d8e3298649034205bc7b151459c5e246c852870a8f0f0a7c3c3514384a21cf28a0cab90032005c00d89dc833b213466e819d05de302a89fcb7d16d2392c5a9513d805a00ac387513b8e7a1cec29b8259008d44e6034834110f5359e38090a498b72fe462d8d66a26f036c0718160a26b02f478a4993955a006400d8017132544ce19b839b06f944c61c783930376044a863c55f218e156a897c0b901d1449e3ea8b34a24326ac1be837f047603cc57e510596122ccc5928b3716523e0c59349ab972e26ac5ad4c77864a30da008c01118ed430e00890c2a0e700448394cc980223322866c011219930b60088c2c9fbf00447ef4f4b80223d2a044c01101113c5e0088f16810f004404340438022010a045c011011501160088044808f00440234aa580222a92144c01105113a160088e849cab004472a445d80221172622c011188901ce0088072987f004461f4c1b8022306a620c011188142e60c88185082d42561ce90b89e231acc4254e618b46160216ec2dd066932ae3e9874298631ea463d4395802201140218cab07260044655886310ce116c04380891862130c1ca884513aa0d9c3098e609d2f0b5415a43959956116c1b280111956218c4e3886713aa116c044896f14b20b841b38395131a088c6648333030e13aa618c0111956218c4e3886713aa116c4b788ad06ce3a5c4228a59216606046648c309d2f0044043896f031e3a5c0b0841905aa0a247304e978d12398631c89e09957219c8824c31872a2632520c18502c125ce1d083371cc220aa4a2c5bd21290e5601189a30fae1e5401b896b128a1bf437687530f9230c46c9884d03520e544158c9913d227bc6798ced137e382c38487070efe31b440d81e509e20bcc03f8c0b120e21dc63a8347126d0e5600889a30fae2134237804500860e641ca89dd090e11f44b989df08962902618c0110ea6011c0208a0d141e38bc70587071d2e206252cc0110f76263461889d512de306c23180230f861e5452c89df224e2fe400889f3111a279c61089ef1c1627a467687bb131a008c61889d50ea625bc60d81670f861e5401b896b128a29644ef8cab13ba3c4464c881b1ce63f642f3831f064a225c44f912111ce) (ReplayFast.packedGroup 6 0x42b603080190036005c4ed509f8ab615742d48524a12b1e543c68f0aa0af06ec63249fd972a2dbc5cd8b13086a1ea41d789fca09b013414a5025809a0a4a805c30f01013f7e5a18fc38c762bba7d5c63b15ed020603080809ea701843658f530032005c8a0804500860e5a7b7cedb10653cce3d490949e4b1d3c8814ec784ce382274bc7972159016e1a5805a9c031dc47924c4b873e312a403c7a31c012016030818100e51a664028091100d1a5634a806f0d31399e41291389c2b099c0a14e13875e4372704c847028536ee3d48e8c805f00ac017490f8056243a668c75119a136de01f90c480b7211c02d4db1876e43aa647c097191d360e5258fc299ef1bb48b14ce3875e409251ec3af147930ae3aa8ec695d313d47b74ae58bc23cca570c6f31b052b763a59056928b026c4a24ad58fee1d0a568c3d121e90b0e2788faa83e30b0c0f84ac9860e402a562c1f51d2d2ae605d909e9563156c2e8855e955b018400c80170036263a50ec0610032005c00d89de923f338c04f488981764422051c415072e06d47048112813f018400b801b00322a9204ecb1f04a62f02042c06119ed020600c8fde80c73e8c5c7406180c62b44030876714390186030806315a202045708e1523ae36c45624083864e33bc4a48a6c80c30184570808180c630ac5684061957222240318ad100c22b9456e8e15158a028c04e862d0c7615745648aad0a4e14f47628ad507de21845588ae90e9e08ec23e8e131ccd018644480850106020404f904d00c62b4403084350f2a475438d8719158a07ec28386790c7636ec55c839b066e371c48b891f184232a431c8ae10c1e03046db4dbb80c21e548ea8ac50c762ab46dd91d780c62b44560c3db1d8922260318ad111122b8470a8ac51582475c1f68db0a3af222457080631d8a2b428eac0631a262b428e9c3c9094a0e3a8e8c4871ead027e0318ad11112027c57051cf87ce3b128ddc367071e107423784cc9c67007410e8e549c3b10d46e3c39b1b8d37363358ccc9b7314142c04db38d56364a6cac4af071d25be08483cd0725039600e80e480cb39548c3801d20f501860328ac51b76018c5688061013f019404f821d1b2a25bc5644d9580ca38ca04fcac5013e36546d983689b2b018c568835f1d89027e5628db306c90186032808301020214826809f0732365456083b100c136560328ac50cf220cc50e8399010a020c040904d00ca2b146ca8ab9073e01860308aac9b2b02140418081209a0dbc6ca8ab1076a46ea6cac86515d22b741b789f9193a365456a87dd1c39027e4448ae1010a020c040904d00ca2b1433c863b0c5a2ab45648061013e0fb44ff8a1b1581027e30d8927123622245708085010602048268065013e02745568dcd066e01841f783ed15622b0421a8355018204cc0768381047636e26dbcaad013e0274316813302762b246e680ed07de36dc1c08ab104762b528e6c42b143d472e21290e2a37718b46e651778ed2375a867c6ad1a4d38b607083e306d1377e21a8dde9be310ac41a4dd787de20ba658c47d2265328616582c704f101960328df115c12ad63ae873c814308c465840659c5a018e0418081010a02845748ab5155a28748dd886110ca2b9456e8ac100c6375c826806513fe433c50e8ab5155a2b661f78d1a80cb02140418081156a2ab450e80631bae41340508ae910ca2b044308ae523763282031ca1d156a2ab48e583e7105e018c3b68ab080c728740508ae910c22b945628679237645dc50e91cb01422ba44308ae5158a19e48dd8063139e330c4194063943a0284574886515822b744308ab5155a0f9c4178745013e027409c86fd00c601943e891bb0146021473987d30ec22b5437587d50e0e2b6428385570c4e45a28e5c0a115d228744308ae5158a19e456e8865158246ec55a8aad01060204042904d00c2286c1f789ff219f433c55851bb943a0284574886123762b928e4ca2d21c5471e0fa82289277114442244439276110a8e2c2b30f1d470e070836aa38310d485789ff10693666125838e9b1300740754d7f88e235fa6bdc3e301c23c0255ac0a115d2362455a8c4d14022b9456e87a91af532866508a1a9af720cc650c0830102021433c866b19422b1255acab515b932663b6855e986310945334ab59af62b543a391c115ca1ea461886eb0e0e36644388c990a0e07ec08c80a3013a17c42af882d0eda2ac41048ab50bfa39526ccc0a115d221946cc51c181422ba46c4c63f1b1146fe00e81f31ca925be2fe85fb12dd46c619b8380a35324cc32451558cf24602714c6f103c61c226fed1550fe936762528d469b3318fc5704d7b8c7e2b846db8c998c6a2b225fec5e70fc63262050c0a11439222631c86331bf902860508ac117fa222456a4c8b9b4a214a5fec0a1158236dc7108ac907da38a2444c88910ce2b92444c32915b9028644480a1143a2ff431a8aad07b638847098ad497fb0dbc8d44a1d95c2322c56486390be22b12050c889143a02845648c8b111228745fe8d9515621d5456e4bfd943a2b543a38adc81431d1437e806301422ff45708d9915aa1d2c55883d91af646c41164d9997fa36dc5704bfd8e8a1d5c3a48ab117fa2b52050c7450142027455e8ae10eae1d245588ad50796353a55ec7451a49287650e8ae11b3a279c64e8abc959b1bac3964abd8106)) (q (ReplayFast.packedGroup 6 0x22ae2f88b9b0ea60fcc9398b9f22262dbc93689ef1c16221c2f98b93150e28fc2fb92150826106c20e845508a604f40398f3f02c20a2442f81950fa6206440d8325063e40b428e81cf0cda22ac90dc0c10c3148562f88b9b0ea60fcc9398b9f22262dbc93689f3111a279c61089ef1c1627a44998cef19da499c2fb85f513c62b1c5438a3f08de12bc25984b1168a00642db921b083a11542288453099e13340398b2d064e0c942c4833706aa0dfc0b881992429486e25885f10bee17d44f184b3003216dc2578b4517361d4c8898b6f0dfa499c2f98b93158e2a1c51f92650832211409e81611cd221640b38c6f0ac2194432986690dae1a9c71b921b104549ce1f9926d13d2330c67685f10bee17cc5cd87530f5220d4419841d0cca106420981b702c2060424f8b6f182a2cb41b581fb0e1e141c30c4f158f2a3aca1f9d26d13d2330c2f885f70bea278c2f98b9305662e641f98b9f0f3e3aca1f9c5f10bee17d44f182b317320a5c93689e9137e2e6c63685f10bee17d44f182b317321bb493689e713b249cc5d081f713d233b441487d307e62c4c78a8b45066e49d45964f15895e365442f839707ae3c5293ac5f1162617dc2fa89e303ea20a4228836507c6342a1f9c5f10bee17d44f182b3173207dc0fa82ad04ce49d4257840b093e2d1419b8b2d06ca0fcc1b552758fa6217c5cd87d51fd22e5c596926919aa06e404f5273a4da279c64e92730be217dc2fa89e305662e643eb8b9aa4e7211c838884aa4db499c2f8926d172a2fe45cd52718dda35c43cf8c66a4db49b43a285f10bea499c2fb89e30a421c7410b8b1315322e6a937c5f124de2e5c3a285f70bea278c0f9824d16261d5c5f98b94a4df1d142f885f70bea278c3a8874916262e5410b8bf2a4db499c41552699002217c2ee8742a4cf17c49348b450742499c5965269873217c42fb85f513c649a459683b707662c4c5b7824b24d712641c75269873217c42fb85f513c649a41c9838f226212640708b6f24be0ef45895269873207cc12588ad16260ef45b7526787320e9c1d68b6f15ee11148644a19859628628aec16100e606dc22982a70825451e8a38b170ea22ec28a3c7490eae2c62030c061228d4536030914ca2af01848ab515980c24572866c06122b1430e03090c2999301846644f4b80c24332616c06118593a160308f4a8033018400c401780c2005a00dc0610035396e0308e5a851301841444e6380c2398a638c0611d091176030845c988b01846224c6580c231c2027c061009d31060308c6480e701840394c3f80c230fa60dc061183510fe0308c40859f0b3c21f52658832104c520c1b7148130963a8823b184a20aa3a0c53b0e81498e0308081002e006c00c80470e81498637587490e0d497e2fa85f724bb0da410a8042a4b70624864525987662ffa92bc3390766495688a8bfe80230f3407080109bef1bb46fb525385be08b2928c2e106d53246030801b1921493e03082890f9d4936030822321621c742d89156a4972f4c23e8b78a49320941c041118bfa04428adc06122b5004603090c906d20044923c2df032211aa922ca2d231525c660b87dd1f8a3c742e58487067e3d5c0d38970a48703741ef8366a48319e471c523f8ec2155291ec06118361e3a91dc06108aa114c2068073188a15ec331503780c2006c81b505780c20e4c39f90570e7948e674488189deb12c4209830b10bd33c60df8ef489930e7411d874b0dd6082438589a7136231f461088fd195e2b34398837d070201ac13c835306ae17240d282c7099205dc4518cf0a46f0c3c12e4e67864e26dc58283e70eaa133420e90fd15c62a8c52d86eb04760d940fd827911ee23d46768c7d184231ec385873106fa1eac3d684ef1cce226a91ac8531b4a2b32645c7dd19163412919c47d10a5362e3a98d8aa4631e443c6830b056948be45b88bea45b0c2415a45018bae14042c0522b8eca3222086c10d072d48a600f8112a44f200c42f51df836a477a912c7991669488e3378832a443055c20c521f8c7e2bb290ec3ad1649486e192921491d723ac4705219847608fc1065217886e0c942665215912e226c45188e514123bb288cc6510c92068c88c521387de3c02908c487067e0e12907c0ff010d48366e98832a41720cc07e8d40a4130ca459b520782d6298a902c1cb2059480e14b8780a403381c07e918aa3ff09341484855926e282c42a51fd9ba638e2457c6791c7228042728c6d18d227e44858e0b13fe38bc501879f0dda46046b687091032206c28581e5057e179c174902d181624044a8887718ea15c40a680c50c3e10bc36f88aea3f703f484851f98fce26128fbc3d5071d47d6593833f164947ce5508b2a9aeb0e6c6ba51f196ea2de45b98b6d0dd647be33c87a923db34bc41951eb96ca2d7c5868b6115762cfc53d8f32a3d32d7c1048b0c9e0b3c1458551e787360ebc585510596522c9c2129104a3cb01b434e51e396ca1ea45af51e18c762bb28efc0bb02bd47761d2847120a1476e84d8af2a0e7018400b9072a3b3475c5c34e358dd638d28ebc63b15f9449e59b91271665475608180eb0275152e2a4854b0b69173e2e785a10bdd458e0e18ed4a273405c6e451098c762c12881c24f071d43d60ed81dd030e013409b50eb87b2106c0fb825ea1bb12a42598b7d083e2da2862cccb14f9) (ReplayFast.packedGroup 6 0x18445ca85f3172617dc2fa89e3084e218c5d04427965a0ce45cd875303c22b1c543882b1d8e016c4f489e7126e327461086eb12e22e5c5a2824d1a8e11bc65a42b986ba17c43088b9517361d4c1f98b5b0bee17d44f182b91742109c59683390766107c8898fdb052e07e2213c5f107e62d6c15c8ba106ba18445ca8b9b0ea61fd441589e7193a41c484842b986ba17c43088b9517360fcc5ad85f70bea109c59682b90feb17c492b42b98be217d42fb83f316b618445ca8b9b06ba109c596875313c620ac4f489e713e62454610888d057236fc20e892106d23cd42388b4504961fd279ac231099a3d5c1938b4504962c4a490c5f10bea17dc1f98b5b0c222e545cd8427165a20a44904dbf87e617c45cd835d0bea17dc5ad8611172a109c596882917fb0dac490c0e11a150ae62f88b5b0bee17d44f185f303f2248420e8ca106d6184c42282d918360ae4048808d1e720c24367885e924317c42fb85f513c607e414b89210806133419f8327168a2c4c1e5836901c244c2490c46f08e22d141c783cb0feb0f345898faf15ed109e3a989e306720ecc20f8f6b1faa20ac58989e9126e1bac3768b971eca0ff63b2873c86bb17c43088b9517360fcc5ad81fb06ba2cb41fe8b6f0766356467789e917f10ff61ae85f107e62d6c2fb85f513c60ff4144821310c6050a1fec5f106ba2cb40fd8611172a2e6c3a985f317260fcc5ad8ac7150e28fc3fa8921108a1e544318f5917422ff441589e913ce33bc4998c9d1c7a187c65a842707fa3cd2490cb2d03f62e543a9841d124127264f4882a8feb17c41ae8b2d0bee17d44f181f303f618445ca8b9b0ea617cc5c98399076e0e845898b451a8e135c2528ba108de21143ca8cb5141a38bc63d8b970eca415a1aec1fb0be217dc2fa89e30be6086410a828916260d745b7886308b62e844228f590fea0e641e090c915ed1fd63ca85f10c222e545cd875307e62d6c4158d8b13ce1bb464e8b991e3a306c5a283c91e850d762f885f70bea278c10a8b1304320a240f981fb0c222e545cd875307e62d6c2f98b93158e2a1c51f8605077a36fc5fc832703f627a44f789f319da382c47d888d06ba21143ca87091ce6208c3878c7b0dde1bb47fe85bf0b261fd4287895913910d76193841d06ba0d8c87191bb168936fe1de83270ea611dc4158dbf13d227bc4f389f30d721adc6768e0b193a22347e2884d099a43f445191850842225c41185930e1d3dae19c8fd510562c4c4f4824d1ed549b610c846106d5495e1cc83bf24ab0da40708af68c2317c41f98b5b0bee17d44f18611043a2cb410b81fb16262e6c3ac83b700b620ac5d089e919de35644318b6e97eb1bcc92a46118be217cc5c983f316b62b1c5438a3f12022cb419c926d0c221e545cd8bf50f762e6493b8b970faa1bcc92b89d911a62dbc4e689911382218c40c87811eb21b846a852778be249b43088b9b0f8e24041f98b5b0bee17d44f1927703f208c4126825916263d6c5a28a991d8e279c5d08c2110c63d5c2388b6ea4ef07dc93b82b88c232114308871ea4ef3ce455a526d908249da92bc6f324ad3f6e23b8fdaa2270ecc118847700b620ac12589e7168a30848994901a22611842318900a2270dac65086131992211278ac419036e0582650c0e306d50fce2f8926d13d2330c2f98b9319422e7c78a83f29157104c20c84b302c10fce2f985f70be217d44f1926d13d2330c1f98b95173622ac6508b9f222649de290871ea4cf11242238072a2272e4c0fd81f303ea085c10e8b13165a1d647498b6f093e104c20d841d089205844b981b5072e2d12749c66b1aa9328645585f117360fcc5ca926d13e622344f78e0b13d233bc93385f70bea278c2f98e9322262dbc65081fb03e6085c10d821d16260a245968759064e49dc422841d08aa13345368dc708de2bdc5a2841b072e04140b052778f2a1eec389881b17321f4c3ea873d172d32862f88e9322262dbc5fa926f0f2a1eec6648ca1173211543e987d50832104c5cb81b7096249d63ae891ea4df1c7c2918611242b211479dc45508a601ca749c5f10bee17d44f182b303ea0a9c0fb8b990512240422a88450f2a218c5b78bf519421f4c3ea8ab5172d32862f8881b064e2c4c3b58bf2915717c45cd926d13ce32745d088ab173241c46c94c718ad230da480c07319923cea455c5f1174217cc5c98b9b07e62e5493689e7193a27bc47d89e91986499c2fb85f513c62b1c5438a3f056622ac237884d19ba213c3e987dd0fca1ae4637878f172e228c3ca8f4b0f761ef40b38b9f0a0220d441987430ce608c4126926f112e328458948ab93c60acc209841b18e210740c181611e96023c04681b522be20347308e6b0e3e1c645a281fb043a1d144b98b2c87e749b44f38c9d13de382c4f489bf19860fec2f885f70bea278c0f085f317262b1c54386fd07e622ac5d08b9b0ea6485420e8901173249d43e9884d08de106c0c18161011e02340da880d1cd62d1423e8b6f08963a4c5cf49018dda1e5c6c987d70f021ae435b881b05d2302c4808c74a4eb31bc3c7843f05c649ce2d387d0a42b17c45d0841308de3cfe838884e915717c49398b9f07e649b44f78c550bee17d44f18b9b0ea622ac3ca879717321e3c3e987ff0ffa3d9400c8acd10b208c4209841b22ca07e420e81b5165a07ec1cb89731689))))) (q (q (q (ReplayFast.packedGroup 6 0x1afe7098091011e008400e846f0a0e1d14292846900de057c98084bf25a21d84331869f0d7e17843c692eb10ce4bb478592e1109e28345058e2f19861c1c41993038cf22e12968ce13011e11a400e80210a4a01bc0af92d0a6031b1433152d1a5a2198a97fcf5b10554bf61ef90c89c2717cc70952fb87ca185297cc3e506c94bde5dc8aa315c62f0c5908b531676132619b84c8a5eb08ec91a52f38d562e52977c6ab172d4ba65e986ab1735384e61487671c254ad609d92ca9c7f2f4c5df8bf1178d384e6148e3f004211bc28387450a4a11a403885a922be151c3b0876d0d324b7c34f86bf25d64ba4976886712762114117841d081607e41188e13256a4bbc978cbb317e22ec2977cc8b16ea2c6474b8bbca56b2efc5e38bb50fce48d2709cbd316462eec95a8b3d1c262dfa976cbd117b22e7c5e58bb90f2e1c1c690cd211b654ba6975869f10624ba2975ce4517661bcc5d852e99e1611bc97392e1109e28347178da30e0e2ecc5d88b171c4e2d22973c49910d94b869708ba0a5cb4b145c552e3973e2e3c3188b04a5c318b45c852dfa2be1a642f152dd8d562e7296dcbc7163a2ed45e78b370dda36c296cc33105c92f865f08bb6a5af348438352d5908a112c43752d3849607e2968c6bf17b54b3e1b2836b07c6039a962c62d173548567f48b109c7f1b1490a8e3f0ece17cc01086c508d2216496252cba59618b4966c63515e94b2e7d58b80a42b4b242ba9214a593198c2068844a58f304c419867916d94b162f985250b52151c2f152c388aa01ca960cc0f06f939e673c898ca57f456c91052bd837606d420d52bb861a130295cc1b50176045a95bcbc30cde2e9264dc209075e09f2242c749159a326c415448389061214605528380324a0a95ac795177611a43c68bcd0f2e2f4a959c07308ae3cd28ffc21523fd33163a983b3198a3052958c5a522bd4abe3198b44a55b1fdc42f52ab8fee33e2954c21f06d9481690284d2a54f1d7c39e4f89828e3e22952c3bd1f714a8e186825ca5431b2c3648080a53f037c4208192a53b1e6451c529b9fd21e5c8554f53a4aa1b2442d88571ea6043612d8397021a18a479b52558bfa495442f85411cd617ec0228396a4ab12d425b885924aa027c2fd808a9213242420252998866135294bc4b5096e006a94ac7650e814a4e197828a8e8320043a052918bba217a2a0c10f1f8904367d98397021a3f142a080429f6712dc7d9528f886a133a946d00b0e7d4a2e3d488328a8315043a1528989321052943d057231d4a162b08648a507005c00d89c6a50317840df8311003130ee14b8c3aa4ff128c04283c9094241cc1c9527d8ff61fe4839527b91ca226a93cd203082549de1e58e76a4af0c9c746525584b200644008542a377006c00b801913c524862129051124225228d0d073096a402c42f511385260a4416d8334a1bf1ff442f50679caa039c0368228a053330c7594fdb85b60cca7eac21d06d13f16400880320e53e3e29c862a859312bc42f41e383c60bc415f82c89ed70c041994f3581ba0d9a475c66f0ca1115e22c845700e51ca621a8093099a0d4c51a826905930914475820e806711f439486f50065067621a894b13fe283486f84cf18263554164819d02ea419a784c79314e22b22779c5ff0c02263a712c4cd19ea0d4a6dfc4531de536761ec882e99bb44c41258044806710d41cd8337109a28345058a131236249c661888d06fa0dfc6aa8c13146a0d5431e81790b3a00ca655c2531b392ff66af902c97ef085c38e4bf18fce38946bc49718f7a1d6c7ca873d0a0207dc3c949219986325a3fac327136d1aa620e8615842a0d92308c6a91f4a46b2213ca7d0dd6332a1f9c867173d0eb610e871e86bb128c6a342b98be22e6c2f8842717420ae45cf83f316b617cc5c98ac7150e28fc308861510560d741d68b6e8c2b27a44f38cc3193a3f1430a87f50fc63e3a3fac48b152240a4451914e8c2b279c64e8fc513d2330c548884f19ba1ae44518c0b2342453a1d6c5f1084e2e8415c8b9f0be62e4c1f98b5b0bee17d44f18399075a2d1430a838f08de128c25080190fea410459647f5871e11bc2f885f72262109c5d082b9173e17d44f190c901c210741b4821d172a0ca43d48b97106a27e464e853b1956213230ac5f1075a2d141cc842717420fcc5ad85f70bea278c0f9824b1626016c1e092551659109e2f885f70bea278c213861513fe221c5cd861110560e641d68b45094a0e3c1c8824b16260edc1e08b2d15ee03841c546158be218545cd83ad0fea2d121d6c3990be217dc2fa89e307420eb41d58b2d15ee2c4c0708bf08c2b17c45cd85f105722e7c2f98b9307e62d6c2fb85f513c619ac64b8eb31bd6302420e8795165a2e5410e871f0c2a0daa3fac4270be20ae45cf85f317260fcc2fb85f513c63acc5ad87a9172a19ac64b8deb083a2cb41e4821d06c918462f885f70bea278c3a98759172a2fdc5894427857220a4438435d8be217dc2fa89e307660ef45968b13042a1fd2157c2af00310ae641485f106ba0ae45b7842708b62ff2213c5f105722dbc1ae8b9b0c222e542f983f316b617dc2fa89e3165a0ce421383b9076e0e8457b8b13168a3b341258d4703f2129414b8ba112422e641548e5f09ba0a244228f091835248637687d711a2139463644278be20fcc5ad82b916de) (q (ReplayFast.packedGroup 6 0x4f9e19f8b50a7cb027c79b8aa4a7c703dc6db4c5998b220aa9f0c0b500854f7e2388b6c82bf057c15785e10cc54f763c6830b0f214a0e1d083b915dd42b65af8c17169139e673c87dd169e3c745b24e7996c23c745a54aad802e42b455680191cf24a0a9edc21303f14f66046880ca7af2d946f58b36a7ab1ea46f853d3843e0d929e8cb4906522d3a720c5db1c814f3e5ab847d167d4f362158406a7970aa43c851f5880e10249c08b7d08e22d4a723ce4723e94f261cb838f079a44d29e3c391071e010c12a9072a78b121c5a153c384122c2a9e0cb030c762e326f9c13b150a37cc09b53bf96d22f0c5e58b530fce305a7a0cb49169a3d0478f53bd96be11dc5b953bb96d211dc5be53b984122cea9dbc6891a853f5e7eb8bd4a76b18e45c453b388e22dca9d8cae5106e38e472853afa75e1f743eb8bbca75f2efc3f38bc6a75b0f841b353ab8be6149286cc4ab21b14ea65a483a116614e9e15587909fe73fcc5ca53a5a6620aac9d1c78f0f2215f440653a1837641ca9cfcb4d0f322d3a9cec7d51471130e261939b8ece30a29cccce50fe944168828b3aa72f28b441b539596ce37ac59c4c25875630929c9cb91272318ec583538f86d60d941e680e68323063c0c8836aa71b0f2c1b4538b96b603cc5785389867e3c929c3c3cd06d14e16355920ca707107c42e5381885610945944f218dd64602572cb5f199a2dca42ecb6916a62df45e18bd11f062c82261c5f309851976435865c8987130c35fc5ff1a8519766768cc31066367a261c85d0a42130c42e93310d7e2b9479086010eba145c045880d0cb93c869c0885c8cbb19743c64ae595ca12cc261885d26621c5435f85ff0c02278404585f90ace3c829b9d15b06d521762f9885c980b0e9c415485d95ca130c35f8469265618049b98c050f1a21742f0801b13c2022c9bd863919214dee3b0880c980b0c446028088a6e7198c208879095cb4dec29084c326f64cc435f938315ca1d9c0df8017003617e49b95383a6f64e0635f85ff0a8e1d9c300804326ff18ac9b9537d8c02021a9bdc6bf098617cc9bd5349976e2f5c5ea934917814dee234932b26f64d74234801b0a4a01c4918537b86221e329bcc84526ef114c22a93758a3e01ca9b9c9d513c218bc4f1536d8c7a1ca2261c4c30a424db29b8cbcb16a62f0c7138b20a6df20dc33c8b891dba2e2a8b0cb6122c22c329b6c4c30ece31729b5c80b013d40468088b3ca63b2d843ee8b64a5a34b441e485a306d24c7433149ab968a26ac589536996ce2ce419c8404a6cf2f343cc8bd2a6cb0ce420f8404a6c7050c5b55361812212e2261c5f309854d5672084fd01154b268f48b26a06f2d541d08b3c9dbf0f245404bef87c60d9a261c6bf08d2130c5f792c910b617fc2fc86011e2d2fbe9aa84c30d7e2fbc76f90368eeb1d8c3ba535f9416213a9abc6011de6276c73c89c6a603010c83d4edf8c0217fc4ed89c71dbe263281bc469265618042ff85f926ba2784790c9d50c5e46ea5f7c4692656141c3a284af26ba450400d8017215a27844d1898d0bf21e7c8dd8f21134e31f43178c910ec21db40119037155a2f9611d8c3495532aa45a8839b16f52aa65f28bee89871afc9aa846926562aa426184bf0bfe1804021804526ad2aa6234935d15524c029aec5ff0c02022a980d3010036005c9adc5f913c218b44f14aa98036005c5548524a6b3050c5ac52ed97722f2c37692eca6af13641c953558d7e4d4a98ec0b726394d4e2ff860101114d4697592ed25d20ca49774d9f97722f2c6cf8bd0a69f3c2c41a534d96b24d2e31d8af0a6930ca45e753479e4e2f629a2cb6916762df453e8b20a68718e45c2534180de01c4235533796e610d45985329864e2dca35fc5f30d7d21ae785933717711afe35f932910d61c5498b933f0032056c0df86631c820acc3c7875d10194cfe186933d855a07e298bc4b109660062435d3290d7e008423785070e8a1494234807122be151c43581bf2502006404282ad096212ac79b93170eda4cf449d91aaa67b1a7c97593352676213c5068e2f0e0e3c2c99bcbcb0f2e2f4298bc1bf003212c424d886e90d7457c23787452592198c0ad841100320214188849b096212ac0fc8f3703f621ac3b6933525d64cec3859337134e2f2c98b8bc2a6772c5c5d88bb3169236f499ccda51c4d4cde38589a7193a4ce499b8b18a6730ca46de8bc6a66f2efc5de8e9716e94cd65918bd9178a2f345e98b551e4e08ec4d38c7d18694cb65c48b4316da2e145c58b8716221f5c4c253298d7e151c99687150ece4ca47209331003206fc9988019037618ac5ed5333909e213497487dd25dd4cc618883090f1d4cb635f80210a4a11a4995806f003a057c331932d0bf21b52997c70b134e313464e8a011fc62f645c8924117994cb600e815f10b6198a994d329265706fc0db8662a6530064042830903f14c9e25b84b500314c9698d932382862dac990cb5f16c20ca45b2531f843201ca98ec18102bd4c6e0a18b68a633050c5b35317993a36f235fc5f30d7d34b619c8d2ca62b04dc09c818701d54c4e379872ca6232d845ba8b3320ee2bf2987cb6516f22cdc7df8b00a61b2e243798b86a6172f545e88bcb16422d4c5e193098faa1bcc6685307894a21c2982cb8917e22e1a968c4571c270f241b246bf8d7e1c542fc856717b5) (ReplayFast.packedGroup 6 0x2e145b6929b16554ede1f78134a76742bc4ff40378bfe00da9a8c3db28714cd62f0880aa21344245c752ed8cf22d0a96fd2df1e3e2cd296fcf1f1fa62c6a95ad3b316bd4506595820916213f8e4278fe31b264cea5f6cbed074e0eac5874fe396ee35045a64eb78c5a2e2a207c40f0f2139069d7884a932f2f245ea8fe3176d25ae5a6847d16ed151e0ad841a8987364c3eb8eb682bf17742f0874282530a9c0fc403782be0fec09484c30a0e17cc3008c290ec24e6c234876d0a8e457c9ee8997008a010c4c6803712d6022c0438ef3004626241cb91411e6613222a3d39b0be614940948c290aa601bc23486010bf2151c433882d1c82503498a92ca9c8303ac9db454f866e2d3c7f48b0a8a8f1d1428385f90be630a49cd8e4125da18043b0935110d604a429280710eda08bc03780eb0aa6151c234854f02be130c416886d256a056ca0684150cc60e4420e869f266a20d46e9d3af1ba54ad62fc85f325be138c95a4e41985217cc9cd85530a4a01bc0af8129098639042f9860101d617e44168865276f076c95a53ab97a62c8c5aa937f866e3c9296fc4151d72197c96f89dc98cf1e646338edca6e33ce4404535ba7722c829aac3371c094cf6044808b010e4daa99dd24b169d4c265ba847d16954c16a138b8aa3f326fc3c051df886a3b72756cbc716ee387c58d4ca58566106a62ed15b1d5a4dca32ecb4916e611f499d4655888a4bf2094c5f302be130c32e85af1a86456c38a85470ece104c20a836b06ca06440ae8655100a039c09482a726fd263e00c824913b919760af84c3194a180449d85070e8a263c292806f18ba1db43b0935b22be477c20e844525d621ac32e8707189a33b450089cf269e2c845e18bd117962df43ea8e72a3bf104c0fa9420a2c319e45c4465da5d621ac5d88bb9176a2c5c5b98bb326061f54193865d285539060ad86c71c813f8e7008c071ae13c6e32f841a9cbb2e5c5898b6f173247e45a24e55970e2c445b68b8923f22d0a4c7c7670eba263a4eed33d0031263e0af84c30c02263a4eac78d27ba20324c7c7150ed6147c8ad9373082610540ab8805271e0aac15389d51312268c4c7802326122772652c5a308d2456c38a8413082a4dcc0ae880505560a9c9aa415f98524e6c72a93b7108a219c0af8e5d2755057e2f98e5527364edc614884508c6430c2d18461083a219c4168ca50986141c3a2876d0ec23c6c3b0876d287e1d142fc815f25d63f8c9b88f2b141a368c4699161067e2c2c5a08b4d1d2e2d3a7f1d3bd26753c6e667909d23be08c46fa8663282a1a7c78d8f0925d638fc97093af260a3f8c5068da30e5a50ee3168b96a87350340895371a5d21aac5ca8b1316de3a5c5cc4f1981223c629a8c0890116021c5564e558be639529a3cbc317722f445908b7d16a626163ee8984a65f0ca45af5321a8762f62968c05b1661455612d838e99c72c8c59e8ce316fd39569cd8ca518521db43b08e552649057e9ee878d24621e44300937b011e057a72acc2927361d843b685530a4a350c65284c30e8a141c038846910da4b441f091551caa0d940fd822903ea17e43c892ed26424bac435934726a238ac997833f169d4d1e5a484872675395620e8e5510d64dc49d7883513fe27e47178da3193a3d0460b91609cab0f849ee87910bf2180456294391ca945565dd8bd9178a2f4c5c886eb22a94b461f084690a0e333c84e940d046237d4968941506ca1a7c78d841d0f1a4bb471f934f13fe27e47178c9d1fc64d1aa21cda7226551065a78b0b1f422d02a1fcb6b178a2f4c5918b7f1f062d52a1ecde51bf550ee5b58bc517a62c8c5bf90b716a950e61f084e322de503409c4ca5985230743b08ca4a3d747ac5934ca58be63292a1bcbb116322dd453e8b32a86b20b483d543388e20e8c493894b1ccd50c67278275199950be58b8b73216e2d226cfcb7508e22d2a652cc290a0e1d149cd852508d21db42fc8865194a367aa16cb591e4318b45ad4d9f9b3e2e145c78b871e422e2a6cfcfa30c5a2e545cb8f2117353296a078d9f194a2e145c78b871716508e5888b6d1656338e3d48ce2994b509433c8bb916422df459d86eb0412329453e4d9fa81e01c4300942303f608a40fa879125d6367c5c28b8f16da1c2c2128c0726dd367e975886b284a509c33c8b2116fa2f2c6cf83270faa33b4a15c9cf103550a6a128b86a7df4fbc5cf5383a7062df2a13c67917a1509633c8bc2a84701bca108865268150861b5836507ce039a8fdd1fb1999507e3ee8e069c9f08ec727541d906e4e045938d5516ad506e9c093fb164d506608290729ca320dc4198e510f322d946668b78a77f42447fc884aa6e34dc46d293bea82f03cc7cf54159f6e0192a09c38f02520e5aa05c79910353cae795940b16c550465b2805b166d02ee05d8042a44b489459b5003a0062daaa07cb690cf22d62a06c1bd28194b7696e8bd6a81b06d4331540b9b262d9252ac57d14a93fe67fc8b78a8130f2c1b25407880606840a84e4190be3904331540595ea2c447d78b6ca8072dd470f8b18a803101c20282f305494ffe5898b9b1c3e2dba9fecb5b27de37aa9fdc43516ad4fe66468a2aa7ef215c9f253f596b62d145b7847113554fce12a8396a7e33ce49a953ef8cf22e029f6d27b04194fae5bc8471169d4f7e9ef8b42a7d3206c994d329162d))) (q (q (ReplayFast.packedGroup 6 0x2c749828b3716f208241d785eaa8472e2ca118b58aa5754aca9952d1873a336a671d53f26364cbc9688ce3177554fea088bd2a5a30ca4968553d861a0992a9dcbd10fba2f62a9ccbb50fba2eea9ecc08f27b154de2d987d0aa6b2e445d08631160d54ce6239324a85f50bc5af5531a75e1f545e64c478be6311aa34c769079e1c44389871f0c0217fc10e9300a6732f1c58e8b4f267251a2623cc290ece311aa97c043190954b69f08a80aa571db46144c478bf2311aa94d073190948e691c8832aa4f2c4492b8b6ca65f4cbc5b553a3a746321484e81bb23e34cc425f4c4780c650b4614876d1852547c9708c4710d61d1443292e523e218b45898b9916de53dc92b51f197122c445b687d524ad311e614876d285a548ca8f8c290dd64b8462388651b2243dc3d491f1231627fc493862d27ea2c4c1d18b44a3e347c419f8b40a1ef2c745a790f716f224947274d9197162c445a190b716d9311e614951f25c21d141e788650bfe18046238b9b162653445b789e30f5227fc92b8e2f0fa6336442f81fb264e0d949a094e4988f18b42ff860117162c445b689e10f52495c3e9885f188e12dc993857d29ca01bc6c8532fa65e2d92a92cbb517664c0c5ca8ed19da236caa8fd51f2a472e14a90c62d1729547ea5b862d297154766728e4e9be703841f38df2aa37369c1c1551983e601129e2d3c516b11f9e5d087e71731545e5c487e7172154561ce8b38aa27311432b87c3279554462388fbea9930334a6448e992da23a4106550f937a2732a86c33f2a11311e32b8c471539542e25384a91921542633c91ec92130cfc212918b08e22422a83c31f0fc236ea10dc7c704361c7aa82cb65161a365c5ab5503977e54065bc8b4f1c9e2c72a7fcbbd16ee2d347278b1a88cb3324422871f05be1192a7ec1d115fd53ee111938ca9f32e545cd8cf729ef2e5c3ea8b9aa9e72e14a798b86a6c3023c9b054f5896a217aa79c7d519ed53c616f8c81830601ca0cbc4cd099e0ba40cb8c80a9df2cc43758b32a9db087ca0454eb811e023440449118ffa24429fed3fd165953a61ee8c2c9e531bcc7945307a60e217aa73cde5159953962be8a9ca9c730fc16b846aa9c306c40dd813895cb2b94419883723c61ea42128b78a9bf18e45ac50f7a1ee2d3a623c57b188d537619884eaa95301bc2d98d90a48349045e05425970e5094a5454db96b250fc7ab8b42859733b466189bf059545fe8bf89fea483393c5a8505d884a330c48a918b08061e5482e50f7867e24da71ccb8124822e7a700c7d305910b2e71c8e011ae21e7c6fb802d0b3210740bd82cb0826225c14b89650f0243dc3c25161a2c22f2aa6cd3b1281e4c0c8b0879f231649045b654d7962e2dcc7278b48a9ab12c47428088a9a74e0441a54d1973e4fbc5b78ccd16b5533e25993170036005c4f054cd8206010aa65cc551c161f8456682eb10355326063890ea98f1bac63d890f0e0d3b5e76b8e918c723a42a62c63f1601530e18381f704c93e667be8f98a9831aac9194cdd8bf23372a5ed4bd108952fe228893b297b2fbc06e8c1aa5272394106424984924a4a66ec5ff0c023372145c9ed051552ee15981f8a83f2f445be941f16d1061e0c3818906cd52e65c58329171d52de5cd8329173d529611481f52949405e19b86eb202e389a184c309082952d619c89d89b2336443314f7f867e3dfaa59c937124a0df2a58c9bd134d52be00e80e6a95b0f7410f828aa95720cc6f8940e85cb084c15482e4a9532d846668b74a94f15ec8af54a5a57e15ec3c852bfa57e01caa51ccef0c160d5aa50d15f137215ec933549f8fde14b4395549d87920e3aa4dc5f925b9526625684ab1921525e0e586e8a92b18fc57e549380960a0217bd26705ed52468ad82f6a91f18fc578548d812e026426954878b761caa961c2f71b7e4b0a93fd0c310890bde20a841302ae521a176cffd109a0bb417b82789e070f2429c853524fe3c0c9e3548b8c722b0aa44c2390fe22b32a43c2ab00e5521601f803d0e61467e21e919ea38f0b548e354838a1a1ecc38354818b864072a3fcced198646daa3ec0cd08660d6aa3dc95b0a1d51e624c8412a8ef08246fb54758a6a011aa39c639171551c693f8390a8df18e45b6546da8da08946228ee4a8db0b7c3dd821d218615ec918546b988a2112a34cb65182e2d3aa33c4e5141d51963418681112d495e2129256985b088c616871ea8c7040402147138e261ef48ab545f8dea1caa570c5bd0b8e27446d18ae0a74737b4a2f82552745314e6778cc31be231fc3ca8c52a8c32cac1d08b42a8bf07dc6f6545d88560ce4201545b876e0f045764677847219da388c711006d5166215888ea8af499c9445455909e212c99d87dd2611514e9d7884ca8570b7c9d2942b1dc95146534878ea89f12b42558018a89b24ec1128c44a737457c15981f90afa1e3c187880ca5670f1442650b987be4aca648c01719211a7685c869c865b228c486832ca3cb01c48f246bf882a106418482b6806f17cc9cd86bf006d512e5bd843516714e3e861938ea8933cb4801531396262e5c5cc8b4504764c4aa23c659217551168ad9420a87f2c4411d8b42a873246c70e542ba74e196c85d5427808e010c3155415978a2c8c5e68b7f16aa2dac5f28c571c9d503658e8bbf169e08ec71f53bda4ce105a9dccb111712) (ReplayFast.packedGroup 6 0x47d28aed15d02c5282689e8a08aa0f1d1ca8354cb8e8e532a196c09906592ab600d8aac821b200c0864ec786963b1aab4c6f72ad152263a5948898bb01c462e51cd867247326bac3371ae953563ff94d4a95b0cc4a5655318e4654c29e6c339279955ce30d82b8a49f16cc927544987f65122aa5c4c52a9552062c6948095530d2c5545135879234aa80ec58d20393986312913489fb13f4730406185c60182ab8c899112e302cab488749bd70ce433c8d2f1bd541361f4904caadf1b7c269556d812e026426a556b8f761c6aab4c7e1047a1cb2ab3c7df181552d623f87f110a544c60549400911f17e452c94b5111e29649658dd72261558e19c956316de1aac7cc555d8f7651b438d5415978a50543a78b22a2c7249c7238b6d16562d0caae8d751ab603b48b140678a0e01242938066aacb2e045b68af51aee2d0aab1cf731c0d55865bc930188ee4c02aafc62d174155765b68b2b23ce536a996d32d1721223e430888e99cb41dc6728c4a9a3334645c0488f8bf2223aaadd0cd04460a54148832f04c955665a98e4f164125d62d38718911f29644ba888f2aaf0f84417545987c23b12a04c2232811433610e90cc9f7f2194970488f92ea2964168888e93872e1c5c88b2b16862e2c9e28af50fba270c625488f80c650b4aab888f172e4fbc5cd8b45165a2e843ee9458911f5564aab92e10c5a190c51d8ac316562d0c5c593c50856222c3ee888f141a282c33f8cc3122a37c47df88dcaab318b45c3555790ca25d24d5cb9717362c4c3a789aaaa9f1d3c6ffc23b074637fc6d64fbf918e23fc7df554b99c60e94576497580c625d4a93551d81aa0d9aa79c8fd13ad4f769ee8ac50f2125d652c8975296b34ec9654975a85a25d452c81432863375c965542f97022db45c88b2b15ea11dc8458fa519f925d64ba942ca0570f3c7624975a05625d49c0cec507b64b2a85fcb6d084a4c349b794b513f140ae4ba8a5923de3b141cc942f217e453496583ef20564412806c1fb201940ae7239381286224946618cef20565072a18c62d27e950be6a685ef0baa4eea85fc55d0abe42fc2ef93bba6c2217a9a3caf308e22bba8f7cd9122ee41469ef8b4316da2bd41d28b8116da2d0c57a9051218b33946bb4fbf924e0cfc73888d3080640f40f88241242135de19f83a51aed338e1cd839f15e525d64ba886519c5387e5c28b2b1716336c5884ce399c62da45e18b8f16fa2f44aa78e1f16760f3c1f283e716a62c8458284712a3a1fd270fcbd116fa2da420f8e1f160a0fbc1ed885c9c3f107c19c839903a23efc065847106aa2d4c67783d91292387c5904ce399c6553c1f390558bf24b2a671d54f20aa17e4671505587322d845df8bb11666476466d83ef1631338e6719055176a2e543188afb07de0f6ca17505599c61bac82a83ef07b6431472391eea0ab1bac55086790c762bc419c954c99c72d645c28b6d16562e2ca118c1507b20fbc50293df2a962bd2623c33f2182393a4bad54f2aae25d42fc8c4692eb555c4ba8b69171e2f645be93bb20aa338ca188b3aa0ab0f3c1f2934692eb555c997897519c60f641f794f326720ca49c9497587320f3c1f283e720aa25d2aabc3e107d64c92a8fd51f25c152e6a5c8b84a8633efc1f78b04a0ab19e482a8b7f16aa50c459150558cf2555466689ff140a249c446905515de393c57555558c762bcaaa9c8d30339311ea148c46a9e302dc1b38369268253c205bc0b70302039aaa8c74b1bed553e52c882eaa9b34bca0e4975971e2e449ef8b1115ea2db4a6d8ce512e94bbe3168b44988f2d845e18bc525de47ec5ba488f971e2d645c8888f168529662f98c29188e218452c554b911a41da67accf5286d55265af8b0d164e2d5c94d8b62aa572e545968b6f16264a6c5cc54f996621e5c59a530f96622c247398b28a6034c3c5c54a5998521d9c52c4e338ed21c441e786010bfe4c0410e8e331faa1c7c06e8cc8a9e72e2c99d930e94b330a43b68a58a6732dcc5af8b3117762e1457d84771f7d296652c92f58bf244c69ac81431e413cb66908fe894b330a43b6952b1852311c3a28a5922624bd443385f91e594bd65e993af267144c652c8c29188e17e4898953110ce1d1497a92cb2a8a4b841e792eb0e8a381c5068a0b141e368c4df8e0b0e561cb42938231190a5524a7982f5162153ce3a283271b2e20843ca85e5006e155c09383671086430c2da856129e618b4a7c55499712551e3168b98aa8b2dbc9d1c62d16d94bd65ad8b6b16be2c345b18b570d560c9c3cb84c2a2632e2c2fc92c494b330a462385f910ce20b49728a591e5b3cb45b58f8b96be2c3459f898516ad3cb63a28f2d22622c8c58b8b0b0fba381c3758f8aa2634bd48988ba1130a2d1297acbbb25e62d2419f823b074636aa898d1310476393c4948c551a0a4b82898c62d16853cb65bf8b7316de2d045878ff91e5a1aac97a4a5990ce18042ff93a314b21f0460d884122ae0d9c0f980dd2261311e2f98c472a5717e4a93d43b170d26ae9898c5713553a6e74d952694bb29748994c4798521d9c2f98c46a7074e0c5b44c47aa5630a462388650bf25502862c6eb16ca2c7459b8b79067243124c6c0171319550e25a9086aa83018c4fed5230eda1d14a1195330f5227f4a078b0d16ae2c9c85789ff143527f63b6862d165a0ce44fe553396ca)) (q (ReplayFast.packedGroup 6 0x2e444308b8f086a477c5c48c4322ee2bd4601846f14a236ba7afd17715e9367635e8b8717162cac47c892725324b045c387df0fc22db46ce8b11064e4b2c08c8b11075e2a0c5618ac1168650fc86a8f5f04fd48ce3559232a5331af40d98b8725322e444938b6d165650c49c08b11075e2d0ca1f833721dd4a665c59299165551f621a84d5129225346618e0b14361b5c40f543b9036338426a5299a5324b063a78d9d162133761ec8cdca53321844888b6d171e367451c8b1092232e3c3ca87991712310c48894cf1b5f54dc8b449c58f5e27126ced177259527162f4867d10323a2450d46bda3e61af46ce95208f73227c44b89c510ea1ee419e8f9c9b3b1af480c8d9d17362e5cab28ba10fba1d1c35e943b036636bc4a589d1141a4a64a958b13075e0c9c85588210f2a17fc960846f2ade214a960d2c313c7529c4f1529995b23eaa4f1c60113c536be5cd8b9717421f743a38a87158e28fc71788f91236368c999943116260ebc10483271856269481d82810a1651f444c8897112621d4025833d1b5d367631686bdaaca2e045c38a3b15862a0c5b68b8517222e2c3a386ab0fba36745889141075e0c9c85587ad00d6252c4e88a0d10421af4a5a902d039e4a62035c7dd21561eb43d58327075e1d1c3758e2f11f2368c385806b13ee527c4d284ef0a1e254c4ad88a310ea017c240833d08663892855d0ab1b8136765c587dd0d561d1c3758b6d158628ec3b69233141a249c6d189f7293e14ac9608d9d16854b0619b847d07364b02919d23310a62d0c23783d90bfe0e446cc860100855596430943aaa5338dc40c87d51635548e18f881aa87747cc031952328765482621d52902ba310aa9bc15b194a558a4c6c4b1262e12cc00d898ca877548ca1d92c50f5254dc963c9ff258d558e2ff937caaa712c42598a1caa6f1ea47178dc10c7618b45898ad915ed548e5c38b6d170a548c5c555298ffe0ac4a6a857f0f2550be2be87fd285d50c63b69430a99f12c4a6755238e8e1ea43758c1513fe42bc58894b91a3a2d0aa8fc3371a5d53468f29536a9730cdc469542f98de4d72875c39121d60e5aa11c84f109611bc3e98e84a7a30cdc23e839b2aa54f1e19b91eca6df45a48f7c62d2375461ea5b8b94a1234f445a94fa3a9722e420d9c1b317b53dd619f8f749e331dac9264e59844643341f947118e221c7a1f9c29505220c0413241b3aa4e0fcc0d991f310ca219ca2c951e93fb473c965488f9b464c4a0d9d527285a06cc37986eb07e627f4447886d2a461d9caae95472619223e8f7888e93fb47cc430888f0d8e1b1437589fd16de2e6c5ca8b9f1cb210945a28f83162636461f28eb093fb364431689fc9cb30f3c30085ff278e021425a952893fb27f45c74d918dd629563168b848367549ca16888f0d3e0fcc0d98d911e32396452a862d165a2e845b78b9b079e4274667847721221f7411881bd20e628346458da3172a1cb43a290cd26b929561f981b31b22223c34f8fa317422dbc5a29455141a249c7278a55162543de5878be516813e8e31681b29b23218444786c50d8e3e8c3168b2d1b2246ea7d1cfa3230e43dc3168b6f168a42dc589518799be391c33c954c8367223c34f83f316da2cac9b78f19172242445068e5903662e143b39423079e2b0484e8ccf219a097c1119186a847249c8e7956483673c6472c8b8b16da2e4423b869f191606cc118909c83672db45c8847717161a7c64592cb036650fa9b7d36f28454ff63a38e73136636b24fed02b13f94dbe44786c70d8a45a44fe8d91879e12d4843935293fb337c6c843f387e62f6a019c03321dd0fceabb83f32a4e50b44fe834b23df050c52ac1b3259527f6432886113fa50b437b86f50de61bac412834b0c864b2c3168a3f150e2dbca68841f13fe27e4502942f1236249c498888d168a371c6ba8d5b08e20e6c50c81cf2af655fa4fec6eb16b22e1496591ef28450fce1f99526938721845e143f3aaee1a7c1a589fd10ca270c5d08b9b0fba212c5058cc327fa0fca4e1c62d10ca1a7c1a58b5917162e443ee884b1416330c4338a5526b21b540d989c294ab2e3c2158df126de1e5452a49c3837e06f41a5935913860f641c8556181fa3c728b4c017003645a2a17c3db158250ba4fec9fd2859458e4308b6893fb55dc8b1834b13fa050cab081b3809a1db47a886d5037a06cc76a55618696557cab087dd2ac555064308b9ea85f550441749fdaaee27f48b188611f45458e34f834b16da2e2cac38b9108ee4efca178a0d142622348b18fa107b6346c588558793fa508e4308b8ea2d300644f04f8d8736371c1aa82031f1942fe3ea8b8893fb50b4418886d1bd61b1419c834b217e4b2c8f78b8b10622e14a1187a90e8e38ac4fe804d0a0e215c2ad855f22d256162d685eea3df2b048f7558386620884826558189ca2342392c8230e4a207aabdc8e52af621eaabfc8cb120640f4a00557d912e226c43a88e52af7031c1aa8359075e083aabcc47526c955de4478bdaa6671eb41058c7a9ccf0e8c73340258e9600928a7ca91229d490e4239332a343043c8d051b98f2e46e28aec01d22b9043625a810c88b311649214be58e9e2f92960c37f01f203dc9604025a27a00927f6cfc91fd93f8e4238fe2806700f401951398de644e2abac757238139ee89e8e7a94bb0e6c52e51f59062) (ReplayFast.packedGroup 6 0x268e4d98be491d31a3c6228cc904421c6a011c5f90045223e16f822e8d7b20c4436446d85c611b2248c10914290b2e02180450725008e0118865137a0b2c5ca8ba1172e008c43394b6859726f401181b3092239fc58983e1088a0d9c75f8225043a2e844338b9f27de2e5c5cd87dd0e9e0b2c5cc86bf1bf602dc4ff8ac1111d0b2e73f8b1317420b2c4748b45292238cc2378af70752268a248c9bd0046219c9f781b309222cb2356c29b106d12465d08867173e2e5c5438ac7098a0fec5cd86bd17321bcc3cc8dfb140227e42728c9d1e8a364c92182f30d5e1ab403f89410922310e19b89d88d7b2e8416588e9168a0bdc35e846f16260e744d146bd91d20bdc35e849d09364d748dd4a51a38e104a4efce8f238d26f601188650046219c4de862d1de526f60118865004626f41f081b3088a0d9c75f8225043a39fc4ef86bf016e18b45c38b8b17122c445c8874f15821aaca1f8bf093bf23a485c92ca937b008c43289bd0046219c0d989df0c5a0a0c5c58b8916222e443a786ab17e208c4a1f849923ed277e5df8bc5177a2f0ca148ed0937b008c43281b300460b2c3168b8714762b0c1418b2b17162c445c88b43287e1f741ce874f066e36044ef8a0d091e12344938da3236226949f1873291d323a44de49df9b52490a35ec2b3042e23a435e939a937b1ef42bd935d13a924461f68ec491d31ef4a5346bd9e96499c91042cb89320f542ff86011a060e3c0218eb9294211247a540238366190c35e834b00462e045cb8b6f05962e6c4888d3d172a1bac5288b9910c221aca7b93ef173e38e491c89ff140246042f485e71c5e382c272850b19b239cc8cc8f2918da15c40f288e8922327f435e42cb80462e5c5d082cb1f56461a3f3c22325f10b2e0118b9705962e6437987e717422dbc0d986bd08a224445cd8b951a7a1e5c4de8b451cba11f497c8dbd03f6363a4dec79708a21bcc1e7836503f61c244d389bd1f4631b4237829722c9276e1d280fa859706cc35e82cb10d9268e5cb823b1736490c3ee874f141a249c6d18de306f90b2e01b89a3006e277a011c02313b64bac0d986431886218443592bf0c5a2e1c5618b6d170a2e2c5c48b8f16221d1c3ea93fd1ce62d0c4e784af059551165be8bcb16a62c843ea93fca85f28b4536542b96ee53f475653a597622dcc58b8bb917661d3c19387d51d194d5e2578d98a57f337c35e5149868621ea621cc4310d93a267448e729887008c62186bd0366114497d92bf13b6452295fcc430d7a06cc22892fb13b6008c1e7836503ea4afa621cc4310d94cb6a158bc4a57f4594237862d22d32db45c28b8b17222e248dc8b109f473274a294c438d7a276c0118c431f464526316932c8cbb2ec45da8bbb162e1d3c32e511da75e214a7d1c3cf20f617fca964c43836611441f292f906ce087c35f8ad9016d276e0d989db188650bc7d195630c5a45a27d1cc4300324c5ca9b49db804606cc35e89db13be21b2779cfa3170d277e159801d08a2459497d841902ae306ca1093a52949276e0d986bd134617fc9ab49a3934611444ef860906ca0f9c4ed49df9346277c11482e1274a36fa4efc45107ca087c1b38c45297e276e05b8cd50bfe4d4c9be84c0934718042ff80452a5d008e9c081b30d7a3eac88e89111b221804011821d0ece268a4c4c06f1311268e38d871d0b6251144c4c06d0f9d008e30085ff0046268c8a489db13123bcc4ef87d50f324afa88ecc431b225134131911d2acb0874a5d511d8c0217fc88e5469a9e609e2a26c3cf28d243341e78d910c0241ec2ff8042a8572dfc5ec8bd3179a2d5459193672a624afe3a78be51366365a7d5c6bd036624444364e3387ce278e8ad915906ce089406e80729223114443080371222278c41f868f289a1804a1049e388a224ec66487c50f8e055c95f8cd521660ab426081bf011e160a488c03708a20f3c71990cd06ca51346648157216500de3dd944d0e3e00dc38d46bd83661af44888b8116de2cb44f1886127de2e7c21a8fab168a18ec57b8a51106e27fc6d18b99172e2e6c5f29177162529466218a51096650bc8dd4fab95823eaa528cc4314a254dc8dd49e392222cb45b78b970d7a2e844f1942b0fba2e6aa15cb9f27de35544fc8c9d109a11f4ab249e392222e8435e8b81165a2dbc5cb8a87158e28fc0d983fb285655bc23e83370736278c5cc86f31b7a28345058a131236249c7f589bf00d222347f09133146a090411f887b1206226c1518fdc93c71eec4f18843188a0aac9d393a52aef196c20b49e38f763b942ff89e31e7555be48886bd2acb4e045a254b58cca1334269841d0dca32f4422546b886240b2a15c86128d62f4ca1593aea8d72184a98942b8f7621843b3956b0e32147ca158f3b28d5517e2198898a17742ec15b53d1886a3eba960c479063e134a94ccac116a548ce5608b54a30714aca2f4daf9122225c0258205050136765608b0a99bb0f6475849118c5a2442019c337073600cc9e849118d7a06cc5c38b6d16562e2c6ce894b13a227fc5068daf0fbe1f745c8886112222e3c21a8a1b0cfe19f48c1874f19ba2c428c1c67d0cfe10d466e8b11075e0c9c8c18e3699bb45dc5418ac314762bd466e83b103a2300c5a184d508f631da6d7cb6d171636bc588874f1b2e4b2c5608b43122253045c8491190c224426d7cb2b2466)))) (q (q (q (ReplayFast.packedGroup 6 0x8c3b082f7004643949b58447223a3c6a8b4cb7d08fa2d4a872c5dd0bc21cea32fc2f7004643948ca865f22d202340df8ca510161d842a351958c020bdc2ff85f91e2d45a600c82ad08361d8422350bba176106a88ec30706161cf2872c2f70046057c048808f26ba197c12c9194a04b44745dc4ee3a88e2e2a718cb7f17a62c8c7398bba9a873fdc5dd49fb93f6160c48cc06f12312856872884c85ef0bdc01185f90aeb4024965440f8afa1fe463742f785ee2854011840f0122023c26082590ae931062ed85d71b0d2a961538418942b4d74207c0230ec20bdc2078023088e127443648e996fe3ee459147738ec2008a331c5ff0c020c12223ce31010a310439e440f80461d8417b8023081e111c34e873d010a12740ad86628d3b0c44405466380460bdc20785f9088e513c2378231049a07dc20c841d08a23cec34689750cc6158434e8bd316fe2cf45aa95a316451a768b495a11c420e6434e87730dda153c3eb92c48ee756945a6469d942a36a4a6095a5066e1dcca5946618fae1e5c376854f8efe519c4264447a476544c15988450832055c60d440f8c02103c2ff9353008601140438867098220b41c941df822a077c0e0440f8bfe0c1602280470e7d0bde2fc8023081e219c300844705ee0c149ae854f0aeb1d8425e454f8042350c75c92670b5614ec91f4305812247943ad84bd060a529438d871903e616bc15b869c860b1fe47428f950a7e2a9217bc4470046103c30082f70aea1d84011886723ca52942a793e50a8e1ce440583051e720c2c2098445204a08ba2bac2f70046180499e87610a6e4f922a7c75b0e361c649f284fb0b5e011c9338ee285ef111c011840f10ce0bdca6887612a590bde3ad952d0f7a0bda223c40f004618044338447011e0244abb85ff267a19843e485750ec214ec48f84bd11d24d4463587d32a323ae42838ebf083a4b844358dbd22e6549498186ed13fe234c717854f25be2cdc3aa8b08a2e72ee45e88b5316424d5459d4dbd97322f2c8b0938491d312f475c92670b6a17542e8873a8aeb02442ed898f0aea175c6c3876324ce45cc3a146618bfe1804011875b097a546475c871d0a3e499a223c40f10ce180401185ff11d24cf46de87c90ec24f942a3873910160c149f8830b2a5e104c330844524ce111c2a5822f07d60a4a6dec40f12224b2a474c601004654dc9bb85ff00464d4c0238aa526f64a32207c5f9081e024404788e900461d8429d891f0baa36f49ae80211a8648fa6dec40f004602440478761123e17543fc87d3097a08c429d88e90c0217fc04593511d7231ac20e923f0a0e14942d88dbd127621b26ded59b1b7a2f4cace8b7e9b7b56846de95a50dda569c19b8b3716523a5c58455a79c5624dc7a689251bc643baad2d5a5166956865a4959f2b41566e6d494c117a6566c5bf54c19b52285419b95a12b4a1bb43cb893717362de450594c0ab4b2ddc5e3896b1636568e1938a5cab432dcc9798de31b55567e598833716914d4612c8d871cd60e3c2ed9350ab3b2cf4acdcbcd1646566694d8bbaaaef18043fc85ff1d0a022aa96c6012a6e43c400d8019008e4a32207c40f10d94f9639f873b061e202a9bbce850ff60062946d28d27c9103e9bb840ea88f1f5c5c452c388fa274a207d2c311d2008c300840f0ec217fc99e8547101654b49f8841308a6459411745478e7a095c0fb854724c54b0e9bb80230ec6180420785ff267a093439e880b060a409681292ca881f4b0c3e0857b108a103c33153798f862112718c73f20161cea474c86d00461d6c474808f012212f429d92750baa48fc28f935d1e763ae24c7c5db0bae1cea474c0230eb623a47188037131d38c63ad8e3126ef511c6224e3192ea055c66493790e31263e3dd956b1c62210c53495770f2123a64748e3112ea056c4c7936a9c631eec77293770e3125d633185830b4625d241ec86b25d620f471893a4a04b1db41f790249da30f647685597aa062c12acacbbf2b222f1aac9cb772b1e2c6aac8c6f30f01563e3a78d96931f02340489353042e263aac6c74f1471562e5e18bb917a22df459d90ab1641562619b8f72ab0f2624236557f847655ee3ee89d2aadf213cab1c0fd1069405e5ba8b0f16522ddc80b8b40845b0b84116555981e62bcaa97c41b2a5b180415685ff0111545e1558f4b0f214eae5e693ab1679461e8c38b96aa072bf4580832915f553f638e82e10e3142465aa909116954f5e19b839b0d593a265a98b41169e2c2c9768e8910794e9643593a51769390e72193d6a4132ccc59e8b3b24122cc2a7cc06f00da1f426e9cdd3106552fea8b8b86a96f293c54b8ad7186d529e5238a8f159e30daa52c5b30f9d52861f58d1aa9230994149544d849e0a4aa14cda71e455096a128bc2a7c72da4aac8b7ca7732e249cdc63b15fd0c261848418a60720dc41a91610f3e4c0a95fc1fb051d49e633c8b7ca44315742ad85a90bdd39e6a818b6499174f145c2943f191539b673c8e6d279e214a1d2cb6d15ea0e945a151f796da3584595511d97962cec5be8bd125362c82881ce8f17793eae9dc8b8a9f472dd45f88b769e8b1e5442092789da312ac8814e8f977e2c6471cc7971ce5378e1cd83a3161136f65928b4d16822d3c94d8b0a9b5353e459b4d618736358250acb49169a1e5c5a749bda23a4c2488e8e7d12d5) (ReplayFast.packedGroup 6 0x56c67287950e3607ec10e954518764e7ca0e92251a9350e44ff4ce5985217cc43295450be630a40118c1d022a1d6c33181df03c2219437e815b0e46160c61d883313fe281448d8927111a3c844fe8e4719ca2d3c9f58b371bc61ca2672d2ef08e2378c8e58b090e531ca48994c3b96d22f445a995a316420cfc238919b07460c9c59d841f14ba389453a82311875160e5c78b5916862e2c5888305884a472c516883883bf093410b8bf70e3607e42d882d90f9d065e2f9815b004621949dd41158bf204520c5d46516bd045661483050be6008c3b0922710b2198c08a8e6b020a4b2a08ac601244e21643e98c1d185221ac18288650be6056c01186c11a92062c98281972336414408a867929e20f94ad1419790d63524a20940f20a219e4672418b8be630a401192c50be630a40ad8c1d10d657f418288651a92180491388590fa6008c36086431c8e3e1c09e81151c422b641cc9533268a4094aa48949139e3944212930f13fe27e450f85eb123624c478284712a12472cadd81970dda2c5a08ac08f022a077c0e0806f0316160aa20cad923363eac33c90249a9335245b64f878fa621ac7c38ad92a664094aa489092bd62d327c3d0511f0e33944848fde9f0f2d7c5b48f872a11489e61485f300461d841828865011e30740ad86c110be489c23784b7036e17fc300873d04625464a9994410cca4584a07858300de4d04a1095e92c0257aca6c82752c05510643595fd28823522a99cbd125be2ed48cd95329a932ddc5ab8b730dda3522a20d2c5268a24944a495ff2c06510459256039bc63d5ab00d173179557fe59f9133164d57f65c78b8916b22d0c5c2833f0dda47b274dce9b171d57ee6f189251ead570e0c89420860b0c1461485f30046396442c8761123d0c1661485f300463964360885f1002005c00d80190ec20c12a32ce7316194d96ae1917aa62324549b251f7a3ee2d0a8a7cd9f26213d4e1b78f5295232a44a32914eaa1b1f84a8655f983ee097204fd2ad0fee12dc04f55f7847609faafad04d03e60992af9cb4507422cb2af8cb4f07422cda203c151080d4a5e25b9297002e0b2a902d0fd2409575616a82b6ab730c943ce881aaa1b090456654938f2e1f6c14f8d972a1e31b27c8c7db1f214a9e12992a6a6df0414adc529584a64a5295ac79d0646206a946d2b51691489e3b28e1b0cc546f612684bca09341245e795d5176941267879049163d396636085f31852008c913830d0be6008c40191bc9a932df4a868b408e9318e45c38b6d16862e143a48c04984f013472c4beb874e2faa363c42111311b1619394928d8317cc36086c50d8e4dbc2f98c2700461d843008d48a39310948e447118f761c44ab54d4990063524946505196b241445c755ef9e9a2dcaaf6cfe916e557ae5a48b252b562c2aaf4ce4716522c3c7028b72abcf2b6458855e5811a024422392acabc7451c4155293a526240aaf0c04d02651d061298740abbf0adc85155dd809a0a3aaedc4b527e557665598fbd155d575ea6b8b5eabab1d5c58e55d38f522cdaae8cb210f522c72ae7cbb515f62c5c9948a6d16e557365dc903b164145fe3d486eb22fe20caae5cbb91a122f0a941cde51a0d0fd61fa828c97cf2aa45f38b3897ef1dac5fb521da506487457655c98eba53f2ae3c5cf0aa95716a7581b710bd3ad61f48eb4995b32b441555c38f3228042728f28a03b0b0c639901c984f1b046135251a4fe430c92855c197961bb45dc55bf8ede013c2ac55bd89be138c8b755bb952228b490b55b9879a0e42adbc019055a4c5c20955b587c64932ad9d50f103131667ae8c58a7632f445908d9716f94d166778cc327624d145dc4e0f83aa383aad8cbc9176e1e7c5ea55af84122ce2ad6d35516dd56ae53e8ca31fd156a631a8aeaab4f2d4c6f195a0a5a32c3c9688b28ab4b073c26755a396a62e7c5908b69160a431623890c50fe94eee40093baa5bf2f4496f8b78a6d70cdc21a936aab432df45908bb916d22cec193959d8412107c19c8e24ab37336c587553796662cc43a39536aaef22241cb5537a9de4604598552f875e2baaa96c635160953965a78b37298310d49eb429b886a286c19b839b053552ce99b93a4a88f18d45cb53f195f618d45ca5385960218d45cd537b9c5e33629bbcaeb0c6a2c4a9b5c29b1435065e21a928f28ba34b40e781e50152065a9aec75523014d5631a8af2a6a71efc38d5351960a4cf631a8b9e99cb2d4c2388ce4a60718d457852df96022d3c5cd8b65218a4772672cb6916fa2d4c5828b3b19ca2e7a94ed4d314362c9a931d43716c1450e3fd9142a0cf1fe4a724dd584a60f6482b8e7693f72d5c5b28b0d16c62da494e8b268a8f419c540415b80460bdc2a3808f0d8e12cc0ad8865255a21843008dd5082a106c2fc89fb03ee113c84e919b03bd37560ad84b30cbd151e011876105ee375436280230a8e180493152c5a3364b2a2a3c019262e200c2a3526385ee37543628023251a215c931528d9006022429b873a9bab0bdc0118f1b0c021d846ea523b830e076a78dc4b1244d37566ea801900460bdc400891e9e2f50145c54dd585ee008c1828dd5088e489c00d4dd5900214fc39d46c3924e358232fc08d2175103e6ea884a85ef0bdc20780230cbe1b0c2ba440f85ee008c78d85ff0c0217e478b840f0da946568e384189e37)) (q (ReplayFast.packedGroup 6 0x6ae28983db19da20bc3a286ed09b61c242898cc307b633b44178745236e2f4443088670dfa24cc3b883950dda07ec10383650356162486145138a262f4c4308bd10cd61bf43b8886b0dda0d2c1b786a114a62a6c56d8ad9163a2af48cd8bbf1d6647b44ff89f91c5e242c384870715ba192432681ff0b1a13c47c480b10691144e50587710d42466c72043958cda1a841ca44db879e1bf43b8886b0f421e8c35086ed1266219c43081ab0cda0e5630f864d16ca04f422883090832277c1b241ab96f20f3c5298adb0ee2225c44d919b17a61a845298a9b15b639049d78e3f177e28345098231046a08e46d1838f0726527c8c1846f01da228c43d81cb029206aa132cd971bb639ba124c1bd0c29087eac19374810301341f492a909b60a4ca708080820701cc6648e8681ff0fa402695f50525011607f83e9009a04dc75a80e101aa0754022821f049209940818eaf2441040e07f804d07d204dc06a80451d6a075410f824904ca038475780ff1d6a01341f4813701aa03840818045043e07541248265008e14dc00d8ad12ab616a2132c62b0a6a509a10fc04501fe3e3c1328f41009a1d9429d855d0bda01cc10f83312099099604880ff1d6a07541f4804d04ca1db468e95bd09d24beca48426581fe01341f4813701c22f6a022c10301fe01341f4813701c201147a8876b0eca1db46088996808b03fc75a81d5009a0fa409b80d50c2a0924a3a804d07d203fc75a81d5049218541328044849308541248018808b01341f480ff026e035407089e1008a48ac4b783950eda44b21cad55b213d09962fd8614820703fc75a81d5009a0fa409b80d501c23d0422d8627072a144c299810300e6087c198904d271e1d943b682651852218c36945338a6a14cc30ac6cf013e1b52289c51301fe01341f4813701aa03847a08627072a14d44338bda8a2701341f480ff026e03540708f410c4e0e5422d862b020601cc10f83311d5e4132081c5130aae17b4ac285ab108903fe65c85f102063d0407f86270bf6010a132c0910ba609942ab94ad0a2601ca07fc0ff1972040c1f485fb09ae18540214f4187d2037408bc1d71e0103fe65c810702060fa402680ff0bf6045a6bdcbcf178230d45e441178086085412490730a72155c2f6845706c903fe65c81070212040c07f83e9009a045c09281d71af641cc9138513008608541244d7b81224974010851304ca52b403949979de618e49a441179972045c3b585070eda03fc084810718521d141f4804d1e020374962851327c20854124907310d217c436490df21420d94975886b083a265ca6f8fcb1db64a748f689ff067e38bc7a04cb987d232e4070925e99733abc08b4627842a116c96745a997b62194779824f8c5a461a08bc11703aa041c6bd8cdf17b5045e07f83e9009a045c780925b049e41cc29c853323ca0074080826509d20a4a127d25b01fe0fa4026832f209a0a4c10a824f0c4e458208bc0ff07d2013407080d501ba049465c93e10b52156c299853520e6045c197944c9973008410a90cd197200648f28539213d16a69f0851308ae01cc198927881ff0fa40268765255203fc839853b24b6157406a85d51a0233e408b40ff8eca0fa402691ff01fe06ec0ea80871e0214dc06e855d0ab616a4962c45729ba01ca954c251065e0a4a2acc53b0bda156294ecedb106d49e6042829309d60e341324085812202341978293010a13aa92dc3e9009a3c042ae855b03ae16a4913c457255201ca8b0c265012202348b05187a30e2e828f2c043022e08541258290a2c3151400f8116a2471d7438c49c78bea17dc4e3510d87c23d0a870c0e307ce496c09d4c63874608ec6318daca1bb419c4918022a0cf0fbc9c9505d8c6a2c1a828c36722b2038c17080729f0f537c5b34f05886a0c9c89184cc9d3710d423e8d55033a281448d8927111a0d4c87090ee9cb3249c0ce4e5196ce473459c4e1f84621cd26d0c63917d106660cd819906fd3396376879725ae364a61dce9b171530760c694e294bb089438d49a98ffe53d24bac75f21611b066d083688caf0a5cac841df939e208a0cbc7af221904563768b72813f17cc3608e591852008c08a87f7032e3e5432b809f0bf2077a32bc5f30a76008a0efc5f318522194aa28c29032e17cc4fe8c29032e17cc011875b022a1fdc0ad86c1255a1cf472c897504ba07cc38e882f0732141c0fb878f1e961e54784865710ca12e40d890d1046211bc60e8467032603044d481df14ba4fbca0791cd1ab929763078582935311bc5e88b5316422cec19390dd14b925d62f98c29004604543fb819702b61b0495685ff1cb2219425c875b0e7a09349be41df92ee25ec61089ff29a657fa0cbc5f90be630a40ad8e590d82008c08a92ad0fee219460e8197097217fc23787610e7a08c40ef932b26fa15ec300824d03ee07cc3c787950fa201b4171942102b6391c01195331352569c4ba940f25da4174afd49a996fa2d5c5a092d116e525d6ad38e21073225d44ff929c92eb246c49395ff2c063c12331ce1f16b1077e8f294d115921e3a0cbd2ad013e12dc2be89a92952419a08ac5f90be630a408a93810be630a401181150eb6056c60e86c1032e219433181df19ca19948b08975027a30ec93c8b6c98774c14a078c3b25da1e644844ce58be630a40118c1d022a1d6c33181df10ca) (ReplayFast.packedGroup 6 0x2e648dc8b1285970f3c1b340e7811602242fb92ca81170224228808b12760b2c3f386cf06ce1b5407346cf8fce0b2c0ad808b12762184433808908a20f941e786cf06d6508436ac0b71cd2106415986d48d9f114417091c70452459420c925f0d9e00840db806f1cd213043c980910b011f9e429808b12761f1c3dd84510fce0b2c0ad879510c2219c04480b70832105435f829708de00840fb8603190647645208b7f17a62f3459195312b22543c2134a41a75e21345058a0f137e382cac895932b29214e04482cb0c12087436ac0870bf64b2a165c08b12760b2c66480e30c121c5c30c42cb8596022c49d84510daa214c03987cd01c60acc88f4853811216c42d685f31b96013c8278a848dab022c49d886110ce11448b28419036e1b541b385f3226d1b5620c81b7079e4534416925f09824aec04895850be21cf48b542cb811624ec03682d90be61b3a045c8610112114441f82cb24ca022c14482d50c260daa045d5c303ea0b5404386d5031e022c1b3882d1d3d1b56073807306ce447c2d7882d0e310b2e34482f6811701b40c7911e811311441f3836701ba43240ad80d50d9e0d940fa82d510ce21841658089011a0adc60d808700e6023c2bc878d101a248c74191c68113058418484c10829021e0458089010e005a367c4511d790b2e430845107ce0d9c06a90c90d9e4b8422883e706ce03741b290c902b6035476082d500e607d416588610d9e3d6436a8c99238e3b4415b8c1b297a15e43c687d3148210542378852948329049b781609d8311448b28419095a058264cc45107ce0d9c06a80dd2192056c1b289e30fce08741128cc9059624ec28c85a50e321d6c83d810502c2105486c846f21f21e3236ac3e708a243241b380d50d9e4e0422883e706ce035436790c902b61b545d48b9b03562ed236ac3e708a243240ad836701aa1b3c4308f590daa3264693cb83157b18b45c946d59a4e283c705845107ce0d9c06e90c902b6199436a893b0f2a306c55e8ba70fae39cc56c8b14957b0f9c22890c9157a1a9422883e706ce03746938ec10cca199c49d879518362e2426183272bcd3b06352845107ce0d9c06a83651a4e218464c8d411d823594237916515b2471a760c6a51d821b3c8cd8de9172d3b068cd93448d9f0f9c367896e9933282c499845107ce0d9c06e83650c9a04f420c8309238e07d416a82b7297a01cc2d785ab009a3262693c86110ce114451b8a7f16e62dfc5bc8d2707ce43241b2815b16da07ec5b886670d4a466c5ba8ff90dd61d1c4258a0d141638bc6d188d312661c2c68289f703da1934324850b0c5a170429780b11ed92a16228836506ce2a148e380e31d7b3c548b24dcb88a20f9497d93d306ce414406d80e30f8242cc0b0808d036e0adc8b24d2790ce2bcc847909a99233d449104aad993a242c8874a1d8f523aca4f0cd3b1b9604242a6862a93273b045c248b189b222b23f7cd270fde171c39944278faa563a0e3c7bb20c103c6169828e808f306c4224041847621344e98a0d104a46d200dc14b038e11d435a80f1262222c200cc339084d005e64880190036005c0238041225232447108ec51326287443288671559264e75e899313c217c431a91ba9d7b131400d8019002e0104839858a93c3006400d801713c247bc00d80170032324402380411d7a44a641692209d7b006c00b8019192217e4a13804120e61b4c31d88650b16264a648cc910032006c00b91291d79503e03682ab24794fee6af92c128d613529f7c3db10b60e42967d2cf22114f3e29e862aa47748842ea855ca27f2e4433c8bd8986744fc5b4833f16a508ce1d78327041211f46a083371b56283471282331c5e246c4698431086630ac1ab86ef1865372e1f38dcb1f6e06c491d52458a7a36d466085d527c93d3e9228f4ea46f48dc39f53bb84461c5c027855e8c2f16bc1b581910c2e1a5a9c7c56d0fd21dfa663ccc710554e2e565809f15cd4df635586a116aa027c5a35375839e05b426a534596962d543ee8dc2a65701b434d52ef883a103a976c63515fd4b5e14f84028d8f108c3634f3d97b21a945d64ee19e7a2f622a3cee1173d02d654080b50a8d4b469768b52a59f2c142f8933ca58b18d457c461196da2d0c57a8b9116b218445c152798c762e3a08ac96b08fa045292fc419082606dc88b5003a00651249e7525d9eae4e2c1c1525b968e11f45b8522b96fa19bc5b652278e32148496551ff95b2473c07083e70be2186441785531be547965ec953b109546de8e693fb143d076e0c481ad835a076a167c833106e16440b682ce8d87350423e86c3141945863528b46a25b3cec20a507796ca2d7c4fb8b609cdf39bc9e7884c9e834f4c0394eaf9f4a41da743c635174129963d58a649bab06bc0ee4cb9844a01ca608c5210c32030438e81fb06b52b4610487550f52429a546c5210ece41fa4efc86717b1265e277852e8f4718cc15c47a198f6206c71482c504d24fb236acb850cce2e8a367c5fb2a320d92313cedb175a199c5c7460799de24dc303835b067a21d4219889683572b642d48bd10cd61bf40d58bc707b61a84313801d00423adc86580e1083a0da441b951913f20e3c72f890b10da192442c85611519189e37e83db1502038475b45a99d6e14ce86580e11086144e86184db8a3a18621cac7631ba906ae0d58ad91639))) (q (q (ReplayFast.packedGroup 6 0x2c4c00c8b96a9032e145ac8b11170e2cac00c8b6c9d5f400c5ad8af7165a2dbc5a28eaf1a8118465b68b59083e1842931cb7108ee2d7280ad0151661042e5b583391679010e08580428a4b14942aa4a95969a2ddc8d68ba694f32e5c3598ba490a7391c48d885324c5259e5928b4914f22c2a2a0c7610a7a21b442b882f0c5615047e2810707e11ae63aa87971b2e273c4df8c6d052e274444391a713ae22344e68c9d25362ce459391b908de11f45928327082610746d98a6d165a2bb454a8fb68b87170c151890712ce01fc35c94809f6b3ed44e85237998624cc41b864d083a04f420b4f4996120ee45758f5d1eb60e6458492371f6e3d22169c4eb1ed60b4c2094f6b9ed60e3a91bc4a509322c8c02d8b0c9fe33fc458d47118f76418c38886169bbb1f5c6ee4fa5a46e1cea4a7c477129e3e944db55eb8476274aaf4c04f02213da65968f690d56027c59e55dd9d0a5522088cc91244218ac04781109b6b1d9c6da853d20d6175491045198a3201ca4c7d3dd131e13f2059c0ed0165570e06e95c2abaf0c9c63155c3879a0d9a30bc617108956f604f8696ab6b1a946c940d981b2021a3e3c7c714b92f7629e8bdcaa3341ac29e88012441514605b8366997332e41b24f3587ce3cd2461d51902b63cec2c08ee50bb6230ca2855198f224f745348f3b11863b92301c76d00460f3c1b480650172396c3014a2d8ece040a2eec5dd037a005a4e3ca2d09a91f2e5b585f1138e2e843e59177042e2c1cab5871b17b21e5421595b5105e33744ff83eb16aa249c6bb8b7e8f9717cc1a587cb2a322f62adac83517b15466a8c882eab4f1c6438d93dd14d2543e27e85db0f1d1f2e3dd956b0e324f7453484fd0bb61f2a474c5f3138e568c1cc950f11d1568e15987192b2613f48af48e996fe10d43ca8f4b17a6304c502888d11d211bcacac9b903063292a8cc34b106221b41f593632a1e271a49fc021003a546439b871a802724fc1ab801306b60cf421990d2a00b1d2c44d900521a5181e1d782090e961bac6768cef1b821c2c49f859b0a16181a89dc23104762d541ed81090725347e1ed8fb712de347c4f0480b803a361489d85df1015521e3a387df290e2062073c08f01cd482e5978b29167a2c945968b2b0d6619bc905450990ee142444c50c18d2a064a7abc33f21823d5aac9c78f0bb61e422a1c7f90a852ae655c80910562104c18895898bf617e4ab0c78f0f26169c2c04ab9957255841b24ab9ab120f3c55c82b32a912ae62098419098206dc55c80170d921ff431585d70f25562675f844507c255868e38367083217c405b555bab123502aa4c5fd0bf6021aa99ccd919f654228c8c4352321421626c83e109be0fb48428414aa1f20bc26c84df137144ae255912aaa130c9c3aa8278a9eb0fb441754f1811e024425f523b967a43d43b0919b0a7a013c91d873aa9c3199c5d750f58eda20bc87a8b910be20fbc743ce87160d52b64338b7ea1eb1814a544ed5809a1db498a8ed5003e43d40478545244152a68338d1a83db1bac285850d005a368c68287dd13ee234ca42884b03da282c5078933137e382c32686491f9202c42e0887b120625a42b98797098631b46a88c748f431d1c99987ad0f41230e0ad86950116230c595943195b24782461d4ad02b62b64a5e815b0cca1a54a549431295a2b64430939129a618ec579863b14d6288c30d8d1b1a3a0e647ef94e1066e1b0c5068a0b1b56234c49981ef0c92193427c819f015a230c07d54e19a823f0aa69c6a5297952b656c815b17061a544308b910d4a2e2ca548b6d0cca52b44cc8c9d235a212c5a187dd29a552b657a83b103a21a9451d8ac315063cc42f485e71a3a2d0c23e91ad0d86284c077888d180652b426944c18832104c0db84c0a9bf0fbc49154d98fba3c42a69c395170d53462d28500a97b18ec57c44b1896612c400b54ad886631daa54c15b10ce1a52a48c6a5241947968f28bc283b30f3c83d808d0376097c84e4187830e0762a3ac5fd29aa021c13194baa8d70acc20c54658cd640868108eb2a89b1bd449b54498952129c00b53db8bee17d4043852117ed03c610980f127b5095e12b8f390e792fce2fb85f5010e08745f95441960e1f5c57f4e919d224f02a1cc01704ba057aa13c2e1045149363af924c9edb1fdc7b68ad48f13169c2808788a8431a94ab053d385c21f429e8cbbb0d4a2e8a988d13d148d3436686860e893b127420952fb8ff21fec00b52bb893a005a936c73d097a202a300c6010bfe021a932c667168d47be3eb8bcea37717d40434f4187ba3d0c22b8f408f131e2439d51b58b421e3289bcb8d0cde2eaa894c6371609395e11d8e56a23f027c5c9510f96c22dd45a58d7715f943e65ea840f17ad43665cf854715ee2cb458990bf9aaa28b49e8509b95f61d54575508f97461d5458a5061970a1d4c5c543f5abba0fd2199c2d3066541461e68fb693d71f4c4f54f6386820d0c43d856f1ec5413e0f9825c8e832dfc04f8b70896f12d425b8741002d3db656487929e2b1dacada4ed18d961b2400b4ec1807600f48d88a769d7b212c17d884e9d3f1d8c02d4dcb8ed6344a64ccb551e222d12542cb4f16921d1c5a54a41896e005a429c92711a61bacaeb47e7a17e2e2a0eec2890c2649b20b2c16503ba064a36ad41517a5039e04884c08117022c2fe80e68d9f) (ReplayFast.packedGroup 6 0x2e6a617c64d0c9205ac2788c2e98bf2b045da89eb011220c412d8a59173616a40d58ba894b34144257886c93d727ac5e9809f175229645608bb518be2cdc0d58b9b02124fbc4f04c5f963a2d9452c8ac1176a2de412d8019177d296612d8e79124a330c4f58bd3013e2ea40448b791b9a2d924f5c089046b211c35e408996f2096c5e8823517362b6458e8c5f166e34ec044886116ca347c5e98b4f067e0e8c4f5869f0d4a29645d44c5f97a221845e9823517362b6458e8b79075e0d2c12d85a917521a946698337169e04241ed8ac1020217c41c88393262a20bc5da846f046201243a2820918be213a669cbd110c22f4c12d85a917521a9411a8b9b15b22c745bc83af177e27ac08483db15820e445da846f0dd624dc9af49eb97a62efc5a7933b28aa369c62445a98be6008a190c3af147a334c190423597a208d42d48b36846b3adc1a5861b04b618144f58bb51b0a0f6c68e882f10c22c743a28bd325d20824a088101046a21845e98745177e17d40438f9705661e544208c7b0826269c2378c9d109d040600e810120f53e5e04382b32b261e3c406944f210d08d61048bd3177e2a6c5298bc7275e38fc7208f9d046a283419e8e2f1b4631ec81d91830b36003ca3d4d85969e0cdc12d8bbf0c3627ac5da86eb10c22f4c99d917520e527ae5bc825b177e45dc5608861163a2d3c99d8bd325d208eca21884e84b727ac5cd900904b62f443168b8b1c4236141ed8b4f1f2e2ed4948c5cd249714847c9c83f1f26332212dc25b10624776804886ca12b118c1b34f9793d6096c5c592e916f2537c58e83af04122f4c5cd81191536294c19b924b212a10cc17b8ba9235a45d43618a0d0dde1bc407b891b10ea3e5c1ab50958412371c48b8c9d235a41ce2f98ba89bbf0cdc10490008e5310d419b8d1684b7027c5d489eb173621944308b7917a219ac3948ddf07b63654257825b1d061cdc12983910e8a2ed442f8b1d0356092459b85d91aaa42549d94ddf969e2ea45e8866b1bbe537c58e907313fe246c8cd8b37086a371c0fd820910262ed2839cd55106e2cdc20e90ca9bc310d419b8de09bbf27ac972425b9b2a12bc12d8391020a3f1483992910e751ca64308bd110ca2de45b2809f175219ac3918d85067235544ff8a051236249c4468ddf176a3a0c8bb839907b62c742f58b4f27d607f43944ddf813e2ea44308bd110ca2de43358b651b0a35544ff891b14fa537c58e4d85a3362cda68bcd1706a527ae22394df1c420e641f383ed13d5319e6ef8d5493d72d3c4f585418ec233e4430854093d72cdc19b8bd3249624363b0853d13d633e2223c3db021226b4aa441bf837e111a195c53d1b0a5522064cadb1536294c133834b013e2ea43358eb313fe2804502891b09ca22346338bc71a360e641f783eb07b22c045bc8b4f29ca18ec0e8843523ba371c06480c317164a3c26a81fb1ac611ec23c832b102631c44868bb511fe439c1018c750f09319e3b6882f013e2ea475989ff140a223448d866b0eda2a6c133839907de0fac1ec8b0116f22d3c0e88435270a0cdc26a835321064aac1628bbf10e647b24fdc86b1066280470589fb224e4c3a4fdc86b106627fc71792eb29661c1c384931113f2242c50084e51c160824101820b162a2c3c58d8b1914de2abc9c79529086a3ca43ea85e91d1a319ca83856f2c36143c31d88af29922bac3538d51053618b44fd8b0b2a5658762578fb6ac37254c4ad88ff1146017c63a86a70c3d586656c96178c6a2bf2b0ac63529c1584e417961187d621b234cc69915de2c941d88b40a6fb4df45a2560f8c622e82980c09f21b94bd61ec8e76a0ab2de45e9930116c90bde82a85f30046027c17b919b15b24bd293fc06f1cd249fa82ac5f320a958362f9815aaa972ca419b954aac17249c46986f329fe2d8ab04c30d04c5565e00b9589820e18aaaa5cb0f1e4a2dda961d2c300b608ec58652c38fba4b0a020c72316522c2459e901308fa010274dc337075e3a6aa9ec33708fa3892a97c3af182a10d456889fea83f507c5e15511966a2ca459b91b916615386acb8b06a81b5034579952f15d95036a0683b507622c3aa06cb2907762c2285ed0bd08354fde02d8af0a7372be4833c63b170535a65be8b0516a62cec5c7951116d1338e21a8d5513fe246c6e38fde855f55241579588910b1ff43ff80168c4717f42fd86230d964fda308d4e1172112ee5d486a528190ab631d8b8a850b17ec66e82ad18d6219c3b48ce3108e346c142861109760c34a9e81f7110a1302308c2ad1a360a1466e87692a9207dc3088d690e35338e2f887691bae21849c942ad9a3a0ab430885fd010d18466358cdf0c22391c43387691bae085cab5939b0aa24ebc7378a0d11a61bcc8eb4699aa96338c59446118ed2375c2f88867074a31ac0118b2b0c22211c2a845858d4a39f22a8c86121e90ab62f88c6b0046219c3b48dd70bfa021c10b81f9025255ac38e871b052e27941568d1b0206147c3ca8841051e218483385850a92154434c93af2c0e005c2f1869f1c82282c4df960923ae56449cd5609970e56445c4560782a633c420a81bb0c5531ae29e8c6b2a915816950933498e315b4638560386722352729ce53002d4a5e9939296ac0311c47ab55ff8d4a2e0aafecb9717e22e629e2d3c5172157ee9758936abeb2e545ad8b2d16de)) (q (ReplayFast.packedGroup 6 0x2df45b786a1204117f60d987bf1e961c5c1138e030bfa1ff429c95c718dd17f600e802129aa005c98b91fe82cb2cbc5d68b4716e2352450d411f971e2cac5a1872916d903a62f7938110ca17bc13281b31e961ef43dd954915821d9c07484af2b2903a62fe80e9009e189c34a879508ce05940478fb32b0a36e4784855f0fa6141c8b592ab283642dc4ff8a0512f622348ec8f170c1e047c5768b0115d6563457952ab96fa0744582516ba81a189c8b58bd116762f0c5908b7d16d20c9c3a7841f287545aea0d90b714022814705888d23b23c5c31d8b0115d6563c57945ef8be245ac2f7523793fe23e46cd51ff82a632928ddc63515d945ae56087670a42450e02790c68bdf09940d98f4b0f7a21943b38ec50a420fc47dd871d0be217d406f81f50c3201840c2946b0bde155428085450bbe1e4a85bd41b10713c362c18b6c924311c44904dcd9e1a2bcc58783a9168130f65e88b6516022de49f58921175121765a28b9f172e2d6c58990b716dd099613287bd1b22450c6e6885d22b630f48b3821d2aca3a1499f8262987b1ffc3fe878b187a005a42ec85d105a1c4a8b3d5492219217641783e1073236446e6914304ca06cc3de87bb0bde459c2379361009e1e548b593bb0abe17c428386272376473430780c106d6107442e8835140a223431d8af115de2bcc58091cb15d547365c78b8316b22bd44908b6ca377189c4bb897b184227fca12883327c5459e3de8265228620bc1f085ef1b22373402791671ea2215c8b586cb055d459e6c88dcd009e450c13290df10be1ffc3c5916b2776098c8acc1f92a9117be2f785d326c2437a6e6c3e71b9909961329143879e1c4c69251138d662d1423e8b6e9ff32c8458892231629317e3a78e3684cb09943de915b18be3fe4aa48e33221b4b2c2fbc5f723753fe6159821d13724cfc2604c5f87c23732132cf4b04ca443462f4f638d4a2c52132c7bb03661e546c882651b9b1c4c417426587320f841e7900326423d8c7fc90dd1b9a19bc5d48b150e9e09926e6d43f1b9909965d48b1516ba2dc43ee8264a1bb4adc5c34ff990664acc4ff8a051ff2249c4468e790fba2d845a591cb16310f16921862707893d8e5e193e31b4e507a529c74f162906ce52985a914a606cc7b1908787c23a0a7b1c09f18bf1eec436435d84621d0a0d9c5f31ec60d749e087950f76027c62f835d036632fe98d8cbf210d42660a18b3ea10f2dac5c88b0716462cf41da80cb239932fe9ac863b197d06ce3dd809f03663db6b08892286bb3d8c0d987bb18be0d7448fc09f23ba027c98c435d9ec606cc3dd87bf0f7a459c7b6835d1bae2f521aec09f06ba43745eb435d8f2a1eec62f94ab13f232743de87bf22ce099c3918ad916ce01347e38f1d16a20f5c04e9143123e0d748894fc7813e526a7cbd143123d3db656c8b389ec7027c3dd8e109d6f1fe491041b38be6317c2fc81b29cb303b475a4dcd96b22e2c5c893c516862e1c19f957a997f4fdc5764c5fac1a294e04f87bb10d1247e00b87f9123d29465e789eb8c721e8c5c547ef8c361a843f792e8939729c47b648ab81ba44d23f9c5f50d220a243e193cb0552564c2c047ef813e2ea2196c0e1270d096e7e38a0c835719aca48410184b604042d48ba8820302241f690990112219c5e8866b0356096c5df8101169e21945e98337098a2a6c3758ad9163a0e741048d17087624dc3a5823b11ee24944da8a0b04f2069ca4487ef065906ae04483ed10ca2f4c59b804502022d3c12d8bbf1d8a219c5da8bd10dd61a947ba932f088a116432181ab238e54742228419093a05823d9c1f304c106ae8508f7516c9040604483ed04b62b045da886502022cdc56c81ab173604244b78fb7197e41ea080cac1176a096c5df8d1d163a1d2c1a5808907da219c5e88bd30f662e6c35993230cd612641c78101046238fc97285f5010e07dca11923714151ece1f688670212340c992408995b2022218dc09f0cd62ea2044c08918be027c5d4866b163a096c5df88ab176a1d2c0448b790f662d3c18d847908f611bc62f809f175227ac11d83fb1bc22cdc1f38dcd17161fcc08e841d14a20d923f9c6eb08de027c5d4884715b62a6c52989ff13f2368c469890b159a341c3e985c910be220c453869f13963d8c3f94de187463782455cb790f662d3c18d847908f6022462f809f17522c741d189eb07f6096c5df8adb1536294c37e91cf166e10d419b866b27ae355468b89ff13f207ec10281fd1026246c4858b8b1fc2031c46986f52afa21ec46588a70ac6446218dc089163a096c5df87b3169e08ec5bc883106362cdc21a9133124a330c6778dc703f608245da8813260a355218dc08918be027c5d487b3169e27ac58e8b7904b62efc56d8a9b14a60f9c8e7882f176a1d14335831b22b645641b38f3511550c6e04f806f0b120c6c20e836706ca22ae06a91c711550c6e375823b074620dc4ff8a051c5e368c4468add1b5a341c26784cd0b92073c18d4dcd87ce20bc3a291cf1062432407091ff083a456c54083690b6616940fd915f1079361672c913298bf1af404447b398be2cdc044883115822ed41ed89eb163a2de412d8bbf0f662ea4669c09f10d91ece10483af086a1d2c56d8a9b14a619ac6aa8d1713fe27e419d833d1c5e246c857914512162b741ad87b3185e1a943508bd32c3a) (ReplayFast.packedGroup 6 0x2d9c8d389f3111a125c20e89f1134227a466183bd0fa60c9c04f8b5d098a28cc4388a1d25d2362c3ca87ab0f5a203c42284430cca05cc87e90ff0dd14ba653d8abb06de211c8d389f3111a125c20e81fb06ca3e2e1e6948e892f0ef419392a509aa066c24b4c1d8faa2d8c3e9809f16ba13145af886116d228744ff952f1c5e2c9c66c83cf03f635f460e836897fb027c5ae8b3f07460c9c5198a7b15e228745008a051c16223471b81cd17f93c8666f804f0ec214f46928110827f2d9459386050c763c845788ad907ce34ec8cd8ec50e8a2d840118b5f16ba1bac33392e916ae3e2c4308b6923021434285813ea5d3219c4328adda65e2da209fcb5d16be34ec3a28b0d16ca28cc55d8a7b098a3e2c4308b6923c62874a3289ff140227e47178e0b1216336456e9505084e19340ff87df0fc215cc4b6805f001e04fc4414f8b96d6347c7c54901920208742fb52e58f5a10c410590a5183d4b5e3f2847f10994ade19e80c706ad23ce4798244a557403c384870704061422950c755064e357c87e92051146299471b522b8df61e028ffc33f10f621dc453848325ad47d6112851f217147967948645106546de12c85f6a33b5214ab84c2f805230ba3d0c05d0f4120f6418883c9b0b0e6c6c24eaf908e3aba8c8c6eb2889453e8a78b60a2d3211ca2a5159873654f28a1c6eb290d31661a58c58a25f20c4a5950d18dd64ff2782c3af1e0943060dc95c4a16f1d54a49505b8e9e4e724e5c7f71395404e379938e822b0dbc08a465f82b2197a806c74726651fce06d87f282c71d1ca86415d8fee1e3206dd5130c01021e06d808682ab0554043415982b2021a069c0d3010d035e06b808681ab035404340eb82ba021a05fc0bf010d02e605c8086817b02f404340a5814a021a00fc01f01d5058600f8160803b00740b14ff9803a0582089c01d022530ee5c38b590fce30ea7b5cb150cde2c42745d22b16e1370e6e183932a92576c95083911f1e4c9a6e1c5f102123b147484d63a9e212fc18882ae99c718ac36586c9055d1d465ff882b0ea22c72633c21d2a91286e3dd80c31fad26a6048808d0c2a26a2132cbaf16aa2e445bf866f066e0e6c633411f82024e12061ccbf01961da43dd8dd72212337406140c99e7a4792061c7bb036632fc31380cb0ed2375c13287951a92219406194310d32099c06491db23ae286c5008a051c16223431d8a6b15de338c19b936b23da031c4398d63064a1b9c39240c381961da46eb87950f7606cc1328cbf1a92219434c862704ce2e1c5958b8315062d0c57a8b6d023e3acc19b81d126d627e450280c3111a358c43989d89a933c1c4364cbfa7b6032a474cb2f00b62d7213ac84b277e4c720c4c18902fe51aa065c0070bde001625c82750f7606cc00282650f7e3d2c3de879501962f445e18bad164254ec98d874f11d24ec44e68c9d1e2221345cf846f2b2a5522474c3d50932515c933817f1ed613aa065c4b9036609943ca80cb165e404c595922313f232746e140cb897209d40d9879515821d9c47491d7197e2c745808ba901960ed4337922313fe25ec48d8ec50c1e0f542838b790e3a07ec8c84cbf8ece2b040d98f4b02ce1eec3ca8ec507320f5465f874f162a3fe45758b0f0cde27fc065843512f6246c1ad900d0c1d32fe3ee8ac1009e32fc6098435147227fc4fc8e8d1d162abc5138a6f162a2bac4bd8c9d0cde032c307905b109a164c2408c76997f1f743b38ac11d8a0f545798b71019619bc911923913fe17944bd919d0abd23a613a84b90f2a2e2c5c38b110fba1d3c51c87a516d91f2e0808b00897309d40028265167a1eec5ec8767078a3b1447487ca878b2b049c942758f7606cc00282650f2a001c6a484b90bde09d43ca81b304ca1eec00280071a9212e41e28ec51222136465f4eed93725522725cb152afe2e9213acbc5167a2ebc5918b55172219bc19b839d106609d462444b997b22cec5e18b53164254ec25c4d499a9211bc003800504ca06cc7a587bb0f2a24447258ec5197f552426f89b9197d392e488912f0ece380c7dd8517010e02fc273cec509ce137c8604d49800e17be3b38521122217c48a144b9866e0e74af54165a2d22f62074d58d1615001e3dd886d000b09940d987bb0f2a17bc31380e902ca391c3b3882f0732219488283f127060404a0d90b713fe2814493888d0bfa00143a78b0d16162c3c72587272a99001607481650ece2194132882f07e21eec882938328361e540d985ef0c4e42dc1cc89ff124e3c347238d1703f618b49fa89f9121624c45008e0b236e031c06084670d2a3d2c25c8007000917f65a58b1916ea438c5b040078fa6024404682ae800b391ca0d8d1703f61e548db80c1005204040b387711d1654147e4881b0bd2179c36d82c51132220444f88cd120e12e4173904b28ba47d40d0815118161924002800714c512e61318ed10bfa217c25c90d1036306c40c945fd8f1645620b2c76701d217bc13281b31e96059c3dd8795105e0e6443283f1020217f438e851728ea55140b2862700c6352450dca1b1d662cba6a4d1f31402382c4ff8927005610d47608d490c5a2e1c5888b430e9e081462f833721aa3bb48164d49940a22345008e0b172e2c4c9ff86e718bd0596313811f02ca352480c516b972e1d3c5894d4980c63acc4ff891b0c5a2d1470e8b2c8e53)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ef4aa78b1aa1db060405d404196522ccc5928de3008143865de868516ed26ae5cc94f71355416e3cc905aa1071f84ab3507f883a10ac209800486230c449d050058f52462a7c5c9b3084d3e1e4188bbd21ba37ea774c2311c2d3b9e44789dc95d32ba43104e099c12001275bc05b16513ac687885f722be0acc620944f002e4af47354e0d9b2e376e6ed8f108ef319aca32877923d937862408ee89b9f0cfcafd4cd78e620be43954c87879a43225b1d17d106d035e06b8136894718cc31c8b630be2128a641cda7111530060a1800497fb3004aa447a78f4e1e7ca534b6584b255225b1cb990f3e2e52251cb890f3e2e12250c4a10946005a5aec0e121c2436a05dc0bb036a3fe205dc0bb036a05825add057071d2d5e1d08337034d2c9e283921a95e310d408e4579800a3e1a09fc70321d900162bc8b59000a04fc59f890526952b763b08dce932b1d84223853d1982013c75b413f800a1d8409f49238a7a0444242804e8db33b146da83eb009d04fe09f86d915e104fe09f8d3b164d04fe09f8b6910ce26545ab839b027e2da419b836f000a21845b59003121904fe5b2813f16be53d45ab952f161a0fbc4918004932b15e4a16413f800a40242bc813f06962d645ab800514662aec53d9177161a3a6c5b5862d0a822d6a36cc5790c762d622bcc57915b91aee3ad85210ab6157c29d89f08af30014482800529be2c342bc8b27027e2cfc723839d20122d5c35d8b691bc2506c5fe8b5e8d7700148048b5729be2c344308b6516d6400c193929116be1aec3aa85e70fc6383468a46bb967e11f400294df161a2d941938579164e0e747238a33157629ec5af92c922b210c417b8b5d235a1a945078a131b56382c4468237254115e6002919b15b9125e1e78259071e3214221c1bb022504fe5b2813f16b2125c5b58579088619a46434579827e2d643368c86892f027c2bc8b5c8887110c5ab8995027e2d643358c86890b0fac7104443908e04fc5ac84c510da2b74002813f16b238841cc84c5108e537c8cd83db161a2c9c7238b3f20060c9c24284430bce1f8c68a8a0f1c16208440f87550f2a17345af4443800a04fca6f8b0d064e20c45198abb14f6110c26984cd0db210c444c8c0b046e36aa221c94b128e249c64e90ef235a08dc2214485800a357c4a5892721de43541188c8316b5089e0f98226827f199c17b8b5c80cf1aec66b4005890a2d640118b5d0cce12145ac934b00ce24440028b5716ca2b64586832700ce2b0459f83a30ece12140118b5d0d4a1b7469d8b6b10c22da4a0e941b138d00160338ac1167e2d5c5b28ad9161a0e8c5b08767090a2d6469d813f1c8e125c5b4941b1a2e3c940fd8b63000a1c6a2f7c7671a2512162f7848500ce37ce56085d18a421d9c027855f0ab617444f8d5851a2517be03385ef1d8a14843b3914d20fd17be5b08485161a2d9459f8067164e27c45b586850bde2d5a342c7dd0d0927c62428b0d167e2c9c1ce8e4700ce027c5ae886110ca2da4a0d8df2890b12144f84df38cd62ff668b898583f6204a242c48507de4c0a2bcc66b22c5121675880679dce2d5c033857916be21842428cdf164d019e5fe8af116ca3b9c5ab8b6116be2c343a58579013e2d744c2886100ce2da459f8a1d23d608ec1d189ff11f217c46cd80491be52ff65b28ee716ae2d845af8b0d0e9615e404f8b5d02320eec430806716d22cfc50e91e3047654cc500820729962ff2773c8650af326142bc8c878be62d722bccb61265e2da44338b6b16c21a945b287dd16be1d1c4c28a33157629ec5ab8579141a282c5078da31266382c7ec8add15b22c34a828327291217c43d6879710422d6c2f386e123061924326857312da017c60ec14111052b76578863513e317c45ad4985a69a30745b58b6116be27c45ab8add15b22c344c28b6495bb50b460e8b6113e22cfc56e8b571a3e125c5934c1d90ca008c5ae8b5910c22da43378b6116be1bac55d8a7b16ae3b9c5b291e315ca1d1c8c089ff140228142858da31c16223466f8b0d2a0a307419387e10fbe2cfc1d1823b1abe18b46438d069dcf2d5c2428b2693e34cbc4cac86716d11a161d7833708fa57aa24bcb6506962d84262802316ba21845b58579141a125c56c8b5f161a2b041d78b3f1c8e4b0a2bcc6a504e9125e5ac811916c22d943a386eb0dfa28cc55d8a7b1c5e23e448d900d15b22c348f483af18564adc3859005019a004a242cb6116ca1bf45b491e3086a3054a97950713fe28045028b0d1c5e246c6d18e0b111a2b64806843506961d1c5198abb14f62bc41d88c032106347459f8e4708f63b9c8a192ab1815110e45189950d09062e129839682e715e4918406796be2d943a38267064e05cc0338b2708862da48f1818b1d1a274420e8e2f110e33648d381fb1afa2d9a221cb2716ca0c9c13384c50e8e28cc53d886116ce469c1de848513de27cc11882391c162234a8288210f5a48142378f8b071d019e5b2832704ce2d7c3a386eb0e460ebc8f490ab23c62da44308b670ede469c4f489ef19da382c47d8c550e16208414080670e5505ce04f8b5d108e0dbc5b28b5f0dd628cc55d8a7b0fbe1f8460e8b67234e27c44f989a1111a125c20e8173086610d46d88a6516d21e5440788a3108a1994353949682e72d943ef87e1183a2d7c3758b2714f62aec5b2836f108e) (q (ReplayFast.packedGroup 6 0x96488640a38fd60bdc7fb80a310c22414a965011896e49da051ca4f05ee3fdc3f58bd9120a4e4c52787eb10ce2dfc87a8b23120a2c1c1dd82ad064e013c5e68ee91c420f3c8088a8d1a863fa410495ab1362001447e888d2a1229b43fa8231083a11bc051513190c22eb27fbcff710c244c43f582ad149e2f345aa90f51a862c8c37687970eaa377c59e9159a3364172898cee90fd6293c13887d31f2a2ad429b90bf10c22e4487a913106964d8c7c38e030a3e02fc12e8f3b061144c69c891cf16793fde3e982710fd63ba47fb8ab500c642fe29085f703e61c727fbcbcb0fd6388431a8b0515b20f9c8b94f878e3a07cc7dd4ee9952a1faa771c79906091fae1568a4f0fd63b8c43091629dc70ab452787eb1dd221947714ee9855a1f5452787eb013e45641388865232e3ba48938ff7086a355457f89ff12363e1c41783ef07b62c6c5a6952f1b8e26148be4f87949e0ab43f58865232e027c8ac8ee9224e1f547fb8aff15b2066a774c2ad0faa09c47748d3b15fd3ba615687d51dd218ec8984ee3977a3e1c57e8ee3288d3e1e85f8f8707de470285fc2711a76449a7c3cb19055a2ef43ed9197149e1fac04f91590fa610d46aa952f1e0a0ebc4ff89f9140a45f4237891b12162234a0181cf03962b0458c8a9315a6292c04f8ba516960cdc51e885f18e21a7c3244ee3a32e293c15687eb013e1f548ac8afd1dc62c6402790bf224e47041e791e30be23e1a8f1cb4b055a293c3f58afd07760c9c0e882710fa6281444691cb09aa134c5b0841d08de044462884150a6a14e4adb80be9dc70ab43ea82711bae3b8c57e51c184e220ba8accf2f0cd61f545d2506d9aaa477c7974ff7966a2ddc6aa8ad787622b5a771c63b0be23b8a56bca03140a26844468ad69dc709c43e98cf922612b5e3e9843503a24a3c26a846f102a217c34f86e8855b1f2c31a8b9b0be20ab2527ca4f0f9618ec31a906d1dc5293e4238271149e2b5c7fac82f07da21b256bc84728822b5c31d8ee295af211ca2087d71dd1293e3eb8ad7108e293ca208ee98c6a17c45cc4a4f85ee470442393af04e21a944338ff50fc61f943eb87d3105e537c1cc83db07ce2c6c5a69011149e0cdc7fb8ee91b552b5e3eb8ee32a8e4ebc54ac7d31981293e1d78209064e2b5c5278a97098a2a545a6896b141e284c8ac8e0b111a10c495051c197521f5c5d3427184e21d849d7519796f22ddc3ea8b74a2631f9c5c34271a2622184138517d97622ecc3ea8bb4a2f3107c7124c5f96e219ac5be4b5d87ce2d723f5d53117891fa60b88d8284e31d143b087670eda4ebc975916310d6317c5da8101178e2f4c58e8bbf009e1fac3f4809f175209c45a7823b10ca19ac3e58adb15362de441981d113fe280c7178da313421c1c31a8d070a0e149c277852f0aae258c2f288830d4e1ba2138cc5f0ec24ebc5e99163013e2ea4335876d163a1d9c5e387cb176a21ac3a2886516f220cc8e081d1077627fc5028b371c5e231444683cf1bee07ec1b483650182107453684cf04e211bc8cb812298bf1d9c435876122c64bac9d7876d0e8a45e45e68bb3177a2c6c04f8ba7143a27fc5028e2f111a1c246e081fb166a317c43283cf06d235f420e876d16362ddc1938a6d15fe0cb45c4862d14b22e6262fc761177a1db458d87671766027c5d38a1d13fe28047058da311f23cbc97587452302141c5a6823b0e62149c4328b770746317c193827f0bca01242ab51798ece21ac3b09163275e1db43a287d50fb62f145d88b19013e2e9450e89ff140228147178e0b111a51dc6fb912703f6081c8bc8b4b10ca2c645498a4b16ea0e8c1938e371abe40b40e78439280545e63b0809f174a1d9c5d88a1d140a22343b68b19079e35f41b4841d22f22e5c4328b75064e29b457e8a5994b2396a8bcc62d170e0cb4b0b516397862f443ea8bcaa2632f4ca988761178944bea9d8bc2a0ef27bc4f38c55193a35bc60b9076a1ff04247db907b0566513c7c792810bb21e4a86ec75b0e3131ce63985729ed71f5c67b4d4f8eca353a7a6c13d0ca11d0635086ab0e813ab6068800922613a2e35886b5114d3696a6c8da51a093a263f186b7193d1ca65b98b7d16f2027c5b88a1d13f2242c4ff8e2f0ec233045b786a10e5219342b0813d0e7a1cec29d919b16e63d345878b7d165251dc5bb8a710f262a7456489192aa6105230bc75b2a31118614484610c2d146e28d871e8c2f0a24344883f044a185c38f4d9d8286056c00249fbaa3646b2020cb331612211c59b874f008107f631d87ca83371c8c21a84c5069620c40cd879920b63b743ea8aaf14de2c447b589ff1b3a38bc443912f24b20ca43a38cd91e3e2c7c59194c905363a2431d89fb07b62baa0cdcb891d162c6c78283af086a13145d3811d140a2234756819b0e9e331c5e489ff12360d2c391952f225e27e454b8ad7149e4ee40e78ac1169a0cdca608e1d147a276406381fd0dea10d4abe8877210627126cec9ff110e49643cc86f320b62c7c31d8aeb278e3672745cf6b0cde2ea482d8ba69c4f2f645bf8bbb17a654bc59149b3a65a4ebc8788f6b1d16437419389b30cde4c345a1943f171211f45f887990c8a153a4d9cb47174e502c4d98e26a1e343c45a08b0b16962d349cf9179084d43c6878930908fa25aca1e90f6a1e34ebca2992b3141a1e644938da316ee) (ReplayFast.packedGroup 6 0x3f442647a582fe040405182ad0daa2e3c3bccb8317121e640d5477382fe1a94333877323ba1de494c8bcb17861df619b8f9c8ef32b040808ad9122243c23b9c0a3239e2cec91281aa8dab20a4011815b23363db448f46bb84ce0bdc0bf88670d762dc456083af168e496c19b8e4b121a2af235dcac110ce05fc37e883101460f1433386a504ce26f45068a0b141e284c48d8da31266382c446864d0c921aec77e8be521ee15a42b786f30e9e5214ac7833b156e28bc19383af256a4dd43dc46bb94962b4c5498b4b26122dd419b839d13a60c9c11b8d5f146a3f8463843c58ece199c0bf86a504ce028c74183990b06016c4258005141a282c50989330c9a192431683c51689160e29e924527ca04ac8728f8e878b04f44938ec1111a246c3b3833711a61df418e83c50a7a2434aa4873f08de464a1e2c34b066e4fe45638b6f064e4dd451e8d5f18e109c68b5931282ff2f4c5e6817f13fe38bc1388b3d0b060bdc87a8b231fd22eec3b383c48b0709c459e817f13f22f342c18b230d7634741568b5517760cdc7b046bb8b0652a4591458384e22cf45e68bd302fe27fc6d18e2f1fd22eec156886d17a61e944888b552a6a2f9436c8bc4855b1aec3bc427182fe27e44858a0109ca382c4ff8e2f15ce297c5538bcd17a6028c66f8b230b062eec3cb8c6d19ee1d541388bd90ee637dc79383e103f607fc103858d1d7e001414f940b1032179c1568605203a586c16142ad97b21bb43cb8ae714be2a9c5c8913f115e20bc3b08023175e1a9c7bd427194be022c00280a3179a05fc50084e517a6160c5dd8c6d053a0bdc5d78cf70ade2a9c2b48ae705423e2466f8b230eaa0d2c4fc890b055a199c302864d1eb2219c91d82710da91dce5e98d9716fd160e8e785830c0a0ab43bc45838ece337c591817f13fe368c5e68bd30b062f145f28d2516a9160e5c88cdf239e013c5838767248a583a1e2c3c5055905fe0bf8b91055a1dcc2c187799d8a21b41f585d08ee705fc15685830d771d9c7fa458382fe2e445e982ad17b22eec50e8316855b2e4415685830d7643d459146bb978a2f34051886717a61d3c3798b7f064e1aec5dd9233130a318a35dc797215614cc59e458397220ab40518bd3179a2c1c87a8b230b06013c35d8b3d10ce2a34acc8b7e8d772f145e98b230e9e2f34051808b10ce2dfca0a83bb03a234943b38bbb0f2e206ca1d89d1083a38bc8c48d7c8b072f4c19394ac855b2e443b08bcd0146219c15685f129be3a1a156cb7f17a62c8c15688db009e17c42fb8497167a4a6c35d8bba855b2f4c2f88b2316fe2e848ac8b3d25362eec710929107e105fe5e6817f05ee0ab41e2c6050b0643d41e28bbb10ce2f345e98797178a2c8c3a780a316fe1b548558b3d011609c400243c5a1ea160c3028867078a1b565e286d501164eaa2c1c0a317a62f34302858317764e4c710955f20d636d429e812b27ca17843154583a1ea2c8c2c18b3d253652b22c1d19b27210ab65e9917b17b105fe3028773179a1d9c5dd8bd30f2e18140518f6f17b21db4591817f16aa1d845e293ab2712022c002417f8c0a2eec5e987970e8a1d845e2817f167a022c002886704e30f3c5918611175e1bb45e9879715ce297c5538b7f1ce627444e68e2f1ef61c2434f8f5903f62784032417f96462eec6e08ced139e219c71840a39dd2293c0518ba12a82028c7748a4f1742027c3f582ad04e220c44328b6f02fe2d1448285831a4a43620bfcee90146293c5d0809f172619ac1568b990f321f643ed87eb04e21f4c5b7817f16260c140028f1b0e7a1cec29d8b1307460c9c1b7809f172619ac5cc8799150e2b1c12e801703ee065460589550a9218148cb8b951fe63b247a7935d13f20014161890b262e3d3420d4549813e380a0bfcee90146293c1568ad916de2e8457b8cdf013e2e4c3358b2d15ae41b2051c0a31062152443687eb090a05fa2a4c17f0fd609c42c191c107de45cc051817f23820f941f7809f055a18d457f8af915da1e6435085488b0712dc97a417f814605fc2c182ad149e4d9c3cc87788e53241496545839dd2293c2c185f3013e4b822c1c0a302fe3ba43f58a4f04e2160c394477990ca2dda394cbaf10ca2dc22c1c8310fa619ac2c191970ef2219439493548ef320c4436900920b9160e7df93a282ff028c3f582ad149e05fc58d8b23013e2c542c18b0b120a56a22c1c6a10f3218d4575919b1612152619b8778835b380c12e417fa2c63fdc886809f01460ab480a817f0f3218b45c4417f9dd23fdc886809f22c640543f5919b01460ab426282710fa635748be85831f2a2ad47c392b91d4a1524099817f0359160e051910d013e3b6c4188ee90fd61f4c8be8f950a7618b42c194cf1e36380c85d4d5daa5e466c6ae501581460ab44188ee90fd609c43e98e21232e466c1cc886b22fa54bc5978f69156629cc59a90150cd651942b78755064e20cc4ff8a0113f228147178e0b1216223471b864d1bee17a446980b126ea00ba8becba31f0a567c3bc8bb2a2c73fdc886809f098a028c6e6917d22c5465e85f8ab4a2fb19ac9625163855a0c9c051916322e718d45775163813e18d45558aff144629ac57c87db0fb21e646fd86a128ca28143bc856f111a0d0c1a08d5f18193c6e048808d0c2a3c6a886c0a3098a1af27fbc7eb04e23ba448287d30e7a))) (q (q (ReplayFast.packedGroup 6 0x118e3b383c5819605fa0cdcb7103362e9207ec0fd24450e265808b79169e35dc5cd43178ece4912132d11324b5072606c886c837f3bdc5c0417f84ca1c6a06cc767004a03640bf81bf10ce09c40e4831715820f14020838916323d8c585877d16350e261e2810115820e2435d90e116990f1676287670b050e26762839916da2cac5a1847d066e1a144868b86862f3b143b38271149e013c1f88db5078a2e2c5c48b11170e0c5c6d18388878b15ac3b38271149e3b140278db507e20f146d193b903fa475c1c4c6f30e9e1cac2938c910c56157491083890bca17b479d841314d21c6c3ca95b31e890f1650691d710961a945d48ba7062f28344e8894b0e9e433c2c28e7d1f924ad45458b7114862cbc57c86af064e109c96b8faf181620842cb945e83934b2c0bf8f59004a1d9c06c8271149e219c56081011fc6283c5098e0b111a072418b8b6d16862c44595847d073a0c9ca5a43178202199c58a8ba70d762cba0e4c76701b205fc1388025149e0722138d56b0f76099653487192a1e1e420e4cac1020205fc7ac886701b200947f18a0d1416284c48d89271b4624cc44681c90c5a2cb45c98b1317320f1413841c996da2d0c5618b8914762a0c5888b2b17022e0c23e839d066e44cc86a83270c9228f411b90fd18e106fe06c8c0082ff367406cc2f70ece1f1c516846302fe35f4045871d0a2e0d941f0836b01b21c6c3ca80250216293c00291cf009e380c6da91d91cde283450789271b46582c705950129fe0cfc87b8427161505fe8e7821d2a924b2a085d56b0f764f7438c84fd0a3e145c0488ac514290096012817f01062e4408591cf2721042e5918bd3004a1d9c0bf81c910ce2dfc19381bf0e3607ec38c85170a3e020c59e88c30c22001408595a7083e38940119003120a4e4a0e4c0250ece05fc0df871b03f61c6428b851f01062c8c5ec913f03922cf45348265160e0ed42f5800502b62852132c17f01062f643b3871b03f62b0436a891104c907260128767037e1c6428f871b044a0724560919b1c6642e499041c9804a05fc0419392837f00940bf8083172212e43dd91dd2721020e3b382ad0f76344a012c1c9037e2eec0418bc50dd62c8c3a58025167a05fc71385f3062e26c44dd8dc10f2a250c00288b316aa36b43e9896ba38a17da459c8b3108a223c22a85f7056630fcac9896a928700940a1431796462eec0128b3d01062f140df81c916fe05fc7138bd30be60ebc10488fd195e542453e8231047600145aa831711671a4c1448843055630e218bc317083a3cec1ad851d24350c5e42287c3045e52ec2fb41c993be009459e81bf17a6020c5e28b23177608240578316837f020c5dd8b23004a2cf40df8bd9039218461d794ac83932c8c5dd8025167a020c5c88bd3039205fc9c883db17224e445918b3d03924d8c87f92e083932f14375874b04122d546218337047624dc6ef88f504f226d44088dac837f008c5d78bc504122f4c057c1c91439020e0df861102fe02bc5e98b7f0ec2009459e8bbb164617dc459890504b22c1c25e8943000a107c0418a7c92870acc758843f0f4922ce0df85f702fe009405786110ec2050c00282b30fd6210479d888f22be1e3c28e81f90b9e1ce639c923e837f05fc5e98025167a2c8c0578b7f075e1d845dd820925c214f44ca8cf90e7e3e943fc93930462402ca84810711ee18ac67781bf037229f465280048c2321b4057c761015e14f443391dd15ba57a2057c76129ea3a1a012c025015e17268cd8f20815f00948cd8e86804b00945bf8b23015e2d541d18bc504762eec375886d0116580400240af804a21b40578ba125c214cc82e40af879e0094436808b02fe347c2f89549237e321484e810f1ac500960578bbb004a219c5e98bc50bf22f643d486eb1dc247b2057cb23177600944338c1d160e2f4c5ec87a9098a2f142e480af136a330c2f88833004618422e4c86717b22f4c5e28bbb164608c411d8b550b52397c5d78d7d092728740fd81c9a6f627fa057c61b17761bac591874b0e622b342e487e10bf22f643758ae714be2a9c5d78ee1143a4d744ff8a0309de38bc2978cd912be258c0ff88771286220c1a380b1015e0d0c24981c90d4e22ca60ecbd310ce2f643d4861b178a1bac3a58a5f154e44ec2f885a91bb62e443088f6f18fa27649ae89ff0e622b342858e2f0b92336429781fb03fe257c75f8877068e0012012cbc516463a1c012823104762d5472f90cb25c100965dd8bc50dd605fc4338bd917a61ea46ed89d9121631f43b88ba116461d2c5738aa70e622b34296852b0fc216a45d78f591dc22874a32864d26ba27fc2c680b11c5e15cc0128c1d12d9376e3d489f91d6616a45d74d5d81b24eb2621cc4316a92f363ca883a936717d42fb82b3142a564c4d94ad7836e3fe2529c5f7056630fca354a158f1e1e442ed8580936724643d2496b9e7220324aacbad16e22c543d48a38923f376c41047eb8826497c260830d0e791e9620984ad0956005a3b9c7a50c0a1dcc48f87a50c0a1dcc0bf80a3158224443f5939f168e2d040ad920100091fae0bf81010f4a18143b980a315821d9c8bb895523363a0c2c187eb0f3225ac0ad800524023ada4b5c79916e21ee49054955804626cc5298ba4923f2eb4011815b23362b6498d47eb969a2ddc4b58b35142a2c6a3dcc47d23be) (ReplayFast.packedGroup 6 0x20dc33f8cc31be210ac41b859d00f600ac4ef833900b6099c18d407b99de0ce42158359005238f403d803513be24546618bcf153637c441b83b90b3a05e40908f0b176a119c3b88881113e225c45d89071d5a031c2ff412180f610ac6778e3d006a2f3c1d08b4f0672330c0528831106e0fec1a5953f0732245498285f7042e0a94969407b93be24546778cc308560ce46f888371dba281c2ce807b0c0a054433a816f1c7a0d640148881113e22ec48381211d5905be0a88cc30856029450388371be216744ef86750056227c47381fb00f61ea46778339126e1c041338ec70f0a2eec1aa80c113290546052834b1c2a05442038cc31be21ea42158837140e3b7448a816e82a300d483c807b9986277c01a815114ae02945c68a9111fe231c8cf8bd7149210ac6f8891519de0ce47638a2d06b2031c03d893703e210120a8ca49198602946f887a9140e10ac76e8837122a101c0a88b911d8e05be516816f279a23740f29125120528b60158cc31be210ac516883682a3101c0158cc31be21ea421588370b3a281c76e89df122a33bc19c919f1522227c46388ff11ce237403d8355076e083c00481e5280d01ee661919f1be2245419c80c7126e05440d0807a880f330c21580a5106e37c42ce8a071dba277c48a8cef06720d2c71e835907320edc1dc802902f23d24440889f1136233445d89071d5a031c49b807b08de07c455390371cee29845e241f18912122c0f8840680f75174696807b03e12926661842b006a029441b8df10b3a281c76e89df122a33bc19c8643023a19d489b8b911476220444f88bb120e3b1c5248e3d06b20ee47564a49998610ac41b86751be228b62ce893d93be0ce418d48dd88560ce420293cd05e6412a18dc31b126d1fc63758b9488532a7c52b8c0c814b20c404f8cc3085620dc31380351eaa17c43198546806b00d40528cc3085237c22ffd0e7126d10a621487a920de2e8a233c7b50f622ed218dc2cd24f61c0201ac0351279029601a8cc3014a3374012809f063610a68378ba886370294661842b006a33740128865106e1994418809f0c4e17d46f8859d0f2a0fec1a5846713be245467783391dba281c79785f10bee26a40f0831b07320f6c64683550852314c060889f0a46241c50a9401052e07dc154813d080601cc23781931baa0e5a18dc5f7013e0a94ac98a15252e148c1c781f30e3d0a9614b81f71c32100a052ccef1986029441783991be241a463f40a5814a00d44ef891519de330c215883106721da401287f11be220dc3ca859d06363b7450382a506aa479c62f42a5906e3cbc41886270cca17d401480c102f2186444f88810a4617dc48388cd142a0784a0082970152100c0d08c9702a1029601a8f0710ca009201ac035198610ac05293d5192e41ca03dc07b02a108fe38d82170bed0296052823f1062211c6a4805a847f330c2158847106e19fc64b89df122a2ec45238bb52a723b7450388dd00b6231c47f8d1d08560fec5a490ad1ce2121c506903d28ba249c908823f04820a92052c831108e3a7cb09805a806b330c01a8a2d108e330c05293d517150296661842b106e37c43ca8eef0cfa28ec01189df19de0ce41a583fb170a1d6c38d81fb1c7a0d645c58a070bfe4d64440821711760e5405280d1073e2d0a516ccc308564a724efc9df158628b42f98aca945b330c83749df998600d2380c701208d265629086190cca2f3438f459b9122224c46388990b22166c88c860e928725bc5248fb6927b027c01285f32601230e1eb88888fe3027c61480250ed230a23c2c02516460edc5eb477da31a55223bcc4f10a2114c629887739f62143a2e3c52f0b82171c32446d58dda227c44d890710f613c467b87850fb60a8a362c7a92ae91aee44f889b127a225436284408d5f4554a0c83908c23008450a45638dde05347c4900f0ac6302a0cbc19710d915ae527886b2a4a47f46de42659096099442644e7a9121fc423f8e64859f46fc6b1909c832f0c5c01295570e8a1d8401188671de6189c25c84e70ee215ac0fe8023098a0d2c3088acf17462ec458b8a8f148e1f74207884b083a28345058a0f275a25ec6d18cc31266382c06089a5032e1934324902f0c1e0b3c2788f888c23008c19487a916322e945258ad3152620cc81089f91216165e32687a9106627e464e89ff12f6212c4278ebd0fc6068460589510b2e163428585728b2f4d7430780a9201d15ae52d8b2117722f445d68bc3225e03243758a0d1416283c717897b1b46234c0f689331c165734ae589a50c1e19343248fd9040e13d42e080ab240d139e01283172aae1d8401188670972189c779874510d6374c5dc8bd117962eb45e180c919ca07b450644b9a7a2139c3528f3d06522e9218bc1c928b2367406c80cb0ee6013c012856b062e4b8c7ac86270972160e5c58ed3171112e65278f590972212a2b5c0d9019607242b58bc31d8a0f54112456b81b2189c0658773004a293c2b58779171515ae52784b929a6212a273c6a5175112e65058cc3277237ec0fe422596422f4459d8bcb26fe2d4a065c1c9019636740e484b901971d9c1f090cd210e032c38d8719044a147c28b84571aba01ca25cc1c90ece118c80484b907aa0cac6008d0302fe22243de94568973072480480d90ece248c0a1800502fe380c7a58fbb0a2e0554741908509cd)) (q (ReplayFast.packedGroup 6 0x284a5386ed04ee2b7c3ab8adb0f2e307c0efcced03bd09de01a805300aa01d403b807900a20284a5380db03f609dc13d875515b509ee029807900aa01dc0288075296e026404d8fff11f2274456d80a30f2e207213bc05300f2015403b805100ea00d4a5b80a1294e1bb406d81fb0132026c1e1874515b6028c3cb8fb5103905be1e18ffe8143036c050875d03f6099c13b8adf1f2a1cfc18790bf209e2b0c195816e84ef2b6c3ae87590132025439f873b04621f4c13d94f31f91028629e80a1158605be3168ac681432b6c29e8ac70eba036c01a8099013614842e694fd0f2a493c0508adf014638848cb83990c3217cc2fb881f06c22b2c0fa89d1139a2acc48d8c9d18223c44573886110b241fc57140a18b9a1e5456d853b01b607ec04c809b0eb2028447c89d11045028604c80951ffe09ec1cc83ab077a08c455b80a1157d048e3168ac281b705bc56f812315660edc06d874515b6014c03c805500ee014403a8035296e1d7413b40db95b60edc029807900aa01dc0288075006a52dc3ac80db04ef01e403b807500aa014402994a71f7a33ec7f4416f82de2b8c56d803502462acc029807900aa01dc0288075296e09dc4e88e2f1fd22b3c3ad83590e390dee4308ae686b3099c29082a590c20c5a0b7c03502462acc029807900aa01dc0288075296e05bc01a805300f2015403b805100ea52dc04c809b15b6028c40f89cf1986277c76482a482df01e403b807500aa01443ca8a450f4d048e01a81f115be048c1b4836b07320f8420e8abf2ada2534705827715b5048e0f88adf04ce03040b78aab009e048c0d9c3e11c41048e01a8adb04ee275c44689d111f2231404c8095012e2afc1dd81232ada523420e8d7d156e0dec0d9827e84ef014c03c805500ee014403a94b70146026404d881f1f921e543cb87450e362b3a0b7c1f123362b7a01bc0dd0f8e040a01ac16f006a00dcaab815183e22b7a01bc16f157e054456f83bd006e2b3c56d80db8132026c3ac80db153207ec4f7871b1c163a0201bc15115be2afc01b8ae30132026c8d3875713de382c81c8ada82a32afc01b8ae3013201e403b807500aa014404d805315b609dc0a894a70f52208c4e78cc3200a2874152cabb2c1a2b2a0a8c03504ce054213bc03515b6099c3aa8acf02a3466c555804f02a108ae8cb87f7010506ce3aa8acf02a336d4065c635158d00d601b8ae3013201e403b807500aa014404d805315b600d4a5387a90eaa208c01b8ae315662b6c029805500ea01dc03c8051006a529c10487550f5205bc04c809513a223e48578fbd04f62afc1cc839d04622adc25e80a189420e3a01ac035006e2b8c559816f0132025c050841d01961c6c11582d70f2a3d2c39e8ac908922afc41a83af138d028605080cb95b600d401b8ae302de026404d80cb0e361f4c3ca81b31596207c81489ce819700d40b7871b03661e243c940a195b600d4559803715c605bc1338099012e4474115873d03ee032c12e8abf086a0ebc26a89490142277c3ac8abb15be05448cb8cff039108ae01a816f1df5032e0b7911d006a099c0fb825d01960aac94481510ff21e2c805872102b2054c28c41518e7605447a5815502a614fc00b41518e421e3427d85a301d61402065c1f726a60ad201acab304ce01e403b807500aa014402981fb14d2032ca53822b111e07cc56d803715c605bc04c809b0f521d540a88adf0e7a12f43e987fb103a005c4e889cf215e00d455f849d1575032e1338a6903f600dc5718ab302de026404a809701962afc21a83af15b6054426a8adf1296252447c891b006a09dc70e8abb04622adc39e84bd0e7e1e9473190bc81972b6c559826714d2032c0fd803715c605bc04c809b02a22b7c86e8f870f2a1cf425e87d30ff6005c40f89cf198600d441a8abb083a1272065c1fb0e2e2b6c0a88adf04ce0a9404f85f301950a963c787910ff213f20a8c3b701b71d641528a98806f05bc06d8acf2ad607ec01b8abf10ce2b7c56d875902a22acc1db882b054b324c7ff415188b63b94230948a806f036c567816f0f761c64ab58267098a054456f82a5006e0c6c228893b08c216bc56186970c5e063c3be8ac6863755ac0858037806e51b2152c26702de036c567815104e2027c437415190c2054413885f3039105463dd87192ad6022caae898e81b705bc06d8adf0786036c56f8867157e2b6c3aa8099012e0a940458abb0142134cab68477083a05449c540a182de026404a894b129a23e470580a082a3022c55d8099012e026c18d8795104627444eb88f9111a3ffc26981fb08e2054218dc08b1576025c04d88450cca218401286a508ee1ba43f6948c854b05bc06d8adf10ce2afc56d87550dfa099c04c809b1566576447b88fb11f233bc4a689d114fa55b44118fc9157610743ca87d3281e211439d878d188a534206dc31b157e1bf413382a507320f041d583b715562adc55988ab226a116c60d804701c20d9406d91c70d2e16943c842a595b61d540b78099012a0a94415431b95b61d540b78099012a0ef45fc82a593de382c47d80a19f92028413f4217875e219c55f416f82de07c631c86331df22b0a0b7c76115bd05466be8ab6814b01ec1db89c8804b43d4012407b869602940a1815104ce01ea0a8ccc30c9d01ee6618df1085620dc2ce807b005624f2090ccc30856) (ReplayFast.packedGroup 6 0x17c401e427789463aca01fc93f0e7d00f6541803906c100ee3b283c2807300e44c0827b150e00ec01f803d154e027c54586a10c4100f601c898104f609dc5434039807a29fc13d8a8700722a4c3b094f506b100f64fc827b150e00e4549803d007600fc1de8a770c6a29ac8cd8a73066e0e6c1c0892b11ae0f9455386ab0c410f9604f886115163a4c55143bd80722a4c3b0827b150e236c1ac427b87ca09ec4338a7f10c22a9c01c8a9300761a943b083bd1e4229cc361832b14ed0ef613d8861154e1a944338a7f00722a4c01d844723360ef453b427b84f62a6a1f2c2f7151509ee01c8a9304f631ac53743c38a7a2ff213dc039152609ec53f886507831d848048add124509ee13d8a8f0eaa2a8c3d4803915261314436809f15163acc5008e0b152a365a13dc27b00722a4c3ad832a84f709ec55185f9151629dc01d886110ce2a9c53f83c10d4a0ef63618a7284f717e45458a77077a0e6401c8a93078629cc7608925198609ec53f83ed0db109ee578827a87870ef401c8a93229a0f0430b8aa687830ef41f28a6f15360f8453f832707ce29ac1cc803d007611f41c18927129626da1dec0391d062a4a12dc3d7092100e601c8a9f04b60ef415c8a82877b00e41b0c639153d00e601e803906c22a3c1de8aa707822a6c19487471a0a2a8c4dd886711fa24b453f8c9b196229bc68e8a76878329cc54d83bd154e0d84547803d06521f746828aa318aa219c0458a0f14fe381c53d43bd86c22a3c01e803f013e21845458aa315361d1c9418a1c86f730fc15994e286c300f401c836114de0dec53983bd154e027c430886515162a8c54d8a7f0cd61d3c1d792371aa90ef61b08a6f0e4600f401f8847077a2a6c3ee874f0e663154507884b0d4a2a2c1568022877b0dec539836114de00f401c803f10ce2a6c53f87dd0e9e0ebc3998c611b350dee1b08a6f007a00e401d837b154e219454d8a7f0e9e473c53583bb1b3623d43b38c7d18423494a42924914ed0dee12d8a8706f617e4545437b807a00ec352837b105e34941cc83e114ee29fc23e89fa86f700f401f874515361f746f3436184b62a1c3b48dd714d618ec13dc5f11505096e01d803f04f62a2c12d8361154e408c35086211306330c430886515462a6c53f866b0e9e35545378cdf14e50886813822105110d8601f827b151600ec35983610c41096e13d8a8b0e4600f401d803f0c662a7c12d8aa30d4218844c189871266315468387310e662a3c37987d3152e030c3c6866b2509096e3198a9f153609ec545861b007600fc4308aa71eb2096ca6c427b813e2a9c355827b06c334fc5068de915350d6631a8a6a84f7027c55382778d5600ec01f8620845b18cc54342178eba14f439f871d03e655220f8c3412291077e3168b8283a7199c5c0416f84a649dc1e5905682a312cc20a84131372054c60d886105562114144954917b5048e3a2871917c5036e046808f0f4a1302065c1d5241e3ad2050c4e105260a54126925281370cd495f409793da08b43c74083a9be020a04ac6351725020e3b187f70e7a09348b34079806a009c01c8c36806b01e455581f115be00d456c8aae80f3032c0f88adf006a2abc03c83ef155617c40e9407983e22b7c01a8d1b155d01de1c788c3072d01d6106870a80ab0f2c78c40539c5a08542fb405188b6384a01ac151012a2b8c1bd807500ee014c03c805100aa00d46c18adb0e9e099c42387dd1f92273464e8097159e0c5c2f98083159602663528e40812f01d403b805300f2014402a80351b0602545718adb0fba1d3c7e489cd193a27446d188f904ce1bf43758d051b5a08c455b80971566085caec4097a13a11bc426409580ea01dc029807900a2015401a8d8315b61d3c04a8ac715b620c403a807700a601e402880551b06025c565938b013e008c19482ad159d025e04c8097013619ac3508a170f2a1ea456785ef0245025606d88f9012a2b6c03a807700a601e40288055006a360c0508ae706523b1456740a1908e4e2c33580db11f2025456d807500ee014c03c805100aa00d46c1874f01363b1443294a7157e1ea40b79238812b0284559807500ee014c03c805100aa00d46c18adb0e9e026404a8399079e09fc11d8ab682df211c9c580a115662b6c03a807700a601e40288055006a360c3a787d302de266c4cf8cc31c16287456780db11f22b6c03a807700a601e40288055006a360c3a78ec50ece0e640ef81fb1ffd05be423938b0cd6026404b809b0dd21a7c42f846f02de208c4e789d71986223450e84d3117a2b3a0b7c7950f522b3c8e785ef03a62aaa06dc0a115662b6c03a807700a601e40288055006a360c3a78099012e026c4a5899d13a220843e987dd15ce4e2c4328abf0cd61ba434f885f08de1fd42698aab0746278455b40a195b6036c567876700ea01dc029807900a2015401a8d830e9e05bc0fd81df13a2275c47c888d01422adc762839907aa2afc21a956c83bf2b6c04c809b1bde208a0b7cadb01b62b3c3b3834b00ea01dc029807900a2015401a8d830e9e099c04c809b02de23e44e8882310421e5405187dd15ce027c0bf40db80ea01dc029807900a2015401a8d830e9e026404d82090f52077c66c40a180ea01dc029807900a2015401a8d83013202541ce95f6806b014c03c805500ee014403a8035296e026404d80db03f6)))) (q (q (ReplayFast.packedGroup 6 0x502a175c7dd1c16315440d82eb1af129860518a6094df2bec31b8b9494d72f2459a83a116992996785883294c347bc5e44a5f97aa35c45db4a4f866e4f0a4cac393072208c44ca4a498fc2548a522c96312be4034101805f028a185a516c22d13b1285e5ce92dd0d42027c5d54a07a3f2273a4fdcf5b163e54545a849e1843a42824efc2ad062d271e2e98596928b4b2c214c0251eb245a450689271392275407688d3020200944e381c9008210a4375894493ab18b45b6847d23ed27260128b9717022dbc5cd8b2d0c7611f46b0868515ee03b458989c787de3b524dbd10f172d188e27c86231199267e21995a4933b3b2c5c347f18fe22e5a4cac46f2469263e13d8bb0833b0e6c0ce89270065261e2e584a2930314fc2514945949629e45c38b7504662c62214cbb116e62c5c3428b30875328344128e7487072c641948b1683e303cc1d48382807300e40f84035806a10a22cdc0350b3524fe01a8f708dab00d401c86d48d7700d435d4563807200d42b1493d807200d4745492b807200d4841490f807200d4b0d48dd807200d48ff48d7806a00e463848c5806a00e495548c3807200d469948bd807200d461748af807200d46c248ab807200d474d45c3807200d42e147a1806a1e82363c0350d8d229e01a8a648a1300d401c8508914700d401c901e8c0f00e401a8606802700d401c8012913f00d401c8dfc913700e49fd4899807200d48694233806a00e41194897806a4fb2441c0392409220601c8f8c90ff00d48ce487d80723e0243cc03510f121ee01a8dae80d700d401c806a806700e401a803290ef00e401a8c7690eb00d401c94c890e700d401c94c6890700d401c8482909300e401a8f88833b00d401c819c903b00e487347fb806a00e445744c9806a00e426447ed807200d47bd402f807200d401747c7807200d448747b3807225123d3c035007242a23c2c0351b6d1d0601c80351e651c8601c900e8e2b00e47f646d9807200d482c46cb8072323a327c039205918be01c887e801f00e40074623807221f230bc03910ed17fe01a80391f51174e01c887a8b9700e443a45a5807200d46054597807200d4453453f806a00e44514519807200d4441407f807200d403f44dd806a2202260c035113d017e01a805e897700d444d44a7806a2262251c035112d124601c887288cf00e401a8ea688c300e401a8d50888700d4607440787522c6458b832916390f963a08b6e878700d401c8a3f165a2c4c5b78b9f1d362d121b0c44509390d2601c834886b32c7c5db8bc12aa22f22189d15f0b4a1842157c39308860e3a116d3e716cd04b65eb8b6717822edc5a886eb1ee9049e3c985d92ac100f63b28f96803b00f42f8822d025a0c4c00e841d024e04b401e822d0be20c4c00e8457055e147c10b8da0855f0abc31c9060855f1074093c627198e3f2a092c8571e6e3b4200ec40700de0c4c096803d0be2186c1ac822d008a0f7c08c95490bf60d941b3821d03ea0abc00e81d5024a3fe4293853d0a72106400b8361228e129c42f882b07861ffc6e789e8803b07cc0fa807100de384409384a9020e127400e81c0824f20a4230876f024e51241f284ea824f14e47c78127213d118629e87431f8a18aa157c82910d2189c41486c90d96215c31182af228e4c2c4358dd0880f00f41ef954906ca086485c43e5a202217a1b0c0350072451c41589e913de279c62a8c9d184235bc1e1833f182e3c742438361034e172c0048f7687872d845af8e5716190d8601a8039122a0cfc60b8f1d090e3e7c87981a70b963ddc03f80ad120e24dc73884090582406a189c5f900790496315812506cd04b601e85f906c2116c01e804507be20a46958365025a049418980910a723e3c8278f510ba617842ab871507850c4e1b083df1a56049422d836503aa011401e886306b208b436980170c56149c29e853509ba13a43d980d5043a07d48a39165062620ac3e9907686c30d8402283df107e0eac3ca803d10c6116c11688291a560d9406e82e1199242e46fa85b10b5a0f94230853d080e1d0a230c1fb1052451c97584671056149c4f489ef13ce33b462a8c9d0e1235bc9e88e4086c3011401e85f110c6116c1ef8829108a34ac1b280dd0d2e01c42d585af0b4a0f94230845b007a08b402283df1052048c4ea882b13de279c7058c55193a119c293853501aa08746b784bb1c82514c36d836088cf1554633876e88c3116c02283df042e14f46fa91c70e861e44203d1010d3a13aa1f2c0910a72413c2aa8557024e3e3c2f08c6707871d0c3b7403d845a0d6401e8bde877b08dc1208b18866703541b342ff85fe0cca01ec0e107be34ac97e84570a3a17dc7ea861900c20da432a85a527ba199420e803d07ca27a466183c3067e0ef21f2c82920ea2f821e1ccc3126e20dcae043bd883a111441b8b688757116c22c804682db100c204816d20790d8623788491f9e13aa1acc3ab16a60d6433592d10be62d1a1acc3ab16a608b41b08cc7083a0d621b0c04506c22c2a1d5c45b06b34bf4832422d86b208b41d5906486c31d645a74359845a0eac2f892ae84f700d401c866f0f52408441989f9193a242c6c98596845b0114585905f007b01141ef80e10caa4bf46958369161a107422b8b21067e147430c85f70cca16cc2d2821d106e4f7458b8ff113fd00e601c8a9f045a) (q (ReplayFast.packedGroup 6 0x1d5c1048cac8bdb003c4ad43a98faa3ca4ac88fd91036243c16140d7809a0f5c1d480731562145416d824b28c6035a16dc29105b60a4a1d4c51d0bda157a1bdc6391705001e11991310466219400340959d0a17da003c095170618ec57c8ba9000e2e8c3d480951ede27fc7178789162a2dc4a978b2f07ce38845d28cd903f60d945d4800717461ea404a8f6f13fe38bc3c48b1516e254bc59783e7106238845d28cd903f622ac5008e0b1b2e1f4c1d4836901ba349c1bd9548812b1e2458a800717462dc45d4952f165e0ea4418809516ba03841f3882f0aa6432c1b48619238e31e204ac789162a001c5d18ba92a5e2cbc19383a90f522be4474841d084a001455c809491d350bc41a43a99752001c5d187a911561e2458a8ba7014623a4597895516e2365c4e78cc328fe0ea47b7495590ca08ca474c0a31752001c5d18233106222ac3c4886512a922ae0038789211e2ea2273c7a9064e28c2119c23317510ea61f38aae84670ea443680250f12139c47484e7165e00940038ba307522eb41948ba50f12423c1198b83162a38841e084d909be2e4c4418ba71a4251da441c9b90bed139e012800717460ea45d6832903662e92223c7e30b490ea64338025000e1e241198b8316e20ea45a384e7088e0fec04588ab1106244e0458eb10bee1f0c12c88b3856646aa455c789162a001c5d18ba701461ae2441c789162a001c5d1808b165e0fec0128ba50fba42ac35c879511662e9a273c789162a0eec1d78af90a662cba223c02524c600141d48b470f122c545b88327000e423c5d18a43088e2e943ee84e71c0e283c5098e0b111a563c41087ad1105111e0129263000a1e2458a8b71064e001c5d189132b3a2cba1d4c789004a0dbc58a8b7107460ea40038ba308fa46e45d3832704662e0c223828911561fd42668af9083a466c474940f0556497a455c947193a25fc82144478f1200941b78b1516e20e8c1d4847d04662e0c2238947193a3cfa223cb710f122c540128007174646e45d3832704662e0c3fa84cd15f2107442287c10bee466c3b087cd11d108ce01288ab1752111c5a38789162a08cc045800510ce2dc41d194bd23362a9a119c02511562ea40038789088e2d1c5d18b1514862cbc19b839d10ce2dc492d83a9046624347ac4abb910638da455cabd004a2eb43028627088e2d1c3c48b1514862aec5b888ab165e18143c48196957700945d6800717462ea419483c11749111e55e8abb175a52f401280071746111c5d2832917512aee55e8abb011652f44338d1e95772af455d94bc957f10cc3274abb90ce2dc45d480250f122c540038ba3088e0f6c5d287dd028623a435c90ff174d2ade71b8fcd1fa5261644a85968f1326145c185f1172618d43c44ab3993a25fa4c2c63b0f132b6457c423f90c23d62003c00716e23c1c11f4567891a3f0211fc23f000e2dc44328316847f001c5b8886710ca0ab2003c007165e1d9c8e7823f009e42242b345d1a9fa1c642af85d11a9a1f3a2e8c7190abe156c3de907c8acf001c59791cf273508fe0038cdf165d077e3b48083197e08fa0cdc5f70bea568c1598cbf0f1229043fb9560800f1a14012886106962acc57c819b172617445a38bad17520e6c8bb81df086a17c419b8d1703f613142b38541000d077e2f88626833726140ef4007800e066a4c2c685004a21845d684350ba22d1c4c28685004a21845d68435106e304c31387950bdd2ace04a863b0be22e0a4c2c9ff123626146e345d195822be48338ac119ba1742342c685108e131443643a9974a1f7458a874f168e496c11d8e4b07522132557caf90c6a410a342c6851b221314342808b24c62abc5c98cfd142622345d48b150fea473c57c4aaf898a211c5554685908e13143428aab850a17c40e4468597262aac3428ba5108e13140e48a8d2522013a342c847165e2ea42628aaf162a1a145a38df303912abe5c98aab8c6a45dc57c4aa7867e121c72546158122023430a4aa38b2e23bc1214a9fa9d2148c7a04a9b88ba4b6254cc29f053a235a54bd1a121392a563508af895272d145b78b9f16262e642a38ee29523017c4ad4a7f94fe1ff41b94087810e07649144a8f8a42431a545c2b30bed268e5998b35224e268ca054a8986e62164543c85b0bc52a0e1f38a7294ff4f6425f458f8a423b143b390c70c324f6c2c74a7b88e6235a395c76b0e5507760ee85f6896b08ec25a4a7980e24caa53bc4af2aee33fa539c0e11faa17da202c6c7080929063fc87928d9f2e543678b6e8fdf1fbc5cd491fa82e49745118af315f22bac118823721c60c9c39e84210fa6220c48f47cd8fd60acc16c87cc940f2124326472b907e0882370d1bb1659086e30c8289043617da30ec61d0eaa2a2230ecb1d0e962efa2c7c12f009d12d68d68da721dd08ae689822b249d0dce25a8a4085d70eb42fb42c1a7ba1c7a0c9c0df0325000e3a6800303531bcc3ee8ae1109628345058da3137e1cac2e08f2880071d343ee8a071b26000c27289bf1402273c30e883280071d3417586e10352165c477851912da16943ee8f292b22000c4ff8a011b46221c7058d791056206c1b981eb04da090a001c835106605ec160858f0c8a129c0018570940f1d345058a0f1986382c75046e18e9a1f7442692b3141e382c370881885d71bcc3ee82eb141e414c8a882f3140e) (ReplayFast.packedGroup 6 0x97c05d8ca48f07471c301909d10b21e4c3c785a727a5180e0f9825e85af027c6be8369031a4d04a71846b22ae1ff416b8db90f2111d623a882d16fa1d845e1876717721bac5e8876d16421d145e5886b0d6a109c4e889d71c5e223438481fb1afa0da420e8faf14b22c1223ac82d08ea55242fd85f10c06215c42c87fd152e0e42301c76d0ec21d9c36f8603238e08643c992730f1d1b7e2578e8488eb2f443b08bc30eda1d9c3a286df0fa61f7c3f0847516d212bcaee447596fa2c8459d83af17724d6c19383fb083e29f4ad0891d19de11d447d89490a7e0a047d78f468dbf2df43b68b2116760ebc3b38bb926b620b45e883270ec22f0c3a28a5b2b161eb436f80052b42107c53e847508e624746778e0b1292208426a81cf0c9d1b7e19386eb21fe365402782312a1223dc47a88f919da31f44e8870b0e5e3a7441046b581464092350c9110a82018a2e6c5cd0a423b1454695c9009e04bca5286188a03185442f4439801a219421c44c7908e10e617b8f58801b2b1c003866b158e1fbc00689ff098e0f946aa8f69239e10e2263d28b1f0910e600689ff0ece20cc3ca9226801b2b1c00386a1001907363ad87f7255a57947ca8e171dfe14043c68a710f2625c491682c904b900360e683e5001a2af45638f590fde0c9c418854708721f4c3fb916b098e3da421a83af1aaa28045028e0b111a208436f84d4898f1ad45638f590fde00340e684390fee45ac3b88f650fa6001c35186a71062151c0f886fd1b4623e41f28abd064e0d2c3c18437070a131c9be823b1bb211e413c821111c616923c1c327272e29b48e78af68d6b07345638f5908721ffc3fe80170fde00343fb916b0ee23d9442c87d31062151c6d18927157a0f947828dff1ed24df49b7838515ee4e5c7d7443988722b1c7ac87ef07ca003455e88310a8e1a7c42f846f064e4e5c36e84d088732b1c7ac87ef07ca003455e80071062151c0e6869f10be11bc7828f6903e20c9c20e8425070a00149be8ef509660e8c00b86dd09a625246618eb30f2a1e3c3c68a8b0aee38cc96541f1958e3d641f2800d157a1fbc193869f1f0a54bc3d487551ed207c44198a01140a382c4468e731c6e1f4c42f846f0dbe1344269838507464df20f8c00d157a2b1c0038f590fde0f947c2952f1ed21d543d48e2f227a249c418869f0cca3b6c2a386730cea10e43e9885f08de07c4273839907762a54070882f16ba1ac62a9861883e32b1c00386b10d6a003455e8f5907ca107421b838509464df429f90cb05f207c221ccac7000e20c42a386b10d6a19d43398edb001a2af47ac87ef07ca54bc7b48755064e36ec20e8437070a128c9be853f219608dc23c81f183e22a520e6cac70fde003455e800707ca028c5588799039a3e1473986ed139e330c4df91a51065073656380070cd62ac43cc83e5001a2af41938ac71eb2028c0038dfb14022814705888d103e1aac35386df147e10e47b491cf15ee0eec7d781cd086e0e1432792c126f910e619383af28f90bce3cc89c113fe4792006cac7000e1a8400641e3830602ea006c1e3158e00347c2876907ca20c42a382f30872030c8588f691aaa27fc48d8e1d19ba4df221cc2f3158e001c35186a7173628fc0f1800d1f0a2b0c1f280a315621e6475989ff1402246c2728f290ad22b6457b84391b223da221cc1d1076251f47bc887685e72b1c5cd800d1f0a1da40f181fb0b7a2ac43cc8ac703c600347c2876903f616f455880a3000e1a8c35388310a8e2e6c56183e5106628fc1338a01140a13944468f292b2207942b482bf041e2b6447088e715ee14fc26081d1063e0bcc21c84d08b7b030c38d400d83c62b0c1338ac7000e0f94375800d023e3da43d48747182a10d44ff8a0113f2541c7178da31c1638d466c8c950b7a080c35385a50f0652e45618aa30e611e0e2778617067a2762006c1e315862b1c003800d03f61a84322c0af17350e1620e8425059600142578cff21da333a006cac7000e1a841a581e315861bac37e8267158e001c7ac83e510621a7c5cd85470d4e1a8c45587a90e8e02bc4ff8a0113f238bc6d18e0b1262242c524859711ca25841c2937d1afa4e3420e818d0c8a083400681e71c5207943c187d30b8e1cba3c1c2c910be001423784028c8b20c415d91991c0211aa1c2cac7000e1a8c3538f5917361ea40f18ac307ca1d1c37e8831115628047058a490b2e23944608a05111a27fc6d189271c5e02bc37582670d3e19143e9885f08de0e1421b82c510461b7c2684385841a282490c8009070a276c1be46458e5a466490c41e3994e2b1c7ac839526fa020c55880a30ec61c8c13383e5023e3da43cc843520da27fc500891b124e13941cd8e1d23460cdc646864519ee1dfc3c181e30df21bec15f8381041e029c2e588e08c8b07ec5588ac7000e0f94418856d0c8a15bc69b86ed0df63e1438e871b131216c403982bb041e23842e580a70f4d2b2e06380cd130d2b1e4188cd295871aac5cb4abd8d562c4a479c62f11e52ac65cc86ab8d561a84012809f000d2abe26c8134822f037c08b4aa787a2094c9434aa5a84617da521c6930bee28c634882890d123cec8ae8aa4855317dc34882890d120aa43084789876e1e224bfc5451e25045e1f4811692ab0f5ca31839291d318cc41482b917b522ae5cf8b951736461c50e911e8f13))) (q (q (ReplayFast.packedGroup 6 0x3554ae99336826f093c08083db105e2194084825d15b209a487f8e5b026e1534168cce310ae18aa134c24f0e8a027c003867901464bac5328f0b13fe28044fc92391c5e368c70584e5121617942f48d3110364ca43849181058a09a46cb8b19163656443fd81e50d4e1934230814902821b52134c0a316ea2c3c5bb8dc104d231a4594872f0ac2333c2938a8884bb2b04127825d10ca555212ec24f04ba18ec66e8aed0f962bf4575823320b62bfa12ec24f079e370a0d0cc9d1216213c4258ebd0c9219340d085c51185093e3028679078210e41688023000e093c1e1825d1416118c6618933106e193420e8ea284bb09741e0843905a20f0c012884b03fa1f7456091d6849f0f041688831049e009441883c105a211bc921825d25ce118e5058cc308c619e4002941d1e0e050a168c761106221b4168825c88c70974231848d0ec605ba246c8310c0a065a231c8310c0a065c12e8cdd07820f0e418824e8783097430283c1079e346c41881968783118c12e883107820f0c4368a4d18010f0641883c0878720c430283170785118e68e825c881f02a40b5814e84bb118c12e80250c0a008c00386a5106219e418b81972122482419b84b9023204041c1839d0ad60ca43ee823b096a4834523840f1096274c3d887af087a2844246848f127e193c44e456b9496263a25cc831078718eca70425d90620f0425c83c30ec2118c01288310c0a19e421c856b032e38240ad87050a7614dc450884b28461f4c39e956105620972450c605004a12e42318831032e38240ad8007141605946618101143a5482382cfa50e761cfc0fb87d30ff2402c977849c8973118c3028316878720c41e08463004a20c43028679032e18b41e144638e0a118ca5084b88ad719e430288310ad512e656c84b888c70094231803b0c762b64a81470595b2337c8f044b9804a19e425c44639062118c43644b9a032355431d8fc313f22acc57b4463906205fa119c09f08c50896041870482d3568caa441658c0a4b2a064c56f0ad20a744c34063844a2e3c0b28bb902d22f645e8806307822f0c01180c9097222843a382330c4e2834590819726b638bc0f6903a87830f0443648a199be2cec68e8b53066e05a4112816517722f0c01180c90dd63dca342c6eb196d018e11280628c0f40ec305860682b3056420a45cd903a1c2a23acc831f3d08969678ad902d221b411288db0ec2089446d874507b605945dc816917b22f0c8978475264a17cc07090c91e7a2a0472f838b132911d65e18bd107b605945dc816917b249ac5268231173e36947d64225964205945dc816917b22d4c1128bc304762f446828c55141e17cc06443c581ce5582112c76104490c86054864c844b53d40b4886c82cb05945608b0524f217c41124165844a05a40bf8b5302ca4b3c2f891cf16760cdc56c8b2102d22f64112817f16fa1d9c417839902862da40ad8685096a24345e1422582d20ab4031417f9e0e277a0b4c321078a2e7c0b491772a5905a604f85cd06420f140b49351239e089450d817e8337027c2c7819b14f2493c68943c58be20f1456c9108878b0c842e68169013e44248e783c5044b11d42e6822517850ffe10e93170b7a4dc442f4321977217345e18bd10e8e05a423a83ff160a2b64417886507ce0c821ffc3ff267911d60b48475173e236ca96447582d220bc1ed847490ff1d1c4da89cf1a1237648a187318c2e401a35ac7470dd624dc46888d51c5626d44e784e529962364350cdd9228656e41d445cda59e466c4328169120a2b6438286b50b9a1a82382c09f0fee1cf439d853b0a6e5584360c3072bf11736967919b10ca173435a41698ece1b04435876117862ee43b68bd102d221948c846c18d824d4404f80070d822e7c416876d164205a45a9886516fa0e8c5e883270ec22f0c11d876717721bac3a28a5b06421c143ef87e113661cc4295887f1296251c47c9509144207ec0ff889111260da430b853f018203d41a18149114121fe3b08bc317a21d143b38bb90eda2c840b48b5310ca2df4360832112e221fc4168e6708de3a1454080e100c526ce1d189bb11fa22345108d5f13091c161d183270dd636b44dd8da311fa22344e88a211cce357c38249718d822e7c3b68b2117a221945be832702d22d4c3b08bc30ece2ee437587450fa61ffc3fe8dad002e26ec6d1819511fa22344e88a211cce1c16410889108f2179c29f46c1905a1db45908bd110ca2df4193816916a61d845e1876717721bac3a2809f064221fc2f887ef0c4e2e3c3e98dad21a2318c4da870503f625e4360487f96a62df41d1823b000a50cc61947ef813e552401082b31d0a31bcab0878f2c1215dca7c931f03f10c865908b5316fa0e8c5e88327178608ec5dc86eb14b62cec9ad9383066e318ca8483fb06421f7c47b88f511f64bdc6768cef18fa30844a68dc11b8e0d5c39891b11abe1eac21984ef014e21fa23acb0507ff18ec2f88b8e82d321943b08bc30ece2ee43758bd10eda2c843a28b7d064e20b423a8bcb014621ac35a842713a2273c4e689d71c5e368c4df888d186a5644118909d1b2a2764384846f000a0ffc0b444758ec22f0c23a882d16fa1db45908767177226a43c18b3b0fde006400247ef9352027c2578d9504be380c75c8ca51366060c2364783813e1e0c6be836905ae06342578d95199e) (ReplayFast.packedGroup 6 0x9fc3ca879902d22bfa13fc23b064e1d3c33c86051ede51944ff8a01140a097447c8e0b111a09fc5248d5f130a012a134c137019e059430d810d00ca093c04f8007106234ec134829905de28743d489ff140238bc7058d3115b20c6473983f39616080458c43198fa61fbc77442ef853209a409b81651a761d141f380cf049e21940868065013e001c56c82ef083a3cd41b291c70826106442d898d01763e3a177cb4917622c5c11d83a32652291c1fd8679106220dc9d289ff140227e450287ef12f623e4705890b111a1f4c13f864d1036466402593750b350a668e7813684d304dc127886502ca186c0868065013e001c5ba8b41146e08048e78b72844b2b5c20c42018dd61232067c13706960434032824f013e001c33c80050c76219410087a90f621ebc1128d3b019e473c57240cf93fe27e4717897b121634c4324864d0c3e053426e84bb1176255c06787790c1d08965778afd15e6337c2128f8315d5080609b824f10ca18ec00280650cf208045778af319be0c145754201849e027c00380050cf218147b789f9121619340a5814d0c3e280c4d08a011c1627fc4bd8e2f28ca18ec09b834b1a761d14698825d04d2089410090330dd2208c43b82ef0d9509a633c825d0b1a17a430792391046033c17788b90b2d09762dc85c52471089609b83e7049e027c3028f6f140213944ff897b10ca0d2c08680650cf2089430780cf116a22ec29f84dd06320972100c6e7049e027c00394650b7217a400286790c0a3dbc4fc890b0c9a052c0a6861f13fe38bc432863b227a0804251864f12ca20748c084f10ae61f6c3f64201849e027c00386051ede27fc717913d0dfa2814446897b02ca04dc1a5810d00ca19e42168269116a033c30784f104020f0c63d88771b3e1342100c2c504023a342e98ee912d21dc42b94269a27a20748c0870909e208042e5425d9d8a2b645b98bb1169230c458b422589e2144443e895312b6259429f805f0ae61f6c14c87b12455059609b8225239e0592112c165049e027c0868065000e04043168b45172e28fc5ca87f1091906b65758921161d04de08681ad00ca2c94112824f166e09744329177026e2ca212ed1e1035b093c43281ad044a0434032824f0cf218143b38ec5073203a47ef825d13fe3554aaa425d866e0434302891b11a618ec8ed8e1d0de607ec2de8afe81d31d9c08091770466028c12e8b41273e03a212ec3372a96355421a89ff1402345c4698e0b03f61bcc38d8b1b0f2a563a0d6c225021a019412786791696292c0d6833716ea355421a839b298218ec5008a051a2e033457e8e0b111a07ec8bb81011632500c7828327040a072c23c864f0ece08cc38d80a319790896127809f000e019408682250c3612e443282690cf20fcc5a58a4b177e2dd419b8a1d0f520974a97839b298218ec2a489ff1406345c58c80c1019a031c57e86f10dde38bc49389a10dfe082c90988c51596070c2a08fee87e7093c04f800700ca0434112861b0972219413486790c0a1bac280876d0a920cdc19e8a85169e02bc8c081fb1fbe1f1c1f7804d02ce0fcc6c490da8a9319e431d91ed0f521f2a134c6791762291c5a4959f16e609a41cd94c10c7627fc4fc8a05018e249c469890b111a1bd437b86170ba622fc46585410c9a15240cc847b251d152607d8d75081d150645f86a30d4e169407d90928a030194127809f000e19e40fe86eb0f5202bc52791ec8973089430d810d00ca093c04f8007164a2ccc51594ef16622cdc246c679143a1ea43a380af13fe280466191ed2302079c6d18e0b29960d0c285850d001e185c8a1887f12da16943ea86a70ae65192112c10d00ca20c4112862d168a2cb445587f12a3d08963168b2d00ca2d1419b810d172e05941278679035a2dbc6aa89ff11a61bcc56c8233173104de5998b0904661d3c19389a2821b18140868137259506b6432824e826f31ac032810d009e1d8429e8110821b093c8cd8865021a00ec2a0410d849e219456c824f0ec204040328225021a027c3028831035a20044018017091a3e9429b865f026d123612786050a9106b604f8501035a1cf209bc0050c5a2a4a086c065049e027c302886510b204048cd876119822b6411280a3021a2ad4316952a821b380c951406580ca2414032824f02ca04dc0868ed0826f093c032925502c9019609b824f00ca219421c809f000e19e420e848d096a506c99b8cff027a1934485811f13f2287225ac41d013e001c1c28d7d03f60f0a09bc13700ca123631d862d07832b0457b413780ca07f4231824f013e001c03284390cf204744fc890b0c9a276405881370c9227fc717836f154234943a2862d172e28fc5ca8d1d0c8a1ea471a94831626081c0ff84f110920d2209bc24f013e001c032843910ca0d2c08f84631bd6001425781370781118e31687f0878319e408e89f91216193432489ff1b4638bc1c782310c5a1fc45cb8a3f172a34f46839483015e13d452285c684bb10d499b8b7507861ea4375834f23d904de1ed83d9078101961278865026e097404f80070cf218144188d1d07820f3c69280650e8a07ec1e18385107a1e0caa1954887872de45b980af16e90f06127809f000e0f045bc8b7316ea2ca45878209015d0f06a06824f013e001c33c826913fe281444681fd23c210d431d95cf15a22baa134ceb3106e)) (q (ReplayFast.packedGroup 6 0x18b403543199a260c5a17dcb47108e2d3c9a2891d11f62d043b0826705f62d0c06c8b492a1218b41188c8916890bee5a38847169e4d1417d929116910bee5a08b4f168e211c9a29509046217c439e87d304c90be631a85f11689091e4ff89f91262242c3268649029605342b7856d11a61bec46e417991a617fa0bacb390672295cb0188d311b217fc30f8a7b0c9105c658a809f164504fe120847906f903be59590511701009e013802b0501024e2f9800680f32ec410483af04ce292c5df861d01de01e42ca8171178220ac4f489ef13e633b467788fb111a4b94a84809302f6017c4ad81751b623f4c41286ef027e143a049c4c5012505d63ca83af105627cc44686c517860c9c33286e51b1a13520b8cbbf04ce18741d78665098a1b5c3728171178a05d43ca87a9101e2f0c422841d2806251c64e884a82eb1b942ca832704120ebc13384c5149605d40bd843100be256c0bc894b13a2134c73982fb0902193a0bcc209075e38bc48d8e7b1fa618340094175a806429c4a54171813e2e9433589c280f32efc1938bb104ce187410483af0cca131403c8171123a33bc70588fb13d2208471b8bf91ffa1e543d4859d0f5a2f045e18845230a218420e8bc528061f8c24081751b0505c603c80ef177e0c9c5d882670c3a08241d7866502e2208c55b89d10a0e38bc3848825027e0d5c90d8b8682e308241d782670cca13143ca87a90b3a1eb45e1817913a223e4a848845083a024e049817082f30c9c10483af04ce199426288211c6e1e542ce87ad02f22f0441589ef11f654247fe8d8d02e3292ca01835b0c7a05c412388ef097505e63ca84c5108a4614430841d05f62f14a01835b0fc612043f44079977e0c9c5d882670c3a08241d78665129625344a388f91236221c7058c9d2a120a045fc88211c6e0be45e087950f5216743d68bc3108a218420e8bc506b61f8c0bc8de100f103be5d882670c3a2efc104866501de0c644a5894d1236382c6e38e1d078638da18ccbbf077a2ec4133861d01de0c9c1d786651abe0c6448e8e0b104238dc3d48bc3230a218423e8bc486332efc1de8bb104ce18740778337064e08243328a3d1b8e387420e817b178621143ca886110462adc5e289cd0b3211f418c8c9d1a2a360a1dec36f075e0d2c3328bbf064e099c5258bc10eb24bfc4f489ef13e633bc705888d07e62ec410486c51b8e2f0c20e83bd1ae638da1f9c34b177e2f043ac836f04ce4bfc4f9888d13de382c4f48cef0cca1bf421683ff254a371c23e847908f607ec246859507e512365e2809f0ee20c9c4108e370fa6227c3ca85b70f1a13f438f442d866e0d2c5df875906de099c97f89e919de28f44f9888d13de382c66183af0cca0c9c5de91df178610b44108e371f224ebc3ec859d178a027c5d291850cda11ec6c1442d86962efc3ac836f04ce4bfc4f9888d075e0c9c52583bc87e72ec45e0833706962efc3ac836f04ce4bfc4f48cef147a27cc44689e7193a24cc1d784c514960ffc952940321c6316423c847b02e213742538d83119a16e420787b307e6027c3298ba487ff107421a8ee517850fce1b784c528aa2f12077ca4b064e0ebc1de894d1c16252c48d8665041203bc6e38e1d1ce60f0e20e8d73178503be40785bf04121bf42ca8337075e0d2c1938267098a292c71788f91236249c85390af0e123f4c1408ffd286e0d5c51e817b0dde446c32786bb01de1e9a1dec6e509aa05ec44d4319875e08241de847905e75424675913284ff09fc177cb8700ca270a13fc2ef15fa218413f42ef90c22dd404f8ba5178619ac5418b331aaa2814446843522ee2efc3b385f11582066c2fe427f978601945c386350be22e5a12dc25b2a9108d65ba8b79046a2dfc04f800704fe2dcc1e186eb0f520824587883118be34749e38b4084ff20c40328b6d04fe163c29087670bde53f465f94a484ff01942f88b6c84d30acc4dc89190c21067623e819c84c3174c4b440fd81fa3592127c0a706fd007e00f94cc82cb2cb45ca8b132a5e2dba09bc7cb15d62b4457d411184c2098cb04830f1d09019603281fc821b028ca738a64819f337c0619549056655943c7830f04c5019606781650c3604dc0868065049e027c0038cdf10ca09a45ba8b41146e2c3c100874f04762dcc8e78767009e0444177852701462ddc3998da305e509a609b824f02ca21940678cdf013e001c35386a3021a019433c8269106e27fc5008a0512f6368c705888d053209fc8e78767009e3734088852705de028ca15831915fa0744a0143198f3219e49b2856f0de6109c58591ed0e6a0d0c22142ef98ce16f213fc679049e027c0038269106e27fc4bd8299026e059443280cf19be186c086806504fd0a6601680290c1d09fe33c8837140a22345008e0b0dba1b6c13f8b4926522c5c1d184d484ff1ea430e8e3707e509a609b80cf0d3e059466f824f013e001c086806510621094002826904fe287430e8a011c161b6c18c903284ff093c032810d026e0594067869f084a001420e826919be20c45a48b1707461a7c1348b491762337c58b823b0e9e2194994863b0db62bec18c83e706ca20840fd946884d3337c8e78767009e044429c83ff2a91033e31d80ce82d302dca3540cf84d204340b2813700ca093c04f80070c36288c5778afd04022bec66f8aeb019e21946e68af30ece) (ReplayFast.packedGroup 6 0x56c26e856b2a924714a2783bd10c2203226ec7c3087e08bcaa485fb056652ec4dc944f21460e3429c862b09ba049a2fec761065517be0518b7516662ef431d8afd158211fe31d8afd177e2ec494d840b95b22c62127c61b05ee4bac49b8337012620a419c85c510c23d642df8e41141a368c19d89bf0146102c23f84cd049e11bc22a8e69082a0614422447f81260e641d7882f0e8a527c3968aa31a3a0bc458b8c6d1635093e17b92eb126e0cdc04988290672171443085bf0c363d647208a0d1b460cec20585ef099a039423f824f13ee29521adc02900560d6a2f7c82910c216fc97580a305ee102c266846f08fe0f0c1278e1f072d102e18f8327049e27dc68e8b1681cb4bac43382f710c23d6441485bf1c82282c4df8a0f1c16290c04585f7044a3cec0fb840b071e0f6c07284da844b028c17b88450f2a089414b878116ee2f1c5de958f1a3a2c6a112c22508250e561ca891281cb03942fb45db8bb616fc35285e186a20bdc7e345db90c621845bd45d190ee0e6c26a92c1086226022e2c00516cd16fe0128bd68b7b15bc2b489868b7700ec474454d8fb6548a219c43306a904ce2a681328b730e4c8df907a849f28a43c240ab8156093a2cec3cd2186570c65c4571a0a20dcc08486c91f1d00de3ae80370ef9098613085708b37211420982ab05110bb610482ec8b33127c956416d944a05b2221c443236109be2f4826e8b2b11141b5836707ba08a20c3c3c920a232cc275810f030d15aeaa482b32b25152685182c905623b422a0c693146114060c18ff889bb17849ec86d2800f001c82244d3830218221fec5f7049a0ff225cc7a503c7078c20d4493886a22bc19b936c891b0f4c3574481866e43ca216c5ad23690ffe24d92ba835f0f2425084eb030e06bca3840d7822e013406b85f50be24884553854487e70f8c3b58c2687db206c3bd88788787104c20d845501750ef6185830f2256104c0f1839686f7078c2094351800e2eac1a8904306f50d46003863317550c66285870300722762098cbc5013e2e92069c3e901a604c217cc85905f10bee34c91cd1ad2019474842f98eba089c67c92cb22ee2f6a154c06500c5089e29095c90eba1c7468993db17e617cc1138a69156a1f4c154821b0c32493c2d9869b0fee1e543328061030a41c40a1841916d648345b442a9a7b61484ae4875d0e3a2fcc1138ab51db2344c15482f901be504c7a583730d390be63ae93db0a42572438e8bf3044e3b6402789f10abd0aa69ed85210eba344c1548f930f8a013c86b42a981824f6c3ae85210e3a2fcc2f885f303f6344c2e8804f025e3b1406f8f4b13f63f5c4748b51179e2eac5e48b391d920cdc687835684d71e443c793d90bb6402a115c04f0ece17c454741ed90c20722049c1ed01260be457741ed96863f0c049c1ed164a024c5a0900903da2c940498b4110ca08ac41688671d8a42420f6c22b105a07b407085f315062d1c5a4919b169614cc5a7836909262d4a049c22b105a346c115882d1d8a2c2c1158b4901262d4ca978b4e845707b4115882e812720b45858b4904122d3c193886116aa479c0f68e21169609ac9a2809284d71bac3ee8755141a283c71788f91b46382c385828113ee208428380491d2907b617d8b49168601945a98b4f145e219c4308b4116aa0aa45a58023150a1f743758b4724ca45849a28ad9141a282c5078a13161638bc4bd8da303da24cc705888d064e269474b8e350e16183c68289f70c9a19247ec88210f5a02a413585bb09ea4dd453142a98552388217dcec505532d0c0328b5310c22d0c1548b4700ca49941f68b4116a62d3c1f78b0b064e0f9c5928399145e2d548b080d9169208243aa831905f60ef4218843306a20d5c3058b4300ca2d4c1f783ed07320f9c1548b5522c203645a483ff0de22d045a39265169e2c2c1938b2504120c6417d83bd083a20a41f9875507861c2a1ffc39907ce2c945aa83ef16162d0c0328b5307da0aa48b080d91692082417d8a2f24ca2d1c5a7875516820c9c18c83bd086210cc1a88357083a4adc41483f311320f0c615870b0dde2b2a1e1cb4716aa2d0c8b09265134e242c326862d027a2d14a35954886a34adc19d83511132183c4be916c877b2c945858b4300ca2d4c06c8b4904124adc4148b5507e62d3c4b3835b06760ef49a294230ec23e94316853d16890ef63aa8209141a282c7179145214e24cc61587ad11790bee5a1806505520fbc58583ed07322d4c48b8c9d05f50c665a08b25167e400c723917885530fbc1f383c3164908ae2f983ef16160f9c59283ed16820aa45a98b4f2a5e2d241938b47086a0e64335883713fe23e448d8a8d1822012453c8813045607ec5a5874f05010aa62f9831910520f9c59283ed16820fbc585886116aa2d241f98b4f077a0aa43e987dd16961cf4360878e855320a41f38b2507da2d041f78b0b10c22d545a483f3077a2d1c5a7875504120e64154841d108617c464c8a0d12364514593835a855321845aa882907ce2c941f68b4107de2c2c5a483f3055221121f9cb4f169a298494d43bd90820f9c43083ed07de1f042f885f7077a1f3484c4319a49621841f783188787027c0ad8b5500b62cfa1dec82f10c2219c1f383ef16822c941de85a9000d0ef65a28b4b169e2c2c3a78b550fba28bc9a28e0d141a1e5418c8b490412))))) (q (q (q (ReplayFast.packedGroup 6 0x89606185f71372456c15991070be608bc04a800f044a16c443687f70c320d8ca5d8cdf0221089606185f7194a17cc8af89b903063fe404784fd045e023404a800f0c320d7c1b1882f29761cdc66f826283bf32944dc8183044907368a5884a836f1d1c8bf412790860a24155841681df43bc1c0955916dd025604a80c38bee03bc2fa84110be62b5c0378a15024e219c1ff81b70ff2030ca7c41b78be2049c24f85f3004a03bc003813d18de15847ac86531266282ca11412781de10442f985f515ae01bc50a81b7001e01e4ab0812701ce21840e640ef8be603bc2fb82b328d608bc0ef861122be471499895930b4616841ff93171232203486e82390e7206fa11cc24d0ec620bc14394ba83bf17dca3584d70bee51ac21f8795083a17c4159802101de17cc237846d04724c5c3fe8127039b53e406181df039908e603184392ade0092117c2b300c20c4a077c5f501de11149d6946b017103be2f983510116018c237800f0bee17c4a35841d089e294c3e98079096600944268a0b198624cc077915f0ac210e4335864881df018c3ca883480f3221488b400f801e17cc03c40bd80da060caef407980f202f41ec800f26ae17da05ec079095e219443080bd01de1b7c4dc8ca5056622140c192bd199e0896236826881df17dc00740bd801e17dc03c8861095e02f407783972bb63ae4875818321823fe2077c079095e003c0728d9507b603bc2f8811281df53ac0de82c881cb07dc0f18eb8817b01e4051835100c62194257800f1cd609642f88d95213a49a408f839907b612e453b829703ea20b420e95870e363c2c9a7902914022524272942b18da573a03cc00f0bee02f4031800f0a8201e42f882270b1d01e600780bd00c603941ca80790ec2202c25e84ab223a12e49f940e59a3a01e400780bd00c61504433808b004a0d441fd81bf0d4a03945ba8bb101de2c620dfd4bb111e4de411740ef977e028c35c8bbc81cb01e405e806310ce022c01281bf141603bc676888f297603945b98b0f16f22ca47f48b7681cb01e405e8063011600941a881bf01de223ca5d8225141633b45078e0b137e24cc0a481e1001e18140728b09163a2c5c513900d16361e5c0d4854d07523392077ca0f1c16282c4df800f0a82022c42280ef0f8622ca112c455081a02ec1cb41bfa8463902072c079017a018c04580e528d6223ca5d40e5817a018c433808b004a39045058a0f142626fc705888d01de107422a80e5083611bca888c03075e3ee43e540e5801e17c407240efa5d6003c2a08867108a39a41124079817a018c433808b06a20094007823104b207dc12590710be203bc0a481a1284609ac5058a0f0f2a10fc4998e0b137251ac1c68387027a193432985610f261f4c03c899527d22ed203ccb75166601e458c41a1829200940518e411f464bc471f95fd141e36947059102829318745da8bb10e9e2c5a077c0bd001e018c2f882590a82163a05ec6bd07aa340c9358499001e17dc0fb8eb908364af42248ff880d740a4505400f80d64b2c1ed8e2101de003c05e8d1d00c6019426281c91de502f60ad80bd00d6380c077800f00c6019468e8b6d07aa49ac0a48ded01863bca0a4c15b017a01ac701800f00c601945b683d51a060524a3185030a0a3b3424c80ef091a49f47ca878d153a16b436685e28293003c031806516da0f54681815b00d603bc01281bf06a20dbc1fd88892512107431381a113f220da035c0ef001e018c032806b098a003c43680ef801e018c032815b1a3a2194257862716da2e2c11c8a05111a052430d8271165603bc1c28f1684e301945b68b112a5e10d45c28ac1280905260ad800f00c6189c032886516da08e405e8b8b095e34745888e031352052412f909d04662caca978b84847301946aa8837070a2caa0a4c00f00c610e4032815b10ca189c1a88d1d13f22814485888d0c9a04f467f8905083a3c5a05ecd1d001e018c0328b1102b6052443284af0c4e2db411c8b8b0872056c0328b8906a21e647648a0113f2382c48584270c9a2e1c09e8f1b017a42ea11cc06510ca2db45c48d1d1622056c1a88b8b0f323b245008e0b084e07f62fe8b868293003c0ad802500c6019431395ff004a01942c1406b96da0f5403180650bfa3b14779400f801e028c433808b1a3a01ac7d588611a3a0362035c299001e01ac05188670116347496581190c5a0f04a9540bd82b6380a007c00f11b60a64965400f8ec234740ad82991c06003ca1a406b83fa2e2a007c15b0532380c007882d1a3a056c1e1838f0562097a007c15b06a2218401282991eb2380c05e84ed04e234743a28867011611bc25684ab248648a400b8a0d1416283c50980891c5e24cc7058d312a4e01ac00786670c99003e03587dd0b6e11bc3b8813d02920a5c00786670c910526ac9843f0831003e6d1806b05ea406419389a51b2e16442b9896d12a2003c0a485a504720bf2035cb6d16222cac5c28b81041201aa138c299011634740ad8e0304e21eec416875b1bda0e4c05e850509fe071a14cc86110ce2aac30d8867011634740ad83510bfa0ef405192eb10c20094352954903c23eac33385ef109628345058a0f142625ec6d188d31266382c446829903fa193432480b109ba187468485c109ea1cc226ecb3116e62ecc58b9329075e1d3c95a93750b790ef62fe808b1a3a) (q (ReplayFast.packedGroup 6 0x24032806310c20024032806310ce029c007809300120194031808b000e033c5948b7716f22c3c19b8e0501b22dca067c00900ca018c053800f01260094003808b02b60d441fd882908fa199c352814f16120724a8840a7804a0024032806310ce029c56c9554814f1d8c004808982b60194031808b001e024c1a883fb1052199c352863b029e375c576400982b6001c0078093171200245b6808900c6022c59580a7004a57fc36180cf01ce2e14376955a81cf0a140e640cf81460c5c7d540a7811202564308062811300245b680071712056c1a8808901462e2c3cc8ec91402382c6cb8b1118d62e0431a8ad915e902260078093012a2cac19b808916221d14418800916da001c5c4882901462e2c8ef87b913fe27e42df891b1c3a07ec0538b850e361c744c495870b6201cc16c82f90825029e0038f61171102560448ca7162102260448b2b17161d545c291cf15ea3c8431a8b808113099c0048b6d000e2e240078093069602243cf91411c3a246c963408980122db421a800f01260cdc1d187451062001c51d815b170a189c6aa8d17140228140fd820504e6382c446871b1abe13542668795039e11e40518b8b0c9e207a004c00f00d6002203cc86700c501ae3b094f512450026007809305060024595833717022c440038b89171638145c28911259900260458865032d001e003800f01260fec03c806300ca00241418b1100d602545c2808916561d045c54095814e025401240a790ca002204ac07900c6019400380090506211c18b406b80f2018c032800700120a0c4328317000e056c03c806300ca002443280252bfe0d445c28095014e4714a11879500d5029e003807900c601945c380092a9215d204ac7d303561ea45c5408980f2018c032800700120a0c0ad84451d7e4eb48e3841908260d8405b818102c22b5c06a400980f2018c0328007012a022400480e7170d0026053841d0012001c03c806300ca02245c5815b06a2003c39180cf170a02bc0fd836525f20f9c55c40a7800e01e4031806516da003c04980a70746579c1d240a780f2018c03280070012003c0448199019e2e145c3809302b60d4431388371402382c5c589ff1b461ea48a18e2f1c6a02bc3a3816316da28ec0538341068606c423d83770b2e341c2778038836320dc502888d16c628640e581cf0a1216920ccc0950112039e3fb8cc0814f001c0ad807900c60194313883713fe0024044800f0e46033c84b8b848013001c03c806300ca02540448b8b0c362db451d815b06a2189c007809307f620a459583371aaa10d41cd94c113fe28044fc8a03140a345c4938e0b1216268444680e7170e04fc0aa80fb08de066434f86a310be165c2d287d311ca2324207800911a619440f484f90ba50026493839b066e002405388d323621bac393823b2332083a0ccc3210362066479881d10bd2179c2e84199833203420d8c16b0c99066645b898b0c8103ee5b68b2b073647dc4cf80ab1806034491780fa82ab066423d8b6281cf020c3fb914120d62e1205cc16b015207a427c85d30b96232c45a840f01a211ec601408980f2018c032800716da28ec0ad83510c4e003c04983fb08722e040448b2b066e355421a839b298227fc4fc8d17124e234c48590d503d2193432480a90c46103a044c00700f2018c032815b170218d457a8e0307ce022406a8ec515b22a02044c00702b60d4403c862700c610e403280b9083a20dc4fc890b0c9215845008e0b13fe23e48ad800f170218d457a83e7012a1a5428184ff206201945b68b810c6a2bd4073815d0f1a16d43e985e515b2022430e903281cf024c2d68b8b23362b645c38557162250fc30e80490746366a05cc00700f2018c032815b0c4e10e45c0863515ea0f9c701809506a23cd41b380d50a06141407389f91216193409e8419082a0aac25880b900e610b454340e780f2018c032800702b60d445c58a1d20610256436807980f2552404a88670116001c0ad8351001e024c07381550cca211420e8861004a06c423e8d41023e284c44681d31bc6133419386671621074e1a881d3012600940d88d41141a249c4ea8667039b2b6468c41b18cce2db20aac86102aa039c003815b06a2003c04983fb105200940a7800710ce55120a7c33707363504361955b1b562834505800103de246c499864d0c9202b40cf84f90ba6232c2078433029d0556003808b23e5054e43085be81cf001c0ad823e81871c8c0e640b98ffa12c204ac86710c210fc00780950f16497a04ac079087e306caa4886710c2022c003815b001e02e404880e7012a055420a40b9907e306c21f8079000e030c158801702a6077c20a80b90361077e43388610116056c0079549012b024c04a81cd066e47ca04ac537012907364a280928187001c0ad95610a0a1e4a04ac7750e7501e6003815b001e00841598095087e306c4dc946b02a6219c430807907890256003815b06a2218401286a5000e056c1a882b310c200948af85612b2647147019423141624cc329813d194a4cc49408311279e2032003c00f018602543e985f10be6001c2fb89b9194a060c09e81cd10ce218460d802520e2457c13285612102282a0e6c0c30bee32942f989b9027a107400385f1012a018c21c822503be2194012822f039a457a117c7952ac6508a0e6c02508721f4c2b081cd0ca5) (ReplayFast.packedGroup 6 0x29c0318cdf0e8e3acc4ff8a0113f238bc6d188d31c161394a65890b192a38d46ec83372332450c1d48b34814f00cc37e80e7098a2b64045800d014d0456006811e81df054c0314001801a047c01986fd000e21ac044800d10521e5c5cc800102a5039e00380a3011200240198e450dfa003c049861d01ce21ac0458da9066e32dc08a8b1c81cf0024019861d000e028c006811f01121814003800900663914007800d0126434455e8b1b144e039c031832902e2287481494650cd61ad450089f9139e15b48c0834109ca532c48591990751039e00380330112003c04990d1144e2c6c30282f701160d4408d8b08811300cc0048007177a028c5df8797011204c40738b191d1e4a6c4e78b33205203ba073c009001a58645cb4089801200340198007177a2efc5cb800f012611f431a91b908162bf2020c5f306a100ce2628009105200cc2df8041105200cc2df809f06a202244308063029e039a0bdc767151d053e00680090ece066a073c00d000e003c0498bb3172a3c2c5da90290c6a26d457d8be515b22c5a044c829006616fc04480c380ca0252044c009098a20a401985bf00822e145c58861001a027c5c0800717120d44007809300c602e431a8f5f1621010613f8bb080671314004800f001a024c423847d0066018c17b808b2486283449380e71392275402084290186475c68c404181ce00cc031808b098a00240078093066e567c59580410ece0222073c00f01261314019806301ce003417b88471eb20d441fd8829029e19940bd800d0012163c5d8417b90520fec0078093000e00cc03182f706a20024006847d2486282c4238f59098a039c0a78665066e3bf42c78bb281cf022c0068009001e0104598872b0b1d00060458007098a0034004800f0f2a00046d480410b1e1d9c11040018f2a001c17b8351001a0024007809308fa490c509888d14162834493811f108e3d641fd88291ac243540a780010cca211420e858f049d00ce007809308fa13140bd8a0d1426246c44680e7006606c419b839b191a067424941b1800e4892019c4c502f6283449380e70066001c78580091506337c1154033800e3c2c032800f0126002451d8b8700662cac00689fc81cf1314073817b8012003c0068007087226f2073ca0b19860194007809308fa211c004800d000e20cc41a817b086e039c0ad94bf170628ec5c48b81261a153c339856f22ea00e425d40e79416330c41a8833083a199460980e70cca0024006858f1661039e00680092196163c9f8800d8be206c400380a301ce0034004800f0126073403281b300c507365c58b8716222e145b6899321a106ce430815b06a20024073800d0292022c0d8800725d6003c04980250cba0104352955b202d06c6433800d10ca065c0ccc5f906a1065e00380a300c63c2c0cb40e78be2039c1418b6d001a2e140048b87000e2e2451d815b06a2003c04980a31716264c66f8b2b02370cdc35a40ef8116018a073c00701ce18ec56c8afe81cf01940318867000e028c045800d0012039c5ba847f1665039e032806300f32184007809302b60d44012876d00f20cdc3528f9c80f30194031886701160224594400d8be2003403c8283050a0aa203cc00d01ce019403c40e7801a17c40ad83510012001c007809317122e1c5888b8b17ca26d4661807901b33b245c5400d8be2056c0048007001e024c006828519be018c0328b89261a2cac5b68337086a189c5c587991a6d0036762800d0be2056c1a88009000e003c04983f10116018c0328b89170e2c445c580b99d9237945f2400d922217c48bb8009000e473c152806300ca2e245c38b1116562db482d8b8a8013039c00480b90f2a03640068007001e024c1fd88291e16018c17b8867108a028c6d483510cca218401286a510962834717811b014e04040a780ee80131d8400380b901ce3c2c0318009001e024c430802501460bdc1a8800d01b2219c352884b142622345068e2f1b5210742f880a7020220bc077839908fa13349948327022b1e5c58d40b981ce02e4430811b001e001c05c82f71eb2028c012884b141e382c50680d9001a024c43380a702024c3c19b88d3022a009400380a301b20034004800f012638843b0839913a608c425e926d011a44742fb8ee70fd502e600485f300c6001c0518351017221940cbc1ab004902e61a880091c420e6408d80630872036400380a3001a1814007809307f6047c759866b205227fc4fc8949139e519448d890b261e193419b8c8d11a6065caf78435053602e470e419790364ca43768b7714722c6a08dc5f1001103be58795ed16ed03660d9808b10da022c00380a3013e0d44031800d0012466c1138f211e1640a44e793f126ee56b47399384801b329c24280090be200242f994df01ce1b84007809329be0364031800706a23c2c759811b046227fc69f800d0ec6065c39f852701de18820cbc007001e024c06c80631e160cdc2a38ff323d9046e003800f0126018c1a88f0b1d6627fc34c86e1124e46c4077c3371e160d4433593f1019e2dbc57b811b0535039e113800881b30024a6f85f1044e029e00780930d322184012800701460bdc1328a0d124e1b8419b80ef1426223450589bf12360d449f880a7019f18d446986ed15fd029e19b8c8d17322e6c5b78af718da3dac23e8a35133e442c17888d68013))) (q (q (ReplayFast.packedGroup 6 0x30f40d680ef01722dda043c2ad0391003e6e680930012001c0448001000a2dd457e8d9f16322efc862827f13562aac43640098112003c57e8cdf01122ec40448b19000e2ef45ba80a3177e0024747400f8112001c9758001000a021c1a8800f0c0a01943338063014603641e78d1d0b72052405a81e1237e427423781bb10c220bc25f802505ce1a9413a8855141a282c1a38e231c5e24cc698864d0c92052c27a85c1138d036666f8007012602249758001000a0cfc413892d13b2269c46989d10146013c0a494ff1cf2535c89c879710323a743834087811216a2007c089000e4bac0008005001e0f3c66f80d91a4a1d14043886100c621ac33584b5107227fc4fc8a051c5e242c44693112b9e1c2438381fb06d235f4071846b0be20aec2fb81f10c9a19240f084f10b1a2122043c00701460f3c04492eb000200943528275141a368c3968231190a42740dd85f10226021a06cc00717122db457a8b851622028c5c587971ce600266708008801f337c000800501260cfc003800f161e289c58b8b1b01462c743cb86b4801f024c0008005067e001c044800f08e24a3430e80a30261003e6e68001000a024c19f8007011231244948c5525d6028c0a48dac800f02240008005001e001c086811b01b22e1c5b68af517164f7c66f8b112732536a06cc11b0112001c011800f021a036408580930002001431d8cdf15fa2bec9a38aeb0dd63dfa098cb730d0a2c3a08dc00f021a0e6468d8dcc81b3018c06c806507490436003800f021a4b2a085c0010ece042a086c00f000e022401183cf021a000468d8ec510c216e408782cf01690436000800500c6189c0328b6d084a3334502888d1a363c5a003c00f0112000466f804f0be205ec00383cf010e0abc0f981f704aa0da46be80e3187e29fc667811327b221843c140078112003c66f804f0be205ec086800f19be37342f88089000221840129003000e490a086c00100c6043404f83510cd64b7c42e811b13fe2b9208dc0930002001449389b726ee18d47278af2821b10e401280012006373408640079b4e001a086d429000d003e007810d10c2045607083e7105e2d74000855321920da49238618821b003c04f835107ce02240008ec515b2040443082ef00c6189c0328b850f5202bc78681fb05ad003e8e78ad9004a0f9c0448001021a04542d48f59001e14cc0678e03183637b40ec91f12139003e000800500c6003c313806523f62db208ac86d0002024c044810d000a0094299810100463d647ba8463022904360008005004a0f9c0448d1f10da024c80181010a660cfc01183510d4a3c8c50589151266033c60d81150cce19242b0810d0f2104566458b86821b0a5c8e38d6b0805033e06e90948113172406788290112054a073c78115321dfa044c089194e2c4c073919b15ed039e5b78b9b00020014193894f01cd03be031866b1b9a024c0008005187a06b48e48ccc81b3018c0328001000a4f7c8e640cfa3363c848cd8063011200040028b6f15ee38841cc83cf10da024c04f892106a102268cd861b259617cc11380cf012600048cd861b000a022443080252006222c50689270712033c0498001000a222c506863514262234493919b0c36337c3b08dcd2136247a044c0cf01260224000800506a2466c30d806325be19ac43680831b9a2b940d68a05111a18d48e58af2819f466c30d84970bed02268cd8635194e2bcc57f8aeb1c42089c3e583cf15f60224049408b867e10943cc866b048e20e2044c001000a0cfc3cb80a31ce6033c4e840879502021c83d403380023002007c8db00022d74070832d0596491c358400d80f60252004c3270002001441487f514da11dc21280ee800f00040028093067e44847cf8fe527e90006045806300022194003800d0012009421c8e411416330c06c82ad0116018c003800d001200044328025087239040198a0d001e024c19b92eb11a50006044800f006600040068009000e2dbc5bb8b75046a018c5bc90f718aa283c4308db30049022604480630117001c000800d10ce00245ba8b7707ca003c0498033066e21847ce8024811300cc0008009294208d2019c0010012001c007803316f22ddc5ba8b290116018c3cc8cdf0b5243dc05383508067219c43280331d7e0224111819701cf0bdc1a8408980c6001c0068009087221940128e411416330c06c83e1011220ba06cc065000e056c5c480d9170502260078009001a018c21c800710ca1d1405180251c8228346d1931307c21954762961480f307d4aea403380c601940049209055a2caa000c0890002001c073800d17322b64976400180660194031800100f2039a019c00102b60d4401986fd0012001c007809314762e245c3810d0116028c5c58b2b1326046a086c00d000200245c38007171228ec0ad83510066391437e800f0126018c78580a317161d1c7b3862701b240a4a3286b52302043450089f91292273c2b6834106ee0dc412084e51216485c1d440e78002056c01986fd098a0024007800701ce2e1c588943f0e960454031862702190456003808b01463eaa073c0c30002056c1a8800d000e00240198e450dfa13140078093004a11f472a8e5d0d66213c8ba8065141a018c0d0892701160de44ea40a7a05226d2000c0330112001c07382f7022a00041a880a30c0a0024722800f0126) (ReplayFast.packedGroup 6 0x140420d400989be21c2003c00110e100160008a5716ce2f240a681470b79000600388650002001418b8f07000d00160008009000a00042ba8006800b00140034009800e0024035800590ce0012004c00710ce17f4002c06300ca3bca000c0050be2002401280070002003471083eb07c23822006c009001a001c0bf9186801b219c0034005800e00341ea8d1b1d8a38844338865105e018c01287450be60d4400c8101000a0e0a00cc00710ce0f547628e2110ca009403186352a05001603186ab0002001433580190fba1f8c5258bb10f52287481489f90047282c4858cfd0c9a1b640a684010e4247b200ccd810356283450587a90f621ebc6d18933148e2ec48c189a50d560004002866b140d0036355800700020014049800d10ca0094243884f1416330c00394f510ce018c432800120121db4488932325fa17cc20e8c9706a10036003800d10ce001c02780930c3600640bd886500c60004002802529c203cc20384748033001c00080051c4221941f08142801b5284003400990ca001e011800716de02249aa400780122b6400380230002001400c8829006216fc043841f012611c457b800d1805001e00c8093010e0e6c00080050066249c0038023105200c42df809f023e0d44238800904ce391c625837f01ee020c0448afd10c2018c33595bb0bd61244469408995b20022041c00929be20a401885bf0012020c00080050032024c2388087073600cc493809f06a2312c355841f12360d6c011811f15fe022c04a40338002001441480310b7e027c1a88087083e27fc64b8094806300640498087000200142388009004600c44a58a0d2116490c67e94df15ed00c601184c7004600c400c8093010e0e6c00380011c8e249c0028f9f01da107c48d83550182002478e8eaf14260fbc4468d5b038604d2018c08700620064049839b0002001420f891b08e2249c0038e4706aa02ac1ad80230066222c5058a13111a267c04492cb0c0a22043778f7c81130064049808707360004002841f1116284c4468d5b0386246c49380071c8e3e7c076835501824edc0044031806200240118b950c6a2b6457d40318032024c000800501123c740188a0c8113008c26340318032024c043839b000e0004723892721de08c448d80a3000a107c238800900463c747578a130112223401840a38032024c043839b0002001420f84710012008c0038e470d56222c5068a131b56246c4468231099a0c5404493db259502263b48001000a0fbc14681fb1c79021e003802300122b6437040098012022404382270002001400380230032047c04980a316522c3c5b9839d19b60252051c0070046006408f80931bc602d45988b090146025205ac007004600040028019013e047c0498de308e20d44723841f016a3f9c87184cd157a2c5c5138325063e218403195d10cd6553448490210de2158a05ac001000a00360068948810f021c00380230002001400c811f16662dd46cf8b191f4209fc67a4087800e000400c809f06a2024c391886100c6441433582351bc603bc07480868113002404f835110c2018c032808916d9028e00c80930002001423880072836139a043c019000e0004a0d8c9710a627fa011c5f10046021c0618b6c810f021c011809f06a20254044c019012600040028471000e01943358b8b16563c14588408780020014011809f06a2211c30d80070032391c049855100c60194a0d866b192e27fc502891b124e22342f893df16562db41cd835502aa03ea011c5f1003200048018007000a050c56c80890046021c17d8aab2671022600c800700020014049802502862b6434c90031c8e2432043c001000e415400c80252006391c01183510d4a39b4509888d229e1f7437588548033001c00080051a3a050c0618019010e02240fe4087810e02262f88018810f1c8c0038001171634749ac8b110e9e21840038b2b16da2c441d7800100c630ec11986628033001c0008019010e02240518ac115b25202051c62d011204640008087000e0f0456c95f48113006496540878e52006668e8018806711dc7d34019800e000400280330032236c08080870012027c1a8886100c602245998b1904fe0ebc66d8bb08113018c21c81010cd600040028ccd13f2242c5008e0b13fe38bc3a2861f0c9a1924698814b029a022419c88d30dea1bdc2e98617125627148cc84ba811319ac0038b090ece2cc4a9b80af0b1a13c40174087800e021a00cc033000e0064043cb29046a018c43080088033021c00391bb010e56a4043804f00660004002817b0c6a2bf400c8afa810f013c0198007000200145968af716de2c4c5cd841f1f5e252c0bd891b14fa2e52019c009000e0004002809f06a22414113940d10c2018c08f941b0cd6390c0b28a05111a573c019959b165100ce0008005000e390c502888d283600cc5848faf15d900ce00380012836001472189ff281a18d409b40098066001e00480070a660452003c00901122b641f38ec5000e4bac0808001000a008c1a8808700ca018c43080250d4a3dd40498d1f034208c484e846f0c5a1b3a043c08900460d4400483e7105e1d1456c8ec5000e028c0808001000a2db461d8b8513262c4443080250d4a2142007c09f06a100260048cdf2056003c0278009000e021c54681ec810f37340498001000a018c043809f06a2)) (q (ReplayFast.packedGroup 6 0xccc03782d710c62114046838900f103ae00882a7149a0192008c795002203ac42282d681d70d8405e82a7072a112c16b4011854e0d8405e879507260b2c16c80110caa0364075833701f500462e281d100220ce406c4393854e0d8405e8393072b17140e8833907a629cc06c4393854e195406c833701f60e4c4fa82d687270a9c32a80d9066e03ec52681d901ca1994080813d0c9a24cc50582d710c616fc87480f285af0d6c07442a786ee00c2075c49905b20b5c933945700e6104c16a82a70a3603aa1b0c6fd06c10e461648072871b17ec032430982c20bdc06a407988320c2403c40dbaa920192046c08d00f2036a1c4c1610591004e33d80cd0026183a1c3c3b501850e1631d80c287070664032437b8c5a03921bcc11906ef17c409a41cf839e072c4c0437188061024363814b0b490da62e38849080a257a1b1c93306c615bc3244363926624dc326834510910d8608080f30f2e02f21afc99317150d76480806486b704043cc80f286b33c2c8c54125824a55221a8c0ed020e0e047e2835c861f19a418743218a5e0c5e4af89630c2e55a428c4313aa9215ac25889b886231c6438f876b14d10c3e3368876861b5524aed8ed080b3372469189b51b4633b449989bf13a21c243bf8c6d20263f6440d82c303ca016209bc0d9026e18e42f88b2a86172fac07d83a302290c1e08080bf275e1bcc42a430384b22d6a152c96f061a414202cc2e90549015e02c805685fb0084aa4402d893200b217dc07124a1000e3cc800280db01b4a8b42f98c861a5a17bc6431ff10586321816085eb190c70142ef8c86160216dc6430b0d03ae075835085b31a1c1a842d78d160d42169c68f06a10b3e32d835082af055c1a842cd8cb20d42165c68906a10b263468350857715f41a842b78afe0d42156c57b06a10aa63008350854b0af4487405780ae1e82013c02710f50a6e1d084808143137c0504299a27a2312016c3d305a5004e016801281031d94040428d87a6394a143c09500c90a160388a9a805300a4565427f89de14c213bc3cd1285036e24e80da84eb525405f4273805a1422015c02b1145087e3b5821e84e300b444c426b8056225a134c02d10f909963b2901084c71d945534255861e5812127c765096d091e3b59582813f027c0324241859a1c0211fc7bf14b908e63f985f6846b41840714233abe60392117d21f01b108b69d480bc845751840714225a06e16fa111cbe901c508867a4811483fb01343b281fc83e307c41d983b915e63d740f4820f84b623a20fec2531a9e0b6c1818e7683e32ca41df8aed1eba07a412d813683df4ebc07980bf020202f473e946718d905d607980bf022a1d3c0d841219e3a04845054001800205d20f6c00114d507a60008be683c700044fd41df800241220ecc001142d074e0008a2c83a300041164035800200d2096c0010259048e0008122839b000484641c9800229420dcc00107e906ce00090f8836300046bd41ad800239420d0c0012b7d0676000949883370004920419780024c1a0c1c0012a1505fe000944a82f70004554417180024d220b2c00126d1056e000939482ab000498c415380024b5204ec0010139053e0008d52829300047874137800233a209ac0011a1504c60008d44823f00041fb411b80020fe208ac001163d044e0008a56821b00045bd410b800221ba080c001179103ee0008b5081e700045e740ef800221a2074c00117a903960008b9c81c700045c640d980022ce2061c001160502fe0008bc0817b00045db40bb80021dba05ac00117c5028e08789ac813f00040298d0a812b000412d8e9081271bac8f640898a720dcc1cb40838a7217ec29240639da2216c7614033a38a5522012c001013e0d4450b8bd51eaa192200cc765223900360008da3110e20ac6bd4009895e027c004808d004a0e5caed83070826106c05f818302c1002600084af0032105420e800d013e018c0198083052e0394004808917aa2edcad88b1f010e20d43e989ff059238bc768824902be0d649e495ae8113027c257800d00c603946ca8019082a10740198083052e002404983cd1cc20b243e98095002e043c0448e02812b000402792690bbe17543b7855c8127000404f84af001a018c0728d950032105426f808307f2022e08488e88033000404f84af001a018c0728d95073200cc041829703ea06d405d89dd00de0604934937301160b2400c8e6081170004004809f06a21f4c435904925b601ac97595e313d226fc3c08b1b176636c459a4089857244a4537863724e22bfa043c00117aa2f249388bb681070004257809f01ca351c4384063a176018c1bd400d895e027c1cb800d04a6092c85d90c1017e02f40b0406b80022f545e48bb7163e2ce47648c0728ed003600084af07220e641cb82310012027c1a8806b04be4bac0fb8eb9001a106c20e81b905921f4c0418bc9176e2f0458f8a5f0e9639d44ff4083a5d6578c8a389e913de330c62a872d04ee2f0a035c4af1cd655242fb8064801312bc012839700123ae48518cff060e3bc403c871f09fe02fa032c00117b5002600084af004a00241c84025895e027c01281e30825009601284af013e018c18582c90c4a1852031d0bb056e01b405d4033a57a0032012c025021217c4018c0011d210096257809f01ca36540008d0b00330f4c438400d8826) (ReplayFast.packedGroup 6 0xdca001c00301270d8490e814501b1019e07c80f70069000e0338093000609b43e4409383d2019c431808f073207a40f1800300ce003c1b080d9066e03cc116879501d253e450e89f9012e036419b80e9001e19ac50e89f9009a13a40ea8885037a00ec04980be837b242c012856113b21bac53880bf0eca46ba04bc04d1e023ad41c8916f095206f44ec92ad0dd602fa033c225011e03cc06c8003045a1e541b0809700ce07b453081cd02770cdc49b89d911a238ac4e78a0b134e139440d8d93182e1c2440387811ed6454410185c280cf07a40f18361000608b4047822500ce03cc06c8c1b022e04ec19b86a5030602fc0c6c03b00c9060e37587dd1f3504ee08b8382812f07a40f18361000608b4047822500ce03cc0f18003016a00ec0ec80e5044a0d8406c833703d2025c49b81cd1836045c03240979416364c0808c1b0c5a045c0714067809a036419b80f30f2a0e6407487c902e21d9401d80e503b2019c49b8a0b1096222c67e87d30b8a11bc7428097052a0cc43e885ad0275019e0ec80e50652019c814862d0082038a033c9831416019c7758cfd22e2165c1ba896109ee188209dc5b10abd023e1b083a1026d02160ab946b0551000e0f1800327b608aa001c0030c5a0e54119401f809a3ad407f813b002e007c0c680848007023c07787bb011e000c0c1822503d20d8406c839f018633240eb845f08de0d8406c839f01860cdc0f181e9073201343b58085002e03fc0ec8081060d060e0f4836101b20e7c0618cc903ae117c00181e3073213ac197801727b608ac1bd80ff820e3ad2048c5db1095023e0f4886303d2000c1b080d9073e030c0f19585011e03fc768832f0ed6413438b809081ff0e640f481e300060d8406c839f0186060c047958505c60cc419784e9002e041c0e080ff100a3aea171c1e903c6000c1b080d9073e030c0c1808f062a0b8c00b9153048e1f3a171c1d51c1e041c1718c8103810c560f1800306c203641cf80c32b0a03fe2d88091809a1dac2af408f86c203641cf80c303c6039410d862d0455000e3ca81e90006218c1b08137074203a40798361026e0e841cf80c3066e07a40078091011e078c026876b211208ac07f880124e903fe333804d1d6628047058091017e03fc8f683150c5a1c9407285e50a721572001c79506c2078c0f48225000603cc06c8337073e030c026876b211203bc3dd81ed14c2019410fc04d012200ec29c80bf01fe157418a85e5103e3bf44e7400380060d8c90e4003abe20d841d0921d044a078c0f48cc91e962cec0f6800316661d7c0268247043e1564039437385761e321b0c3730be20d8407d4395aae60d821c8c5f1003f362400f437391d203ea1b1c1e303d2045c1b0c63904550c3647486390be22d0a136c86303d1034e026851701a6087a134c74f0e9a045211ec34b076e088210dc76b044e013454741f5822624cc1b1864d0b8a04f420c41e18c62030a0b5c0b7295e1afa0a2c39f01850036080879506c202f41c885bf072a02fc379835b01e603a43ea800d10c6043404680fb0153148407980bf1b961c7c091811503f6575a046c52110c617c409a89010436037c0fa861308c900a6084830d021255247c795db10120dcc42f400d872216fc1b0800d001e04041ca80bf0de603cc3ce879b00ca186c071866706b603a405e81130f2a3bf44ec88d511a626d44e7897711b2270401881450c1e030405486a70d4655240f08029011a033406c83ad231a147c86140298faa1bcc463895d0a7e05ac328856f005214bc06c8dc91e2a1d3c08a416b8c8e1e1c20740a9801e199c08986490c9a02a40b585bd03c255220a2c101017e03cc30d86f311aa23644ec89170cce1f5405e81130a0e182c13686490c9a15bc2b6851112a6256c4ae805f0a5e05040a287350a7e08f4134426d820202fc07987d50db655241d68bf702461c7c06c811502ea20840fd826d06ad0de61bc80c285cf003c333869f1da21934324861f05ce052c46b40438ebe3924953825317f61c6440084fb18ca0dcc0218396872b0d8405e8795044e0e721c8c361017a1e541c88395073b00fc03241858e361c6453485af10860be40c284188737145c08180d383ae034a1cac101001a02fc37988d3141a16142f08e7c87270a5c883439186c20e4c1c880be872701043528101001a3e721c8c22701790e262c483891fb90d3e2f880e485b3089c05f42d785a60e42075c36706ca004605b8078801b00442f8800d0061004609a800d86c202f43ca800d01c600441c982d701d607d600784af0bee49bc2a081f303ea21141cb841b08aa041417b40eb8b8a0ce448080d8802300340718361017a03ec19b80d912020b5a006c01106c202f43ca860500ca00fc1c9800d01f6074419b80d901d60b5a006c60500ca042412d800d05b20362006c115017e04340808339029e1714257839701e608c43a783270faa05d400689bb1296274447e882104f21b9c1a784d487270044085403f8eba5524835853d007d0e360f483f306150e2614b8f3b08250cce19b85c5001203ea16cc3cd1b8503ae007893b0bf603ac06e80d505f216bc1d640eb88a21df2046c79d0f36128a008c361017a0a9c008808d05ae07442e2833901b20f4c22d8051043a0e34199408d854e0d8405e879501d603ec19b80d9214211141ef89e113c6)))) (q (q (q (ReplayFast.packedGroup 6 0x4a7a04ec723067202f4302835506a6080c07d8f570156091447888ba80030c9408a85c5083e00ec08085c503b21b8c000407783ba042c09b87a3021a01642e280bd19de24cc4df8a7d022a01dc2f8809b039a006a04dc7f707f9006e00780e503b2187c0868113001a04040fe824f252a030c0c5801b04923aa4073407783ba042c09b87a3017a01642e28339021a107c67783530406082c48a800f022603ec238816508060a5c0798077039a1bbc6b387030fee21243c986690bd215842cf407783ba04dc3d180591efa1712002c5c5028e05340a589bf022600340808005053e032432787d90b4a09cc25386690b3d01660ee810b0be217dc010854100b20acc3d1810d017a03cc04e809b00ee04d402680f11836011c8af95931e76173c4bf40f18a8211540c480df03264ae4af0409d826e1c8c3fb809d0dbe3a1463780fb08de12c425985d7007a2b5408a823104120bca04dc2b3004212bc36f90a3194a22143fe8f3b087e06d42a2851d22be0e5c2e7824b0176155203bc541022206fa02cc5f10216077409b86050f46043407280590216003c3d18101039a00342f8810d0bee00840ee81370e463c6c04e809b0e8a077c70d91bd049a1f4c25882db00ee03ec19b813511a2209c02684e5195e03c43c08335052e06e4627841280ef1d142fb81df049a1cfc8de8017096215042f881dd047239ac03b8a77257a44b416e89ed0509026e2f8810b1e361e8c0e6800d017a17dc0ee8137026a026c25782591cd649a4a0c409b81f60cdc6ef88d1022a31343b2824d009a1c24078809a850b21042a5828e8487058c62b813e80b302f405f86eb016a003c0798113001a040402c87d50a5a14ac1218efd11a2234c71589b5139e313427294cb132206c4adc8e290751090e08080f3017e1f5494d800d0dd6044c19b833b067a03ec2e58617095e254c4768285136a273c0d8854d04850a1667689bf1e3e0e24287409d826e0e6400183af013a3652136c84f08de166a0fec3d703f908e63a281df07ae0c0a119d46b0bed08b60ef8265016908ae0a88885281d08961778792843f310452042138e121c1c10688e712b20b0c32441dd8be223a40ee41e981c2136a0eec1dd03d20ddc0708513190d07a61098901021a07a408583770472038428980e1108e03cc3b880bd01f621143ca80532386186408a81df03f6141c193870f136233b447e888d139e54246af8e371ce608dc11d85e7113d084e0ee890124fe0ddc07084db05f601ca0f4c7a3021a07a410981150776030c19680e1190e0b7c861828909b5084e1cc81e903db17c42fb805304960aba0f4c1bb0be2027a0ddc30b17da04320c7c259055d03463528c9e815702ac06841738d4e169202cd2eb022602f4080800d017e1f5402c40c98ee20034089877f01921e02096c12d0d4a05ca096c0bf0ee24ebc09680e3001a044c4258a0b126626fcac8829702e6199c230864d0b8a04f4225841882e70e0c096c041017e03cc3ea86910ee2003437988630102282c4df9591052e1474096861901c20362096cf7d126e171419b9111093203ea040c5850b7d01be0c7869100de04b408080471836218c2f884d709be138c22585bf01ca05542e28173010203ec72c847482e7099c3918071013a36640b98954831f116c97e412d8ee203642f8822701ca076405e81cd10c61dc407985bf14c236cc7cc8a0d0b8a38bc4698fe9066e045400a80fa824f218c2df4093888a0dac1b383dd2329023e3ae853d1f4900ce33791ec80070d8404780d9066e044c001809303c607a41cc80f3009a020407481270b7e003c096822b0cde063c30d803b017e080405e876b01fe06ec6f591ed0b8a00344428032837702fc3798101110a1e3c01994c305220a4c1978ac481ff075407f418f83d2023c09385bf1d5604b60f193db011e049c2df800f010203a4079836101b20cdc001822d0f5228744fc890b0be2003c074866b23da00940e686eb0ac2057405f401f843e007a093c081108e03ba040c1e9000608cc22e884504da024c0f1804d03d20e6404082890662049c16a828b0eca4132093c1e903c6024c040811704da08b4119808f073204b40ea81270dd6073491e92fb017d049e04781e90102218c11282cb0d4a199413680f306c2036419b85f101ca45d446981ed1eea11bc4c885c51b8a049a096c28908ba0134a6e8eb5037617c48b7408183d2218c112826d03d208cc0f18093000601341cc818f05a601cc198808100760a2c14282132a9102060f481e304660b4c0398331108e09b422e80930006013404780f3073207640f68081025a0a2c167d5930381020602687652552025c00b80811c1d063e17c81d7031d09b60f4823308ba078c04980030732091c03981d7108a063e0c78f00846701c403781e304661d9413641ed86c2023c06c833703da07347b98d92846708cc0f4806f011e078c049800307320b3c17181d8859f023c11981e903c6000c167876b10c6054c09642e38be20b8c27188448517530c14542e3809a475475a42cf80e201bc136c10303d208cc03881e30126000c0268399235e1384422423383d2218c112808f03c6000c079836101b20cdc34882c90b5e1a9411980bf030602f43b58718846706340f141c185564e9c1ff82cf277906f615887ff0f1d051681a85d281f31f9422340978ff2) (ReplayFast.packedGroup 6 0x7c409b833700620194031801713d1018e3fb853d06a2338a01bc005026e00048328337006e4bac49b89e90e9100de31c800100ca00ec9da8005026e2e1458886ed06be36c2017c20b0862371a00bc99d126d002e5c48b43170e2e2c19b8bf4800b042c000834b00c6043400286fd0062019408c8f15006e045405f812301f60e3411d800b0f7603cc0978269064e17140828a671252108462388fb0dee366c13c804b0422238c449400b80c60004002803100ca00dc05f8f15022a048c07d823b021a003408080f31f1605d2002c00102160014018857100c9001603180bd0216003c00080e3021a044c1a580fb000a1dc407980650c36199c01780bf016a1bac00b85c503a211c462389d911aa234446989a71332251c46c8c55126a058c03b87ab0f5a020c6ec8d0906d2002c29484f500ea1a9c32440838fbe204440781cf0dd21344363808280ef1bac469893511a231544ec89cd134e38ac38491430a1a0dc482582bf03ca4a4a00bc02f0002042c00b8004805f0004085800500ca00c404e87f70a7a00ec07889cb19c61b042e78469247a155c09580ce800b018c07d810b001e0004071800d02020734002802f0b8a07440e988d511a2273446c84e50cce02fc05e811301e602d43ea8c6d10321b6c230402f80c602fc080800d017a0004086810b001e11440188065011a03cc3ea90d1022a01341f18bef06ca162c06e821500f205849f0400580c603ec00080e3021a042c03b81d100ca14f401d81bb022a171423881cd0202003405e8113001e03cc0ef8005064e42dc2118421005e25244e78aba805f003c67689330e0e1c246b682e70c16142c0ff802f0c5621240594077800201dc032408da9d63142041c6a302e5001619385c508e204048718a7512920a8414e8005114901de29e810b0002114401d8077024a114429e800f1dea552431581071f8a1d0c360904f083218240c082f680ef047c075406382160004031816b0ae200c2031c10b000201dc018806528de41940318f15006e1eec097857908e20cfc0554063800251bc83283a700ca00c404680b5180a279c4f98c21111a018c2bc8471067e35fc0768083015718e40c9408387c6013409c81c32a921aa42674063811a042c0008077002f0194018845102a222140318ef52a92005ca358c6f0aee08ac40285cf17de02ec041408d821601dc000906528de01943fb809d01e202ac2bc8231180a308c0464077800205ac03b803120ca00dc0c84193970e30945884191800200c478a8639170e2c445c5930d0fce334201bc2170a3e430c01b407782d60004832807728de4ed4085800f0c7202d460289e919da34d44f78c551c1626fc4998b85170e0d7c5c5926129961f9c3504077800251bc9da803b00ee15e431c833f00762e1458886ed222a469a03bc639000251bc1d393b5170a2c443768757234e27a44f78ced1c1631541af8b8b1b163c7c0fd807682d70004032412f88a20c4a04ec45102a2018c77a8017013a306c189409d88a2150caa481f309a651aa03bc5070002042c228860906ca01dc49d81912b7a01c42d5816b07c604bc2ab855f17ba02ea03bc45106ca1824283800113262db45c48e69013a01dc588812f17ca38dc5c385e517ba155a0c5c561235106260a1857882f714f46c3954882cb1d64068415fab6a2cd20a3c50b04e2174c4248671127a1932091c59d04ee1f1428f83ac82371d7419540598ed60162082c5c506363c543ae819b022901d6375853f06422384285807481ef1adc2e0864881e314f43a140e78412181a055c74519f202d200dc10d076205ec0a7801a8153169429f84a7114e143471a409d88a218241b283e300ed02361d38e4c80ef52bc05b90b28003077400087a3021a03640858521044e01dc3dd90630622372c0fd878f022a1f4c44287ff10b2053c0ca8603011a03ec1c78397020a046a046c0f31b96045419382270a42048c05f8113066e02a411d827911ee23d447c8cef184227448528a3d027e2afc4104077844e02fc079800d02024f6c08a842713a2368c5f280fb011a492c153405983f655aa000c7a3017a000405f86eb03ba042c09b810d00b2171420f8339001e044c05a80f30be203940ec893711aa234c46889b5139e236449a8c4d0c3e0274806807708e6335c3f0956902ca14ac7ec884880ef1bac49b89b500ed02760a5957880ef193c03b87ab114e129c29f892b0a5a342203bc6eb11aa236449b89cf136a38ac8a18823061e21dc2c686488003077409b87a3021a000400183af0762006e08a81fd0185000608580590f46171405e810d03ba04dc03b88f7124a252400081cd0de21bbc079801b0be226a404e82091f4254242378231255a2b542ee8396813b1fdc07381148037171409b841f01e602ac391811301f6438c6bf8e4d11e603dc1a740018f4607740858137021a01642e28077129223dc05e80f3000217c404e891d122e242c00d80f1013604547d0950908de08c4956815f04920e5a078c2090136045200dc4e5017a043407981012b56006c08a409d8b8a17c404e40e78eca3402055c4731ff5027605e810d14fa04540fe813480031e8c0ee810b026e043402c85c500ee25247f38925083e0ce400780fb08e2438c6ad8c03099a267c0e180c3063e00043fb809d122e24c40b28403027a0a5c3c7923d107e)) (q (ReplayFast.packedGroup 6 0x278c3e282c902a500b6068802d070501b63dd8001005e0b5c164806c81a300b402040838596000406b8ee508ba148c15681c6805b1e8ca3987a3054e00140828143010615e4000844b005a02740eb8a691992054c38f851f05f1020e04187a3020a000c9da86390fae059458840838f4604140a182a701061e8c08280050006041c31c8223207e0342083c7bb0eba237c891956b0ff2147c28b8a6905de1e42082c7a3054e026408287a3000616ec9d78da101a1041600287bb00020a9c123876b009a392438c839b0a2e53344744103800227d40ab8cc9059a054a076c0010896126477640118002116c00884d9082a02dc0ab8c5d19920b5c0a9406d83820aec0364097805e0b4c04b40d78f76372a042c76501ad00160008085000a3b5c028804511d225bc5b280ce81d70c047ed40e78eca05ba023c289008d01c68e380d5045201c43c882f9056d033e152860312dd02a605484a10d5d02ce1e480a9094206bc8aa8fda8153471cac9821f284d028e05192fa813b000424c9110810b3b5c00287a3010a050c04cc25b00c902163d180051dae020e2bc8001149a23a201fcaf507722caa013c0010932112c441400593d63b5c000801d004e2d240028b5f090e000c0a18ce70b762ec2013ced7000200743d190650f4600140c4800500062fe472387a3004e099c5fc89e913ce308464e891521f6159c0d385a50b2e2324477803f0af1009e4f38c9d196a18e49e2400593d6000476b801d000a009c6a180030106077c0688c9f03324bca041cd430002021406888e9007602d2013c0051dae04640008099003a1d4c00092ff13d233b401386390015009e3a9800325fe27a467689e7193a0fec30280830082000c3a9815f1d123fa40138b4c81333b5c000801d000a000c0008099010b0104042409997f2279c64e85bb0131001600287a32685021631c8282800b3b5c00080a9013a3b5c04280050619021600084592142306c8e391072b260ffa002ced7013a2fe44f480010166018c04280970c7200145954097983600040a980970592070403940858002112c04240b397f21d4c4f38c9d07f60464744863901562c440138b2a81571a94552405d803a0002013cbf913ce32742b38c2113de23ec3a98001098a20c419b8b5704121e2429f897302ee24e422082c700ba009a054c01d0005027600086390f460a0a046c6671559022682987d708de0e4c636408397f2279c64e89e9137e2c6c6c98f6b18b643ec352901c80eb000422589b900e901de000844b005e0b4c1648073055636fc20c84d928a101d60008c191b7e02dc2ca4063859600ba01fc4f323a23e7c19f848702d900de3b28cf88023000422d88ad002234aa014c029005f00042258085008d00a600082d30592306c03982ab059d005e3528f2a8027516c110400b970a2e245958283242900164ce8b43170e40fc7be8cd116b20a0c5884001800a004c085800f0002002c3dd803700620194143810905a214d404485391bda07dc0f9879120c6168c177400b82160014000803100ca3d4c01440058026042c00281370002002c08680f301f6019401f85c5083e00bc3dd8017017e3e0c08a876b1c925522017c0fb08e2107c00780e30cce0cdc089810100b202fc03186f3005d01660328031073a14f410b95490eba41ac39f87171e72200412a9596807f00040858065006204340028003002604dc00783fb007e01d405f80fb066e038c089800d0202018c37987d5124a27644688043027e245c2728fe11e52016421882bf1b8d01662b488d7094611ec47f90b506f9002e00280030026042c09b800100ee391c032946f20ca15e4238841f0016005c31c8223032601644b9400b80ca00c4005853d0eba41ac39f880120160954ac44077800a000c009810b026e00040188065007e002c03ac7bb037a3b44aa491c50ad60c4c44284b108a611540838ca50206362431581db0265002e31c800a807f042c0008065002614f401f875d20d61cfc664880120161154b034043ab021e0201bc013000a042c3dd87f70086237a00bc01302161fdc8354013821600140008017002500be0bc89490dba356a009c0e30c5a18ec0328031017a043409b80f3002602fc05a807511ee273c017825b021204540a78209064e09e401b823101120b42017c0bf0dd604dc07d8003066e00bc6658fe0805f00bc19b8243139e26d44cd8925001e199c08980830c9e01dc35187df22861ba46848821001a132c293837f01da0b42041c337136a266c4a489250cce1a9c0e5847b1abe1ba41bf8815102e067c07a8d0910fe21cc27a89a71216192a03bc6670152193c2d2853f0b2e26bc71784a7114e2304654850d119e183c2b280c70eee110a03ac0bf01c60194018810d022604dc676807504b6039c08a4075817e04dc37580fb066e24da009c0f30c7602f408681131ea6006c01d853d01f604540ef833704120c9c00988f71292273c13c82811abe08c411b804b15aa2244006853f0bce38da009c20919da25e46778c2b002628f41ab92b70946182c2e64063817e03ec19b8efc806f00343688100805f4034651802e802f042c0028137000207c400b803100ca51bc14381091ea6451c41589e913de33bc47d8639170a45045888b8b1ab254242bc82311c75005e002810b000200dc832863928de08d460289e71842) (ReplayFast.packedGroup 6 0x30845c887b5106a15e487d84a7083a002c141801f1686001477585a4804f0004077401f855226e4159821f289d005e19c83370b8a293407d401180020ce4199400d887a1a0c06686ac800b0a6c1768b0a8003001400680010052116c97e8378801b00a400680010022116c388821d01b5004602e8383000a038c33380110b8a040400f8115004e03ec08985bf0d4a03cc00b80471eea282c509814d02961be437d89330c9211842b6831d006900460028101001a038c014805d01e616fc017813d008e034400840478cce1a94326914b1b2500be000845b19aa01e4458400d800a038c00f8115004e03ec0898001017a03cc0ef88630b7e00342e283830cce1a947ba8f1d1416283c4998e0b0c3e19340a6814b0e42207407c88a710360c8c38a400d801a00a400f8001008e00bc03b883f05ae0b4c1ef90a1043201c4695404780520014000800d003e011c01883ab08b2428460d82f9256201c2023c00110c616fc35280e30cce024c695813d07be193403a893308de4d7a006c05d000a0734080800d017a007c08a802701f6044c01485bf01e6077c5308047009207442e284871bba3f4433085e70bd228345058d8f1fd601a40ff82608093007c0ef800108b601240fd90a106ca0dac05b8d388093363c38494b10111011e00280f301c6007c08a80010052116c33386a51b26130c6728a0b064614344df920303e900a600088630092001400f85bf0052011c3dd80830d4a01440aa4047805200142df8049003e045401380fb0002131408080f314c202445068da317ca0b62014c0050b7e0124013801f0002011c014815503b2112c0288c1b026a17dc11980df03ae26e495c8aae80a3018c000844b108a09b433282891416062c9d340498002218c0328029000a012403280d9004e03ec19b801f0006066407985bf0202019408a80fb0d4a3c946c980bf141a0e743ae821720d6023c29e89270e2e095c9f2873f266a3b3c7c740498002218c0328029008f001406c802701f6007c0808115017a0cdc70280f2805b1bc43844027800200b40138051043a5524013835d0059009e0008863005a001400f80f30b7e009c530800d0202011c07281990d4a364c50589bf02aa046c04e8657017d011e00285bf004e04040068a61005a007c07980011b66282c49989bf02aa27d4081813d013a34a414b86672b220b640714027800a007c014802702a900b60008863000a02f400f81df01e600042df804708b601440fd802d14c2003408081cd1b1e36cc42680e508de061c075949c805b0014023801f0002014422d802d009203942f880cf00610126000845b0c36012497e81348093186c0324047800a16fc05e801f022a03cc06c8155013a0a5c02380e5005229840808fe9296231b2023c00501b216fc05e801f022a03cc0238f2d0201011e002801f02aa186c013c02700c9007e00f806527b600140008127000a011c080800d012a181405e806f017e02d400f80e500921acc080800d01e602fc42380bd016a044c0408bf103de33940d484c31416283c0f582f1057a24cc4df8e0b07510126302800501ca03cc0ec8db319ca06a4505901d0091011e04a800501e601bc05f87dd012e02d405e8113003e099c00084c503b2011c4258a0d141e38bc6d18e0b159a08c405487951836532c0b386eb00ae0fb438340a98596000472f8844808f007c0028095017a01bc07980bf012e1bac07294d91b4a282c118893700020f4405480d908b653b47a180468153000419c926b0b89025e0028001024e007c00280bd00de03ec05f80f30002076404b804501b20cdc0c1406f800a00040938005017a02a40068101039a02543b2801f01ca03cc0008db3141a38bc04b83e9009a01bc08b90d700e6141c1988e990e1902a63b280050002025404b8045009a01bc08b80a121ae306c039851506620b94065803c812f007c09a4095800a007c072806d8c5a038a00fc5f1003d01264df8f6a803f000400f80450061007e0008863000a007c03680e304b600141c2401f809200142df802914c2040400680d901e6000407d833700da00ec3b5803107d204b4123807303ae007a036d3db009317c404a800501e602f42df802914c204040e6800d01b203ec01d80b5027500a60028029009203b40aa404980921eec0028029022a186c2df80d901e6044c00180fb066e17c4071815500da054c3528667030a1d1408380bf0fba08ec4258cb713a6283450586f5091e249c6d1893323621ccc32685c701ee02b418b40498052001402480970152038a051d549014605ea054c005000205545268384812f01240148005004e0552024c00501b200a408a80bd041216fc0798831000603ec0a183370be2038c02480bf0476132468294a31369012600285bf005205542f880e30002112c00180d9022a02f410480970d4a199c02487f907fe3bb2024c53d03be03c411886c10f2615842e784690c92155c4c8804911f209f2014c5f10052096c002838501c500a600285f101c6036400080fb007600a43dd876b0e32392431d8517018653340694029800a03cc2df80bf066e02f437580a9005217147b984f281531a940c140058002218c002405d90c60002016c3c9015202ca002c0050f461eda002c001000a0a9c016805d226a014410e80d505fa23a202ec2a700ba00b2068c00107be))) (q (q (ReplayFast.packedGroup 6 0x5c526811100be5522006c03f0062002c013849f01fe2214aee400b804e003c000803f01c6012433580bf01e6036408985c502b60ce403d842b0bd6002c6f589ff13f200344e7863b018e1bd437986f7126218b406181450c2e0394481804b022a09a4102802b280209bc0a5892a8097000408980bf0dee1bd431788e70c2e012406c807b139e03cc133825b0482124407d82c5057e1c94a2e85e7090500fe013800f0002012433580bf01b200fc008c35b02020044038403f8032000401f85f101ca011c00080270be2003c024866b0096127c06c809301f6044419b85f700bf26e4a5d841d00ed012e072821b008f18d4061403f8032009c0078001009219ac05f80f301b2044c2e2815b067201ec2f589ff13f2273c0fd890b0be203940ec80251a52187c2b088d30296053437a86f30dee14840a2861702020b0438e892b0f2a1d143b5881b04de045419184ba803700040248063106610743ca831128f1002e19c842b0d590006000801b001600a611380308037009c000800b11d2004e3ae954920d614f46a588011da2565a000c0470002011c117804704ea011c009803f004e003c33594c5243a09a400d8dd1198e1ec43cc841d087a10ac5ff89e7184227bc47d89e919de09a442384c50c6618fc014403f808e004c90e808f007d004e0238027026e1294025813504ea5314007866b002609a46e88cc70f2a107402f8009137215246f68fb31109017e009800f0cd609a4663842b291d012e0138047026a12941e88d992a91011e474804b0c3618e415c8046809702240488027026e003c0f1866b13d6012c58c8759014a37446638b610f2a1e6420e8bbd062623a2025c8e9011202440f1875113ce30844f788fb13d233bc2628119004e04dc007866b13d609a4663842b087a10746e887b10f32006c423861b0053017c24f88470c7201f419b8c8d098212ec4a088950096025411d8c250cee00a41c040959622220c58d407d969a220c832405f83c61d444f38c2113de31544f482691c8e2cfc5198b0d289a130402f823b184a25044b18381034a119c24a873300fa14ba049c4a507a600245268d9513523b3412f88851d09024601388e900160f4c6e140898112023e005863927b60a0a044c20f000600fe005863901124f6c01f8df9170d02269ed8b8a810f19bc41989f912161932041d45b070e036202dc11900920dbc2628a4d0b8a016c820807b04ce12242458a0b078e433c29f892e810317c40714079844e019201fc03f165501de0fd8d1680eb089c00c40718de647b201fc04700f62d6200fc1a30c910066013800f0016036405e8049000a03cc50e89f91216007c0a480b50be200942b0803f0fee001c53880190f25007e00f8006807b16342788c730585007e0058049017a03640798027001e28744fc803f0016001405e80d9004e03cc03880bf00921ea40078a1d13fe007c4fc890b1c5e044c30287f70be200942b08a710f2601442c4801904122b4473d843d1521006607287f7022a355c3b2803d003214dc70d84a9056a18d40ac80c3009a0282038c049001e28744ff8e2f19b2080c3d48e350dd627e4485866b022618142f880e5004a34a416184f111a602c42f6406f809210ac090956f01f611bc8c7400180024b3a012c00100490026000800880d700040434069800253e2031c00103650176000819680af00040b8405180022a72024c00101d1011e0008b8e807700043e4402f8be20012016c66b0081001e00080068053069424a401b8f5e19cc6e8400b8f4600160008005017a0364079800b02e202d400d800101d2038c007866f017a02fc37587a9106627fc7178cd9069a234a00dc0f3000203a4071800f0cde02fc37587a901b24604419850b13fe28045028e2f1b46382c66c8dc1040621d408a81ad0052006c086817f1492287c19e914310e600d40e2814102f900a600080e901f60cdc019401b893e0f440328fb70061002e000800501e6036400583990006006c014800f1956077c03580a300c900a6023800b8002001405e80e901e60364016800501c602f407980d9001600a401781de8053000407480fb066e00343d48679106627fc00f8029022a00be01d837a8017000400280e3017a03a407987a90cf220cc4ff80d9001600bc655811503be007c014400b8002001407480bd01e60364005802d821a54bc0c681148017002c0c681de8017000400285bf017a03a407987a901c619e441989f9193a280470589ff12f638bc06c8113003e00b407d83371dd6002a016c001000a03a405e80d901e61ea40718679106627fc00f802f0052098c08a4029923638bc104802d0051011e023800500360362023c0050006011c13180030732055493582590551011e00280bd01c6000c13180010b7e000c1cc80f301b203a4089811502aa09ec1da8d030d66030c08480e4807f073400889d88017159c006800b094e0a64340850d018e183a017c00101d21ea406c843d019a2b440d68015022900a61048fd3256e09c200fc43b0416429a005c5a501f233cc81940058002001431c8b2b170a2e3c5c5899d1de61ea40078db10cd62c44604803100ca096c00140058c722cac0028003007e026411e4005800218e45c78b8516562e2c6628b6d0f5208d451d8c0917f219f4335867f13d227bc4f3800f19da330c03d88fb193a) (ReplayFast.packedGroup 6 0x1fdc29e80f113961b042b0878f28ca01a42d3869f00e630fc95682e109b20032012c01d00161fdc7a9805d1352009442d80070ac201dc2ee89ca805701240e4801d0016008c00780bd143a27e448587f70be2039401286350ac2030c0ae80510b660352011c0d9003a072402480d7004616fc05e87a9003e04543529029141600ac13d80e28057007405585be804700742df8023005600740e480d70092038c05e801f022a1a9413d402b8706008e00e80410b8a00742df85f101ca00740e4804901ae1acc05e87a9143a19ac0d5902913f21f8c011401f803a00ac07180070016007400f87f7006e039401e81e08057002c04d801f8016007c0668028803f012400e85bf01b2007c06d80e3005600bc07d804723660432023c049003e488c4fc8061011901162f8803f81ca0114023402f8016012400e801f0112094c017803f08de038c2a180fd01c900ae00e85c501b202f42df802b01f607240249421143900ae015800a807f002c00e819d0111007e0e48049001600743ca87a9014202f200ac72300150046024866f003e23aa005c007003a02fc013800b00220054007801d0392012407d81010de601f405c8114802b072400e8049017e0044013805504d202cc118800b06b6003c05381b08023007405f800b02021bcc01380150022006600e80e5010200fa008c1c900920074013800f016a02fc00581010faa1bcc1ad80090166171411881b1136a330c4df8efd00220d1c1a280c8802b01240e4801d0c3602d405e80bf001604043ea86f306b6009c007804f0032009c03d8015021e024c00e81c90092045405a80bd017e002c08087d50de60d6c013800f0cd648e49ae85e50a0e068200cc1c9003a012430d80b5017a02fc00581010faa1bcc1ad8027001e0064027c0fb01ae01240e4866b040248e40db91810bce17a44cb84ef0ee5006600e80490392035c080835b001e002401785c501c619bc75987fb13f21a9c3f6400b8016006400585f10062013c3de87bf0109013e025954900be034c006851f0115002e00e8027017e002c02c80bd0dd6013c01fc1c90092007407280bd0f52003c335863523da030c01f81d080b3016400e80bf017a002c013804f003a0394040c03d008d013e06b80490392007407d800f0c360804040400b804e003c03a80b3009e002c6e189a904be020c17a80950a420342027c1c9003a012406b8027001e19ac252807b06de02fc05e80b5015e1ea450e86eb13f2460448585070122045405d820703fe013c07280251a52163427891ed109202c4052404f8212043c027888510be18a42ad4091804e129403a8d992a92027a005c01d009201d40058099019e024407180c1083a141c3378d0d023901f600e804906b601f49ed81d10066038a02cc059012d037600e8049039a17140e88d2f06b1006609a801900c9036e2f8809e81b301041c140d7803a044a024c01d0091015e00780d70fee17dc0348e8514a612cc17b402f80ae00ba063c49b0562031a00ec7a3003a00c206bc7f712d5033602980cc803b007400340038006084a000c22d000103560f4800081a70eb400040d185d60002067d4090001027e04f8000819b493400040cb93c20002063d107000102de132800080ab015400040b3a3a60002056c9e3000102a63be8000814b000c1a440a399760002050c97500010276001826a813353ec00040979e32000204ac7130001024e7818000812330b4000408f99420002045c4570001022693b8000810b42e40004083a19a000203ece7f000101ee688800080ef32cc000407587920002038c003041901be1b6800080c711340004061888a000202fc21d0001016e10a800080b30f74000405787960002029c3e30001012e1ef8000807f00041ef8445001e32ec24f9107238e0bfc1b684eb01ba0754184401d800200fc00e4017802e0002022c053000100fe00080270116344201ec045000100be0f68000802319d4008402d8002003c3ae87f7047e3bfc55a873b159214ec29b82248057039c000401b80021d7489191f50e350066000852101c218642fb82eb00c2463200bd1d31a220004070838b1dbd00562b88000802310bc41d400d86ca0002005ca9f0001001600083df14e5000e1a58001800e0004013800d002a01e2000c00d0002002c00180f3009202f4008800f0cd628744ff89f91c5e242c00a80251956012407980bd0f52001430280d9022a077c7f48fd304ba00f200ac00b1ea6000a008c001009203cc05e87a90016000c00680d90b7e00bc0ec80110106045400a806f0b89004600080050016000c0068399010a05548db926a801b006403280170002004405f8049001e19ac00c800d0016000c1cc81351352129410d828d01261ff486f85d91e120e3a00cc0170016000c00883991b85005e00080490022003c05f800b01e6036405e86eb143a02bc4fc834d13b1004600080bf00ae0044071837b0002004407185bf0016000c06c819900b60e12008c00101e616fc3ee85f103b2000402480d90b7e03946c08a0b00f6171466185210016000c0008049005a006a005c00b004e006400b801100b1005e01380010022038c00587f7003218b483580e4802301d4005c001017e009c00780490cd600fc006800b00c9003606c80110091002e005803f001a00c40008027093e003c024866b01b2)) (q (ReplayFast.packedGroup 5 0x72400680d9000e004400a810d001203ec30280e50002073405e8341002e29944ff8a0113f238bc705890b1bee38e4adc854d000601c4472893c802f002c06c8005003a00440038015000200ec33285f70042005c08a8765049a016c8de81f90e7e04a416d829713ca01ac147841d0a96023c0394017804e001400e80d9009200340e4800f01ae19cc33a800901f60d0c1a08007002a04341fd8001017a39cc19389d1139e36ec71789bf086e1b5478f4015803a00140138009039a0062008c00d0392012400e80270016001400085c50022043492b8115016e0372008c005003a009c00381cd0032009c0058007016e01d400b818f0bed001e0058025001a01240e4800f000a009c00e80d701b200040e680bd0be2038c3378a65247246044ff8a010b26142c7178e0b09ca37dca058c6d19ee0ba4162800703ca15b41fd8009054603ec4838903007201fc260862f01ea050406288a8800f001402480d9001a003c06b801d017a17c4071866f14ca00040e689f90b8a1fb4007804901ae072406c86a70ff5000600281c9001e009c0068049003a036406b8015039a02f43e987d90fb6006c071866f14ca27fc4fc8e2f12f634fc48580070e8a077c00080fb005603948f681d106820d0c011802d0a16019c01c8011006900b60028049003a003406c800b01c602f433781cd0e1a183c0fd80310182014c026806f05220a540318251066900ae005802583be1d140988bfc800f003c0e4800d00920014013801d01b2035c00a80bd0036038c0e6866f2302142c53289ff1c5e37dc6b689f9121634fc3ed87d90066079c00380e5003e002407d83190686019c2cb8011927a2ba4008401f804e002c06b80d9003a079c2e281d1068e02dc0a382070229001e06c8049000a0074006801b01c6073401987d3003e001c011c02701b2003402480a3093e04f442f869f010d007e00e800b02f6074200dc01d003601140ef401b8c0a17c4002801d001a01240e4800f002a036407287db0fb2073405e81d91d9219ac814946513f246044c185690586242c13f89531a5218840cf853e801f001400e8100801b0014024801d06b50016003800b003a003c006801f01ca001407186310186012c05687bd0035007e0078061001a55242f880a9019605a2007c00b004e00b40064005801600340028028801b002c00e81c9009202f43d48023001e003402b80e30cde20cc4fc890b004a001c005800d0046007c03080c7093e166467889b928710096005801d001e3d4c07280071a5204f4051400d805601940e480490016007401180bd0f52003c33585c5003e045450e89f91216009407d8305021a) (ReplayFast.packedGroup 3 0x2c00180790001000e013800b0002004c0144001803a001c072806d003a001c000803f03bd000606c8049001e07240028027003a035c00081cd017a000c071866f14ca46044ff8a0113f238bc70584e51bee502c63681e5001a0fec0048c7501f60c64481400d800a072400e800f001a012406c8001017a000c071866f14ca280427289ff1c5e37dc705940b18da0ba44fc890b039a460491c8593000e039400f80328007001400e800d01b2012400781c9000e00040e680bd0022005408680030086234c8f69001057e274433a867303ca38e404e4003804e00740028049001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476559 : (runProg 6 (evenMask 217) (s2476559,get4 s2476559 0) p2476559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h100 h105 h112 h120 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476559 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2849,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z852,Z3877,Z852,Z852⟩,Z1440,(R u121 (R u105 Z2109 105) 121)⟩,⟨⟨(R u71 Z301 71),Z3327,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z977,Z3954,Z977,Z977⟩,Z1544,Z2346⟩,⟨⟨Z503,Z3519,Z503,Z503⟩,⟨(R u71 Z1142 71),(R Z4028 u120 120),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1679 65),Z2548⟩,⟨⟨(R u70 Z664 70),Z3716,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1346 u59 59),Z4113,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1900 u69 69),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2884 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3902,Z884,Z884⟩,Z1483,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3380,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1022,Z3974,Z1022,Z1022⟩,Z1565,(R u48 Z2383 48)⟩,⟨⟨(R u44 Z543 44),Z3570,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1174,Z4046,Z1174,Z1174⟩,(R u100 Z1733 100),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3762,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1379,Z4131,Z1379,Z1379⟩,(R u70 Z1935 70),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3199 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z3920,Z916,Z916⟩,Z1505,(R u44 (R Z2247 u36 36) 44)⟩,⟨⟨Z421,Z3425,Z421,Z421⟩,⟨(R u6 Z1065 6),Z3990,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1585,Z2420⟩,⟨⟨Z584,Z3611,Z584,Z584⟩,⟨(R u57 Z1231 57),Z4064,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1786,(R Z2645 u123 123)⟩,⟨⟨Z735,Z3805,Z735,Z735⟩,⟨Z1395,Z4155,Z1395,Z1395⟩,(R u7 Z1971 7),Z2787⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z3291 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z948,Z3938,Z948,Z948⟩,Z1525,(R u105 Z2320 105)⟩,⟨⟨Z463,Z3488,Z463,Z463⟩,⟨(R u70 Z1102 70),Z4010,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u128 Z1628 128),(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨(R Z628 u69 69),Z3645,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1309,Z4084,Z1309,Z1309⟩,Z1852,(R u100 Z2681 100)⟩,⟨⟨Z792,Z3840,Z792,Z792⟩,Z1414,(R u71 Z2004 71),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2855 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3881,Z860,Z860⟩,(R Z1454 u61 61),(R u44 Z2130 44)⟩,⟨⟨(R u71 Z309 71),Z3335,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z3960,Z992,Z992⟩,Z1549,Z2361⟩,⟨⟨Z510,Z3534,Z510,Z510⟩,⟨(R u71 Z1150 71),Z4032,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1699,(R Z2563 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3722,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1354,Z4118,Z1354,Z1354⟩,Z1905,Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3052,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3906,Z894,Z894⟩,Z1487,Z2214⟩,⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z3978,Z1037,Z1037⟩,Z1570,(R u48 Z2387 48)⟩,⟨⟨Z556,Z3577,Z556,Z556⟩,⟨Z1184,Z4050,Z1184,Z1184⟩,Z1758,Z2607⟩,⟨⟨(R u7 Z706 7),Z3776,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1383,(R Z4136 u120 120),Z1383,Z1383⟩,(R u70 Z1944 70),Z2764⟩⟩,⟨⟨⟨Z141,Z3231,Z141,Z141⟩,⟨Z925,Z3926,Z925,Z925⟩,Z1510,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z433,Z3443,Z433,Z433⟩,⟨(R u6 Z1073 6),Z3996,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1589,Z2425⟩,⟨⟨Z593,Z3615,Z593,Z593⟩,⟨Z1237,Z4070,Z1237,Z1237⟩,(R u100 Z1829 100),Z2649⟩,⟨⟨(R u48 Z746 48),Z3824,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1402,Z4159,Z1402,Z1402⟩,(R u7 Z1977 7),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z3942,Z952,Z952⟩,Z1530,(R u48 Z2331 48)⟩,⟨⟨Z471,Z3496,Z471,Z471⟩,⟨(R u7 Z1113 7),Z4014,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u128 Z1633 128),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3665,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4088,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1860,Z2688⟩,⟨⟨(R u1 Z802 1),Z3859,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1418,(R u48 Z2025 48),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z870,Z3885,Z870,Z870⟩,Z1468,(R u105 Z2148 105)⟩,⟨⟨(R u71 Z313 71),Z3351,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z3966,Z1001,Z1001⟩,Z1555,Z2372⟩,⟨⟨Z521,Z3547,Z521,Z521⟩,⟨(R u71 Z1156 71),Z4037,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1716 u36 36),Z2579⟩,⟨⟨(R u70 Z679 70),Z3737,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4122,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3910,Z898,Z898⟩,Z1492,(R u44 Z2227 44)⟩,⟨⟨(R u1 Z385 1),Z3403,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1045,Z3982,Z1045,Z1045⟩,Z1575,Z2393⟩,⟨⟨Z574,Z3589,Z574,Z574⟩,⟨Z1200,Z4056,Z1200,Z1200⟩,(R Z1769 u36 36),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3783,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1387,Z4147,Z1387,Z1387⟩,(R u70 Z1950 70),Z2768⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3235 u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3930,Z931,Z931⟩,Z1514,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z443,Z3456,Z443,Z443⟩,⟨Z1079,Z4002,Z1079,Z1079⟩,(R Z1611 u64 64),(R Z2431 u112 112)⟩,⟨⟨(R Z602 u5 5),Z3620,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1275,Z4074,Z1275,Z1275⟩,(R u100 Z1838 100),Z2656⟩,⟨⟨(R u48 Z758 48),Z3828,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨Z1406,(R Z4163 u120 120),Z1406,Z1406⟩,(R u71 Z1991 71),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 (R (R Z3316 u112 112) u120 120) 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z3946,Z963,Z963⟩,Z1535,Z2336⟩,⟨⟨Z481,Z3503,Z481,Z481⟩,⟨(R u7 Z1122 7),Z4018,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1647 1),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z644 6),Z3674,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1324,Z4093,Z1324,Z1324⟩,(R Z1874 u5 5),Z2700⟩,⟨⟨(R u1 Z811 1),Z3863,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1422,(R u121 (R u105 Z2093 105) 121),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2880 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3897,Z876,Z876⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3373,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1008,Z3970,Z1008,Z1008⟩,Z1561,(R Z2378 u112 112)⟩,⟨⟨Z527,Z3564,Z527,Z527⟩,⟨Z1167,Z4042,Z1167,Z1167⟩,Z1725,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3758,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1375,Z4127,Z1375,Z1375⟩,(R u6 Z1923 6),Z2755⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3182 u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3914,Z905,Z905⟩,Z1497,(R u48 (R u44 Z2235 44) 48)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3415,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R Z1054 u69 69),Z3986,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1581,Z2398⟩,⟨⟨(R Z578 u108 108),Z3598,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1777 100),Z2639⟩,⟨⟨(R u71 Z727 71),Z3789,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1391,Z4151,Z1391,Z1391⟩,(R u7 Z1962 7),Z2778⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3246 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z939,Z3934,Z939,Z939⟩,Z1519,(R u105 Z2309 105)⟩,⟨⟨Z453,Z3467,Z453,Z453⟩,⟨(R u70 Z1093 70),Z4006,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u128 Z1620 128),(R u48 Z2439 48)⟩,⟨⟨Z618,Z3639,Z618,Z618⟩,⟨(R Z1294 u58 58),Z4079,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u100 Z1848 100),Z2665⟩,⟨⟨(R Z787 u112 112),Z3833,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1410,Z4167,Z1410,Z1410⟩,(R u71 Z1999 71),Z2809⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3950,Z973,Z973⟩,Z1539,(R u48 Z2341 48)⟩,⟨⟨Z493,Z3510,Z493,Z493⟩,⟨(R u7 Z1129 7),Z4023,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1659 1),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z651 6),Z3708,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1336,(R Z4098 u120 120),Z1336,Z1336⟩,Z1884,Z2712⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3873,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1427,(R u121 (R u105 Z2102 105) 121),Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2850,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z854,Z3878,Z854,Z854⟩,(R Z1450 u61 61),(R u105 Z2112 105)⟩,⟨⟨(R u71 Z302 71),Z3328,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z978,Z3957,Z978,Z978⟩,Z1545,Z2348⟩,⟨⟨Z504,Z3521,Z504,Z504⟩,⟨(R u71 Z1144 71),Z4029,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u105 (R u65 Z1681 65) 105),Z2551⟩,⟨⟨(R u70 Z667 70),Z3718,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1347 u59 59),Z4114,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1901 u69 69),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2885 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3903,Z886,Z886⟩,Z1484,(R u105 Z2207 105)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3382,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z3975,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1566,(R u48 Z2384 48)⟩,⟨⟨Z548,Z3572,Z548,Z548⟩,⟨Z1176,Z4047,Z1176,Z1176⟩,Z1736,Z2594⟩,⟨⟨(R u7 Z701 7),Z3763,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1380,Z4133,Z1380,Z1380⟩,(R u70 Z1938 70),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3200 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,Z3921,Z919,Z919⟩,Z1506,Z2276⟩,⟨⟨Z424,Z3427,Z424,Z424⟩,⟨(R u6 Z1067 6),Z3993,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1586,Z2421⟩,⟨⟨Z586,Z3612,Z586,Z586⟩,⟨(R u57 Z1232 57),Z4066,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1789,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z739,Z3806,Z739,Z739⟩,⟨Z1398,Z4156,Z1398,Z1398⟩,(R u7 Z1973 7),Z2788⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z3294 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z949,Z3939,Z949,Z949⟩,Z1526,(R Z2326 u125 125)⟩,⟨⟨Z466,Z3489,Z466,Z466⟩,⟨(R u70 Z1103 70),Z4011,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u128 Z1629 128),(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨(R Z631 u69 69),Z3651,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4085,Z1312,Z1312⟩,Z1854,Z2682⟩,⟨⟨(R u1 Z795 1),Z3841,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1415,Z2005,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2856 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3882,Z863,Z863⟩,Z1456,(R u44 Z2132 44)⟩,⟨⟨(R u71 Z310 71),Z3337,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z3961,Z998,Z998⟩,Z1550,Z2362⟩,⟨⟨Z512,Z3543,Z512,Z512⟩,⟨(R u71 Z1152 71),Z4033,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1701,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3726,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1356,(R Z4119 u120 120),Z1356,Z1356⟩,(R u6 Z1909 6),Z2730⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z3907,Z895,Z895⟩,Z1488,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z3979,Z1039,Z1039⟩,Z1571,(R u48 Z2388 48)⟩,⟨⟨Z561,Z3578,Z561,Z561⟩,⟨Z1186,Z4052,Z1186,Z1186⟩,Z1760,(R Z2615 u59 59)⟩,⟨⟨Z709,Z3778,Z709,Z709⟩,⟨Z1384,Z4137,Z1384,Z1384⟩,(R u70 Z1946 70),Z2765⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z926,Z3927,Z926,Z926⟩,Z1511,(R Z2298 u41 41)⟩,⟨⟨Z437,Z3445,Z437,Z437⟩,⟨(R u6 Z1074 6),Z3997,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1595,Z2427⟩,⟨⟨Z596,Z3616,Z596,Z596⟩,⟨Z1269,Z4071,Z1269,Z1269⟩,(R u100 Z1832 100),Z2651⟩,⟨⟨(R u48 Z749 48),Z3825,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1403,Z4160,Z1403,Z1403⟩,(R u7 Z1978 7),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 (R Z3312 u120 120) 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z953,Z3943,Z953,Z953⟩,Z1531,(R u48 Z2332 48)⟩,⟨⟨Z472,Z3498,Z472,Z472⟩,⟨(R u7 Z1116 7),Z4015,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1634,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3668,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4089,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1863,(R u100 Z2689 100)⟩,⟨⟨(R u1 Z804 1),Z3860,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1419,(R Z2034 u36 36),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2865,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3886,Z872,Z872⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2150 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3352,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z3967,Z1002,Z1002⟩,Z1556,Z2374⟩,⟨⟨Z522,Z3550,Z522,Z522⟩,⟨Z1158,Z4038,Z1158,Z1158⟩,(R u100 Z1720 100),Z2580⟩,⟨⟨Z682,Z3739,Z682,Z682⟩,⟨(R (R Z1372 u89 89) u123 123),Z4123,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z3911,Z900,Z900⟩,Z1493,(R u48 (R u44 Z2229 44) 48)⟩,⟨⟨(R Z391 u41 41),Z3405,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1048,Z3983,Z1048,Z1048⟩,Z1576,Z2394⟩,⟨⟨(R Z575 u108 108),Z3591,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1212 u120 120),Z4057,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u100 Z1773 100),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3784,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1388,Z4148,Z1388,Z1388⟩,(R u70 Z1951 70),Z2770⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3236 u59 59) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z933,(R Z3931 u120 120),Z933,Z933⟩,Z1516,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z448,Z3458,Z448,Z448⟩,⟨(R u70 Z1086 70),Z4003,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1612 u64 64),(R Z2432 u112 112)⟩,⟨⟨Z609,Z3632,Z609,Z609⟩,⟨(R Z1291 u58 58),Z4075,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u100 Z1841 100),Z2658⟩,⟨⟨Z760,Z3829,Z760,Z760⟩,⟨Z1407,(R Z4164 u120 120),Z1407,Z1407⟩,(R u71 Z1993 71),Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3317,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z964,Z3947,Z964,Z964⟩,Z1536,Z2337⟩,⟨⟨Z484,Z3505,Z484,Z484⟩,⟨(R u7 Z1124 7),Z4019,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1650 1),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z647 6),Z3684,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1327,Z4095,Z1327,Z1327⟩,(R Z1875 u5 5),Z2701⟩,⟨⟨(R u65 Z821 65),Z3864,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1423,(R u121 (R u105 Z2096 105) 121),Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2881 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3898,Z878,Z878⟩,(R (R Z1480 u89 89) u125 125),Z2170⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3375,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1009,(R Z3971 u120 120),Z1009,Z1009⟩,Z1562,(R Z2379 u112 112)⟩,⟨⟨(R u44 Z531 44),Z3566,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1168,Z4043,Z1168,Z1168⟩,Z1727,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3759,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1376,(R Z4128 u120 120),Z1376,Z1376⟩,(R u6 Z1924 6),Z2756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3917,Z907,Z907⟩,Z1499,(R u48 (R u44 Z2236 44) 48)⟩,⟨⟨(R u65 Z405 65),Z3417,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z3987,Z1057,Z1057⟩,Z1582,Z2399⟩,⟨⟨(R Z579 u108 108),Z3602,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1778 100),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3792,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1392,Z4152,Z1392,Z1392⟩,(R u7 Z1965 7),Z2784⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3247 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z942,Z3935,Z942,Z942⟩,Z1520,Z2311⟩,⟨⟨Z457,Z3469,Z457,Z457⟩,⟨(R u70 Z1095 70),(R Z4007 u120 120),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u128 Z1622 128),(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨Z622,Z3641,Z622,Z622⟩,⟨(R Z1295 u58 58),Z4080,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R (R u100 Z1849 100) u108 108),Z2675⟩,⟨⟨(R Z789 u112 112),Z3835,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1411,(R u71 Z2000 71),Z2810⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z974,Z3951,Z974,Z974⟩,Z1540,(R u48 Z2342 48)⟩,⟨⟨Z496,Z3512,Z496,Z496⟩,⟨(R u7 Z1130 7),Z4025,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1670 65),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z653 6),Z3710,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1339,Z4099,Z1339,Z1339⟩,Z1886,Z2713⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,Z1428,(R u121 (R u105 Z2104 105) 121),Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2853 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3879,Z856,Z856⟩,(R Z1451 u61 61),Z2117⟩,⟨⟨(R u71 Z303 71),Z3331,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z979,Z3958,Z979,Z979⟩,Z1546,Z2354⟩,⟨⟨Z506,Z3522,Z506,Z506⟩,⟨(R u71 Z1146 71),Z4030,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u105 (R u65 Z1684 65) 105),Z2560⟩,⟨⟨(R u70 Z668 70),Z3719,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1348 u59 59),Z4116,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z1903 u69 69),(R Z2725 u61 61)⟩⟩,⟨⟨⟨Z35,(R u57 Z2927 57),Z35,Z35⟩,⟨Z889,Z3904,Z889,Z889⟩,Z1485,(R u105 Z2209 105)⟩,⟨⟨Z368,Z3384,Z368,Z368⟩,⟨(R Z1027 u5 5),Z3976,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1567,(R u48 Z2385 48)⟩,⟨⟨Z554,Z3574,Z554,Z554⟩,⟨Z1178,Z4048,Z1178,Z1178⟩,Z1744,Z2595⟩,⟨⟨(R u7 Z703 7),Z3764,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1381,Z4134,Z1381,Z1381⟩,(R u70 Z1940 70),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z3922,Z921,Z921⟩,Z1508,Z2278⟩,⟨⟨Z428,Z3434,Z428,Z428⟩,⟨(R u6 Z1069 6),Z3994,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1587,Z2422⟩,⟨⟨Z587,Z3613,Z587,Z587⟩,⟨(R u57 Z1234 57),Z4067,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1798,Z2647⟩,⟨⟨Z742,Z3816,Z742,Z742⟩,⟨Z1399,Z4157,Z1399,Z1399⟩,(R u7 Z1974 7),Z2796⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3297 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z950,Z3940,Z950,Z950⟩,Z1528,Z2329⟩,⟨⟨Z468,Z3491,Z468,Z468⟩,⟨Z1105,Z4012,Z1105,Z1105⟩,(R u128 Z1631 128),(R u48 Z2450 48)⟩,⟨⟨(R Z632 u69 69),Z3661,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4086 u120 120),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1857,(R u100 Z2683 100)⟩,⟨⟨(R u1 Z798 1),Z3854,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1416,Z2011,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2857 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3883,Z866,Z866⟩,Z1457,Z2135⟩,⟨⟨(R u71 Z311 71),Z3339,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z3962,Z999,Z999⟩,Z1552,Z2363⟩,⟨⟨Z516,Z3545,Z516,Z516⟩,⟨(R u71 Z1153 71),Z4034,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1710,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3733,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1365,Z4120,Z1365,Z1365⟩,(R u6 Z1912 6),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3096 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3908,Z896,Z896⟩,Z1490,(R u48 (R u44 Z2224 44) 48)⟩,⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z3980,Z1041,Z1041⟩,Z1572,(R u48 Z2390 48)⟩,⟨⟨Z564,Z3579,Z564,Z564⟩,⟨Z1187,Z4053,Z1187,Z1187⟩,Z1763,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3780,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1385,Z4138,Z1385,Z1385⟩,(R u70 Z1947 70),Z2766⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z928,Z3928,Z928,Z928⟩,Z1512,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z440,Z3446,Z440,Z440⟩,⟨(R u6 Z1076 6),Z3998,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1609 u64 64),(R Z2429 u112 112)⟩,⟨⟨Z599,Z3617,Z599,Z599⟩,⟨Z1271,Z4072,Z1271,Z1271⟩,(R u100 Z1835 100),Z2652⟩,⟨⟨Z751,Z3826,Z751,Z751⟩,⟨Z1404,Z4161,Z1404,Z1404⟩,Z1979,(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z956,Z3944,Z956,Z956⟩,Z1533,(R u48 Z2333 48)⟩,⟨⟨Z474,Z3500,Z474,Z474⟩,⟨(R u7 Z1118 7),Z4016,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1640,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z641 6),Z3670,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z4091,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1866,(R u100 Z2693 100)⟩,⟨⟨(R u1 Z806 1),Z3861,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1420,(R u100 Z2038 100),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2869,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3895,Z873,Z873⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2152 105)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3353,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z3968,Z1003,Z1003⟩,Z1558,(R Z2376 u112 112)⟩,⟨⟨Z524,Z3559,Z524,Z524⟩,⟨Z1163,Z4039,Z1163,Z1163⟩,(R u100 Z1721 100),Z2583⟩,⟨⟨Z686,Z3742,Z686,Z686⟩,⟨(R Z1373 u123 123),Z4125,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1920 6),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3912,Z902,Z902⟩,Z1494,(R u48 (R u44 Z2230 44) 48)⟩,⟨⟨(R u65 Z396 65),Z3412,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z3984,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1578,Z2395⟩,⟨⟨(R Z576 u108 108),Z3593,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1213 u120 120),Z4058,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u100 Z1774 100),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3786,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1389,(R Z4149 u120 120),Z1389,Z1389⟩,Z1952,Z2771⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3237 u59 59) u61 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,(R Z3932 u120 120),Z935,Z935⟩,Z1517,Z2306⟩,⟨⟨Z450,Z3462,Z450,Z450⟩,⟨(R u70 Z1089 70),Z4004,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1613 u64 64),(R Z2433 u112 112)⟩,⟨⟨Z612,Z3633,Z612,Z612⟩,⟨(R Z1292 u58 58),Z4076,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R u100 Z1846 100) u108 108),Z2660⟩,⟨⟨Z771,Z3830,Z771,Z771⟩,⟨Z1408,Z4165,Z1408,Z1408⟩,(R u71 Z1994 71),Z2807⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3318,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z966,Z3948,Z966,Z966⟩,Z1537,Z2339⟩,⟨⟨Z486,Z3508,Z486,Z486⟩,⟨(R u7 Z1126 7),Z4021,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1653 1),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z648 6),Z3696,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1328,Z4096,Z1328,Z1328⟩,Z1880,Z2706⟩,⟨⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1424,(R u121 (R u105 Z2098 105) 121),Z2832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3900,Z880,Z880⟩,Z1481,(R u44 Z2175 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3376,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1013,(R Z3972 u120 120),Z1013,Z1013⟩,Z1563,(R Z2381 u112 112)⟩,⟨⟨(R u44 Z534 44),Z3568,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1170,(R Z4044 u120 120),Z1170,Z1170⟩,(R u100 Z1730 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z695 7),Z3760,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1377,Z4129,Z1377,Z1377⟩,(R u6 Z1925 6),Z2757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z3918,Z911,Z911⟩,Z1500,(R u44 Z2239 44)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3422,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u6 Z1060 6),Z3988,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1583,Z2401⟩,⟨⟨Z580,Z3603,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4062,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1780 100),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3801,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1393,Z4153,Z1393,Z1393⟩,(R u7 Z1967 7),Z2785⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3257,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z945,Z3936,Z945,Z945⟩,Z1522,(R u105 Z2313 105)⟩,⟨⟨Z459,Z3470,Z459,Z459⟩,⟨(R u70 Z1097 70),(R Z4008 u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u128 Z1623 128),(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨Z625,Z3642,Z625,Z625⟩,⟨Z1306,Z4081,Z1306,Z1306⟩,(R (R u100 Z1850 100) u108 108),(R u100 Z2676 100)⟩,⟨⟨(R Z790 u112 112),Z3837,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1412,(R u71 Z2002 71),Z2811⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z975,Z3952,Z975,Z975⟩,Z1541,(R u48 Z2343 48)⟩,⟨⟨Z498,Z3515,Z498,Z498⟩,⟨Z1132,Z4026,Z1132,Z1132⟩,(R u65 Z1673 65),Z2541⟩,⟨⟨Z656,Z3712,Z656,Z656⟩,⟨(R Z1344 u59 59),Z4100,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1892,Z2719⟩,⟨⟨Z847,Z3875,Z847,Z847⟩,Z1431,(R u121 (R u105 Z2106 105) 121),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z2854 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z858,Z3880,Z858,Z858⟩,(R Z1453 u61 61),(R u44 Z2128 44)⟩,⟨⟨(R u71 Z308 71),Z3333,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z991,Z3959,Z991,Z991⟩,Z1547,Z2360⟩,⟨⟨Z507,Z3524,Z507,Z507⟩,⟨(R u71 Z1148 71),Z4031,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1693,(R Z2562 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3721,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1353,Z4117,Z1353,Z1353⟩,(R Z1904 u69 69),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3905,Z892,Z892⟩,Z1486,(R u105 Z2211 105)⟩,⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z3977,Z1035,Z1035⟩,Z1569,(R u48 Z2386 48)⟩,⟨⟨Z555,Z3575,Z555,Z555⟩,⟨Z1181,Z4049,Z1181,Z1181⟩,Z1746,Z2598⟩,⟨⟨(R u7 Z704 7),Z3775,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1382,Z4135,Z1382,Z1382⟩,(R u70 Z1941 70),Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3211,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z3925,Z924,Z924⟩,Z1509,Z2291⟩,⟨⟨Z431,Z3441,Z431,Z431⟩,⟨(R u6 Z1071 6),Z3995,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1588,Z2424⟩,⟨⟨Z590,Z3614,Z590,Z590⟩,⟨(R u57 Z1235 57),Z4068,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1828 100),Z2648⟩,⟨⟨Z745,Z3823,Z745,Z745⟩,⟨Z1400,(R Z4158 u120 120),Z1400,Z1400⟩,(R u7 Z1976 7),Z2797⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 Z3303 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3941,Z951,Z951⟩,Z1529,(R u48 Z2330 48)⟩,⟨⟨Z469,Z3495,Z469,Z469⟩,⟨Z1110,Z4013,Z1110,Z1110⟩,(R u128 Z1632 128),(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨Z633,Z3663,Z633,Z633⟩,⟨(R (R Z1318 u89 89) u122 122),Z4087,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1858,(R u100 Z2687 100)⟩,⟨⟨(R u1 Z800 1),Z3858,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1417,(R u48 Z2019 48),Z2817⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3884,Z868,Z868⟩,Z1462,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R u71 Z312 71),Z3341,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z3965,Z1000,Z1000⟩,Z1553,Z2365⟩,⟨⟨Z519,Z3546,Z519,Z519⟩,⟨(R u71 Z1155 71),Z4035,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1715 u36 36),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3735,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4121,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1914 6),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z3909,Z897,Z897⟩,Z1491,(R u44 Z2226 44)⟩,⟨⟨(R u1 Z382 1),Z3401,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1043,Z3981,Z1043,Z1043⟩,Z1573,(R u48 Z2392 48)⟩,⟨⟨Z567,Z3581,Z567,Z567⟩,⟨Z1194,Z4054,Z1194,Z1194⟩,(R Z1768 u36 36),Z2617⟩,⟨⟨(R u71 Z717 71),Z3782,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1386,Z4139,Z1386,Z1386⟩,(R u70 Z1949 70),Z2767⟩⟩,⟨⟨⟨Z188,(R (R (R Z3234 u59 59) u61 61) u64 64),Z188,Z188⟩,⟨Z929,Z3929,Z929,Z929⟩,Z1513,(R Z2300 u61 61)⟩,⟨⟨Z442,Z3454,Z442,Z442⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1610 u64 64),(R Z2430 u112 112)⟩,⟨⟨(R Z601 u5 5),Z3619,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,(R Z4073 u120 120),Z1274,Z1274⟩,(R u100 Z1837 100),Z2654⟩,⟨⟨(R u48 Z755 48),Z3827,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨Z1405,(R Z4162 u120 120),Z1405,Z1405⟩,(R u71 Z1988 71),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 (R (R Z3315 u112 112) u120 120) 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z962,Z3945,Z962,Z962⟩,Z1534,Z2335⟩,⟨⟨Z480,Z3501,Z480,Z480⟩,⟨(R u7 Z1120 7),Z4017,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1644 1),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z642 6),Z3672,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,Z4092,Z1322,Z1322⟩,Z1869,(R Z2695 u120 120)⟩,⟨⟨(R u1 Z808 1),Z3862,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1421,(R (R Z2061 u112 112) u120 120),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3896,Z875,Z875⟩,(R Z1478 u125 125),Z2161⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z3969,Z1004,Z1004⟩,Z1560,(R Z2377 u112 112)⟩,⟨⟨Z526,Z3563,Z526,Z526⟩,⟨Z1164,Z4041,Z1164,Z1164⟩,(R u100 Z1722 100),Z2586⟩,⟨⟨(R u7 Z688 7),Z3756,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4126,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1921 6),Z2754⟩⟩,⟨⟨⟨Z88,(R (R (R Z3181 u58 58) u61 61) u64 64),Z88,Z88⟩,⟨Z903,Z3913,Z903,Z903⟩,Z1496,(R u44 Z2233 44)⟩,⟨⟨(R u65 Z399 65),Z3413,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z3985,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1579,Z2396⟩,⟨⟨(R Z577 u108 108),Z3596,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1220 57),(R Z4059 u120 120),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1775 100),Z2627⟩,⟨⟨(R u71 Z726 71),Z3787,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1390,Z4150,Z1390,Z1390⟩,Z1958,Z2776⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u128 Z3245 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3933,Z937,Z937⟩,Z1518,(R u105 Z2307 105)⟩,⟨⟨Z451,Z3465,Z451,Z451⟩,⟨(R u70 Z1091 70),Z4005,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u128 Z1617 128),(R u48 Z2437 48)⟩,⟨⟨Z616,Z3635,Z616,Z616⟩,⟨(R Z1293 u58 58),Z4077,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R (R u100 Z1847 100) u108 108),Z2662⟩,⟨⟨Z777,Z3832,Z777,Z777⟩,⟨Z1409,Z4166,Z1409,Z1409⟩,(R u71 Z1997 71),Z2808⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3949,Z972,Z972⟩,Z1538,(R u48 Z2340 48)⟩,⟨⟨Z490,Z3509,Z490,Z490⟩,⟨(R u7 Z1127 7),Z4022,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1656 1),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z650 6),Z3707,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1333,Z4097,Z1333,Z1333⟩,Z1881,Z2707⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1426,(R u121 (R u105 Z2100 105) 121),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2883 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3901,Z882,Z882⟩,Z1482,(R u44 Z2179 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3378,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1019,Z3973,Z1019,Z1019⟩,Z1564,Z2382⟩,⟨⟨(R u44 Z540 44),Z3569,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1172,Z4045,Z1172,Z1172⟩,(R u100 Z1731 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3761,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1378,Z4130,Z1378,Z1378⟩,Z1926,Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3198 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z3919,Z913,Z913⟩,Z1502,(R u48 (R u44 Z2242 44) 48)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3424,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u6 Z1063 6),Z3989,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1584,Z2419⟩,⟨⟨Z581,Z3610,Z581,Z581⟩,⟨(R u57 Z1229 57),Z4063,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1784,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3803,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1394,(R Z4154 u120 120),Z1394,Z1394⟩,(R u7 Z1968 7),Z2786⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z947,Z3937,Z947,Z947⟩,Z1523,(R u105 Z2315 105)⟩,⟨⟨Z460,Z3472,Z460,Z460⟩,⟨(R u70 Z1100 70),Z4009,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u128 Z1626 128),(R u48 Z2444 48)⟩,⟨⟨(R Z627 u69 69),Z3644,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z4083,Z1307,Z1307⟩,(R (R u100 Z1851 100) u108 108),Z2677⟩,⟨⟨(R Z791 u112 112),Z3839,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1413,(R u71 Z2003 71),Z2812⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3325,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z976,Z3953,Z976,Z976⟩,Z1543,(R u48 Z2345 48)⟩,⟨⟨Z501,Z3517,Z501,Z501⟩,⟨(R u71 Z1139 71),Z4027,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u105 (R u65 Z1675 65) 105),Z2545⟩,⟨⟨(R u70 Z661 70),Z3713,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),Z4101,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1895,(R Z2721 u61 61)⟩,⟨⟨Z849,Z3876,Z849,Z849⟩,Z1433,(R u121 (R u105 Z2107 105) 121),Z2847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476559 ok2476559)
