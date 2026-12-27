import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2464883 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419363565) (lf 155653) (lf 155653)) (node (lf 2751782947) (lf 3539313) (lf 2751782947) (lf 2751782947)) (lf 139101174472885) (lf 12617996332616565440534)) (node (node (lf 385055) (lf 141304224686273) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 1187847) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545776) (lf 68725718556749)) (node (node (lf 819742003734659206) (lf 3195173) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8855301943827497287824) (lf 16912449553) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12101424440460528091144) (lf 7181475939)) (node (node (lf 10671579287) (lf 3457353) (lf 10671579287) (lf 10671579287)) (node (lf 35737953443865) (lf 131953878499386) (lf 35737953443865) (lf 35737953443865)) (lf 100949364644900102929465414) (lf 62129722712109))) (node (node (node (lf 1597603) (lf 9445818464106941382832) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 3219847) (lf 26940786663461) (lf 26940786663461)) (lf 4362592311) (lf 8120885273)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 14227767303) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 50031738707987) (lf 3309867) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 16912449560) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979639883) (lf 130307766132933)) (node (node (lf 87046201075363972919820304) (lf 3391829) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1116994424628740264) (lf 123158724870216) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 62128917192781) (lf 139104396091627))) (node (node (node (lf 1237127) (lf 2072795) (lf 1237127) (lf 1237127)) (node (lf 128105521225897) (lf 196613) (lf 128105521225897) (lf 128105521225897)) (lf 864796144299327662) (lf 52233044189211)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 16912449543) (lf 16040468655) (lf 16040468655)) (lf 125907840311491) (lf 105784551419033653416149022)) (node (node (lf 6241361947) (lf 3424567) (lf 6241361947) (lf 6241361947)) (node (lf 34638307680295) (lf 102266661453876) (lf 34638307680295) (lf 34638307680295)) (lf 1053962173398212802) (lf 136905372803301)) (node (node (lf 87650737709102135901454371) (lf 3211615) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11584834533905444192282) (lf 125358687682646) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5839167571) (lf 9298240007368016167084))) (node (node (node (lf 9887797121271134814212) (lf 16980484317) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 14362001413) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389105) (lf 999920078253801626)) (node (node (lf 117110136348821) (lf 3424537) (lf 117110136348821) (lf 117110136348821)) (node (lf 91880723694654925561987088) (lf 14227767313) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5839118407) (lf 12986944728738600452128)) (node (node (lf 14832345237) (lf 3375425) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558581) (lf 117659958689846) (lf 35737953558581) (lf 35737953558581)) (lf 14027432133) (lf 61030211084387)) (node (node (lf 88255274414894044026257412) (lf 3457383) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723839311901) (lf 128658162139236) (lf 68723839311901) (lf 68723839311901)) (lf 6241820741) (lf 7449960495)))) (node (node (node (node (lf 286739) (lf 132507192074449) (lf 286739) (lf 286739)) (node (lf 3691307043) (lf 3473779) (lf 3691307043) (lf 3691307043)) (lf 139100905971869) (lf 14430027926)) (node (node (lf 1433745) (lf 141303956119745) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 11274616839) (lf 4094009381) (lf 4094009381)) (lf 9445602263833815416992) (lf 123709890978005)) (node (node (lf 2214797335) (lf 3227943) (lf 2214797335) (lf 2214797335)) (node (lf 3557187619) (lf 12214255640) (lf 3557187619) (lf 3557187619)) (lf 128107132035269) (lf 811075)) (node (node (lf 14966579351) (lf 3293515) (lf 14966579351) (lf 14966579351)) (node (lf 94300641436780481776779288) (lf 116561118134336) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 16040730831) (lf 68726792478797))) (node (node (node (lf 172037) (lf 679987) (lf 172037) (lf 172037)) (node (lf 10920724719606218145828) (lf 3441021) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 4228341807) (lf 8120868937)) (node (node (lf 1712273) (lf 3416479) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 14630469639) (lf 3288719399) (lf 3288719399)) (lf 55530236715075) (lf 9298154428528259072156)) (node (node (lf 87421711769747) (lf 3244337) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608667668) (lf 105564391079976) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 113813212455107) (lf 129757943210180)) (node (node (lf 123708011454621) (lf 3359063) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638710399027) (lf 136352864600136) (lf 34638710399027) (lf 34638710399027)) (lf 123709085573325) (lf 130307900350669))) (node (node (node (lf 79791760533807327459983364) (lf 1794235) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560081976655523119240) (lf 12080021509) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 860289795624386718) (lf 52232909905947)) (node (node (lf 29138736029715) (lf 3244303) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226791) (lf 11274616849) (lf 12819226791) (lf 12819226791)) (lf 125908377215173) (lf 123710025162959)) (node (node (lf 4093878293) (lf 3359035) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947542) (lf 117659824472116) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241755211) (lf 136904835899561)) (node (node (lf 93469629776035) (lf 3408225) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738222026805) (lf 138552827412566) (lf 35738222026805) (lf 35738222026805)) (lf 6107619411) (lf 1957999))) (node (node (node (lf 1417349) (lf 1153060608667254972) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 15033171973) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744817) (lf 68725987057755)) (node (node (lf 954862087519248516) (lf 3244315) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106114751783085) (lf 14630469649) (lf 106114751783085) (lf 106114751783085)) (lf 118211393167559) (lf 141302345490641)) (node (node (lf 4228128799) (lf 3522881) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558569) (lf 128655075131446) (lf 35737953558569) (lf 35737953558569)) (lf 15906480325) (lf 59930564976683)) (node (node (lf 125905692565667) (lf 3391851) (lf 125905692565667) (lf 125905692565667)) (node (lf 95509714830349899919622172) (lf 131957099724906) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 12544200348022960848916) (lf 132507192090799)))) (node (node (node (node (lf 1204357) (lf 132507057660081) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 3375481) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401632412) (lf 5839167561)) (node (node (lf 1695879) (lf 1157563659344150720) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 12214255623) (lf 11611234469) (lf 11611234469)) (lf 5570601027) (lf 121510733455565)) (node (node (lf 3825410069) (lf 3424553) (lf 3825410069) (lf 3825410069)) (node (lf 3691405331) (lf 14227767320) (lf 3691405331) (lf 3691405331)) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 35736342749209) (lf 3178833) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719529) (lf 125357211287616) (lf 106115288719529) (lf 106115288719529)) (lf 14966972615) (lf 62129722662957))) (node (node (node (lf 1220741) (lf 141303956185273) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218129416) (lf 3383707) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 96111964126363120197550110) (lf 6510157849)) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 15301640199) (lf 4228243499) (lf 4228243499)) (lf 55531042054213) (lf 6510338135)) (node (node (lf 120407194820755) (lf 3375413) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 119858042454056) (lf 103915996881045) (lf 103915996881045)) (lf 129206375243971) (lf 1062977070777794724)) (node (node (lf 2885984291) (lf 3178841) (lf 2885984291) (lf 2885984291)) (node (lf 33539064487963) (lf 123159530176596) (lf 33539064487963) (lf 33539064487963)) (lf 123709085556937) (lf 139104396091621))) (node (node (node (lf 237585) (lf 208915598770268) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 12482723845) (lf 1400875) (lf 1400875)) (lf 11806208975238779568176) (lf 12765570287955625000986)) (node (node (lf 29139004497941) (lf 3391763) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 12214255633) (lf 1450033) (lf 1450033)) (lf 8412670170696942895236) (lf 1008928926708908190)) (node (node (lf 10805813403) (lf 3178813) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091735) (lf 128654940913716) (lf 105015777091735) (lf 105015777091735)) (lf 7315529805) (lf 132506789159081)) (node (node (lf 29140078338083) (lf 3391845) (lf 29140078338083) (lf 29140078338083)) (node (lf 33539064504349) (lf 131956025983066) (lf 33539064504349) (lf 33539064504349)) (lf 6107586579) (lf 7584211023))) (node (node (node (lf 1679533) (lf 770110) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 15704342533) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728441) (lf 51133398294557)) (node (node (lf 47832447000599) (lf 3178785) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607919) (lf 15301640209) (lf 132504104607919) (lf 132504104607919)) (lf 963883583311200390) (lf 123709890896033)) (node (node (lf 6375596059) (lf 3195205) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136297) (lf 105565599039546) (lf 66524279136297) (lf 66524279136297)) (lf 5436465227) (lf 13355938164705535475754)) (node (node (lf 125906229469349) (lf 3309933) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472891) (lf 138554572243056) (lf 139101174472891) (lf 139101174472891)) (lf 14295793812) (lf 131407344681134)))) (node (node (node (node (lf 1335431) (lf 9445818464107210014928) (lf 1335431) (lf 1335431)) (node (lf 819747502366670982) (lf 3473785) (lf 819747502366670982) (lf 819747502366670982)) (lf 35738356244511) (lf 8120967255)) (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 12885426183) (lf 12685025453) (lf 12685025453)) (lf 5570650179) (lf 139103322218709)) (node (node (lf 32437673631771) (lf 3162411) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 15301640216) (lf 1482805) (lf 1482805)) (lf 1663051) (lf 1603340847750594596)) (node (node (lf 53330676293661) (lf 3227987) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184565) (lf 138551351017536) (lf 136902151184565) (lf 136902151184565)) (lf 1712209) (lf 68726792429613))) (node (node (node (lf 188423) (lf 16712007864) (lf 188423) (lf 188423)) (node (lf 128105521160359) (lf 139269) (lf 128105521160359) (lf 128105521160359)) (lf 106115691372719) (lf 12691900407449786056728)) (node (node (lf 3422773267) (lf 3178765) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 16107044871) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 6376087631)) (node (node (lf 1286173) (lf 3506485) (lf 1286173) (lf 1286173)) (node (lf 103366241058964) (lf 131952670539816) (lf 103366241058964) (lf 103366241058964)) (lf 981897982156300482) (lf 196819964149798)) (node (node (lf 3422871587) (lf 3490139) (lf 3422871587) (lf 3422871587)) (node (lf 11584834534455804051498) (lf 136353669906516) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8265082710607389065360) (lf 139104396091565))) (node (node (node (lf 630789) (lf 1711436585126035516) (lf 630789) (lf 630789)) (node (lf 10994520702001000833058) (lf 13422362629) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421881) (lf 14967087323)) (node (node (lf 83418980732527781374738436) (lf 3195157) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 12885426193) (lf 35737416605737) (lf 35737416605737)) (lf 4899528771) (lf 6510338141)) (node (node (lf 10805813397) (lf 3244351) (lf 10805813397) (lf 10805813397)) (node (lf 101167352037526) (lf 102266795671606) (lf 101167352037526) (lf 101167352037526)) (lf 100344827939109294114947140) (lf 1080992018976014504)) (node (node (lf 55528894308389) (lf 3539301) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221977645) (lf 128657893703776) (lf 35738221977645) (lf 35738221977645)) (lf 5704933397) (lf 909419))) (node (node (node (lf 647185) (lf 141304224751857) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 16643981317) (lf 1417261) (lf 1417261)) (lf 106115288670369) (lf 68725987057749)) (node (node (lf 100615985488019) (lf 3391779) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607913) (lf 16107044881) (lf 132504104607913) (lf 132504104607913)) (lf 5436416071) (lf 9445746397716005126304)) (node (node (lf 10805829787) (lf 3227975) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023605) (lf 119859250413626) (lf 66524816023605) (lf 66524816023605)) (lf 7449731147) (lf 1941613)) (node (node (lf 8412526037914533249156) (lf 3408241) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021037) (lf 6376054867) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 548869) (lf 132507192107217) (lf 548869) (lf 548869)) (node (lf 3154452519) (lf 3359091) (lf 3154452519) (lf 3154452519)) (lf 139101174472877) (lf 122609976533143)) (node (node (lf 647215) (lf 141304224555201) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 1187975) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545760) (lf 68725718556701)) (node (node (lf 963857191810515078) (lf 3227941) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8855301943827363070096) (lf 16912621692) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 114912455614661) (lf 6778806339)) (node (node (lf 12819095707) (lf 3162443) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023593) (lf 136351925076026) (lf 66524816023593) (lf 66524816023593)) (lf 14027448523) (lf 68726792478821))) (node (node (node (lf 873787397950718084) (lf 9445818463007429755056) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833174565) (lf 3375485) (lf 31338833174565) (lf 31338833174565)) (lf 4362592303) (lf 6510256201)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 14228185172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 10404224882845128286226) (lf 3326251) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 98967321215016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979607107) (lf 130307766132901)) (node (node (lf 106113677910173) (lf 3424597) (lf 106113677910173) (lf 106113677910173)) (node (lf 1116998273120780456) (lf 125357748158536) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 62128917192777) (lf 132507057873101))) (node (node (node (lf 1368199) (lf 2072763) (lf 1368199) (lf 1368199)) (node (lf 128104984289417) (lf 1089560) (lf 128104984289417) (lf 128104984289417)) (lf 864796144299327646) (lf 51133398278219)) (node (node (lf 10403111059) (lf 3326221) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 16912539772) (lf 11745452199) (lf 11745452199)) (lf 125908377182403) (lf 123710025195735)) (node (node (lf 2214830101) (lf 3473719) (lf 2214830101) (lf 2214830101)) (node (lf 30239992635415) (lf 105565196386356) (lf 30239992635415) (lf 30239992635415)) (lf 1679437) (lf 132506789388489)) (node (node (lf 11208532131) (lf 3277151) (lf 11208532131) (lf 11208532131)) (node (lf 12685107371) (lf 128657222615126) (lf 12685107371) (lf 12685107371)) (lf 6107603027) (lf 8855504637150434525356))) (node (node (node (lf 1286289) (lf 16980484285) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 14362386518) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389089) (lf 1810525)) (node (node (lf 810733704834072708) (lf 3490073) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 91882494582086001678942224) (lf 14228267092) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 98530627489893313900199942) (lf 123710025212113)) (node (node (lf 14832607389) (lf 3408193) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813353) (lf 119858981978166) (lf 31339772813353) (lf 31339772813353)) (lf 14832771277) (lf 61030211084363)) (node (node (lf 99517145063587) (lf 3506535) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570810925) (lf 131956697071716) (lf 68723570810925) (lf 68723570810925)) (lf 6241820693) (lf 909391)))) (node (node (node (node (lf 548883) (lf 141303419347177) (lf 548883) (lf 548883)) (node (lf 3691372583) (lf 3506547) (lf 3691372583) (lf 3691372583)) (lf 7084401006900703232156) (lf 122060220711062)) (node (node (lf 1695889) (lf 141303419248833) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 11275395112) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 123709890977997)) (node (node (lf 3825410071) (lf 3309863) (lf 3825410071) (lf 3825410071)) (node (lf 3557187603) (lf 12482723864) (lf 3557187603) (lf 3557187603)) (lf 128106595131529) (lf 811043)) (node (node (lf 14966841503) (lf 3342667) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719541) (lf 117660629778496) (lf 106115288719541) (lf 106115288719541)) (lf 13893198023) (lf 68726792478765))) (node (node (node (lf 303109) (lf 203416228479026) (lf 303109) (lf 303109)) (node (lf 10920688686960707141640) (lf 3473789) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 4228341791) (lf 5704851481)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 14630838362) (lf 4228259887) (lf 4228259887)) (lf 55530505150531) (lf 9298167940976408625308)) (node (node (lf 102815008792731) (lf 3309873) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 109962437656616) (lf 103916265447589) (lf 103916265447589)) (lf 120410416455883) (lf 129757943210148)) (node (node (lf 864779649745649808) (lf 3408215) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 34638710399019) (lf 138551887888456) (lf 34638710399019) (lf 34638710399019)) (lf 123709085573321) (lf 130307900350637))) (node (node (node (lf 79791760605864921497911300) (lf 138554170359994) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 12080685108) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1581121) (lf 52232909840411)) (node (node (lf 46730922074131) (lf 3260687) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452263) (lf 11275477032) (lf 16040452263) (lf 16040452263)) (lf 125908377247941) (lf 123710025162911)) (node (node (lf 6241361941) (lf 3391803) (lf 6241361941) (lf 6241361941)) (node (lf 11437233557518980268054) (lf 119858847760436) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315497035) (lf 128108474212521)) (node (node (lf 1351717) (lf 3490145) (lf 1351717) (lf 1351717)) (node (lf 35738222026781) (lf 123159932829786) (lf 35738222026781) (lf 35738222026781)) (lf 5839151171) (lf 7584211051))) (node (node (node (lf 1679493) (lf 7449862207) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 15033475168) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744801) (lf 53332555816989)) (node (node (lf 1237015) (lf 3277083) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 14630920282) (lf 132503030849709) (lf 132503030849709)) (lf 118211393151171) (lf 123710025113761)) (node (node (lf 6375612447) (lf 3547567) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558553) (lf 131953610063926) (lf 35737953558553) (lf 35737953558553)) (lf 15906611405) (lf 61030076801099)) (node (node (lf 125906229436579) (lf 3441003) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187765) (lf 136355146301546) (lf 106115557187765) (lf 106115557187765)) (lf 121510330671253) (lf 131957436268750)))) (node (node (node (node (lf 1335429) (lf 141303419314385) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 3408249) (lf 100617059377319) (lf 100617059377319)) (lf 9298010295745849426076) (lf 8120885333)) (node (node (lf 1433759) (lf 1157563658807279808) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 12214919222) (lf 12684992683) (lf 12684992683)) (lf 6644342851) (lf 139103053766869)) (node (node (lf 2214797321) (lf 3457321) (lf 2214797321) (lf 2214797321)) (node (lf 3959840803) (lf 14362001432) (lf 3959840803) (lf 3959840803)) (lf 1044945627757707400) (lf 59930162520133)) (node (node (lf 53330676293663) (lf 3211601) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184567) (lf 128655746220096) (lf 136902151184567) (lf 136902151184567)) (lf 16040714439) (lf 68727060930637))) (node (node (node (lf 1351813) (lf 17181909224) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 57349) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405495) (lf 8120967193)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 15301927012) (lf 7449468971) (lf 7449468971)) (lf 55531042086981) (lf 6510338127)) (node (node (lf 837756402579759250) (lf 3391797) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442524836) (lf 123156577386536) (lf 103366442524836) (lf 103366442524836)) (lf 120410416439491) (lf 7449894951)) (node (node (lf 3422855203) (lf 3359067) (lf 3422855203) (lf 3422855203)) (node (lf 34638576115755) (lf 125358553464916) (lf 34638576115755) (lf 34638576115755)) (lf 132505178579145) (lf 132507057823949))) (node (node (node (lf 368657) (lf 208915598770236) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 12483338298) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568160) (lf 12765570287955624935450)) (node (node (lf 46731190542357) (lf 3490067) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 12215001142) (lf 35737416622121) (lf 35737416622121)) (lf 8412670172895966150788) (lf 1008928926440472734)) (node (node (lf 10537361557) (lf 3277117) (lf 10537361557) (lf 10537361557)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (lf 6241755205) (lf 136904835670185)) (node (node (lf 55528894275619) (lf 3424613) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860085) (lf 136354072559706) (lf 68723570860085) (lf 68723570860085)) (lf 102157552558725185994768402) (lf 7584210991))) (node (node (node (lf 918828892453732484) (lf 7382745150) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064430763) (lf 15704563818) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557105825) (lf 68725718605901)) (node (node (lf 47832446984211) (lf 3211553) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751766697) (lf 15302008932) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 1153045214564942032)) (node (node (lf 4228112407) (lf 3227973) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136281) (lf 109963645616186) (lf 66524279136281) (lf 66524279136281)) (lf 6376005711) (lf 13355938164705535279146)) (node (node (lf 125906229502117) (lf 3342701) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399665325) (lf 138555109113976) (lf 103916399665325) (lf 103916399665325)) (lf 120960574849172) (lf 1974385)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014896) (lf 1597575) (lf 1597575)) (node (lf 819750800968704134) (lf 3506553) (lf 819750800968704134) (lf 819750800968704134)) (lf 4362592315) (lf 6510272537)) (node (node (lf 139273) (lf 3195139) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 12886007872) (lf 15906250925) (lf 15906250925)) (lf 6644392003) (lf 123709890928797)) (node (node (lf 32437539397651) (lf 3195179) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661834789) (lf 15704342552) (lf 33538661834789) (lf 33538661834789)) (lf 50032947060803) (lf 1603336999258325028)) (node (node (lf 53330676293657) (lf 3277139) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280873) (lf 116561655005256) (lf 136901614280873) (lf 136901614280873)) (lf 62127843434569) (lf 110016382146554406048989228))) (node (node (node (lf 319495) (lf 140754200363192) (lf 319495) (lf 319495)) (node (lf 101716705222821) (lf 1187845) (lf 101716705222821) (lf 101716705222821)) (lf 106115691372703) (lf 1794139)) (node (node (lf 5570256915) (lf 3195149) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 16107233392) (lf 11879702699) (lf 11879702699)) (lf 117111478853827) (lf 6376087583)) (node (node (lf 2214830107) (lf 3522869) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 136350717116456) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053955576194228418) (lf 196819158614054)) (node (node (lf 6644097059) (lf 3178845) (lf 6644097059) (lf 6644097059)) (node (lf 11584834534455804051482) (lf 138552693194836) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 8855378520966094717072) (lf 139104127590605))) (node (node (node (lf 368669) (lf 1711436585126035516) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 13422862408) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421873) (lf 14832853195)) (node (node (lf 99516339626131) (lf 3227925) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672361) (lf 12886089792) (lf 62125695672361) (lf 62125695672361)) (lf 5302198343) (lf 53332690051153)) (node (node (lf 12684894365) (lf 3277119) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552431766) (lf 105565330604086) (lf 855785096552431766) (lf 855785096552431766)) (lf 13758980293) (lf 1117020815994978472)) (node (node (lf 55528894341157) (lf 3359079) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221977629) (lf 131956428636256) (lf 35738221977629) (lf 35738221977629)) (lf 51132995625029) (lf 7449960527))) (node (node (node (lf 253959) (lf 141304224751841) (lf 253959) (lf 253959)) (node (lf 3288703019) (lf 16644087928) (lf 3288703019) (lf 3288703019)) (lf 141300197695649) (lf 53332555767837)) (node (node (lf 118208171532435) (lf 3457315) (lf 118208171532435) (lf 118208171532435)) (node (lf 7084346957107568115856) (lf 16107315312) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120453641) (lf 1153045214564843680)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (node (lf 31339638497305) (lf 123157785346106) (lf 31339638497305) (lf 31339638497305)) (lf 6375989319) (lf 62129722712165)) (node (node (lf 8412526040113556504708) (lf 3441009) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021021) (lf 6376054855) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 286727) (lf 132507192107185) (lf 286727) (lf 286727)) (node (lf 3691323431) (lf 3391859) (lf 3691323431) (lf 3691323431)) (lf 139101174472861) (lf 14899929286)) (node (node (lf 9961593105864873607174) (lf 141303956250849) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 196615) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595480224) (lf 105180088500219139439820828)) (node (node (lf 18143619768341) (lf 3309861) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 11274616856) (lf 3691421747) (lf 3691421747)) (lf 128106595147973) (lf 6778806307)) (node (node (lf 14966579355) (lf 3195211) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023577) (lf 138550948364346) (lf 66524816023577) (lf 66524816023577)) (lf 14027448519) (lf 59930565189709))) (node (node (node (lf 1089541) (lf 811091) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 3391869) (lf 31339370061863) (lf 31339370061863)) (lf 4362592287) (lf 8120967253)) (node (node (lf 1319057) (lf 3293443) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 14362001415) (lf 1433647) (lf 1433647)) (lf 111063963566275) (lf 8265136760400524181660)) (node (node (lf 10404368998033204142098) (lf 3178801) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 100066832859176) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175256455500821782594) (lf 128108474179749)) (node (node (lf 123705863954589) (lf 3473749) (lf 123705863954589) (lf 123705863954589)) (node (lf 1116998273120764072) (lf 128656283091016) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 101553310987325458780586000) (lf 132507057873069))) (node (node (node (lf 1630343) (lf 1925339) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 11274616837) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 864796144299262110) (lf 51133398278171)) (node (node (lf 84672462880915) (lf 3162383) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226795) (lf 196625) (lf 12819226795) (lf 12819226795)) (lf 117111747322053) (lf 123710025195727)) (node (node (lf 4093911069) (lf 3522871) (lf 4093911069) (lf 4093911069)) (node (lf 34638307581975) (lf 109963242962996) (lf 34638307581975) (lf 34638307581975)) (lf 5436448843) (lf 132506789388457)) (node (node (lf 11476967587) (lf 3318163) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844155546) (lf 131955757547606) (lf 855787295844155546) (lf 855787295844155546)) (lf 5704933443) (lf 9298240007368015970476))) (node (node (node (lf 1417361) (lf 16980353213) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 14630469637) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 53332555817045)) (node (node (lf 954848892909928580) (lf 3162395) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 91882494649641645491191824) (lf 14362001425) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113812943986883) (lf 141302345490653)) (node (node (lf 8117414157133615939732) (lf 3440961) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813337) (lf 123157516910646) (lf 31339772813337) (lf 31339772813337)) (lf 15906513101) (lf 61030211084331)) (node (node (lf 125905424130211) (lf 3539303) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570810909) (lf 136354743648356) (lf 68723570810909) (lf 68723570810909)) (lf 5704818709) (lf 909359)))) (node (node (node (node (lf 548899) (lf 132507057856721) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 3539315) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298023808194401697964) (lf 122060220711062)) (node (node (lf 1302663) (lf 1157563659344281824) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 12080021511) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 2214797333) (lf 3375401) (lf 2214797333) (lf 2214797333)) (node (lf 3959873587) (lf 12885426200) (lf 3959873587) (lf 3959873587)) (lf 1044949476249747652) (lf 7181459523)) (node (node (lf 8191210140627843104918) (lf 3457357) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 119859653066816) (lf 101717107974313) (lf 101717107974313)) (lf 14966972619) (lf 68727060930661))) (node (node (node (lf 565253) (lf 2039929) (lf 565253) (lf 565253)) (node (lf 10920724715757726105608) (lf 3506557) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 4228309039) (lf 8120868889)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 15033171975) (lf 7449485359) (lf 7449485359)) (lf 55531042021443) (lf 1826911)) (node (node (lf 120407194837147) (lf 3195187) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447573) (lf 116559507521576) (lf 103916265447573) (lf 103916265447573)) (lf 129206509478091) (lf 127558718357668)) (node (node (lf 1008894837821505680) (lf 3473751) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 34638710399003) (lf 117661971955796) (lf 34638710399003) (lf 34638710399003)) (lf 132505178595529) (lf 139104127639757))) (node (node (node (lf 756683911430455428) (lf 2072701) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118009301034123400) (lf 12214255621) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260913) (lf 50033349713947)) (node (node (lf 46731190509587) (lf 3293455) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040583343) (lf 12080021521) (lf 16040583343) (lf 16040583343)) (lf 7822338331541218279556) (lf 122610245099727)) (node (node (lf 6241624093) (lf 3440955) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835849238) (lf 123157382692916) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448837) (lf 136905372803273)) (node (node (lf 29139809902627) (lf 3514795) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311931) (lf 125358956118106) (lf 68723839311931) (lf 68723839311931)) (lf 5839151123) (lf 7584211051))) (node (node (node (lf 1417373) (lf 901214) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 15301640197) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171377) (lf 51133398294605)) (node (node (lf 30238247673875) (lf 3490077) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751783081) (lf 15033171985) (lf 106114751783081) (lf 106114751783081)) (lf 927851487757353094) (lf 141302345490593)) (node (node (lf 2080595991) (lf 3424579) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023607) (lf 136351656640566) (lf 66524816023607) (lf 66524816023607)) (lf 8707854109071898132676) (lf 61030076801067)) (node (node (lf 99517413531813) (lf 3457387) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187757) (lf 138554169589866) (lf 106115557187757) (lf 106115557187757)) (lf 14765695172) (lf 131957436268718)))) (node (node (node (node (lf 1597573) (lf 141303419314353) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 3424633) (lf 100617059360931) (lf 100617059360931)) (lf 1564735) (lf 5839167513)) (node (node (lf 1695903) (lf 1157561459784024256) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 12482723847) (lf 15906218155) (lf 15906218155)) (lf 5033746499) (lf 121510733455517)) (node (node (lf 84626873552489231146975240) (lf 3506473) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959840787) (lf 14630469656) (lf 3959840787) (lf 3959840787)) (lf 1044949476249747592) (lf 59930162520101)) (node (node (lf 35736342732825) (lf 3342673) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297257) (lf 131954281152576) (lf 136901614297257) (lf 136901614297257)) (lf 16040845519) (lf 68727060930605))) (node (node (node (lf 1613957) (lf 140754200363192) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 1105925) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405487) (lf 8120770585)) (node (node (lf 1812127763) (lf 3178761) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 15704342535) (lf 4228243495) (lf 4228243495)) (lf 97926090784102505085681668) (lf 6510338079)) (node (node (lf 981871590655615122) (lf 3424565) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366442524820) (lf 125355600674856) (lf 103366442524820) (lf 103366442524820)) (lf 129206509461699) (lf 7449665575)) (node (node (lf 6644080675) (lf 3391835) (lf 6644080675) (lf 6644080675)) (node (lf 34638576115739) (lf 128657088397396) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353741) (lf 132507057823917))) (node (node (node (lf 630801) (lf 208915598639164) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 12885426181) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238511067168) (lf 12765561280206010400794)) (node (node (lf 46732801155093) (lf 3522835) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688745) (lf 12482723857) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172896167501956) (lf 1004422578034032798)) (node (node (lf 12684861595) (lf 3162431) (lf 12684861595) (lf 12684861595)) (node (lf 104465954168998) (lf 136351522422836) (lf 104465954168998) (lf 104465954168998)) (lf 7315497029) (lf 1117024664621449416)) (node (node (lf 29140078370853) (lf 3457381) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860077) (lf 138553095848026) (lf 68723570860077) (lf 68723570860077)) (lf 1744981) (lf 7584211023))) (node (node (node (lf 253969) (lf 7382745150) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 16107044869) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728433) (lf 68725718605853)) (node (node (lf 84023517438318590189256710) (lf 3277089) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833321) (lf 15704342545) (lf 132503030833321) (lf 132503030833321)) (lf 4899528773) (lf 1013431976714698912)) (node (node (lf 6375596055) (lf 3342661) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542185) (lf 116560715481146) (lf 35737953542185) (lf 35737953542185)) (lf 7449747535) (lf 13355938164155175485482)) (node (node (lf 6641602578041397330052) (lf 3285391) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 120960574849172) (lf 1657386792662171728)))) (node (node (node (node (lf 1335443) (lf 8892402629997261095088) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 3539321) (lf 819750800901554310) (lf 819750800901554310)) (lf 35738356211759) (lf 8120885321)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 13422362631) (lf 12684992677) (lf 12684992677)) (lf 97322144410151951708749891) (lf 139103322218701)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 16107044888) (lf 33538661834773) (lf 33538661834773)) (lf 58829040083011) (lf 13134568224772871192612)) (node (node (lf 87045020344130017658339344) (lf 3342675) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184553) (lf 117661166649416) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192783) (lf 110016824881924623630434348))) (node (node (node (lf 581639) (lf 140754200363192) (lf 581639) (lf 581639)) (node (lf 128104984289445) (lf 1089553) (lf 128104984289445) (lf 128104984289445)) (lf 105015911309487) (lf 52233044189267)) (node (node (lf 82814444134824463330082835) (lf 3244301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 16643981319) (lf 11879702695) (lf 11879702695)) (lf 125907571876035) (lf 6376054863)) (node (node (lf 1946378261) (lf 3359031) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 138549740404776) (lf 1499191) (lf 1499191)) (lf 1053962173398221003) (lf 196819963920422)) (node (node (lf 3422904355) (lf 3277149) (lf 3422904355) (lf 3422904355)) (node (lf 11584834534455803985946) (lf 119861129461846) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609906966672) (lf 139104127590573))) (node (node (node (lf 630813) (lf 17249050861) (lf 630813) (lf 630813)) (node (lf 10994736881380318609451) (lf 14227767301) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691421857) (lf 14967070923)) (node (node (lf 117108525670547) (lf 3277077) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446957) (lf 13422362641) (lf 62126769446957) (lf 62126769446957)) (lf 5839069255) (lf 6510338129)) (node (node (lf 14832378013) (lf 3309887) (lf 14832378013) (lf 14832378013)) (node (lf 104465886920854) (lf 109963377180726) (lf 104465886920854) (lf 104465886920854)) (lf 14832738507) (lf 1117024664621220008)) (node (node (lf 88253503491431971867082756) (lf 3408231) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311925) (lf 136354475212896) (lf 68723839311925) (lf 68723839311925)) (lf 51132995624981) (lf 7449960495))) (node (node (node (lf 385031) (lf 141304224751809) (lf 385031) (lf 385031)) (node (lf 3020251173) (lf 16912449541) (lf 3020251173) (lf 3020251173)) (lf 141300197630113) (lf 68725987057741)) (node (node (lf 118209782145171) (lf 3522851) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855234388183685070992) (lf 16643981329) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436416069) (lf 1153045214430625952)) (node (node (lf 12819112095) (lf 3375433) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119913) (lf 125356808634426) (lf 66524279119913) (lf 66524279119913)) (lf 7449731143) (lf 68727060930667)) (node (node (lf 8412526040113757855876) (lf 3457393) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138605) (lf 6376054807) (lf 1657386792661942320))))) (node (node (node (node (node (lf 548871) (lf 141303419363561) (lf 548871) (lf 548871)) (node (lf 3154436131) (lf 3424627) (lf 3154436131) (lf 3154436131)) (lf 139100905971885) (lf 14899929238)) (node (node (lf 1302673) (lf 141303956250817) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 1105944) (lf 7315267629) (lf 7315267629)) (lf 9445602264933327044768) (lf 105181121531399715324264476)) (node (node (lf 1677910037) (lf 3211559) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 12080021528) (lf 3959857203) (lf 3959857203)) (lf 110514274869385) (lf 876643)) (node (node (lf 12819095703) (lf 3244363) (lf 12819095703) (lf 12819095703)) (node (lf 66524279021593) (lf 109964048269376) (lf 66524279021593) (lf 66524279021593)) (lf 14966989007) (lf 59930565189677))) (node (node (node (lf 73733) (lf 811059) (lf 73733) (lf 73733)) (node (lf 31339370061861) (lf 3416479) (lf 31339370061861) (lf 31339370061861)) (lf 4228341815) (lf 6510256153)) (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 14362402902) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 9298167940976811278492)) (node (node (lf 10404369013426501156891) (lf 3211569) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464594523139899412) (lf 102265856147496) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12175328513094859710530) (lf 130307497435301)) (node (node (lf 123708011454623) (lf 3490133) (lf 123708011454623) (lf 123708011454623)) (node (lf 1531963) (lf 131954818023496) (lf 1531963) (lf 1531963)) (lf 101553901283135817486237712) (lf 139104127639781))) (node (node (node (lf 40134926082057) (lf 1925307) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 11275378728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 864796144030826654) (lf 52232909905995)) (node (node (lf 1220629) (lf 3211535) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 1187864) (lf 16040452267) (lf 16040452267)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 6241394717) (lf 3211577) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835947558) (lf 116560312827956) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5167996997) (lf 136904835899593)) (node (node (lf 11476983971) (lf 3342687) (lf 11476983971) (lf 11476983971)) (node (lf 1548349) (lf 136353804124246) (lf 1548349) (lf 1548349)) (lf 5704933395) (lf 9298226494919463764140))) (node (node (node (lf 1679505) (lf 141304224522429) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 14630821978) (lf 129204227498147) (lf 129204227498147)) (lf 106115691323553) (lf 53332555817037)) (node (node (lf 954862087049461892) (lf 3195163) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 91882494649641645356941328) (lf 14362484822) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 118210990497987) (lf 123710025212065)) (node (node (lf 1302559) (lf 3473729) (lf 1302559) (lf 1302559)) (node (lf 66524279136309) (lf 125356540198966) (lf 66524279136309) (lf 66524279136309)) (lf 14832738501) (lf 59930565173291)) (node (node (lf 99517413499043) (lf 3359083) (lf 99517413499043) (lf 99517413499043)) (node (lf 95507501207548606221221916) (lf 138553766936676) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 51132995510293) (lf 132507192090831)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419347153) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 3252619) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697948) (lf 6510272597)) (node (node (lf 1433735) (lf 1157563659344281792) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 12080701492) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 1677893641) (lf 3408169) (lf 1677893641) (lf 1677893641)) (node (lf 3691405347) (lf 13422362648) (lf 3691405347) (lf 3691405347)) (lf 936859236700815496) (lf 7181459491)) (node (node (lf 1318945) (lf 3359055) (lf 1318945) (lf 1318945)) (node (lf 136901614297269) (lf 123158187999296) (lf 136901614297269) (lf 136901614297269)) (lf 16040714443) (lf 62129722662989))) (node (node (node (lf 1122437) (lf 25233924152) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145800) (lf 3539325) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 4228309023) (lf 8120967241)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 15033491552) (lf 3154468903) (lf 3154468903)) (lf 55530505183301) (lf 6510338139)) (node (node (lf 120407060603027) (lf 3277107) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 117659019165736) (lf 101716973625493) (lf 101716973625493)) (lf 120410282221763) (lf 129757741613220)) (node (node (lf 2617548835) (lf 3490135) (lf 2617548835) (lf 2617548835)) (node (lf 33539064487979) (lf 119860995244116) (lf 33539064487979) (lf 33539064487979)) (lf 132506252353743) (lf 139104127639725))) (node (node (node (lf 900799099506311300) (lf 68726792364093) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8560118009301034107016) (lf 12214902838) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738221944865) (lf 12765570287955625001034)) (node (node (lf 46732801122323) (lf 3326223) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 12080783412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412634141899923931268) (lf 122610245099679)) (node (node (lf 85837127663781805736280084) (lf 3522875) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579116744491030) (lf 125356405981236) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 55528088969251) (lf 3375461) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064504365) (lf 128657491050586) (lf 33539064504365) (lf 33539064504365)) (lf 6107586627) (lf 925807))) (node (node (node (lf 1679517) (lf 901182) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 15301910628) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171361) (lf 68725718605909)) (node (node (lf 30238650343447) (lf 3522845) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849705) (lf 15033573472) (lf 132503030849705) (lf 132503030849705)) (lf 963880284776317062) (lf 141302345474257)) (node (node (lf 4228112411) (lf 3178821) (lf 4228112411) (lf 4228112411)) (node (lf 31339772715033) (lf 138550679928886) (lf 31339772715033) (lf 31339772715033)) (lf 1695823) (lf 13355938164705535475786)) (node (node (lf 125905692598437) (lf 3195245) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187741) (lf 136355548954736) (lf 106115557187741) (lf 106115557187741)) (lf 14765695124) (lf 131957436039342)))) (node (node (node (node (lf 1204359) (lf 132506789224625) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 3449251) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356244535) (lf 6510272585)) (node (node (lf 1695919) (lf 3162371) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 12483354682) (lf 11879686309) (lf 11879686309)) (lf 5570617411) (lf 123709890928845)) (node (node (lf 1269787) (lf 3522857) (lf 1269787) (lf 1269787)) (node (lf 92484965266054652776169490) (lf 15033171992) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1044949476249731208) (lf 1603340847750594628)) (node (node (lf 53328528777241) (lf 3162451) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288703145) (lf 136352327729216) (lf 106115288703145) (lf 106115288703145)) (lf 8781650092566125297862) (lf 68726792429645))) (node (node (node (lf 73735) (lf 17181909176) (lf 73735) (lf 73735)) (node (lf 128104984289447) (lf 1089543) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405471) (lf 12691900407449786155080)) (node (node (lf 5570224147) (lf 3227913) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 15704580202) (lf 7449468967) (lf 7449468967)) (lf 97926681079912863791333380) (lf 6376087639)) (node (node (lf 981886983952629915) (lf 3473717) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101167217803412) (lf 128654135607336) (lf 101167217803412) (lf 101167217803412)) (lf 129207314768067) (lf 196819964149830)) (node (node (lf 2886000675) (lf 3440987) (lf 2886000675) (lf 2886000675)) (node (lf 34638576050203) (lf 131955623329876) (lf 34638576050203) (lf 34638576050203)) (lf 132506252353737) (lf 139104396091597))) (node (node (node (lf 368645) (lf 1711436585126035516) (lf 368645) (lf 368645)) (node (lf 58827831861283) (lf 12885991488) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 12765570287405265141786)) (node (node (lf 46732801187861) (lf 3178773) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 12483436602) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 1843297)) (node (node (lf 14832345243) (lf 3211583) (lf 14832345243) (lf 14832345243)) (node (lf 104465954168982) (lf 138550545711156) (lf 104465954168982) (lf 104465954168982)) (lf 7315628109) (lf 1117024664621449384)) (node (node (lf 55528357437477) (lf 3506533) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860061) (lf 125359358771296) (lf 68723570860061) (lf 68723570860061)) (lf 5704933445) (lf 7584210991))) (node (node (node (lf 385041) (lf 7382745150) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 16107217008) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728417) (lf 53332555767885)) (node (node (lf 84023517546408279781031942) (lf 3359011) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607917) (lf 15704662122) (lf 132504104607917) (lf 132504104607917)) (lf 40136939708425) (lf 1153045214564941984)) (node (node (lf 6375858207) (lf 3211591) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542169) (lf 117660227125306) (lf 35737953542169) (lf 35737953542169)) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 8412490009117514285188) (lf 3375473) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021045) (lf 1761367) (lf 1657386792662171696)))) (node (node (node (node (lf 1597587) (lf 9445818464107209818288) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 3187075) (lf 1384489) (lf 1384489)) (lf 35738356211743) (lf 5839069209)) (node (node (lf 401425) (lf 3227907) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 13422878792) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 139103322218653)) (node (node (lf 50031738740763) (lf 3260715) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140480991253) (lf 16643981336) (lf 29140480991253) (lf 29140480991253)) (lf 58829979623499) (lf 1603340847750348836)) (node (node (lf 87046200935750735069642768) (lf 3375445) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 864792845495992488) (lf 119860189937736) (lf 864792845495992488) (lf 864792845495992488)) (lf 62127843418185) (lf 132507057873125))) (node (node (node (lf 1122439) (lf 2072811) (lf 1122439) (lf 1122439)) (node (lf 128105521160357) (lf 1187973) (lf 128105521160357) (lf 128105521160357)) (lf 105015911309471) (lf 52233044189259)) (node (node (lf 10134659219) (lf 3260685) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 16644104312) (lf 12819243183) (lf 12819243183)) (lf 117111747289283) (lf 6376054815)) (node (node (lf 4093878299) (lf 3408183) (lf 4093878299) (lf 4093878299)) (node (lf 34638441930791) (lf 100067638165556) (lf 34638441930791) (lf 34638441930791)) (lf 1053962173263995074) (lf 1612349146315407398)) (node (node (lf 6644129827) (lf 3342685) (lf 6644129827) (lf 6644129827)) (node (lf 11584825526706189451290) (lf 123159664394326) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 8855446076609772716176) (lf 9298240007368016167116))) (node (node (node (lf 630829) (lf 17249050845) (lf 630829) (lf 630829)) (node (lf 96218878664867) (lf 14228168788) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744829) (lf 14967070875)) (node (node (lf 117110136283283) (lf 3227927) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446953) (lf 13422960712) (lf 62126769446953) (lf 62126769446953)) (lf 5839052867) (lf 6510321697)) (node (node (lf 12684861589) (lf 3350935) (lf 12684861589) (lf 12684861589)) (node (lf 1515577) (lf 116560447045686) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 1925227)) (node (node (lf 88255274378863047984037892) (lf 3424615) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723839311917) (lf 138553498501216) (lf 68723839311917) (lf 68723839311917)) (lf 46734814781461) (lf 7449960527))) (node (node (node (lf 647175) (lf 141304224686305) (lf 647175) (lf 647175)) (node (lf 4094009387) (lf 16912523388) (lf 4094009387) (lf 4094009387)) (lf 7121298999747529801888) (lf 68725987057693)) (node (node (lf 118209782210711) (lf 3178789) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855301943827497320592) (lf 16644186232) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 4899512329) (lf 827491)) (node (node (lf 14966595743) (lf 3424585) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119897) (lf 128655343566906) (lf 66524279119897) (lf 66524279119897)) (lf 7449862223) (lf 62129722712141)) (node (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (lf 106115557138589) (lf 52232641470535) (lf 1657386792527724592))))))
set_option maxRecDepth 524288 in
private def p2464883 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a43054d639ac624ca6b5c699099217d26b4c4271a45359e538878314d93596210886e9ac722a46b0ca13105d357e3e788769abb0d7c41b4d5b86be20e26acca27121d355e3588d55884221c26a8c02b004e35426a9cc4104593546102822c935328c44d44d4f8056009c6a6c2df0461352e62f89ce9a43021421888cb13ea256a689c5990df134160f887450e5533ae3838cd389ba1cda668c1f10e8a1e7c3954ca98ae6344a651c39719a532061cb8ca294770fac1994a39938e233e04288a7119d28d61e983ba92b3209c39d48a19a7a29b21a2c3050649042e1c788388213127c276400182123484530810b190229e4319863514d2296451c8a55195200046a240f78f6601ca000ca3b146a03ac53086070c1216443658099054a1ab426b8173082a29540008a331a9229d42db8345149a03dc65388df149222844ac8431105e30ec63e434585e20d1467788b313b621b43e488210e861cec37f8a6c995303ac3198a691116352a51ccc8114f218cc534863514b2042c0848a3910de1f3c53a85b7195128e653080eb1472000451981730842108c07b88df1142181c46486ad1a8e021248bc8b1122d32a64178a13142a22a445589d112ca21bc69e84550f921f6453682d114e21d0c3cf881c9903298408580eb195229546a68d11149231e4526830519d60d14668890f115224cc6404ceb81d6042c6a68ceb1a0935364438d4b94ea35263038d438d5a33d63e7886c9223285c4884ca99a8629840758001146633d40b980f711be22844648a391466108c0428ca91a8f1f8c4364d4581d633d26a1ca6101d6108467a4d419a66215269fc93d116624341164d3d805a00ac6434d3b89921ca269cc7b70f7205640394d378f6e208a69ac7b31045341e3db8d069a672ffc49a4d3197fe268a697c7cf1a5b1bfc39b4d2b8dfe1cea694c6ff1a4f1f3c39c4d2588660d5a691c6b110e134860788a4d01d600ac01486210c36187c2fe810b14f229a452c8d21111221ec442887114aa29f453a8415198a29241ee835706520e544998a4511520b7c4b184569a4300b40158027106e20cc1ca83930e9a1d1c5228a5514ea29b416f86ff04621c6c684890e9a3f0b2404c4d1d92c6114a68dc7411065346635c87df10ed345e1c788369a2b343c4b14d138aea21b2668c02b004e20dc1ce8cd09a230e6441b4c9d993a20ba687ca2712653436356886c9a171b0c3034c81805600a4640883699d733ac53c86330c6a29a452c8205148a21bc3e487cf14ea16dc3a882f9104133ae41b839d19d5342651389d09a0f1ee40394d058056009c41b8399073a29245228305045a0d1c60a890c9a070e7441c48e3939a238a680c7cf10dd33fe3a6883299fb13243964cfb8fb21cfa67cc69719ef13142f64961927a28c44b04cf58c0e33ce356887099e322ac50a48e5943e2392677ca11105d33b650a8a1712c933ae1028a4499d32594673c8ab142a20ba672c7531931338e3198a7899c321c42bf886e99bf021409288c711cf28844734cdd8f1a316a66dc4c319b314a42524cd78faa21b266ac4010716120a669c2f9090d33461168a449227244c22888ad12cd333e619873a999b07c4665c74b0e55332650c8c330e71331e2658072998b0e3c1ab4cc3879a2152660c8ad122532fe41589311462280a65ec4bf0bd932ee3de807299730e7441a4cb7838a09c265aca27144932ce33488a9144a2152658c889106532be60a8930995b22a44ee4cab8d5e21c2654c6ad0c0d329e1c58356990b32144894ca58d9e1832651c2f9091132861e483b8927722c449d4c9f880601ca64eca13144e24cc19249a7871a0d62457c8af134d326e43e88369343289c4d04c99873620e264bc6ff064a325638d8c93985e24da648c39703e2091a647cc5f1421323650a8a1713f5322e33488549913136c39b4c878dfe1c6a642c9ff14312426507890899070e4c41a4c8187320c945244c7f87722526459894898fb0c1c63dc02b00520c9263cc393106d31de3a18c758992145a639c399110e20d2638c6cb0df525e6507897898df1c1c4154c3b987624ca636c5c314b931ae200848898d30e3c1ac4c67910a20ca632c8eb123f27d448f4c63860e0f4c1904c619262317e51889da98bb12c438d4c5b8dfe1c6262cc7930f2a018262bc3fd00e531562e1882a854f0a9c12c4c539306287c4b74c518e5a1cac2b487b500e531162c98c44989f1c043bd8770989b1c043c1876e98971c043c18c0b0ede31265118c479462279a622c2cd0131310e38087749883276c61fca31121930f64e88c3b944e284a61ccb1701aa2d3261bc3470e7230d64a18c3393fe2782618c717185f22b44ea4c2d81e20d22615c205068d30a63028bf4984f22a449983229837003c0ed8c1a984b231c611c061113b227445d4c218f961ce260fc899019e225e44b800e983b003c60dc061112e287c45c4c19868e305e5088c15946224f2609c0850b4a1ebe3d788c49823260c3d7ca1f13211eb63d787ad00e5303e213886e981b1e34605c3dd10a530264178bdc980f08241058c05801e021444d8a21118d300e4638084980321445ffc8ab14512ff65fa85ed09922fee5fd8bbf0c5e2e725fdc6190c3a2e825fccb5d0c3a2d825fbcbc10c322f5a5facbf517ee2eb430c8bb097ef18943098bbe97eb2ee45e3860f17b9) (ReplayFast.packedGroup 6 0x289456d885119861e0c7144c759c5a330a61fce6300c6019c35386a9160630fc45580a9014a1bec3318e7915fe31d45678e09105e284c5138a251b3a390456d8ad7111639ec57d4c758cc622ac57f80a9014a1bec5818a83011618143038e3d111e3a04276874318e938f671e8e8189ce2b7c729c635158d38f651f8a83011613b42648c750be21d2c06f8e531596008c563838b03d60e1c71e83329cf302a405286fb110a222456d860509ae39e273fc089010e2a0c04584ed0f9e007c0108101071e20e43a4886f042e39f620a83549cf32bec7398ad71cf239ee7288e709cf32bec7388e778f9e28a450b89df1c4939d62108d009ce7106c6804c3f95d62b9c45580a9014a018c0338e630d4e1bec35b8c3f15fe22144448afb15b621c46f1841b1c5339c456b4c3f9cc6019c03186a915ce38a461f4e71908e2bda714cc750e8e38a2737c74718e9398e42f8e6315d622ac72b8e6f15f5395e05480a71cad39be05480a50df62bbc736c7cf1cd71abc4364e6993fe27f2732c61715bd398e0458e6301121fba731c8ab0152029403180670f62398c57f8e6515de1a943178adf1ccf1d0c69d4e6590fe1bea731c7b10152029c43c87411045398620d886e9cbf13746964e5d8ef63782635c0a7014a0e646354e5b8e86208a464c8c9010939664ff89e10e6d395e3d8881e9cab109c43849cb939a272a729c0871506037c0804e518efa2142727c50f15bd393626b8dba989331243b84e4b8396392619280c70be1391e3318e389c8b1de43954e439a862b9a720c3d310a938fe1bc882e915322a45128d9c98eb02a40518c749c671d3c41948b393b622cc51188509c532bfc6a1c621158d30fe30e8ade94071d0c37f8af2915b20ac1168c3f140522ae7148e33115620dc57f48ab9c5222ac56988ad16061ab43318d431c7d38ce71488ab15a622b458186ad0cc60d7c7198e3f15fd2856417878d142938fe05380a510e2355420a8adb090a38f61e38e399c5a2152719cad3106638cc71c8af29c6735547198adb07322b3a71dcc5f144538e63a08e3799ea2bea71ac087150602fc0804e33860a0d7c05380a510e2355420a8adb090a0e741e38acb10aa0764718ca2f12760c82714c08b010e38a2711ca3113ed350e1b98ac691571ab44558aff1a860d7c6fe8adb1c46029c05284871be310544384d439a8622ac6f84e2391562bfc3728e229a87350c57d88ad16061ab433180a9014e022c0438a131152289443688510f921de4714881e9c5f28544174e2d99ce28a2715caff1c47388c57748ab8116021c45588371c531b9471548ab915a2c0c35686630116021c1c9838f072a2b6c5678acb07ba215451488ab13a621b43e487cf15f638a44428e2b8cb21b42714c0a9014e20cc40f87410ef2386457948ad915a022c04386930d321b42713c7cb1c4b1c1c39b4e238c662b1a710c4d71bd5387e0638e1a9c3b0c2c2e8882a9c37129c2f84e1983b2316a70bc631158d384e2588e07103d22b6456806700c619643524e118f9221b2703c7790e2d37c64178afe9abf189c56349d581aa0c924d2c2050e7122b66f88ae30d5a198c37286c315d6170c7038aff1066357c5678e13115a2b2c3a98e10915b2bcc37f81d919ea2bec3a68adf096231744ea88ad134a17a406a8ac69c2b08144158739195b32b45024e138e8e384656f862b158d250650b89409abf345c6888ad3158e2b6c2108d5f15f61d343158ade9c1f285c4ef4e0d83b20c846498c5c9c1720ac50188b31262273c19285e50e3538261bf8ac69c0f2b8c702c62d158d380e0318a3f01fa0392700c3c9077536d66da8347140a289c49f4dff9166280c4154dfd870a2b1a6fdc3c710a937e60ec83289bef07646434df585be08ba6f9c60f15dd37c65718ae71bdf18545634ded85be1fda6f5c7c90e6d37a61c98ad29bcf0e6c41a48b980c214944c188b89bcb30f438c4de38f9a21b26f0c7010e31377e20d8caa9b4b02a4053808b011236924b4c453116322c44b44ddd939e1c626edc7d90e6d37663e68dd49baf22ac4e987189bab1ac44364dd39b6e2ffe5ff89d29ba30e3c1994dcf882a109c24283f115ad37363ec87389b971f2439c4dc98cc617ca6e3c4af0e2d37163c188589b8703c46e0c417069136fe33c88509b7b21fc4344dbb840a1cea6dcc7010f0a12cc38b4db78f06214a6dac30d105536ce3808c258ef61c5a44dca211135248e6128084914f248c29288a7131536c618283489b5f1dd43b8854b0a4936b63ec8d649b5703441914da98792114a6d3c379060e0f241904da58fe2207a6d1c8b900c130063568876942b300450a489989621c5a44bc899112d368620a83c70909367e3c188509b3b0f7442a4d9b81aa0c8a6ccc4b11b2f1c5c6cacc0113a5364e12982570ca2193c08e81210a46147c60e4d9199261c62439c41b10e5260e50f8982881f12842ad84d2881b103c036840c9b1f0f1c2444d358b6a34d264fc405193d36362b285610e51362e1c883549b1306a434f86f69b0f15ac039869f0f8d361609686609b07159c2664d818ace134a6bfc0a501521bec5774d7d90821abc5e94d7b82f6061c2424d7990b2288c4f3c8b313ce280c3b78647105535de20083349ab335644994d758d921bca6b9ca19105d35c617c84809adf208c1608818930327fc4c04d6d8d92)) (q (ReplayFast.packedGroup 6 0x3c163578f038fb221b23d7c7af01093bfe4418ec89c3b211c5da43419da62d7c10f8ae114ba2a8407583410e221d2c77d8b47060a20e45dc8e1d06ce20bc5098a191422289c4ff8a31126627f449e8349069610bc21681ff04122c444218bbb1dfe0b4478082f9176d3c063e787f70ffa1e546548085118e288462cc8bb120231640ef80d106493bfe2408247078e072c1904e1d8e9620e45dc8ed316be3bec5a3830501d62c441b2882f142628645088a2713fe28c450289e1127a0d241a5842f1dea2d7c1828ae114ba2a843e78849108e2ebc5da87070e6e31bc6f18e1d0af6125c6034efd897a1ca277dc1f114750d067698b5f15c62ecc37f8ed917723bcc5888373105e284c50c8a2713fe28944fe884317763be45db82f90ea20d04240817b078e0fbc42981ad0ef216dc4114ef98f9e3bde3c687f710a60b441e384809de72ecc76c8bb9175a2c447798ef5976e222c764c63317610d063a882f91da62d7c4178a1913fe27845098a2712662894764847f0f920f1c1f5873910de2d1c0ff83410642072c1234ef397723b4c5af8b1106e620bc50c89ff13c21f3c778cd2f1ddf135c776c86d1dd71ab43024ee990862eea773c17902a206b276dced717713b4e1c88d251da63b6c5dc4ee58e9e20d2771c74910693b863c68ec69c47388c4ed4edb87220d5410882131db62eb4588861b0c3e2ec45cd8edf91123b763a9883a9db70e445518ae314be03fc07e8b110132008c27586050d922ec43188b9b1db31d4c41c4ed387220d5410882131a4a3b4c76bcbad1dab18845884ed395462b8c52f80ff01fa2c4404c80230c6613ac5d88ed18d92181229ac53509493b3e3a587289d9b17245d74ecb911616dc4104ec995c6297c243847f11020f1c1f783ed1776214c03987790b662072763c7f71d8b214c761ccb513f11f06263872881ef1ed407b47bf8f7e01c43e04ec1907e2ed275fc30d084e0eea75ecc0f10de3aee20d8b5a9d7301bc03687c28887061c0c586068883110c04984409d6f10bc75ac6bf10e13ace5998bdb16f60b7c20d84509d6330ec1904eaf8d461a840394ead8d3a1a7c0394eab80de01c42054ea983161112753c5a30f961df43fa4ea5905e323c39d4ea3866e0ccc0af80e49d432dfc1e68b929d3f00d43964e9d86d20c3420b83469d371d3c6f34e99940a20aa74bc205186f1c1c61b4e9583ca1caa541c20515061cda68fc0431a3d3a4e01880350be13a465b9862316f53156183830516b130c62588c3118a93a2e0ec8e8b1c3132b626e882b195a1cda462ca1f118930c66188a089d17324c1904e85894214ea732c7371a961c5a6f9c031006a17ca6f4c30706412a0e61a834693a71a944e9869315c601943468df293a72a0c57d86a500ca274c3448aef0bee39943a68de89c9f1de44284a838d4a2a0c7274e8385be1ffa727c06513a61a943448aef1cca198c0328b0313a639bc57986ff0f1a3a0c72784a71b2d3a0e581878d0dfe198c45987369c9f02a405184d709ba393a4e9cb03115602a4052806300ce2b8c35589d30df52a0e3e58e8293a701942fb80a901462a0c0458663110a2bec7428adf1d162bcc37f878d1c7a214426b8a290a1e285c25389d30e2d3a2e3a385170a2a12f42784e858c2201924d1ca17134539fe50b89d280cb019442086a491c3285c470406580ca2b4c73f86a4947f108451f4e7f908a212457b8ad71c071f646074d7f910e344251fc3051b3a0d84744406595ce3a1457f86a51156198c51f86d70d1235fc57186071112380c5638adb160601940318e7f159e0e3c19a8849082139fe1ee80d506ee36745148a17126a0c8c1838e8a947f2c0c5738e8515fe1a94455806300ce198c35586070c0a03f473f8a3e9d1f1d0441c4a3f96062b6c04480871506022c51f88371072224c3a7874d09da008410b83551092111251fc063147e2a0c045838f072a2b3c0718acb1b3a17c451484a70212285c73789d31bee2bca73fc393106e221c41c80fd15f6135c71e8af31cde1d2473f4e3d8f1a38f273fcafb00c628fc541808b0eb204242f88e7f01c525fe50b897e9d1b1c1c3ec89a49d17212456b4e89945225041a4494592d625126d0cda110dd3a1e37f878d11313a165638e850c5a2b8a742c6a50d1218cc5774e83908a2bda61fc41510dd1a9645580a9014a018c0338c3f0d4a1aa442f86fa9d03285c4ef8e7b8e6e39e626b86049c5307641924de98152028c541808b0a2a145c25d84f09b4b02a405387c90fb2207c3d08af69a8739a44b34c3f9a8630fc34c8aef15d61abc41f886115ee36946f18afa9b9f029c05284151b9e37a42434e098fb22bda6e7c0a7014a373a6a1c85f187f30fc5798aeb115602a4052806300ce198c58186a70df638247148afb0f1a21445148a1713be350c57f8e791cf5350e58188ab0152029403180670d4e1bec61f8af30cc638247148afb0f1a21445148a1713be350c73dcae70c0a135c6974e299116221456d8dfd15fd382645580a9014a018c03386a70df62bac5818c3f15e6198c7148ae71cf2382457f4e79910a2bec731c6b719e938a645580a9014a018c03386a70df62c0c61f8af30cc638a457f888515f618143c684d71c7b21445148a1713be34ba714c8ab00c6019c3538c3f15e62c0c33180a9014a1bec704c82f142a284c57d8a271116) (ReplayFast.packedGroup 6 0x23be4cc85d28b03263c2c04559931a156224ec96d09390c5e497831691db24b418b41c191f6070246ac8f90381234e47e81c091a323dc0e0414f91de053a466c8ed029d02f646880bc9197235405e48c391a602f2042c8cd010922fe465808480c3230c03048bd917a0182452c8bf00c1003e452800e9147228c007489f913e003a7a1c7011861399637f8e64980f00ec6034bfd905a2ff2752c6ff1d493d063e58cea99f71c1c67d4f3f8e9232e26c4c8831b1103d601c80f485cb027c17242e3813e0b8a173c09f05cd067604e819c834302740d0419f813a067a06cc02901b10b8604f82e083c300ac0f041dd805607720efc02b03bd083601d820c89c700f427144b7805a12da25ac02d0969169605085a48093009c02445a78142169a025c02700953ce63a388389dd30a447744f37873228ea798c0a71e613bee1cb8efa98d721f46354109808a04226c1c0351b05360601a8d8089e3011427844ef808a13ba276c04509d9134601a84d08b7f02a42df45b9815216e22dec0a90b7916ee05485ba81c700c407140e78062039a072c03101c90bf605382fc85f7029c17d4301814e0c02181c0a7060506ae05281aa809b00fc026404f807e013a153c27b054d06b605281ac988b0114622410180820402081c0410205086e021821a899b00d426640e9806203a217fc0a705fd07f601981fc8433010c10c421d8086087210bc043042d134e01a84d2899f00d426744d5806a13520fdc03303f507de01981f683f300cc0fc41f5806607d2773c0a51dcd3a162ad8e84881f00d42074f31851e0bfa637c19b06ee114a502c8871dc927f630b8b9a927b289c5028c6e86833cdc798834108662d7c5518ae3086a10dc04c856f082a3ce45d885af1e7e2ee47a28f41072e2c445a3893d10dd274636486fa927b0c1417c8ae114ba2a843e489fd1042207c4178b9b0e8a1de45098a111766289c51886ff13a224f438b8871068e0d24254817501da301a7a0caa315c60d0421a8437013216bc17c84151e823d0c4374f45868210cc799cf3316bd3d0e5718a5f0f921f6440f8f2317693d061f781a909113cfe1ce8ee49e733cfc1ce8f389e7f3ce479b8f311dc93cf62ca858710413cee40d858910453cc67988f3711162ec479ccbb90c662c4279bc341176e3cd63e78c3e9e670dcc5884f31868210544438d01176d3cbe1b28c2c93db27fc4f64f2d8d5a1bd278dc321126b285c49a49e99426231e51389e891773c7c3ef8085118e288445d8f1b0f161e240304f2b8fb22ed2794c4bd09493c9e26387309e4b16d437c4f238f461e9403948c5918a0212790c29504e13c7e33f8f1d87ca215278dc85310a20f941f1867d00c13c5615c82b7068d3c2e2178f098d6a21c2780c0d107ca0c8a4edc14b06450d064ed8bb906823be677c8b9a918301844e288c09dff18745d64ef98c6a2c42764c7790e5d28963be885293ef2e6c3178bb093bf19a45d749db873a3b2441e839d1d92210c5dd89df175a0d045cd87490e9e2ecc5db84dd1a5e27744ed8a27146228944fb8ef89d93277c5d683411736222430b8bb093bf277c762c39d106d278676287f493bf27841ce83411736221c43e8889176e2eec5d885a313be2ecc62cc7491071277e3c687f513f6285c4ef8ef093c30e745718a5f0f9227843e78bb70e9e0be440d848110420fbc1f6856500e5278644389338f9e2eda1a0c341073a2ee45888621175a31641a0835f073a2ee44998ec9176e0be43a88b110c662ec42db89e110453bd60d4848493c31de44178a131432289c4ff8a2513c23bd41e383f110a62eea77acae314be121477781a90e6e03dc769c6ff17653b2662c8ed316be0d041af839d17720e5c5a38305105e284c5138a25140a2124423884310da2ebc5da8bbb1ca218f46374c5986820e745dc8b1113fb1f243e78bb705f21d447658ec89137226c007493386820e745dc8b111da62d7c1cb8b4706be3c54784821f1dea2ee4279844b1dfe2ee44178a1913fe278478889fd1426289c4998a25060a2b8452e8aa117763c0443782ab1e161e5462c82e11442249a785cbbb0fe61fd478588509e33135c3054c598f2a316278bc6691ca13c263e78f08913b0b84030889d124d3c5678a8f09976e222c7848bb092e7283c4b94f1586820d7c1ce8bb91da62d7c4178a1913fe27f458884f30f9e3bfc3f98bb917761e343fa8a151e17153c7854f138f9e3752787c0c7064525c651089709de71dec5da4ee9838a07ea76ac66910a135260788b1086830d046a488391da93b6e5138a2510a53b562fb8eda9a931d4c5dc8ed506832eb47698b5f043e2b8452e8aa106823bcc388874b1df620e45a38bb9060a0d9c6a4882f1426289c51289331e1e120416882f9176e2c447748f0186ce20bc50c89ff13c21f3c78889fd1426289c499830510de10bc2168f009e23082438587389e1f2b8c52f83c707e20fbc1f68321177601cc0e584c710a63c363bc87309e172b84550888d0dae21b44378ca90b4a05dc21687ae9a931d2c41c8bb91622352477a4ef78b621bd2779ced316be2b8c52f8bb316223bcc76e8bb906e63bdc4178bb714260be43a88a27090228941e383f107de0fb45dd80730b66214c3bc88229def2c447698b5f06e61f3c4178a131432289c4ff8a2513fa3bdc7744f099092211c5d78f07976a))) (q (q (ReplayFast.packedGroup 6 0x3f7647e864f0ca23c0c38485450ae2047429389831b453f6e2f785ed018e1c841918fd9878e21a27e1c86d0fb23f0a7d3c8711caa106c5b78c8317313e7e4a689b71b260ee24fec9fd176218445d049fd8c1e27f23b5cfa70ed63e7c5ef8bc90c2e3f545d54f9f9efe3e7c7d14fad8e821caa7cfcf7f1f3e3eb27ebc42718553e7e30d8f9e9fab1d1c4194fd385be0dd42284f9f9e063e7a7e8c12501b2236c4744fcf884e0d227e6c83f17493f0e3e78a9f907e2fa23b5cfc3153e3dfc3b58fac9f9720fc7dec7d917851dae7de8f7f0ed63f2a7e2c4c309491dae7e2898d1a1e3ee43b5883f0e0e2f3a3b5c37d18fa21c4214842b10da209430c8aad15da20fc5ec870d0e1e1dac3ef86571192048444f4fcb9f963ef67de8b329f970c1c7e2898f0b922f2c30c8bd29f931f645e74fc594263edc7dccfb910d93e9e7bf8fa71f8a2f9a7e3c70717c13f16436883f1f5f1f645f04fa79f4e3ebc7e1cbdf17e63eee30c8bc89f5f3dfc7d78bc7165e29845728aa516920df47db81d9060e284c6848d0f107e0c84438886d17860f441e7842b08521c043ef8fb38e32300c3c28c229f5f2a7c7bf83071f5e3ecc7dd8a6515522ba45988bd303b20df47db8a13107e34246878bcf0e320c847e0c87110da1f7c3c2878707a23efe215842912453eee7dd8fbd8c322cea7ddc3070b9221b46ff8a111f6e3ee63ec8fb09f6f0df44174fb39f663eba7dac83f166d3ece38086191f6320fc5f54faf860e2ccc5e58bdd0b920df4417883f14262f64380898e9f4f3dfc7d38bc91f5b20fc7818bc29f5731e45c64fa79f4e2f7c30d8f891f4a3ea672a8b6e9f4f3e8c30d88711f4e106c7d24fa790e221b43ec8f9c9f4b20dc1c98b0c9f4720fc7818bd89f43048460e4f9f907e2c6a7cec427107e2da2575caeb0036005c00c895e9f1f3e3c5d94f9b85be285a7ccc945068d3e5e183898e9f2b2eec5ef860f17913e4e7c381229f231e1c5064f8d9f1a2ec45d6861b16213e3e5eb860f1781237e46f88c89f1b3e345df862716253e3630a860f162d3e2e37f8e149f13106c4384f8791ce300a7c2cf8507060de45914f8596520df45a14f83905e3e067c0837106fa2cfa7c0cb2306ce2c92518c3c914613dfe7bf8bcb0d6e2efa7bfc6af0d622ef26becd7d17b93df618683469ef717c424f86089ef32f743348bd29eef161c2c885148b3b16842ce89229eeb03841ff83349ee73dcc592838716113dce1b9837116093dc65b4878316cd3dbe599862f16553db60bf81ac9ed703dc03984cb0e5d3da616382cb03913d9e2c8858d09493d9602280410c1115062c685409ec7066c3704f618b2213c26e6c7071b993d5675d8f549ebf106c2138b5a9d7721c472a8eba9ebb39547adcb6b1bc62da27acc7cb0edd3d5e37f87830e2d3d565b88d5516b13d4e38087169d333a645f4878317c53a7e0198e9e9ea3024c3694f4f806600c419b4f4d8312040a7a4cf491e973d2c3178635162d3d2e5d08633161d3d265ee8b1f0c622ea27a3c4c50a1d3d1625d850e95472a9c5514f318f962f62774cee9164a0dac5824ee987020da45844e998efa1e345f04ac396762e0c5aa8a9b17c92afe5eb863316312aee5b38a8f167d2aae58a80f116c52a9e5538bbf0c422c5a507ca0f1556214255bcab30d4e17b2559c5f102c217b2557c0fd06ad2aae42983d3169a19a45a54aa78c3218cc5894a8b803a2a2a551cbdd178e186c58f4a9f969a2d2430c8b5495370f4c3c68a8f152f34cc4294a9380de04ca50fc1c5143d2a3e0ec8c629517037c543c337066a0a740fb4a0f941e2142518c30706ea07641904a27882e0da42284a2183360e0422b4a1f852207d250bc30d082e0da4102834712c21142507cb7b0cd22de2506c1d718b5008e53b80229413298c5044a0794be281a4ffca5713fd27d652789f493df29fc4f749cd94d627324e2ca7b138926e653989b8936b296c4da49b3949626ca4d7ca43135d2676537899c9337291c4cd499994a626624afca6712bd00fe017803e941700cc774409985763cc2026c02f0099013e017804e8093026c024404b8136012a024c0370091012e01b804a8037006c04c40198032026200bc0170131008e55d802294132a9c0114a079546008a4ffca9b004527d6549802293df2b0c01149cd955e008a4e2cabf004526e655b8022936b2a7c01149b3951e008a4d7ca8700452676559802293372a2c0114999952e008a4afcaab0045023e0478022811b02340114045808a008a021c043004500fe01f80228123024401140418082008a030c95f00c102164e28084801f27140074989938a262245fc9f5117d22964fa88a4914727d445148ef941e23ba44fca0f113d240e507890291bf283c46f48db941e236a45bca0f116d23b651088ec932f28844f749859442261248dca2112352406510890091b3288446c48f9943e23e24aaca1f12a9246650f891891fb285c47e449d942e12724c7ca271d31235651388d4817b289c05e498d944e26d24a5ca2712951606518858091a328c4468496b946226ca469c96b11a5053e4b5814e919725ac465494f92d6253a466c9cd1199230e4e688c292db27344dc492f939a26ba2acc9ff0ab107064ff81c090572834415492d941620aa47eca07105523ee504882a8ba7266c2e948f9932e174a47bc99d0ba5) (ReplayFast.packedGroup 6 0x2bb45ee90c586fa20bc861c37d060e0f4c5098a11196a343c4a58e4110a6412c6f4906b0646155c0e680cf0bba368c45e889f1bfe239448c870d024a430612d83bea17f42e485ec37d21770dec58f50b98cf239045148935060e0f4c19180d51f3b189458f467b8cf63e744208b56a16f1f3c5a950b588362cfc63c8b42a167261460150b185020efa857c7050e06226a7cec67b1f3a21045ef50ad8fb22f6209dc3750792106c18389311a1e25244b183bb077221bc438845302e20acc2bf813b118a233c47889c7033e185436050a39e622f6a7cecf9d214642ae3138b20a15317142e3889aa14f129c39650a5838e09ba6a2c93f1a8a0d22851c8410cf541ee1e4907aa1430c943808cbe9bbb37fc6ee509f8136027c118509d8f9e2fba84dc2ad056e08a246fc493131d03d61a48f1511be03d284cd07f04b5425e3138a4298cb0494632825aa12b189c58650939726378c5ca509197221d04847c7cf172942365c987cd1729422e1c98b08a11307fc6e650878c4e3e92842cfa516b5420e3fb87f505aa1672840c741106941fe2e2907d8e1a23f283dc0d518de41e668a8322a0ef03c458250758b8223f2835c30707a2035c1914f9d8cf63e74420906aa0e705fc24250718036005c021506f864604f41dd506d808e08ba835cbf320d318cc59050678ee2152c3ba506591ce246c12d83bf015e04927e1c4c91f85418e3d5872e8b431e3c2d087f4a0c31c043c28770a043076437f8e190fca40827d9c7010fc23eca82fc19d0dc141360ec8d631bd140760ec871e9f530c8c7d3c0c70bdd3e7633d884117762cf47ce86ad0d622f244198607106e03ac7d38be70e822fc43e7886f181e106c5b7839317313e9e41b8fa9060e07647d38b9907262dbc2138349203a24fa7d3c41b14620f24687896318de2c827cecf9d1f4e2f9a7d4c36306ea3ea27d3c86d1f4e1d047e8c7cf17e13ea61bd8fa516dd3e7659e882d1f523e727d1c2b319bd1dae0578fd08cf71dac33d8b4d168e189c583467b8cf62f7c8268bdd16662f2c1be8aed14d22ab47d186b90d76402e41f900aa0bb1c243858c04a0b71aec35c900520b31c3c44d8c03085241463f0886ea09b1dac33d8bb11796170c8288bd7209a2c5a82bc7cd181d4146599830720a2415649890538dfe37fa828c1d91aba0c1c192904f81aa2c5a826c62b10661d1c5d050478e8240c63e78bda8cf71dac81890470d5e18945d746778cf619dc611504b86fa3fc61838ff0a08f18948235049864a177e41285df0e35411e5dd886d207320fc7954fff88363ffa818d039206141163e78c0ea087124c25b5041995e28c281fcc93064940c6818903d977240ee3138b1ea06321c420d903110e2106c72a8b8918f22d7a81cc6af206f40cc5d750358b8a171c44b50338c4e2c52818c627205f3e9472a8b08a05b20fc55a502b8c4a2cea72bcb2d0c4e2c1247cc0d516091dae3b58e5711f22f7c5998bd7169a0764183902b17ba0df44178a13107e2f643808feaa05720dc815883f17b140ae1af8307166607643808feb127e40945c7839316ca3954213834920531ab4813c0eb0c0d409620d90238fb221ba47cc8f916ae2d2c782883f16a140664179015870e2c1a809c5d1113d4046213900f840a3df247cce5711f2403c80a9019202607641be8307105e284c687832110e20eb4808901f17a9408638d8c030aaa308a80fcd0f064a031c4c685ef1fd6198c4128650a02307641be8d0f064a031c4c685ef1fd6198c41286512021407637f8feaa0371e7403089f2a0332f9c80bc83f17c140567ce90138d5e2f54808c83f179d3e767c48e551f3a2fcc7ffcb9918f22dba7cecfb11f1220dc4388f9d07263ffa807c8f91f6a2cf2806cf85105d23e647c8f0516613f063198b0491f3395c47c876a9f533e245cc8a7d16022b047e08bf3106e0e4c7d44fc183b21c041be882f1426342468787191f8237a247cc30711f23c0c35686af179a2f4c38081d90c0a20dc26b835f1fd627746ed4fab9f562d8a47cc3070baa17dc1be8f030d5e2f345328ae90e0207644178a131a12343c4c787190e360c8419280b30f0a1e1c24883d111f2368a804c1d91fd73424687871b1c3e0c9272bcfeb1cae40245568bdf14d22bb45998bcb17ba2d3441f837d0d721aec805d00717b1402672b86ad1fd61dac3578b3116962f545e9837d107e2f3c3ec8707105e28646198e7aa00f20bc50981c11431401638690038b9e263a0e0cc33060e1c1c4c785d10b9e3fd439c87dd1192227c12b81cd03813fd610182011809395e72b8fa317bd395e7f58e5717e621b43e787d917e22fb43cf8e671f8718bc5d54fb98c662c1a72bcfb910e221b47e1841b0f921f643d88e571032206c7ff82f71d3e3fd2800c37d16093ee64368fc30fb21d0c7dc862f1f993ffe41f8b929ffb072c3954ffb8e5a1ca414f81f49b1b36342dc4ff59d5e36347fa4ff996763f4c5f74ff785be11427facc9f10d13fce2f688690996327a7f8c3cf03aa0c827f5c8330e823fac7f7cbd517be3fb67368bf094430b7c5104feb90661d0441b8feb1fda1abc5ed87cf10de303c20d8b6507262e3a7f6cbd10f9e21bc607841b16c60e4c5c64feb90661d047e14fe98ba2173c08f8c049fcf3e945844fe58c622c6a7f1c2df0ff93f865c3839316b93f7e5f485a31749)) (q (ReplayFast.packedGroup 6 0x2bb45348aad074e283c72085570cea308c4608c03124227c435c8d611076436c8028cd70f3520ee4a5883a9f5719bc88f449b804e19ec24d8cab15d22aa4532906f162a43ec438449b884e106c24d8fdd127628bc72086691f553f7624d841b0852109c215830707a631ec6f48ff106462a3c0e690e50cd21abc7208a29144628b44b589cb205e0324318810d0dbe1b840508ca91806226c2e78fdca1cb106c2138faa8937126c18383d3217e19a47208a29126a33c41918a8f018e20bc8725121899217c285fcbd30c662c5224dc30707a6126c6558a6515522ba45d786791c82288c4a483b910de21c467082b30d6a421a24dc4270836126c85f8baf16be2e2433486af1c8228a449a8a8f10da2ecc64187411265126e24d8baf177219a488fce2d1c81126e214842b060e0f4c33c8e410c4a28a45118bd314f22af457e893512d61abc2e18de9064621b432788fd039a033c2bc849b180944761e983070646031c720911b8cc617ba88ac2ab045d40ae0b7902a907702bc05983bf131e0ac48754027907618ec33d80271666445486a8cdf95da29a4556830707a644645148a23126a252419183bb10de21c4670813d015e1f940b88cdea2330c1c1e98e4110a6155c63f91130282052c1dd9117864624d44a65115a1aa106c5c7842716ca444463c8bdca2271a1445289bc9ab307547f882871ab208c2888ce2d07a62bb453483071c82214c4df91098296441e6b18322937f155c34289bf00c2358c7f840278c7619ec013910722120d7c886d10d221f0dfc582510d906e2cea884c87120de2a24564830707a61ad435991031452288c49a894906460eec1dc886f015e3e8a883d10706be0df41bd9108a21700644e25109906e2c7a883c63b060e0f4c83791051452288c49a89491bd23fc419183bb077221bc43881cd015e0acc35a812511d6247c3ec825aa0df0c1c1e9906e800f18ec18383d3220a28a45118935129231ec6f48ff106460eec1dc8d2310de21c40e680af05661ad409288e911d6236c48f80d904b61db447e88ef000e43ec3198afca20b21c4881c6d91c8141be78f8a29144624d44a4906ea20332d46a250ff9e3e34cc78050fb8d661ad418383d321f628a4511893512920c8c1dd83b910de43f60648fa2a1f71acc35a83d31c82214c33e8c7f1846230460189f110de0c1c1e987e105661f5c1dc879b129a24d45474c7f860e31fa87ccae114ba18ec5dc837d105e0c1c1e98a13196a343c4a58e411e3e0eec438867d0d6a40aa013c4270836009c5928b291f8243c663c8b3a804f20ec33d802706be20dc87850f797fe214a87ac7990f2a2ecc5db90f38e82320a878c67b107642f401350ef86fa2c7a876cfa7064d431e3ec8bea9177075419340278836109c671802715b231e4568402799c6106c2148427085618ec18383d3004e24d463d8de91fe20c8c54781cd018e431c7808631021a032487785ef0cc639045158a23145a27b44a489cb0dbe1474370886d1952300c3ec90648dbf2a645488a9d21da2ac2013c63b129a28a445d8e41126e24c449c86630db21b7c66088e321e6009c8788039006e2a847d38114804f00a40138001022943ce5208a8521e321b431d904f9a8e413a28ec42908560c1c1e986b310d62324601889f1846419428e87890e1a1dba877cb5f17122ecc5cd90ed87263ce2875c76704b5413e214842b117e300c4758e410cfa0f4c4298f1f08560c1c61181d505020a1c1df81250176413c6ff48bb9452390433183d3060e31ec19188bb018e17bc55050e7905e2bf2671c3d3060e338c51489350646031c5478cf1105e439a874c4c90e61439e5dc90e597ca438e2f88f4b89923d22671ce410cc63d2c67150e18bde2ee27a5c3d315fa2b848268af10c5e437456e4ce39e96338c7a590e10c662af2870cf4b07a6390478f8429085619f433188530c661b647a490e1177122ee4a68e410cfa3c7c214842b060e0f4c6f48ff12056073461188c1077e300c49086b304b622ec4364f4b9c82198c1e98b1f1622413458c90dd1e95438686e8be50f32437e6118d471805437626485eca1b737a47f890d9839a3072868c4c30bd9413e3998228a0570c1c7f88323114a02bc47581248ba7002400685d2907719ec815883b1666434486a8871060e0f4c0b883bb129a24d48278322a1a3434486bc7e510dd43465998aed14d22ab431d90d121ab0dec58b50d3860e28a4511893511fa25241dd83b9037e1db412d805b03aa04940678326a1a33384843c30707a622fc46288eb210e390442986810d06368c63fcff1050231fc4985087860e28a451189351292421c1dd50cf96660c1c1e98bdd06fa30245098cb51296214c1dc886f0eca21145ec483b8c760c1c1e986791c8228a4511893512920eec1dc886f10e20acc35a86b32076188c31390cf15922a2459588bf11d6421c1af883b0f9e1d3459c50cf945218ec1e990cf06c60dd47f350cf856624d41838de91fe20c8c84381cd0bb223ac47e891f219b1db412d50c981ae0c9a81dc6252075421e183906b0646033c092502b8cf6109c20d902b210e43245b250cb986623ea864cc79171d421e20d84272192421c59250c9a17e0dec863c41b084e3f9a85fc6791c8228a449a841b084e0c1c1e9832301aa3f9a815d0bf20562cca85fc429085618ec85f8aad14d2) (ReplayFast.packedGroup 6 0x16761bd8a9b060e43fc22583d3084e1b647208a291456288c49a8e6913da252463d832318c63fc406481cd0b3a18c436f459d90d610a435a86af0b3a14748b0c09f0ff9457e4ef8fbf21f2457616d8795126e39a43fd515ba00218128acc0c9039a1472800c6070bde02fc8004fed860e0dec87f86b10d5e1ab455c8a7515f22f1487d86050c0e109c5b5839301fa20e4800869501c617c42828feca2af185c5cf51558142027437050cf874e390478f8a0f0cfa19a43ca8a6515d23efa736c007004e39b486751538f9e1ff22cec0a10b39433e43688870f9e2c7283dc3bf039a096a82fc6630cfa17bc52080c71176308a81dc0c7223539b6003883b004e221c43687cf10da3954438830706f643fc5b583931cda3fb63188ba69cdb3ce43e78ab907a60c1c53a8af917c6351c74589df0f2e1e646114c6586ee41ea41dc83b167a3194357913a98cb20ec0138007167a21f47c48b289077001c013883b18ca42ac5dd4c65860e21f443c8c65219e39b420d83c906ea0b7c228896512c624d44a583231bd23fc41dd887110de338409e81cd02e21abc3eb87cd15522ba48328c0298cb3fb46324677980622fc33b88f520bd319631d8307163a33d435a8b0d08360f241ba82df10de11443eb87cd12ca258c49a894b1fe20c8c6f483bb077202bc09e81cd18c93fb61bd903b1fd944fe2d187fca077340420d862717113fb65db8b95083641ea41dc83b20762f543578fed22233e245cc4fed907640ec5ea80071fda009a87ec61717913fb64438feca1f30dec6d58ff11845438e20d8fd387923f4a81dd03b21c6106c43890e58d5e2c52871c027000e21f443c90cf1cdb39b45c650cf97a2377c5ca503b804e40ec00350b98c622e1a81ec5850b7940ee1bd887910fa40ec183887110de338435786b515522ba45c68bd10792453c89f87d712ca22fc49a88eb1b560c8c0648124a07721e443e841b171a39b45ca483b800e009c41d8841164221c435a8ce110de2c04560863b060e0dec3e78bf1110e2e641e4914f227e25944b18935129636ac19190fd0771338e6438be691770c1c1e788ba9077009c003841b10762c3443e8b209077106c2138ce30d5a1ac4435883b17323af45c586930c0e181407e9000907721f441d8b6f1792181c302883901fa400434a80e30be214143188baaa00317bc2f6914101c6127c330806f108a14ee2c5853a99c721b46718b9910f2423a671c88710fa3f4241dc39310fa2dba33dcbb920762f72003c83b167619ec85d800698131e7c394400797ba40f45ee8b3b07a60c1c0038f791c8228a449a8323151e2f9406390e2907719ec6718aad14d22bb4599837d107618ec8008bb11812433c2158429218520ee41d90e4a00317541be863b2221338e6718fc186fe4002671cfc10cf618948a98ce3195643e45d74ce3a172338a8a9c67b22a61abc85f80078baa338c83785d519c6001a8a9c5d519c621c289cc66b227145465f5870117c938a60638e28a29f106c8a6c3c918dd44de7db8bf2a01717b486e84a71bee2f9233dc67b17be2ccc8059136a297167c3bf87f4a01721045e586bb0d722f741be8aed14d22ab48055149a28217ba89bd137004d44e608e8650a13b19442a486568cf7009c89c887110da106c33d909c9f671f7c7d9505f8b3a417a8a3c19d228b22fc47a467ba27221c4013863319ea19ea8a1c21506a945060a980c101c544e689c8d7d17e544fe18383c918de0eec4a58962a1630c1c1e782db1fe224dc4988e69129242c43fb51398c6644e4590513d840a20bc60b8f7ca2731abc89c513b90822cc233dc41b0cf544e64208b1493b70c1c4ed4fb383b23eca7cecf9d22722f7289bc87110da106c89b5139976218b458b4fa3860e0c8c1dd83b9019e05c47d1512f93be44bc2a78c22a26f2e3c4409030a26b33d45db513399ea2ce24edc3d113b544c63e78ab8a25f21ac4ef87f5225b155c611512b9236096a892c4a30b1613b27ced1251f3944a60e68324a24b189c3198bb89b570c1c1e88daaa0f70c1c83d50b5943230cc39e509d97e62e5c440909c9f3b3e74588467b96422c344408b1c804f009c33d9123169a2d2c35790b4a1bf0f5442982810771277e2158429180519ee013867b224a2d344ef86d92169277e5a68b0713be28a451789411162437c85ace55216a21c2893c7991419437e35686b11692181c41b80eb06be411c5a18393167e3f3e1868fcea08f106c87849df959a2a34524885510a2330c1ea83d71686411c72a8871167e10ac21489df21bd411e6618b43208e303c63c8b3ea24b009c891cb551f733ee45a6510d87720ef418a81249833081460c882ea08f215442883d507ae411a878c3cd0336114a85ec30d1a892b3e5678017003600644d95047969a1acc35a8acd151a29243f28c0318461e244228b5093bf1e5c3c98b4f21e62d4a013c02706be277c8864fdd996a39024efc02706be20dc85e8026893719e44ef4027804e126c5998b311956109c20d8b25165243c47e08b328937009c183867b07a6126c5e58fdd208e24c449d8949145e0eec43886411c81411e7ee90e5151e2f5c4379047106543965e58bdd1c5a0f4c1838e41105e40be509894b077619044384fdd884e106c5b28b8f18f220ee5ee8d6317ba38b41e98de9039a0c1c1918ff117ba41345e584290856)))) (q (q (q (ReplayFast.packedGroup 6 0x395c5ab50018e16080439c4eb38942156c2674e57800e009c759888116a62d3472b8cf49d67001c5a68b431f12395e35788411695392e2f684a7190d33f6611819305a6300a66fc9cb0dc123ce3a38cfc9077031c2f9419d8992392c831413b8d264372003c307004e001c0ce8aad14d22bb4599883b17be0f4c4798887171e106c1ba8cdf176221c4670886f0fca395c09d8a29144628bc49a8949116241ac1dd845302e239b68a2819e82772bb41ba83d3155a3904429866f0ef204ec5188c6317ae072c7d64cdf86ea106c1e983070baa3e2466f897f1c8228a4517893511620c8c229810d162d23ce0ce8bdb11e6340272bc3d3060e0dec11389311276252451783bb1c8205c433790869a6706fc8754a9b872620e24bfc3070cc619042f783bb018e445a48fc935064523ce0138007033a20ec4498bdb17be2ccc2138b65072623cc5d88b1706f62a6c5eb8f390c562e8236fc8c112420f4c18386de91e7009c003819d1076224c2138b6507262f6c5ef8b3311e634cc7208a29145624d44bf8e69123e2c5a70dc7091fe9247e43583d315da29a4556830706f63c0454d83231fe22f5c0638f391742011c70d8fbf0b3e247a70dc57b0ae6386c2804d33962e21ac5768a69155a0dec54d8bd71e722e8469986b90c8219d433989df2162308a699c6630d5a2f2c30f915b177d23ce0ce8cf517b520ee5998aed155a0c1c1d3887d10f22e3c5ed841b07920dd4759896512c624d44a58ff11bd20eec1dc88710ff7338443781cd02e20acc28ecc030f9a44aa0cec19d1cae067441d8007004e14746558b311a022ce44438b2910e2348c3568b2f160a18141bb90f12002258c3318fdc8b3b32d449f451d833a001c013841b1652221c59c8427164a0e4c214842b1512291c5658ac9107644cc35686af0d661ac44358b31118a2cbc49286050c0e20e480080fd0cc61a4434a8e4100e6038c51582790be239a417085050ffa168c595419d9076001c013859d033a32ac1e9851d10e21ad435987fb0cf239044378a85158a0c1c511894907720acc1dd8a29126a3fb404288bf1806248447590d30b8e42a409281cd21911fee28e8b108cef1cac3978747099914761e9830710e2147433c82270aeb34cc720451d86f619dc18390ff1956297455090fa833b0f4c183841b033a2e2433c8e41145224d4586822786f6366a0cec427110e06742ba908b11e62c445628a85163a0c1c1e98e41145224d45118949145627b4734886b1cda089c28e879505b61b743fd451d860e3904511894907a610ac06b86b313be239c35780cf024a0efc51489351fda28ac4f6851d037e176447e4227864e089c0ec86dd0c461ff48274e6d860e0f4c7f686af18c60c8c7f8906b039a033c28e48f38cf22c422bac3d3060e0dec33b8575154219e406a8e410ed734cc19146778c4e2b822bac30706f643fc35783d30aea39045148a2b144624d44f689491fda318c1918ff122b115d6183837b21fe21ac359867d0cf21b6c52e915f176d06762138e6d211621b4898876b145a272c83d886d083610a4215819d00b6017c2ba89330c461f8c4679147132a1b843e785a68aeb19e4499419d8ed628b44e5907b10da0c1c1e98a29126a3fb48159135033a017406b8327039a0764311857520de277a2bac9a312e242a447e90430bd10676436830707a624d47f6841b085210ac311867703b20c9c06785d911fa42bc47989df033a15d43704677a0de19dc827502b8cfe40aa83dcae10cf24552837c7d5209f2f8c79c8ba6a05719f433c8fbf0faa2eda3b5c3d31c823c7c3b54e6d87a60c1c1bd8e6d145224d4191886d01aa24ca736c30706f643fc1e98e410ed7214c33e867914ba2b845508bb70f2a335c7df46df98c640ac83d459d90760f4c4268007060e009c2ea859d11261b7c35686af0d6a1ac4736904f212241bc8828a29144624d44a483230ed60eea848c3751619413e882830706f643fc35783d3145228bc49a88b11fda43c456c8a9921f539b620d8a5715b62e345c58605161a40041bd86630d2a39045148935151e318c5c881cb0e82314236fc6df10e222ee20d8b0c8dbf21c4183837b07a6106c36f8b8d0cd23904514893506462a3c0638b910c6244845c346df86f61b7c436830706f643fc41c841b15322b6452a83d3060e424474587990fc61e5c7df46df88362b6c52b83d3060e20c436f832318c62a3c06381cb172217bc34a8c508dbf21b431d841b15322b6452a8937126224ec6608949145e413a2cec0071076009c4438e6d0d5e16745e88b150d5e2ba45548a650d661ad4183837b21fe43ec43590cf13be28a451589351cd243e47f8879321051676443859d0dbe2c7435986b50d5e0f4c1838ac5150a1b647208a29144624d44a483bb077221bc3eb87cd010a22fc49088eb1176049402d813d04b6073419348bb801202bc45d825a8dbf109c435908b163a2a1436f8e41145639a4881877d22c9459e4228b68a2cb211458d5163821217c28aec8451785440e35886ad0fea168c5898b0f0c0a3ce426b8e3d1631417e16d87950fed3fb6014802b064d247e3c987f48dbf290436d867f0cfa2b1443586b313be3efc8ae905e8b3b1ad4357888707a60c1c1bd90ff1fda16748818a29144624d44a4832318c63fc41dd83b90192073409288eb123e21bc3eb87cd04b5) (ReplayFast.packedGroup 6 0x2cd48978b2d0b8620fc59b87cd0e021dec4c78dff13f2273c3fa916f1b72304a899c9910b4944be41f8b370f9a303c8b58b24918744c441f8b2d11862cda70dcb3d0d6e44ea6b5c6cb0d9241c254fc83f1e062cda45dc83f1bc62cda0e0c613165906760ce81c111751fee3fd8ff6838306746b581c12266009c70d86ad153e29ec57f8ba9225e45e45dc5181875621ba8bfc1d9060e3fc483583251846033c8a290af22fb30bc47d51798c562c7a897c6991f62362437991690bda038c2b0801f099d3b0673487f4953f1ab48979179153e1f344378c0f1d822f045b3916b174618a45d9516b9b1245a430380fd01c53b061be882f1426231c82683ab189d2a7e1be882f143233048bc91351426343c8b58a9f0c520df44178a131a1e45ac760517b806e00ec55881d904592a7e1838d0f18f6342454e8ba3173607648a283250bbe2a7c4c7516b86fa0c1c34c916b202d45e61be882f143239a453987cd10de10ac8bc916122f6452c8bf884122f945860509160a2ff1ae41be882f22de284c687830718f618a45508c0321f22c428bec629175d45ee5cd862d161d45e62ea8c1f0d5a3ec405280a900ca1be2539c6ad14e620fc8bacba50c522ed2539c69914e6029405486f894e720fc5398fb0a2df10a48b6c7d710dd3ec67d88d8919771eec65d512f8c3a44ba89ad09f03b22bc2897c6b710822e7a82dc83f10822f3a7f9c1590df93ec634c8ff29c37378c7d8883f1bc637de5d28635163522ae4559178983f00c401a8a5f0d3217d2455c0a5015222ac37e4a9f8e061c1460f41c197de2e9c31a8b1c833b35ac1838027153e1ab46fb819d17e6070470d8be503b221045e9905b1772170c41f8beb0e021dec6ee505b8d323ec489a86f30f9a1dec684859913f21fd270dcbc7226220fc4208bb917d62f4c461c6050b86135c38388fb1866376a0e0c6b710822f4a0cec02706fa20bc5098a19033a009c8b780270d5a0c1c1be882f142628647348d0f18f6412c0e0906b186645b42e1905b131e1aec35c8a1b107e181c30280eb09ae230c3838ab515ea1f3c70d873c9187170c18380cf0242230a82dc98f0d7226345728aa5107e2f0c3e6905b10de04848978fbf0a3e19528b6d17522d945e605280a90df545de4208a66a2eb20fc4208bcf1c4b1f3430284d71c4945b64208bbc83830df44178a191426343c68483070382076419280c722d220fc72e8bb4a2d31a642f741c1a2d20c1c6878c7b17662ac4578916d202e1ae435d81c0a2d30c1c6878c7b22d21ae435d9131107e2ed45708aa1038145be35b861322dd45ce3e6886ea2e3210457448b5916a01228b7c37d105e284c687830722d2457c8b6c69910822f348b5c1d91f4e0c928b4d13122bf21045d74df797de2fc41be8d61060e34246fb915f176d4596118822d05520b928afc83f17d221045e891598b8624f26fbc699226217b45f184a71bed45563098bb6953f009c67a8a9ea1930c1c1e890c8983f0c1c7f8906b064a307c6d1514589661e3c80e51358d3244c42f68fb117ca129c6d94ff98c5a2eca54fcbef17e221c458e8fb31a1e2a7a7d9c37d1ac12a7e684886d06fa36ac7f8842b153e18b45db4a9f95f229d455c9131153e3ecc5f14d6b804e35ac89a88bba26e451445d91451cda0c1c8aa8abd15fa2e5c5d4841b07920b7c0238ff912ca258c4888935129608c41178ff107760ee4670886f039a0adc0b8851ca2ab340420d91478c6a2e1a8a2ce6d060e2fbc55c8a7515f22e5420d83c9105e284c687894b1fe2369c19183bb0772338443781cd02e202bc09e82b3010a22fc601889b124223ac12d9005024944de67a8f89172944d6441913397e642c65d586351641395e30e8baa9ad7009c8588e571ad6223a736c37d06ea2e5a6b5cd6b1cda22ee45d8d009cdb35ac7368d008ff725944b1893512963fc46f483bb0ff60ee27fbc3c91fed44c634c90dca2472e245188bb2a1ff28c45e64e6d86f61ab420d8b97105e28646198621171639b43168b889cdb1a6430290dd09ae34bc5c84d6b860e1b5c5f78ab915f22e541be841b079235ac4178a13143a343c4a588b106460eec1dc8ce110de114c0a18171056639b26b5cbef06fa2e541e4904d17c60c1c4178a131a1e0c8c11380c71ad62eda72bc88317e62fc489b8a13143206760ce8d0094ff06dc12d419d964221ac214842b1a1e412c6198e691a120df45818a7d14fe2c0456083070dae36ac87f89df119e3efc4e385431cae2f9c31086c103822fb40ce862d17750676264819d156601ca87fc6b9195215ec5ea87fd1a5e1cf45f3822121d60c9406a8bbaa1d71a2486e50b1a16221c27fccb9707923fe2858c41b10da423c43688831fa1395e0ec878f064a1c6406490ae804f009c0038b23169a395c85890eb110e2d0c87f86ad0d5e1ac45a58b492246330c51788b121f62c1a891c6630cf2456c5a350ff910e3e245a150fb8702411a875d0b11cae21340038b4d004e224c5a990fb0d5a1ac45a490ff21d62d1288bc67d0f262142882c67f22070f5c42a50ff8c0a181c27484e70f9e21bc20a8427167e0e4c07f80fd159e450c4d950fb800e33d45a950eb8c622c1a869c3d5219f1e5442950b1800e448a848c2e5050e0f54429507b845e08b414182e4a0df1e2c429504f9686410e7398b52a0570c541dd4e57800e)) (q (ReplayFast.packedGroup 6 0x1e4c3ea8fbf0a3b20bc61d89da837f0674013851d12fe340485d897f037e1564435841b0852109c41683d3060e1b5c89190c122fe18dc5148a2b144624d47348949044e41ac63183231fe2073406786390fea1e4c3be8fbf0d721b7a31cc429085632a44ef88c51f7e226c4d8859f20fe18e435b90648c6f106c21383d31c82214c337877d0c6e106c5c98845171918de444912b18f2459a0dfc1bf0ab3106c213837b1fcd124e44486f2837f42ec20d8429084e10ac4bf882d07a60c1c36b9123218245fc86d81bf145228ac49a8e6918c60c8c0e680c7225e31fc89586b90d6e277c46289b11fce43e43c980c91136146c2e788fd0c6e124c2cf8558a2572e3488cc8c316c531fe7f8886b13b62b0c3c9854f0fe906fe213841b21b645fc860912308521ab41e983070dae390442990d30cc61e4c3be8ac3027219d44ed8141126225241df8c7f0d7a277c48d825b037e17e46ff4fe7961a22247f350db9712230c5af4c7f98fe42662f78607210f02fc0714c7fa2ba2ef2561d1130d723efa4bfd0bb210e2be453a8ab912fe2b0c1e9830718fe28a451189351292318c1918ff107720eec4378ce1039a033c0b882b31192021444f8921213131fe1e983071c82214c340868318fe230461189f121b61e6c547893112920ee41dd886f19c205c41598c02a1b70c1c83e893520fe0c8c06790daa0fb2534895497f95862edc57c8a7515720f4c18386d712fe28a451189351292318c1918ff107720eec4378ce1039a031c057817105662324042889f225e24845e8825b0c9241f24bfcbb715f229d41e98e4112fe446285dccf5217545fe56c88c315a1448e52688c314a9430654c88c3152142ee843887095870dd41b18ac2a10f109c20d8ac396d62e54461c88918f114760ce80272246230c86090bb1586230c8608afd157a29e41e98307210e1ae435d917f1452288c49a894918c63fc41dc916f10de073428e517f8d761ae472090d30ce619d4611918aa10f230c8608afd157a29e41e9830717a645fc5148a23126a421c1918bb9018e44ba8bfc8c321822bf455e8a7907a60c1c36b9119210e24c48bf508787a60c1c4a483bb22de33840b890869587230c86090bb158546163c687f49587230c8608afd157a29e41e983a71586461449d8a2f1c82214c869877d1fee2f4c35c9052a30b43044358afd157a0f4c18386d70646031c8c28a2b1cd2463435c89df23122bf453c8b1f0be243e426487931752167c3fa518d860e0c8c0638bd3225e46268bf8bb8a30b3fc457e8abd14f20f4c1838e4110a6276c3c988a51f7e26f435c868522ff089c58f50c187a60c1c1be882f1426286465a8d0f129639a4720885321a60c848b787930efa073468089db060e0f4c7f6886b22c2368c36f89190c824302895c3b90eca21ba861ca13196a39041e988530aae343c1be89db085610a47df86b9218626fa891c19d19ea230a845c6631c81414e33986751f7d3fde4228bea9c53288c4b5864e929f253c5174d9b908a2f4a4f3c0950205230e5f7837d11862edc6b183d3060e422a461c37d0edb0f4c18388c30646031c3b685ee91870df46b147fb8bea1db6331911e833b009c0ce876d167a2ce43fd86ad10f62a24564830711862ca4420841b0792357459886b90d761adc5978e29165a170c4f389311a1e25246ff8963077245bc43781bf08a2300c3e682dd2255279e1e4830711f20c8a461c87b107e31e459b9057164922ee1bb8d9a8ff722ec59c476d833a0c1c01388c313ce1db45608b0117e22e6420d83c906ea1fea70dc5830b751db63b6887b0d5a0c1c42091851aba386c4988d0f12c63fdc5c68b8b22462e447148b890b86414a7fbc41b1fed448e43d86ad108246145c587cf10663af43a38fa5170e38a431591889c5321ec34c91690c0e1bdc05f815901c5386e18391870d721aec70d8e292246170c8bf83c91462089c58c517f860e31ec56c8a99172245fc8c5d16f180538a61838e2907920c8c06391689c532e4471491689c3721ec70d91891ce61f3c4198747170e18ac7d28ebca31339cc5c44e1b860e21ec70d8832a30f39cc5c65185860e1afc35e86b7171a2aa4574841b07920dd47fb896512c624d44a58de906463fc41dd916f10de073409e8c030f9a41923b6cb9506ea0f2420d8af915720c1c4208bd10d721aec8c289311a1e25244b183b9077621bc228864905660b646ff8c030eda06fc895518590f620cc1ba83c9060e28c45f18e1b176e422e1138b1c93cf279c8458bf0a30717bc2f8869722d7141489dc49f099d422e444908aa25f1a242f7508b98f23ec68228b6e93cf279c8974a9f939e0eac6238c4e93cf0c1c4448c79153e41144f34a3994721b024f3cb67227620fc5b487cd0e021dec6dc89e7139d2a7e41f8a9f0d5a222463c88ab22d61f346078a4f16ba3ec441b8b5f0c56422a8b5d04516d144ee4208b62a25f22241838c7916d6109c1b1888918f22dac356883f17d221045e886b7178a181426b87070fb22a0a461c8c3226d3f6e37b86fd0b0e16ea72ec62b1711386e34c8fda918706740138cf5118536e60ec8e5c953f22247ea48c3911220dc1c98e5516d506760ce8b39118639cc59448c3833a230c59d8b2b0c6a2c12461c19d167a009c59c8a8915920c1c36b84f3153e1ab470d8b2f10822cc435c86bb1186) (ReplayFast.packedGroup 6 0x214c720837b0e221fcc31a8a79157a2bf45e986751ab2155c4608ac313e221b43b0879aa1830eb449d8a2f1c82198c1e98853143a0dec0ce80270bde17b48a0882f1fda29e455e8afd008e3ffc6ac909d17a618f46a39052a13b1b0c84e90a18b5e1bca6bac5af1ae94276361907f908a3a14330505b8c1241662c881089fff18d482d4fed905e2ea2725c88b115616dc3a185150dfa208c40c872b0b26069c17882f7003207d24d8c027033a222c455804d06f60eb41e98415060e1b5c6318fed1fe20c8c0e581cd018e032472590071ffe26c42f785f10cc61a6c34b8e4100e6288c17b84850dce1bc440f90590c0a164c084505b8c3e2f1a82cc37b060e37fc82c861f178e2a94572882f0e12430c44d8d4713bd41665d4901f8c422e724d8c88b115603dc34d89b0a00f2ee431a8b9a9fff222c45583d3060e44bc2f786630d361a5c72080f700e628a451182f719e2252424282a30de2094440f83bf0f9220bc436864917a5392e44588ab085610542db874318ee2b84550872b0ef21e7c07b89b11c96214c5da868f0352198c5148a23175e1bec47e896b0d5a1c34327886d0af24162725caa115c2222c45584150f3e03dc4d88bb50d1e06a45d786fb0b9e1ab444d886d0fbe277a1d6c19d004e0eb47258885084e3ffa725d01f200e106c53983c7110a109c60f90db20b63d7c7d2883306f61d045c881d91bd224dc6178e4aa0cb129c2f6505b910a22ac64f85b50dfa11bc41b50078836109c803901f910a106c183901f1ebe3e94419837b01aa1d043a68b91170e07642588c96a03f221420d8427060e31e45488a4d15a2210441f912b16d2170c38387d91e0637fc47e86b9126226dc4f589df1aba3fc48358c230cda147c83383b70ca9401e44288ab183e436c8b4869910d2341c41981591d3f203437e4c7f8d7221b2539c6990d3a1a343528a5f193e2e224bfc6b717810eb620d8415033a0c1c013897f075a29ec57f8bf3172e21fc63f8c9f0d3a16d43db8a7298ff2c7c06a837b108220fc5e98beb0b8631fc5f281d9214131fe57f8e9f0e8645e45d443ad875a18b4590837d078e18b48268c7f16313fae2da86fc98ff2194183837d0836210441f8c7f171a2e4c2e18d6298ff20bc43f87b111560f1c5098d0f0642072c3978035193e16d4539c6f30dfa1ab423990ba875b0df41d6904d0c5a2c8458c887f060e0df4316841b082a1ec441f886918fe170c5398b931ac724f46b04a7390fe1ec443488ab0baa3a7c3a1882f1426343c19081cb0e5e00d46c190c1093e18a430986ad0c0a2e721d6c3ad14cf18b459049b1911626c407b43ad94ce0eb24d8c1a91361299e1be830703b220bc5098d091a1e0c942ef86ff131d0eb643f88ab14ce0eb41e7c62d16310eb61be8d6110fe1ec44348663107e0eb41e783d108360c1c687898d18f618b463f85c30d7219544c78a7315b22a646b18b9294e721fc20a8e9f0e861c1c5394e9f90fe1ec44348e9f1d5a0bdc24286f1104531fe3468b1495030bdc2424a6786fa20bc43f83ad079e0f4420d8415060e284c687898d18f621b454086630d1a30ec5e687b114cd30ee2e1865094cf2e3453390c0950321a4420883f0f622f345f08ab115e2170c3ef909d1f7d25fe20d8427082a0674013897f14f62bfc5f98bb916da2e5c43f86990bde2a0464f84050b6a1bf4237908706ad2a0643f88691876341a4bfc19d004e25fc5408c7e9a7316d43794c7f977629745508ae106fa10ac41f8841176a2ebc35c900695030df41838a81209a31fc5f3882f06fa0c1c5098d0f0646031c2f88b2109923f9a63fc37d20fd2a061be841b082a0c1c1e38a8118fe34e40ec882f142628646878cc1064a427c0639169164203241838d0f064a031c8978bd50d72277c8578fea9a730f1c3568d3916062f9c82d8b209a7321fc34c8c1f22d222ac37b8d3910d125fe1be819d060e009c4bf8b0115c221fc34c884115d241fc1be8307078e0eb443487b115e2076480f8d6092ff0df420d8427082a0674013897f209a41945dd8ae314be2d7c5c48bb310fe1ec441f90c10806327c75685b50dfa1bcc237847306aa207c16585950fe1430643f88691d5a0bdc24286f12177384440f506586fa0674183802720fe2c841be904d20c941fe34c85ef018e441a832cb0317ce416e0268c771fcf18d45d54ec185ee207a63bc5b718ed25fe1be841b082a0c1c1e38a8118fe339c4bf4d638a3e3efa63fc37d1ac631ea540ca3715022b045508a9910fe1a644348d070bde30ee0ac89b1890a204437e497f86fa20bc4bf886d136e0eb41e783d106fa0c1c5098d0f13621f8c4ef8fbf11b242742e885cf01b244a444d49b192fe21b43ec905b164125fe1be882f136e0eac1d683cf07a210ac1838a1112fe351c4ef8fbf213a20942e885cf113607347fa88d092ff26c44bf89b10a3a284c68783c706fa0c1c19281d90c6a30ec43f886910821ec45e64c3b97aa2f9c8758baa92ff031c4bf49b1a2be2eea4bfc5ef0a3b1a643448bd4833b009c0ce81bf1672147468046df877215660d8827d04b51476213841b164a2ca44618b3b0ab22ce4887851c8c733b04515451d8a3a18de3168b048a3b38b45448a4515920f4c36b8e4110a6434c3c9851d158506d60da81de8ab32cec59c910f1c5a2a245228ac907a6390442990d310da))) (q (q (ReplayFast.packedGroup 6 0x5046d140ad87a6109c1868a3d146e472c7208c0f1452288c4a089490692395467083bb015a041c0b685fd01e9472e00a80130022198c2f191ca9f473e8c88951ef86ca290a8f6c33708b20ce28f5c48f0a4947a64a2834aa3cf18548e051e5938a478e5218e930c5a297a8f0c8a512a60f9a8ebc0310066475a6b9cc331ae533261028371199220ba8efc0310066100419c51dd983e29aa8edc35f06ce47667a78a4aa3af0e6419b44f98fea13e439b51d58f961c1c70a4f0988563c228e9c7d50d6621b28e8c21308720d6a8d1c0350066468a8e7c42d1e2a21ba8e6c015002600443318679239737cc50351c988420d1a2ecc37d03b21c0438c89cf13b237fc49d85d90649471e53591c58b6e145a8e1c1d91bcb379441751c19d26281a8dfc7030e0a225a034c069005e00cc125824f057a0bfa8dec1d9192d46ee16f82051fda1ce28dcc2df045146de00a8013002222148d451b587ba0b7c8d9c7cf1d8d46c60c786f4952f2a5c19151af85be289a8d6c8891a2140f64b88a6e80d700d4017806b0a2640f428b51ab840a266a8d4c9710045469e06b91a5896612b460e51a38ef21e343978a6ea34337fc5114de183b637828cfc7ab0f5201ca8cec06f00da1f1a8cdc74d0a2d466626f84e11809465e203840900e546564ee873aa32728a442951918b6e1452278c49f09e1463e73f8716a31b263c49f518b93ba1ce2613cc27127d349e37f8e19040a273c62f8d26a3130f347cd4c8d8fea3234417517d855e06dc12c517983e21caa8b3c3dd06ea076488e4e8988420c147448c0aa2bf1c043e6871722bb37b4895cd0913f144a6380917d1b71448e1f0819508ad447673f893521f31c64879c827064105fe0bf81aaa1df151c25a50dba2fa1c5a862c1f10f561ea4199833702be01ca4e6caef0032005c4e64c1b83a6306a861c86f218307fc73e4ff187c63a1e3cc88529c7b1c14184898e92e31e3437f87cf10da25c439b8e651c7a2774707802d0aa6342465a89fb18b6214c8b087f5029a0a240308ca90db6265427e85a492e31f3c43686ff0f1a3a1c2bd8ff113f627e473f8cb50e2e2144246897112ee17ec27149718aa625c42f084b4a09b0e3c1aa5007807a401a7f8c7cf10da15ec743803d10de3fc40bb86ff0f1a45843fa88c5119e26444bd904d0e2e30bc5158851213b153c36d85a4a09b15ec246854d09c61ac42d24e878f9e21b43e78e870f9e1e34826909189f21fd2826c03d0f9e1bfc3c689fb13f239fc65a8c5b0e2e34f4428885310de0a24257814d1fe2401e6118e2c9d0f1bfc3c6916113f627e473f8cb50e2e3a1c42884a715c2198c2f64ff18f9e1e3415a82ab1a523fb671187f69f5330546ff8349068e1c2407680ef180d392e0c081009c5b15ec6acc1771805331e064830b064531de1ee8377126a39fc194832101a2032441383090e321c6c3cb87990952307262bc88721e530862f785f102c6331a561cf7518ad29fe3838c208edb1c8c392856c8ec3198c28dc6ad0de5127600c801b00810eb624e83ad07a6356424e83ad033a009c53f8ac2893b127458f849d075a1d8428d900b06fa0e9c42690070819146e1be849d075a1db4588449d833a009c1d383ad109a1d84206888b11560f4c183804d093a18b4113893b145e392c736449d833a009c1d383ad109a1d84206888b115601341bd83d3060e38b453c8abd15fa2ee463b8ba91f5228a449a8dab18c63fc419181cd018e03248978bd30be2129c7d589df1f7e226c2e7851b09b21c2424e4fab8d72351a7d4c3a7109a103444588ab009a2ee463b8ba91f523ffa716c37b004e0e9c1d6884d0ec2103471686350c422e6c5ce8fa9145233c47f64fa99c82198c2f785ed02be038c05f86070c121b240844e2d833a009c44588ab009a0dec7168e4b87a606740138e4110a6198c3bc8e4a8ec31d841d683d3033a009c7d48d5914ff0f4c20d84290fe60c1c316822714f22af457e8b9717ca24ec53f888b145e16dc72088530cc61a0434187990de63efc3568d469f531d847d48b1f1f56402e3148b0e9f570df41d6841b085210ac8058fab14aa2a6456c90c4a0170df41d690079c5a009c0ce888b11560f4c72088530cc61de40268e4a9f531d841d683d30836067418380270c5a089c57f8b97127601345178e4110a6198c3bc8e4b1cdb18ac5d449bf86fa41323b0c3ad07a6106c01386d70ec239b456c8a99172e29544178a13196a343c72088531fe2276c4df90532186351a3b0c3ad07a61d845618d59963243bc8268b1e958706741d683d3083610a43f9837b1f522b0c6ac8a7f86f60f4c1838937126224ec6608949145e287472088530aae20bc53c8afd17522f9402381d91b6e1e6411682312122249449389191846050453f83be9ab30dec5478be50c6a2e8a561cac31ab2198c5148e409f532ee48268bb29ab30dec49a8cf1151e20bc5f24ac386f62b0c49b893b185e2874417900a95870dec3fd4761875a1d8458890ef163e20bc50989b1996a343c88e47fb860e0f4c7d44761875a0dec3b08031006a29ec3fd8a5e8ec3009c0ce888b115601341d683d3136224ec5178e4110a6198c3bc8e4b200e009c0ce888b115601341d689b1127628bc720866307a6214c3bc8e4b143a24c41bd83070dae43046ff8fed1ffe17bc2f69141213a011c1e9893b145e) (ReplayFast.packedGroup 6 0x3072017c39106b5009601a8356802b03fc1ab4013872a3b92008c031002a004c0088025149600bc1c791e4805f4764012c025005e29ec1af8015002600447498a5f135e476c84b837b06ee26d45358a471dbe27fa017c37f1485009600a8013002247944d98031002a004c008909714d60094523839523b626d40178753004601a48f1883c804b00940198a6f002a004c008883710f646da012c03314de07644d98031002a004c0088393135e295c31580d5136a483c4878963243a321c2f08025126a28a42fe80ad13de21ec67f802305be08c40898456a43b276449d85fd0651486e3a78c668aeb15d463152198302040a90bc6b71bc5485640186f8a42721ec4194025806629bc9088c5b06520094192521187b2076c194520f806629bc0ec8d091a1e38646438329064a0a34012c3db0049053e0ca80d3029d48361e48a3d860e3a2a51bc3e10cea2152012c03314de28f40128555095a28dc6d1520b8d7621c2904c3e501a20ca2903c6bd1a8d4816241847f102a2232901c2d11039480625487030e3528de51b802506160c2444b51b7a36e27ba8fec4251245478e0198a6f002a004c008887d12e227ba52dc16902d621c201ac2c9042d00ce01a80330e5a478c53d87470026004400a8a5b135e3a4c3158a5ea3830e4c64d51ab8596085a8d1c2df07ba3b1a8bbc4511e9f214c6f9ccb512c529de0ff835c94c7198c4284a4f834e1bd24cdc38d066d0aa615a82a892bf06e40d7832085530aa4228406b8622171c4c740318022004c00a8a631496293c4cd830d13323d3c4f78a7700d6295c01880330842257c535833922ee0f1c42a8a2f1162114c0cd8a4292bf0044009801514c6292c527899b061a26647a789ef006200cc19b8339078e257c0118df32346214a6f9c06b14ae293c2108a7714c6292c5148a2f19e222c4417845114f60b7c1cd8a4692bf298c525803100660ce41e3806b14ae293c2108011002600544cd830d13323d3c4f7830f0622209c53b8a3d146e00944af8855145228bc7078cf1116220bc670886f10e2114c2288a7b055a1ab40b5818f110a47f460186fb113616dc39d84d914b5257e5318a4b149e0044009801513360c344cc8f4f13de198c6f98a5f0cde257c00a80110026293c186884913313d3e018803307ee0ce24cdc99b149e01ac2108a569337266c53bca6314960d7c7a7499b94c6292c0358a57006200540098011006646ac49f89431282251468489a11866259450e882f14f60cdc19c839b078e266c4d7845308a20b4c16f82d90322065453b91fd240229bc37f91c1147a28dc012873b0e7215f46018c230966321c38b81cf0aae42a408685e8a40300d401987410e5946ae00a801300224794527834714c646ac52551ff8cde21528feca631496293c8d5c031002a004c0088033066e0e6c8d5513f85be44fa8fdc28308a147e633c8e40a3ef240c0ef51f58af61cda454c8a912c53e6641582051f3147ce33186f6a3e31adc4384a6394c6290a8f3c3dd08a143660ea90d89b530d8420b8da8a38b1ab42cc86f2805f00d4017875123893b264388ce11471298e0088013002a3b248f38a62a3df1d3c1cf4ec99d26297c06a8a4f060a01ac52b83610bfa0c8c68784211a89216e41b88330e920e7a2fec015002600441ee83c913de210c4cc40ad802a004c008862b136a02b453b874d1d9102b63c6885a80d702b40088013002a01ac2fe49539b220c92035c013002200548e0895314f60054008801323b626d40358a6f135e189c53591ef1d9246a28f7c015002600443a691a880d700d401780330e8e1cc4658806aa3b718ac521518b840a462a035c5171066203c0354a53910e1d3441e4953815a00c4019895314960fac19c4953949e02b400a80130022254c4cd8a5314de210c8ed89eea3bf1f7c46251dd995216928edc367105e284460a8a191866284c65a8305147a00d400a8013004a00440198205068e373421689b90e5e1de43cf885110a6008c1f283e30f9e3234436873d0a9e401a529c0150026004452985fca3af10bc1a491cd82ea21c28e5c797203a433e2a9885094a7294c86751c7815e048a867c367105e284c65a8851002a004c0088783108e26e2529c36703b20c144178a131a1e472c192495392a6293c5298a5b002a004c0088635135d40f61f190ce9e1b10bc077834894a70054009801114a6008c786874b20793c361b38035005e00cc28b859912e21f3c5378f0d191945de8e68a6a94a7005400980110ea2294c4d74ec9806a00bc8e24d71905e284c65a8ec910a1307e3bc8e2e94a700d40178633238d254e0568011002600542fec84313dd0fa61f488a512a5041e4408d70815b02b408385fd148526ce0098011002a47022fec015002600444e289ef0bfa18cc8ee45fd8022004c00a862d1389041e0088013002a02b44f78a4f020e29ac52186272381041e5298427061a041c0098011002a477c4d991ef10fa17f44c7893f068e20dc1ce91aa8bfb004c00880150e0e20fc4dc4107983e170c8bb40ad94a6293c0568a4b020e475c53d4107949e02b452591db020d05b63408850820f33bc213830d006200540098011006630541a38337072e46aa056c427061a28f451b802507a647bc0568323126224d460a8949145221bc72a8ce106923c541dd90df1c82214c0ba88c50aae)) (q (ReplayFast.packedGroup 6 0x3a8c937801d004901963a08c7280c7018c57180651abe2bba929c3d3152d492606a8365064549161e691aea3d31acc6a3516787a6214a87cc1f11cdf0e5c1994e2b8842426a031c0631c55385e39e8af3860a2b7e8f489e480c70194577806315e639bc70b8ade9e5f1bfc9294e87838a07da71ac1f70671373e1ee9167232534fe10883549a4f342468790f898d71e346934b0388a6115c15582e295f71bfc832871695cf0e6c41b4adb803a070c7514ad78042134a569c4bb0bd92b2e182834a958f0f7c42949d38e0a06bc38c406380c638aa455c7e510de0ad472140a587aa3a1a045cd090e2d021e69f834a80c7022c0438ae315ae2b6c38880a500c502a61828f2e80cf3444071406393a6018c03385ef0bda344426780a7803e038a052cad715b621f444392448117021c57189d315ae2b6c0448afb12e21f3c581887d1b9e31e404588330bde17b471a85050c11022e0328aef15ce1ac443a4089910e33fa043cad715b60224043808b015222ac5818c6b159e02941af8393073a2b4c5658ac7040a0c140ec925e814b02240438ad715b622ac581887d014e0294243848907e231e422448ab81522b5c56d8089010e022c4b88afb110e22ac1af839907260e745678ad315962b1c18281d92492497e4ea8c611c8522ae05380a5187e121a054c6ff15ae2b6c0328aef0152029c3e487cf11562bec5818887103e20843bc874d24a62b7a704c74f10712b5e56b8e0895ef040c0124aeb9a1e0ca256bc06515de0224043808b0fb22bdc423884515ae377c5754e2b80ca38aa92ac287051a115a923c28505c53cb635a8e71884a21c2721c6ff0e713826437841b15ae01945778089010e022c4248e6b15d537f63c187011b6e1c641e381cb066536960e181f695ff0e0c4174a038f22368a455c7cf15f621e46d246a58d5e3552051c7d70ff901967968b0300ca2b8c4558e0915be028c57f88851cde4952051c6a500ca2b8c7048adf1156437457980a31bfa491c56d40a380ca2b8c7048adf0d4a029405486f50116021c72186d521ba2bcc35688ab24be2bec4458adb0146135c3018ea503fe35544388ad3082a0d72051c8ab24be2bec4458adb00ca2b8c7048adf0d4a029405486f521ba2bcc7968b030d5a028c2878515094e280c4178a131f12342456b87170f0639c292fc06515c6382456f86a521ba2bcc796925ea523051c2294e538d5a3e22704ce0915ae394c20d80a50d4a02a467986f49c13382435280a9014a343437a528f860a0c8a704c8471c11394e4558adb1112394c57f528d8cea19cc611528b803a04ca352c06515c61a24352528987c24a1e3418854a50b129c2f44ac386da0d3216bc2d715854a0e3ca82dd0fed37be394872f047e1d72032cdef00c9309e1b580d507ba0c146138c2ca5031f5c93fc42d10dd49f606a8328a4f71e5442982850fed38de0f583389c0b108c86b4d4d808e0e046a64065815202940328e0515fe22ac37a88850d5a38da932d265142549e61e68852a4ef0f7c22852718ae615fc3fa4f2d8152029493888ab10fe3cb471b52758f9a3982616c421185949ce16f84569c8702a40528e430de949c634686a49c871b0c721526f866e02fc751526d850e1142935c35d04720d5a934c7830e31499e3cb88509b2f1e346cb5265996a498e3378850a4c337cc229525f92e22c0a92ecea70cf2496e4fc9259996a394292bc5a309621fd48958716a4ab2bec4b88af2a4a719e46cc525186c63a2a927c30d219549364c7924b927e30b2924c0a7014607fc1028acb073a1d3c12644f18a2a13c428b52479106222c922cb0312e22bea65bc433071601b4921815302b20f1423f8847057632dc199524387160cd2920c3cd16b148fe17c881a9b2307646c88a30a47b1dec3b7523b96b23a345bf523991621142012c02506b148de0b08d83246b007c072522d866e0ccc0af922ca4670ccc918c3f307ea01ca917c33706661cac396815f0ad248b61508072a2db0aac8b6522b90a221543c983d71b4548a61cd804ca44f15ac0b18072a027173c80941518cc221240bc815102653e4e32b864f02de05047c9522590d2488e2f987270671488673f893521e61c6a90fc5b70de5371e3cb8dc6a43b221c17b8480a41f0f4c1f1843112aa368a8f2c88105f2208a8f1c86f19c2296c1568c02a3b716dc44586fc8e3f00b4015871ea3b3290456288c0a36f01844f9879aa33f1c548795197905e30f46d950c5958e006400d8017135d426e1828361068d425e0af80e2a01f403c5bb4ac385ba248a008c011158541c600891969ad700446b5449d8022127265dc01119753dae008919e9ecb00448624c2180223082791c01120e13b960088f6a811f0044047408d80220232020c011008102460088090808700440214edf80223d92022c01100893abe0088eae81ef004407b4ead80223ab2758c0111e453a8e0088ea29b0f00446c34d078022341a64fc011193d31460088c5080e7004403947ad80221eb2749c569099d356630e89b498371adc4364a7b8ab614e2537c29905fd29ae0aa813294bf1c1c47e4a57852209ba4d9c40108c626ca525c1590909291e0ae81ac948707dc19949b382b20cd22fec367060a3ac441741138ae63562056c33506720e6c0fb4069896612b460d403198b6283401840338406426c39c4031839e) (q (ReplayFast.packedGroup 6 0x4f1e7818be8a78b2eac9e1cbc90c3e2c829e0c4dd174d4efe5f88bc917da37645ef4fc78dfe3f1a9decf0317d94eee5e386b117b94ee63588bd6a76f1b343628bf4a76b19e45eb460f8c1e2f6a9d9cbb51bc62eda9d8cbef0c4a2f6a9d7cb5d16d62da47538b64a75b0de49d5c30518314ea618291d4a74f2e249d2c62d161946a6344921f0b6e222c897905da5d61bd27d4cfa91bfe10b482e499da35226729d1c77b0e02436a9d0c06f00e2104a9cfc1d906ea08b29cecd731c854e6e0f8839706754e663be87cb0e0e1cdc3b888c713b94e5e10187dd8fba1ce27f5c88b1fd54e562b085670df94a7e383929ea7270bb49c8c439090d4e3e0848604a71b1d148bc538b862a37fa9c4c77d0edd3e8608e8fa0a70f1df48d1515d9b721dec8ae5385929e0eea9c1c3d314494e062f88ab301c54dfe37285eca6fb4bc42f7935901c5402e316900aa6f70f742295379874a0d629bbc0ff08760d729bac6fd0d9216ea9b9c5bb0df94dc615f881ea6df0bcc139536d8876347c1c5843925460d629b5c90311794da607b881ca47348e4517536785be3b1a9b2c15b03554d8e00d801700322822878c5290b2e15842524cb3879a43c46598962a6c30e3494e535fa6be058497880e4a6bf4d64072935d80e64d6e26585eca6b301bc0ac9354a6af1044037815b02c64d562dd86f4a6a70a5c17e5351a5e217ba9a7c1eb066d4d3619b8335150e1db49a0534b83e648b439753498fd20bbc40e5347857a0bf28efc7e123bd4d16417837f16314d0e40a880b05454d061ff83fd00e54cfe210873310dd44b61ee89651452479c2298c0b1b3a0a1c8f18147225947ce1ee89651452114c6ce818f23e54cf61ca804ca6771d4c99cc39510714cde1c6922c86db4cdc586836d16114cde1c2837316b54cd658d8385172505fe37e817f0de54cce1088042a6630a4c139532f87322f044b88c9b17914cb634d8eb0a65732d4661532983c60cca82ad0551461403e5b0900f165d4a360f5872ea0a7284c65a916f251a414c3eac7d518fd414e21590d320a62314915528da2de284c65a90d310e2338435d88c518064a3491553278cea248a992c04d0a1d4c8e1358018a64308443ae531f8dea204e40986f6a63b408c5e1531b8b5e1bd21fdc3ef07da01ca1fcc3fb07f201ca98cc51f12454c5e1d18332a62b1c046db8783189149b62198354a44f0a3493651fb851247ea031c063244d48a60319228a45b018c916523380c648ca917c063245d00460318010a0e3018c8384d6b80c635aa24ec063093932ee0318cba9ed7018c7b54f6580c63d92610c06318413b960318ee48033018c00c401780c6005a00dc06300353abe0318eae81ef018c07b4ead80c63ab2758c0631d61361e0318d869a0f018c6834c9f80c6327a628c06318a10136031804c809f018c0274c4580c63112039c06300e51eb603187aca6270a348f053118b8a171c603530f83b6316c1468320a61b018c34a869100e5046645e8119119149a63809268a6170a740fd530986ee331a983c29f0671442e031801b221536663c18d98a2f3018c0f891790e5a15a4916530586da20ba981c42117294c0662f8c151b764bfe413834aa5fb08145b252fb8dee1bec2b185baa5f3221467f523180c648c297bc29d02c6104290ac80124294bd630392f3817e0402978c0630d2e1a6c039499980c6006400b801b133109be162826e940b018c26490dd0e521cb4559856b053e01ca465c39d1409046e2c584a30a710336611889b019a046c46552ef803e040a955c18125554bb637b880f0de94bae0ac81aaa5d31df45a852e782b21bd2972c6c925c713a430252e196a62d3c4b88b56a5bf0dcc59f52b983164ae296ec3cd23fd4b6e1ef82dd08a1471e32a864f02e2471a96cc75110454b5e031881b10320bdc2da8ead193e21a207dc0fb011937ae37f8dea869f109c186834ea5ab16ec37952d3834e1bda968c02716814b3e03186eb03523ac440f52cd8426362a05cc0b902454b2e26b8ddaa59312c473252c7884e21da962c5911a3d4b0e4448b4ca5831afc43881730c014afe26e92bd8fb2399295dc7d916a14ae63628acea56f018c3a685b714a61bcc1ce804d2336145424f8d80a56b2d041868b3e9b830d846e052b3a3422142635cb8116fa2c9c6358b58a5632df40ec8b2695772aec59252af86c20dd459252ad97021e345be52ab818604ca954cb43167e2c1c5a0836b082e43c2953c78d169e36745c852a596ea035458552a380c6005c24e52a18dfe1c5a24dc49b176219bc5e5529fa196389a94ec21306a94a6e03180190036005c4f75299894e144a94bc2cb1e45483e07f86069e47018c791515f87ba483a1d6c319075906fe10f81be9bc31dec8af40078632001a616c36b18591fb63c38de08fd71fac04b87eca41f0f9490743ad843e0eb26ccc6ff1b3101a60158068a33300f48cc419d863206727fac03b1fe93a261b08e88a3870df48e1523d8e0248f2906c3752419376e3838dda822702840894e2d807a38b28e8c39123a143be24790ee9a670a0469950a58586429252bc1c514ad392e0618e4a93ff018c00c8017003627fa90cc0c32431347e0318d1e9e470064791529583ea1cba949ca2910a9497e2138f7c9d4700740f58ea29abf44147df4c7381920c92051d16d01452bbe00e80e295c7) (ReplayFast.packedGroup 6 0x25c08492f30c111866a38846120fe4edc21c8619290651fc55154838d9a520600d80171dbd186630c947f910e31e230cd07f082a51fc2f793ef0cc23a142508eb30122037c30c547f887251f63038605254651ee07e84eb008951e6679946ca8ef1d64a3ac395106d51ce8888b84a8e341fc2228df128d951be9f7912e9fcb2e947f28bd8a0ff025483f546d88c2025c049946b9d0a51a633093ef0bdd519e0618102a8cb1f645f6546397462f0430f8b18a8c32dfc5be8b83232e2e02a17c5090ac216e2230c84908c107e60fc82a28047005c0114a938c462efa4f7c99d13dd26e600d80171372378c011465f840a29fa249c6130c522e72230c49328a6512c20793b7285e060c32f94571526165c230874d0fd5118632f818327de11843f5534d8c4a2dea549c01b002e2a4c26944618c0a111422484150ea200d42308597100e1bcc30c838b2699118695187f108c20d62a17c40f285d18663a88618a8bb220440f541788ca51829f7c0c1282d38d618685c123a9124e20a88411c6a517424993eea8c3118c37e449399e6514ca25860510e24f6c2499425a77e25c49e553ef8882512c164884128a6103c20a93ef0ea633cca124c2597ce2fb46128bf0a8bf3a6442954258cc21814a1286f30dea20c40a880c306b1509644993bf1a2e50929f7c093081e10549f7545d9c6a210416682bf28a64edc3a6874f103e13544438885106201c4a2681f70666505601393d996ea2dec3138b0a9c6b512ca298e35282a4f62a2dc97117dd505620a8cf328294f66420841519e6223c30293d89c6b0b3415f809328a6105471a945b285a33cca25840f0cc2515c3a886050c31516e2538841081e51643a893efa8ae4fbaa2cd3dd1f0a20bc5098d091a1e21bc7d793eb170a2d5c5cc8a311679515e26884d5003e2a4a71acdf11c69514e284856109a938d671a844128a6024c207866128aa1d441cb84d1066a007ca0b5455857e0b34a25875b0a121814a168bf4a8a70afc166934108be158440f4e3585920b3442082bf0126103c9db84150872514c0378071289a4fbc09992ab0182269c71a54539082103c26984d5003e142440f889119e651460a886f4a89f49bc1ac544d80de01c4208544b8a0a127c26853b790924edaa24cb9107ba2d3a9eac1e705454ede9db907f27aa0062a08c3cd2821511e5d49445978e187c58f507f8316060c83f53d5908a4f52a10c893106d4f569ea8093003a4edc7428df12841510e5e0862116315086a108660a8832eac5ef943f8c622c82a1dce9928762f9a9eac84927a950f613481c8a8772fb43bd8bf0a8732f1c30a8b1ea8630db4417542b976a2d7c5c48bb70f9a3592a14d3dd1f8e50ac38d89cf185e317c50c8871286250a42fd8ddb176950c65978aff17154f569db94310e4a4f544228e84a86f21c443787cf279550d65ba862d161550ce0df8b54a8630084269840f283e01bc00e8133285f37c4330542d9116207a6f8c6ad1be150ae5d98bc12853184c9ee53d5a7aa507e0c581830cc14f5600c8d1f058a07229dbc849276e4f5428284c9098a211404a80970892111420a941ea843505c2f753e1800e2e145938b7d27c22dfaa0fc095108217bca0e941f0d9a1b14a1086190e9a509aa0fc5ef283a21043029421283e1d344619427a6de5096013942396fa25c45c0541fa83e1d5aa10c01d04220e440818358a83f1d4430c888b243d18669ee802716ee18645bd541da80603840f38072a82f054c09953d5812a212404b8449088a4edc9ea87250996500ca0b86cd0d8a2feca0cc7410e925072a0bc845012a025c2248445003a505ca0c93210e92230ca0ec02716ee2dec7898b80a8372d245a68f1316a54c860279320a833025c04a84450e822fec2d7888b0df20544233858f103d4dbe0138b8497f72fec5d48bc70c2e2f72990c75d26420e440e4936f0489505e8a4866127c7162c30253d5812a212404b84450042007420a84a7099e01bc2ad85610266198442288410d5a1b34362859527c64f542308887106d36ce5f38db317e14fc61838a349b6736cc5f653b79092025c04a802127e21c949db852b0b16160c2c68677088a50563028bf508d71bcc23586f4a8274bac19c541185be1f2c3be8ec6a81f1c1c39c540d976e17045e253fd8e0e2ed29fac70719914bf697e8b32a76f4fc43928849012e02540108449088a4edc3a0867707264ff436686c510821d1c3a493f50666502e013940996e6501e5bb94058c3e2c2a9f6cf0317694ede42493ed276e4ff2a01d34128030e2c19953ff96ee17045ba53f78042133499093f6a7fb0254010801d108a19843f5813300de133428285090b2d4fee010801d0cc204cc03784cd27f3141430253f7839201c413953ed90924fc40108743099a025400e93eca7eb3a8c9d053f3899a142437a8bf4a0d341a45ef53f190920254010801d082a134c207806f02664fbe6798660a76b4ed45d953ed80de04cc9db8660a7d73f1c9f253e997c22f045d193e789ba376a9f2c71b1eae2d440ec8b36a7c72fec9ee446188ca118440f53e18f06470a9efd02317d94f768118beaa7b73ebc43753d98de62fd29ebc2fb1122207a9ead3d327934f245f853d399ea4f4674c8be917c62f149e092bca79f2f243588bdea79b25c49dcd3b917814f2e5e286b117b54f265e48f1317bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159c6c186770a0a14243a58743159e1a346144acf8ace2b3c22092b902c21aac30294291c6a516e9a08332a853118c23286faa5734ae42204acf8ace2b3c0b086ab2852500c0745429911e1bec0be92ea959f18143f58bf50d1e50a421c843b159d51565ba819d168d50e6316861316252b3e32d91ed0b2e26640ce8acea853223c37d817d0355505e18691d4a77f50e45dc4035908a00d20c1c18703060314046537187a60f345a1513d970a2dbc5f9913d16793eee5be8cc3172100d601a865902a93bfe9a0833a9bf7111444882c5859a4dc201ac155058a1a4c2f586890ace198c20a84a71f7600d43a687531bf62bdc1cc934106692bde22088931a2d00d67dd8af702aa159c8b582c50c0a1a4c98686890cc6105425384cf004200d477f4459872a1d6201ac2770e9e00d49df82f7110e20dc688845903f14efe20a84450882061c6348dfb804e2dfc5be8b850f0637ea7ddc2c502aa159c8b586050d122a8a57bc1550ace45ac16286050d264c343448663082a129c04b8093059a0afca178fbb003e008425d8bfb15ee3bfc4438ec095ef110457b8759112651d257bc74f103e20c457b4fbb82aa0b14344856722d618142678aa30e9a5232224c0970891365e1cd87589ab350ec4288d591452258c73f871716fa2d9c5c88be3248a2cd25fbd43b1b2e2fdc38b8c2f145621447dd8bde9ab350ec6ac4d9797ca2fcc6cb8bee858b21041624fed85ee5172162cdf105893bfea1493be858b129c0aa8567081e512ca298d8109aa198c30282c51dfe1d343a987eb1fda165c5f38bed277e2fc459e801b1bc205f45cc88890df53bfe3028663282e3bfaa14d43b1bf5505e20a93dd1bf64f6c3c193b7976a48c63098bc2858b05542b384d5094e198c7e382c50e9a1d4c7f68be717da2fc46128b3d139e378462f8b99087252927f6d43b082a37ee7e38dfa858b512c30282c51dff2eec5e4861317e50b160aa8fc7094e198c20a82c5287637ee4288a291cfe1c5c9ed42c582aa159c166944b057e0b1426a8605094e514c20a8751103e51549ee8663285222440e5868f00e60a8c6fd8a291cfe33c441789b910de0e0c7d78f57166d35666848cb510a230920aac84502a9282691883388da72f94a2d8bf288d72d9c1b98b1882ab21240aa446185be1f2c3be8fec8593356450441559082055416484610e4a4edc23584c30992132c77f874128d6112404b808f1d0a16ec276946929061b4c4449417106d520e2f780bf0c1151ae21c948911865064a41947c9dff10546798efea7072e0c5f58bf317de4e0c5aa4eff88c2055423593b7059251ac20a8cf308721324164947d1dfd51ae224809728d552261c5801106653bfea448bfa88d7055423087251dfe11ac3a087490e8e522ca5394710d8638d2a53c3990666117c68854a597da2dbc7468b3ca9170b24224809702123a1433093ef257347b43028e35a57238d45a452b998aa06745bf93ff16b22c9c8ea8b809c6b2d4c5a08b3f16a22d1c71a8b2288d711840aa8eff1be20b2422480971d0a1c9420a866127de47b495c846b29161d2c9c7548ba7f21d7295cce850cc2045c3a28a35a7ba3e0c5098a19129630cc43792bb18aa41fc51a93dea0ff48ec5934eff82aa10e416484610e4a4edc77f87410e921d1c2ad948b20fe528495c9418a9430e4c571507f88721b0c366929b26da41faa45c3930e8e1c9433093ef066e528446194189dff055421c82c9276e105477f948b27ba2fd4362801b002e4d8c3098a06a5731b1495c819d133150ce5c1943316753bfe0aa84390592118420a94a5294e11ae235874b27ba124e2498eff173511ae3ae8bf50a1211aaa53c74317f6222c37985610b5e006c26654a5859205549db843927f25286a3d94a08ab7156c25084cca8f7181ca3d8604a9471f3c5c054a1a5460424306549f97b62f645b2865f166552769a08338a9372e0c5aa8307077552665c2819d16ad525e5bb819d169152565dd9493979252463088baaa91f2e94a43c611178505566f88154a8f31ab42498b75283f3e245c441558592111404b8e850cc221049f785ef02a94fce5d68b9b0c3e2c429bccb770c422c2a5fecb8b170e3d045ca42c9812a3a14a0f41558882118439293b7082a111404b82c91d0a198408b93ef02aa007c061812f06b22ff49bc867718d2506441885610de54de61af872526aa0ce4a2681ab27e54d569ee882f142633c44a5886f13724aec7008a51152a2b548968b849c030c1c7004bfd8c1a14142764155888a025c742866127de1c9404781510266127c25e84c102aa0ce43028bfd0e824d54a0c4bfd888a025c20a93dd26f2223c2dd86f917f94de622282c908821d14a339378a8e34dbc83fd07f033a2dd45bf8b73170249745bd507f96a62d145a68b5124ba2d1a63ecc7d14a126e68118b9288c32124230461989762fea230c46120fe4edc20a94710c3226e4a3c8448937341fc21c94870d5a523c36289b8a91f521c83f948b291b1054a1b52b1a5622d02a45c4392905521ea439489a0fe51a4742858308d5521e21c907f082a51f4a1b548596fe2ddc5bd8dd917014afe3c192bea8df1f6443b4619882a33cc23094710c32222c83f921f1d6651bc330546d87162a1a30cc46120fe4edc30c844928da41fc22480970da617bca4285050976182405f808ea90b) (ReplayFast.packedGroup 6 0x4ce4208132aa330c345b654f3861a263aa5bc0bf0081521620b8b889eb721c47ad842716fe378c5c0546787462a1a099c84502654a6e5a48621160d3c8e1b3837f16112fde5be8c0f16cd26763e78b6b1caa2e0233dc017253600644ce45198f1a459a107c20f1e45142e5ff9166841f084ca33835c826719ec01a84a72a3204cc331856729a245ac7e394c11dda2fda099c133041e1d542f7948527623f1c26285090a1650ec25394e129de1bd428c8e85111e06a423d847708fa025c039952301c65304a6b801d043a09140e594b713d61dbc43794f316fd548e0f68332a9cf1b0c3025485a4d64ccc05f888f29de1b0c7a6449d911e539c37c420f82661d5428285ef290a181430486cf0d9a543405f849d041e548c979552584be0722a91c6ad1b16540aa42d437290a109c20d93b32666536ca90cb6712e22daa999d26b1b1602fc99953b3a99e2e64614c971172909ce13981c882671344269806f289630a409993b18d5a4746a60886c82671fac7e3944b081e514ca1d84a729de1bd430285970cc2514444781a708f611dc09992ab0182474419a92b529ae4ec45f38bc91776170486d53b1a8722ecc4b88bb6985330a435693b319ea4ec2a8fd26b071a0d5411a8211008602fc4cd551d97ae25c45ed551b96be18945b24471866e0ce4a26847108de1bf2a8cc7570cf7211433d551796e210845ac55158d8e53baa89c1a723b5544607080df268201cc9ea808c987b009c5c18b7d164e4ac45a0837d1879543e1e983beaa1b182405f8ede9833109c60c550b971637545c74c3d905e30f46435509a7de0ce295acc55256953e65e18bd929ba348a85dc35706aa010410a92a28cf7210433d4807884e2d7a33dc035094e201c356867b29f214243a890bb29e1541e7818beaa177534436386c50d5a540c44591db217611e41789505a5460d5aa81c8711e065372a7cc8070cf61b0c3568035094e133c03894f917f15406a6d887497f3535ca7d8bf906e653fe589861d161d53f65c18e5516d953ee438882f29b6284c68494d4a9f31b0c36286c70eb61ab493592a305de084c7a6801d04ea53de70882ce9e47005c24e8f2306b953d636686cf0c122abc95191431dbd19ee40386ad006a129c7a485050ea219eca7854f3884e2da2a78d4d729e24f867b9882e8cf71964356867b098a17bc55186cd0d9e182407e849d0082450c10a835f27c22e0ca6f941d004d4f867e384a727c22afc4178a131a121c6c43681cb25760724070825f00e519ee25384d315461ab436686cf0c1203f424e8041228619ec1af806f1f8e4f844178abf1426342438d886d03964aeca54838b289953c65098d0929d6535443854e996e618bc5bd54db970a109c5b754d5a99a109ca6a4807900e159ca68916b0c0a2a8a403c80729b6222ca7494ef8a121bcaa6dd4db27f22a8aa6dceb329b6133aa75cb8517da380c5b754db8cc201bc955860717f55356a6a8b7ca99b53345b354d59eae2dfaa66cb691ee23d4aa2cd41d01be010240ad3f917e9201e01a94db29a2129ca6a94eb0a0a14243a886f50de644f4a6f8807102a53b48d494591f0a3d7ca6e94cf299a2d02a76c4d3081e01c433081510b2e05e400e8017043209d416754eba9a253a675984cf09a21584a70c6610dea05e4a3454d5894e535428487510dea3f1ca6f94e9235251647c294dd105e284c68494cf0e363d5ca7092b0a99f2df420d8b90a35317bc06f8151299e46a2a74c4d3081e01bc33094e782f206aaa6aceb3099e198403794d4a9cb1984955926aa9b7536c55154e3970a538620d8b98a9bf2e0c5cb841b27b953765bf841b1725536e9fc8eb3099e01bc2b394d98cc24aac30354d797062db421393dca9ab4aac935875aa9a707645ab4133802e04caa68c6891b0144f65c28bf3167a2dbc5cc8371082e44f2a67c0951d0953369f58783185e2864515882f22ce2e0aa65c62517b153267dd88551b3e3a82a63d2a9169900d64248034a98b2e9c5e294c38c3e2c72a60c7cf0fb22fa2a5fc399066952f63628596a9771d043a684cea9731c5c6178d09145627e43fb8bf11b3e2fa2a5bce7f19e21c6c4178b6706ce2d3aa5acb3727562da2a59cb690efa2daaa58c77d0f96468a01ac845006952bea2a94330c26525aa56cdd516ed52365c18e4116a905561b88c18806b055432c8034a91718c45884e91804e3a427a5c68f00e52b3e3618af70d5500d601a872502aa2b3c00f849f097a130c7a5948b0e9252343029455292e18445b9819d1689523657b948d08824f7e1c78ae2a63b4c7442a93dea63b28a44d194ad0bd2170498e54ada0462ed2a55cb531ca22d42a54c0e506713d2e5678035098612f420a87411e95529e59f92bb181d523607291eca91710547a5d3dd1bf7408c8ba4af782c2058c19c4acf806a1c940aa85670cc62b3c34484c90bd61a4c6fd8f4b15ee110422491ed09da1814a0c4af789921c9457b945d8e92009c5bf8b8516f62e045b9945d1ca12bdea448af69e971a247a54449812a11226fdc155159e17ac01a86890e4a10543a28741291637ec8f684409bf71054344948b0ace52246fd548b804e408c5bf4dfb8d121a4c2648dfb28eb18145fd4dfb89da02542c28dfaa8d72fac5f98bdd17522fbc9c1945d9d863a9a9cdcb7701e22c2a95cd34127352b3e01a872502aa)) (q (ReplayFast.packedGroup 6 0x5faa50c06f0e8e156c6c187490e821c94aa98399066e528407280c108fa1982aa9c06f289a52a419c833301820e3c33095518d5a3d52aa6cbdf1792186c5904c6b98d62d02aa5cba129ff2efc30f8b16a597185c798c63116253b865a28c959692187c5834c258c3e2c32567c6ff03b232545184a939f8e50ec0998a930cf22cf45cc8bed184a0b7c3e58d0913f21fda549cbdf17ae2ccc5c78f31079a0b7c77049fd93fa2e745498bac82672fc433c8bda826321040988133159e1d0ca7f52b9a5961812567c1310ace04cc567954b1b0617ac344875d17de1f3c5c18e61172e4ae4422946aaa972fbc3e78b830e4a1d2ca198e61172e500c6078b6c959f04c40998acf29ff360c76bc6891e912b3e2b387250a0a13243a58ed7159e181435686c3004e33d45c04acf959e4fe274ec2051d3953a642a9479a6e254cc5a0535590aa2144750877d1702330c5ca41c183822cba098c841026111c65b9861d16ed0b26847886c82f3184c5bb41318266211409881790e8611c4164954b1ffe535a266c0f11f9d0b26238813302f21d143a188450592535c2ad84cd00de3e0435694d89f033c0c60ccb7f166e30645b442c9826605e43a18bfb108a04cc0bc874508e21d0c70d84cd0ac2156c09882c92a9a386c7c18a19186641fc7c094791ebe198408b93549c372e0c5f58b3b17722db45e3830d1d1a1c1c2e090ca859304cc0bc874308e213342b081311c36222c37986ad0d8a0b2270dc4cd0ab61c94a268e1a9387009ca748b8288e3211409981790e861d1423880350e4a04c4aa589c2a9bf2dec8128b8ea03f2dfc5f68bd917262cdc87d8b1a938713344e186ad0d861b34276901f27f7009c7818b7ea03f01bc571838b289a182407e94a893871334037855b27f61984955860d06ba13b404b821688e304cc0bc884508e21c943a187450996407ca6f950492b71f643838ddb1b9a21b401e82b50af605dc45f89c312b61b042188cd316560eb45a254df8e863ffa80fd40329be3ffea7f8fff203d553e5b9841b170d11ee0a3845688e304cc0bc874317f604cc0bc8743099a15842ad874502622114392803508e211ecaa6c88b0de61ab436282c92a0b2e0c9eecb3b27ba0eb45aa42c985920bc4708942c8593006400b82c888f71334037855b29be3e144178a19186611ec9fbc6ad2a0529de3ec94dc88f7198408b92ab26aa53743ec870714ee1ce2238c47127de1984362820f07165414178942d252e3da4a5b835a841f51e4a6f4179826221140998179041e11ec9fb954ba7c63d22aa4c6090c0e164427653e38d8651a49f18e84a7ef11ec10784cd00de11f49fb553f8d865362a72ca2516d54fde2ad94d89cdf1df43fb4e1b9eaa1ab4a84866088f7083c39293f72a7e132ca728bfb0bde11ec23ec6ad1eb511ee7378e1b28d23a142c180970dea06a423d847d01c6013c122801d043939be9a08e6eaa7f3b5ca6b54e5841e1d72a09c0c706714fde10793f709962feca60888f1a1a386e3798e1b28d14fdea60888f099a2fd42b093219a1a1bca24ec6c327f1083e10784c9277d05e6098884502661c9401a8179041e1d7424e93f707222abc017914326414fde4478f49225e1b0c448d2eb0ded12763ae855b099a158424e8391155e00bc8a193f6893b01bc7a486c3093a1982107d3b127f105e60988845006a05e44489413041e4ccc2f754af9b9a2dfa107d4c1111e083c5fd86c528d2160ca9f420f9d0a083c6868660a827156c266806f298221b435694e4a7af2e040ce8b52a5d32dfc0ce8b50946b1ab4330489182f21d72061c0c30081204e9748b5282f304c409987250a1213243a584c702f2500ca57421b804e2dea0bcc88f17ea1bf4a57941302b605fa098c84502660254742934d02f21d0c2768ca52a92024c09981790e8a211404a8e85269a1d0c2768ca50e4a204c3f881310cc21b1ca1793d71122207c14c9317281504c6049821b022e04c404681c926624c5c51a94d71ebe3e144178c8f20fd55265fd86c72a73222c969481381261d1404a8e85269a00d41ae8217003a1d0c5fd86c702a2204c3639450949f2e145bd867916e905e642280951d0a4d34099803502f2132c26485bb09da3294a9c8a4f17f554de5bf8b732a6e2e02a9cc88f1b0a2fea9a6c189269954562108b7082f3025474281790e9613b426685612a72293ca8a5539911e3614a8acbf50d9e18349a6c1810cc105e60bc875c9b0b1b1caa4866082f34d3404a8e8501261c9428484c704365454527888d2a7205e43678bf4851f267443641798cc23614098817900e60234242828f03914d360498725269a1d2c9fb808d01f249aa9a6d54b0eba1c9428484c7149e500c9a6554b8eba545644785052a2a2fd43678604aa17542c73094ada95a2deaaa2c19d2a8955260bc86f8aa8f0f4caa2cc0f167d550e17482a298330c341b88c18805f0104021802eaa8327fc7c48998aa7f17bc97586fcaa7b0e34199553b80761cf2a9cc4c90e96131c9a0934da8aa009c9a69432949f1b1c52755379e822ddaa9ac3b902de0492a61d1d5160950e6a618ba6850f1ff414387f4a77f4efc76bd4391dad096e1df83bb0562096aa99c3dd16e154c626e8dbaaa5f2ddc5b08b8b082e403aa96c5090de954aea078bec9497057c5255529a6d60772a93cb95082e2daaa42d48516bd) (ReplayFast.packedGroup 6 0x129c3ad92cd17f1083e35680350e4a12f426184c10e8a083ca8195071f02500c9fd420f8d86083ca7c86c700361b0c00f82f122ea1baca168103252e0d747ff8e1aa2eb1b1c35695812682541443687d922e948163569581240a53ec3a88c3d071653c2ac0c88b0d8a1214178801aa9f71d6c17c847f06be0e44a7d94fca4af1c043e69256aaff2d1c0ec8b2caafb0af4151557b97d6378c5f7557990e255a46f188b8aa870984aa1557796da10845cb557597762eb495f8b9aaae718943148ba0aae32e8c3118bd6aadf1e0c797556d8c522d72ab5c5870b2a207aab4cb931aaa2da2ab3cbc117c63c4c5eb555d97862f647898be8aab72f0c30a8b1aaab30bec40f55558fb22cdaa8fcbeb17e6374c5f25511976a54063168b1aa9f31b343628bfaa9eb2da42108b92a9db09940e44c498efa312451254d3a9a62cf2386ca13143232d44638e690e1922e69818b6a8ee7222c379470d944a39443be814d0fee1dc43b982850e1a22e2099c133176d53664638770a9a30f74512527397d22e4c9398b36a9072124207545d96ce2e4421093daa87b2e443c18b92a8431f2c6f653e3996a517a6e9cdd31ead4f4e00c82151ea14f364558922a7932e2c5e18dad16c14cce5c48bb5265f36b45af505d9766184c5e04f5d8f964d9a7a8d43d003135663148baa881f210420744d3a99e4f6a268d34d0205103e2688131081e13bc01a84d30e9a1d3ca5d8eb300de159c6ac85ef1ea2221c63c955928153d462f78f5129b21b34276948301c53d467a88d57804e2dec5b88b591aae2dda7a8c0e32282007405f866106ba085c77fc0971ea135663a694bb1afe159c0378eb30bde037c6ac94d90d9e1b34276860902020e3ca7a4d59908a2a4ea8587d929f1134e2688131081e13bc01a84a715263acc26785671ab2134c3ac85ef108a4cccaac8a35a7924f449e693d289a7224c3ac85ef106e0e54aac9141146a134a6acceb3099e01bc2b38759094e0e6ca1087590bde2114a8f955b27924f449978f5b0d6225c45eb4a9389a213bc0988753284e2a4c20784c502621d4c277839926822a2c6ac85eb261a0cec0f389ee9ab32a4c20784c5268204c41cc84d1006a17bc070807306660a4414b847f2a2206b2549c1310ea613442778a93284d31ae5f88b991cea2dba549c4d10262224c68b88452982542c7aa86ad27f1156e0ce8b4e89a304c427794d1094e13443a794bb110a01bc2b086f30dfa1ab4422883706be05fc1cc88c308f250b43e4950110ee53544e789d918be24ec83f842715751346098840f09de534425384d11d66133c3ac856129c2557435684d311123b12269c84510e2533ca71897127a1134609884ef0ea6156c26984d0949f52dc012455b826246b4268c40f225e13bca688509108a530482e8d0d29c1103e277813109a21d343a9855b284e156c09884ef09a21d4c3a6840f09a7230c7d8956118d5103e2ad813109de13443a9874d09a601bc20794531b0200d442293e32aa62114aaa455b826213bc26887530e9a134c01a855b094e150c0388a931ab22114a1d8fc729d6530477f945f10a2293c9da814d07aa1c5c4e78c5f181e3d74437949f149a2b4454886b31f7d512e5b3942b884e4f6a77fca291cfe383ca668c0f20fd35661cc904d1b4a2b8a549c8931a2e21147e394eb285635645498a4e8ab704c427784d10ea61d34a259453006a46b4269855b00e20c0c42287eb08fa3604a7686f48ab701c41c7904d235a3694a26833289df210409887410e4a156c26584ef0bd63bfca2e55659c7639427d8cb851f622fc2ab1cb7316f618c45855561833a2d4c8228b3eaabf1f3c39e545d8d121d043318747108a517277fd55f07323bfaaafc6891126345ca5ec84528e7530432e867796e235945ac465da9823af2277c55b02621d1c01a867709de21142f79473297a1974aacd1412ab21982aaec6c329c152f62f78741283222248a093b12943198437985831d0951ce3a388c3072650641ab8aaf0cba03fc8a086610d9a42eaa2dcb23134a2cfa277c67702621d243a0884509de4f8ea759451033a4dc45a98f9b96462d0c7cd8b3e89df04c43a087490ab619dc3a38845006a17bc8a084ef27c6197433086ad28e6009ca28cb2717022d045b894b116fd1976892865d0c094f8e68580ff27c513be3a087eb0e8e506427785ef09961d1c3a0914120ba555c33094bd0d8e4bac37e883106ae02fc85d505d9d0a197404a858320b919de2ad84cb02621c9433b839928b519de2ad81310e8e1d0439280350cee528442287470bde0384a28955ba9b2556636786cd25e613b430454518e821d1c265955728a2279aaabc5bb012a161ca3454518bde038406f87410e8e1d24392945102fe1ab4418940906660f1c9e38f032a7f2e4c5b48f9b166d528609887410e8e156c89288451d0a02542c685830c0a17bc07081ab0dea279ea60950a8cef33141c7833701be211468b88930cee4d349f181028cef211432e91251d0a18144f3455b82621d1c3a487410e4a00d433b8d830ab601bc0388561108a52849d095572ab251c4a9f87490e8238d2aacc7490e820e4c1aa8357268e4aac23f84810cc222247b655578e8e1d243a095572ab238d2aabc7410e8e1d24aab9559a9b21b0ca3855578e821d24a0c95532aab0d5c95586610d5a3c0c97455539062))) (q (q (ReplayFast.packedGroup 6 0x564e31a8b0aa22b080c88a55918d7e21daac7c195124556361ea83d70756419c7df558b8a8601ca80cc98513bd3066a6b89c7a7c218ec50c8c3320fe406460c8e8d0fb21c1c6ed902315222b445ae8ceb10da4e5c26d842b119e271c31786c0ab131c8401a5019966e380c592495b970a2fb459e8b5726de53ac3ec837d0dae0cf44ad882e9f4718ec7c1833d1f462b345a08b5125762c8c01386d72032256e50c8c3312b53e8e7d18fc1105d3e8e7c1833d0c76284c50c8cb51a1e252c6199589004e39048b386d70aae3e8c5648b370fb2256e730895a9f470f4c18383ad20960df4811886f10e2338463d89db15ea2ad47d15589943230cc5b98b7f0fb2376c4368ceb09ae1ab4ac3c60516ed3e0e7c18a19186641fcac38b51167e3a34591558798321f648118c0f075a2c92ac2ca191cd2284c65a8853167a2e645f882df0f9e1fdaac1c87110da1f3c45c5581a98221baabdc6ad2af53a9e7348ea6aaeb231c3b7556f8e0e1f2c728886d256628a451585c50b8e383c7348dcd24e221bc2178c06aa3f2e6c33c8ba0a9f70bc416754b59f0a3c0ca7a94b4a97308147468305186a4722a5ad4b516a152a698685f2a8a72fb47138bf0a7674c342f653ad996a289223bc6f308ee1bd2885c01722154eae98689f71e971a2c7a54a43886a290a837c3e320dd4d560f98a0885cb231449282e4a63b00d471ac6890bd923460e68309040223426c2cb3317b23a345b24af79f0a4034678844c92b7256c8114a35874a0d52226c9b910de4aec8118af5156a29c48968bec841f2cf45f98b9916de4eb45ab413186e24eaa033cddb17d500d6420820f0262019c2b3803509aa28d49fc875328a6129c42488450cc611348e88d85118646b471a444da8763f1ca60886f29c6533c9d994dd297211346e94a35806a04c40338567041e13549fc93be8d57547c277cb9707ba2d5201ac8412ade1d2403385670262514c42484ef097a127c010801f0e4a083c01a84a70c0a211457b86ab146a230c98e934129514c763a48e3495ef1a3c57b94fa946b198caba80730d5628d4a5483c7209a0e3c0ff8337018e4c74a6094e329ba4d54abece3b281d28d62068e35146a0d741aa8831020602540bd92fa946b28d410b5575a9d64d54a608a291c1e2ff4730907eaae72dfc5b88dad16b155be098884909de083c9df849f0c092a065408072aaaf2cbc5e18b61040a503aaa1cb831cc22e5aa96cbc32a1318445da54f98de21212a05cb2d040a2d7a30ccb511b3a2e4a207d40f0e7a13745d2413180ce1a24349820f0ace129c098861922d61814422884929f2103a098c13100ce1a2410785670e821d343a7916b0c0a21144248a931afe502a098c067041e159c098861922d61812a82cb9917da36b45b754838f062e4230cc4c3290504c6033868910921864098545785ee0fec15154538e821d3426a4e919762522c5cd4ca59d2251525fdc485106211fa535cb7316562d7474e8b86946b0b0cabe49c396aa2fcc5c183d32a3d083e32c8067806a520c00f80210942127c10788451082019c3308849138628d45fd8a6b194a4fe4a12cd8523a13296a2b934d194a1d649358f5b1b0b50949dc4a6b893e128400f8725097a53ec535934d194a27f26abcb7b24ba2dd25fdc8490cc2054437a86050a1215842dd9453012a025c392874914d6085c71a84d106b928d64e184a11092007c0a8849f094e130c25d8605097e28d4aab86f49387128401088490cc2007c24f87410e9a1d3c4e1945709aa514c049812d269a01c410b8ca503ee0d746c28bfb289a52a46ab4bfb8e821d343a7888717f536164428d849387128401088490cc2007c0a8849f0c0a12fc98f8a930e9e1d044e1914897eb37b459e406780ce2fd292bd43b24ae2fc2a7dc74928e142ae5dd90ab17bd2ff65fe8b92a9f312ec51a525797da2eac5dd8be724ae2f7aa78cba7176e188c5ed546d976e2f1430a8b1ca43b0fecaa18072a40b09840394a4385e212124e1d341073248745214067841e2114033884927ee1d3c44389c297f731e468894eb004e2dfc5b98b7b16fa55bc5ba49c38d5a20dc1cc884527f5019e4209483108a00d410788490d862214363874f0e9a1d0400f84a71386019c26a806f035646b463c8bfa80cf007c2f7815900ce06aa4e1c8850e821ab490289c297f753ac95a8bfaa40b22142f786fd102e540c5258066a2eb386c7c0c6110c2a2c3a5fdcfc717f24f944e78dff17f6170470dcb9d0c562c4a5fdd57517692fe65d18bb30c562c624e1d4530df9205643687d92ad1083ea41820f13862fe440a8bf9093e51d25fcc01f09420544a968755093e130c30293be9387520c1078bf91386205625d881493871284424849f138619845fd93ef0bde515a61ec2f9072211fa4e1c4a11092198424f801f0e4a1d144e18a6b17f74d346528bfa94d729aca844bf9a906007c250820f02a24c7a107c841041e2fd6356884523a1083e42288490d5a520c5fc8e1b2a06129c422820f0ea230f425d84b9004200d49a08bf50d9e48147c0946d02b23db27c0c6ad29e1386e5fc8f4893ef55cc4fb4bf9a9062124422820f0d5a007c01a84a70d8a1b1c00d8bf90a121d44a8186c70d861b14356888b05e2207c94b810306ba53c25fcc849108a4fdca418849108a083c01a86c50d8e006c36188450d5a) (ReplayFast.packedGroup 6 0x37346ed94d3074e108c3f691c30af638b438d878512362614246917d0a4a310a0a8c0cd201a284c6878cb51a123e147e385e702a22f845c98b51166e18649f283dd03b2198c253883b0651054631d80cd02a2403450c8c3315ee1054301cdcd03fe28d22f3c0cd201a284c6878cb51a123e142f387d90c0639849b88b91165226fc5a14603819a40345098cb51f0a342468785e715ee2124a6792b124d1179e7e38be117262d4459b8bb50c324f941ee81d90bce0ca2207c85110aa367c3c48af122be2d3a0a8d00d143230cc50988c7196a342457b8fc728ba52d47af94f5294a4f94455926910d61e0c6e68ddb1b3e36dc2468553051206bc62687710af6229c12c40cd908221244229589019a2fac5c187d902a2103c3a58b3b29ae06745aa8e61172e0e2c6fd86db27662fcc5f587d917de39845cb877d177236fc8ee860317b91b6e3ec8a291c1e430ca07460387161b0c68586051d46134607e84e70089103e42080cd108a054442495890c761d749c1957b03e21cbca6b838d2a7a266ca2693371bf60ffc031855f0cc24aac9f7843b24d5054642480cd17062114ac487450e8630649ee86db071637ec0a88f75261a56b40398ee503d600944e292ab0a5e3f14330860309a105464228841019a21245c187450e8630649ee86db07162fac5f98afd157a29e45dc815117ba19e43ec870710da21bc3598415081e277465a88c72b1a21520a8c0cd2b1221144248b830e8a1d0c60c93dd0db60e2c6fd8ba9111627dca228f4b07161b0c75186f9004a06a407e8073138a14bc0a846db908a17e65f587d91092550a066c0cd0e9656240e0859f9dae17b20e0d00b1df10336ac488411092256c422959d0b3e4f841c58dfb2766167c420884912b62114ace93e107161d7427980cd105e1b6c0e085f9276e2ed436194ca8db72cf41c38b208bf3256c4228849108256749f0859f0eba13cc066882f0db60e2c0e086ad1bc507064178845109221049f081c1070e17e47d18aa28383070459686050c0e18b44d745f9905e21244228387161617e47d1c6050c0e26be27380fd1d4626ba36dcb39070e2c72066c38b29822864619958123a21054653835501d607fca5789c7143239a48b0842902ee30cc5098cb5143a29fc39c873d156a29c45f68bb5104a209c384870b1c5a434c36d87930199271e6e68be892b7211442495890b3e1d143a189c712b527de445838b0b6a205c2d7934126da12024e3c9c7071637ec4fb4defa6da0d5a4fbd3ab0bda27dc6f786c3092537ee038934a9bdf222c9d586f70de606a42da8072881f0d540ff86ad108a373439e840f09ae18145e1495b90822124422863b1f462c044ad459f9082212442295890b3e37bc6fd81f10e5e51cca26d337289a54f26fdc84910822114a608dfb29522dc45948b9917261df43839585105e561e1c38b0cab0b53045099585118e1dc41d59580a953210442488450c76561ca608dfb1426286465a88c7186633d4ac08e6129c656945934dfbab662e026f7c59f2b121d143a18dfb0e5e1ed407b94a91bdd37ee0f993b31bdf37bc424884514ee37eaad7c7d916fd37be6f78e61171218a45c35587905e53961c18385160937be424884516fe2dc45938b73070620bc4368a190d5a30cc6ed8ceb09ae561a2cfc84110922114ac495af0e8a1d2ca6094e50b3e37bc3bc95b31cc22d0c5cc8b93170e459c5148a2b1c1e39a4848d0911bb556ce7308b949bdf1d2c3a295890e5e37bc11a83552b631054ac055af90822124422959d15ee1d0c7d194e2ab5b037c2f955ab96ea39845c44fdf97d22f647ef87f4ab4f2e046078b6aa8d71a0c3408da2a7072ea45f58bef0f9e2e0c57e8abd270651ac51486d71c1e019c7a091d110de45bc26d842b147147765e384f317de2fac3be87070f9e2bf455e8a7923a221bc8b78dd9240e4eec35f90eb119e2ee44ca85c1273227744fc900100ce1fd48cc91dd062a1a049595399996a231cac68a24a6cf0f349b34f6583e23d943975155a2aa2f122fcd58123a2569c21584290c761b5c87593b70efa568cad485fb0bf24e641d9929eab532b945528a38ab4f2f149e5861321d62eda36dca13196a434c50c8e6922c2214c42887f524e20f5c2a786db23ba26444c988c51466308aad2c7cf15aa52bc5bf82030e0e1df46ed8e510ede38b4ad184950a92261429247238e461ea491655a18e121cda9f0d4c129d6564cad093e0ab4749c42bd89fb1c1e376aad0d4c11426286465a88c71cd24744ac08c0f16d22a445268ad116d652cc3838a2524e25632ac9cb2716fe4fd45ac5547ab262dca2cfd4c10c76294454a8ad5170a2dcc5c08b7f168218742cf870d86fe2c2a2cfc77d105e21b4646886f0b46167c2cd81770e1a0ac451c54e58c765684ad194c1142632d4a759547181e53945b455a3905e569431786292b4617b43448b4d06ce2d92ad2cb4506ce2d72ad1cb4706ce2d7aad0d4c1152a2b545c28b7317022dfc5a08b590c3a1df41b38c8d10da21bc2d1859b085e10b451c559d8eba52647c1833d2b3a067401390eb28aa567e3168b06ab3b4ba49eb877d2982294456a8b2716821c1c1be882f191a21b45098a1910de32d46198177144a39449cb854f22bd566e1868154a9530384a54559987a60c1c1dc5597968a18745a4501586fa4052acac635160d)) (q (ReplayFast.packedGroup 6 0x3929ddc39703da0912005c8410015019e20a841b084e2e5c0338b6c805f0e4469f8aaf005d4ee61e4837908a14ede5bb830716914eae5bd83071699041e5ce86b11741019e64f8391020d002e03388452a0e002c3a88067108a4a1c31a938289eb13d46ed538390da1f6458d534b828e2c0a943cf031749406660c8e349abf074c12d49c3814a357a2cfc2f9072e222c9a0848080cf033400587510c76167c55e8afd17ca2ea45f986ff108a2fac3c187d9250e2d544248b831386459c25784a9145228ac70789ed00ce1dbc437857b20321492943c7d917e621245c18e61172e0e5c4ba89dd1b9a21bc60781ff082a0d545b6459f819a002c3a8859f174618d458c459f80161d448589287108a03342cf930d0bda00d42b487c68b3f03347e386ad00161d44038859f006a45ac60c8eb30ef220346178a2b10a2198c42494e128e9167e3a8859ea68b0fcca91533786fe2c6a948c95f04194a1e00587510381264e7f88da292b7222c64045f9968a142e3148b468677058419d400b908217e4405800b019a2f943ad8bf310922e0c42295070d5a142c4e293bb004e4fe44ad41939326064a57bc36315e7081457945f9908200d400580cd17ca1d6c5f988452a0e1ab428585f910922e0c4ad8af7004d256e3568beb12b64eec2f686631b3e430665a8a348a172ee40668be517e62fac3c18b3b250e2e5c4248b8321822d542858e18a18329e455e8afd17d600c45b6838b12ea01ae4ee8dcd2182408a018c7830dfe3a344ee8d09196a01ac7ab81511b3e12b43418030a50f2fac3ec8e6110922e0a93bc1a70df549ae514912d12ef108c4bb52678fc6138439b523187160d525ffc43f087a442a0c9cc030b4e064c3704ac7a24e2ffc56351fd84ce4f52867d0cf171d47768af8b7aa35318cc562515f8c662c2a867c633161942ee04e809f08a9422e2d9856ca0cf351c7df8870a0c326442d3505da682120a810c7e905e210d49678484958f1e645634fc58c0a3e8e1c584e909ce4db455790ba9f071acc35a8c03184619fc1f088549e97080c3f28e429df3155c38b4eeb8f4a3b0276bca1d1162284c65a83e125222152743ccb51a121e5c86792a09c0f00f401d873a801721140054dfd85b249da111c3e5250d002e0668fc700162f84a8882231426342460c8b1b1c6a18cc5ec4c438cfa499a60cc4a71c0e00d24d7c2911d0d25de94491fc84472cdc111882e92b71a244d7931e84470e1c58d415189661e5c38b40338aee47aa005c033019a1d6c3ec800b02a221b442086ad1592291459e8223105e0d7c4ba89dd1bb6135c2fd8605165d088e5098a191a1232d461992691eae367c6db8ddb1156408c1448553029a401a0a8cfc709e60544420837106be3c0c1118ad112b62c02111c37107061f647e384f30c7630644ee8ddb2046088c4e78c2f188e25da60cc3870c76342465a8d3d16423d5c8938d9f1b6e154c36c85e1029a444a4bbc57b0bf630641588c4320ce12542718525130a25da60cc57b007a05dc04288c912ba25e42188ed709c623ec24a83b30ee9088e1c38dcd044649a4590495b92b625d66848cb51bf90546420815091db39841d4c84315a905464179023143230cc6ed8a131a1234f465a87d9273a0804102820310da0c640a8844b183205dc2bd88c7040a080c01d8085119225744bc84311dae25d44c741518c7623b40bb857b118e32d401d8e2d1192246c4bc8ed7131e0ea40a8805f04b2418276bc57b0bfe39f624b84e298332b44580838b1bf925d618a83b31fea125462148ed95b239844248ad487530e9c1d48db729c505464c2891b02a1002e0668b350fb200cc7e3875b0c76002c476882f10da28643568c3312ea4ee42db86890dea26be8d485ec801713cc00588ed870e2c62005cbb315622bc453687d91f8e20bc4368a191866376c9cb9001204615ec0bb88c912f2002c8cc89ae80172ecc005861309c520ee1f88868875f21fc90f4033908200ca0a8c8ed001614943b787750f0e45f2019c0cd02a2112c0198ac116022f9c5f68b3d28ca2d5c1be882f10da4e7450c8203040a30cc1d78dda8067054422580cd0eb600cc41d8be116a22cdc1be882f1426343c547884916fd2bde44589c58d12487a4bac86d114e1cda41dc83b067a17547e384f30c761f644e2878312ea277451a8ddb10da17ec59791c3169125d66848cb5118e4f949348d3d1b3e36dc626855305120534877896f12ea260c030807923d528d63ec89dd13ef3bbc6ed49c58fb22bc45588b35169e0df4417886d143230cc6ed9397075f408c2bd8177075a3482019cfc7075e2bd455a8be116a22cdc5da837d2386076441787791432330461980330c4a2f64918863b0bee27dc3e489c493ef222c2db86c31d823d2c37949c5905e2864619886d0e6e21bc2bd8177135f189451c440f8fc640821d7c83b067a3f1c3ec884912b6342465a88c7081e0ebc82e495b93ba284c6e6882f204607fc1af8e7c881f1f647e38d09196a231c20783af8f064f949348d9f1b6e1dc4abf92b1075e176c49e440f969e103c5be888b0b6e1b0c84586f2914f135c775440f8fb229b459a8b4f17ae4ed49a28a1910da30cc35a9397081e408a41dc8491f05179e0ec926882a303347e3863b15ee40345098a191a12231c619815116022f9c5f694e317322cf4781946516ae) (q (ReplayFast.packedGroup 6 0x3cbc8d68971172a40945f44f2f92e252bc5d38f2f17b500c608388451f1e25c45f48a7515722be45db8b3900622daa7c7c107108a3e3c005460f8c1e3e540838bf1001621145f691ad29c645ca7cac60f020e002c42294231f2a3ebc7308b911112345ca254f95908a041c0058f950ea625c4a578ba709624f427cac107284621147e3860f00164a1c8d68f94a50f002c0838f8ea3e72f145db8611174d18e631c88509f2b25c48f9460f8c1e3e528c5cb3916d653cc8c551f396722daca798b95127e3a72307c1070c1d3e3e1c7897127d62fa2307cf8f295252bc4b8860e820f211408350fd928230aa861c61f160938363088bc095270dec7064a838c222dca226c205069d041e0058107110e1134861480d8c0a2f22226c107101600d40058885110e1d043a78a830bda198c549860509ae53245148a2f1c1e22c46ed901e820f1134005874f0e9a041c5c28bed17562f7c87e86070c0a20dc07584d706be376c4f289451f9e47cc5b7410780161d343a0874f089a203495e8fc727ca041c9438bc30c2e2f62943c00b0e9a11343a0874f101a4af47e393e5020e1f64a48950a820f041c94354918fb2002c3a0874f089a203495e8fc727ca52b43ec8027073225d49f589dd1cbe555a9f5c97513ba373481181ff082a41329f2c60509ae4fac5bf80271a2e35fc9f253eb8f061f646ed8e6513ba129c65a8a630bd94af65be944b23e7345c013480d889a203454190c397da538c8114a8380161d043a690cb13fa134c5419490901b1134005874d101a2eec5d5862317bd20360058741089a1d3c3a6880d2ae2002c3a0874f089a1d34406844b21862cac52c8a9d15ba2e945d08b730f0636fc018802714522d747f08e7f15c6072c93450c380161d043a7844d0e9a27f44068a839506352e3118bd895071e0c3ec8a779cf24b22406cb75176a2ecc5968f2b004e0e644ba89dd1d1a37348618b5e889b113434486f30bda203401a444d80161d045418fc70e9e1d346a592bd0c0a345c26b883706be432c2268b8517562f9c59e8b9916ae0c1c1e48e0c889b3f1c2268a7727d6524253bcbe117222d3ca678ddb1c1e47ca226c9cf1cfe317c2268a770e6d4af6865949329224af42695487a99e21ba95ed0cb290e4af45c58b77257f3ef473052bd89624afa865cb8916ea3cac7304d4b80161d047e3874f0e9a352c30284d721964af45c28b3d173257145b752bda57a52465c38b732bca398295ec4d31f8e4f9425892bca7cb2dfc59b8b692b8a2e4a95ec7832579432e5c48b7516be57145964d4ba196352a541c00b18f25244005874129421d3c3a68d4b235a18146858837256a135c075835f1506579c5f68bbb167a2dbc9f28b56abcf4ad454192512bce4fac5958ba516ba4f945a24a839f8e2d9c5be8b351f5e109c54153eb89624faaaf3c9cf13b2317c60a893b20fe3f3c55d525196ea2ed45af8bb3165a2d1c3c192509a972e745e48bc3175a2f047de84b12aae352c7ab54d5803e0402a48c00b0e8252843a7874d2921528634485ef235a17b48a094a0a92352447e394d516562e945cd8b7317461704af483072bcd57a63c18dff139e3864af3d1ad168953567e394d519a627746848611176a2ecc93491ad2afd53563088f2aa1973f1caf490cb249e536c66989dd18663424a6a88070b8212c4af388fa900f201c5ba5491a9222eeaaf4cfc7219621ba927cb2b174a2e6c5b98b5d0b82493c74655e796ce0c345be50cb9e565794ad787d90b82137459b90cb16d157963ec8ba480230044a9150cb861a432c6dd55e3860e4a7aaf0cc350cbd56ce06b95b2a70b0c341e69279082e4e1283ad075178d577e0f9872eabbb2e045bf87cb2bb72e045938ded16e157665c48b4313aa2c32aebcb9516d63a7459c55d583e2266aae9c4072a7d57463e5923cab9f189c5844ef98aa63be2ae6c6ff169d54fe0f6953c9d433a84a9f5593ab262e043e58b7eab970e5c7b24f598e0e3d6271dce3b1c854ab67dd885110aa4ab43c683cd172953cea0694f316d55726179847eab8f2eec30a8bc8a32b0814383893d2329571674e8c351b75570e5ba940b1efa2d7aae0c5690bd94d0e1f99342a4a30c341e99250ab7f3a745b655bd86fa2a3a1a1c73b068637faaddcb3517223a745b355b983521be2adbd37110a556d65c78cc316f556ce0678068ab5b567c5a3470d8e1a2d02ac6c2c3038e0872a83c29d0532091233bc7cf093b3af433b400b9082002a066d57b176d002e24e80cd2a0e002c55f86d2aa0f002c24e80cd2a0e1b4aa70d4e117b51276ac680cd00161d543699443093a56961e78bb2ab1b002cac680cd0da61d54ad2849d16421884a5455a58016563406686d314ce52baac6c00b019a1b4c3aa958d12e21274a54862116395676422945e893b127471a558d801652bc4b880cd2af61b4aac2c3671b6155ee3168b1caa0f41a44b88bdb12e253863198b1c8a1314240bf54d797e22e647398b84a99705640ad8334a96b2c2c5868cc3164152be5db8971177552a65e28971179151d605980d89b9337246ce538ba06a4e2c44b534384ca079c9a15445885621da839c18b20e54f9618286ff03b20d8c746904913b94f861838dfea59f0bc43f492ce9f330c347cc44038f72100c43449cd803627329eec3fb086a1212824cd091a1e41244c753d5803a) (ReplayFast.packedGroup 6 0x3e34545884527c94f46586861f170d297e9e88a5f184f2c2c30a8b7494bf004452f93d127be309c9ffcb470c2a2c1a9f2d4c11cc1309e99c819c94bf211495a8c2714a22b5454a93ff16e22d045ac8b7f08420d8452f4c27a7be309c95fcb5b211e303a613cc27257d4f7e5458f8ca7a32eb45bb8a6115ca2a945c58b4926ae2c4a9e0c7d91959462e8c58b88984f309c9278b5f149a2b445488b59167e4ed6584935788364d5a927d23b06d62c1a613d2b5249e2dd45a08b59184e2c2a927d371276a4f045268ad115222cfc9278b08a783105c2e093c11b8624fc687893d11762d429e0cb0714822a145628b1b14bf297c89653b594ba2b845508b4716be521458880f11f894ece9b88a69155a2bb45c7924f1699429e0e590a6a6cf12947304fc5861a0d847e2535f894a521a9abc3cd060e3e3a6e1c30d06d6370a95ec97128194a1e37d86f302ba49760bd81aa95172214545525795262cba75bc6ff127e250c4c78c330b9617349338d2b1d6e301a927c41b1f1d48ee1b08365161947ce5c5918b8c2a2c328c0d51d17bd43eea578bb292c325845ba501991fa44b27e2d12d128237027c7c37701aa247e48f912c9e5f0d846a240e58182054c0724ea7802220e2706cb870c562c324b0cbbb290a2cb45888b892b86258487d4d57971e2f646d68b6495ef15ac2b1882295170044419460f96fa2c9c5a08b7122ba2dfa008c8410021134e43d8d1682670d8c1bd8b08802304ccac4801109a62a2c30786069517002c09987490022041ca4c801109a6002c0998749020e2a2c302884509ae181c07593d72982355c974819d1c4e2c9c57b8b589aaf55145a04a8b8022002c09987490e8e041c545884511863196a2893d729824ba40ce877d16464d9c5a14a8b908a51c2269c00b0266562400884d31c6a5062541d5611681134e0838011001604cc3a3874928aa525c2698a830cb71d240ce44d38c222d12099c13309a6181c0088107108a1efc01a860f8be202fc9c044d3801604cc008810709a61d4ca138e35006a21143df455b986a02a2269c133020e134c5f88be717562f2437f84dd1a5e27747898d0920322f7a269c1330022041ca1188450f7e50ec01a8e352ace5574a0d91671452383c4b88bc5174e530467541338266002c2ad8753020e134c302884509ae50ec32d94230c1e2d9c2528c0e8c1f25c45db8ba729824b22269c00b0ab61d4c08388450c1d04ce099800b0ab61d4c0088107108a3f1ca1d860f0c0a135c46184d30cb72f9c5dd8bab1fa24b22269d4232b6e28a473f84d312e21c5c5db84b1174d183ea4a94232876530432d8be117c62e8c3078bc08cb752a44b894af174e4f049644133820e002c2ad8753108a196c099925712e24ed24f3ce0d1745156e083801127ae5264a1189710ab5196ea1d925710a23cbc5158be317462f5c7538be0894b1f3c5f1444d970a2eec5ef8b2117322d5ca718c648063571c590401180620044ac485ed089a002c0088749020e00c4ac48e35108a53ac98681f31bf61cbc1cc877913ce530430295a709ae355c32e8e271c465772008c00b094a0e6c0188107108a1efc01a8e350bda20dc348930d0022224a252c0310016041c3ac844d108a1efc01a8e350bda17c406f8f8f073253ac3488f8f26824c347e3865b0666072c0f389ef094a135c2738a8b29821cdc4ee8d0919ba2fda7c7c4d3298231ac4b895a695174f2c9e3444d8062002c1c7844d2b1237ec9d9444d801600c4083838f108a1efc01a8e35089a4cec2f685f11a2e2a2c3488893283a00947c78fc502053e3e049843b1d43085c826444d908a1efc01a8e350eb217b468b8691261a224c0f69488804700640114031889a002c018874714ef2eac5dd89fd8c562c82226c44d108a002c01887490e8e041c53b94c113fa46b430284d72b4e355c3be8e271c1e27ec75e95dc9aaf3a845bf49fda982569c4fe8a5915ba2e6c5b98ba52a3e2d743be830d2add27f6a6095a713fa355ca608f8f24ba42266078b649f1f303c5af4a778016113401887490e8e041c1c793df1d4607cc01280fd14ee0e3c8d6947b26ae4d7c19a4a77820e21140058031071e1d1ca788a77174a547c6a5c6db1ca129de083800b00621d1c3a48845071e1134a788ea3004a03f44fe877d0db6214c42883c70cc60cd407281530cc2449430249fd9a962ed2226c00b00621d1ca4a8845001600c43a48747020e18ec22689fd14ee2e745d28707249d29dea608a771f1e2dfc593923b0efa383c8d689fb2bb53e3ea608a770dae46047c7860f211146063be9089a35a3a827cac61f163529de5c08be90e0e462a226d4c123e6113452c8a9d15ba2dcc5ce8ba50e0e21bc9038415273241344ee9088889b27f48f994c1089a1b5c53b8b771f1f2f0c436886f22de568c21595a894ef29dc3088b7494ef5424307c7071e82277465a88c7144a46043b8444d8efa54b2018c1070016183c0188bf117ce2eec3e7844d0ea62eac422943b14ed11360188be70dfe041c5f8860f0f9e2e140058b3d108a181ca1d860501d6135c69689dd13ca34244a2871903964f7c2268b6e8063183c0058107284600c45f18bb30f9e3e3c3a98ba3108a2f84730925d172246b45eb4f8f820e1d6442286072896181473080ff1f462e42543d4b7150d00c6083800b284600c43a988452876))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5aaf5d48b174157a6af28d6516b9579e3c18b50abbb03fc951548ba9162e6c3138b0ea917188ca454f8f860a3e3a2dec5150a2615842de55d7abae2e02a8ac3491f9e54524cec99d1d76545c43a55db97122c441b58b5eab8f1d241cd92bcab6f2e246d88b46ab531d6441c4ee3872a3b8aad0cbed16ae2e645f8915d16793b761ca8edcaae71054811529d887a4a72ab8c36106d22c8a6d8c3611b6155be5b38b690ef62daaab3cf03172555763a988328087010402183588ed71dac42a5081882a21d27c1c887210125a62108f0b1aaa300c7c18c23145e06641f089689ebb2e4459a8be71eba2f82aadc311113d2fd65cc8bf517e1555e1cd8e08aaa71ecc3e0554580da07cc62855418e5e00d4395552d89be568280cc741181132e61828361197240626a1c7f71a86115a80cc30508420d8480c5521860a4acaa8fd4a917814ffea908b6e95273ac4a164a83984e22245a48b47152618445a2906711862a0a549cc27168e2d2422686c515263e02613d3ff184d53261b491c8a7ff4ffc22686ad299244daa87c7fd0f1e1692a78cc291721532622686ad110a345c75d548f9f122d6a9ffd3ff1691507e3a59178a57b07c454d824f04960af410e52578e8e4f7a7fbc39b18b1279e594865f16b508ee0ff904c81533fdc7c689e701521c1c4228b7e81531b14363823b10820c6438380a9108a556a888c19d20cf0e7476e423b90821ab4a0f870704762114a47423b8d5a507c36286c7226e1c1c18c906704761e7c7c48b92847722143a6883d0b6e35bc411872b00320a5c11d81f4a0cf1bfc5f38b9115e22ac45369357163132e699f91c893cf279c613cc2716ed279e4208ff71f1a1b1436386ad0632444405489e7179218445d58a931fa221dc46194da95271d3492b49e786321b1c36286ad222202a45498cb920ce06743a4875313cd32e64448cb90339419e18392bd1bfe288c720822322ce3fc4340878d157229d457c906695270c6488880a91526532430894f10e821d345d154f1a4ae3e02a64cbc118ae39545b052578b6e232c278c04d09e12a4e1e9830724ae1d3c3a68f8116262cbc5498b9ca4af0f4c18394c926c62c4ca788b9d1196495aa78cd6f1196294c3bc950f165d532618385c10c2237fc5118e410446459c7f886630d021de4a648add14b22a7483354c9911216dc8ed94c914a502a6a788bbb111202a4928d0fb28aa1d24641941481532eb49288bb318ae211405452518e224fcc17888890e9a3b2c41e88cb0fd20e4c9285111a83e44447c48b8aaa1f0d7c74551118b820c1c18c91111bfe288c30895b72a821de4a8791371adf22143a685b71add543e7c48b86aa172e4445d8b18aa13386459c54f1802e006ca7849b5802e006c00c89b4a9e70ddc58454f18032281aa6fc3c9060e22ec5188b04a97b15942de4ff7889a3fdca5e54c988f2208aa5ec841089a2fcc422844d17722e0c1838bc70b8237fc5118abd15fa29e45f583d310a6088c81192070f161e247df54b993da23ea7fbc7071fed106620c8e009a6f16cc69b54af8f22076c62d4f8f87ba3e3a915d0d3245552b636b8006996f1fcca6043f587ea32da841d16121053f162108fc4a3c7027c8f14475871611d2a50c3932aa54c96375932485cb027c172547b86ea52e233dc01b0cf54d660b09358a56f221c95b5301840a4c020dfc319037d4b3e385947a8ddb1bb4967545780e2515a9cbc707272d4b5e44592d6a4a70c1c9294dc1860a37029ddc2f32775234638588d09fdb1ee47f65393860e543a966c3912725493e225924e88072204201523788724b32019c547006535de1c58d769fff20b47ff51eb8a8e47aa53dc5eb246d12862508a7a80c70a840315495860e19e48d08e40a927027404f8456a9131e9c395547b8fa6081c39c47d18fa2300a753c0af04b51136420844c9a933f1c4c74c65a12a2e3a268c60709a2181252fc32327c224c232ecd4917591136008844d196220cc41c88850cba0e3ca5e465d8022113441c8833110a32c432e8395108a3194a4c465d94be113430380eb002220cc4428cb1108a535c32e8b7116822e045ac8b7f0efa3a22226ca5f00223a9c1af844d07260e641ce88330c0e181444380eb09ae4b449eb80270f9e2d645938e17840a385a4b0cc351d191136753844d071e2114a758ea7108a11341cd838f06be2584ab9948928f65246a6f8bd8a8f719e49d9947aa9133d7c4dc53b3998637cc823496192c22ec2226c845089a3a9c52f860701d64ecc1ca92d1000e2dd4a488b7aa7674ad4a44949116f64ecc58b54918c4e51ec585548996ea29745708aa117122d1c5af88071f8911d60f8953d08ea093aa43cb651d3a2ccaa3dcb0d28e3409458d545184ae36ba545c8891079297e0088a5f15164f7e1cc8838a45f07c4a9e4a9b83d648ba545ca5f00222a6c52f93df151550565db88071a014f7e0088cb0a113185458440a9a56a29745708aa1168e2d7c4038bb51e562c441e980a906ca24fc687894b127a331c63195990b9621dc0d882550d7a1afc6024a8ba82a21149ef90891515512e5d88f2b1ba94226a608dd52111505652f88cb2829509e3138b7aa7bf2dec5bb8b7f257f1ac47814a8b96c23ef46074a5f94be4f7ca6b4a5f8022297c0858f8d15164afca0dcb59281b2dc42108d0117014afe7c68a8b257e) (ReplayFast.packedGroup 6 0x43143108edf26c5520600c9480adb75b6c41b56dd908e2fb2b6dc8390e9e224aa82d50517be211c7aa88452d895b662f885670bdd5b5e0b186a8adab15842b386f89def1a5c77b56d39a0e03848b44d239a462ddab68c6f30df605740d556cf8b26145284bc69922d2425c43456cd8a421f6c3b750679112419ab65c39726895b262f785f109961a9a8c9d5891c69447688e9192ad8f01b435356c58d5e2f52b61cb8f16ca2c5c6e18b7a815b21e443487b91a0e1edc07085f3015a0084267568f8c4e2eeaa8bd5eb176149065ad924116dd3b36766968f17593d7e7af95169ee33dc45b756c1979a2f543c18bce858316d416056bf96c610845c64ecdad1e3b32b5ecb990cde2e22b5dcf5f1ef9215e1e68856aa671b2c30354c7a0b6042404a92f2a0f30c1483c53139fa221b254bd2532a662a5a8a7c85110aa152c09f931290bf4ad47aa86ad0c0e03ac8a794e90cc617bc8ad80c710be5ab4657cb650d5e2d8a42fc85f195e531a8a7ca29229e28ba7bdc5ef0be2159c267801f093e3dec08081890c095ade5ae96b596125ace3188b64ad5f2e1c3188b8ea98f4ad4a63832307ba0f4c5b856ad92ca25047aa90292a295aae304860503125ab28a7c9411162217a83cc3c920f236a242fd2b510bd36c60c492f281c7038c41c83952d6621f4b558867907e210ca39485f90be545459f8b0916b6453c5ac485f969a2e3c5b284211b61038eb5980e310be17b2071d6b310621d4c3a4905b2d5e038cb5a8eaf10ce548ab5ad6b310fa1d4c418905b01fa03fcb5a860510f617bc07096b720e25ae6a918072ad6f15a425f80351086010c3688d3f012e3aa2b5ac49f0212011404b8d3f10861112071c75320b61d24b5780fd2d6a18148b5806f0d42038c2f756b5ad6621f4b5586ad108620fca608f0329ba21d2b59d55d106620dc3a4839b072a5ac605f96af20b7416c30356afad5a02540c4938ead5b4bcc08085ef003e1a8426756ab8e9e5aa643c8832817f17c49c080bf003e5522501c78f14055a9e0f98072ad4b1ec473356a383b21e3488e56a189b2136c602569f891a138a141cc5b0fee274c14182212a515a7624d8bd517be19945dd569b9a1e263c71e83290616225c1ed8da2ab1f1c3c4c7491f87ba247a94cc4d7253117d683884c50be90b4e228845305a6563ab4cc43b18891f060398cbb0f815a5e5e6969592e22f4253fcbef14fe2faab49d3bb00e55a46272850ead1f170c2e08bbcad1b078c108824a98e70dfc1858c72ad17342493481d30fda32d43808d9f1b6e3be418d83e5131e22f48099112ad1316242ca86faad0f02c40a48c1cad0b1324559568381c20e3c0858337066a1c940b185f4ad030e647ba567f853e01cab3ec5d5015122a61ee82df11521142b3dc377084230b4b3cc941225959de5bc9167169559d65c1925316a959ce5bc86af16f559c600595890bda02a2b2fd65f177159be1b58b1e85430a6c1508484acdb07cc39540238036008ab35cb0b24922d02b34c7890f1622f2ac3d5871651599e2d287f482db1e4c0b655b78b261812a35d5b716bd48ae09281b1077d434e869946b245559863e99660accb08141175663824a0efa148c29104e159861058e4285b71e0416d87f6acbf2ea42588be4acbb2dec5b28417171d596e628965983de01ca209c481090e0fec9a082a102b6104ab2bd3e11421595617b881aaca7291c24246ab8d562fca89acacd226a2b22983c063260d59466968be6a5bf3c8c96f8b06ac9f2fb47ac8bf0a1df231cb094c53a1de314c8f5564d96a22d4c5128b5685770aec52b564b83e6418ab24c1090e51591e3bc8776a5b7434c6f992daac8b58fc5ab564383d21caaa98cbc3174a54c459b53e3a7c6284ab20cbe716ae470c59e563f970a38045cc563d97d62f943c18bf283f309dc0fc553786ea2c12a24ce0f2a6d4ec61ee93b09ebb51247ae563b97ae2c6430d8bc0ac731f2c4f056378c362c32b1ac61f174158ce30b8b72ac63186c5b0562f879a58b676d893eac57185c58756298c3e2d82b13c61b161558961cd93449ff7130c7fd562389ba08141b780f115be36eab10cb7117022c9c5bf8b85270e2d02b0fcb811efa2daab0ecb9908422dbab0dc7cd189d5686ad08be6889b11345db561991121454833804c8a07140c37a54f3969e0c145b3444d8f9a2ed210dd24f29e502a610d80a90d86212422656178b5e1bea278c88920ce13c2b0ad5ff164157beaf78c28ac271c1c3b85611973257bc5b7560f9fa221ba844d08916c1583677a80f6ac1706a437e54839ee253d42109482abd357a45c349fd93fa2eaab04c2991045197632e8e88984f0a7c0fd4a83960e18545a440a9843620b442480a9184e46b454153dd96fa2e044b88b8485d30ba49ee56078c3e2d22b02cb612c072d74b00c61f161149261829248abff2c744b88b18abfb296c22955fb8e5a0a7c39455efa98235929d8c30506c21daa844d08916bd3d76a1d8f5d17c5086e424844d0d5a57bc422821b0112474210dc8492bde086c42488452762113210dc8cb1afe086aafcc0d5064d57de5388ab515ea248aafaca6d15622bc449155f38ad61f12af8c36513a90bbe1ce8c58849b0bbc109824ca90f2deca438b8eabdf212422686ad108a540a10dd48b043557b61ca8c588583208c40c82c105f557aeaf5948b0c56)) (q (ReplayFast.packedGroup 6 0x20fc42096a90e9a457418c96b11aa62d842e48b629aa720a442096a90e9a1d3c7da900f173a2cbc5e18b1303b20d8c02382051aa63a32807c5c91f9b2e7c30f8b1489ef0c1427b96a90e9e210c41f915d1a92277483f893f1f8e1d3464d835f1f9e4f0421380f1201d3ed68ae96a90e9e2cd41b182051f6a0d1c213884316f93ed68ae96a90e9e2cd44a18c331d1a405a27bd6a90e9e457427b8b4f166a2d9c5c8947b202d13deb54874f09ee3ed47e68b2916b608141b196bb10862dc27e6c4f71f6a3f34957c843291e2d627e6d6a90e9e4abc18296a90e9e10846158843164e20fc91e8b369f6b5aa43a78b23167e2d0c74e8843168113de37f96a90e9e250c61984f728b620fc95d44f7ad521d3c3a68fcd1f6a250c6198cc1127e342437f8b2916b608146dd81d906c613dc1164fb5927e343cb54874f0e9a3f347da8b251462210c5ac4fb5ad521d3cbae842110ee1f647da575d928630cc660893f1a121bfc1028dbb03b24e7c27bc4f7190d3f365a28b2b170e2d74a3d8fccaeb72f045bb8b491716008c597575997462d145b98b2b00462e1ababcbb316ea2cb45a3802317115bd6b7a8f8127e55d5641a8b5eaea72e7c58a862b175d5d465a585c3168d4f065858b1316362c3c18693c0ae9f025404987f0ae9b3974586574b971a106c5bc5749926237a2b35cb3716564f9c59740c5818a0232a37cb592cd62dd207cc62b170d010607c8040a47b109ca37497f92fe2f328aec7412d51375e56a8a950109075e8ae8b4103ae21245a541d7a2ba408c2118425151a2b343bd8ded13f2231c627923d0a42300c48d8dd703ae073c12c49898aee09644908989010a1aec0194dd78e021dec6f68dd713f54b5697d806f02ba4b52aa9c7432aa55d1e2b5829f1d6203dc3e35745966e1e0c59a510fa21e2c8aba1c01d042d4e461789390896312c45884dbd8d3236f2ba0c4012e7f220c434573d8d622d22b9dc5bd0c095ce636484ecae6f1d246f340db81b60232b9ac7bd2cd953265968b5f28165322b99c87d1e7d244e1c082df079a106c4898d4cae631e7c7d6572f8906122415f82fcae5b1d1c3e0572b94ae1ddab94c8c5124a2c0ab4dc839106e1d3444942bb9032206c2d784a105761dda3f4c7e70fd2005a908c37503b21bfc6848d0f1c321c6c90883250aaa12b4414969a9c5338a4428572796962d0c59f8b492e4b1adc6aa4e8995562e347448b628957226c2558c229b6b0c346da55eb99fe57aa93ec3dd24f91e461c88d24850752bc3c88282ae47210c5bd5721974e2eac4b88ba2ae3f3b640275033a0662f2ab8eced9173d5c6e9ae85ef21a2037606e808cabe30c14af84ea1871e009404981871d415c669a38486ae2f532c0d657158fca10a443755b9911656e2b89c84502361dda801c70920055c4625d850cae1f2c743108bc4a88f3ffca23535da5e24d72b86c6cb0c0e05ec37a570b8e561ca40f984cb00e55c26070869b0bdd15962b287c29cdb0a7c0fb41c183822c7c7368bb8ae0f1abc5d8570597ae1abc5e64d319a6217a2b81c437002d5ae61cb8f7526825ae2b17d62f2d755c061fd843709095bfe5dc866f17a55bf66b5860cab23277cac88c02adf7220c64f8482adf3300c7438c229d07153c74156f796e22bfc59356f596262e743158bacade72ddc1868b60ade317b42f784c501c201cab77c62f171d5bb660a96eb9caa40a47e7538189da042400f9380add31d0c50256e79fe605fab72d4cb03555b8e2e192b2acf73a3461a8370aa8b00e401d8acb15210ae643682b910e1542e3a58d3a995b168c3348638992f1724656432d83b21a648b485ed018e129c64b432b90f60cac419874d106a2d7c34c9169106e02b619680ac906b53bc5ae432b90f6542c3a087b12a8a1cac41a8ead065621a2a85c87b1a22210c33b8b6aa9df18ac58454df98362d82a40c39915151bbe3a38f3909923f5491485170dde4372862c31907920c8486294df2afd43fe5c690ff16614d8e65f95d8a54718ac5b950c5aa162eca82ac399193512c62588b0e81230e3c19a408f9d5e17ba046c091011e023400b45bd9eee16f2808cba30ef62e92779cef317653b7e3c4885087d30c941908149051a0fa21b8c37120213b2e1028a079a8e1f8c2bd873c93ff209c184830b113e3fd446487e50e7122d64148825134a21ac0aa40f3942230541028371143230cc39c882706960d1c0b987090e7a4004660861d01e203cc8cc8897116a445217fc29b05fd27d632a854b10a126ee4dd85571b461a14145927c939b0de489649b5832a2c0a33dc7c90eed01163378e38807f0be43a88eca80470c1c82a401b9e721d1cb71883280330c14b3d4017a18a19ec01180170032006c8858edf26c6011401f861f0c3626d48c889cc8087006c00c8017008527be2108361060a247a33dc67b136a006c00c80171dbe4d8c30f90c48cf71fcc503910b0032006c00b8045007e27d44f788310a2616f490984c90cf527be3f9910b0036006400b8fd513de281c88588410036006400b88332546011430493630daa27fc4e6861b218927fe34c94ef0bd927d63f9910b1e7227d44ff8c9b0cf527d600d8019002e39d402189f4940f006400d8017140e52049b18615218946463a69190adc720c43748514adbf16c47a3510badbe442ab70c5b70a1d5b7e00c801b002e) (ReplayFast.packedGroup 6 0x7646ee4d419a820c8278dd12d07ba3c6ab8fcd9d207627bab83c3ff08fd506607196a2a2b702a441c958923263ce48ad8849017e5062b79c8490021456e05488392b1217b49868841106e456c3a0889307fa07cc19956a998a61d628adc0a923263f7c44287589fbf486c629c0a910821efc8ad8753006a210471a91812876314cb54951f0bda198c4288a291456383c734943b29823f7cb5dcf03114e376ab54d4c11ba9456e42080a9287620e41af839b073a0e5497093ff060a5aec8978e3522b6031c253951f2d52212454b56bb90825a8ab58c8931065314e42091812876314ab54d43b1f8e2fb45f38bf128ca378c73285ff21b5456e34486c31932456ab51c8332c9f20e41ce889298a72f9c4209313279e21045f8946517da175431d86ad2b46181426b8d2f1cca277470788c713f6593c3fa85a318a5581658b836516c922b64568b09167e0ddc5ad560188422d0a718cb650d622d8210dcc0b07ba086c7185537893e360a523c489090205f4523440b82be0a74198840aa99342dc6b254c386ea30341ee96a31451523e2138caaa54b4ad49688027254a1daaa43c095034e1b2c97d5373a74211bcb6b9372a8f753c45cc53fb96a245cc5a953c192c6438a9d4c62b2e414dd63158b448f2b1e541ef91b2a5470f7445d830725454c6698c8b0d2a6e2c1a98cd31906f60ddc594531996860e04591524f833a2c2a91dce0d171147be2768585012a5b428c6c83323de20da8aecb6516662f649d48bdaa02f2f5c5ec877b17b53f2e0ce8b7a9f334dd437b4e9fa9862c6a6a4cbb7165a2ed48ea8b5e9927522ca8b4879abda21e24b0ce4b0c0d21e64218878915b493c91d8b4290f35ccc41f80ad28e513deae3839b2e3d0cae2909318815b21e40568c79015a21e468b884310f202b427b832b19265aa43a6874f22ba5d5c05f905b01fa03fc41f8fcb0c0a3a7c35693fa89ef210c27b88ad280d24b6183892c915b4574b54874f192613dc456975b10f202b430f8b19160a3e940118b06915b21e468b80ac89ef02b464996a90e9a1d3c8ae88791a2e5d62056c4f7108620fca648f5f2d7613dca6496a9107e210c3a6874f015a29ac5958961174902b642196a922ba20fc649874d0e9e02b48c682051f8e4f041b788ad09ba2ddc2138db4915b3f1c6dd89dd1a92187cb7940adad52457443c84f7115a20fc7e3884310821d343a79017106e516c7af835f015a135ca3d9487291e08147be8b710d4a2de2456c8430656324cb54874f22ba2ecc5968b5f16222dd4a0586ff06de201c6da44f790864ad47cc832b19265aa43a6874f0dfe13dc5cd8b2d16222d1cabf940b06f622b227bd6a90e9a4574b5884f72c0957aeb008b6089ef5aa43a6915d2d621d3c27b9559965646368618b2e89ef5aa43a6915d2d623e6437f92b51926081427b8b9d168a2c3c0788363231a0d2a27bd6a90e9a4574b588f990dfe4ad427b8b072c462d2227bd6a90e9a4574b588f990dfe4ad4649884103b213dc1b19559162a1adc5895559840a22b602388ac9f330cacb54874d22ba2e8c5d98b192d62187c5e0432b99265aa43a6874f22ba0cac7cc9559108620fc95a8d49127e277483f8c9b06be1754baa8427185640e681c8b2aaab30caca64c8791a213e66b83832a9e9b0d5c1aa97431e99364634e8c9e86575aa43a7874d06562cac5c38b0f070245745d186ff192621e44218b732a9e5d6468b8f9916b90cae6c888791a2e3644a64884319265aa43a788791ebe1bfcaac832b106e0d7c3158b051f322c2aaacc5d510f257aaa64c84319265aa43a7915d299221e468b54c996fa2d9cadd830d127e20fc6a44d918baa5aa43a6915d1b222fe2862c62b16293646b54874f1b2240e63158b049b23324c2ea974d1b2238063158b069b2318ac01188431615354e3118b169927324c2e196a90e9a21046a997529927324cb5488411aa6457484b874f1b222e2470081cb2afe0e6420083329b232d7c8078829104a53244a18c331b2138066a996a90e9e2104649940b16be1d34aac900f104a3ed41b78047045a243462f8d91a0722692649c8411aa621e46498d172ea1324e4208d531f6a5aa43a6955922ba425c3a7900f105220941bd81d91b22317464989d49b235aa43a788411aa6403c7da837b2e0e457484b8829104a29745708aa1175e2e242e7884316ea431420d8d91107e24dc4988bb51e5630bc61989491f221e148008fa11c015c1e43c8c78ad575c1c5d75559973e170c5cd5097979a170c5d9500f9662170c5964fb59622170c58a4d5390f2354c63c8fb49d3f1a648b4909725d63a7a7dacd531f6a21e48ae96a90e9e1d3468b80bf10863f2c30286ad107e540a7e5d38122d6025c2c9858500e21edcaac4fb590f2354c68b887910825aa43a6874f22ba20dc1af900f10522f045ce8b2f16262d241968631177d354e43c96a90e9a45743a788251086354c4208fb51f965ac441f8f5f106e0d7ca2d84d7015a5aacb5dd02316d102b6b54874d22ba1a640569168ad573d7c414882528f630aca47d023166d51ee4a18c331b76361459886a51651516e30286092d56062497985f09f972e2c5b08b2f16ee3a744a18c331f9626926a9c8412d521d343a788791aa63ed480b8d111691405eb54874d22ba35fcb584fb5905220942e48b9f16622c54b118b629aa7))) (q (q (ReplayFast.packedGroup 6 0x51a2a9dc72b2e1607cc07085ef0d464c34425549b82e205dca4d494f929e5662a51c1a70df151b607e80c49da316ec2c28ed0a8d73d6431f8850a82b27ec7078e27114e378a60ec26107890ba634b92f10dca1b9c17442d380523072141c38105a5017e02f8282a7331f349cc53b5867a5ab284dc36121354df601496869ebb21347ae51bb8dfe46ea454c375115141e61b09078a4fb20b41d64067815a019a1d7d6a9001504d61bb927c82531c1cb6640df8d320eba046c0df011903f6094808c81cf03f404640c181820232055c0ab0119007e00f8134803b00740735373803a04d2080c01d0201040e00e8102a3732cac1c091b8a6272c4458a91ff16414b56598866f16594b0eb5e8b8ca3e751e4022508983ca0914123874b009d3f0e2d584e90a193e6634d85ef02b23e6275ec7a704362fcc7b58ebd1f861a6c86e90b09f873af43d3821b1ed62f7c5f98fc315653af63d3821b17e6299c5dd465d8c422c8210dc8450f4e1e7c3bc8ebd02b6278410d8f8d00625bd483395ed1f1e5c9c32e87cf211247ca952c615171542264378421211119765af865d17113a26b6293128437056c3cf87a713c2086c744839d1e72324a942ce6b16993a26449955d1925086e0ad87490f4e1e7c658884729ae3af40ad95ed0e92211c95a89e10f3e32c441c835f0ef2086c0158bfb1ebe51e4bb5887110a61ab45148a2f196a181c49a894111623514075946f28d6551485d93b484371de43cf8ebd02b61d2465895ed17f6211c95a8f5f04365daa5fdd30317f527860ad87491d7a3dac3cf89e11d1202fcaf6905b28321a6c2f794c725e61b2c3024e8982b6278475e88451ed61ea43d3879f0ef24a14bb795ed1d124f12942c15b13c2552c0ad89e1249f44dc798cf31173944de30d962aa14f18c45844e899d122d845e28e7517153a26ac186b71d122d2a507c61f179127863a48a0482b72784bb3879f1ed621144f08a0f108e056c75e87ab249e32cc8539136a49f525c65286b7236b2d2c0ce8b78a26f007434d85ef0c0a4df40ac85850de9429e3cf884702b6420e3568ca590da44dca514a0f82b61e7c3d38f6b2ec627820adcf6b02b627841c98ab30e4220e24f0c7a71d7a1e7c4f08847293127860ad87a7108a3af43d4879f0ef227845a98b4b216e2c8c5a3926310de28ac20a8e691bda1fdc4368b4305a21abc1c992c3082527860ad88450f3e1de45078747194a27840ce8b39163a2f4484180d506f619bc9318a29134624d479c85e90726129c5ca872d039649f24f0c8451ed604e43cf8779033a420c4f04cada14e17a24f0c7cf009a32b460583dd234628a476389e1159229145448b31160a268c33780d50bd23eac437854d084a0b5a841c5c31aa7211c5bc4cad8f9e1d1c79c8393161a2e3406a866f24c618e4514859913464a1428b4ca59d7a1e7c4239454941f056c4228ebd0f563dac3d4879f0ef2283c5db9455175e2cb45cd87cf234632b45c48bb1072622240d483fb2e5d283e3cf815b108a1de46498a0f194a498c5148a2b1c1e39a40ce8b1d1aa63ec64238b269aa71f3c19e91a322c21fdc16a895d9f560674437886d02ee10c44ae8085007a54ea652cbd116621f3c8d188c31719283e3bc879f02b6324c31588c3174e2cac8da8b8685fb354c587415b82b65d9c75e976d2106056e0ad976d0f4e211475e8f6b0f521e7c3bc82fd141e2fee85b886e941f583cbb7886f0f9e2ce45b58bb717a251b409983052202498a17ec15b1d7a009c4388845108e59ca0adca0f249e324c0ad8cb12ed9056e9278a0f2eda3af442287ab1ed61ea43d3879f0ef2211c20a941502b632940d48bfb05fa025c96a86ad051d056ea0a83c72dae056cbb8848706be4dccb4e92a51f614dce9b986fd0b0e1bdabb8c2d127ae46cc7d8541591123292927ca0f2eda3af4841c7470f3e20cc4448027108e493c5bd4a0faece5db43d388451d7a3dac09c87a90f3e1de4bb788471f62283c5158e69051e32bc0bb886b282a109cad3905f14a22a548418b7aaedf222434d8fdb83523f6abb6c7a70f3e3af4bb688471ebd5db6b07976b1a0229d455c8af916a62ce45b59319040a426abb5d08f10dd4c0eb008b3e9f1f29d455c8af917e22d4c58e8b6b26062e547c78bb6aed32e342e18b88aecf1d1c5024cb38d365c6a20bc41719653ba67748b0d16520dbc5ad552797e22f6c5c08b1d172a549c6598bd0aecb07ac0e4568197762ebc5ba8b11171232cc5d84ebd908e3dac75e96811d7a3dac3d3879f2e125d8e44988330e422acaa0acb330d5e2cc2872d0e5162d3af63d388450f3e1de47fb8ebd0e4620e275ec399071e3d7ca6b9763282a19bc5e88b790f9e3af2bb1c85110de28a44a087cf2bad5d76244975d09055d860138b58a49f5154313924e955f2abc69f808c825f04bc046575f9536036c19a524fa49e2c1a665c6af23a1176e41288510bb61c5a14dc06d197607bc665415d8ad6120c240815d053601cabaec2bf26a55d6e4228bd0aeb30c1437f836320115d5e102890f127e277411491d71e96281c172421983860862ba8c5c3176d59e608f892299fb1bfc102836910aa28a45178e7f1c1e22c489389a51a56114c228857d033233f284dd67921355d3642394c0a34f469c1944c1d8ca2193c09e848f18395d0e4238be8ae6717243808ddd860a) (ReplayFast.packedGroup 6 0x51e46ce8b2710da21bc3b58a29145e0b7c8d18423104e383c45891230f2a1e4c803873698270b4c33b87471962304a691c4d70e79304e02193d893332e040218b7528de2c2a491c1cb1a9922461698ea9283519de5b996d700870b4c33b804311860e4c691404385a63bfc4f080430e8e34ea021cb73280e2dcc4918b2716e226645a083751826224443d8b8528f210341698eff13c219dc7548b81161602fc26584c320b63b4470f80ff00861cacb2181cb25e235342f7890f018e2baa021c8451d5220c4392830125e24d742f781590dea1b2402184a126463da43bb430184ce0a8c0e482bd060126661698c130cee3aa41c786ef2d062dcca028b7726ba01c40f98dfb1da2374419b84c320b60a4c2f5808d01fe0724b7282150dea1b244cc4eff85a6304c7548b8111221f3c43d8b8516e2248c59382df16fe588473786ef13f65054a24489198260b4c33b88331faa2dcc58588371a2e248c7548b8116e21f3c44896210c3e2ddc05f84cb09861c9482d8f9900e6387c1a9826703913aa63a08c669d03130c70f4c139826558a70fc0e720b5304e49182d31faa13243a3804d0a2e144c2c289c5101e34ea4e2d4bd1a7519de4e28b810cee304c8d682d318260e64691cf392ac5304e16997672ac6248c5938b59138a2e045a08e7516e22c2c3e78363256a08141698a5115aa2a544448fd516e6187c0238b77106602fca4391930986416c0808b7901d602ac5658087127e250c0e69003198230cc44d886f045e1cf4147916d1c5927164918b2716b227145a08c13110e2dc41b4888516f63d7c1698741040a387c79c84c9245240642898d2316fe135c7408cfa9c3f304c44295629827346c16949c5815a2e14169874112462c9c5ac8205138a221c41949c596b2294456a8a9516e23d7c84d49239246304c5bb80e3170a271442f8b80938b27141ce89230ced304e49189c507362d041ce8b5928362c2c5b88a5115aa2a5405680191709271662c82d2924757b4169460f8cc64192196d05b0be10b4e1698b590c1e2ddc19680ad170a294456a8a9512462dec44289c50e9e232c41e8b7116160e6c00c8b40938b2c9c3078b77138a50145b949c5865a248c5bd888518260b4c3078b7716fa387c7af8f5523e2271270fc8850e9a20f41af85b716b208145bb8a5115aa5864a40939b09ae2d0495a8eb71595248e307962716ed0b4e19682d311860224ab142d38c1e2ddc19680ad264e2214aa8860f16ee0cb4993888516f61ac40568b71170a2df4563892316f20b4c1c7969b2c65248e10f832d1826183c5bb9327110a2dec0568b8512460e3c08581071dfe3aa47a6492396e22df4563821f14a22b5454a8b41256251e46e783750f2e248c49a92211c3e0ca2491c6b114523c7c9038eb50572248a993c0ad16e22e145be8a5115aa2a5468b801310662d049588b0b26322c9c3a68dcf158e2dcc3cb878318ee2dfc514912d1b3a481c75a84231806308c33a884516f1183e19680ad170a2df45288ad5152a183c5bc940928fe2dc4a06888525f2345c0098b7316824ac45859319164e31dc6e78ac7145244b43cb8d9d1f5610942119326a81b5034aa8cb2728470e54b6d540d970a2dec3578b7116fa2b1c169838f2d36558a169c21f170a2dec3348b7116fa2b5454a8b41256251e4a748dcf06ea35045148a230f2e20a41858309126a48844b582d30651502619680ad170a304c42f9409164d217eaab88cb0e9e22b4633885ea8132d643078b7918260cb45be820528121ab435786050c0e2dec26b80eb110a34ac41b89dd13ca0d7cbac894516820d348d68f5ea8132d641028c13065a2df4a0480eb0c12135c69589dd2eb22d046bf8f54a8130cb45be8b59040a50243a68b73043e3d544438d11106e2c2c95a92b106be011c0435409907220cc1af88871ebe3a0469584d72aa21812740c9e5128a0d348148f548c1f304c5be832d015a2e144228b7f2b5e1e0c30785ed094e399426b86050d5a3c0a307c7830dfe198c428886d14521ab4740432da8462e14196884116f10cb6a118b8517021f3c1968e6b16f50cb6609832d10f620cc41b883f1702304c30780e30ea65022196cb7d118646b45a092b519360d7c1ce832d164d304ea068b5916162dd4315862716e62dec4618c1309a64be49ee4c1396162dd45a080d50c4e18ac5b9940d16b202a45bc8b7d14a22b5454a8b7126762c9c90889dd13f23d2c7d595f1170232943e782df1bda1aec3fe878f182557c65ba946f8c4e2dec31592f916e5503658580a916ea2de42e18b7d0dfe0cf4a13862b16e650345a092b51bfe24c4af8946f2562419c3a9947924262e12a06d1ad25f250328ddc8851079183e5b88b7f0f962df43bd8b270c1e46ec1c78b58adaf5b5c5ba56f596ea2dccb6bc62b16155b363a4872aa9431d1c909489188962104b668b7b10f61a6441b88331faa17b48b48721099621a40af94a10b7716ec04a858711215b365bc844b2d5b1abc652546983a651a471e50738afe0ab446247a185f216dc3a8803f10461e843d887b91a0e361cadc81a90b2a41cc24282cd002d5aa63bd87011bc927165bc86ad13894f3674393cc9d6b109475a56878fae59ce211886eac5751e471c560f8616033c1925469904a20a482444aba15e1c6438b81d309554d367b5970a9a17342c3618689269a)) (q (ReplayFast.packedGroup 6 0x169c79687ae93931264a1e82eb27363a6442684d52c7a1d3499c89c9196a0ae440a8f2d23d2506c08590b2a207213426a963d1d320bac67f939a9a8f5b3c3f84a37a67201d403b80792835135624c943d105a0bac9cd8fc71d3221346a38a13143232d461984d500161d4473896c12e8a2a2c51b940889ab0bac9cd8e99220650342db8d47143a22c450c8c3314261264a1e8fc70ef2213426a974523ea49847389409084a296c43784550f92480a930c84d1a8e284c65a8499287a0f8442a86752d82501420d884928dd135624c943d09aa4982a02cd47093250f481193351dad498610f8499287a351c7028a1d116228646198fc726723a643f98e071ce24984212941b20ca016c02883e1032a5ca2930c499287a351c7028a1d1162359c99c8e990fe642ec76b92271846506c4938a5b2979483e1f0867f1c7147be27397109eef1b2c9074db18b261fc26a3c499287a135441742eb909a0bacac7963c856f1cec15b8736933f1094afe44d5870a41921a8c84d1ee21264a41910110a90bae2798f77280e21341758351133e3dc424c943d20ca0dac26a83e1032a520c56fd26110a9267e33187838bde17b4a63905b1b62181226ac84d05d63dc424c943d15be5b0499c84d517c21e646b287e50fc657dc35d8d5489ab0bac24c878328b90d46a02906485d71264a1e899f264e3ddca0384f329e62b7c6b393391d32213483283770c625034442955109aa416c8f78837002603ac07f83510d5a1b241a99745002e011c4258d47054a0bac09c869b283617bc03a807b084a0644063912d11c20452175c07305d60984a7b555180de16d42b3817ea3df181424f91eea9e7267c7bb940709e6419405f94058c5650124cfce991a2e22144cf52b7871e02fa56fc7791d3202a456f899e9adf009c424804295bf4c74633499f95be503224cc99f27364adc993884d093258f46b78e99110e3f1c6b393390ef2232c63c974523ea3dc4102830529e6501c4199065017e011c01a905b2d8203ac5658087127e0764687898f20062ac45788f010ba24362a79c99f1eee4e6a4cfc84d0932267cb1e52b79d32213424c8d7f2c793dde30f90649adf35bcaa8940c9adf213424c963d1d32232c42684992c7a501474c88870ef24194026862b27361d342db8d6f256e20647bb87f089e33a6442684992c7a1ab4278940501525b04357940d256e4e6c315906489e3213474c84992c7a112c3f995f1281a13c446187830f323dc44658ab52e8a47d4a799621860a0764bac9756abe3213424c963d1d32221c3bc86af0d625b04a038cff106600d4af3cd7f017d5546a02862720c9126624c940d220718cc83244998ef23a6444595e70b6e213496c91f5105e284402691030d5a20b443687c9285a206476082f100165b0424c940525e21bf4a8981a9002e01cc2c88f46a5b3222c17c92d8a2073a64445882d08963f1c3bc884d2aa25d148fa882f1426286465a8c331c0e39c4ac7939b0b6e57c417b8ec110461f24005886d10de1ce44d296c12c42080ca0480510cea440c69055f19d32563c9cd9065111657c43169404ac4320b43bc81770d7621bcb6087c900162062b0cc78b1e06408c8038ddaa8133f1c7038d672672506ca04939717c157c6978921eabcf563c9cd52d98b6e4b62ac7c63520c9554674c90652b1e554278ec6751e39554674c82f920ca222c3bc88230ea25542ac7c5b72aa318d49cd45799d824bc224cc5c30cde4ce474c884d12d621b443882b91876193c3e4816f0af200fca0d91f50931333e6678942a9e746b49934cbf860a32fc92454bd85c61152859cf1f264d126602886751c7204fc3298651093215e43b18527156a42caa37cb7f0f062df299cc7970f122f8266cd6b9246e0e446538d3f01fe039c00b84eb097e33628c8c81b1e761fc284bd33910bd2b7e3189064933f022474c44f19d3221347e3906509e2501405496c1212e19bc8d6932701aa2b7ca798dff133e17a45fc84a7119616dc026919a95bf51bc278d1ad109a3a64465804d2e8a47d44618f7120ca221c5f0877929e62b7ca03861f27361d342db919109e2164c40c4adf840a4be405f905b1d1a03ac56f54818d2e17baa37ce990726294c5fc544985ee4bc2a13c30f2b1d5036a068bd6a83750545f087992bed50563c587832be950363c18bd8a8131e0c3cc8af52799501e5e18783178150165da878317654e6e5d28783174548a621c843b002d47d6914974520ca0e04a1e91f51ee248a48329745070e58f4a3f943aa64f579c5a75229a3ea3dc4a1d8b3d16420dec1c0838716ae2e64b1e88871a2d47d68fa8b3d06de2c828fad74506de419658d8783163140664459341090612040d482f700e53da61f583f5071610cc692835503020f1416181c7052228ea0c0cf6903024dca7b4c0c30302007a77fc2f525b139c66a387e323e90d9e1b3830523ad335e3f18c88982710844e64a8b8d7639c24ccc3dd23fd23ce1c98a8a9123072c479441f883e064422a4677830e040a332d1ad0bda5c240bf85611da10b4e35e8cd680870b4c0218b7501522de433b8747112219bc3328b8524262dea448c04316ea2c2ca138c1313320b4c33b87470f9e2244085849c9c3f30ac41389a49123304c5b882d30cee1d1c4cc87cf1616010c5ba8a5115aa2d0406a83771e72484c4488b85072a) (q (ReplayFast.packedGroup 6 0x1422011d2f910661d1c021802306be4d8a011cbd117c62d4cba88022a6c739ccbb48b9116522d0c37f81d9060e4d8aa06c19d0085502642389e6a80f02a4711540591123cfa9f5c9dd19a54e6e7ea8f3911260e740268512a72b21f41cc8401090212240be89b303594dfe65a91fea6eb04149bd5371884a06449bd5011974e2e7c5d28b2b17462e748088b5d2e662d1299ccb8d0cd22e62995c63117b54c9e98e8838a6030e3c9f54e2796d6389c5b452f387a64922939cb652146303a930c6c9002d4976200975d066541462119050938f075457c8a751572271c33986751f0f368c63fca8b118a477c63f49c795f229d455c81d506ea0e9c3af8d9d1452288c5178e0f12d622c45458f87224608844e34f878656195432781230d723e1a92dc747017d39de73b8e50a44718745c34ea7866e07cc6108334938b03640048ea68a2713243a385170a2616144e2513ba2762d6c08587470e9a2104a3d513b867a211440a4f199e32348e75784071a453c6678c8cbb01c210249114f198bda17bc58680e1099613248388073170e21a40f99735066620c431a8b969a473abc0f98d2306713786261872e9a473abc0f986a3197617ac397441f80e21eec94a441d964610745aa8b3f160e2d0cab8943116aa107c405c6211691107e5a1841f0d5a355220fca191866284460a841f01d60814b008347104e3c6439d441f840a58041a6441d883a2d1c5839375073e2cfc20f8b42883b2cfc1cf8b43083a107e41c874d2991107659f8b23168655c41cf841d160e2d1430f8b49017e20e441b87591016221401a8b4d0d4a2d2a20ec205160e2b345248a8d1e722d14023861f169202fc41c905b0e8203ac5a982df1bea24346608c152602259c1a6834b083e1074188830f2d4130d661a8c2a996f189c58e42ff87ba0bfc6f08a2485ff1fcc1ee844b06322ed45e78b3715ea2ad469191ff06ea530c45482df145228ac5178e391eba244473488b117d649cc0c78169196e37b43fe968710da1adc7d594dd0f26166435686af178623145ec89910df61bd42d284f305fd378651589ed14461df438394b11eb229145648a891662403c29085232d0e37fc545830b06123012691cd2325a934566ce92d51a2a348e3378bd129622f3a68acbb729622ed217fc88910f61b9430380eb1a461b94302866310f60bfc97895f32a6e1cbc39481cb1062352c58d8d4d166d0bfe37286070c0a198c444931910f601c403682ff01ce127c42480bf0d510bfe30395ed03d2211ca7681ff06a6530417f8d4b166d0bfe16f822f1cde011c58d41fb81320bfc0fd86e50d2e1a6c3038605210e44ec2f841fb813217b42f781fb093e133c0378aef296e416a0fdc0990bde031c2f684a705fe21ec44486050c12365c36486cb00de01b400b92f3099e00840fd925b10720e54970961528f634545f38bf1167a52646f096dc9a2b51ec92e8b351eba2f8c16f88471a2a010a92ec3dd1ba625c45f4884727ad496e063804f10621d6494e8213048a4b84b0a804305a23456183947b0792106c1bb83231a2a114217fc2ff0c0a1824365925b043a4bcca40525ba8ee20ca6cbc0a715de543222cc5ed0bde4bac37e93951da10bfe41b883323061164a6382fe8db32fc4b0d8bec85ff02fc04cc0991066365c41b421d8c0a1824365811ba5e6535426785f081335c2402780990c0a182436486cb0dca4dfc00b85ef25e60e3c085875904264d8415f824503da078c03984bf01cd026643d91ad0132042c41c835f0236198c10e8847021621ec9ff91ad06321b64af79610843b4ffc0218f5f29ae0c34a3d932b1a89046e2f694c70bdd0266027883124b64dfc2f885ed25e202647bb87592a46541c109821128f9026671a869702364bc441891ad009e4bd404a80930eb213b4b1281ed0042087412294730fde0bfc04c8776a4b745ac24f86970ac25ce4b8491ad0c0e497437a4e23a982279c96a92c305be388c3378d6516bd388e5b18bcf1cde388c74649e793ce2d6c5928b692966496ca1049e7ab021084a7a956513cd37ce6f992449f370c1421091011815348e5fd8f9b211e2ca45ad820506c60c146914f9b98d63e6c73a92611649348e1a5958312861ab46198d230c093e6e0219499033a4dc47cd5261a962211c5b450c38cea22f23e9d0c3165511862308f408fa31f4c3e8520380e64bc437985610bd947d637d817b0c0d42cea6a84eca0cb17249264f718f1a49e274cc61f1715008e5ca80231671359e0d380168c872164321876e99fb16bcb684a37860e325a4e4c77d284104ce0998b0706de2cfa4b4cb1501aa2eba4a7c19d16851ebe4a78e408db32d3c085945c8c1f51fc26acb6716d21c0417584d516ca0d444ee96bb257e2d8226ac7011612319c3a68b5d2c52126651a83519a1232d438b860f10a10bae832884d09aa58f4175939b093250f474c87af1ee2520c1b59103110a50341a8932719ca5d1436c89c9051a0f848118d67267228dc24c943d156a35943f287e312d1272624c943d1ace4ce48118ab515ea33f45f046d98db221c21a8c84d09aa58f474c9103110a503430d9407093250f43d78f7106d60f7418283510db220523d7c499287a0bac9cd8e99109a1354b1e874d02164ce43f9910326762214a06802700862124b6086690d5e21b44e487d90fca1f8c7b18ab515ea) (ReplayFast.packedGroup 6 0x2d7ca478cb117612fd6426885528aa5014b4e47fb996a0f4c8ff45df8fae0f4c18389710dfe263cbb487fb175e2f442ef88cb201d177e6878d0903b2177c19347fb996a170c5db8e410b86343c1e98319119655fc96a8de906f62c423ebc94b196a0c1c20d8d9d27e21fec5fa87d701521bfc9ca8bae8faf32d460587fb0e220bac42287d69d1f20e42f7835f1e1d1f5e65a8d9d1296106c3fd93f108961f5c3888d0f060e501c87f47d78fae0e9c3a7903b18ce3a3a81dc74f212d3a3e7bf8f8897eb343c1e983070baa22ec0548cb507a6213498947fb8fae1fcc65a8d9d1296106c9f881411816155c18390df0cb6343c3fd8c7b118227c4811879a8d0b32d46ce894b08364fc40a08c0b0aae0c1c003898f0dae191434247fb8fae0d7c1ba87fb1d1e2cd23fdc7d706be38223ebccb51b3a252c20d93f10282302c2ab9599060e437c32d8d0f07a61fec01480af118222f46d189051242236c4728bf5207630343eb8de906ee036496e85dd024a0204699898e8faf06c43eb81dea0772edc45d8b1c8faf36740a08319074e087c9eb94d10ab202043eb81250c8221ca5faccb5181636742ab894b08364fc40a0830721be196c1e98d0f2b3240ec3fdc323064e0dd41bb802b03622c744608c0d17e9196e6878cb507a60c1c94c8ae10ff62bf432d8ad9181636748dd87790cc62be46068af10bde031c191832706ea072cb668ac8a377196c56c929915c21fec57e809d1a1e32d41e9884d060e3674331946d15921d3c2f780c7064641e41af8ad12376508aa36c41b00f201dc03a805500a2014c518837515e2318c0e59731204657da32dc7fb15fa343c32d888728da318c4658ac903b2346c578465b8ff62bf465a8af929522b4457c87fb15fa343c65a91670ef21e34578949718c6072c32d872aa99325c462c8af0a9530f4c4618aed19162894574884515e9525e1b28ac4a8db232c562837b1591508648e825aa80f1bfc9cac645131d446e88d8854a6ff031c19381cb2a813f763bc91668ff73f7433187fb06fe2b123fdd29915c2343c3fd5299996a39042ea866f15d24a640548afca53318b456241b58e2a06d246fc49111bd154e2aa855310b1495e12b88d0a44b19d471c518b80e201b4354515da38e17a2872c4bb014e17c27c3c84518a5370e2f58ea69b2b0f4412d45638bda17c4559804d011a01cc27385629a771ca4afd87c49a2b21a491280e1197532de1898dfe97eb24140ef495d8f12586217fc6272c29054617f815b02a251ec7c4804309a35d34436415182b643ec17f947b01521ab44ae8ab914ea2be459c8be3163a2f445f88ac70dfe0e0435b86bb0d7219bca5481511c0a23146d189c7117221ac26841518f2e36540a849c7832a0f8456f495d8d5a056c054866d02b60bfca3d87cf09a235949ff44d1871e134456d87ef987e4132336d51f12fe1adc181c97117a90bfe8d6815b01520bfc87d918104de33d465b426fa3025c1413789712d890bfe1cc887d272a100492e83332e2e0b6e049935282b7006c92b80a900363f54444815b29823ce41c982ff05b64a145a542ff975e39ac5d842dba98221b487286271796170c8ae426f97a21abc5ed42198c2a2d820adc01b04321d1c1cc8a9b02b61cac39481f3098e12f49a094c900e5086600d8847008655843a393631905006e10c8747009a09bc3f78fd511260f6416d815b0e56211c50f801b00865c4c3e4819d1cc22d0a16dc2191faa224c36b826f1e720e7c98c804d0e8e13cca6080a91a760bfc53e8ac116022cf45ea8bf117762e645908bed0b86035416d83031c1e25749cb86710cda3e1a181cbf1167a2e6416f8b01158227ec1818bf492bb268c70785e92532514a17fc33d26320bfc59c8b1d27ae2edc5e88b9517d2414406a85c30cde0f7468a876b14520c2c49a89c702690bfe6e1918b12ba0bfc5c4518b85fe2e326e1c2ff172525763378e511452383c17f8ad916524e5c4ae4d3b96ae2d0c5918b53168e2d2c4098b5124c63b0ca1047ef84de08643f794c1015200c469d8b5316922d2c90b8b509a7734ec6e18c1b17a1370e17f918a9a772f1417f8b8a8fdf02a413788470086253ca4b819d1696160e35b8f8884df02a41374441963a2e545b58dc3178909be13794c10e8e0864085858308825844a038bd08b0758447118bb68883584433789e7117221ba1ecc5b1098e145a137c8470432056c3a3872b0e5207cc0f583d9098e013413784410eee5c4c2c185148883164c2c4851487b302a4250884707b209bc3bb87c905960b34826849c84df010c05490a504de4134a6b8f5f2ed60f3473995d7176e2f449bf893e8037006c30243d98fde5caa10cc84304310c0e3fe8fab2d0e31fc2a8913285b70b6c1ec81d513f624d419442198432010ca50802684331d1c10c83030e5508663a38219097a1ca43a3830390ba20ca10cc8430e8e5cd441f81eb04ea5cb420480db297e0244181921308823e3402687472e7613a410c87eb059e005c07d946c8f4f1d1c9cd87a71a75469e0ec837507ba36746e78d4114521e641858309126a469c91045638ac6143aa64c0db297d530e1e9876a823718143048189023552f6bac89dca83716d4a0d5483818e520688d8858a8ef211c021546f8eb2042aa1ec1a72e01506e34b817ea6c7222401345098d3221a48b485ed02be))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xacc4a58307131e0eb43b395988083343c18383d3064e32d442a85e31a1e0c1c1e98327129632d48b38281077e02bc08b90df02de1e2c007885502961de487680c71bd20c641c4837d1b4e0dfc88780d911ae2394092863b19163c8c5888745074e1cac39481e5098603140208b1716362c343f4888b05750e26687830707a60c9c4a58cb522ce0a041df80af21be21540a58de905662ee4213841b11ba036446c8947075a0e2246ed0ed196a459c3bc800f0566399c183894b21be106c5cb842716da10a468783d3064e0a041df80af022e05bc05980c71bd20d7c32d837b009e2cec631874503ca1ca412684c3131e1c2c3848c05018a15bc02080168167343c18383d3064e32d442a814b0cc6459c0638de90566196c4a585dd0166237414090df077e05bc322812511d2236c4e248dd816617740a586630aae031c01488a511ba271606c837f21c1228e07380c4801f343c18383d3064e32d442a814b005237a400785dd0166228c08880d8932719146cd48a3996a0f4c42a91670aae196c4a5830711ae237447288a50502437c1df842b0c8a0492007cd0f060e0f4c1938cb510aa052c8b38557005237a4159865b131e003c1bf80c9157a2f948df8992801f0c1c4c78cb522ce0bac3af8d0f07a60c9c42a814b0aae00a4842865b1296271455891b70502437c1df80af0e161c24451800f11d623744908d3323fe03624e2ccb507a621540a591670aae00a432d894b060e3fc471e88a5118223ac46e8921138a096c3378bf4a1db42141e98d0f1bd20acc81d8beea10b196c4a58d0f196a0f4c183916710aa289481e8557210a17548c1867521da37a41938029114a230446e892102222712876d183129632d41e987f3144a40f442a91670aae196c33a802b118224848768645120a0c1c4c781bf0369460e84285d5196a0f4c42a91670aae40f432d8d0f0632460c8dd802b23ee087c1be802713b61b5c88951f7a30646ec65a91670f1a0f4c42a903d144a252c8fb5183996a0acc8b387790f1a0f4c42a8663210a1754687830717a62f949bf90e0a10b32d432d82b3253229e43f98bb921a624644728223210a0f4c42a91671296343c18381bf2446460c1935299a10a32d43f991670f1a40f41e98a2510aa252c8dd81bf23ef488c0a0939321da06c48fb891ca44700ac65a91670f1a0f4c42a8557207a289432d894b060e2294460851911d62414490898f03be43b405d81b12a692fd665a822307a621548b3894b060e1774067898f024a05bc5fa51bb996a0f4c42a91670aae40f4512865b1296343c1838de9064e0dfc014814b114a230447588dd124227148c1c5dd019e263c5fa8d33885210ac699966297eb56649f88bf51a65421665a83d305661fcc42a91670aae40f4512865b1296343c183863b23fe19d4b7f8a5d1542229446088bd11ba24840df8abb1bd20c9c1bf89c4957732d41e988550cea459c2ab865b12960c1c55d9084a1ff1564acc50ed87a60c1c1dd93930562156286ac37906fe2c3284bd2231715421628c898ea0770dfc58e470f8cb632d41e9916710aa19d4b3485570cb6252c1e983070e1e2aec4c747d7927a46da387c70f0f161f5a802c4812742104a7d6cbb30cde2f32602cabd14f23012787c745247d320e1598a79157a196c4a5959927e2095408e967898c71d1417c8391049d1f5e4a590050ece1f5a55dc645202606c49c9494f86fe2c523ebcfa1077d1466145936b03690ace28c87d711120acc41b839d03391f5e15987d71a1e32d45ca91670f1a1de45c8894f06be31640ce494f8632318c0e5872b0bbf1d244a742b38a321f5c15985df1d522e422efc5190fae0acc4428d0f24362ca4547837b06c64212159c5190bbe196c4a58d0f07a60c1c18c88c31196315c6318323018e44bc6418a8f1d522f348018ab115763afc21395991a1e230c4658c57064602bc09e81cd018e072c63d8cb521b2227c2a18673123a21643bc87890ab20acc43b8fad225e230c4bf8cb10112460c08d4c839a1e0f4c1838c570646318c63d865b129632d45928b0515122cc475f84270192400cacc827d03623e8444b867311fe21643cb81de98af0c640998b2506ca2c1228cc7d71a1e0f4c28c8c57171e221c6418bd71e1e37a486a8b3300265812787c1d911962cca641c5190fae315c5c788871a35315e28c8cb522ce1de462b87411ffa32d41e988550cc6177c687830721d9315e65a83d310aa198c8b385570ef23c7c64585190fe6177c3eb865b1296343c18382eb0ebe315c5c88bcd14da221c8db828b21be0c9c21380c716ce17cc01a8c8298af32d48b382eb0ebe0f4c42a85571e3e322c28c85df0fae196c7f888f914ca2e3446088a5110e248446e8c5703b2232c5984c578baa252c68783d3060e37a419389c506ca0dec5b18013166123e665a9167108a0baa28cccb507a623e4388851928be2f6c645975a97eb020409248f9996a0f4c42a866322ce1de42ef8d0f060e23e45eb80070e921cac0e590ec91f323e442680070e925a8a47cccb507a6322cace8bcc8bbf02a42ef47fb96221fec1bd8b2c8ff70f4c183832318c60c6454788f92afd177e3eb8d0f196a0f4c18385df0ff62ebc5e68b8d17ea222458a92f3044e2d8c7718b3097eb2134b4e8e408ff7177c3eb8cb507a60c641d387fb17122ecc5fa874118ae) (ReplayFast.packedGroup 6 0x2be404f80a11c8a1ffa474c7d715f223745788747013e0284474890f122243b44fd8ad52e9a1ff2474cd5b213d237604f80a103b21e3466e912b0ffd1f5e3eb8ad911ba23a247cc09f01360d8cb3248e9811201d403b805300f2014402a947f15a20814566830506c6221c04f809b15ba08bc4868c5f182a0d2c07588e915ca182441984d70e8234acafa48e98c3e2b1246ec7d71afe2b623ebc7d707022b123ebc7d7159a087c46e949321760f1c1e6841515aa02442108ad081233744048904d198a070c10b8ea1296e0b0c1e2884902a6007a46ec7d712ca24444708acd013e026c04e909f045e072c0ff820515a20e3c634833701d6031c46bc11515891f5e10f831906ea0f74a498965122244d43eb8af507ba0dd4a49896512225cc40e5909e8faf0f741ba949312ca244403a807700f2014402a87d70ef250543a08ffd213d2086319862d15da1a6457047f980a601e402a807700a201d4afb809f0142427c48789111a1227ec9348b01015a2be4a60877b0ff11f5e1ee83751e9e524a3b3d1a915d91c564178c85213d1c3e57686858c622b1232dd16d05c11776a3296508afb003c7d94553811a17ba250d001040234ac2be84e2875b069c37887e928590bce1cb8a3a85770aec33a867311810aee42a885107c21e5c460428185e601ca0f2c07325e233da0a0c7290e56132c0f281ef196601ca08bc4752579020634d8c50801f003c0a08cb507a6002c42a8d0f063252b47c28007022e0aea007c141196a0f4c00588551a1e087c00790d513b5003e65a800b22ce0f4c42a8557001e0a2c015865b12960c1c452851911d6263c140842b08362a642a98081001248aa140ccb507a62154007894b2b324fc40d886450101050665a82b30016459c1e988550aae003c145802b210a196c4a58307157a2e5c20d959927e206c40a088c1114a368c4f889bd0502263c32290350102087c342428185161c543b3879a824b1b2c00b4081801e32d48b3828b07a621542ab865b0056230449088bd12062294475894b060e077c6db825b01760494040816f21fd002e84282b300162fbc55c8b1d037e154c31684a0801732d41e98281075a001c10f800b0bba322c55685528bbb2c542c0c6331795002e1598cb522ce1de400781cb00161cac47c44a1996a459c1e988550aae003c145802b0cb6343c183837f1e0218cc88943ad996a0acc426828122ce0f4c42a8557001e0a2c3bc802b0396196c4a583071ef22f7431d800b23f23c7c5dc88c112420eb459d851905f2263c2508b6d0722093c02790e917ca58f40e98db71326096a250c00f005632d48b383d310aa155c145865b114a23ac159894b06320e9c75f80bb024a526c72a43ad8632087c0134281801e0acc1e98307075a12841408b1f196a072c0ec8be51a1e089c5dc837b0646031c722948085030acc2508b1f075a1c3c4268319074e2cec1408b6d06ca1602140c88b07220a022c0ccb507a60c1c32d82b3001e1c3c1d684a11a1e2c7c7808cc7064603545dc894b16da3afc2139599036209f4a418b3b05f22af444581cb0ef248fc96c804f04924a5c0b385810f2e1cac5f245818056229445e851911d6227c4c785cf024912861d6870f0dae343c65a83d3109a0e9c42a811709420aee4ed82ba8943222c18c835f1e460a0488742bb860e196c007802b196a0f4c42a91670aae14644c7828b0dae343c19185dd2226154c4d88aa0822f003c65a916705160f4c42a85570056421432d894b1a1e0c1cade927d06fa4fc419189db236e045c2ee82ba875b1b5c007802b210a196c6878cb507a60c1c250916710aa155c14583ad2b7a49f41be89db105e46dc678907c875b0acc1d68a850aa6002c58a4553801e32d48b3828b07a621542ab802b0cb62aec86143ad801e32d48b3828b07a621542ab802b0cb6343c183837f0c5a3c041d69113117a01fc55d44a18e1e003c01582b30cb6252c65a8d0907a60c1c55e8b1f00162f4c2508b3b0e8a1d445f28ba903b6074c80186ff131e371c8098fa1123a22f412d86751b891286159800f00162f4c32d8d0f196a0f4c18381d906f62f947808cc70e861f5c5d485530ce6011c42c85510a96128426d86b90fc616044be850089430acc007800b1a1e0c1c1e981d917ca32d45e9865b06f63c0466387d70ce621643bc81cb0f122fac39784a103aa00ac55e81cd2006227c48e894b04b6047c44d888b13be3014acc82a50fca094400b8777034e202443b86ad0df51f5e55e802b20064362387c88b0b5e1f5c36b870f05662af42b78095001e00ac842865b196a0f4c8b388550ef2155c145800b17a619d47df8c8317d646dc3f481d9103e0be459d470f8ade003c01590850566196c65a83d322ce21542ab828b001620842ea83ad150a2c543878675236e22f40ec8aba875b003c65a916705160f4c42a855700560acc32d8d0f060e0dfc780882f222628648178c33075a3efc28c8e069043003c65a916705160f4c42a85570056196c687884d060e4c4c1bf862d1e0220bc5508baf1f7e40ba3ebc5af111632d41e9916710aa1de433188190713165437942bb8c8a444a140c2f92452121c80281a725b2005c059c04f049901062d78f3b10423cf40319214801f0c1c059865b210a32d41e9885522ce155c68783270052003c388814b00821f5a08bccb522ce)) (q (ReplayFast.packedGroup 6 0x3394b90405180a6014402a807500ee01e409d8ac901362bf447c8b0107522ba4054826b013a2b743a990eb11ae208204ecac5013a187c572426b958a02741358ae487532b1404e8ae5075209aa46bc09b18ce2bf21d4c09b15fa235c1d48c6715f1235e04d8afd02762b243a788d691f345c404d8afd015a235e57c83a9813a398c572426b8c362bb204ec09b15fa04ec564809d04d62b6446b839b072a2b345628ad111f22c040718ae101aa41e41d448f982762b2404d8afd11ae0e6c566839515a20c14562835f04d62b641ee897d12ca258c49a8cb5064622ec063911b15c1235e135809b15fa04ec56488d711f2243607196da91f3235c5768ae111f2188c56e48f981362bf409d8ed91591235e46b809b15fa01d403b805300f2014402a813b159221ec4428b0115f231644b895f491af026c41b8afc904357d44b88af884d709ac580813b1592026c57e839d1042232c57c482181362bf409d94c9159109ae09d8ac901362bf404fc39d1935026e04f81ff04d6014c02a807500ee01e4028882f143230cc04d8dcd2bed026e135882f1422305404f81ff01362b44423925f15a91ffe5098cb51b42214a3d0c7b1193e36f23b0c5af1e7a1bca332c5af002d08ee34b8fea813f027c33240a18ef6323204fc09f15b2026c56884210475027e135809f01421d8457c8767905e286473491528ec31d9c56a882104d620bc09d8ac9142632d48d48aed111600fc96c85b70f921de4428876110d91d9e09d8ac90f422c043ff8af90ea2235c47c888b0ecd23e609d8ac905f2026c568807900ee01d402a805100a6284c684800f159a0e5c64882472bea072c62d8779247e1f2460747ff84d604ec564809f014220bc5098a19001e39a456687ff0ef21e346668af08f43026c568813b15921e8464f8863084e340457c87510b6647923d0c09b15a204ec56484271a022be444087a10ecd23b60f8833291d34b643d087b7193d23763e4803e8477026c568826b260a33b485d409b84762b6404d8acd04d6235c50e88b1292625f41e483a91601235e135882e9043210c580423b84761d9c09d8ac90722235c410813b159210549148d0115f2408c3a282f911163cec3cf8af4904304ec564839123522bb441088d7047708ec57248d782762b241ab83551a7e03fc42dc2131ad651f2410c05300aa01d403b807900a257d48d48aed01362b341358415086648a456a86ff1a022be46b085af001e3e5c58088210d921b1457285c915d1208644586f310422b123fcc38d283d026e09d8ac9071a09ac04d809d158a18cc31686350c422bb45708add15ca3ddc9728017253a4d8410984152452269c56c80eb217625944708115018e17bc8b4833725ee0cd23f7c1f10d0909ae13587668faf1eecba047a78efa58e2278c88b05f2284c65a886f10da105465190190902069c1e387e910a613c438ac7451a691c3e75681a91a0e5d02135c26b15b20e14562426b84d6199656e8635158909ae562813b15920dfc3168acd15c233e4b5c423b8c422b1209dc13b15fa08ec09d8afd0cca2c044178a1d116209ac3ec8af50e1e2b64a4983cd11d11c3e13587d915ea027c04d813b15fa1994580882f14323304117820515a21c3c1c58acd0afa23a2387cac5013e026c09d8afd0cca2c044178a19198208bc1028ad103fe286c4718715039602749368ad50afa2b341aa835901d6045406391ec84d72b1409d8afd0c422b94562809f013604ec57e882f14323304117820515a221b435681ff18661c540e586350c0a181c56e84d709ce13a407f8ddb01ce442c57a826b0391199603a807700a601e40288055108620fc56a95f70fb219947308ad88ccb014c03c805500ee014403a8665159a20fcafb813b15fa210c56a967b15a2026c04e8d7707161a1406381cb213e243448a8c5f11c637340ff835901d6235a342c4012801199610f83190cca28646609135043e1a1457694ad07511a1609d8afd158a18d43168add22622b82332c13b21cd08ee1c38ac4827708ec58080ad15f204ec56c87cf11d904ee11d8b0123822b4409d9055159904ee09d80a915d22b842e1823b160202b457c830523aa20fc57a413b80ea01dc029807900a2015411d8b01015a2be43428aed0f9e04ec461883f235a2b44afb8acd040a23e4620940e827708ec580868515da21ec4208ae9015a2be43e786990276306c3eb8ae515e217b422c866510b603fc82d468582761a1456e413b8e1e2bb411d8b01015a087c3eb8af102b604ec3d38ccb15d11f5e11d8b01015a2be43e7916113f6383c10f86ff1a5226940ff8ad10fde2b340ce83a88e1f08ec58080ad15f201e403b807500aa0144029870f159a210c82a883f09a657dc7af91728e1f08ec580887b294220dc1af805300aa01d403b807900a257d40ec883f0ff108ee46e8acd0fae2be404f809b128e244438791ad15b21f3c4378ac5082a10841c08ad1047608ba387c9471222264c3eb8af912e22bc479c870e93272374566809f01360d7c1c7822f040a2b42387c70f15b9251e3eb8af9013e02844a348dd8fae2be404f80a111ba251e4fd915291bb1f5c57c88dd122223e456e8ac50c622bb48bf94b10f9e2bd473088e9908e2b5246ec7d715f22374578874711d2072c4a389fb1402244445888f915a23ce41af839315b225f61ee9492928f) (ReplayFast.packedGroup 6 0x1574b8943c186b219dc1aa434f869e17b21d4d2f12de10d3eaa884ce84d754645c14125972249a45c940fd8ea2143205bcad703ed02d6028800512960c346078e55084e3f3c8e791d70afe03d404280b7016a24844c78ebf078209fc866407b97a219bc5db403d908e2cda01dc6c9024900e60f98dc30e5d00de06e80fd02c9002e17b8eac800b002c002803b007a00dc37f8ab100f61cf43e78d1b157100de70389e5122e01ec01b83a9006e381c4f28945001600e41af83952a8900e60058005106d00de0058005151a2b9c0058a8d1c0e27940028a89006e345c548403780162a144a28917007600dc01c836f06960d34116830d03960d3a03dc9e5128a245c0058005007600dc01c807b151a5cdc544826b045a072c68b8a9106960d34186834f80863cdc2108a9884d700146ae800a80f727944a289170016001401d8037106620dc3a0874906be2ae454495451bea0e4c54c400b957a002c5488a8506e601ea083cf77002d002e01d803d150a002c5448387020e2a3431986350c5a2ab454e8aa104d63a94558426bae1244c426490dd26ba2b0433181f31ae1041e5428387150a18b45508635153a18cc556803b007a3a944178ab11426286489890dd196a30cc56086631c822452005ca85007600f40058a8d06fe3a9455886350c5a2a744a38aa08017002c1358aa5007600f43198635155a2a743fc92e515624db475283851531002e1c6826b154a0d5c9b08d3f01fe005c07384eb0c6618143648aac800b09ac552803b0072041c55e800b151a0014410860115621f3c30b892f13ca0d7c4a2886f10da105435688d715123bec54a834f1522329c9b08d3f01fe51f246bc387150918060838abd0c022084002888312e22b02410c005020e2af455c888b0c031804556407f872e23b43a281f107fe314203ec7b31e4d00160028ac111ae00145608a990836408c816407b807600e44178a19142230cc60a92ff1c0d00160838a99007600e401e897d104228645088c33182a00145488959069500160838abd007a00ec7528ab1104228646198cc1130225340058a8d00fe01f401b800500f6264c544822f045a381c16c88270e0e078455a88ff120a211c48c8dd70ab2106c1e683b893271fe454e8635150925f654c897d157926066788107157a20844bec3851509002e0838abd00160dfc54249478e96281230bc03b007a557a005c617153200ec01e892f157222045608821142628640058c33122b260454a4617820e2af401d803d06f2185c556892f157221fc48a8ab51ae633ea497c107157a00ec01e87cf216a20ba48ac107157a0de456088211426003c4238a949043041c4178abc8c2f041c55e86018c662a12083c26b154a00ec01b86011562041c30b8ab912e234a456089e510fa21ec48b894515322ab49cf8e2b15122a44071839515423b644104617820e180455880ad110e221454c803b006e00f469589e5122e25149cf8e2b1512508c54841078c022ac401d803d151a185c55c8887110a2a6455689150fb22ad469580ad007600e44f28945108e2a547c48ddf069e1ab45548a91020e042a48ace6110da251c02146178c022ac44b887cf158221f44218a991cc22a52300c6170c0224bc48a888711124d8c55c8aad00861f3c43689478d5e251a48aca8d151200ec01e8a9906ea245455c874118ce009c021897d130333ec4238ab492fb1d046338aad151a2a6456089dd196a3674334894790922aa248ac03b006e00f43e78914925f185c5468601151200ec01b803d015a21f455c8a990f9e0dd448ac73d11f331046fa46178c2e2b04056887d10862ae454c8e731529185e3008a89007600dc01e8617155a22144448ab915321f3c39e89e5122e37d41c08a848c2f185c55480a9150a23e4b3888312b124c34b25915a91f300ec01c803d1072042c1af839915222a64210834d12862504619896519f6411ca3b8ab48c2f1abc30b883902160e6454886a51531185e3a08cf5157118063008ff71519180643c8ac10e92180455080a9155219bc30b8a9919620e745568f391043188c54e461790f22b0401c8a3f2bda2a42300c87915821d2401c88392bda0bbc1af8a912a8a2a641828a3f127e0f743318d0f1d1d140687481ef1d5d09ae4108aa90b92185c01d8037007228cc01e826b157a23e456086b70c0226ac4d68cb5131a26046198d2b0e761cf455887070f922ad410d8729094e1f3c55c8915155a221440c85990b6e140454e491580a219a476a88550c9e1944146854b027e46da47cc26b157a02b455c88211cc62aa246bc84315292086410826b1579208630b80a910421a246338ab9150a210456089711562437430f8a9c904324545564617807600f41358abd11ae2ac437f8d2b13ba342447c8ab90e9a2a743088aa110422aa460c8e350c2d208601e803b11ae2ac469589e3125e00e441048f9807a00ec46b8ab11a56278c497803911f1245630d8a8491af09ac55e8747153a235c30bc6171559235e1358abd0e8e2a743a08ab9007600e401e87cf0e7a278c49786111542464c46b48f992e22b0442088d7955220862e486b70c010ea6544917b06f62a12135c621150904ee187955a813b40cc5d7409bae7a2d3203cc751247d01de5e880ad17a501d672083d3145224d4afc405580aa4b0c6068fac80ab4a9c4284053a5c2))) (q (q (ReplayFast.packedGroup 6 0x2f2c57c8779181628a470792bf2d762ef257ccd1b1796427c22588931cce42a2448c44b1a36427c44987411796042c5b196bf1ae62ef41b58b31040a0e0444889411c1e3a741a6804301d6211c3048bcf09ae33ea448c36b16620e0484f8bd512ca411c81190bb00850dae1b58baf112243145cf436babda2244027909f17aa0dacae38b4a86d72c545b1836b08965afc532830500322ef44b4d10115f1224684f8bd50896299458a8ff716960ddc8618b632d7e0c144f78afd112225a2861c3951e71427e42180431cc220b43e780769e7f2ef45e5861b1629346e84f8f3f171a39d468d8bd5015a20fca608f3f171a430c7308042a187346c4218bd49a372d8c7718b311e7e2e3468d8bd11a2e2d2ca5891b52177211c5e750b5973e42be3188b149e7f3cfc84fcd1b17a13cfe68890af1faa230c5b1909f16963cfc5988b1506f6230c5b18205173e5d4c30f8bbd017e416c0758847159657845e750af97962c547ea90a98c622e7a84fd045008542765cf8623175d426e46489090419422e93092f4a0fb572c26596b8a0f30dbc6155073a14a46ac3bb441f80de132c20f8aef0be5414e606897ca06b327cb9f5033ada636f2817c25504a60caa816d0fd12c9406e977808ca0274bac0be817b06ad401e4a084cca00b109c61a4ffdab061ab49434ff592f223227f4c59125e93f3600b843d22823f1406e815f04d20f127e2c4ed1b2d3efe1c781f3246531a63038c69198a18240c592c49f67221468b4fad93f6383cb5d4fa981ce00927d0c43d2285046e2b3916b02353e7e60d8b489f271ab430293ca986b30d432f4f858ef62e427bcc6d1271d14063a585009ec71d2c86e8501ad0a32ec2804f4f80e25b1a4cdc1e313353cde41980e3107221f41cf4f278d421edc262908a8bfb341c4348eaf05ee291a2b8c9851325151626585fc83273d8c2a285710c6226040c94f23810a24ac1714f1b8c0e4d648434475873a3ce40278f3f08ea571a780c833110a5412764c7451d7f0e348bc4eb7ad4e500a750c2112a0d38b607095df00e538ae46291329c3f18240758fce8a93102c39744f98e8643a2112c4cb0ad9000e19f87070f9e08946f1800313d6231c70789f909f10cfe3e795a310d908963e78e1f1bc6000c4f688c7145627e4428909d0fe9000e6c98d0102ee232448488cf1316264c3e78f592c26000c5148a2b1c1e33c47348dcd105e1fdc19f81b7044a0832001c85310a2053413f85490c7e260400185249c3f364c3e7899110da23140bb90229b271c1c3e7917322da0ac46c98e6e9c371f3c50c8e690f6745b43fb407d83e20e3403e92328bfb1ecc39841d583aa0f8c2fe4e078fb229c26ebc1e305e537461448dc5829a26c26d1c2eb10a136861358dfe9b371e2c3c4897c9b2753644fc466b8cae194c546866b117935ce30d8bca9ae3455c5e54d6ba736056a6aec89f1191356eab080429a671d24b904d2198be305470f466d8cda386a67cccf517892b764db8a290ca2193c72a8adc99db0d8455489411589337644b897c999b277465a9289151632e6462897c9967187c5869725162932465308bc913de2d22642c9711669320e1fd84808cdb1adc7e642bb90da1f3ca62413baa3e1adc3368bd081e303c41b7834c800b001409d405180a20aea602c05118091466028851898ff01448db4c13800a0144609495d80a2257263bc00500a23b22620c00500a231fa611c051000a469a60cc0052c411f4600280510fa10cae0288005065512ae028800509553036028800520e5301e0029756980700140288d2097eb014400293cc96030014028909a95fb01440028f1a95f30014028971e93130014028898880bf014402f4a0380a2280a57ac051000a5642578c00500a24842576c00500a25a82574c00500a25be2079c00500a203ca572c00500a24df24ffc051000a27fa4e6c051000a2732570c00500a246924f7c00500a227ba48fc00500a2247a4ddc05113750a0e002805105052b76028914e95b30144002968a87d301441f4401980a2001400c4ad780a254a256ac05121a52b460288eb6913b014444e4acd80a2406a564c00500a23f12562c00500a232e216bc00500a20b5a560c00500a24d5a55ec0052715270e028800513852aee02880052b652ae602891e085cb00141724ab5800a01449354193800a01440c94a3980a2001451c4977800a01444bb4ab180a200149cc4aad800a01447d04aa980a200148964aa5800a46fa550c00500a2477a54ec00500a23ea254cc051000a414a08cc051000a046254ac05126212a4600280511f252a360029012951300148f14069800a01440344113800a044a542c00500a231da519c0511c592806028919893e3014480349e3800a42a24efc005215d103e0288005081d276e002805113bd271602880051f7d26c6028911281eb001402880f49137001444d49ad80a200147cf49ab800a01447f4489f800a227a44bc005112d264e00280511805232600280511191231602880051189233e0028051119d22fe0028051117d021600280510109229602888a491830144460406180a2018245ec051117926060288c2292fb01446d1495980a23fd2497c00500a2364a48cc051180d2456410913a91db58dc5c548d7966a25c459c4821971e1ac45c54677804e010a30bc7410c0303dcb85457f8eee) (ReplayFast.packedGroup 6 0x29f40f482ef167a16148d68cb1118622245ab925b23262dbc0998b21290e130c82d8fd100ee0814182804701d604040438acb015607344a18cc1186608bca52873d05aa211c57694db0d7621da2c2ce3128810c0642388492d8a4ef20f4cbf11c622eac5cc81e917be224c41987491fa22cf4730913f170a3eb4b6e41e998d607a43a48e3106021164740925a88b35c241c7935d1f52130c6fd430186025c249ae80711f7e535a180c4591eee07a47188b9924b6132c3928ed1060217bc80986f50d5a1b247c493d317090c060f48e3124b61c943908459106e2e645908749167a0e045d5804723261b94978860509ae161420683011095161659e8b9917e2211ca76945303fe23e222ccf7703d21d247188831071e4adc22c872520b64bc4a4c835329d907a67188b9917e220e44198f7f004231ac7bb8395071e2cf45ab81e90dca1b242f78fcd0086538c18383c91fa6259449a8e8e83d320e41c786070c0a0d4c95b9381099616140f492f100e64b9c9a841e983d2590c14a81c89eff38c44198f7f0dca1b242f790d109da54327bfc8390c0e31ac1ca838f1ff6039a718c747140a1d1c41c8e3102b60e546b58c6a9c631d1c6338bdf16425d9cb474d6b8e8e32c404482ef1ad535be4238b849893070c10b46b197e62fac5f787070f96312204dc09b10421ab47bf83992de620e2142c9fb145239bc8a58e51144a0a146e2409b9efe026c7f986b1104235bc1ce88cb27961df4424804322ce415c36d8e309fe721147bf4f3f9236264a76ec77d13d628a4a35482190423dfa74ec0cf01ae3372410c8211092010c20d884520461ac2719d279270a28a432488fc9bcf28a472846b197b21ac45e1453589d614d2416cde7105a3a7471994469d3b2a9c34c8dbd107e39162f684a71c8938ce42e8de7154e1a6441f85ed094e38cc722d4432e1e465c5e18621163538ce2db8ff31a0d379e553882d2262511a6e4c6a31a0d35c64238b7a907b0df441e4d1b908e2f62659d19717b53276460892a98df22f4546898e907b076464e462387ba0ca487980c70e36129c6e4409d908e2dda04ccff509c501de311804301322cc404e8bcd105a2994659807717aa346c5c6974b107a2d2c0ec830706ea2bf241ec36b179602646598bd11a364be45c6862300862cc404e8bcd0dfe31bc5d78fb316c620f4ae2878309ae1a5c10e4c6f99662f441b58bcb162a4be46374d1b86d62f2c68d91ad1695346e3118043105a32cc03b8bd507a60264598809d179a112c1b58bcb180e4462659c7f306d62f2c68d91ad1965346e3118099236932ce58a862300860264598809d179a2e34ba5838122e62f3c41f8bd5079a2242637c62b173d301e0ec830506c60c847458d0f0f32301a616d42d0b5e16d4a1e801691231e3416f91768c47211c311483d977a2d8c1b58bcb25f232cc5cf462386d62f2c41e8b4b0c4646b45c64623907a2d2c5e788430c462f5241ec843013a5b045e78bd501322cc45e685e7185e28ac41e8c0b171920f604e8bcd10862f5404c8b310bce273c62f8e8d1b9a2d8c0ff839324d90dae36b8099107a010c0138b15013a2f34416836b00ee2f5441e804301322cc45328891171a3e245638e0507022b9e9d986b30d6a2b4633e867f197122461b58d7f17a120f641e836b17a22c5404490a8907b20b41b5807717aa02745e6809916622e3441e8b4b108e5b046e7483d971a20b41b5807717aa42ec311c09d179a1f649808d6516c50dae04e8bcd06060dac43e88430086344436b8099004d0dae42191870085026604c862324262f2c1b590368c470dac5d78753173e188c41e8099105a01dc43d88370f9e0e54b5f886e907b027c04cc36b01325a745ea8baf013a2f34532897117a21d3c4428de7162a2d2c06a88cb107a2e341ca889086d72c542ad8d1b06d62d2c1cd971d0c62156a1b5c36b177a186c2ad436b8ab61b5c04c866314ca038c2f78bd5018e0dac5e88887171a508c448c9ef16c5156e04e8bcd1796156c442887b06062f422adc09d179a2994aae883710662e7c1ce839507361d3c5c68b63169607ec1828bbd185a13745684099813a2f344488baf01322d2c573955d173e2c546378bd11ae22f2c0fd8837177a1f3c1ce83951cbe2d8cb5f855a9ae32b9c58a8d1baaba42a2637ce3315cf02645a58ae7015a221c4428bd5171a2f2c1ee8d9d145e22c458a8c6f28465afa573c891175e2b9c5ea887b01c63cfa573cbd106d702744b88bcc813322445d7809d19ca2e7c573955701320daa573d55715ce02745e68bd11a3621ec1814d1b977a33946b8489191222c52311c6231795224668d8b4b0c56224268dc09d179a299406a862b0c4e2e7c5e5875320ce484c5c68bd513de2d8c76e88852d29027604e8b8d05de35cc68d809d171a22245e5888702b6427208bc3991e721d2402781169ae7346c04e8b8d11122f2c43e8887273642d2448cce5173d0dae8578bca813b0dac598909f17aa346c5328b15070202744428bd105be1f3cb43886f10da2244660891112ce27ec8918ded0ffa417c3c989810225224658a836b1662346c225809d15f22e7c023888517a21f3c84f886f082a0e044488bd51a9a37d40e581ff209a0d545a588311c8a468a57cc8852ece006a448d6bf1a01027604e8b15213e0dac448802700862f545a58847179e)) (q (ReplayFast.packedGroup 6 0x339497c81509873383c76e4af1805a00a42f4449b908e2c6a20bcb05082e2ca217ec2fd0e6251fc24d4aa590da29de42392ba8937126c632967d00ee1abc7c480430c4e211c9c145bb8d5e25ac43882b923d219440b78c0285ff0bbc01342fd85fa126c42685d50b76056c17f42fd8e62126c1ca8ed90c4e0bf2057c0af027a048a398c73109361754a45487b908e0baa398c49b10f629dc2ea80a900ee02243984a9f908e368a53bc5d502b6213417f487b8936175405480770d5e1d4c43d8d032b0521ee46587318e624252407d1d111962052398c6a52b9d126e534873114ee2d3461c849b16ca27bc43d8b8e89371cc42dd849b0baa056c426880f1dc529de39885bb0936175442681512e6e203e43d88928e63547424dc5d5015216ec3a6884d011229dca118b3310720e3c5a68c39162e4cf45c788330baa01dc24d85c3133228a44d189350bd204d425381cb03b2466c5eb880f0e6129de5b28a77061a010c2dd8089108e355a53bc5d50b761d3453b8b4d0152126c41c839b16662c5c0448b8f16ca10844379079215a24fc65a88472b6929de2dd8089171e2d945348319187227ba507cf89171d264655e899091f302a403b487b909a35ac2ddc5d51925134e1eb89c489635b9c2b085ba8047008c0eb8087008602b441f93e483af210c0434023810e210c043802303ae12c443d8837073a0d7c02191ad11864ad44208077107e02b426988f91a9220d4a60842714ee135c5078be9232a2ce2507ca0f1d3d29de6008604941f283c518c62b1749283e94f88a710ed23e62e18bb516be201c8078c35176d134e34c87828963021c011804303ae12c48d684d3256a518c4208077015a20fca6094050bbe1adc96396028bbf2d245e18bc516c22cbc62b900489a7021c01191c103ad12c68d68711108201dc41f804310f602b425881fb0d32230c2f68837256a17bc253835f073a031c8088c95015a530426985c90d6e177c3808f948bbf1c4486d8877084e55ba269cbc3178a2cbc0ec903f1b7112c6388884100ee02b441f94c1008621ec2588bb7168e2ed477983070e02230c41b8807073a55fc38c89cf11f221da258c84100ee20fc05685c309a62c1c58d8b1d09620c1c9d144d3908201dc2e180ad107e21ec3158ba7168a2e941838ec522522caa0ebc841161a2e1c0eb84d317223c6472e4509862a0ecc44d88770d76264a269cb0d170e397438880ad161a2e1c0fd8e9883af01dc58680ad172a2e1c0218b43060e20fc5c981d70e221dec380862b171207ec34c8b8b0bda172425390da83af02b402192130bbe2e42011c08724261d4c05682d509a6008c5078b228047021c16a91c109a6484c3a9874710f620dc42080ad03ae2f8c5ca8b531086010c011920d0ef214220ebc0ad107e0b5426992130ea6075c42192e883af470426992130e8e02b451887cd0ebe4fec5a78b430836075a518d2130ea602b4507c84328190b5643d883706be484c3a98747015a0b5482a883f2982283c4218043256a109c5b58b692ade2cfc5b38b251c322a7c7454a0f815a20fcac048f9988e37fc32395d085ab21ec41b835f24261d4c0568843107e010ca608f5f1cc22e4c5ca8b5b16520c3461a41e98d6e21da043c2d5010e4be40f490aa810f07a40438bdf01523a22043c2d5010e4cec16a808720ce31aa043c1e917760b5405480770b86021c5f38b3d02a22d5c47c8b6f060a3f447c548f9867a07a416a815116ae021c5f394d317e22cf45dd80a900ee170c36b84f314fa3f440ce88f91a1238f467194af228a12b474e8af111862e6247cc6ff13ba27e47388f4b10da21bc35d8c03118a37b416f89912a1d21d654582b913250c06180819e85ab29dc0f4c87503d20b54044874d1e0121d60f482d5010e2eac9e1878313fa3c043a7808717564f0c0f482d50f0627f4a828697043a135cb0e8be716de1bfc5908b3d06de081447c830d170a211c6dd946513ca21d44a286ad204e0d324fec8872bce046c41948f983d22dbc1028b2106de2eac9e18783010e2f9c37f8b992a0a472434b8943043a30cc72641e985aa2c840f48bdf110a33fc5d58a0f05aa07a45ef888500262cf40438be719fe230c5cc8fb329a62d5c41980bf094e5544643916b13b2181449d86ad146223e45c241e985aa2c8436b863128fe508c5d5874d03d2042c9b788f9908e4ef20f4c6d705aa51fca11874d021633fc0f488492d891b9665486e48f1f2a9438d46e5918a4182180c8bf11e90b5604386e505aa2cf45f38fd10602230c8d68b6f0cb22d5a180c3011fdd1b9616a80870dca13cc9e2875903f65ac2372c2d5167a021c5f3830117322fc403b8fd10f1e34b43728e6317911e3e7028bf105be3f4470789fb1d123eac5458ded0ffa23143c791328dcb3f4477745858b4a01844ca42d585aa161499d8c6a8b0b0b5404393c503f6508ca8242d5810e2c841ce8ed905aa2eaa180c0870b0a5c8437283012aba1d4cb27430186022124a4c46598dfe52f44d24301908a1b945ef80870cb20c04a7546598f7e042c01a88490bda196400846e5810e3f4471a86e5108a1efc01a9327196231ac1c795a08dcb021c7c34585810e2c8427982d5a87e46040fd8a0e83d35264442936e810f021c71893c4839b464c6584087810e1d046338584810f021c5dd8e3113f9021e5f88e311756) (ReplayFast.packedGroup 6 0x37b422b879312fa065458d440f85664f020a8cfa713dd01ee054815100f6103a17ecb5f281608662108b0080f700f45c4807b007a2e2417e803d165a0c643f994b11c3a515203dc03d1d5201ec3e78d650431103e01e884d21f6486c01e8bb301522ebc0a886730cea2e2452e8b2d1c0a2b1c1b0c97d05bb2a2c7d588c482a300f40548baf17120f7452e8319109a36745148e7f1c1e2a2c7d581510e2243ec44292f917360b740098b2d2afe0dd46a0920113fd0b766ce8a2f116228a44a0803d14ba2d7c5628a3f276210841b093751f69054601e8bb302a23aa45db87cf0efa3984a3b8bb482a336745158e69007a05445d982dd05fb3aa45db42dd807a1f3c4378ded08422cb410cd5ed16bd054601e8a5d109a1c444b890fb110a2c440a88cff173505461ee8a29126a4c241bb8e7f1c321bfc51788b10e2e2a146e384a903b6074c44b8925136a25f202ac2dd0f2900f602a82fd235a00f40a8840f0431126e5c58bc116c22cbc1e68369112100f63898151081e166c0a88e0d0baa02a403b866f02a200f465a8e5125ba010c42388a8807b01547fb890f13ba1f3c4378e61082a010c82681ff007a373424d403d80aa17541c78ae3039605448dc85d5015201dc3378055071e2b8c0e58d4d1a9600f2389c151081e38342cd85d5015201dc3378055081e3fdc4f388471ce6010a207c2fd1d5201546bf840e858301c4160440f881e054402a82fd110a345c38985af002e059c4078e7f102a20d44238fc728ba2264af4483585fa175402a80a900ee221468b8713081e16bc00b816711f2203c40a9263196a250441b835f1d3605440218f5f14d642f4a77481585d6211c40782fd00aa221474d89410baa02a403b85c302a2010c53595bb0dfe18ac47e830d1611203e2ea80a900ee19bc514926323fe368c146884700863d7c7dd849d079a0f5c67087970fca295465c4713881e0bf4442815122ea19b436591f48cdb005c36496d0881f01546bf8093012e015417e888502a223e468b840f0d5a18148598606881f20544238f548437058437e40f9864a24c449c8dff115e1c4c2f4405582a2175407c8bf918d659f403b866f0b86086c02a82fd110a004c07c8151081e28a44d18935207207643368b0f026a230c706466d95e218ac6118fa4881f01dc3378da31c8251da10dc15101f2086642693a92bfd015617e805511123b1410c82fd00aa03e40a887591961086602a88cb043204ce0998c5716450866b3e807702a203e42ea821b145208642e185d511fa5d541828a82843703e402a8151119659f403b85c324c647fc146821b15061754111866d2eaa0c146ff88fb1056273c619894523ae40e469e840f134919b62ea8bf88437175407c815104331bfc5fc405585fa086c33680f9109a17547c780a902a221342ea807700aa086465a8e0d1aae20d2336c0f9109a4b8417e821b910a463207cc84d0baa0bf4b3e80770cde03e43368ea911e650147c7821b101e560435694f50c0a135c73b421b81f219b417e88f3280a22b43a4967d00ee19bc10d88470e56010ca7492b51ebe072c2ba8cb51a8a2cfa479c2fd1d5203e4b3e80770cde356c42391d10d761ae44798a2923fe2144a559581051a0f94a59842d118a28c453a8d9b17d128c60b68e512bed23ce17e81510cda21342ea967d00ee03e47548d5b108e53048e886ad0c0e181426b866f1c1e389c2cd8e23111223cca43863929aa04042cc86f32316360caf9929491e7166c2e18813060a1df45188e9e915328c458d466d85fa3aa4b3e81511f0205443368cf881f323cc3a4967d00ee054417e85d511864c64635923b0e82054407c859b963a18ac5d340f9933228bc4588a2b1cd228a449a83dd0e921d043378151195a211ca60928301f222a416f91a30846109473787fd08ae1e4c5d28b1b0b360654afb40f981f22c12656c15100864a8c8718b0498d7054454148f3acfa01dc33782fd11e6319c41c95ed06be31ac5918b4316a60b7c6568847008653a4a3c841b247132b65a994c116a252ac7618e6e98d70bf463388f310720d7caf68151033a010c42394c101f22c145868b1d270e2c6a07cc66f0b86035407c83dd13321dac437886d145228ac413830b0612108c21286b9134627b44c98af10bd2226c315848f174e4e245d24a839c022d1247cd17502a3175447c884d05fa31ac6b58ea90baa05440ad933b1f1e19bc54194e91ca21866423861895070bf442685d518d61d1c754815b1ad64cec0a8866f17f6170c7c78f3906be28a44d189351a022a0c1828421161a576406a8cac95070bf46358ea90baa056c4268d6b267605443a3866f17f628a449a89a30b862d6c58480d5195a04d210cca8304322c4c58697251611086633780d5254a4ec410c4c6b85fa4be4635804305fa21342ea81511a06419c0ce92e09a0731ac0218dcf033a31ac6e785d5015201dc426815128f2340c8ff4dcf8baa2134970815199ca0542635c2fd25f221342ea82fd18ca02a403b866f18d6419c970947b1b3a0f74681ca29126a340a6abc30508423cba681d33b27fe4924b0a4c6b909a175417e8c65015201dc33785c309e61b5c42382eb25c23f1c63588c32a424ffa635c84d25c20baca3d8f5d18d6373c59c4c6b9b3a28ac7348c8505be25c445484a5084a108c6f68fab118a1ff43c9913298cb)))) (q (q (q (ReplayFast.packedGroup 6 0x5aca396c9f52ece0cbc3c18a7b0e5a4c1cb36472d93ea5d9c5ae8b0925e25aca197c839017e17c4197872c8a2727d43a7804d1462213401180ad0a2528c642680232d6d12a625487168e9f1d3c5b28023243621349ff82ef1fee004c59f474f94621d3c51f8b6f19ca0d8c59f474f873a1d3c41c4a3fa14e2d72518c9f51612038cb1849f596be2c2401e80230c4e2d923a7c74f0e920e7464d93fe93df13ac87849ad91fa26b24f3d0412b7d27868ac8bb8936b5394ac34969936e28a44fa493998da2a3247ccd130fe923ce3168bae91c716bc2da888b0b3e4d04640817d0352347cb4948d9870e20ba454c383040a20bc60b8ac288f70f8423d48758f263a0a41ac38720d9203e509908515322d2a323cb1516f20dcc2668427061a3c3463b40198032008a2a0c085125513f62db887f0d321bf406f883f080617bc0d480a700e6150479344578e8613242db82b90a2e07bc02642b9a5e243720e8c38b0b6a16bc9149018833316dc8ed81939fda3ab2091c62f2bc90366445874505f2583491f40af82d2004c436831906c6009c021931900ee211c8568d9d145e22c451689cb145239fc43687c910e2109415c83dd007a474467a8e0723d2231449280af00b6017409c819916061b8422b85990dca13f416880d90e824da206ccfaf05d63f1c0ec871c815f21d446c88e71b3a28b44e58a2312d628a449a8871084a0ae41ee80af00120c2409183230642194c06c81d1032502be6ce8a2312d621c421282b907ba21d446488e7151a1944057876b0616048a1b1c013109a05a418c803d2846203c32388350d5a026c3028607017e1e0c24f80eb0ace198c51f84cf195e1d241b196a2906b004c0b48d552d6d203e0548b5f2d563552323c84d00261d4c4198893284605a4407809b0c8e010cbb388471aaa1352407c84d00261d4c419889328465b6c1af816910be211c50282eb1f3613521b5c1ef21d105a600981690b36203c5c58319007a2e2441a884d2d362e3c1cf885f108e2e4c782884906d520d601e8b89109a2e3c18c9423004e010c4238b93106a4304bb38da2906b212499c48158cfa3b7a407c0130e7f58dc5c74647909a0c641d3802728463d522cdcb8700262e3c1bac63116190d8e424885e82d32e54426803d1712004c5c7947b11264e6c5c388330e92001c021816916b60c141b185ed0cc650221b1c84d28f600f45c4958906e905a63188fa48027213400c8363002651ec1188169170d08c6af68af91fa905a600c801300f60d8c426947b2bda06740218849108e2e4c5ca8d73024a1df484784f317fa3eb484841259c1e3b748e8401386c6006452a8ea9110a004c97c8b911f4a2ca45c381d9008e05a41188b93024a1f644e78c5f10ee397c6ed86ad1cf22e2a118c885106e0d7c0ec86ff108a211c03b804305660c1c547890f13ba24c41168cd71e9625246ff820113564fc20b4c885106e0d7c0098b291d522e440ec8319046205a43ec911d1726211ca3c4231910a004c97c8b8716523e94023883706be3aa45c881d90dfe1fcc8818799108e010c15984290856243c4ee823119ae0b920b4c88500264be45c38b291f4a011c41b835f1d522e440ec86ff067a295470c89cf13ae276462f8c4711c6245c49d8e5f19ae400439b8f4b04622a3c9048b8b09ae1364601804329ce05cc0b4884700ee04545c980c9189a584c44b851f04f625f21b1c01900f62d6c2cd8b2906c6191c3f98ea91722301c1f18c188c8f00645ad859b060a01ec426947b033a010c42483759ae6211c1ba459b80322d6c182807b0632213490d8b9528f605044568b930efa0dd46b9912f1092031c54b43759726423c5ca8a5523a21adc5c587070d5a1aec35c8edd0c0a383c47e84d70e7e173c2e889188033166c1ba80190c8e221441b835f108a203ca3b807708360c1c7c491f112fe2cbc53081d915f9203e323888500f620cc97c859b06ea0c6405f955122d6211c3028e530085191e2cd8019033a51da00cc37500f60c64426921b0c8e4cec9ff95ff115a0c14210886f0f9e29d400c89692a3d191e03d921b0b360dd442681fb108a04ec4238ca48b370dd403d884d0b36486c2adcfdf2b024744210855b0275166e1ba82eb181628a47078e7f0632166c97c8f5d12e254222cdc59b1c322cdcb5d966a8b372f84b5d93e88ab74ffc99d81fa86eb01ec1ba855b02831d244f081408ab70dd4af68ea90ab622e4ac0455b87ba01ec75483752bda166c38394c1063222b436b877d29a235947308a29145628bc5268b09008624d44f688b126124dc44248f592af25a1c2ad85230a42191c31f899325660c2444d459ba9ea56021bac07b1d520f7418c819d008621246b9884729820dd42cd880f166e0b7c02a91b30f262a2c7d58c1b2d0e21b4afb8bc30d5a04e484c480fa9a252c45148e0f18365aec597459b80f63aa40ce80430632212442383751ae60f7453a8be92632414438987951c1e166a3cac42520451c4e1ee8a291b3a214c16e86751b35166e49a8707167229d42f790dd018e2e9c1918ddb19ae13644ff43759d5253040ce8043109235cc33192f11b3a21bc4368279145228ac517842508461ab435b86b91222383c73489ed11620b744c9891b06ea2f14b5d8be886eb0dd45978b370c0a1df4383961309ae45f439f437587ba0dd46a782df2962) (ReplayFast.packedGroup 6 0x1df403b800317a511a64fe8a3e8503220c64f96fb090206a4140426d80ee2f4c05e8b4b129e105405e8b4b0dae01dc5e9846917aa09b479a8bd10b5e16dc91483e7173e2d8c5bc8c55001e24fc1b391cf0c3a31da136c41504da34045e8426d80ee2f4c2348bd504da105405e8b4b0dae50b43bc882f1426284465a8c152cee21bc2198b63060a475cac28f15155631da234c26d110611a479a8bd1285a064c278d60b1a0d11a620a807717a634045e885b7086f2e7c21ac63516290f9e21a9702850b42146b0426d84da166415f807717a602f45a5828505f216bc40b88111662005c96b843717aa15f45bc428585a201dc5e9876717a109b66f8846708d21bea0bac07717a627f44178a131a122f346e38cb514ca2f3c1758da31b6e218493440bd850a2f44445851d13fa01dc5e980bd16c607444178a13196a09b417c8175285a20d4093895b082a06a48118eb1179d09b628e80bd0b022d8a093c2f9072e120205ec0bd00ee2f4c28e828517a227f441781751662049c58a4175872e13c2093c07717a614744fe882f143230cc1428bd1017a1f2443686ad1116305c5cf85b724ee1fa409340bd82ea0a145e8807717a609b458a80bd0b6e2b9a05ec07717a614744fe882f14220a145e886d7142632d441a8647074e2c5450c8c33089650b43bc8e2f10a602f45e68efb0f3e2cc4093ce8d179d02f60a68d090632299462d81cb05122ae41f38ef912a2209441387050e06239444b812701da504c05e4835878e4d0442985b50ef250b2136c28517a209b45cf82f916620b4403b8bd30a3a27f44178a1919822c5410288348f871e5c4c0426d850a2f4417c8b3105e20bdc03b8bd30a3a27f44178a191866222c2db826d00761bec0d481a71d1a01cc00b8bcf0a5a13a42cb426d80ee2f4c5478b1482eb01dc5e9851d050a2f44217887102ea21bc3e4816713fa20bc5088c151f9e0d345bc81ff11321f0c00b843504da53ea44cd023179d218644c8dd08f8714741428bd1085e21c404b817513fa3f3c5bc83eb069a21bc3e4888b040a2cc417c895b185a06a4758470fa4e228e2142c51d00ee2f4c4fe86d714ca20bc4b88d010f9e284c6788bcd10da32d40bb870f16c60e2c60c8b7908521f0c56a8baf142a1fe483e8b9f050a2f3a3e1c9fd00ee2f4c4178a1918661af4611470f8a3a25c45e6904511b22de228ecbd50a3a1a145b1883f179e01dc5e9840110862de463583328a3b2f5444184010e1e21a428e8bca8e1f31b441f8861053e1c3c3e1856915f2315e2f68bae8e1f0a7c636886111061c3c62b8d071cda36945b181a9071607449c883c1007656e262bc83f179e01dc5e9884316f2315c387c40112b607b43874c6d907e2f3c44184010dae01dc5e9884318da07cc0f88ead0fae5d040d487b12eba0d7c1c58b630c8e33ba636c84316f2100403b8bd30d0a0ccc5b18c6b872e315eb3d8b308faf01cc75687d6984734043e78415085621b41aa8a3903fe281a323cb79182a01dc5e98647061a473a60cc8471ed116062c08bcb95f22eba2c0c58116292b0e5618bca8b0301dc5e98a150b012ff62728cda977b0e2c914847f2e2e05ec0498c4906b528561c58f7513fa01dc5e98bfd24860ccc58a804d177a507475b8073011a39b45e68297182e2e7c25d85ed0cc628545e881d1285a5b84b4c9018982f01dc31a8bd2977b1a5c58a8077177a2f4a5fec07717a60ff49a092f1162a2ef62f684c515cf18d45cf4a8f8c422ef24fec07717a62b9c03b8bd313fa2d8c1b98b1493fb2a5c5478af9175e27f45c6835f2d721a5c5fc8dd703c608441998bfd20fa4224bb282ed26612ff6b4b8a97151e2be45d789fd171a0d7c03b8bd3162a0dcc1c38b6316622c06b5c869703a2222c7f586f31602117469f8bf9997a154a5b0c3310bdd2c06b5c82f9090248a4ae0956a93fb01dc4fe8bd295ab45bc4628ad495f301dc5188bd289e31f242784ae796620e1c58a4ac58dfe39c45fa4ac380ee18cc5e94a9780ee2f4c4a78b4a91b33bec5988b1500ee2f4c31a862d11b22e7c5d78a130992437465a970926ba198cb258e51179d153e03b8bd3105e284c65a8a650f9e2144646854f1b892a3e5e58077217d2a160078d60950724941714a6b8e16227a51fc077105e2f4a518c62d162927f61c28b1493eb00f40434969887212123a7c39722f11cb60378f9881bb17b42f784c501ba01ca15bc6ff1a560adc84d45138ce625a20b5c16b00462dbc3a7851320aa210cbb0451382d62dbc0118513195e4aba289c16b10822dba0b5c72d0a2621349ff888519fe2d7458489f513fa05ac33187832c5127f63968513109a4ffc4428cff16ba27d4af584d593fa1e0a0b5c72d0a2621349ff888519fe2d744fa883706be13545b3874f164a1bfc5848a4d16b62b1c4238b591ebe3e24730924119862b7c3f18a29145e05ac73f88b11b8e0a0a396c51313ea21349ff84d516ce1d3c5928b09149a2d94b5a8b5d01122d6c7748ac71c0a51dc5738f888a2727d4584976716ba58a4396874116d61f3c2898847093a27d4518976716ba2c248d696b28a2728c4396874116d61f3c2898b6f0e9e2c944fa976716d252cc7d68ded275e46b45ad4a318a262dbc396874116d627d43a797670f06198c6ad884716d2496451a472d93ea1d3cbb38b5d161220e4396839f1962)) (q (ReplayFast.packedGroup 6 0x3eb45df43a9812201dc00d8741087a0ea48568bd90e0e2c5c5d08b8f14d221340859423169a2ccc1ee90510f2a1c4c49a8e0f261240042a9443d8e8228121d4c741021601dc3578669015e2a92048c8c300ee004c04895ed1d520ea45a190b716a62c8c42382df10262d443fb8fad1f3d0ea600d838f07524bc4b8d934f01c24d721d4c0711f7d024600d88c3002602444268077169e2e447d984a517c60ea459a887b1cc637b4a8f8fad108e2f821d4cb4f1f664cec02981fb1632187ca8f40918036230c4268711108e024490d855b185102463888847003601dc7e388c300260bac0488fb325f22d445a28b070932581a048c01b1186211c0098711109a4b8441a810b2a3e1d647bb83a925ca0fcc00b843d012120d6a608c1a8037211c41a8843010e00f459680a91132112c46c88f911e6006c87d48f9807a221468b8013168d23ce01e8b9b176a2edc226877d05be2c446f691a31d8e27ec5a383c712220e3c491833291b3021c01e96ab007a4fb244cc843010e00f45da80a91712230cb558f02906b210c043803d068220d4a118b89110a3a6c430c019168d20d6043803d2bda43ea412c02900560ca2407c04317052016291851f19b9037675780dc90070bd4151414983b2470c41e83210292280a301c35915b600921f8ca0106160fc2227c20d036e00346d7427b843e180a07ac41b1512113c473898104f64432004cce1061a02d400480f48f7b0c2c44f47ad8e721cf438484e28e2b0ad4601470581da2a72323c42d21ad11fe1c58ca708fe03fcb8b4077962a01dc561455395da1cda05ec5b72da101de03b8bd3146202f221bc73d06d71c2c84d43039202077a05ec07717a602f421b40d9a5e2037205ec6d701b22f441b58bcd0dfe0c0c05e855317a90c0e5e68bd1107e0c0a06ecad301b902f605e88432e9634021b5c07717a603645e88baf06d61de432387bd0f562f540018bce8c8f0ae45d7436b8572132405e8b8d00ee2f4c1b58b3107061cbc05e8b8d00ee2f4c0e581f3169644c48908e3f17aa031c50983dd15d50dae3a5836a81b32ebc3238bcd0e8613246048bcf0b6e143426b80d901be2f544fe807717a620bc50c8c331bb5191e06c8baf01be2f544fe807717a602f45c686d714ca1bfc4178a13196a154c32388531c721e643cb89b11dae211cba546478dae02f406c8baf01be2f5437f8553171a0f346a9455380ee2f4c4fe882f142632d4684871114ca2f3c6d192691b6e3be46e8454f811a0e9227ecad30aa510d640d86e91039036605e86ad10da21c4ba588471f9102f606c80bd0d5a38421f8c5cd131d0aae038806f26b902f61558bd509fa02f421a8bd10efa2f3c4fe8bd100ee2f4c532884716f2203c41742ab855610d45e8807717a602f45a58883162a0dfc3828869206a0f1c1f88b79060e18b45d7883f26b6191a155c07717a602f45a582ab129e28fa155c77909fa2f5421a8bd101b21f2405e8b4b0896284c50c854f1a1239a40d487ad19762f3c5e68db91bc645cc3f687f724e205dc15585410cb5153e3bc84fd17aa220c21a8bd101b21f2450c8e6911f2220c21a8bd10d3e3ab43d682a1179e10548b944fd886a2f4406c87c9017a2d2c36b89fd00ee2f4c717882f1426286465a8e69207a214c1f2854e886b036444584351006062c5ea84fd0cc61c520c5c803100a222c3db8d07193e1a7c0d484850df20b340c58595002d13f64fe84350ef201dc7178bd2886b209433184fd17aa10d45cf85b7111602f45a58835142632d40078b7917964bc417b885110461d0c43d483580ee2f4c05e8b4b086a2e7c96c8fb71661209621a8b9f0b6e222c38ac0d90f924c8227ec07717a602f421a8b9f162a13f4479470580ee2f4c34c8a31175d16664458f25206910d603b843517a5147617c871489e33f3c78680ed123111a60bb826d856a28e206cc0bd169613c45ea80d90e0a2f3a06cc4f117aa036423441758b6e1d0c40c40d984da14745e8859902ea036459884f117aa02f45a5844b1426286400787b39866179e9cb87071ce23a348118f0302ee300a0bac4f117aa1b5c5e685e7173e1ecc5e7870102e91ece05e8b4b09e22f54382c4691426003c6a945e78a3a2f442788bd5017a2d2c01f8b310e0a284c684800f0bce42ec5bc476781860d72382c0bd169601dc7db8bd28b3313c45ea851d17a202f45a585990b6a0fec5bc800f142611a22ccc3c70a3a2f4444585990ef2018c3828bcd2c1603da382c51d17a201dc5e98705166200fc21b470589e22f544fe80bd1696076488e4599878e14745e884f117aa27f4445807717a6207c2398e390cc61bf2278c26d0a3a2f44381888b0e0a13c42cc86eb10221212278c7050a3a2f44445819309e221a2382c51d17a2222c64f869d0b6a1edc40f84730df91c0e4458703193e1a742da87b70df211cc40f4703911616042cc8d0710223bd22ccc5b511164b5c81a881729f11606445819310d256e4683451d8a3a2f544218581017a2a5a2c0cb790fe602f45a5819d0b0216645b18581179e09b403b8bd31b1607fc4178c8f1b99191e5e7807717a62f34380877b232e441c6f284a71576315a2cccb7920ae2f3a2c0c51d107e2f5228ec51d017a2994234880f1aa5153e03b8bd313fa2994436886f0a9e1ecc2c0454f93fa1a042a745819302044c646451d979e) (ReplayFast.packedGroup 6 0x3aa44428013106e05a40b592b71a2e55448b58b431ca618120b4d21b1d524be400d804300460cf418684271a8a1e0c65a86630d2e087426b801b00860c344268cc31f7652d459486ff040a333c83c4153867a3ba4056801b00860c342138d45196a0cf43c18663296a5abc05680870036330c0214125906e20cc1cd87830e92046c05f407b969a003c49f4053808e41ea00dc05300f6054c00d812501123cc2092c01b108e049495f8b1a824b186c00dc07b02a6075c092801b02d605ec1828053108e2efc5ec8b330e0e02245d09623162d054e02981251086054a03dc12502f601ec029884717162e4c0b48b8f010e02b46ec8b9483af049403d805303ae021c04f873f1715075e092817b00f6014c423884d02d20bbc4659424824b05ec011801311123b144248077004605ec00981d71962014c423801b02d609bc2e48bc3165e3ef432c8e8d17821d040928bc484df008c0bd8013003605ac1828053108e09bc7e388fb18660a4404495311d1a59aa148c84d02764742137c077004605ec0098cb11112006c0b5830500a6211c3a08fd52982556415d8e150d6e1c1c5e141d7804600f40bd801b02d60c14029884701523b349f992f91a9105ee03d817b00a62e2c423884900ee1adcab3417b82f6014c42391ad16922d4478181c58d6e04020bdc17b00a607146bf80891dc10716029807b17162d0c0e2891527a1071603b807b171e211c7828b9282f7210c0298153810e026c26840fb838a0a4203dc07b00a602b404380fb0136006c6aa816a81f701ec2258053108e006c0b592f92bd210849e490231f2902be79f825880f7211ca60817a80a7211c00d80fb015e5174029884700f6075caaa80af02a603ec056808705d6006c7e3816b0fb208145c994f506a20da449f834d205255a20ebc0af02a6211c07d807b015a021c1758fc702f612645c9417b803635940b540af82a601ec44380ae82a7211c07d807b015a021c01e801b00a63f1c0b580a91e562ebc52e8bb5165a2ecc73589a526662ec44ee91ad15b22d1a057c07b19fe03ec00d84d480f7075c42380fb00f6006c0b595ef28b901ee42180fb010e00f487d80fb108e1efc04394c100a6006c0b5807b19624c7403b80af190a3f1c4b889a5024a2f82057c0fb108e50ec0438fc717d212645f1407b81f602bc080405381f601ec071805302a6211c629826e815f211ca6080ae82a703ec03d8053108e038c04382eb0036232caab88ad02a60406424807680a7038c043921b03f613cc833801300a501ee07d855306820404011807b109a2d1caab90fa8203154c1a08b89015201dc5d8801b0d4a05aa07dc0fb020205ec1a0887913e905ee07d80a9108e006c0bd832d0aa605ec07d80a900ee211c00d816b176a2cb45db865f13ba32d40eb8bb71e2e2ec20bdc0fb015201dc423801b065e05aa080c0fb015201dc423801b02d605ec080832f804600f47548bb527fa2cb45db8f2b024a2692080c10101f6324a196c0ad010e1cc4b5593ec82f703ec00d817a820303ec00d810102f721e427b8087007a0d8c5a341019e7203ec0548077108e006c1cf884318ca021c01e8f07176103ee07d84c30be22acc423801b014e185ca6081011a1a4bd2080c0fb09862acc2f880a72ece0cbc424884321a200844238093088604043039533030a0cb2080c093012a2124bb38ab30c2e210c2f888470036392c0bd818902020cb63538f4f087a09c439783310789040697892fb106237ea07dc01b01f65d9caa48101012a06240c0c4ed0c09054e00d884702d6054c7cd816882a74aec94240fb82a6211c00d8181296e03ec89085f10bde0cb4036869502c61a6c7bc809704e20f1420a8447069620cc23288388697211c3a09580865b0604a5b96d900e64d540c094b72db2212403b85ef0cc617c489080fb01d6054c00d832d0ab61d0439287211086021cb648ed10696004c20e434b8036021c42394c100e609e40b5888907f6487441b803b002e0d7c30294290ade135c1e282510696204c2ae877d1c2e2cda2aecbe916722bcc6ed434b906e0d7c043855d003605ac182844b108e5304436886f10a21aec2168a29145602144a08e0f1cd224ac1a585911bb62fa22c8c7f7040a196a2aec84729822d443838771118e28d22adc8391e6e0e7c65896c8865b211c00d816b01c60bbc04396c900264aecb00886e8303181c30485912ece13b20a9c1530182030c890832c82a7054c424818126e60614303437586ea2e1a2a9c03d03ad12964949164887b15acae043a982b217ba161cc911715071e2b5855d0eed02be73591808123166c5a1401b9092075c00d8091015e0e4c219926d1a4a30641d48f831e72211c16181c7078603fc05f84cb07f60f149b9815382a6055c2f743c381364742161c0af0726006c1d48f3901223494936884718b2306421982c3042e025c04983c31ef202fa1e1d21925de0f14a5b83ed18410b0e16183c304e2085c03695c902f606b21d4c0af00360cf41d488470c1d0ea6048884d04df09bc26840af8752024403b801b108e10f425286af00ee2134334886d015e4aec781838f16365a6c31895e4894b3f1c1758bd709322f6221ec821109a21b4856843d071e5a6c96595e4887b01dc334886d015e4aea1d4c847109a02441d488931dc601dc6658bdb171e2f6459989c91cc6))) (q (q (ReplayFast.packedGroup 6 0x5ee0438013112605ec0eb81410071075e00d804300f6211403b8ddf11d9064600d8f5482f7006c009839b071e00e404d8f5482d319ac333865282a71dc4817876e828f006c03d80770d5e3d5209dc08700f619a4774816b0026006c0219527082e37cc6614105810e00f4009801b00865214b40407b8036010c0098b8f028e041409d8013171e01ec599838114d2006c02180ad010e00f41e68bb102a6106c01c8027071e05acbb392fd061a285c9da8bd710de0b64229962f0fc606443cb828282a7004c05680870136004c00d8a0f0085041609d8013020a2efc0a98bdb015a5a6cb1a41538026041400d8043171e106c3f99436820b006c0218013171e01ec0828147a0623982082c013015a5a6c01c407b802601ec08281411db2545a0a0c013121904160098105010e02b45ed8b8f072a39d40b5410580260e5403d801b007a2ec442f80130036010c1cd8b4d001e258c49f839502d60d7c0a08bd702762e3c5ed878d1b520414929414180f6004c00d804310f21d2404388392bda32641af816b2cba4eac5a6800f1a8904160828dc080f7051c0a080ad010e004c5df801b00860e541cd807b2d85051e7048141802605045df813b0c3e4cec5d041418026006cb2e94368277004c58b40f580260246927954a8073014401c87410036010c41c801301ea009a028c013192500e60568087007a004c74880ad002600e400d8043010e04ec41c809100a2258c51a901f108a01dc0a38fab028229a45998b8f162e283c56383cd08362a2c35682830c0a150c8b58ab68283006c0218ddf06e9014600d8043010e004c6848cb500a2533c20d954f0dfe34f45c78dc723d2270a028ccb50026006c021808702821d7c4228c6900ee03fc0a380510cd2330c85c94b480a3006c02186ff06a21e5c65a80a51a1234f403b894b00262e3cada8e05079a01443318675124217b44be84a71ef21c6c2b78559118a047c1de414797225c147c4414185d63f1c1a893da8123004c048413b8072004c07ac38f0123054c0b540398026006600d86768027008c01e80190072004c5a38023007a213490d8ff721f5004e00980228073008c01e80191712218400c8023007a2cb400d804317120f3420d8a5d109a0c646328b9b16220e040238039176e224416f92db122611444b2896312ce244465a8e691bea330c43a81af03c202a448280770cea230201cc019004600f45968b8916220e0400d8043079a106c52e8ea911f202a45d9816b00ee570c6b28205158e25043f1962f12ca1e5c54582828033006c021802300323aa4442921b106620dc67f835f00723ecc0b58f5f02d2024449f89411a1232d44b28ebb19c21ab4008807712fe1adc35d80a50dfe2cbc5c58a61173a2c4c6e383cd0505024600d804302d60c346158fcf20ee54ba01cc019110a20dc1af8cff0046004c90d801b00862d0c73092bb02f63b8200cc01900720244011801b008604ecaf692b51ebe05ac45680f51a8a0acca3c8cb5109a0504b26413b803200e4048821c81eb008c00d9479109a010c5c58a6116922c4c16182b31592041468e4091804621346728ff703f6547a01cc023109a006401c8ff719ca5c8430f96148073087400c801b2bda3d7c0a388452b01006600d80430122067400c801b2086010a00cc019012203d409d87d32872006c021841b0072042c8c98147a3e201da01cc01b0086008c1e6841b02d63ba4186902d235d006607a813b003200e403b9193028e042c59781d717890066048801b27ae08c400c8b228463006c0218023012204ec2078b492632008c00d8043282205ec5a840398c76006c021809101ea04ec11880391ce62f12118c01b0086024420d813b1dd208c45e2817b2b0108c600d804302d60c34774802301220f3420d813b03ae2cbc0bd8d45275a2cda0ebc01b008605ac01191890123075c048807683af2e5407a801b0086464c0ce8b432e12042c9a6816b20ae2e4a0a3c01b29ce4494685409182762e1c07a801b0c7630945c580911ebe5daa048c023012200e6011884d00365c249ae80711da200e442540f5804653c407a81470036010c137802281eb051c09d81fb00362ce407a946f27ad051e09d835f2b5104ee011884d03ae04eca3d8147190a0e04b0a4147963a0e0459c413b8462075c00d8043004621340a3883928f6106c437958110e21f2435680110276181430393f909ce2a1c2f692f10d2e079c133922d2e2509be1e6841b190a22449b341478462006c0218023071e3d7c0a3826f079a5daa0a3c01b008608c41c7816b061a3d7c0eb8023163a29d459c8b95079a03d49da8d4508a637f465a8d65032249e495687e30aae0a0a07ac01b0086008c5ca83cd14ea05ac7af8bc5088224fc4a08cb51296259493c92ad144e114c75a91f10aae051c07a426f803608c41c78f5f02d6075c0218023052209bc24d42918036010c118838f02d60c340eb8023109a4ed4a3d9245190909be148826f160a2cd4266859d1ee10a465868b91099a1e34b16426f9122491458c900712c908c60eb821d8046213400992e083af008c377801304622fea0bdc17b03f6075cb84935d00e23b4401c934d2c96416c3c18ffd1062370a01cd70926ba07cc7bb838f02161c8cb7284590072099c0e486f5042a00ea0ebc01b00860674827417b8036010c0118c6725f2) (ReplayFast.packedGroup 6 0x4459d423180222f72116c01114f108760088b9683f7004444a41d780222faa0e6c011074106460088b6c82f700445f74171802222320b5c01117e5056e0088ba8828f00445e3414180222ee209dc01116a904960088b1e823700443ae411780221d5207ac01117c9038e0088756817f00443ad40b99a122bea056ca5d0c26298204dc64f0caa05c405c408b80222a8a044c01106da2db4b378b96810f0044a23407b80223d22032c0111c1e33c44178a7e80a3004435540439f8e20bc50988c70ee22cdc5f091c316a100f60088bf317d64c545f240358b621442011c011277d006e0088f9c8033129c0454013802229e45c18beb02420474402401180a2004c0118035235a0e6400c84f30036010c01e821f01121d64056808700ca1ab404d807b0c0a00445ed9031224a3a9c070904510de05ac20a8eb7209a212c03884cb0f524a34839406580ca01440098023235a006467a932a815b00d4011801310fa02a6200809f9a463452044c01327be008a032c01300460e6441c8051163a004c01191ad015a2c5a01ec013004600f482a80510046004c58280652c2900f60098023235a006401e8631166500f60098023073200f441b8051235a006408b8631230101963a4847480a3004c6bf8022807b004c82a8022806b00642798c93004646b400940238026006c021803d1196008c7548026804700f400988871066004c011803d0152232c00d8043006a1a240134035804602a4420801909e617bc2f680351d2621148ce80a6807b008c4228023015200f4044805100c90226054801909e6004c0e683af1961019601188410786021a01ed1d10046004c42080870dae02a400d86ad0136004441c94190726356a01ccd091a1e349c3f68cc71b56074c66e40238046004c01c91c128fe1b5c00d804305fe008c00c86312c2900e600d802302d601dca478042804700e401e802317620146009801b008601448e08c7928fe4604177936280a3006c021816b084e4eac5a6801909e6004c58b80bf0f060d9482d85eb01d63dec1a482ef127e250c0078c33010e20fc6c24023807201440328023109a004c444801b0fe64942032c0391622006c0218023168e003c48783d3060e004c44480770032112c5db8ea911963b4c5d98b2d0ff655fc023837b180e24c41168e8b02d637fc10090f512721292028c01311120064279801b008620dc41988c30f060e7405f86970236130ca5d9560807b01dc00c806500a200f2032c0131112221c5df8e6317b5014664a80190036010c011800f127e0c1c2798013118620dc0b5835f073a109c6159558807b53fc00c4039803200f401185d509e6324a00cc0390032004c00d804300a21d1c658808902b60194013408985de004a028c0190026006c0218051119635fc97c802680a3004c044801b0086014404f905505aa009a044c013072647045298051810e00f487d40198026006401c808900a2049407191ad009a03d40a3904d198a050407f8fa30c0a3e4c09d93c6828f0494009804d1a2248a422f92e309d2161ca5f86091e8e3d14a2c414180261f3c66280ff1f463bb209dc8450da2025c2c38c491e8e500a085c84500ed03d600d804302d6109c680801b008605ac213830d002602240719055235a4e6cb0a812516722f8c1029079128630cc695828f09ae3e4a071c1250026022407180131ad64b8408580f4824b004c1ce8ed88217004c00d9363008503d6009801b2222010a071c01b008621340718023004d0146009808901ea415402840f5802635aca8f405180364edc0098043107e470404f85de8073004c01c8ba100a235fc1cc8ba7107202b63e7886d00f71ab435796f300ed014601c8013168a014443e888700f620e400d80431a66001a03dc01b00862d14009805110fa021c007893f00322e74225835f2dd63f82028c01b00862d1401c8013106e0e7400340398026006c0218023118646b4444816b256a2d1441b8b0f084e003c1ce893f20f22caa00cc0130036010c00c80391742008c4618889235a05ac41b8b0f256a2d14213835f001e492a01cc013011200e41c9801b07320e746ad403980263ce441b8c9b1112460200cc019226e004c8e083931e72021c044861b2bfd006601c816a8027014400c80131041014607a81908073006c6b480428033006401c8050803300e407a80ad002600640718893024900e601c80130036010c013807b015a004c3a9941880f702b400d80f500f602a403b86af133903d601c80130036010c07a933b004d03d607a85d500a103d600c839501ea01ec00d804302822e240548ddf00ed03d600c933b01e904165568168815b006c0568087007201ec00c810502d64ad4456817b276a0d8c95441058026508a00cc013003200e60858039073604140a08050820b042c07a4039820a042c09d8087028e00e4009801b0136540a0a3c13b020a004c00d94c11126345c24e413b908201dc0568146821704ec085807682770414009801b00862104672969b06be0e3c0b58f5f03f60c349da9023203d042e09d810b0e9a051e03d801b2d5904ee31d8146820b04ec05481d7107e021c082803d2bb5075e09d807b03ae522a0fdc08702f7004c04d8190827705ec09d81d780260e3c41f969a82f721140a3413b907e075c0bd801b106e345c1cd80391ebe5dac422813b00ed)) (q (ReplayFast.packedGroup 6 0x1d540d3812506de497c4078261185a005c404956b0de51d5e0d4869b0eab121437b841518011d4e44582f7102e4bc4b058ee48493222c3a282f91e1e013c8c882cb049108a6265888b0e4a08a417c8f0f0aa646441668ef484531c940e584cb0986222c0c881d704de081474689e5122e08a440d9191059a121424081a92e160732114c2d105ee08a4039835f2ebe04ca075c1d7020a1c7c1d781910ea61c1c075475389964d041fd880f03ae19642f7923d0d5a11dc2d791411d0a10723a6c61f028d03ae26587a102d64d0409d83fb101e003c4ee893f111606443bc8e550d5a1adc0a3874d01d6182c26b81091b76164c787826e8e9b04ec0c88fcf0e930d94092471f875e0644082877906c60e5436886991b7a210c30d880f04d6109c38f9035080204942da813b06ca41940a3945b0bda416423b471f8c3636f434c85ed10861a6443f85ef018e1c7c3a3c59d20e11c7e40783c7032204ec4568eab0e3e1aa426789310b92127c60a8e1f028d0ebe08287790e8e0d8c07a86d110fe1a646de88430b6e17b42f7815f101e13140f2903520e23bfc10e813b075e09ba3a3c10508ae1b3c898816a8e830e9452744d38e8a3a52082c32b0202203c1de8105089f398410e4105901e041407a844f09a60cac0eb8707077a0504118873102d61b3c33c807f02760b64a4a8a2b0b8e1714436886f13da1ad435984290e7f233c1cd898b28a10cae19581d689a7075c11884d3101e3c1408044d3877a19340eb84d30e630aec78144d3874e0ef422781410462075c0b580270f120e3c1c5822d23d21b6c33c885509a6408a326cc0f032114062138e96889f1404326816a840f1c1c6e68f1124ce081c22740af856202ba2dcc4c30e51140642185b9101e041407a8d23004e140403d464d8d9e041432680f48e47210c0b5472192ee408a351c80f04d60c1c764813a8d1713242f6928d1566348c2b180710d49193e20d870c8c9b1de41db45b9820a16e407a464587163dd49ad8eb68b73006c86e807a877f0ef443643b79cce01ea195cf05046107e6440883a82d31a2c31c8016820b05a408241ad86f604920b4c5d50035041638883630da205043278843101e186c15d81d70f0e1c04118822d0ef20ef40d683c70802327c09d8307247a064443b8415085210ac082892d11fa25b44f5913906561dd41db8656820b1e1c3c28701045a173c2e884a502b604144ee8cd71c8607fc4ac8d8b04dd04164c688c702d21934322810482d326344a583bf0ed2095c0b441ad877a210c40782bb11021c440eb88690d463abc35082f7035a0254049974f1af6464476085b9285e1d442f8923d032213bc57781f8835b22044348eaf05ee1a8c15d81ad21021212327c71106c6193c30d471f82760644456928e8c9f1c441b1864f0e1b210c40746ef951a22f2327c2311bbe0872082c7750c9e095c2e781048dab0cac3ba46d3972a3e145c946d183ae05ec3bd80f48abb157459046cf83ae1df40bd458d8b1a04da366d59516890aa638382a90fb913e638387db191109de3a282f52c86206c13b81ef100509de163827688af115c15c87b509f11b1e4c69427127a0c44402809a881f2d3409d86250c5e103a362c39105f248dc6b384868d870c641bf8475001e2c82358c5c3234247fa355c6050d92006a354c30714bd15463fb85510ff91a9e01d92e3002d196e32c85ec85cf196c173405f80b6017a04dc8290135000e3be80028c7718ec36a46a58c761a9a34ac63b10951a4e31d86d08d2318ec354453f8c764dca00fc63b003d14f631d853e8a7318ec29e41378c7614e2097c63b026d01de09780768a6714cc03b468f8d2201da096c12d00ed1a3634980768a5f14bc03b468b8d9e01da344c6c700ed19de36280768cd71b0c03b46678d1e01da330c68d00ed197e34580768cb31a2403b46398d9a01da295c52b00ed14de29b80768c37210403b44438efa1f2c2d187f513f2231c6c9886d0d6a47a422196130f4e09fc568863880bf015c02f4617904a26ea307c42119d9128600684a08687317c1a144b194f612c2255c71f0955177e62189c289a70f5426945bf872e2c0203ac30700e91676037941a8b3701bc7ed45919da216fa2aecfe702d5156eb20816a84334cfc10c40ad815a08b22a9c7452cb501f63a1807c805b00b4570454f80562b5a28cc03b28f913de015851889df0e2c6f7415d871a5a32031c06302b9135644188e889a341a40b544cda88603d2252c6a119ed06d614581b489371eacb3640cd819a05ea24ccd072e8d11d6386880e88cb3ee409d445fa66a075a22ccabf01e9111e7b7826e888718bc1164441a21e09ba20ec66100ed105e86a8b43070a2c1a207cb471cce2d121bccb5702d60de45cc43c3857e0d7213dc35507160e440134011802209ea1dec011218d0ebe00889e6874b00442a743a3802227821d0c0111b410e7e0089466873b0044358426b802209aa1cdc01118090e6600894fc872b00448a843938022526a1c7c0112a85070600881c086eb004453f436d802259d21b4c0112cbd0d8e008963c86a300445ff434d802256fa1a5c01120e9083e008820e86930044abb432f802213ba196c0110da50bfe008913c85df0044a3042d98022523216ac011262d0b0e0089432857700446be42b380220e8a148c01107490a0e008888e84df) (q (ReplayFast.packedGroup 6 0x16dc3b24015802a17540968105111603ac3bc86630186198475685c305ee085c11386f1024a160415c848106be0e441c5826f027603540e0874301ea076407c82cb860e1c3215cc1a70f9210549148c450baa21dc35b86ab028d089e08280c31d5a0bdc0758015025a222c24296172451085e44588231e761bc410b40c3844e030a126c65f0cce01ca113c363020a1de43a1888b0b6e208c17892d9009a351c0ba4015825a04144458779002a36441b180c30b6e1d0c41184730df5030e2ea81c0802b0ae4082888b01d61de4061801507220be40b1d2d9009e09348c840c38872116c8c84015857203ac0b1810511161de40618819103616bc178846d002a005a061c779020a03ac2ea83af063209bc1de82b9078e222cba7838905e20b2c41180c3024a16dc40780d506f60c1c1918931044e25241c99444871304b40828389002d0ae615c85d50e860702113c26f060e089c49b89ed1866075c383815b05d2170c2e385c509f24e5c1de873e875f222c09d838b03a22b8c91880fb18910e2644590a085d303541bd86a8857304b4082888b06c634e464f4163825a041415c85af0ee61de408282b9028e058c17487551b220d8a174c5af11163cec40c82f70b2601cc2b3850d0c210ae60eb870704e30624082814104e210041fe83630572021a138c14105d2203c0828147027609c434c826884e304ec0a082e9101e1de408280eb025a051c138903504d109c613893a085d304141fd8697003909c6914888b08961c0c64f8a730fe216d42cc80fb08de0d52134c3bd020a0d8c0b58457001e4fac0ad4261845204920c4c5d5004504b608280eb0ef204b41b183950311085e91484848313222c0c4803b08720bc491b8217206a21a42da882301f602fc1aa846f23b506260928843101e186c07a888b028e172413092290d8a18ec13781a7031233541ab813b06be0c1c9f081d912620c844ea83c71b7a0502130c1251086203c44585af2ad6165417c819304de5d04434813b078e4f840ec837b2e9104b608280eb0ef204b400580870183222c01d843905e2085c81a88690b6a03ec0608354842f1b9c43284848017222c2db87432aa6208c005903483eb5d3c31d412d820a04b43a181f5010e19ac0e08217003a1a5210bc66b05d21a520fac1050076021a096c1d70fb203ac3bc8105111607d491481d702d61c1c3c4878b0d5a08b4096801705e2208c09285b703a21b8c375815b027600749669391090a203c137835f078e003c4ee940f19a6376c27c8877028e136421589c50cd6256406885d10d5107d62d78595103104b644586cb2e9e05d4043412b911604ac8509228825704ac445812d2142005a096c88b034e1be40c685b701fe1d340ad412b825654e400b812f0b5e56e2095c88b0256069c0968a808257222c00b85af2b7201cc955928b05ee12041c8821706b9007600e8100803f222c28e401d8ef207e40758363020a0074445801f0e8a0be491b9190803f0fec2da888b003e030c07d803b0de503ee17882cb103d030e1fd926d018311bc7f5401f87f6222c092814701820bc400f8d3481830fec2da888b01861be40d384730181030e1fd84331116030c2368f4c818716d440f956b0fe1007e3a18228803b0414075877903f20d8c219888b024a007424281a9034e007c29f83c504ca09a43ac401f8866222c2408485034e06a4060801f285a16d40398261059e0d4c375881b0e86056c30f8607028d007e04b9297058e0d741e2801f018503064458c2d002e16241c4401d820a03ac3bc81f906c6030421982f905ee0bc41d7801d03ea09c439583c5102e085cadc835d0076486200ec3af03520bc40608433024a1d9c00b812b078a059407d801d0ea61caa3b3c88b0b5e56e401d8595028e05d411443af81820be417882f70866222c03985b5075e1d641e2853f030a528a3acc0732aa603ec77281c0875f07d4138872f078a085c2608766818310cc445838b07d60fd451d848309020cd40f981eb034e0bc413883c50202007c06040eb875e03ac0804757808e0dbc11747238d124b4a363c5af0cee1be212cc2a504b103ae1d7872303ae03ac1d781410f161d643ab822d1b36239436347658c56056a363c1d703220e9c2e1866f04de08b474686c713b91d5e3ab86cf020a1d64075814105d61de409c876500e61da43d387430f051e9e2da888b10462064178974f002e16542c996d50a1a1e0e0ad877d8c5604923b4c5b51116069c02681c10e86131c0ba8823006a0bc42c980168ecb222c17b81c10ebb16dc72d4757877a1d5a3acc3bd0eb11d6e3a2888b05f2069c69a97008eb31b3c1758745075e04143bc875711160be496c8d3523220fec5218249035259623abc34910dd1d563a186118c22056a38fc615024914ee1b781248947128c29d43af877a19344074365929a0d921d1d02303ad0d961dd83b9023e04743b2825512fa21dc35c88c485570e8c30d40eb83ae03ac10e8dad032103ae38f81050ef203ac367816b0d324d6c81a40eb8e3e041415587790e3e03ac0c8812503ae17c455980c71c5a04ec18283650e5e154c0e5826f064a318474642298c3e056a075c71f020a0ebc3bc80eb0996222c0c881d7077a08a4124826f040a3a344f289450e561d4c3ab807305461d542f5949d027604cc1828c2b082a073424047559116) (ReplayFast.packedGroup 6 0xba63e687f6850b10143e042758cb24372082cbe9050a2dfa074c14706fe2c4a049c779020a024c36886cf02d603a413a8140859f0234b84976504be4d7213ac843101e075c34c85ed099640d4812821c84d354ec917811a847b3f8c10640e98126530407481470d9e05ac60d861a83130e041bd821d2e8204ea075c5c30c3503a608280e90d9218142ea84e9038103a60eb809302f61dfc36886cf02d603ac0828779031209a407496490fd613b4084811b00421cbc11f823d046a07bc421835b04ea03fc167801681d353042ea81d709ce03a438384f309ae1b5c3a58ddb04de2774174861b1086170c4078f771f2e3e8c09d42e99bb6383c4fd817b043a0b7cb4390231e061ff421285731c5503a639484c701d20874327902281d3186c81a88431d5a1a7c7bb97352c8604bc07488a284d31de407580930da21b3c3c18105017a09bc0c4816b2982075c0bd8781045a1c1c1a8861b1086170c4078605024a1ab401d82a504d248c409d830705d221dc47d83d1075610ac4f686d484d3181401d860911060d4c15e8269264a121a1a8c0930d9e05ac162c843043a203c160c41b074509a68a183551f520af42608c9f09010696730870c831355cc0eb40d383e20e34a2740bd8e963a543048efd01cd024e0758105002a02f40498189034a037c069814081bf115c2f78f7721a21814975931b09d9034e0eb80eb002a087405e8779020a037c0c481a5077a034c13442b99c1e4ae2138c57b1bb509a6730812a81a7049406981251eee181400b84e90ec9034e0b5821d0cde39843c4878b0e0e08b41528f030d72034c666835083d319ac364803b0d96115c2f785ed21a20424a8682150d2a3d440f58fcc83130414049818903d109061bb8124846f306c08041e981f2050206fc21d1086203c1de861b083607a443f8869077a037c7bb93650ded07a60f4814681bf0874421880f08363002049c105002a02f41b180930b5e0ef443f821d1086203c20d851b10ed024e3bc80bd06c6041443f886901d6005404980170fe2037c83884070b6a207c40c82fb048208dc4d3818706a9037e3bc8105002a0d8c43f80bd10d2024c3f8827102b60ef40eb87070276037c4218269101e186c51b814684e316dc40f881905321d4417d40df820a0d8c3bc80bd10fe075c07a87870f0a21a400a821d01be210c75540df878e0fe4160409381d604141b18779017a21fc43480f5002a075c04980df04e20da415c8365042621fc838838d0b6a0b141aa43658ef221fc43483c70f0e1e1410e88430583049409d880f060e106c0a0822d117624d41b2861a857321fc07a821d04de02fc16083f920e2203c567813a84e321fc2db809310d24d9437e40df820a0d8c05e80150ef2037c134c87f10d245a42f6815f04d204240f285b70a0a5822134d16902be21fc3048747210d037e08283630c36051c31d80df04c1030e60d8146817b0414061826904e2005434c887f017a0702138c10504d21a6406186c9004509a608280c304d21b2415c808684d300540b583630186025c04a821d01d604140eb822d0ef209c415c82690cb24bc404386050a32135cb2186952046376c9a184231c1e1c4c09d4269857209a21aec77d02810d4673c8cfa8573075c38383bd02d61e243c5801506c6041406185af0ade0874075822d0ef2115c0a0838f044e0404331838f02821d0c2b78097020e170c47e82b900fa0bec40e8593009a145215cc16b043a398409d8d9d06160c24436886f14561aec21189ed015e0e6c291877484e3025467e426984d2056a05ec095017909a627981c0844f28a439040c38186069635683be831b32dc55e410780e201b434840c38186041c0abc1470e3e0502095c101101d041e061801501d6041408383631eee055a083c0c301d604140958107020a0054049815790fe5b44096c5b7038104ae0618015043a04140eb816b025609340968017077a181426b8707054a1e243c581570281034e3c586b90d76021446289211b3645f41f0928901a606545158a2d119a27b4325877482af08b439b8fab199904b6082877901d60054061812b049a05ac331821d03ae024c07f812d0d22159c0b581d7077a0e3c1a8835d06ae07fc0ab957d10a9055e197838d18921cba096c167045a04e40d281571b3606341a8880f15423982095c07100da1a441de8101071d030e08287790d321a6c978836308ae03e4302801d89da04246f085f103e6029a00ac0eb020a04b400a8141003a1a641b180c30256089622b869b0d2e3adc3038605210e458a095c105002a050400e869906c603e622b80868187041400a8141003a4bc434c836308ae04b444587790b5e3b042c98605010d007600a8141025a04140758779024a007406180f9087248a422e84670b5e36f4a1683630b1e089409540f9820a030c0d4888b002a050409680f90806480a07cc105111600540a0812d243e0d8c07c86050de643442d784ec81f303e40eb81050186069c38380150282222c00e880f01d6051c113801705e21204134838b0275089e0a380f903ae04141b180c3034e1c1c00a81411116007440780eb012e09a409d838b2802049c9218c4903d6406c1ad40f9820a04b444586f303ae04141b18707111600540a0812d243e16bc13890d10301030e096810511161bda00ac105002a04b444586f3024a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec0e59488880f0c243de43f7813e09a43d8808f030a103a134c185107e210c1fb841b098209a21fbcb7b16fe2e043e68e6b0c350f06116809303ae1f2c0a943bb823e10621d4c307151a2ab448e8d9511790e7e31784e2869f135c6f5421587b6280a04fc843030a027c10e880f0462106c260409f830a433c04781851086186c04f8215057f20fc26742399c7a0fc204fc4170d5e29a49d58b8f17ae2dec5a6809f079220bc5098a1d129622c41dd93b908a604843248a8913be3e5a10acf8916f5027e04f8b8e830b1a6410a8239030a3ddc8b4884310fe20fc97593f70ded085611c808710fe1a6410a4239847245a40c28f7725d61a642f68843057e420c2818604857f061411c91691eee4bac42186990bda111484186f4847320fc421840b0c35060e6808182830b1a640c2886710fe08562db817f07521bf206ec06d01b90616433808710fe1a640479169030a1ec4434815f02fe365c2d79380830b1a642f6887f069e127ca2d40c5815e313a04fc41b16f5023e04f9071094a01ec04f8409080e079404f90710782021c04f90710d420afc062840907ee023c41f85ed1eee129c2b081ab0dea1ab423e4183a3e22f12062c83f013e41c4252807b013e41c41e0809f07ee51ca04fc83f0472060c8b4809f0a7a1a3475782150be212ec19c839f03ce039c3048607018a13a40c286928a7b060c2f74215830645a404541838306210c30d81fb899e52420c1c0e10472060c25280730d3213f40f3884303f63ddc9728017042a54920fdd03328e5027e04f96a503f5060e047882d030514864148654847308e434c807a873f0ce40f3833903da0e7a11cc83f047201ea267c6af2a0509a65bd90a31cc108e604388430472023c819916901c23ddc2f681ab094e12c442e84450dea1ab4134847d85de3e2484944458ac21642205c40b17262e2c90b8b948817102c5e18bc524ea2dda205c6b723e23e24a6e921717010d662af853c8473021c03d9169206617b411c884328b6127c26785612e1a11f497a42398bda45a4070903321a24d7465d970b099607cc16a83330b2208e4b8682cf2115060e41f8182857704943188230830708740c182ba857f41c41fb87bb099615242f942bba9820692125ce61101d060e0c1887f0e8e40ca0c1c8430576540a047c445011e129403d412f80de266c2f984bf01ce2abc0628183025d061e0c38bf8811f0d6434c8b61088a01bc038835f0112023c4da81e506b2102c9ae804f022e0afc125821314dd0d6634c8445011e0d7c199835913691116047835f20e20cd419980e100e607b44da440b8d320d7c43f83c120e20cd443480e11a0d0f0643f859c86b3078c5fc42bf809e045c127408f843a023c13783810249023e1af8089011e574c75782bf01c2129403942bf8bea0cd20c3c2110781023e290814701120874092804f070209bcae98eaf10860874044808f024a0e0413780e106be061c199953f03c60a765fc8072830f0874044808f024a0e04137835f20e2102c2f684bf17f22abc1088359048a061c15f8444811f0d7c19b8335053a023a290c5f7010d14761de8e5e8a371a640498779206a01bc03881e51bed14265ec8cb317ad141604a8fe8876b20bc72c8a1885971d7c049839b058e095c87789dc858f40041cd421b90520ed432841f98282170c3af8093045a23ec47e887713da26dc215877102a619c4497419983224b1c40741938d5a487a009c66110fe1f6406081930b6e004c421821d101e09ac43986ad0d6e051c7bb96d08027030410e8ead0fb21c1c33086990282170c13c875f012623f44a689eb2c26210c3af80930ede148c407841b10e6095c35d801283131cbc53d83388183062406081938d320702060c87f080603040c98d070f6e10140d482cb0276210c13581d10716086a0c9d74103f204ec183880e8183056c092887f0fb21c1c0c988430f62186c40790352e8221a42da801f027609bc1bd8c970a02051c0c880c108ed064e0c9819901d605020ccc19302b603d43ec875f01261c1c11688430c36203c64b85d10b9e17b40a384a71cca3d4c26b84db139e1814a2d8c5f0d5a00ec91b8dcd10ee09bc2158958832703d43af80930e0e436c25385ed06d10626092875f0126064c0c48d07031606a40cc418989aa09bc43f974110d207e4005818902760f1c4078a3d01e9064e26a804d04de16dc3ec875f01261c1c11686610d323ab46c8819302820bdc3dc85c3001603d428487f1054a0b1c15181cb18b6273c62f8c471bfe376c800876f2c2604a424a85048a1303d40a085c30fb21d7c0498707045a15bc2c9850f094e36047a990db0916273c62f8c471e964004b0985058a121c32260ccab0c350abe45289bc8027203c0eb80930ee209543b7822d02a6148400983cb20560e6a04cc09303ae0ef47818707281e376c738876f2c261ad415784950131086e039821b0669119e0d48467152511ce32f824d26820bdc3d283ad0911091e12282470ea2013a237d329011911b633796e288bb042c0eb445b908e075a1fcce6b0201082e788820b0e12227a105cf110e721cdc1058aec875f4a04436811310dd0e4e42380928713020c3604365908e203a1a9c35325be1d2409d43638d5e042a1aac66f02010d4e96f819086a30fb41f7935c850f1ad4359886b0ffa0a1c8b6854105cd) (ReplayFast.packedGroup 6 0x24c07a813b02f608b41a98191060a0aac49f89dd2cc234a478881251e1a186c2e1844d11fa436c65f89eb095a09fc0948f5909e22624057887689833d0c30d444580720b6ca60809301ea001c441869922d217b425384451cca129426b90351d72365a16dc039050b20fc0eb80390e6109ee42182c283ef48d47d44077898601da047cfcb169900e6047801b050a00e4047800703ee10043f78d770d0a0e2c0548f7503d6186c42e970b1d6e0234012811b0d162ff497782db177907de30d883f199600e40478b4d03860674b9141c3928e01ea071c8c9151a28e201cc039011e5382050c2bd26a500e60478aa7000e023c14280390d0a20fc42195b123ba02840e1827a81430a1405080e3009a001c01c838b0d0a100404781f71f52009414b80ff177a025c275807b0b7a51f2050c08f154e20fc003808f050a00e42008d770fd6006c1c596b908de336425f92291ece27ba01cc08f0072006a04fcb1106fe2d1a01cc08f08b2023c421883f00721104974802725625aa201cc08f154e023c421883f00720a1404f80dd082a130204fc08f00f500e65348bd9162e428c80b8b7b169a027c9d5837f105e14240508a1311be153401c83ab22e503760038391155e34fc06e90e4813f2f6458b90a3169a313c1bf809e8a83002460745018b460a1a259c63316110a1641f861b011e210c14242ef851e1abc176cb6516f640c460742859eb61abc142429b814e17ca142d27316f5023e047883f1086186c136829b0a7a0a1422092e928aa18b42e18707105e2c1cb2b8b0a85370a14047826d108620fc2804285811e001c136883f1106008c0e0829b0e9656043e08285082a06a46c4848505da00ea136c00711061a6489885ed0b36132c259408f907e0bbc13685410046158434f808f000e35dc1c5923527aa3ea22b0c26d05de15042b0808f9086023a2b0c007110635dc342838b24ba5d0473681a927a9023e22080cd28aa023c316819d160d150601181c10503157c003839111061504379869d05024b8c914455f800e48dc01d4541800e0e442d585b10a810ed60038883080254fc91b8ead00765d042b286f284db0bbc13684cf000e220c34c84410abe45a42f684451f8e530426283b48abf3914220d015088109b617784cf0d32001c441826d22d23ddc22292e5246e005a136c2ef099e186c34c970f1c8a09b4074ce6301d1150691482808a07079404342ef907e0bba280d5930a021502177c2ef019a210c280c5030c5a2c2c58d905716110bbea60884305de564c2a0819d0abe0d4c95a92e9167e1404591455f8d32001c44197410ef23dcc64691c510d90bbe177869922d253047e38007110615441a98445094a0ed681a8eb91b2e135c1da45518d32001cba08549887a5ae2177c83f05dd11f634c800708020e5c04395232de10bbe30d884308fa5c3a047cb7d16822dfc1778b75105e175c047449f8e021aa424f90da8a7b14f4003840121f115065b58be92cf62ce229ec00711061004342838b03e65d740d487d688fb3d6c35b8bc308fa2dda281cbb5100e45ca047c77b011d11f63e6847c888b17b439684450de6138e36481091b2d133e8b48699000e5d0434280e1087a59fa259ccbb2069127e3bc8fd8815302a4003447da0ae537a22ac55304dd1136a5c8770881f082412e88d48813232416bd00314d6263a096ced3131d004e60885a6801b475c63b4007801a001c00d400d907e001c16b821d001a21fc0eb8013077a210c40788730d5a04b437942d7907e0b5a1a3c30707921b7c6d342d7800e4e9c4218007219618b4a388b0a84db2d2495d8c1a837719dc3f841a5982a12746708a8b1c0a54541a388c904121cd43998939068503163e481752bc90036006821d02f61f3c0d2400d907e00342048843037626d4a60882f1a0221b450c94dd0d5a30cc712400d90ce210c20482d7018a001c3fc883f082e13cc0dd94c10bee1b5c680882f10da53740bb8a190e0e30cc39c8e71001a09b20ddc40f172904c645c8b6b02622ce2006c417043e0cf42fb94c1019a4e9c4178d0114321f5421284231866233c4bd87ad213600340dd84e30e6d0906120821c883305dc38a440b8cd61812134cb8114ea2dacb0f830d23ae09a21fbc455248e114a134ca95131d08562a88268837306e41064149905e284c6878d09118a052484d89d3042a257a11cc5ff04710b5e41f8007018a210c20482d7043a4f9440742d785ae4d7c27986d707ee29545c4908d17262e54369841716862dc43808de5191a20bc436919703a615cc508854d095a26442d243f7881653041fb8e6116fd0fde20784f30ef60fda207d3e517010b5ead2840f171242345c98b950da62dc427986d7093a45cc8b7841508560b5c1af89b506ae4d8407f86a6881f13cc36b840b2af654443bd87cd2d0e39848b9842505ae0e14585440b889a56aa204c00700450fde36b94c110de5a1c212841705af32348cb8ca9096638aa047ca13143234244638e3d1cd21fb404742c5aada2d7a15fc2d714061fda134c5850ff907ee36b8c76830b07c408d40c5800e070204fc9e9105d023e6f191730f9a49c40bb80c4800f20fc162808f030a027c0fd8b4310862dc400382691ec62e1a134c1fb030a5bba0fdc84307ee09a430d808f030a027c15f841727562dec1e48007105e1d145098d0f0642)) (q (ReplayFast.packedGroup 6 0x2c01c883f03ae09bc0bd88430a7a09ac30d818b0281002e0038097080201e401287b100165d0475681f30311025e0038079004a025c06087a104d9030603c8025012e1a64033841e812f025c01c813b007205ec30d81410b86210c4078307107e075c09280c1028e028445395e2818318540a04097804a01e400387b100160702012c07900ce025c41f80dd04de075c060817b004a210c092880f099e0644135842706de30d2012c0dd018220fc033817b0c36075c13788430282203c2e18025282e0642012c079012e0304003888300ce35dc1c5925d03520092060c079107e030406ec079012e00e40be806701ba210ca1a8079012e20fc08780eb2a2204b4316967b161104b6b3d8b5e821f01e404b8039000e5d0468381a923b60702075c69f000e019c6bb838b004b4f5491a8a870049025e04b883f01d604ec07a839500f21a64421880f060e019c13781d9107e024c092837b0bde031c4a940eb80f2025c421883f00ce00e40968b3517c22df40fc80eb021d04b60338097000e01e401c84410c3620fc4418699108604b40fc85ef01d6031c2f692b5094e07f459b8a45164e2c145928427093e173c139893f24be346427842738e02342468787170fda36ac3bc830310d107f6003883f03b20c9449b8c2f203a1c6c380851a83f3025c0fc803881d7001c34c888301d6341c43181a91b121bf401d881112d107e600380790d3207e468381a923b6021a0fcc0070d32100c4418869080a140a096c09700f22c1c405800700721a640758d070352476c36640eb8d32001c2f685ef0806220c4349035080a12942719202812f20fc04b803901ea050409d8395007205ec0eb80eb00ce09bc6dc89cf27c21c3204bc83f012e030403c4097812e186a087d67b16cd025e033809701bb18dc5964097aa22210c033844101ba2c445838b1916160c1c04b40dd90863fe40338441009a1fcc03c8007089607043168a5d168e2dd4abf830701ba17442e7812d139e276492b8917127624e482583251252043c8b2412d860e13cc380871b0e32129c3c296e1096a135c4b78ddb112e279412b820111a503765ba83070e0204b46ff89dd139e376c38d84d7094e5b8203cc83f0c3603740eb80790322210c40781f90461037603c80671086037425986af1caa457a0fcc6af2479062e0c885c323a903765998b6517b259ec5bd40978b8607643808e0a80f301e404b80070716006c003840111023dd42fe40a183ae0ef438381f8812f01e404b801b2d4a01ea04bc84300ce4b4405080671f82186c41f833d03162f5c5998bd916f64eac0ec8701012e2ec42ec90490b861e1c4ee93e1139e24c4856871b20d6583c800802c812f2f5c41f8bd90e0202840338b3327563f0430d80dd00f2001c80489dd009a01ec8568e430e6e07fc26b93770c12181434980970b5a16547a28fed01ce07f4139418b80ce3f04003844b109a52b43578b7d14a22c9c5bf92b1105e1c044368a1323861f843ef87631a1e26343c28cab07d2300c414816f0cad037655380a1907e04ec07a839500f208c430d870d0d5e001c41f801500ce09bc18381d7077a38644e78c5f188e37fc43b8f4b025217442e7842b059501e601c8067046205ec003807908021a1441f94c103ae37644378147082a11fc050923080f300e413d8067800e037403c806709aa021a0bec007080240ca033c06700f22a9a033c0dd000e20fc1de80c100f2051c30d86b71086203c17c888110ee024403387511a6d037641f94c102fa01e401c80dd028d05f601c800702fa1fbc09d883f2982075c0c58079028e1c1c30d86b71086203c18381f8831705f403c8039028e00e40bd8f1304da08c20bec039107e062c0be833d01ea1bfc03c8147043e186c2e486b70656210c407828108fa04ea140c1d7012605ec3e783071f2e4a7c226887713ba138412b82550856426c1ba418b80f2008a0bec039107e075c03c8147007205ec3e580dd8c361adc421819880f3001c14082f902fa03743d88745107e47940c58079000e22043d88f3b1b19062e00388810e8a20fc3d8818b1e1d05f6003888108020e5c0938c81136605f46838869066607b475697168607001c1e38c9f0642150c0e986ee81bb001c14083b511020c0c17c83c101ba01ea1e0c00705020ed430d8843110220fc18182f906a64ad403d80790ef2372468385ed0bde04e42538a4b082a32ac7e38bd714d22f648568b1716ca2dec95089cf188e3054786815281bb03743a892291e7a4b8a1dac303003501e600382f90ea2220469b8c9f00f24644434974f059a594a181c0070502220426a83030d3245a420185ed076a157c6c49202876b531ca2d43038502001c26a81c085b74cdc5a8418b800e0be4440818b2322479416685b5193e53e481a40c1800e03040eb42ab834e10ec243428587ce1212140c039050a001c14084010aa243e41408039107e0e5407a861b2982075c049817b0bee050442185c3101e070427983b504d6066486d844d253e1ae435d969f04aa3fd2140c03902f6087c09d82db05021c4441f88430c36024c0eb94c1101e0c1c13681410b861c1c47e882b03f211344f5893b0d721aec12b825504a60f044c9830321910a0641f803905b6075c04980f5027611140a082ab1086203c18384c10502056a155c039088a05040eb83952982) (ReplayFast.packedGroup 6 0x28646198e71115630545098d0f1a12017462d871b24021de42aa809b02ce0d9c35d806701d62dbc438823f046a10ac9368b848137001c53e88cf119227cc20383b480bb001c3f9875f131a342437f8a7d0396074c03388bf11920f044758a8d00ba12bc77c898f1f2e026c2a5871680cf001c17c888b06ce1aec5b788710722019c20a87a308250f0600381db03a6342437f8a7d119e23244f98a8d0f3a263c25484068473222c04b932d25b1081e003821f0dfe20bc50c8c33115602c45098a7d1792081c5f88fd11a5e340443681770471081e0038bc9040e19641aa8e56876b4c3c3ce4355807e544c3f44207800e2f2460d87c9007e021a058c007105e28646198a1314fa51945f685dd10da21bc26b86ad02ee28cc4c2880d1ce2232448488c71836081c1f8409d817e03aa021c0070162010c1aa882f14260274007884727b902764178a13001e009404e8fb1196a003c6878d0903b2188c18dc84716e102764178a13196a3fc468488a1143230cc36b85d51116027437f8e711d0e0ed43f48329017e03ac3bc8eb11c5e316c42981391362074c18d8c6e876b32d47f88167034e1b2c5fa86f71e3a1962075c88b0fd2206440d85af005902764178a131a12228450889a9143230cc00786ff1ce202745938b2f01d6040204ec82f1426286437f8c331ce2003c04e8a131a12076464384a7114228444d48a191866196c075c6ff0b92263c18580ea86ab010c1aa83ab908e2d021cac2dd12fa0e4e1f0922486ab001c05895cd105e28646198a111ce222ac5918a131a12449c50e88b1182a29249708043074e0dc459f929b06aa2d0ca3c841b133e3b5c5744355804a3ddc3f483290d990d3eb2a80728653222c19443478b92172c2e686591136487c4ed8cf2808702c436b80250baa010c1758fc7105e470c5098a4515b22cda021c2eb16a22c8c95d882f273a21b40218a13040608046848cb5118e4a845068853189a21bc1d589888657025c97886970f4a0bdc18e83ad2e021fa2194c097265a0c762db8579012d02c600386ff29a62cf45ab8a7d0dae00942ea882f0ab6284c50c8d091a1e30cc64388ab1ce202c418e8bf1037e3f446968d011a523324436848d02ee27fc0a48c02863b001c3af8b3d29a6321c2aa8b570fe635bc0038a7d063a412c56640b1800e342464385550dfe39c44558a7d28ca17745f6886d10de26948008f910ef605dc93e8c0307e202c451c431f860e328218ec3d1137d0c0e0038be70fe62fb46d986d92ba2378c8b982b10aee00cc0bb857085af001c5cc8b8529c60d1a165c7930ce638ba157c03b0c090a165c78b6508422aa2140cb8718262d7213dc84f238d09b64459021007502c6003882f151628744588a13131a343c6848a7d04da09ec1ed919f1bf20c8438d80b1027a050c41483090a42114c328848f08461ae46ae427b800e2a2c53e8acd12fa2a84b398c4084db001c53e826d04e7052c0a6832884db0abc343423d882a3bd2005c1a9001508560a687191df20a244d8402d85e2005a012c007004a00b419641fd93261f44654918483f3170c16b402d800e009401690fa831725dc4c08e711952281c483870b047900b6012802c8107020c8b68214805b001c3169614804b006c0e0802d004a04ec120802d004a04ec0c5888b005a0d4c1af875125b200fc17c802303120aac613829f0fd234fc6c387612451068e003816b21ee1c720c5c1ad04dd00b601681c083130be401f888b07220aac1238213252e00ec971402d800e00b42db802501ea1bfc0a0813b02d6062425385d70bca17844c78dff13ba288c4988d9d064a08740ec826f007e0d3c07e4189800e00b401280f50dfe050409d816b0046049406a91bd04de062419786b1021601420c4c6ff25b200fc3bc87c921b639942e184d7081500b6012802d01e901a6445843325b200fc17c83911b16018c1558761252d00b609d8189000e062c1168141095a101c49485e10bca0c2c0b587f30046049401681d903b60c6c03481a310b20874517819511622c0a016c30b0612316c4ec893b065248241f1802c83470c140c884a706160764034826f02721d4496c803f246e3f0c75887f08313001c09d8307101e20a437f814102d606240d1871713ae22bc1aa85e8834704ec0c5c3070726203a0c4c00702d6178c18f831d24424a4a0bec433101d035e1f2868301ae1daa096c3e303b64472087cddb1b9a408c15a8a00813f2a14b7a4025804a2d1c04f8bb3000e2eec52e86d7105e284c0078ad91c3a2dd2075ce3d115632d47f88e87001e263435b8f1d23e225f45fa8a91112e125496040dd87ca442471c4025879e00940e040c1800e3562018c00700610096acf80c106a602a4012882f142628645088d09196a30cc60a88a11fe2088c1b38ac4818302a419e85b7004a0d7c20b844111164b6417c803f0f9221bc43684150d5a12040318476804b20bc5098a1919e2342465a9469186622847f88223004a18b458286ff1ce23a1c45591d9156a242c586820d1b9600fa054c00714cd025e2db921f0dfa1bb401d40798c522d12033c88b05f20e4415582470fd2084c332942c8073222c96c82f9007e1de475887c90fd2068c3ff402583b23edc5098d09196a343ca348ff10446472cb07897d005a1e3a005c3ef0509001e012800700f2220c04b80a900ce))) (q (q (ReplayFast.packedGroup 6 0x39c445581db03a639fc47e89490b263be41574575804a0344021816b01ea1e340bd81b90f2e1e643af813b0dfe165442382d880c325f432383050dfe166c030893f13ba166216cc13b02d608b440782d9060e15d45148a2303a623f44a482ae8b2b03d40b587970f3208b433a820d0b2a0d922cdc82b11f6251461985999e1a39c446245958dfe003c4ee8e711156271490589928b270c1c9598a8d135650822c7c16b001e106c4b1914d024916264c48f028b0b3fc46218f1f1301160642383bd07f115e6550927f118915de0f4802f0b5a47ba2b9c8711caa1054017819083d31e4491b95dc81a3010c07a80d10049001e00381e8820f001c083455d800e15722b8c0070d2915be00386a48acb001c3484561800e1b0a1bcc00706f1157e00393dc80a3001c028403d800e00f22adc00721610e76003839c8ab3001c2ee4551800e34ea2a6c0070db114f60038fd08a43001cb0a451b800e5872284c00728f5138e00396bc89c3001ca8f44d5800e514a268c0072a55133e003954c8827001c20944c1800e338a25ac007277912ce003963e8957001cb2244a9800e4ffa252c00725c1127e00390fa892f001c8c0420f800e083a24ac0072899124600393ce891f001ca32448d800e42aa196c0070659121e00394a485ff001c17f447d800e536a222c00729c510ee0039498883f001c3e24411800e29f2141c0070505103e0038bec82e3001c0b8440d800e2dba0b5c00702d510160038b988807001c5ab43f1800e2eea1f4c00717e10f6e0038bde87a3001c5d543cf800e2f221e0c00708190ea60038410873f001c3e34355800e2f9a18dc007167904f60038b8481a3001c118813b02d6034404981d7077a39ac09586ff060e003c1e98c0f1d16277488e8e711b9a22ac78481d32135034611885d50ebe211c00386ff027605ac116880f060e003c1e989dd1ce222ac78488c9010a264c46d892101a20c6c429836d223a28a4511855911fa25249c9813d28e90c6e1e983070f32083478f867f14461dac6a08949027a357a068c00702d604ec40783d3045a0344106885306da447451480c903b639fc255420d8f321f0a068c3d3060e19fc068876a833f001c5f38ed517ad016e65a8d9d1816155c50e88b1240e3ad47028993118a265c478879b00b64954310819e82934b6499683548087001c0a4804317ce08347d78fc717c20bac14d42bf92c20f1214dc82f10da38bc509863f2ae90836003804317ce2d3c4178a13001e211c5be41b98cb2222c205866b0dee1bcc90f81a90b5e042414d84ec8293001c0218be7105e2d3c509800f02022df2030c3050dfe22f44608a8d1242074c2074043800e0834021882f142634244508a1d116228646198e6925c2460437f8e7111560184a3d8f2d118a2324484831b1fa22fc42d0886f0e720afc210814907b606e45109614863732d47f88f1f17e908360308043105e284c68488a1000e20bc50c8c33142632d468486ff041a2d5c5a68b4305123cb49078ac4841b001c106906885af18cc139c0071641097600394e320460b5a106c7f3041a20bc5098d0f196a3c7c1f28b8f1c720ed40ec8272841b20bc5098cb50dfe34241448a19186633c4562820d171e10944e6420d905e284c65a86ff1a120a2450c8c33158a003c35a8f2d1e060c6c5c94061875201841e0416f8f2e19f47174061905e284c00786ff1a1232d414488a114222864619898d1a1e010c01285d51d0e39c445583d11e3e2b1445e88c100c222944be86b51e16236c48489791242262c4388f0304ba05bc55385f707d20f3c1f885d3041a3a9424b839e87e3173c33485270ca50f3e414883d079e51d21f4c025008620bc5098d0911421bfc65a8289001e284450c8c3307a23c7c5628f0b08960fa41f8440182160baa1f8c10122bd0fa633485ba87a320bc509800f0baa2b6468d8b7a879f07644688c8718e6124444b40138cfe1abc2e786530dc2149c31780128783010c5a6882f142634244508cb507520f04882867f153e2d021e0cb4d0dfe20bc5098d09196a0a2450c8c33158a1ad4784886d14ee2d02024c62f00910ea602180b1800e134202ec0070cba2f22021c007004a017402192e1000e175436b882f142634244508ad9001e4f744b89742808701740218025016220bc5098d09114220bc50987f3043e0ea41da8b43001e04045b843b5905e286461988ab14263a1c37f8d09196a0a2450e88b1076a296c2128ed7193a0fda1dac6ff1ce222ac562808507c224ac9a58e38875320bc50c8c330dfe22ac5098e871a1232d414486d70baa09b41ca8b4316e22b644238b92855f173c1d440b18162010c02e882f14263424450810b105e00e413688472a8d0a263cc885305121c62136c82f143230cc509823f07ae489211fccb5014a1bfc7388e8717ea271490542359d621a6c0d483ef04da4bb2103d237055d02e62db803f1c4203f2058c05d05d60094717882f0cc602e4509409b804a08e417c839100ce091c89281cb1416591c62d40678c0a00ec37692cc80bb001c37f8b570086087c012882f143230cc45580b100ba20bc50c8c331426042c0038b990ebe1bfc73888ab1296343c5ab8a8b010a248442382d680bb001c10f86ff105e286461988ab0162081c02e8bf11fa23bc202ec00704722eac08580070fe61d7c37f882f1422) (ReplayFast.packedGroup 6 0x27ca3c8015012200f42f780c7095e4ad47af83230ed624c449d89491eaa190431e93f1105629445b8821916b112be2f684cb21a217bc06f86c9000e042409b8434888f052c00a8091007a222c2238b41168a142c2f785ed21a235d408484cb026e10d4a5380070c09111e0a5855b0296027c2f780c72a8e0c1c1e99106886b1e7c3f48777264654320a5c14b0833024401e83f988ae008a0a5c091007a115c2db801506160fe42018b41168e2d0ca3c866f08363e240a58ade87f300f4048830b002a0d8c1fc87430b6e101422283c919d24ee422982d1031e1bd43568f03081e1e7c3f4843487f3024400a803d06162a141b1c03d08ae04f48f98b74861716dc44591db0de606a401d80f705e21d720a5c6ad236100560808014821f0f745098a19196a343c6198c0b1b3a41bc75a85571362052c19183090616043a154c05b1425056659682a9176900560ac80910dae0d8c09d8141101e005418043ef91161d1417c82ab057d00560a0813b02d6049406a836d02160052180c16b001e258c1e98307045a087406b8ac1083639844cf845319c21f94180436386c6056401143e391161d0c2db879f057e1d740d3868905ee093437c436382b202a41b183e30bf10fb6913902318fd0f8e0ac80a906c6027a054c0a907e10d8e1b183e316862d0408592bb1cc10f8e1b1947902b2042c1f1882f142628641a38cb51a1e0a840078edb1866088c63e8b7f1c0a25721f1c10b06c60244335882f28f200f43a18a13001e3b6c30395af0ef21ca4269849d097a039a1b1c03d012206e40ac81c0868f284c50c800f18662c9c2f38b7e8373222c335921f0372199c07b41b9911619ac90f875d05ee09320acc09103720564080816b043a04ec1168659101e0c1c20d8fa7123d0566080815885b337345e141598372024401e84570dae1c443f98159105e565c1ad82d90ebe284c0078b7100b62dda0acc1b90122196401e85ef0cd6031c06f92b51ebe0d1c0ac84d306c62c8c0aa8b3e86c70bfca3c92b5220d056607b815925d90d1e32c90d10cd617bca5b86068373024401e8457037204041a3880f02d604ec0ad8147001e13744ee8ddb08b90d1e01e80910372115c1a3835b87a218741e74347812206e401e84570202565c22b882f02160b665098a19001e30cc5b98b772b5e33ac5bf42bf8f3e03aa107c51b041d0abe2f38b0485430fc40078b748123024400d412d938a408a091c581101d0246091803d02760244013812c84fb0fe411840918462024410e858f025b203c2c08230812308c4048812d028e211c95f81d6825b02441d38231045a05ac2ea85f70206064442381d7002a0ef47358707060a47a478590230af210b445f812d145228ac49a88fd13da174c3b880af04fa0f8c190412d9e3e2054096409184620a840a392bf03ae1e7ca8580908543203c0b58f0923d20f4c35185d50bee07640eb8015077a1c1c782902322ce303c20a84291452064409288cf126a23f40178cc7091623da0ecc7450f3e16e41b185728247076401382a1055e048c5a683db14d22e3c5998aff19e2381408087131a35048e0ec802705420abc01e88472dd20404357812310d90abe09e947916e229445bd8b2715fe38e45098a190cfe19a476d8c331c0a2574156c10b16fd0a860ec802705410aa641787b314310a8601e844b0542211cb74882f143230cc7f285e7088d0a86593882f143230cc2f38b7f0f3e399cab141d983b201ea103c663183d076601e81d38e8a2812096d06f12f9040e21983910e8a2abc94e8d3f108e16e479080f707de30f477383c480c3408c78184191b99014694b8102807b010c196804301ea018409d816b043a08b419787f303b2203c423804302d60cbc10e80d10dae04ec07a822d004a175404981d7077a0144096911d15b2312c01e81d312c62774154858883b30c1c007841b12c621c48f3886f15fa267c60682ad03b2076c5414193852a0fb415086e7057d04e6103843303d213ac0174119a2920f12081c2f9072248a4123835b09020aac081930a80c3112c02180d10dae04ec07a816b045a00942ea82af028e018404981d7025a2b644fc811902f6530490b8de305a61fdc35f916d118a2494173821f02020b0a08cc04302320ef460d411981a2222c01285d5008604ec11686d701ea05ac0eb8ad913ba19640eb851d1e06064c0ad406180860abc19680d111161d7c0218147027603d40b580250dfe0b6408c880f02021adc2e480610ce621447148a290a8e463a030c043028e009406880f502761d7c44582d90232203c08085c902d604b437f844b045a018413781d91c32377488e89cf07ca317c4d48dff117a47c490388ab080e300c26f92c080c3010c0a3802501a203d409d875f11160b6408c880f020205ac096822d05f215d40928eb1027206a41f7806109120e440c8411982d604b437f822d060e003c1e9916713ba44745148a2324ce22ac0e98e7f11fa25241a387170b9617340ad84af113e247408c825a85b3010c07a875f028e05ac3cc87970216211c16c457581a24b6404342d98d6e1bfc0b5822d101e0b64436867523e21f8c4e242af855e009402180d101ea0d962ea813b045a1b5c0b581d715b228d2157c043065a15d401280d1008604ec0dc80f506ca1d7c0b5822d0dfe0c1c00783d322ce277488e8a291446)) (q (ReplayFast.packedGroup 6 0x10fc1ab40a188ae1d0c2db83dd105e38e4337815680230074008882f143230cc42392bb13ee2d42008c18f0142020400e8015012200f40f7900d0636083c50c8c33108e123c207886f082a00420f7c1c1105e284c6878cb519e2211c0e683dd1b3a381441286630e262aa425794f4831f028404080150122156c0e0803d031e05460e681510c6a2964673828082a30f745208b091c8e05420e6d1471619063e25786970d36154a0bcce391c5e284c1ef83e1134226347028fab15160e544c985550a96239c8ae40a1812200f422b95ad012200f43a185b70102007400a81790522013428a84e909ce005c0c7820f012200f422b80a103632e2452e82fc831f3e847d4417988ae02a4423821f02f2170c3168b0d163629041ee89990fb2183c514886f126a383c2118425031d05e6423845717122ed4997845717120f744238bb50f2a297410f833d02f20a9438989351c1e063e7d58f0311921ab4484860509ae4a4467d41798e8616dc00b803b0cda13a47e180bd097a20041ac859682af29745098a1d196a22c478e8d9d1816381416e86630ce61de46cd897d176a49549a4818f00761bd2050c82f0cde0e9c5098a19196a30cc6ce8b290bce1862040c0810142021a0a5c01f01ee01cc0f782488143020400e8091014203140e041438c6a0f42062c6cb034e222c11d86f728925c02050c081003a0704048888b007a0d4405080c50d364bc407b82f7026e1b9c378942d0f9221bc20a8481039a56dc11241378912121421981cc818b222c6ba90d10bde005c27682f10016365a050c88b0e8a0be40c08d7521a217bc0058fc48103024400e8015007a115c0408031012b027c04a4081812200f400e80150102024404f803d0eb6222c1d380a1105e284c65a92630ef205d4423974e8143115c445844b175a056435b879f1c2205d2040c0950e860afc22b84f31116112c1d38081014220bc5098a19196a30cc9318779018a306c5e185e7165d0286445801f25b20be401f83fb01ee1f2411e886e812b0254026830b08ae1d0c2db888b0a2a0f642748565002e0bc400540958616115c445801f05f200fc2b281a92d12002a040c44b074e0d040ac401d802a02443f98081003a05ac116813b101e0c1c00783d3127e258c04a821d1cc2106c57e87e508a247c48fd82dd028e24941718f770699025600e880f02760204048803d012a021c0b5800f127e0c1c0e086cb034e222c7bb823b0dee064434d8fd708a9025601e8457013e055a03cc71f028d007600e808102ce005403c80950822100c2028445060e20bc5098d0f1296400c6d3831f09665c547d581b10242357204ac079003a005401e87110fe6025452483ba812b2a1403cc01d01020054048813d168229445b8836308e220bc6788f771ebe2aa200ec081012200745a08095168e184c5a48079013f069c44585b718e102560d3888b007a115c5a2861d105e2d2450886cb1eee305411d86f7167e1a6c1b88553164500760408091007a007404a8a8507e2030404a8a85034e222c2db8c710061025622b8a850ab500760d3888b003a5bd45ba85b718e205e200ec13d034e222c04a803d08ae11c441786cb14261bdc65a86630d364bc442a80f705ee0f1c6bd801d0c15020600a80910dae00f4040816b045a04ec4078307001e0f4c4b1809f07820874180841b1f122a2c7308141123e2bf49bd845123f60ef406381cb02860b44606897d0f3e4d44151867304a21eba04fc03d0122005409d809f038200f404880150276027c0438091111600f400a813b013e056c0b5800f13ba0f4c18380a10cc606043a2826f026e075c04983bd0e0e4e5c27c8ddb1af2216426c8877145210ac47e85d1058d04de34d80f725e2222c3f48ec10b5e1b8c00b8263081102860b583d3060e17bc2f690d11aea031c26584ed026e0c8c21a8937126224d40eb8093077a27b451487070c864f8204fc16b07a60c1c36b874308ae05043378301057e075c04983bd01421c1c6bc4081802a024401e809f02960f24040840283034bc417b869b01ee16e44118f3b0dc60602040c13d105e284c687894b2e2a3eac040840504ba2a2c79f408187a220bc30e83cf1426020431482a08103222c4178a19186604f434d92f101ee02041e382170e8a0c6c93e886f10e21f243568ec10c0a16bc00e421785ee222c15f821704ee121a040c69b01ee20bc509894b1a1e0c1c6f481cb01021d1418d927d10de21c41dc87c9091e1ab412884098afe18121e4c14b0d9a052c04f8663012258ac331911f1116112c331803d2dea1a5c34d92f1105e38e407b82f7078e0f243f483ad0aa650b424484850b5e48a40e643c984ee0d1a0a5c091007a115c00a814b0822100c09e83f10812101422283c919d2114c22885c3060e20bc8838a13019e3e5c801870b11362a22204c45707e2170c1838743057e358c207414b8122027c3318015029658ac01e8b4114921d0c33182bf16a20fb64178e2f1c7228641eb8c332e2a25720a5d11f007a0d8c3a182bf105e112c5098347196a393c96c409f8296027cacb835b150a11c204fc015007a1c443f98447013e29242018b4107772d0c20d882f18ea284c50e8ed70ce6086665a88b107da49e204fc447002a027c2088405027a1114183882f1426252c25583bb1f565c547c486490242102204fc4470296) (q (ReplayFast.packedGroup 6 0x251c5d34027804e02c2020c8c1117a241402840278016009c96f80410166112c01380410c660122028c1df18e6227a020c4650116002c10f802725be112c2fb804114d240c45ed8b6510da20bc680830502ee284c50c842d01ba32d4734903d00d21e4c165870e8083009c96f80510081009e232808b017603240058027011e000c68d40278bee02ec06480270896110404d40bb801602ec1bf95ff0386006a05dc08b019202ec417800314262f640078d7081770324021821f0016112c41780030f9e34045098a191cd621b420a800f1cd202ec280802f020a2dcc29b801c8193002ca7040bb886607a40178639017313ac30240498266002c013804901672d34534903117b62d9459992fd10da20bc680830503aa03cc0bb8a19085a0374619873d140e27c41658a388093002c02490b701662d4a024c0490f9e02ce6ea8133013720bc3e78d01143221b47348c330d661ad43e7862f0dba028c14388c9180608144bc87ac809304cc0058b6b167220bc182820502aa28640ea842f085a33046198a0711920b9445b8049045d01d65c0857d167101a64c0889d075e1ff2028c043043e112c00586250c5e0d044a38ba7105e1f3c6808a1910da39a436e82868083002c028804108fa019e68083e880a3002c59f8b53208a2d02020c00b05da002c1a980430c4a18bc0208947150a2dca020d51b27b224cc607401fa02a06b409d400b80160d4c1af8075013604ec092837b06ee09bc10e82f9111601441f7801f0e8a058c44580f7082606a491480410911014603a809b00ce03d437f8087004a04ec005812506ee0874445837b04de0be40a3822d02d60d4c1af8149007e4b643a8806903ae11d418383d300a21d84331865900c6172435b841513590146005835f11160d4c17c82ab00a1026e033929b00ea019c005837f1f82105c589888b05f20d4c1af809b07de007c16d87d9016615844ee8ceb20462c3c20a841325b102ce2198c828137002c1bf8fc1082e2c4c445802501363ffc35686b70cb2487a04dcfff11ba21b203ac08b00cf002c03a809b0276090409d800b06a60d7c445812506f609bc17c82ab016603d4005813b024a0dec137802502d60d94005835f06a6009409c8475001e277405d804f00cd026e03a800b06a6105c220809b019202e436640c980160d4c22080250d9a02ee2db823925b206c40c480fd0ad20a7c1cf409b80160d7c03a841711160d4c22082f90556026c059c18f0166070405cc5b725b206c40c4872701f902ce3a284570166146204dc00b00ea105c1a9835f06fe09cc2208025163204e437f84750ac20f4c4ee80b9161e026c16d84f51ba5026e005835f06a6105c0278441027215844ee847506fe2c64139806791160be415587e900ce135c8928d2b03fe026c1228c2f141628ac7ee877681730be44458239007e4b6497280b90fe20b342b4841280eb002c1a98137027602ec092837b06ee09bc10e80750206006a03ac137046202ec03a86af0276002c0928377043a0dec137847510da0ef431381d9028101d6005835f06a604ec092837b04de0ddc10e82f9031e1d14118816b020211d406481410cf201d40e58247049e084c02781690362183407f80e7002e14cc00e40c982d63c248f483d3060e04942fb85d503b2251c0eb8093009e1c1c811885318c610542148a29039600bc464893511fa0c9c24580c911dd02ee09b82310276002c1a9802501ea04941bd837704de087405d86af02fa01ec3a881b123de182430285ad030105f6017857302f902ee09d800b024a0ddc10e837b04de1754118822d02d617dc1a9833d03a6056c09586ff23d20c1c00783d313ba22ac7848993117e246c2c28a29144624d447e89490ba60adc84d8aed1b9a032405d832703b6096a0e9c1b10c0a48dc0b44137826e11920c7c211211104de09b818f003506c627384e9245200ba0c7c00b06fe2c5c22081d30c5e2c3a09bc465026e002c012837f162e110420b835319561054782802f00f62c6c27384bb0a6a1824302818181fe1a4a09bc1371f71052e65a91051e122b1209bc0250016105c1bf8b19162e01ec00584410baa17dc1a984f30ea204dc2198576826f1bfc1bf8a4104e640541a9833d08ea158418389dd115647a478488c9132622fc4bc8585145223f42e98e7d056d0286026809180f61d0c89084c921ba058428b85b30add02061f8862507b500762738f28802b03dc1a74011a9be306c6078b768017005400e801102d604ec005821d065e211c01ec22d02d6075c04983bd0e0e302c51589ed2c2604a43b78a8b1e06408c15885230c7e23242038d788017002c011800b012203e401e400b8122007400a803d012a070401e8091002a007404a888b002204ec116816b06a2211c0eb8093077a1c1c00586630d364bc40c080f702960bdc09b86e70102277473d408184f21c1c65a8d0f118e2164b09876f07ca094428f8523054622f420381cb0e4a3922005c351018a222c6ba85ed002e0f9c26582f10016481408c40458e0e284c65a88c710a21dbc31f8f028023004404384190023004402281c080230044040801d01223ddc0509303204605464238b50814302440088f77008a02040a8855a808b024401e84570152024401e84572b5a024401e84570022020400e8015274e0f74050829102ae01140d8415781fe) (ReplayFast.packedGroup 6 0x7c20b81c30085007e013802f003e09bc032815100450196013802f003e09bc03283530272009c005817b0f9e00bc00f826f00ea019409b81c080eb00bc1a9886d0d5a01d2032c02700160cb400d800b004e05ec3e78231027605ac2258133101e0b0c00781bf128e27e40ad886d0a0221ba025c265078900be005802702f604ec0328141005e051c025880f0146485c22d40a3804e04ec005817b00ca0504017812b0097051c116816b060e0f4c028916f05a62b54514893506960c8c384870b019e0e6a017c0650382002c013817b005e09bc07983a70bee01940a087cf027605ac22584f30202012c42386cf03ae21b4437833f1dba1aec6018e0f272d012e3e7822d02d60814940886f085e33d435c88cf132625ec08280a2805f03cc01380650282002c0bd832d01a204ec09281c10202170c06a821f0f9e1b5c116816b089613cc0178191060a035c67a86b90d7649fc45f88c9132623d445b80a30342012c5148a2311c22a740768114805f1d2c0f484331f8612f401740f3804e01940a0800b027605ac407812501aa03cc1b6866f0233042c3674065804e01940a381190016009c0bd81471cc604020a8c027028e002c196894704c10466005817b0f9e0cb409d816b0586203c10f8947001e303c0ad89dd09ba334c028916f05a610da032c027001603440bd813b02d604dc0b1826f0202211c0eb8119060a08140a880651bcd0466005802702f605ac068832d026e0d440b1826f108e1b3c0eb833f020204941d387cf089606447bb843302d2056c08d80470232198c7288de310de28a435d8c031222445208cc43306a2002c2f681190996287c3958295083d05a689090dd25ca45049788c1d002d058e0688137004e002c196817b0f9e04ec116816b128e04e40ad8191060a040442386cf03ae1c1c19f81511ca221b443792b314521aec21685d11c1e082c46441518e0e3c0c31e88fd1db904de013800b065a05ec3e782c3101e251c607819110da21bc1c886ad082a181455784eb09863c6c2f840d18016009c06882c30267002c013817b0f9e09f2082ca291c1e1eb2081c8470d9d0346068801a81e70c1ca6140d183860342074c42b24150326a5982e916d102ee182882f01ba284c5088cb51a1e305481e802925020d9c01540b98cde170c41787d5142628444d08cb5182a2bc4051928106ce264a024d1d31326445c4c0402b8faa0b2c65c4027804e02e418d800b080609cc1bf882f1422286461984110a7a21b44378177009200ac2064049982a0dfc1828205116a281c3828aca8057009c005840304e60dfc417853d10da02ec50c8c33108e00ac02440bb804e02e4005843a80930e9c50c8c3308960cf402440b9804e100c139837f008602a44a38142816718b41f8409b9cf21352047c621079d01d60d8860480930184020c847081d00ae2bd84d4804f009c00584a50056110458386cd0c5a251c5a34027805601041bf8fc1004e0124589861d01362c3a024c02b06fe002caff402780560d4c219808f004d0106020802b06fe0df4024835301d21f3c19e8b0b001e277443697151f561ab435d860509ae01d2020c02b0092000c02040758e7a0dac39b404186fe042c58d402b8056012402080748137251c011404180060542015c04100ea0124013809b016500a6014802b068a293204dc44b0dae010c38883a7010720bc5098cb51e3a0b2c81e8a1918663304734898d1a1e000c3e78d011cc61f54436817714c226044be88c1117a255c4c988e5130624149408e1b259e0ad40418a8d0e72077c413870906420c94293827a8083009c03a80b301720e9c02486d7089601044178a13196a3c7481e8d0f05961f3c3ea886d0d76026c182864718f632e204dc82f143230cc6608e69149a2c944c0895701050106021821f105e284c65a8f1d207a28646198d0f05960e9c388844b0f9e34043ea886d0d7601044178a13196a40f450c8e691a1e02ea020ca4d1612300c96782b500821c2439c40699a021f3c4368177105e284c65a903d143230cc7348d0f02da088c04d8305085a31ec51c8ecb00d102ee1828c7b00d1026e52680a3013502e603a802700860cf41d3871100921b5c225882f142632d481e813901663c74165882f143230cc6608e691426343c3e78d011f5621b435d8c03259e0ad439c88270e1231ec4be89550106010458240b3820201d2051d03d02da088c4c0409b82ee255c4e083890861023e017923703d200ec05c407580ea01240018b51105e29245a08a99021501d603a882f1426003c9bc40758092009c2258075105e284c50c8a11196a343c0078e69198230cc60a903d18fa2c9c0478f1d0596260404d92b516b208140aa8acb02e63eac940899281370b2c4c089570dae112c19e80838f9e340443686bb0862028c1018083222a13ec39e408f905e042c1a340758092087c03a808f256a112c41782cb01ba284c50c8cb51a1e003c734903d18fa2d64034c7cf250201a2047c075009220bc1658a13196a3c744178a131a1e31f465a903d1302249c50c8c331cd2003c10f80430e22112c3e78d0105ce21b420a87fd161600bc089848b259e010203ac0490016000c08581048093002c5a980491f8220bc50c8c3300ea0e9c59c844b0bce5d0a024c00b16a640ec02440518d7e10ac43840498016010c58e80cd0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f4b8a8a1d1162284c4638d092e12019410f953d078e016c20284450752267c680845104f23c8a02dc00b0b7e016c1f4810b0605019600581ed03c64bc414e404980160be41cb859f024e328c2da8697087a2d840d38d75285a4a5c123404394aa09b45c84025905e284c68488a1142230540248013008600942fb800981d209b47d58b6717ee0c34213925f0012400c27840498026010c012882f14263424450804880b7002c1c68f77246e5ae401d80170d2e04bc30285a909d611dc2374049943a22c45098cb5153201241e68cc3005349e420d845108a619d4339922700510126005826d172216fc5f140438016087c2af8a5116fa1fcc1da8b71105e0be42df8a13196a010c2f6866325e238bc6d183fd0ef20eb44ad4043801620bc5098d0905f20e5c37f84a725421c6c3bc82eb03964b641238eb303fe563433d939c804b087c00986590bde17b4012802f105e284c68486590bda129c01ec10b05d63f1ca668717285500be3358f7708164fbc20e810b1d0a14ac2514025802619642f6866b0abe009c5b8888b1aea102c90f8108802717dc012802f002647744178a131a1222845088c15143230cc01e8b3506e22d9a01eccb5014a052c599837116c900be09e83db081a11f44178a13142230544378f090c660022009c21f0026009c1e6802508963d7c4178c751426287476b8d09196a22c4450927908a2114c9138557005326045444013804a004c8678029005e2f5ca478b66805f20bc5098d09114209b2015c68f19ed00a60058397105e284c50c8c33021634244508fc7007a1162009c01f0abe29445ac8b7b16fa1fcc37f882f02de284c50c8a1b19e2342465a898d1866272c1448e711e162fd433f8e391b46367c0a2813f02161abc0098adc804b009416b83da804b00948ee83cd0056009401491dc804b00944178a131a12228450c8c33219e00bc8ee826d08b100be017800b1a12228465a838b02160bac7e38da3007a214c5eb8be107ae0f54738867d025900be59385e70559009610f882f142632d4012802724f20f34175802b021500960058025105e284c68488a1143230cc65a838d005e558c01583c7066a433c237804305d63f1c01e819e8087002cb5c84bf0a6a48a466c402f805e433c0058d09114232d41c696b90a86042c1758fc7007a214c5f083d707aa39c4096403d801632d4684897517b20a240a5402f80160e345be89750559009610f8025219e009c1e68029005720bc71c8a13143219a433a8c3314d208fc5eb4029905e284c65a840124f1009e2af8a5116fa1fcc1da402580160e34b5c8f750362074c26286090c0a17b407f86930b0e3db433180fd0a1e14340b882431b1e38e200fc3190015003eb43802a8017003c005817b0f9e05ac00f832f043a04ec730880f108e00f4080400f803e003c01386d7014601240128029005e2e243098042805f00a400780490146009c36b83dd003e22b43e78e3f00aa3404017886d1c72284c50c842108461a043418cb51a1e39a46198a4d117a26044f88c0b1206044c39b8fe3036a43ca021c01f115a002c5ad908f1712303c05c8068804b00a42ea800f0092028c01386d7004a00be1ee801f115a38fc02a8d011c72284c50c8a1d084232d461988b1149a016c3c98c0a8053003c00f88ad0092028c0058a7519ce0192012c00f003e22b402480a300162e545ad976b000653d405d810a801f00a4054801f082e00a419e800f0016007c5248b4316a642dc5a3882f00aa34042118a13143232d47348c3302da4a240c5400f8052009c007882f142632d481e8a1d116228646198e691a1e0cf436b87cf1a0200941ee8d9d181620942ab805b12ee4a246548e711fc613dc8794025803e4e9a007c82f0016007c5ca83dd00522edc53a80250e22009c36b8a131432287465a8d0f001e30cc4589289133236746058b811c0a267c3408b1d2e9a04d430b886d051623141388c7e8053002c00f802906f20fa429e882f1a0221b450c84450d5a30cc01781c5079d00be423809a8053002c0148b5300062d4400f8b431a02106c1d540298baa0cf401386d7003e105c014802f07ba010c4178a131432287465a8d0f186622c481e8d9d181620942ab805b87ba267cb4387cf072a01d44d882df08f5010e00f841700861c440058a75178a20bc15487d910da1adc087402f8016007c02d819d0052105c0218711004e1b5c5ca802f010609d202dc029003e105c02187110baa0cf401386d70016087c4a3882f1426286450e8cf1196a343c61988b1005e0f746ce8c0b133e20942ab8aa90846016c81e87cf00eb0e544d880dd104e0c2439c8e712135016e5098a1918662f1402d93e7174d00be00f90968053007c20b8043004e002c1418f7700ea00bc0144075804e3ddc00f84170086002c141894700531cb4417935d142601c465a859102fe5b4433186ad1b3a0b22013c0270462007c10e813b0b1e048a013c027009200a400d4049803e002c28d8066805301d4005801f082e009c0518131105e284c6788cb51a1e40f40149583050a3c7c35a804925025a1c5ad4075803e105c01380a30086251c03a40a3803e002c5fd4075803e009c20b882f1426343c6788029050a18bc1404065803e002c45c8aa91729009e00d801f082e010c013807b005f007c86e912102c2029c5778740804f) (ReplayFast.packedGroup 6 0x473c7e780a31266232400080ed03f1038e5268a9916d50356004802900ea016c06880d50ae2002c1c58ea303820376005838b0ff23ddc0268fa91f4612f400e86050a1e14d429893250dd248a482e40d582e2035420a80d7084e0a3c06dc6af16c9035e005838b014e3adc0389231194e03fc937971703e25c6206ac86f195640c2068c00b00b601d44178a11182a284c65a800900fe006c050804d01a2498c06a87790382222c3a185b70eba05d428a82f11b61035606781c081a3201cae140cf8e86027c15f40a1801601fc1c581d11d46180c5718fa901fe15c43cf82bf0fd21c94a1685350059016e03a882f142217dc014800901421b5c02d80cf01762dac001810b16d102ee005866b071601a475180bb00de0ffc3339243245e039406d811b083a042c2a885331d0902ee005838b1d4619ac75b865f0216560420a83570176039a067c82f142200a42fb80a10dae016c03a800903720b14064c00b00fe19ac1c581d10c062b8c7518fa903e60934adc8eb701774aac297841c814f002c1c5806d07fe532c917972e8147284460a8a13084e1502050c01b00eb002c014800901460284b84935d04f201c475b80b9007220bc50880e9182a28647348a130bee5c547d588c5124a029c05d863500e900e600584c921ba00e489040bb8896087c04182e129825bb406495a68173002cb84935d00e23adc1fe81f3111603dc17b8de105465634a4e82cf1c5a00ec62885eb1aea359c98f40a180120284177800b07163dd475b80a9016a046c9a68570816b002c86e856b0d1502a604185708143002c004807f01410296005807f07163dd475b80f700e2132c9468fa90ae214c429a9073245248c2051c009008601ec017c66b005e196486885ef0c0a1414276409b80160e2c7ba8a9b1d6e3ea434790d0810741f4005407596560dc45ae405d9eea3adc3478644805350d40148008808f0234a4e40438016132486e9121005600e61038e2c8053002c8ee970926ba01c475b8b0b0c6a2dcc22b84c9128e592cac940279a0220bc63a8a13143a003465a88b124f2408c012d2270aae31fa006c41b1dad0026004800d00b9004e27e800a801b0024266800d105e284c68488a104da3a1c37f8cb505122864619814b008500369bc80098052004c02380251ebe00245c88b7d14da026a004c029008e00940138f5f002617dc4178a13143228446848cb51866305445080a5115600240a5800d00b6020c5ad40279ebe29445b88b59004e20bc56388a91426286476b8c33239a2b12012c0290bee009436b803916fa29b45b3882f1426284460a800900b7109c1868c151caa473c67080a28073009436b8029002617dc37f8971105e284c50c8a111a1230cc60a88a1115639c403a826d001a00e41348427095100e636b882f142634244508e8704da00e402d81c0814f2c2405a820924bd00365af8807061a003202dc00b0cd60bac44585b7013e025c37d805b08f211ca051d1d7147100a60148047802602a2014c0130052011c5c88b7d14da533c04dcbb31a0220bc63a8a13143a3b5c340821881070f344178c751426287476b8681196a22c40528f891cc2267c8298450808f009436b882f1426342474388a1008e01d600994348053004c01495a480b71de417587e9103d00a64178a131a12228401286d700263a1c014804700b501a60058f771f46102a02dc00b0dfe0e2c2af8b750c062b8c02680ff039631746438b73094e3e8cb704029905e284c7438d091142009436b80130052011e1368043880200e64178a131a121bfc65a8289142238bc42992a107ae3714256897d0bb60632014c00b0dfe28646198e71142634241c5844b067a157c5ba80611116074417c8b7f055600e43f48e1316e5009600d801380260094014813d06aa0c6c021840d08fa566a021c31b027a00bc00582731eee1bfc2089709105e284c50c8c33115639c407488c9008600f420281ab1f12398435687c9091e18143038eb109ae1cec1008a8d131e0c544ac848b01ce050c0f28ef704ce5c4a021ca19186614f47778d2c807b222c00597091eee00f491484390d9235d4a3e92030d2e079ca01403d801607441c5970924624064038843d240603ec01d4029805200944178a131a1222845088c15143230cc00985f700863d7c01e800900d100f62fb86590bda129c01e8b2716fa2dc45ac8b0b115622a407781fa808700a4012882f142634244508a11182a004c2fb80430012010c2258a19186633045098d090abe2c9c5be805b16b21fcc4558fab040a449c0b3809f16160b943ab8b728087284c68486590bda129c01e8a191866042c83f4029802600bc012882f142634244508a1d116232d4023806900860f340148c7480d3284c68488a1143230cc5938b7d16e23a1c45591270729011e009802f1eee0094417805b001620bc0748a131a12228454c8a1919825c2413697151f562cd45f18b19118a222c0e88925008e1054914886f0d921f247d784670df5011e0058be30716112c918901903fe01c483d81e5008e2e8a02dc00b0896286461997090abe2c9c44585e716fe3ac43f480eb063a02fa017c6590bde00bc2f64025802600941aa86ff027a104436b85f7105e284c50c8a1118663054b8a8e7100b610341868e5524be475c4c7820901c5016e0058355105e286461986ff1ce2)) (q (ReplayFast.packedGroup 6 0x468ee800100223dcc00d807b00160be43a896b9005616cc21e881d0f92303c06d886c8023477403d80770022002c00080ad06be01ec05184f30bee116400d8f7514822c5c58286ff0cd203044e78a231b46322c1e39401039626bc38d84a70bda39ac2b787c9038d030635786690dfe317c4b588ab1f5603a465588cf1192086c4bd8dff09422a32056c3870c662cca051c00b003600ac7ba9341280601cc14b8bbd010318e4971407780161d440d8801b2d7216cc262850c80df002cb848aa6801319d4004406780e25ae202cc11d0ce20f2c0a7405780e20792018d3e3105d00be05c83ce80231d0c502801a801b4e34005400987ae2162000c001001a1114033800b001a0004222813d0012004401782ff19a2123c24e402f87e2184c1e78405002a02048118e61081e1f2475e80c1004f002c3a185b71812126c395881d097a07ac17d82bd01ce0f0a008c011001a0004202813d001209cc6ef83db004b115c0a140158e8a028a008c00d00021114811806e801b0034008800100121c4401280270836340453a8014804f29445c08d01059601542118394804b2dc452a8b95153220ba006c001005e3d7c0088009004e00c402b800d001600c41e687f30e221d7c668802515fe2c94596830d23fe0694511405780160024000802f1ebe009c0188b5900b2334405640318062002a013c001005e3d7c008800900ae01dc006800b0e2233444178027143229345228cc11aa101de02b802f16b201dc056d5af1ac901de005802f16b2294402b80011ebe0044004879f19a2399cb7b8b2716e628440aa88a91a42209c414830f06220d0c3f28a8b15d9015e0058001005e3d7c004803196e22d6c1868155165233444dc402f80220004018802f00ae003403b40a39d7e002a03bc02f2869015e5b88a551726138c1f6402f801600c400880091d9200bc02b800d905e106c5098a1d001a32d4458927919863eac81180e92e2a489c2ab95f680af00440008a512b5e2dfcb7b8b2714320114619878b0f124e5c1ca402f801200c4008800117261f64735802f08ae2e3a018c00b0fe6004400080090e221d7c668803100ae0164417802588360f345098a1d001a32d445891ff24f2330c52e802480b300440008a5116ea5bdc33785c302f1015e5b88a551712138c2e18e391c5e20bc1ea83d7142633c463f85131f5603a4b8a8121076207e4464403180121e7c3af87f300221c44733882f142632d47d5802f1516381446789f30062005493c805700b21e6a018c79f1cce551a017c00103990046085882f143230cc00886d7000200243888031005e540c2fd8dda806300040048711105e28646199503005e1c1c6e690231ce211a2017d4dd16fe2e4c53880268023006c004801104ea00bc04340158836009a008c011001100060058009000201dc00a853d07d200c44178d011cd621b450c841508fa0f6c35b8c3307160f3c9188ea303fe134406e855c8063000400a853d006211f443740318012000403b80150162016c2b840158016000409e800900fe0c6c05183f101020054206967b081e18a41e880cf0061005600080770012028c04080a1002a0d6a051c0010012028c05c8457079e0f4430f82728147000403b813d07b61abc0518e550819028e00080770012029426740778002002403b853d07d2028c4368d01082a11f405680bb006102b60b880d70921028e0008009014609d42ad40a3800202c204dc11b013501de0058001027a002403f831b00ee0fc424680a3081a59ec20783e30181028e0048001027a01dc24680150192124a03bc00b00fe0c6c02e840d2cf601be085840e80b7002c1c58f7500de3ada021c069038100a6005838b1d4619ac03481f12baa48dc069940324de0394b7e865f224a1072008c04300f5000601480010022016c03b882f01c6109c0c1407780b6028c00880010052002403b882f015a2a648aa407780160e2c7ba8eb700e2140a037c4cb00e21ea40f2804680db042c005806d0716560420a9707268e48c202dc0090002028c0118275010d011e005970b030a1cba01bc4cb00b500460008077154e00440114015801607441c5807f0e86013400a806f07fe5d7c80c84bd245213942884015801601fc026874303a2222c07b8eb702ea1d7426382f10a2230246d840118016002401680110f9200540d483ff01c21a6c71b85f30986011c01b82bf0ae10056005888b01ee03442659341002a01cc02382f723fa15c2068c00b01ee4a3439781f325e201cc2f985b5011a15b42988570805b002c445838b03a23dd407b8eb709961a5c94685f30ada0234294872f24520cc42418481034e00b201ac0d1006901de004800101460354249800b11161964085807701ee03ac94681eb09963b949a082f70546097c07685af0e46005a076c88b1d8206ec37940eb80ee03ac07b80ed008f002c26584c30e4a011a076c00b0cb21cbc2f98e2d011a16d4297876c80ef002c32c81a907fe03840b285f31c6e01da075c6010015035600080a307f20022068c00b11160e2c03781a90cce40643639228806b002c03f804d02161d0c0e8888b01ee3adc3ae81750cbe131c17880350ada162c3f840a380022a9a03ad44b17590176005838b00b9016e34785ec800317dc014882f1426284460a807500b603a406880d5051e1ae4071830d181e) (ReplayFast.packedGroup 6 0x34244508a1918664e9c1f080632b4901ae417835f01ce3dca031ca8b1589008611a80c5013a222c195401f803e008c00f8021020e1482010c021003e087c3f98063011250c45098d09114201ac9d3862d076a2c62035c06b1621018e00f806280d72e240e88bb280c70004087929d02ae034c00d40218002007c1a081150036070431680630a41007e010806b039a087c07f801f016a03ca00fcfc70baa0224a188e2f142628645088d09196a30cc4508853029a517477c82890e32007c0d781b31bfe03f436b82150b920b6207ec0891f8e0064b1d40b580d600040878169016903ce290862109c102d655392f101e500860358115000205e40a2802080d7073403580ff1f8e03f405a801902732f8c0018be081fb01ac0e68001033e05f409c80fd034904e60c38433027208cc0d3406b839a074c07f8fc7017a03ec0358089003101ae087806a81f73f1c5f08faf01f60a6a035c01908be05bc03540199c5e20bc3318a13003217b20e9c1cd00020be40cf817d030e072c07f8fc7027206942358719185e06c45158a62834b38bc33181b0827304bc2198139034907461c283b4839b03fc17541c780062f0a0e2c0031769003e545800e80174a3400541c39a0a002a0dfce2d001506ee917800a8373180c00541b599a2002a0d8cbf90015049e093800a835b238c00541a7a462002a0d2c47f001506865de800a833f375c005419dac96002a0c7ceb700150636921800a80fb01f4005418b8ff2002a0c4c563001501fe03f800a830f0bcc00541858936002a0c1ccd9001506069a6800a811b0234005417fae12002a0bed6b9001505e6b65800a803f007c2a74177abaa002a0bac01f157105ce9dd800a82df25d40054169a68a002a0b3cf65001505964ad800a82c72824005416185aa002a0afd403001505769a0800a82ab3a8c0054151a4de002a0a7c3f50015052e919800a8293007c18b41459eea002a0a1cefb001504fe1c5800a81c30384005413d8666002a09dc01f03c104de00f81dc826b0ce40054133866a002a098c3f3001504be1f5800a825b0ff4005412383e6002a090c1eb0015045e0f8800a822b0e5c005410f871a002a084cb9b175a3cac9fe8cd2801b19bc271867314ba2cb45d9800d158e38141ca41058b6a1bd207fc847000102f6080800080df28646198001074e2cac2f38ba48043140c553400d80de2e22000c001004226d407f81c1001600040108089001a48bcaea815f07520a6407f835f03e212543a58ecf049e141c05e802281ff002c000802101120d7c00681f12baa1fe491784951bc20384027808d1d420ea2006c0010042003405ac509070a1482010c0b50042008a06dcb2d070e2c42036c00b1d6e06a40364021801603fc05a800106be036c75180211ee6070403480dd0ae103fe00d80b580160084000835f1ee63dd406d8eb700e24d7406d800100422a9c005835f1ee63dd475b807b016a00aa06dc02100020034033c0112bfe0e1c46b402180ce008407f81c08043008400680fd0001019e01080db001a00041af80fd001607c419b80e100ce4d72010c0210212008a010c00b021204140f880db00020d7c91b926f004104260058105245e4d041ff800d128e011a082c00d0a420414083c62d093d04160058001001a036c1af8f752d7201c434b81e5022e013c0ae8bf881b7003400080db01fa01ec07fc00b0e961d3a07ec4a906e6148206dc0db00f5011e265843d008d036e00587f9001a125c319852080230c6c1c38272801b000400880890022000400689b480df0e0c59640218076181a006c0110002036c037802300020d7c0068011004201bc07e8001043e0cf49d3838516162c64588841b079a1bfc337886f10aa1ac47c487e314520c4c35686bb1c1e39e415b40fd8002002c0e08f7702161a9c22f957326c103ee58c8385172101be0088021001600041af80e91d92021c266806f01e601943a885b703ca198c199849505ea0f1c123881d10aa07fc3e48e3a81e7002c043806f09fa0794032821105ea091a074c00b1eee5c24032833307520bd4123821110b5036e202838504e5008601080110002433c1c28b0b1bbe2c5a010c0110002042c867845f070a4094585401180220004139838706360dcc206802101ca02ca010c0b1002300040748f7301b6021c00080e9009a036c008835f0046004e00581d100264bc434b83fd2032500c921922903ce17acb48808c8027002c445921f002600847b096df2682507492140ef8016196400985ed0bde1314a0e40eb85f2222c2db803f0ea205240768af70ec207d437940e981b6004407580e9004503b600593410b3e256c22482cd1acd03ae06d8ffe81d3002c2a492d881cb16fc00540db8002036c7b980db002200041af803d01ca0284073c1c1016f002c026803d013e3e8cb7080e7020e159c9a08565016e0cea073c00b013e3e8c02696e11116487c6ba803b2452450c80c84b91f51039601e804281b70044000835f01b60124799900b00c7222c01f92d90f9221b443786ad082a018c90f404980160be4445970900ca012412384491a3e069c11d96b881c719ac44586590816487c6ba81090bd9036e17c8011111600041af803d01ab0aac91b80d38d4e0702008c011154d034685282468183002cb5c868f030d028e5998387162d01de00595dd09dd))) (q (q (ReplayFast.packedGroup 6 0x54000826f046204947358001001a203c35786690fc61f940178631005900be000800d001e1f943f180f50d5e19a437f8ed51452288c73f896b1e1221c462d821b00662322016c00101ea003400787970f323c2443886e50bbe2714516819719bd0056000801104621abc00c8399002a022a00cc001077d00560be87a300e2045417c923700ee1f9c296877714ae0342008c101000200540a0801101ea1bfc4078019032209ac213802d04de081401781470b8200c629d8db4805f00041028427005e075c1de853b186d00be00080f5084e1bfc0929079128630cc4d287c90382222c2db80971dd60932016c001101e00640c8842704d600540a080f50dfe087c08581d701260ef40168147069617044f583a1089a21dc3b789cf04a6095c12a86bd15ea24044c2813723d61c72016c001001a003c08583bd0126075c00c826b032200540a0801101ea1bfc335802d02b60da402792c9035a436c7ab84db09b2171c4e78c5f188e3734788876f03fe227c0b98987049a1494adc958a805b19ac445803f243e197c0764019802a00440218022802b0404000801101c61964445880f002a064408581d7247a1ab490f8086802b038c0778086802304040088001101e0644213810b074500460088f8d0002003407a82310022050433c85f70216075c6d18a291456383c4f68d9901310046008807b000208c400a8147257e117200ac13f028a00ac0ae815f00e60bdc04081a08023000409f80c10216075cab98182801f0004116400d800205aa001c00b033a0362000c00304e602cc001800f00320fa4000851b1a01000600780190506000c139800d000203fc0088015004a023c000805f00e204c40918135003a046c2588550803b017c0988123026a3ddc025807125ca14e49e9801d07490096087816900bd00660018273001a009400ac0030161003e001800d0002050c18d800f0a7a005420680ff27ea103a00ac00d001e00042ea80188023000c00682730c6a02c413a83d0801f000c00680bd001e12d405886b7005d003e75e8e670ab9000e008800f001a00b400a80ff0005005600689b5002a0222001c45f0082000c1c28b1c805b0d7c0aa8001025e050c0998f73029e48d4a5b81b880230044007835f001a000401689b50112045c0c5817702960384023402d801e00442ea800d0002050c7b98019886600c2008c00f001a00040228f73136a053c01680f7076d003e07f800f003220bc00680012b02019c2258143002200e43168060807300340008019001e03fc417958100ce050c50c8c33017a332ca4f844b0022017c03880390c6a01ba033d4f5000622e2007c019001e03fc0338001298208da033c1c71789003e00c800f0baa019c00180cc80cf03fca804063827e053c0c6815503ed003e00c800d01fe56040078415006101860e28bb6801f006407f94c10082474435680ff105e28646198e69142632d4000860509ae376c0808be914e20e4c93d800e80832e4c0018b94806303fc000844b025e050c09f814f034e04f405a804b031e4d749a38121036205c452340198062006407f8001020220bc5098cb5134219bc2e18af1274a4a243168041163500c600c882f143230cc50988c7001a000407f803100c229745c48bad1e564ff45da9333021238146e68ddb240e01d475a8c1b2a5a1d0c03e81ff09ae16dc467804d165a14444c58959097a36bc055825102420722020c7d900810186006803101f22a9a018c0ff0032003400080312666011405e804d0566012c048805f82fe4d72025c0710246052a022c1170e8a070c2a280f701c2058a018c0ff003220bc000803114ba2e247958bb502020e4c0204031803200c40064041943230cc702895d008900c600a804d0002040404884571eee05fc25780f726ba1a5c091816314f606fa00cc82f001a00042258143003203fc31680108033003441780010286112c07f80b5002218d4b74806e802328646198001074e0abc58d400d801a09cc059800d06aa00c400883e904e610141c2882f143230cc7348a13118e342400083a70a7a5a1c6808d2f1a5221b4519805f123645f4423854c8023003405e844b0062000429e8019003e00440204033839e2a346ff403181fe02f4018800d04e610141c2848f105e21b450c86ad0d6e30cc1e78e790ab100c6000812f017a003407f835504e60064018804d0066121c4ee8d090c4218d41e783d102fe079402582f7094e12ec26092a103961de409a82a304ca0232019c031009a00f409f801306b50046006801106360d5400083a7105e21b49ce8a190d72081461980608063000400fc115030e051403240198162003600f8001074e03fc1758fc7001a04e403380311c5e20bc0a68a131432342465a88c71cd230cc45082890e2e3be44c0817512fa260ca6091d12b02018c0198425084631340fe8be8801b006405e80ff05d6007c00d8023001a112c05a926500d5006605e80ff1f8e0bac00f809d136a006407d404b82fe0794062812f2dc217c427384e9011a0f9c29f804a813b03fc7e382eb003e02740438aa7099a0064026835f00263dca04ec0bd01fe3f1c175801f013a00f47b9801917c23ebc14d409d81fe3f1c175801f013a0d7c7b980a3015a3b5436d8b1a816b00041d380db02b1027600c8458801b007c4da800d1c7238bc146882f1426) (ReplayFast.packedGroup 6 0x50433785c300120e9c0088711002a075c04983bd0e0e21b4931886f08da1aec35c8a291456108421189a313da232445f87710ede04944b981bd0a3e148c0a480cb0bd218ac25b4005800a001c01140058002003c0068013002a024c1de8e6b0462075c383801100fe09bc00381410cde170c00483a70e2202540ad80170322081470a8e8d061e0c444ee89e5134232d4463891710b21dc43b7827f0a3e148c5728005112e17a448e88ff09fe0a9c09d822a802f04bc03140078002004c00a83bd018600040088013002a0ef4735823108ae005c004804500be01c409887b50246058c0b081bf14f6001c06f4017800200440098015077a39ac11884570172021a00ac8470013000400680130022203c00b81410cde002410e838f002a330c7c487c90f3e06d400d8a290d6e09bc4a08147069a009c0e04009802e008c000800d001e004c00b81410b86203c008801f03ae024c1de87071cd608c4050826b0742066447e8a230d7627ac0048152803f000400880170282007c0678782803f006c00bc001101e007c2278001003e004c00880171cd603e4118401f800200441de879f1cce021c00083bd003e087400881b50f3e1f2440780130042017c03881231bc200d40b082930eee5c4c019403580221e7c02f81231bc2418c0388e6700263ddc25785eb026a0a4c2bf87770067163430240218002377c118401f8002004400b814700021e7c7338260802f000440780130022029405c8191046200840924013820200044078013002e0872009c001003e042c0eb83bd0126203c01782310026380c0c840138002004c0a38011006a098200fc00102160ef4008880f00ba1932009c1010002007c080800100260044407810b03ae024c1de802f04620324326402f8002003c0068707028219e46df886f145627b43b891e904ae0ecc4ed89e32565004e00080e30462004c09240218002004403f826f06de081422587f3084e3df44378943077a1f8c3f28cc10f3e3c24733808502b624ac029401380220174080800d0002004403f826f03220dbc102844b0fe6203c13584271efa21bc49f8943077a1f8c3f28cb5129633043cf90df1e12399c172875702b500460008011028e008435b8013108e0efa016c019005a3c0a00cc00d001e1a0434189808023003400080f500220874017826f1c0a2b1c01080130002211c0eb801900661aec7814019800200340eb8da3003228a401cc6ad057100ce006800f0cea19cc4c089930d723c0a017c001004200bc00980110fe600cc01c8349108e0e8a01cc17f00ca043c7bb8169253a052c0d592f100760412019c001043e049410e80f50dfe05040e08031032202241a48d550d761ae4323800d001e19bc01985c3119202144c9892b041a11b49318005145228bc25689a3116217a408683f68067271c0064031821e3ddc94e86a6805f0004009823100421abc423801880430404009c00100220874407841b0026051c8f8802080270004008821d002609bc407801500020034007821d024a0e0407a8e05101e106c1e686ff021600bc1c78f8919862b7c3f186ad0d7628a451781950c0a264c73f8e0f1162083426b84510e32088439d402f801e00347028ac70cea19cc1b0402d8d7e1af44c94013800203d4008821f0026049400f800d001e00040a0821d101e106c1e686ff0d6219bc2e191ff062a0c4c1c78f89145228bc3f187e50d76268c45880591192264c1cd8903041a12b40d185e9026e04448fd40138002004410e880f0042004c2c1814680270004007800d0042004410e880f0026049420d83cd01ea1bfc016819104d602243238f551c661aec35c8993041a19d40ca8ade805b043c07440218002004400fc21d101e005e085801480270004008821d101e004c00ac0010581004e000880f043a08c46ef810a80230004009814100f200440098015005a007c0e08001001a003c0a085c301ea09bc1d386ff0b6e027c026884703ae024c1de802103223a3470a89dd061e342446391271eae1dc425384ad0a1e0014274891d04b2005a010c13f016d004e000800d01ea004400a802d003e09bc1d386ff024a00840a385c900260644102884703ae024c1de8e8d1c2a27744f2830f1a12231c4a291270ee204a4078842f015d0086000800d01ea09bc097888b0dfe008401e81d701260ef40c88e8d13ba342446392691eae1dc40e584a704a204f42f692f128ae064c1f384630b5e274200fc001025e222c0b28127035204941f3801f028207040178615028d00be364811511164b646b6921f09320542016c02d00460004017826f002200b40a085c3101e005407a86ff006606442138205006100ce09f80e6805f00440168015004600040a0888b005e00cc35681c1007e4b6490f856b01d900ce000800d001e170c07a86ff04d623f44db866f101e066461d87c90fc61f9408e811f007e264c0ad820d186100be17c811511160352016c001101e005400880f50dfe049401681470b9200bc1378013032209ac213836f2499004e000804d028e049409f8013045100be008802d002a03940758086805b000400a8125101e222c07a86ff007a0644135817f084e00b4137820520f2250c6608c331d1a26940eb87c91d620ca40ad80bf0eae0b4440d402d807a045402440158002004411886af0032211c00d80110fe6)) (q (ReplayFast.packedGroup 5 0xe004800d0002002c3e78011000e08744a38275099209bc0018e631bda051c4fc85ed00be32d4331819d10ae007440740038002001400684c90ef2000c367400b89e6002c004800d00021f3c118800702820e3c0098e6b1b7e28a45158e0f13da375408580988027001400081030019002e004800d000208c43e78011000e08740c5826f024a0b7c0cd8381001639ac6a183cd0255002e0028001001a13243bc86cf001606740c4808a80230014000832c800f00140008009001a0cb43e780110026064400381d7002a050c00d401580020644701880e800f0014000832d000e056c00a811b030a0704000805f05750056000808306b9004e000800900221f3c061800900020014196813f000e004400987cf1cd608c400a8571002e012c02f4015828602a40e04013800a00040088007065a004c08d81c1027e05140c040138002003409f808302ee06ec0b38141018e0f1c25385c30cde34c48ff4011800200140068009001e001c0ad87cf02161b3c0eb8443002209bc009819110da3a344ee8e0f196a27ecac0928120be452c3fa8e51144a044c00c8dc480270004085800702b600540a38013025500560028001001a002419680070022056c08581d7088608c404d801701750046002800100120034003815b0216075c2218231065a050c4078013028e004482b819080270014000800d0012003c36781d7067e1c1c7a0902315622772008c1bb025a017c0144007800a0004004800d0f9e0cb400a80110322004c0eb8707000e006e1378e8d187221b2003c005000200343678143128e09ac00340138022211c000800900260642008c009001a0014000801500221f3c196801b0d9e007c0a0926310de28a420a8e0f034e07fc1ba401f827e051402b818e803700140008009002a00443e7832d0186001402d813f02aa037200ac0050002002400680110f9e0cb413a8141002a051c00d810b03ae007c0c88021101e050c1378e8d13ba383c65a89fb10a24a0482f802c80434114004401f82020004002800d001e002419680110036042c0eb818b067e1c1c00a81470dae13cc3e7880f22de56040368051119e2ac42a1899513f2599a00dc005001a000408c4015800201a40c8800900021f3c607812a802741144074011801200043e782311cd60004118801102160024002800d00021f3c36781d7005e04aa008c001002206440028001001a0cb42648947005617b4890826f037e2acc33182050ef23dac459837480230024002800102e20cb43e780a7031e00447c68005187e035a008c001000a00dc1964009800a00040bd400788da0502002c001001a001410e8013000e) (q (ReplayFast.packedGroup 3 0x75c19f801504de043c08b81bb02960f1c2a1839d044e383c6e6886f036e10940574015801a0014000800900261b3c00181410f9e001c00b821c8027211c005c0090002001c10e87cf0495000e002800d001200043e7800302b6001c10e800b101e211c36781d7002609bc6f684611bc627ec01c81468027003400480010022000c0ad800b101e211c0eb8443004a08c2005c00900021f3c003844e800700040048007043a1f3c00580030282004c730880f002a09bc00bcded13f232d4006800f0012000400387cf10de05b4931821d00aa25dc19f845c802b00c40114013800a000400680090f9e001c3678847071d) (ReplayFast.packedGroup 1 0x80090006001c1a48d00800700240028001001a003c0088007043a1f3c001814100aa002c1d380130d9e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464883 : (runProg 6 (evenMask 217) (s2464883,get4 s2464883 0) p2464883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h51 h52 h58 h59 h61 h63 h64 h76 h115 h122 h125 h191
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464883 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2887,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u51 Z902 51),Z3832,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1520,(R Z2196 u59 59)⟩,⟨⟨(R u7 Z295 7),Z3305,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),Z3940,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1635,Z2346⟩,⟨⟨(R Z521 u76 76),Z3489,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1214,Z4011,Z1214,Z1214⟩,(R Z1822 u52 52),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z723 71),Z3656,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1392,Z4086,Z1392,Z1392⟩,Z1979,Z2757⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2910,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z3868,Z952,Z952⟩,(R u63 Z1541 63),(R u44 Z2233 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3322,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z3957,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨Z599,Z3524,Z599,Z599⟩,⟨(R Z1291 u58 58),(R Z4030 u76 76),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1866,Z2579⟩,⟨⟨Z763,Z3708,Z763,Z763⟩,⟨(R Z1425 u76 76),Z4105,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2025,Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3137 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z995,(R Z3903 u76 76),Z995,Z995⟩,(R Z1582 u127 127),Z2280⟩,⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),Z3975,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1725,Z2404⟩,⟨⟨(R u6 Z642 6),Z3575,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1333,Z4049,Z1333,Z1333⟩,(R Z1904 u69 69),Z2684⟩,⟨⟨Z814,Z3752,Z814,Z814⟩,⟨(R Z1454 u61 61),Z4125,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2067 57),Z2801⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u125 Z3192 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3919,Z1032,Z1032⟩,Z1618,(R Z2324 u105 105)⟩,⟨⟨Z466,Z3434,Z466,Z466⟩,⟨Z1184,Z3993,Z1184,Z1184⟩,(R u51 Z1763 51),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z677 70),Z3614,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1376,Z4067,Z1376,Z1376⟩,(R u70 Z1944 70),Z2701⟩,⟨⟨Z870,Z3789,Z870,Z870⟩,⟨Z1497,Z4148,Z1497,Z1497⟩,(R u44 Z2128 44),(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2891,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u51 Z913 51),Z3839,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1526,(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨(R u71 Z302 71),Z3309,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z3945,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1639,Z2356⟩,⟨⟨(R u44 Z534 44),Z3501,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1225 57),(R Z4017 u76 76),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1837,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z730 71),Z3668,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1400,Z4091,Z1400,Z1400⟩,(R u71 Z1994 71),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z973 u52 52),Z3876,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u63 Z1549 63),(R u44 Z2237 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3331,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z3961,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1696,Z2380⟩,⟨⟨Z607,Z3547,Z607,Z607⟩,⟨(R Z1295 u58 58),Z4035,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1879,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z781,Z3716,Z781,Z781⟩,⟨Z1429,Z4110,Z1429,Z1429⟩,Z2039,Z2785⟩⟩,⟨⟨⟨Z163,(R u125 (R u121 Z3150 121) 125),Z163,Z163⟩,⟨Z1000,Z3907,Z1000,Z1000⟩,(R Z1586 u127 127),Z2289⟩,⟨⟨Z424,Z3385,Z424,Z424⟩,⟨(R u71 Z1153 71),Z3981,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1733,Z2413⟩,⟨⟨(R u6 Z650 6),Z3589,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1345 u59 59),Z4053,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1914 6),Z2688⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3759,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1482,Z4130,Z1482,Z1482⟩,(R u57 Z2076 57),Z2806⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3210 u122 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z3923,Z1041,Z1041⟩,Z1622,Z2332⟩,⟨⟨(R Z473 u76 76),Z3445,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1191,Z3997,Z1191,Z1191⟩,Z1777,Z2469⟩,⟨⟨(R u7 Z694 7),Z3619,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1380,Z4072,Z1380,Z1380⟩,(R u70 Z1950 70),Z2710⟩,⟨⟨Z878,Z3803,Z878,Z878⟩,⟨Z1505,Z4158,Z1505,Z1505⟩,(R Z2142 u58 58),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2901,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z3858,Z926,Z926⟩,Z1531,(R u44 Z2225 44)⟩,⟨⟨(R u71 Z310 71),(R Z3313 u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z3949,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1649 1),Z2360⟩,⟨⟨(R u44 Z543 44),Z3510,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1232 57),(R Z4021 u76 76),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1848,Z2541⟩,⟨⟨Z745,Z3689,Z745,Z745⟩,⟨Z1406,Z4095,Z1406,Z1406⟩,(R u71 Z2002 71),Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3096,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z977 u52 52),Z3881,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1555,(R u44 Z2241 44)⟩,⟨⟨(R u1 Z376 1),Z3339,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z3965,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1707,(R u63 Z2388 63)⟩,⟨⟨Z619,Z3563,Z619,Z619⟩,⟨Z1312,Z4039,Z1312,Z1312⟩,Z1884,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z798 1),Z3725,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1434,Z4115,Z1434,Z1434⟩,Z2048,Z2790⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z3911,Z1004,Z1004⟩,(R Z1609 u64 64),(R Z2299 u61 61)⟩,⟨⟨Z433,Z3403,Z433,Z433⟩,⟨Z1163,Z3985,Z1163,Z1163⟩,Z1743,(R Z2432 u127 127)⟩,⟨⟨(R u70 Z661 70),Z3598,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1354,Z4058,Z1354,Z1354⟩,(R u6 Z1921 6),Z2692⟩,⟨⟨Z850,Z3776,Z850,Z850⟩,⟨Z1487,Z4136,Z1487,Z1487⟩,(R u57 Z2083 57),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z3929,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1626,Z2336⟩,⟨⟨Z484,Z3469,Z484,Z484⟩,⟨Z1198,Z4001,Z1198,Z1198⟩,(R Z1798 u115 115),Z2476⟩,⟨⟨(R u7 Z701 7),Z3633,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1384,Z4077,Z1384,Z1384⟩,(R u7 Z1962 7),(R Z2722 u61 61)⟩,⟨⟨Z886,Z3816,Z886,Z886⟩,⟨Z1511,Z4163,Z1511,Z1511⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z2858 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2906,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z948 u115 115),Z3862,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1537,(R u44 Z2229 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3318,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z3953,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1658 1),Z2367⟩,⟨⟨Z583,Z3517,Z583,Z583⟩,⟨Z1269,(R Z4025 u76 76),Z1269,Z1269⟩,Z1852,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z755,Z3701,Z755,Z755⟩,⟨Z1414,Z4100,Z1414,Z1414⟩,Z2011,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z3899,Z986,Z986⟩,Z1565,(R u44 Z2248 44)⟩,⟨⟨(R u1 Z385 1),Z3372,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1130 7),Z3971,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,(R u63 Z2396 63)⟩,⟨⟨Z633,Z3569,Z633,Z633⟩,⟨(R (R Z1320 u89 89) u122 122),Z4044,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1900 u69 69),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z806 1),Z3739,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1450 u61 61),Z4120,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2059,Z2794⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3183 u58 58) u61 61),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1025 u5 5),Z3915,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1614,(R u125 Z2305 125)⟩,⟨⟨Z443,Z3413,Z443,Z443⟩,⟨Z1174,Z3989,Z1174,Z1174⟩,(R u51 Z1749 51),(R u44 Z2436 44)⟩,⟨⟨(R u70 Z670 70),Z3609,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4063,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1926,(R Z2696 u115 115)⟩,⟨⟨Z860,Z3783,Z860,Z860⟩,⟨Z1492,Z4142,Z1492,Z1492⟩,(R u44 Z2121 44),(R u63 (R u51 Z2817 51) 63)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3301,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z3933,Z1057,Z1057⟩,Z1630,Z2341⟩,⟨⟨Z512,Z3479,Z512,Z512⟩,⟨Z1207,Z4007,Z1207,Z1207⟩,(R u44 Z1804 44),Z2485⟩,⟨⟨(R u71 Z714 71),Z3645,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1388,Z4081,Z1388,Z1388⟩,(R u7 Z1974 7),Z2753⟩,⟨⟨Z895,Z3827,Z895,Z895⟩,Z1516,(R u44 Z2171 44),(R Z2882 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2888,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u51 Z905 51),Z3833,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1522,Z2214⟩,⟨⟨(R u7 Z297 7),Z3306,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),Z3942,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1636,Z2348⟩,⟨⟨(R Z522 u76 76),Z3491,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1215,Z4012,Z1215,Z1215⟩,Z1826,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z726 71),Z3661,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1393,Z4087,Z1393,Z1393⟩,(R u71 Z1988 71),Z2758⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z953,Z3873,Z953,Z953⟩,(R u63 Z1543 63),(R u44 Z2234 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z3958,Z1105,Z1105⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨(R Z601 u5 5),Z3525,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),Z4032,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1869,Z2580⟩,⟨⟨Z768,Z3710,Z768,Z768⟩,⟨(R Z1426 u76 76),Z4106,(R Z1426 u76 76),(R Z1426 u76 76)⟩,Z2028,Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3138 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z996,(R Z3904 u76 76),Z996,Z996⟩,(R Z1583 u127 127),Z2281⟩,⟨⟨(R u65 Z405 65),Z3380,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z3976,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1727,Z2409⟩,⟨⟨(R u6 Z644 6),Z3577,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1336,Z4050,Z1336,Z1336⟩,Z1905,Z2685⟩,⟨⟨(R u65 Z821 65),Z3754,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u125 Z1463 125),Z4127,(R u125 Z1463 125),(R u125 Z1463 125)⟩,(R u57 Z2070 57),Z2802⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u125 Z3193 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z3920,Z1034,Z1034⟩,Z1619,Z2329⟩,⟨⟨(R Z468 u76 76),Z3437,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1186,Z3994,Z1186,Z1186⟩,Z1768,Z2463⟩,⟨⟨(R u70 Z679 70),Z3615,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1377,Z4068,Z1377,Z1377⟩,(R u70 Z1946 70),Z2703⟩,⟨⟨Z873,Z3791,Z873,Z873⟩,⟨Z1499,Z4149,Z1499,Z1499⟩,(R u44 Z2130 44),(R u63 (R u51 Z2823 51) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2896,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u51 Z916 51),Z3840,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1528,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R u71 Z303 71),Z3310,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z3946,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,Z2357⟩,⟨⟨(R u44 Z537 44),Z3505,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u57 Z1226 57),(R Z4018 u76 76),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1841,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z732 71),Z3670,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1402,Z4092,Z1402,Z1402⟩,(R u71 Z1997 71),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z974 u52 52),Z3877,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u63 Z1550 63),(R u44 Z2238 44)⟩,⟨⟨Z368,Z3333,Z368,Z368⟩,⟨(R u7 Z1118 7),Z3962,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1699,Z2381⟩,⟨⟨Z609,Z3550,Z609,Z609⟩,⟨Z1306,Z4036,Z1306,Z1306⟩,Z1880,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z786 u76 76),Z3718,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1430,Z4111,Z1430,Z1430⟩,Z2042,Z2786⟩⟩,⟨⟨⟨Z164,(R (R u125 Z3155 125) u127 127),Z164,Z164⟩,⟨Z1001,Z3908,Z1001,Z1001⟩,Z1587,Z2291⟩,⟨⟨Z425,Z3386,Z425,Z425⟩,⟨(R u71 Z1155 71),Z3982,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1736,Z2415⟩,⟨⟨(R u6 Z651 6),Z3591,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1346 u59 59),Z4054,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1915 6),Z2689⟩,⟨⟨Z845,Z3762,Z845,Z845⟩,⟨Z1484,Z4132,Z1484,Z1484⟩,(R u57 Z2078 57),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u63 Z3231 63),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z3924,Z1043,Z1043⟩,Z1623,Z2333⟩,⟨⟨Z474,Z3446,Z474,Z474⟩,⟨Z1193,Z3998,Z1193,Z1193⟩,Z1783,Z2470⟩,⟨⟨(R u7 Z695 7),Z3620,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1381,Z4073,Z1381,Z1381⟩,(R u70 Z1951 70),Z2712⟩,⟨⟨Z880,Z3805,Z880,Z880⟩,⟨Z1508,Z4159,Z1508,Z1508⟩,Z2161,(R (R Z2853 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2902,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z3859,Z929,Z929⟩,Z1532,(R u44 Z2226 44)⟩,⟨⟨(R u71 Z311 71),(R Z3314 u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z3950,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1650 1),Z2361⟩,⟨⟨(R u44 Z545 44),Z3512,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨(R u57 Z1234 57),(R Z4022 u76 76),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1849 u108 108),Z2547⟩,⟨⟨Z749,Z3690,Z749,Z749⟩,⟨Z1408,Z4097,Z1408,Z1408⟩,(R u71 Z2003 71),Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z3895,Z978,Z978⟩,Z1561,(R u44 Z2242 44)⟩,⟨⟨(R u1 Z377 1),Z3341,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z3966,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1710,(R u63 Z2390 63)⟩,⟨⟨(R Z627 u69 69),Z3564,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4040,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1889,(R u51 Z2607 51)⟩,⟨⟨(R u1 Z800 1),Z3733,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1439,Z4116,Z1439,Z1439⟩,Z2049,Z2791⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,Z3912,Z1013,Z1013⟩,(R Z1610 u64 64),(R Z2300 u61 61)⟩,⟨⟨Z434,Z3408,Z434,Z434⟩,⟨Z1168,Z3986,Z1168,Z1168⟩,Z1744,(R Z2433 u127 127)⟩,⟨⟨(R u70 Z664 70),Z3602,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1356,Z4059,Z1356,Z1356⟩,(R u6 Z1923 6),Z2693⟩,⟨⟨Z854,Z3778,Z854,Z854⟩,⟨Z1488,Z4137,Z1488,Z1488⟩,Z2086,(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1054 u69 69),Z3930,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1627,Z2337⟩,⟨⟨Z490,Z3470,Z490,Z490⟩,⟨Z1200,Z4002,Z1200,Z1200⟩,Z1799,(R Z2482 u108 108)⟩,⟨⟨(R u7 Z703 7),Z3635,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1385,Z4078,Z1385,Z1385⟩,(R u7 Z1967 7),(R Z2724 u61 61)⟩,⟨⟨Z889,Z3817,Z889,Z889⟩,⟨Z1512,Z4165,Z1512,Z1512⟩,(R (R Z2168 u105 105) u122 122),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2907,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z949 u115 115),Z3863,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u63 Z1538 63),(R u44 Z2230 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3319,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z3954,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1659 1),Z2368⟩,⟨⟨Z586,Z3519,Z586,Z586⟩,⟨Z1274,(R Z4027 u76 76),Z1274,Z1274⟩,Z1857,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z758,Z3703,Z758,Z758⟩,⟨Z1416,Z4102,Z1416,Z1416⟩,Z2017,Z2776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3103 u108 108) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z988,Z3900,Z988,Z988⟩,Z1566,Z2276⟩,⟨⟨(R u1 Z386 1),Z3373,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1139 71),Z3972,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1721,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z635 6),Z3570,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),Z4045,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1901 u69 69),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z808 1),Z3742,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1451 u61 61),Z4121,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2060,Z2796⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3184 u58 58) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z3916,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1615,(R u125 Z2310 125)⟩,⟨⟨Z453,Z3415,Z453,Z453⟩,⟨Z1176,Z3990,Z1176,Z1176⟩,(R u51 Z1752 51),Z2437⟩,⟨⟨(R u70 Z673 70),Z3610,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1373 u123 123),Z4064,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1938 70),(R Z2697 u115 115)⟩,⟨⟨Z863,Z3784,Z863,Z863⟩,⟨Z1493,Z4143,Z1493,Z1493⟩,Z2122,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3302,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1060 6),Z3934,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1632,Z2342⟩,⟨⟨Z513,Z3483,Z513,Z513⟩,⟨Z1210,Z4008,Z1210,Z1210⟩,Z1806,(R Z2486 u108 108)⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1389,Z4082,Z1389,Z1389⟩,(R u7 Z1976 7),Z2754⟩,⟨⟨Z896,Z3828,Z896,Z896⟩,Z1517,(R u44 Z2175 44),(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2889,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u51 Z907 51),Z3835,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1523,(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3307,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),(R Z3943 u76 76),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1637,Z2351⟩,⟨⟨Z528,Z3495,Z528,Z528⟩,⟨(R u57 Z1220 57),(R Z4015 u76 76),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1828,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z727 71),Z3663,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1394,Z4088,Z1394,Z1394⟩,(R u71 Z1991 71),Z2759⟩⟩,⟨⟨⟨Z35,(R u57 Z2926 57),Z35,Z35⟩,⟨Z956,Z3874,Z956,Z956⟩,(R u63 Z1544 63),(R u44 Z2235 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3325,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z3959,Z1110,Z1110⟩,(R (R Z1687 u105 105) u113 113),Z2377⟩,⟨⟨(R Z602 u5 5),Z3545,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),Z4033,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1874 u5 5),Z2583⟩,⟨⟨Z769,Z3712,Z769,Z769⟩,⟨(R Z1427 u76 76),Z4108,(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2033,Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3148 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z3905,Z998,Z998⟩,(R Z1584 u127 127),Z2283⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3382,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1150 71),(R Z3979 u76 76),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1730,Z2410⟩,⟨⟨(R u6 Z647 6),Z3579,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1339,Z4051,Z1339,Z1339⟩,(R u6 Z1909 6),Z2686⟩,⟨⟨(R u65 Z824 65),Z3756,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1475 u89 89),Z4128,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u57 Z2072 57),Z2803⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 Z3194 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z3921,Z1035,Z1035⟩,Z1620,Z2330⟩,⟨⟨(R Z469 u76 76),Z3441,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1187,Z3995,Z1187,Z1187⟩,Z1773,Z2464⟩,⟨⟨Z682,Z3616,Z682,Z682⟩,⟨Z1378,Z4069,Z1378,Z1378⟩,(R u70 Z1947 70),Z2704⟩,⟨⟨Z875,Z3792,Z875,Z875⟩,⟨Z1500,Z4150,Z1500,Z1500⟩,(R u44 Z2132 44),(R u63 (R u51 Z2824 51) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2897,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z3841,Z919,Z919⟩,Z1529,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z308 71),(R Z3311 u127 127),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z3947,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨(R u44 Z540 44),Z3508,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1229 57),(R Z4019 u76 76),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1846 u108 108),(R u57 Z2505 57)⟩,⟨⟨Z735,Z3675,Z735,Z735⟩,⟨Z1403,Z4093,Z1403,Z1403⟩,(R u71 Z1999 71),Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3052,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z975 u52 52),Z3878,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u63 Z1552 63),(R u44 Z2239 44)⟩,⟨⟨(R u1 Z370 1),Z3335,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z3963,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1701,Z2382⟩,⟨⟨Z610,Z3555,Z610,Z610⟩,⟨Z1307,Z4037,Z1307,Z1307⟩,Z1881,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z787 u76 76),Z3721,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1431,Z4113,Z1431,Z1431⟩,Z2043,Z2787⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3158,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1002,Z3909,Z1002,Z1002⟩,Z1589,Z2294⟩,⟨⟨Z428,Z3388,Z428,Z428⟩,⟨(R u71 Z1156 71),Z3983,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1741,Z2419⟩,⟨⟨(R u6 Z653 6),Z3593,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1347 u59 59),Z4055,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1918 6),Z2690⟩,⟨⟨Z847,Z3763,Z847,Z847⟩,⟨Z1485,Z4133,Z1485,Z1485⟩,(R u57 Z2080 57),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z3925,Z1045,Z1045⟩,Z1624,Z2334⟩,⟨⟨Z477,Z3456,Z477,Z477⟩,⟨Z1194,Z3999,Z1194,Z1194⟩,(R Z1795 u115 115),Z2471⟩,⟨⟨(R u7 Z697 7),Z3625,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1382,Z4074,Z1382,Z1382⟩,Z1952,Z2713⟩,⟨⟨Z882,Z3806,Z882,Z882⟩,⟨Z1509,Z4160,Z1509,Z1509⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z2854 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2903,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z3860,Z935,Z935⟩,Z1534,(R u44 Z2227 44)⟩,⟨⟨(R u71 Z312 71),(R Z3315 u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z3951,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1653 1),Z2362⟩,⟨⟨Z548,Z3514,Z548,Z548⟩,⟨(R u57 Z1235 57),(R Z4023 u76 76),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1850 u108 108),Z2548⟩,⟨⟨Z751,Z3696,Z751,Z751⟩,⟨Z1410,Z4098,Z1410,Z1410⟩,(R u71 Z2004 71),Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z3896,Z981,Z981⟩,Z1562,(R u44 Z2243 44)⟩,⟨⟨(R u1 Z379 1),Z3351,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z3969,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1715,(R u63 Z2392 63)⟩,⟨⟨(R Z628 u69 69),Z3566,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4041,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1890,(R u51 Z2613 51)⟩,⟨⟨(R u1 Z802 1),Z3735,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1440,Z4118,Z1440,Z1440⟩,Z2051,Z2792⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z3913,Z1019,Z1019⟩,(R Z1612 u64 64),(R Z2301 u61 61)⟩,⟨⟨Z437,Z3410,Z437,Z437⟩,⟨Z1170,Z3987,Z1170,Z1170⟩,Z1745,(R Z2434 u127 127)⟩,⟨⟨(R u70 Z667 70),Z3606,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4060,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1924 6),(R Z2694 u115 115)⟩,⟨⟨Z856,Z3780,Z856,Z856⟩,⟨Z1490,Z4138,Z1490,Z1490⟩,Z2117,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1055 u69 69),Z3931,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1628,Z2339⟩,⟨⟨Z496,Z3472,Z496,Z496⟩,⟨Z1202,Z4005,Z1202,Z1202⟩,(R u44 Z1801 44),(R Z2483 u108 108)⟩,⟨⟨(R u7 Z704 7),Z3641,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1386,Z4079,Z1386,Z1386⟩,(R u7 Z1968 7),(R Z2726 u61 61)⟩,⟨⟨Z892,Z3823,Z892,Z892⟩,Z1513,(R (R Z2169 u108 108) u122 122),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2908,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z950 u115 115),Z3864,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1539,(R u44 Z2231 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3320,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z3955,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1661,Z2369⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,⟨Z1275,(R Z4028 u76 76),Z1275,Z1275⟩,Z1858,(R Z2566 u58 58)⟩,⟨⟨Z760,Z3706,Z760,Z760⟩,⟨Z1419,Z4103,Z1419,Z1419⟩,Z2019,Z2777⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3104 u108 108) u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z990,Z3901,Z990,Z990⟩,Z1571,Z2277⟩,⟨⟨Z391,Z3375,Z391,Z391⟩,⟨(R u71 Z1142 71),Z3973,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1722,(R u63 Z2399 63)⟩,⟨⟨(R u6 Z638 6),Z3572,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,Z4046,Z1322,Z1322⟩,(R Z1902 u69 69),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z809 1),Z3746,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1452 u61 61),Z4123,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2061,Z2797⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u125 Z3186 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1028 u5 5),Z3917,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1616,(R u125 Z2316 125)⟩,⟨⟨Z454,Z3417,Z454,Z454⟩,⟨Z1178,Z3991,Z1178,Z1178⟩,(R u51 Z1754 51),(R u44 Z2440 44)⟩,⟨⟨(R u70 Z674 70),Z3611,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4065,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1940 70),(R Z2698 u115 115)⟩,⟨⟨Z866,Z3786,Z866,Z866⟩,⟨Z1494,Z4144,Z1494,Z1494⟩,Z2124,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3303,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1063 6),Z3935,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1633,Z2343⟩,⟨⟨Z516,Z3486,Z516,Z516⟩,⟨Z1212,Z4009,Z1212,Z1212⟩,(R u44 Z1810 44),(R Z2487 u108 108)⟩,⟨⟨(R u71 Z720 71),Z3652,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1390,Z4083,Z1390,Z1390⟩,(R u7 Z1977 7),Z2755⟩,⟨⟨Z897,Z3829,Z897,Z897⟩,Z1518,(R u44 Z2177 44),(R (R Z2884 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2890,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u51 Z911 51),Z3837,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1525,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨(R u71 Z301 71),Z3308,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),(R Z3944 u76 76),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1638,Z2355⟩,⟨⟨(R u44 Z531 44),Z3500,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1223 57),(R Z4016 u76 76),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1829,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z729 71),Z3665,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1395,Z4090,Z1395,Z1395⟩,(R u71 Z1993 71),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z962,Z3875,Z962,Z962⟩,(R u63 Z1547 63),(R u44 Z2236 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3328,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1113 7),Z3960,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,Z2379⟩,⟨⟨(R Z604 u5 5),Z3546,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1294 u58 58),Z4034,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1875 u5 5),Z2586⟩,⟨⟨Z775,Z3713,Z775,Z775⟩,⟨Z1428,Z4109,Z1428,Z1428⟩,Z2034,Z2784⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3149 121) 125),Z161,Z161⟩,⟨Z999,Z3906,Z999,Z999⟩,(R Z1585 u127 127),Z2287⟩,⟨⟨Z421,Z3384,Z421,Z421⟩,⟨(R u71 Z1152 71),(R Z3980 u76 76),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1731,Z2412⟩,⟨⟨(R u6 Z648 6),Z3582,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1344 u59 59),Z4052,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1912 6),Z2687⟩,⟨⟨(R u65 Z830 65),Z3757,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1481,Z4129,Z1481,Z1481⟩,(R u57 Z2074 57),Z2804⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3200,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z3922,Z1037,Z1037⟩,Z1621,Z2331⟩,⟨⟨(R Z471 u76 76),Z3443,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1189,Z3996,Z1189,Z1189⟩,Z1774,Z2465⟩,⟨⟨Z686,Z3617,Z686,Z686⟩,⟨Z1379,Z4070,Z1379,Z1379⟩,(R u70 Z1949 70),Z2707⟩,⟨⟨Z876,Z3801,Z876,Z876⟩,⟨Z1502,Z4151,Z1502,Z1502⟩,Z2135,Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z3854,Z925,Z925⟩,Z1530,(R u44 Z2224 44)⟩,⟨⟨(R u71 Z309 71),(R Z3312 u127 127),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z3948,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨(R u44 Z542 44),Z3509,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1231 57),(R Z4020 u76 76),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1847 u108 108),(R u57 Z2506 57)⟩,⟨⟨Z739,Z3680,Z739,Z739⟩,⟨Z1405,Z4094,Z1405,Z1405⟩,(R u71 Z2000 71),Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z976 u52 52),Z3879,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u63 Z1553 63),(R u44 Z2240 44)⟩,⟨⟨(R u1 Z373 1),Z3337,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z3964,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1705,(R u63 Z2385 63)⟩,⟨⟨Z613,Z3559,Z613,Z613⟩,⟨Z1309,Z4038,Z1309,Z1309⟩,Z1883,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3722,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1433,Z4114,Z1433,Z1433⟩,Z2045,Z2788⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3178,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1003,Z3910,Z1003,Z1003⟩,Z1601,(R Z2297 u61 61)⟩,⟨⟨Z431,Z3390,Z431,Z431⟩,⟨Z1158,Z3984,Z1158,Z1158⟩,Z1742,Z2421⟩,⟨⟨Z656,Z3596,Z656,Z656⟩,⟨(R Z1348 u59 59),Z4056,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1920 6),Z2691⟩,⟨⟨Z849,Z3775,Z849,Z849⟩,⟨Z1486,Z4135,Z1486,Z1486⟩,(R u57 Z2081 57),(R u63 (R u51 Z2811 51) 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z3926,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1625,Z2335⟩,⟨⟨Z480,Z3458,Z480,Z480⟩,⟨Z1196,Z4000,Z1196,Z1196⟩,(R Z1796 u115 115),Z2475⟩,⟨⟨(R u7 Z700 7),Z3632,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1383,Z4075,Z1383,Z1383⟩,Z1958,(R Z2721 u61 61)⟩,⟨⟨Z884,Z3811,Z884,Z884⟩,⟨Z1510,Z4162,Z1510,Z1510⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z2857 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2904,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z947 u115 115),Z3861,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1535,(R u44 Z2228 44)⟩,⟨⟨(R u71 Z313 71),Z3317,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z3952,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1655 1),Z2366⟩,⟨⟨Z580,Z3515,Z580,Z580⟩,⟨Z1237,(R Z4024 u76 76),Z1237,Z1237⟩,(R Z1851 u108 108),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z752,Z3697,Z752,Z752⟩,⟨Z1412,Z4099,Z1412,Z1412⟩,Z2005,Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z984,Z3897,Z984,Z984⟩,Z1563,(R u44 Z2244 44)⟩,⟨⟨(R u1 Z383 1),Z3353,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1129 7),Z3970,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1716,(R u63 Z2394 63)⟩,⟨⟨(R Z630 u69 69),Z3568,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4043,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1895,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z804 1),Z3737,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1442,Z4119,Z1442,Z1442⟩,Z2054,Z2793⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3182 u61 61) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1022,Z3914,Z1022,Z1022⟩,(R Z1613 u64 64),(R Z2302 u61 61)⟩,⟨⟨Z440,Z3412,Z440,Z440⟩,⟨Z1172,Z3988,Z1172,Z1172⟩,Z1746,Z2435⟩,⟨⟨(R u70 Z668 70),Z3608,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4061,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1925 6),(R Z2695 u115 115)⟩,⟨⟨Z858,Z3782,Z858,Z858⟩,⟨Z1491,Z4140,Z1491,Z1491⟩,(R u44 Z2119 44),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1056 u69 69),Z3932,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1629,Z2340⟩,⟨⟨Z500,Z3477,Z500,Z500⟩,⟨Z1204,Z4006,Z1204,Z1204⟩,Z1803,(R Z2484 u108 108)⟩,⟨⟨(R u7 Z706 7),Z3644,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1387,Z4080,Z1387,Z1387⟩,(R u7 Z1973 7),(R Z2749 u113 113)⟩,⟨⟨Z894,Z3826,Z894,Z894⟩,Z1514,Z2170,(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2909,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3866,Z951,Z951⟩,Z1540,(R u44 Z2232 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3321,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z3956,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),Z2371⟩,⟨⟨Z596,Z3522,Z596,Z596⟩,⟨Z1277,(R Z4029 u76 76),Z1277,Z1277⟩,Z1860,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z761,Z3707,Z761,Z761⟩,⟨(R Z1422 u76 76),Z4104,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2023,Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z992,Z3902,Z992,Z992⟩,Z1572,Z2278⟩,⟨⟨(R u65 Z396 65),Z3376,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z3974,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1724,(R u63 Z2401 63)⟩,⟨⟨(R u6 Z641 6),Z3574,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1327,Z4048,Z1327,Z1327⟩,(R Z1903 u69 69),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u1 Z811 1),Z3749,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1453 u61 61),Z4124,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2063,Z2800⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u125 Z3187 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1031,Z3918,Z1031,Z1031⟩,Z1617,(R u125 Z2318 125)⟩,⟨⟨Z457,Z3425,Z457,Z457⟩,⟨Z1181,Z3992,Z1181,Z1181⟩,(R u51 Z1760 51),(R u44 Z2448 44)⟩,⟨⟨(R u70 Z676 70),Z3613,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1375,Z4066,Z1375,Z1375⟩,(R u70 Z1941 70),Z2700⟩,⟨⟨Z868,Z3787,Z868,Z868⟩,⟨Z1496,Z4145,Z1496,Z1496⟩,Z2126,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3304,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1065 6),Z3936,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1634,Z2345⟩,⟨⟨Z519,Z3488,Z519,Z519⟩,⟨Z1213,Z4010,Z1213,Z1213⟩,(R u44 Z1814 44),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u71 Z721 71),Z3654,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1391,Z4085,Z1391,Z1391⟩,(R u7 Z1978 7),Z2756⟩,⟨⟨Z898,Z3830,Z898,Z898⟩,Z1519,Z2181,(R (R Z2885 u52 52) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464883 ok2464883)
