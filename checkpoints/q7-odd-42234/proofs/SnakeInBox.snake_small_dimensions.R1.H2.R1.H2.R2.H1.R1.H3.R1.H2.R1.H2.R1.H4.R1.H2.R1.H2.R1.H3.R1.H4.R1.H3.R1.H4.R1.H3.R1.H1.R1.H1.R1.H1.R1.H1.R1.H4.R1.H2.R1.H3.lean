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
private def s2466140 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 252227970163589156) (lf 128656283091016) (lf 252227970163589156) (lf 252227970163589156)) (lf 1581121) (lf 68725987057749)) (node (node (lf 139273) (lf 3309933) (lf 139273) (lf 139273)) (lf 4228243499) (lf 1630279) (lf 1153045214430625952)) (node (node (lf 10404224882845128286226) (lf 14362001415) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 14832738507) (lf 68726792478821)) (node (node (lf 1008911880453079184) (lf 100066832859176) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 35738222026805) (lf 6241820693) (lf 141303419347153))) (node (node (node (lf 172037) (lf 3178773) (lf 172037) (lf 172037)) (node (lf 8560118005452542083208) (lf 131955757547606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 123709890928797)) (node (node (lf 5570256915) (lf 11275378728) (lf 5570256915) (lf 5570256915)) (lf 62125695688745) (lf 1646665) (lf 130307766132933)) (node (node (lf 2214830101) (lf 196625) (lf 2214830101) (lf 2214830101)) (lf 35737953558581) (lf 14027448523) (lf 132507057873101)) (node (node (lf 29139809902627) (lf 109963242962996) (lf 29139809902627) (lf 29139809902627)) (lf 95507501207548606221221916) (lf 122060220711062) (lf 991288))) (node (node (node (lf 900799099506311300) (lf 3326245) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053937981860438178) (lf 136354743648356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 6376087639)) (node (node (lf 117110136348821) (lf 14630821978) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 1663051) (lf 132506789388489)) (node (node (lf 2214846491) (lf 14362001425) (lf 2214846491) (lf 2214846491)) (lf 35737953443865) (lf 62128917192777) (lf 9298226494919463764140)) (node (node (lf 99517413531813) (lf 123157516910646) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 5704851481) (lf 68726792364093))) (node (node (node (lf 647185) (lf 3293509) (lf 647185) (lf 647185)) (lf 11879686315) (lf 97926090784102505085681668) (lf 6510321745)) (node (node (lf 819742003734659206) (lf 196615) (lf 819742003734659206) (lf 819742003734659206)) (lf 1482805) (lf 129207314768067) (lf 61030211084363)) (node (node (lf 14966841503) (lf 11274616856) (lf 14966841503) (lf 14966841503)) (lf 864792845495992488) (lf 6107603027) (lf 132507192090831)) (node (node (lf 3691372583) (lf 138550948364346) (lf 3691372583) (lf 3691372583)) (lf 4228341807) (lf 423388398255423514) (lf 141304224751841)))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 117661971955796) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666533920) (lf 68725718556701)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (lf 12819243183) (lf 5839069255) (lf 6778806307)) (node (node (lf 120407194837147) (lf 15033171975) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945622) (lf 15906513101) (lf 68726792478765)) (node (node (lf 3422855203) (lf 116559507521576) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 14765695124) (lf 132506789224625))) (node (node (node (lf 1220741) (lf 3293461) (lf 1220741) (lf 1220741)) (node (lf 58827831877675) (lf 125358956118106) (lf 58827831877675) (lf 58827831877675)) (lf 106115557105825) (lf 139103053717661)) (node (node (lf 10403111059) (lf 12214902838) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 360328107062231048) (lf 129757943210180)) (node (node (lf 10805813403) (lf 12080021521) (lf 10805813403) (lf 10805813403)) (lf 35737953558569) (lf 13893198023) (lf 130307900350637)) (node (node (lf 55528357437477) (lf 123157382692916) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472891) (lf 8120885333) (lf 17181909176))) (node (node (node (lf 9887797121271134814212) (lf 3244331) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 138554169589866) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 123710025195727)) (node (node (lf 954862087519248516) (lf 15301910628) (lf 954862087519248516) (lf 954862087519248516)) (lf 8855301943827497287824) (lf 58829174300739) (lf 128108474212521)) (node (node (lf 6375596059) (lf 15033171985) (lf 6375596059) (lf 6375596059)) (lf 94300641436780481776779288) (lf 123709085573321) (lf 925807)) (node (node (lf 6641602578041397330052) (lf 136351656640566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401632412) (lf 8120967193) (lf 68726725247036))) (node (node (node (lf 9961593105864873607174) (lf 3342663) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686309) (lf 117111747289283) (lf 141302345490653)) (node (node (lf 2214797335) (lf 12080021511) (lf 2214797335) (lf 2214797335)) (lf 270246767524986900) (lf 5436448843) (lf 59930564976683)) (node (node (lf 35736342749209) (lf 12885426200) (lf 35736342749209) (lf 35736342749209)) (lf 33539064487979) (lf 5839151171) (lf 131957436039342)) (node (node (lf 100617059377319) (lf 119859653066816) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 14967070875) (lf 141304224555201)))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 128657088397396) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421881) (lf 123709890977997)) (node (node (lf 1204243) (lf 1089543) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 98530627489893313900199942) (lf 7181459523)) (node (node (lf 837756402579759250) (lf 15704342535) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091735) (lf 8707854109071898132676) (lf 68727060930637)) (node (node (lf 6644097059) (lf 125355600674856) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 1761367) (lf 9445818464107209818288))) (node (node (node (lf 319495) (lf 3244315) (lf 319495) (lf 319495)) (node (lf 10994736874783114616866) (lf 138553095848026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 9298167940976811278492)) (node (node (lf 46732801122323) (lf 12885991488) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 128107132035269) (lf 1062977070777794724)) (node (node (lf 10805813397) (lf 12482723857) (lf 10805813397) (lf 10805813397)) (lf 66524279136297) (lf 16040714439) (lf 139104396091597)) (node (node (lf 88255274378863047984037892) (lf 136351522422836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021037) (lf 6510272537) (lf 2072811))) (node (node (node (lf 1417349) (lf 3211569) (lf 1417349) (lf 1417349)) (lf 7315234859) (lf 13624729795) (lf 122610245099727)) (node (node (lf 30238650343447) (lf 16107217008) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 12175328513094859710530) (lf 136904835670185)) (node (node (lf 10805829783) (lf 15704342545) (lf 10805829783) (lf 10805829783)) (lf 136901614297269) (lf 132505178579145) (lf 7584210991)) (node (node (lf 8412526040113757855876) (lf 116560715481146) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356244511) (lf 51133398278219) (lf 17249050813))) (node (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (lf 15906218149) (lf 125907840344261) (lf 141302345490593)) (node (node (lf 3825410069) (lf 12482723847) (lf 3825410069) (lf 3825410069)) (lf 103916265447589) (lf 5436448837) (lf 486447590205374506)) (node (node (lf 53330676293661) (lf 14630469656) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636650) (lf 102157552558725185994768402) (lf 62129789829168)) (node (node (lf 819750800968704134) (lf 131954281152576) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691372703) (lf 53332555817037) (lf 141303419248833)))) (node (node (node (node (lf 1597603) (lf 3326221) (lf 1597603) (lf 1597603)) (node (lf 128105521225897) (lf 119861129461846) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389105) (lf 139103053766869)) (node (node (lf 5570207763) (lf 1187973) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 118211393151171) (lf 59380406698052)) (node (node (lf 2214830107) (lf 16643981319) (lf 2214830107) (lf 2214830107)) (lf 101167352037526) (lf 5302214727) (lf 110016382146554406048989228)) (node (node (lf 11476967587) (lf 138549740404776) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 122609976533143) (lf 811059))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 136354475212896) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933327044768) (lf 6510338139)) (node (node (lf 83418980732527781374738436) (lf 14228168788) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607919) (lf 8560226109437932765320) (lf 6577242150)) (node (node (lf 14832345237) (lf 13422362641) (lf 14832345237) (lf 14832345237)) (lf 66524816023605) (lf 62127843434569) (lf 9298240007368016167116)) (node (node (lf 125905424130211) (lf 109963377180726) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 6510256201) (lf 1925307))) (node (node (node (lf 1679533) (lf 3211577) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 55531042021443) (lf 1008928926708908190)) (node (node (lf 100615985488019) (lf 16912523388) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 120410282221763) (lf 1117020815994978472)) (node (node (lf 12819095707) (lf 16643981329) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 8855378520966094717072) (lf 7449960527)) (node (node (lf 30239724216359) (lf 125356808634426) (lf 30239724216359) (lf 30239724216359)) (lf 4362592287) (lf 423388948615282762) (lf 141304224653533))) (node (node (node (lf 1695903) (lf 3293529) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 8412634141899923931268) (lf 1013431976714698912)) (node (node (lf 50031738724379) (lf 13422362631) (lf 50031738724379) (lf 50031738724379)) (lf 103366442524836) (lf 7315497029) (lf 62129722712165)) (node (node (lf 123708011454623) (lf 16107044888) (lf 123708011454623) (lf 123708011454623)) (lf 279255615845777434) (lf 5704933397) (lf 132507192107185)) (node (node (lf 31338833174565) (lf 117661166649416) (lf 31338833174565) (lf 31338833174565)) (lf 864796144299327646) (lf 68725718605909) (lf 1157563658807279808))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 252224121671548936) (lf 131954818023496) (lf 252224121671548936) (lf 252224121671548936)) (lf 35738356260913) (lf 68725987057741)) (node (node (lf 270353) (lf 3342701) (lf 270353) (lf 270353)) (lf 4228243495) (lf 43435608825923) (lf 827491)) (node (node (lf 10404368998033204142098) (lf 14362402902) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 15906480331) (lf 59930565189709)) (node (node (lf 1335331) (lf 102265856147496) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 414377900465750036) (lf 132507057660081))) (node (node (node (lf 303109) (lf 3195157) (lf 303109) (lf 303109)) (node (lf 8560118009301034123400) (lf 136353804124246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 139103322218701)) (node (node (lf 3025491222364862709779) (lf 12080021509) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62126769446959) (lf 44535120453701) (lf 130307766132901)) (node (node (lf 4093911069) (lf 1187864) (lf 4093911069) (lf 4093911069)) (lf 31339772813353) (lf 14027448519) (lf 132507057873069)) (node (node (lf 55528088969251) (lf 116560312827956) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187765) (lf 122060220711062) (lf 141303956185273))) (node (node (node (lf 237585) (lf 3211559) (lf 237585) (lf 237585)) (node (lf 1053944579064430763) (lf 138553766936676) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570601027) (lf 6376087631)) (node (node (lf 810733704834072708) (lf 15033171973) (lf 810733704834072708) (lf 810733704834072708)) (lf 7084346957107568115856) (lf 50033081294923) (lf 132506789388457)) (node (node (lf 6375612447) (lf 14362484822) (lf 6375612447) (lf 6375612447)) (lf 66524816023593) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 125905692598437) (lf 125356540198966) (lf 125905692598437) (lf 125905692598437)) (lf 7084401006900703232156) (lf 8120868889) (lf 8389492828))) (node (node (node (lf 385055) (lf 3342661) (lf 385055) (lf 385055)) (lf 11611234469) (lf 112713432342723) (lf 6510321697)) (node (node (lf 963857191810515078) (lf 1105944) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661834789) (lf 981897982156300482) (lf 61030211084331)) (node (node (lf 8191210140627843104918) (lf 12080021528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116998273120780456) (lf 5704933443) (lf 132507192090799)) (node (node (lf 88858040197222780681601030) (lf 109964048269376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228341791) (lf 14967087323) (lf 141304224751809)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 119860995244116) (lf 101716168335525) (lf 101716168335525)) (lf 292768064666468384) (lf 105180088500219139439820828)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (lf 16040468655) (lf 5302181955) (lf 876643)) (node (node (lf 102814874558611) (lf 15033491552) (lf 102814874558611) (lf 102814874558611)) (lf 252231819058266134) (lf 14832738501) (lf 68727060930661)) (node (node (lf 6644080675) (lf 117659019165736) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 14295793812) (lf 9445818464107210014928))) (node (node (node (lf 1351813) (lf 3227927) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 128657491050586) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728433) (lf 9298167940976811344076)) (node (node (lf 84672462880915) (lf 12482723845) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446953) (lf 114912455614661) (lf 129757943210148)) (node (node (lf 10537361557) (lf 12080783412) (lf 10537361557) (lf 10537361557)) (lf 35737953558553) (lf 14966972619) (lf 139104396091621)) (node (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 5839167513) (lf 16712007864))) (node (node (node (lf 1286289) (lf 3260715) (lf 1286289) (lf 1286289)) (node (lf 3288703019) (lf 136355548954736) (lf 3288703019) (lf 3288703019)) (lf 3615931174303144902723) (lf 123710025195679)) (node (node (lf 1237015) (lf 15704342533) (lf 1237015) (lf 1237015)) (lf 8855301943827363070096) (lf 58829979639883) (lf 136905372803273)) (node (node (lf 4228112407) (lf 15033573472) (lf 4228112407) (lf 4228112407)) (lf 94300641436780481642561560) (lf 132505178595529) (lf 7584211023)) (node (node (lf 8412490009117514285188) (lf 138550679928886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298010295745849426076) (lf 8120770585) (lf 68726725247036))) (node (node (node (lf 1302673) (lf 3162443) (lf 1302673) (lf 1302673)) (lf 12685025453) (lf 125907840311491) (lf 123710025212065)) (node (node (lf 3825410071) (lf 12080701492) (lf 3825410071) (lf 3825410071)) (lf 252230719546621972) (lf 5167996997) (lf 58830516477995)) (node (node (lf 53328528793625) (lf 13422362648) (lf 53328528793625) (lf 53328528793625)) (lf 33539064487963) (lf 5839151123) (lf 131407344681134)) (node (node (lf 100617059360931) (lf 123158187999296) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 999920078253801626) (lf 141303956250849)))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 131955623329876) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421873) (lf 139103322218715)) (node (node (lf 1543675923) (lf 139269) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 113812943986883) (lf 7181459491)) (node (node (lf 981871590655615122) (lf 15704580202) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107859607) (lf 1695823) (lf 68727060930605)) (node (node (lf 6644129827) (lf 128654135607336) (lf 6644129827) (lf 6644129827)) (lf 35738221977645) (lf 5839151175) (lf 9445818464106941382832))) (node (node (node (lf 581639) (lf 3277083) (lf 581639) (lf 581639)) (node (lf 96218878664867) (lf 125359358771296) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595545776) (lf 9298154428528259072156)) (node (node (lf 29139004497941) (lf 13422362629) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 128106595131529) (lf 6644359207)) (node (node (lf 12684894365) (lf 12483436602) (lf 12684894365) (lf 12684894365)) (lf 66524279136281) (lf 16040845519) (lf 139104396091565)) (node (node (lf 88255274414894044026257412) (lf 138550545711156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021021) (lf 8120885321) (lf 2072795))) (node (node (node (lf 1679493) (lf 3309873) (lf 1679493) (lf 1679493)) (lf 3288703013) (lf 111063963566275) (lf 122610245099679)) (node (node (lf 47830836387863) (lf 16643981317) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 113813212455107) (lf 1117024664621449416)) (node (node (lf 12819112095) (lf 15704662122) (lf 12819112095) (lf 12819112095)) (lf 106115288719529) (lf 132506252353741) (lf 909419)) (node (node (lf 1368103) (lf 117660227125306) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 51133398278171) (lf 16980484317))) (node (node (node (lf 1433735) (lf 3211601) (lf 1433735) (lf 1433735)) (lf 15906349229) (lf 125908377215173) (lf 141302345474257)) (node (node (lf 2066179465188917542920) (lf 12483354682) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 103916265447573) (lf 6241787981) (lf 495454789460115498)) (node (node (lf 53330676293657) (lf 15033171992) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205636634) (lf 1744981) (lf 62129789599792)) (node (node (lf 819750800901554310) (lf 136352327729216) (lf 819750800901554310) (lf 819750800901554310)) (lf 105015911309487) (lf 68725987057755) (lf 1157563659344281824)))) (node (node (node (node (lf 873787397950718084) (lf 3162383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 123159664394326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389089) (lf 121510733455517)) (node (node (lf 1812127763) (lf 196613) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 927851487757353094) (lf 59380406698020)) (node (node (lf 1946378261) (lf 16644104312) (lf 1946378261) (lf 1946378261)) (lf 855785096552431766) (lf 6375989319) (lf 110016824868412175078228012)) (node (node (lf 11476983971) (lf 100067638165556) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 14899929286) (lf 679987))) (node (node (node (lf 1630343) (lf 3195173) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 138553498501216) (lf 102816082649251) (lf 102816082649251)) (lf 9445602263833815416992) (lf 53332690034719)) (node (node (lf 99516339626131) (lf 14362001413) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766697) (lf 1044945627757707400) (lf 7382548518)) (node (node (lf 14832607389) (lf 13422960712) (lf 14832607389) (lf 14832607389)) (lf 31339638497305) (lf 62128917192783) (lf 9298240007368016167084)) (node (node (lf 99517413499043) (lf 116560447045686) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 8120967253) (lf 1794235))) (node (node (node (lf 918828892453732484) (lf 3277117) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234853) (lf 55530505183301) (lf 1008928926440472734)) (node (node (lf 118208171532435) (lf 139271) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 129206375243971) (lf 1117024664621220008)) (node (node (lf 14966579355) (lf 16644186232) (lf 14966579355) (lf 14966579355)) (lf 136902151184565) (lf 8855446076609906966672) (lf 7449960495)) (node (node (lf 3154452519) (lf 128655343566906) (lf 3154452519) (lf 3154452519)) (lf 34638576148527) (lf 423388948615282714) (lf 141304224522429))) (node (node (node (lf 1695919) (lf 3277149) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 8412670170696942895236) (lf 1153045214564941984)) (node (node (lf 32437673615379) (lf 13422878792) (lf 32437673615379) (lf 32437673615379)) (lf 103366442524820) (lf 7315628109) (lf 68727060930667)) (node (node (lf 123708011454621) (lf 16643981336) (lf 123708011454621) (lf 123708011454621)) (lf 12685107371) (lf 51132995624981) (lf 141303419363561)) (node (node (lf 31339370061863) (lf 119860189937736) (lf 31339370061863) (lf 31339370061863)) (lf 864796144299262110) (lf 51133398294557) (lf 1157561459784024256))))) (node (node (node (node (node (lf 548899) (lf 3227907) (lf 548899) (lf 548899)) (node (lf 252227970163589128) (lf 136352864600136) (lf 252227970163589128) (lf 252227970163589128)) (lf 35738222010417) (lf 68725987057693)) (node (node (lf 401425) (lf 3285391) (lf 401425) (lf 401425)) (lf 11879702699) (lf 4899528771) (lf 7181475939)) (node (node (lf 87421711769747) (lf 14630469639) (lf 87421711769747) (lf 87421711769747)) (lf 30239992635415) (lf 14027432133) (lf 59930565189677)) (node (node (lf 2617548835) (lf 105564391079976) (lf 2617548835) (lf 2617548835)) (lf 35738222026781) (lf 121510330671253) (lf 141303419314385))) (node (node (node (lf 565253) (lf 3227925) (lf 565253) (lf 565253)) (node (lf 8560118009301034107016) (lf 138552827412566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171361) (lf 139103322218653)) (node (node (lf 10134659219) (lf 12080685108) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 4899528773) (lf 128108474179749)) (node (node (lf 6241361941) (lf 11274616849) (lf 6241361941) (lf 6241361941)) (lf 31339772813337) (lf 14966989007) (lf 139104127639781)) (node (node (lf 55528894275619) (lf 117659824472116) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187757) (lf 6510272597) (lf 17181909224))) (node (node (node (lf 368657) (lf 3162411) (lf 368657) (lf 368657)) (node (lf 1053944578930204834) (lf 131957099724906) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033746499) (lf 6376087583)) (node (node (lf 954848892909928580) (lf 15033475168) (lf 954848892909928580) (lf 954848892909928580)) (lf 8855234388183685070992) (lf 58829979623499) (lf 136904835899593)) (node (node (lf 2080595991) (lf 14630469649) (lf 2080595991) (lf 2080595991)) (lf 66524816023577) (lf 101553901283135817486237712) (lf 7584211051)) (node (node (lf 125906229469349) (lf 128655075131446) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697964) (lf 8120967241) (lf 8389492796))) (node (node (node (lf 647199) (lf 3162439) (lf 647199) (lf 647199)) (lf 12684992683) (lf 117111478853827) (lf 436900847076114464)) (node (node (lf 18143619768341) (lf 11274616839) (lf 18143619768341) (lf 18143619768341)) (lf 33538930286629) (lf 1053955576194228418) (lf 59930565173323)) (node (node (lf 1318945) (lf 12214255640) (lf 1318945) (lf 1318945)) (lf 1116998273120764072) (lf 5704933395) (lf 131957436268750)) (node (node (lf 96218610196643) (lf 116561118134336) (lf 96218610196643) (lf 96218610196643)) (lf 4228309039) (lf 14832853195) (lf 141304224686305)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 123159530176596) (lf 128104447402149) (lf 128104447402149)) (lf 292768064398032928) (lf 105181121517887267174711324)) (node (node (lf 1450129) (lf 57349) (lf 1450129) (lf 1450129)) (lf 11745452199) (lf 5839052867) (lf 811075)) (node (node (lf 120407060603027) (lf 15301640199) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913847318) (lf 15906480325) (lf 62129722662989)) (node (node (lf 2886000675) (lf 119858042454056) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 120960574849172) (lf 9445818464107210014896))) (node (node (node (lf 1613957) (lf 3162395) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 131956025983066) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728417) (lf 8265136760400524181660)) (node (node (lf 1220629) (lf 12483338298) (lf 1220629) (lf 1220629)) (lf 91880723694654925561987088) (lf 128106595147973) (lf 127558718357668)) (node (node (lf 12684861595) (lf 12214255633) (lf 12684861595) (lf 12684861595)) (lf 66524816023607) (lf 16040714443) (lf 132507057823949)) (node (node (lf 55528894341157) (lf 128654940913716) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 6510272585) (lf 140754200363192))) (node (node (node (lf 1417361) (lf 3309867) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 138554572243056) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 17044108140563) (lf 15704563818) (lf 17044108140563) (lf 17044108140563)) (lf 3691421747) (lf 58829979607107) (lf 136905372803241)) (node (node (lf 3468267126628559306774) (lf 15301640209) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115288719541) (lf 132506252353743) (lf 7584210991)) (node (node (lf 8412526037914533249156) (lf 105565599039546) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564735) (lf 12691900407449651839000) (lf 17249050861))) (node (node (node (lf 1433745) (lf 3244363) (lf 1433745) (lf 1433745)) (lf 15906250925) (lf 125908377182403) (lf 141302345490641)) (node (node (lf 2214797333) (lf 12214255623) (lf 2214797333) (lf 2214797333)) (lf 270245118056103956) (lf 6241755211) (lf 495455339820105802)) (node (node (lf 53330676293663) (lf 14227767320) (lf 53330676293663) (lf 53330676293663)) (lf 33539064422427) (lf 6107586627) (lf 1974385)) (node (node (lf 783718705347707014) (lf 125357211287616) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691405471) (lf 1810525) (lf 141303956250817)))) (node (node (node (node (lf 1335443) (lf 3260685) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 136353669906516) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 123709890977949)) (node (node (lf 1812111379) (lf 1187845) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 118210990497987) (lf 1876069)) (node (node (lf 981886983952629915) (lf 16107044871) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465954168998) (lf 5436465227) (lf 68726792429645)) (node (node (lf 3615787041520735256611) (lf 131952670539816) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738221977629) (lf 5839052823) (lf 9445818463007429755056))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 128657893703776) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 9298167940976408625308)) (node (node (lf 46732801155093) (lf 13422862408) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 1044949476249747652) (lf 7382777926)) (node (node (lf 14832378013) (lf 12885426193) (lf 14832378013) (lf 14832378013)) (lf 35737953542185) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 95119098552483) (lf 102266795671606) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138605) (lf 5839069209) (lf 2072763))) (node (node (node (lf 1417373) (lf 3326257) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 1613893) (lf 1008928926708973774)) (node (node (lf 47832447000599) (lf 16644087928) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 120410416455883) (lf 1117024664621449384)) (node (node (lf 14966595743) (lf 16107044881) (lf 14966595743) (lf 14966595743)) (lf 136902151184567) (lf 132506252353737) (lf 7449960527)) (node (node (lf 30239321546787) (lf 119859250413626) (lf 30239321546787) (lf 30239321546787)) (lf 4362592311) (lf 51133398212635) (lf 16980484285))) (node (node (node (lf 1695879) (lf 3342673) (lf 1695879) (lf 1695879)) (lf 8707709976289488486564) (lf 125908377247941) (lf 123709890896033)) (node (node (lf 1269787) (lf 12885426183) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 87045020344130017658339344) (lf 15301640216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205571098) (lf 6241820755) (lf 141303419363565)) (node (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 53332555816989) (lf 1157563659344281792)))) (node (node (node (node (lf 1089541) (lf 3211535) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 125358687682646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744825) (lf 123709890928845)) (node (node (lf 5570224147) (lf 1089560) (lf 5570224147) (lf 5570224147)) (lf 26941189365801) (lf 963880284776317062) (lf 55531914428452)) (node (node (lf 4093878299) (lf 16912449543) (lf 4093878299) (lf 4093878299)) (lf 104465886920854) (lf 7449731143) (lf 132507057873125)) (node (node (lf 93469629776035) (lf 102266661453876) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810925) (lf 14899929238) (lf 6577340466))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 128658162139236) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 6510338135)) (node (node (lf 117108525670547) (lf 14362386518) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833321) (lf 1044949476249747592) (lf 60479716769830)) (node (node (lf 8117414157133615939732) (lf 14227767313) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119913) (lf 62127843418185) (lf 8855504637150434525356)) (node (node (lf 125905692565667) (lf 117659958689846) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472861) (lf 6510256153) (lf 138554170359994))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (lf 7315365933) (lf 55531042054213) (lf 1004422578034032798)) (node (node (lf 118209782145171) (lf 1187847) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 129207314784459) (lf 9150666052578913616040)) (node (node (lf 12819095703) (lf 16912449553) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 8855446076609772716176) (lf 909391)) (node (node (lf 3691323431) (lf 131953878499386) (lf 3691323431) (lf 3691323431)) (lf 34638576148511) (lf 423388948615217178) (lf 1153060608667254972))) (node (node (node (lf 927837191354318982) (lf 3342685) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 8412670172895966150788) (lf 9445746397716005126304)) (node (node (lf 50031738740763) (lf 14227767303) (lf 50031738740763) (lf 50031738740763)) (lf 101167217803412) (lf 14027432139) (lf 62129722712141)) (node (node (lf 864779649745649808) (lf 16912449560) (lf 864779649745649808) (lf 864779649745649808)) (lf 855787295844155546) (lf 46734814781461) (lf 141303419347177)) (node (node (lf 31339370061861) (lf 123158724870216) (lf 31339370061861) (lf 31339370061861)) (lf 864796144030826654) (lf 68725718605901) (lf 3162371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 252227970163572744) (lf 138551887888456) (lf 252227970163572744) (lf 252227970163572744)) (lf 292768064666533936) (lf 68725718556749)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (lf 11879702695) (lf 5302198343) (lf 6778806339)) (node (node (lf 102815008792731) (lf 14630838362) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945638) (lf 14832771277) (lf 68726792478797)) (node (node (lf 2885984291) (lf 109962437656616) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 14765695172) (lf 141303419314353))) (node (node (node (lf 1122437) (lf 3277077) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 139103053717709)) (node (node (lf 10403094675) (lf 12214255621) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 5436416071) (lf 130307497435301)) (node (node (lf 6241624093) (lf 11275477032) (lf 6241624093) (lf 6241624093)) (lf 66524279136309) (lf 16040730831) (lf 130307900350669)) (node (node (lf 29140078370853) (lf 119858847760436) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187741) (lf 5839167561) (lf 140754200363192))) (node (node (node (lf 630801) (lf 3195179) (lf 630801) (lf 630801)) (node (lf 1053944579064422562) (lf 136355146301546) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 123710025195735)) (node (node (lf 954862087049461892) (lf 15301640197) (lf 954862087049461892) (lf 954862087049461892)) (lf 8855301943827497320592) (lf 50033081278531) (lf 136904835899561)) (node (node (lf 4228112411) (lf 14630920282) (lf 4228112411) (lf 4228112411)) (lf 66524279021593) (lf 132505178595533) (lf 7584211051)) (node (node (lf 125906229502117) (lf 131953610063926) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697948) (lf 6510157849) (lf 8389361724))) (node (node (node (lf 647215) (lf 3211591) (lf 647215) (lf 647215)) (lf 15906218155) (lf 125907571876035) (lf 123710025212113)) (node (node (lf 1677910037) (lf 11275395112) (lf 1677910037) (lf 1677910037)) (lf 270246767524986916) (lf 1053962173398221003) (lf 59930565173291)) (node (node (lf 35736342749213) (lf 12482723864) (lf 35736342749213) (lf 35736342749213)) (lf 1531963) (lf 6107619411) (lf 131957436268718)) (node (node (lf 100616656707747) (lf 117660629778496) (lf 100616656707747) (lf 100616656707747)) (lf 4228309023) (lf 14967070923) (lf 141304224686273)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 125358553464916) (lf 128104984289447) (lf 128104984289447)) (lf 292766964886405152) (lf 123709890978005)) (node (node (lf 1712273) (lf 1105925) (lf 1712273) (lf 1712273)) (lf 12819226795) (lf 5839118407) (lf 811043)) (node (node (lf 120407194820755) (lf 15301927012) (lf 120407194820755) (lf 120407194820755)) (lf 279253416822489110) (lf 15906611405) (lf 62129722662957)) (node (node (lf 3422871587) (lf 123156577386536) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 120960574849172) (lf 8892402629997261095088))) (node (node (node (lf 188423) (lf 3195163) (lf 188423) (lf 188423)) (node (lf 10994520702001000833058) (lf 136354072559706) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115288670369) (lf 9298167940976811344028)) (node (node (lf 29138736029715) (lf 12885426181) (lf 29138736029715) (lf 29138736029715)) (lf 91882494582086001678942224) (lf 110514274869385) (lf 129757741613220)) (node (node (lf 14832345243) (lf 12215001142) (lf 14832345243) (lf 14832345243)) (lf 31339772715033) (lf 14966972615) (lf 132507057823917)) (node (node (lf 88253503491431971867082756) (lf 131953475846196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021045) (lf 8120967255) (lf 140754200363192))) (node (node (node (lf 1679505) (lf 3178801) (lf 1679505) (lf 1679505)) (node (lf 4094009387) (lf 138555109113976) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 123710025162911)) (node (node (lf 30238247673875) (lf 16107044869) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 12175256455500821782594) (lf 132506789159081)) (node (node (lf 10805829787) (lf 15302008932) (lf 10805829787) (lf 10805829787)) (lf 101717107974313) (lf 123709085556937) (lf 7584211023)) (node (node (lf 8412526040113556504708) (lf 109963645616186) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244535) (lf 1794139) (lf 17249050845))) (node (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (lf 12684992677) (lf 117111747322053) (lf 123710025113761)) (node (node (lf 1677893641) (lf 12214919222) (lf 1677893641) (lf 1677893641)) (lf 270246767524872212) (lf 7315497035) (lf 495455339820105770)) (node (node (lf 35736342732825) (lf 14362001432) (lf 35736342732825) (lf 35736342732825)) (lf 32439015923739) (lf 6107586579) (lf 62129789829200)) (node (node (lf 819747502366670982) (lf 128655746220096) (lf 819747502366670982) (lf 819747502366670982)) (lf 106115691372719) (lf 53332555817045) (lf 141303956119745)))) (node (node (node (node (lf 1597587) (lf 3293453) (lf 1597587) (lf 1597587)) (node (lf 101716705222793) (lf 138552693194836) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744829) (lf 121510733455565)) (node (node (lf 3422724115) (lf 1089553) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 118211393167559) (lf 59930162520101)) (node (node (lf 1286173) (lf 16107233392) (lf 1286173) (lf 1286173)) (lf 104465954168982) (lf 5436465223) (lf 68726792429613)) (node (node (lf 11208532131) (lf 136350717116456) (lf 11208532131) (lf 11208532131)) (lf 68723839311925) (lf 423386199232135190) (lf 811091))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 131956428636256) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 1826911)) (node (node (lf 46732801187861) (lf 14227767301) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 936859236700815496) (lf 7382777894)) (node (node (lf 12684861589) (lf 12886089792) (lf 12684861589) (lf 12684861589)) (lf 35737953542169) (lf 1712209) (lf 139104127590573)) (node (node (lf 99517145063587) (lf 105565330604086) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 8120885273) (lf 1925339))) (node (node (node (lf 1679517) (lf 3277107) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 55530236715075) (lf 1008928926708973726)) (node (node (lf 84023517546408279781031942) (lf 16912449541) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405347) (lf 129206509478091) (lf 1080992018976014504)) (node (node (lf 10671579287) (lf 16107315312) (lf 10671579287) (lf 10671579287)) (lf 136901614297257) (lf 8265082710607389065360) (lf 7449960495)) (node (node (lf 2751782947) (lf 123157785346106) (lf 2751782947) (lf 2751782947)) (lf 4362592303) (lf 50033349713947) (lf 16980353213))) (node (node (node (lf 1433759) (lf 3277139) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 7822338331541218279556) (lf 1153045214564942032)) (node (node (lf 50029859676187) (lf 12886007872) (lf 50029859676187) (lf 50029859676187)) (lf 103915996881045) (lf 6241755205) (lf 1941613)) (node (node (lf 87046200935750735069642768) (lf 15704342552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 270248416591036442) (lf 5704933445) (lf 132507192107217)) (node (node (lf 26940786663461) (lf 116561655005256) (lf 26940786663461) (lf 26940786663461)) (lf 864796144299327662) (lf 51133398294605) (lf 1157563659344150720)))) (node (node (node (node (lf 73733) (lf 3244303) (lf 73733) (lf 73733)) (node (lf 8560081976655523119240) (lf 128657222615126) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691323553) (lf 139103322218709)) (node (node (lf 3422773267) (lf 11274616837) (lf 3422773267) (lf 3422773267)) (lf 35737416622121) (lf 963883583311200390) (lf 59380406452260)) (node (node (lf 6241361947) (lf 16912539772) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 4058707078566841499718) (lf 139104396091627)) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 14430027926) (lf 2039929))) (node (node (node (lf 756683911430455428) (lf 3309861) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 837765199746654370) (lf 131956697071716) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 6510338079)) (node (node (lf 117110136283283) (lf 14630469637) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607917) (lf 1044949476249731208) (lf 136905372803301)) (node (node (lf 1302559) (lf 14228267092) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 62128917192781) (lf 9298240007368015970476)) (node (node (lf 125906229436579) (lf 119858981978166) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 8120868937) (lf 2072701))) (node (node (node (lf 385041) (lf 3178821) (lf 385041) (lf 385041)) (lf 3984766962290204688420) (lf 55531042086981) (lf 1843297)) (node (node (lf 118209782210711) (lf 1187975) (lf 118209782210711) (lf 118209782210711)) (lf 92484965266054652776169490) (lf 129206509461699) (lf 1925227)) (node (node (lf 14966579351) (lf 16912621692) (lf 14966579351) (lf 14966579351)) (lf 136902151184553) (lf 5839167571) (lf 909359)) (node (node (lf 3691307043) (lf 136351925076026) (lf 3691307043) (lf 3691307043)) (lf 4228341815) (lf 414381199000682522) (lf 141304224751857))) (node (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 8412670172896167501956) (lf 1153045214564843680)) (node (node (lf 50031738707987) (lf 14228185172) (lf 50031738707987) (lf 50031738707987)) (lf 103366241058964) (lf 13758980293) (lf 62129722712109)) (node (node (lf 1008894837821505680) (lf 98967321215016) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1548349) (lf 6241820741) (lf 132507057856721)) (node (node (lf 2066251531580122365960) (lf 125357748158536) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 860289795624386718) (lf 68725718605853) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2466140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e02587c1dd0d062c3c4ab86cb0b8224ea5ccc1ab05cd2e5e34587b112a52e5619f8922972724fc5c8c5c312452e3e025889901ba03125c6c38106e52e2e1a8892a971307744934b87868a248a5c2c37f0f8d2e0e0d58aac97031afc4ab81dd16ff0aac1024b7d88aa120425b4b7b86aa24da5bcc5a512952dde49f894316eb16ac4914b7385561dc25b8c6850df21a6a5b7c35d0f4d2db6342869a901f023c046806f00da203a5b5c7530d692da616a830896cf07dc3b84b6586a20be25b1c5410edd2d863a986b696bf0d3421d445b88b61a625aec7010f952d6e06a8b59879e0c225abc6010f852d563f287dc96a7077435c4b518d0a1c0c22f8698969f1c043e24b4d85aa1e725a5c68516931be434c4801911620025a3c173081d20464088068968b03541854b43859a0c225a0c6f30dde13bc2674b3f81660ba259ec38108112cee0e986b696730ce4167838105cd203e3b587908fff203c02447fd8ffe1ff259bc7010f852cd61cb87c6966702d41744b3188ba1a62597c229045a176c2ec80f901fe13342628a6a90d7222443543c7889e13fc23e43c5878e01541e24b1b8aa62c6a55cc3bd15712cb628485050d512cae1a98314965305ec312867a964f143c02d86250e812c8e08485ea9633142c23b4b0d8a1611f2581c08b011e19fc4a54afb8f6618e45174af982a2057421b4af587720bea579c64d0ced2bbe160843295d31e54145878a95cf193424b85a095b7232c38088c695b31d244474ad7863e1ea256ac31f0f552aee36281fe8003000444d4aa98d7e07fa553c1c5154b1b0c35548938d16223e24486b4911b0714361871d0d5520ae1ac8ada900f0d6455d440387460be2182c38d06e507fe59088c682970d443d540d7889a126a000c0e915aa000200fc72d00b5000600088d301d61e82000c8bb01d6032c00088af003e2a8445380cb01d6007c5738afa803f1fb457c88cf1166167c24b84810e92007c4538ae90d75007e1aa8aa70f56074c5814001917603ac0658305114e000400f88c3160a223c00e8b0d1166170445b859d0b3e193424d8017089a162c2c386210185007e2e38b0d1165000618288a7117603ac07480cb00022234554814b01ae20ac403881f079a2b3c4518893111a0f5c1e980691156144c552831703a60d5c44f80230042007c0ff840305dd2aa655488a315ae227c55488a30046007c59388c30b8e2a8c45982cf0b3e125c4558b1915492b5e1ab87ab0da222cc2e388c315ae1f8446b4aa99522074c011801f16462b62182caef07aa03ac57a830515512bbe45d80eb01d2032c1ea8aef11460b345514aef9646227c20081dd15de2c9c46187f90b8e22cc3658af30f552c9e3f588cf164b0aac2064b23804a008c55986c7155a231a590c02500462ab258fc4730d512c76398879496371cb43ca4b1983a6080a57ec73115f92c5e3a48b158d061ad2589c6830d712c463418b0f8e921ada572c3e9062d2b5606a88a70196008c01085b70b6216d407588d3118622cc58687ef0fc22b9445788d7079a2b3c56a88a2961b008c00f87a90f4a0d5c1aa86cb113e22bc4678b0b8556081a572c7ef0fc21fac45788d7119e1024206839705562b944514b09852601f2583c6bf0f492c161a887a89607008c00f86d115b12c061ad87a895ff191c2ce4ae795ce1e844694ae78f520d7c5734afd8e66016a57dc023003e1ea41af8ad895d3077444f8ae906be1eaa57cc5c70b96230c3f788d295ef1b2c3d24af58f522bce011801f04060c1c44f82cd06ba228a578c4730d591af63a986bc95df1f7c467859f09021d2418387990d792bb630e8aeb88de161a554caa90f5120b6444882c9553008c0108aa895d31b44573c1dd113d2b9644f8ae38da22aca417c88b105d2aa60ee889f06ba2aa2570c46d15bf134c2294add87720d3421a4adb858210e256cc203113d2b5e011802115ab0e5c1774ad3838a1b243554ad188ea016a567c351062d2b361c387c6959711a42c34ac98e6e016a563c35f0f4d2b160cc824095871fbc3d24ac186b61e9a55fc34d062d2af632985a295770b0421d4ab98776016a55bc34f06312ad63f187a895670d743d54ab18be61f1a557c4870d692ab6341869c95570d543d34aa985d6228a552caa506392a9e44a888f06aa0c6c1f883ef00f92a9644a888f07ea0fcc03e4aa3804600841754aa186aa1ea254fc4810b3d2a7623984be95370d6c3f687a69533193c33f4a978d161e7254ac4730d5d2a4e1dc843a95230d4418c4a8f8fd61e92425c88510952a36167838d05cd2a2e22e869c95131a0c34d4a87817e1622542c3b500b52a0e2b0879c81cb0b34174840901ca0c22540c279045d29fe435888910bd29f635686ab0a1a1cbc02d4a7b8d5a1aac286847694f31a1437c86ee94ef1a1438086ec94eb25cc05a89a894e702b41754a7181aa0c22537c1dd060d20762cd8a5090232074401c04910062042536c7450d6d1ff63fe800694d7001c02487fd1112203a534c70b14cf0e5c3e24a6583be0784531c00700d22004445881c94c320740344a5f867226da52ec0c100b6248c497832b126d296e528858708e6296652c8a1b0b8a27e252cc5af0b6627f252bc9b90b6626f252ac327065a267a529ca1d0b5e28ca528ca5114a628242d78a0c94a716ec2d48a1a94a3285451185a51471) (ReplayFast.packedGroup 6 0xdca605c05700aa1cf21fcc15d02c216721fbc3f900ee0fda604c7990d69301e4c78a3713ae0aac1e98406980b18a4313805a9807188c312805a884f109c20b8314980305841fd4bff8a821d1437d876e97fb0bf417c813701892fee4ed838713dd29ee53d8bf9805a1ab25f5c6cd16dd2f9e0dc86aa961300e45844bd5805200b42c54bc7939e16e44eb4bc5859e0b344da481b9112206a5bcc44f09c92c96014802d0b192c0e16782e6901f18b44078619127e237c3098b78901f203c4ab862d11be2c0c307894b0b222fac3658a9c901f18b440788df160618b4307894b17d6237c4af8b03172e253c341870b162a2c945c7c4550d312c960478089090212245ea4b0392be2c3c581480f8e8a203a46fc8df0f6618b246fc95f0c5a17b446f892b0f762f2c49948df8c5a2e3c307894b178e256c58789430b3a237c2f68bd91246162c4978bf90b3624bc4af8b25178a2f763f68b00978b24bc49b817306561eec499838708112c964af848112ae2f1418f835b06ba24dc493817316492f163d582fd178a1a944a74b8f961e2f1c4ad895f1607023c045804b009e17b45ee863491bf250c5e3895b0c5a2c3c2f688df0cbe183c581859d0fde2e3c49b895f009a012c59a892b06a20bec3dd83c891bf250c5e3895b0c5a2c3c2f6859b17ce237a5dcc6bf0f55237e4af893700da01ac46f806f17721ea43d587f90d9a1b2c24d801903da0c543dd83fa97730d445dc4be786aa1ea43f6895717ce1a2c4074bf987be2fd25fbc68b0ea62dda5fac7bb12652fb60e2821a978f248c5e385c3127d2f1e316860f0b92252a407c7b712a518b6587808f0116012c027880f0c5a18cc3e7867e973b12042cd4b7b83560baa54ec08f0112237c03784bd097e119424f4899811e02343a187530f221c7c4a9480f96f62a7430f894b1132253c4a38b0f0bda18e43da87b10fa624cc4a9880f12ae1d1c37c868511ba01fc44a8b170dde1204597859b0ace250a5c4c6cd17112e563a9895296f71f3c54ec899129e2c3c047808b0096013c2f6895f0c6219fc54e8bc70fe21fac49b8b8712b52a76587808f0116012c02786310cfe257c44c894f0bda1e844ad87eb178d22665bd804b009e18c4319895f173a2c3c2f68bed12b622644958b950f4122662f68b0f12b6023c045867f12be237c037859b0b3a22643fa8bf509361b0454e489991322fd624a893b17e7172c49148999132237c037849b08e6162c05f8bd900360d340df8bef970a0be25f6c08f01162f7633f87eb0fde2f7449b4be789021d2435a4bdd975a255a5cecb0f011e022c025804f16f618c433f8b9d12b61fbc49b87eb12ae257c2f68bad959a2f5c5ee8932973b2dec027804b0c66250c5d68b9c97bb1ee44a94bad953a1b145d64b978d8a2a725bdc7cf16f6256c5f38b0f011e022c025804f0cfe18b45ee8b9712ad2f963a3876e97bb023c0468bdc972f023c045867f12961d2404780890b8a24ec23984b709022e5c35a4b7b961e023c0458be512ae1ec44a98bed0d8a1b1c49d89270d161d145f9894b0a822fd43d489570d8a24ec2a086c7124e2fbc3b9892f05562dea5fac7e3126e0aac3b94bf38fc219fa5f6cb0f0096013c3d287d90fc2252c31686a908e6237c03780d70b362fb44a14bf18b5a250a5f7c6c717132e2435b4bed88e62fae2d6893a97cf01bc5f3806d0ed12f9e587808f0116012c027872b17ca256c5f3894b0c5a171449d8be98d822c7a5f3c7e50cfd2f96395808f011a1f7c35f879497c7122458a4a93811a022c1ad8a9297c31b043ca4bdf8f320c1a40fc81f00d12f76395879097b70f7c5b44bd980d6237c05f80e097af1bec3e14bd5896e24ea5e9c2eb015a162a5e8c5ed0f8d2f3e0cf869a979b1bdc3554bcb871a1f1a5ddc3390f412ede5c387a0976b067c5b24a9d811e022454e4baf8d9a1e925d6c95b0b6e248a5cec5b312752c3e5ce8b0f00de01ac32d860f0cb92e765db8b9d175a1ea44ad4bad975e24bc5dd87a0973b2edc5d78bb512be2c3c2f6831f173a24bc3d28bad0b3e12045e2894f0d7e1b1c4ab89270e922f260ee86ba978b1f0c38589570d9a249c3418b52975b1e9418f892f01962f144a78bad0d962f1e4ab870b0f852f1635f86c712ae249c3a481dd06162f0e3cc86b6977f01ac46f80a501c12ede037806b176d2eee1998922975f2ed44af85ed1776256c5df831f170e24dc5d78bc1811a022c5c2843a977f2eec5ce4baf9776256c3348bae977b256c5d7cbaf12952eee037806b17761ea45dbc669176d2eee5da895f0bda0d541a8893717732cd44954bb78bc619625dacb0f00de01ac30c861f0cb12ece3a28bb18d161ad25d7c5c912452eb603588df009e22640708017014a11e42c54a9f81962a7a5d5c2cd05cd2e960568ba49753032c2cf4ba7817e0bfa5d2c4550b152e8e0d58a889743171c4914b0f961e013c02585e30c592e7e37b8698973b1e844ad4b9b8b7a248a5c9c0b505d52e0636286d1129e249c5bec68316ef077435b4b0f96ee24fc2f686690c8e251c2b08b9312b61ea43d28b0f12562e6c5be89270da22e025bec94f0d0606ac5be89570d962a2c49d4b7d83ea253c341876d0dae1d240478089124602d42c18b7d0d692e6e3628b81927617044914b0f863e2c14580835d125e248c49b8927161e253c362893b007a)) (q (ReplayFast.packedGroup 6 0xa4414a819c994314bc2958452993f00ec01b859e993b25e45ff896a993705cc3324c998a5e127a5b0c68b16c1325e1e983df136d32563a286ec99271a0c380869899231a1434c4c7f98fe29143808a3e97f300ac5fc4c8f80ee196a32bc02b00520bf232ac65700f21952646c07500e2196a645c15f01c532266448c8b0b8a172c4b94c8b93fa17244b54c89947225ec2e38a04990f11bc25b4c8588ca12da489c91b1225320e3a28a34990332044c0832b12c132061a0832912c931fe37d870b147931f646a895b00b531ee51985c912e931e64e189071335247e4b880d5137d246e48d8a1b0b6e25ca473c8e7123e1f0a63bc58b0272161a63ac0dd062d247e3e2838d135217cc4d3491b8b5e17244b74903802a240a48bcbcb0f861c2c4d549139472288c2d8897a921f26a44d285af1361242e02b811091df0664477490783562a32481c0bf11ff0bf417d826f0395239e47387c291f70b3c19a8b9891ef0f3c194840689c3138422948f382e60d0420748ef84c60722475c2d5079e0ca453748e793ae17cc4ea48d183522a2200dc8d1003522f645e88f291c722e447748d9916223aa466c8a911cd222e46c88e291132314445488791aa2222442c8cd110d21fe45a888490f3229443f4877913a21e242ec8c910ed215e450885c90ab22b442b407d9182215201ac027006900fe013803e8083009c0204013802601f2008c01100f9003e007807c8037245c00d48f39206006a477c8ff003523ae47b801a91cf23bc00d48e3923e006a445c90b0035222648d801a910f244c00d488591f6006a43fc8eb003521e6471801a90ef243c00d485d91ce006a42bc8f300352156483801a80e701cc00d407180e2006a01dc03b003500e601c801a806b00d400d407580ea006a01bc0370035012642e8048800f2174003484790ba2152420c85d1081202e43f880a908b21fc43c482990fe20a2406c885101920264428808900b221c402483d910e20f2412c887104920ee44588469047222c41d48199116208a40ac889108915c643b857085bf215c16f404990320122409c8130091203640a8048800f2034003480b9016001a404c809000d2016402800698e71a1454140e5864a0392532c03114c929760148a5c94b71e7c52d4c718e8a224a35ec68b0d7931be3638ac696531fa459442af810a0aba0bac08302e905de04181768173008405c42ad810a0ab20d9c023036506be01181ae8363008c0d841e38062078a248c0330921118601284608a87021c2a14545810e1512636c6c50f5531ae1ad8402985f0d646174a938fc62a4a06bc03b01ad2c660168b18961b00b4586449f8076127a24ec03b0939126e01d849a88f700b423d455d811e15722abc08f0aad156e047855a8ab3023c2ac40c38052030a063c029018d031601480c4858b023416242c3811a0b0a164c08d05910b2e04682ca82fb022c0be41818116060201fc035007d010601a80409503092c540417f811605fa070c03701c1038e01b80e283e300e40f84477805a11da064c02901910b1e04682c683a300ac0e841ef807207ba0f9c03903e507b601c81ec88fb00b423e4479805a11e223fc02d08fd073e01581ce839700ac0e541cd805607320e4c02b039130760458c1c96f313fc5bc43c7805a0f1a634c173066e1022430c7ed1849128e2d689f6887f128c21f8c6910c1312662489ba98d30d7c6124c398a6614943c94c2b8f1a149c3ca44a39426128c430ca1518562182251c43f06be128c3d689f6894710fc1af8c23141e30e434187490d322c5c251876e887f218421f8a1518570fa46154c49866625b221fc861083a0fa44dd840103ea24f445b87ed0fc61fbc5098a17141a10fc6244c67864a29c221fc74916221a0c3858a89162e07843b786990f8a09642a0843e98cb1d4c5084c6388ce114a630c4710d61317e2a9867c90371c84391805a80d3206c0344c5d84ce090262dc5c513ed31663028c57873e1f1a62ac0b3073e0ba260bc12505d121864308c1698a331444fb4817809221fc40b4c538b662822628c5cb12d9313e37d87c4989b27dc2e28a0c989717cc5054c4589122c5a430c861185b0d7c3d4486190c20d7c61689f70fda1f8c3f78a13142e28342a08c451893283c623c6c70f553116385876e90c30d7c49f88b90e8621843a48a130d9a0b043c684330f260e9c1d2850900b521863f68749142513c60bd8436887f10fc27848019002001a278c7710ede0ab4278885308c221fc4304c2d985a0d7c50a8c43863e1e82620c5f317ad09f613e827b060d30fe37c8a10987b17cc3e14c3b83be1a3c35b4c398df230de3dc8a10986b12542cf4c33864e1e82618c4670d5130be0e28402985b306c60bca15182e30ae4dd896d18530ccc3d04c27864e268a60ec14f025205fa60bc35315ca305c60e8a14984b1b343d34c238d8e1e9a610c70b0ee130761a9831503ce07a460e8a0912da16c42da8a0d13ee307e3f787ad8da21eb260ec35311fe24fc45c80df01ba25b403e801b0932166c3268a0d0b8e27dc60dc6d10f55305e1a9831503ce07a45728c17183328242db896c982f23fc49f88b901be03744b6807d0036172424c8a0d182b19342cd4c1389be114a608c6c90d51303e3f885550f251cee23886a8803f1cbc00f47398e72016439d486591122192606c2d507be) (q (ReplayFast.packedGroup 6 0x20d443781750cca13a428a84d0905320a431c8d5c905320a46aec8f31415355e2b185650ff923ce2de8970905323cc4148d570b7a356e6698d0712c9355668389b690530b3c1e98381066a31a41b98b0305d210241b88407154603e407f81a1034e020c14f8231109a21244148817017217c42b085d90f3a112440287b1122123ce47982cf0f5235546acc561152d35566aa89e491e70f4c1c08335080e23cc5814d5793ca1ea46aac3551a0e26ea6a9c9890b7a258266fc0b512c1111e1e9838118d225820f1c44703c628ec4c78a331352337c3d48d530f6228d26a9c31f059e263c0d586851a79243e065859c83c7111c0f189ab1366243c3d889ac921f25fc48789b11aa31e846a7c34712c5353669d879d1a9715bc4024d4586861e82487c7a9063e3514487899f1a930d544cd8d4787be34126a2c68516e21a744d78af7134212945b5490f87a60c7c4b18173081a23ce0fb8b6083c7111c0f1890f19ba23ca678c1ab0d0634f2479c8f314861ec451e48f391f6341c4798a4f19cf27d455089ca91e7338c34181ab059e23ca487c1e319ce2662221ccbd0f41078e223890f088626444c68d43132e078c3d44b478df2210e2a08be483c70c7c34288e5113e0b3c3a98a970ade15b469e8b610d6a069424088010b3e210c0658cf1063e26040f1835504f626141c08b469a8717244b04443888e110a6a0c8fb13ea33745278d098f520d5468448f38f520c7c69e444399ba110c4794cd982fe10da221c1ab0d0a1a6c381869d059e1e7447d85731a0e1d4c5b086b50062075c2218a2f19b226fa221c443004a15bc3fe885f094a1182479ca410f4a1ea46a089ff0d9628fc68389c312ea0d5447989ec9a83171c4ba4d3f835634f634e8ba505d534ee348856d0f390656167868b0f3a15bc2b68d330d6e1d5c40f8805045a06840ca4d3383b6075c5314447888e34cc4c78a3919ba26a2699c447121e34cc4d98d39933234de66e8a4e9a6734cc4d88d358b92258a699cd3112b6338c3a9868b0d6a12042cd859f02be1964644803f0a4a11cc25b4d318f421724697c33d12c134b63d889ee9a57067c3554d298d5a1aa413881c89a4f2cb42ab4d25932e33f45254d218556101a68cc5870fba11d455c4d158712069c1734447921e1e943d486bf088e28ec4d98999149a341c4e5835513ea25f4479c381055623ca223c7a50d8a1afc3d4844712fe26a44d789a10e9215043b982ab133e1ec41aa89ad17ee266a223c7a50d7e1ea468a82cf0f520c7c3d286c515461ec468c8753152e1a2c5b086b5006212042cd859f02be19642898d2107a60e041748b0306e20dcc203818504f210240428099088e05045314d238ade15b407e8a629a431ea468e8d071a26171c68fccd312c934764c385c712c1346e01882cf1546075c0fb880516060e2c4094d199402345e2e389769a2b0c7c1b3898f1a0e27041aa89eb0702301a689c9e306aa26e2688ca450a822802687c79d0bb2176c54b868d09d2145407c84d11a1b21ac3ff4d0b8b12161c05686a105d233561bf87dc999f333c50685a713f9333e2d284a2921f33544878ccf147628942d68cff140d34264e58d0787be0c8c682c1dd1969333e6678d019352335c4d24ccf859e333c5138a1b0ace33ee3d88a971469333e1678ccf131634044f383d307020cd420382ab19f5340620087b1143e34043d78aab063e26f4681c3df14dd340636289f916c2171c0ee8cd31379333e2d685b1199e27ec67fc6c50f49333e1678567199d33f61558335080d333e54b8cce99f72c1c5104cf9864629ba08cc2e906e631a42048119012a050408180b9104a20c2678c3df061133b63d88a44921f33c44878ced144633744c54cf58ea6287a676cced19ea337c2d7868b19c533de236845299db33b44c74cf5859e1e742b38a270b5e28ba66accd5148626ac50e8a29059e159c3ce87b119e71a2c51e4ce58ea628f266accc719aa3394678ca3b149e16bc5124ce599ca288c4c58cdd134933964878ce519d6263466e8a2e99df0f8c1f0881099db16bc4cb4ceb859e33a62b3879c99cb33946704ce78f62264a672c6850b5e338e3d88a4699c3263c66fca3919bb0cf43d04cd58ae63354512898b1176240450c89a511f606ac16787b1143e1a143ce856f0ada33744de83df06460c1c1848b0305d607541c587fd1042039c05c4cdd9542279a66ac57319aa22fc482898d134e28c447d81ab059e1ec451586850f3a15a42b58cd9137e0f7c191830706122c0c17581d501aa0e2c66dc0b91012209a66ccaa113d1335666a89a919af16c44b14cd58ace0b3c65f4cd38f520d544b44cd181fe29aa667c7b112ed33363d889c4928f251c009800f002201f2662ccc5141d332e167879c9993285c51d85a51449331e6618a0d141216c44b64cc59466169450e4cc39986286c2de896e998716ac2d28972998305d44068836997f1a0c3ce4cbd997a0d0c19c897e997b261419e899e99771e8465cccb906620cf44cd4cb992fe0c9c4c048fb870223ea65bccb7144e190450d4cb78c7218f450c4afb95f628e265ac2d5060d32ce51c85f3145d32c6292852f097914ee29f853b10212d1e4c78985168e2582657c0c1076e0bea656ccad13020d1c4b24cad86660cc44b04cab938a1c044e14ca982aa05fa653c01f00b6329623a86ae9947) (ReplayFast.packedGroup 6 0xe2c1748b03024206ac3328a430a82347a0bacd15059e2a8c29d81751b0a1dcc33288350536059440184310dfa0dfc1748b03034220ba306cd15059e2a8c60b860d1b0903b61e989f512ba247468a82cf15460f841f183cd0ae6132429d87490ee6361414d860d0cca0594076843106fe0ba268fcc6d140d346e3f18449139628942ce859b0f560374272861b0186162c2568d0f8b8e281a272c5890b0e37a4061844d0bd6015c3db852909c911261aa87e3139503be670899701de367c22448298e3a1aa2224ca39089220a2670c7a10dcb0cfc69744498ae636d2077cce101de356c4cb8a1508920cec372444981de356c50a89591232234c5278997059e35cc6878d1f145e15842f7879d0bb211242ed4d0f81de356c3d98a4e81df03bc6f38dfb01de18e466e8d4881df34e46988a4f01de25ea5c1c5f51be5147e40187ff14c21ff43a784c70a3d2a565238685148103be517895911a6265c16781d9067634546fe89f30fce292c6448b830bda1f6454a82eb015e03bc0768203040e1994687853f0ada346a54ac19f03562a545204dff815a2dea6fec3d31b2137ee66e89989a731ecc69c4b838b0e36c422a8b83148137e619a81188c1b13ec3064df78a7a1bf43b74df59bd216226f9c0f90bb505d629d81749bdb07ac18a4de98256029c0614de795f6293a6a4c7b31319305e1678c1683c7078c51c8a0d0b8625ca68fc639141616ec5174c178716305a41dca61107608c259fc4510a52126a0f1c1e30b7a172450a44c9859e0e2c59f41e38dca25b20ecc1e31a3e25fc4d481d9134e17cc6a48de683b3347c0f1892911d2228c4d4897f0b9e37a46a486030c0a37b44cd82d507be37c440187ff105a20544b1832f061232d406880cf028a07540ec837306f21ff453087c104621a443ac84c90dd937c61c787c504a20dc26f6c9631bda1ea26f7c3e307c229826f6c31f06aa37ac4cf4d49959a267c3d4831f1a91234638b88d09bd70f4c6f24de99a3e379e4d88d359a6a26a26f2c3871bc705cc20448799256003c009801110f1376e3db89ac9b9f32d44cd4d1f9a3e0c7c6e78d1f063e1ea46d08d1e989718046254d1f9a3e078c6ed8de31b8228326f1ca271bc317e45e54ddb9a3e078c6e08dda9bbf11cc2c54ddd945e17244b848db89a221bc02488db000d376e6ce8a0b1bb317cc5e54145828a026c0814dd78bda16226d4c1471b55350e04a809906ee1e741408dbc9a3f36a42e781e31a3e350c4c74dd59b92047c1b94d439b4e350a6e4c60b101a21ea6a1c38d1292230c1678bcb0f8a305c27d860b10fa34540244d1f9b52173c0f18d1f1a86372418f8dcf9b9e374e19f89609ba3004442b4dcf8f52265a6e4c89f124a0b3c1c68c5916060ba45e5837306e209340c380950c06204c40b880d107a213441981b102062d3c03182309a87350c18f833d067637226e6c011110d37263d4897a9a87350c6e0c2cf071a2f2c2f68d649a87350c6e48323066a0cec6e04dc99b9226ec62c893d116e173c167838d06122f2c1b981450c0636aa6e4c5cf02322a844f24d4399ba285268fc3df07a6347c4c089851a862a844cb4d1f9b52078c68f831f0f5237226e5c6bf155537260f18da91b42347a6e3c33d12f535066a082ec9b8b1d4c5234dbf834e0bb268fcdb507a60f7c167838d05d2241c0568d1f0b8e36fc6e1c5890bda2f2a6e0ccd3137536fe4dd89e5141e27dc1aa8c6c9b7b1b9c1184dbb8f4225626dcc4730d6136de2398c889b6b0b3c1c68bcb0bda0ba405687a11b67162450a4db188e6161a6d7c1a114d536b623685869b570b3c68a82e9101a025441981028ae3000c00285709b53078c6ce898f1b4e0b3c1c682e90b022f2a6d3c33b12e536963db8a349b470b3c6b982e90162040a68fc3d307be347a6d0c33d1b3f0cec4bd4d9d8c022f2a372c5bb12f5078e0f186e50f6626ca6cdc749135d1b960f186e50f6628ea6ccc7531469365e2de897c9b2b11543564d93833608fa6c8c38118d1212e4188833100a212c6c082309b1f16f444e4d8d8b7a25a26c5c74913e136264f7874713e1361e66989b69b0b1dc43b782a10a75360e35f87a69b03158c348879c9aff0e040b684089afb03544b04d7b8abe1e726b9c2cf071602dc17446e583c61b943d98d729af3055421b4d778026003c01c4d7594de272a6b9ca4f1ae317244be4d6f8dde13bc379482f905e20ec1188377012a040a6b6c7290d5d35ae386853f0edd05d60ba86649ad306ac5814d6783561a7a6b2c2e91a8302b42c446e583c61ecc4cc86e51a82290a6b1c7491499046616783d3070204626a0c7a50f521afc3628a4d140e1504683874913961dcc1aa82ab13e91b966a089988c1b012443e860c83c7078c37289a9134633ee2de89628dcb078c3728a3b141a289c2b082cf19f5358635f8d5f8e9228da372c1e31aa6356c3724d15859e34522bec7970afa1a726adccdd1aa51b963728a171462356c5274ce787a6339a6adc6390bde158446b891d059e1e742de85d90bb603e407f80fd1abe290c3d287a91ab61afc18f83d30702101c1558a4c905328542de897a8dcb0b3c4148a1511a624644ac8a2f0ac217bc31c879d0bb6176407c844981fe03f4671829d88922cbc34984c509961b9440087fd0ffe29841c481a7053a097a6afc44911f61a143448801000e)))) (q (q (ReplayFast.packedGroup 6 0x31f64ad88d50c3e34dc68c86f70e6a1cdc3b78c7d0a6e387609886809c37256c46a87b3145e1ec452389591232234c29c84cb0ede1bdc68c8a150ac20e2470cc6930f39346630f8d189c1b0b3c1c580f906ee1bac2f04b0f961e383270bc029005a22e430f858e961f022c0478b0f0d0138565258a030b9625e2709ca4103561ec45b88a469c23166c707c48116d71a2c5b54e0d8116023c33f48c18f66230269bc61f0b1134962d48a1299c7349469b8ce31c1733744bd4e098a86012443a43898bc2176407f80f90bee29aa12fc389034e0a9c11486ff04bd381622f870d1acd338e16781d91c0a338c50a87b30f6228bc6ac8a4699c7187c6ed858719c62904703c4551695381619d87a09c03170c5074d739c0238146b98df987a637e2702ca4b1a8a27c2701ca4f140e172c4be46638cc60762700c33d066a27ca6fcc3811a41376e30f8db09b0b23ec5144d738f4227ca692ccdd14952bc63078db08cc7198c69b87e919ba27cc1c08d248cc70f4c69b87e9088627ca0ecc1d901da35cc5788d850fda267c1e98387135225fc56685ed0c0217cc4d189a70b0e11546ed86630f561afc6fc89aa9bb71d4c6ed4663863e198c2044dfb868237aa6fcc683155a1adc0fb81f9080d373e6e789a09be71d4415087728c0b18146f1c3910f8d3616076897f135235cc57881d90f7e1fe44d78d851b9f171c4b14dbd871e369638987c49b0b26846c287491b9e266c0ee8b671b4a36f26e7c74906aa36f45b3cb110e162d9c5444da5863e0d546e74d85925223a445183e307be266c1aa87491b3e36943028d850e1636f663689aa9b4b31b448b4d7381da26a44bf81d913662bc43f187df133e26bc1e982ab1aa2258a6a9c2dd06e535461a08173081934c634781d70d6d34be22784ff08f12bc607689b1109735444bf44e58b8a26820a0c3d31bc504663628af081df067c53940ed83b203bc07688c31292263c08c8a3b09ca1fb44f583d31096283419a838d059e35cc5e58373081217e430381411b55212e19a8dc089cb03b40ec80ef023228ec51b84e5109628341c68bcb0f8a17e437d8da5144d347e0c98dbc980f0d543d5484b8ae60e344a488c312120b3c5e587c51be20dcc1b88711023e37243ff80ff0ba61e740c9868d0ff913960ec80ef01da04643fc8a3b131e0f7c4e0835509ca28344b9833b120e28cc63685c113f9147e40b884d071a0b3c42544e583b203bc07681190ff20f7c4e083551476263c28f8bcb12e6252446189090676241c5198c6d13fa139432185ff0bfa34bc6f744e58bda18dc51385b509ca286a28fc0ef0ae6076407681190ff20f7c4e08355146e28ec1c6898f1292230c4848bcb0f8a1c44389870b146631b44fe897307c20f8c1c682cf067634c462a8a8d05d237bc6e48813034202bc29c88050906147a08cc98f06ce1f8c3ef89eb07020cd460340ed9a3e354c68f80ed01de07646ec8df3132a1fb44c2898d0ae60e3408c831f0f561afc4c88b4f1bcd37ce6ec898d071a1f1437d8de78f6e264a68fc0ed01de076468f8de70fda36744b6838d059e36a419d8dd9023227926f3c38d17961f143008c4b14261bec3db8a109b7f1aac35786c508ed36a619d8b3290972a346d4884a9a3f03b43df80ef03b2347c3fc8573071a0b3c6ec8df9179617b46e08589063e02b417681ab0f561afc4f64aaf8eba2aba0bac003012a05d41184db581ae162a6d1c7b7143d367e15387130ee135fe010802305d935d6388876e9ab702143b944e58b3616742c480a509c935262d689fa9a3f03bc0ec87ed01da0e345e58c590f8a17b43018d1f071a2f2c2f682cf1b82162405682ed03fa1d2433087728a77021c29d4d1f859e233c4aa8589015a05d417482ed102e07e40d5888116c21c62425c377034208c2223c0ad1bad0a762e38a0281db03b40ec80ef13321f8c223898481db03bc0ec80ed053a365c50b44498a821d243b7429d8fc61f7c224884b1a720b3c4f289e9115e24d447a86390ac217bc3ce8b830bb2176c07f80fd053a34b2425c2cf142628b448a88cf12aa27c431c85610bde0f4c1c08371165e33b2224c5cf0892212c69c896890970b3c5098915119e27c41e98381066a35fc20382e916060dcc1b88d15053e02540d0884b1b4520be2a08772889337f42de89e481db0b3c2b980ed105e247446b8a31089227d41e98381066a2c0c1748d1506e20dcc6fe8407034203e407f829f1a3d1126076882f01de0764224897c9a1f16b45124449859e341c2248d0e9a630cec2648d2f9a2a200a417c57301de07643f187df105e34bc6988d3987a633f61c08cfc9a631f8c4b44d2f859e28b448a88cf13e20f4c1c083350812101c1748b0306e60dc468a8171053e02540d08d1f8172208440a87fd1a7608c2417c1d901de1f7c3f18dfd126e27c401f87491bfa20bc678c5c713c520be6fe833b059e20bc3628cf0905f37f44f8833b059e20bc37b8b1f19e333c44f6482f8ede14dc25f845508e620ba68dc5230ab503b607785730b9e03b43d98df913ea25f4167833b1aea0d54687c33b1a1e31b46788a42905f359c4f640ed81da0cec3d9897c8c1b2ab45214175859e0e246df40ed83b203bc1e983df0f6627d43f68449149a03b431b863d1a3625f2076c3d313ea257448e82cf07c20f8c1e685cf0ae603b43a4860d02ea) (q (ReplayFast.packedGroup 6 0x16fc4b5451f8cc6147c1c68dc7859e36a26b4c5c11409198e28f838d0cc6387c4ba8dc71ad1387e28f833b120e1e8452046638cc6382a6b2c2cf071a359270dc54d0ced2bce2a68af29c2b1edc5bc85ea9be7167c6e1c52f01ad1d3e2e58df28cc7064c19d851f071a0b3c54682e9033e02b43318dc30e9d37ce2da8a2299cf16dc4fc474f942a172c4fb46638d821aac37b87c48a3f064c0ec86630a3e1fac1ef8ce68a3f1d3c28f83d31a2a0dfc3f58e171be6325c66987a506761afc6b489ec9bff11542c34df38fd62c3c55c85530d0210943d4451f87a60f7c28f874f8fd60f4c167874f192e334c3d2833b016a1afc5bd89ec8e9f1fac1e983df059e2a843d987b10e9e35644e2451f8fd62c3c70b851f1a6e187c3ee8afd0f4a04c46adc77f0d01345630f86230c2618b445c8ab913c92fe63208a1c8cc70f4c1e68193059e07643318cdd149e27cc5fc837f1a292fe64bd80b506762fe45bd8a4097f3256c5fc86c11ab628126f3c5530d0136ae2e1897c9aff170c4ba4bf98fca1cac3ee8bf918060afc21b86750f29353615f84369a8715842ed466387a60f7c1e6819303b2337446a895b149e28544e489f30fca187c2c4866315720ef42a98681084a05d418b46638fca1f743318afc9a5b154c33b4d09815a0ba2683c2bf0f21198e09884370f061a020cac61f0c1e28c20c9c1d9032a019c4ca866303260e345e587c50bf21bec6f3898c8327197c0c94b33830e09341184193913e24941c682cf17961f146de837106e6047c388870b1b92203440b85d3104e20fc3ce819303622a3417680f11665198e1ef83d3130226146d08662914f170c4b04845831606c2331c9971ba61e82033c19503b2019c331483b8e92021a3a8c7b713dd1d3e4f485cd9b4226fa28fc9e51b4226ea0bac0a50185019e1c682cf0cbe353469c851f1afe2f2c3e28dbd06e20dcc38886fb023e20ec406881710061d3c419884d10e60c8c6f985cd0bf2019c0ba823100c61d4413f86bb1a12129c2a141758342064c176857b0f39019e032806702ea040a2e6cd39064637cc08f883b0ffe0b3c32f8dc90e9234c42e6483b9a0e350a3a7c2cf071a0ba454681a1023e35fc32f8daa8a3f35341f083df1a720e341678bcb0f8a36f438886fb1be6229c6a1851f0bfe34b440b87ff0e9e2134698823106ee173607f85d31c0e1ff228fcd3907be0e343e28d43114e37cc37d87111b7a2f2c28f83e107c617343048dff101a205c419884d0e9e0b3c698823106ee040c05882ed03f207f435d85170ee5173669c8d43114e37cc167865f1b92049408f874905da34c41bb883b03fa068419d879f059e197c3a783770ee608c429c884d108a173228fc3df1a72147c6a1c9351b4224b228fc38d0f8a1bec3888bcb1b7a34e41ef88a71be60f841678c171026205c4268a8d05d2147c0d08d43100a384e2b68e078d1a1e72453c8a71b4222ba6f9c8f51b4223b26a6c38d059e197c48a88cf12aa381c5e587c51be20dc41b98d4d066a0c8c6f94d4d823e13ec40b888110260e341678907151a0ba438c81a1012a1b9c4028d4d1b023722703c3df07a637ce4e389f11b431fbc5504d159b5225ea331c195071a0b3c0ec865f0cc634545e587c51b7a0dc41b987110df6368408f82cf071a35fc54682e90f4206844ac8dab90061ffc4068873102a209c118806300ce0a846f9827f1b56150c10285f9007a2cca68acda107c20e341678aa305d2345405687a117961f144ac85ed182e1c4437d851f0bf236ca6ffc6090c0e33ba696c5fd0bfe33ba66fc7b7148d2dc63db8a2e966703fc07c80b88dd701e407146639496198c509838d059e34b2331c33d1b8106560ec8663032a1bac4cc4ad7866e2cca375c9950dd626141c082cf0fc22b5c17480ad1a6e337c4c446eb8fc21ec44c982cf154226041ef86eb13161ea418f830901962bfc4c68b711ab226225b8c7e10f520c7c30f8b710b0e381c4c84d739bfe34da6aacd05136d2dc63f08b710f4934b66d489789a4716242c5861d1a3312b4689c44d08f134266f98a608717183c2c441958cc607640ca838b149a34e44fa438b871634e468489ed04be34b2685c67b0d0214942ac4d099a7235543f08cff059e0c0c3d287a9063e37e46698d1316e233b62e089e496e3187c685438b93e20f4c1c083351606101c0fb8b6119d9065633181d91a3206543f78d0884bf06ac5b841958f661ec46b987ef059e2a8470a874704be341c54b868b16c234c447689b9114e24b44df8aaf1a9a076c6fb81951026348c1f1838b06e535ce3f78d731542384c0d587b10d061a6c37c8e159a0e2712709cd07138535ce3f78cfe9a331fbc3d483551a0e271a331c6631a32265c4c385cb12c134663318999132a0b3c0ec8d191ae62622701c64f0c9a35da6b9c7b10f66264c6ac898c9a33187c6ed85870f62264422a8b4b1325338e2d489888dd71ecc3d8898d1326159c54b46639ae6338c3318e151c060764375863719ba23544ad8a051a3228546adc5c112f5346630f8d19165219dc69b85870186141400b8478810f021c6ad4e0d940216fc5084d199a322ca4564c735159131f622e8b4a8dd7076466e8a051c261ec4523825f0f62291c3a38df70f6628bc1678d3b12b224644698e1b18fa28542b0879d0d2638341c487ff19de1bac3fe80ff06f1) (ReplayFast.packedGroup 6 0x17e43e14ea98b6a250a753c7e116ce257a752c95716ce253a16fc80905bd3a8e25e849f097d3a863f487f11d3f257c5b38956958b0fa41a680551d3a04ac098837d08621ee41428ac505f13a761a682fa9d370e1c4da4e9985821e3274bc6f90dd93a564da8bf713b5007600e83189d2704e458c8e91802e0312744c2fd05f204dc7444e8f85f23a361d583ad00b53a2e17e82f90d561ab409b850d1d1309cc02d4e878f861f1c38883910ffd3a161ae803e9d07143c09d805a9a9715b46a541298bd61eec0a7812902213a063ee8e7f8b1a1a9c17f4e319c621a7273ec5550ced116e38a845a9ceb1fb415f84329cd324bc008800f00262332732c7e705821e52721c5550fe21a0271ec02500461a7a441c04911061c62717c0bf0182044a705c9230022004c00788769c070b3419083069b1f04dc0614d779a0a274a542c2a9102100260048a84994f002471e4c9f8012380a646c0091c152b260048ac8984b00247214c1f801238ba568c00915a130160048d76980700246534073801201ca5fec009191901c60048070806f002401b4075801201d201cc00900712fb60048c9e8077002401d4bd58012301200fc009003d2c9e0048c029037002440d4afd80122ff255cc009164d29f60048afc91b3002455c48d5801229f202dc00900b523262868478918b13fc27148c184d60b1a45cc12d022122d612382749163098c11f40518772106c02848a5826210da450c7b507fd227609a817e90b7072c17c405182620bea015c35917d900a617d82ff06ba072a013c353063500760168316801b037c18b400b86ae3092004c029001a002c004801d114a009c1a88e68804f399400ec01d004e235418f800d001600245ea88b910ee39d46c7833b066e21fc46288a1183e2362013c33f11390076006800b001239a44608029001a002c0048d8f118a007445083571cea21fc01386d10036014442d87ae803b007401588c9001a002c00487a90fc222d200ec8c100520034005800906aa21dc45880b5003939ee3668a8e9ca7055c0714e4b8eee19f244bc7e10f4922461c981ad05dd007601588c903562e8c55682ef05d609741ca802b1192225c00e84f908b222443ff4b25886a10c43c387f29123224400e82d305a21ff245ace531115216e01588c9001a002c00487e316ce222a016c29303d900ae016802b0d5a216c46a86c50016002400688b510ee2f542e088b894d70d5455a48ad852a07b2454c1790cf10a0e1a782fc80fb0a0c03e4657831e0614173407d84f6101a029c09314d500a645688a5005200ac17f837f11520024005800d00a60b5442a865711161f1c45688a511520024005800d00a60b5442a8657111617b459288b90bf201f40068009001622a416a87bb10a9195e014802b075e0bfa029c6571152014c1ea88b08caf392c45688a5063e195a725c00d0016002473488a9060e22b472588a49cf317e43e34e4b80520034005800900560bf41ae8e4a9cef0aac4174e7187260b9c129c253080d397e41e81b09cb317e459a48ad915a227272bc397080d36be0d38dae967b0c841e78b3c804f00b401386cf1cb122b65ea88b9016a22a4166805311620c8445682e89c2f1ea43d286c706c122b6006800b00120e5c1c0888b0f6a2152029c8ad0012002c0068e17001600240068e571ce223540068009001639d443f8053119221dc2de88c51cee397c7244e77801a002c00486cb1c91014e016802700561b143588ac300a539d62e0889c80a712fc3d2878100a539ce3f686cb0f5d39c64568029005639c445283a305fd39c661988a89ccf183c2c64da5873a36921f3c3e71cc703441844e5f805a009c72c4e178f6a222a577c7e715dd23060058009001a395a456c0090016003472f888b115222b4462889d0b7a395a456c8ad05aa23043ce800b0012003434587b11109230670b85611181397e45688a91cbe22947338e6311a9399e4548e670f4139be30387c29cbf0b541c68e6f05d22f2c006800b001217b42c08e5e9cdf0c9444e4e6d85fa104417f4e6b8882133a734c88710b722745ea85c311710e86406885b0741398e014802b1cc50cc619887a09ccf0c7c1938e658cae2292731c35b05f939862068123080d397e59288e29cbb0f541834e5b83562db272cc555097d395e5ea88e29cab1a1c34487fc80a30144013802b0442089414382c69ca7003400580090fd63922728c2ab1c9f1d243b84e4d855623da68dc7ef1601014e016802700a612ec68d84be9c97077442b4e4996ce006a723c27105f139160d68b6c9c871ca4393805a9c83015c02a87409c7f1b2c25f4e3d877e0f0402d4e3b8aaa12f224fc44d093d38e613f818d045d38de0e286aa9c670e5c19a81ab1c6538d61cd816f081d38ce34d8e318f320b9a0aac15502f9118627584609c5f0714394872705f20bf409b805a9113252c008800f111138b61ce8e2b8e2e1f12714c68905a21e72713c35106292d9e3a486830e162a2434c8b2116222d9c3e187c5010e1dc412c818509ee09ec0938803102e214441f82ad14ce06ba712c4a70edd388e0ab80e09c4302bc16982e881670e5c19b82ef05ce02cc057879905a21a6c34e87150e2e115c5354dcb8fda372a568c5890b1604ec5684a85995e2a12536c68b14d9387e35186a50a21382e0088013006d147e28f8e0a8cc7))) (q (ReplayFast.packedGroup 6 0x3b7e5a589ac9dbb193476dc4970b353b664d78ed793562d9c4d94ed58666266a729c1611ca53b4e1c38e789da31b3c3ca493380961e343c582bf0aa62c9c46c87dc81b7036c03842179266012c10b803e9d9b0f7c16a830e9d9705e433d4ec183b2267275dc04b0cde05ec40d87909d5307a45954ea5813e040246dc11b11b514ee0b6853a9d4314bc5844e9f89123a5e3a98b149ca7192443c4e458ea62df271fc04b0d961554739867706be00fc71f84bd089a2c32715c99d05aa266a5acc32116b1254e4ee89d912a6260a711c9d90356260a63ccc791301364e4ee870b13b134ce05481109a3f267c4cd8963133a319e1958c4b879e3792602c04b001e32325facc4b141a17e451344fd8a4213f42ad4bf383d20c525f8c04b0022004c007888a97b3115425d4b97852a2e5a5e0c0df0b392e5e0258b968a3f0b8428f406783ea019a076c2e101d91d9e1958ec08ecb1c14722462f8eca01ec3b3462b8c56015c31743898ac20e2228fc1f50a3d064e1708192977f00c46994bbd8d0a3a5a230c44108c12ede1288d1e975b0a346c948b1833222c25d5c0a91c452e8625d8523097d2e6e0548e529613012c5844b97802230125cac1c90d5d2e4606e801c971700540df8afc97130c845d54b878fa21fe25c0c60519dd2da617382ef05a602e254dc03d0682081a4a5c015018524fe57e8eb9002a0072074c6bf1535012e025893f01d22e6c4a54b31871a0ba2587c0b5064a0ba254ec3d501c92a4e1c687c4929f071449dc35905f124ae1ea8e02809724ac074894b0096253c5cb8ba1127529763418b3092bf072c17f495b83ce0c524abc3cf16d1254e3858ba2928f1a0c49bcdff0d3124be1ae87a8924f00540cb8afc9247006423e468988ca161a046c2cd061501be1cc87c480d71a240c2869a8097012c495404d871e38aa025c06f00d624fc02689370d2a0234025480f859a319a027cb010185012e407804b009e16242c38b0108f2225600b80c2811b013449b87e30fda3a7a037c06b127e203c026893700da255c5b3874912be1f8c550892f00de1e942c48587177e022e256859e80df2e0454e406d8fda2bda035c04d126e01b4035806f1246257c549887901160c7c1aa835f1129022e036806b009a24dc491895f0fc60234045843908760ea455083fe9247013449b80e9129601b4035806f16ce18044ab87ed17820c7c1ad835506be21e444ac92f124e248c16681ab172501fe36687aa809b013444a807f1255250e071801c926738fc24f84bc80ff03a44a5806d00d601bc49185c712761d243a9807f12ae254c4af87b90f6e1b2c49989470f5637645c5492b81d22ef246fc6830d6d22565db895b0d06013449186b703a6237c3da889512bd237e074894b080201b4035893307f637f4713892a91bb1c043428b4f0d360dfc44cc19f05f12256074894b00da01ac03787b90f76254c4a385f3166d03be18a8089832e072a026c92f0112249c0268b7c811f1c3c3ff404d809a24bc044892706521e844ad807f8e92255c3ef8898809b24bc0448927065203a4200808f011a257c02688df0e16255c077878f0f221fdc365893b0d0607745c4875d0ebe0f5446e807f112a397418686b905ae0b6424288051246034440f48df92be01b403580e9129601bc61e89470f8a0e1c5fa462d8e8e2dca026c95f0d2a0134027874100d601b403780e912961bdc61e87b7128d03be3a18b7c811324bc46f862d12ae1b3449783d5011a022403680ef12560d741128223036e07ca077c80f011a022419082cd1c06250c0e9893f043e03bc2c44943811a022419082cd1c06074c10f819f1726248a316c92f0c5a237e75e895a8c5b248c34a862d127e03a42de894a8c5b1db4074894b0c5a24ec5f8880f009e161c2c48479089a2efc2cf462d901e1004074894b00d601bc36887a50ff2248c2d889430b122efc2ce87b30cb103a675d895f11be24fc58780e9127618b44ad87eb172e3a92316c62d11be24fc074893b161e36c44a787a1170e3a8449b40e997e603a45db895a81d33aec4af8bf3172a24cc1c3862d11be24fc1e98589172224bc16a8a5d12460c24074840894bb24bc200806d00d60134037804f14ba0c8443c4b91972a24cc5f98b0f07a61fac4ab8ebb12be0e1c5c88923124e2eb46904b91961e1fac4ab8357188e2e425cacbf3161e3aec4af8ecb12b61fac4ab8b95175a248a5cac9231d5218b446f893f1d96256c75d895f172a2fcc250806d00d601bc2c480ad1d9a24bc5ec8ec910f12f6631688df127e16242c3806f17b23b3e06b859e9d9b2c3c3f589571d76257c3dc89530df6299c49583510f561dc415589270d8e2e42765cbb717e53b261cb8ec7859a0ba25cac7b917292fce58789370fde2fcc4ad4ec5802a0442316c8df127e183c3164b7587362a1630487c685470a8c54248df96ea237a753c32b059a3b025d6c08d01120c7c1a08337124e24ac5b3894f038a1b1c1124b919d4e253a585c03d06822c2a46fcebb12be023c045806d00d601bc4a188df1722256c58786790fde1fac323893712ae251c2fc8bac9d870e1c3e24ebb961e1f8475d895a9d830f545384ebf8556103a75ec32d0f413aee3f48bb7126d3ae617e80a515f93ade12b84069d6b0c7410883169d6705a42044eb18e021a6a757c7150f853ab643985449d57) (q (ReplayFast.packedGroup 6 0x1b3c2d787f11cf916be3d98fb303b2274c2d789d69ffb3f6c06081bb00b53fde09581109f6b01e43dd807b07fe0fec26a8fb50d4a11d47ed8ff70ca219243db8a591ff31afc3638ffc9fef1edc03c807b07fe0fec00a8ff71ff23c643638da11ffb07644e789d313b631c44ee4ffb9f8626ba78cc0411e313fe603d807907f61afc52c854d0fe219f4094841f0a5a1e427acc1d913c1296652c8a05144616b451c4f198db63c641a9819d1eb2086a7fbcdf50bd63fd6294859a9f6b01e43dd807b07f6006400a845508f2015c27f8505022217ac3db87b30ca219242998fb51f5210643f687a89f8b07644ce8e231f810c1616783049f8726944d68c71134113563dd807b00f200647e286a51f86135429485210a5636fc1fd8ff38b362944210c677084219e27f8cee505fd3fbe4cb89f3148e293c7f6c2ab0e8a3d427f5c68b0d6d3fa64ee89f1135e28dc6c889789fcf284c2af8a209fab1a2c5084fcf949e266419889ca9dfb3bf44c74fc39f8a1a943dd807b00f200641ff83fb1f861afc6df83551faa194432487b30d8a1b1c7e782f91fcb07647f1c9cf1fc3274c7efc5b512cd3f765b08a109f871eec7e18f8f1fa93f6e7988fd9869a0be27ebc9d30abe2742121c01908ee3c641214fd580f2006400a87b70bd618bc088805708ee12b425885349fa7006400a85eb0222015c23b8fd1895a166a121c19d00b2090a7e1c7bb1f8a0064360847700f200547e14fcf97160f727e6c477096219e45284d719ae228ea7e2c7bb00f601e400c845508f60ffc1fd8fc51f971b2c3db87b3154233cc3f78fc99f3231fc7e3c6990f863e2e7c58a0e9f8b1eec03c83c7002a006423e8fc380ae04447c785ea9f8333cc34e8fba9f7f3eec7deccf31f6d3eee51e8a1d13fe3ee62448b6a9f6f1a7464989ad0356264a7daca591f65106620e84190f213ece5238a411926293a7d8c2c30fee1e427d4cfa91f4d3ebe1ae8f209f4f281c7d38a4c9f5333cc63f8fa90d3228f47d6ca1d18e227fa7d5c35d05f13ea65228a3f14423e7474b4f919f2228727d3ca2518e229227d2cb6114893e8e5038fa1944a16d44be4f9f993a25da7cec48914053e6e5b08a3c9f3329345248b49148533ce3418cf29f2f2d845244f95857609d27c9ca45192228fa7c8c63d14653e3e3288f8d8c9229427c5c60114653e262d28a369f0f29345248b4b14853e165078a111696284a7c1ca1d14422d2c50f4f81934a26c42d989a09eff26e44e389c517fe2702272c9a909ca26c27bec2cd152d3dee4f285c312d13de6282847684ab09546e44f778f861dbc2798dc89eeb183c73e85550fe20e2c7b9cee50cf13926724885c87bb015c02c83ca87b70f6c1ee8a609ee307141ac83008eaf076c3ab86b69bcf1fc46f34f6f8a0a142c3404f6d87de10e27b5c7910f160a1413086c305853da606b859a8a7714ec2064cd181f233427b3c6fb16e53d961c68c4e9ec7010410d4f618b1631dc0614f5f8cd2161a331c5c30cc53d761b283189eb71a043268558854b1564340425385121e42103c253054a081a7acc2bb04853d5e1f88b09069a0fbc60283189eab20f44094f53826605f245ec013001e004445e4f518df61dc27a7c4d30a6a14142294f4d827203127a5c223044209a41634f49869e2fca7a1cf4302723bbc0624f439e8603147a3c05b1e8b11d42c34f4380ae04c479f4f418792015c099813b1e7f156433c4f3d95fa031402a81ca9e7709a41624f399dde162279bc1bf05f9387e17e82fb11fe387c7984f35838e3a243574f33850e0b12798c3b7076a016a029c3d50d1a014a797c6d11e5b0d5c3d54f2b869e3a22196cf2b12d20cb44b24f2b868a0ccc4db4f2992ee0d144f741558d02055433b465783ce00e2029c39706420b341838309166a299c73882e90cae049427d80529e4f09941214f258c42206a791c2ab1aa13c860db82f89aef26f46bb898a9e3f1fbc3d44f1d837e1aba1b4c79d06d21bba78dc03f096d08f611e80109e33079c36d4f178cf21e163c2867a9e2b153433c43b3874e0e9402d43b187660ec402d4f13898a2042788c36305f13c3e3a28a209e1b0fa418a4eb784ba3ada129c25904a53a0e51c85ef145d012e0258e829d0b012c7424e8980963a22747c04b1d1d3a2e0258e8a8013012c0044ca78096329a64fc04b193d32360258c8c9593012c5644c258096309260fc04b183d2b460258ad09807012c601401180960042007c04b001d004e025801297ab012c5ea401f8096007a593c04b164d206e025881a9573012c55c4a7d809629f246cc04b11b1235602588d4807f012c01f40418096010202dc04b00b53c2e12e83a09e13012c30d861700b53ac63428eb09e0f09bc0e74f05866e3882781c27105fd373602580131b993c0602581c51c6e1ab42868e889dff0f544f84efd83ba270277dc67b0cfe141c2ac4ef98fd62bda746c04b1d19392e3008b368eeb1dd47254dd18096004c6e84ef78096329c395873a9deb071417e4ef38b3a3bc605280e09ddf012c30e862100b521560258011001e004c42a423f851e08fa776c04b08e636c435486ad18ee143c138805a9daf0d7c43089af0f52311c3f18ed690c30d7c43044518a5211442714eeb81ba0c72774c01701c534ce0ab8d329dcf19ec3c086789dcb04c40be4ee38df626b2770c1310cf1) (ReplayFast.packedGroup 6 0x1d405f85aea0f70fbc83ac59d0b363014837c0dd093200ea81fc1591866074422a83fb07ee0a4c836906f20ea191c81f8cf32096162454880bf01c540fe22a8f8719e61b4c81f84650b1202fc039507580f61fe432d90750da641e636b907786ae1ea283ac4ad08ca41ce2cf80dd00e541be61983fb20da0a2414b807b07ee115481c864720de1b2c36687eb160a3efc4f08a4313ea26cc47d8998a0df056461983fb052e0a2483683f700f640e4323829320dd41c67fb838aa0df1154259831f0b120c6405280e2a073115482f87910fee1b2c36690331a2f40e46498a011a2e28d2619c079186541b60ac807b00ee41ae5bc90698bd63fdc2c450678152038a832c7531491418e4ff8a1d0b6a25d2830c7a113bd417e25885050aad05663dd8158839b073413a505d801e006a82dc5b91435222e724888a9f8b004c007888510ba2d2c00d4e1f83ba29b252fca5f13920c844f94a5f94aa297a485c5a90b7e27e2259c7a11f6505663d984b3209a41041e381d108aa3f140ac85e92092242c29a8e1f0d9618ba70fc5e902b23fdc70f862ea0b316ec4eb490b8026003c485847c9c3f166c1fd83ff0d9e00b47e585350ef619dc2d7834d1c3d3f2e602876b08320c627e2c4b3078e074422a85eb02c20ffc1fd90591f9612cc1e385eb02c20fec1ff81d120b2413422a847b08fe004c02c86510c9214cc7e483550fda1b343c881cb08260be47e2505982c20fec1ff904d08aa3e3c009800f161230147ab847b11c6221442e83190d0a41445f68b490b5f1b3c2d750578fce1e425a4cf830b5229045238b491495414620e90569fef029c7fb501185aa3c7e2af8a9689671ecc259905120220fbc78f505788361a0278fc45520520d7c78f8fc999e63f22808c3f719e61ecc22a8f99207e4154808837f1769415663f87c4a0a312cc3d98297051241340e886cb0d9a1e4423f87ed0fd61e8c02c904303960be47f9c1d91f8327444eb88998b7a259a259c7b320820a4c144904d08aa226436986d509663f047d98ff3033e310c10d501796ce292a7f9ccf31f663fcc805869d1f0a191c80b4fc185261b5467987b305120fdc7e0904ba07e3e1a7e0cfb319e60d3c10d819f20963f04805504b8b36402a44cc7b3052e0a2403b904d08aa1e447d9889920a20fbc80d90532026412c3678e0ca0a7285c2dd8a3aa097324c825505188aa1ecc7d983c70fee413c36790490bd6191c7dd8e0d1926285c2d48a24a09f110c7d9504988f611fc00b890a9133226482483f6a09b12c4282847ea093257c14b8cf30f660a2422a8fb320921b3c1ac847f05f214140cf901b0d3a412e80b8a0ea09333cc22a86d90962106417c819f0d3a4082806c289052e410436c84b10b36406c528495f85120a5c79884170a0a1e4244cc293052e1ecc1448077078e074422a83ef2092015c02c850520861e443fb895f0bd64034323834f1132402a4afc1111a66029c55b895ea0931ecc1e3845508fa11fc00b84b10d9e1e443fb900d208f04a433c500d8f663ecc806819f0f420c7c822ceb90631406646e90190b522842821c05700b20f22820c4ad089a11ea0e8c7bb03a140fe63f86990f8a27b41cb89aa89ab06ec13a41d189aa30cc008828f16120744352819ca07b26dc4e28fed130140ee5028e15944616d44bd4c3382c2056470a41d18f6e0a3c1498455186606740cf81d10da21b2c3d98cf30d3a290c6728a3f1322408463f877107de40be15589eca0030fbc1888fb58ff21ea20e8c1d100ee0a4c147819d002a13545bc8fb508aa1ecc0cf8cf31f66400434e9015943a16dc4ba50018f663ecc0cf8cf31f83191c80a4fb5a00217aa619c4d516f201dc00c801508aa11e402b8505022217ac7da8c33033e0a2414b8fc1033e1ecc6798647205e1b340db82150f521fe476b869d13b228fc51e8f65148540be0cf87b30dae1e443f69033205e40e64ec903793da28cc81ac9911bf625d2819ca07147640c62e3897ca05f33cc34e4c33833e1ecc6798289052e1b4c36c8791036e3ecc7e086470fee0fbc34e89c3186626aa813cc7f204e290a816cc7f0d3e1f144ec838d135507463dd81d0a05708ec0ce502999e6408434c8c7f204f292437c8a4ca04b288c2d5897aa0470cb43d05021932228f480fcbf71385407650889bb141e284c4c4874716f940664c58d4513cd074626a81d10d4a3ed43db8b78a027076465d89dea013019c4d841d189aa402425884ad0032115423e83c71ffe015c7da8059002a04442f587b703a1404667983ef2021074600880150f66404c1fb90190da207441ad8b01082e031417d5019833e005480c900b99e6402a80dc7f10f214066070859ea02f16ec5195013852e0a240cf83ef20260744368901719e61ecc805501799e61ecc3238fb3202b1a7463d501399e61ecc0cf81b7201a1b2c808c69d13b228f452189ed147e403e37d8ec2a01b33cc36a87910fee191c805c69d141e28742d48fb2a013006423d84770d4a13fc7dacfb51fff05840ac85ea9f6b0044584828f0339135622a87bb09aa3ed4256847308de1edc03c807b07fe3ffc1fd50019fee16227ffc0790f6616247fe8fff0ca2192480085af0d96401a7ffc5891ffa1ecc2cd90011ffe1b2c6d090079eb240160ec900393b22d9c4ee4fff9ffe1b52800c01503ce0d4c07183189fff))))) (q (q (q (ReplayFast.packedGroup 6 0x564015847508e611b4045812d0d4a07443618c2707fe01cc7298ba72026191c65d903a974f3cc45d34e53825a0ffc03d906a984f0564361802b08ea11cc236808b025a1a940e883ef184e40248478f3f0f4229643248e53001e0cf442b5009869a002417c4c2782b200ac239808b20da1b768468a588057022c0ac86a50dba00ac35f86c70d8a309c8048a870c8e1082804c35b05f2105c5804bbb9fce157c5dd4f8d8bd230cc7aeca4913962fdc4cc4c338f8e18045088c4f1425309e09683ff00f6035c5bc85eb1fee257e736859b0843257c21089a492bf2f140c984e593b63f5c54b4421933a266c4d690111345106665d8fca80571b740458159084200ac4af84e50c8e10643648f3f0f42295c4858c2689cb404c36484e518663b3e5238ecf149d30ce82987a1064e3dfa4afc6c32026191c20cccbb186500ae0e8815901161b74210812d07fe01ec3528419005612c4238895f1e62196c82882f880570a2414986db008200aa4afc6a5095a119c5f6859f014a39b220cc12d0dba0ffc03d82970116056435286c112be0be418f841920be191c7ae4421825a0ffc03d8b790d4a17ac7fb8e6d1f1a108480486c91ed140267e886da9f1b1b0436180d70b363de665d8f3e9d2b3a544c146dd81160fbc09681590d4a07447bc86bf0d8e1b1427f8f8d0dba3f148048ff89f8b0d5449f46dd87de191c3288bf11eae1b727c6c3550d8a1a942f58ff705fa3f146d08ff89ef3022c1f7812d02b20744839908f1f1a3de484086c91e7e29443248013001e22f42d488e2a1032944804c6491ca6064c42a4fcb93be40244cb4f7982b2022c83981d1025a423c1f786c10d8607b409683ef14b219240098f791f953e367c68f56a0e7022c1f7812d02b241cc840842188421b24843cf3f18a7242c62989f688431b6c52884b1084142063608a590fe219dc282854d002611da839c12d011607441f78fd11f8b41bc7e244ff89fe113c23b506f8b3a41bc2cd506d82b204b404581d107de1b043618fc5191215343f8867d083e05ec20d901b003a14b469985ea9f8b301406b85a28bd328dc51a89c11c3e263a088cf3105fd022e3d9812d07f60744144828f02b21a94045846d08ea01cc2c480bf017a0f1413a805a8117044431b812d07f60a4c1fb81590d4a0f3404586bf0d8e1b142f4906d1f8a3f364f0819313653f167e28fcd20e2169c2ca8b6b14013f36838855f0b4e3f344f189cf134233f44c3507193a6064c4d2506d95220d4406582f906fe15d4833ca17207f2894816c5a7140d15d67e287c70f8a15d47e686fb200328047ffc5a7143d3f365108f9d0b2d3f1650889d113ca403c5094bbb8df6287a2f4c29307ee191c8008a91150d022e0ac808b0bd230cc3d08cbd0d923e04485833913c917a6045811103a204b41fd83f702b217a4256846720e517a6323812d07f601ec14482930d4a17a45dd4ecf940a28e45ff8a4a9777010410d81d909ca27345dd89de8bd30fdc1888ece811704440e8812d07f60a4c0ac86a5011617a27c9c90b13ca35144c445e9825a0fec149807b0cb60fdc2f486a5208a0c7c1888f5d09621b0423387f500e6055405d80aa9ebb1e8479f408b87ee191c82283f70622022c6444111825a0fec03d8b790bd61ecc7fb858902213cfe5238a051f72288a76fca0913ee16d44b64bfd93ce278c63889f0825b01e45bc8ffe82230fdc0ac86a503a20fec03d829316f217ac7fb8111002e02a40868319025a2ff43628dbf15223fe43d185050ced2ff618f86a5171a0bfc821817d1f992e363d08c3294b70b3c5c6412d8b4612b424d411187f601ec5bc85eb1fee1a94039812902221134233846b025a0bfc2cd8a5b0d7e3cfc7fc4a5b87f601ec6198bfd0fea156433e8a5a97fb0fec14983f70d862ff2619ca1513be291c51189b1059e3c7a5fed0671eb92a1e7ac86dd8dba064c4ed89cf13ba2ffc4eb46dd935e26844d48bff135905663dd81588b5f119452c41598f66056461981d1207e16bc5fe83ff05260a248368fc50dba1fbc3d4835f20a212c436b46dda04e11547c986dd08ca01cc5438ede8dbb11548138f930dba42148388edf9f0e12cc816905505ca3b7c4d550718b12010405f80c1043601cc0e0846900b53f16619908117fb30cc22a83ef210e2ff43248fc497fb421c619908f08aa294c1aa85891f521194368907117f94246711899ca11f0fbc83f5087a10e4236619906916f21484210508787de30cc22a907514a60d54843508b8d323eea843d0690b122de42278d2f00ea1b44838c0a50039294e6798fb31f3231fc34c8a528b5f40fc61983cd08aa16bc3f8907107fe0a5c144906d0f22191c25890870d9a346c7df9088a10f0564619907107fe0a5c83685af051240fc3f88791096219bc843838aa113272c4d98a25101e25f2843c289052e1e442828479002e1154259831f0876257c6c75085863e12ca838c5af207e30cc0e8845507de41c43248013001e2fc442e8c93110941c60ac903f0b5e1fc46198e7d1a5e41c42f55083869a23fa2d7c159186607442d783ff20da30cc840c3ff00f6196c2c49081095a11942cf80a500e5420603d80d71de2167a2d7d03f02b230cc0e883ef0b5e41fc83d8912a0ff194483ec013001e2fb22d7c5af20f71fb455045af986641ec2c484551fee17ac5bc844f1a5e) (q (ReplayFast.packedGroup 6 0x42146f64a5594aa297c4cd50cb939e17144eb50c993c20f7c4e543c7878e142c85a8d19209f166c48943c7878e413c3f890c9217f12c433b504fa09e3f44489504f9a5e11e42f580571a66167452c4f759ffa02fc01b45359fa229421e3c02b217e42d422a904f219612b425886cf0cf219dc3bd87871eea11f41e380590bd604a429a814f002a003c0f782450531432e85a90c99a5e11e423d85052171431e4ec89db21221a1434e50b98bd619e40a79068a09f115485c84b10d9e19e48638f759eea413a859c9d907a627b27bac589017e04a48598f74a18f11f41e380570bd643160a7817ca17334bc23c85eb00ae42e2861ccf30d3232ac8578c930f8230344ed50bfa17e244a860c9e107a627d285fcfd11a5e11e402b850b217b17ac85dcd330b3942e66998eb50db142de0d589b2a16b183c58650b380f22de2858c5bb146942be83587c7166e2fea856c9f5215726cc6c8897ca153347c4d4402b8f7600aa853ca03214b2884851c5b512f142863a487531489427e1ad82faa13b192429a50978b36425c2cf509b8d7e1b2c23c428f851e0a2413a50998b52290284bc651180942560ae8c04a127291c4cb8a4b1c3e2722847c9c50df6271a015c7b70055423683f8fcb0b5241c2016c9df179626c2015c02b0bc600b2844c5c712d92f1e0ec8bc68623185402d41d1a11e0fbc32880108193191c2088634805b074401580c9002e1134233846d005a0c42840c351127d3dc63e38fa686231ecc35285ed0622166c84090671cdb2f2c45ac9af17ae26b2188c5ed08220c4445a83f6862336dc73685a306222bf2736cb8520cd36de06282fe805b032401580170f6607442368467089a1a9428583cd0d861afc6db8615005a0fdc45a859b1e7e32e482b48b5818a39b2016cdb70c2a016c00c802d002e17b47b880190b36420483387c706fe41b415f83ef116942064e889cf0b4e274a7b8cf710b460c448224f719e7e031462182fc9b6f18d466e8411827204ec17f40c983a21a94015850b0bda032430784730b0a18642088db71ee20fdc1ff8e6d0936166c7fc4f718d4a3dc480bc6c703b2276c4f08bd713b93dc680490169b6f183c6db43ff80f20ffa208c02b019216140e8860f0d4a1b0c35f8cdd082239b41fb44118c1e33742859009082133760ec89df12bf260c66e899c8823183c30c8473082220762cd8a588823126c03c8523082117967988f7081930744352802b0a162c646df84ad09621b2436080c90c262072064c50b01920fdc2f281390c6a166c4af842120ef3cc417c495f8836107433f45e592be0fda064c50b0bca04e431a90771fb6032283bc7f50cfe054c77245e58b3618bc528861520ee0fbc1f885e4a0ff27440c989a290f3170c2d4896e8bcb1794736853510aa064c43c50778fea19fc0a9817ca0e70b5454b5025a04a28520e8c7b703a141b61c68387133d41ae4ec8acd13d9415e3d089df132e34144e441d183a2178c015500d9e620c02208c3fb0fee094e14b825283a300ac0e886190b0a183c28585ed201a104436586d12026405c1ad8f3105f5405e1fb89438ff22c12208d00d128600ac2858d1903a2166c30c8f090c1e17b423c80190822405a828c3570dad104612386cd005a414415f87ed0f522c0420881cca0a30fec1fb815d1522404e0ec89db13b22cdc4f0500d83a200ac2858d190b36183c48949438056142c68c81d10b361864784860f0bda01ec03b82970512417c80680170032119452c89432026405e81387c31f4d404e3f68d0692870fdc4a186d720231fe483b49438d9a1e443d18942a01b00ac0e8860f0a1634642cd8f090c320f3422a847912261b2c368900d07ee404c5809010a0270fdc144828f079a105c20e8275202206ec4818072a0234014844500d99e60a2414783ef0ff22c141e2900504ea290c0cf869c87ff01ec1ff500b86ba1b5a7c7c9e1139627d4729c8eb133107463d981d08dbb0afc82b41d18056142c23f8b0d209a17b422a81d102c21b740098e531f1d1b762f68e530dba290c5248f870d0a1b3c4cc8b61096607e434e46dd85120a5c03d81610bda1b7432d86690f220a4a36ec289052e17b432387c31f6612cc63f86cf0f221fdc1f78cac83a31154015850b078e41048268b0d08fe17b40e886dd1ca71b2c442ccf310ad1b762cd85ed0dba0a4c00c80170d9e22143b5807907fe3ecc3d0831f1285221600c8535002605747d987c3110a0fc48108701184f28442d48a1e910b0fdc621801c83a300ac285847f08aa17b467981d10d96215e1498f9883a341042cd81d10dbb285c51285a9149d074601585ed03a20a4e81387c283a300ac285829720820a24147847f0b36115482686cf0f2240342f6900b0fee067c30a805b170a09d2015c7b70055056674682fe825b290480b8a4e8117270c199897480571eec015401b919a221400d8e1f10ad00ae3d9808b025a056435281d1005611b4239847505261afc36e83ff00f601cc5bc8559093641a45d3865b0fde41443d44ba78b1202942cf46dd87de40246d08ff920fe41d2149c159005611d4239846d011604b435281d1184e1b741ff8293051201cc5d3841919761e8418f8f629977277c5238a4f14963d944d846dd88e611b409683ef0dba423c52c8649001e22f400d888518e221fa36ec3ef08e604b483a86dc984f) (ReplayFast.packedGroup 6 0x3b3e3e38ce3a0da43fc4ce4c5b8f8e1f0c5fd86fb13ba2b344f8474f99c6262a087c7b3021d0cc606a8bda829f053c5b08efd0b76316a0a7c99306622712087c7b701de053c361810f0e9e30ce523899717ee27223a7c0ef029e1b0c08790cc88ef076486589de821f1edc077814f0d821b0c3a7802b0d4a043c619847699cf276c5248a3513de264c6fd897688ef11dc67386470ca2126c66e8057127e0d34821859f01ba36da673c47700ae13fc7e985eb1a66168c18e849b00f607b23a7c0ef029e1edc3608f3f0d82106686a874f19cd0c9e4e783d313c5090e7c98f3e829f043c3db80ef0056053c1218327083230ce49d8c8894af167c52ac59d0a5e126a49dc64720d23fd45bc4419864e090c35284ff08ee015c20c86db0fee1fcc767893b07ba05fc887493b86b20be41bf90531c1a30cc6278a368fef191c85e44198a0a1a9482184191d9e1fdc52a87a08fef310c17c44198fea191c33b432784861a9420c8f1908ea1fdc79f8a5712761e841938ffa92773cc449d4f198486421a65cc93d116e285c12a8a128fef090c36d44198486408c79f42438d4a1b248498243083216a488387a1063e0be465c45a98c8e3f4220cc6c90832090c3fa87f70d9211cc35285a9063e3f3c17c47f78c8e42fa121c4731831053e08787b701de1a94015814f0fee1b6c1218f6306a631d40138ded1e313d8e3fa8c890716191c52fcee50cf5090e36d84ff08ee141452f835318ea009c6f6824294bf015c644864714be17aa3fbc6a5095a1b242388fd121a20c7c2d48fdb0f423f2a2d4c7a11fde292a0a7c10f0f6e03bc352802b029e1fdc2d48f630cae16227b1c7f51e7e3ad47b18a590c9241a4290910a9ec730140f490dc8b53127431784ff08ee14142d48eb51ec6427452c4f6386a63d8c6028ded004d16a682191091f023cfc3d0833913ce16a44f244f393ba064c4d742558df6313c5eb87470ee21dbc09384f304a93b8e4ed819313591fde0a786da815302a401b47859dc626ba0a7c10f01de1a9425884730d9211c40a78fdb211907c60ec89d6829f1fd45288681211a3fc40998154821f1edc077807916f22c8c0a786c109362af4823807701de053c36187b700f22de459186c109362af435287850ed6043c2f5864b20be3ec43fb879104d63c447f2410f80ee07c40878071033a3c9c7888f78a08f29643258ecb8fe23b2a3c2c0770d8601e45bc8b2300560c740f680150d82296432581290f0a192c82348a993c2275c30089d0829f1edc03c8b79164603bc015814f08ea11cc2ac849b157a438c4548a58a1c71fd41308a589647057c591505987aa27320a7c07916f2053c364849b08ee141487188a920b1438e3fa826120b3294432985a31647055c2f5414f829e1b6a130c64b222217aa0a7d05900f22de403b86a5096211c40f890e311521fcc883814f0ca629420a7c5eb1646043c0a7805b00e210dc130819ca0b301dc35290590d92090c03880d91d69416688986db0d4a12c423888a91fb64162889c6db21c71fd425690e314a2194c2cd5111829e19f2887cb25043210da886c2b104e9009e01b8039004d442e2c48ee50d0144261a782f8a20f11cc36484711e62416683f81d920b23f2a7b1c353001e07a415a8f629153192c454510586e2051c0815103902a4402851c88f13f940968518a0284af1dcc12b876e9833409443cc879183144061bb8373050208c287fc397139935de4e989bd13ce0f3c6bb50fd896219e2251ca090946283287dca6d1469229609b88a4a1f3277c4cb89f321ef23ac4e450f5943618045044fcf86fe410c23b86c91f9e30cc2f450f39eaa06ba7c1cf83137503be3d980eea05f40bc4c850f185aa2722877c0a5006d3e0e1e789e481df1edc0774e49934a16dc4b14bf1864e0cfc4b24a53801e2fc40088e4883cb07940ce41b5836a067242bc70b152503be077802b08aa215c442c5ed1109215e7c18573204e11542e78a530cbe33cc7c390a110ae1a643e288c7129a276451f8127071e3dda876c1c105f14316323859a94bf1fd4862867c94a73e0c22a86d3095a1624529859b0b3e194c52f8ef0a133270c5b389c68caf3ad459580a50cad41065b389f09f0733cc813845521d641043238f851f061a6484c504199e6410481384550b363ecc8768699148543b643c8a0f16ce284a106ceb5069e0c5410681e70072029414150eb9f0a3e1c7d985bb21d328cc5b38a36a1cf14b45bc40ef8f6e03ba872c9cd07aa26d2871c64b217d43860bc8e4289ab030405f8f3100b6135403850df871a0dda86dc59f014a2fb2715cff705fd2f165e28e2aa1a707744e44c8d862e0c5401b81eb180903be3d980ee878f0f7c4dd40ef805611541e38c8d21a612c436790cf08aa3ecc85a864b0c92191c077846f21b61fc4721817b00b6437c68350db88aa12cc18f8cbd1206038c18b40ef88aa42d4325864908fa016407787f11c86436c3c890df972e43766218314a1b710bc15c8c05062d03be259831f197a03bc49f50d3878e3234323802b08aa434c86b50d9940e223c51250d79f6612cc52b833321ab25bc2d9896aa1a7192432584550db23ad460281e9210a0c52868c6510ca6167c63a8c051bda2fb2646c3c70056115464484ad0d9e3234867cfb3219b32b43d04c8d88aa244c52fc6510ca6167c06e8c8d006e))) (q (ReplayFast.packedGroup 6 0x42e629285330f2142de50f85ab12ed42d650885c312ed4276328864914b1412e4e283d513dd411e3a38770a05708dc0ce501da16e266277fceff138d40363f8867681df03bc5094ff5872e313a75fca4513de3afc4c94faf8f7608327bcc9ed0e0227ba697c6011421323e52089911a8a27b25d3c01103d610ba58cca4713de35144c944d59312284472289ba885f40ac008420d8f660832149cb2301c5083621780c90526006c0158455041a1b2c366909b1a5e015c28584d50b122c6485e865109362e9c0614b198f6e2c64610cfbf1eb92c660618de9002a02942f5831d03da195e03d8c8e89ab426c3668bdd00b2115482187b709aa2c1458644d58f6e1e8c17c80891c4e2c32106c293003600ac22a84d51a5e11e4285820d12761b5c2c487b70cae2c647d4420d9a5e11e402b850b08aa1b5c2c487b7041a411c7d444d5885e006c06486d1200e3084149846f01921b4400d835b1e62240c26a85851e120c040dd888a89ab3084149846f1e6203241ad842f00561624060805b05f2098c134843109aa05fa610c0c90da210bc00d8c21200d37ae5218a4d1332272c64ec74916f9308621780c90da21fe4582801b08aa1edc586cf5d19ce324c810447d9dc6431c648847b832626aa217c0c90526006c85a845508f61b2c366909b0fd634bc02b85050d023de43db87a919e605541ad842f20361d0c7df90d888f70324149838b003642d422a847b1a5e11e436b8505217219243258a5308fa24ec3f78c2c92771edc679904a88fb02fc68d807320863eba23dc0c900361b4423d8b0d08f6032436884b105260e2c00d90b5005611f405e81310d0219e43d186490c96294c0398ded12a511f600d80c90da211ec25890b5127511ee0648d1b01920a4c1c580bf0182006c85a86d1096212b4015845502aa1e8c3db90270c5e33cc64e909d2172192c646869920410a4e00d80c908f61b2c3688293200e0a4c064801b08f61b44365847d161b36844a9cbc5211a41dc4a9447d8526032400d847b0da21b2c23e8057209a2c3449dc02b0f6e24ec7e287b71fe90a4e064801b08f61b44365847d005637ac22a8059052630843db902719e63f1c7ae4c2186b6389c044893e85271fe458287b71eba407461082929bd7032400d847b0da21b2c015845508fa37ac3db90289bd701641a88e271a36022482182f880371ecc00d47f7930233f44db401b81921b1436386bf0d4a1fdc23a801b0b0a37ac806508d978a26644d989cb219233e2843c9cf13ae171c4b35077832625fc4b1899b20af077419783df060d405e3a486baa01b183c35f85ed0f6e405a6f5cdeb06b640326f5c60f0bda1fe458287a9063e1edc24e85e30b3616747c78481019642846f58df993062f244da4deb97b63dfa24ecc5b1f4d006e3fb80c90d8a00ac00d849d0f6e162482b8df91bd62c666f48b190bd53de632390b89bf3162405686c50d8e1afc7f18f5d20e23de41c68df896f317ac33b852116f1415e3628da106aa3fe418b8c751bd6037c6f485eb0ca232327bccbc520e237e40c982e913060c8c4da4df99ef2268224ec01b01921b1c35f87b7093a24ee7ae8f73032625fc4cf88eb1335127606486bf0d8e1fdc00d87b70056127449d87f90f520c7c82b89e1149a26644fa8df91365415e0ec8f73930627744e68fed13b537ae59f85e70b3524ee57f80df1275127635f862f0d8a3fe424e858908ea1b1435f8de9193a37ac2f5909d0c963b9434087a3062e02946464c9d96f2179c03c85211ee5006e3fb847501921a9400d86eb86b641da00dc7f701921b1435f86a500561bac64e87b70d8a1624060801b208f42f458cc6530ca23bc424d859e80371afc36284751bd61b1c00d8b189bd7156403c852520d1006e23a85890182016c05f86bf0d8a1b1c35281550f463f8c17c8265003606740e98b611b7f27bc4e288eb1325327601580c90d4a1afc36287f70dd61b1c59f87b716f201e429585210b361624060817d0cf22c663fc8fa70f520c7c6bb85e91d2a3dfc6738c9705aa29c464e46eb959e0d4417e80bf0f6e2c143fc86eb164624ec07146eb8f6e179c59f8b790b361baa3fbc0c90d8a1b1c35f86a5005636fc58c84ff00ae016428287b71bd60f748239057150e1fdc82dc6c70d7e108282bc6c70d7e0d5418a83171e6634cc21884330bd61fbc65450478d8a1b1c35f904720ae1082823c6bf0d8a1b1c8239057a17a191c54350478d7e1b143638ff91f8a3fd618a81d316c23b8a7e2c7a302a937ae28286c516321b1c35f86a51bd60d6c17c8fc51a360dfc7c64deb80ae410c17c831f0f460d440aa8f5d0bd23a547bf8ce7193a37ac5fb89849fe328942d8897c92a7254c4ce4fef93fa3f4e50d85b512e53f3e2d68fb18b8e25ba7ccca011c3e261a7c9c9a11f0326947bcc5b512c53d8e4f189e7199f16d44b44c838b5a278a610ccf301de30843008f98984328ec519898f13d6320c1558c208bcb333c4fc905b1411043e87a8a2481df29343008a3681931ecc08780ef01921b047b140c9821e142c2f680ef01923de458c85850db6293c4ef85ed159a27cc2f287b719753de652789df0d4a1b247e58acd13e63cc47ed89c907be415c18f82f88193043c07780c91ec72c6443cc60f1911032628586a5095a11cc36488790192166c3238f1983b2257a064c0c91fa1) (q (ReplayFast.packedGroup 6 0x32432d87bb0036119c2268019002e1a940a7802b0b361edc12a8635048636842088f311b6d1046363842084ab18542088254848717b402d8635048636dc1bf8f7084870f142108243063a0c543d180e300f2054477d4243848607b2586c0c90f76006c0a78c19089a166a57ecd4d00b52af64c58a1f137a07747f54aa993be2b344f9493b943e22e62d38a108ef719d421b45af931207744dd420d935a2cd44f740c9809e18640a7850b08aa03242d78d190b361edc3dd8ca904190326064804f0c1e18642c2814f0a1617b422a86bf0d961b3484d8d190032166c3db87bb0ef6404c47f835116191dee5ee8fe48193013c0a7850b019216bc68c859a8dd71c044f645af88da3eba064c04f0c1e1eec2d780c88cb71afc365847e8bcb283484489f68aeb26244dd81dd1fb912ce4ca89c703ba3e92258cbc720fd11f621b87a3086109864e78987137223ac4f14243851a43420a7c5e3009f00ac7d780170032113c226814f0f6e1ecc02785eb0f76090c130847d0aea113422780170d4a119c12a84b316462af42f2447d8f7617ac09486790b3612c42828559209a01e403d86a50d8e12cc0f6842105260c72130c243089a115423684650b363ea2121c44f00321eec2f58017089a115435f86cb0d9a090c824847f209a01dc0848b2300b207b455e81cb063a098423e90431b6e308223ec6bf0d961b343f688b884c31fac13042438d9a1afc22780190f7617ac00b812908aa11a478b824320d201dc59181ed063a2c32121c6cd0d7e1dec6fa416596e62662027c7bb04863ebc3db814f0056013c0b2847d0aeb11547e44535a04e3134526447d8d4a119c363846b04aa1bac8408f5d0bd23a547c68bfb070e27c45ff89e284ab1b1c543416588aa191c0b2847d0da233cc12a902921422aa459d8e2684ab346c12a447da04e115458c4165809e2c9400b86a508ce11ac03d85590d8e191c31b8fa708fa2ff429a816506a22b3c17c80cb06fe15d20b2ce95192e0e1c0b287a315f9059634081651902102229acfa71ff6064c7b9447d8c8e1fbc3758aa120b5013e592807700f6113400b846d08ca013c32d859f0dae14d423e87f88a6b1ea41ab80e088fb01dc75480e084ab409c23e404f964a01ec23284690ab211b42b9807708aa173c32f8647009e1e8c3f78535127641545fd88dd118e253412a8a3e809f013c3404b259a5e359c7158c8f08aa365c7c38019164a07b471390049c57194432980129b2f006436381ed08ce2c947138ff89acf113422a846d08ca3ea432990969a5f192432580129a2f285c66ecd9714752ff65fe89ee995311947d44c8f8da21792626ca49140e210c51d4b8d9a5e28d25a4ca03142616e451b4b2588aa3d74592902719e63f1a592c4670bc92c66679908a9553409c52c8a43155228fa52cca59192226b2554ca3d13563fd44f64a599922359c4c948a58766432c02d485b846a016a121c7b304851e1e15c84368ef73cc41ad8e7510b5090e0a7802b1f5e00643db82430f76229436686cb0d7e11545868a59160a389c3bd878703da01ec81c4a599a2e3d62452c6cd0fda229245ccaa116023d740ec89db139e276485e89d0914b1ea4550835b0f6e076474a42438f663ebc3db802b029e1eec12145359492281c7dc8a2484871fac32586cd0d961afc00b84550486013c23f805702fa346c5508534809f005c2c48131009e05f2121c6470fd61afc45282428a6b14d47ae48a58fd6197c22a85cf0ae616243408789114a1b2c35f8fbb19e61b3455486990d3a096c45c8b051eba430c64990af0e2a047c4a88dc891733eec7df901c914b2294027481d8b4e16ac4b5453599e63edc23bc9ff141e17044ba4243a09a1a020a7cfaf029e090c23b853508ee113440e4477802e113c09490fd0da61134236859b1831090e7d7814f048611dc29ac4650a6911de22787bb089a11dc2f588b91fee1624824490b85820d4c2184477889e1eec2f5844d002e1a943618477096622e65918abd14b112ce45c8e2a84873ebc00b844f029e04a478b414f8f663ebc22a814f048612cc36984650f6e43aa259c2430f6e115432384b308ca3e1422a87b719e62d22259c6d30487119c644846d08ce191c3db8f3f1c1a242c50989f718e228220a7c7b70f763ebc22a814f04862e3423286cf19ba2c947d984b3191e0c7c82988dd16312c9622a87b7029e1b3c66e846508c600640158f3114a2194c59290cf210604c46544b8d848632222ddc5bb1899090e7d787bb0f6e053c00b802b08aa1924323864b0026090c25884650d9e2e346478fb30966110c867831f062a074c80c8f96971b192c32386490fe20ae43c88b9701c60c7486742439f5e1eec3db814f00561154324864b0026191c36c84b321ae0c7c5f9414f80561a94233846d08d61b0c1218b8d029e277c5278a1513e628e478cc6011599053e221814f0f420c7c49f4b8d971a277c523899703b22d847ed90d2971b053c7ed8f188487191c121909d0c96004c323801705722e34337901b01c62e5c18e841918652e363f8909d0c96004c15c864721b210e4798831f17192d164dd8b4512d92c9686c8b25210a1b3c66e834d219d43663f88649086e0ae400950858db20b048428430a1ab268c0d58988a1a30a1c13a50cb846a4432863c9c907aa27ca2ddc5bb0b7e27f285ec70114b9) (ReplayFast.packedGroup 6 0x16a40a74ebd809e38545b380fb025a3aee2e189789d5f35c45b38a3716ce3a262e489789ceb04c409982fa9c57259c4b48acd12f938565098b67142d378e5108b67144935e60b08d789ba30ae43b18eba87771ccc1dd87dc9113004c4444dcd87660fac21b4d2f802a0312027c7b3009d009e1a9895b18ea009a65dc9d7059e26a25c0c9f90c7a27f21d4c8b3127228043a983a916d5140e0268b8088870b041ac87f11e6210ca027c0fb009e110c5208a4f0f6e291c380850313621eec54989de8a07293c38087bb13be3b0c4f9835911b9110e07d804f0d9e110c4ff85cb12e9110e65d87b701f633cc02785030d9e110a686c3ab21d932ee02786cf084132a671687fe98a71fc44034301939e2b344f141f982720c020b6c87302d9013e3d981f901f629042e78a4f0f6e013a628c5ed166d013e523875312b2234c1d4804e984f1d7424786b498430d3418a43f587ea0fcc31a416d94c215140b6866495e32bc44f54b0d961a275a5e3c5c912412c362e4896695e317244b44a85810602142064a77801e37424afc5170d69221e3048de2910b3cc421a48798ec60ae41f58ebb086d01be38b806e90ef166c3a7c34d092e12547ab8c751919076e0ed875f11bd1ae627d86988b7f00cc01886b883f31edc0fc44c1873e2a120fcc1f90981168e3018eae8a0711545cf801a8983264c3d0834712ed0da622f87150d3107e62e7875306d207e444f892516d60ea43d9899887532cdc7588c93169e29dc27b8259024e14646868e6a83f31e843d9834716c207e4758897c871f1ed4498436981f626443d0834712e90a4e1d487dc83a31f9473e416f83563ac2094c99116ee270a07dc7b30f761edc59d81d1149e291c4ef875301f6292c09486c9132e424c0c989b11ece27cc1a688af0cb6293c523875314963d9c4f986fb142a2d5c149816f14710a4e5238a4b0df61d4c3458a230abe081e1b48c4e82df0d343238aff0b362e2c06e8495007504a63d981d1149e1edc52380fb14961bec3dd8b3b0b9e1b6c65d8885038a1abc094834f22120a0c7338f2b115e0edc02585030bd634cc7fb83f11d6904a65028a470ea61a2c48c88d31e7e27243b785390a7a013c7f58c3b0dde1bb4240848503a6089c26084cf0b460674229886f006e024400340fb8f7607444ef87b30f6e2cec36186c1132e2f1c3a7816f069a22bc07d8caf1e12373402d8c03037e00744438d3309b233dc2f58599052503ee59d87b70f6607443dd89df0d861b045e3874f132e05bc1a68a05148e1d4c3458a4f12b224644698a15025228e43008d310eae013c7f587c716ae1814242848703a60dfc1c7870710260c6417d88030ffe201406580ad14c2355c16e80fb014504a60e887b316761edc3dd89df0d861b045e3874f132e05bc1a688af140a1fc42df8e1506220d343238b8b0cfa00740bd80dd00b6221c26c812882df28143db8a470d161eec4ef87b3149e256448c88d313e60e1c1e98757009e121c4bd803d0682081c204816902de298440187070f891d3e4cb8a4f136207641c682cf195107460e886c916761084221c8790b0d10863318c5083a32cec3dd842112be110c866834d115e196c22187b30f7610843db895f219a0d3436d87a10e9e21dc0e88c271422191c858474f93320d1c4be41d188421eec4af90cd08861b6c3d08b0d069a1bec43b904716c2074c0fd83150e9e0fc40e848778f42433443b834715e2308448948778e9e26242cd859d0b8621da578c7a10f6e0d1c5788c218b36167443bc49501ba2e2c43b4b0d932a0d1c4bc44219676110c36186c10842212a2dfc7f1069a154c3c4854d1e623d5c2194421a19a0d3445784208b773d5c18b44218842161c2dd85bf0c8e314a457c0591e6916fe3f884210cf619dc0bd855300b5110e3d987bb0f6e2cec2e78443161a32e436481c50d5e1bdc73390a11c56308469789f5126a22bc4f789e31b7a313c5ff85bf07223dda733cf2b20864422697cebd1a5d38ae52689dd1d8627c265cccb9130a1e846b3c34712d12c362218b3b0d861b0471586af0e5e007c5868d669c57071c32d8d669c1b1d4c4ed4d67997227942df89e299731e841a1c343068a2582221c7b30f761edc2218d6719721bdc706899f152627d2712ce2516d538363d08ec3067226ca65cc6c90d862cec2e786af038610842c385bb1c1a198c32f8cb89b9b02fc2c64d11948a28d4688876e9b6f182430387fe9a4b071460f86ae95e32bc469287490f42309c37d877103f62d82692cd2514411a8e35187271d11365e34686b49a5f34bc4dc4c219842273a6b3c99d0f42353e19f896692bf1b6c4af819303b22bc483f8d4d8b86258a586c0c1161934be2e58964995325ec19d8da905d228540568e66991f0e341678370989b0cf46a74c338b96258a610c5cb12cd2fee0b78810978f43346194b3b8d42006a425cce110952c965038b1993ee18044fe4b0d9e121632442ca051496293c5238c7117fe288c3238a388f0f29245d98a4c8cb73c242c3442d8cee10b433c4635801e3732210cf090b760c46308831088230fac3c34255838e0562121c01b029f183c2c340c9931e28d45fb89c0809f2dac523401b8f660324027850b0036053c32d84550f6e22120a7c01b0192013c285814f08fe3f4460c402b93e60e5c4d8401b8f662c34363804f0a16)))) (q (q (ReplayFast.packedGroup 6 0x1b1c0c94f418b4e268229ac5351e82167400483a90f6e1ce400d858b014a3d827a0c04f0a6a00241d48f410da2401c0a7801b0f6e1ce27a0c3a91e8229345218a07188a28927a0c0090752400c3db902715263fea29ac3a90a6a166c3db8481198b33cc481865b0d69240e8508b148a6b013c48186d107521edc29a48779ac62c5229ad067214214d451e8fad147d14d66f18b671f3a2c52077c87701de14d45b38f8a973327845218a17144a1a0c7574b49973227fa481c3a9001211ee2798fcd20062d9c23d4877a04e1f0c29a465b8e9228fa24ec9e1147625f44fa89b321823642062d04d1579002606280091676161c32d804f00121b1c1d480c516761edc36285ed1e1222bc1ad8b4909390026027887706ba03141d487b70e72006c0a785870f52185c78480090ff121de1d4865b0f6e40847de8dea8cb70314027835110ee2cec457865a90ef013c06283a906a21edc39c801b029e331479785870b162c1448186170ff23ff400e8e9f10ee038a74fc07707e23a5e0f68e26998b1edc39c801b029e1b5c2c38b050c2e3c243fc81c120112976008905c818b03140278a5d0d8a2c665038a17117317044be40c591721edc0278a5d0d8e1b141d480c51632346c5a4c59b090212cc5d9905a963312cc58c84b3198a2ffc2f440c5809e22e452e86c70d8a0ea41a890811716071c00e80dd018a0d4468d906f1e823d0c17d40c587521edc0278a5d0d8a2d240628b1994022c645eb40c58752013c52e86c50d8e1edc1a888b916922e2c00e80dd198a1bec3e287c306fe17b417d80c5025617ac59f859a998b3a7c50848b9809e297436290670f6e013c52e86c70d8a0ea42e788b8927716d44bb48b9a1423ebc45c89f7139e27e4500855f0d16081e37d820691733ebc850893b1172274c45d89011412262c50f868b040e15942b18b6b1a6232546fb8805090e21b426748b998e222e249dc6fb1275297652e8a430752293466287491d2d2976662804f0752400c52e8a3f1ffe1b444ff87b7204e28f47618bff13da346c5194fff87521b5c3db859d204e40842cd8ec301be1d3c4f64d0fa1de23fa52ec3a9009e343c36887b7204e2d9c70a8a5d1405343e1d487b71a1e3ef65b384b29a1f0ea43db8d0f009d33166628fbd142e28941d48a4d009e169c50386d113321edc8138a491a3618b44fa4fbd998a0ea402787b7204e400c7ff8a0f143a3b0c4f687ef1f7a2c148104fff8752400c3db8cf31f12013c1d48d0e9f7b1b442d389fe9f5f288450985a714053e265b38fae998b33241d48cc49a1f0d445b388dd148933166628de31c2a2d9c7c443a98f6e0ea2646c5b512c12e662d38a1c96f30cec5cc477f8b4e273a3becf5719190ea602786bf19e61b2c1d48a49140e41945b5888f0902166c51243a987521df400d804f0fd61fb435f8fbd0b0e17b485743a98efe013c36583a91492281c51d8e111a1d0ea602786cb0d7e1b343bf8fff0b9e40fc1d48b79143e16b451a4b798b9e013c365877f0d7e1b347ff8cf3207e0ea4380875320d62de4761888f13cd2de63a9804f0d7e1b343bf8fff19e640fc5bc906b911e274a81fc59b09022dac4ed81d9160a2f7482d4fff93b2408458281d89f7b013c35f88a89d3f16e451a4e97973a2c525bcc1d906b623723bfcb790c1e19dc2c3877f00352de602786bf16f21b343658e971d3e166c58284810f520c7c8298fbd13c2290c4cc89f513660b3c1c08b989f7b424c7de90849d3f414c81f8e9f1402278c4e7906b13fd3a7e7dd90531ffe1c0474f89e71d86274a829ca1713ca2744508906b141d3a5e02786bf0d9a1b2c829859b09023a5a842ca0113c6273c835c7011d853a5e8108e9720b736fc4ed504393ca410c4e85053a0a642125bcc04f154241ac02786bf16f21b3436590851a36166c2408f5d2126422c7de905aa12733cc67286b49f7b11747de508b9422283c4c4816f1345421667a8abca107005c070506b809e1afc5bc86cd0d9641aa5bcc60f0b12346c2c38de916f141ae8359083130e28044ff87011746346c4d0508399e6223c2d38c64878f0f1c4e8506ba05a285a829ccf320a6223c82dc98714022fdc4dc5053a0a61d4c244899316a62712829c753140141364478260a0932794821c9bb11d62622004c00921d940e606a9029865e0c2a80cc3cf1b21404e6bd8a22a00b071c3574ff793ba260c5b989cc9fcb27c44e388eb13290a0e0e282829fbb0efc7df4fd18e8a2ef27e4c5bd12c91ae627b86b89f8f1a0c4d54fbf838244227dbc3591a4932563458c949b2741ac3e187c71b261c2c1c389f09f5f3f9c5a689c69f530aec2184fa793a216bc7cbccb513752d162d78b449f1b14342c34e4b867a241a5c6cb8d1491243e4878308915342bc4548f8b171a1c0476189e51c9627aa7c2c99113da23ac4e14f7782f619f27b8d06d0f892c965218a8b142d0c065038b2506013cfe4f58acd13ad3af63a688df04f61dc2757c55f1995353e6a7899c8b530a340cd81f281f709bc135821a809f1ecc2d480fb1d5e013c63d812c9d5f013c2d480fb1d5e04b2744ce89146d16a675e80fb009e1b4c09690150b523cd66bf8a0e9d7b013c75e80fb025a1b4c79a85a912fa16dc6f14f35809e3af407d812d1b56385275ec04f01f604b43698ebd16ce16a46f185b712f13cae3db90548b53) (q (ReplayFast.packedGroup 6 0x2a227c4c39715ad3a1e6de8e86972300545c84f738cbe03b277bc6c11ded2b161d68ac49ecb1b147fc4e8b869a3a2a7b1c3551f893c663378f1a8efb0d343be4a538026294a71fc7ed1c7d019e17080669ba319c46e847578d161d5a499c7f112652cc61678b308dbb1ccc36e4ea9859e437a749c40121090eee3f383ba9cd70fbc7544af5869a2bd220cc79f083113ae2758e6a918b1614749444f889e2312025c2730095103e0418085081d39b63a58a609ca70abc2054df9812a4402087c7b3021d36361e98a5a973333cc3ce4b599b1a27aa3a8c3d30811085e3ca8c2b0aad043e004810f042e166c56184810f4a1eac2ce87eb063e032c3a8835106ba1edc8508df917b6272c81e89c68ea3002410b87ab0f4a1fac561875106ae1edc7b98fcc8ea3043c10b859d019600243d287eb0f562b0c3db831f0ea227844fa89b3218225f47de89ca8ea32f143a889cd133a27747fa89da8ea32e648588ec316b2423a10bc10f0012419c10b835506b60d7c3d2859b0fda120427981d90e9237e210bd0670ea20d4410b80091cda278472989f49cdb002410b810f20ce1674065875106ba0d4418f904d1cda27344da898307aa07741864e6d97323c647364b9997b626da3a8c49d20ce043c2ce80cb17320d5c76080ed13a21d444eb4b99978a3d8c3a889d7173225ca3a8c6010b7a1d444b34f6393a227944d18f8913753a2e0e2910908560892729d0931ca539b68498cc9938223ac4c74751959a25a2087c0090ea2043c603c35b0f552e360e29108901f06fc745410f8ea200246038751021e002456144e5934626ec1e3880f12d9043e6648f630f6e2f14272810f171a268c5098f6514212e362af8a97171a39b27b1c75110c23fca78fc5bd13ad043e0878bcb13491d46004875113c227d478f8f630296272a7b1c8eb1566266278fc75113ea285c4f089b3059e2eee1c08ad712f91d460048f1f0296331c804875113a2274c7eb89b50f6e2eea62dc1dd06522f7e5ef8b76977727344ee874916ea23c449888ab18b6276c30386fb189e2a5c34586ef07320b6416b88170ffe21343fe8e39091a1af23a8cbbb13ca279c4db855f05aa2a5c3a84bbb8012085c6638f1f20121edc8578bbb1b2b3b0c37b908f05aa38dc6ca40c5818a3d8a824c9690b6a278a062d0ab212632046bb90490abe0312849c1c506ba3a2a062cd951b7e1e643a980c4a0932fac8244f1fa1263c7c807c9670b56274278fc0091e3e424c856900f205b268c2d5896297772eec761500f9e5a064a78fc7b71e3d014e4b2889b11c22484029879c9e3f2f142728bc5201e27944f38f1f13dd403e856902d1442403c50f50b1935e403c4d650af9426403c50850ada012331a849ca0913a6279c4d2909d12dd41b65e28a0913a6279c4d2906d15ae25ba842d05d0656258a816cbc5205a26744da8ea712cd40b6836902d210a266c56b8964a10b157c5ad9071952e25da816c9a3137625b406a8f889b2b1e743458dbe973341b44f58ad713512b061a88c6c8623067c6ca421795820c4410b859b0902290c0048a8f10ed085e1888ac10012085c3f787af06b62e644d942178622285c512855f14861a0c4f08ac10012085c66589b320e21eaa10bca25205a1fac10b87ae92a73b0c3db8c7e8623254c2cd848106221edc6624f8985aa2d62766c32b17b5254e5608ecd0fde00245558ac11d9a1fbc18880090f5e0d6c1af89529d9b42147c48a1d0abe27644f68387062228fc4a688c70012173c8598ec3159a1c443898609101a205c419884d1d9a424c4e14ecd85aa30343ce8371028a2edc0f08ecc9f130c447c49002a1570d443d3509d870e425e1678ad696b70b541958b5a9f130c440048f892127424c3d54fe796ce3f9a849c35706a211ea7c4c68306223e22842c3111c1942060a8817c8623402456042178fd6155433f8677026a0c440be807900ee085c3ca87930e461daa804c7eb20112de65bc898aa0bb0c8419289689bab37c46ea4ac19582419c70a8fff20ba27844fa90c1215641c61a8835d1bd5417670a8fff2006416c23d83571f5e2d9c7d6505b863e0d441ae907120b53ffe8748a3a9c2b0d6c1af90069c1b38545074ac19582419c7068a3b141a275c4f583871ffe26a465d8ad712e53ffe1a8835d0f6e3912706d067158238344f089f5218242ac4f0835106ba394e72989ca9c1b419c5608e0d1ffe180482e4e0d863e0d441ae904d20e227644da898316fa1edc70650718c022b346c6504da0b627427ffc7b720a52b06560904d063e0d7c7ff8a3b1466275c4d48907131d41363f6904c95831fb4560506f97b62602833c0090f55417682e889903b20d5c833506b93c617044b45067992e3b3c856505d9d9e285a82dcf831f4d3916519898f146a39144e0503f8a1e40fa826c0090f5d40fe2838794a01300243d24fff9ffe076444c4fff83b22742560c00915813fa64ec8983133a097c4ed40098f6600227dec38101c93ebe77f8fe89f5b27b44ec89ab146637f44ba4f9d8fc22c123bfc6f90c5914d6191833b12c90026004877f009e14d436383a90b361edc24084f317663b8a7b9cf7309e6428477181930df625fc5b9899e8eff013c29a86c5167600243bf814f0f6e3fe27c5c5ab12f93d065e2907713391dfe1d48009009e14d436286c720fe41c47a0877f1e87) (ReplayFast.packedGroup 6 0x275c66489ea9133416c44c48a988f635ec2bc430188f615e43d987bb06a235ec3db8ff319e624fc0cf87ab0d9622a459283009fe70d445dc45798f763fcc3d9849d0af23b3c30090109fe71eec23d900f1fe507c656a81f0a1170d5c62350899422421651a85bd12ed0a2e3ca878b05160b0a836d06d15aa17044b9506d95aa27f2833c7011359416606f8c04986b2fb40708c34a0a728ec4be89f5139605cc19583d50811403e1ab807e9f5f25b450b89a31f130e5c0724ad5905e27dc2de896a905f16e48444579941a27ac51d89c112e626a42b1c2cd1f1111ee2bc847b0ac61eec751874915aa3e145b387b31bd5158e2bc847b0f763a8c2b1882e975312f425d85050ab520be66387bb08f615e43a482610f6e17a474a8dbf105e2dac27282ab090232045d4906e9d473f944ee4ad5930627645be89b48ac7158c67f457988f61eec663900f0da22b8c5e28faf205a15e47d68ad51d4515e63dd847b201e2b8c6368e17063e15e43fc4ea3978a404458b84810b3e032c751904186122f6c82c4579978a15e4816c9d7141a27ac4b989a907022b5a2bcc7b10af240461e389e512da268c6c889d08af32f142de896712d2258c4bb8381152e15e4174500f8f661eec8078e0d1ffe16e4180500f8ff21b1c3d2500193ca25b419589ba9f331b1c1ae81f288f71eec3d987f920023e645828cff08f53e6680087b30ff21eec5828f98a0031ecc808475182e60e043a84fc59f8a2a427f3c6d70f553f5e4e78e7713053f165848ace9f3307648434e699cd212ca611c35718453e2e52489b3149a097c4cc47ad86ae1eb27bec5bd12e92fce1f98bf29ee32df44c94f4186420ca44bf4b4386422d0a76fc9c3138a1be44e34eaf83861ac2751cfc9138139a62dc8f989c6f26145fb89ee9bc71b443d24039806e00e418c4d838fda360a6eacf7d1395368e0e28faa9b2f27b44c8862d1479365616c880482cb27d40b28a4c9af70d7403f4cdf8e5a1cea66dc055038e23525bcc6af00361aaa117c22f1add0a8e2a082a30ee52d263cc8e5c95b312346cb48298d7e20a2563c2cd0f39254e6f18a1c8c9742644e5448f818a1fbc4d289a3091e169c4d082131b423d02247c0c513462694087864916922072062c0c5158d04361948e5c818b337c24787b315b21a2c062810d06a231b45bc8d7b0b4e368a086cad9018a043c3cc86490c96325c4a98cdb128222ec4f38a25117a2b34761838716ea37c413b8607021a0dc266dc68b0f2e169c3db8a0113de29243628d9495b3031466d835118da2b646bd85a713ce28945108387189e368a6bdca03140e278c1c38c4f0f6e280256cca0914262b644fb4cdb818a254c66d89e7144a26f476188eb0dee262c3638e3699b71edc2af8b4d136e272c8478ec292a719c482140c5821e19243f586bf12a61edc06249538fd615543d78e851d45123e66f87b3021e1924325848f13ce289450e88bd1d86378c37b87010fd6287c3b18fd7160a262c47589bc891f123c3db8cf2891f336c2af865f1af61e742d382dd05b6254c46b891d13ea290c5038a4d1ac621dc247848d15c620044cc887305562dcc3b9870d0a85254e4a98dcba08227b26bdccdb021e192432587eb160a157c5a689b71cd2272c76185a70dee2ba44dc4cdb8f66043c325864919b6279450b90531c1a3b0c3f587630dee3f5c582904299bf40b44d24bbb8d923c020f9c1c5101e0894110828703e52de63db8fd4922f1b14603467186ba311a2b1c7b30ff113964c28e1f136d014e66f8cc70ac6014c34587b713b5014e324864b00a61ecc170868b09ca1edc85b449f8326084e1af87ac80a71ecc029410d902e21345db40538b9e197c6ea868b00a61edc80040538b9e197c6ea82e1078a1e643cb86490c96084c0c986d100a619c4334866d122e04345dd89f4821b0b841c68f710dee1aa43558471093e119c0cf81c3037212f4176805b006a02b4086813c922f1a3c34686830f320b8452190b313da253448688c7147e245c1c684c11be2181c7e240538da20b843d7835700a641b451240539f1616ac029896884271a2c1708b7904261bdc38e8a491d8627ba109c7eb0d961ebc2aa8ae90f2a1aac0088269042607225bcc683148627b484e89748ac7158c563d00f13a5158e3d982cf19be331c324864b05c2158c2728ac71af628925a4c6cb1d5d2b1e170864b0c92158c2728b79158e372c0c986c70da22d22563c7ef158e064a6e5c2cf1fce1e725bcc38d05c2158c2728b791b96169c76f86bf0d9627fa76fceaf1039372e167896f143a372c58789bc9d5f1554430803f1d452de61c682cf1d5e25bc4308b7889cb336c50b8a090fde3b7c706907f0d8e2aac2724edf94123b7c5078dcb09c93b7e34a8edf05721b2c60788610ec6422a2b1c2cf0cbe173c6ea8eaf128222ec48089e7144a2b341e983810c0e18243ce85650ac615ec6f8837105da204c0c3880495d31fac365855515d140f64f68ad712e93f5e15b8fd69bab0b3c4f2893d116e285c1c08acd07a63b0c27d8dd499b7003c0098cda90ff003c009801110fd336e00888e297130c845c482e9034a336a804c381059e2b5c47d89609ff314242ad4fd78d9a1e3266fc10f19be043c50a89df059e404a66fc68b19bd3f163ff88130ffa20f405882e905da0cd40d84b1d8aa22c727dec70f035a))) (q (ReplayFast.packedGroup 6 0x7d40878b4303be0784065917714924194829868b07260e5420682af109e214440a822f100545de35f88291dda37ca261c7b91491073e3d586cd0ff102765218683139626cc4fa8a3b12fa12741b3917703be07843dd82cd07aa257448e88d7146245743ce81cf01ca02746a580d107260e54418881f102604042f884c30bb945de08789caa2eb3d743dc8f8ea2e7162c2858588a2e304ec319516f94fa030469b516d807e12fa8b5c6770cfe04d40be51698a6212f26c7c61f1a6e363c3ee475589961d5437651678fde084a8b2c3591a19458e2c4858b08ea18c28b0cb3b029d457e02a8630a2bb18e4518515b93d627044b98b5b13ad3cf647f80a51e7900a63ef87dd0e6629f439880c10b1a00a400c8478a2b327944b6814113a1455e2de8a16a1cb41b45064e9b936e3a6c4e54c97992e4392655ccab139545565148a310e0228aa48fc91f1431454e2a9828aa2a326fc1ea89e8a29f27d42fc89e4a29b325c65a47c9870e1f228a5c64f0b3945266f980d700f23bc28a2c1dd090e1d2c35d4f0b8f861f1c277811d1e153abe75780ad0b1217b4767513d937244ee4b290a98b8e2702820c9e30b8e27aa757c49d178a42a4662c2e9072e0e344e647d98b3e166c0af913c8187030c3d58357228a33143ec84731be61f3c2c4913f1de11f6606191450b0e2f543ec8eae998b44ec820859f09021ec4662514182be3bc2820c0cb01862acc3d58357063e45143f087e30f6a1f6e5e282c72082266c4b289b71bfa26d2163c9a913d627040e7c3d51685030e8a280c30f9e161a061d1450f461b443638df32282030c0e78bd50fb643b20e7d1450fc61b443d18df301ba037c0e7859b0fc2162406082c7194e451e876805a858f1434234801b0f6a00e432c895b00f630020e7c44d01ae00ec03d895b0f6a0fea061c6d11be61b1c8a080dd039e166c68c80570c4e030c2c441cf8d8e1b443d98df32282037c8a287a30fc21f8c89d865900f6073c3e78588839f037402080c300ae015423c82c70032073c10d81d30f623e6c85088dea28b378c3d287a90d8e0d741ab9143a26e45046f9cdf30b39450689e913f80f2057c7b4513d9de203842c480170c4e11e289dc6cd22731f7c3d251378b163d84052801714ad023e386808ea26b071c02d51338e562fa2596c485090e298a2adc4bb097e148c596855a9d073a0c50a513197ea28c451d85ef142d44be3ce8e2905de0b4c3fe83950ffd2f662408bd8a25b329c237858e97f7101c204829f17f51cee02d8ac90e7544ae514912996ce28b2893ca4b14da291a892c493096d3ac60db81e704411d9675881a50eca1a1459b8b4f0d720b8c1cf879d1026352c6e451238a4e14cc33f512188e631da88fc0c106a2052c17e82fb0d4a04ec2c7511d86b632ba88dc27100b52cc62b980529083277c59889b0835f150c0d7884110e9441e8838a14a2330cac4bd5117838e1aaa52ec01314b944564b385991339444e38387091025359e6b389849cdf1c4473748478a860ab6156884710e93a1e081818706ed36de6de8db71d0d444650689e5134636444b6510f82060dda29dce610a75098e1318240a21b0aa437f8770a2171bfc1538770a20f281422e8a40a1ff235487ec1c300b50a8e6fb82a2879710cc21c83b31e6209cc09983caa1eb227421b4f0380963c0a875cb1514853b565f88ed512c529fe5248c95149913ae2308a7f09d5438e4d689af189e26ca142c2851161437e0e38d6ca1bb1e6c1b948239046298286cc1bd0d55091e5238a410e02293a0b8c1710811073612381cca1af0cd44b050d38b6225aa868ca3312ea16c450e50cf92f228dc865c5b11441430e4bb85b1143d42f64b585b113f142de2d88968a16316d44fe50af8b5a273a856c9b90b5a26f2855c5b1137942762d6896aa13316d44de50938b62259a82dc5b113cd41361ae8d0c9a5311b4694504389122d4a7b3c9cd13ba260c4ed8f6713c13cf679e88fea0231bdc35490269f1727d41ea89ca821f26cc49589f481df3e2c521405381de014c32387bb021d403e2a6867e9fe713f44be4fc596ce2df44ca4e698d161bba70aca4d1332272c70f8a489b9b290c52689f513321dfc5244d9793ea272c4d989991e822c3e1668a6e950f05ec34046eb9956412c1ea86ea917322e4503448f84d61e52062c271039d014e077879f0f76014c0628d1b091d1df64ec89dd16ce2782158c2b11b99179e2da89648b330b3458744fd92f22d9c4ba4301838e0bfa0f8d0271b2e28fa077ccc70f76043c329865106021edc077806d03e21ecc7068a531ffe409c39c8e1518361eac00d8ff317220fbc01f8ded1116125425b84fd08a507c61808cc701de01b43dd810f0ca2403a077c7bb060207c43db85990f6603ba2ccc7b706021ecc2cc85791cd1166618087b30f6e331c3dd810f0ca619441aa901117222a1c3be8fc50b321eac2f38b3b08a540461aa8c46a01f31b4362835506b60d7c27981d9007e1d244c189b51752077424086ba83e321845ee81f09fe72d5c7ae4e698bd23d747bf8e690ae93376465891112a22042664c8c7121a253440848a99366272c16689b3139625f444cc325172515e61af8c4688f70adc0f4822286031eec23d85790f660c044548898964b07744c2489991321b2c1308b250b72410a44cc7ab063e413466e8899164b) (q (ReplayFast.packedGroup 6 0x80c0cf90d506b60ee417c410d8f360432101cd3d22721b343d987970b5e26ec36591591b1e35cc197803d04051e5e3d98d3d0fbe1e5c58290088f2f1ecc69e91390d9645647b08e230d9a363c3cb81ab151644e436687b31a7a363c6b9833b22fa3d843cd89e50f6a21444e8517d8fbe2a825f6cbed141545664fd856113ed388e5148561141d363e4c68561131135ce4b6856112e134f63ef915915421f7c8ac91390d9635cc58291371be6037406f8d3d1ab7187c69b8d8f1dca356a69ed1590fbe3d8489c86cd160a1ed43d4831f0f361e5c0ec899d13b2388c69e4d738fbe45645828d72a28b2d8450f4d738fbe1ecc89c86cb0d9a3d843d4831f228a1e6c50e89f9131625bc4d28d7322eb171c50d51598fbe44e43658f610d9a1ed48ac87b322ea45dc3d887a9063e1f64240917d16d627128becc970f3629bc8bdcb6b13251f662cd859f0fb2057c8bccef10b1545de4f389bd131623ac4e951598f6644e436586cd0fbe45648ba9177160226928bbd1390d963d845ee9142a2eb1e5c2b389fb131a410c4df51598f621ecc89c86cb1ec20b848a19159137a159c4df51598f6644e436586cd228a451e4c58bf7143d45162b389fb0b6a25c2897ce0f0b3d445650e89d3134a279c47d898aa0fb27fc4d089cf130e23ec4f15053941e27444c489a311f627926c8cc9713a6286c4b789a51b22279a81ec9fb12e21704505503b93ca28344e8838122b140264d3856113453fc603c80770ed53ed667689689eef27a41e989d49edb264c4c38fb9131502ae055807081b326d488a89d0806f036401b4bf997f228a27b0c6bf22713d3637c8b7299bf1b0466f4f478a1e09c440d801f0e813a7e3e385db06fe03d41be442b8f1e10ac3c54e9793261c044c84dd39ba625fa731c01503d938f615c8f6c88bb11744b64b558c3e2d526a8c3d31aa138ee1978a6e9c3b0ee470bc7e90fb9382628a8e089ac318f44d24ca5893a166a5c8c64d093529563638b6e814b3d3400b80a514aa436a01ac1c7006902ee05d80708e6f1cdc88b410d931226ec2d7810c970f1f8c6374b49886a10ec14482c48e771b1439d4b2f91621bd24afc7ab0f521b2c3fc42858f161e342a6844f050a1bd23b1c7610ec6003a448c33503561a0c5d1869d11220bac27c84590f3644ba3a5c74b12be1dba436c9a71d56268a2dfcaf720d9117e1a98ae4810f01e403d83fa804b1a0c22c845f004a15845888749162e1e742df818f1a861764043809f0a322014424886d09a21be48238a79165e2a0254dca03140e2d9c4ff48f39836010244cc8f3144d208e60d89fa89c333342c48dad017b02f403844df859a2262229c351003a01dc0ae8e96854f39d40bf42a183ea358454d835b16020a844e082a703a60c6418a84271eae0be417d81bf0d4a43bc24c8ca10b350a9e1ad8b911ac243ec35d86a309020a9c0df86a51d3e01c422984e10b36137c32c42a7927e32947ed42a19a620b8434a8949121207748a28b770f322d2415082a712e600f4197820307ce208c0d94b4996920cbc4b94b4983ba081401e8972953735840fa876d13d60aac54d89c11dfa0ca45a48b76953727ac582835112e62a6c0cf8b8705f1382e3f88f7688a31edc22886f49b0b119425a4aa99552293a6b4c419207533367778f46987f1aac35481c708ea016a607c0c10c421622284c5090e79301613881ca884310844bd8d6914292fb631c8a0c97bf28cc31c8a28975338f446343ed87da003a53bc359195e3cc48a34a5d87660fb421b4a53942a17e451748e38fd2236421a48cd8f8e293a29cc5870b1211bc060805a87b70b543b787710a7209f41ed8e6314c122f624d80d7002e3d823fbce1d02a905f673a817c8f4f1cac55342f1805e00c404688ec80531f8417887a50d961e9c4dd861f1a6e1ea417980288f4f222c4dc42f18fc21fdc35f872b19b61aac3d38b2705e21f723fbc7e11602225c3da89b5138e1d2464b86c50d8e26e43fb88bd13361ad44478481137a222c4dd8d370b36167c05f864f01c122f63458ccc911717044b24889936e3a6c64b84068ce71b14636847319fe3a1425f86731b6121fe4c9835713892146170838105ce214480490d490bb27a46c2898c90a340f45074181830204f2427c35b1569117622e896a80eb0d4417d407397aa1622038c07500e601c4007449d99622ea2117c9ff0df228020e7cc3f141d00ee3cc82d105a620145df881f0ebe1ada01acb270fb9004e16086cf181d00460ee8bde801f382c0e78a5d001e0044009822f17da22f401d80350b6a16c443f849d111100e60098011001e00e231ac3211d91073e0e7887f002600440078bed117a16d470541cf8eda073c11780110026003c01d80350c6a213c3d184bb1752225c2398a52909f1db411780130022003c67f888b039e08bc3d980130022003c3d28c050076167c45e865d109e22242d88e0a909f187c85f85868c6b004c008800f0c6a00e4466463580260044007822f18da21743d586d1193a29da0e7c0110026003c47181cf117a16ac705449d8d9638ea1c9c54f190d08be1178634855f155425b422f8022004c0078e0b0b6e2fb445e41cf802241f2087c1cf0f51027668b9175013a0d746bd8fb4813b027451d8ff113ea25f40b989cb06560f544ae88d71366127470b83670ff21db435f87ab06c2) (ReplayFast.packedGroup 6 0x12c64b18a6712d109b62da8a2482cb1b1c776413382661c7439286f704da358c0b2447d934e064c4ea426d8f7204cc1e386f719c61f12099cc25026609b41aa8c770d421eaa136c725078e1c7413682c58f723f32136c7b7078e1bdc436813304da0b143db86f714ce31b41aa8eab13d10b161e3871d0f7241fa136c1330f6e0f1c3948c250e4e1c7437b826d142641fc50589890e922dcc61e89e5141a0d543f7817b07662d22136c71d02661edc37b820b1d5628b44c6874916e636844f44203840625aa099c26d02650a96537898c826704cc6cb8725078e3094393871d0dee0a9416287ef0f8617b468542a582661c941e382a5058b26cc4e58cf913310a9638e81330f6e0f1c37b82a51352270467c898e854b30f4516844913f504ce473826d041604cc5618d96826709b44738d97078e1edc3948c250e4e1c9438e86f70f720f348468133096205ec23e82c500f6156434085ed0f8616ba099d08d06fe45c4099917d08720a9489887c70b5d0a9615286810a4a19ea8bec29b1c9e13ca846c7ef096109b64738d97078e1b1438e87a50fde07643dc826d13ad239e8bb8d970e4a1edc1e38c250e4e1c7437b8e510f72239c8464e518fde1884685c17b1a15365e39286f70e3a0f1c6cb87b9192d365e6cb8e51133e26144db8cf9859a33e2728ce51135e26544e381dd1c0539468be8e51130145f67a08a671e953d6e7ad899a8ac729344d78979138e27c42b18a12a2f727a42b089e4a2ef1b1477651438c42138289ccc8112d2261419789b6a19306fc0ce4de5942e27444b689e51bca28321e3c7b9184a0f1c88e83c7184a1c9438e8c0f0ff21e943508c76878f1c943db871d0dee19c41e386a30f5516be4f0899912fa43244e582d51c750f1e18f835b06a23e3c3e183c70bf244e21e3c5af078d44e6516898d1ca227a27cbc43b227210d263ac1d9136909b683f85bd04d930d663a895b00e10f1e4e883c71f2d07960dc81e484db30d44b141358a1e10d4219813504da016a89cc2891e7544be3db8a2c9a7f0b3434183231a7d07be0cb81eea22b03f440850d78f722912842c3c105f541f61cb82e695032cd4223863490bf030c804463b90be218c40a80690ffa0124540863b1ecb15bc5c144eb80a61eac59d916118da13ac3dd91371ec941b631b905d8f760022275c0530f562cec2c38f090f661ea427586bf0ff20ed40e382f89f0f053c36b44eb80a6458427587eb0dad13ae73d814f80a61ecc39c8f8700361ecc0a7902709d6161c2f687c2a0a733cc850888f15353e1e3d980530f560c7c1ae835f06ae3b6432582cd20a60e2c0a780ad08aa3e1c3dd8cc4a0a71ecc804503b8ff21e92275c7b31ffe409c67984eaa03316c47f950098f4a29fe3d5835f0ff113ae52187b30ae6173c526906514922d2c3a58a7f0ede15042754f6192e60c944e047df8fbe25944cd8337136d3d6e1ea899e937b270431e89bc913b10ec219815311390f0e09b826f05ee0f0a7a5c99f12fe366c1ea8010854b0f74212917105493c4e1cb89a29dd7372c4fa4e93933e26bc3bf89aa9ae717044d04d5b8e26393a69ecd3d12d2435c4b14d3d9a7a0cec19b89849a7b267c1a0897e986b064c4b34b87a0d627925acc49b0a4601e48b54a7b96b22792479c9f512fa272c4d98a3b203227823edcf5b0cf5088e54b8a1084172b5487241f783ee082c00c8017183612541ab859b0b3e057c61a420b81861b1c44b85e501861b1c44b906c83ef07dc84587b50fb507de62381f701861b1c1058a7a83ef2e1c36381f700520d5c60d804104463d2c1448ded1dd601c20fbc6c70ea21ed40fb80c3112e1f6c83647df9d2641744cf47db8ea207dc5c386c7112e1ec460d831f0fb64214065912e8ea33e641ae88f283ef1b1c0618b872002225c81d89a2821b132c78940298fbe0434550810d0fbe2c143da87df021a34f401491390d961b347b090530f5244dc18f84551be6037406f87b11ab61d4467981f68ea326ac4ec897513da1d4451941f783ee07644c141f78d3a42440d58963133e26b44d48b6103ee354269ec7b51a7a3f847b091390d9a34f46b991150fbe04342da897512c2334c47d89629ae71f7c582810c9a7b043489c86cb0d9a3d843ef8b0520f9322e0e98b60821b322c3da91390d961b347b090090f6234f408689b912ca27142da8b6b22ee12043ec410d991634f489c87b50d961b3413087b522723d843d8810d0d9a450c6b98cf322f612245a689d2a2f733cc5a95143a2723d8480487b119e61b2c36687d909022d4c8bd50098f6a00a40868f61141e26ec4e88fb58d062d32645c7b5178a322c0868cbe8bcf179c4de4e63930e35ce646898a991700a489c86cb1ec227fc5078975228616d450e4029821a3d8464580290f6a1ec45e28b98805300a469ec7df1601322e8be80288f2f0c5c18a8e63191516fe31188d8805344e436686cb0052261c4f1896b06823d843ef87b5139e0c9c83e8b051a0a26e2014c7970fbe2c143cb87b522721b343ef8c970b7e00a43d4831f0b82258468289668b7f15cc3ef85be8f2f15cc89c86cb1ec21e5c23b4a8b8b8225c23cbd1390d9a1e5c2e089608f2f15cc7da879710a317044b147978b8223ec3da8966840716e44b9410d821a158489c86cb0f6634f481e410d8f2e44e43d98d3d1ec2388c366810d13ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26cc4fa82470fda2c12478c8f113320cbc4be48f19d2e0cbc42ac9770e0225d2414c7f11e6210d4219817b057e016a3c0c3a3158a0d341f48ae5062a055c1be828d0336098c20141578f02055c84647818152055c00b469f857a3b4208cc19f0231164e1a8831515220574774455b82ba038a26fcbb50d3d036668d8587181e05542828c148073036401c89d100a627542ad86c509be17e42f789e1112e275a26fc03913a2259c78f8593139a259c26f80d90ab61b143a48781029626d464b832b00222acc4c147818b26273406c855b0d8a267444b8b3513c1164e06c855b0d8a2b0c01c8fc089bf277401c89d109be259a2adc9cf22da00e606c855b007236841aa88f0807303645b1816500721b1458f4039939e3f844e785931306273442a878114be1f841e280d916c605942ad89db13ba259c89b847508da37cc60a882901be00e4355819f161500e63db89db0f461a941648eef199a162409886790c9a00e4227823d19461bd2164c23904ea067414382c890ab03643c0855b13b60d44339911f139e3f7c4e98ccd00b2071c4578c1516ca0bf42368df304ca161403880df033a05f40f586790c9a21525b1c0d90f02276c4ee8a5f0e921f842c98f6694bf1e0406c855b0f4a33fc4e789670f522c142c989db13ba27343a48a5f1ece16d44e9913708ea11b43528df30962016c4148313047206724edc6bf151d276623688288f031e048434829818e37ca3c0c59301b233fc23986c5007e12fc25d85230cae1e0458f46579ff22c7a2adc0d90cae20a44ec908718da11cc3628e850ab5276632b89dd0b26260c4ec89cd136a0ca441481dd01b219cc4e78967007a2dfa4ecc8291a360364414835b11e331b4843482981b245dc8438593130626d44ce914f139a259c19181dd01b21fbc67f89cf0b6a274c3bed1371be60236065808c8caf164c4c189b50cae267406c86bf03ba1df463684731d0a20a425d89db1157120435e477d8efa1fac843477d960e036232bc0d90d7e164c4c189b503ba195c3f687a48caf26d44e68c971c05164e32b835d133a1df44e980c313c20d7c671859312ce27344da8c9701c91df62c9865706ba2f144b3835f139a1d9c4da4657988e03622c9d08b01b10ea62f68dfe842737cc2c540d981b226d43be89d304260ea44eb87eb0b261b3443087af139a259c1ae8ea71339164e4ec898301b21df44e98213136a07743418b130b2a12242c98b63139e1e74739835b17890ea63be909313a5036610980d91b4201b484340d9842600a445587eb1fee1df44e9821311561fac4eb802901b22754757835112be42ba06cc1f5042603643be88ab0fd600a44f088f106a2052c1d4865718021e5a478c9cd13b207d44ce909119c60cd47188ba505dd22ae01489cd13c22764455893111e22c1400587a5133a42444b386cb0166273a3bec213005227844ec88ab126223c43be89d518a241ec4e68fe30fd63be4582800b139e267484880b312cd3fde4c18fe986ae043a7f1ceaf06a2257c8434eaf93c2275c2f98ece98a3084c01489e101b23a5462889829d2b00a46bd88610d9a1f7c5478eae98a326d40ee89d918a2032c2cf84811625314610989b503ba2d8c3f68b010f522f1418f830a96c726d40ee89cd192e0ca4186477d81b22764109802913c21a0c3db89db0e02314449b4213a00627844ee874913b21df44eb8fe30fc62a843d889db0df23a545b18213139d3f8e80189e10efa03644eb900313c227743a489d912ce16c44e980c31fee1be43d889da8efb1f843d287a90f62277406c8fe901861b447f140d981b226d44b389d10b8216f44e789d71b4245f47ce8ef90ef945f64b389d1133a02d42e089cf01b226d44ec88ab126223c44e68f2f1122260a26fc5bd13ae170477c89ce81b3259c4e889d906063c7c2e089cf22fa267426f80d92122459c3688ce3112e27828becae31df2260c64e89dca2e31fac3d74fe993b61d144ec89831fd22df41a889b4a2db27442e0896689d71edc2754fd78d8e1aaa359c7990d660c2a7b1c6c5112d297e2008fd713ae1f8430f87a90f4a33fc2c38d370d4211d43ee81371ec615662ac80790a4a297a7ebc9dd13060aac3a487731fae14dc362847322d9453e19a82cd20d30f54537471f8582155436780130f2a1c7c395873314fa2ae4705817b0a6635e421b8297001d2c8e6128c3e95ff2bfc323860f164641a2784c6ab187e071c06085890c523c243de514d9dde161a84ec1790cf9037606e80aa982b15642918c14a05b08d41be42b18c3a3bbc334866b05612fee1a08bfa8e971a0c3a541f18f7e07c27c3c79f0a3d1d56181914c83a332ec81641139f0e013a085c68b0ea902fe30f81d080e302fc0384105821601c206ec10500e1031e06e8070814f029c0384091812201c200bc0170225005600a80c6a11b005408940e1802a0382071c01501c53ec64b689711cf225f2728c98d0bf226226cbd14f13d11f6e6718e788e4b06e410d821d0d920102258c6210b1204c43ed43c7987a26a20b2c1330d8e0f1c612871d02ca12c489b908b1be6217c310858922923bc4327859a896304cc0b283c7184a1c9c392871d0dee365c72884b11f45365e09981651fde04cc0b28cf990da239e7d889f890db16c484e45af8b8e2592258c4b1134a299c4f344b1896216d44d08a6713c5) (q (ReplayFast.packedGroup 6 0x31ba768c7f919fd3b3667f8c6d0ff20d7c757c03f0975396e3f1835b077210cc21d815300a205fa4ffc7b5007108be5018a01130e27fc1178e5b13413a5e4f485f313e939fe2e38a368487090c3d54e6d86a223722ccc38d0b3138fe1dc8f9705f10a7e19a829f07ae395a6fcc6c5226d2e9617e81c715a20bea32bc0b9000637e225dc4730d8a12fc25d85230cad1d563aa89b702961b1436587b31dd51d561818ae3227226140ee8755174937fe6ff8d7397aa0efc6b94dff9bfe2b2406083c11cfd37fe2c3858912d2030423a8473194e016c4f187dd038e1cdc17c87a30b9627ca6b9cbd5038e35cc17f4dcd88da1aba6b9cbd5038e18a456485850d5d2e5602c87351729327664e90231361344e2db89a4993b0d8464e8d1318da2682689c9631a26348e2e089a2993b344c4d189631ae60d844cd8c9d12fd344e4bf899b06c2267c7a08d131a4632764d587ab0d9632744d74d23933625fc4cf8f4103ba258c4d085b5134a44dc6f980cb1eb60c32689c1dd12c631b44d0803d0f561afc5bf89ae992716f44bc4b1f872e313c1cb8a111cf228aa261cb351ca211342fc8a2d1fda28aa226ca131fda28420f8c545163e07c4334861d0c4216742cd81751a26162a0f8c5450b0e16240f8844d08f2015c4a590ef1be507c62a28589015a161c22a8b1f0fc21fbc2cd859f0c9a193c0078ef11b9a1eac1ab8ed91fe607c45218a4d1f9a2d2c26141f1992607c43dc8d229927324c5b38a450f7213ca6e6c0ad0f461b5c5f98ed91fe6348e01c82cf1dd60e0419b82e8963f348c2cd859f0c9e37345c88ef1163d373683c87a49b2f22544a590da9b0b161c2c48ee50d023dbc60a4d238f521e946919051229244dc2a2c5450f4a402c3d44b918b36167c3278ab39de2420c23c858a8a8b303c02085450b36167c326864f0cd23d7c00785891de20d440a586d703d23d24144821b038206dc02d8469018d15163f08d1b1722052c5598d850bda365c3dc87e11566346c17090270a8a33cc1d48dcc9b2f00e47c78acd1dd536162c391490b112e4602087a317223d7c2c38eef1b0a1c0436b90ed01f607a40f390749b0b16740658eef0fc2346c36b8ff3209a00e43258ecd1dd52e4668c844d0c3a14145c88c0f1a3616748408678996342843168e511b2e0aac65885f90ae932c67a88a2a8c5b32c44db8981138a423c3164cb199620f54272904a996342843e186fb13de316c4c94cab933e266c7a08f4a991b0c2c18483d5164931fe2ff881298a3287c7878abc97a3174464a4adb991a261a3a6c74d1cd9277602d8eef0cee14142c349d7852e42524eac5b513cd27460bc800e939f0d0469048f1969a26e229ac53512c60cbc4cd485592e202d450546eb8326267a2a2c9ab1566052c810447f9386271434280f307531a641d487c281e721543df847f048e03cc4e888f11ef231fc5e88cab0dd60cac5e087eb13ae05cc2d889d51962273c5718e9703ba36143e3825d073615141868a9f0d79151656d8c5113ba200c43980f318fe1db451e8f710ebe1d7466e85450c7e19926c2c7c1081132c63df88f11ef22f4465586eb1f112f464788f7901e6274463f87bf08fe091c365814b139e2f0479787eb13ae076401c87bb22aa17cc59a4bc18f7e11fc1238c7f01e62bdc4e84b63a2d21daa4eecc5100ba017c03089dc93a712546c247018c9e2f0223fc8f11ef211fc3d040f38f7e03cc6ff824688ff0d1442a40f3894223c47bc87bf196227545b1915501e611fc4e783970e0215844e98bd10f8d1c063df8cab139e0b345cc447f98fe35ec2508cb113aa03cc23f8bd111e23de43808e3187361f1a5e8c5ed15d316242c391491be645042cd47018f7e03cc6558e9703ba23c47bc8855065631443808a3d0e2e2df4375875f0eba3374068830c8e0303cc380902088ff38c442a40f391e23de457489cf072e32c44ea84a11c7e33cc6288c7f10aa0cdc2e389d70fd63b4423c847f1be63abc00580cb01be193474b800f007a2abc13b8bd1022e18844ee858902d202b40794bd1912a2f442c44ed180ae154c28581549d5f166c2268b589c7f2ba465889d50942215489b8e318b82274a574cc7f160a1fac5744e1986a244da5b1c6f718fe014c5b18ae8974b1eec01c4b6384862a3a574cba513ad23c65b18e31139e1efc70c824715d231fc3f6886115423a5c4788cab03ba38fc3be89d49c7f2d8c65889d096c71efc70c8b63048d38c663f87bf1c322f741234cb18b6a2152574cae91c62275a574c7bf1c32091c63f88610f7e386412389d318fe1fb437b8855007e17044e886cb0aaa2ba471f878b19621daa753cbdd226d38c64e985bd10a9386670c89d70b92215270cc6f718fe38643df8e0311e21e82701c7f10582380a70ccdff13a1380e2aa8ed09bff172c42a4c578bfe315a651cd071ddd314638a870714792b7e53b8e6b06a62afc4ad80df018e003c24c846915bd30063c68c2b0ed52ed67968e94974b171c42a4b6380da31fa58fc61d0b11297e15f8eee943b0b5c70c49d793ae28ca4eec9dd147a1c5c66e49dd8e121c0466449d78e0228d24eaca1f0e0228724e9ca110e02283a4e8ca010e0227fa4cec3ef07e2003a478c99d1d2e21541a08f7911e232ac4ce88551d2e0d1c123907b204d273e83389aa933b23c46559027133225f419d8341068e) (ReplayFast.packedGroup 6 0x18c081457d871a1f1c2f68a930dee1104167857d146603b436386ab033e35022bec57d0f7e03b43639008853b0a744bc457d871a2ac47958a288883014c03f838d059e11042be8a0b145227a430587ef12e216646d489bf18462632305c7bf22622f2a2bec44100fe0e3417083671bc22794507857d0d7e37645618a0c8afb1efc3e3907f1de244c2220c07f071a0b3c5b386830f3a45ec2208a0b145a15f44308d8e8afb06ac2be82ec888315845098bcb0ac20e34170886121aa3944581833b12d901fe16783d3166a0c1403f860b0882014c341888914151106533807f0d2a03cc3db8b3507a601fc182840108821a5416788db10b9110622083670d9a2ed2305c38d059e15cc56b8053071a1efc7d8407f88821db459a83d3060a047c53384fb059e37c4408838d00fe2a8c174881711021c64305857b152d182e53384410eda0b3c1e98df1166a13ec4088305023e01fc551881711021c645468c8f0dce20fc0c381b103ea012443e8447966a0f4c182811f14ce13ec16780ed0f3a197c2e9860a80ff110418f833500fe2ee44c8407f88820c7c03f4441966a0f4c182811f14ce13ec64782cf1be220441c684410042025440b88130ffe20fc4268825105a111c47b8a69108a2c0c19b80b91da615ec0818063176e1e72422c187108a06c247bca1315ae25e2422c3d305c20d9c0fa8cfd09e5111e5338b3509f60f4c182811f059e37c4408838d191e111c220c2e905da0cd419b8023030e25e440b8a69088120461c682cf102224f4422895911ee24d45338b35122e1bdc2f6895514d225342c480ad05d20bb419a819f1fae249248bc8f7126a204449e884512b2020c1c687bf059e2cd42f68917124a1b342c480ad05d22cf418f892d22e23fa248bc3d301060e3419a840891ef21144ac89170fda23dc5468861124a06ac583894c922f21144ac8955128a24b44aa884512b22a4c37b870b129a245c546819f1e861aaa4a8cb67188e25324a2c38d1b4225245588c4f128a1edc4a84917864a248247bc86112420cec49248db8d0622262e9879c90ef02b4176819f16f121165e585ed108a0cfc49048459022359449e4811979615cc2fc89451022014c4ac48118b86248227cc697108913de27c84f70f95119623288950b151da63db814e8e770d5c78047378b0a2e92283c5870b1631dc01f807100b61254283462d8fba3a040608ac88a43124428dc5190a361762220c83f036106a605d81a91c1a3ffc1b4c5bd1fe506a632f81a9017612840298eeb1c1a0da422087490a42235c48e895d1332290c51890eb05562dcc0ed87730e1a1c3c28b854310e221cc03488030bf603dc6a1452196ea39bc5b3894d1452231c8178e230bf2356c3b98e090bb111067068eeb00a628b452685f9149a2b3401c8a3f166e435a1b4c0bb1c1a06a47758053088224544678955132a28fc5168a4d11a21a0c32286430bf20da40ed80691c621ffa220c6370176014c2208521017638340d4805316ce28a42fc8eeb159a00e43e187b9204d148605d8a43173a21da220c95317f21904162cb67146106a668d80bb00a60b147068fff2262130c29086df0352324c029840105c22d9c4a68a29132224344638e230e921f1c1bf909f015a34c473785db0bb2367c2c18f0b088233420d4c8d71332290c5268a311ac61584341879d004a18348758d310b06176c2ec8d6b0352111428c809711b5148605d8053058a130c8988e0d204e1f0c5218a4d149228c40128b4a89873ffc5ef852116ce4572162c35b0fc6396c1dc8e3f05f20a9c099c0771e7502ee073891700a602ec09980e70986285c5188c6d0ac20d5416244c38176039c67f87ef226204cc2618537942628445058c41141914865168639146d130e8448bd7192628da162c9b31baa2922099c0e7058a1b141ad880f02661aac35481c708e2119c7988fc100b50b1607387b900720b14165cbc520ed0b163628f5b1555039e05d80e71a7a0b2c16287b90072113e2798ce303263d2c4cf42cb8176039c01f86c52142014c165844f133229344fa82ab0f0e120425e85370ee5113e22784c313e1113e290862d089e2c7c4f2462d963e27a2290cb1f13dd113e2fc8bd6859726cc4d189a70f0a3aaa073c05301cd08fe4bc89f1138e2d6c51040e7847e1b1405d814b0596039c70a8f0f14590b2e70a8cb11425039e70a91390ac217e4316899512f23bfc4e387c303ba404422a830d01ce160a122c54f08e212fa11fc7b9017604cc36286ab0d52071c0df824508e200fc11f82cb0dea114429084bc859714c429384bc848b014c22787b90072091411f86f5052a0a5c165423f8072014c5d6823f0597389c89c8f8f192e0fdc1658ea287ef35544c242cb870e0b2c7288acc85970aac47b8888848b1da459740bb8f6a02ea0f7c7572216204205dc0bb00723d8c0ec40bb8d8a02ec0f786aa81771b1405d84670d521b140f7c7cd0f4902ee3da86c50e6e1ec40df82450e760f0405d909f00ea0b2c44b83f7198e00fc3628ca5092e07bc3178299001e037606d80dc8a0f141c25b4fc18176427a559c59b0b3e057c5594f5f8aa63d7a7bcc0ad1baf375c3e54f718f7200e27b7c6d702953d9e0bc8a5c9ebf18740aa4f5b8fde07627a5c3d3032634844bf4f41832600e2796c7b90c593c7e2f68db09e1f014c6584ef18fde))) (q (ReplayFast.packedGroup 6 0x6b40d28e130d061e7422d8d4b19a2212440991010bfe2d720d0c07f006e013c5178811071a0b3c0d5833b1482315471086c105da281427b85fd007a1f2c27a81a1090e12a20d0c07f006e013c167838d0356290451788110676315471082ed0bfa1f2c38381a7004624640d08e13100a212488080fd10021b04502803d1bde2efc46d8c8f04f20812176c9190046384c6d741258fe21534092828500fe24642898079006e008c1408811071a2a4c3e386f709f6096c0278a2f0bfe33bc43e8a4711061d8c0d587910582265a142c03700460a0403f8811071a2a4c3e384fb04b6013c12888e112e215f42ff8883102606ac41c4251867e1e82092c54d0fe20e3454987c70dee17b407ac78b01e314cc33b40b98ba63722057c2c1133a10e448381791c06003c020847a8133153461587931872012c3ba4037859e02644088281071a1f1c54984fb05da00840578695024a00dc48b4095952601fc167879d0a3e1b9c6474037859e0e3417687c70b020b3c1c682ed152609441bb809501ea37c40a38709015e1f1c09286f7098202b458182e101e20cf459c833f1ba602e4410882d0206173c5588bf112da1b0c1b386ab0d5206e423680ab006e25cc4bb89690ec61fc414240f1859e0e341768a9304a20ddc04a8df10f8e0494581807f142a0f7c1e980f10172206442c851f069103c62608a930dee02bc03f8be9059e37c41e989f307be27241f0838d05da09441bb809501ea051c04c80ad16060c7c408833b0082265c42e86c303721aa423d846d0f3a1a3c34688db0156144c01b800e81330b3c1c682ed0f8e04942f68a93015a2c0c03f88110af6026427c82511be20ddc0a385d3020620c441280f089f302642bd81250bda13ec0568021101a209c078c0b9067e36ca057c2cf071a0bb43e3812500422c0c057857b013213e407880b88b33174c5b844f9871a1f1c54984fb10220b3c4108827105a20341288df106ee0f8c2e98102815f0b3c1c682ed0f8e049454984fb00422c0c03f88110f3a13e419f80af1232290472a8ca889f30b3c3ce8a9301e61b7c1c682ed0f8e049427d80210502204427c890d110609446f88377012a1a3c3468809101620cc413884d14a639e405c44f9871a1f1c0928a9309f6008440882cf1c5a38a440688171066209c4268657220217e42cc44c185020e34581807f128a292a140c811071a0b3c54987c7189e369427d84c10ae61c2c2ff828116060bb4010880d102e209c42680f10cad0a06385838d0eda313c6d287c7152613ec40885ff0046205c42682810ba620fc167879d00ce13e2385c4c10ae60e343e38a9309f6369440882e110ee29a4011870b03ea0cf40ec8c170cbe3722385c87714d22a4c385838d0f8e36946278aaa90ef01fc54986f70e160e343e385ed098215cc1678a2f148221dc6d944c1902201fc58f88d30eda28546db8815105a13044a6838d0f8e2a4c1678067151a298c1764b1f929a1db4549870b1b4a0e3462787c714d2019c555ca8d023e3aa414081871cbe2122546c02315261c2c1c687c709f636946278811059e203440b811b106620fc426879d03620a04050818722091666260838d0f8e2a4c167857b01621e7408181470b3129a61c687c7152613ec6d28c4f10220b3c58182ed067e0084092880d102e20cc413884d0cae298e2bd80b10f3a1664529c3e107c62edc8874599991e0c142cc8bb6929b0e3403f876d0f8e2a4c27d8da5189e204416785cf1cf217fc52988b711fa203440b8813104e2134033883916060bb419f865690730e343e385ff152613ec40882cf10722532524cb33191d0a061c682cf06e63aa41408b3286730ce419f8968929b046c3ce4945867e25e22bec811071a2a4c3e385ff222613ec408838d059e15f441c879c922f2a5c441457d8d261c242be490788660f741e548db9232234c53148898d863a6243ec07f11a624644088c8f060a08ac07c911490bb1b0c1608353044915f669d86e70af920e62e98d4b030e3aa2375c33f12e115f666883768237096c7aa84f880ff15f403f87ef02361ea41af819280ff046c03f89f115261c2c37b89ed0dd60c7c62381928dd70b84546819f0d56110636386ea823715f403f811b0882276c4f644418afa01fc08d87eb1cf62614483833b0646361a08dc57d088220441c682cf05c236844308857151a0ba4056838b1072241c4ed8a291c26243463c8c0d07be323c6d0886110ae0ba404a811b03422a8c6d788050bfa21243e58707166609fc1834839871a0b3c42b82e9151a2a8c408898112c223944c68c0d07be02bc7098c8f049a061c66887fd0bfa20e43e587150361215e170853513020c944b0457d80fe0e342be885713d61fb442e8a3310fa2c0c6d3898f00163d8243ec1ab10c2263a42ec57d00fe215c4f587ed160d215e2be8a930dee215c35f8d2b071a1f1c2f68441059e350242bc38d0f8e17b454984fb0dee3164558857d0eda110403f8811059e03cc36f885713da28a446387ed1106096c6f882ed07be02b44e1858d00362aaa42bca9301e61b7c1c687c709f63164558857d088201fc4088e2d108a22fc4f48817101a1fb4426882710ae06ac430898c90af15cc1c682cf16060bb432b8325067626fc005898c908b2a4c3db80f28c170c945ed457d871a15f434a885720aa28dc558912e8b33) (q (ReplayFast.packedGroup 6 0x1c2e0178d568d7b00bc0218dee8d2f010c0178cee800f00bc0034657805e2002305c02f1009172e01787fc8b3300bc0218a608b2f00bc021881e80d3010c01780688b03010c406457d8086205a024c043009115ee02188128ab7010c401451f80861ffa28ec04314c9140685b89e689f30cbc27bc99116ce2652260c9eb0c7a279a254c1d90071111e2da8be312e9103e35f801f187d0b7e01782de87c71bd4280845087c30c642ad8314871f43c44ef43498d9e12d2182c9df14823ed44e442f19246072a033c64d00cd0bb60e387370d5d051e15f8b26805f00bc48c814711da30a4470414791c2051c47283470f41051e470814704a223a20a3c2ed028e24042e485cb121223e476e8f570f420d1447a42ed869e051c48083171e92256c06f800f018e12642e4859b0c9a242212dc35904b61b0c0e283b711a900ce3968c6080631b24776402f805e24340188033162500be01782f1006200cc17689150d7e2a3c0ec80390d7a1ee4488402f806200bc18287ab02960c7c1ad88ed11ea0f5418642f185e219c447442f18d8e1eac845831f05e10cf66dc81c317a9051e0a389050ace00bc01986410b2d051e19e814712310cf619e80530692183c547891511c21ecc48e8b67121a36c42da88f886930d24484433d806200cc19e8b1312190d262d888e0867b051c48c83058d7e2454176c0310066405a0a3c5b711c1051616b8d94810b226450540838ea62dac22286ec810327ac51b898f1dfa2dfa030cd611351017e3678e9880bb28b40148a2e808b3b645718a9a808724840218941008a05144ac805d10762a3c4aa405d828a256404089250d9a0212022c5b11291010e0a289590102249404182ed126a010c1ae8357125224b4022895d167a0e3a022c081124a05144ac804306ba24a418f82ed028e24d2021c2ed028a2564040892500860114023c0c3021d01160218949127a01142dc8938808b05144ac808118362492021c305028a256402e805f008a01840218047010224943f087eb12ba25546238b6719910c160a287a912b10bb6176895d010224940a2895906be0c144308954860b05144ac808112a22492176c081124a05144ac82bb86be2ad2142c72b11b22d52140c54d187219da13cc61d1bcd096e0e282f8849b380c38f873111b108160f48c9f20e905160a287a083e70d3c5dd41a1838a069a0a2c1a10289075e39a8e1c835b1b0c58d41a5964e05ec53e8e1c8343068449a8345124106860d089390b9624820d0c9210102249419f85c3125224f45768a76810302044ac81a10349069e1dc8fd8834b02046dd41a1868e2482040c08112ba00a404240818102021641d89548103068449a81a520f624b40ee8929064602140408204834b06845ee8934834306841a089208343068449481f5081e2a141bf8387079a24c40d283d5125906965b280751c4e2b3c0cb81ed08a643bc146837d0f7604ac00b41a1866a051e1cb840e828b2f1c4a4413f80e21622092cd3103ae2c4c28e8490823705e433a87632035040e1ac8402817302e42ff85fd102d02e63e387c307361c5440b40af8576016a050c05b1dde2baa04ac6a90d5611d40dc81c32286016a031c69b0f8a067c1bf8faa806f3a2c0f94003800602841c6804f0f8e0b847b98cbd01da025405c400381420e3402787c703ea000c19c8c168007013c549838d0f8e13ec01b825b00462044167880d023620cc3ce80af07c60f4c47a81a700c6000c74340af871a1f1c01b8c8f060a061c2e98062814301fc0278a93071a1f1c27d803704b6008c1408811059e24644f983d3191e0c140c3811f102e20343ff888110f602843ce85d31aae018c0fa84468143096c34b86e70e31019e327800e80c700dc549825b071a1f1c27d88110046205c4268813107a203441982cf03622d3c88080a10206018c0a38a48809f0a0403f804f149624544bc8067034e170c09f404f871a02bc09280ed03ea013c0a28ab11212069a0a2c9710b92289a027c07f15261bdc01b819f009e1aac422413f95260e343e384fb006e096c0118811059e0cfc62a85c91b91049603f87bf015e2a4c1c687c709f600dc12d86f70046067c40882cf12f632cc51c85cf009e367462c8a15102e2134092899702360b043ce813f13920d4c11280411b72290412381a5169e1664880413f806e008c549838d0f8e13ec12d8811101a20cc60681450c15049617081f503b102be01b807f071a0b3c0d081ad015e25ec0cf81ab148236a450a833b05d202b45e68dd6815f01fc0d6897b034204943df82e106ce265c05789c9064a04fa057c7f106a602ba09fc38d059e204403f8037024a06840d6897b18aa388417480b5142a272460683df191e061c1268f79132e0b0448c87f1033e1bdc74c8e030082087c5cb813f04f21c543558a4084f3008c4068813023620cc402879d0ada040a0d6c1a1024a197c1c687bf06ce1f1c04a81ad0173305c05c41ad8fe20b8418f8bf1015e374a05cc2cf102200dc011838d0f8e2a4c27d811b0f3a096c32f82e90af637240d38dc111f9025601b8a9304b60e343e384fb00460a0440882cf1c963e1c19e830505d2305c44180950af602e20d0c2850341069e01b8a9304b60e343e384fb0046204441c8c7e834300dc011807f10220e34167891912f6013c51781a1132e1b0c3678a41140a) (ReplayFast.packedGroup 6 0x28a41528a0b0366378c4fd8329145a1df451381f1188a28623bec1b312e215166f1890686532ebc0d9c1b3134e0ca401487ed14622cd44f44329854a282c2a28a310fc2030c1944545945a0cae0088b67145106ce1528a0b00222b8c4fd832b1af615140d9432b9af624bc0088a29145a0cac3f082c4865728645718816854b25c419589a70b820a92195c011145202d42e085bd13f6289c3689167112e27a45188635137e1eb43f59128802302144f48579061a004404289e90fde289c3f680bb120100de1ad8c6d0d8e010401b430d802202144f487ef144e1f8c3f68ecd12210a9657189fa8367243451341198fd645dc0734085802210041958119131a25c41a080850fd628b41528749055628c445f8d3116e6367c7a88e350e2228ac2be883f03660b843dc847c836700443f58a2d0d2a269c0d98351161631b44fd42a58e9226344df915103ba2f0c1524085810a25c4195830d1462269c3be86f714cd1df60088a27065610043fc8be9120d0c36200801106561fe435f814b137e454440f8a19023226340ee834111d60c3401c80cb0f72167c4558a2a82331df45058119151627ea3bed08b023201041958a310efa3e644d3477d950226fa08cc32b146225c433889a7066e1df44df82cd0c6a41f408c88548efb0d5c636432b80221f84513879f00ba100419581f7131a1df419e8e7713f50cf60fb8029067a039a3bec79f0e920172195c0110fc20ca650c8a270b6225c2008c77d13d2245c18183d500220ca40fb8a55123e2d0c4d3401192121df44f48a31122e25c419583d50e9200444c68a551f12269a194c9e9131a0ca448289fe922f26fc58289a7122e28c44df8c230efa27a43cf805d131a246469c80389233245c3da8a30922f26fc611898d0efa27a45838a2d160a3fb423e89158f7228aa488c9fb121b171c4b84909960e28b23becb01121233fc4d38c6f131a25c419d8da1137e07744fd903d0b6a1df450c4909944e25c467f89078b8e27ea482c2d507be0a92480c9fb0b72282a47ec139210923e67db847514ed22b65d688ad0de923d602b8475172a252c2c64331865e0cc2476c8d91c2d23a646c8f9491cb45bc5aa48e1845608a408648db9dd201c244ccee502a6054418b489181963232441c96920d225921f9c00f07e637a444180bd026e08ec1be48838936365a440c351038e3a3a43ec59d15222b3c2cf81611d4121ee3f58b0490ef031c00e487180e2114c774486fa27e37ca434c50b1a322aca38dc57d11021c6a42ec6f913d913a632c8f68867b030c0148f631d5d03de36480f6829b1b246d880f7a2422b2419e40d3888a14643a487711d7a1dbc15484e90a8621c4439886500d2156c24880f702d20f64069814c909301648af48478f4a030c3d587e306c1211623a88d8907708b438f42c792e6286c4e080d5058d20e653e87dd17aa0afc44e46b188ea1ac20b6cc9b09d214542e3855b02d920c61af8c6d008231bc7458f98904b432c4bc480b8f4a1fac04e474b8d861cb61a78f008d7b44d47ed40fb83ce03ea330c0c1200a016a276c3c30d5d129e3608db8880b11d4288424f8d161d2435a8519192907ee35e868b0e921f0c5b587a10dda13b428c8b610f8a39a43b8876f0cc2093c20281fb094e211a35ec7490ee209ec5b04033838a0d3c0198e8e8d631cb43584697836e040a348c0f30f85169682989528a830c640e988de85471f0c30282578e121c1c28f41238d221ed44ef865f15f628bc46985a50dde35bc3798a050dfe1334265825705b6048c2fa85d50d2e0de2091c5410b8e199409180fd01f20a8c405412386ee0de409186968d23197c57d86910d26169412b8a048b4b197c57d85a484af28bc51c85410e96293c12b8df70d791d2e37d8cb30f851af646987b513be1c7c32a84cb0e9617d45c1879b0ade199432b81230d7a0dca3a5c51f0d2e172c16e83788cab17842ee87190bea15ea2d2c76d14722ecc2408b610e8e28bc25085a5148204b437c8fd114f235ac3a59047099a06341258655209d16965d98b61104a288c41889970d923bb451c85a5142920c63a38a2315b228bc2b38d31221629444698db10bda176c2ec84c50e3e277c3da8bd7149d209625084810b2220942398eed0b3e1b242cd815f0cb2149478d4825945e234c50a8e831a8615842ec8a97099a027c0c78521000e21a2410c86f0722012232ac6371472234c3d987b5145e19544ef85910922219c32b8f650ab5207e2d88a26903316c451d48179a92289a2cbcecd01750e56305859682e30e540b84813934a159c4d342cb859600e2359c5cb0a3d1656034851e89131b341ae917087cb2d9c4c8414581721d2485340b983ba1adc61d86bb0f3202e445d89f912de0cbc18383e70d660f94067880481730774244896b0b2a40a2017c02f0289010e02180b89023010c46d480d8086220a405c043198107be017804303dd1d3601780430e9918ee01780430c750436021802f0219023e021808e901300bc0218890900b00bc0218b2c87b7010c01783da8077010c017803a900700bc0218bfa8ecb010c01787649003010c879453b805e14ea3ffc0431b6d1ff60219112854700bc02182a28eeb00bc5c44503808600bc28143a180860e820b6c02f008605b238fc02f0086334238cc02f1a9502ce017804301650e2601780430711)))) (q (q (ReplayFast.packedGroup 6 0x32fa04ec009011a06a44d98085148640745268999142e014c008856111ae38a43068fbd1c0a116405888091b4227d2046cb1900130274046800900da1b2c405409d811a00240428a071f422ba4077880b0d9a02145038fa1011a002457480ef013a18745c884811486272c3418b53133103be3f68ea710d21e92046c00912fa023451d87eb15ee281c1368009011a28ec3f5800b010a290c57b887b203a44dc22a8aac811b00244be80851486197c2e3907b1fd2281c01f86cb02963d6480e87b920ca18345ec8b14801329344be8085148602344cc80ef0012289458881dd1396368440c4009810a03bc04689991486358c0048da116fa272a004c08503662a6c077808d007e26640048a43149a1a0c6b18b1516ee2c4424089cb03a6167c2cd8aa106aa3c3406f90070cb214942138c85190e01d47fe80c681df023404280ef09423e8c36b81f1207503be0428a431ac62c54042897d011a26644fa8341149a0aac5218d6311ae2dcc3b9870f204e1c3428b87b9007243046a88e610093150c0248874811b0024008808514861a0c6b1808d13ea03bc2508f2f008a272c7c582cd19d228945a18a9f162903be04680851f4607c47f4809c811b02144be835f183602345034009810a06cc54d80ef0012378c3688a7e801300243dd8fcc80131edc0428f5d0e72052c00d87bb0b0e178c00440ef810a0a943db8739048637ac1a880ee854b02143b441b3810a25f4250808da0623ffc0f8826c810b02340428fa283174584561408d811a1afc54781b2811b023450b808511710236042818b0af226640d98d1b158636844d98df9139614d46f981dd011906ce0429032831729340428a0713ea062c51d87f90f4a1b1c6b18e771331062e0c586c703663e3c3dc8e148367062c3638085036606f44ec8df8837b303c1a88ccd10ee11b445741b393ea25f40c586c713320d0452682ab0366303c0df8ccd16ca0164440837f2182101a0d9c1b30e02062c3638999010a27d452689b31bf211d43528c15037a162444c86790c9a34e45d389e0837b062c6fc86a50d4206cc3d486c722c219a4777859b090206f41e282c90f7906f63dc878683671c040c586c7010a1e8c1a88e191b0a1a946f98eef1f9a0c4c815418b810a27d452687ab0f4a06cc00c818b0e020d5c1a88999136606f4334864d0b120fcc01c90c119f906f63d583510b3a166c1898e19117a11d429181bd1dde016c7708f38837b06f486c82670339062e04287ab063e272c7c582a50b3a166c065848103150a963d2866915d106ce04287a5036619a432685891b5a126c86d41b38f5616740d9835706a234a406341b38b3612042ce80cb0f560c7c4e58f8b0317358c6048308810b1b147768091036627d436287ab063e1a5446b8a17017607d41ab835d13963e2c4d982cd00a6021415285610bf617dc73888a90af620f40d8818b0f390a9636287ab036602ec1ab835d1366285c4be80b5012227d404285610b060c4445441b38d8a2a3c51d897d22ee455a048c6c5158601b42bc859680c3065c0f6404f809e024431b8cb706b641743d5404f996e018404887bb009e00e205bc34102ed02460488cb6816302c405b86b281231eec01c809100fe0182048c1b301221eec01c84c115c601047cc87b701e63b0a0d9c7bb007202444de84c111d60caa048c0910f6e0a92048c1b3065613043dd8039070e18dc004868b0ea6000c5a780611f220d44636880f17020074229888f1dd22dac69887571176286c048863f100906ce0d987bf0ff213043dd8039070e1edc36682a500062d3c030873b1f210cae4c7863d131506ce0d987a4854b28d431e8a1e836741b465b416f8932304a02ec745192a39a46b587710c761182008c16f007206cc4c6801114521e7c23e805d14620cac4f482a5134e06ac167833520f90a961528a27036611f4516832b13d205bc01c898d10f623ac4df432b854a289c1958d1b134d0cae0b780390f3e11f402e8a31071a06cc4c6801114520a94513832b0b9911f63b682a5144e11f468d853a88fb05bc0d9847c8a7725c40b78039036626340088a2913d23ddc1a0877f14561ec451883871a410cae0d582cd06460b9a194d01b0a9a154c7b3800e82df1ee40b789a714561ed41948a3082df1ed40088a2b146206cc4c6816f14510a9632f81b3065600e40ec89710f3e0a9402e8a31065600e40d9898d0a7637ec4f4453b854a2f74516432b86560a94516897100da241a195c79f054a01745188011145206cc4c689e90656269c3dc91551c650cae3cf82a500ba28c448a8329836626340088a290ea639b45be89be854b004451482c5054a1f8c3da80391602197c0d981d8854b27a419487b505490ca60d9898d068225c2152cf77036626344f482ab002228a445f874903b62dcc3b9870f0a7506ce0d98329112e289c1528d5c86531b444fd81b30f3e01741528a0b002228a43d88c7d145506ce15281b3226228c4505801114522d9c51686cd0fd62dbc4b889a7016a21843d789e906ae0ca2152c971054a151419589a706ba208c2e382a486570cac50c85b105490cae152865f036617b40618589146202b41958a2d0fda27a47f483298c6a26fa152c0111452289c15287eb0fc20b1451642a58022378c3d487a506be0d5c1ae86cd13d226fc4d381f1059a1d9c50c41b38022) (q (ReplayFast.packedGroup 6 0x17e416f89db06563bc42b1820d010a0cac7788b31002217e412e420d97ae0832195c08501a62cc400882df13b60b2c3dc85f909662f5c152c2a512ed0b7e598801101a602142b98da1035239645c3426d92f2170450141a981a606a212ec7b91d9d06a642889a081a715cc06987bf010a097404889db0ae606a405d8f2f0ac617e47678bd70f72083212ec0851df2097401c80850f7e15cc0d4826d22ce064c76c426d84ba15cc02980110f7e1f6c0d4cae3035109762b98053002217e4117c7b90d21080e5718ef9035106463dc897681bb00fc7428ef481b325846258984819f1c7c16f4085810a00bc83d802f0f7e033c06c83510b7216f44af896a81b3033c06e8cfa816315e40ec40858162033c3df8573010a02ec1b440b1805e033c1ab8c1b0b7a080a017c02f019e15cc56a402f819e3f243df8191012231b405880cf01b21db418f857300a600bc00842239c762612017c6950c72158430087c31cf217642ed85bd04ba13bc08e889b12c220342bd8883099a00ba0c8c0cf1efa033c2b98053002215843418191169a00e461e81b38f7203ca0c8cfc9019d03662b980bb0f7e0da2058c0cf0ae6014c00885610322036430085bd166a13f443089b7016227b20c8c0cf15c633ea06cc0cf0ae6036443080dd00a6004473c85bd06fe368c4b140dd819e15cc53d8601166903663df8ed10f7e0242067c0dd036626a453a80d9138218d406789ea81b3037404280d90ae602ec3df8191184506ce06e808501b215cc3df81a914aa064606787f881bb43a406cc57300a60214365806d01b21eac1a889a913d6396400840d99382064416a8039010a1b2c3d580d913520d7406e87b91c8903764e0819105aa00e43df8573010a1b2c66180d91352014c3158bf500da336c66f8e8d00b603740c0c6f70f8503763d586a90d56119c0df82f5020a03740c04191810a1b2c06c89a90f560d7477e806d13d627041ea831f060d0366042806d13d627041708a750c69034e0298010819f1efc04880858ae6082a000c00900521f8404280d3080204a411780d90002187c2c38589006b1fdc2828558800300e43f0800113421ec43d98a0122b21a2c58288f080030004691896280031f8458287e10f52000444589ba80030d7401481b3063e00e401487b12142255c00083d305aa0c1c1ae87b300221004136879d0322033c4bb896d12c234ec5b9910b1bee00d2067c0390f620d742008dbf063e00e401487b12142255c06780010f66004416a8d3b06ba09b43ce86930cae10041ed910d1bee00d4111426d8f660044014826c81b308bc0428009005226bc50180d9142600a42e0897881b31f840148a030c3e0364852422f82520024117803900523d0c44b422f81a604a401c8381059e002404287e1045e0cac30f87a90b120c7c684432b88ee00e43d887b3002233cc164c2cf1b1a1e742b085d71fa22842117c0d3025200e41c082cf001202143d88029147e1ecc52280110d0a23dc0f88ce9144104a63da800881a700243da8009010a04a406987e10f520d7c68d8da1178a1ecc00887b1005208bc1368223059241c2188c0cb06110b2654b82a58b822802136c561142226ec6c782439c3e284a117c61f15d1034e0048085025208bc68d8243178a418c01487b11de2314485380d310ae3f0a069cef1103a2d1430f80d3108a161a121c009010a29ac094422f9a361a543d980110f621f84014824303e236843d48bc506be08bc7c0802904da159c3ce8685127509b650f8a2104be262a121c69500521ec43f08243142628440e786850f520d7c86a869a84871ec4014824312ee25e422e8b4a848700a43d887e10b82280c4d08a01185a097c4c341b38dae225a094c96913c604a40d989ed1bfe33b201ac6f700721c7c01a86e904560e242ef86450c8617ec2ca403580721f841bb837906fe325c01a8b6483c3133426281e0836725a44f181b319d9078611486b283671a54014896913c607c44ea412992d200a44f889e30f6227bc09486f90d0a17044f2861f126d04a60148039112e11044f640d38fc2225c30f87dd0d42161a042c009112e1b4401480251f3a034c042897e81a7002401487b1004a3e7444b86d101a61ed477140d394d63e7444b86c500523a4c44b86d1005202163da8f40804b225c36886c50052009442787b1010a1ed401c83df1dbe266c4e18ba31301021601488970da21ec425988970da21f843d4831f004a213c3d880851326271458789ac810b00a43d988970d8a1b443f087a9063e009442787b1214233cc0088085113e26044bf899112c20b3437c879d11be15b42b781e103be195c1f3810b0b31021644b86c5010a387c4e14085909e387c12f899a804b1f843d4831f112e1b4436287b30022128432f80290f6a1ec401c90a1004a31440428637013a3f948108b171b7e12043bf85a1019641ba04ec9ef011b13944f840859d4636fc272902112063f4437c877f1752034c4b0402599e6159c7518dbf02521be42728b73169a2602004c08d004a3be40048d16804b02340048a17010a290c526809d00a6130c0d98011226206a480e8025155906ce0468ae3136606cc797808c813b023404e8f2f011a027457189b30367002450b80530022158404281b3148502760048a17011a014c0088561010a290c0d489b3013a06ce4e580b1859a) (ReplayFast.packedGroup 6 0x2240d389bf0f6228ac1dc84bb05f1022651887e9077202243ee819508ed022625f87b10fa609c4044873d0a1a11042c38a0a811309c425f87d30fd206942498a7d180a02244df817b069a06a471e83e100ce382a249c7b11456124c0d2c3b918a607040d244bf8f6228ac3f483b9002228bc25f81c7038a2c9c0eb8e1d02f61cac6218f96897f0ee40d382f9137e12ee1ac849397ee26320ebc05b164e075a23ec7b90f0111de2208a0a88bb11dc513445989262b821edc34d133a10c4153815100ee018418d42b5802228bc23e8011145e0ad44df833312e10ad622e84590882282c1ed89e9063e29dc30e84b30d2e06dc0f382f9097623e439290c9056a3c9a25dd12b08ba11642208a0b07b627a418f8011145e25c41998347137e263423fca770c3a06a43f88de70cee11fc20a895b09672b2c09f44b185ee162223fca77058210cc4ce8f8d21710f6e00883db145d11060088441145d11f64c6834712e111de00885c9145d11760088a2f0dd6269a172c69b05ca1f1222cca2700223772229c0110f4228ba220c5c312e1109e0088a2f0f420f6e1a2897087b31f7c6f288f3010a078a1ebc08500110f161f7843687130d64780436980ae12c21a1c19312fd0cd62c3858908de02f402d40ef81de00044e583350686213c3da8c74868703bc4e58029138e00044e087b506d103be1e283890f7e192c3f58af7137225941a180ef07ae17b4574909881df0f141c487bf0c961fac57b89b90686179c0778ae887af0e241a1847f136e1ee456689b4878b0e241a187bf0c9611fc19a898112ca270489d89b900da26dc6fd8f7087130d0c4b29177137242641c4833513020f1435f89c707b21ee41eb89b722723a6c64b8d2087af0d0c1eb91771372259468d90a887b30f5c1e286bf138e1d241c489cb066a26041a19177211e2dcc7bf8d1b136d0f5e1c489cb078a1afc4e38343066a45dc57485ed05961ee45eb89c4878b0d0c19a9177137225943d583c506c22b0c85443c5868645dc17a8ae9118a0f147819116878b0d0c8bb89b912ca3bbc85442f58f5644dc2c582f50d590e261a18335007e0e241c5c7bf000200a425d43898f7e000489e4369936e0cd44c08965192e3c8a19ac3351382000473d87bf0c9615e4338800b13350cd61b483350712272c571810113350cd61af83350f550e262d789b886d30d0c4b280c321550d0e4dd8965010a00042de89c0866b1b34363835f156a192a085cc950216133402e430d89323d3a163cd5914290aa61a18d66854b17fc2fe874915b234c46de851f0e3e205443585cb0bc20b7454b910109a21f0428a876e807700ec000426d8d8211cc2aa822f097e070c01f422f9dde36c2106c4c50bee17620d4c34d0aa615344ce882882ef1554721810f8dba2c9a080c00b0f7e034c1cb8085021e3fa418f81770202021400580d3072e05dc1708b350bda2ba42c482c7015a3b24856417792da2a744dd410181a60e5c03f803922ee1ee407987c481a7002c04287bf13d6279406980e50352040474a817704190406072800b035204044db420d85c202144f286cb03523bb43df895f06c208bc74a41a9810a27943df89eb05c23fa40ec80390f7205dc8bb869082ef1eec74b4165a16e27aa080c00b01da00e43dc8e3681cb278c00589eb0b8e25a2069c9f10f7e02144f2800b13d63bac3fc8ecd13c61e9436380ed0072034c4db82cd01ca161c2f68f2c81cb1efc775808513ca2cec07240d38b8e334a005c7bf007604040058eeb0232034c4f14119a116046467f40d38076002c08087bf1dd6422c0c980390f7227bc4f886fb1b163892005c1010076002c3f589db01a62f02005c7eb001626144ed8ba313d9040601d80b3136e04044c2816513b634fc4f64165807626dc08082cd01661efc775819300721eec072c30d0f720392080c03b136e0b3405982e10f7e39ec77580950fbe0394186838b0f7602b466240e593de27c437d8a9717a21f0a01dc03b01a71ee403f8038807700ec0798a66807702cc01d80d3012b1b1c0b2809481a700ec84589db072e034c4bc89c71dfe0392069c397007607d48458c471fea21fc82580e512ed00ee05989db072e197c170819300721eec18687b9214200ec7fa88cb13260cd415580d31c9e1c4410687731d7e395c2ff83d907ae16042bd8cdd106620dc321851502ee34c438c85e11e0a040201dc0b313b6064c01c82e10f7206a41cb8979148a34f401d826182d20f64204403b8d16265446785891b6202b450182e916d62abc242803a835317b459a40b3816602144f281a9010a2794130808513120b843b68fed186e41fa0d4c0850352021417087bf07aa3eba059c0850f7e383473d80850f7e38345078053141609b42fe85ff13ca0e5c45b82e11312435477c833511a227dc2c0882701662da2136c085166a2792130c9db142506a684589ba81a70aa46ad40858352021468d80d28127024c18440d381a6098413680d320d615cc02980110bf2034c5eb8ed300721ee4152432b959a00e2130c08513b606a45ee826085bf01648a94261810a15cc0d4805300221fac5828eab01e61ee404281a90fd62fac2b9805300221584069803904c23e1434185c10f3a0b544b2425d801e19348b5413982721a020d4c1a91662097400885f90d222f2c7b8425d8f7e15cc0428b310022))) (q (ReplayFast.packedGroup 6 0x284c09589db094504ae0178ef9198d037602780ef010a00bc3dc812b01ba014c50588b7142228247ea87c30f8a33a461d86ed0bfe0e6416c84ee81bb1ee40278a67005e037481089ab15c63eea06ec7b914ce04ac01780dd13b604bc7fd8f1f0f8504be02780ef07aa00bc3dc86710ce6316c7b640dd88021ee4533812b0f7e00bc06e80b31d9a1fe4688812f217a2954449819a81bb00bc68040b3809e00bc3dc80b301ba3e648bb81b3957a04bc2d890d3112625da095c7b9214233944ed8d9901b730f407040b38182103a017c7b9009e00bc059902102561ee401780db005200240c0c0f319e60ea2095c7b9005e036c0148009010a013c0598cf3030203ba06dc7b5005e00240428e0d005e1ee400490a10166013c07780db07ca33cc5bb40db805e1ee4813800919e60ea451f40b3805e02cc06180db02561ee40a8c14f00221ee400480f3036504ae01780b301b61ee4061800901e621846bd812b01c31eec00840db8186002473d81f10942459c0058044816700bc146843f01b6000405987bf134635ec70640db851a00bc0298011141a036c3dc8a13039e28340298011187a04a206dc02f0f7200a41cb8008805f036c070802f087e07dc1eb402f81b61ee40278151005e0a3406d87b9009e03bc50882431311054606d87b9009e080c07740e181b61ee402780ef02a20384101c001010a3f540c0c98918ca2dda070c0e101b6082a017c029001200bc2ba415181b6013c0a840e181b6013c070815183ee1d4400480850202268a070cc6d063e036c02980110f72013c07783610f6a080c0049131010a22dc5088989141a279461e8bed20d21c243e3879b05ae0b641cd84ef0bb1036e06d8dad0bda11b42c58c77009e22543da80090f7603847178ef3194219640078eef046a0eac0e3837d03020a3a070c0db08da31dc2c5889522ee0bd43dd87b51b5a00643dc807707f203842ce914b02b6084a070c07700f21eec8bb8c77081e1ed42c587b9009e2eac0a8815f01c2084e318884904c2090435782f706f903867778efb0f4622ba06dc04f01b645dc52b80e100f2057c0abc49b0b3504ae1e38a6701a5036e09587b9009e055c06590ef01b6377c2c585890426015430d862902761884008800909d201ec120837d079a0ff488e857904aa1e9420e87aa84ab013c3dc80ef0d7e17a461e8785059a215c184421382ae43bc8b9805b04aa055c87791730f7616242f6858b009e084c17786bf0d4a1a843da800922c60dec0058c9c86f7013c00487b9214203bc45280670b3612041bd847d0df62f244c9447d96d629121bdc7c300110bbe3d5884706c22b0c8b142138b1217b43dc80c30d8e15e4004916300162a3c45a41578b3a167c2979177093504ae09580a70152377c109412b82561eec0ab908d02b61672146c085025109862878f8c826304c42c441b3987a3ffa072c0e5133d013e3dd804e8337262c4fc8e771441013e0278128825f28d450d868b2145013e00882ef036609841aa83e91e1a2b9423e81d3097e360c63687b9051a066c02780df226e11d41d9837d211a04ae095812f0b11013e02791451f4a159c74f85f321f50a36130835505de12fc63681b315ca3c343dc8c4708fa0fa414681ed00f601dc1bd84e9226d0dee5cd8ee906fa43bc1d28ad0851b0a341bd824103da01547d4815102fd098613084bf83660bbc3dc829f00220e5e0798c3c853f33cc07983a9146509863dc87bf03660bbc1308ecd0ff2308c3df8011053e17cc4a184de853f28dc4f58a351fda263a130c1b305de1afc29a84e11b3228d4345897313fa27ac46187bf02963fa469e89a9131e0e5c14f82611e0a34c425f45358d7e3bb2270c0110be61afc0a584df9b9e2cd4072444d987a1f144d4839713d506ce6d0800b0366422c4ed844d133e366c4d7897f0f720aac3c28770889b0bbc1a8844d1dde138479b80c11999113602c888083670bbc6d0800b089a1efc4d589ed10f6196c51f84df132206cc5b944df935621ec797804503e225d42da8952889b36843df86950f7203cc0058cf3089a39ec0318ed8889b0bbc3dc869501e61a442f685870f8a11541bf84df14b10bbe3dc82ef0f6a0024042898900a614d4200853b089a14fe04287eb160a002c4d1444d810a113229dc009226202145088bd71426082c365814b1e261f1a29ac7b50012021450889e506aa322c78642ef8f6a0024042843f05de3fa44f287eb17d600ec4d142ef801202148458e0c80d701ac08540218042008c17745238072277a277c4cd098a1aca19acbd50669134618c89270039025e2ad8eac8127025c04944c3900a2eca260c2d30c15117629f8d7488630d3455f843101be0a9a008c9710022117225fc8050d6912ee2aa916a89273bbc19a42c5945228b43d882c4866b1a2419a44278d1204fa008c011084e27a223bc05900ae3332229c7770ef21fc43988a7d11b218940bd84370cfa0a5c0b08533001d11063f88c5f11d906b616081ac87db1554360878a87d702a418e40af8fe202bc46c86230aa61cc433e84290f2102be3f880af07d629f43c184f087d7154c3f8893311da1e243bd40af8fe2043c3ee8e0b14f902263f488d911c610cc0bd80ae802300445178089134e1bac22942b587d60fb20d2c2c106b210ca0cac7150ab502260448011145e0ad43d040899462) (q (ReplayFast.packedGroup 6 0x2c844f5845b155e140a064c00b005e00e400480c90dbe1edc43e801101be40dc06985f3159a33c471540d3805e00e434183a90e2a013459080110016263c4f58f3f03b60e1c02185ed0bfe21342c3851f08aa13a434e8513166601a407e8374819300bc01c800b053e03cc67983a9206a27b2031c00b00c502561a8806380c603ba046c00b007700bc254400b8002021401d808d0016268c00080850f7e39ec3388e0c8017002c000408d807600040428989005e00e44f2838707a625b41a0808d1a42284a046c03b000202144c489e512da0d04017803907a614fc7d3403b805e00ec3f58e7b0f520c7c04a887b01de325c04680b9805e00e407782d514de2f6c6be8d76812b0004005802f0072267c76180010076002c3f58af71342276c73d87a9063e03cc05c8f80807700ec06480d3000200bc01c80dd00fe338c3df809521c5037601d80c901ba034e00087bf15c619c40f88952819300043df803b019219c45718a9b0b6a3fca064c0dd007600040178039211603bc64b8bc50fbe01fc538896280770004017803901ca00ec0c980c909e60d0c7f689ad0f6e228c2c8802f0072000400888130c8204a2064c03b01ca04640648adb204a00bc01c8001070e0f4c15580d30296458400886410ace101c1a0889b02530a9456640d3805e00e400083871c9a03ba01dc119019200ec069801122c204a40a5812b131500ee072802f09e604bc01d897e825f00bc01c800101ca032403f89a51a7a00047f680b91359034e2e7802f00720004072838707a60464064812f01a6262c51089cf12dd04be017803901ca0f4c077913905aa04bc5378994825f00bc01c9139000203941c380c90256262c05c8c4f132504ae017803901de23ac072c12b01ca0042095c98502320324017803922c204a44f38193133e052c4b4833101dd04a601790c5167e2bfa072c0c913c6046401780390b9e333c4f380e5192e44e41fb40e580020394069c0010f7e00bc6078ccd00b2305406987bc823300046e58129023200bc01c812b000104a606481f1005e04a47b784f28233032418f8fe6819300043df80c902323bac09783e506823fca097c9790682265208cc0010f7e0324775802f007204ac4ca8a3f11a2076c34188cf12f20e1c1e98119169e41547618d9308121edc16284fb0bda05a40218427100621340c1875d04621ad41ba848b0e3d04ae1c383d31a420f92094c02f047e00e208cc0c901bb00043df800b1db1032600086730016046465540b9817200bc01c81f10192303c6668059182a034c86f80ef1be60b5444840d3981e33340e3870106a2052c351817d037a0bb411c819d0cf207ac03340c9805e00e42278000817300bc01c80011df2276c3f58e7b0016023407787b7160a00444b18fc71356338c4bf88a31342267c46883d3159a2abc2fe8eb31005023673d8ef9005e00e4000830307be2ba42f6802f00720b543df8acd044638aa031c029005e0c0c57485ed1c5641040148009009f00bc19540458f521e941ae8ae90d8e21a489b402f805e0114031804f011a01b4473408d808a018c3dc806d011a25dc7dc896a811b16c4027c04500c6037405c804f01de00bc3dc8a1b146a263c345806d208627f2031c02f0172037402787b92142023455e80630bd1023605c812880c702e43da80090f72018c62c80c9011a180c0698ecd0b623e7a069c7b500121ee40318da501ba013c07782cd19e60f943ce83230ad615a47f98aa301aa15ec18581d50c15023605c87b500121ee406486910b5a2f5c7668a00808b03740278063008a1ee44f780d3001200a404640dd8172011401780dd00120aec0b289e681bb018c022802f0f721efc069835f0af2218460d85a48173018c000800b0fde30b43dd8011005e1ee402780ef0172159c8a340b980c6013c07782cd0f722e64000806300162b0c3f7804f01de00bc35f8cff028a398a031c0dd00c6000402280b9133e1efc24486711dd5037602280b9009e1ee471b80ee8173018c3dc804f01de346c4d68ed717ee25fa031c063005e02e45ee806d1f2502e6017804513ce267c05c8755209102e602289eb005e279c0318011190600a40048085008a27944f587b90d9630f477680f280c7011401787b9009e018c4f889ef133e2ff457184e480c71ed43dc806318d602e40e28150819302143dc80530a6d02e6027802f0f72428455e85e906b602e4636901881731ee4850802f009e03bc05c8e628167066413140638012021401787b91db2268c7668ffa808b0a343da804501661a5470687b9016600240228a1100c6014c59b8e7b2261018e02287b90166013c14684d4808b011401480090f7202cc34a8180808b02cc34a8401005e1ee485080c900c600043da800b12a62f8c022406381661a543dc80c9029e037400886830f6a00240318401089904a601790ce81bb02cc34a87b9025103263dc90a10166013c07780dd019104a63da902681bb3f1400040c98f72013c01785e9104a02cc3da8b67001102ce094804f01de037409580b315021ee4079802f0f0a276c68040b381ba04ac3dc80f322ee013c06e812b0f7203cc01780411f3202cc850812f036502ce02787b901ba03cc0208f99005e276c0e780dd02561ee407989db009e1ee4064802f0b5a33d405941cfa17a27f2095c7b901e602140178a110df6) (ReplayFast.packedGroup 6 0x2b3c0e980df0e9e166c31b8f9b0f6e01160088d3108ba0112048c7b70cb201ec2928061190e3f6a034c7b70021018e017803901de0f7c16a800700da011c4278d1b1d9a3fcc004808d00c638ec1f24063805e00e407783df05aa001c0368047109e346c7668ff3011a38ec4ca4047811a001c0368047000e024476c806900c50236003835f183501a6003802f1eb600e2031c007005e127c01c4047805e00e43df80c300020762014c00700da00a4003809112a500a600387b114d60aec62840219166001c01089fd00522f741ad884f14061eac0048a9b0e9215e44c3803b1a62117401e8011008b17cc01780391b7a18142bd8ab10e32176c1b58e130e3d00f6003835b09d500ee31b863920ba0042014c02f0072268400380290fc6000c0044029805e00e44d08021000e1ea41af80ec8043001c01780290071002e003802f0072002c01089fd0053000468d800313410086003806d00420d54017835b178a0d7c83b80388043001c63687a9156a1fbc7ff400b801621b40038a6b06aa31b4004806d0b6213f2005c007001600fc436806d00421ec41c5884f0cbe16448678cd7218616c44b0825f12e90086003806d01de45dc004802f00723fcc06a84f917b5002e003835f183621b2003c03d00521404014800b008e001c01780628017011401d804701de0c84017803907020f3c0038bc505d2024c010803d0052002c0348171198e15cc3ba85690d0e332a01dc03b0052002c868403b808e001c017803b0052018e0058d90807700f4022802f007200ec014800b00060024663814d10d901160038029134a335c01e40298052018c046402980c6011c014800b0076030c3fc804480c7001c005802f00720764031802900161b4442f4063808e00bc64b800b000e018c1ec833d1f59018e017800b000e011c01c8c97178a014c00891110d062a0a023c007001600bc01c80471e5e0762023c0470ae60232023c03b06ae018c003803d005e00e402389a313ca37f44b6407589920202034c3d318d1018e01d8f2f01a5013e38f808e805300bc0148009000e00f401d804f0202347a027c00b1fd100ee005803b000f001c027835d00c6011c0464063800e034a027c04f000e01a4004807500c6002c06e80b9005e339c0a586bf11ba3eea03ac0690012013c01e800b005e00e43fc87a9160a0c7c0778c9705aa0c1c04e81dd18ce2582034c02f007201a407782d52272001c01e8c97060e077468e4069807a013c3d9801100d2001c01490a101b237fc0648f6d033616b414e809512d501a60468007800e2b8c560800700ea00a48bb806880eb00fc00380750716039a03ac00b1d9a039a003c04f19e600f4017803900ea00440038573010a17bc2b080090052428407283511e5e134479e8183124e389c0ae87ab07f609dc31c879d05ba302455d8d430bb203f422285190729039603a8011000e158402780ef19e600bc5a6803880eb013c005802f00721ecc571800912be03cc18f835101de325c16a83071d862c92003c5cf000e2b8c03a814b0d96036602790a106a2173c679800b005e1adc35a81d309022a44713808702ba19642cd80e3023101d60278a1113ca283c4c48075005242847a68a12800f2b8c017803901de0b540278cf3094244e40728985113e26444c983cf01b242844ca86f9060e077c65f856d0ade001c431869908c22ef2072c02f192e44e401780391a0a03ba027c04f01ca1ec4034c00900d2021480040e5809e00f40728ad480eb002c0178039001244c40428acd13c9013e0278ae322ee04a403a80d9805200bc64b8009007203bc16a9139007a29bc06c4129809e039600583510f62257a03ac7b10f6e01d4004404f8f62039401780390f522c1418f835d192e0fdc3db804f0021039600587f901ba0394023806281cb1edc004803d002217cc0178039159a416c71540b9805e325c89c80b881bb00bc18f835d06a2018c64b80b8811f19542f885dc81031bbc47086ec80eb00bc01e80110be6364a027c009007a17cc027406980120214005802f00723e0c6f2403d807a002c4f580e5131e00bc01c81d906a223ac077403d81ba002c01e8a1b00d228dc014895f216101a60728069001627ac4c7802f00720aac519803d14360f4c06e834111f6456c20389a906fe01d45b2819f0402074c548859307c243ba034c00b007a286c017803913d60f4c06e80e5131e0d044618695177228dc6af82ab16e61dcc203840d1cc23adc27a838702d21c6c3458c2703dd00f600580e5131e03740348c6d13fa00f44f58341005e00e40948a371a7226a4150814b010101a60178039001627ac1e980dd01ca263c1a088c31466076c0948a371abe0aac58b8b730ee61034730808f0a2e05a40344129801600a44af8062823323fc438801c81cb002c0728119008e306c87240478016011a08cc35d005e002c07281190012030c0e84119801600bc01c835d000626a2072c00b01ca286c06e85b51e5e27f2072c00b143600bc8ad40dd801625ca069c00b19f23fba064c063053a0d4406489e300c6002c06987ab0f521b5c6ff87f881a716e44f240c99a3a02544b587491ced0256017803907a63c8a031c08d00c61afc01780390f56002c04a81d8811b002c105406380520024042800b0bca00a40468063005e00e4004800b019242cc1e983270d06))))) (q (q (q (ReplayFast.packedGroup 6 0xdbe04a80c90fbe3b1a1aec69502960d741b2c7b50a450d7606a83d301ba033c382870301b20d7431c87590eb61b8c37083650bea156c2cc80fd0bc21e6c1bc435d81aa0f4c06e8639019e1c1438186f90d0a03641ae86f3009e08ac11685f5011e15f41b68853012605040b983411ca50d7606a83d301ba18e406787050d0a0364374836f17060d742ea837905ba0b6c277435d81ba18e406a83d306de0d9c2ed835d0f390dbe3cd85d706f1013e37985d9045a15b402743658eb21d6c37085dd01fa03e42ca4363970603e486e435f8e0a1a141af879b05ba0b6c27786f306c30dbc2f0435f8e061c142bd855b0d0a0dc41b986e9045608b407e871f0e32166422b848308950d7629182db00110d6e1ad84cd0bb10d6e3ce8d4305b61c7a1abc9f110ba27ba1aac0cf01861be40424351819e1bec06141678a560bd20a1c3d101fa0dd41b984070812092c116879b05ba059c0a184ef0bc10b6661989a084db09b4117872f094d018e50e8a9705b213bc031434386a60b0473589d108710cf6170833f0406000c4be4339859e0ba2198c77109ea1dca196c0671db6003a031c79b00c507ee37d81fa8657173c32e43278b9e18c2191c5cf0f790c862e786588623173c319430b8b9e423200bc5cf002d0c162e784e685eb173c27141158b9e0452008c61700210426084801085df186400842ed89b2004216bc65300210b2e3248010858f191c00842c58c2a004215dc61300210a9630880108543183c008429f8ca2004214ec4dd002104963d9801082471ecc0914005800a049201ac8c500690a3e2f98acc851b0d6423f427780ae3d7a139c0571a15098e60a855c84ab09cc723424d8d8643fa106c5610419091e02c88e880671b04019402380462002121c34d0b7504d61a78eb08097012c09a423f8fd2093211ccd71017108c680a80848447189c57542138e52445a105ca7d1e8d080e6a78522840334d404a41f79e52033a0f8cc7b0109078e6e980e483ab17ac00841d18672267c1a28962839f428406180cf14f202120dec315069a0d4c0ec4001800237120d9c001058d048e0008122833b00041c7419b800220420ccc0010609062e0008a9483030004554417d800223320b8c00108410596000912682a30004420414f8002441a0a5c001048d052600083f4828b000487b412f8002404a096c001218d00ae000802a82570004096412980024182016c0010059046600090f882270004788410180023f2a077c00115f503b6000836281d300041b240e780021fd2072c001132d03760008a3881b3000446940d5800227ca069c0010ff5033e0008a46819300044e440c38002292a05dc0010fe502e60008a4e81630004502409f8002288a04ec0011429025600089b0812700044bd409180021b6a046c0010da502160008a4080ff000436a406d80021b62031c5d90bbe052475240538002244a023c001065a272488c89f2808b00046b4403d8002322201dc0010f42449a01cc0011f6500a62a784b8804b000460c40218002078a005c09f099a131406740098002234c4ef8a4701fe03e4277400780021fd401a40018012009400380011a36002c73f80250016128401481f500421b5c0008039000e346c00485c7054100e600580070002346c01c9175001100e600585b5001100de1dc802f9ae618b2010c007180e0002004c00700020d6c01087ab004a00a44bc80070002346c4b9889b0e92002401b803b008900a60038001005e213c0128001000e25840148ff2806f0094000803d1fe500be00380011a36002c01785c7131d00be003800106b600843d480251a36002c01b85c71ffd00a63638830804b001c5ee80008043001c4278000803722743ee4001800e00bc01c802110c200044ed81d88003008400387ed0f4a001c000802100a6218401780390036183c0ec401b8002014c3d9800b094216242c3801b11921edc7208894804300043db80010042014c00584a1000e062c0898ac28043000401087b3001200bc01c807f1351008600087b30012002c250802f0072008403f8ffa80430004029800b094200840898b3b226d008600080070cbe014c01787ab10be0d54165400180020084417800a804300840008fcf001500860008007004229ac83d865f005e00e405880010016171c7f94021805e000432f80ef0022002c2508007007244dc5748df310de142c065908308f215e401080091bb23b02010c02f0072001c55a831f17b50006010802500022834003802f007200a45358aa120f63ffc2bc8f5a805300bc01c80ef07be32ec4d4800b094225cc89b8325062237ca000c029004200bc01c80010006268a014c0070fde002c250802f00721ea43d28da115d20d7c89b8bc50c3a21a4236909b20ed009600580251f0200bc01c8003000100967e9800a8043002c04280010ae61284105400b8042002c003802f007200943628ac3005202ec07481d8805315e400340258016001c0178039004a21845ee8ef903b100960038047005e00e401482bb109e00940ec4047800e0d545358e73005300240428e0c8017001c005802100da00a404680471a36213c7668fff007e018c04a8e27159e024c0e980df0e9e166c0488fa4812b0234003803f1602267420b8edb092e149484f859f190e32147ba4093800e213c0048b67118e1d2404683e51c4e) (q (ReplayFast.packedGroup 6 0x29a031c09b00c6038205ec54d059619f2031c09b017a018c1c541b18b8202c20c2c0b102871704049407d8aaa2f82031c35101e61b0c03e809d0bf2158404d8367005a033c37b80630fe20b047018b1b18020ecc208821f02f643f2031c7090192036406a87c70736095c4168062825b1b04090c5a70161032e2d580928137033c06580b90e0e1c240ce852300fa027406480d907be048404d80cf0157067454b409b8196052c04d802d01561fc40ce807d013a032406786f70abe027c09681b1030a0fb4873814283631bdc35486c306f506160ce80c909fe050e16385230126050c15290bb03a9050e1ef824d027f38ec072412d805a01f404e855f013e0b1c04d80ab0fe205ec162867a824315846c0879d0d261b9c38f83788137026c04a8523019603b600180b8819704940ce807d06b9026e0ce807d013a026c0a5818b1506049204dc5230dee02ac04d8aa701c902ae0ce807d019e0d441b080b88137051406a407d813601f419280ed005a1bdc055819d0196071c0df8eef1b5a04fa065caa702260eac1d68c028157026c37b80ed064a01f406a80c9154e039464081dd019204b4183409b819e1bdc01680c901da0c9403e809b0172035404a802b0fbe032416687090d2a03641ea892b0c6a41f40c2840914de04840d8883d0ff9026e30f8b550b0e34dc23a8137049a0dea03ec32501aa03b4064802d0dee0d4405c861f025a36b42c3847500fa329c3da8c0f027e148c0ce8f090126011c02d81bf05f20c245ad81130422032c04f81b50b3a08cc033407d864a0d4405c80cf018604b406480d5015602c406c80950fbe0b344958b430f6a0494291838114b60dc403e8143013608b4261432581da00b437b832506a202e430f8f4511d90c96076802d08ee1bdc076836f0192024c2c580ad0cc2025416683250d5e067c175438f8b6a02c21b7c0ed005a02ac37b836f0192033c1c7821f06f50e5e85c8676872b1fc415f87891dde2a1c601421f8fe21b0c16088890082300414a821e871f11d43f886a507160b04444824d18020a5c278438b8192033c1bdcbf701c90dbe016836f01d90dd62da809e86df11d414280b91e6202541d982a38006148a0ecc325012503b6055802d0dee052c0c583550c3e2d543da8125033a03b4476855319d2027c3ec85871b8610b2076cb550c3e1f942c480ad01da03be13b8ca681db0dfc1b740ab805a1bdc055814b06aa1f9430f8b550f6a15542c38589026e148c23780a111da1a7c06a814501c902ae016826d06a2376c05c404f85f60bfc0e280ec805b02ac077835d01c2013c04280ab01de076404e80dd019e0dd4151802c86eb0374151837486ef0dfc1c08b8d01290dd605c8601030100b605c83510c02096c0164361854602721aec1b3019d0766077809d019e02ac0ec85231ab203820ecc0cf015603bc04e81d90547356409241d981ca0004077809d0156037406780b901b218041518a971a621c2a07bcbf7019103be07b80ef0171070e0ee9038837311b435440f78f6a0d74291804f010a35cc0ec80f700790416447809e81df0d440278361010902ae02780850dee0084055803d052635cc05c8be906a102ae0278085015617b414940ab81de02ac0824117812a2cd406a410583b2148c04a80d50f6a2cd405c40bd8f6a02e2055c021009e02141ba83510dee2a9c027808506ea0d441bb86c3019e1bdc04a82cd05a20b4c0648aa50372070c055805b08ea1aa2055c0d9022e095c2e5843d017a041405580c700a50dde291819d059e1d2c04a4375809e021405c80210f6a148c0ce82cf012a07146b991091e8a329a193c4730b0e3c7463b8d730a0e016419343638dfe1bf428f40ef809e021407780c9059a0254010835d1ae602e41a883618dee048a1aec04f0526021216bc34d195e3d1435e4293804236c401e40ef81de02e41a88093009e021406e86f70b7a0274091cbe9007903be3cd804f010a037406786f70f6a148c1678095077203bc09282930fba1f9c06190a102461ba41b04293834e07140df8af5069a35cc47e8e9121de1342123c79b0c72176a10bc7e70525058616b829f001d013e0b0804e842b0cec049417f8b7a024a0b0c5730041013e34a814b06aa02741ae87b50a46049407780cf0d0a037437b800102c205fc1bf83b9012a0b3c3ce87050e061a1406c82150bae174c027421586ee1ba4116808e839b1e742b6837310760dc20bfc7b50fce1a5406787dd0c522f5431382bf02fe01e403b8ff115f23004683855720be1b3c2c580e517ee0324121894b039905fe3f387dd17aa0afc31487b50a4604943428695042a01ec615821702fe006c5af8353012a01b41678edb0f3a159c04f42179142336210ac7e70fba2f5415f86270c521ed409286850d2a003c10a8217013e159c123835f833a1e7210bc2bf0b3a166c10b80e517ee0324123c99d19b1085e0078e6b0d3e12ac8bc4215857e1f9c10b855700da1e441298aef0522085412341618d2a052c1aa809d06ba04943f386f702c21f745ea82bf217235e419041618d2a052c1aa809d06ba049400087b50a4603bc3f380cf01ba036437b837f11b2088c0588375064201dc0af8ff102c20dec74c8eb501920f7c1b1835e86f7033c072806d17ee30040648423062d0dd685c85470a660b04036842a86bb1a540a5835d0249) (ReplayFast.packedGroup 6 0x1bdc00a86690cce0184150861f0c3a3bbc0a5830504da02c405280b3813e033c0008892814b02e406a80cf00ce0acc3c8800105220a5434586b5166a120404a8cf70b3e43240634061805a005433386690c6e17b40068063019e036437b809d02760b1c033856104a6057c593862304920acc3c8879505220a54345831500c20214381813c80c31b0c360806101d20294059415f8dee094c006814b0172060474f82911ed504ee01680150cce19a42f6800d01aa057c15d813a82bf033c345809d013e157c31b80d90dee0cac7f8878b0b4e02c4360814b010a1c0c382813d8f6a0d6c29140af80b201541884015802a02bc04f80cb013904ee05c8acd01e3038429140ed8aaa05c2059cca7060102be06780010b3612045d84061a19207940744015805a1bdc30f86211dde052c13680a70b36126c06b8dcd0b16071c44a400d80c600b4078800d013a005430f814b00c202bc13686210c3a1af42ce859b02ea36d2057c02d001a027400a861f0296029e136804480c300b4006809d002a3bbc30f814b04da03c43f886f70a9a341c298859b00890056006809d01e200b403186f701260054053806107de267420a841f0a9a2d5480d814b0a5a10140594061805a029c0bd87f1001a0274078806107762772030c02d0fe2003404e80f11cfa052c030859b0cee36b42a6849a80c302bc01680a702f21fc400a852300c6018400782b9086603b41a6809480c302bc016814b014e05e4006809d0fe20054291806300f603b404a834d1fb2069474e8061037e236c18d40af805a03c43f88677005a052c3f8800d013a03c473e854d015e36b40ab40a781e200b43f8867a801b00b400680f10fe219dc0498555036100360068573005a1fc403180cf0dee029c15d8b270c46189415f813b027a024c0af8433063e0d4c1a680e5012a02d40b886c1010a06ac1758163859e0d920afc68b0ae60fa41f7841b0a46057c04a8af5034e070435e8d2f00c23cf418c415f8ac2332a09ec02d014e2c9c15f8063001a03c43f88437201e267209dc7f10f2a30ac33a813c814f04ec053415b854a0b1402d413b829600b437b86c10fe215543ca82b91c0600fc5b183ec801b03c401687f10dee00342df814b014e15543608795085219fa053c57302e1003609d802d0fe2018c37b80a7001a0d4c16081219c06010423d8c00814f0fbc2098c00801b04ec0318121005a1fc437b80a70f161e342a682b90846003400740a78dee00b4031857302be03941bf8ff102b60a5405380931b8e148a0adc0f1005a056c007413b827615cc360817082bf1fc404a834d035224fc61080a900c1056e3f88e1a827703c401687f1029634b446c412181e200b4057854d02424032096d0bf0a5a1442090c6f7005a02bc04f813b024204b42df814a824315343f88c2b0f160afc298805b0a1612d409040af822a00b404e80af07720ed40a5822f008902be04e815b0a4600b404a80af0c3e03b2057c095013a056c29186f7005a018c07880af11da03b2057c0af07b9056e01683b30c3a0052057c99d0fe2100405788d91a2a1dac2a984410152109418a4147871e024a08ac573004903c601680630dee03c408a814a827b267421b41158fe204f403383ef057239ac08a88ed0fba154c3ca80a900da0c542128e42827b024c3da8523024a02143f8813d133a0d0c19580e502f2057c56e8317012a0c7c16781ab05ce2e4c1bf8b55013904f604987b50a461fc42a690b90a660b0408780e51c3a1f7404a837f03560cec58140f1805a018c37b80f10212011404dc7f100ce0fbc15c811511da1f742a980a901360c5208ac66b0fae10da084c7f10aaa1b0466f8795028e23b2083cff1065503c601680f10d82041c02282c702e2042400a832282130b1c1588322820f00b4033804481e3018c37b802d0fe2041c05c80f1001e0ae43ca81a90cce025400a82a2820f1534299878a81e31fc43278ff107da0112059c7f10166386c4ce40b381661fc40788e1b001d03c63f881790cfa058c2aa80df06ea02c2059c0b31d96003c08a854d1c1502ce3f880b302f2042457e40b38fe2003c2a68e0b00b634cc76282bf08660d4c0f6831c802b005407040178fe206b200ac6f7042e018c0a5802d002a1fc400b86c3058239ac60040178766154c3f88017014e02a4033867681530ae414a8790814f0ecc786809b884a379a00bc3b30fe2024c04f809b0572005c58d409b8766154c3f880a70cfa05e4214809a814f0ecc1f487f1014e108c3cb40a78aa61e4485c876a802f1b041c74015805a018c37b821702960fa43f88093002a10dc0bd8179002e0c2c1be8237047606d200bc3e90fe210cc21b817902f6026c00b901b0aa6016c11a8299062619bc3c686c1016216d42ce809e802f01ec5cb8291063a0df400b80a881371fc4194800f0a4e03c200ac02d00c61bdc10b814b01360fa416082bf0572029c00a81c904821aac1be878903da382c18e806717350056053817b0572026c1f4809302b6003c083837d027a02cc00a83950d55056e3f8854d1c16019c299809f07da0e3a053c09b05820ae415f83e90fe2016c2a980a7036a0df4185815b213906d602d8cdf0166300c0b840a783920904357837d03da11ac1f5409b87d21fc41a683a3158a100c21a843305f6071c0df8179057209041be80e1002e))) (q (ReplayFast.packedGroup 6 0x52c06180c901aa01cc1ea815d1bb602c40b180fd019205a63da819d121d058e6ed80451ae634dc0338dad017e074c01d415d81aa01cc06e87b501a6148c017837f0282024a0a5c0c901aa01cc3da819d0f4e39740ee80e480e705a40398223007901ce0ae861f096205a402b8059063e011c03982a9014205740b18ccd008202340a5822103d223020aec61f02d201cc18f82f902ba0aa20b4c073063e329c17d82f90182016c0e082a882c7187c18f87e502c6329c17d87dd018229f20b1c7e504ed05760db84b282970104046822480e7035403980e50682024a039c31f008e01cc7ee8bd502960304111805a829744b417d40738296027c02380d5012601041a080e51fba2f543da80d5008e01cc049834101ca030418f815d05f23efc0db815f8966016a0aec0d5008e01cc049834101ca0c7c65383c302ba161a0aac1e702aa256a0aec469096630d40f381558632086c0ae828907f501ce18f82fd05f609bc039414b8b2201120a4c979169625da0a1cbb3019d04f636f800b01b21bb40f086ee822f045c1148e6882732c9c30f809d057617b43f2868b013604e42aa813d0f6a092406c8523033a045c31b8641013e1c048b5413d8d160aec30f813b95060272087c6af118a0bfa04dc10f013604e630f817081371f941dd809b027629f439883bd02f6058c04a87b5033a06a41a681388277387410b8095059e148a04dc0930fca1a2c09d87b50e56049429188ed1c3a1f742a98017012a039419d8ce91a06027c064809b085904ee04286df00161a2c34c84550b0e053a087c6df0016043c09d8a7d08a605ec0bb413b847e039470e8109012a2e8c042410f847e00fc2aa86df00162c9c2df810f057e1ccc084808502761dac1488275033e2a2209dc0850dbe002c29884b708aa3242040c523019e002c377822b0dda036404084cb00120e146a9819a8273016c09c82fa825b086c10e86cf008103fe790807081fb31c404f40f981fa03e407f855b0af61d3461d860b0d1a121435a41158f72002a063c7b90a45018e0318ed503b20252043c5f901c1018e76a80c880c30e941d38ccc805b0a846d8400b8dee033c016806300160d541a880c301721bfc37e8061010e027205fc071181e43241198ccc810f376c05887b50a46049485080cf0c3e036434585871a6e36b423a88ed01aa2dac0438481090a436c01a81830fa21c7c6c680951e122e34048406180160d4405c8365019e002c030809f06a202e4345855f01861bfc06c81250c82045c54b8b6b0bf60b7416d848d0b960d8a030c02d00c219342cd8573092e05c2030c06109022dac06740618dee018c005835506a206140168033017e02e4067868b00c204943da85610a46031c6108ccb0129031e2cd80670b3e1fa41898287018e3c6421c406180160d440c280b90f6a035429183d300c1031e6f6831510ee0a1c23588d9086502fe0058063214215cc06780c30dfa0d541e68149133a148c06a8e0f00c202fc5b0837703a6024c06390970129031e0e2834f208902fe05880c316d6121c06c80e50556024c1a0840d1cc205a40f740618016428406780c30dfa1bfc1aa8063005a197c06c86f709422dac01980e505561dcc04985170a860d044398e610ab500ce3648be70b3e30c4063401584da16243808dad0b363b9478a849a8017033c031800d002a00cc37b802d00c202e405f87091c22018405c80d50606033c06c8637058e000407a809d036615842fc8e591a861764005818f1fd503d6163864d00ce193c13685890b0e36b406b90db03d60c8c21781bf07e502fe0168033022a02fa074c337012502fe053809c80ef2a9c2aa86c119b60a2a030c0cf0d161f943ee87b50a460004092807700c202742b080bf013e1e7416780950b4e3bdc05840bf8fca033c3ee800100ee1c047a9867a80c31f94136808700c236b45ac4087820a02c203bc68b00ee09b405881050c9a02fa03bc7e5024a1ed429187dd03660b3c04a8ca70782154c0aa40338dee00b4031800d002a052c0198077012a1f943ee837f019e021438287030d16035406c87b5024a148c1e982cf039901de2a6807b0fca1f743da8ca7077e021c03b82df058601b485c812d0f2101de2a6834f062a0e5c2a6820f01e900ce37b8015029600b43f287dd00c60034019800f0ed601dc65383bf0aa61e443c582c30432083c55b815d062901de37b802d001a052c00a80cf0d16025403b87b5017e148c0928ceb013d01de016814b0dee00543f287dd001a04f2019c063005a052c37b80150fca1f740068077006603a409d814303d21f94653834f0aa6094c18a41438dee1f943ee813d86fe03543da8093012a148c1678ad7013904ee3f2808501aa039403682df0762329c29188fb012903a63f2855500ee1f747a98680806700b40a58015001a1bdc01980bf8fca1f7469b8587026e018406b80a10aaa12b424740619a6e04dc3f2859f01de05d2019c02d0296049404f832b017e051a00ac02d002a00cc074800d0c3e1f940308170822f1584106835a81d300b4019861f002a19340124033805a0054074864d00660112074c0cf0066384402240a582860272019c00d029600b400a854d0bda018c37b826d030203842f681810d8201ec05780a500660b0c3c78531007e12f2052c1170171018603c84ba802b17b40068063005a) (q (ReplayFast.packedGroup 6 0xb3c6398124811f01ac08090a1010a00243f4861f1a6e023c58a8223090223b46058d96820301ac080809d00d605fc06e410180d6042c3d880cf0016037406180310201042e010857300d602143d880cf0016037404a80c301b200240998143094201cc1f483ef133a148c76d81611d7a073c5a58fbd045a042a0a1c06b010a03740618b47016104ce03587b10316033c0058591012a030c0648ac702661284092800b019e093c06c81430ade15b42488b6110ce077c32b413380d603740618101908602c2044c7b5020101ee748887680d70224010815d00d60224004807b0772068457a81a7069a00dc65781bf024a1f3461f86bd00e20074048832708b23ba409983da80f701ec425407f806200f203dc06b0112053401e406b80d60224744406b811207c4044891b001202240ae806b034e067c3d88177007e1ed4679807f03062c3403d81970379060e4ce869d08aa2e8401e407b82ba05dc03f803f001201ac1a681a7077202240e58877003a09a406f83db00f6126401e849d20e905de044891b0f620024044815d00d60ee457a862f00420d3453b80ff15be11a44ce8ca1061901ae044806b004105264b6833f134501ae04481f11096022448d80890f6205dc2b9815d0012060c2508073133a0fbc76d816103fe08042e48977029229b47de86f9208e09ec0354183811200f20bbc97304a226a2039c00906a630d44ad807308c9057686680890042022401e813d025300241118a76811304a40ae81171096057409480ed011105768668129027204f2076c0090fd2187c6ed858704e611d4076412982ba060c044802502ee1894094800915ea0d347488d2f10ed05de0c1815d011205dc094c7b5025105de00487e915ea069c1a68e3f1c3a30140bd8d2e8253061c83f81290b86064c4b14089804a05c40cd800906a61fa40bb86770c46022476d899c83370024735806682ef00241a985490a9e05da0c7c0090fd20ee47df8e6b164e019c70e85090ced060e0ae818301de212a0c3cc4d03c5060e0ae80ef0c3e00243f481831a6e1c040478edd1cd6003a0c1c0090c3e08c402281830b0e11bc47641838dee251a0bbc99d011105a6050804482bb1ec4866813d02ee05a400483b906b2057400483b9214233cc70e82fb18163a4469790db09021ad20bbd0cd027a05ce30f80091c3a05b61308a7682d34334012813d0283187c00483b906b201148768538827b018c3d040778d0a0ce403b8698822f045c09cc0090772253a08bc0090fd20ee40d3834d038e3e5c0bd81d6811f161c1b4808f0cee043632680d71b2d03be69b861f001238740d380c104c2446a076cac911d901de37b8cd4806f00dc004c0770012008203bc7b1001201dc04e80ef0fca033c09c8001024a1ed4291810d0c6e03b433b410d8ac2033c345800b01b2045c3ce85fb05b60b7409e40778f62028c077810d0e561f94004807702e104360048f7b021a03bc3f28009028200942e187010cc625d42aa84bb04ba19344bb875316d61e8446f8481063e0aa40e9859f062a1b3c15b89d70f2504363d890230219052e0ce836081df0024077814b02d20354061816d0f6205dc04a8365059e05ca0bbc00b0e9207cc040417386c2033a0b6c7b102d2043600480cf021a0d820b4ccb92046052c07781f3014505562a7847102a903a607480d482bb057417c4163858e166a0aec1c1164d0126198804882ab0a74288414b8f6203bc00487b502aa035406180850316148c0a58095059204920a5c00901de1ed40aa80d503160214850809d0186033c00584a10cbe0b847e8877f16a2052c34d415581463cd4250865f02aa27946c489ef13e20d5c4e68b5116da1e847e88a790ede1dc428a822b0452150c0fe82ac82ab128432f81411d7642d417087470df22d445b68d451fa2052e53c876f221a14540c381ae82831e841a2896c809301243b940fd838a0242077c00902e1034e16884c0819b122c263844a80131ed40698009019a035404a852301ba37f404940d3801234dc3da80ad019a035404a80930a460cdc167838105d1033600480a383a21e82039c0550669002600480730f41023e282826280131ec4004402f8126171c06e400981aa002c004808f17aa0efc01780c31f7e03941559047019d00be039808f001217b430f82ef17aa0efc6b9808503163efc07280dd01aa024c3b682490f6a148c1e9863902e6033c00580d90002076c20486ed070a05b2004c009011e035401780a3077e0f0405080d5011e002401780a3019e01040668085075e329c06180d51a6e0f0c17984b302aa1dfc07240cd994e0ebc39a847509da1632051c0cd03160214061800b019e1dfc05140cda142030c0058b8d01032dcc072402f80121f9407788e4801300f404080090186002c04780d501a64284017808503162dcc051c0e5179e4422040c223194d002601e91330316037406a809302e601cc3da812501aa148c1e980cf001603640008589084e14e420486ed015a060c1248385099a13bc004808105ba15bc06680a2811f1ec407e808f0c3e002c4a38084821b1ed40ce408f81ba023c04f85b10125023e04780c901aa0f540398168811f037406780c901aa0f5407e818b0016036403986370f6a04940ce85231cba024c0b983e7028210341c1838504fa0434378818d06da023a07ec7b1019e) (ReplayFast.packedGroup 6 0x23e004823881131c5c3e282590d35017640d862102f60e9c02e8ee680d739ac035401d8fe200747928e0280f3004c870876280db01b403bc7f10ec61e2c3c6854d006d01ce00e8eef0c3a1c8c15f8073023629743b140738aaa328c00e406b80ce166a02ec7f110f2019a006c17b001900de15c800e80570024015812b001200ac706802b0012170c7f9402b804205c40158037012a03a40158037012a01743f8802b00c60c7c3678e0300260b04012803902160314138876312b62ae4140899c80bb0854072402b805605c201cc2c100261fc41a9810b025a07a45cb80671db500ae02e8037010a1a0c04e802b0aee1e72015c00900ba00dc042809d012a02e404980b516f60394035802b1cf201a401c406b8d062e7c701405d806e0174042404b8fe20fa4701801305820d4c595804b02160a045cb405d812a01ac004805d013a15fc05c8a8905c61f2a035c6830d32025402ec2cf022a148a028c3e90a4500de01b81490f4100de6bf81711a9a00dc3d081d1030e380c37b868305c900de0048daa803b155473e86811ba2019a00dc2c70b3900361d3810080130074004800d0fd2006c01b805100d61ec406787b5022e052a028c00900360ee4006801d0e56042470e8b27038e043a00dc009001a0074028801b050a03b200dc00d003a014430f801b11e90146028806b012a01ac09287b50a460b3c3d8835c80a3007400680090e5604240b8401d801a006c02e87b100a2039406780730186007407780759c3e032200ec0510f62049406787b5013a148c2b0801d20e6032200ec00d00ba01cc00487e900362bd41a68e3f02f60072039c00d0f62026c028c00d00ba01ac028801b00e6003402e87b100ee01d485a80790b862fdc4b2407997ee26ea03bc00d00ba01ac0048e1d14fa05ec721817080eb1894004801b15ea0d3400ecd2f1d22343c00e405d80ba01d404a8085001a187c3da8523059e006c07281ab01260cec539858880eb003402e87b1003601ac03b8991147a022403a901e80ef006c02e8009001a01ac0c387b10fd2187c3da80790112162403a80ad0b0e2f1422a8b7b132601dc4c1408980ba022403540758012187c3f4807514fa1f540bd8b290d02019c3c183c481130024006861f011229f40bd8e4300890226004861f07761fa43ee83bd02d101e602e800d12c6344c004806b0c3e01d453e817b1c860b6203ac61f0012161c2c483bb0fd21f7447683bd044604344ee405d8f6201740358085012a01ac06180cf0036097c072405d8f62017404d800c80bb01740924073914e262202ed0b50f6a01744b6896312ea259c1678c7280bb380400d803f001a05c42e190d50d0a1a7422a8e0f055d00363d8800d004201740358c4300e501763d8805d001b003406480cf00360dea02ec13d001b01740068009069a0084039c00907721f9c657883880bf1a2c69884ef0dd9003602e800d004244cc01e400d8f6a006c760800d00363382006c095010a017400487b1001a006c5d180e480bb006c004806b0186017c02e83b9034e0d343d8800b019e411c14d83db00f20a9c21d87cf0525017e0358085001201740d3819f0f62002c0c5869a80bb01ac044801b80ba006c094800900ba006c39586c31cca1ec4160805e8037002402e8073003608fc022405180120ee4472401b803601cc48d401b8f62062c00d805100e6027c04e855f00e9014600d809d0f62062c042800906a601cc04f855f00ba1ec406782c10fce1d4c5f180b10d9e2c7446c8aef08760fa44ce879d0a4630ac1678a7d00a2025200dc7b103161ed400d819d011d006e004805d0f6a148c3d8818b06a6026c00d8095059e023a00dc00905821f9c1dc8a770e62006a047c073013e33a4092405d80e601ac04f808f013a157c3d880cf00ba01ac345807480bb01ac004805d034202543d880cf011e1a2c09287b50a460b3c09d408f80ba01cc035809f0f6200c406780b100d631c4061405d80d61ec40478573010a1a0c039809f024a159c02e87b50a46332c0a0809480bb033c00580c3010a036406e8c4516c2073c5d98b4b049e411c0c6827f0496123402e408f80e6009203ac7b506bd01ce004808f058201d4039872b0d861ec4732812900bf017c00487e70e5630ac693412980121f9c36187b10e5604a4444407580121f9c1dc8359034a201c028815314fa1f7417c81c1164e0a9a039c009011e04e43f38133058201d4039803c80eb04f403a407380e61b3c4ce8c391db501d6004808f026604e43f387b1000201d41a9800d010a33cc16085410286006c21d889d026229f20a1c009077a1f5c0ba8b8f0b1d01d604980950f6a148c167806301920f9c03a41398266008202fc00905821b3c3f38b1d11b2017c60087dd1fe20a5c87a41338012023c3f3823f0266187c69b83bb0b0e04e40cd8b2913b904e68a487d88267023c004823f02e104a600482c10fce114c6008e65052e154c46c877b11d9026e004809b019d042e0bc83f1087101d603181250f6a002406c8095001a033c0c5809300ea148a080c2b5086d023e0478139011e01ac08087b1019e042c094814282170084080c009011e0ee40b9894f011e01ac3d8818b024a02743da8561031e0d7a047c06b012a040404787b10f6a04940678523059e03b40d9408f8f6201ac0678085012a023c04e87b50a46)))) (q (q (ReplayFast.packedGroup 6 0x382c35e8d3305da075202ac003069a01541db8e75171a2d2205fc003181e333402c86bd076a071c3f8801f057e373413a85a9022202fc330806711aa161457989d11e2d02d60018db10a1e0c9a056c09902e902a6001825b069a32bc35e801f00b211d478e887702ea136c0b788ad133a3082051c003069a32bc40786bd10ee00446d6409991f2000a04accaf0d7a004416b407f85ba172a031c4fb10190186213800280bf000c1ac82c71cfa380c12a815a80971bdc07987630f2100ee00187010e9e058a01cc7f10006303c3808039133a0fbc3268af320ea277430e81bb1fb500e600181a9069a303c610882900b209844ee80a900cd00ae00181c1036e3bbc0af401d80060b041ac8443034a20ac2a9861d04c212c40bc8af320362e5c096401780222baa007c2e1000500362fe85ff0a3e1c7c8814003802e003c06a8095017200340018a670056148a00bc0a3001f0074007801701ca00e401d802480730074007801701ca00e4031806b009500e600e8095017200e41514051854a1c9c0aa400f801a0074028800f013a02e407087b906a23aaa028c01d016a003e00e800f01da00ec006801d0186039404f8749012a036405c80e10ace369462b87b906a2033c54b82d300bd00ee00e809f001a04ac0188146801f0074006804b00a203943dc800f03ba00ea007c00d003a030c05c80f50256012c03080510f72033c064870107d2003c048807f0bda2f5a03fc3e900c200342c3817d08ea23bc35582670261003e6ef8db11dba37a4777902d001d014607a804b06ce007400680c3012a036405c806b01920b3407087b906a2033c5eb868b0e9217b42ff85fd0b1202b4174839d0306147a025c01d01d900e6006801d01ba02e43dc835101b500ae3dc8350803b007408d82510135009e2e18116803b0074006813d0f42061c4b182d90b8600c44d1401d8f4200e419f86e5003a00ac4b785b3004e25aa015c7a1067e003427e401d8f42018c1f4801d005500e60b087a0804f00c4012401d804e39ac0848067003900ae0478201109600343d0833f09fa01fc010401d8932166a00bcc4d042a0252006c00d00c60c7c01c8051012a024c19d833701ca035416087f1003a054400b86c302421fc400f814302f6267404c843a803b00e4028801d010a1a0c022802b012a0034049833701aa1fc419d80e50582027c03180130d9e012c10182cf01c60a0467482a081c7003418f87f100c60b0408580e280a300740bb8e488073014c00ec00d00a2007404a80e9001a0254049833b01ca02e4006806300d6000c101401d80a2003403181d1030e03bc00e80f105b100760068063030e00ac16c8555003a380c0c5803906921434138810e81e31554701818b00721a9c1a440ef801a01440e88063030e01ac0b04051801a018c077809500a2024c19d833701ca0354078817f004103c607780dd01e202e42f98095001a080c1c6814a81e3003404a80e102d6080a028c0ef012a0034031802b01260cec19b80e501aa03c4028803d0d9e062c4e9859f0b36152c0ab4051804e05ac02840f1812a03c405c40ef840203bc0c08020831b1d4c3458d81168208b4305418b892a125c4ce80268303003419f8973030e06042e2896a82ef00340e88063063e0cfc0b08f0d03a62d840c8415781be0c82077cd35005600340e8803d001a061c03186cf02c20fa40bb40d3892a318a006c18b0f42025400680d50f7202e40058a66801b0034012800d01ea029c077400d81ea062c0c680ef031e05c407780f5031a062c0c787f10f42025406c80b900c21ee4067800b000200342f686211dde055c00f82bf04921a2c3e58e690dda0e7c11384c5099a09d42bd80d3033e1a945e9400d80c2065c3f88af30b0e003c15a84750572003442d817c832f193c0bc87f104f219ec52f8a5c831f06540cb803f031e09b436085550fe212f4122849702e6003c15c800c832f063c13687f1002e0b04009817302f6448c00640cb8196027a0cac1790fe2155454c41579dde0afc310801f03721e54615866702ad064e2c384751b5a162400a864d0012035c17a871d0ec61bd411e90da831f15543f88e430cee05ec033801f057201f20a8c7f10d860b040858076816b027404a80b9012602d40a8418d81c2062e3d080ec80ef1c7403b4183902a04020c0c6c31dd905fe1f483530d8630d45f9895b0f7206e462e801f074e242c60e837c81c72e5c071406b80d60fa40848499004d05f66fa837c81c70b041a9899d025a0c6c219810b01c63c1a077c0ef00561e8407a80850ae6025406c865f01721d9406740ef8f4203ba0bbc109004e152c4e9416b800602e2084c45f1cd6416204bc06502d6025c33240f58f420422004c00901e902be00480ae82eb0024191417380120c420b0c0090679001e004800682bb00247f9415380123baa0a6c0090301052e004817c829300244a9414380120f2a0a0c0090c9504f60048ed882770024706413980123ffa099c0091ccd04ae004812a8263002439f40e78012039a05dc009017504a600489ca8173002405c4125801227d208dc0091365045e0048a16822b00241e4410f80121d02086c0091331042600480dd012a02e4077800b187a03c600180f082032d8471c86ee81df1ee4076c009012a0a8c05c40c58e2e065203cce031e4a01e204dc00912f9) (q (ReplayFast.packedGroup 6 0x40c1f4806b0412069a044c08b00c2049c81180710111049e09687a081131e840b581f6801f1f14093869b01121ae400785810ae206243ce408b836e00141608103033e0184679806b0f421a6c045406b82660fa403581a0836f018407940039e3a000a0dacaa7000506ce19380028363198400141af971a000a027c04f000506b626880028357223400141a98966000a0d2c1a50005069e6108002834310c4001419ba1be000a0cac6bd0005064674e8002831f253c001418b83e6000a0c3c5070005060e12d800283031cdc00141038206000a0bfcfd9000505f6109800282f32c8c0014177981e000a0b9ca770005008e8b28002801f003c011416f8506000a0b6c00f074105ae46e800282d3343400141639a4a000a0b0cc53000505660ac80028227044c001415f9e62000a0adcb8b0005055e75c800282ab2b1400141539d1e000a0a8cc1f0005052e6578002828730bc0014141869a000a060c0c1000504f617c80028277003c1a5413985fe000a09bc2fb000504d61d5800282670e8c0014131838e000a08ac1bf000504260e2800281f70d640014071869e000a030c7b9000901060708004806705a448d40058f420184154804102e2000c3d08061008e00145c68283026e04541358041063e071409986c91822089425780330049010600187a100c2011c18f8005038a0a0c0f98b8d02663734060804100e203ec08a40058f42018400280b582a60d140ae4061816a018401240fd93120d1c4b640618006042405a87a1063e03f45c58061195a05c401d80d302e9042601080b5800601843d0831f195a32bc07e86bd00b2333407e87a100c2246c001831f195a32bc35e803d016a005a07ec0610f420014033c04b09fa0d1c27b406180ce0184086817080c30184002808d82121e82033c06100ce00143d0831f0212000c0e282fd018203f4666406180c204c40124061800604c404681c500ce1e8418f8e6b1d720182098c003011a2e3479883b7000a00c402b408d800a057404685c30275023600187a1000a019c18f8caf14ee016430e80a1011a010409a84b280cf00143d08067021200f4086c0030d920e22084c14106660572033c0670079015e23a826100ad019e00181f3000a04e42e4815c809704341a3809a800b1e840028047000a1e8402582a880c3019c2ce404b800a1e840308109004a0014025810902621e847bd834512ce3b4c4b641318f42058c034848116d607da096c975068a27b2084c0050096000c3d0831f022e0424094802b0bda2fba090c003084e303c0f381b702420282094c003008a042421380a10056079c090c2bd0259045e0018701181e00ac17c8115057a04b40f382048097001465c80050f42012c030c125068a026a025c04b000a1e84578834512ce0a3c4b9404b800600143a587a100d203cc57883451d86259a002c0050f42026c1a3810d066604a4025805f004d012e04780058f42045c656804b008a1e8408b803f0096001418f80250033000c0d480191dde18741da88291fb63a744ce81bb0b0a4494038401980061fc473e8061003232641c98f311ffa3a72083c003054201842c3858908de3ff203cc2c10fe2155400986cf00f2046c81f8281020e19da08bc04b000a045c08880248237000c798844318a60ffc14b89d0822f012c20c4111800605b4701405f851a000a025c7a1009632b402580050f420c7c01c805f01be043e0b880af800600fc01c81950e9e0abc08780af0a163cc40b982f103f1043e00181950e9e00fc15787f11cfa2bcc033899d1bda20a4231887680bf00e405e404b800600143d0831f04b6043c02f801d1892198c16087f10aaa06540258eaa803b000c16087f1181e00ac00e812d07fe2c240bc827914ed017e00280d702e21fc402f40d7858e1fc415081631cfa2bcc06b8586821f0b0400287f10f420c7c01c810b821639ac1968170800b001448d40ff975a04b2077c98f068e25ca02dc00320b2090a002c7a1000a32b401087a1007a000c18f86cf14ee154423789d30b0e162c2f68b8501fd0016586803d021e03bc3d08111063e00f402d84a10b2207c444d897312c21a0c2f988d10c0a2ac42d1851f0af6219400287190f3a0dac1234111868e17244c7405b8006008400b8caf1e623f6c02d826907b60a7c76d410f80061b3c0c5802114ee154423784b48213000c607891a80ff000c86f914c800f16240038586801b17fc2fe851f00fe003207ec05914ed03d602c80a081e32b4c00140d185aa32d418480d10a3903be3608eed004103a636180e881db000c0e281f30506001c35740e98e5a000a071c3d11d65028e04880a280fb000c1a68caf00fa1af205ec03b02e101f623a80590e4e028402bc003187e03f4357401188ea004201bc0030fe20d340d48caf003e1af423a861d1e3a1634288807109a61abc4ce82f7086a10cc0bc8036805300a400187f1069a015c0bd82c5105202f44ce40298006096c01f80690d8206a43f8801f0d7a01f41f682a508e20ae401485110a521daa04ac003069a0252008c0110b0d034e001834d03e61c0401f88770e9e119c069859b096e05bc26d8f190cda267444240778d82065403b40df8006096c1a681a91716134449f887701be05d438e80770ec61a9480d816f006d036e001825b058e0d340d484d1127e2e2c43b81c702b6) (ReplayFast.packedGroup 6 0x9c0078019013a15840068029019e002c3458c3d01ba037c1af4029800a003400c809d005201dc0c24029804200660028523001a013400c80d507a60074014809f000a035400681ab01ca051401980570e021d8a00cc027000a003c00680190056002c61e80a701b90136002800d00021c745f48045000a000401580d5001a06ac072871d0e86148c007803300ba01640988dcd00ae044c13286f508a2013202bc00d0e3a01740988dcd1ada01645f4800f0e02064c2c2813904ca0f8c37a804d82ce166a019c027000a03746fd8092805700140068019013e001438e8be9028d00660028523001e003405480c90032024a007c0e1000a148c007802b01a900a60028027006e0e1c34a876d0dbe1c745f480b1111e1e645668ec31be20dcc08f8062801f0014007809f006602742af8069019e002c02180dd01560014007809f001a00a40a34033800a00340c180e50a460254030400f81c2001401980e1000a003c006818301ca01a4067800b0086037406d80f6808700140138b570139003e002800f01250066002800d030603941978d46801f003404a80e1000a00340c180e501920cbc0ee852307be32d2006c005004e00dc00c800d06ce003c06a80850d061ee4067800b000201bc021884d0201011e01380370c0e18242ad403980e21c045f9832c80330384006c005004e003c06a801901ca148c00e8387001a027473c8038801b001406a8093010a1b7c2918069029a00dc013834111a20f4c1c386830bda17fc2fe85870af6115455680e30346200c38c80cd00190066002800f003200cc0138005013a00fe06a8ed30a45006601380050032003c06a8523007200fc04f8567159a06642f680710242011201fc0050072003c06a8523003a006404986df02ee00fc023804d0162001401b80850192035429183d30d060664557856f0ada0342026c005006e009c0ce80c901aa148c1e98387014209240a6830703be384c006403f80e2045a01cc005001e00ce06a8523005701a400e4019800a003c06a852300320076002802700163b0a00cc005004e148c06a80dd051e01a2007c00500320274065800f0032013400e802b02e2001407287b9019e03dc0a080ae80330014026801d00560394019801901921ee45fb80ce806700140728033007203dc067402b800a04cc3f88161034a05ec04982b5005602740b8803f0b56027a01fc64d01f61fc47018ae71cfa082c0ab401d803a0094002803f001e007404e85610a460134042868300ae2d3406440578282043a01fc00f003a01340128005013a00fc0028561033100fe16080fb0fe2042a00ec005009a003c0428683003a027c2b3805706be0066002803f013e024c0a08019071d015e007801d009a017c03c8044803b001402680930a4600e4064819d07be04fc01c80fb003901360138005001e021406e85f300b61ee401080050a46003c3b6804d01ca015c030c0c9033a018202bc00501ca03740498005004e00dc04285230c7217cc3418067187a1f1c38b871506fe0e440bf857b03b634c435a819f0e32146c55684a500ad019e00280270a4618e42f9875d0ebe019c2e3805680cf30f40134057800a009c01b80850e2e1c54302809700d901360138037000a148c042800f01ba17cc02d840103ea015c064819d03320f7c2b7856d187a168c302804d018a147c42c85cb03be32d418780eb0275015e02b805280b700140138b37019d015e0b9872100b203ec1608e6b00b61d8426b86f5116203fa007c0e1000a148c03580c9033a003c03340139c76024a007c00500d6067402b809d010a1a0c097800500d2002c0358057001e02143418013029e1a62009c2c70fe2004c73e82a5023501ae02b800f017a009202bc0e1000a003c06b809f0126015c064819d00d2000422381c301620444072405781ae041c022400f81c200840028057033a0324291800f00cf0394030d0570125003e0298005004e00dc0fa8573010a1a0c2c880690016003c3e14057800a009c0a0808500d205ac0674037800a0362013c0050171007e001819b09250016002809b003e009a011c07102d20172002c01f0f42008c002805700c200da02bc023055203a4023403783ee01ac0fd834512f1001618f815b000a04cc0a18137195a055474890ef0359007e00f87a1063e008c00280370552011c084818b02de054c0608056806f1e8400f8573004600140a18cad07d2019a00fc7a1004600140208cad0552055401b801f024501ce0a081550322056c03d406b93de07ec4f84067800a04cc0a1814102aa069c09e8073009606546668f33022a06a405d889c80bb05dc666404b80b204c40a9404182121b0c0da86b1003e03040ac40238046026c013802300ba0014020802b0095017604d8125068a1e82025c02300961e82015c0fb0206052c0154041811e008e011804100ce1e82020c0890082008c010802500ba01aa044c0231972008c044804512361e8401f831f003232b2044c0410046022401c90cc8113018407980230f4230f4077407381fa1e82036c0c50b3101ae0118cb880bb1e8418f810f195900ce02e819700da1fc40394023804601ac0124023804601ac811808900d600140388169006502260ae85b7029100ce48d8eef0251008e03580fb000a008c0a5803280d7022403580b50f4101ae0448005011a))) (q (ReplayFast.packedGroup 5 0x4aa004c001000a009c095800f001203240058351019e0054002800d004e1a2c3a4819d152e1f0c2e886ec80170004002812b001602c4008809102fa05c4002805d005d0046002809901490026002800d001602c43a48011019e0024449809e8013009c002800102560504005800f00220d4461e80dd002605d4004804b00b9004e0a180ad02e100460008005001e002c0958011012205c40a0814b02f100460028027013206bc04e837f1cf1003e002800d0e9201a4067868b001e03940088b77019100460028069001602c40598001000a009c00680370256002c0078069019e0d44127868b0e92028c004809d0a46081c2b288870ffe39bc6de879b10d606342bd400f800200140068027006e002c0588069019e0d44127868b0e9204ac0a1852317ca14f404186ed099e313c6de882080170004002812b0026005c064800f019e0dec0008005004e0d44018800a801f00040028027001a005c0648013001e1d240958401003202742fc810d01ca006c04f86411d562ddc3e387130e221a3c008401b80020014013812b0026003c00c809d1d56009c0028001001e1644095810d01ca004c00c809d0bf2158400b84a10f7200140068027006e1c4438980c903ba1d24291819d0f8e1e741c8868d0ab61aec4338520803311cc03f4017804e00040028013001e04ac00b8351001605040a580f50329005e0008005004e0034009800f0e9204ac200807d0316027407285f9002e027c3208eab0f8e1c4c3888d310021005e000807d0282056c069401582860dea009c0e1000a0004013800d0256003c0168069019e1a2c04e8013013e157c3a482070a45004e002802d0076032400980cf002a042407d815700350056002837a8027001401d80c90f720144291819d02be0f7c0c7801301c9003e000800d004e00143a4812b0802037400786390be630f437b87130e2203c407287c71a62004404e81b300a5004601b85611a8604740b6871f06d6381a007c00501ba003c0348001004e00141a88042801f001400780c90002001409584730062005c6ef80e5036231dc0ee8c2502c9003e0008005017604ac02a8195001e0014000802701ba0274300806906a21f0a007c00500020044095400d80020014061400b9d560272000c005004e003c000809d0052002c7554009826601ca000c027000a003c0068029019e002c000868b187a037413680b1020a009c002800d001e00a40058c3d01ba09b401580190082017402c81350e5e04c40ac81130362231400480148057009c002800d001e00a40058c3d01ba09b405f804480531ee400cc005004e003c00c809d0bf2053400c8025000a) (q (ReplayFast.packedGroup 4 0x3c00580310026042400480d501ce001c02e85ed0c3a066c01a87c902b2148a009c00501620374224800c801f00140018009001e00463dc8118801f1bdc005810901e21abc00780270002001401b800d001611d405887110e26000c0648009000e0a842c2804f02b20dfc29180f91819003e00586f701e200f2001c001000a009c005800306a2003c07281af06fe1f12007c02700020014006800306a21d240048b7301a9000e3dc8027000a002406a8003013a148c0088ec280070004013800d000a1d2400480d5001e148c3dc83510102009c00680050016000c058800f0a461ee40678bff00460372007c027000a002c00480d5070e0f4c00e800f01260054072807102a2004a00ac005001a273c06a4013800201c4076818102c5003e01e8003804e0014006800901aa1d24001800f00263b0c291808100720092009c001000a009c006800f013a000c32f87490942002c00483510e26062c07287b9000a009c01b800d01aa0aac291814d070e0f4c3048047106a0124203840b00ca02da008c001004e00141a880690f7200fa007c00d000a000c3a4800b0012035401880e516e60014000802708e61bdc00f83508007008400680050e92002c00480d50316039415587710002001401384730dee0d44001819b030e014a005c001000a) (ReplayFast.packedGroup 2 0x1c0b880030002009c0028351000e027400480d5003a1f0c04385228007002c002800300120042005c00b01e21bdc01380050012035476180c6800f003401380050002003c067800b0026039401880b117fe03741a880090f8617b40034013800a0034067800300e9003e0028003001200440008027000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466140 : (runProg 6 (evenMask 217) (s2466140,get4 s2466140 0) p2466140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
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
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2466140 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z973 u52 52) u148 148),Z4108,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1587,Z2341⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3816,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1124 7),Z1746,(R Z2487 u108 108)⟩,⟨⟨(R Z601 u5 5),Z3959,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R u70 Z1940 70),Z2758⟩,⟨⟨(R Z790 u76 76),Z4033,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1482,(R u44 Z2130 44),Z2899⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3412,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1001,Z4128,Z1001,Z1001⟩,Z1623,Z2368⟩,⟨⟨(R u1 Z386 1),Z3906,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1170,Z1799,Z2579⟩,⟨⟨(R u6 Z644 6),(R Z3979 u76 76),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1376,(R u71 Z1988 71),Z2782⟩,⟨⟨Z847,Z4051,Z847,Z847⟩,Z1502,(R (R Z2221 u108 108) u123 123),(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3496,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1053 u69 69),Z4150,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),(R u63 Z2394 63)⟩,⟨⟨Z466,Z3922,Z466,Z466⟩,Z1207,Z1852,Z2685⟩,⟨⟨(R u7 Z688 7),Z3995,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1392,Z2028,Z2804⟩,⟨⟨Z882,Z4069,Z882,Z882⟩,Z1526,(R u44 Z2238 44),Z3178⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3639,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1086 70),Z1715,(R u44 Z2446 44)⟩,⟨⟨(R Z521 u76 76),(R Z3943 u76 76),(R Z521 u76 76),(R Z521 u76 76)⟩,Z1269,Z1895,Z2703⟩,⟨⟨(R u71 Z732 71),(R Z4015 u76 76),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1422 u76 76),(R u57 Z2070 57),Z2835⟩,⟨⟨(R u51 Z916 51),Z4088,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u63 Z1549 63),(R (R Z2302 u61 61) u173 173),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z4113,Z978,Z978⟩,(R (R Z1610 u64 64) u160 160),Z2348⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3866,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1144 71),(R u51 Z1754 51),(R u57 Z2497 57)⟩,⟨⟨Z610,Z3963,Z610,Z610⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1947 70),Z2762⟩,⟨⟨(R u1 Z800 1),Z4037,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3418,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1013,Z4133,Z1013,Z1013⟩,Z1627,Z2374⟩,⟨⟨(R u65 Z405 65),Z3910,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1178,(R (R Z1822 u52 52) u164 164),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3983,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1380,(R u71 Z1997 71),Z2786⟩,⟨⟨Z858,Z4055,Z858,Z858⟩,Z1511,(R u44 Z2226 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3521,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z4160,Z1057,Z1057⟩,(R u1 Z1659 1),Z2410⟩,⟨⟨(R Z473 u76 76),Z3926,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1214,Z1864,Z2689⟩,⟨⟨(R u7 Z701 7),Z3999,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1400,Z2042,(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z892,Z4074,Z892,Z892⟩,Z1531,(R u44 Z2242 44),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3651,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1095 70),Z1724,Z2464⟩,⟨⟨(R u44 Z534 44),Z3947,(R u44 Z534 44),(R u44 Z534 44)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1909 6),Z2710⟩,⟨⟨Z745,(R Z4019 u76 76),Z745,Z745⟩,Z1433,(R u57 Z2078 57),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z929,Z4093,Z929,Z929⟩,Z1561,(R u125 Z2318 125),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z4118,Z986,Z986⟩,Z1614,Z2357⟩,⟨⟨Z368,Z3897,Z368,Z368⟩,(R u71 Z1152 71),Z1768,(R u57 Z2505 57)⟩,⟨⟨(R Z627 u69 69),Z3969,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1354,Z1952,Z2767⟩,⟨⟨(R u1 Z808 1),Z4041,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,Z2170,Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3445,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1027 u5 5),Z4138,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2379⟩,⟨⟨Z431,Z3914,Z431,Z431⟩,Z1191,Z1837,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3987,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1384,(R u71 Z2003 71),Z2793⟩,⟨⟨Z868,Z4060,Z868,Z868⟩,Z1516,(R u44 Z2230 44),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3546,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1067 6),(R u65 Z1679 65),Z2419⟩,⟨⟨Z480,Z3932,Z480,Z480⟩,(R u57 Z1225 57),(R Z1875 u5 5),Z2693⟩,⟨⟨(R u71 Z717 71),Z4005,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1405,Z2049,(R u63 Z2815 63)⟩,⟨⟨Z897,Z4079,Z897,Z897⟩,Z1537,Z2281,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1102 70),Z1731,Z2471⟩,⟨⟨(R u44 Z543 44),Z3951,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1306,(R u6 Z1918 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z755,(R Z4023 u76 76),Z755,Z755⟩,(R (R Z1450 u61 61) u157 157),Z2086,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z949 u115 115),Z4098,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1566,Z2331,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z995,Z4123,Z995,Z995⟩,Z1618,Z2361⟩,⟨⟨(R u1 Z377 1),Z3902,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1158,Z1783,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z635 6),Z3973,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1971 7),Z2776⟩,⟨⟨(R u65 Z824 65),Z4046,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,Z2214,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z4144,Z1037,Z1037⟩,Z1638,(R u63 Z2385 63)⟩,⟨⟨Z443,Z3918,Z443,Z443⟩,Z1198,Z1848,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),Z3991,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1388,Z2017,Z2800⟩,⟨⟨Z875,Z4065,Z875,Z875⟩,Z1520,(R u44 Z2234 44),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3582,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),Z1701,(R Z2432 u127 127)⟩,⟨⟨Z512,Z3936,Z512,Z512⟩,(R u57 Z1232 57),Z1883,(R Z2697 u115 115)⟩,⟨⟨(R u71 Z726 71),Z4009,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,Z2060,(R u63 Z2820 63)⟩,⟨⟨Z903,Z4083,Z903,Z903⟩,(R u63 Z1544 63),(R (R Z2297 u61 61) u173 173),Z3198⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3730,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),Z1742,(R Z2483 u108 108)⟩,⟨⟨Z590,Z3955,Z590,Z590⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1924 6),Z2754⟩,⟨⟨Z775,(R Z4028 u76 76),Z775,Z775⟩,(R (R Z1454 u61 61) u157 157),(R u44 Z2121 44),Z2889⟩,⟨⟨Z953,Z4103,Z953,Z953⟩,(R Z1583 u127 127),Z2335,(R Z3314 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3320,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z975 u52 52) u148 148),Z4109,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1589,Z2343⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3817,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1127 7),Z1747,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z602 u5 5),Z3960,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1322,(R u70 Z1941 70),Z2759⟩,⟨⟨Z792,Z4034,Z792,Z792⟩,Z1483,(R (R Z2142 u58 58) u170 170),Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3413,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1002,Z4129,Z1002,Z1002⟩,Z1624,Z2369⟩,⟨⟨(R Z391 u137 137),Z3907,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1172,Z1800,Z2580⟩,⟨⟨(R u6 Z647 6),(R Z3980 u76 76),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1377,(R u71 Z1991 71),Z2783⟩,⟨⟨Z849,Z4052,Z849,Z849⟩,Z1508,(R (R Z2222 u105 105) u123 123),Z3096⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3500,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1054 u69 69),Z4151,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1649 1),(R u63 Z2396 63)⟩,⟨⟨(R Z468 u76 76),Z3923,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1210,Z1854,Z2686⟩,⟨⟨(R u7 Z695 7),Z3996,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1393,Z2033,Z2806⟩,⟨⟨Z884,Z4070,Z884,Z884⟩,Z1528,(R u44 Z2239 44),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3641,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),Z1720,(R u44 Z2448 44)⟩,⟨⟨(R Z522 u76 76),(R Z3944 u76 76),(R Z522 u76 76),(R Z522 u76 76)⟩,Z1274,(R Z1900 u69 69),Z2704⟩,⟨⟨Z735,(R Z4016 u76 76),Z735,Z735⟩,(R Z1426 u76 76),(R u57 Z2072 57),Z2836⟩,⟨⟨Z919,Z4090,Z919,Z919⟩,(R u63 Z1550 63),(R u125 Z2305 125),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z4114,Z979,Z979⟩,(R (R Z1611 u64 64) u160 160),Z2351⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3868,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1146 71),(R u51 Z1758 51),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z612,Z3964,Z612,Z612⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1949 70),Z2764⟩,⟨⟨(R u1 Z802 1),Z4038,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3425,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z4135,Z1019,Z1019⟩,Z1628,Z2376⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3911,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1181,Z1826,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3984,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1381,(R u71 Z1999 71),Z2790⟩,⟨⟨Z860,Z4056,Z860,Z860⟩,Z1512,(R u44 Z2227 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3522,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1060 6),Z4162,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1661 u161 161),Z2412⟩,⟨⟨Z474,Z3929,Z474,Z474⟩,Z1215,Z1866,Z2690⟩,⟨⟨(R u7 Z703 7),Z4000,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1401,Z2043,(R u51 Z2812 51)⟩,⟨⟨Z894,Z4075,Z894,Z894⟩,Z1532,(R u44 Z2243 44),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3661,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1097 70),Z1725,Z2465⟩,⟨⟨(R u44 Z537 44),Z3948,(R u44 Z537 44),(R u44 Z537 44)⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1912 6),Z2719⟩,⟨⟨Z746,(R Z4020 u76 76),Z746,Z746⟩,Z1434,(R u57 Z2080 57),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z935,Z4094,Z935,Z935⟩,Z1562,(R Z2324 u105 105),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z4119,Z988,Z988⟩,Z1615,Z2358⟩,⟨⟨(R u1 Z370 1),Z3899,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1153 71),Z1773,(R u57 Z2506 57)⟩,⟨⟨(R Z628 u69 69),Z3970,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1356,Z1958,Z2768⟩,⟨⟨(R u1 Z811 1),Z4043,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1492,(R u44 Z2172 44),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3446,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1031,Z4140,Z1031,Z1031⟩,Z1635,Z2380⟩,⟨⟨Z433,Z3915,Z433,Z433⟩,Z1193,Z1841,(R u51 Z2610 51)⟩,⟨⟨(R u70 Z673 70),Z3988,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1385,(R u71 Z2004 71),Z2794⟩,⟨⟨Z870,Z4061,Z870,Z870⟩,Z1517,(R u44 Z2231 44),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3550,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1069 6),(R (R Z1687 u105 105) u113 113),Z2421⟩,⟨⟨Z481,Z3933,Z481,Z481⟩,(R u57 Z1226 57),Z1879,(R Z2694 u115 115)⟩,⟨⟨(R u71 Z720 71),Z4006,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1406,Z2051,(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨Z898,Z4080,Z898,Z898⟩,(R u63 Z1538 63),Z2283,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3690,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1103 70),Z1733,Z2475⟩,⟨⟨(R Z548 u140 140),Z3952,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1307,(R u6 Z1920 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z758,(R Z4024 u76 76),Z758,Z758⟩,(R (R Z1451 u61 61) u157 157),Z2117,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z950 u115 115),Z4099,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1571,Z2332,(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3382,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,Z4124,Z998,Z998⟩,Z1619,Z2362⟩,⟨⟨(R u1 Z379 1),(R Z3903 u76 76),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R Z1795 u115 115),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3974,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1373 u123 123),(R u7 Z1976 7),Z2778⟩,⟨⟨(R u65 Z830 65),Z4048,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1497,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3489,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z4145,Z1041,Z1041⟩,Z1639,Z2386⟩,⟨⟨Z453,Z3919,Z453,Z453⟩,Z1200,(R Z1849 u108 108),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z3992,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1389,Z2019,Z2801⟩,⟨⟨Z876,Z4066,Z876,Z876⟩,Z1522,(R u44 Z2235 44),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3602,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1076 6),Z1705,(R Z2433 u127 127)⟩,⟨⟨Z513,Z3939,Z513,Z513⟩,(R u57 Z1234 57),Z1884,(R Z2698 u115 115)⟩,⟨⟨(R u71 Z727 71),Z4010,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1414,Z2061,(R u63 Z2821 63)⟩,⟨⟨(R u51 Z905 51),Z4085,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1545,(R (R Z2299 u61 61) u173 173),Z3200⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3746,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),Z1743,(R Z2484 u108 108)⟩,⟨⟨Z592,Z3956,Z592,Z592⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1925 6),Z2755⟩,⟨⟨Z781,(R Z4029 u76 76),Z781,Z781⟩,(R u125 Z1463 125),Z2124,Z2890⟩,⟨⟨Z956,Z4104,Z956,Z956⟩,(R Z1584 u127 127),Z2336,(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3321,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z976 u52 52) u148 148),Z4110,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1598,Z2345⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3823,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1139 71),(R u51 Z1749 51),(R u57 Z2493 57)⟩,⟨⟨Z607,Z3961,Z607,Z607⟩,Z1336,(R u70 Z1944 70),Z2760⟩,⟨⟨(R u1 Z795 1),Z4035,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1484,Z2161,Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3415,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,Z4130,Z1003,Z1003⟩,Z1625,Z2371⟩,⟨⟨(R u65 Z396 65),Z3908,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1174,(R u44 Z1801 44),Z2583⟩,⟨⟨(R u6 Z651 6),Z3981,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1378,(R u71 Z1993 71),Z2784⟩,⟨⟨Z854,Z4053,Z854,Z854⟩,Z1509,(R u44 Z2224 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3517,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1055 u69 69),Z4158,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1653 1),(R u63 Z2398 63)⟩,⟨⟨(R Z469 u76 76),Z3924,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1212,Z1860,Z2687⟩,⟨⟨(R u7 Z697 7),Z3997,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1394,Z2034,(R u51 Z2807 51)⟩,⟨⟨Z886,Z4072,Z886,Z886⟩,Z1529,(R u44 Z2240 44),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3642,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),Z1721,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z528,Z3945,Z528,Z528⟩,Z1280,(R Z1901 u69 69),Z2706⟩,⟨⟨Z739,(R Z4017 u76 76),Z739,Z739⟩,(R Z1427 u76 76),(R u57 Z2074 57),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z925,Z4091,Z925,Z925⟩,(R u63 Z1552 63),(R u125 Z2310 125),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z981,Z4115,Z981,Z981⟩,(R (R Z1612 u64 64) u160 160),Z2354⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3895,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1148 71),(R u51 Z1760 51),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z613,Z3965,Z613,Z613⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1950 70),Z2765⟩,⟨⟨(R u1 Z804 1),Z4039,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R (R Z2168 u105 105) u122 122),Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3441,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,Z4136,Z1022,Z1022⟩,Z1629,Z2377⟩,⟨⟨Z421,Z3912,Z421,Z421⟩,Z1184,Z1828,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3985,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1382,(R u71 Z2000 71),Z2791⟩,⟨⟨Z863,Z4058,Z863,Z863⟩,Z1513,(R u44 Z2228 44),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3524,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z4163,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨Z475,Z3930,Z475,Z475⟩,(R u57 Z1220 57),Z1869,Z2691⟩,⟨⟨(R Z709 u143 143),Z4001,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1402,Z2045,(R u51 Z2813 51)⟩,⟨⟨Z895,Z4077,Z895,Z895⟩,Z1534,(R u44 Z2249 44),(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3665,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1099 70),Z1727,Z2469⟩,⟨⟨(R u44 Z540 44),Z3949,(R u44 Z540 44),(R u44 Z540 44)⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1914 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z749,(R Z4021 u76 76),Z749,Z749⟩,Z1436,(R u57 Z2081 57),Z2859⟩,⟨⟨(R Z947 u115 115),Z4095,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1563,Z2329,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z4120,Z992,Z992⟩,Z1616,Z2359⟩,⟨⟨(R u1 Z373 1),Z3900,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1155 71),Z1774,Z2541⟩,⟨⟨(R Z630 u69 69),Z3971,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1962 7),Z2770⟩,⟨⟨(R Z814 u145 145),Z4044,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1493,(R u44 Z2179 44),Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z4142,Z1032,Z1032⟩,Z1636,Z2381⟩,⟨⟨Z437,Z3916,Z437,Z437⟩,Z1194,(R Z1846 u108 108),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z3989,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1386,Z2005,Z2796⟩,⟨⟨Z872,Z4063,Z872,Z872⟩,Z1518,(R u44 Z2232 44),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3551,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),Z1693,(R Z2429 u127 127)⟩,⟨⟨Z484,Z3934,Z484,Z484⟩,(R u57 Z1229 57),Z1880,(R Z2695 u115 115)⟩,⟨⟨(R u71 Z721 71),Z4007,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1408,Z2054,(R u51 Z2818 51)⟩,⟨⟨Z900,Z4081,Z900,Z900⟩,(R u63 Z1541 63),Z2285,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3696,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1105,Z1736,Z2476⟩,⟨⟨Z580,Z3953,Z580,Z580⟩,Z1309,(R u6 Z1921 6),(R Z2749 u113 113)⟩,⟨⟨Z760,(R Z4025 u76 76),Z760,Z760⟩,(R (R Z1452 u61 61) u157 157),(R u44 Z2118 44),Z2887⟩,⟨⟨Z951,Z4100,Z951,Z951⟩,Z1572,Z2333,(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3384,Z35,Z35⟩,⟨Z999,Z4125,Z999,Z999⟩,Z1620,Z2366⟩,⟨⟨(R u1 Z383 1),(R Z3904 u76 76),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1164,(R Z1796 u115 115),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3975,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1977 7),Z2780⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4049,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1499,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z161,Z3491,Z161,Z161⟩,⟨Z1043,Z4148,Z1043,Z1043⟩,Z1640,(R u63 Z2388 63)⟩,⟨⟨Z454,Z3920,Z454,Z454⟩,Z1202,(R Z1850 u108 108),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z682,Z3993,Z682,Z682⟩,Z1390,Z2023,Z2802⟩,⟨⟨Z878,Z4067,Z878,Z878⟩,Z1523,(R u44 Z2236 44),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3613,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1077 6),Z1707,(R Z2434 u127 127)⟩,⟨⟨Z516,Z3940,Z516,Z516⟩,(R u57 Z1235 57),Z1886,Z2699⟩,⟨⟨(R u71 Z729 71),Z4011,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,Z2063,(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨(R u51 Z907 51),Z4086,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1546,(R (R Z2300 u61 61) u173 173),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3749,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1118 7),Z1744,Z2485⟩,⟨⟨Z596,Z3957,Z596,Z596⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1935 70),Z2756⟩,⟨⟨(R Z786 u76 76),(R Z4030 u76 76),(R Z786 u76 76),(R Z786 u76 76)⟩,(R Z1475 u89 89),Z2126,Z2896⟩,⟨⟨Z962,Z4105,Z962,Z962⟩,(R Z1585 u127 127),Z2337,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3322,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z977 u52 52) u148 148),Z4111,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2346⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3854,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1142 71),(R u51 Z1752 51),(R u57 Z2496 57)⟩,⟨⟨Z609,Z3962,Z609,Z609⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1946 70),Z2761⟩,⟨⟨(R u1 Z798 1),Z4036,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3417,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4132,Z1004,Z1004⟩,Z1626,Z2372⟩,⟨⟨(R u65 Z399 65),Z3909,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1176,(R u44 Z1804 44),Z2586⟩,⟨⟨(R u6 Z653 6),Z3982,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1379,(R u71 Z1994 71),Z2785⟩,⟨⟨Z856,Z4054,Z856,Z856⟩,Z1510,(R u44 Z2225 44),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3519,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1056 u69 69),Z4159,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),Z2409⟩,⟨⟨(R Z471 u76 76),Z3925,(R Z471 u76 76),(R Z471 u76 76)⟩,Z1213,Z1863,Z2688⟩,⟨⟨(R u7 Z700 7),Z3998,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1395,Z2040,(R u63 Z2808 63)⟩,⟨⟨Z889,Z4073,Z889,Z889⟩,Z1530,(R u44 Z2241 44),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3644,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1093 70),Z1722,Z2463⟩,⟨⟨(R u44 Z531 44),Z3946,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1291 u58 58) u154 154),(R Z1902 u69 69),Z2707⟩,⟨⟨Z742,(R Z4018 u76 76),Z742,Z742⟩,Z1428,(R u57 Z2076 57),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z926,Z4092,Z926,Z926⟩,(R u63 Z1553 63),(R u125 Z2316 125),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,Z4116,Z984,Z984⟩,(R (R Z1613 u64 64) u160 160),Z2356⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3896,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1150 71),(R u51 Z1763 51),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z619,Z3966,Z619,Z619⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1951 70),Z2766⟩,⟨⟨(R u1 Z806 1),Z4040,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R (R Z2169 u108 108) u122 122),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1025 u5 5),Z4137,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1630,Z2378⟩,⟨⟨Z424,Z3913,Z424,Z424⟩,Z1186,Z1829,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3986,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1383,(R u71 Z2002 71),Z2792⟩,⟨⟨Z866,Z4059,Z866,Z866⟩,Z1514,(R u44 Z2229 44),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3545,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1065 6),Z4165,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2415⟩,⟨⟨Z477,Z3931,Z477,Z477⟩,(R u57 Z1223 57),(R Z1874 u5 5),Z2692⟩,⟨⟨(R u71 Z714 71),Z4002,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1403,Z2048,(R u63 Z2814 63)⟩,⟨⟨Z896,Z4078,Z896,Z896⟩,Z1535,Z2276,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1100 70),Z1730,Z2470⟩,⟨⟨(R u44 Z542 44),Z3950,(R u44 Z542 44),(R u44 Z542 44)⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1915 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z751,(R Z4022 u76 76),Z751,Z751⟩,Z1445,(R u57 Z2083 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z948 u115 115),Z4097,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1565,Z2330,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z994,Z4121,Z994,Z994⟩,Z1617,Z2360⟩,⟨⟨(R u1 Z376 1),Z3901,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1156 71),Z1777,Z2548⟩,⟨⟨Z633,Z3972,Z633,Z633⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1965 7),Z2771⟩,⟨⟨(R u65 Z821 65),Z4045,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1494,(R (R Z2196 u59 59) u171 171),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,Z4143,Z1035,Z1035⟩,Z1637,Z2382⟩,⟨⟨Z440,Z3917,Z440,Z440⟩,Z1196,(R Z1847 u108 108),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z676 70),Z3990,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1387,Z2011,Z2797⟩,⟨⟨Z873,Z4064,Z873,Z873⟩,Z1519,(R u44 Z2233 44),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3559,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),Z1696,(R Z2431 u127 127)⟩,⟨⟨Z500,Z3935,Z500,Z500⟩,(R u57 Z1231 57),Z1881,(R Z2696 u115 115)⟩,⟨⟨(R u71 Z723 71),Z4008,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1410,Z2059,(R u51 Z2819 51)⟩,⟨⟨(R u51 Z902 51),Z4082,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u63 Z1543 63),Z2294,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3703,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,Z1741,(R Z2482 u108 108)⟩,⟨⟨Z584,Z3954,Z584,Z584⟩,Z1312,(R u6 Z1923 6),Z2753⟩,⟨⟨Z761,(R Z4027 u76 76),Z761,Z761⟩,(R (R Z1453 u61 61) u157 157),(R u44 Z2119 44),Z2888⟩,⟨⟨Z952,Z4102,Z952,Z952⟩,(R Z1582 u127 127),Z2334,(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3385,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1000,Z4127,Z1000,Z1000⟩,Z1621,Z2367⟩,⟨⟨(R u1 Z385 1),Z3905,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1168,(R Z1798 u115 115),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3976,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R Z1979 u167 167),Z2781⟩,⟨⟨Z845,Z4050,Z845,Z845⟩,Z1500,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3052⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3495,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1051 u69 69),Z4149,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),(R u63 Z2392 63)⟩,⟨⟨Z457,Z3921,Z457,Z457⟩,Z1204,(R Z1851 u108 108),Z2684⟩,⟨⟨Z686,Z3994,Z686,Z686⟩,Z1391,Z2025,Z2803⟩,⟨⟨Z880,Z4068,Z880,Z880⟩,Z1525,(R u44 Z2237 44),Z3158⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3632,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1079 u150 150),Z1710,Z2435⟩,⟨⟨Z519,Z3942,Z519,Z519⟩,Z1237,Z1890,Z2700⟩,⟨⟨(R u71 Z730 71),Z4012,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1419,(R u57 Z2067 57),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨(R u51 Z913 51),Z4087,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u63 Z1547 63),(R (R Z2301 u61 61) u173 173),Z3301⟩⟩,⟨⟨⟨Z315,Z3756,Z315,Z315⟩,(R u7 Z1122 7),Z1745,(R Z2486 u108 108)⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1938 70),Z2757⟩,⟨⟨(R Z787 u76 76),Z4032,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1481,(R u44 Z2128 44),Z2897⟩,⟨⟨(R Z972 u148 148),Z4106,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1586 u127 127),Z2339,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466140 ok2466140)
