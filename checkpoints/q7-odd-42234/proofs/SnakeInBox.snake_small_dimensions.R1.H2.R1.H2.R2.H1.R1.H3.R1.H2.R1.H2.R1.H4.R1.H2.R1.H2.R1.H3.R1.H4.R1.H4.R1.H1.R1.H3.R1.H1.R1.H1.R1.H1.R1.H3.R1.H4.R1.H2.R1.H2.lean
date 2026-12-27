import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 126456051843126) (lf 127005338427555) (lf 127005338427555)) (lf 47833655337027) (lf 53332690051105)) (node (node (lf 1695889) (lf 3359067) (lf 1695889) (lf 1695889)) (node (lf 1450157) (lf 138553901154406) (lf 1450157) (lf 1450157)) (lf 14027432139) (lf 16711999689)) (node (node (lf 118207768879251) (lf 1187973) (lf 118207768879251) (lf 118207768879251)) (lf 101717107974297) (lf 1531274456545656852) (lf 132507192090855)) (node (node (lf 6375612447) (lf 10200743953) (lf 6375612447) (lf 6375612447)) (lf 105015911309487) (lf 14967070875) (lf 141304224751841))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 116561655005256) (lf 58827831894059) (lf 58827831894059)) (lf 127008023044291) (lf 123709890896033)) (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (lf 31339638579221) (lf 6375989319) (lf 61030211084331)) (node (node (lf 10330428896601853558792) (lf 14630821978) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16711622809) (lf 1540278906820018198) (lf 16175177905)) (node (node (lf 53328528793625) (lf 15033171985) (lf 53328528793625) (lf 53328528793625)) (lf 17248493729) (lf 68725987057693) (lf 3260675))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 4094009387) (lf 16107864148) (lf 4094009387) (lf 4094009387)) (lf 14564270277) (lf 7181459491)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (lf 101167217803412) (lf 12396576851988690042896) (lf 68726792478797)) (node (node (lf 1269787) (lf 1187847) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 136904298930391) (lf 25233924152)) (node (node (lf 3422871587) (lf 102264782405656) (lf 3422871587) (lf 3422871587)) (lf 97322144410151951708749891) (lf 139103053717709) (lf 3293453))) (node (node (node (lf 1286277) (lf 3178833) (lf 1286277) (lf 1286277)) (node (lf 4228243495) (lf 136354072559706) (lf 4228243495) (lf 4228243495)) (lf 129206509461699) (lf 61029808365607)) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015777091735) (lf 5704933443) (lf 139104396091597)) (node (node (lf 6241394717) (lf 14630469639) (lf 6241394717) (lf 6241394717)) (lf 16980091053) (lf 9150562459341049888920) (lf 208915598770236)) (node (node (lf 15369412773) (lf 117659824472116) (lf 15369412773) (lf 15369412773)) (lf 97926681115943859833552900) (lf 6376087583) (lf 3277079)))) (node (node (node (node (lf 548899) (lf 3195179) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 138550679928886) (lf 11879637157) (lf 11879637157)) (lf 56630687899719) (lf 1585320401457348640)) (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 16644964472) (lf 3691421747) (lf 3691421747)) (lf 14027432133) (lf 16175112393)) (node (node (lf 118209782145171) (lf 12080685108) (lf 118209782145171) (lf 118209782145171)) (lf 16711622839) (lf 121510330671253) (lf 132507192058031)) (node (node (lf 4228112407) (lf 12214255633) (lf 4228112407) (lf 4228112407)) (lf 12819341489) (lf 53332555817037) (lf 17249050849))) (node (node (node (lf 565253) (lf 3309881) (lf 565253) (lf 565253)) (node (lf 10994736881380318609451) (lf 125357748158536) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 5570207763) (lf 3408231) (lf 5570207763) (lf 5570207763)) (lf 33538930286629) (lf 14027448519) (lf 61030076801099)) (node (node (lf 84122774184073) (lf 15301910628) (lf 84122774184073) (lf 84122774184073)) (lf 34638710399003) (lf 119311441649815) (lf 17248952497)) (node (node (lf 10805829785) (lf 15435874321) (lf 10805829785) (lf 10805829785)) (lf 1153025970829459616) (lf 123709890978005) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 3342661) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315365933) (lf 123159664394326) (lf 7315365933) (lf 7315365933)) (lf 58829979623499) (lf 55531981545509)) (node (node (lf 46731190542357) (lf 3391859) (lf 46731190542357) (lf 46731190542357)) (lf 34638441930791) (lf 123709085573321) (lf 13429720636300764741676)) (node (node (lf 10404224882845128286226) (lf 10201653272) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570810925) (lf 136903762043033) (lf 16711884985)) (node (node (lf 11476983971) (lf 119856968712216) (lf 11476983971) (lf 11476983971)) (lf 111063963566275) (lf 9298154428528259072156) (lf 3244303))) (node (node (node (lf 1679533) (lf 3277139) (lf 1679533) (lf 1679533)) (node (lf 11879702695) (lf 128657893703776) (lf 11879702695) (lf 11879702695)) (lf 1053962173398221003) (lf 1612349146650951718)) (node (node (lf 30238247673875) (lf 3416479) (lf 30238247673875) (lf 30238247673875)) (lf 101167352037526) (lf 5839151123) (lf 9298240007368016167116)) (node (node (lf 10805813403) (lf 15301640199) (lf 10805813403) (lf 10805813403)) (lf 1564735) (lf 52233044189259) (lf 17249050845)) (node (node (lf 56628003266595) (lf 126455917625396) (lf 56628003266595) (lf 56628003266595)) (lf 117111747289283) (lf 123710025195735) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 1368201) (lf 119859250413626) (lf 1368201) (lf 1368201)) (lf 98531217785703672605851654) (lf 123710025212113)) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 15906480325) (lf 1876169)) (node (node (lf 7896026205551422750854) (lf 12483338298) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1515701) (lf 120960574849172) (lf 1080995317913600174)) (node (node (lf 12819112095) (lf 13422362641) (lf 12819112095) (lf 12819112095)) (lf 12819308705) (lf 68725718605909) (lf 17248952545))) (node (node (node (lf 1613957) (lf 3506491) (lf 1613957) (lf 1613957)) (node (lf 129205167055019) (lf 136352864600136) (lf 129205167055019) (lf 129205167055019)) (lf 44535120437257) (lf 6913040483)) (node (node (lf 3422773267) (lf 3539303) (lf 3422773267) (lf 3422773267)) (lf 11363464596172608782356) (lf 16040714443) (lf 13355929156955920744490)) (node (node (lf 101715631349909) (lf 15704563818) (lf 101715631349909) (lf 101715631349909)) (lf 34638576050203) (lf 118761685827734) (lf 811059)) (node (node (lf 15100813465) (lf 1966097) (lf 15100813465) (lf 15100813465)) (lf 1597507) (lf 121510733455565) (lf 3178761))) (node (node (node (lf 368657) (lf 3342663) (lf 368657) (lf 368657)) (node (lf 12684992677) (lf 16107880534) (lf 12684992677) (lf 12684992677)) (lf 12175328513094859710530) (lf 1603336999258325028)) (node (node (lf 83418980732527781374738436) (lf 3539315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34638307680279) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 120407194820755) (lf 12214919222) (lf 120407194820755) (lf 120407194820755)) (lf 12685107373) (lf 136903762026697) (lf 2072763)) (node (node (lf 55528894341157) (lf 128653061865496) (lf 55528894341157) (lf 55528894341157)) (lf 55530505150531) (lf 6510338139) (lf 3358995))) (node (node (node (lf 647185) (lf 3424597) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (lf 6241755211) (lf 130857387475110)) (node (node (lf 47832447000599) (lf 3539325) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 1744981) (lf 1957999)) (node (node (lf 12684894365) (lf 15704342535) (lf 12684894365) (lf 12684894365)) (lf 4228309039) (lf 52232909905947) (lf 1153060608667254972)) (node (node (lf 10847144907794593103878) (lf 138550545711156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125908377215173) (lf 123710025162911) (lf 3277089)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 1450121) (lf 128655343566906) (lf 1450121) (lf 1450121)) (lf 118211393167559) (lf 141302345490593)) (node (node (lf 1187977) (lf 3490145) (lf 1187977) (lf 1187977)) (lf 3959840787) (lf 5436465223) (lf 2040009)) (node (node (lf 31337759301641) (lf 14228168788) (lf 31337759301641) (lf 31337759301641)) (lf 16711622837) (lf 52232641470487) (lf 132507192107185)) (node (node (lf 12819095703) (lf 14362001425) (lf 12819095703) (lf 12819095703)) (lf 12685090977) (lf 53332555767885) (lf 3195139))) (node (node (node (lf 319495) (lf 3162431) (lf 319495) (lf 319495)) (node (lf 1053944578930204834) (lf 123159530176596) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477224663142154248) (lf 7181492323)) (node (node (lf 10403094675) (lf 3457387) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 7969822190145161576596) (lf 16644087928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11584834533905444192282) (lf 119311441764553) (lf 3080313)) (node (node (lf 2885984291) (lf 16912449553) (lf 2885984291) (lf 2885984291)) (lf 6644342851) (lf 139103322218709) (lf 3178765))) (node (node (node (lf 9887797121271134814212) (lf 3162443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 15369543845)) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (lf 11437260579666835947542) (lf 8855446076609906966672) (lf 139104127639725)) (node (node (lf 1946378261) (lf 14227767303) (lf 1946378261) (lf 1946378261)) (lf 103916399665309) (lf 123709622395033) (lf 138554170359994)) (node (node (lf 12148056227) (lf 100067638165556) (lf 12148056227) (lf 12148056227)) (lf 55531042054213) (lf 6510338079) (lf 3277077))) (node (node (node (lf 647199) (lf 3408215) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 138553766936676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315529805) (lf 1892581)) (node (node (lf 84023517438318590189256710) (lf 1089543) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1405154423445291032) (lf 1531274456545771588) (lf 7449960495)) (node (node (lf 14832607389) (lf 16643981319) (lf 14832607389) (lf 14832607389)) (lf 12819325103) (lf 12765570287955624935450) (lf 770110)) (node (node (lf 12282355879) (lf 117659958689846) (lf 12282355879) (lf 12282355879)) (lf 8412670170696942895236) (lf 1008928926440472734) (lf 3178789))))) (node (node (node (node (node (lf 286727) (lf 3227943) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 128655075131446) (lf 127005875298467) (lf 127005875298467)) (lf 56629748359235) (lf 53332689952801)) (node (node (lf 1302663) (lf 3391835) (lf 1302663) (lf 1302663)) (node (lf 16174686381) (lf 16108044394) (lf 16174686381) (lf 16174686381)) (lf 13758980293) (lf 2040039)) (node (node (lf 100615985504407) (lf 10200743941) (lf 100615985504407) (lf 100615985504407)) (lf 136901614297269) (lf 121510599237829) (lf 132507192090831)) (node (node (lf 2080595991) (lf 10201735192) (lf 2080595991) (lf 2080595991)) (lf 105015911309471) (lf 999920078253801626) (lf 17249050873))) (node (node (node (lf 73733) (lf 3178809) (lf 73733) (lf 73733)) (node (lf 58827831861283) (lf 117661166649416) (lf 58827831861283) (lf 58827831861283)) (lf 127008023109831) (lf 123709622460577)) (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (lf 33538661834789) (lf 7449731143) (lf 59930565173323)) (node (node (lf 10330428900450345598984) (lf 15033171973) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1531963) (lf 1540282755446259734) (lf 141303419347153)) (node (node (lf 53328528777241) (lf 15033573472) (lf 53328528777241) (lf 53328528777241)) (lf 17248428193) (lf 68725718556749) (lf 3293443))) (node (node (node (lf 1630343) (lf 3457347) (lf 1630343) (lf 1630343)) (node (lf 7315234859) (lf 136353669906516) (lf 7315234859) (lf 7315234859)) (lf 13490495625) (lf 1876069)) (node (node (lf 46730922074131) (lf 3309935) (lf 46730922074131) (lf 46730922074131)) (lf 103366241058964) (lf 12396644407632502292496) (lf 68726792478765)) (node (node (lf 50031738724379) (lf 1105937) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860085) (lf 123709622509721) (lf 17249018073)) (node (node (lf 6644129827) (lf 109961363914776) (lf 6644129827) (lf 6644129827)) (lf 13356277955) (lf 139103053717661) (lf 3326221))) (node (node (node (lf 1679493) (lf 3211601) (lf 1679493) (lf 1679493)) (node (lf 7449468967) (lf 138553095848026) (lf 7449468967) (lf 7449468967)) (lf 129207314800843) (lf 1612349146651181126)) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642742935) (lf 5704933395) (lf 139104396091565)) (node (node (lf 4093878293) (lf 14630838362) (lf 4093878293) (lf 4093878293)) (lf 16980091037) (lf 9150593986187843141784) (lf 208915598639164)) (node (node (lf 125906229502117) (lf 119858847760436) (lf 125906229502117) (lf 125906229502117)) (lf 112713432342723) (lf 6376054863) (lf 3490073)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368229) (lf 109963645616186) (lf 1368229) (lf 1368229)) (lf 56630687883331) (lf 1585320401457250336)) (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 16913399932) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 1974501)) (node (node (lf 118209782210711) (lf 12214255621) (lf 118209782210711) (lf 118209782210711)) (lf 12416639129) (lf 120960776315076) (lf 131407411994831)) (node (node (lf 6375596055) (lf 12215001142) (lf 6375596055) (lf 6375596055)) (lf 12819341473) (lf 68725987057755) (lf 141303956250849))) (node (node (node (lf 1122437) (lf 3359035) (lf 1122437) (lf 1122437)) (node (lf 96218878664867) (lf 126457259802696) (lf 96218878664867) (lf 96218878664867)) (lf 44535120453701) (lf 9445746397716005126304)) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (lf 31339638464533) (lf 14966989007) (lf 61030076801067)) (node (node (lf 101715094462613) (lf 15435874309) (lf 101715094462613) (lf 101715094462613)) (lf 33539064487963) (lf 122609976533143) (lf 16174948529)) (node (node (lf 15100813471) (lf 15436226662) (lf 15100813471) (lf 15100813471)) (lf 1153025970829394080) (lf 123709890977997) (lf 3482023))) (node (node (node (lf 13490135177) (lf 3162439) (lf 13490135177) (lf 13490135177)) (node (lf 11611234469) (lf 125358687682646) (lf 11611234469) (lf 11611234469)) (lf 58829979639883) (lf 59930162274341)) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (lf 34638441930775) (lf 132505178595529) (lf 13429788191944845393964)) (node (node (lf 10404368998033204142098) (lf 12080021511) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570810909) (lf 123709622493385) (lf 140754200232120)) (node (node (lf 93469629776035) (lf 123155503644696) (lf 93469629776035) (lf 93469629776035)) (lf 1613893) (lf 9298167940976408625308) (lf 3260687))) (node (node (node (lf 918828892453732484) (lf 3342675) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819243183) (lf 16107962464) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 13208364209366475784230)) (node (node (lf 47830433718291) (lf 3441021) (lf 47830433718291) (lf 47830433718291)) (lf 855785096552431766) (lf 6107586627) (lf 9298240007368016167084)) (node (node (lf 10537361557) (lf 15301927012) (lf 10537361557) (lf 10537361557)) (lf 4228341815) (lf 52233044189211) (lf 16980484317)) (node (node (lf 56628540137507) (lf 128654940913716) (lf 56628540137507) (lf 56628540137507)) (lf 125907840311491) (lf 123710025195727) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 1450149) (lf 123157785346106) (lf 1450149) (lf 1450149)) (lf 113812943986883) (lf 141302345490653)) (node (node (lf 139273) (lf 3375457) (lf 139273) (lf 139273)) (lf 3691405347) (lf 15906611405) (lf 16712081609)) (node (node (lf 1253401) (lf 13422362629) (lf 1253401) (lf 1253401)) (lf 12416622745) (lf 990910679573102740) (lf 1076488969238724782)) (node (node (lf 14966595743) (lf 13422960712) (lf 14966595743) (lf 14966595743)) (lf 17248542905) (lf 51133398294557) (lf 1157563659344281824))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 837765199746654370) (lf 138551887888456) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154308) (lf 7181475939)) (node (node (lf 5570256915) (lf 3359083) (lf 5570256915) (lf 5570256915)) (lf 11363446580124630417428) (lf 14966972615) (lf 13355938164155175485482)) (node (node (lf 119307817394325) (lf 1966085) (lf 119307817394325) (lf 119307817394325)) (lf 11584834534455804051498) (lf 999917878962077846) (lf 679987)) (node (node (lf 8264866511433774596240) (lf 1966225) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4765294659) (lf 139103053766869) (lf 3211529))) (node (node (node (lf 630801) (lf 3408201) (lf 630801) (lf 630801)) (node (lf 15906218149) (lf 136353804124246) (lf 15906218149) (lf 15906218149)) (lf 12175328519692063703115) (lf 13134568224772871192612)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 30239992635415) (lf 132506252353737) (lf 130307900350669)) (node (node (lf 837756402579759250) (lf 12483354682) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107357) (lf 119311307448473) (lf 1925339)) (node (node (lf 10773132750418740527108) (lf 16107372568) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 55531042021443) (lf 6510338135) (lf 3391763))) (node (node (node (lf 253959) (lf 3473749) (lf 253959) (lf 253959)) (node (lf 12819226791) (lf 128658162139236) (lf 12819226791) (lf 12819226791)) (lf 7315497035) (lf 16175128805)) (node (node (lf 47832446984211) (lf 3383707) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 51132995625029) (lf 7449960551)) (node (node (lf 14832378013) (lf 15704580202) (lf 14832378013) (lf 14832378013)) (lf 4228309023) (lf 50033349713947) (lf 7449862207)) (node (node (lf 11745419427) (lf 102266795671606) (lf 11745419427) (lf 11745419427)) (lf 125908377247941) (lf 122610245099727) (lf 3293473)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 828759099600830600) (lf 16107651130) (lf 828759099600830600) (lf 828759099600830600)) (lf 127008023060679) (lf 123709890961617)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 6376005711) (lf 1117024664420122824)) (node (node (lf 18143619751945) (lf 14362001413) (lf 18143619751945) (lf 18143619751945)) (lf 1515673) (lf 52232641372183) (lf 16175194321)) (node (node (lf 14966579351) (lf 14362484822) (lf 14966579351) (lf 14966579351)) (lf 12685025441) (lf 68725987057749) (lf 3219847))) (node (node (node (lf 581639) (lf 3211583) (lf 581639) (lf 581639)) (node (lf 1053944579064422562) (lf 125358553464916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477224663142137864) (lf 6913024067)) (node (node (lf 10403111059) (lf 3178861) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 1712209) (lf 68726792478821)) (node (node (lf 7969822186296669536392) (lf 16912449541) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819341499) (lf 136903762043093) (lf 25233924152)) (node (node (lf 3422855203) (lf 16912621692) (lf 3422855203) (lf 3422855203)) (lf 5033746499) (lf 123709890928797) (lf 3195149))) (node (node (node (lf 1286289) (lf 3195211) (lf 1286289) (lf 1286289)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (lf 11437233557518980268054) (lf 8855446076609772716176) (lf 139104396091621)) (node (node (lf 4093878299) (lf 14228185172) (lf 4093878299) (lf 4093878299)) (lf 12685058221) (lf 136904298930329) (lf 2072701)) (node (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (lf 55531042086981) (lf 6376087639) (lf 3162391))) (node (node (node (lf 9961593105864873607174) (lf 3424599) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1450159) (lf 128658296356966) (lf 1450159) (lf 1450159)) (lf 6241755205) (lf 16712081639)) (node (node (lf 84023517546408279781031942) (lf 139269) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1405189058262908952) (lf 1531274456545771540) (lf 7449927759)) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (lf 12819325087) (lf 12765561280206010400794) (lf 7382745150)) (node (node (lf 15503581351) (lf 119858981978166) (lf 15503581351) (lf 15503581351)) (lf 8412670172895966150788) (lf 1004422578034032798) (lf 3195173))))) (node (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 16107618358) (lf 127005875364007) (lf 127005875364007)) (lf 47834058006599) (lf 53332555735073)) (node (node (lf 1433735) (lf 3440987) (lf 1433735) (lf 1433735)) (node (lf 16174686381) (lf 136355146301546) (lf 16174686381) (lf 16174686381)) (lf 14832738507) (lf 1892553)) (node (node (lf 118208171548823) (lf 10201636888) (lf 118208171548823) (lf 118208171548823)) (lf 1515703) (lf 121510599237781) (lf 132507192090799)) (node (node (lf 4228112411) (lf 12080021521) (lf 4228112411) (lf 4228112411)) (lf 860289795624386718) (lf 1810525) (lf 141304224686305))) (node (node (node (lf 172037) (lf 3211577) (lf 172037) (lf 172037)) (node (lf 10994520702001000833058) (lf 119860189937736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7896134315035445444742) (lf 9445746397716005191888)) (node (node (lf 1812111379) (lf 3506533) (lf 1812111379) (lf 1812111379)) (lf 33538661834773) (lf 7449862223) (lf 59930565173291)) (node (node (lf 10330428900450345582600) (lf 15033475168) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 34638710399027) (lf 12617996332616565440534) (lf 132507057660081)) (node (node (lf 10625473221738958618640) (lf 15301640209) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295642878112) (lf 68725718556701) (lf 3350935))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 4094009381) (lf 138552693194836) (lf 4094009381) (lf 4094009381)) (lf 7969930299079227113608) (lf 59930162520133)) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163456660) (lf 114912858317001) (lf 68726792429645)) (node (node (lf 50031738740763) (lf 1187975) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860077) (lf 136903762043081) (lf 17249018041)) (node (node (lf 87650737709102135901454371) (lf 116558433779736) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13624713411) (lf 8265136760400524181660) (lf 3162383))) (node (node (node (lf 1417373) (lf 3342673) (lf 1417373) (lf 1417373)) (node (lf 7449600047) (lf 125359358771296) (lf 7449600047) (lf 7449600047)) (lf 981897982156300482) (lf 1612349146651181094)) (node (node (lf 7822230220957683957892) (lf 3375485) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465954168998) (lf 6107619411) (lf 139104127590605)) (node (node (lf 6241361941) (lf 15033171975) (lf 6241361941) (lf 6241361941)) (lf 139100905971885) (lf 9150593986187708924056) (lf 1711436585126035516)) (node (node (lf 8412526040113556504708) (lf 123157382692916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111478853827) (lf 6376054815) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 1450151) (lf 116560715481146) (lf 1450151) (lf 1450151)) (lf 56630687948871) (lf 1585320401323032608)) (node (node (lf 1695919) (lf 3162463) (lf 1695919) (lf 1695919)) (node (lf 3557187619) (lf 138555109113976) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 16711983305)) (node (node (lf 6715326495144419672198) (lf 12214902838) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16711622839) (lf 120960776315028) (lf 1080995317913796814)) (node (node (lf 6375858207) (lf 12482723857) (lf 6375858207) (lf 6375858207)) (lf 17248542909) (lf 53332555816989) (lf 17249018097))) (node (node (node (lf 1220741) (lf 3391803) (lf 1220741) (lf 1220741)) (node (lf 102816082665643) (lf 128656283091016) (lf 102816082665643) (lf 102816082665643)) (lf 40136939708425) (lf 9445746397715736690848)) (node (node (lf 3422740499) (lf 3457383) (lf 3422740499) (lf 3422740499)) (lf 33538661720085) (lf 16040730831) (lf 13355938164705535475786)) (node (node (lf 119307817394327) (lf 15436128358) (lf 119307817394327) (lf 119307817394327)) (lf 34638576115755) (lf 122060287959238) (lf 9445818464107209818288)) (node (node (lf 10805813401) (lf 15704342545) (lf 10805813401) (lf 10805813401)) (lf 1153025970560958624) (lf 139103322218715) (lf 3514795))) (node (node (node (lf 7379382255801213173892) (lf 3211591) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992683) (lf 126458199326806) (lf 12684992683) (lf 12684992683)) (lf 58829979607107) (lf 1603340847750594628)) (node (node (lf 46732801187861) (lf 3473779) (lf 46732801187861) (lf 46732801187861)) (lf 31339772698647) (lf 132506252353743) (lf 139104396091627)) (node (node (lf 10404369013426501156891) (lf 12080701492) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11658617006051033448476) (lf 136904298930389) (lf 2072811)) (node (node (lf 1351717) (lf 125354526933016) (lf 1351717) (lf 1351717)) (lf 46734143692867) (lf 1826911) (lf 3293455))) (node (node (node (lf 253969) (lf 3375445) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 136354475212896) (lf 11745452199) (lf 11745452199)) (lf 5436448843) (lf 16040911047)) (node (node (lf 30238650343447) (lf 3473789) (lf 30238650343447) (lf 30238650343447)) (lf 104465886920854) (lf 6107586579) (lf 8855504637150434525356)) (node (node (lf 12684861595) (lf 15435874311) (lf 12684861595) (lf 12684861595)) (lf 4228341807) (lf 51133398278171) (lf 16980353213)) (node (node (lf 56628540203047) (lf 16107601972) (lf 56628540203047) (lf 56628540203047)) (lf 125908377182403) (lf 123710025195679) (lf 3178785)))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 1515685) (lf 125356808634426) (lf 1515685) (lf 1515685)) (lf 118210990497987) (lf 123710025179297)) (node (node (lf 270353) (lf 3408225) (lf 270353) (lf 270353)) (lf 3691405331) (lf 8707854109071898132676) (lf 2040049)) (node (node (lf 18143619768341) (lf 13422862408) (lf 18143619768341) (lf 18143619768341)) (lf 16711622837) (lf 1761367) (lf 16175194349)) (node (node (lf 10671579287) (lf 14227767313) (lf 10671579287) (lf 10671579287)) (lf 12819243169) (lf 68725718605901) (lf 3162371))) (node (node (node (lf 73735) (lf 3178813) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 117661971955796) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101424440460528091144) (lf 6778806339)) (node (node (lf 82814444134824463330082835) (lf 3391851) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464594523139899412) (lf 16040714439) (lf 15906726059)) (node (node (lf 119309428007061) (lf 1966213) (lf 119309428007061) (lf 119309428007061)) (lf 11584834534455804051482) (lf 122060220711062) (lf 203416228479026)) (node (node (lf 1335331) (lf 16643981329) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 121510733455517) (lf 3227913))) (node (node (node (lf 237573) (lf 3457353) (lf 237573) (lf 237573)) (node (lf 15906349229) (lf 138552827412566) (lf 15906349229) (lf 15906349229)) (lf 113813212455107) (lf 1603340847750348836)) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (lf 34638307581975) (lf 8265082710607389065360) (lf 130307900350637)) (node (node (lf 981871590655615122) (lf 13422362631) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091067) (lf 136903762026649) (lf 1925307)) (node (node (lf 10773348923200854310916) (lf 136349643374616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 46734412161093) (lf 53332690001951) (lf 3178773))) (node (node (node (lf 647175) (lf 3490133) (lf 647175) (lf 647175)) (node (lf 16040452263) (lf 16107995236) (lf 16040452263) (lf 16040452263)) (lf 5436448837) (lf 16711999717)) (node (node (lf 47832447049751) (lf 57349) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136281) (lf 51132995624981) (lf 61030076833839)) (node (node (lf 12684861589) (lf 1966087) (lf 12684861589) (lf 12684861589)) (lf 11732412989545260630046) (lf 12765570287955625001034) (lf 901214)) (node (node (lf 12282290339) (lf 109963377180726) (lf 12282290339) (lf 12282290339)) (lf 7822338331541218279556) (lf 122610245099679) (lf 3359011)))) (node (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (lf 118211393151171) (lf 141302345474265)) (node (node (lf 1450129) (lf 3375461) (lf 1450129) (lf 1450129)) (lf 33538930286643) (lf 7449747535) (lf 1925227)) (node (node (lf 31338296188949) (lf 14362386518) (lf 31338296188949) (lf 31338296188949)) (lf 2039993) (lf 1540282755446358086) (lf 17248952557)) (node (node (lf 14966841503) (lf 14630469649) (lf 14966841503) (lf 14966841503)) (lf 17248526497) (lf 53332555767837) (lf 3227907))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (lf 13490512069) (lf 6913024035)) (node (node (lf 84672462880915) (lf 3342701) (lf 84672462880915) (lf 84672462880915)) (lf 103366442524836) (lf 53331750412361) (lf 59930565189709)) (node (node (lf 7969822190145161576584) (lf 16912523388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855787295844155546) (lf 119311441764505) (lf 25233924152)) (node (node (lf 6644080675) (lf 98966247473176) (lf 6644080675) (lf 6644080675)) (lf 5570617411) (lf 139103322218701) (lf 3244301))) (node (node (node (lf 1417361) (lf 3244363) (lf 1417361) (lf 1417361)) (node (lf 4228243499) (lf 128657491050586) (lf 4228243499) (lf 4228243499)) (lf 129206375243971) (lf 129757741613220)) (node (node (lf 117110136316053) (lf 3473785) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579666835849238) (lf 5839167571) (lf 132507057823949)) (node (node (lf 6241361947) (lf 14362001415) (lf 6241361947) (lf 6241361947)) (lf 12685058205) (lf 136903761928345) (lf 68726792364093)) (node (node (lf 125906229436579) (lf 109963242962996) (lf 125906229436579) (lf 125906229436579)) (lf 97926090784102505085681668) (lf 52232909938719) (lf 3211543))) (node (node (node (lf 1302673) (lf 3473751) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 16108011622) (lf 16174686383) (lf 16174686383)) (lf 7315497029) (lf 16175128777)) (node (node (lf 87421443301523) (lf 1187845) (lf 87421443301523) (lf 87421443301523)) (lf 12416639157) (lf 1531270608053633044) (lf 7449927727)) (node (node (lf 2214846487) (lf 16912449543) (lf 2214846487) (lf 2214846487)) (lf 12819292335) (lf 12765570287405265141786) (lf 7382745150)) (node (node (lf 15503646887) (lf 123157516910646) (lf 15503646887) (lf 15503646887)) (lf 8412670172896167501956) (lf 1843297) (lf 3227941))))) (node (node (node (node (node (lf 548883) (lf 3162411) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 136351656640566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630151028807) (lf 1585320401457348688)) (node (node (lf 1695879) (lf 3490139) (lf 1695879) (lf 1695879)) (node (lf 1974449) (lf 138554169589866) (lf 1974449) (lf 1974449)) (lf 15906480331) (lf 16712081637)) (node (node (lf 118209782161559) (lf 12080021509) (lf 118209782161559) (lf 118209782161559)) (lf 12416639129) (lf 119311307415701) (lf 132507192058063)) (node (node (lf 6375596059) (lf 12080783412) (lf 6375596059) (lf 6375596059)) (lf 12819341497) (lf 53332555817045) (lf 17249050865))) (node (node (node (lf 303109) (lf 3277113) (lf 303109) (lf 303109)) (node (lf 10994736874783114616866) (lf 123158724870216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486430125394151096454) (lf 8302034753247350751392)) (node (node (lf 3422724115) (lf 3359079) (lf 3422724115) (lf 3422724115)) (lf 29140480991253) (lf 14027448523) (lf 59930564976683)) (node (node (lf 88520954929301) (lf 15301640197) (lf 88520954929301) (lf 88520954929301)) (lf 34638710399019) (lf 122610110881943) (lf 17248952529)) (node (node (lf 10625756950164884652048) (lf 15302008932) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1153025970829459632) (lf 105180088500219139439820828) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 3227973) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315234853) (lf 119861129461846) (lf 7315234853) (lf 7315234853)) (lf 1663051) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 132505178595533) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 10200743943) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860061) (lf 119311441666201) (lf 141303956054201)) (node (node (lf 11476967587) (lf 117657945423896) (lf 11476967587) (lf 11476967587)) (lf 13624729795) (lf 9298167940976811278492) (lf 3211535))) (node (node (node (lf 1679517) (lf 3227987) (lf 1679517) (lf 1679517)) (node (lf 11879702699) (lf 126458870415456) (lf 11879702699) (lf 11879702699)) (lf 1053955576194228418) (lf 1612345298024710182)) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (lf 104465954168982) (lf 5839151171) (lf 139104127590573)) (node (node (lf 6241624093) (lf 15033491552) (lf 6241624093) (lf 6241624093)) (lf 9298010295745849426076) (lf 1794139) (lf 17249050861)) (node (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 125907571876035) (lf 105784551419033653416149022) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 1515687) (lf 117660227125306) (lf 1515687) (lf 1515687)) (lf 98530627489893313900199942) (lf 123710025212121)) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187603) (lf 14832738501) (lf 2040037)) (node (node (lf 7895918115861830975622) (lf 12482723845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297241) (lf 118761551593620) (lf 1080995317913796782)) (node (node (lf 10805829787) (lf 12483436602) (lf 10805829787) (lf 10805829787)) (lf 12819308721) (lf 51133398294605) (lf 17249018081))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (node (lf 129204361715875) (lf 16107765832) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453641) (lf 9445746396616225063072)) (node (node (lf 5570224147) (lf 3506535) (lf 5570224147) (lf 5570224147)) (lf 11363464596172608782372) (lf 13893198023) (lf 13355938164705535475754)) (node (node (lf 119307280507017) (lf 15704342533) (lf 119307280507017) (lf 119307280507017)) (lf 34638576115739) (lf 122060287959190) (lf 811091)) (node (node (lf 15100813469) (lf 15704662122) (lf 15100813469) (lf 15100813469)) (lf 1153024871049330848) (lf 123709890977949) (lf 3383707))) (node (node (node (lf 237585) (lf 3227975) (lf 237585) (lf 237585)) (node (lf 12685025453) (lf 128657222615126) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 1603340847750594596)) (node (node (lf 83417800140907063963435012) (lf 3506547) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34638307680295) (lf 123709085556937) (lf 132507057873101)) (node (node (lf 120407194837147) (lf 12214255623) (lf 120407194837147) (lf 120407194837147)) (lf 12685107381) (lf 123709622493337) (lf 2072795)) (node (node (lf 55528894275619) (lf 126454038577176) (lf 55528894275619) (lf 55528894275619)) (lf 55530236715075) (lf 53332690034775) (lf 3326223))) (node (node (node (lf 385041) (lf 3391829) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 138553498501216) (lf 12819226795) (lf 12819226795)) (lf 5167996997) (lf 15503777959)) (node (node (lf 47830836387863) (lf 3506557) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 102157552558725185994768402) (lf 9298226494919463764140)) (node (node (lf 10805813397) (lf 15436144742) (lf 10805813397) (lf 10805813397)) (lf 4228341791) (lf 52232909905995) (lf 139104127525053)) (node (node (lf 10846928735012479320070) (lf 136351522422836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 117111747322053) (lf 123710025162959) (lf 3211553)))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 1515697) (lf 126456320278586) (lf 1515697) (lf 1515697)) (lf 127007083520195) (lf 123710025113761)) (node (node (lf 663569) (lf 3440993) (lf 663569) (lf 663569)) (lf 3959840803) (lf 1695823) (lf 1974473)) (node (node (lf 18143619768329) (lf 14227767301) (lf 18143619768329) (lf 18143619768329)) (lf 12416622745) (lf 52232641470535) (lf 132507192107217)) (node (node (lf 12819095707) (lf 14228267092) (lf 12819095707) (lf 12819095707)) (lf 17248542881) (lf 68725718605853) (lf 3187075))) (node (node (node (lf 188423) (lf 3277117) (lf 188423) (lf 188423)) (node (lf 1053944579064430763) (lf 119860995244116) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1477220814650114056) (lf 6778806307)) (node (node (lf 10134659219) (lf 3441003) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608667668) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 6789122479188201341064) (lf 16643981317) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584825526706189451290) (lf 123709622509781) (lf 2039929)) (node (node (lf 2617548835) (lf 16644186232) (lf 2617548835) (lf 2617548835)) (lf 5570601027) (lf 123709890928845) (lf 3293449))) (node (node (node (lf 630813) (lf 3490121) (lf 630813) (lf 630813)) (node (lf 8707709976289488486564) (lf 123159932829786) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 15906676933)) (node (node (lf 117110136283283) (lf 3408249) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579666835947558) (lf 8855378520966094717072) (lf 139104127639757)) (node (node (lf 1286173) (lf 13422878792) (lf 1286173) (lf 1286173)) (lf 103916399665325) (lf 136904298930377) (lf 1794235)) (node (node (lf 11611185315) (lf 138548666662936) (lf 11611185315) (lf 11611185315)) (lf 55530505183301) (lf 6510338127) (lf 3227925))) (node (node (node (lf 385055) (lf 3359063) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (lf 6241787981) (lf 15504023753)) (node (node (lf 84022336846697872777953286) (lf 1105925) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279119897) (lf 46734814781461) (lf 7449960527)) (node (node (lf 14832345237) (lf 1966215) (lf 14832345237) (lf 14832345237)) (lf 12819325111) (lf 12765570287955625000986) (lf 901182)) (node (node (lf 15503515811) (lf 116560447045686) (lf 15503515811) (lf 15503515811)) (lf 8412634141899923931268) (lf 1008928926708908190) (lf 3457315)))) (node (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831877675) (lf 138550948364346) (lf 58827831877675) (lf 58827831877675)) (lf 127007486173379) (lf 123709890961569)) (node (node (lf 1712273) (lf 3391845) (lf 1712273) (lf 1712273)) (lf 31339638579237) (lf 7449731147) (lf 61030211084363)) (node (node (lf 10330428900450345598996) (lf 14630469637) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16711622809) (lf 1540282755446358038) (lf 16175177937)) (node (node (lf 1318945) (lf 14630920282) (lf 1318945) (lf 1318945)) (lf 12416589985) (lf 68725987057741) (lf 3252619))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 128657088397396) (lf 3020251173) (lf 3020251173)) (lf 14027399365) (lf 7181459523)) (node (node (lf 1220629) (lf 3211631) (lf 1220629) (lf 1220629)) (lf 103366442524820) (lf 53331750395977) (lf 59930565189677)) (node (node (lf 7969822190145161560200) (lf 139271) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 123709622509769) (lf 25233924152)) (node (node (lf 2886000675) (lf 100065759117336) (lf 2886000675) (lf 2886000675)) (lf 6644392003) (lf 139103322218653) (lf 3260685))) (node (node (node (lf 1679505) (lf 3342667) (lf 1679505) (lf 1679505)) (node (lf 7449468971) (lf 16107913306) (lf 7449468971) (lf 7449468971)) (lf 129207314784459) (lf 1892455)) (node (node (lf 117110136348821) (lf 3506553) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 6107603027) (lf 132507057823917)) (node (node (lf 4093911069) (lf 14362402902) (lf 4093911069) (lf 4093911069)) (lf 16980091061) (lf 9150593986187843240136) (lf 208915598770268)) (node (node (lf 12148121765) (lf 116560312827956) (lf 12148121765) (lf 12148121765)) (lf 97926681079912863791333380) (lf 6376087631) (lf 3227927))) (node (node (node (lf 1433745) (lf 3490135) (lf 1433745) (lf 1433745)) (node (lf 16174686383) (lf 136354877866086) (lf 16174686383) (lf 16174686383)) (lf 7315628109) (lf 1974503)) (node (node (lf 100615582834835) (lf 1089553) (lf 100615582834835) (lf 100615582834835)) (lf 12416639157) (lf 12544200348022960848916) (lf 13503516619794991923246)) (node (node (lf 4228128799) (lf 16912539772) (lf 4228128799) (lf 4228128799)) (lf 12819292319) (lf 14967087323) (lf 141304224751857)) (node (node (lf 100617059360931) (lf 125356540198966) (lf 100617059360931) (lf 100617059360931)) (lf 1630279) (lf 53332690051153) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229c216821b03ce1eb63798664885b26bc319869713260f644cb8695136e1cfc46f87ad0fc623543d788a710320f3c37986630cca10242168407133614f44c18c0b060a262a605cc0d18160c444c34c0d928223f404880e901da2af2605c289128223f404882d9024604840bf80c1157930264c986971365301e33f89b2980b1cb44d94c038f720162600c78713652ffe17b873c97fb2fbc3b14a97952e23625fdc4dd17f3032c27d4bf787b219325fac79113651e563cb879497e7102428e4bf191be2c8c27d4bef91d62fb63d488d90e792fae1ec864d163613e25f4c7770ef212942ec8be780f61bfc3e6888f11852166470885897cb0f1424183fa96570d8c5954be3860a0b925f0c1af0b7e18a25efc48f07e92f7624783fa97b7026c04f899b134615043164bd98e9e17445304bd7863606c409e4bd586be0afa5e9c53d0a612f462f78624959f1c245674bcf8b6e142a5e6cae9122d2f2e14383a697932b1c39c4bc791ae1ce25e2c1f505d12f0e5bc87389783231442a4bbf883214ca5dec027004a0a245994bbb8b9e18225cac0e716912e3e1b58b6e96d724bc35d892696c32c5446b4b41972621d2593cb150a0121ee46d887a95eb2abc28e48f591e621da41ecadb113910d641e892a80ab039c5938937086a03c4485805505ee2d0241ecafd124d1fb603d83750f96230441e4055886a03c44858b27126e03bc073802500461cf446b88df0f4e1eb440887e3024a015457a890680ab015447d8b4305fa0da41748b6f034e1fb43cb87c511ea2d82597c4090cc510d60738b27126e10d45b5890b05ee2cbc4088af595ea243c5c0c305173d2dae593893705ee009c0128289056620443d388d7164e2e0221acb27126e10d448580e71683241c17e82e903fa24ac39c88d70f4e227c57e89270d1624ca3edc7db11c21fb259dc49b171d23d647a83691685180e1888b62886b241c3018434911b0c4459d443580460094593893705ea246c07380ed172a04940cf805511f61cf446b88dd0f4e1eac437885516d61ddc3bc84a5086a248c0d387ed0f2e22342f38ae916812dae1b4836b121e0d3c18883a88c07246c3018b6b12752d9613d83a496b300a40128b5891230d3c15e4603920e2d940118025164e24dc17a873d11be1eb43f18125033e23743d5885511ae1e9c437875b01ce17f43c984350ef20da41b5890f069e18061888287074910d601480250046173430186010a02245c29785350a720ffc21a47cf91221e9603d87a50f9d2ee61a18334976f21bc4748894976b1ccc27e4bb38786109a5d8c6fb0ee92ebe14482b28dbb1b740354bad97521d8a5d5cb1d15b12bf6014802715f92e163708b8497532a544094ba7952a21c25d2c6310cc52e8e2048ba18c62199a5cfc37705cd2e7637e8776886b10d44894b9b84e6023a5ccc8750ec61eb44774b978bbe1bdc3be4b958fc62e4e3d688df0e792e462eb860b171f12743ba4b8d862a1d2a5c5c8e910212e262f4852e970f23a444f4b858dc601aa5c1c31d0e952e0639e893696ff226c3f14b6596ca248a5bec6f30cd52dee1f7850a96f31ea446c47e591c21f925bbc779094a1dda5bac07b02961f1c5b9c8e30fcd2dc61b48b6f8ba61de25b6c45507912dae3c3893296d30da43bc4b678a3a128c3ba4b658f2224ca5b1c28707592d7e014802516bd2d860fe892a96bf137427e4b5d86060b9a5adc3e90a151b9e373806a96b3166c2804b57838e08d25aac5cd0ee92d4e14383aa96a3235c5a7c8e911cd2d363d388e70ec52d2e29d874a969307f41744ae9805200945744b478ba21de25a2c5cd0a5d2d0e17e82e6966f17d429a48f591f623d43bc8777094a2cda5a0c9170a6e2cfe2978b3d8b9a1de2571cae310312cee14383ae96732cc41574b378dfa01ea59ac6f10eed2cce1598b3190222cbe3d38b2d91ae1cf2595c36100d52ca617f82e8964f1a544994b2589fa2c8e3d6887496431e0c3a54b1f8ca22c7627e8b1b914623144394b1985662c5e43a88179136205a58ac8e910dd2c4e55c8814962318e4587c6f30cc52c361888b0b869e2c22581c63116052c260f082bc960f198c582cadb11a92c0e01480270ca22b1c39f4b018b161d8a57fc4070cc52bf6318865095f7215446288dc95f30da41764af791a6200a415c7af10552bd61458af3804e00941594af186121d2a20dc41b15cd215e3d68856909f234c4274aef8c721cd2576c409086d2bae17e8ade95d3137c27e4ae78a7214c2572c8550f56237439f4ae38f5e2b8646a873e958b2b144084adf86be0eba56ec28b06860aba56dc8f3114d2b661ec865095af18c43274ad586b601aa569c4df0e692b4629d852e959f1c1c0474acd8c661aec3564acb91e622ca564c6330d652b1e44f8ac591d2235a561c0f501e62af2560c9cb0196279255fc8c511592af60f581ed15372a6c0054abb87a6193255cc7ab11452ade07882d8956b0f6427c4aaf955e21da559c409144d2ac63d3881105612abe3d7886c954f002c0e88aa6955b1f1c555c0590f361eea3cac79500152aa60058aa780b21e5447087b8954b2354551c8f310312a863e288e110c11b663338a668daf1b6436b806a953f0dac3bb4a9d883614b254dc07b0f32238c3e34a998f8e01ea54bc75f152b1ea44754a93918e23cc46a4a91861604f2547c1070a61) (ReplayFast.packedGroup 6 0xbcc17a8987130614f406e813e8bf71734040807d0bf60bbc3098c55813a026c5b483ac8bf717ec61a873d136d17ee4d985fb137617342c2809f013a020403e88d70f4e239c3ba875f0de21ae439686138c26315262bc377131d31562bf85f698a718243b18c4f969e2252626c30f027917ee2fd808100fa16cc2dc85f6989718e43314c0f817e303a624c0d70585307e0838bd2981f0f2c28748ab879611122fdc05f00b617ec2bf85c4903b1ae432645fb8bf630e23d7c8db1039183e46d88aa8bf717ec2f4899f132e137c3078c0f183e261c624898b0512312c46a87af118e1cd462689ab18a626bc3198c4f134d314e3a68c0e98a31b344d94c4f8ce626ca626c6390e9a26ba625c9970bf617a44cf84df183e261c3078c4913160bcc39f4c498b0a30546228c3f1305311e1b4877c988b026c04c8c43820e2a4261fc0cb17e32fc439f4c158136026417782f71829307e3098c0f0eda1d4460dc09d013601fc03e8aeb070a0eaa60ac983020e04f2575c09d01362baa607c5fb00be016c2e585e90b912f2643f889b103d2e4e43c88e911912abe26e840907b2147455784f88bf7020403e857f0bf51dbe3b783aa963b0d3c1c24b0f89ba1a3433a89931356102457acaf5114d2a4e47a88d4928b1b6c4d948b381e2147a451cb9310fd227e43680f110971ebc43b851e8f531bc43ba4505867e0aba208c42d135e18cc4d986930822264c327883d0a09151626e84f88823027c04e808100fe1ae43a18c0e856f10b44d78633017e0adc4c18545132e10442a4855d0f511eae3d588a315b110464d7842d056e260c2a28997017e18cc20889a30a8615643d4c99b132613741ec8baa882326dc4d7842d056e260c2a289970c6610444cd854713261e5e5e48ad8882317f44db89af085a0adc4c185450a2a157c21489af085a0adc4c18545017e265c26e8633128223f4048873911aa235c3d787a710ee21bc44f88a709fa193c60b859d07a61afc02c87b90f2e212c2e987750a3a1bdc37984108a8b02fc2a289bb0c66027c04e85550a7a153c4db899b13461ce446b87a7113e193c35c89b30ba61dd437885518f0e1cb22a2c6330d7615144cb8555100626da2a2c5451346150c2ac899b132613743bf45458b361d7c47587a910e222844538c1b13350ade05f842d0a8a0adc4598551136d229e26e84fa8aa326bc319842d182a268c4dd864f113a22843d787a9114e23ac3af859b132e154429d899313361d0c4d9805f00ba190c37789af0c66027c04e872d0cf61bc459789aa916726bc31988039792193a38ac73515261cfa282c67b161e26aa15bc9af085a02fc2a28c01136618cc15b850513461d3c4cf85d110061d444c78b1d132e141c3b8808100be11a461f889d113e1ebc3d388771166231c46b8715133614ec480c739136d1c564d789451202139428e8735155a0ffc145898b0792261c06b801f0e2a31044d586f3183e1aba620c2030ce130fe4d7842d187718cc3274c1f865a1df258ec63309be161c60f480380be016c58e45059006027c04d808100fa159c61d85050a6e17ec3154c3b8ace02fc04f809b010201f44cb84df0efe264c29f85fb0c56161460fc4fb10e61eac451864e982b150461d899a96631e144d94b1d8a0a17122a2c9af0d7626ec4d98787056e1ae44d786bb137626cc089809f013a020403f805f00b6240439687710e261d3c282867d0cf619b42e280e30ac2183c05b8534856f26bc58e86bb13760d7c2a289b7067e02fc21682b6963b15144db833f017e10b458e82b7930e0bdc59882b6963b0cfc4d786330c9e22843d488eb06be307a3bfcbf707b22c722a2c0bf085a26bc319877f1336150429d85451346265c60a865311461eac43984fd0a02137c2cd899f0e9e26ea60acc15135d1dfe19f8c3f18821ae43bf4c41885a26bc319864f113a1ebc4538c4113262c3c61bcc371355310634989b2961f10245874c3f885a26bc31989bb0d76307447587a91142193a61ec5d30ee930ee2ab854d1326265c26e83d9163a194a216c42d187330d44db4c378cf626ca61ac69513652a5654a88a0885b10b43d38bc6986710243334c31813a02640fe821a985f0d544c74c2d85fa0eba615c3d70c9930a62738794984f1aec3b24c258e9e17ea60fcc1f135d308e2cd875e98431e143b84c1f9376307635d87609837151c29e899317ee265a60cc4e109c62aa260bc6330d7a0f6c3264c158d721aec4dd877f8efe26ca608c94111fa024406180c915511dfe04f809d010201fc3bf8c0f8e5a19ec3894aad85221cd22a2c5450a76264c1ec899690071d3c4cf479f980e26aa216c42d13651e6647187988f372ab403d442d885a19fc4d5442d885a26ca3a3c28905b110b60e689af0c6610b46078747136e1ce446a87af114e30444c381cf03a21bcc46488b5128223f404886650cc61a5c4c98403080e1dd43bb8261031a01ec3e387c90f361e7c3cc880910b6200c00581ef051e0dac39a822509da304e35986af08e6113a608c9af0622303e319809d0132086c0f38743136e1ce446a87af114e1eb2216c65f013e0274040807f085a1ae4389872c9817031c158442d913e07344d78633013a02643268695136e10b4177821b03ce302c33288a70f5e235439c4c0b8de626ba216c9af0c66073434a89b7013a026439f88d50f5e)) (q (ReplayFast.packedGroup 6 0x33c437587630692016423c847d0c1a10ec08b811b05b60acc0db81d4893b0a2439c88d911b632ac46a88f31032225c46e88c510aa235c474881111ce290467a87c50bae1274251860708721d7408d82b08f8b0a246748cef1482265448b895900f61f1c47187bb19e51ee639c8cab11ae23a44738995122e256467587b911c21f1466a87770eea0dc42eb807a99ab245c4ca873911ae23a44738ceb0f7223843e2828919562354479881912b233a403d86fb0cfe28f2302ca410f2228e43028cd48dd7167c3ae8059048e0aba302ccaf13ee32dc5218a410f2228e43c38a45197e288439c8cab11aa23cc40c88dd118a215446b88e91022239c1438995122e256437589df05120bcc6748cef19ea067c1d2833f0ec21d8c15882af0b3e181412380590f721efc47088c10f8a1fc403d81a50946046c21c4cf58e72235c47488e719de2354479881905120bcc67488d911b632ac44b8995122e25645c8807b0f8e238c3dd8ceb19e733c43458a3a87c310e421d83b307c133c636286c700b133be2d08ced86961d8a675c7610ebe0d2c1a4859f00b133a6132826305ad32ae1b98b0b8bb21de2375cb0b14761bac35d8caa8dd728e43af858b0dd5339e063834b056133961b8879a99c7059415847c180b2223c3e04ce18bb6337e272851c99bb1cbc3264cdb8b1628da66ccb4f10f1335e0d783aa8f331e640054cd58d521baa669c05907ba1ef4423c8d3108d334619f80bf056121164718844997b073465e4ccf838e0792666c04b026d332e2c5875e999323a44738760998f07ac31e8664998b1744661c6f30ee92a862608aa100f533062e6852c997f1a5c5204cbd83ce086a65dc18f02d206ca657ccaf1973290c65bc695148132d619f8760996708341d64caf8e72237446288ad060a0b940f381fd147a32bc33286391955118623083c8995f0c1465782e49963139451b4caf83fa32b651e86f319571d5451f46eb8eae28da36fc1e701ce0baa36ec6df0db91ba637480690dd532a60fe82e4994f0a441b58334994b019c03286ec994706640ce8ad09943102464fc7391526148a640c8eb112e16846408762993b0dcc2f287789937170c2e0806a993316f42df806a992f1cec5828666992b0b0415e817501c52fae3188bea9927232439a4b9b80822e6a648c02d0062143a647c4df156932361ec8c7899170a2c14489f2991314ec2864ad387b22b4c3268ab911992e4e318863314f52ab65568b931165321e47087c4990b0f14233483d8cc620f43264c838e6a2e4c28e4c7f805a00c428847e180f603dc3e588c10fc131f614582ae98f313e458d865098db1bcc61e4c558d761d7a61cc1e70ccd301e04f809907fe1024636487191b621c25f4cb1b0c99228646d88a080bf30e44cd8c3700be1ce2309c5391539017e4dd858511ae23a44738763067e017c2ab8c071356184c4c38c6318f1184e04e809b05fa0e941b48c5480bf26ec4d9858517d2017c39e85cb813e027404d88d711d2239c3af87630d720cfc39686f10eee0da41d5405f97d2262c2fd809f0136016c02f861305ea172c4c185430c5931ee04f809d0d721cb43808673190626ba5f4c98b137626cc02d805f18fe31ec63e873d0aae16a44d1858511ae235447488f311ce20643af8c790cbe26cc4a0809106d60a4454f82d704c62fa43398c838d76269a635c36918d531ee4c5855718f60dac63c4c8182be182263fc9b300b6017c3098c7d8f22172a63dc9ab18aa155a63cc757131d31563bb86f30ea626ba61bc74f0aad20864208820982b078410d45c983ce2f8a2e3c31b0749155e2fd809f0136016c02f85570b8e17142e48b310c59171e4d9867f0b8d2f6e2048b0f8a3a198c3b4cabf10f9171e58787690b8d2c3e4d585c70b72268c4cf85d10eea2b7e04f809d0de21bcc39686cd135d171e2fd855700b6017c2e3809f15bd2c1e3098c1513152b7e04d8bf50c592a5e3c589b290eb1a1c4d9476f8e722d8427c46a98ba21dd22abc99f0bf6016c02f85850ede17f430e855713362f6c29b853f0a8626dc4cb85c91326260c26f8aeb0d52269c56f8a96902f21d440b82b095bf01fc040874d0e2219cc3894a97813e02743b58c048d530f645a084f88aaf1dbc4cf85850d5226dc2a68557132e264c54b89a70bb62abc61b4a978d5226dc02f805b0ede15342e4855b1306265c4cf861d0b0a176c56f8a97130d2b7e0658b0e952f027404d831515bd1aa64cf85db0d511f263e4807a90ef2a5c39c486f881214823f3cb070e711e9e5a887388d531dbc4cf84e50c3a2504048858518aa1cf446b88d511d223cc4378883119221dc2ba85770eea1de428e851f04ca128c0c483bb015601ec3e388e30fce216c35489970b721e9c4dd46a9914e13e40ac846f0292114419786a90e692bae17a82f713162bac4c34c5585de1dbc30e8c5498ef039c09b476f933e016c02f876f0b8d31d627285cf11651dbe3b789a298e701ec3e588c10fe206923b7c5d10edd31c6378872c8edf300404f809d013626cc3ba87790de20da43b7872c98df237c306889991362262636c445132531ae07382d898d313944594c6798be1822632c33f0ec5318e1a1876298c32fbc3af4c5f91ea224a3d3c9b3013e027439d88d70f4e239c3ba8c5d8ebe1bc462dc6b90e5931661b4833f0749184e04d809905de) (ReplayFast.packedGroup 6 0x1d345414cf381b6144a678c36f06da1e6a675c0d10f421f62672c55519ab0c3c3a54ccf828e2aa2664c555192532fe23f8c029977128c5f34caf91861bfa656c097012a182a4cfc99f002e004c00a8882992f0a2c43f4c93863e1d2a5f2cbe50291321e3ef87c88fb705f40a18147034a1f6c07b4c85834a1e8c3f84c4b8e9a297261fc59918370f6c27c4be596e62a625f0c4e50a3d2f665ec8a570bb629225ecc5d10ba6291a567cbd914d925fe14882d692f729b42c58a6092ef037c1ae82be92e703c4291496f94061aec4ff4193832606ca4b5c6dd00d60fcc32e427184e209d40e54201840219c24b3c043007e14c23d6c6390f59258e534858b14b9257e4a48a04856f0adc4d3495b9726255e35d864c92a7232c44789518c6619324a6ca830d7629d24a4c36b0ef1250e017802d058124f60cd810e9243272407889fa91ef143c0bb850a91e7042417348e980ce054a471c043008219c200fc935003d238648e88e091b7246446d48d3921a234a468c93d11a1233e49288ce919b24e446648cb9262232a463c915118d231648488c491832414460489b925a226a447c929111d221e488888691072484441488191fe2202019c8f9006520fe010883e811f00bc567403d805600f2023c093008d01260498048808f00d40234049806a012200bc017011d005600a808e8027004c047401f92ee007a470c95f003d236e4ad801e91a7254400f48d192fe007a467c967003d23364bd801e919725cc00f48c792ae007a462c94d003d23064a4801e913725bc00f488f92d6007a443c953003d220e4b1801e9103250c00f4085810a007a041c083003d010e021801e8083010400f40338066007a41fc8f7003d021e043801e807f00fc00f4059907e016203dc88f00f5002e447800a8fe7223c3f947b7911e1eda3dfc8c10f7d1e8e46087a28f4323043d047cd91a61f323cec8d30f391ff646987fc8fbf234c3ef47d791a61f5a3dac8d30f69216e471885a9013238c40447fb91c61fea41cc8e11071201e47088068fef236c3fb487f91d2324a05ac8e9016921ae4748882905b23a441647f591e61fd23e5c8f30f951f0e47987c2908323cc4404833908220ca434c89b110d219e44d887e878323141e041c5918a071239ac8d10e69210e46787348fef232c39a47f5918e1cd23e9c8cd0e6913be43484ee8fa321ac27747cd90ce13ba1e0c843078107163fb81c48f971fd40e240b58fa602d23e1c7d1016901ee3e6807a8f7f1f2c03d40598f8601623dec7bd00b11e8e3df805880171e8c00547a18f42002a3cec79d00152b4e3198ad2907b18c441e4ac3806e2b0a55ec03915792f7e17b8c3e97bb18c464b4bbd86be306a5bec63916f92ece3c48be095df0bcc5de40f9806e03e20d2c0950349069e04a81a681a3009406841d3804e074a0eac02703a903ee01b80fa81ef00dc07b41f1807207c20f7c03903dd103e01d840e87bf00a41ef43dd80520f72023c023008d130e04b84c28983025c260404980460122067c025019d2b3e1258cce959b010c5d948e780622f7a26dc03117b910960218424884f010c21343f980620fe226cc09f09b5135604f84d489af027c26c40e5813e135a070c02d01c1038e01680e2809b00b4072403d807a01320d9c09b0365043601f810c821f00fc0874111807e04421fac03107e9081e020820687f700c41fd43f780620fda1fec03107f9079601781e491b3026c65d48c98906321245cc03117c922d6025813c822f045c33f8a40915b108c33848558c5618940d88560903323a44648aee822f045c1b48cad0eed204e0d683ae90230bc455b47e3918a22e23e3c22d0e791f16025813e8f77176c3ba46eb91b6204a2b7c8e911690e6667786f700f61f1c47187bb19d61b0c3608058845b332446b411b89ca28d208bc8110f8a290465b8a43197e2884375831b138a0c444ef8caf13ee2ffc46b88e911ce0bbc08d899712321dd42e68117147208b419f835307320d443b1806b0b0a0b56268862a845b32bc4fb8cbf144232dc52186eb05de0c6c4e2831113be290414387c5022e28e45ff877706e61dd446f889b0fc6237446288ad11ae23a446488b50512046c4ad899712320eac0cf81af03560b5433f822d147a1b743dc8a3b0eae28fc5668a370ade2bba16ac28912b6265448b8959132e206451f8acf147a18e457786650cc60ef416a8407157a030408f48198e0a1c0c047422d8e5a1344266821500d6023c1168256822f045c52048118ea229123e2ca410cfe32b23dcc6cf0da201aa375c11b195e27dc65b8a43197e256c4cb89190dd628e45208287074e0eb419f834f06aa0d4c1a881b113be2914035804d05120bcc39d84d111ae237447488c511ce20444568761055e1ae40e6868b0cfe1cb410d8a3b147a1bc40f386470cc91bae65b8a43023632bc4fb8995122e25644cb89190e72235c46c88e911b6239c408889714820a1c1d383ad067e0d3c1aa835306a2067c4ef8a4500d60a241798cf5055e1d842358247195633bc3bb8b9119c91816643807a893b1024625411b995e27dc65b8a43197e288452087870f22291451c860505de0c6c18889c513be045e3dc873911ae23a44738cef0512236446d8cab11aa23cc40c889711ba231442a8811132a245c4ac849d0eee1dd41b885d700f61f1c47187bb0ff6))) (q (q (ReplayFast.packedGroup 6 0xdbc5854e7389be13ea23bc47508ee1512738c16702c6229a737c373153139b613d82789cd70d0c3e34e6983f20df41754e679556399654c8e6386e233a43bb4e5b9a821dd43bc88ff11f200843b982651902396c3044e6191fe00440078021001a1bc438087770eea226c1b88e231749397e008800f001a16142cd8c7f11b539762d985108c8b2d3c3af8b1510fe191427c4e5b82fe1e6a72cc1b10759395e2a08b8d8f1e2e3272acd1b0ff31fe40e94e538022003c006801e9ca318d431b87949c9f138c2708aa6902f205c2804d69805a00ac6b44e4d8e5e13f2725c62b0e86189a5dbcbb70c11391e008800f001a2abc7234e4984ca1e6a723c92d0cf6007a722c011001e0034721c695003d39061ed83d3155138fe3c6801e9c7b1fd44724e3b8c722c3a40fc011001e003407882d9103e219c45984e51c731d3c4414e378a6e143261dc1d1187538d606e82be8ed31da43334e338816103454d4cfb89be33ea718c25b037e0892717c8a10dd6193c716c731055d1b9e373864c8dab078436a86d3057a0b040ba806a9c57268c00a8013119d2a9e0e78aa69c530d2436387609c4f18dc146887e9c4b0c0c1724e2380762aac70d4e2195461fd416c82d70c7603a470fc0ed15792c5e1588b1709f5387618988909c3712840c68a989c330b6413082da8803139c20085209c2f030414782b095ab25dc56a4daf87de36ba70ac015002e00fa709c1b1027d38462ef8bb09c1f1d4c5304e0d805a00c42894bd1899a2f42705c7531192160a704c53109662b32703c4b5159938162a68af09c070f2c2854e01812e024c21d89909bff177c3ba4dfd89a218ba6fdc4df0aed37e605b80e08fdf0a1439640fb8fba1fbc07d81a7023d37de0658bff158b2b141584df5837208fc1134df3837a07526f8c4dd1146147a6f7c78f199137ae4178dea9bdb1e3c5784deb86661a843bb4139836204e26f4c58518c5379e47288410ae9379641988f082730c1c09c4de389fa378659188429bbf06c43144ddd9912143c2db8ddb887a0f0c1fb47cf8b5214322f3c7cf0bcd37662f885ef1a591b9e55c87d28dcb1b943734dd787aa10ca6e8cd5110fd17ee2fd8dd09bab00b401889190b72144a2fdc09b013e17ec3174dd38362150c6214dd18136027c3164dcf8b7214326e6c03b006e14826e5c05910c9357614583411ab937263a78a5e9b8f16e46b34a9d8a7e2a726e2c6630e5e14726e1c5a11b830d1c3b14dbf912e320425f8c029b7b21ec4388d33022a229a6ddc2470ec136e61a287609b0f0a4416c8c8709c6028c0558d8717e136de1e2848307ed313e627860c9ae735cc6314db5881210ca6d9c7b50f7936c626f84f89b4f10046d34ceb9ae233aa6d7c5390a151a9629e850c8387070c3524dad8cba1a341fa4ba99752318a6d5cba9056136a62cd8a409b4f139c28e4da59a2226626d1cc63189e181a6d0c7531505367e1a18c6319de1d842cf86c71805367626e851c989b041c2a48c4c912721044494d9b8c621fda6ccc5d114bd119e25784669af3166c6bc4d938b1a364a6cbca850c6629da6cac4b30bed364e0a185769b2315dc238857c9b1f182c23b860883ff07fc1724d8d82d602e40704d8b81a20aca6c4c28b1b112dd614582b1066a0ccc062818716e936261a08ce29b0f0ce419a824104be347c54c4c0b85160d046054d85868a1d8412183329b070dbc1b68a989b0312f4202843889472cec251843899ef0a4467b4d7f8ef20db41b787630ebe181c6a0834508f21e6a6bec0e70a5d35ee4c38013002e00544624cdb8b36336a2b5c8d7105a0cd42b5877888db11b430343bf893e0efc54d4183830602ac0a54d7997de318a6bbc18902fe048a444c5a70f4622226bac015119935ae5038d6b13a92bbe577890a9ae723bc44c8608897f167c25f40f78a46147405780f69ae3028c274851e990b2aac6428a989adf1bcc53f4d6d897a182a6b5c5cd0ba634445294c858bae350459d859f190a182a352c6a5044d0486012802300aa04826b4c1070275359e1f8850a9acb13a4055851e9ac70fb42854d61800a00242774d5f82fe1822355c6ab044d357606682b49ab715246874d5989c6031427d4d57957e1f4a5b3c5e316cd35562f18bb09a83175c6a04d5387b210da6a8c6370c6a1e626a7c5d31a6535363798a689a97138427187989a9307241194b4581ce2d126a3c7f5113a193a6a2c2ab15b1350e6a182030a6a17cc6964d438406108c69643b9877221fa643c2d919d2321c07c4d419676181a69fc42b0c1534f61ec86549a7718cc5274d3987b2140269bc91d1926241269ac9290db624d2699c4dd0a3d34c626e87f69a5f0a2c1a080cd056134b600b8013008134ae35784730d652dd612f8b749a530f644ee4d2790c21302692c6f116a9348e31d863d153534862c78c1a9a3f16742cc8aaa9a3b0acc27bc72f09ee1942589cb1305652c660658b1917f1346e27084e30f2934662cc84be992715246494ab589be161c55a4139820e04e268bc4ed0f3934561b787789a2726a44b6879a981f2e1c5c58651181e0aca688c53d1a1f041c2974d0d8c7e342e275887e9a1314f428544bf897e181a683c3071a0b041c1734d038e722a22680ca5f0ba229aa67fc4ed09d6051454d4cfd867e1dc267dc0cb0b0e13ea67cc409145d33de1b582d899eb) (ReplayFast.packedGroup 6 0xd0c3b18c391cd53a4637987769d1f14f46b44e8d879e18d43284e8b81ce353a742c5db0a3d39d63d880469273039c49c4c398d8a222249cc36905cd242627285cf0a3d1f2e008800f001a1f2c49c889a8f970bbc008800f001a242446d8e45119a250c46282f7120a1f2c0318931195124e6008800f001a242446d8e45119a0bbc4a188c505ee24147298929005600bc318873911ba237c55f88991cea154c29e8939122a247414384091872086a73ac00d0022003c48488db1c8a23341778943118a0bdc48287cb124a018c016802b027e35a4706819f123a16142e986089273394c32f85530d351f2e2a787ca9213003c0068011121223ac5bc87391c8624e2498c931124939be2cd854496671d4c441490996661ce446b8e6f124a24244828e7505de003c0068011005e00b415d88c5162a24c47428733054213ec2cd88d11d0f06f400f493180c60044007800d06d21de45b787770ba2238444181070ea60ba449881fd0de6226a73ac909120a0bbc008800f001a39d44628e7711a20d54488828b1d0a018c015802f07123a1c171821a9d0b394c49480630022003c0068ca905ce226c0838631123a137443f4e75867e0044007800d1cf239d4468490985de00b4008800f001a00bc17b89091cf20aec4688e77867e39d62cd87629cdf235447a873709e20bbc0168011001e003401789350cfe226c63b88c105ee399e16089089ba713742904c7780c600ac6e98bef0ab231da0c0c17f03021de2730c3071cbf041c5cf4e5d820e150c5c44e538022003c006868b003d31de48c8915005a00ac48e85610abe137420481b118ee1482726c2ff05810a5614a84e310fd391e24c84c28937183424d84c095530f345544dd587b239345fb4dad8b221d8a6c3cb89110534de26f859109f534d629e850e9a5f12843314cbf8bb61de2202c5e3080a14725fdc77916ee179a44fc4df17f6176c44f4b758ba2207a031c0631667391449c425b9b561d82031c063005a00bc12d8909069e0b0a4a9c9290022003c00689310d76254a58cc6f70c092b8e1b982d903161de2486c47b0ebd0efe052814884b70efc2c28c7f04b60efc0318011001e003448c8591103f1d5c44140ed86e603b416c47cb86362fba3d7ca930a410efe12d806306462434008800f001a394c14387af124a1e441df8697118d1ebe72982f3051223fc47c80210e7a235c46a88df169e2a8c44c87630ebe33bc6558d4106921a2c49486c51ccd0efe3d782f3051223fc008800f0042003439d88d711ba23545c38b4f17162f0455f8aa30ec61d7c714834b0d721b1435d8c031556232c730872d097619fc44d863110fe0efc15981cf0c9610cc47f88f90042101c2018795015e0b6470c8e6e877f18c44038aa3051223e401080a9055a19441e7879503d61f2c16b825d0451096e0318011001e00343a888d0806300c40168e5c837b1e1c5e54063921a244412d8063037a2414008800f001a23344688e79118a0bcc1df881f124a2b8c0d8800f001a004473c88c505e60dac148802d00560b64073831b026d207e1b588ff11f2008439e88d711aa20b45518b6f16161ddc5bb8d86877f003c00680111cf22314179836b052200b401588db077e249418d8ae305b2039c09d853d16de24721dfc00d0022003c46d854f1ba906f6008800f001a23441df88db037a24942dc8c7e877f0034007801111a2233417a8e79118a0dac14880cb15c60b5c72983bf0f5f1a2c49443bf966623fc47c8011001e008400681b703a21a5c33f873f122a226c46b83d90c622e1c58a8b8b09fa14043268d2f1a3632fa0dec031005a0044007800d129217447424063801a003c008825b11a224444868e79118a1ebc4928e5f00c60bc440f88e1037a236c29d8c90837b0bc42e8836b052223fc47c80210b0e137c5fc8b1910da2a8c42087f50efa0b642ba81bd19d203b407483be80c72434006800f0022096c46887af124a397c2e8878300c600bc4828d3716ea15742aa89151232161c69a8e471b5a24a272fc00d001e004412d8e3911a134d62e98e471a69207e488836b0522174c40f4b75805a00ac006831f192604fc09d81a902211ebe007800d002239e446287af1c7e2dd471c4e3f8f062e0a5bac91106d60a44008800f001a15042ad891d1182176c40f425b9222096c4868b75121200b40178e1386220b025bac5fd0022003c00687af1c8a23341a1836b052223fc47c80210f8e1cf446b8b4f171620b46318d850eee25245bb856b1b1211fc5ba888897df00b40158e128f5f00b401582ef05e20bcc48289390ab6384a12dc911121a0dac14888ff11f20044007800d124a096c4628b470686397c6318a9f11d6239437587af105632ac5b78b77066a0ccc12f8a9916e62fbc49c8e7505e238fc69b4e7585620b640ac818297df39dc5f7425b922224341b5829111fe23e40168011001e0084006802f1cea0b0416188cd05de0cfc39e88d711aa2d3c4168aa30ec6370c6c2833319562ddc16b859f1806096c302438785820e1c1614e89876a113a743c02d00560e2c1c381369d0b39744414bef8bfa2fbc7404d5f8baa357a741c0f50a3d3a064928011001e00346bc8c6311b639fe2c28c7e9cfb1e8c41b834c9ceb00b40178e749cf71fd446a4e79805a00bc1af82c29cef0bbc1798943121139d618a82c09617)) (q (ReplayFast.packedGroup 6 0x30dc4d18e45137506ee72d89a30ba6269c72d89a30e72235447a88dd157e235c58a8b870376260c60386311c06194471c89a30c62073c5ab88f51282024447e851d0a46199c6e284e909ce098c37d8b6f0f3a399e0c487c89cb72fd42fd41bb934e1ce446a88f511ae2c544d18c071c061ce446f889911ae2e1c5bc86311282024403f807d11fa02043268651048e06ec4cf874f137630f464086c51aaa2dbc37e80591556219454c818903023284729c4c10c1506ee39c88d511ea235c3188941012223f42728cbf1d0a1aa443f851d04ca03bc07581bb1c65301e03f807d0102265c26e851d180e0f2c27c859b0b0e26ec727c74f133d39162e98941012223f439c88d711be2de45a7889919021d7c61e8d5516de1b1c36286fd1abe1e6a71cc9871c2b03742864e0d8ca21cc41594c0997ba2d5e2048c0884cf0ddc17e80651c0a05ac0b7833d074a1d541338b570579381617e82be9bb305dc473801b01c532ee13285d31a9e13740c48cbb0a39371656d88f51b89362e29d850a9b0f124c0bc806a9a2f13ac68b41698b061d5c0c7816902a535a643585751bf61de424f8185014a056413287bf0f922a643f5879d1aa2052414b887e9543174439c88d711be1aa43b7886b11320f6c1ec8dfb0ef23504303818504ca2a825f2c57d0aea06140ae8be49a87137c38a465b8ee2144432d82c29a5b22843758e2d0ca1334e269854b0c4932ce29b852c98571b14615483986860d241ba8839180512f625f86070c1212f40af879a9937262c00a8013002e234a64cc5a91c6d325626987910c5d324601480270ca931fe02c88bd0d912b563238e2c9183260c00a801700262302006c00d15a931de0068dd89873003470a46e5801a1b9236ac00d0da930560068d2c97df00346a1496b801a25aa042c00d0109020e0068082807f003401f4087801a021a020c00d0081259e00689668087003402148e3801a238a5d4c00d19351b7600686dc970b003464c47b9801a1ee25b0c00d19292cae0068b84954f0034595406b801a01aa36bc00d0dad254e5a7887f0ebe33bc1db859f0b36334a4a1c49107ed24d60b681529233246400f4931849608ca48ec35f07222472496c751070924a60b981b292330c4448c49258ba2252248cc00d0106010401f8085050e1e1c1af875112320e9a48ec16f057d24661748384922b0bcc1448b3892230c4460a490587b60f4c55348ff8a42128428f4161860a058247cc1cf051a0aca466c30505d52316078811e903f1cfc3e5cb6109f9157e08582e685771e3c702426997522b7207dc195021d018e204803189ca173c28e402f89ca176c5f9402181de177469940118b2e1d8a006c00d060a018a007c5e10ef10036007800d00220084016c697003d00ae13483ac80431f2c016802b0022003c00689151c8a23343a088d511ea00c448c80fb123a00bc492855f00422414745813a805f00c448c8011001e003472288cd0f961d0407d891d11aa23d4016802b005e31dc0d8892d026e039c15d88d11d0a38e215dc00f001a00447298929119a1f2c3a088d711aa250c46284dd17160aec488828b15ba39ac32387f48577018c0b0c377195100be01889191ca624a448a83d90022003c0068e45119a1f2c3a088d7162a03ec48e84dd09fa00b401788c10196399a07dc91500622464008800f001a39144668063005a00bc0b08d691182008473389250a2a394c49483d90f961d0446b8b150022003c00680cb01f613f407384df1b0d0086729892907b21f2c3a088d7162a2e1c47f88f90022003c010800d0576234473c88c50196375428084fd08fe16743978e4f15b10aee5a78b151ca624a40168011001e0034017859b1cee34e415d80cb1189058648a803112320044007800d1c8a2334031881f05ce039c08388c10aca17f428a802d005e399c07dce5312520f643e5874111be2dfc46b8b15170e018c16388ff0042032c6ea850109fa047c23f872f09c606040b08ad901f60744555481f9ca624a448a891907b21f2c008800f001a23343a088d7162a0da43bc881f11a239e44628e3909be174427e89250196150c482481f8f961d0446b8b871ca60044007800d12a61d4c44184df00c316443b740318f960044007800d1c8a23343a088d7169e018c4a188c5103e324429b892500c20da41bb89110ef2174444180311d022342030cc910a6e0044006800f1262018c03082e705ca042c0d98bef11a224d43c38cb297df1d6c394833f1cfe1d8a394c3a9074a1ca43c949319d1e018a40fc063103e2fbc61c80e712620b9a61cc81f0022003c0068e45119a24744a188c50f961d0446f889911aa23d446b8b8b169e2de461c891497df153c5f74c398802044c27887cb1ca624a447f88f90022003c010800d1d0a220c01888d11c5230e4706854f124a174c677851f1b7e12fc3d1873309d21e543ec81cf1b1530e6006800f002200c44688e53125216142d4875f124a1b142e98e5a903f0044007800d1c8a233448e87cb0e82235447a88d7169e230461c80e718fe3a1440f4c7f801e00340088943118a31fc488420d841a0e9263fc011001e00347428883006231fc6f488d09d0b13947424c398022003c0068e45119a250c46284f10f961d0446b8b8b169e394c494806311fe00845cf82e712220da46058cbf11062dbc01888d11c52) (q (ReplayFast.packedGroup 6 0x27404d830506ee0e92026c13d009a262c18d8c35136e020403f807d085a35ec179813d013e266c0da890111aa2a8c46b8b8b013a026c04c81bb039a086c0f382d705b60da407383a519a204da026c09f1336265c48088d7162a10b461a805f1346190c04d809900ba016c1838c45020e04dc2a380bf009a264c00c83d903ca0b9c2808c3106d2166c4d5869b0eee26ec3c38ade836b301c1448d071315027e4cb890111aa23d4040807f00fa10b46bd805f1346174c26e8d3316de1dd454b81b505a20624132828b013d06d626e805f1346174c48088d511ea235c4a0809116de1dd443f86310c6632ea09ec90111aa23d446e8abf010201fc03e842d1af630d44db805f1346190c04e809900ba04f429e85531336264c2e98da710960adc17782f313161f0c2e581b50c6e0794618821b1356079c61947c391ea13a46b88d6517e61f0c5ca89aa8b970adc177805f134604f429e899b0ba6240446a88f50aa6264c6d3811311ba2f044a088fd0f2a1e643d880471b02172c4dd8b6f1282027404d809106d2360c61783a48b97240446b8b4f16f2020403f807d085a35ec02f89a3012223f47148dbe856f017c4d1808100fe01f42168d7b1202235409e853d1336174c47a85531326369c42584f102260c6c15b85cb1315212e02f89a30ba623d44a0809111fa1ccc147828d16de1dd454b851f0f3a099473345cb80be268c2e9890111aa23d446b8b8b085a190c2e5808100fe01f46bd894100ba23f40e681e5055e0acc0da816319d5172e61a89b7013a0264618821b1356079c60442b78636240446a8aa311ae2e2c040807f00fa10b46bd8c35136e027404d8099051206ec0e6821b03ce0b5c16d836901ce0e9409b833f056d06ee144809d0136026448a82b3067e02fc1d28c6b026d04f648088d51546235c5c5808100fe01f42168d7b186a26dc04d80990376266c6218b0713160a2418d809d0136026409e813f01ce0adc62c82d8885b30d44db8bc7177a26ec02f89a300fe01f404085cb0b16267c3a98bbd137626bc35d863310ea265c2e58585170e30d44db88030c9a10b470145cb969e2ef44dd805f13461d7c3b18c550d8a1b1c19f89af1202235446f8aa3113235042e582ef05fa262c66e884b131d337602f89a31956250404888fd1b862a7c1488c0319d218122e5c05f1346027404d807f00fa02041d283690b961de243acc35136e2ef44dd809d013633741a78875074a0bbc39e88d7169e212a43ac05f134601fc03e808106d21de42e8887499bb017c5de89bb1346166c4c7805f13462504048807f00fa23f4040890111ae237c5a7889918aa370c4d78d7f0b9717442e54901986a240261bc7a70ec52ef61af8c370ea21d9c5de4c37986e30043b848118512204265ac01b01c131ee66e84f898a30f6c3b74c1188fe11e43064bf58bae35b24d9c6310cc9261e35d8633183a193c19f81cd0579212e02f89a300fe01f404087550eae26bc4cf85fb8b1631522e5c753133d155e1e38426856f02fc15880dd130d017e5fa805e813f250404887ec80bf155c02f8997056e26ec04f809d013617ec315854d0b9a26dc4d9873911ae2d3c3ba87790de20da439683ab0d7232d22abc05f132e16a42ab405f8b96212c04f809b00fe01f404084dd09be266c02f899f0a8617a431345cb8b96161460889b2984b1de40c4851e98230adc4dd884b1cb6156c4db855913261ce446a88f50a86266c278809f013a026c3c888550b9a1de45f9836913560eac1d68c7b067e0bbc3e345cb9096396c2ad89b7056e26ec4d987910b961ce2602c4dd0edd2e9e2d2876296cf168c1ea84f887bf19141ef484b97ea17ec425851509e226cc34a86970ac12cc607785e50a3d2bae1828ca8952f23d45b3484b9336212c4db8a971c8925165d38d369097260c42589a7178e2d3c58a8b8700be0adc4dd809f013a026c5758993128a1ae44d987910c5634943964aeb80be266c04d853f192a26ca4a2c3d917ee37543b0875f0caa18d431b85a3048a3042425c983128a212c5fa8aea9613078432e4aeb80be266c15b89bb1282027c04d809100fe01f447e80810bf618ac29f85cd0bd2264c4cf859109be1cf45f888d701922c545a7886b09f236b43af8dfb0aea1dd43bc83d50492061424f8e48928b017c4cd82b71376027c04d807f00fa020419f8bf50c5617a44cf87a71b5921d63ab899e9097260c17782f71612261a208c1e105850ade5988e99013e026c04c85fb0c56173460286b9082226dc43a82ef15d6260c2a185590a9e266c4c9899709ba26cc36d86cd134e10b415b83d9026e1954073884b113921d620889b7180a1ae42fd8875134e30944cd85370a7e265c4c983d90e7e235c5c38944984b027c04d8e990c56020403e85151849251632a8c51085921d64a28c04882317ec2a0899b180a21d46288411134d3a6e1078670980b3a6404f809b0c56173404e87750de2301274cc5ad0aad3a5e16080b716c12ed617b8df701962ed274ac1a10c113a4e176820f05cd3a3e39c8ac70ca13a2e35d864e9b97372c2604e8190c6130273fc4dd17b539e62cd8e7787b2193455c88ed0ebd049605f81249c8b15042fd4e39958e2fda62bc87f10362ada603c2890516315c4c541bb83761e7a088c13f027a02dc08841bb83762d5e34589b28377269c0dd8e5b0b0a) (ReplayFast.packedGroup 6 0x3c4e5458c07929a29f45418a7514a233e46034f1194aa174c5374f059e0a292a787ca670ba62932786ca510ba629aa334c669145a10245274e3b94a229f45418cf90de638ea785ca7d19862a0a67cccf914f92e4e5c98a730c7229c2784ca530ba629b277fc1cd1dfd3c1e2cd8a6a9e0b174c5324f038b362992780c2bd05860c5c0714eff950629d45448efd8c663a3a710c2ef15120adc5354d239c421fd41b88d229df72af416b4ef98d8a09243cd4ef79502164452d4ef580ce01a41b34c598f223162779c9b3160a1cea162c311058937f63c88dfc9de31224247862e9ddf09ec776c37d07593bae1d383ab060e06ca774c48107913aa6035835d1d513b9e1a387649dcb123c1ae4ee385321fd2770c53d1c293b7e0ef82c49a6b037469a4ccf8286333a76ec2e30ce137961a1813d1bca0cd276dc1070a8614ba76cc107060e0baa76bc53918f523de28788f701c13b5613d821a9da710840214ec188460dfc1be8ec09da3067c46f88990c153b3e31785ef01c93b361828b489d9709ac3964ec982de06ca763c72d0d722fda762c281046d3b0e1bf887505fa0df45ab82e89d83005475d4ebf85c619c4383870916ad3af63fe87bc99530bfc6544ebb8842108c009804291c3005c009801511c13ae617f8b48803f004c00a801e9d6f115425c84890791391e21b8e4708753ad617f89b69d6701ac1f9850a9d63019c0b780e50c4d3abe5a78cca9d5b153c689850c9baf13746414b198df22c6223bc4771bad3aae379863917b51ebe26e87af0e713aa606c82be9d4f16442bd435d86ba0d6c0354ea581b601aa751c53b0a593a860fa80409d3f08141724e9d83b20af274cc8d7169e0d0c145856b18c53a2e2cb879a9cf31c9c3144e7786a60d440354e6988921e6a733c37705c939962ed8bda97cf1ddc5bb8be69b0f29b42c38a60809b01346c3400d809a003263bc04d18ed30e60268c388dcb013437246d5809a1b525f7c04d17dd25ae026896a802b013400a4013809a004a00bc04d002d2ea60268ba88dbb013436e4b85809a2e123dcc04d0f712cae0268b2a954f0134553403d809a00f2035c04d00d51b5e02686d69cb7092473e4e4f89ba1c52724c4e109c62af2722c1d115ae09241574e338c62193270dc04d0b6a16c40354e038582076401f4df78c663a2a6bac04d002e35d26e7c4b3096e31026cfc73911aa23d46a788df1132235c5a78b1516f2174c26e859b187a1d7c3b784fb0c1232043bc876308fa045413282491909360639c88df1132235c5a785d309ba166c61e8cef0c122f7c6a08779030209944c94d778b3631526b6c52d0a6a151c0864d498a5e349605b810c9a2701342db85bb00d533ae02680150026005c4434cdd8d2a27b266dc01b021d2a862c384df15412d860ca8b608e4718a4391862699a318c45fb4cbb8b221d7a63dc4190a590cae195857698e71bcc4f54c6b85ea276262cc1b10c5931164038c02877f15ec2ba8187077d310e14283ae85bf0dac14882de9877013430b81af0f721cb261ac1f917c530ce0588148986315042964c2f87b220f260ac36b0ef930362f2877903121492604c409180f1bcc41e4c0190821de43ba857504ca127c5f349578c66255a5dec3d9081220f25cdc9db052227625cac5cf0c0d2dce71e875e96c302ec0a94b57809a004c61c4b0799b628e42c88a5695bf29ac520809b145d2b56253848109ad26ee082852e936f07e417249af809a005400b801311a126ae13a884a934f042c297484b809a212a4d1c2f71bed256e34e895a8e1f1afc61d470d8e1a02343874839869620e24cdc6311ced24160138904932f00ec7194993812a31ca4c7c92b1a25262e01d8e1a93070c1473449418a6e373a0e1c243038524c61368d488aaf12bc2ab41c7838e24c244dc04d002a004c00b889a81f702ec07d4901809a004c00b801511c523f60fe8a7e90eb01345cd484b802a3052402c36b12fd1f0e19f879f817e0afa0eec01903ba2d822e5cdc319e110c6083830105d110b600c80e0856f166c630425b8686096a116c5d7176106ee06e81b5862e0b02026c04d16ae269a09ec3430ec104de0f0809d86220af204dc6311cf1026628080bf0589024619f8081845a1ce203fc8eb0ec101f658a8b8718f5017e0fa82e480bb0a2416d405b8c6e06dc327404d9202237455f88d7169e020403f807d085a35ec02f89a31282024447e805b161601743cf804d131602644dd8d9f013e181204cc305013a026c04c877906d230041d6409980be268c03f807d01021744727404d986a26dc02d890111ae020403f807d085a35ec145879f0c6221fc02f89a311aa0174026898317160bdc6058b0b154620b44a0809106d6252454f82d912fe174467486f3181a2a641db8b7310123a3c0c18df50671017602f805d1345016e02f89a3131e016c02ec5d717621e7a02dcc35136e020403f807d085a35ec02f89a3009a260c17b890111ae2d3c3a889bb1c5233bc46f889916fe235455188dd157e2e2c4a0809111fa026436280590f822aac432880500ba262c182837700b632a419f89ab15aa027c54c81a10bb2182c3bc84c11aee10c42178e8f0cce073c0f7409f8dfa1ddc13089b280bb0bdc4a0809100b9026602f89a319de0bdc4a0809111fa1f1c3af833f0b3e016c555898b00bb0a240768e6480b7))))) (q (q (q (ReplayFast.packedGroup 6 0x214624808d11920da47af4f638cb20fcc7b083690cf23c74545873911ae2de45a789ed1e7a2a0a624c35d18913d8617e800d05790e361c682569e7b3a4450b828b068637ac09e4e0b817a1a3c7054da99b521d8a705ce0b017a0da459e8391070a0234464865906d2160c0a08f41070e1a2c79e4e0b817a1a3c1b48b3d1c153d4e38889009c170e4405e865906d2382c3458f531ebf160c0a08f3c9ea71a447a4c483078a0fd279eca8b1a07340c46b882d13da3cfc50d4f2b820e042401f8565078614b2793c68b01793c7e5b085829c173ce417e848305823d042c14c73943a27bc145833495db0bfc74b82e88727048448143918116232479540bd8eae1d3c1c88393095e0da405e8aed1c160e12604c6831e252bb67a9837d07262bb415d8c0918e611042a78db70b063c7c766869a98e70e4c31188c9094e3cf2604c5371d752bb61be839306d22bb47a68ebb088214ec34d4aed86fa0e4c1b48aed0b0607f47668b570176021c1e187ce95db1a146db46238c46160a3e7cb350ce1109663989e8817b0e4c05e842507090e3e53b8a85151a28c45298a7f0d7630220b6c6f30ef902f61b48b3d072202f415d837d0f220e4c1b483cb19a636dc2c18f410f9e153c01e816d050e0c143bb8f190de20734396821b099a212a0b6c79102da18ac0b4839500261c1c7a3416d8e36133448040bd87220e4c25780bd070a023413b827304d605b42c0838f0e5a1e345768393070a02342fc867f0a1a3c9c21e83e515ce02dc0424f2784d609cc046836907962b342988d2502523d2410d40bd872212bc1b48b3d01793afe3c68af09cd7004c4b340bd8d2a0e4c1b483cb017a19fc78e8e6b0a1a11042b187391e3236dc18388d7039a160c41681410eee1de41608f0f0de628645438f3f13d539ae7a085830d2e36da05ec37d079634447358ebb0882141c01e8287060a2e4c1b48f1d0e72235c46e882d157e3c640e6821b03ce212c171853505820ffc20e80430cce02f450b8a8113d2050479f4ebb8a5e14b45ab8109083a010a735cebb1d7e14d2705cb3d02d91d2621e8f268c473d0428644259ea605b21c9c08b1c1505b61c88369011a022413b827304d623242c18f410a1a1104311837d02da153429b869b1e4e19c20b6c8c90b063d04286844107960e4c64485550e861d2446c83af02da054c00d84250ce23c4a1c9c44102820f2c34d87930ce20f0c1fb84250a7a2364545894d1e2a3bd41d782ef143639ac1c989ee9cd7253473589ec9e2b0c4415f82c1067e07344a68cc111d622845bc86551e293c9e1e184249e3f02ec0874623872202247a0850d088209ac1398277011a13c41b483cb0ace2bb42fe854d0a6e3d1c3c884890c460fdc00d83c302a619c40ab816d111a3c7a6dac8a51572215c46e873f1462294c6da8a7e9e3f2e4c78e873911ae23745c38b4f17822afc7008f231e32193401382471e3e256c3628a1913d622246314aed88820da41e585810e5a0e3c3a1867f1e3a1ce446e8bc10ef21ddc78c81cd0436011401e853d1e1e1bcc5168aed149d379654386f3150123a64f68c8b14362a2c4a68de48b0310fc24484d487231d5c1c88f571d8a22e479381970b023d6447484b90d2e1a1438648e9802e004c47483fa9e4f22e47934f5d85163d6e2048dd69eab073410d4f4181723d02792cbb910661cd21c9cc8b1bc90e461c88699072533064a687608727022445c83691e490e46762827304ee19c41358f5706d20f2c7ad869b0882110c7aa81cd04360e4c1c8862f1e9a33043bc4f5b81120da445c86971e4b3c947acc3f907fa006c4744f57887e12241fe4f438d2e0ff2794c1690c4d3b1621e83c307f112be3ab84af1c16005413788751d8a19640e54e0b833a065c7054ec58ea6022476284af0032232479484411ea63d0a7aac3691e313d0e7a185829e5312bc4648089003a006479483f69ea717345b44f51929a19543b08a150686279a7a7c94d15153d1653e8e9115053b162578f450cb23b143a988c89e9b3c343bc4f4b943a28344d189c09e8b12bc7a2843d079622e47958ec50ea6005413b83690d3200541008f49839a3c627a3c7910e593d1600e83f907ea19642418ec59d8a3cae0ce81970b053b1600a887504de072a257c7571e563b142208443087a0fbc3a9808b011a12bc1c24f439e821432257c08d011614347a185f3095d3d0e286852d095f00640fa830505d212bc0eb8ea5021d3d060b581529d8b1d5c7958f410cb21d4c045808d070a373e0fa8c41060a0ba401e8129025e1432620c1f5060a12be0e58ec50435080e046808b00321d4c10181cb1b9e08dc03281530b0612bc2588c409e83022c3ab801d00320da41fb80670906054c7924f3f85162ee279ec625072e189a3e5c7cb0e713cee31c86649e5f290426e8a509e571d5c795808b011a0e1432c87530d223cba79cc35d1e6f0bf415e4f35941e13745064f2f803a0fd40fa8f2e9e67007400c858302a6019c1fa8f31888210f42964f2f839601a411b4f2d950e330c5404f039e0628ea795c757011622e400c801d07f63ca603381531e4f0da4792cb3d0b053c8e5398a4b14e228a42048b10871f0e4c1c7872c9e430c4c71a4f1f950e3a445404f1d950a3a4453f4f1b9e2e1dda78ccb930eee3c5c7478d6f9ade2a1278bca730de629c278ac73914ed) (ReplayFast.packedGroup 6 0xfec0a88441087a0fbc28682390a5a2b9c2fa85f312ce02dc61c81f317c6349406d806b03ae08ac0e542399e9a286c1b58a05046f3a4c5f180b71d4105460a881538b9a1a6c50d8aeb12bd05461fb806707961a6c6db83fb1f0a160c5b08d030a0e05442b18a1b02a608dc39c8f9e846f3d3c46b8b4f14a2257c2e98a6f027a27920a9c3171e2a0b0453c8a8d1dfa2a1a0a8c06716c201a434d85350cde19b42118eff02a600640a88013047239b20a9c1531da6022411b81ca9a07160c28686230a5e02e404580890e92020c38881f70ce10fee1fc868508820fec0338ec51172367c7d386850e1a2e4c2208ec511723d5c7a783cb1f12189c29684b90b063ca40d583a1073a3e0c0a08b610172260c15f8b9b1e3a340c53c8a55148a13743734d038e723e646814d9f9b3e3e9e2e68f0a9c432a2c7a78e209f4b3a4c17f82e5041607d402080b71c993e8e2e68f929b3f14b42c18f4d15162a2450d8b6106d60dbc749890b1312253c4fc89f71b3e27f27d0ca891ece1ce446b8b87151619347814f9f9e123e6a7cec5851ecd083e3a9820e99170d0c19b49678a6202dc4b34b9b99162e6a107c74f041d24f61b589f6841f1a5c107452796ae0b9a107c20f0a4e173405e83cb07ee01a449e867f1f253e6e50e8949140d3e6646b8b8712ad24f62f485eb0bda17347498b5704fa07e4172830b127a006411c87a904f13e5e10282ec8a4f083c05e86970a4d3e561b58a029dfb073477e45278b9a0f2c1fb83f900ce11ac33f85271f273c7439c8f8d91ae2e1c7c989570ef1149e2e68f911d26341c2e68f910a4e15fc7c6850c9f230e3c5c9873911ae23745bc8b87178238043bc87751e2e3a3c3268027048e37944ad89711432293c53d8a691aaa32046784f8d8be617d42138531021230e475a80e09ed7255c5c4ca1f06d628224abcf8f06d6255a107c20f091e3daa107c0bd0796083c3c88f891b6e0fdc1fc8f850b06019c2448b61171219fc1438f1d1e8e1ce459a88d711ba2e1c55f8f231f26256c7c7836b14313e26220843f0c49083e34b8f891f1a0f2c6db83f70b0619fc78e820f0e72235c46e88d511be2e1c5a7882d17822afc5518b7f1c023e4c7c78f910a7a3c8c4ad8a19149e2e3c5344f91828223647c84f93943e2a045438a090de62a7a7c8c28708d63e1c77a83a505de0e4c7c84f879f1e1804188833f1f0e329c50a420f9e3a2e4c2c1806716c20504034850d0c4614bc05c8089031e020c39c823711ae23745c38b4f105a2afc7918e8f039a072c1078729067e3bd47c38a1f194e28227c3cf8f130e3e1a7c8cf8f1f22255e4ab8a149f1f3e3c4ff4f9185220dac6538a9f19ee2b8c6c28b77068e33a401b879a92af255c50c4f8f940625bc4a84f8d8d2e0fe27c5c5830c4e063c3114b898a6e2e227c4c6971f0b36dc1fb858300ce3e127c3cca714313c7650e8a0706d63c727c2cb611d253e0e00981529f0329dc51d8a4b1e06301205ec75701793dfe53e8a2f14a212745414f7794fa1bcc5414f5f8d0e1a4c1fb426b84de09ac12b4f279e9e3c9c528864d1ebd3dd64508b790ca21cec7b8c9ff05e6279a7b5c68b0d2e0fda78cca4f0ba629a269dcd3b14953b2e5448f2f1d9502f63a980bc8477287463189ee817b02f42bf823a87e32d3c78d8a8a85c3291426e8a54847708ec05e83f1003600741e283c307ce0fb47ba868f05c10e1e7b88a3e85c31d3c32c848f0b0a0da41e583870cf23c64296853505c206647b4810d070a21d4097831b04d6086a78ccf1d0f4e3dbc7bb861b98c627b2170c70d0e9e1614296853503323cac17082e3020e186c01e8f6b0972086c1358d74870f3c641c34f7d85860af418080e2870f0e1c1ae80e31ef70c4c15e4f798c720a2c6f04f77948a301452a4f719d2228f278cc1771e310fc611d80bd1ee23dd434785b30b52140c28483f10cb216141b486791eee3da4213852d1e993da60458f689eef39347b58a889eeb1a2c11d4f73941e03c44e0441186ba10427b8c23b017a1a444734f6f941a3cd43b74f6d86ba0af27b5ca8b0e72235c5a78f1b93da318c50d4f1982f20b0a5a0cb410a893b2e3b78a4098930c04160423b8ea602f42bf823a8b030d7415f438d84ee3b2a11dc23b0d3208ec05e848f1bb63c6c281852d0b660f2c34a8c08847702f478d85b30b0a3d9c34b80bd091e376c78d85030a5a0f2c2d985a90b02386c2c2836907ee00743bc823b071a1364395867f1e3a3c647878739039a235c12b8b4f067e3a443b18a86871b08ec1b487791e1a0da41428b350cfe0e322c0c0bd091e376c78d85b31c3616a42c283690796023413b827304de09ac2c08f6b07ca19c41c68c490f1a1fba1c6c3690d363c643f781cd07193dae05e8f1b091e16cc2c283f70d321a5c7b34f69811a0e127b3ca89178e12be7a784ae9e371d3c78d4f658f062bc27b1c2850aa13d7e51d8c0514ed3c9e4528ab91646237439c8a430a8a294a78dc369167a3c6a624ca8b1e9e312278dc3cb017a123c76283fd0882161479386930d023c6a793c52d0b0a382c1b486971e9e1a146244f1b95163d3c1b48c4997263122705ca4514aa30145464c498ebe23ac450864d1e3512be5a7875f151502f63a980bc872327fc17a89cc817b1d5c3a780bd0d1e0da459e80bd0cb2382c1f984af07da0e447938f63070a)) (q (ReplayFast.packedGroup 6 0x22220a0ce13017a0f2c0a987530e9e053c0a0820d07ce0f947988150841b0f143a781410f26160c3a98757003605a41e183cb041a09c429a8729126a085a138c69b1e1a3e5a106c1410e9e00743a9875707860f2c1f68eff0a6a3cac138414180360f140b48f15078a160c0a0874f0ea61d5c00d83c3079608342e3808b01121ca43888e930d3619c41058e9b1e9e2a2439c83f911ae3d843b98b4f15161d8419f82bd11d1171e1e5874f0d3605047a08f59193214342a787431d262a2439c83f91ec21bc43b986711d36082c16088e887f31ce446b8b871516255c3bb420d878a1d4c3ab801b0cf2160c0b4820d0e523e2a106c9351f0a0c141068be2829f384c0a980bd029e1a5c1e287530eae006c1e1868b0cfe0f2c3a78583028205a41fc8729166e3a4c1c786230e723e3446b8f0f170e2d3c41689571f0e3a445cd8a19177227aa1fcc9351e823d6428683f90a6a14f40868441850e0c141d243f98ac60a1c2e3414f9c26006c1e2815302d20fc422081531c26006c1e281690d161d4c3ab83c3017a38843948b370cfe0f2c7ce8489029d0fc673c8626829f160c0a7806b05061d3c3948e931e3a05047ce879107e20eb425d833f06ba0bbc6208bed0c4636d441787c712ae3cfc1fc86bb143138862c1875702d224d41f8c79107561cac31541538e9e1d5c70980bd07961d4c1f88f811f26054c1f28f0702a217d400b86850ea629047d18e21136d3e5e544873915d63d827c9c5ed0bd6005c2e68c35062d3e063a985cd0cf23c2a7b5ca4309ba294a1f8c6971f02384c3ab868b017a0fc27b0c8d7170e3dac3bc43f18cfe0f2c3a985cd07e217cc2fa8f61002d0fc61e585cd167a0e3c7c886230e720fc446b8b4f0ec611fc3b04f819c261d5c34580bd0bd617b400b87530b9a0f2c33f8f61986a3e4a7a9c1f904f13d2678b87749e6713745f94c4193ce27c462089ea9e3f12ac25b872c87e32e4c39c88d711ba237c5c38bc1157e22647008f230eea1934747895b04ca1b1c3ae802712e2293c51683f114d13c1e2f985eb02a12fbe5428a8d188229da0a8c15117dd21563c888549c271d5c11b4dcf869e3c8209ac2c3026a0af2311ca8d150229545438a330e7218e431143f58b3628fa0a8ca8902a21ce431988d7162a0fd2620c95b152a30725f7cf8114f1236604f879a846f1d3c0708683046d1d0e394810e846f038434a823687f33c5c1d042379e3e03841fc8d8d017a0f2c7838db707ee019c24787431dea08dc29d87531e2508de18e850d0ea608dc7898c4117de17d42f9801f084e09ec298812707491d0e6db83f700ce123c1e583191b9e141c3a185551c26084c1d6819311b2160a6e7c50d1c2a1d4c7d28dcf1e253c7e07083f90a9a1e3c5c14f078d3203821fcc0e11b1a1a641fc4d8d8d1e0382620cd8d1882160a6e7cbef188317d42f98d25084e14c25f7cf1f0a5d2d561b58a0491cf156c5c643fb94823c1c54540ff87f62a02070c74f01c21a2c07f43f19abe12f207fca8901fe123c2c280e10d22239c284873911ae10441f840ff8e9e038434580fe8cef03c467b46238de62c14597452b8a9e38521faca87149e29a47378a3e81ff1d4c07080ff04e319e47c242038966109a100ca17027a27a20ffc2f313d904be1ae809c825b02fc16140ff9f321d4c0708659017a03fc096812f07ea0c14479804103fe373a097c659017a04bc084803f040623247a98271040214ac29486231e6504be7cb8bef05d904b633b8fa71e6103fe3a980e10cb202f47d0867907ea0fcc1828f611f5208dc2868b550f26158c09680ff025e3bbc620804096ab0f2c2b38be303ce2a2439c88d711ba2d3c55f8a8b13da2d5409e83431e921b0c5414fa9817a3a4a7a4c4f10bfa153c39c88d711ba237c5a78b8b17822afc5bf8e01151627b43b1876108fe2d547a48f4b85ee274a7a4c3931e952d5650c87ad142d0fd67bb8f4907ea019c7498b6116aa160a05dc0bb007d3e8634880e09f3303843458f989f3f287c509859b14193e763c8818e9f331d4c04588c90e52038405e86791f173a4c7c2cf771f07281454f8a1a8e53066c0ca8582831f17b42c1818f0c55085e39482170755233603580db1d59010601f804111993dd650985d3141d3d4612783669e97362444448b3949a22cc4e7425d866e0cd412e822695e72bcc4834f2993ea2fcc5004f15888210fc3134eff95121ce446b8b15151629445358e6f14813bf61488c829d431ce45498d329cdb032c3e54d9f995a2682681c3a707560c6c46c40e18e9e038261ccf4b13b52b9e75e81d2958b1f2c0b2876e91c739ec39c47498522281a100c9010402238a221cac50e7510f605b803e81c31d4c07043fb8b36299a1d1c2f305ee26fa1d0ca15153e27fa18bca051292286a11cca1712922802107c1f3039507ee50289ed05e60ac20a8cf4f1f41038610780bd1f3a0fec0a881fb08821a1428682371f4e1a145c983ef087e110c2208f4f07963e2c7c48627088e23240d783a1073a0e8c0d8808d00d608ac0708f771e3a0064103821b039a3dd445b86ad0eee3e5450c422b83be0af20fdc5fd09e20f2c2b383f7091207ec2838a8908d63d3c39c88d711ba2e1c5a78bc11c022a2c78a875f0ec23d440b38027048a22220fdc69b1b6e3e2c2e685ed0bd617a47a9874903f6075e3d4867082a3) (q (ReplayFast.packedGroup 6 0x1d5c10043278eae0a0e4f58343143105a646b8b87017a2d3c2b38757050605a430d86bb0403080446b8b870d7632445a78c1d0ade1bcc7838e910d5e0c9c4c6461b91ae2d3c34b8a1908b60a1c56241699c36235c5a78b870c3601ac0b48311130d05a646b8b4f1432116c143816888b71b1c6dc41698a2232642e6869716b2076410a82b91196116c24a81690e4e0eba141c69711ae2e1c3ab856f169e2de42b3823d050604bc56286bb1bee30740e6833f04ae087435784250ee63cf2562c8dd157e235c5a789ad12e224bc53d8a2d143227ac486809f158a235c5a78c630b0a0a2c1a1890d125e26b44168b8b09e217f459b88890e4e36240ae82ef05ee0cd44e883691cb104be03481df025d2d6646e8abf11ae2d3c4d68971125e29ec50c890d013e2d647c985d70bb2370c3cd4b59945a29ec46e8abf177216a401e850b0a6e293c2048ba103ce0c4410d4b3791ba2afc2e687911e8e18943788537165e293a562cf930bae176479540998ea6384c5c986970ace026449389a512d229c478b8a2914e629e451d873911ae23745a7856f157e1eb4588849d1d2209842508403031a262c2f3880910b6166c61187630d861b0459b844f1cf10266709875317261a5c2b387570e72235c46e8099170e2afc49d897d13722a045438a33148a287c66887ad16223a443cb83d9182e1afc56240999726235c46e8f13170e2c545a78bc1176a2e4c46b8b871e260f6c46e8abf169e2c5414d80991f023e4c2eb85d91b8635dc6118b59135a25c453d86c711b1026614d88d7169e2e1c7898b930bfa02646fb8c1d18aa091463240998bfa235c5c38f13172628b43cb8bf7039a091c04c4bb59f1a3e442cd8a2d13d62fdc7148bb49f27299c534892313423c1a7c8c6bb19222fdc4c88f0714552b1613081b70942388c5628d8281330a6c5c988d701323194789ca3d147e265448b8f0698cb235c5c38c6519222fdc4c88a2b1e0e28b2632c5a511ae2e1c1ed88dd157e20b435d875d135a24bc53d8a2d1432300c3de8f13013e2b6440387fd1bea074c14b833281332d3c58a8c5518ca28b451f831107b20262562cd4b15892ed635d86c50eba26b44978a2d147e0f642d28bb51556218e3d98863008e391a7c6cb87162a2d3c62a8763145a28fc4f58ad907b20ab42804f8b9c52300a7c0c8d7169e282c5068a131f3e285c04d8f810ec53e1e0ec8f009f031b1446b8b1514162834487898d07b214040b18e5a9edf1e444464f67863606c41d74cd1950228cc6688a44919f236c2cd88ce9eab3d543cb4f6194fe330c5424f598df610343314f4385fa0b92798c6c507b62a546114f2b99de1e6a793cbb119e21de278ec70504fe0de461d83aa88bf1b3c070845e898313043064f1988fe193222fc6cf08be16ac24a490d969e2e1c362890d1c653c5601d80390ccd3c4e31888d7170e0f6c46e8abf013e2bf45a78b150ee606344d986630072128478985e6974f0d2c5d3481d8b3e1b143af40bd8796207405e4f138bca2a645558e718b4a39c43b143db87b61b1432648378f4620dc3ba87790dee33c41a64f0791ae23745c38b4f157e37dc4ad8c55183a2c4404f8e91048a11ec0b38e229dff2e1c5a789868a2f128428b83bd081d3aa61aa87709d37134c29f86249d270a2443f4e799c621aca729c8651ca5392e29b850a9c27384c3458a889c4310540214e138e721a2c3ab87531f0a237455f8f4506d22f8c705c1e71bb329f43d68a829b6b1e4417e84d10e5613341ae8ec3074d363676182e69aeb285c3798a189a570da47a24c9981ae144236ac1e10daa1972620c9dd05e627d261cc9df05e627da30dc0df0c352fbe3d2886517dd30261a1828b06652fbe21b843908ea130a5f6c5e50ef92ee62d4852a966f0d141a383271a5633c24abc46b00d51b7e1b486de926b216c6c148e98cae02f2437cb4f0ec22a2a3a2c56f0d591d0e13f82788cb328cc2048a548c47131c396461b9c3614422e3c415079116ce2c28c36873b18941ce86268aff0c4c7544411802635d21fec4dd10dd0fe62a18c5887cf142c28880dd0ac50f963798b0e82a32a5c4c7414194fe2c4454240e1817a1a0c3a780bd028216143a986790cfe3d9a05ec74f01c2050424780bd07fa1a6407080bd0282123c1fe81510b0a0f2c3a98f3117263c9c0708141091e3d0c05ec68f0e9e1d5c6c683e70786007432c80e102a205042478585017a0f2c3a9868b07ca2a247058f6f1f0a1ce479c88d7169e186a1f2c5350a5a3ddc1f28f2b1f090f9624785850b5e187c30e854300d63764140841107560eb419f83050eee2e6c5c48c390ec62a7c4758bc3140d08de31083aa81c303840a085b302a2123c1e5857f07f2376c75187530eae08dc1f28f128aff1a5407045038c622cba070c1410a06054424780e107f2376c296438f808600fc29940e1828216a42d9858507960fe43a9875701c20f941c786230e72235c46e8b4f157e1d7c79186c50d763c647c843f987da384a1e2c3ab0e8a0e92138ca951bed085e4f78a8d143a0d0c5f741518afe0506709801b078a0f0c0a087530e9e05442c187570d2a085c138868f0d323d643948b370d060fd67868f0a84e305a4725868f1ead085e34a83c307960fb41f28ea3181105460a885cd0ea60504106c6831e15054e1fa8a6882a31a540a0414f935a) (ReplayFast.packedGroup 6 0x210c4338f3302d628ca215c5cd196e1a54215868f0d32292c145872688570a2c79787f511ca318c5d38e290b4625d449989b11e4d03fe0068ab30e9e32f45268a3d14ce285c39785cd01fe2a046d18c630d3223ac515887110f639bc215851c997b18e43a78cbd0c62173434c868f14f23c0c772834319b21d8a559c00d0b9a2acc4b68a67147a24ac5268a1709ba0a2c64b87f7108622544758b231d4e1d3c07f8cad15012ace006869514a21a5450d8cb70e9e173434c828b15663d6c5194fa98026005c7d448c78026005c00a88c69f53005446d44d7891a135a559c28b09ba38f45598c829df7139c2058c829d631f8c3e94ea7819a167427d4d69819a13ea4a9c4df1ad11be6013895287331be41cc435989be3a9a133c35904cd35fe16c80f501e63bea656ccad1afd35a60128d68897b32b425e4e55804e395261dc1771d61186630c8c3a972b161c5ca425b8516096a57ec28115f93d8e3718f6299170a2c6454eef860a3bba09cc543027130663c38c189d130bf45ea446f88de3a22026c255009938f6145859b1c7a318a7d3c63111c53e9637a81ed1e753e66052825c916722cc5004e1b890e1bb2407c2b118ca203a6adc1e11e6d30a62748c28836b07840da416b8d262a2a05cc0b902d6038a6abc01d03c932f63a98a1895bf18c41ec8320801b1d3c006472799f2375a190cde109f100367cc8a7d01321a3c00641299aae2cba006c0990e4e2b7c75183ff15a214ec0068f990ea61ba45c98f4f01c2142c28785851c3602fc05b88f71ab60c840948b9b19ba0a045458a1b0ebe0d0c47586eb0c1e0ad465e866695bf026434c8f99151600347cc8a1b0ea63d3c54189ed027a23ac3078a51145e3ddc24e472781321a647cc8adf0e4e30c43a983ff1e9e29d45208a2f1eee30ba56fc0990d323e643a98ade980f0f645174adf9e9e3ddc53a8a51148228bc67c8c2e8e4f3e6404c86990ea61bbe7a78a8b15be29d2006c0990d1e026418c8699180e3e643a986e901c23e8c3778d8b0b62003470d46ef972629d45418a8b1eee1bbc3938a509f4716a42a6850a980f02643478f9915163e6453a8c071f32026434c87531e9e395c56f4c079f322a2c7cc8a750ea63e6404c8699148228bc1ec8c069e0f004c7834cd58ab633527d0c86710853e7618a835d17570f6415f82bd017e07345d54f998d2a0262393cb2f1dfe22a2377c7270ddd3e5e6bb8a9512a13e4e00d810c927b24f45064f918de6293a7c6c6f314593e063798a3e801b00341154d319a62294a726c1e11c993c6623d8f189ec3279c31889e89e930c4436a45818622160279ec63114e93cb67978f1314093cae14083a4803f005c00f4f13852221fa2e5c9a90b962642783c015002e223a772cee514510b4e33382d30fe93b965388a3b1e66292a771c1af0c553b564ed82f71381384e13681c9040d094639984fa849f0944127821a81331d3c04c4953969e1d8415189529b4334d46e08ee51e41026604c8e1314ea026453e80991b422a2a0f9c1f31da9368604c8da10ea63c2a6d0c09915121ce404c893313623c1c6d0474785e61d1a73cc16f02e20afa72cc0a901a130d61be8c3495272a4c39c4e2b8f0e1dc41d781ad165537062a98e149b7301ac0ef8f389a3b346c7718794964f0f645934d0387fe2e82668c1e71de5319614587f4987709fc3828c3a98b713744fb4c198dc62ee61b08770976b0bd439f4b59802e38aa59bcb871716347443f4b2797fe032c59388d695fb0c440ef821a81331d3c04c4ac59012216c7188c12930f02fc221497d854e1f2a49ac30511e7017c4798040906f284c14589e48e4f288c2e98a268c37025c04a860c88bf194423e86ca813302643a98f610ea602647098f4901321d4c7968e130d2e02643a987571726117c4d4896d125628ac53d8a170d761ce446b8b87169e30ac30d8c1d027a0d1c41b445f9c2602643a9875717262ec439c88d711ba2e1c5a7890d157e2bf430d8f150eea1de414386f10de635d41b589ad08be085c6788a0313d629a41a387910ec236d462d47219986293a377ccc31459186e3638803048a1d822e5c097012626642048438894310244b9445f85160d0c46b8b4f171620b44868c6308b61de46c18cf1101205940ae82b506af073c12e432798561cbc5b3423f854e13f210bc45b0b9508062d28dc0831f0a1c188879106ba0e9a0a0c4d108bd026670986970ace02644bc89b514fe29dc5188a8d0c621d4c54286bb0de6063c4f78757143a085c09e83d7079e23ac476860f0fc605043568777094224d422741978e1e2a54714418f94fe1bcc5468757143a0c4477f88a90f5a1ddc54f81e706d20b94503412f8a0213e40668c188133384c34b85670ea62e4c04c89a512d229c478b8a2914e629e439c88d711ba15bc55f87ad16223a4413084a11316100c0c687c91012216c57b8c13037e07bc1b582c91c621b0c12087c681331d4c7098b930d2e159c04c897d13722a045438a331bca1ce446b88dd170e15bc55f87ad16223a4413084a11316100c0c687c91012216c57b8c13037e07bc1b58e310d7e08fc327409981321d4c709812f0e7105a61ab822a825f2e4c2e688d7170e2d3c05e81690d721c74390871f0ec21d7c19f8585025e1bbc24385830eae14447a08197031e340a097c8d7169e1ae43b0812f064e)))) (q (q (ReplayFast.packedGroup 6 0x81c136800d0d2e095c0258207011a135c45580bf0d3229047658fcd0f96361a01fc3e3088a1a5c753401d9f7e03f46d08101020e0414240801d1f9200fc20a8d6d1f7e1a1434c809901fa3684240801d02023f2401f841506be0414083804b04d62d5c2fb827b0f123d9a135c08d0956081c2228afd07c601aa00ec4db003a03f408281011f7e1204083831b009609ac13d827304362bf40ec806b007e0f8c22e85c684d71d541c2401d89b63efc34c868501fa1a446d081050202026434b831b00961ba400e803f098a07647ab8ec5117207cc5ab8a890e1a12e42f7873911ae12bc5838a8a803b3efc24080fd020e3684342869901321a44025801d082a11a422283e306ba01ac0ef8afd04d6081a240c31b01b206b43e244699eae0f2424084a708d1136e07e810502023efc18d804b09b6131420a84451dd23efc18d8ad50f8a06b476f4ad5863603640938fc4898b00fc0ec81f316ae106422284c51ed9136e07e8105020e0404342831b0096136c09381ad15aa2d5c76f83e3007e07640f94ad5811a380c00e83e3040e160657e806a89b703f46d083cb0d321a1404c86971f7e0c6c3e280bf0223290454487cb09be297a07ec6850d32026434b831b01fa040c0888581017e036409384db172a2b541e58a4115123f343e54b958992133c5ab837d1f892b560258fbf02221a6434b80e715aa111226dc1110d0a1a6404c869701ce136a2c0c1110d0a1a6404c86971f7e039c18d8b950f8904467df811081fb3efc07e811181ba143c6e0848f0b0103f6342869901321a5c7df80e70636012c07e8111172b067c0d8872994d61ca451a8a43146e2a4c484472994d61ca45308a531b0e173c63389088e531ce439488d489b729045448a5117b23a8207ec6990d2e3efc073831b009603f40d487c501b2136c56ac3ff0f5d1ca647a8fc289b706647e280bf09b610f41f18ee90889136e0cc8fc503361a64348869701ce00747e48fcb09b6111425d8ad509161ca45358b950e72235c46a8b1511ea3e1c51a8909146d3e1e7e68fbd09f52e565218a6114a6242462f8b9489b73f2400e80e71172136c3948f87067e3f027e6c4df09ba291a7e5c4cf088a136c3134fc983b23f1e1af8f009f8b0d74795806a9f832a2c7e088eb10f63f0e52f8a6b121229427e0cb070ec53efe073855d0ab2154c2a3869714a2290454484dd0e72235447a8f0d0a3d3ef6583858714c53b7e1ae8edf00d51ebe5448a410f5e29427ddc2f7051e03041594fb9970e37dc0e7870f169e18cc62a8c1d1e320a8c1a5887f0f7a345c44444ad895a12dc3164fb784a601aa12dca11027a278a0bfca1d04b627ba0bec17f02fa0b627d5c74f15153a0e7418a4290972d5c4258faa9f6b052c12e4fb38d821b0c3de48cb802e004c00a88ca9f63219c2904faf829606e419b4fa785223e9a3cfc2fd0f3d21de7a788769c3327e417989e083ff07fc50248ff8f7a300c3ce88ff01e63862796c14b066d092e5c98f2d178d08d612582349ef707847bd4dd3807600dc6e9895c91ff18143ca80f311fd3eb61ec87ca9d0728c41ec8a768bab17547414fab965235ea453c0370fc112662cd84dd11ae235446f8b79162a23d444c8c81114e36746998dcd0c0e182424c8faa82e30e9c1d68e7706ba09540b883669e5b3cb450d4fab82fa04544c94fa9955a275277eca531dfa281a7cec63318c93d4e091898082630eac09883a684fb09f47a94c6b94f22e9454048b5874631ac4de447b863622d223ac47b08ea181a7c6ca870c6629e27c0c41707912e8e5198a55174629e27adca0b142a140c5074f519492140c5324efb8c763bea79ec6b90d6d377e2a78dde958f1ce45638e329e4f2bec21d4ee587523d441d64e7f950a29dc35d8a8c92ff286c4bf8a048d2729d46fb8692980f23ac4388c0709f134f63198bab145d33ae00a80428d2734f4516468d93ce0a244ff40ff9f1a28aa015c6ef005617a43ab800c80571bbc015875701fe3374349868d1dc9050631c86ae80571bbc793878b0eae03fc0068cdd0b9a17ac2f683150d0e00ac5078a17141a282c6758a150c6205046ba8e7e9e4f1bbc3ab80ff19ba1a3c772c02b1435316e62d89f88ddf1a643774ea795aa0f22377c6950ea61a3c3a786ee9cdf3e0451e479b925e25c44d6879a9bc3249c4b489a50f35010e021803f0a6936ae5408a790c622b626d1c6bb13d533660858b568ddf1bbc53e4bf986d23a424dbc381136d2f160838bc495eb21d41744ab39b561d8a3bdcde117f11c9e7bb877a8e43137457a452783461822015c00d0bda17ac01585cd0a4e29f45288a050522290434c8f3d0e4d149e00685ed0bd600ac2e68239001a17b42f5802b0e422aca015c3150f1e37b476182e50c2a00ac2934721801a17ac18a878f0bda173466c88e10e42050613f8619075e05041ae4cd9801a17ac349874f0bda173466c8631129227fa66cc4dd129228244ff8c9b13ea09fc79983d910f23e7473f8b8700ce13443788f8f197b1ee47a34ab3862a1e3c7d4827f156637b4761861507592ace2e6894913ed10ae3a98cc08613078474b40ff81fe05ac34a868f1e7903fe07f816b8d2a29f207fc00d01fe17ac2f685cd02d628346758a0f053610ac50584091bae2e6c184837d136d10ae3498a1a82d71d3c145800d0b9a32dc2158a5509ba) (ReplayFast.packedGroup 6 0x2dd400b8015002600b41568887161a223c1a78033003e2d643208411123226bc0208c9b06221de42fc836912ee06cc1d486010f250ab6320801f16b2004c00b80150082326c54f836b0de22d1c4418901013100ce00f8b590c8210440098017002a00b448c89af0082326c00e88c7055a221c54f836b00661bc41628b4711963c1c441890111d23d22156c02d003a231c0098017002a24644d7801f16b219042088b0d1b9e0ab44474033953e1bc43798901113500b63208411002e00540098d7b005a0bcc02088d2805b35ec00f8b590c82104400b801500261cf446b88d5169e2a8c01688830082326c14484f701da00ca31fc6f10d6d00ce00b80150026220441f80330e9e1d5c3a989af110e232c1cc8a9e89ef35ec00f8b590c82104439e88d50082326c1448013002a005c016888315461d5c57184f706d6221a020c01f16b2005c00a801300820da431f44f78c82104439e88d515460b5c16c88d7002e0054009888100661ddc5b78b770de2321c48080af1136198443f402d803e2d6432084110e7a23545518017002a004c01985670ba22d1c2fb877506d209940208c9b05122b8c4a48887005a230418d84f711a20d5474344f78ba2237c44c88d7169e162c67780439a82264c304402d8c82104439e88d511ea005400b801318ea010a00fc017003e13dc470801319d5007e00f802d0d163c1a016c4f711c217a44cf801f0f2200b446386410822005c00a80130d46150c29b86151182236c1ec84df1cda35ec4258f6f163a180a351c4f711c2005c00a8e6a89ef13dc016c015002e004c01644f789ee231c320841111361a8c4cf86ef952600ba351c0990c83005400980171c850b462a58dc681e703cc1688dd08c7f005c00a80130ef22dbc2e6804380862382162c73911ba2afc00a8017002618fc32088d7169e2e1c440883f006632ac162859f0b422a6403d8aab11861b1c3b0824515ae37dc37f463f813e18fa320c6fb0c7f226c27bc67f003d0b166558015002e004c39c88df1132237455f88d7169e20fc0198c550ebe1d8c00f88cb049219fc44d809f097a174459942ad8e72235c5a78b15170e17f40098015002e236c46783d90ec61dbc280833f017e13dc0e682ad058a35ea2fcc5fd0026005400b8881107e00cc46d88cf0ef232ac1b8873911ae237c5bc8b4f1132320461187631a823be22e3c50f091e32221efc4a71b62298a1acc0c909f505a64a98774820b0a2455187f50e8e0b5c27684eb1c3d04061888168800f2d3c58a84df1b5a1d7c27c824902c611f460187a300b21f6442488bd06b2001c06782a50202041443f4007800e029c1ef4359962a137c27c847d10d60f641e686c90202033c05380a510fe1a8c1ac4101962a13e423e8d5902021e5203fce2f00fd15763aa8a0c8a671d544e845278eaa29a228dca4909ba28e226dc5db1b39135e35c8760890312047e68a34898b25bc50444af94b2298c35d8a5c895734dc27e84a794660f6453c44819f9a32c2234c3e3159a022c692430f861e34446828107183e12cc6518af488bb056c72d410d8a6214b40cd810c882f0e3c6924413845601aa1f1c53b1c122b421c7c08b033609ee5668ea2821b3494086850d003617041fb42038a1e23dc05b801b15a2080c298426b989a0e5c682425783c601aa125c403080e2a6a103c58d0a4d07ce1d9840e82772c1c5318a6f0b0e291209ac2f30512350a082ce510c7e1b22080ce27051a1b2407ec64110fd00fe3a88a1a803b1a14080803f0a8e154c2ae801d01fa1a5c348831b17aa0d7c18d8133026a09ec4c183a506f2041209ac0d302660d7c18d813b026a0af410983a506f6041209ac13306be0c6c09a8213125a0e9209dcf7d04162ca207ec03f0aba151c2a98559003a0c6c07e80bf199a067c34b809914d62a2439c88df113204ec5228a5514c6161c5dd413b960e182452f85cf14a104c6318880281fb00fc2a9855d0a8e156434b80fc82231ce45828ba08203007418d80d9035a333207eca411512294439c84dd11ae2c541fd84fa807f007418d804b02762f5c23d80bf01ba034c0cf81a9007e03f40988101040e1a140f986990221081e2998415071d04c607e801d177e1a14025831b003a04ec06e8bd7026207ce377809882631a6401f801d08f6067c025831b0276037405f8bd702231a5c3948a6b02221ce446b88d502622c5447a8f87146a28dc28d80308223290c5308a531b0e3e1c2e78bb681fb0074025831b0276037405f80fd096612ac34b86850d32026422283cb022104c646b88df162a22647c38609160e291207ec01d08f606a4025831b0276034c5eb85f902023884025801d08f606a45eb80fc820307640f9801481fb14c42fc403f803a11ec0d4804b063604ec06980dd09022f5c1af8fc9123203f4080803f00d6077c7804101882a104c2fc40fd81fa1d3c34b801d00960c6c09d80d301ba12047e4891908f606a42098017130609ec20a8417020221d41bc89110d3204163a6824b1511040600e847b00960c6c09d80d301ba12047e489190352104c00b898304f6105420b83ff06be2f5c3a881310f062f6408081e10e9a2e4c520824b1f9a3bf450e410180960c6c00e813b01a603742408fc681fb012c18d801d0276034c06e84811f9224641af8bd70a6600fc03581df15fa38741408f390d0a)) (q (ReplayFast.packedGroup 6 0x1a3c4758d9b14e909ae13582ac878b16444d88975126610242ed84db0e42001c43c42ad93da0194156870d14d50ab63c78c9284d71a0c032802b14be290454585910536395c1ef8a6a84331024108c4e50c720ab2032c68f00c905e63a68e3a827f037462440658aaa0c7c135821100ca036c0d6850d027e16d468981790432297c53583c50ba22da2135c31f0aaa2c82108c31f0aaa084406e8edf118e3852108c9ed04221a0c6f78a6b04d61f6c5bac75314bd1f6e6f78a6b124a2efa135c0e11eee1aa452f4211940a0aec5358ce50d060c7c08987db14a2041c135821105d11f6e5458b750ea61d5452f87db14352f262cf875e977f1d5450d4bbb8eaa3dda03cc07700f21bfa5dbca4114be2a2c535858b136225d44998b15000e3e1a5d6cbad055d2ed63aa8a828e1b29045da89d30d061a643478a7d005628bc53a863114be33ec2c384df16462bd450d87510e1a2a2a5dac69914822e5452f84df0b0e15243478a750bfa22ac4368b230d0629f431887f515ea0a2450d8a051a0e2a3c68783831b292e563478b638ea60382386c9751266174467d8b1510e2225447586091b5a06841a4870c8dd3353453340e18d062d643a786e901c21d3c7d18a6b1e9e3eac5ba8a511b1616143af88eb0c1e2a0c53e8cc316c62c425bac5d31e152d8e2e683ff1d452d763ba89fd0ba627e25acc683005524a61d783a7032224a25abc5fd027628bc56f8a74968b1e345354b338f1a1e3c5354b298b0e22aa58ececf0c512c1e2258e68960b27842128bda95eb0a2c421476988121da45f9461f8c3e246256ac5bd154d2b4613f8550955b296c26f8a3c9553296426f8a3a821b14b4298810d0336349428749af87b228aa389c08b01121c4a4cfc36b02d924260d88791075d1f6e27285cf0b1635cc63188eb11ca21ec42089090fb615da4b7c77107123c7a4a9c27f1dd9253e3fa889d10da251656c82ab09f924663b68c43170924460d885590c5d240631e887f0382199a019c033138923de2dc8c2091d30d7c470c7890ee1236e2e989e091a73ec442147058e061c1400948d1997e29421e8c79907a22aaa467c5850cd922b638588ac9197067400948c7891e143a460c0db02f214323e1c31f16411c9e34186950d1e0c64393874d14ea2e4c2a6802b0ab61f0c5208b930a2a120445cc35f17551f0e28a8481144a1f0c4fa47278a9a156c18c87271d2e082c45c47278d06153401586950e4e2d7245cc68300561a54712872786d21d3439385db14bd1f0e4e187511416176c556445d912e22544388b4f09561f0c6d643df8d320f7c58689ec87bf1d443ab8323145e366452f83df1a32367c4998a8b115621c44758c810ebe396c6d643df89be225c44a8871169e21ac1ef8c8f15d22d9c3af8dad0aee269422e48ab945e323c53a489b99f627b2447c7551e1521be4a28cba8ecf39e40d946ed89be34dc27c8b670192030c55446d791ae23745a7890d157e1d843b1809f0d8e3a2a35ac6fd06da1dda337c58b1bce332a336c7911dc5180631d8d0a8b8b344c759449181be16ec2864487941a28e449289f686f732444934173841619c206ac37b002502de05b81730e9a03520b9c35f06220a1c3c38b2b111a05cc71540d58ece0352079ca530f76298206ac311016e0d7c06a8eb91d123cdc0938213075d038e03585c505023d9a06ac679062202dc1af8bd5057a034c12981d90426020c3768e1b1ece12443a8874f07923b4c5ec8316813b0d7c04e40b786be021418886b90ece038c5ea82bd01aa02dc36b8b2b1d9a1d4407940e386be0c4415f876706be0214071816f0e9a223433c8ca481e71d3c34181e1039a0d7c188868504260e9c1b4848714ea03cc46b8b870c9e18cc5414487853626d449b8a77140e2a145308a43143a28c431982910c0107de50281cb85ea274a042c311010e1244243849319320214370835f057a076404183c9083e3b4c13c83ff06220d7c71a86830e9e294452f84e50bb6147443388df151203ce5028bb513a5021604384910926326433c808503ee07640e5867f0d6a1ba2042c085069e0cfc04384910cf2121c04183c9083e3b4c13c86830cfe1ae4374875301e509e67618ca881e7223c39c886f11ad021604384910cf2124c2438311057e0af471a80d703b2020c7c083c90a16107c769866f0cda19fc34182130dd2158c3aa87530d6a03cc00981ab074a0da41bf808481e709e461a8369010b223c07987388107020c042441393fa252450940f396ee235447a88d7126626c453a8a5f140a25d40798a50810f0c444bb835d0825021604380850025223e5308a07143a294c443c5db1291220e73b837b075511ee0d8855908f5220638487070025212e63b8534907f360c5f68a9881e7327427285db197e3a1427b80f315311e4e1808d0487df142c28683ef01be01aa394c54b1acd1c3627b84bc8a332a8c4a4851919ed1a8e5a28cf68cc3109c566801b11ed19060788ab717923a12300c4df15a62eac1ec87d30fee1af435f833f06422ae441783330b262b640dc8ae687671e646a583b309f917e601b803900ba253a27bc77504ca1de2208c31b16c50f962728128858b137c73242ad8bb60f92020c4910a1500ce1ec89c2805b0c0c15f401f8d860d243b040178d821d7a00ac47509f1004e00b80150026007c5ac82ad110e) (q (ReplayFast.packedGroup 6 0x96434b826706d22534143875b019e1cdc1df8c7517262dac35c8429007a1ce446e8abf1e2a1ddc3bc8e910de23c5c4d68f470132134426684af00d6004c43a85e106f22bf41418bf084b32534143875b019e02ec3c88737077e31d45c98c770d72096417782f7074e065419f835d069e134463c8f470de2026434b84af04ce1ce446b88dd169e2afc3b18aff0d6a1ddc2cb836f0c45096608281af03562534143875b0f2217f41df8c7517262dac63b838909a2134c266806b031e099c009823d032a1d0412c88d711ba23545a78abf15463c546108971135a29cc36b833f06960e9c5cf8305176e131236bc8dd157e31d45c9875b077e308478a873716d6026425786d7001e1d6c1df8b6b0dae0dcc1b784c518f20c144db49718d76330c3798e9116222694597818d1c46179c48ac59719d90efe63a8aa887132534143875b0f221cdc63a8c770d723d1c39d86f101321a5c46b8775095e099c5a785df0f7617843bb833d077e18942c28763067e0e9c1828311098a06541b8834b0c4504164a682870f221d6c08283ab075a180c19f82ef060a0654262814f0c5609b62c28bfc829f033c05d833f0512268c2fe8b6b18ee25342688e7718f21d041b58e9917fa24542218b791bd6091c0b2814e820b2534143826d0e7a0da44a682870eb6033c05d87910e6e31d45c98b6b0d7223543bc877716ee1bc478b8f470d7602642668971135a29ec25782350bc213145f88105067e22340ca426d86d2033c05d894d0f221ae43ad82ef05ea0bdc1d784c5032a08d459a8388819f25343c8875b0362033c136854f194632646ef8c5900d20a142c284cd08223d9c11a833f06ba131464d8bfc994725343c881b10b9a2da42084c9b85e60652067c1131936033c34b894c99371cdc63a8098819f099c3ad8c750e72235c5a78b1517262dac2578dad0b22137c69b88e30ede058c05382a507b2033c53989a50fae3eca64ccd131bbd324e27287149893312473f406189be0f640304c7994321aec50a4c778d8a1b045394c758cfe2532633c5ef0be2004a628c36915d524be35d86c512e226b4497821714310efe39c8b790eb612bc3548c250a6e150c13680bb0b22137c3b783d9077d31360438c35060a2d0c02f810b0212004c20e83e916d92aa653886bb14f51bb62db8c88877f22141368a7117262aa43ad84af14e61b0436189a5124e25a46248e7f0e72238c46b88dd162a2afc3768d3703820a5c06486650f461a7c3f583be98931a544a640078b22001a07ec29301f92d261858b489887122c26a4b49820e2d22612cc2514c9188e3118a730d8e1e6a311c6c30d7637821c4c35d0712188a612c6bb14d12e7e35d86c7135a22ac53d43a98bca309219eca4f0d76292a136ca3f0d7628ea133ca2d0d7628a211ac37d06fe004a0e4cec30f2506566d189e68177274435d89cc80371e441ae83a9074e06bc142806a80330d3c13382fd06ee2e7c1728019067a09b40e482351121006600d81950031006e05d81950035108e29b84230a5930865d886fb1a5d2fc670886d697db0f643978e8f17ee07440e78d1b0f62300c23f84790a0210ec065804697b706040d34bd58cf202625dfc73916a22e9a5dbc2f305122b8a57fc6fb15fd2dc614482f30696338c5fe422983621e4420841c5845207125abcb37143a0bcc17a89db003a27025a0c1890ef106660cc810e8b9f162c2e78c6700c52cde34a8a1a96430ffc29685cd19852c7643684fa8ed3073c3b48e26960b06c418383ac95873c646284a9188623b6c0fc8c7691b30c141d348c78b4a03245f848b38e7a235c5a785a3168211f43af48ab921a236244fc5d90302182240cc5d91d29001e58a80071a6d1da63978733166d0f466a8864f0c9a073c1e844a9835618aa072c0e5095217bc29645558c621da2082c2f302090f7e58289e882ab17f41ef40d78a2a1552041c0d701050426084808281a7034c04140a18142020a00dc01b02a9006600c8154821f006408747e190322a0a1eac4df0b1e0f543b747db8b7638dc0b78b1c8f87012c54847218062274a386c0bf1a6d156e2c8889e8aab22cc794851f17e603c44e145498b222902197cef714790ab65ff89ce8457137454b403f95121cc415689ed06be0af40e6822b007e23a435c832e807f2a2439c8dc911ae21ac5358a89055a27b41af874d15060af40e687330e6217445a386a9007e15f434f832f9006078453a403f865e00fa115c2ad13da0d7c2a4822b1751152652082ad13da2f542c280bf1512094458a8bc6893315f46c88450878b1cbc3af84f30c990c7e2fe8f0c81b3036474442ad851600fa135c4f7093105e65b88aea80cb28bc67c8031151229f42fe8515022626c44ba89330e72235447a8f0d0bfa14545f98da70a461cbc2748bb10e72237455f86671e9a13dc56181890fc100c6089868314fa1a645178065148200ac52f84df04d615242ad8a5114d6102401885cf10f205e45db426b8f862a2c34180650056297c5208699145e29f4089831f04d60f145288107173e286c6f68a6b0d1e00ac52f85d1148228bc545859109be29f44d8893314ea22ac5ab86311e620f6404d870d10e20a5c63c86c719022b9a135ca050d0601940158a5f14822a2c2c884df0d3228bc53e8113078a29441358a1b05220dac1568e5709b72d1c53542ad9e36) (ReplayFast.packedGroup 6 0x29dc5218e290cfe29fc0e1833519e21bec121856712f638dc0794243845a22220e1c56d1c1d02965a783430ec604f423f8139105a0a2c3ea87d90fca1e8c1218d85066e0dbc2b6814a80172e2c1458343056a2d3c3b18165027a11fc0128c7d065e04e443f800b05ee03044bc8a771ca23e2a005c28b10fe2d3c09e80bb0d3a2e2c1a182b50ec6059423f8553004a04e441682c312d231fc1218d850cfe0cdc53880a50c7a18ec3d0800b0fd61f6440681c31b5a0342161cb4f06861d8c0b2813d08fe009409c882d051638a471387a30f821fac3ec880d058609742c88adc8aa72e2c1458343056a009463e832f027220b45a78a8912ea04f43b182f708fe05942a980bb14ea2b1434e87a30f82300c3ec880d058613d40628b6a8aa70d0c5c58c7d065e2a2417b89d305e6281414582b5169e1d8c2c280bf0aa60d0c5a7832f17aa2e7a2a9c50d0aa614f42a78bf19e1a011256ecb4f174e0d0c3b1813d105a0a2c27a80c510fe052c0c28adc83870db41b781c31e592b766048f3f15ba070a5bacb4f06861d8c2cb813d08fe04e4416828b16e92f5e6fa8c08973f297c6d68a40953725e449b8a9a96eb2dd41dc887e96eb15b468b81b919152dae728887e958b38a453a43b9848e3af41dc432f958a1e3c1978b258a9a2e0a562c695169e0d0c5628643198229ac5808b7495bb01dc0a54ac58d1e29d2197cb590d060cba49fc69514e90cbe197893f0d1e296249fc32f127e28ec3438a40927f2d3c1a18dac865f2d3c1a1875b127e24ac51e896d14b60cbc55687650d761b143638139105a2e2c1a1828b192e389c31a8647199e09746ae8c44927f0a2c318887f127e26d634a8a5e927f137c65b4139827223ee4da8695136104e65c58343051604e405f8053009e01bc038805100da2b146f082b5039e24fc47d882d169e04f43b18c1d0176191c43f8753133a15b468b87e99016097209cc053009e01bc038805100da2b146f08b4f06860a2c5b5899d160226843f482f305ee26244c081391332139443f8631135326a433f89b08fd30d0c5a78b6b133a2c044d08b8b00a6013c037807100a201b45628de10fd226541458add173e21fc2728b2513312e7e323813c96d72b145a7813d0ea602ea592cde91c6d2bee35c813c95e32bec2e54ac58d1626c2554c8dd178238023f4cb4f18c616444ce87e9136a2a462788b588fd316444ce859b13422e2c1a1828b134626043f484dd09ea26641588e5d05e626223f4c28b068616445a7813d0e6e26745c5887f0fd2031415a864717aa26923f4c28b10fe2d3c09e806f00da013c4168a910fd2202c0a581c319152a46145887f127e23ec554879d0c7a389c5484aa98c6a18ec548c9a50cf226a21dcc6471be50ede1db83b8936f165c5fe49a784fe1e440d88909075a01341c649718cfe02621a0c34104b9196e3b8865b01be1b924b3c63712c70a5c3fa494d8c4629aa2adc7211482297c502855b14a117763aa8b36825704ac1f1402d817e00b20cdc53b1d4614c40cd85dc910706ac44140ef81de03ac54d492f832224740d9489b81961dfa251ca1b0eae297a175c6831eed075e2a68b8c82f30d246dd8e2c808b0c1c0228a5100cb307c68884b3046a3412022c04514d605e40324045945e00c454489b112ea0c1c2fe854f03ae039c5eb80450e7223745e0877509ee1de4251836903120bac5f781fd19f1075e5178a89194229f40eb83ff193d075e0fe81d6849f08d40098f2b03f2093a1b2c107032a34444c185ef00250b0e06880051f31078e5d483651752078c1618ba903c6170c37285090cb91bb608986d78d2a1c82311ca5f11361c82234c78f006215042348c310a6217c436b86231a4a1bb236bc54115e110b665a842d12cd11a62a0874b0dae0c3423446d78a823772234c0310dae1a0c23446d78a82395c01886830405188e2a08c310a6217c42eecd251f260fdc28744c5978a2a42260c06b1a261894244850a895f139462b43bf8356004a1c4c63107b20cf65928af4859f27240658a36850723ac655839884cf13942ee80ef0a3d098e2f78ed6832b17c44d341058cce098c33140cf860238d205dc75b18920b3c1df810504ce1ce446e8abf18ea2e4c57f83bf020a033c61282670e722de4640819518ea2e4c46e8abf1e2a235c5b580bb173d0966143872c8177096405d83bf020a1d6c0678c2504ce1de465583690312131465083071a0a0cf212ccc7517260efc08280cf184a099c39c88dd157e3c5446f889911ae2d3c5bc8b6b04b21aec14182cf19021de45cf892f10321d5c4b142cf8eb6033c6128c750e6e174404c84ae85070efc63a8b9315fd096608280cf184a099c0caca730d86269439c88dd157e235c2b78b4f077e31d45c98b6b18ee2bfc78b87ad1622330c74886a904c2100c711898b1b862b12082c7390852033c61283bf18ea2e4c5b58c7711ae237446f8b79169e2afc44c8f15045a041453989a50d86330c3d68e91162217641308e230f4a370c42887ed0a2e053e167887e820b033c61283bf045a2d3c2148b6b18ee1aec36389ad020a060445585a102be1d8a082c09f045a04142ec88ab0c0a168443084c0820b32046e5860a819f253414380cf0b9a1d6c3bc83690eea1bc44a687910d723d1c2688617031e0eac1d6819505de0c140a784c4819f253408281ab035e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29aa024c5a31835008e02780231b660122027c04f11f501b636d8aa711ed014e266801280a316dc6fe404f80da01bc0288071009e014c4d885531322025c04980d90e8223745e0843907fe237c5bf8243133204944d080950d16378419a83b9132a173429b853101ce1de4091836904522602121c553048511761b48228824b11742a9899101b2024c04b873d11ba2f0409283ff087104962a984c70b9a036439e88dd1782237c5bf8097012a226430685851c020f2c09289950b0e166c4ce874f137104964cc80d901260254296853d0a2204944c043b99332154c4c880d90126025404b8335087226541ff852d0a7a0ee429a44d780022cb2262c6e1154d11762e984c6848726444d480d90812090a19ac0d90126025c1ec8f270e7d03664d88335134203644dc84c70ba21d3c4ce40d981b22614179898905ee260419a89a105de135c2e984c51332265472f859b131a0d0c22e44d7866a2684263c095012e15ac30544c58b9a174c6d2445d812a025c627876281b30bbc19a80d913020bd44c4845d1372268439b84c50b1625c44ce44c5866a186c4d0445d850e3a241af8787037a0ebc1bf8ec881b30cd44d0828705de11744c484d7137210ac1af80d90f0e06f40ef8b2b046a15fc26384c489af007426b873906d223743c98ca91782172a30dc61b0ad72f0c44b445d866a268422e898d003a0bbc163836b0ad60d743ea84d713711f561438787037a0ebc7b481ad035213540098b2b071915ae19a89a108ba26341b582c7003a0a1c17784d713720d7c3c386e1074e0ebc7158f690352122c1c6801289af025404b873911ba237c5e088991c022dbc30683cb1332166c69a899488bb00744c8807100de01b4029804f00a22c346e78de108ba2652262c7370e5a1bc44b886a913390cd619a898905e60bd44c28981036226c41438791045202941b4835d09a2131459e862a898b124c6388776866b0bbc19a898105ee26144d8856b098a26e426b87390f431e4414388d7169e1ddc1b48603074e06ac19f87050ec21b5634580ba89af1e4426289b9050e15ac39c88d7169e1ddc1b4801b074e134419f84d70e5915ae4d88697132201c4037806d00a6013c028873911ba2f0470083cb0cfe263c2e586f3135a1b546f083d9132a14dc5e78086898b1e44143842b06be077c616849b970a06bc59588e8866b26c4177849b130a1cdc038806f00da014c0278051050e08a4484836906ee0cfc4c6828b0d1619fc4b887391bc2263c4ce88d70c6220b464b83350ae21de224dc4c50376154c24d89a50cf22bc439c45538d2e26c224dc9951322117639c83d9155106ee06e81bb03be3ab2215c35f1e6d0ee60738f52865f174478542c389be1172121c093012e2b9421c41c39bca31aa0dcc76115ae0f141a3834512ce2b9a0a5c49b0c1104e60d586210e0a3d1a052c313121101d6188889080e701ac6898b7a8017152c64a40038a9e150c7b54001800201d4005882d169e0d0c3b18073014a30240dc8b4f027a0d0c3b1847f0016091c01381390f7a0cbc4bc828b07722dd4001887e814b002c0138b4f027a0d0c3b1847f048e04e403a800100e61e8c41387d902262e2c145836b07720bec158887f09ea3962039c32f151220b45c583430eb60a2c14d832302ae16840ae8d8914da0cd4177879103620da4772400180ea0cbc4168b8b169e0d0c1458763048600042d0859702ba362419a8369050e0594052897114ad00065a7813d06861d8c23f800b048e009c09c882d05161e8c3de87c10fd61ff440682c3077221fc00081c3000600140dc8333066e0dbc0a5400380162d3c09e824706861d8c23f8139004e1f0440687bd0ffa1e8c3f5882d0516075460e825d0166052c03b818517ad00060008073000625940ea8b01183a3ed2161c00b004e2d3c09e83430ec611fc12381390f461fac601824300ea20b414585fd0f2206c41dc887f08220da46048f3f037202cc2b68889029601cc68d424392ea070c52f832f169e0d0c12186430855090e52f8bd514e901d60058027065e04e44168b8b169e0d0c1458075151225d44e9813d0ec6070c17b89a319ce385c123847f0f461ef4161888880eb2d3c1a18075048615ac2a98b0112ca070a2a9cb4f06861d6c3b1813b09e204f423f800b048e009c09c882d17160a2c4e48a5705ee339c70b87a30f7a0b0e16187eb0ffa30742a9456b865e25c22a9c1d516163eba161cb4f027a0d0c3b1847f0016091c0138139105a2e2c14582f719ce1e8c3e0888918fe1fac40681cf04ba2c2c0a54243969e0cbc03a83430ec625c44bd40758bfa0b0c1978075128e070c4b889c88387002c5a7813d048e0d0c3b1847f004e04e4121407580162d3c09e824706861d8c23f802702722e2c14582f71346339c0e188890f7a01d45ba42c38016009c1978139105a2d3c5c38343051625e44b88a610d161a5c33f8a77146229fc0e881cf0c0218c443f8c2b1a2e333c40587bd04ba165c61342438b2e2dd43de41c380162d3c09e824706861d8c23f802702722e2c14582f719ce1cec44488dd0ad62afc1b78cf106da0ee478a867f131d059617989fd04520e8a079c287014b1e44582400b80161a2c2a9400b97160a2c1a182b5169e1d8c0b28585027a11fc2a980bf004a31f41978139105a02ec00584f50152029406882f712f2) (ReplayFast.packedGroup 6 0x24cc3908a7503460cd4363899a8d03277406589c28c4701bc2cd86990d021d7c3b182490d0628bc03784f1005626d42e8859b126629f43908623162a21c444a87bd045a13dc40c85248d0323ac43884f10d0600ac311467b8d1e19ea04ac2490aee056c2ba84730ef21dd427b8095030a1a7c24f8b370eaa1e6a33dc68100de166c33d89b509be17445948bd5121627d44ff8a01179e266c436887119022ec436286c710820e643bc84f70aee06142a34bd580de17442cd8949166e2f5443888eb17052f5603785d112922cdc3ba859b0eaa03fc6478f16965301bc33d89b50d021a545944bcf93ea323c4ff4b298cbe174426f859b041a1a745948a0510da32ac444467b89e200ac3ab867b0ea60bac7c14bc58196001a5c6cb4f17071d544cc468189e22e0c340802a92bf1a544af4b8380de24fe4da87818ba21a543ba82eb0eaa17444af8b368e4f0d1c3a446ed996a250a19ecb6b0ea22dac3c0833d0a822e0a19ecb6b0e9e26d434a833d0a9b1394528433d96d61a6419e874f0e9a1a5449f8a510cea26d42ed8e3a867b1d3c3a6833d03ae2e3472b831506be12043218727144634ec5d58a34867b0cf42a68e3e867b1a5459b8a410dda1a544e98695145e1d3c4da84df0c861a543a683d90d062e4c4f680cb06790d6635686af0896113422482210446087c5e787f510da2f141cc859306b12f163c68bc4979f0a6419685f9178b1df42f08546973f2b2c3fa86ad0d5e0a5c2268449043e263259dc5f90f1a1df22a2c4df113505a643c8b150a8a13ec1e981688f1735c44a3413b948a04ec64740318f1600c2554cb3b15512dee25982e916eb067443a4b6b8d2a2a2a5b2c6951e192d7606280cd13192ce67d287a49633289c7a88a66960f06243f64461883a1182582cb870ca11f0e3ef85308207040c3e147c586161f12580c9b50e722982441cf47099a13444418012882f362c20b8c8895e31d5452e4ae78a622bdc0f742d38e662b6c47a82d28cd33cec3344ae59e920fcc04348939b26224c10348e1954e238256ec221043e25ea20bc41707c52b164278530957b12cc6a4438f871e0f8a555c48f0337376c0cd4a439486114213dc5f704f52aa62928d269543020c2864a9b8572144254cc35f016e1dc42e080869487216c2a341b581ba06d24ddc52f187637e212bc2571e7126e652a853714dd26c633c8f76935b0234182823516c926a60ec8074934b09144d0c1670e81267654289eb05e6280a4ccc0bb0ebd265e62382e687470e8c59c4995824a1fd2360c6c30d820cd22c6cd9312f514862be85790faa16341dc42d385a61482021c8970085264e2b585309323278427289e2931b154c19a498b87b22b64326824712e106e62928334809f013c0dc4989809e2a6a4c2c04f18fd00d601a804f17d9001e01a804f000d03be01a804f01dd260601a804f17f50a0e01a804f050525ee0278035160d0f46027803507a11fb601a804f0fd922ae027803511550ece01a83b2907f013c01a883e849700d4027824a82d300d4027816892f300d40278e4092eb013c01a8fb892e3013c57348ff806a013c47f496d809e35fa453c04f114d25a601a8c2892cb00d468e4217809e00d410b4961809e39f237cc04f0df1257601a8e548bcf013c01a85e692b3013c01a8bee825f013c01a812e92ab013c01a8be6929700d40278cce928f00d47284905806a013c58c48fb806a013c69148db809e396a448c04f1c91222601a804f180120e601a8d80904f013c01a8aa08ffb00d40278be48fab00d468b47c9809e20e225ec03509791f0601a804f12091efe027898a8f7b013c6df47a5809e265a3d1c04f1c451e7601a8d4a8f3300d468d4795809e347a3c6c035009e360a3a4c04f006a33c23a0c04f11111aae01a804f19091a1e01a89928c3700d46564605806a013c64345f9806a1e622e5c035009e33fa2b5c0350f39154e01a87948a8f00d40278a988a6300d402787c88a4b013c01a8604898f00d402787a4887300d402787be80f700d4027807a8847013c3d143ef809e1f0202cc04f00b10ee602787bc8733013c5554335809e300a194c04f006a0e6218cc04f15790c361d48c5f1abd0b966fb8a79148a3e34253865083330ba40cc82e48487344c2a583ee8307344c71b41258e92287201dc1b10a8e00ec64a40ab809e00d44168291153e25241b58cf71cc62b8c2528c8700f602bc055880d10fe329c19c82410d5504460ce89ba808700d427b8c810085025e199833902b6060a01dc4d318b2269c63340399d0a0b2c65f40378bde108a01ac03512da19fc4ba4035807200d4318812512d100d61218f15022225a44588821115e215c01c8097006e257401a803b061a2d2c34c89591aa62552186c2ef061a17e2121cf15022225a44578857006e257401c8097006a00ec4a58699063225545a58d5312b10446347803881b30c2c5e240bd8a8e2a3c20c82351a0d025e05e803992f200e401d80970d1625d205ec78d12e9025e0888968806f197c01c80370076025c4bc824312d218c45d088a9115e2e1c43380d912b20ca44b080bd1f4625942e98522865300ec01c824312d22e844578867006e13942ed85248487025c4bc81258d0e25d206cc5151ba5025e32f8737013225842728a931b9902562bb83290ef1024e46d89e480e32a7c5ae406f8d2a)) (q (ReplayFast.packedGroup 6 0x1d0c1b4806d14be3d1c2ee86cd1656297433685cd0cfe05b452d406d86d202d411a89fb01aa28440368aa709a2297a036c09d13c60a243c489b514c2247c1bc8a5f09a60b7451284f10e9a01b40aa88f714ba29644e486b9165618cc0ab873f11ae23545c38c97154625443878747156e0f5c1e7805901d21f421bcc5bd091a1dc216ec09d13c61e244da8a6102d219ea06ac37901a902d62668a5e814b18cc4da8a61009e1cec46b8b8714b230ac5a7891f14ba02ec4cc8c1d134a37da04eca5f0f22027402789b514c202944fd8db50e76235c5a78287016a3d1c5e5867f025a3dbc52d8369035e3a443dc8a5c829b39c444b40a594be1e4405286f10eee2a7c1b48a11069e04b61438311074d02d618887a0814b0b7452f809d009e26d4530873b11ae2d3c3a18bcb014a02d4269849a816b26d4530809d009e1cec46a8a5f0bfa235c5a78bcb014a19d419189c91e8e1ae46308761016a2c3452c40b582ce2e1c14d891f17ae07341228961069a3c6441a872f0e6218dc31a87e50aa60534074812d01692f5e56b867f14b52f2e19f835d0ec2134435c8f468e870a1c52f467d8d8a0e6224dc03d0b010b764da8a61013a297c1b9877903161ddc378817b009e1cec46a8aa315c633dc16e87311422079c33e849b00260de411887428cfb26d4530804f0e76235c5a78b870bfa247c52e8e9114b619f43398a2514b202ec4cc8df71e3230744d2cbf71349126e04e8a5f06e61de4046818b009e33dc508834f0eee1bc43c882871ede069e44181af0f7105f60be81a6813b298c04e8a6314be0d7c7b781df093519d65088aa3136a298433a82911cc500663aa8018809f297c5838bd7009e28dc17789b514c21e4439089c905ea27ec6da82870d16021c52c873911ae1e8477f872d0d9e29725adc0870b6e36d43c88dfd0c4a2f2c1c5805f15432d6c55042b9857214325e5c087050e0e9c11a80411e3d1c860d8854f00a20d74790404f97ae2c1c4da8a610e4227ec17a89c90362297c7b7868b06ba2964268804e8e431c845eb8b0714be36d4027c28717ae1e445e58a11160e0a6c17789b514c2247c39c88d711aa2e1c58a8b4f0f421a5c3968a250cfe1ae4193804f14b51e8637887a097972c1c5eb82ef136a29845ec89c905ea27ec1a7837714be1e445e54bd9960e2f5c0d8834f1ede297a5ebca5f05de2c1c4da8a610d16296439c88d71dfe297454889b514ae298448f873911ae23745a78abf1b86116c585867f14b62f3e3188c2111552c1e17789b514c2278c17982f713922f3c4f18b0716b31a5c52f41038352040a583c9b513f629845ac8a57136a298451289fb0e72235c0008a111cbe291c5ec8b6f045a328427b8b068553193c154876086cb153c1b24b019422000446b8b0097ab319c76d4b5994b605845ac4bcf936a298417b89c905e627ec52f89b514c203cc1bb8b5994222ca60008bc6955b0a1c4844a918eaa2842473c16312c1236e3c88a5e8c7b18f42b5489f936a1cf453048978e7a235454b88b303711f6e03385370fb521be46f8899013235043f6484196f20264021411982322562409c63117420414573479b879e19323b5c6951409186e3458a048c0f225c4758c810c0e1d7c3b1861b08f2236a3a5c41d1d6d1cde11081b88e4329643458a5e8b0313342688791031e0d744468191035e21d42c0467b93920bdc1678a3709a62894268867b11c216145ff88d7144a28dc58a8d390db71a2c52c467b8d721b3436d8a5d14b218cc71c873e8ceb272450882f50cee0dac14880ed1301156e37280db0a1d122e18d88128133237c44c889e812b3ddc3c38095013205a404a80990ed616147bb86951ade1e1c37886e9050e0c6c39683af0976067c637873881331dac7bb86f1154e122c2ad40959eee1a546b787870de20254379867b0ee22a9c143872d013212ec2688a5d0dd219d42e88ed10e7119ee04a86f31eee1e1c59581ad06c605a433a40959eee1a546b787870de20a1c18d8e2b06be2a9c1aa84250dc235d439680990d160a2c2448a5b1726025451e88e30a16139429e8a4c8ceb3ddc34a86e90f0e10441b48099168e29722eecf631709156e143855089032a9c0b4c2871ecd05560d885b90a9e014460c8ea50a1902567bb87870e6e13c43b8835f06aa10946ba828b0d16026439c8b93155a39ea00bc59f002d00c67148334805b27ac06589d0805715ac42e40218d2a00c434c815509e20c544738e57004219d401589b5090200b4475887b14a2176c7428cbf1272035a016c4f1006205540108675005626d472b86951b5a294419f84f10062055472b80210cea00ac24089b50d32239c2ed809510e221ec69b802d01ad008634a8a7502aa00c434c8e5711ce0c5434a84f1152226d4240859105860bac34e8c070b2236b419f89d3145e29441ec8bab0bb613e4318816910da0084444431d81460b620bbc1770c5d00c634a869900621a3c278875b16b226d44e989ed09be1644065886f095602ec43888eb18c61772018c31d02aa00c466a431d82aa1e3c2788695063a1a0c3a5802b13da15042ad40958b22137c44288eb012a1d7a311c8411bf5055634a815486071d5421242c38f7629420aac67b00de1d6c278859b0c460a6c1818683005626d42e881550d322cdc3478a2f14fa08b43bc82c306da0dbc3048d190a4a) (ReplayFast.packedGroup 6 0x2d14664419b8a761a642148203082e1424347819a8257185c65b833d0a821e3c34c842901c22cdc5a58cc9057604ac17782030ed62e6c2db8aab07da0f8c1b58f5f01ce0b6440d83df800227b2037c0190d322ccc361806f0d9a27844f489eb1322176c31c83de8d871b0c66e86cd867a185c00c86990852038459b800110f21b3427285db0db628f466482bb01ad1b6e00c86170d9a038459b833d000221e401786988d9b2c9451a46c380321a640708b3713ca299c524874d09ca2dac5b2800110f22fca30bc02116d61d340108695067a13c400c84df01c22cdc53e861713da3de454146998d2a1a64517467b800221e233ac40909ca320a302c94b08d1162652884e51c7514863a9801888d314842c4857885d71d3c00c42c38d5e2b74356420d841a32fc00c420d8ea60bac3bb412b8a7614346c5812b082d03860708695058504ce099876681c31a3c30284690d2a1d54070820c88d31a5434c84688b8f1aa44f242c38eae1d5417582c30031066e29d85c70336143a249c7570031010624980408c9313947d0851e8b8f14ec2e3448389061442106c0190eaa29ac2e8820c8c2f253452046058ea22dac01081168bab2cdc50e4449889a11244c6451787323a0204ec7a5051e027224dc1ef037e0024609431d98222f22053c0a7063902ae5bb829101560014302448d8e5e19243e54479844e025a23ac47507b910ee015844e886f0a3c2b5434d869a175c2a343618bb201e43ba434d91ae2d3c19487748033006424d8a5a82af07f4456823515d500660ab8a630ea2055c5318a11069a0062036c8d7170e23745e08b8b162a0f64036804705ee39b4605803480db18c446b8b8715b2073c0e88bf711ba2f0458a83d9087610dc23c8403025e2d742ce803509f9006600c8a5d02ae0d8200cc9b514c201b452b801913c6284414586f30c72238c3f38cc30d6a2c2c1168ac50a2d0d363a68a5d136a29840368a570e72237455f88d70ade18e457f86f30f5a2c4474886b516161e3454f8ae7037e100c42d8c1282af00644f18b0100da295c0ab822d11ba2afc191834d0bb212343aa8a5d1d221eb42dfc2610fd912360368a57069a17640ab822d0032278c46b8b4f19de247c0a585470eaa297400b801f07310d366618af085bb13dc43742b181d223ea0a5c3711739013e124883510c222ec1a6805702c6057c0a586c880330ac452d801913f6123452e806d14ae1d545088cab045a297c1588a5b0b7e298c4da8a61009e1cf446e8abf11ae2d3c0368a57123e370c16e414b8a020f640a542b1891a297432f85bf14c6006415889fa8033297c33f8a5f0b7e298c0ab8a5b00da295c11688dd157e235c5a7891f003228446e18b0b05bb0b7436d45bf891a312a051c0a30bf113ce2ea8c610f8e168412288fe896f1b0c1a287c6891b297c34584b7091913164828a9e896f297c34e806d0f0e0d7c18881bd111a0da449787770cfe0252246c3110919126e33f8a5e891b26d45308a63009e1cf446b8eff14b10de617e879316860e94085876686c31d3453142dd969e0b3e22d88aa85632a44148836b009e26d4530806d14ae252439e85d911aa0a8e55181979cc62552071c409014b149473a895880db01b452f409d89d221fa036c06d136a298404e89e30bfa247c3c880a50d721c5c0798a63009e038c2c282b10c5619b40d587b90dba220439d8a5d14b22e4c3e3880314b6235c4868197158e268415184f311c50ac62e687a900d903ce38b87190f221b845958aa70b7e06bc1d5862b04ee067425b801281c7013c05286b9136a318453040a5814a1a5c51240a58d16029453180f314b219fc52d8631136a29843c8806d0de202744f180e30ee20cfc1aa8a1105ba0a2c11489c917fe235c46e8b8b157e0ac459780bf059e250452342dd8d160294531879114b2038c3b8835500da09dc1b082dd05aa06741c240e3813a278c4da8a610b0a16e40718a37164e272216ec06d0d16029453180f314b21e4404e89e303560e2c382877105ba29721b0c68b014a298c0798a590f2201b404e89e3046a1c0c25b8a5d05ba1dc41c582d481e71e4404e89e3136a298417982f713f6272407981b101c608d44b782d485bb26d4530891f0b0a16e45c28a37047a0f6439f88d7170e2c543b48c17025d0b563c882d511c102964da8a6114b201b437885fd009e1cec3ba88dd157e0b7452d870101490b763bb818d0c62140c04f8c210bcd096e1c5862a84b333dc07680e9063108de1448e6280db297c345806d14c617f452c8b59144a08dc052c0a514b908de04e89e300da298c0ab88d700022a420abc04f113d01b60368a5f02da1e4411b825902ae185c39283aa84b308dc52f879100da17743b88b2b035e2d4a11bca5f0f222a9c26886e104b105b63c8816d154e16f426886e10c560e6c396416d8f2202d40ab8b2b0e4a335a0abc4d10f2223843958236816b1e442ee87710cda2caa036c9b514c202744f1806d160e0bcc17b8a6313f6272411a80b514bd038e3c485b90b7e2e142de836101c502d63c48287099a3d1c262816880db02744f189b514c201b453180b514be133406a84d7142102d646d8a5f136a29840368a630e860da404e89e30bfa3d1c35c8c610e76161446b88d5169e2a8c12d87770ef20ddc2e689fb0c560a24571874719d206c4490898080db))) (q (q (ReplayFast.packedGroup 6 0x1ace0cd87950d6617523cac67300191a863508a9e8e1317a4297439d873a066a259c6390812234a1cec68b0f2a14ec04686b90cb61a3c0cd85b911ee1d4417585d5024a0dac0aa88e106be0f8c26883ed05e212bc25f8537021a142c1ce84b318ce2b343848ad08f2b1a5c0cd477b8b0e137c3bd46758d86142433a84be8e2707ac16f46b3953e14ea0f4c6390f5a331c7ac81e909351a9e10c84be8d3f124c2ea46238ea21472174cc1f1a2212cc17446058b16124a2fac28b106917ce748838e8b93174430345c387e62a6c4b5408d811a0cf42c6c68b033515f6311886c811b190c32d808d106900262a3885b0c662b24609800907762b9c5be44ff920a1dda19bc7871d510236321865b0ac60232198c6eb0f2a0e6427f8d5d039e1e72046c5410c86196c0cd808d06620cda2b9c5f50be6004a27fc0cd10e21bac27f864b1ab90cde35f86330ac20cdc34f84d50fee221417585870ae9135626f82ea866f15842aa833705d511a6663895c866f137c2c387f70efa22141b6836f0b1a15d2198c323024a0a2c1f6867f001a0d7c17e85630efa0da40de408d833619fc321865b033632e43a885d505d6158c2a086bf0c6615842aa86b9071e0034046833f06be0fb4145899f0a761df41b4836d06de0cdc57a87f710d222dc6c9897b0d660cc42be43378d7e1af43198555066e22a42e489b2866f21ac2b783370ae615b4302433790d620b419b86a7044611a2046c00d0f0e1dc45d485c1011a022c38987ef0d2e1352046c7870ee22ea414285c30ac6227c04688ad11760c1403748bb860e311c1d348ad925a0eac1d3831b0365227e3c3877117520a142e187510baa158c44f8c150a75227e11a8eea90ef0a1c78f48558a8231b41c748358ea21752302c6b30aea088c2758604901f030c3b547d1840629d23e3c19f08810efe1828287186a0efc1d647c3845222d23d7c29b05ee1c6400089d68f53041c5478b7b1a1d1e86145880e8eb314fc6338c7b002509ce21882730f2517de2f28b4119410b9634e82e485b31ccc16c42d38e620b4a135c5d304d512ae26f84aa8acf159c3ac45b18ace17da232c56708c900662d880188b6b16d400c45f58bea00622f6c5ed003117ae2f580188bd317a400c45af8b5e00622d6c5ad003116ae2d580188b5316a400c446388c600622f9c5f30031115e22b801884fb167c13e42e58c860b923c7c75b10ed078e0f1851c846f0bcc11b43d199220f4210bc81d042d07ee0fd819a8277159c09d4727868a1c9a26cc31116b5093e182824e81cb039426c47838d763e5a187c30f0aa901ce2a580728c3f00945ae40ef80aa03ba156c2ad071d187630e861e8f031e2448c476b805225e23abc02712e11d4e39c851c8e9f0bf46c6474786223b7a3a1caef0aa91cae2e08dae8e4b386425f47199daa175238bcc410a111c067b8833c8dbb30e465c46db96061552174cd0716ea0ba22c1c58300311b5e5a3852081ef1ce420488d511ea371407b86fb0dfa1f0a185cedb18ce07e4174c10706160ba2006c00d1add1b36006899c8d870034784469b801a2652092c00d02491a660068988800700340014695801a3e6a347c00d1b2d00fe006803e82ff00340bf4683801a1eba33dc00d1d05196e0068e7e8c2f003469843e7801a0f9a2c4c00d10a915ee0068c728477003411d4577801a23f22b2c00d1ad5158e0068ace8ac300345364555801a24da2a0c00d150914ee0068a068a3b00345464509801a28c227dc00d0ac512fe0068a5288db00342b04417801a15921f6c00d13dd0f8e00689d4871f003453f4381801a1a6a19ec00d14ed0cae5c3850b079638ca107c1d9041d0c563aa85d4861f00a448b8c0512350b662ba857b030e30ca15dc9f10b16279213ec6c51d5e19bc44a846c815b2f8427280ad1aca210c4348576846314342888539128508360a4857884070f643b741e3950228247d38a7883af00345038a531f5228720cdc00d151105ae0068a8d14aa3c44549851c81c308c41c0827c80c713e427d80c912f10036341800d02d500861af81e30cb5003636b80e10cbe1a54031802103ae00340cd820d14d6080c031802100321e043bc827b86d23132101c6951729066e347869509ca2d8c00c40e180c6008432f819b04061a540eb8b6b001a0a6c34c80e1166e1a3c535827b058e2d8c00c858b126629d4318860717621fdc307829705320aec44a881909ee092c40942bb81c22cdc5a7886b06561d8a13dc0e112be2cda106c69514a1080e34a806300420c543c18b4b14a100362e6869500c600840eb80e1001a34020cdc0630042075c0708b370a2a066c1b4836b0ed638940f38b650d32155432f869500c6008453a8ae51e15066e34a820c80431a3c34a8a7500c632dc0108b6b0e9e006426f869906be0c545d586330d2a33d2095c33f00df24a43b840638d061a5403187531e16018c07085cd0019018e30b8cb7003201bc2e8812b0d3210a403186950e9a1622031c12b16d61a54037801914fa1a640708b3714a2018c33d89ec825714ec0958ebf14fa01bc29d812b1eca3afc2fe869908520c3c10183cb071e09ec24b868f003201bc5b5858b0ba21a640708b3713da274c78d8b47000223ac44a893314ea228410384bf0c6219440e88748825724fc037c61700de04ac51c853b0576066c75f8a6a8577) (ReplayFast.packedGroup 6 0x1844296428185020592141c2830eee0da4344428382ca0bcc54f89db05061d444f8428382ca0bcc39c8a9f13b6235c5a7875b0ec60aec24941ad8d520baa0c3c5b90a9e142c1f988e081b707fc36e816505e60bc4177828701b624244f281ad030e27c20d6c287121227943a8828281b7059417980db13ca06b44f883550507276c1b5825f8ef206e62e882ea835b1b740b282f301b627940c3c59b186d036e36e816505e6241c17887c30f2206c41b486a113e21e9c3b08dad0ec6161423f85a508ce03545cd89db0e721de446b882d194e0ccc6c2877716ee061c12f81b8800b0bc40b282ef0d72163414383f1035a0bcc4f8800513ca02444844005835a059417982f10b1a0fc44f889070aa21c0434b87170d72044c39c88d709762e1c5a7875f0ec2207461185850b421b7412a83cb079e036c3dc86cd1bee09143ab89610772001407e8b8f0f99036e06d851084ab193432a8637048a1d5a0d6c2f10b1a09542b082ef050e059414186cf0f7206b41cb86d685070bc42c683f104aa1584208851d0aa20fb42aa87010d72044c0b286cd12a2229455c88a1113223b41418e29103a33bc3bb837106e61aaa1b3c561097e19fc42a43218baa2494290425588220bc42c683f10a3a05941f6828905de15441438791036208a44848255009a122c36e85f3000618243dc83670d1e0354190859108cd182617882ef0b1a0fb4143869707e224243c8825509161b742f98543097e01340d8851d0a120d4c2ea800110f2182438f862a8c13173479986058cfe0e3a2f9c287121201343c881b10e3e18ba245c1b10a9e0144466441185de0bc42a8858d050e1a5c1e5867b08221e440d889090a9e0954028804d19e601aa208c58d0e3a0bc42c681650d2e15841f8851d0a121ae4245833f0ec223ac477887b113217cc25f86c316de0da416584110a46067c69f45f385e215442c686970cf601341e58d0889170bbc178858d050e0e9c24583690f721b3433f85f287e30a1c595878707e116ce33a838e85e3059445a82f107d916360ff819a805700ac23742a9970e2d3c154428185e61a2c4f64255850209547b345518d1607fc2c643f186c6122a1cbc36906d60e9473b85d482cb186c0b241838b8a036c0c1435186a20d4c2e241658a7607fc29d89d905ee22d41778165050e24244fe8739072e38ac50483f1097717442c5884087e314ec45a82ef02ca0a1c39c88d713b20e5c7158a090002124c4f943978e0214ec3398717116a0bbc0b28287121227f439c88df1132237455f88d7169e2764485858507e2067c5fa86090c1a176425d8397037a28247148cef115619fc50043978a7622d40d68585050e0da41cb85b316562cd42a845b3941231743bb43f18a760bbc0b282870e72235c5a789d9075e1e1c504800113321d544f941658a761c044ec88b5067e281433f8a010c6218144fe816503621a8450485b30a761e440d88b690b9a0fc43158ddf0a86133462d80d51736238a350c791154e0d8c1aa8b2b15aa13447b4838d11960b52302c60514021d343668cc505d51816504833f0a76276439c88d7169e00043b1860513e51a263e181fe8ce714ec34b81fe8c4300744e945c3897e0bdc4e3457d811a066a25ac593028615f427c44b18b0a39cc2d644959d3e12c2213c1e115d90efe01784928757176c79943078a82330c1c7415b92c62592046c3bf011a056c65c83071a2616e432d86890a1216a436a87910a821ae426687070fde0e3c25a8cb30d4d0c1e0ad8cb9011a1ae424a8307071623dc3504307811a12540d581af0f22056c65c86d519a614242a08307183205b4175888109820e3c1cdc5370d4d0c1e046879102b632e436a8cd30cb619cc18385370a5a18946b184cd084d0c1e25f839b0a82023432d8673071e18e43c886b30baa20d4183439b8a821ae4046865b092a1474339838f0c7206bc0ad8cb90daa1e4435985d519a614241cd83ab0c4a3d1c29b86f1097e2cbc454800107da0d741ad85c287570eac04644958daa02343c8862b075713341df415b892a1ae4046879102b61dc43504307825a0fb20adc4950daa02343c8815b0a82161435085ad170a0a141838621016a23640d58881071e18e40d883e306ee17541d583ed03be10aa1d5c4df01961e52183c08d0d422e1414285ad09be056c2c284950f2215041d58c2d075e0ddc11a83ed060e175438383e3071e032c31c879598ca2c722afc5ab0b5e01aa24ac08d10ee1252258c55f0025125634584950daa02343c886b90cb60cf41aa835f154e0b542ea83ed09a206ac0d8838b0c4a0f8c0b6853f01962204284838f09aa0e2224ac4f10daa02343c886b9077e133444287950b1218ac32d838b154e05b47c484b10929221604688778d162b5432d4707811a133438385dd0ce6196a1dfc08d077e056a41ac00d071e196c28e8689000214244548b2e877f08d43c883be8f2b1a242c446d5811a056c35c86d48e6b30d463346d58f221b543c888768dab08d41df46b38d720cdc350c68b0cb509d613f82750e59119e26685eb0c55056e0ad84670c4513161b8852488cf1b540cd445d88ba1df20adc15b0b1a196a1e3c35d09a20fe2178c2f107c50e761e3846682b704942ea839d197214ec2a086b3067a1a3c175836b09be1cd441986bf0d7a155435083390666056c0a284c50669)) (q (ReplayFast.packedGroup 6 0x15d6300863d10fd123630f848d056503f631c80fc876b2a0c50286331e2500562c385d109be235c46a88df01322c5443588891132005427c857509ee38441da8a428c1b18c439e88d7045a1da4471879d0a8d16665718980802b166400a45bd81a60b02139c5bd04e615ca304c40b0f4a15ac11086f510ba304a07ec8d710fe237455f88d505a60a5407e8b38876713dc47a8b1509ba0ea46a78d9d10fe30fc2a387ed05320a5c05188a707662aa408a860a829f22440a745bd8862041c0f38d030a69009e60b85bc804b00a401280271c1a241a2fac743120d17ce5af891a8b83137c31c8ad307b22fac32682990b262e7c44e45bf82b60cd211fc28f0ed608fc328432d817e12c2108c6f30bb60844206840b065a1cfc177899701ce192414b829916750cb646b88d50ade21fc4b3877d06da0dbc19643018f260c043d444498de6137c39f88d711ba2e1c58a856f10fe1da455f870f0b6616fc14787ad0892201c7188ac88b7f16cc24085bd8e1e0cd22d9c4df0b2635a22bfc9e1084a1eea11ec585170a12c427c823d07a6187a2bdca3f147a28d410c8a208aef27844f48425165e27722b6c6331d25156e5008a4d110e285a2a8c5e91db514a60c685be8a2317a42964499943624cc502897f05222b8c448887e81631e942a380b110b612620e0c1c103dd141e5418f2f13da286c31985038516238a257c3d31325122e5c38b1510fe08fc56c40a391ea13746d38d331f5a259c051448189be348207ac5e501ea37c2149c73105120a4c78c898a88ff3ddc7bf446d818203a408f4437851a10da232c02f14910d0614587d51296202c1a083b8889b286c7ce8a828897073c74744478a2e182a1fcc07b195d0cee3a6833a87cb27ac4ee89e1043227a21cac6570ab50d9e266866086773294376432d85320cb4564844d0896264a179ca7514362a0c4e98a0514a20a4431984ae85e31eec3ba85d114910b5624480e4859b2d1c65f8a4885932a84035428591ee2cac06f8e0480bf0b9c75a810b0026017c141caa10106141c2948b6c83eb13ec550819983ea066213fccc30aed09c60068503071d03460d8854f00a1029e05380d0805b274401682f7103d09be0458abc849b32e410ecbeb0a1105961c7869d0afa1a5c28481650b0a16b42dc8cb909be2fac17941658f0a306410e824d16561b841b181af0bea0fb43a88125185a36d417e827f0cda25dc6338164849b23a419b83ed0516175210ec68b049a087426a8cb8843b142419e821d0de61a742be863905d60e6c1f2850b097e0f2c41e83ff0a5a1cd4086424d8a120cf4379869d0afa18e409486e7097e0f2c725867a843b1e1431c848102aa32e40d887850dc213442de8dfd05aa23a448883370a8617341f685090baa3d7425f41ed83da15840cd82eb0ba21d3433f80950ee907b62e0878903620a0a0bbc0bb0ac20cf42a0827118450596035857f057e11b40bb4147835e0e5465e41438b56157c1ae82850da204e41d740db8d621abc37b844e80ef086c34b803c80733a74041400581b6001403b858d06ce00e4290407781b6163417782f1155a06c401c82290d4214741f6803b1cee175400088a910f2214c34b85090bfa001425f811302ca19fc345838f0e0210245d08631020a0b3457f80a50bca148a01dc7910b563bd423380d48073163406d82f105de00e428e8697007606c41b88aac8077036c002858d007200ec0b283ed051216cc33f858c808730542ea403b8a3a1d34345868e807300140b280db05e2044c01d85d500ee12fc021887b007101de2c682f105de2ab419d8228808712fc2ed85610b1632ac021403b81b6001425f888702c9001601d858d050e059406d800505e20bbc126874d0a3a19fc1c782c9155a08a419f868b0e020fe47a384d1099a39dc29085090c620fb42ea800111522bfc40d83690a2a0a242aa8113028e08744178831106622843fb886911e230ac26f8cb9028601dc37e81ec828713ac28a8113028605140bd85e1002609bc35b84471b6e15e42c28d08828b0c6429882df0fbe03e20a1c145028615b42a387650d8e0e6210ec3ed0baa00044548aff103615542bd8c09028a08740f686b70dfa119429883b10fbe0c6407c82de828f13b40a38f2487f31c142f8871b07f10b2606d824d05920592208c00106290e5e40e8a9518550b261648560849b163433f80db02ca00341268a9f0ba90dc6350822886431e1c1c58f69070a1dc4621838c849b036c31180db001a0e3c2c6808d0d9a0fb40b2824d05e71a2c19e424d8c720aa4454824c8077163406d82f102ca0bbc01d86850ac20b2400686a9153e1a7a164c75506410a0e2a78ef10a1507fe66381ed0c7615aa0f6ccc70cca198c0f6824a81b707fc33f81ff02ca0bcc4f480db0d9a109439c88dd157e09361268f3a8493131c45e85250b36308c124804f0d92370c140c6871821036e0b282f301b60cfc17782f1050e24244f281130e9a1ce44f884bb0a410936164877681b70a04380828301b60594179890705e207fc33f89e9084a1bec3a689f1066627940d8854f0f861e4412683690ef232fc2e685a90c510cce39c88d711ba2d3c55f87610ec632ac36385a11155093606d82f10e4a14f4141816505e607fc33f84250d2e0a1c14086f1000a0bbc0d88f4712120144460806b049a1adc6db85571a12) (q (ReplayFast.packedGroup 6 0x2c544c5859309f10c7e26f8b110f5a100c0f3855304360cd40e6859319190a5626f830502ca2e4c39f88d711ba23545c38abf086a0a545388a7313ce1eb463281e71cce285214ac1650e7e237455f88d7170e137c34b8287005a0a5411ec73f11ae2c5424088d509be1da4632823d08920cdc50b402d93d600b4516403389be2e4c43f87f510a622a446b889d10da1cfc21a8205006627345ff89e6806700cc14ac9dd13d22b643d681cd03ce01da019c4810e1e16cc17b8399138600cc4314205852a27aa013c2ed00121a5c3a6816517260bac002873f11ae23545c38b15154610d419684df063e21fc35c868d040a009a196c005022e28fc49e89f7147a27145068b9b1a1a0b5c5cb8258863f2c5426f887f0d1a2e6c19b8585096213e41ec868082cb05942a042f383560dfc1d642ed8cfe0022161c00517360b5416882ed0b8e0b0c35489fc85871aa44918a1313960dac39f88d7170e2e2c416856f10fe1c3c6058b970efa0b0c2b886bd0e6e0ce2176c63305a1010e3a8853b0ac6010a16aca6513fe249450a42d18d5229a2016c3d900590026004819a8043299451d80211399097e5338a3d139e00862c38bde80130bac0108a6b001217443ba874d1361037e11a8494816f14c43ea85e68013037c53a825f00120d7c215874d019e07345418a410c661e5c05b400981be097c53a802114d60b1c3a682d1001229ac18f81610a0e1a1402242d194d60b1c5a48008814708ac051878c84bf037c12f842b1d12008453582c703b21d34168800980121ce212fc02114d6274c4f68bff01be0b1c3a6825f00132a0c46e8abf11ae15bc53a8f7714fa37641978f451e1608b4130818d001206fc573425f8042097c53542d199523ae413c81fd06d210f420f87ce852b0bdc4e84267938a0bdc4ef425f81be314412f4263817e1d1a0a2c2910c621ad4471829509c205120e5cf05129106e60e78c0e81fb099c3f640df80421d4418b81b914d500fe50a8a0d17ee282a013c9f713fe27644df89f501963752010c02701be00840e580fd0e9a0bac3a8803f1435061e479810b0e96004a01fcc35060a3ddc3c4893314822a0c53e89ed007e137c31c87d310861f8c5918867048629445ea818713a6032c1ac87a109620bca121c5db1d0a24e43be41cb804e1d3406f82eb0ea2008452084df01fa00145cd8611165903f61af813681bf19e4013c74d14ea009c06f80210f122904541863301fa27b40c384d504c5061e17b89d303623bbc5ea40fd85d63a2421582fd09be02fc0e6803f0fea2274436864f09621ae44744027804e2e4c0108a4114ea28145418187000a27b414484d501f9061e502802114820d7c175875109be286c1da88d70e7e0c4417a8bab13a602de00e8a2e804f037c0108933148229d45028a83016e00144f6828901fa137c27085e9153a28bc39f83d911ae2e1c58a8b8b0ed2305c3878799025e187c013816703f503f61218a74816f18cc0108a4106be0bac26f875114360a443fa886d016e0c4415f832d11d1037e3a680fd01be0084175811b0ea22e4c4998a7514a229f45418211143503f6010818701be008417580fd140a039417a862081fb1cfc46b8b87086a235447a88dd157e3ddc5208a051e5e294453e8f7f150600744e98b3101f9037e3a681cb01be00841688a7484c7098c54142d18ea2290479789ed15061134319889d10da1a1451783d91289072e53a81cb00423cbc67a826384860c1401f42538d72192c28287708237137c08d42438c661c520e5c74d0395081639882890c9a34a44ef41cb8042037c0c3c0050e7e235c4f68a7515062814797856c81bf1a143a6835f0042037c17e8a4114ea2a0c7978d3c81bf1d341af802101be16b43a88a4114ea2a0c79781cb145e18cc1898baa81bf02dc47440218f1216e401082d101be14dc3ed85c50dca2ee206fc02105a20bac3a6867901c9008601087890b72061c4a08537032a081406f824304c630d400942438a6e142c3ed82d50c4a18bc2f781b1159a10b206fc537128216e4474842b01be01047db42058a6e06544a085b90e9a00dc11a8013040a3d0c76c82430e56106c4708ca51bf1090e01b82350a6e065400982051db23d0c4a087890fb637e417641878e9a061c5c9802105d61d444998a751506286c5288a7d09ca08420c3c18700420bac3a6875114ea2a0c50d8a5113da18cc14585db0c92039c766418780420bac3a687890b7223a4215825304862a64072ca8314a228bc10c8a7c804316e43c480210a6e142c07282d107e61f6c37288e081cb00840c387890b721d445cd80050a6e142c1e58941017e29d40728a7d0e7e235c5c38b8b1c6607ec179c6b919f903962dc85370a161e2417981b10c5e3bc421f80e485e727b43c485b90ea22e6c00285370a16250405f82f30be2349420d833b0e7e1dc446b833f15610bce01b85370c2626ea0c3c5b9004214dc4748041010d008617587890ea200840c382eb0e9a1d445c982f3000a2e6c39f88d70a9a21fa179c74d05d61d441af8f21039728140e582f2830f0bac3c487510c76008601080051736061c5028a1b14a2274c1b58640830f061c2a783948c770bac3a8874d0c76001453a8a83143629444f686330c7b13946328ae08c771e2454c42f3940a286c1b582f28c473ac4357461b87621a62308c7e114f9) (ReplayFast.packedGroup 6 0x3b639c88d7169e38a45c38bbf07b60cd43cc88e3051e1dac4be8e8e81af002433f89f1120e1a5c39c813511ae035c07641658f2206c40b48629067e09b2076c00913d227747b089f10e72237455f8aff11aa2a8c46b8b1513ce0f645638797048e04d448389bd02ca00144ec816d0e6603b445585a5019234e20b6c73911ae2e1c101887f118e0a4a0b2c9dd07b22b1c35c8155839a014e3c88287060a0bcc03b870503f2014c7a34127824e1ce209ac00913ce27a44f8873911ba2afc04f88d7121a2d3c7b08907017610944cc81310ec21ddc3ba87e70b4a09143d1412b8e7a235447a83a9112d035e08980d6824f001c46b411b8eaa285206bc0070a4102562f48a9c811b235c4ba80010aba28fa019c4ab092500b62498a14804f03c474240218bae1bdc3ba400980121a2c3a8802d001200cc34b808d007a035c00280210e9a009c5cd8095123627e45278a0f1a76271c1b5873f11ae235443f8aa3100a33dc07680af05d634345cb83190cfe293206bc78706be2234096891d0b0206ac595838d1259025617585db09ca1d3400480330d2e00b40468b9b0cfe2e4c7d080d6811b1e1c04640338ea20bac0168021006629244fc8925141d00ce004802d0066001401382eb05aa2e6c3a685db012a18cc64940959406252450c4043839627fa019c78706be2234096891d0ea206445958697064100b60138009050e0084182804302561d3433f8b93024e17f434b82eb023615ec0168a71149a285c51585db11720f9409a828b012a00ca016c043004e1d34004867f00421a5c175857b02362e4c18281551e2e025437980ff117200b20aac043004e1d34004867f0042049c34b82eb0af6046c5c9812b060a055448d8a4b149e283c51185c10d72059445c89e082cb319411e8389113a35120aac043004e1d34004867f00421a5c175857b02362e4c09582c5145a282c5148913042104d62bd85fd050e0f94145845d0065049e004867f0086009c01082eb0236049c5388a67147a161c10186971455049e004802700861d34175867f024e1ba478b88271cdd049e010874d00120bac16881270d520864524406d80da1e743d9412b860a0d541bb81bc824f1a5c3548a2680870c140138009050e00843a6875105d619fc5c980430d2e16e40aa8c1902560f940938a4d142e273c14582f7192504ae1af8284824f06645c983e503ca01dc0f381271f221bcc6ba82050c79049e33488af157e219c46e873f0486170a021c0090e9a19fc5c982eb060a1d4401380210086049c4f48a4d142e3c3c2728c650eea235404a82ac824f049c5248f910d51049e5c984e50f7635d42818424811b06c41b88168804f009c65c8009067a181401084bf00121d342a0808d0de604465de806f8d2e1422013c0090e9a1a3c3a8806f024a181432f802680df00243a885d50e9a1a3c182867f02ca010c1f6828b004d010e143878706be3c8404386e100dd009e004874d071e059401082eb0d2e19d2010c009004e1a2c01040278f0e0d7c188812d111a1d4448e819116560afc3b882bd03be2e143b38133003a0c04190402180120bb4013802100860a1c1f8853d06361a5c09387a90a7a049c08882eb0ea21e1c7b485b1064214b41d78acd0eda3422093c787074e0eb4553876d1a121a9424481270e5a381c5e940438086002417587510e9a009c1768135186a0c1414387870256174435487790de20da41d383ad05ce2a9c1b18193030d04ae143878714ca27945338a69139620dc5ff82f711ae23745c38b8b157e1eb40f38077039a2b5c15786b9025504d602182eb0ea21d3401382ed026a17443548b470472330c7ca8d74826b001439f88d515462e6c37489cb13fa03b41614043801200843a88787004e0a1c02183f10a7a0c6c0f68697154e0ebc0de81a90f520c82021c009004e00843c3874d05da003402183050ac60a1c4cb810b026a01bc1d781bd12521b8c595816f05c608c46ab8076826b0d8c0d98c4707590086010874d004e0bb404a8135035a28e209ac0270012008434b81bf05da1d3404a81351cc20bac354816c826b025417586a9026906fe3a680090d2e009c04685410ac232e419e85090cf625444528b23156a0baa0b6c16d14c9005600a873882db137c4f28a67144e20dc50986310712350c3e982ab0f5504d653289e514ce27f43188134821b27fc079cf17153d0086004869700420baa05acb930aaa0cf41f68509197219ec046854107c60e3c00689511136032c617889d114a138c270840715b62b2c59187ad0d5e1ab469c81bf08e210ea010c74d004e0bb400480b50ea2008451c8e6f0d5102d65c9833d07da142465c808d0a8a0f8a010c02113ca209c4f3402189be097c01088271426289c5608388804f0bb400487870d2e02d401385b90a6e250460c850b01e61cd45d984c081e704341378acc816b06c41f8831b0a861e046fe88e0804f0bac0138735060a0bb400486970e9a05945c9803d050e1e1c05a89df022e28ec51f8a3d04ce283439f828b11ae23745c38b8b157e2c443d683ff03ce14b410d861d039a19441298ad6816b1e1c143830505e6059434b85fd006630d4079801302da13342ee825b016903ce182875109be1a5c0b28b93007a0a1c37880f3052a081438c828b05320a5c4f3890713ba27a41ec85c10d7a1afc18f88a9170e))))) (q (q (q (ReplayFast.packedGroup 6 0x5d44d640c5800629d40198003018a16340b0873911ae01b40008a1a818b00cc001808d809201b60048a8a80bb00240018a8a806727b4001c00900660014163806d0a3a32e400185610b360fb419e85550cfe0e3c31886970a1219ec04d81b3129e017436386c509c6138404683e305f6398441285d504760cc4475408d801218c4116851d0b36032c69c886d10e62c5456d8ab9112a027c56c8819039e1a6203ec40f0cd5017600486310a3a15842cd86c3097e13746aa8e3d0ef213dc18687ec80670024001806d0ac232e434b85090a3a166c1f6833d0aaa19fc1c7809b01d61454019853b05122b7c27184e100ba01f2019c0090a3a158404d86c70c623cc42cd8555006605e456f80c5066a0f8c3cc8e61039e09a42ea4033806602341f1407d801214742b0859b05122acc1a4834302f20cf431885551e62052c03e81a9066a1a740e788f903d6201c0e28814818b002428e85610b36032c3bd8ab306861a7a046c009060a18c428e859b0e660a2c146828f011a175444a88a906ee350440c809f0c3623ca03ec0090a3a15842cd833d0afa150434781770f062dcc27187c080db00240c9800900060314002806d14f2279c17b89cd0e72235c00081871cc22852036c003018a001434b807d00da19fc01ac2f700621ce45df88d711ba2e1c58a8001178210d4066859b02ca191401a8a0b1cc2270a066c9cb1cc2284a036c0c500061a5c002807d0cfe0024540863114660bdc4eb8a6f094e24ec39c88d7170e00c46d58e61039e0a7c50f806d129d01f600489f1120e27944ee859b07b21ce446b88dd11be026458a8b4f00fa2afc44c85010ec61b1c0d640c58012000c0628a791e06299406689e6818b00240018697037a1cf446b88dd170e2c545c58bc1157e19fc06283d9004a01245408a6f0c62027c2458733006a18342ce809880931cf446b8b1517162d3c7148049170e009409a40498e6201220dec00913e2241c4f289dd0b361cf415b83d911ae237446f80990d8e2ff458a8abf113214040d6cd4102c622ac33f89e88327277c5228117165228320c3c0091496299441c8a7882cb166c150829d17320942066cd790e7a28545c688d6818b1cf446b8b15169e2e2c0628e29019a2bcc0248135830e1cf2066c73d11ae1cc4399808c818b002439e88df1132237455f88d717162e1c49d8a8114de18c43b4809f018a183443f8e450bb2060404c87991b1e167419a40c5801229bc116873305160a240628a1f14121454730813513ad012639786370c6a012424640c580121cf446b8b150be60a24399873111be226446a808d1e2229bc52a877904560eca05ac791032500ce14582890baa398429d400380660cf433f838f0c6232e41f686970a1219ec0d68003000a253c26e84df097e17a476d85210169000e004838f0c6214742aa85fd018a138c2708003019a073c2b5816503a206a42d183b882cb0d2c2d28816819b2c4c56c4003801217f42aa851d018a137c26e84bf0bd2138427180cb09ea0f8c0018d0f0a76266c02ec0cb019a1b1c36283990c3e1f743b481eb1036017416b818901f10316318848b15be05943fa86e71bc6214c45485a3113a1b1c0628aff15b2073c08241ad8c6232e40d681b38e660a7c1508b1e835b18c465c8733091622a457f8853051214ec14585d5035a1dfc58f86b90afa07341bb822900a506b6004828f051a1ccc3188cb90a3a15542fe80cd054e0a946468d2d0b4623ac71481048353138c3cc876b066a140458d83da82f30d2c2d280cd156505961a585a5019a2c5a075c009097e13741c786310a3a15546aa808d10f222a41d4809f0a4a03ac30b87f511d622747148ba707b60cd2075c55505120a34075412f96221eb474882610f4902365c38b15169e1da443f8e29174e08fa019c033147600242fe891713be0234522410580b20cd4432855309860f3c201843281df389c04f8b4f1c522434000886b0bb6245465f833511561ff42a983bb18190236046873881db139c2748059066a21242a983dd089503ae14780d78f4a204a01dc591061e049a019c0090cfe035c076892714f21a5c01d8033139a049c2a185e91a1e00140b24033801229e439c88d70002285458a80cb006500ee5148a71149600244938a7909ba355439c88d711ba2afc204890101d6273446a88f50756000450a8791036208a40b4803b1ced03ae39c88d7162a13745b388d511ea0ff420488dd157e2e2c5a78bbf05ee39b407583cd0aa603bc19a8179020903b62fe867f01ae1a5c0d4812f0e7218c401888d711ba2e1c5e0843501da2d3c5d38b15170e1da4713800505ee00d418589c2825f24ac51583d90e7204bc46b872f0c6e18d45c38b15169e3eb41938e290c3d06a600485fd127628cc2538a810c6204ba0c9c1b112a62f52097c7390f2e235c46e81cf03a22e1c58a848b17821ccc01a879900ae1ec4430812f1c8e059c4d180468063064c01886310e722efc46b88dd170e2c545e0843501da389c26e8035144500c6526892b145613741ec8739177e080c7d688d70b4603145a7848b128e00c20c9c00905c228cc2538a810c62122c46b875283231bc47a3418791ae1da4076416f8a7e134c74d862f0c32319a09ac00905ee1cfc46e8abf11ae1da458a8631019624ec38a84fd051e0f4c2fc8801109a07cc5d081050381) (ReplayFast.packedGroup 6 0x23545bc8b4f1902207471484f7013a1ccc39e88d717162de46408b4f1c52207419a8969039e0abc272872f07de230c27b88df11322e1c07681351bee0d843ae84bc813b23d41d481508047002402b8025000627c454080bd01c203bc24980090e76235c5c38b8b0e66391446e8abf013e18c461088df11322dfc5378cc50ba22d1c04e81811956062450483051cc2399c4eb81e70246081c6c7860b17ba10bc01140ef80122a0439d88d7170e2e2c07087331c8a237455f88d5013e18c46108aa3105a29bc50f8b0b087201ec3f5880d01de28245c4880519ee3a445a381eb08f103be0048a810e7618c446e8abf1842027c5378b0b00f6203421c88d7170e2e2c07087331c8a145446f8b7f0ade20b427882c701d61a7404e8d611026089c1ff83bd183e13bc4eb80a9016602bc70b811f06720cfc0cf836908810276275809c81d700245408c210a622bdc263885f150e3794662849b0f5903860048a810e76235c3188c9710fe287c1448a09060a399c0f38ef30eaa379205ec0090e76237455f88d5013e23d446b8a6f14aa31b454380bd09ca148205ec63110fe389c1478009127629540b583a90f49015e012800300ae02f44f684f10bfa1cec46b8b87086a03464ba800101d502f60aa818700ae0094001873b11ae2e1c21a85210c621cec46b8b87169e057c46a88dd157e308446f8b7f11ea2a8c0d480bd122a03bc455817b030217845db87050ef20da40c480d10eaa14dc1148791138227cc08f830502e202fc47983c30a1d03461438791141e27e418280e1034e0eb205ec1a90e76235431888dd157e308446f8b7f11ea1a5c46b89dd13b600bc06889e1137a064c05e81ad1155057e3638761048a193a05ec5370b2e2ff419f816302be02f46be811e835b0a1c3c8817b0bc21c143bc888306e603844ec41a98e76237455f88d7032e0d1c4db4197969e116c3188c21121a22ac3a4800e82ab061c39e88d70a42015c01289e9030e000c0008a1701a2273c5a789151c522e2c495869d0bfa1cec46a88df0d2e2dfc5158031149a14dc0c98155032e1d7c2ca8423066a1fc44a38bdb1f7611b40e680531401065e3628647066a3eec4a341558002285c5c3892b185605541dc41938a6e1ee42dd81af06a602f4391415581a22e1c495815510fe06e43ea415592560a2421b8a0102aa3a320c6c5e900b6377c66983670c4903463c880d0818b14dc61a80c481a305a40688e76830f015c05d8003031a14dc0c38c610e76161419588d6831b015c05d8025172617f400184f1030e318439d88d711ba23545c38b4f157e23d421a8ad71e321d8412289a1184215fc0778975149d061e02b8025000613c449589e914f61cf446b85fd12e905e60018697050e0c141b2817100ee155c0e6808f1e7a2b5a0b8c5370a5a319c30c8eee813b00245c58b870c6224ec2638531117a10dc43f8e450faa073c22f8ad680b714dc2884057801200944f88003001217f454086310e76237455f809f013a016c54580090d2e28cc29080090d3a2a04318873b11aa237455f8c21013e2a8c46b8b8b170e015c56b86511d1a11f40bc8bb70bc205c45048779042a082c1b78e67143d05e6004893b098e14c445e8437030d015e004869d10d62e1c5408631127607340e78171087214c40bc87eb0faa015c1eb8f1910fe325c16c84730c9905c600482870f222edc2f08a090ef20c2c182805306d21b3c0b84179801207440e78b87150218c449d84c70a6222f43ea86cb10fe1e6c21b405b801217f454086310e76237455f809f013a2a2c0048a550d3a2a04318873b11aa237455f8c21013e2f0446b8b8b170e17f434b8ba30cb228cc63585f7098e14c405288bd15ee05e457381c1039e016c328847d030f3914365417991ea2a8c4b98773102102760048a810e76237455f88d71276379454381c30eea1ddc1ff85cd031a1efc42d809d14aa26e4296409d984214c457b856f0f7607a404e40ef8c62139443f828f01dd03f607e8cbe82ef173466941758e660a641d487a5098e151c670885f0bf2114c1e040c598ce14b201acaa306d61a8c3bc402d91ae00040164025804a00d433f80c502cb1cec46b8001094504d639e88d7169e1d843af81671c52235447a8aa317162e1c4d083350772174c6d38437026a193c3c582b2826b30f45b78265039e25a427983a90f91040e3128ddf0c52108426881af07ee37e42894025804a19fc53a40258e7a031401a88d7169e38a448a88df113223545518001004a19fc4998a1b14d605842c585d1103a281427b8399176e35042a340258bfa235c0008b8b170e000c278802512ea19fc075cbb51435033632f8a51019723d427285db0f762a5c1d484f707f10316004867f151502f63c88f1d18cd023616e8b4680d7148405d405d86d62b8c0cb404b8ba2320201ac67f13d900ce0b3864f1e3209143a0403191ea139465f87bb0752101413283f88007000c0cd80031482000c53a8003009600c44f6805d0066001417b8a6b13a600d439c826b017a2942025c003018a2902024c1611652286a019c04913d900c60018a41000629d402580c50066000c018808d0b1a0bdc18589d28097000c019804b011a29d2025c0030066001417b89d30ab206c405e810308f6012c3e28a5101ce02fc26e86830f960ffc1e584450992133c009824f00d6)) (q (ReplayFast.packedGroup 6 0x7a447588e50dd61fdc4158d6110262b9c12587ad018202cc15a81d104b9070e08185390a5a30d42b94103882a106411a893480cb1a2c0818065120e048c4f281c30ba22f0c30340658206015c001806505ee272c4e785d103e2330c29941f1838a2f1a081c057000a0b1c0f8890713ce048c7b089e513d21ce446b88dd170e2d3c55f815f045a07cc04a810283e72d3c6e18b0b179d07c6001806500ae0bdc4e6811f139e18c439c88d700d60aa2032c057000a0bbc032401f803e24540f981f0842b2c545e28d36841b06ac3c884d3041908462c888b30e7a32fc6aa88d70e4e2d32106c5f10a7e18b2105c11501da03bc103c8a3005d081650b8a0f0dde282a101ca9f15c633a44c041ff822a03bc0768181093a05520fcc79108ce08d41d641f3846e2edc4828dff0a4907c636083350b2a1d7a0f7ca0d01b609ac50741e58e923a420f1c75503c9005e46b8b4f19de005a0e5c5211431005e00f801703c60cd2046c5d10b1602320bbc115030e330c0aa40578d16015a081c52113d503162908154812b3a4466185290f5901fe06283770396107449a40598006025402c40578046040c25f807f0336008c02b87bb0cfe003202bc0570f22000c278802307da15542fe833d026a15044ba88a90b5219fc2a0838f04e2330c0bb85088207008c03f819b0006008c02b833d0cfe04f204ac791000614dc2d485e9012a14440818708827b13c41f685550bfa04d42a08975115214dc1c78b21162101fe011819b03e2008c1f68521067a0c5434e81350aaa1814318828b00020d0c09e88a900fe23ac4728c21013e07440e788a10fee20ac0f78f1903e507c6011819b0cfe008c09a833d0a421b14363869d07da0e3c31881f10eaa0fb409a85550baa08ec145826911d623940e787f7105607ce275834083e30cf41c781350d8a1b1c2aa8597017a0c5431880011152308404f8749001e151a0f7c28b16e61f542e587e883db1d542a041e99c522074677839883cb31b42a040578046015c0cd41e399560ca43ba87770bae13120e5cb81186a336202bc02300060cf402b8604801300242b341c580121eba0e1c0090575070600481e28277002409d41bf801226e20dec0090cb106e600481c28367002417241ad801212aa0d3c009094d064e00482e0831b00246d541898012196a0c3c0091e21061600483fa830300246f2417f80121d4a0bdc0091f3d05ae0048f4e82c700245c44159801224ea0aac009150d05460048a08826b002428e4123801227c208fc00913ad046e0048a44822b002454040f9801229ba077c009146503b60048a5481c3002453c40db8012287a02bc0090ac20fb428e865f00ae15f42a0800d0d521a7c318800106862a7c454807f18421eb404f8b0b039e2b9a02bc56109e21a743aa80090c620fb428e85550baa0a2c00083431152308404f8b0b0a6201ec2a387d7101a015c06d876102fe01fc47588e51bea1fdc4158c8b02b2396206dc34305161b1c05e8cef0b4223945598bad105605641ab4057801214741f685d50686155402b80bd0ec205fc03f88eb0182074445083d0817b1b1c33e405786860a2c2d080c7156500b60048a7919962992011c009005a008c53c802500ae3c5c5c98a7301761cec3ba8c6111ae15a43a240578012008c53c89e70e76015c46b409d863207fc3b982d680f305dc3ba40598b521e4429b818c80af000408d402d8012008c53c873b005a279a011c025004629f40048057004600944f68a8b0e76237455f88d7170e10d45a78a6b000238a46778a1b179e17644474023804601e402c809c815f1b142cf8c6080b31cec46b80010c622e1c5a7815f004a10d446f889911ba2afc4358057000613c44868c21013e02bc6778bcf0772016421185d9030232ac57b884f10be1de466183690312061405e851501b603840768d610eaa07bc05d8bdd1c660ef469f840e81db13ac2c584510af1038650c89f3060a23cc1d884510a42162c2bc40db8006015c39d802511ae2e1c21a8631169e057c48688dd157e308404f80af19de2f3c2ec818119560ee457b88df113221fc21b81c117ba100c22340bd99861de446f889910de182c2c585171942148452740af8e76235c00084f112ea149c50940938c62308448689e5170e2d3c0af809313c232045e780a980b206042fb8e52813b015c4f28079004a1cec46b8b87086a2d3c011809d1b8616845c189da813b2794318873b11ae2e1c5a7815f11ba2afc5e785d916161dd418189da80f3008c596800309e2009402b89e9013a299c05e892b169e20747148cef066a1f941cc88bf0846000450b886b1716145439d88d511be2a8c5bf8079015e08dc500830506ee398447989cf17020ec407384ef0152385c08f833f0f8d02be5a78e2912562074677842310d600041cc88bf066a1f9403c8d6110b2201c2b78b870e5e089405783610d76256c6fb80db0f361be2057cb4f1c5224ac40e8cef084621ac0008399117e0cd43f280791ac22e1c40081f10e76237c44c88d5154620ec3ee87330e5e0d344aa898f06ea0b6c05780f909de0edc6a08b910c9a04543ae844280f3174435485fb09da162c27b86ff093e01e410640bd804a015c4f48a6712561cec46b88d5169e000440e8cef1c52285c1cc88bf092617442fd858b06c2222204ec92b14ce3c3c526873d11ae) (q (ReplayFast.packedGroup 6 0x2afc04f804881273bcc3bb81e706d22f8a024c0db0e762c2c46e8abf11ae15bc16380eb00020116290827b168d00e60018a650063162c2e4400580021cec46b8b87086a237455f8b4f05fe0b1c0128093000a0cfc15f8039006202ec5c98027005900c6000808707d2118411a8c4c804b00940008b87086a2d3c17f808708d6148405d8b93004e1d845388a73068e0d1461081e4804f00045a78b871dfe29ec534815f03e5009600082ff142a3bfc0e540058e762ff446b88dd0b16165c55f8a671246065c532400385360006018819b006201b401889ed0006001401880490001003e1b7800e803f29444e980271409000e01889ed0006000432f80311266294439e84d711ae235450d8b4f154605845028025003e032a012c03102c9008e738812a8007008c17780050002009433c8003006e037a012c03100da00c44f68023006201140128a6a808b0bdc01889d2804b1ce40008023000a1a14012804480b327e413589f6808b044c0188bf1016500960188001004600140b08b490e321ce41ef88d68047000433c8024800300c4000806c802f14fc0818510800300c44f68a7d0046001417b89d3002e1a44517873911ae235400088f5143639841df8a50802f00c44f68933002e17f4001873914ea13c406888d6804700c449989ed0e7a235c0008a1b00b200c402289d30e7a235447a88dd157e27b446b8001004629f404e8a511aaa029401380fd0dfa1eea052c031143629f400b85a90e5233e45888bb4813b00c402289d313da1cf446b80011436237c5bf88d51546237455f886b17162d3c011893314fa005c2fe807f140a1a44144814b176e28bc67381190926384430084390a62151c3f587f1073205f42ca846d18c202740a484730af1011601889ed0e7a235c0008a1b1266011402cc117042a124a022c113006227b439e88d70002286c46a8aa311ba2afc5e08b8b004629f400b85fd0d2228bc0228a0516e2052c5db805914a2355467c80a480b300c44f68a05176e052c2a784f1063606c408984931c22060c1a8807b08723cac3ff87d906d2029a022ca1b058e39840228a510bc602545da404d8bca345200bc03100da00c44f6803114d6016407b8031009a016445a873d0bea281400b8bb482330d243b082470745016601889ed006201347a582c7009a00c453589d317fe135c02c40b3806206147868840809b00c4036803113da00c4535804d006203dc0598113023a046408b8005004613c4018873d11ae2d3c67788df113223745e085f50c86044c53e8a2f140a08b41448cab029614c429286870f6a211c0238123063a1aac1f083490bfe2ff2053c031140a0a2400280230c86029c16b81fb175e07ac1a481d482471cf45bc811310821ef42c28349130e1a9208ec0050d22008a08cc0050b362ff41a4873d11be22646a0809911ae2d3c6118cef0bea008c321803114fa281400b814b0502261207bc031023203dc0364119806227b207bc031000a135c50d404d806201344f640b39776015a049c08d1425013601882c714d61ce446b804d0002016604684a280af3c343ba404d80da00c633f868b00620fb402b804d00b212fc1c78135067a1a5c28480930a8209c410c88a90926000438c4093897e0fb409a841110f200bc29040318d1600c4026879100b2024c4f089bd13d2000c4f38f610e7223745e08abf013e3d6405985cd0bb616a466985210aed02ce2fe80570d2e277420485f702323282026c04d0061024e018868b00ae0bdc0268003139a13c45e382f71206047c2fe81c512ea14ca026c791050e015c002822902d206c411a84cd0d16000c2a784ad0c5e01347a3403180b200c42b084bf0d8602cc1f1868b07da015c1c78555026a0014001833d0126102461e8bb10dfa031c5a7800103d217542a384930342173a063c8791152148c5d0877901ce079c57c4093867a13c42aa8135012618c4145800106863bec44a877917621e3410b884511d611d445086eb0fee13a42fc81cf0ca60ad406380bc81671a2c089805900621b0c25f8561071e0fb42aa8135067a1a5c2848409045a30f437e80b300ae001416382fa8167208c412852503d223ac43d8b410a45024e0f185d48063016401889e901261a2c4f340938246241c39c88d711ba237c5bc8abf1132024a018c68b00ae016400286970e72237455f88d705ee0b1c03280311e4602ec5c982a880cb061c076811500ca03ba018c69d0e72235446b80010166285c5268a2b0062124a059c73911aa23d4163808f092602342328a26811f283c7ba8a0b00cb17dc07b405980ca0164345838f067a0fb40018135027a015c1778005016a000c03f8719000222a434b803d011d016603280b313d21a2c091890700ae0bbc00280b5000601644f3807f0e321ce446b88dd169e2afc060c19700230d1c00840b38d16015c032800505de02d4001807f03e1023e3c8828705e61c140b883ff0aae2e840f3817904362ae404788ed15f61ada032c68b00ca15841c7813500ae00141778003067a18c417480b30ba21a5c284822d072e0304733827f03d903062e881350b160f8c1f685550e3208ec5a3828b068635cc475836d06de068c08e86eb0a4a0cd40e882b481670fb402b83e309e215842aa81350a2a001416381c30a121a7c318822d051600041a188a9013e2c2c2a384391012) (ReplayFast.packedGroup 6 0x5403d8001149a0bf439d88d711aa3bfc065407b80020bf439d88d71dfe148453d40158e76235c5c38435002a1cec46b8b4f170e18c40af88dd157e07cc486810c8047292451c851b0045005600082fd058e001450d8a17121e283c318873b11ae237446a88df16f22e1c58a8b4f121a3bfc55f88f51132057c50c809f1eb2005403d8f350046283203dc001058e1c844e080fd0a410056507890f14263dd45b78c8101521fb2002c093002a001428a811501b6038403d811b02a218c42fe82910e76235c46a887f09be02ba049c0150a2a02942fe809314e2285449389ff0e7a235c46a8aa301be02be1b582911546080a049c0a50bfa00540028515015e24ac50b8a3d0e7a235c46a8b15169e024c22d80c3000d024e50b8a0106d60a4455182391cc62ddc04940af814a17f400a80050a2a18c439d88d711ba23545c3890d157e2a8c21a809f184202d40d48139015e2d5424c40af8bfa1cec46b8b87086a24340d480f7017617a405780b3007a04f6000879101760c441438581028612a408c413993ee24f41488598816b000c5c38631169e057c21a8b15014a00540028a1b141a27cc09c80b518c21d842d289608273000c6d688e71a6d02d6000800301761ae431880af14161e5c05989c1007a05b41438581032211a2059c0010bd21e440d883130a86050c31440af800217a405d87910a7e134c106816f0c5a04641cf8142814b000c00a80050e7a235c46a88df162a2d3c5518899014a29c45328a15124e27fc1d08a3b1e061ad4655822d0522201467b86f30ec6092444882b0814b1cf446f889911aa2a8c46b8b4f002a00140598a1714ce280451e845b0b36370c65580af1a820a4405240b38e7a235455188dd157e235c5a78b87002a001428a86310db6027c0af8c21013202cc0f989fd08260a44049cae30bcd014e00180e1022a18c40ac801701de06341238521030206e44d98403036e25943fc40158126001408d801500da000417e80b50d2e045407086310e76235c5c380ef031a2fdc0e686b900020bf408a828700a601dc0c08cd0812700540028093142a28ec5388a75000230d439d88d7169e249c17e8791050e0bcc08e801318c232ec3b084970b461c9c091c5211d2229ca049c005002a024c0918a3c8187137c2c88d3712ce030c0314123824629f4143811c8247000c39d88d7169e2e1c6308cbb0ec2168c2d28017135e095208ec0011b6a1e4417e82f302331ae405d87050e59024e39d88d7121a2e1c21a80150bfa0014049810d8352042e03580f78e76235c5c38631169e057c46a8c610ec238cc1a389a107a60cd41e2815a8127000431888dd157e308446b8b8705fa0b1c50d8a0d012a1e446da828714320bcc34b87051d8e282a00ac005002a045407080f90236209c0498521030102f608a80e1023630d405e80e1022a18c416383ff0206199c40980ef036e063205ec00104e615cc2968697082d005639d88d7170e10d45a78005013200545358a4114fa0adc6e18b0b045a1ad42a380b7817a29d200ac001000a026439d88d7170e10d45a78b15002a29c45328a3b1e061ad415b8dc3161608b45fe8547067e0d141cc847d0f3e140200ac00501321cec46b8b87086a2d3c05b8a67147a0adc6bb80bb002a148205bc0010e76235c5a7845b050e237455f8c35012606a40f986f10dd209cc2b98a39016e14b429a84170216004c26580f388c612e205bc0010c620bfc1ff81030cce00f451381e71ea90266001873b11be226446e8abf11ae2d3c58a8a17141a284c0bd8a15013e308c1168bfd18aa013c04c8524806b1e4400085370922065401a823506fa17bc5e88ebb098216dc0ed8f38806b00046da82fd0a6e12447a1801b00d20104260827518cd00160028035022a038431880db02b217f428a873b11ae237446a8abf15461ad461080f302a20a444a4880515c621fc0f580b681e7000429b80dd89b201b2053c00103be076468982c8812f00041438721062214dc0c7812d0c0613442db8041057206ac5e88f47135601da01ac73b11ae2e1c21a88d5154603740028537014e025c28a803501bf003c0d48e1113fe0e84148836b100a02ac3008258806b14dc01a8a0081bb001429b80a7012e1cec46b8b87086a034600080d10352136453a40d18002136453e40a78002286c50b8a150e761c8414384d911ae2d3c053850b0b0a344c630899906b61ae409c8f6e814f000439d88d7170e0a1c1888631079638cc32886b90176073434b80771b6e079c709863f1de5025e00285370b5214342858097014e1cec46b8b870a6e16a428583cb0a4202ec5c98f8f0c9a03ca053c5e9032a14447a085830a42232422b839c812f001429b85a90a1617a450d879117a2016c6698acc800b145400280a700f7056408a80db01c203e40a881630c620a440a5873b11ae23544168aa3168e1ddc5bb8e911616201467b807b087202ac12c880d0fd60edc04b8df51d1d029e0028049014e0344532892513fd034639d88d7170e10d4059c1a914ce174411c40a780020c44002873b004f235c46e8abf0a422e1c21a8b93004e0432052ce63131d02760ae8ca68097000406e8ee10b6a00643a34049942e243c4f98a13142a18c439d88d711ba2de45c38b4f157e057c6108cab115616844cc804b0a410016002811501c203e4318873b11ba)))) (q (q (ReplayFast.packedGroup 6 0x1a5c39c88dd157e235c5a78c3501660a1c1778573004a02d420b852d0a5e1074479810905c6076403b40b5800230d42b980b3092e10c408381e70a6a0ffc2908b93011a1b62059c00119b21d3a046c0bb1b8626643b0859b02a6167c1a28b0b122e02ba027c70301e500fe0018005142e243c509808d13e61a2c17a8b57142a27043188739045a052c46b88df09760ccc5c38b15169e22640258049195628340bd803f0d3a1494027408d8d160b1c509873911ae02345c38b4f0a420122002c005019601b2051c0f901c20564076818701462dba057c3350e9213fa011c00111ae2d3c58a80231481017646b8b1514822ba405a4009816a12ec4914005800a19e400440558b2e3b9a004c0cb00ba0024059873b11ae02bc5c380bb162a31840b38021800602ec53a8a41145e0c9c0614009801213c4065805d015e1cec46b8b87169e01241a280bb06f6318401085fd134211ac019c0870001008601080cb000a294453585d316de314418b40218196017405d8c610b0a13c439d88d7170e2d3c024837b015e0cfc0028a830066008453a403380023b3413c8f371c0a021c0ec8282801301740044021868a1cec46b8b8702ce18cc0198f191616008419a890500a9012605d837b13321d840b38a19142a18cc78c804880c3282c506806114290176065805d000a1cec46a85210d3a0332042c001010a09e461a80870e1601a422c86b7038e08cc09f80b080bb001406581570e762354551869d000a197c02e8a1a819719fc00240c387b2095202eca050522017205fc185133102d65bc803114d502ce342800480b301644fe40b180020bfc0cc40af8e762d4466040ab803a0002049c127138901c60dd80008093000c50a815f12c10016002807100d9002e00082fd0aa207742f4801703c2393461a84271e723a5c05c884b0b56155c2c140058016012403880ab000a28141b588d0800b02ac04980710092002c00280af0e7a235c58a807914fa29441088a40815f000417e897704ae01a4057807301c902be1f986d3014902ae002804900e21a4439d88dd01532afc290847e814b2c24000409380e21cf446f8b7916fe024c53584bb024200c2049c04900e214841fa40798be6245a033c9fd121600c202ac777153e1d2425b8a02803700043c882fd00ce06bc2d7801b08ce08d2024c51500161cec46b88d515460124049800f00e2029418b85df140a0a441b58a9f1cc633dc03c8f45148214c402a80e90d3a137c2ba83f8814b00140058049012601c4052800906161cec46f8b7f11ae2d3c321869d0d220e4c5178a4107aa08046d68cbb068a2612052c4db06d202741b583170ba227f204ec00105fa341c1848b42804736b419f802281271cec46e8abf00e2024c04cc5211f09024e00085211e8a0da47058f4280f3235455188d706d602ac54f40498092001402fc05f001100c6001803080e31a2c0024049800a002c345804900be2d547a2405f95ca0002024c001062207841608f3915ca0064695805e80471c34702400b800a1a2c50d4005800a002c08a80db01c203b4318802302a20a4439d88d711aa146443f40238016038408a8631000a03b406d81590046046c0c9873f11ae237446a8b8710fe23d4021c9670c622afc7ac829907522b0c35a812f095e05d2011c0010016038408a8631000a1cec46b88dd11aa21ac55f8c21002a008c105854b01b9008e002800b01c2045439d88d511ae21ac31888dd157e308400a806d0b521cec46e8abf0f2214840c0807903fd005607680db009a045435a88f501c218c40ac80f9030e05dc636852109ca33844718967081602c2005c001000a00540058a71142a292c49389ff008629d4143879101262734390801d1ece28ec1ae8211129216ac26885cd0b11002e00a80050046156c011800b002a0014318873b11ae23745c38b15169e2afc21a815f013e06a40244023801600540028023142e28045268a3d01ea0a441b5873d1c9e235431982a28047002c00a80050c621cec46b88dd11aa2e1c58a8b4f105a2afc21a815f013e308401185fd009201c402688ab068e08043b1809d13ed012650789f31e6a283407a814c80471cec46e8abf013e235c5c38631169e057c21a8b15000a02640f9802280170054002800b0ab6000400280150016012439d88d711aa2e1c47a84350352286c50789f30e42176c63489c08093000c39e8b7905e20b343b9823908261b6c2c586068017000400a8005009216a4295800b142e280452689cf01271cf45528676801701242d485fd002a18c439d88d711ba235446f8b87121a2afc5bf84351842042c0054071815e27e2005c0010a56001450d8a0f13e627047b980710a96002c286819f017e2312038ca0f11ea2a8c5058f5b09421024200877305a625b2024c015000a0124038807b9e1e08e2038c0050e7a01c446b8b4f08b6237455f86db0de614840f98a68802b001400a8a71142a292c493807b14761cf410884dd11ae2d3c10086b5025612dc2908a7280f7001400a8a1500f629c452582071452024c2a5892701a1024e0018a4b0bb6249c532858b0e7a2de4303407b800a00545258a1514e201ec39e88d7169e1ad46aa804d098e222c052809314e902961b48122812700042fe84f105fa01ac00d8c610ec211ac1a385a680f700145258a65187a148478b4015800a) (ReplayFast.packedGroup 6 0x69c01480ed032606f400d802f0bb621e45578dd7096a2e1c2c782971315006e000819301da046c143879105e636d408f80ef022a1a2c070863102b2006c0158155030207fc0128eab025222a435f85cd05320a5c58a85890b0a018a015c7050f721cb2014c0010d16045407780270236069c143879105e636d42fe80e10c62047c06d8159186a319c05984970052137c01581550302170435f86bd00722e943d6840303ce01dc0e6818d191a22742c985be8073137c31888a9115e2c5443f8857035a0a6414b80c9020900ae3c887050e5a1ae43dc88cf17d500a608a802702361a2c07080db01721484436887302aa2b6c55c805312a1009e00082870f220bcc6da8035010e03b4009821902aa1c14367872c8027000404385b709b200d4143879105e607e430a80271306004c22b85831e82035a013c10f01f6336c21e84830b050056007869701de04540028011023e1a2c07082f502a2036c07c8739045a235c46e88d5170e2c5455f8b0b002a046c09d80bd01450056000800f000a004408f82f502a2045407c873911ba2afc46b856f11aa1a2c0708631013e036c58580eb10d608b40228014804b18c401385e30bca00944548ba51366079c03b81cd1a8e2b5c14c8297113a2b2c3044025970e2aec01240278c622c3c206840b004a21e4454851f13661b7c3be4025970e15bc43f864d0d5a0a6414b802a8023000400780db022a0014177801102a2058c34580e1004a1c84068819303810096089815901f21ce41168b4711ae23543bc8aa3030e174c2ec804b028a046a008c001001e045400282ef01b602ac07780110e420c2c013811b01da064c0de802f0bb621e443e8b87162a2f0455f84771202000c077811502b21a2c07081a70c6212d44c5401180020b1c00781150156044c07c817f00ca23742188793157e079c1b487ad168e0312007c011000a1a2c0078029004a00e41c88697040a1ce446b88dd170e2d3c55f843501810096000802900220094089872104520da43bc803b0bb628d2014c697005100e64e782f5140100a600080250d1600a401c8005001e0a1c008879105de00f439c858111ae23745c38b4f157e1d8419f8f6f025a06ac7b4838510ea09dc03b8147039a2e4c02ac64f1e4500e600082870f221a5c01e8581027a17b408c402980020044012800505de00743908229155a0da41ae85ab09a22cf42c4400f80220094014868b050e047401c80010d160a1c08e8db50f221364043854b08d6081439c88d7170e2d3c21a876100aa003c19f8345066a3dbc09683690eee32fc3788905028e293a014c025002200043458287023a36d43c880290d2e1ce446b8b4f0ebe1d842c2833f0b1204b42f58234805300043458287023a17f427880870e7211ac46b8b87169e10d43af876113420d141228a1702622852013c001050e06c455681f90b560d72008c025000a0bbc345802701ba0344028809709be164434b80610ede1ce401488d711ba024c5a78abf05ea0044500819713fd025e4fb82f51389014600080d1050e1e4429b8491014e025c03b8f6910ea06ac028808681a300042a181b104522ab4068819d070a0d7426889a71bf90376013868b004a001417785e901a2016c34b803d027a0004012803d0b021a2c1438791000a0bbc39c88d7169e1d7c3b08585067e18ac09681ab06d23da41c2877710ea09dc03b8147039a2e4c7378f170f2e03fa02dc5e90f2214dc2d4805b1d362f44566850a81a300041e38aac8173000461a80b318ce0c2c01a801b017216142d582631a7102e6000801b050e07e406884570b0602e45b080d79c0a0e2c5a140d19b720002013c025006a0a1c345811d004e00e639c88d711ba2e1c5a78abf086a1d7c65d859701ae2832013c001006a1a2c143811d0f22005c39c88d7170e2d3c3b0833f0a4204b45c983690eee0e1c78b8bf701fd009601380250d1600e4000801d0e72237455f8bc1022603345338a6513fa104c5248a271632027c64e84a501c500e6002803913820bd44f940cd8002000c03d822d11be226446b882d169e2e1c0028113003a10d40478dc30d6a2c2c292868710460c7417c86ab05220dac6c2408f800a3dd4507808f14161de41658ca0804f009416380270d16033406840d79476065c51e40d194ce29945098923149218c439c84e50bb6238c46e88d50ef235544b38299157e0dbc1b680d6819b1ce446b8b79170e10d4018408d88b62f3a013c025000a0bbc345808d14ce2994509892314921ce446b88dd169e2afc22d804d179e080451c802700d502363458025000a0bbc01f806b019a023439c40cf926201da046c52111ae2d3c05d808d184608b451e40cd83de1ce2035c001010e006434b81f4807f000c163800502260be4411882510521ce43f988d711be2e1c5a78899086a009c0f78b0b1b8606945c8831d0a4a0e6435a845b14e1009e00080cf067e01ac3b04025804a00fc002868b0072044c013873911ae2e1c21a81270186121a01cc73911ae237455f8039019727f417a89ca80732d3c6e18b0b01960bd4500890b007227fa065cb0b169e370c4e78903139a00e611682ce804f1a2c012803f000a0bbc0138738804b00fc345873911ae23745bc8b87169e2afc21a802500720044018819714cd030e000853d010e38542478d34804b00043458005007e)) (q (ReplayFast.packedGroup 6 0x4540078181003a1e442fe8005002a002400880390086015c012807306ee029c077801b040e06fa00ec0010d5203e2000c03700021ce446b8b4f001e26642a48006800300b400780bb0002007400380370012007c39c401d801200140058ecd15d602c41c18cdb007e024400e4001801e00dc0168005002a004402280330086007401f83e908420f24109817308aa121406a871100b20e9404485370001007e46a88f5003d00de33f802d805a001408b800f172602ec00283230e72020446b8b87169e15bc21a89990b4a168c01b815f048229c45398f17028100b60078b93000a004402181cd004a00e4026805d000e00b4039873911ae23745c38abf00a900b639c88d7170e2d3c665802d15ae299a026c00f1726018402e8009000a01140198043039a01340fb805f092501360218377009a08245f1406180ba00240028287008a00cc02181cd001e2e4c026800700be200c1c8405f98c21cec2c288d700b22e1c5a785370c9e00b2026c01506ee01fc026405d801e02ea000c13300010166550800080af04b400040538b020002001c0030c0d01361bc8000809736d4000404989b20002023c721000101164d48000808701d40004041989a000201fc083000100ee09f800080730404000403780062582017cafd000100a61f38000804f3dbc000402592ee0002011cb0d0001008600181d2803b0afc0004015869e0002008c3110001002e17f800080130004002834f1ef6002c004806c801700040018009003a00146e7811706461ce446b8b87169e003c05d899919820dec2d285a312c209143494009800200146e78313069e0074556800901c203bc39c88d7162a002a007c755000900260008005069e044c6e78313155a1ce446b8b790011002e09d800680132c540038bcd0029001e2498005801e001400481f7001e01b400586790002004400e800f0e72235c5c38b4f14362c5408989331482001c100852100423302008c0110013003c036800100460014177800b001e002434286790e72235c5c388d5004a0664654837f1d9a336c0508b15169e286c073807911ea28bc53a8a411e5e294422d832712ce0804200898c804b000465483691d9a2cd401440238002000c004800b19520da40fe8679058e0014089801d05f220a43db8047001e1ce446e8bc10eee1bc433883ff145e29d46a98a40801300040058ca906fe09e476686790012003c00282ef006e01c4042819919b605ac21e82bf067e0092005c00f000a002c0fb81130012002c01180270d2217f4017800f14fa003c39c88dd11aa23d401c8bc10d6a28bc7c18f2f14a21bec1d480e28073003c50d402f800a0024005802705de00bc0078f84805f00042a181e1036200bc369865d0912123c1f586270b7a319c117820e805f00041ae8136804f0004011800b001217f40078005143628140fb8a41003a28bc03680390e72235c5c3843514fa000c39c802711aa25241b588d7169e08045518b870d6a29d44c08631121a062c389898a8047002c008c009001e001403881f68017003c036800b005e0044348800f0e72237401180a8801700bc0088009001e002c39c802300d900be00080111ab60d7419f800f07e6029435c8025810201b2008c009001e286c0128a410e72235c46e88d5170e23d421a802f14a2137401c811501c218c400840398e72237455f88d7169e2c547388b87086a2d3c0268a7d011a29d2017cc350166022c3ac806d1482125c39c88d7170e10d45a78a2f004e14843c78f451982168c39340278b22137c3e840258002003c0438009000a0bbc4bb806900e60e02004c0270cf200bc0028039004a1ce446b8b87169e00ec00480cb007e1482004c02f00720094007873911ae2e1c5a7803b02260024290403b801e29ac01d8a74807300bc0078005007207da01fcb7909760bd4033403b801e20740b58049062e0dec6e1845b1616175c0578a828073003c036800f01861ce402e88d70a422d3c05f402f8002009c0078ca91d9a0da43bc87770de23c34014cec11db9009e0078005004e07dc0008027001e00a40178d5b06ba00e427d803b0e72015c0368f7700ba148201dc3f30082029201cc001005e356c1ae8e4d03c2009c014800505de30d4059808b1e8200e420b809d1d2e0da459f40398166017c00c84570ae6160a017c029001e0e02014c691001e29ac39c88d716f22e1c21a8029005e29442e985211e1500be0078a6b0e722de446b8b87086a00a450d8b0b169e30d405984970386290453e86b50a8e01b46e180b7184500a6018806c804f00040078113003a009c014802f036a1ce403680591e9a01ec1b5808e805f003c5358025019a1ce2014c001001e009c01481b50e7201b402e809880531454013800f0226286c5358a0506d61ce43bc8b4711ae23542eb85d900962e1c5518a41086a29f40a28a74804f0004007801d02260b1c01380291ab606d419f873900ca235c5a78da914d500a60008027058e003c00e811314d61ce403284bb007d009e000800f000a0bbc0e48d05020e03641b480c30e721de446b88dd0b9a2d3c55f8535083a01b4069805d1c9a02d450d402582c6061c3bc401b82a20bd408f400f8cfe003a00ac007006228e2008c04311c5003e001800505de003c0ac811501b6004408f82f502a21a2c07086310d2e03bc00a80270236) (q (ReplayFast.packedGroup 5 0x32e426f8591067a002c0928697000232e456f8508801700140008287002232e43c8833d023a0bcc61a8759043900260008003001212fc2ed84e5000e011c1c7833d0c62075c000828700221e44025804905e61a5c012850900560e6c2a04009800e00d40088050800f000400185610ba200343aa8001000615842e8800d0d3a0e3c2ea80090d2a000400380050ac232e4007850909be17442c5833d0c6202ac018827d07c621c43fb800b112634dc6d88299052e0f4c407856b186a1b1c42e80b30cde125c228400f80020014003833d156a21c401840098002000c2b085d1001a0e3c34a80010baa0024005400d80020c1a005c001000a001c2b085d10b160cf431884bf09ca00c46aa887b0fee337c0568297081617e43c68b6e801300cc367806900220a1c0618c3501661c0c22c86b7038e033a001c49300021754005853b06d604940048cb9071e0cf431885210a8215f40068003097e185c26e88b70d36188c3be86ad113a087c11182210bc620fc3fd885b004211bc3294003800200140038521001a15f42a080110016049429d80091972000c1c7833d0c6203442f486970a1219ec01e8c2f00a61b9c4ad84070806138c44e8adb15961eb466386ad03ce15ac017885d0abe113c3368956801700040048003071e14842be800d000232e419e800b022212fa005c001001632e419e8631002e142433d8be90171002624980010006016c02385a90f220e3c2ea80090a7604942908541133e0004003854107c612fc078833d071e17342f185e519a6142413884b31162139c274882106320b7a004c0470016004a001c493000600042ea853b06d60e3c2908e910a81000e00280010ac2002465c85d5067a0e3c0018509013614840c440038002001c00285611972166c1c7833d0c6202ac1f1800f097e1b0c26e80030fee1de46de832518a5003e00080050852002c2b0838f067a18c428a8103186a15cc05984970996013c00689990eea1ddc47585d906d20db430788f317c6131c1d881e710a201f2004c001071e0004005803300321a5c004806b0a4215045fc80408013000419e8509058e15843188113018600ec2b284bf0052073420483cb160a031a003c0010aa9001609a80018002008c0024001800201b433f8005002a000408a801f001e05540c0802d0f22001c1bb8056800f000408a801f001e05540c0800701c2002400d873f11ae23745c38abf1366079c008828700ee073434b81b2805b00040708631000e046c0ac8005064603e40bf88d711ba2afc61089b319863a4404a85d9029d007e000806c800f0004003806c803b011401985b700b1001e33f80070002) (ReplayFast.packedGroup 2 0x600040cd40038cfe1a2c000833d0006001c0048005000200541c78755004e15042be81af001632e42c884df0d2e0004126400b800200e400e80730a6e1a9c284400980020014001800919721644003838f067a002c25f85db155e01ba005c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  intro h44 h56 h58 h59 h63 h64 h84 h96 h116 h122 h125 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u32 := (R u96 Z1587 96)
  have u52 := (R u116 Z2647 116)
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
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z937,Z4071,Z937,Z937⟩,Z1748,Z2439⟩,⟨⟨(R u71 Z303 71),Z3733,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u96 (R u84 Z1200 84) 96),Z4156,(R u96 (R u84 Z1200 84) 96),(R u96 (R u84 Z1200 84) 96)⟩,(R u70 Z1935 70),(R u116 Z2681 116)⟩,⟨⟨Z504,Z3902,Z504,Z504⟩,Z1404,(R (R Z2143 u44 44) u58 58),Z2833⟩,⟨⟨(R u7 Z695 7),Z3979,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1571,(R u125 Z2318 125),Z3302⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z1019,Z4102,Z1019,Z1019⟩,Z1786,Z2476⟩,⟨⟨Z368,Z3778,Z368,Z368⟩,Z1272,(R u7 Z1976 7),Z2704⟩,⟨⟨(R Z551 u44 44),Z3922,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u84 Z1421 84),(R (R Z2194 u44 44) u59 59),(R u116 Z2898 116)⟩,⟨⟨Z746,Z3999,Z746,Z746⟩,(R u96 Z1632 96),Z2345,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1065 6),(R Z4119 u56 56),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u116 Z1839 116),(R u57 Z2506 57)⟩,⟨⟨Z424,Z3823,Z424,Z424⟩,(R (R Z1319 u89 89) u122 122),(R Z2034 u56 56),Z2761⟩,⟨⟨Z580,Z3940,Z580,Z580⟩,Z1487,Z2255,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4018,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1661,Z2372,Z3378⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3689,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1127 7),Z4137,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1890,Z2607⟩,⟨⟨Z468,Z3866,Z468,Z468⟩,Z1354,(R u57 Z2072 57),Z2793⟩,⟨⟨(R u6 Z648 6),Z3961,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1522 96),Z2273,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u84 Z886 84),Z4053,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1718,(R u63 Z2398 63),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3519,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z978 84),Z4075,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1754,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u57 Z1220 57),(R Z4162 u56 56),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1944 70),(R u116 Z2685 116)⟩,⟨⟨Z516,Z3908,Z516,Z516⟩,(R u96 Z1408 96),Z2161,Z2839⟩,⟨⟨(R u7 Z703 7),Z3985,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1615 96),Z2331,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3586,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1028 u5 5),Z4106,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1799,Z2484⟩,⟨⟨(R u1 Z377 1),Z3786,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1280,(R u71 Z1991 71),Z2712⟩,⟨⟨Z555,Z3926,Z555,Z555⟩,Z1431,Z2205,(R u116 Z2903 116)⟩,⟨⟨(R u96 Z771 96),Z4003,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1636 96),Z2356,Z3333⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3641,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u6 Z1077 6),Z4124,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1860,Z2551⟩,⟨⟨Z434,Z3835,Z434,Z434⟩,Z1327,Z2042,(R Z2776 u56 56)⟩,⟨⟨(R Z601 u5 5),Z3944,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1499,Z2259,(R u116 Z3098 116)⟩,⟨⟨(R u65 Z830 65),Z4023,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1687 u105 105) u113 113),Z2380,Z3385⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3703,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1142 71),Z4142,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1902 u69 69),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z477,Z3875,Z477,Z477⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2080 57),Z2800⟩,⟨⟨(R u70 Z661 70),Z3965,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1534,Z2278,(R u125 Z3187 125)⟩,⟨⟨Z911,Z4057,Z911,Z911⟩,Z1724,Z2409,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z987 84) 116),Z4081,(R u116 (R u84 Z987 84) 116),(R u116 (R u84 Z987 84) 116)⟩,Z1769,Z2463⟩,⟨⟨Z315,Z3757,Z315,Z315⟩,(R u57 Z1229 57),(R u70 Z1950 70),(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨Z526,Z3912,Z526,Z526⟩,(R u96 (R u84 Z1412 84) 96),(R (R Z2168 u105 105) u122 122),(R Z2856 u127 127)⟩,⟨⟨(R u71 Z720 71),Z3991,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1619 96),Z2335,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3595,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1045,Z4110,Z1045,Z1045⟩,Z1812,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z385 1),Z3792,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1292 u58 58),(R u71 Z2000 71),(R Z2725 u61 61)⟩,⟨⟨Z565,Z3930,Z565,Z565⟩,Z1442,(R (R Z2220 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u96 Z784 96),(R Z4007 u56 56),(R u96 Z784 96),(R u96 Z784 96)⟩,Z1640,Z2360,Z3351⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3651,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1100 70),(R Z4128 u56 56),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1875 u5 5),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z443,Z3841,Z443,Z443⟩,Z1334,Z2051,Z2783⟩,⟨⟨Z619,Z3950,Z619,Z619⟩,(R u96 Z1509 96),Z2263,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z863,Z4027,Z863,Z863⟩,Z1699,(R u63 Z2385 63),Z3401⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3710,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1152 71),Z4147,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1914 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,Z1378,Z2117,Z2806⟩,⟨⟨(R u70 Z673 70),Z3969,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u63 Z1552 63),Z2289,(R Z3210 u122 122)⟩,⟨⟨(R Z921 u20 20),Z4061,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1733,Z2415,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z996 84) 116),Z4085,(R u116 (R u84 Z996 84) 116),(R u116 (R u84 Z996 84) 116)⟩,Z1777,Z2471⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3762,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1235 57),(R u7 Z1965 7),(R u116 (R u84 Z2693 84) 116)⟩,⟨⟨Z535,Z3918,Z535,Z535⟩,(R u84 Z1416 84),Z2183,Z2889⟩,⟨⟨(R u71 Z729 71),Z3995,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1625 96),Z2340,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3606,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1055 u69 69),Z4115,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z399 65),Z3806,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,Z2005,Z2753⟩,⟨⟨Z576,Z3934,Z576,Z576⟩,(R Z1454 u61 61),Z2251,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4011,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1650 1),Z2367,Z3372⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3661,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1110,Z4133,Z1110,Z1110⟩,Z1881,(R u116 Z2583 116)⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,(R Z1345 u59 59),Z2061,Z2788⟩,⟨⟨(R u6 Z638 6),Z3957,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1513,Z2267,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u84 Z873 84),Z4048,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1707,(R u63 Z2392 63),Z3417⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3718,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1158,Z4151,Z1158,Z1158⟩,(R u6 Z1921 6),(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨Z496,Z3897,Z496,Z496⟩,(R (R Z1396 u20 20) u32 32),(R (R Z2138 u44 44) u58 58),(R u63 Z2821 63)⟩,⟨⟨(R u70 Z679 70),Z3973,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1562 96),(R Z2300 u61 61),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u84 Z929 84),Z4067,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1743,(R Z2433 u127 127),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3501,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z939,Z4072,Z939,Z939⟩,Z1749,Z2444⟩,⟨⟨(R u71 Z308 71),Z3735,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u84 Z1202 84),(R Z4158 u56 56),(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R u70 Z1938 70),(R u116 (R u84 Z2682 84) 116)⟩,⟨⟨Z506,Z3903,Z506,Z506⟩,Z1405,Z2154,Z2835⟩,⟨⟨(R u7 Z697 7),Z3980,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1572,(R Z2324 u105 105),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3581,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1022,Z4103,Z1022,Z1022⟩,Z1789,Z2479⟩,⟨⟨(R u1 Z370 1),Z3780,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1274,(R u7 Z1977 7),Z2706⟩,⟨⟨(R Z552 u44 44),Z3923,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1428,(R (R Z2195 u44 44) u59 59),Z2899⟩,⟨⟨Z752,Z4000,Z752,Z752⟩,(R u96 Z1633 96),Z2346,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3627,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1067 6),Z4120,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u116 Z1841 116),Z2541⟩,⟨⟨Z425,Z3824,Z425,Z425⟩,(R (R Z1320 u89 89) u122 122),(R Z2035 u56 56),Z2762⟩,⟨⟨Z590,Z3941,Z590,Z590⟩,Z1488,Z2256,(R u116 Z3095 116)⟩,⟨⟨(R u1 Z811 1),Z4020,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1670 65),Z2374,Z3380⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3690,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1129 7),Z4138,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1892,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,Z1365,(R u57 Z2074 57),Z2794⟩,⟨⟨(R u6 Z650 6),Z3962,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1523 96),Z2274,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z889,Z4054,Z889,Z889⟩,Z1720,(R u63 Z2399 63),Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u116 (R u84 Z981 84) 116),Z4078,(R u116 (R u84 Z981 84) 116),(R u116 (R u84 Z981 84) 116)⟩,Z1760,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u57 Z1223 57),(R Z4163 u56 56),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨Z519,Z3909,Z519,Z519⟩,(R u84 Z1409 84),(R (R Z2164 u105 105) u122 122),Z2844⟩,⟨⟨(R u7 Z704 7),Z3986,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1616 96),Z2332,Z3307⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3589,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1031,Z4107,Z1031,Z1031⟩,Z1800,Z2485⟩,⟨⟨(R u1 Z379 1),Z3787,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1283,(R u71 Z1993 71),Z2713⟩,⟨⟨Z556,Z3927,Z556,Z556⟩,Z1434,Z2214,(R u116 Z2904 116)⟩,⟨⟨(R u96 Z775 96),Z4004,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1637 96),Z2357,Z3335⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3642,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u70 Z1089 70),Z4125,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1866,Z2560⟩,⟨⟨Z437,Z3837,Z437,Z437⟩,Z1328,Z2043,(R Z2777 u56 56)⟩,⟨⟨(R Z602 u5 5),Z3947,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1500,Z2260,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4024,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1693,Z2381,Z3386⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3706,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1144 71),(R Z4143 u56 56),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1905,(R Z2620 u59 59)⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,(R Z1373 u123 123),(R u57 Z2081 57),Z2801⟩,⟨⟨(R u70 Z664 70),Z3966,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u63 Z1547 63),Z2280,(R u125 Z3192 125)⟩,⟨⟨Z913,Z4058,Z913,Z913⟩,Z1725,Z2410,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z990 84) 116),Z4082,(R u116 (R u84 Z990 84) 116),(R u116 (R u84 Z990 84) 116)⟩,Z1773,Z2464⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3758,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1231 57),(R u70 Z1951 70),(R u116 Z2690 116)⟩,⟨⟨Z527,Z3915,Z527,Z527⟩,(R u96 Z1413 96),(R Z2169 u122 122),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z721 71),Z3992,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1620 96),Z2336,(R Z3311 u127 127)⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨(R Z1051 u69 69),Z4111,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z386 1),Z3801,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1293 u58 58),(R u71 Z2002 71),(R Z2726 u61 61)⟩,⟨⟨Z566,(R Z3931 u56 56),Z566,Z566⟩,(R Z1450 u61 61),(R Z2221 u123 123),(R u57 Z2928 57)⟩,⟨⟨Z787,(R Z4008 u56 56),Z787,Z787⟩,(R u1 Z1644 1),Z2361,Z3352⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3653,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1102 70),Z4129,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1876 u5 5),(R Z2566 u58 58)⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,Z1336,Z2054,Z2785⟩,⟨⟨(R Z627 u69 69),Z3952,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1510 96),Z2264,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R Z866 u20 20),(R Z4028 u56 56),(R Z866 u20 20),(R Z866 u20 20)⟩,Z1701,(R u63 Z2388 63),Z3403⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3712,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u71 Z1153 71),Z4148,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1915 6),(R u116 Z2674 116)⟩,⟨⟨Z490,Z3881,Z490,Z490⟩,Z1379,Z2122,(R u63 Z2817 63)⟩,⟨⟨(R u70 Z674 70),Z3970,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u63 Z1553 63),Z2294,(R u63 Z3231 63)⟩,⟨⟨(R u84 Z925 84),Z4063,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1736,Z2419,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),(R Z4086 u56 56),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1780,Z2472⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3763,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,(R u7 Z1967 7),(R u116 Z2694 116)⟩,⟨⟨Z538,Z3919,Z538,Z538⟩,(R u96 (R u84 Z1418 84) 96),Z2188,(R u116 Z2891 116)⟩,⟨⟨(R u71 Z730 71),Z3996,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1627 96),Z2341,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3608,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1056 u69 69),Z4116,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z405 65),Z3810,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1316 u89 89),Z2011,Z2758⟩,⟨⟨Z577,Z3935,Z577,Z577⟩,(R u125 Z1458 125),Z2252,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4012,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1653 1),Z2368,Z3373⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3663,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1122 7),Z4134,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1883,Z2586⟩,⟨⟨Z460,Z3861,Z460,Z460⟩,(R Z1346 u59 59),Z2063,Z2790⟩,⟨⟨(R u6 Z641 6),Z3958,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1518 96),Z2268,Z3158⟩,⟨⟨Z876,Z4049,Z876,Z876⟩,Z1710,(R u63 Z2394 63),Z3422⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3719,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u96 (R u84 Z1194 84) 96),Z4153,(R u96 (R u84 Z1194 84) 96),(R u96 (R u84 Z1194 84) 96)⟩,(R u6 Z1923 6),(R u116 Z2678 116)⟩,⟨⟨Z500,Z3899,Z500,Z500⟩,(R (R Z1400 u20 20) u32 32),(R (R Z2140 u44 44) u58 58),(R u63 Z2823 63)⟩,⟨⟨Z686,Z3974,Z686,Z686⟩,(R u96 Z1563 96),(R Z2301 u61 61),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨(R u84 Z931 84),Z4068,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1744,(R Z2434 u127 127),Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R Z4073 u56 56),Z942,Z942⟩,Z1751,Z2450⟩,⟨⟨(R u71 Z309 71),Z3737,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u96 Z1204 96),Z4159,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1940 70),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨Z507,Z3904,Z507,Z507⟩,(R u96 (R u84 Z1406 84) 96),Z2156,Z2836⟩,⟨⟨(R u7 Z700 7),Z3983,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1586 u127 127),Z2329,Z3304⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3582,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1025 u5 5),Z4104,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1794,Z2482⟩,⟨⟨(R u1 Z373 1),Z3782,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1275,(R u7 Z1978 7),Z2707⟩,⟨⟨(R Z553 u44 44),Z3924,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1429,(R Z2196 u59 59),Z2901⟩,⟨⟨(R Z760 u32 32),Z4001,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1634 96),Z2348,Z3328⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨(R u6 Z1074 6),Z4121,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1847,Z2547⟩,⟨⟨Z431,Z3830,Z431,Z431⟩,(R Z1321 u122 122),Z2038,Z2770⟩,⟨⟨Z596,Z3942,Z596,Z596⟩,Z1490,Z2257,(R u116 Z3096 116)⟩,⟨⟨Z814,Z4021,Z814,Z814⟩,(R u65 Z1673 65),Z2377,Z3382⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3696,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1130 7),Z4140,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1900 u69 69),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z472,Z3873,Z472,Z472⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2076 57),Z2796⟩,⟨⟨(R u6 Z651 6),Z3963,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1525,Z2275,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z896,Z4055,Z896,Z896⟩,Z1721,(R u63 Z2401 63),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z984 84) 116),Z4079,(R u116 (R u84 Z984 84) 116),(R u116 (R u84 Z984 84) 116)⟩,Z1763,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3750,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u57 Z1225 57),Z4165,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),(R u116 Z2687 116)⟩,⟨⟨Z521,Z3910,Z521,Z521⟩,(R u84 Z1410 84),(R (R Z2166 u105 105) u122 122),(R Z2853 u127 127)⟩,⟨⟨(R u7 Z706 7),Z3987,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1617 96),Z2333,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3591,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1032,Z4108,Z1032,Z1032⟩,Z1803,Z2486⟩,⟨⟨(R u1 Z382 1),Z3789,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1286,(R u71 Z1994 71),(R Z2721 u61 61)⟩,⟨⟨Z560,Z3928,Z560,Z560⟩,Z1439,(R (R Z2217 u105 105) u123 123),Z2909⟩,⟨⟨(R u96 Z777 96),Z4005,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1638 96),Z2358,Z3337⟩⟩,⟨⟨⟨Z189,Z3644,Z189,Z189⟩,⟨(R u70 Z1091 70),Z4126,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1869,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z440,Z3839,Z440,Z440⟩,Z1330,Z2045,Z2781⟩,⟨⟨(R Z604 u5 5),Z3948,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1502 u32 32),Z2261,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z845,Z4025,Z845,Z845⟩,Z1695,Z2382,Z3388⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3707,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1148 71),Z4144,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1909 6),(R u116 Z2626 116)⟩,⟨⟨Z480,Z3877,Z480,Z480⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2083 57),Z2802⟩,⟨⟨(R u70 Z667 70),Z3967,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u63 Z1549 63),Z2283,(R u125 Z3194 125)⟩,⟨⟨Z916,(R Z4059 u56 56),Z916,Z916⟩,Z1727,Z2412,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z992 84) 116),Z4083,(R u116 (R u84 Z992 84) 116),(R u116 (R u84 Z992 84) 116)⟩,Z1774,Z2468⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3759,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1232 57),Z1952,(R u116 (R u84 Z2691 84) 116)⟩,⟨⟨Z528,Z3916,Z528,Z528⟩,(R u96 Z1414 96),Z2170,(R u116 Z2886 116)⟩,⟨⟨(R u71 Z723 71),Z3993,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1621 96),Z2337,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3598,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1053 u69 69),Z4113,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1821 u44 44),(R u57 Z2496 57)⟩,⟨⟨Z391,Z3803,Z391,Z391⟩,(R Z1294 u58 58),(R u71 Z2003 71),(R u125 Z2735 125)⟩,⟨⟨Z569,(R Z3932 u56 56),Z569,Z569⟩,(R Z1451 u61 61),(R (R Z2222 u105 105) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z792,Z4009,Z792,Z792⟩,(R u1 Z1647 1),Z2362,Z3353⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3656,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1103 70),Z4130,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1879,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,Z1339,Z2059,Z2786⟩,⟨⟨(R Z628 u69 69),Z3955,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1511 96),Z2265,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R Z868 u20 20),Z4029,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1704,Z2389,Z3412⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3713,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u71 Z1155 71),(R Z4149 u56 56),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1918 6),(R u116 Z2675 116)⟩,⟨⟨Z493,Z3895,Z493,Z493⟩,Z1385,Z2124,Z2819⟩,⟨⟨(R u70 Z676 70),(R Z3971 u56 56),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1555 u32 32),(R Z2297 u61 61),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u84 Z926 84),Z4065,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1741,Z2421,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1004,Z4087,Z1004,Z1004⟩,Z1783,Z2473⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3775,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1270,(R u7 Z1968 7),Z2700⟩,⟨⟨Z539,Z3920,Z539,Z539⟩,(R u96 (R u84 Z1419 84) 96),(R (R Z2191 u44 44) u59 59),(R u116 Z2896 116)⟩,⟨⟨(R u71 Z732 71),Z3997,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1629 96),Z2342,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z4117,Z1057,Z1057⟩,(R u116 Z1828 116),(R u57 Z2503 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3817,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1317 u89 89) u122 122),Z2016,Z2759⟩,⟨⟨Z578,Z3936,Z578,Z578⟩,(R Z1475 u89 89),Z2253,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4016,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1655 1),Z2369,Z3375⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3665,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1124 7),Z4135,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1884,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z463,Z3862,Z463,Z463⟩,(R Z1347 u59 59),(R u57 Z2067 57),Z2791⟩,⟨⟨(R u6 Z642 6),Z3959,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1519 96),Z2269,Z3178⟩,⟨⟨Z880,Z4051,Z880,Z880⟩,Z1715,Z2395,Z3424⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3721,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u84 Z1196 84),(R Z4154 u56 56),(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u6 Z1924 6),(R u116 Z2679 116)⟩,⟨⟨Z501,Z3900,Z501,Z501⟩,(R u96 Z1402 96),(R (R Z2141 u44 44) u58 58),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z691 7),Z3975,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1565 96),(R Z2302 u61 61),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨(R u84 Z933 84),Z4069,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1745,Z2435,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z950,Z4074,Z950,Z950⟩,Z1752,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3739,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u96 (R u84 Z1207 84) 96),Z4160,(R u96 (R u84 Z1207 84) 96),(R u96 (R u84 Z1207 84) 96)⟩,(R u70 Z1941 70),(R u116 Z2684 116)⟩,⟨⟨Z510,Z3907,Z510,Z510⟩,(R u96 Z1407 96),Z2158,Z2838⟩,⟨⟨(R u7 Z701 7),Z3984,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1614 96),Z2330,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3585,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1027 u5 5),Z4105,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1795,Z2483⟩,⟨⟨(R u1 Z376 1),Z3784,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1277,(R u71 Z1988 71),Z2710⟩,⟨⟨Z554,Z3925,Z554,Z554⟩,Z1430,Z2203,(R u116 Z2902 116)⟩,⟨⟨(R Z763 u32 32),Z4002,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1635 96),Z2351,Z3331⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3635,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u6 Z1076 6),Z4123,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1852,Z2548⟩,⟨⟨Z433,Z3833,Z433,Z433⟩,Z1322,Z2040,Z2771⟩,⟨⟨Z599,Z3943,Z599,Z599⟩,Z1491,Z2258,Z3097⟩,⟨⟨(R u65 Z824 65),Z4022,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1679 65),Z2379,Z3384⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3701,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1139 71),Z4141,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1901 u69 69),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z474,Z3874,Z474,Z474⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2078 57),Z2797⟩,⟨⟨(R u6 Z653 6),Z3964,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1532,Z2276,(R u125 Z3186 125)⟩,⟨⟨Z898,Z4056,Z898,Z898⟩,Z1722,Z2404,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z986 84) 116),Z4080,(R u116 (R u84 Z986 84) 116),(R u116 (R u84 Z986 84) 116)⟩,Z1768,Z2462⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1226 57),(R u70 Z1949 70),(R u116 (R u84 Z2688 84) 116)⟩,⟨⟨Z522,Z3911,Z522,Z522⟩,Z1411,(R (R Z2167 u105 105) u122 122),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z714 71),Z3988,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1618 96),Z2334,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3593,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1043,(R Z4109 u56 56),Z1043,Z1043⟩,Z1806,Z2487⟩,⟨⟨(R u1 Z383 1),Z3791,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1291 u58 58),(R u71 Z1997 71),(R Z2722 u61 61)⟩,⟨⟨Z562,Z3929,Z562,Z562⟩,Z1440,(R (R Z2219 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u96 Z781 96),Z4006,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1639 96),Z2359,Z3341⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3645,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1097 70),Z4127,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z442,Z3840,Z442,Z442⟩,Z1333,Z2048,Z2782⟩,⟨⟨Z610,Z3949,Z610,Z610⟩,(R u96 Z1508 96),Z2262,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z854,Z4026,Z854,Z854⟩,Z1696,Z2383,Z3390⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3708,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1150 71),Z4145,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1912 6),(R u116 Z2630 116)⟩,⟨⟨Z481,Z3878,Z481,Z481⟩,Z1375,Z2086,Z2804⟩,⟨⟨(R u70 Z670 70),Z3968,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u63 Z1550 63),Z2287,Z3204⟩,⟨⟨(R Z919 u20 20),Z4060,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1730,Z2413,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z995 84) 116),Z4084,(R u116 (R u84 Z995 84) 116),(R u116 (R u84 Z995 84) 116)⟩,Z1775,Z2470⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3760,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1234 57),Z1958,(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨Z532,Z3917,Z532,Z532⟩,(R u84 Z1415 84),Z2181,Z2888⟩,⟨⟨(R u71 Z726 71),Z3994,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1623 96),Z2339,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3602,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1054 u69 69),Z4114,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z396 65),Z3805,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1295 u58 58),(R u71 Z2004 71),(R Z2749 u113 113)⟩,⟨⟨Z574,Z3933,Z574,Z574⟩,(R Z1453 u61 61),Z2250,Z3052⟩,⟨⟨(R u1 Z795 1),Z4010,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1649 1),Z2366,Z3357⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3658,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1105,Z4132,Z1105,Z1105⟩,Z1880,(R u116 Z2579 116)⟩,⟨⟨Z457,Z3859,Z457,Z457⟩,(R Z1344 u59 59),Z2060,Z2787⟩,⟨⟨Z633,Z3956,Z633,Z633⟩,Z1512,Z2266,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u84 Z872 84),Z4030,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1705,(R u63 Z2390 63),Z3415⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3716,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1156 71),Z4150,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1920 6),(R u116 Z2676 116)⟩,⟨⟨Z495,Z3896,Z495,Z495⟩,Z1391,Z2126,(R u63 Z2820 63)⟩,⟨⟨(R u70 Z677 70),(R Z3972 u56 56),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1561 96),(R Z2299 u61 61),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u84 Z928 84),Z4066,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1742,(R Z2432 u127 127),Z3483⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1013,Z4088,Z1013,Z1013⟩,Z1784,Z2474⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3776,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1271,(R u7 Z1974 7),Z2703⟩,⟨⟨(R Z550 u44 44),Z3921,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 Z1420 96),(R (R Z2193 u44 44) u59 59),(R u116 Z2897 116)⟩,⟨⟨Z739,Z3998,Z739,Z739⟩,(R u96 Z1630 96),Z2343,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1063 6),Z4118,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u116 Z1837 116),(R u57 Z2505 57)⟩,⟨⟨Z421,Z3820,Z421,Z421⟩,(R (R Z1318 u89 89) u122 122),Z2022,Z2760⟩,⟨⟨Z579,Z3939,Z579,Z579⟩,Z1481,Z2254,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z804 1),Z4017,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1659 1),Z2371,Z3376⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3670,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1126 7),(R Z4136 u56 56),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1886,Z2594⟩,⟨⟨Z466,Z3863,Z466,Z466⟩,(R Z1348 u59 59),(R u57 Z2070 57),Z2792⟩,⟨⟨(R u6 Z647 6),Z3960,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1520 96),Z2270,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u84 Z882 84),Z4052,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1716,(R u63 Z2396 63),Z3425⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3722,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u96 Z1198 96),Z4155,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1925 6),(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨Z503,Z3901,Z503,Z503⟩,(R u84 Z1403 84),(R Z2142 u58 58),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z694 7),Z3976,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1566 96),(R u125 Z2305 125),Z3301⟩,⟨⟨Z935,Z4070,Z935,Z935⟩,Z1746,Z2437,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
