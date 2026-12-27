import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16040911023) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 3285391) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665309) (lf 53332287348821)) (node (node (lf 9961593105864873607174) (lf 14093884496544365527102) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380318609451) (lf 2064517) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1613893) (lf 139103322218709)) (node (node (lf 84023517546408279781031942) (lf 3375385) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702701) (lf 16643981329) (lf 11879702701) (lf 11879702701)) (lf 972891882211819716) (lf 9445746397716005191888)) (node (node (lf 6375596059) (lf 3391811) (lf 6375596059) (lf 6375596059)) (node (lf 855785096552530086) (lf 123157785346106) (lf 855785096552530086) (lf 855785096552530086)) (lf 12396644407632502292496) (lf 8121000009))) (node (node (node (lf 1089541) (lf 16040730801) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 3539321) (lf 96218610196643) (lf 96218610196643)) (lf 4228309039) (lf 66526963769417)) (node (node (lf 1187977) (lf 17249067233) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 13422362631) (lf 3288703019) (lf 3288703019)) (lf 125907840344261) (lf 69825498701903)) (node (node (lf 84628054252200188107194376) (lf 3178789) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12550840499) (lf 15435874328) (lf 12550840499) (lf 12550840499)) (lf 129207314800843) (lf 106993846205060452603936802)) (node (node (lf 53328528793625) (lf 3244369) (lf 53328528793625) (lf 53328528793625)) (node (lf 3825639465) (lf 139651399532616) (lf 3825639465) (lf 3825639465)) (lf 14295916739) (lf 130307900334283))) (node (node (node (lf 1368199) (lf 1666398938913718322) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 1187845) (lf 2751782949) (lf 2751782949)) (lf 140200551833759) (lf 1117015867454570708)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 16643981319) (lf 12685025453) (lf 12685025453)) (lf 98531217821735768226848774) (lf 140202699612375)) (node (node (lf 837756402579759250) (lf 3260721) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 136350717116456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738507) (lf 13134568224772871192612)) (node (node (lf 3422904355) (lf 3342685) (lf 3422904355) (lf 3422904355)) (node (lf 136351858475176) (lf 16913186902) (lf 136351858475176) (lf 136351858475176)) (lf 12544200349672429617172) (lf 15906726117))) (node (node (node (lf 1286289) (lf 141304224653501) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 14228168788) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 999919527894007962)) (node (node (lf 117110136283283) (lf 3293453) (lf 117110136283283) (lf 117110136283283)) (node (lf 91277957943850287122169894) (lf 13422362641) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 4899528773) (lf 53332555800609)) (node (node (lf 12684861595) (lf 3522871) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163456660) (lf 102266795671606) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 131407143526599)) (node (node (lf 55528894275619) (lf 3408231) (lf 55528894275619) (lf 55528894275619)) (node (lf 102816351084699) (lf 128658162139236) (lf 102816351084699) (lf 102816351084699)) (lf 52232641372183) (lf 9298226494919463764140)))) (node (node (node (node (lf 548899) (lf 131407411994831) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 3391859) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971885) (lf 53332287348809)) (node (node (lf 1302663) (lf 141304358756543) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 1105937) (lf 102815948431523) (lf 102815948431523)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 118209782210711) (lf 3522841) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 17046683665) (lf 1466419) (lf 1466419)) (lf 972891882211819656) (lf 9445746397715736690848)) (node (node (lf 10805829787) (lf 3342661) (lf 10805829787) (lf 10805829787)) (node (lf 855784546461073558) (lf 136351925076026) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027432137) (lf 1621361843396739112))) (node (node (node (lf 565253) (lf 140753462198480) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 3359103) (lf 127005338443943) (lf 127005338443943)) (lf 8523341855) (lf 123709622509781)) (node (node (lf 1543675923) (lf 17249018081) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 14362001415) (lf 3288703013) (lf 3288703013)) (lf 8412634141899923931268) (lf 12913153249393488019486)) (node (node (lf 1270031589472165906) (lf 3309863) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12282388643) (lf 17046683672) (lf 12282388643) (lf 12282388643)) (lf 1053962173398221003) (lf 15369789603)) (node (node (lf 6509830173) (lf 3424597) (lf 6509830173) (lf 6509830173)) (node (lf 66524279119913) (lf 125358553464916) (lf 66524279119913) (lf 66524279119913)) (lf 14430134419) (lf 131407411962027))) (node (node (node (lf 79791760533807327459983364) (lf 15168323762) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288670245) (lf 1089560) (lf 3288670245) (lf 3288670245)) (lf 1144019321196232862) (lf 122610379350219)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 17046683655) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 2214830107) (lf 3277107) (lf 2214830107) (lf 2214830107)) (node (lf 101716973740181) (lf 102266661453876) (lf 101716973740181) (lf 101716973740181)) (lf 15906513101) (lf 129757741859012)) (node (node (lf 11476967587) (lf 3375457) (lf 11476967587) (lf 11476967587)) (node (lf 94902964506261946789871642) (lf 15436824678) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 121510599237781) (lf 139104127639781))) (node (node (node (lf 1417349) (lf 140754468831420) (lf 1417349) (lf 1417349)) (node (lf 828759099802173576) (lf 1785989) (lf 828759099802173576) (lf 828759099802173576)) (lf 6644359235) (lf 1567305453124812828)) (node (node (lf 954862087049461892) (lf 3244303) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16040468655) (lf 14362001425) (lf 16040468655) (lf 16040468655)) (lf 5436416009) (lf 12986944728738332016672)) (node (node (lf 14832378013) (lf 3473723) (lf 14832378013) (lf 14832378013)) (node (lf 11437233557518980268054) (lf 14631223350) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040730831) (lf 130857387704518)) (node (node (lf 55528894341157) (lf 3309929) (lf 55528894341157) (lf 55528894341157)) (node (lf 846779546229620890) (lf 128658296356966) (lf 846779546229620890) (lf 846779546229620890)) (lf 12617996333166656798742) (lf 61030076833839)))) (node (node (node (node (lf 1597573) (lf 140203773452495) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 3539315) (lf 56627600613411) (lf 56627600613411)) (lf 1135011022429913244) (lf 48934106505241)) (node (node (lf 1695903) (lf 140754602934462) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 11274616839) (lf 129204361715875) (lf 129204361715875)) (lf 97926681079912863791333380) (lf 9298167940976811344028)) (node (node (lf 963870386419851398) (lf 3277083) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3557187603) (lf 12214255640) (lf 3557187603) (lf 3557187603)) (lf 1486230763086635074) (lf 7181475939)) (node (node (lf 12819095707) (lf 3342663) (lf 12819095707) (lf 12819095707)) (node (lf 31339772813337) (lf 117661166649416) (lf 31339772813337) (lf 31339772813337)) (lf 1728595) (lf 61030211084331))) (node (node (node (lf 1613957) (lf 140753461969072) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 3473791) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672815) (lf 136904298930391)) (node (node (lf 5570224147) (lf 3195139) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 15033171975) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 140202833862875)) (node (node (lf 120407194837147) (lf 3244331) (lf 120407194837147) (lf 120407194837147)) (node (lf 6863008549520194945170) (lf 109962437656616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436448837) (lf 15772442819)) (node (node (lf 123156108132496) (lf 3359063) (lf 123156108132496) (lf 123156108132496)) (node (lf 8120639513) (lf 16913170516) (lf 8120639513) (lf 8120639513)) (lf 1744981) (lf 1071986469458690218))) (node (node (node (lf 237585) (lf 17181909208) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 12080685108) (lf 97318121824421) (lf 97318121824421)) (lf 11806195463340117327904) (lf 121510733373595)) (node (node (lf 46731190542357) (lf 3211529) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 11274616849) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 9371954918371161194654)) (node (node (lf 4093911069) (lf 3473717) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447589) (lf 14631206964) (lf 103916265447589) (lf 103916265447589)) (lf 8707854109071898132676) (lf 129757741613220)) (node (node (lf 12013854883) (lf 3514795) (lf 12013854883) (lf 12013854883)) (node (lf 94905178115550791936065562) (lf 17047437438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8117540287063797563540) (lf 139104127639725))) (node (node (node (lf 1679533) (lf 2089087) (lf 1679533) (lf 1679533)) (node (lf 58827026571307) (lf 15301910628) (lf 58827026571307) (lf 58827026571307)) (lf 14161584323) (lf 139103322218715)) (node (node (lf 47830433718291) (lf 3178773) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 15033171985) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 123710025179345)) (node (node (lf 8117414157133615939732) (lf 3277117) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107957927) (lf 128655075131446) (lf 101717107957927) (lf 101717107957927)) (lf 14966972615) (lf 130857387475110)) (node (node (lf 99517145063587) (lf 3441003) (lf 99517145063587) (lf 99517145063587)) (node (lf 4094124077) (lf 136355146301546) (lf 4094124077) (lf 4094124077)) (lf 122609976631447) (lf 69826438291503)))) (node (node (node (node (lf 1335443) (lf 16040960209) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 3424633) (lf 56628540203047) (lf 56628540203047)) (lf 4228341815) (lf 53332287332377)) (node (node (lf 139273) (lf 17249067261) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 12214255623) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 1826911)) (node (node (lf 84626873552489231146975240) (lf 3277089) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959840803) (lf 14362001432) (lf 3959840803) (lf 3959840803)) (lf 129206375243971) (lf 6913024067)) (node (node (lf 14966841503) (lf 3244363) (lf 14966841503) (lf 14966841503)) (node (lf 8120639543) (lf 126457259802696) (lf 8120639543) (lf 8120639543)) (lf 5839151171) (lf 109412288167125515646877738))) (node (node (node (lf 319495) (lf 1007667) (lf 319495) (lf 319495)) (node (lf 8486322024707362447494) (lf 1105925) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551866551) (lf 136903762026697)) (node (node (lf 14161191059) (lf 3260675) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 15435874311) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 123710025162911)) (node (node (lf 102815008776339) (lf 3359023) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661720085) (lf 123156577386536) (lf 33538661720085) (lf 33538661720085)) (lf 7315497029) (lf 7315693637)) (node (node (lf 2885984291) (lf 3490135) (lf 2885984291) (lf 2885984291)) (node (lf 136901614297257) (lf 125358687682646) (lf 136901614297257) (lf 136901614297257)) (lf 12544200349672429731908) (lf 1941613))) (node (node (node (lf 368669) (lf 8523833451) (lf 368669) (lf 368669)) (node (lf 101716168335497) (lf 12483338298) (lf 101716168335497) (lf 101716168335497)) (lf 1441185969377509408) (lf 999920078253867210)) (node (node (lf 83418980732527781374738436) (lf 3178765) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 12214255633) (lf 7449468971) (lf 7449468971)) (lf 8486430125394151096454) (lf 1843297)) (node (node (lf 6241624093) (lf 3408183) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571364) (lf 128654940913716) (lf 846777897163571364) (lf 846777897163571364)) (lf 6376005711) (lf 6912794663)) (node (node (lf 8338730055520019054755) (lf 3391845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559963) (lf 136354475212896) (lf 105016045559963) (lf 105016045559963)) (lf 990910679573102740) (lf 16980484301))) (node (node (node (lf 647185) (lf 69826438225983) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 15704563818) (lf 58827831894059) (lf 58827831894059)) (lf 15235342531) (lf 121510733455517)) (node (node (lf 47832446984211) (lf 3162391) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 15435874321) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 123709890961617)) (node (node (lf 4228128799) (lf 3440961) (lf 4228128799) (lf 4228128799)) (node (lf 105015642841255) (lf 109963645616186) (lf 105015642841255) (lf 105015642841255)) (lf 1712209) (lf 6913040425)) (node (node (lf 125906229436579) (lf 3195245) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094074925) (lf 139654620758136) (lf 4094074925) (lf 4094074925)) (lf 972895731106496662) (lf 16040943823))))) (node (node (node (node (node (lf 286725) (lf 17114718415) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 3309935) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021045) (lf 48934106603593)) (node (node (lf 1302673) (lf 1720444884026638398) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 17046683653) (lf 96218878664867) (lf 96218878664867)) (lf 46734143692867) (lf 123709890928797)) (node (node (lf 100615985488019) (lf 3408153) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702697) (lf 16644186232) (lf 11879702697) (lf 11879702697)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 4228112407) (lf 3178821) (lf 4228112407) (lf 4228112407)) (node (lf 855785096552530070) (lf 125356808634426) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027448525) (lf 8120999977))) (node (node (node (lf 73733) (lf 17248919761) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 3187075) (lf 100616656707747) (lf 100616656707747)) (lf 4228309023) (lf 53332287234073)) (node (node (lf 1319057) (lf 17249050873) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 13422878792) (lf 3020251173) (lf 3020251173)) (lf 125908377215173) (lf 69825498701855)) (node (node (lf 1269787) (lf 3162407) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 15704342552) (lf 12148170915) (lf 12148170915)) (lf 129207314768067) (lf 15504023779)) (node (node (lf 6509830175) (lf 3342673) (lf 6509830175) (lf 6509830175)) (node (lf 3825639449) (lf 117661971955796) (lf 3825639449) (lf 3825639449)) (lf 14295916691) (lf 130307900334251))) (node (node (node (lf 1630343) (lf 1859795) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 1089553) (lf 26940786663433) (lf 26940786663433)) (lf 860289795624386718) (lf 1117015867454570696)) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 15906250925) (lf 16644104312) (lf 15906250925) (lf 15906250925)) (lf 98531217821735768159698950) (lf 122610245099679)) (node (node (lf 981871590655615122) (lf 3309873) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 16912810024) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480331) (lf 130307497681093)) (node (node (lf 6644129827) (lf 3277151) (lf 6644129827) (lf 6644129827)) (node (lf 136351858458792) (lf 139652339056726) (lf 136351858458792) (lf 136351858458792)) (lf 119311307530389) (lf 16980484331))) (node (node (node (lf 1417361) (lf 141304224522429) (lf 1417361) (lf 1417361)) (node (lf 828759099802173604) (lf 14362001413) (lf 828759099802173604) (lf 828759099802173604)) (lf 6644342851) (lf 1810525)) (node (node (lf 117110136348821) (lf 3326221) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 13422960712) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 12986944728738600517712)) (node (node (lf 14832345243) (lf 3359035) (lf 14832345243) (lf 14832345243)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (lf 14027448523) (lf 131407143526567)) (node (node (lf 29140078370853) (lf 3424615) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295844221098) (lf 136354743648356) (lf 855787295844221098) (lf 855787295844221098)) (lf 12617996333166656897094) (lf 1957999)))) (node (node (node (node (lf 9518817198302440767492) (lf 131407411994799) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 3424627) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100905971869) (lf 66526963769431)) (node (node (lf 1433735) (lf 140203773386943) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 1187975) (lf 129204227498147) (lf 129204227498147)) (lf 55531042054213) (lf 139103053717661)) (node (node (lf 819742003734659206) (lf 3162395) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421747) (lf 17046839422) (lf 3691421747) (lf 3691421747)) (lf 972891882211803272) (lf 9445746396616225063072)) (node (node (lf 12819112095) (lf 3162439) (lf 12819112095) (lf 12819112095)) (node (lf 1515577) (lf 16912957498) (lf 1515577) (lf 1515577)) (lf 15101206733) (lf 1621361843262521384))) (node (node (node (lf 1122437) (lf 140753462198448) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 3383707) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705591) (lf 119311441764553)) (node (node (lf 1812111379) (lf 1157564759124410592) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 14362402902) (lf 4094042157) (lf 4094042157)) (lf 8412670170696942895236) (lf 12913288357382309134366)) (node (node (lf 1270046982769172498) (lf 3375401) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12282388627) (lf 98967321215016) (lf 12282388627) (lf 12282388627)) (lf 1679437) (lf 15772475619)) (node (node (lf 6509830169) (lf 3473749) (lf 6509830169) (lf 6509830169)) (node (lf 66524279119897) (lf 126458065109076) (lf 66524279119897) (lf 66524279119897)) (lf 14698569923) (lf 131407411765419))) (node (node (node (lf 79791760605864921497911300) (lf 2039929) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751766537) (lf 11274616837) (lf 2751766537) (lf 2751766537)) (lf 1144019320927797406) (lf 122610379350171)) (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488486564) (lf 17046757502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 140202699579551)) (node (node (lf 1946378261) (lf 3375413) (lf 1946378261) (lf 1946378261)) (node (lf 103915996995749) (lf 109963242962996) (lf 103915996995749) (lf 103915996995749)) (lf 14832738501) (lf 129757741858980)) (node (node (lf 12013838499) (lf 3408225) (lf 12013838499) (lf 12013838499)) (node (lf 94905178124558541550665770) (lf 15705260138) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311307415701) (lf 130307900350669))) (node (node (node (lf 1679493) (lf 140754468700348) (lf 1679493) (lf 1679493)) (node (lf 828759099802157192) (lf 15033171973) (lf 828759099802157192) (lf 828759099802157192)) (lf 97322144410151951708749891) (lf 1567303803253391388)) (node (node (lf 954862087519248516) (lf 3260687) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11745452199) (lf 14362484822) (lf 11745452199) (lf 11745452199)) (lf 99135164195684672269221896) (lf 12986944727638820388896)) (node (node (lf 12684861589) (lf 3506491) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579666835849238) (lf 123157516910646) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198023) (lf 130857387704486)) (node (node (lf 88253503491431971867082756) (lf 3342697) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855786745484361882) (lf 136354877866086) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311441748167) (lf 69826438324303)))) (node (node (node (node (lf 1204359) (lf 140203773452463) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 3252619) (lf 30239724216359) (lf 30239724216359)) (lf 1135011022429847708) (lf 66526426882073)) (node (node (lf 1695919) (lf 1153061708313116862) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 11275395112) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 9298167940976811278492)) (node (node (lf 18143619768341) (lf 3391773) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 12482723864) (lf 3959873587) (lf 3959873587)) (lf 120410416455883) (lf 6778806339)) (node (node (lf 14966579355) (lf 3457353) (lf 14966579355) (lf 14966579355)) (node (lf 66524279136309) (lf 14631370824) (lf 66524279136309) (lf 66524279136309)) (lf 5839167571) (lf 61030076801067))) (node (node (node (lf 1105927) (lf 140753327751344) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 3506559) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672799) (lf 136903762043081)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 15033491552) (lf 7315365933) (lf 7315365933)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 102814874558611) (lf 3260715) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 116559507521576) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 15772442787)) (node (node (lf 123156108116112) (lf 3408215) (lf 123156108116112) (lf 123156108116112)) (node (lf 66524279021593) (lf 139652204838996) (lf 66524279021593) (lf 66524279021593)) (lf 51132995625029) (lf 1071986469458493610))) (node (node (node (lf 368657) (lf 17181909176) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 12214255621) (lf 101716168335525) (lf 101716168335525)) (lf 1441185969646010416) (lf 122610245066955)) (node (node (lf 46732801155093) (lf 3227913) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 11275477032) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 9371954918371161129118)) (node (node (lf 6241394717) (lf 3506485) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447573) (lf 123157382692916) (lf 103916265447573) (lf 103916265447573)) (lf 1695823) (lf 1892455)) (node (node (lf 15235080355) (lf 3539297) (lf 15235080355) (lf 15235080355)) (node (lf 94905178124557991190806554) (lf 125359358771296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 990910679573217428) (lf 16980484325))) (node (node (node (lf 918828892453732484) (lf 69827243663455) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58826892337187) (lf 15435874309) (lf 58826892337187) (lf 58826892337187)) (lf 15235326147) (lf 123709890977949)) (node (node (lf 30238650343447) (lf 3195157) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 15033573472) (lf 16040452263) (lf 16040452263)) (lf 119311039013063) (lf 141302345490649)) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 105015777091751) (lf 136351656640566) (lf 105015777091751) (lf 105015777091751)) (lf 16040714439) (lf 1071983720075411622)) (node (node (lf 125905424130211) (lf 3457387) (lf 125905424130211) (lf 125905424130211)) (node (lf 4094124061) (lf 16913350762) (lf 4094124061) (lf 4094124061)) (lf 122609976533143) (lf 13503516619794991923246)))) (node (node (node (node (lf 1597587) (lf 16040960177) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 3449251) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228341807) (lf 66526426865737)) (node (node (lf 270353) (lf 141304359002337) (lf 270353) (lf 270353)) (node (lf 1053944579064430763) (lf 12214919222) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 53332690001999)) (node (node (lf 84628054252200188107210772) (lf 3359011) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959840787) (lf 1785880) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 6913024035)) (node (node (lf 8191210140627843104918) (lf 3342667) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772715033) (lf 128656283091016) (lf 31339772715033) (lf 31339772715033)) (lf 5839151123) (lf 109412288176132714901618730))) (node (node (node (lf 581639) (lf 811091) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 1089543) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866543) (lf 136904298930377)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 15436144742) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 140202833862863)) (node (node (lf 120407194820755) (lf 3178801) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 125355600674856) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 7315693605)) (node (node (lf 6644080675) (lf 3539287) (lf 6644080675) (lf 6644080675)) (node (lf 136901614280873) (lf 126458199326806) (lf 136901614280873) (lf 136901614280873)) (lf 12544200349672429731860) (lf 59930565189709))) (node (node (node (lf 630813) (lf 8523833403) (lf 630813) (lf 630813)) (node (lf 101716705222821) (lf 13422362629) (lf 101716705222821) (lf 101716705222821)) (lf 1441184869865881632) (lf 999920078253867162)) (node (node (lf 83418980840616371454885892) (lf 3195149) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243495) (lf 12215001142) (lf 4228243495) (lf 4228243495)) (lf 8486466157489704943750) (lf 53332690051161)) (node (node (lf 85837127663781805736280084) (lf 3424567) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846777897163571348) (lf 136351522422836) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449747535) (lf 61029808365639)) (node (node (lf 1351717) (lf 3424613) (lf 1351717) (lf 1351717)) (node (lf 103916399648923) (lf 16913268832) (lf 103916399648923) (lf 103916399648923)) (lf 1761367) (lf 16980484269))) (node (node (node (lf 385055) (lf 1720444884832075870) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 16643981317) (lf 58827831861283) (lf 58827831861283)) (lf 14161633475) (lf 139103053766861)) (node (node (lf 47832447049751) (lf 3211543) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719401) (lf 15436226662) (lf 3288719401) (lf 3288719401)) (lf 114912455598217) (lf 123709890961569)) (node (node (lf 6375612447) (lf 3506497) (lf 6375612447) (lf 6375612447)) (node (lf 105015642841239) (lf 116560715481146) (lf 105015642841239) (lf 105015642841239)) (lf 53331750412361) (lf 8121016393)) (node (node (lf 99517413531813) (lf 3309933) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074909) (lf 17047715966) (lf 4094074909) (lf 4094074909)) (lf 999917878962077846) (lf 16040943791))))) (node (node (node (node (node (lf 286739) (lf 17114718383) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 3482023) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021037) (lf 66526426882133)) (node (node (lf 1433745) (lf 14093884496544365527102) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 17046741118) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 139103322218701)) (node (node (lf 118208171532435) (lf 3424537) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879686313) (lf 2064401) (lf 11879686313) (lf 11879686313)) (lf 936859236700815496) (lf 9445746397716005191840)) (node (node (lf 6375596055) (lf 3195205) (lf 6375596055) (lf 6375596055)) (node (lf 828762948696850582) (lf 126456320278586) (lf 828762948696850582) (lf 828762948696850582)) (lf 14027448521) (lf 6778593321))) (node (node (node (lf 172037) (lf 17248919729) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 3219847) (lf 127004935774371) (lf 127004935774371)) (lf 8523341879) (lf 66526963769369)) (node (node (lf 1450129) (lf 141304224751841) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 14227767303) (lf 4094009387) (lf 4094009387)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 32437673631771) (lf 3211559) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170899) (lf 16643981336) (lf 12148170899) (lf 12148170899)) (lf 981897982156300482) (lf 15772459235)) (node (node (lf 2214830105) (lf 3375445) (lf 2214830105) (lf 2214830105)) (node (lf 8120639541) (lf 14631469140) (lf 8120639541) (lf 8120639541)) (lf 14698602707) (lf 130307900137643))) (node (node (node (lf 1122313) (lf 1859763) (lf 1122313) (lf 1122313)) (node (lf 3288670247) (lf 1187973) (lf 3288670247) (lf 3288670247)) (lf 1144019321196298414) (lf 1117015867454554312)) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 2064391) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 140202699612367)) (node (node (lf 981886983818403986) (lf 3195187) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447603) (lf 139649252048936) (lf 103916265447603) (lf 103916265447603)) (lf 14027432133) (lf 125909316706469)) (node (node (lf 87650737709102135901454371) (lf 3318163) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1531963) (lf 15034171488) (lf 1531963) (lf 1531963)) (lf 121510330785941) (lf 15906726093))) (node (node (node (lf 1679505) (lf 139104127525053) (lf 1679505) (lf 1679505)) (node (lf 792726454291169416) (lf 14362386518) (lf 792726454291169416) (lf 792726454291169416)) (lf 5033746499) (lf 53332555767885)) (node (node (lf 810733704834072708) (lf 3162383) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879702695) (lf 14227767313) (lf 11879702695) (lf 11879702695)) (lf 5436416069) (lf 12986944728738600517664)) (node (node (lf 10805813397) (lf 3391803) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835947558) (lf 116560447045686) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448519) (lf 127008828350631)) (node (node (lf 55528357437477) (lf 3457383) (lf 55528357437477) (lf 55528357437477)) (node (lf 855787295844221082) (lf 16913301604) (lf 855787295844221082) (lf 855787295844221082)) (lf 12617996333166656897046) (lf 69826438324327)))) (node (node (node (node (lf 1204357) (lf 140203773485263) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 3473779) (lf 1368103) (lf 1368103)) (lf 851282596235411612) (lf 53332287348761)) (node (node (lf 1695879) (lf 140754603065566) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 196615) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 9298167940976811344076)) (node (node (lf 963857191810515078) (lf 3195163) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959857203) (lf 11274616856) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 1859683)) (node (node (lf 14966595743) (lf 3211591) (lf 14966595743) (lf 14966595743)) (node (lf 3825655861) (lf 139650460008506) (lf 3825655861) (lf 3825655861)) (lf 15101206729) (lf 1925227))) (node (node (node (lf 1220741) (lf 130857723101360) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 3408255) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705583) (lf 136903762043093)) (node (node (lf 1812127763) (lf 3162371) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 1785863) (lf 7315267629) (lf 7315267629)) (lf 8412670172895966150788) (lf 123710025195735)) (node (node (lf 87421711769747) (lf 3162411) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824099) (lf 100066832859176) (lf 12550824099) (lf 12550824099)) (lf 5167996997) (lf 15504007363)) (node (node (lf 87046200935750735069642768) (lf 3490133) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 3825541145) (lf 128657088397396) (lf 3825541145) (lf 3825541145)) (lf 14698569875) (lf 129207851638955))) (node (node (node (lf 756683911430455428) (lf 206716306915384) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670217) (lf 11275378728) (lf 3288670217) (lf 3288670217)) (lf 4228358177) (lf 121510733439179)) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 196625) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 9371954918371161194702)) (node (node (lf 4093878299) (lf 3391797) (lf 4093878299) (lf 4093878299)) (node (lf 103915996995733) (lf 116560312827956) (lf 103915996995733) (lf 103915996995733)) (lf 15906480325) (lf 125909249589412)) (node (node (lf 15235063971) (lf 3440993) (lf 15235063971) (lf 15235063971)) (node (lf 94905178124558541550665754) (lf 16644784248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 121510330671253) (lf 130307900350637))) (node (node (node (lf 1417373) (lf 139104060407996) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 15033475168) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 123709890978005)) (node (node (lf 1237015) (lf 3293455) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 1785873) (lf 12819226795) (lf 12819226795)) (lf 114912455614661) (lf 123710025212121)) (node (node (lf 14832345237) (lf 3522875) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579116744491030) (lf 125356540198966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972619) (lf 1071983720075411622)) (node (node (lf 88255274378863047984037892) (lf 3359083) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 16913317990) (lf 1548349) (lf 1548349)) (lf 122610110881991) (lf 69826438324271)))) (node (node (node (node (lf 1335431) (lf 9372022478413690945710) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 3375481) (lf 56628540153895) (lf 56628540153895)) (lf 1135011022027194524) (lf 53332287332425)) (node (node (lf 927837191354318982) (lf 140203706269886) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 12080021511) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 48930482233367) (lf 3522845) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691405347) (lf 13422362648) (lf 3691405347) (lf 3691405347)) (lf 129206509478091) (lf 6778806307)) (node (node (lf 12819095703) (lf 3162443) (lf 12819095703) (lf 12819095703)) (node (lf 3825655849) (lf 123158724870216) (lf 3825655849) (lf 3825655849)) (lf 5704933443) (lf 109412288176133265261609034))) (node (node (node (lf 73735) (lf 1007715) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 3539327) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309487) (lf 123709622493385)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 15301640199) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687899719) (lf 123710025162959)) (node (node (lf 120407060603027) (lf 3309867) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834773) (lf 117659019165736) (lf 33538661834773) (lf 33538661834773)) (lf 7315529805) (lf 8634112179769926238370)) (node (node (lf 1335331) (lf 3424599) (lf 1335331) (lf 1335331)) (node (lf 101717107974313) (lf 14631485526) (lf 101717107974313) (lf 101717107974313)) (lf 51132995624981) (lf 1062978719843958954))) (node (node (node (lf 630801) (lf 16711876792) (lf 630801) (lf 630801)) (node (lf 92919941079177) (lf 12214902838) (lf 92919941079177) (lf 92919941079177)) (lf 1441185969646010400) (lf 122610245066907)) (node (node (lf 46732801187861) (lf 3293449) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 12080021521) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 9371954918370892693662)) (node (node (lf 4093878293) (lf 3522869) (lf 4093878293) (lf 4093878293)) (node (lf 101716973625493) (lf 125356405981236) (lf 101716973625493) (lf 101716973625493)) (lf 5436465227) (lf 7449927779)) (node (node (lf 12013887651) (lf 3309923) (lf 12013887651) (lf 12013887651)) (node (lf 105016045559987) (lf 126458870415456) (lf 105016045559987) (lf 105016045559987)) (lf 972894631594852500) (lf 15906676941))) (node (node (node (lf 253969) (lf 69827243663423) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 15436128358) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 121510733455565)) (node (node (lf 47830836387863) (lf 3227925) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 15301640209) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 123710025179297)) (node (node (lf 2214846491) (lf 3375425) (lf 2214846491) (lf 2214846491)) (node (lf 105015777091735) (lf 16912924726) (lf 105015777091735) (lf 105015777091735)) (lf 16040845519) (lf 8121016421)) (node (node (lf 99517413499043) (lf 3539307) (lf 99517413499043) (lf 99517413499043)) (node (lf 33539064504365) (lf 139653681234026) (lf 33539064504365) (lf 33539064504365)) (lf 999917878962176198) (lf 16040943847)))) (node (node (node (node (lf 1597603) (lf 17248936145) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 3473785) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228341791) (lf 48933972287513)) (node (node (lf 401425) (lf 17249067257) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 12482723847) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377182403) (lf 69825498701911)) (node (node (lf 84628054252196339615170568) (lf 3391779) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 92484965266054652776169490) (lf 15033171992) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 120410416439491) (lf 7181459523)) (node (node (lf 1318945) (lf 3178833) (lf 1318945) (lf 1318945)) (node (lf 66524279136297) (lf 136352864600136) (lf 66524279136297) (lf 66524279136297)) (lf 14430150867) (lf 131407546245323))) (node (node (node (lf 1122439) (lf 811059) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 1106053) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 9150593986187843240136)) (node (node (lf 12013723795) (lf 3293443) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 15704342535) (lf 15906218155) (lf 15906218155)) (lf 98530627489893313900199942) (lf 140202833862815)) (node (node (lf 120409073901723) (lf 3211569) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 126455112319016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432139) (lf 6778560549)) (node (node (lf 2886000675) (lf 3178845) (lf 2886000675) (lf 2886000675)) (node (lf 101717040857256) (lf 128657222615126) (lf 101717040857256) (lf 101717040857256)) (lf 12544182333624451366932) (lf 59930565189677))) (node (node (node (lf 630829) (lf 8255266875) (lf 630829) (lf 630829)) (node (lf 97318121808009) (lf 13422862408) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 999920078253801626)) (node (node (lf 99516339626131) (lf 3244301) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 12482723857) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 53332690051105)) (node (node (lf 10805813403) (lf 3473719) (lf 10805813403) (lf 10805813403)) (node (lf 828761849185206420) (lf 16912908340) (lf 828761849185206420) (lf 828761849185206420)) (lf 6375989319) (lf 61029808136231)) (node (node (lf 29139809902627) (lf 3457381) (lf 29139809902627) (lf 29139809902627)) (node (lf 105015911276699) (lf 139653010145376) (lf 105015911276699) (lf 105015911276699)) (lf 52232641470535) (lf 139104127590605))) (node (node (node (lf 647199) (lf 1720444884832075838) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 16644087928) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235375299) (lf 139103053766813)) (node (node (lf 84022336846697872777953286) (lf 3227927) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288703017) (lf 15704342545) (lf 3288703017) (lf 3288703017)) (lf 119310502109321) (lf 141302345474257)) (node (node (lf 2080595991) (lf 3522881) (lf 2080595991) (lf 2080595991)) (node (lf 100617327796375) (lf 117660227125306) (lf 100617327796375) (lf 100617327796375)) (lf 53331750395977) (lf 8121016361)) (node (node (lf 125905692598437) (lf 3342701) (lf 125905692598437) (lf 125905692598437)) (lf 11658617006051033448476) (lf 999917328870719638) (lf 17114718439))))) (node (node (node (node (node (lf 548883) (lf 140203773485287) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 3359091) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021021) (lf 48934106603545)) (node (node (lf 1695889) (lf 141304358887615) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 1187847) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021443) (lf 139103322218653)) (node (node (lf 118209782145171) (lf 3490073) (lf 118209782145171) (lf 118209782145171)) (node (lf 797232803100295312) (lf 2064529) (lf 797232803100295312) (lf 797232803100295312)) (lf 972888033719779464) (lf 9445746397716005126304)) (node (node (lf 6375858207) (lf 3293509) (lf 6375858207) (lf 6375858207)) (node (lf 855785096552431766) (lf 128655343566906) (lf 855785096552431766) (lf 855785096552431766)) (lf 15101206735) (lf 8120770601))) (node (node (node (lf 303109) (lf 15906513073) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 3416479) (lf 100617059377319) (lf 100617059377319)) (lf 8523341871) (lf 66526426767385)) (node (node (lf 1712273) (lf 17249050849) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 14228185172) (lf 7315234859) (lf 7315234859)) (lf 7822338331541218279556) (lf 69825364418591)) (node (node (lf 32437539397651) (lf 3227943) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550856883) (lf 2064408) (lf 12550856883) (lf 12550856883)) (lf 1053955576194228418) (lf 15369789635)) (node (node (lf 53328528777241) (lf 3391829) (lf 53328528777241) (lf 53328528777241)) (node (lf 31339638497305) (lf 123159530176596) (lf 31339638497305) (lf 31339638497305)) (lf 14430134467) (lf 131407411962059))) (node (node (node (lf 40134926082057) (lf 1728691) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 196613) (lf 26940786647049) (lf 26940786647049)) (lf 1144019321196298398) (lf 122610379350227)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 2064519) (lf 15906218149) (lf 15906218149)) (lf 127007083520195) (lf 140202699612319)) (node (node (lf 1286173) (lf 3227955) (lf 1286173) (lf 1286173)) (node (lf 101716973740197) (lf 100067638165556) (lf 101716973740197) (lf 101716973740197)) (lf 14832771277) (lf 130307497435301)) (node (node (lf 11208532131) (lf 3342687) (lf 11208532131) (lf 11208532131)) (node (lf 33539064487979) (lf 15302606948) (lf 33539064487979) (lf 33539064487979)) (lf 121510599237829) (lf 15906726061))) (node (node (node (lf 1286277) (lf 140754468831452) (lf 1286277) (lf 1286277)) (node (lf 828755251310133384) (lf 1785861) (lf 828755251310133384) (lf 828755251310133384)) (lf 5570617411) (lf 53332555767837)) (node (node (lf 954848892909928580) (lf 3211535) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819243183) (lf 14228267092) (lf 12819243183) (lf 12819243183)) (lf 4899512329) (lf 12986944728738600452128)) (node (node (lf 12684894365) (lf 3440955) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835947542) (lf 117659958689846) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14966989007) (lf 131407143297191)) (node (node (lf 55528894308389) (lf 3211625) (lf 55528894308389) (lf 55528894308389)) (node (lf 855787295844155546) (lf 139653278580836) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617969311018801217558) (lf 61030076833871)))) (node (node (node (node (lf 1335429) (lf 140203773485231) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 3506547) (lf 30239321546787) (lf 30239321546787)) (lf 1135011022429913260) (lf 66526426882121)) (node (node (lf 1433759) (lf 140754603065534) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 1105944) (lf 102816082649251) (lf 102816082649251)) (lf 97926090784102505085681668) (lf 8265136760400524181660)) (node (node (lf 963870385950048390) (lf 3244315) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557187619) (lf 12080021528) (lf 3557187619) (lf 3557187619)) (lf 58829174300739) (lf 6913040483)) (node (node (lf 10671579287) (lf 3227975) (lf 10671579287) (lf 10671579287)) (node (lf 31339772813353) (lf 116561655005256) (lf 31339772813353) (lf 31339772813353)) (lf 8265082710607389065360) (lf 61030211084387))) (node (node (node (lf 1351813) (lf 1153052362329948336) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 3441023) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 123709622509769)) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 1785991) (lf 4094009381) (lf 4094009381)) (lf 8412670172896167501956) (lf 123710025195727)) (node (node (lf 102815008792731) (lf 3195179) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824083) (lf 102265856147496) (lf 12550824083) (lf 12550824083)) (lf 7315497035) (lf 15504007331)) (node (node (lf 88521290514576) (lf 3539285) (lf 88521290514576) (lf 88521290514576)) (node (lf 8120639529) (lf 136353669906516) (lf 8120639529) (lf 8120639529)) (lf 8043744303020015894674) (lf 1071986469458690250))) (node (node (node (lf 900799099506311300) (lf 141303956054201) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 89462576903014139050622984) (lf 12080021509) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4094042145) (lf 121510733439131)) (node (node (lf 29139004497941) (lf 3178761) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 1187864) (lf 3288719403) (lf 3288719403)) (lf 118211393151171) (lf 8265145767599913156766)) (node (node (lf 2214830101) (lf 3424565) (lf 2214830101) (lf 2214830101)) (node (lf 99517816152213) (lf 117659824472116) (lf 99517816152213) (lf 99517816152213)) (lf 15906611405) (lf 1062975421309026468)) (node (node (lf 11476983971) (lf 3490145) (lf 11476983971) (lf 11476983971)) (node (lf 94905178124558541550600218) (lf 2064602) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 990910679573217476) (lf 139104127639757))) (node (node (node (lf 1679517) (lf 1153060608667254972) (lf 1679517) (lf 1679517)) (node (lf 32438747504683) (lf 15301640197) (lf 32438747504683) (lf 32438747504683)) (lf 13624713411) (lf 123709890977997)) (node (node (lf 30238247673875) (lf 3326223) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452267) (lf 1786001) (lf 16040452267) (lf 16040452267)) (lf 119310502125765) (lf 141302345490653)) (node (node (lf 14832607389) (lf 3178813) (lf 14832607389) (lf 14832607389)) (node (lf 105015777091763) (lf 126456051843126) (lf 105015777091763) (lf 105015777091763)) (lf 16040714443) (lf 127008761233574)) (node (node (lf 95119098552483) (lf 3391851) (lf 95119098552483) (lf 95119098552483)) (node (lf 4094124085) (lf 139653412798566) (lf 4094124085) (lf 4094124085)) (lf 122610110881943) (lf 69826438291535)))) (node (node (node (node (lf 1597575) (lf 17248936173) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 3408249) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 66526963769429)) (node (node (lf 1187857) (lf 141304359002361) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 12080701492) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 9298167940976408625308)) (node (node (lf 48930482233365) (lf 3178785) (lf 48930482233365) (lf 48930482233365)) (node (lf 3691405331) (lf 14227767320) (lf 3691405331) (lf 3691405331)) (lf 120410282221763) (lf 7181492323)) (node (node (lf 14966579351) (lf 3195211) (lf 14966579351) (lf 14966579351)) (node (lf 3825655833) (lf 125357748158536) (lf 3825655833) (lf 3825655833)) (lf 5704933395) (lf 109412288176133265261609002))) (node (node (node (lf 188423) (lf 1007699) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 57349) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309471) (lf 136904298930389)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 15301927012) (lf 11879686315) (lf 11879686315)) (lf 47834057990211) (lf 140202833862871)) (node (node (lf 120409073885339) (lf 3457325) (lf 120409073885339) (lf 120409073885339)) (node (lf 29140480991253) (lf 14631108648) (lf 29140480991253) (lf 29140480991253)) (lf 6241755205) (lf 1876069)) (node (node (lf 2617548835) (lf 3473751) (lf 2617548835) (lf 2617548835)) (node (lf 136901614297269) (lf 123159664394326) (lf 136901614297269) (lf 136901614297269)) (lf 51132995510293) (lf 1071985919098699946))) (node (node (node (lf 630789) (lf 140754200232120) (lf 630789) (lf 630789)) (node (lf 101716705222823) (lf 12482723845) (lf 101716705222823) (lf 101716705222823)) (lf 1441185969645944864) (lf 122610245001371)) (node (node (lf 83417800140907063963435012) (lf 3326217) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 12080783412) (lf 3154468903) (lf 3154468903)) (lf 7896134315035445444742) (lf 9371950412022486253726)) (node (node (lf 6241361941) (lf 3359031) (lf 6241361941) (lf 6241361941)) (node (lf 103915996881045) (lf 126455917625396) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 7449927719)) (node (node (lf 15235113123) (lf 3375461) (lf 15235113123) (lf 15235113123)) (node (lf 105016045559979) (lf 128657893703776) (lf 105016045559979) (lf 105016045559979)) (lf 990909030104334484) (lf 15906676909))) (node (node (node (lf 385041) (lf 69827243532351) (lf 385041) (lf 385041)) (node (lf 58827026554915) (lf 15704342533) (lf 58827026554915) (lf 58827026554915)) (lf 14161600707) (lf 139103053766869)) (node (node (lf 47832447000599) (lf 3277077) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 15302008932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125705) (lf 141302345490641)) (node (node (lf 2214846487) (lf 3408193) (lf 2214846487) (lf 2214846487)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (lf 8781650092566125297862) (lf 6913040457)) (node (node (lf 125905692565667) (lf 3178861) (lf 125905692565667) (lf 125905692565667)) (node (lf 33539064504349) (lf 16913465464) (lf 33539064504349) (lf 33539064504349)) (lf 999917878962176150) (lf 17114718443)))) (node (node (node (node (lf 873787397950718084) (lf 17248936113) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 3506553) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8523341883) (lf 66526426865689)) (node (node (lf 663569) (lf 141304358969569) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 12483354682) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 53332690001951)) (node (node (lf 84628054252200188107210760) (lf 3522851) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12282405043) (lf 15301640216) (lf 12282405043) (lf 12282405043)) (lf 129206509461699) (lf 7181459491)) (node (node (lf 2214846489) (lf 3211601) (lf 2214846489) (lf 2214846489)) (node (lf 66524279136281) (lf 16913072200) (lf 66524279136281) (lf 66524279136281)) (lf 14698586323) (lf 131407546245291))) (node (node (node (lf 1237127) (lf 679987) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 139269) (lf 26940786663461) (lf 26940786663461)) (lf 140200551833775) (lf 1008925627905638600)) (node (node (lf 14161207443) (lf 3326211) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 15704580202) (lf 11879686309) (lf 11879686309)) (lf 98531217785703672605851654) (lf 122610245099727)) (node (node (lf 120409073868947) (lf 3244337) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 128654135607336) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13758980293) (lf 59930162274341)) (node (node (lf 3422871587) (lf 3277149) (lf 3422871587) (lf 3422871587)) (node (lf 136351858475188) (lf 136353804124246) (lf 136351858475188) (lf 136351858475188)) (lf 12544200348022960848916) (lf 1639370194458083372))) (node (node (node (lf 9887797121271134814212) (lf 141304224653533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222793) (lf 14227767301) (lf 101716705222793) (lf 101716705222793)) (lf 4765294659) (lf 990912328639266970)) (node (node (lf 117108525670547) (lf 3260685) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 12483436602) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 53332690018337)) (node (node (lf 10537361557) (lf 3506487) (lf 10537361557) (lf 10537361557)) (node (lf 846776247694688404) (lf 139650057355316) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731143) (lf 13208364209366475784230)) (node (node (lf 29140078338083) (lf 3506533) (lf 29140078338083) (lf 29140078338083)) (node (lf 105015911211163) (lf 126459138850916) (lf 105015911211163) (lf 105015911211163)) (lf 52232641470487) (lf 139104127590573))) (node (node (node (lf 647215) (lf 1720444884831944766) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 2064389) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8338874188302428700867) (lf 123709890928845)) (node (node (lf 84023517438318590189256710) (lf 3277079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 15704662122) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119311039013001) (lf 123709622460577)) (node (node (lf 4228112411) (lf 3547567) (lf 4228112411) (lf 4228112411)) (node (lf 105015642742935) (lf 14631256122) (lf 105015642742935) (lf 105015642742935)) (lf 12396576851988690042896) (lf 6912811049)) (node (node (lf 125906229469349) (lf 3211631) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665325) (lf 1777753) (lf 16040911055))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x351e31b88549a8b00a40128d3a987f29040108c3e9a870edc4294d4183fe1d2a69fc6bb190534f625280729a77164c2de4d39863e0edc1c14d379082252c5158a069a6b1afc29086609a6712642e74d318fbe01ca697c7fd111d34b626985fc9a57339c4a54d298c5a2152693cc1b0d7217da692c63310a1348e61b894a9a4318c444f88509a3f16740d58a6b10fe18a468ec6990bed346e2ce86290d6e17da68cc6c30bf9343651f8a37109a28544668a2910fe21f42b08d0c9a2f00a40128a15142e23344618a29134e16f452f859d0c5217dc34c86b710fe2a0a687c59f1a1d3456681833a9a270fbc1e54d118a461982687c66d0cb534363f8808092ab232c4aa4d0b8d96201404a4d098fa620ca683ca4f1a0b0cfc681c94d1186340650b884c99ff0c7c1da838499fb23244d64cfb8b7a33e64ee8a05135533de19f8cf5935a33ce4e8895299e3289c4d34cef877621524a8cc6712a133b62ce862919d717dc3568a6699d32854673ca2b1451339636085fc987f21ac1f488690d0e153c61f4ce38c6e2142670ca29119a337e50a884c99bb0cac194801e924f284c4934963919a258a66dc30d19b3009c012833e99af13346604cd58946142a669c0811996239a668c8af121604a2667c7c910d1333631c8850999722cc48681289993178c4428cc7936a331650d8a2e998713343b7498f9426263a660c59d0c5617e265fc7230edd32f63fe883098ff31fc4a64cbb863e0edc1c24cb98c6232de4548850996b1334319876f108617e2659c911126728044994cb18a9601ca64bc541192d32be2ce862d0bed32b61858a29145e2334462894b12ea256c19e845502260d9a655c4610a5a144424889951446260a654c74d0e9615343eb8072994f1d343a5854d094d327e2b98c9e994b204c2b9809499470a543db4ca18fea1eda4f6ca2b13d9327e17a8094993b22744464c9b88fa323e397801e990b1c443cd4c3f857a01ca443cc3f17ae2f6c42c8bdd190a30bc6478887190a30fc5eb885917ba2f6c5e28af3156629b4203840500e6326c32e85131922225264dcc3f17ae323c443885917ba0f6444a4c99851e0faa647cc3f17ae2f6c42c8bdd15e62f144438ab318be10ec6394887987e2f5c42c8bdd15662bcc5e28887100a317a443cc85187e2f5c42c8bdd17b62f145798ab3191e221c648856f0cba0f644354c978a86219a64ac84707b6196a647cc3f17ae21645ee8c8d17b5321661f8bd710b22f745ed8bc515e62acc536867b0cfa01cc2028c85192232546478890992b317c3258c93850a0f9a648c43d08760252647cc3f17ae2f6c42c889917b93216642832f156629b4196801f108e30fc5eb8bc517b621645ee86c50a3a19841ee8c8d91322242642cc3f17ae2f6c5e2867b15e629b433e8073080a21645ee8c8507c60af4645c89910d1321661f8bd7178a2bcc42c8bdd156610f421d809518be3212644c72f1091321e3948848990b2f6c42c8bdd19072264640c803111931fe5138a1698fb03ec07c8c7898f72c740698b5293cb28144f24c79842e0864610cc21001531de44c888c98eb031c2dd4c739132223a638c33b03b61d3a637c5b909021d22625c43d0d962252623c5a3109130fe5ed8c3f188e0a4c14a828d15e62acc5368c4b178a148c290851b1892007c04a8073027e0cbc33e8c6a98db031c19f4c6b87ca066432d4c69827e196a61fcc47052a2acc5368c3f18922f12633c8c713b9319607b836698c708541b24c5598b226c261fcc4705260a345798ab314da31545ed8bc5027a04fc09b8095187e30b403987af0cf615d432c4c618bfe17d45ff4c55988e0a541468bc515e62acc536865f17b6315433e807298bf1b1c362809498bb230c4a6833c98b71cac4244c59919a269261dc00b03d230ea62ac67b0cbe31262d685ab003d311e5798a6d188e3124421884507d231545ed8bc5080e101432f8c578cf601ca62acc471892211462583e89893311c5798ab314da2f6c5e28c490a46312c1f48c51865a0cbc00f4c4b97b6101c6254c498f6a30b4203867d07d2211c32f4c4795e629b4623816118962f6c6168c48989f1ec43db82c90a8601ca623cc4714da2acc627832d003e2f145798a6d026e31046168bda989f29b45598c3f15e60f8c0c88c4f0f621edc2a18c51003e2f1409b852100e602541638c5385e20762628c5231789313e0c88af3156629b417a80950ade31245ed8bc5026e30b2626c20d03b60762625caf314da2f6c5e284050a3601ca624cab314da1ed43988733003e311e09f8bc4988b239c46dc05f1166236a621c22905ed22b6456800a98831cc429187b4987f1cc4399801e987b002c61dc05f115a288c46c4c39942a30de5158956986b225c4464c338fb601ca618c7d900e530be44c886a985b1f443e780729857148436286589853211460a4c27885621f2612c4cd0be9308e28e847e984302044588a2511cd307e4738080983b11cc23787ae9837169c2d4801e983308943b74c17899a3056115876e982703842ea4c1187622c72607cbff109930361cc884c981707fc3a64c099802300c1cc81ff180f0ebc5964c05980a2edc3108b90980b182c3078b9498070e2c1ac8c0187320e945a34bff97fe30045d1860b174d300630b8605176d2ffe5d78bbf0c022f625fec02d016a057c0a0808300e5) (q (ReplayFast.packedGroup 6 0x351452f867710da1ee43e4874114dd000602b80f714a6354453d8ceb01da00044598a8291cf102c2048c309167009c0128023109a285c50f88c3119225344d389d9120e35140908a5f033a06ac53588b30006293c19f834319b60c2441e83ed14ae29fc44d8c3e9167290451c8441087e025435d88a1111a15a4383868114fd00066a88a7b19d6009c0128023109a285c50f88c3119225344ec8907024206ac5358001067e0d0c66d8309107a0fb452b8a7f114e30fa000c023004a33ac6a88a7b00ae213450f88c9120e04840d58a6b142e230c4d38d4514be28544668a2901ee294c0768a390042293c18f800114e6000c20b887f0d32299c2cf866d109219643918c9b14de03843c085d30c6a296a001c31f148228e40108383076a292c02687870f06296c53786350b1a3352000cceb00ae354453d884d142e230c4d38d4514be293c07b8a53063e28544668a29140e03d40768d0d11ce22cc4a280010006105c43f85df1082299c3868a378b3e2122001c31f1b0d00065278a53063e000c000831d0eea107c537887d0fca299c53b859f089b1c9442440579aa229ec1d8805701da33ac6a88a7b089a298a47cc0e1027e0312226c84d106e00a40128023142e287c46188c9134e241c2de812114be06ac6768a6a80af03b46758d5114f6298c02b83ab004e0094011884d142e287c46188c9129a241c1a1833f0242113441f81ab1a2e29aa477c027004a0c2c68248b783fe1c942c0c7c10e95015e6a88a7b0762298c67580ed004a008c02b8581150635ec090819d035636822c0c0571aa229ec1d88a4f11de294c18f8a6319d603b401480250046000451b884d142a285c50e8a1f119a230c46388c91452269c4c98907024206740bb81ab020229ac47e88b711d234345398d1f14be17046ba85bd0cc618bc2c88a6714b61ab46d640579aa229ec1d88ceb004a008c02b8a831af604840d588a114d5015e6a88a7b0762293c4778a53063e298c67580ed00ae28fc01480250046000451b884d142a285c50e8a1f119a230c46388c91452269c4c98907024205dc0d5810114d623e447e88af116e26744748d0d14e6347c52f8d750b7a18bc379859114b617f425884eb0b02156e2ac855a9a3f06ac535859d1a3e18a420b85f707121ad46934d0d863e343420b8d8787060ed46dc48ef81da33ac6a88a7b01e6361c4774da194d6213468d8a5f0d6e00a40128023142e287446188c7134e264c6e38da091df0e7c5318029004a008c4268a17143a287c46188c71192269c4c98907024206740d58a6b11de2a0c35b8d1b1b42297c6e3c62f0b7a170452d85910cc636b62fe8707096215e427548ef804600941cf884d143e23244838121035629ac50a88cd1452255c53184251a2e20fc4774d879aa203cc67580ed14f60e7c5318029004a008c4268a15142e287c46688c31192255c51489a7120e04840d58a6b1b0e18a452f85bd107e23bc4508a8291df28fc51b842510fa21fc1b285610d520b744e388c1810223044774d878046009453d839f109a287c4648907024206ac5358a171186269c50a88cd1452298c6d08a83084a361a45dc8eb1176270c3544da19a3635d452f4d87835629ac6ba8d1f14bd35466e38d5101ee294c6758da110a2009c0128d87035629ac31b8a5f1a86293c6a289ab135a231c46489dd12a60d0c19f83ed07de0c2441e8a7f14ae30fe5208029004e008461f886910d6058c3dc854f00e61d043ef8a6e9b0f00a401280230242240c46189a71a86293c6c383ed14fe21ac33185c11b5a297a6e5c8450f6135ce2d28d729b9306ac0904d519aa2371e6d08da29b0336042e04dc1934e289c4e54d5194c633ac0768da11b8218c43168a6b14be371c20b8dc91aa22a0a6e4c4170052009c0128023035610940908a53120634e44618a4f129a269c19f883f0b79371e3188a6b0c5a297c0148025004606ac0908903120a230c46289a712f2170422a866307da21ac53f4dc588da13626ccc3b710a935d601480251ae933ae6cc8cea9b87100c4364dc19b4221426dfc13f07d536f63ea80729b7723345148db590f61f8c4184ceb9b6a29ec53180ed0c4a187c52f85ff14d616746754db98efa292a6dbc7c1105936d66d08d5c9b671fbc43d4d27948228e401082330462349c04a4db1877221526d7cd7d068536b633b8a669b571f4c6d4c4a30e91369e3ea883298671f646194da5864e0f926d1c38b10a536864518a7e9b3f08ac3b54d9d864e10e41f24d9b8d3a21fa6ccc5ff0c26183453d8cb714d5365e2b988309b2b1b246c9c811111936463918d8f899a1da26c6c22b19fd362e43d8d8999ce27226c3c027004a008c09083431b0b35dc4814d0b911e342c4484d8385e202526c0c9a90dd635fe46289cc98b331645144d7d9aee25da6bdc9071192287c4264d798d421ba42adc55b10f535de513894c9aeb16f42c88cea9ae71ab42fb4d71944e27626b7ca1f1adb27444834cc5998a21f26b5c7e50ebd35a624f85ce9acf255c6b2ca2b12e9358e4628a189ac3066422582ed07d1242e511890a9abf286450d89789abb17fc4284d5b8332112a6acc87f0ac221f26abc66307da21aa6aac5a50d82196a6a9c32107c92436512890c9aa322443608a669a9f18e442a4d4b9a96252a6a6c5e30abe21ea6a5c8cd145221fa6a4c40307c9) (ReplayFast.packedGroup 6 0x2bac3168e6515ce039c00d80b9016a149c733874113ba231c4d585c10cc6197c5774e67814e02943dc8e67160d33ee05380a5160e33ec3dc8e669cd71cd44244cfb818e090457f87111cd633ec5794e6b960e3a2c735497d946a1154465c8cb12f93a2e57f808700ca0184522885d15be2bbc20180eb01ca17242e1801b016a39de293865e9cd72c1c45182411cd628a4466894b1d16214a735c061148a39ac73b4e8b87da031c1c5835306862b5a735c737014e02943bb8afb1cd620c273bcae30c7203ac1a988529cd739443f18b0b0d3a21ea67dc5ff0c7618dc5718ae70b26122c67d87408483076c72088c3120625644bb8e8b160609047478ad303ce2b5c73b83211cd60d6273bc1db1d1e2b4c0f38ad7159e2b4c56f8e77018e3a5c57581db010a020c0318061075a3a6474180ed01ee0d6456d84130706112474dc89710a53a5e2ff86310c662bcc5718acf1d2b06ac02383ad024139de0ed835d06c20c2418f83ed15b60e5420c8365047e114456781ab1d062bcc3188aea84833a2c5818e41118625641c58e9515ae0eec1db8ad315b639dc56f8419062609041b24e779d162c0c72088c312b23a5456b8acf076e2b6c1dd8ad3109e0e2c48181db064239dc57580f71d32031c74b835e9d3317fc08e811b008e06ac571863b15e53a5e39b80a5080637b273bce41118625647458b031d2a2b5c1dd8e7715a53a56427838b03b6029405081e715a60ee41328adb159e0834185836906ca03dc20b842515d62c2c71788909d2703dc5674e9186260d9a747c0a5014209aa746c0a501420ee41354e8b8bfe39044618a1703b60294050878315a609ac744c38b10993a1e33185d69d0b16644564e8386120c7c56d8e8181ee39fe20c83669cbf0c7c56d4e419c822b4c72f8e7d8f062c0a73dc8a710dd39e62ca8597187930e661c83669cdb0c8c192801e9cbf390456981e715ae28244d381db0e7a39b472f8aeb1cef18cc73a4e5f8bfe2bfc72f8ae70c7239d63c28ae29ce7228c4294e7192ae28ac4804e5f8e22164c72f85bd018e0d72736c3b715b61e1457186390c662b9c57585931cd939be05380a50f7220ca736caff0e2217fc2de8e5f018e0d7c7308adf1cd7100c5834e69814e0294733c8a31065398642e83131081397e18483211082217456f4e4183b602940508e4115f6397c581826504d60834115838b109e0eec56d8ad706163982732c6330c5a2b8c2458ae69cc7141431f4e6195fe1cdc05380a51ca220c458587e310b21094662c365198a256a72fce4115f6076c05280a1010a018c132820d044a08ac14c826b15fe1cdc7288b0b10b20e2c56d85ff014e0294042808300ca018c4268a15119a255c514844b084a0d9443e830906261f8c56f882d10621f8443083e29cbb10941b544e38bce138c08e4e5b834a033c08d48b1944a22c272cc0a70142395e2668504988b31140404e558962179a729c0f70bcd394605380a500ca018c3fe8e311c9f1f8441642af855e0aa422d4e4d81ee0da2725c30b06cd39064d38e409c931e6c3cb852f0a21391e42c87e51a0d391633b8aee9c87033c19e4e4183b617fc05280a10eea1ddc39e826b16062b8c1dd86390c662b5c5738e3f95d638f65678d3b81a634ea71dc1ab0dd138e61f784549c6f19c45774e35874a38ce18683ef067538c605380a5113232f2717c6c115dd236646c805e9c5b1e045714e2b84d238a61158ada9c4f17fc3198aeb159e38962c98e2381a616ea710c3ab1099387e2f185bd115f12c42408504915b22bc4564e1d8d5a2bba70dc4b50bc5386650f8cfd0b75385e4628a1910993856069833c9c2714145714d358b4a34d2708c87d10fe15843518e0f81021fcc47689c51405220620f8880932b288c4ca441188de14fc256440f882201b42074e0d8b3e196a705c86b10d21a2c6194e098e1e1c445f587f517e1369e2c58da69c0f02f40854e05845609a2701c5490a8a1d22700c8011bff08bc3b54da189aa36826fec54f00e61a1c3f04dfb8a96129a6fcc5a709a637dc3b485fd10021ffc08480949bef007426987690ede200411a4df597a618c45dc4df38a9612b26f8c801106137be01f80430bfa2aaa6f6c06300ca029c3f088329bd700bc0188a5d0efe1e1453a8a711bd31c8c3a64de7874e379602381209bc72f0c3168bb29bc3377c5cc87851679377e3bb8779166137762fb84f30bf9315e33e8c569bb715bc2b188309bb3200c2c288309baf132c3b44dd5908617526e9c3a5109937463028d449b9f0c0c4184dcd9066371e174882898171c8c6054993940a264a6dcc6b5099217ea6d6c4cb1b431ffc3b44d87841a1dca6bdc4b10ee535d63fe876a9aa31dac20c8d27841a0d9268fc42b1b35345e6788a169a1b0b140394d07884a21f2682c70d041a1daa676ccf10b8133ae1068384993723344d885e2987f1fdc64e4c318d3a296e212887e947f1a746cd894d998e178a4a2ca1b136922ce0008a4680af31542f14003945626c2000cd5114f60ec402b80f714a6354453d8ceb01da009c01280011072341c42688b31506290451c80250046285c50f88c31192269c4838d450242297c0d58a6b0006110421c843f14fe025452b889b0d762174446880d14ed22ce41c8835004e009442d885914ae29fc5338a771a0e00a40138403109a285c46189a713b2))) (q (q (ReplayFast.packedGroup 6 0x1982776c49d0e913ba63d585269d273a4c1b34e2f8c262b3a281cb071c5e140c04380830cee1a043674ec38c5a214275bc083151602cc0854e6795e618945674e65814e02843c08eb69c5f38bc5838503010e020c33b86810da53906185833a9c3b105c4474da581c20d7a514c6251d851a5676b88488a07019403085030d2a1adc360868e8d2b1a542818ae70d3201940308b0b1c3a2bcc347864b119a39023d4c7a907d523363e180a7014a028471487e30fea20cc57d886311462c0c30b8da51452233450a884d0eea1df41c583a515ee2b4c56b8e5f83fe09aa6d2c87b1106216c20b842515be369456d4e418b4a2bfc5858859118621ec3f18e29814e0294418885f1059342605380a5114620c2461c78d014e02945148a2d119a230c4eb8a151c522c0c4518e411a122bda720c7110f1a399c4288e411cca1d02714c0a50142185c426838b1cbe2bdc3ba878315f62b4c1348ee91c51397e05380a5010e02143e9882d102a1c8c1d283991092397c56b4eeb8e4a1d22774c84d073e2b3a773c0a701423b9626686330a113b8e31988549dc3186475f4edf84ca2b3c0ed8edd81a60cfa70ece1d0a053b6e2128a5b06ca3b66517895b9436256a762ca2f13c7286c4f14eb38f862052741c61f1d311b5e0308a45020e039a34ac50300ca018434b86ad0d29140e04380830a061b5436b863d8ce22c1a281c06500c2140c34b86b10d29140e2818ec50d3218f432086631d3623261c58ae715d62bcc3008593159e18fc4648ad7063e0c8456d8adf1d62191c74148c987160c242c98e2701a626944d688cd119226c44a98eb1067a2b6c1938eb28c8f26e44e8895e8c7b191c04180870a061b3c3258ec50d32198c31e4ed78032006c39a4ec19366289c504463d90922bac5738083151618f458188971d82316c3918c8f15ee276427080c510a62b3c08880d3076e2b5a760cae715d62bcc3008593010e2a2c760872709b618fc05380a1159e14140d584810b723b564d388c313961b92760cafb15ce2bac3008af71da63b045714ed38b2612d424585e318aa16e2760c0a701423af423c84730a093af605380a1010e2a2c0328a4509b612b42824eaf912e1de44298ad31d5e0eec75e84e08c7b2b9c5758af30c020294050884b0c7a3b046e9884d15ae0e2c1d7839915a62b6c135826903fe08ac7644ec18c02164c05380a1142a285c46688c31362269c457c5e3115e16e2647ca8b148a1cb464745038c8e2b9c57585930d32198c05380a10dda3b0458186051d9a213450a8a17119a230c4d889a70bc638ac2dc84b10902140c5678ae31d62034c25a848b15b62b5c57d8af71da30c7c767c72310913b361d88ace9d9720c441987fd0fa63b2657d8ec78eea2bda762cae715d63b0458186990cc62bcc3028acf1d870ec40d5884d0dca35fe6bf8a189d833b04377c6ef10a1015e02b8e2a9d83021c041806500c21b5434b889710a13afe0d586e49d7b2b5c75dc0d3159d3ae63c38ad29d6f142c5714eb580062852759c3ef15bd191e3238aee9d6303dc2f24db59b6a0cf2757c0a7014a1fdc3e1882e9d5b122c2dc4eab8fc620b2753c6b10e0d13962c985b889c32b3c120873709ca138434c889d1ca2214c4488afb0716105c3bc8ad307720eec56d8ad701ee0c2c19f8d2306cd387e05280a107723812270c4e509c218e45738593159e090439b85ff113a39444298afb07161de456983b907762b6c56b80f706160cfc2f28db58006252a272c4e10bfe18e45738b0b0c762bcc34e84e515fe216405380a5160e228c6da48c78fc621ea462c5ad028113962c980a7014228a451788cd118a26944da8e1e89c327641208aff0e221cdc2ff8ae3118e2b9c31b8af309c2164441b87770f0a2bec5698e671ca22c2c34e8ea7145223344e489d70e82120427285d71d53198c3714ea79d560ee475444e78cee1962270caff0bfe09044638ae70c6e2bcc56787110e6e1ddc3c28afb15a6394458588590d3a399c75388cd1202275c3a084e109ce178c4da88c5145e3aac1c58dc89d570294050826904563aa66188ada9d4f26c450385e5108203b407b830915b608ac4eec3b90709231e3888593091616f44d588c713ba399c3a049d993b22b3a752c3431d470fb443649d993b22c1a750c3bb10a539be34e8b0a9c57164c2dd41a183421ba267dc0a501420e2c1cf8e2a93b3276444c873719f627640308a451cdd3a7e3ba8afa9cdf21ac2e480eb01ce006400d80b9064a2124728873493b327645774e5984621dca709c2310edd33e605380a10f0a384a4eccaff0e22090467d8e6f1cb23a7c06385ff010e020c0328061148a21ac33185c915ce039c00d80b9016a149c33086d513b22c0c732874119f2170274fcaef1d3b19c44354e5995de229c4ec88a3160527662ff8e5913b2230c50b8e998762213272cc84b1cde090457f8711014e0284043808300ca1d043ba878109022bec5718e590a0a190436a84c70b92170c29386589cdf33ec2ff808700ca018452287b9160e39bc45188a716062bcc1d881ab109a286446289cd10da198c2e4868f0dca039c32085a50d32006c05a8e978a4e1982745c89910cd33ee67d8b0307da031c12085ff1d162b5c1d58e8f9a060d0a745c35706a60294050878304d62b4a67dc0c704822bfc38885ff010e01940308a4519f6) (ReplayFast.packedGroup 6 0x167431685d29eab163c2a388669a0f227405280a71cd22bdc418889d0ffa2bec68388509ea302546488f509ea72a7c5b0809508823d46365889098bf1ddc74587d9100a200c3fb8a5d154630cc0b08c5f17253d3e56180949e9b06542fe4f1b9e3617f27a5c01b003a3c6262fcc5f1e93196c32e847b0a4d3d0e387871117d13b060b0865e9cc339847608eb091cb288c4724f3d8eee2f2279cc46f0a4d3bce5e6863917253bbe016816b18653b1e4208ec10bc5239e53888e716a938a62cf8bce936b00b401885d693532c1c457c63d16062bdc1be85db15de140c05380a10cc619c433b8af317fe2b9c2c98ec715f61e045718f231c522c2c3f187f50d3a2bfc42c887b145e286c4d489b5115d3b1e31e8eb39d8e2c0a737c08101fa23ac50088fe9c4f0c3419d48cd88720e2231ecaef160e19dc573863d15f60df47348af7119a3abc62448cd960e228c31e8eb29193227442846d7902a20b231ec6d70a062c1c31e88971cc518f636b8aef160e232432786770c7a2bcc1be8ae716161a7446648c995de2c1c33b8f390c7a2bcc36b872b06fa176c28186631092389c29186611e823bbc1ee885f1de621444298e6f1191389e57386010e56176c5228a8b010e01942568cdd15b639b456b8f3d0b26029c050850b0a0a389c2588acf134a03dc51589b10bcd39b65228a8b1cd93cf626b8f3b8fea1da279cc6d71b6f029c05287f51b6d3c9e31c8f108c7b18f45774ef7943626a21f0c3e11091398e403888c8daf1b5c624c907160d276e7998ade920f228c42846d786fa176c57780a70142291403286d70e5a1c8c58386710cee12b47938e628daf1b5c58348c39436276a36bcaff06fa176c5778a451516019433186710cee2bcc73488a31ca22bdc4298b0b0d3a216446488490b56312425686d719f2306456946d795de19c4579837d0d3a19dc5738e290fc6164c2ff887b096225321becaef0a06020c5458aeb0b4a230c2fe89071092381c1be86d70ede2bea36bcaeb0dae2c0c77b8f391a0e2bda79ccb070dae3cae7348b029a0f18cc647c77715c5241e57585030dae2c0c57785a5118617f477b863315c6241c57d8d07191e1c9c6284d078a062bbc57585a50dae2c0c46185fd120e2bec77b863315c61c946284c8f8b4a17f44838afb0c662b8c0418a8b010e01947a4810b1e9631463bb8af6920f021c0328c8f0e563d22461caeb0dae2c0c77b8633160e2a2c04388c308f2241a461cb0715de2bac2d28503148a2a2c4248f2b15b63ce43308f4107ba0f846288ef309a62bec46187c31881230e5858aeb15de2c1c33b8ae70b4a19c45798aff10b21f944618d069e732bac58386d716063bdc3198a8b010e11d4483c90709b1241650d89049e573cec7958cdc9def1b5c5818b0711463bda795c4750cc13bde36b8851160538461de88548f5b1eb433046d78dae2c1a50cc62b1ded269e3c08af68daf2bbc3388af30cee2b9c30b8aeb1e9a2c2c2d285030dae2b6c4d385fd01da3d0c79583990ea62a1c04b808700ca213450c8a15143628ac51789571e5a0dac1b387e305ba083441c83131c221dcc56f878d1dea323a795cf4d16162bbc3388af315b6169428189a70bfa03b47a1867715ce185c04280831d66218c2258399109a2854515895706ce0c4c7958ade9dd70c2c1c98c3892c325fc4b049a79e9a241c57d8aef0ce22bcc33b8ae70c2e2c2c04280870cc638a43f188150f8610941cc884d142e28645138a1b134e28bc43e88370b721dd42408eeb15ed241e57785a50a0602140318a451516021c03284d31e4e21246288f410cc2149c3e187f50f62075414b46d795de2bac2d285030dae17f42fb890709a633744248f278ec238a2483cafb1e9a2bbc33886771096169404280870c8a131466e8e29109220543928ec68daf2bbc3388af30cee2b9c30b8aeb1e9a16945228a8b01da041c36b8acf1e723cf475988631d060ec40d58a1f13a2241c08d80d315ae0c7c7934f3d95de169464784d31e793ce6575810715de169479c8aeb10962bbc33886770b4a140c2fa8645020e029c0508afb0eea141457b84971e953d365838ecb91323b2a7a5ca451516007c66e8c869e93006c05d8e969e2b1dd43bd8af715c618ac78a4f4790b221f27a2c7ad07d53d0e2128ada9de7140c77988909e83020c0308f3f8182050279ec84919bb29145458cdc9e77020c03083270656050279ccc8f10920df43b74f378036134c08585fc9e6b0c7c4244f33864e2122798c48b0b813cbe5228a8b1cda2122796c367107221f2795c0831516042c7038f2981760f92793c84906be11e40e6801e9e4b06ac3754f2391323c863fe888c9e3f27944db4f1d814e028454580870a12142c24a84da9e37136400d801d08f23c6619888489d67029c0528085010e38a475988329e2f08943b54f158ef63c445714f1386f62122788c0a701423352787c4b10bc5345e68b85b89e1b0c944244f0b914e1c22734c7d31cd13c262ce85f49e0f26b4679ccf306793c1620f887c9e0703dc1cb8eb1084a191c1b345af803200742d74f0187de0c3419e4eff87da21a277ec36718fa0d92474c8e901013bee3e98c8a9d97029c0528eca99f70ecc67d8ad29df31dec7188afa939f27444e74ef78b3a309277ac01b027e3a5a779c899160d3bc63fb88949ddf211c2918c4107c2)) (q (ReplayFast.packedGroup 6 0x237c02f400b917e002a45ec8bd001522e645c800a916b22d40054ca38e66328a4abc39f12ad32b61c88cac9fdf1cb47764df9802e37e26fbc0171bed31f601b8c7c98f300e463c4c0f981e2f627b7c0431edd030e06080c29e6f005c79b4ef58b5a3bd27e7c7251f9d239e3e988e69cb70e8c72d4ded814a37b268fc85b1a3d35ae38b8d6a9ec7010c7b14f7986523de26a4c3211a9138063978e0091df0e4c4774dd38c16374a652c043194903fe01b80fe99431cac65042ff813a0bfa0d6c09b0359036601280d881b7009406d4c2790b6309a0f5c02703d507b601381ec820300dc08040fd806e03f210ec0390439086e01c821a843f00e410f44bd807612f2261c03b0985130601d84c0897f00ec25f449180521242655c0291955123e014848e9f631cbc60c4049804601222bfc09f0afd012e011804a81af009406b4f3985723ec262fc0a718bd37160218dc49bf700c46fd4df3806237ca703c03f1c0d136e02184da89af010c26b44d980861362255c0310955163e053858e81cb00b407240e9805a03a2073c02d01cd0c1e0528306835f028c0d741b1814606c2026c03d009906ce05181b2809f00f40274c9f8086327a085c03f0215043601f810c822300fc088410f807e043a11cc041047108d60208234894f00c425340eb805a03aa105c02f041508ee020823a846f010411b44ad806212b2254c031095112be01884ae841300bc1044205805e0812103c02f040d080e0178202936314fc79c4411806210424abc61301ee213450a8a2b12ae26c47f6c36b06ce083441f8e559caa1dc27f5c1ab074611527f4c16f0d2e3f9e0388414987330e44264fe589aa1dca7f1c7c310d13f862ba8567106115a6415856910653f7e39587729fbb1dd45d54fdb8b4a17d27ecc39118c927ce50289f29faf09542824fd58a8619723cfc79f0e95253e50d894e9fa71c8c0fe874a93df289c4f74fd189421d427e7c7cb0f5e14fc3a44fcd89a618fa7e5c19307c93f263e287c700e53f1e61688689f8b0a341f148e591ca02027e1c2bd05313f0635b88909f7f1d741b242dd85be0b741b24fbd88663eee351887e9f333e643a848bb91760202470c05f138a23827dcc84707c93ede4158549106122c6458800a930f27144c34f839f061ba26e5cdcb07c53ed616982d106c93ece41f8eb0930b28944c24fb1839208227d7c66310d93eb60e881cf07c53eae42287250e520a641f14fa98fc63e9e25887689f4b198c3724fa381ee2c5a7d0c3e7065a0a627cfc7e510f53e7626285f89f370fb47ccc1db06753e5e24b87489f2b0be410682689e530cbc7944f93898a17d27c8c6c111293e3e2d288489f1b240408f4f8b9ade047a7c4c26d07d53e1e5d18613162d3e163bd8b8e9f0715e42844f818b0a14127bfc4a10e9136f61f583e302c2313a34ac7d71b79030e06186949317288c4c54f7d84560e027bdc31308560f327bcc23107113dde2cf867710d638347bac6590592058464b8072888f06540cc8cae888b111c04784449acb0e5c0d58eb108aa35944d84f738d4e21fa709c72f1c253dc607b86110bcd3dbe26b85650ae620b27b1c437193d345641c8d149eb71a2c34480729eab1a1434380729ea31a6c37485570bc53c6e0378071081937be0cc84489a4318042724d0b86ba0d640b580e6994f329c683c0310e99317e2a4858e935b317c55789ac99e70e54648c313183710641b249ad99e6341c44e8d0b19e622746928d07135a2014173888d0d6e3d6a504ca09108126b66838cf3113a349404a86cb088222346908f5519223d8c7a8889d135a306c6838d2510a60ef478d87d31bdd306e4218853077629445aa8c1b0fa63db60f9874a9ec7227462f89ad1ec6214c1dd8b509e37322c4198409060d324644e86cb032a11046838cf319223d446928f1b0bfa136423c88491eda322c1a288529edb1f4c42983bb1ebf37846f7cbdf172e1dfc59d4c5f99e6341c44e85db0d821694448888d187e37bc40280950322065432d86610bfa19ec7af49ad9ea233cc44e8d251a0e176c19989ad0d821694448888d1bde324440280950882065478d49ad86663d4444e8d25135a3db400a8017147a2adc3e9885310a2219c645862d0c6205bc6fd8c5f080a1a3c3a885470406096c4194f6d99e6341c44e8d0b1ea226b46798d071922317c6458f6b8fa62f1a7a8ccf31a0e22743fe8f2310a2223c36585ed0ee2360e0208d82935b22747618cf3113a341c4d68f511ed320147b3c43b111d3d465578f50935b33cc44e8d251a0e232462f8f630bfe18c44358c8b0cc6153c429858f07160ee47b289ac99e71b2464149ad9eb22abc19980950d9622440ca8f1b0b222e945c9848b0eee16e45c28b21135a034c1f78cf29ecb0c0c40288309ec7232444e8d251bc21ff4791888f0bda214c3b487710e5e0104178837304693d8601680310ba93d7e23a85269ea72abc04a4d558882224262fc89d1a0e3d4c401833310a218cc3188f551ebe0b2443287d3081a05846aa8bc70ffa317c5e44f5f90ce20cc0b78f5d858210327aac8191ea93d4e1f68d07113a223444786b70d921b2c42988510bfe18b43198f530772110c1738f5b905620c43ec858e9ea70e2c19983bd06c610fc7a98095061a2a8c5598a93154e2a3c02381ab01a604846c2833c9eb30c341858b609eaf) (ReplayFast.packedGroup 6 0x107c1f7887f145e28d44a78d6311964264391909b074a38d4426845303b609243a684a32041426e1f78b4107421f4c71381db0e9542661f78beb167a0e9471a90978492114a84ac1db0ea1424e1d4884ca1231c8c6c7876909aa380c845508f8e9a1d24846c2c70405422e3e988289c07380c2c7508987ea42160f1833aa0e73b0c4c5c98b20e642145e744bf8c02164c5178a331dee251425f891ca10b2f445da8b511a9640c48428bff21060c345d28b37179a2f2c2c983a920d621345e48a150e46000c67385e31f5221ea64dcc9b1429421e39287c90f5e219c4348c97210142165e88bb516a2357484190311a960c345d28bcb0b2641ac5e4885307162c6c0699003145e3bdc4a785bd067e12040ed8de8a1071c943e4886710d21d242a5908182de1a3a83fc235003a071c653507da0fa2e9c3018b94a0fb18043048b8ea0f7366c7f59079919628d2839d07317a141de2bd8c44a0e72d448398bc4a0eb1f4c3a55073976a0c342d88d4b166e107c1d083ef1b3641c65178a2d146a253c4a388cb20df0cf41e68feb08aa052405581750252036447a890ea0db10ac1b3506b8e2e1f944a48a2d10f541a62b984d6a0cf1c8c3b450658fa61d22831cd4b2005418650a8ce72005417e3918748a0bb2efc82dc783166941664228382856b036445c88f683cb07941f882fd04ea0ad282bc09f01361ba27a9caef1ea512fe4e785e3097e1b8a26fc4910016262225fc4690aae16ec2dc80cd09be14c425f50558b76414e0698b18a0a3252c547504f861a2522826c8b5121d0ad63de82b49317352c4c58b509a97216c5e8498b9a962f1a25fc4911306262c456871b097d412e47e88e8a0933ff4823c9491459411638a87130e1e00ec2dc8e2b0916033425f800b1321352e8188bd11a962cda821c30d19e235dc4a4833f1c4e1c4c38a80d5019a0fd445688d92083199424685b8a07f1e0c59b4d4b883e352c547503d921a307a81dc783178d40e61d783a5165540de81b839d07522d1a81bcb2b07262cb2547c3ef151d40d642d8b7ea067216c7ff503197a22f1434e8bb4a05f0c4c1b2502d850e1eca815c5d508da17e2814d00b08f217e2813c2951b79409627c882ca04703dc2f4502196721884598501f8326050a80ecbe720371e0c5a250198d2a01cc80bc4a50e9d405617782f303b1404e1178772a0230a547e487b0a01f3f243d7500d8f6e2a0414b500b808600fc2fc5009832e0442803c1ab0dcd40162b884da9fff3ffc801c41f10fd40060c981409fff296c5b04d07805e341a7fec42b10fd3fee5c28b6f062610ac1e54ff9811e1b527fbc02f005a0d727fac7330da30c8c42446cd8da202443664ff3811a022436a4ff18b421cc44244f39832e043279bcf371e7218843138b1c9e732e543128b149e6f2f64592862317392abe55b8aae9da71cb43b44df99bee2cb41cb8b0c9bef0eb41ca8b10988f0034007833095972c6c07b8b68956f2adc5db861316392b1e00e81d50a4a1eda561c5d502da173a55fc325188d2a7e2818675153d2aee0838382956f182c3128b1895672834305801e953700641928a9a955f2f645df860d16492aae5a98b4f0c162d6a553c02f005a0d82551c04300821dca51cc1c914712a7e3248679150201ca54dc0e1152f0d741ad82c504092a4e2cf85230a36192425485ce951f0c341d08a8b83ce0cea544c52308fd2a063d782bd0f6d28f60d583ad08b528e615c820294571cb46fc4a278e5a37da512c5a71e6d288e3018ed2803f299400f4a1394c2284a508ca551421283e5408a0e941b29b45064a0b94fa282a504ca851411281e53c8a06940b29745024a0194a228024fcca4913f1275653a89d493a329c44e849c5949a27124dcca591371265e5348996812b291404a4981948a26024bfca4312fd00f6015803c806728ec0194973804225ca50dc02f1e710136015804c809f00ac027404981320122025c0990095012601a8048809700d40254095947a025200bc0170129005600a80948027004c04a401f9556007a509caa7003d284654d801e941f2b1c00f4a0d9566007a505cac3003d2826565801e940f2afc00f4a059546007a500ca97003d27e6547801e93ab2aec00f49d1956e007a4e2ca93003d26e654f801e932f2abc00f49819516007a4bfca89003d022e045801e8113022400f40438086007a020c041003d00f601e801e806700cc00f49739472007a046c08d003d00fe01f801e80bf25cc02f400b92e6002a46bc97311ad02064e28080917b271445e48d5938a235246fca0111bd22fe50088be9173280445c494194022502489ca13122522d650988b491fb284c47e48f5942623d2469ca1311a525b651289f892cb28944cb492f944a24ba479ca2511e524b6511892c9247288c491491d943624724a4ca27141111ae513846a838b289c0e2415b944e056a4a3ca2712c9246e515891a85c328ac17048eb945623aa476c97f11d9238e4bf88e2927325fc4b6490992fe242249bc9d113710ad650282b490832844420491f941e210248eca0b1081246e5038840922b2834420472193aa1c82235c98108d50c764a4831c9227251c18e42e192720b8215ac9370569071648e81c491db247c0e248eb923607120adc91302b5238e48a815a810323b404048df91d6020202fc8e300bd237646e805e917f)))) (q (q (q (ReplayFast.packedGroup 6 0x42fa867ca35119642fa866c07f10f624ce5178a2d128e28d44658932a19718cc2854933929e41c41868cd9083e0fbc7f584531c4e0cf41e683cb05f60bf40ee80cd0252243c488893304fe431454688b4a18b165438e891c80ff368c862830d00fe21e41f78b0d2193034c7f58d7d0679431e399828b0f6101fe5698a4d218a1a6434e8b350b4a3dd462b829f0d462a44568841f00fe21f2862c41f21870fbc43f8a3511963fac58650bb946a232c5168947145e253c1f7841f15222b4471390bf217601fa860c5930bc942fe1f790bd8346115285dc3f5061a0a8c20f83ca80ff28bc4a79071146a232c5168947061a107c1f7900108a60f3419e807f217302ac094891112820bfa85bc593123941c618683f7207b035419e5001946a232c5168947145e253c186841f07de0f341e5833d08a602ac09482cf20792ff60dd83c517fa216c42e8b0b168a2fec5d98bf50cee3b044338bf90f921e0c5f34bfd837640045fe907117f542be00b8013008141c65fb8b43176241c434c869d1eef3ddc5e0452f8f2e14bc3cd4a0394061fca838cbb116862fdc1d49071142a339c43d87e3215e2f943be878717da2e7c39184a30ed642363a68749038e42322c0c7230b0142d639287cd0e9d42ce391874aa15f1e0c5fb5071909a418e3128b269eef1df43c38bed14322e7a47aca17144235dc4a388cb11e92ff61e28bfd150a2c2c5a28bb317f2167c33b886b10ce3dd4164878317ce1f24831840c97fb2ff45d78b3320e21a748218ba291eb0c3420f83ef11e92ff685783a1215e19dc43588670592167c4da83c520de400c34c8f771c1a1964032808716062ff43c185d715ee1f244d850af8cee21ac1f6859f061a2d048578a2f2072420a857c6770b3e26d45698f750d32400a841c94f1ac60cf442680c70bfe174a800c1bb20022ec45fd90830d3a3b0c5e050839686420c8379002a1530d9c848c0f7164d41be51a88cb145a251c517894f061a107c1f7906ea1070e9c5935001878a40045858ec117654006186900115ce29845998ae5154a41c434c86a30d421a745d185a51eea315c854908317521f7c20f83ef215e424443e897912ee253c4a3833d079a0f2c055814b21630b6466950af87de0c345178a2d146a253c4a388cb11eb0cf41e684531fd61154055814905f6036447a88e8a1530e9c58b508395ce298483886990d3a2e8c2d28f750cfa420c4bc8c33212321a41f6841f1fd62c5a7bac86b10ce3dd432d5083929e2a3a838c30d083e0fbc1d0907110fd40061e290011d8319dc43588670592167c4da8f771d821f243ee807320c705840b5865f0bae40862b689b0a00319dc435886705920f14030840c9d8319dc43588670592167c4da8f771d8205ac0398c970cbe02d48004ec18592167c33b89b50ba6175c31c854d095201cc2378ec0837706ec5a84e1989162d2a0ddc1bb1789262e70c884c898724e451a41bb97a20c34810898b1a962cdc26183a920c61a8c3508ba514ce2ab45768bcf0f06185c5e3884d142e28546788d7719ce42c460f88e92106252484390890b7216ec23180cd116a06ec71a50898cce199446d508787520c348445083974a2ab453385950b2e22d40ee8e34a0c72cdc1d48ba50c2e213450a8ce710f61e0c5e38bcf0fc6421c5e587e521222f22821c7830efa1e1c5d48bab171e1c8c2668d8f0fa620043b787490e96125c0e38a13046a16a44c2c32b1091130e5e7830d0bb6352c84190630d461a845d28a67155a2bb45e69043178e42c460f88e911ca261447e898f163618641d380d3215e42cc8548e2303c626944d589af1236264c4aa833d07ee236442886331726011c244857d09d61dfc23484c2a167034c1d38619061a1b74333866511b20fd40f183431296254c48d8cfd1ada16f46f38463092142be351830d0b2a165c8578aad14ce22c40ee890d15da0c342ed8619074e034c19f88511296254c319896319fa35b45c985c11bce011c24481a7023a236c094810107ea3dea858c42d10fa1f8c3f69087179542be5768aad14ce1b6c36e85b50cce199473c90b3163539e60ee81e31cf1410e18681e7215e410c8548b1aa08742bc36d86dd1636079c5768aad14ce0e9c0699043120642c2857c30d216a42bc58d4d239a462a3a857c1e70c320e9c069833f12a633f42e0848b215d42d636d86dd0b6a2c6c0f390b3874e0cfc4a98d6d2163379c857cd25172542b677b85b8a1530e9c67bc0d319ee388a841cbcd145e420c5d28aed155a299c4a789051dee0c3442888530bfe18cc1c58b1b1726034c19f833d1bce07740f183f70dba388c2e090ab09122362841cba521522f1c8569083179542b65768aad14ce28cc4e78a2f129e3bdc18688510bfe18cc58d8b93074e034c19f833d03b607740f183f721362364855906b0b7a2f242408de8a15716542cb88aca137199484d50a990a218cc853c7851725388e30c8e22a1471a6481dc0ed195d408659b9021131640ec7618bcca13f2be455c8c44a0e7427c3a55021a0421a64839898b166e2f348518a19214b1df45e450a38f0e2e4a810d02117a142861f7833ca13f076c71a50998efa2f52810d07313162f3c5a88d4b2132400c5178d63179a167484e85ff1ec240842518f110b9e3d6c3ef8751058a21a2810c77d2041427681c884ca13715f437150999a96) (ReplayFast.packedGroup 6 0x2b945528baf11ea424a843cb17164a2b3436d86a10752421c8498a171aee336c8449157151a078a8abca8d2295078e1d486172126285c6bb885b03c542ee42d90bb20060c348ab8b4116660eac30b8e2101a6456e50b8d77214145663e4874ea2af1a84351885b074e454c5728aa5175e189447a8e20a2ab0c341fb8e42a2a70e9c20f9151861a438a8a6d14d079542ee586885b2176400a8a6c26d0f61434e42d9002a1772c5c42d90d3083e21f48a686a10d46216c1868b25075243441f790baa29f1e1c550514d964a0ea44268c7f20e1421e1d49086a29710bc2168c1ea0db0c4c83651498c4a21328a3c0df02e145161e583cf063604a28a1c3b3161d45063c38b4aa27f14f42c7513d8356115289dcad70026005c00a8a00a2731df45ab51378c162f0a89ac7231b5144ce2518de8a2632134897c625163544b60be80ad025144ae4a78966a25300544e240d981560362893c015141544964a383cca247189471048ef91de294a890c0c92161447e4e786e4a23b02a42cd85e4a2371f945f551198af61ba288bc0250046000408e5115909a444e3128acca223128c3a8510f8f0e2b82886c9531ada0472885c4a30b9d44262cd80ad0bc9441e4888128a10f340c84350ff8f2609fa84bc0d50681420e1869071067a033409450018b2e03342dd4d4d8d4a35326d1c55f0bc52536352894d1b65355e3509000837723948418c1e80c30f140dd806116be2cac56b8b5d1aae2d3433b8ec110d6219c5ad878311cd355e5ae8b531656425c5ad841f21fe2d546d18d56a20b1c445ac510381a204826abc85b0f0a2d2c6928851169e17fc34e8d9b161e28cc51a81ab139e232c3728d57220543fe5a98a5115ae44041f6885b21fe21fc51a88cb1b46440e8678454a20321ac43487df18ad43fe56b8a510d321a745a785a51eea214462b86330fbe2d2c434877f058a42cc5ab509790b62d745a98b2b0c2e107c3c19096a19f06ac587509795ae29445a99039109a2854673887d10fe366c3f18699212e21a443390cf18ad43f63c18b54a1ef185c4728c1f211243dc879898aa1ef0344065908391b2121445849c78d3a4302030c1bb078a0c340308bdd17b629b45798b3910b6271c5d3859f0cee3b044358f7517b20fb434c83a92006420c51749c797ba2ce45788a6b15620c341f783a1138e43da87dc7230e4a2f5487cc7e517ad271e1d083ef083e216c186894b12a635dc4b18ce719fa25dc1e683cb10fa21fc22a845303020b642b0814905fa239460f88c1122e236448689c7035a04a435480d30c0e166c71585370b7943de19e80d316392ff67418b1c80c30c345fe806116862fec59383a7083e438a87ad0891c4643ce2ca8597116143c6391906709a6329a877c8e5183e23a445a88d921121212876c1cf052d43a645a817d121e04a268ec959145a0d9c43f80ed1a39436642d8c3712c6339c1b2887f10fa3ef410786a121b1078e0f18e3480c32ff418681bb00c220dc42d885d168a2fd459483a701a643a44a98cfd1c46198c875c7c310cd43a619e833f07da079c6678be6a1cf076c872c7c91bcf1c943a5406180c22d141d0830d1bce2ca4871c3ef219143862c98bc29bcf379c30c8b28a1bb10645bb4de7968a43745fc8b0915922a0c1868de71786164c59480d307de106c20e81ab067a252c4a98d77000633f44e789771c563d4451e86670cca239417e88d8a1bf3c1c7154de7861a0fbc59480d303560cf44a98d6d1bce34945d050dd8752185c4268a171aee0c341f7833d01a62ca203fc32906562822030c06100fe437481c8b40a1bb01fc03083a921b70e9c59250d58b4a1c8411885fd0d7e42ba390c23109aa42ba231c77917d50ce630b884d142e33c486a41e38c2e213450a8ce710fe1a84351887d142e35dc838894719e20774013830d21b6251c67881e303ba079c013830d0cca422473c88e1183e25243f687f105b21c8423183cb067216f286dd0d121b216542dc84631291436645c88b5122223a409482d907a5435e4728c1f11b2422424685c0a1ab23944748c1f11b2422424288b521a3165c066898a890b165424285b8a0ab358c4b3407f80c201fc82a86a30d42107c49990d110f9412e1b382dd209603fa868c30d083e0fbc86490d121a7185c59250d1861a107c1f790c921a22554510884d16494346186841f07de4324838833d019a42ee5928acd151a213450b8947079a42c41e550559266400a800c55b0dc538ce30b884c926728bc4a78a351196107c1f784530492389a03fc30d15a22a445a08617083e0fbc85d884d10fa21fc50b86a30d4235dc4a39071067a0f341e580cd216101866d1807f200224cc18683c500c2434c34c869d10f24344719896712f2435443583ed1c4e0f344a9812319fa196c2c885a508aa1b7c36e9054a1ab19f41f78feb149230ca869c07f126638cc5179002926724cc0f383c520061a6434e8061212e4342030c06100c618f4206886aa12f1f4c84b8bb90b4a3dd433e8c32a1a31f8c1e2886910ce19f420690cf858220aa659c129196609fa499c933085e433a84bc7d314e1400680090971e0943363888bbca12f28bc719c94f1c654006782807f219a1a84351841f145e253c83881e7212e28d446583ef08aa026c80087d31569425e43483ed146a232c84b50cd90f628d446590cd085e)) (q (ReplayFast.packedGroup 6 0x10242058072996321a44338409081632c2686c86910ce1d2c0b78d0ca40b2584420518b8b26181c8c55203826e197a900c77f168947fe3e08828a3fb164c30380d31e0e16f28fdc58d0a1147e623684daa3ef163438551f582c60fa28f9c6071c4947c61b38c5d98ba25628f7c3e505760faa8f6c2d7037a09f27e1cd5307d20bb47e151eb86ce473c21188e4a3d320f419d4a939526197a0c6c18d035d479e1db8cbb070202cc8f2c4370219478e0ff87cd0f960d641ae816b00e547864438b80a3bf2bcc00a80131419477638a830f123930ee0f08c3a9e771cac79d51db8e2a0c3c4a451d9876e0e028ebc03b11b6474a67ac33d19ea16ea8eac18f0215474e2ae91d1830e307a8e7c36705b60da2259c5990966179a8e6c22b0772099a064c0c906220cf269ec5d30baa05bc69e500d908a40328e5c49f22f5472600a8017007d471e2408750a38b1fd43b551c3805a00c42ec51c18bf215c46e251bf8c4e18445df51bd894a1d22534c67115de29a28ddc7d310cd29a65348f54a373229c43351b7914e21aa8dad1af079546ce30f80d31c4231fc19e51b18c0a43028d7c1b9054609fa8d6c6050b2646ae2f2910d9d6a213266cc0d3023900960128023116633648868a46a35324244dd51a7818e468a8d2ccfd123d38561d18e14a347167c33685d2a34319c4534519f88ea15ac26b519d914a21428cdc63b10a1464e35c86b5215d34c63ee8d308a07140c8c95199805a00c453086810bb1140e05180a70a061c2a8cbc681232b16742e951938146029c3845191807600dc2f3518f80be268a84bc30d07ee425a8c6c59d2215462e06985bca30318d4336859f221530963178c24955718042f14061a30201845ae88a31555450e3318ea2a1ef0eb40d58458955746045ad903923022aac58750d9842a40ba555d18116b62d4c5ae8aab169a185c4268a211196287c6b68a1519ce285c6788b5f10b62b5454a8a4f1656107c0d5918910fe35646cd845907e60fc435182fb21ee23a40028009063223f486c8101049a047a87ec46f0a7e12a2555d18116b62cac87e918116b62cac8a1918116b62d7c5958aab2281461e84385d695572aac33b8b5095572d6c5a984a3230e45ec5178aab1c2d462620f913ca30f216c251917b169e107c6cd51858e5207dc3a54dd58c72128c6ea874ca303078c0308bfb1146078c5ee8b4517f2460459451838352055c372518187de448c50b8a211aee232c71a8249147945fe251917aa2fb031c2eb517b8b3a18ac2e75179815203fa636c1db18d945de2cf86770ba53dde2cf86772215078e03081e31eee228c5ed515ba2b606b28afcb33083e457a8bac3a71c2945ce2ce859f206145c625185d4a18716642f14f779eee107c8618b3322bf2c348a8c3a322a1420e4a2894f07de0c3430085930bc64424860891d08d205f40e188b1116a23ec48780fd071a420a861c1e31eee2d0c86186990d3a2cdc59a859f0cee18b48b850c39eee107c42d90c29eef078c0308f7711462ec420f83a122a22c9a890c5930bc541be3198c249eef16c420f915f20de2c9c42d887f0d46356443e8b05158a0c341d383ef22da3ddc4bc8977129e251c8aa833d22420f2a8b8ce0d210e174a8afc0611146078a86dcf57210e3832839c56b0a4d410e8af86589267128c47ac7c10e91078e0f18a2f129e23d45ed8b3917b21e0c3be8bd317aa1c8c3e9907291eb078c47a90431682436c499509394721ed2499c1e311ea410c4998b40a08728bc6b1904316862ec430b9092a08728bc6b1912320862c324c2c5ad1309410e849861720862ffa83ac72320e945be5f8871117c545b620f916787de3faa47ac1e311ea459c592506f90b60e84837516783c623d45a085b110b60e9c83748f5945e358c8918b0d0b62216c1d4906e83c7078c47a8bdb1672434c34c9167178945ae19491698e6621228b3cbd90b3e19dc32d90870bae1e0c5e984a30f0e2e528b2c329190d458e2698ed2a2c3064c062515f8326197a8aec2330ed523d647a90d2a2b7237c48c51578dd214cc372514b84661dca843c15f016a0392801d003109923d60f1885b0d3223d45fb8bcd0cee3834091841f164a3dde18683ef1fd60f344b1c94712ed23d634e869903c623d47bb8b4291eb258c1d58625109a285c4a3869903c6216c18688f5166e19dc7068123083e42ea47ac963075618944268a170d421a8c0f185b110b6107c8438aad15da23d2843c9470d32216c18686771c1a048c85d49638d3a1a640f190870c42258c5a18bc1173e2864858c77d17d9258e31085ff161a1a6442d83a90efa107c4b19031172628645e44963861a0f1433b90b11c1a252c091896321770fbc1e650b18b3e19dc4da85cf0ba6383432c80c702be02d40a0846f0a7e0cf4048808307da149c616886ca10f078c5868acd151a0ea484986a10d4616c442d88f483c7078c5ec8b3907522e9c1868b1d01a6187c8ad909287eb0c3419e83cd079603340c090b083c70fd40f15003943e273c82b41e3955a2bb459b8ba5179a107c0f143f590b642ec1fa900294971f2443643f58cc6216c18686990d461a8434e86db210e2b445258a9116822ccc59a85a50cb6048c58683ab1c42034c50b8d77128e0cf41fa9089229621f41e983cd054a0b648a9d089183d421e36d86a10d46216c84383a722a6) (ReplayFast.packedGroup 6 0x48d6919824507160044007800d07aa282c4238845006200b491e85ff1a0e17545388a610eea1e043028a75140a363c00f5233848a0e2c008800f001a0f545058847108a00c40169233247a17fc9218d070baa29c453087810c2e28142c68a6ca4670044007800d246a2a143f18a1519ce3c144dc832714aa109450792331e8e29e2919c011001e00341ea8a0b108a00c401787f513aa1f0c9194f0590b63c12919c74f246548d6008800d001e1ff44ea83d51416211491a52438022003c00683d51416211c018802d005617fc2ea850b14c2186c52e52418f06271291fc7f51b1d48f6008800f001a0f544268a0aa4771dd44ea51958cda265a122c011001e00341228a131d0f0044007800d1d0e283a61cc58d0a1509162d88011001e00341ea8a0b048a2804018802b074a30e41f683ef141e26e443483270f861f4c52a8a7914e24654542923b109a17fc30d86050eea281400f8507099a29d291dc859084a0044007800d07aa282c3888309108a285c50a894919ce1e042c9887d1c8e281400f87e31b1e29d291cc1992471465643487c310d601a40078f690532465404a843d112248e60c983e6a32b019c0358c831a7e1b143474c39801e0034008824514020f5450583a5061246cc4fc4aa790b6107c008800f001a0f5450583a5148628ec4268a17142a35dc4a38ce720e221f443f8d5907e90916008800f001a0f54505806900ce0c8418f8aa714b229541f6919518722a1420982451d0e298491c861f149148e6008800f001a0f54505839910b60c245218a3b109a285c50a8a21128e339c61b88cb1ef60f2c43e8d5906ce11540c082d90292307c91bc90d22593a1e4238031005a0044007800d244a175a122c011001e00341ea8a0b14aa2964015802f073240cc5178a3512b6232c8178453041a0be41308245138930e68ca8011001e00341ea8a0b063e295455383ed187248dc34c86b714da0e645248011001e00341ea8a0b108e00c40168625035611544bc897b1ac6273c74186e51d0e284a91bc011001e00341ea8a0b108a22343fe89d5246b341c919c77514e130e65329195063e295461c8a48a43f201490f4c398022003c00683d514160c2407b839f0c2630e2909ca211099465618f8a5506422964008800f001a105c2158a85111e22444028803232a02521ead21314a20c841ea8aa7246601a403388a3082548ce1ea885283d742ac49081eaa46332d46f543d5a42629441ea8011001e00341dd89c5245618cc6f5522f8ed248b63b78801046948ae42892158022003c00688a3141d1c5638987151159484e008800f001a283c451800d001e004450783d52426298418488451a0e21444298a710bfe18cc318838b14ba27e4536848b01a637ac52683b914aa06ac4d68a85084a43241f6886b0cc617046c089af09d224240905083874627e267bc77913890f56008800f001a283c1ea88a510a60044007800d19ee265a6dac5930c0e034c6da8eb099ef485434c83d5114a33dc435800d001e420c52a8847136a29840088a650b260c243588a8513f248763038f02a42b003400783d5114a33dc435834521060cc40088c95132d420e1a2806900ce485267bd1a107ab33dc5328a6d001a003c0088a0f07aa420c530921d0cc60044007800d13f2214c4318aa7244e280274dc7c30f5d33de5328e9b150a00340078011141e0f549128cf6a44f18040d58ed51c4933de5368a610c02164c1c5921d0cc60c244228011001e00344fc8d0714e2489c9158a01066233dc1dc81e7138948ae184831f1e062952914ca11063e2942913c011001e003419083271402315452a508387aa00340078011244a283a74dca651d360f54006800f0022283c536921d244a0c9c52a800f001a00441908a010cc629b48418a60a44b19dc4cb5223908a486e1b8876e9d370034007801124363a6c8cac6c7132d3a6e008800d001e283c90d88971d36223c2ba880501293a6e53283d5001a003c0088a0f2436225c536921d061201a420b819924460254367843f0cee29546238e9b14c2465430089f907163b02911c011001e00343628996a4430de43b9521b8022003c006921aa43f200c04a521d8022003c00686990d3a2a1490dc997113a211c008806b193a30fc44888051006149c04a81910cc10f56008800f001a0f545074c3d891a121c61e5219908a341a841ca4918ab18042c98eb118aa388a1eac3d5150a29945368847136a2984300908314aa164c34e83091e062922822c69d0c02164c51d8021186228bc51984bf1dee251448e89cf0bc61b8c2ab9044a10729b453283d5150a1a7442389b514c20c2451d8011001e0084006831f064e280452c885b07de107c6cd9151145e28b44a383cb21060f3290bc56d0cbd0f560348067112e21ac1ea831f242b0c9c20643d594ca29b442389b514c218042c98011001e003452a83d513f203dc0d58eb1242a26ea74dcc47068a3a6a1eac89710d6211c008800f001a1a6461a8891132e0f5417a865b0322110a90ac39706120044007800d1212258408d836701a6106452883211371484e423862d1ec13b065228011001e003407b836712be24dc8608a131d82265a908c69d20654656553886b0c7a315a3e6c62923291f2e3e687cb00e5483e037806d0fc148361f6835ea41711dc2b284daa41312e425d8c20a40f))) (q (q (ReplayFast.packedGroup 6 0x270c21287050d5501ae006800f0022283c52a84191372109454284230842105c0338a0b06160e341228a43147600840358663249e298438291b30cca199c00f83ed07f2265c46d86c107c6169460f8659112a154c77440678022003c0068a0f09c629b452a830b071a29140338011001e01ac0069199003e4674530809505c22a1444b90c922a20fb44dc886b0d1e1694360888d112210f464f857b821617f2170c00d0022003c8cc801f120e18cc52e809509c629b48ce8a610c32034c0d58a5506160e341228a4300ce008403591a1219203cc1f683f907f6228c43588690cc61a3c3dc85a510921c343e987c314e229e42458f3110b236044d289ab0af615f448d8c6711b20b843a0501f9ada25ea04aca55048a019c008800f001a105c20c842513722a1444b888f11221b0436486cb203e025417783eaa343138c536800d0022003c8cc801f233a298430c80d303562954185838d048a019c035811b120624046bb8c37067a0d9c1f683ef082e10944dc8a8507ca225c43588910c961a3a8cec62d1ec146662718a6d0022003c006924d0e0b295407b860d03560c2c1c68a430042034c2c9811b120624046788d77186e000c712833d06ce473c86085e70cca199c1fc91d689c72954185838d0022003c006919d14ca03dc92c88a52332034c30391a11b6a3c1c19e84e30d32198c4a98a051ada18ec08d819d0e09468692c91a124ad138e2c9860701a6138a92cc011001e003450744e3a3fa0cf44a58953000635b42714f0781a6181c7838e24a4af0044007800d07da283c452886aa33b00340078011233a283a798c61d1e614676318919c8d27019c018802d00d617548e1859f0d2549469288a650c0e2922928c011001a003c92b8a0513f218649288a6ca4af1874524448f8fd62392024c983119e0124069848ea4ab034c926443388660d9c0c2887ea4a710cc07983669d6b213475a85e6a4a300c4015858d0c5e142a39ec91f108233f44aa85bd0e7a0cfa927c011001e0034925524d9426492e4cb8031005a19dc7dac59f0bad0b8661b8a431476008485588e5036e06e42188fb505ba0b824b8c8bf12e14916302884ca4531f4c3a84f618b3a3d82760ca5908560c4c34e8ec0a433122c8fe51998022003c0068a130c6e4662230c4610a213b063068ec0a17f03ec2f250458bfa18ac26c4e87809604726f3c77f14b9341e018802f0ea1311e48d8a14954f107485f442f90b610bc7dd493f875646ca389c6051c55054622c815108a514ce298853309c90f561ea845502a6053c71543d582b20554715436f8d622242122c011001e00341ea8a0b061209146238a85141e229c536836f2452213450a8c37154e295421283670e26341c49f80ef1491341e6238a85048a00340078011141e2a9c52a842524520f5450588a714da0dbc4268a15186e0c241b2820d108a00ac017820f042e293453a8265103e1daa389d21914e23a1c5308011001e00341ea8a0b048a283c4538a6d06de48a44268a171aee33c450a8c47150a0c2452180210b2a1c4c24385b91236216c68389b9127a0c848449249140124fe6238a85048a00340078011141e2a9c52a842507aa282c4538a6d06de48a44268a15186e339c1848a431476008445a88b1127e341c7de887d1ab20b7460f4aa79d0e2984122800d001e004450788a714da0dbc6238a85063e0c9c5008a5907de2a9a683cd070022003c00683d51416091450788a714da0dbc914884d1442232c50a8c37142e35dc6238a85061200bc42c885b140e26e43e18de706420c9c4368a71140229541f6842506ca0cec22981e9047e3ed417f4d079d0e2984008800f001a0f545058245141e229c536836f2452213450b8d7719e20c244228a43147600c4010802f0cc6217c3a78a711a0e26e41908a012002411441b898b0b7203542468487248a22d446e924983d2491e1fc833aa48b0044006800f108a283c12288a714da0dbc1ea8a0b245221348228c47150a21645038d0713720c9c52a8425142a30dc1848365041a085c8e28a74a08b311c5428245001a003c0088a0f1a0e26e41938a55084a229c536836f1d0e29841ea8a0b2452213450b8cf10cc60c845009001108a00c4017885f0e9e29c450f89cf142a30dc6738309148628ec0108d571f7a411443e904b05ba46cc06983fb07f2435a683c245001a003c0088a0f24520f5450588a714da0dbc4268a15186e311c5428ce71e0a1f8c68352359422107c19389b8a4530044007800d07aa282c1d28399245148ce21882dd10f90dbe008800f001a0f545058847006200b42ff861706dd311e1228011001e003444c8a0e86df1754509434585261ec2122d235001a003c0088a15141e09149199245150a223c1b7888d03321a64008800f001a0f5450592470d6e1b2453680951ed2311c1a2886b0cc628a45245247848a48cc9228a85111e0dbc52a838b082e0c2461b8365041a0d9c001888d0d320044007800d07aa282c4228a431476008453280f901f6491c55992490bc612c43b989d50432085c9045249908e00c40168011001e00342c98997142619dc2eb5247a4664914542888d0022003c00686b1132d49169198245071648d450a8c371a0d490e6ac88ba9a0f0044007800d07aa282c18488451a0e29c43ba878314ea29343b58d9f041a295491ec42506c9) (ReplayFast.packedGroup 6 0x122c502908314ca389433192150c76213c53681ab141e048443583ed049a116a90ac02f19a60ccc11e922b0785420e018802b099a18cc2834e87914a466a526c06714e2290c0108cf11aee0cfc1a1883f07f616f451dc48d242900be67b8a7519a609140168011001e003452683b91416208450b8a1f1ada00ba410c011001e00340168cd30772282c122884c805f2934069806714e2290c018802b0022003c010800d19e235dc743833f09c60784017848d0916121c46d8a051476234400f804b099a048428381ab0c5e29b2017ccf1005a08ac0338a71006200ac008800f001a00bc2de85930f02007c50284cd04ca141441087709d0f034c0338a711486008441f85bd091a122c2439083119e236402581a5024128ee5218a3b0042236446d88ad11a203c4743523b87f207a41a1523182121b0c2fb521f89b217f267bc06714e20044007800d005a334c67b83b91fd933de0338a710022003c0068cf6a42b121c84188d8a41b04241c4519d8fca3d1a8acc57905f220b2841ca3b00420c4418788ac9fef0be42294ceb81da33aa7f6c7751415334e007800d0022019c5388cd3141600b4015802f0f062934133822b247538e633888669bd706ac08d4d078fc61ec2669d21510a52a164508890848b003c0068011071609148418a0094bb1e1452e4245848a3fda53ec5930bcd296632c85750f5d295640686c5112929160bc817b10fd0b6e178823684270b6c10948e7837e06dc19d421385a2114a034c72522b1019e008800f001a341c3e98a0e805b0914522802d0022003c006802f00ce29440348a7106be341c4738a0e80d30044007800d00d2282c1098a5514fa17fc71c884d142a288461b88cb150a114c22a82f914b228146f58a651fda334c10692309fdb0044007800d00d23b069208a0a9bd729f4008800f001a18bc4fc81ab14d9379e18b85971291334e015802f04c92a160338a51048a00b4017920c94c31bac2ac857e94b30034007801100d21e0450542138022003c0068a5500ce294420c924a80d30044006800f00ce2944122802d005e0d744fc83bb138a29f4427835f1c7229540348a85141e100c1098a651d8237aa109c06714a20914016802f06be00340078011141e100c52c885b14aa0c4c212835d13f20eec4e283ed14fa17fc71c8a4314764674318863314c229b452e81ab008e46244bc897712ea24144ad894719ce047c090902f08660f346ac80ef01a2084c669406994fa0914016802f00ce29441ae884f14aa01a4008800f001a379c20b84191372223c7b48891243e1fdc14c819307d5379e008800d001e379c926801e9bcf0044006800f1fda27540338a51048a00b4017835d0776271453e924f14da18ec6f3524f802200340078fed13aa29540338a51048a00b4017835d0776271410a8e3913f203dc1b5895b24ad3fb6008800d001e019c5288245005a00bc1ae83bb138a29f47f68deb94da18ec6f54fed94aa38e453e85ff048a00b4017806714a20d743fe924f14ca0044006800f13f203dc42792551fda495e4bc835f07da44f27f6c95b128a3fb292ac4171a5d493e008800d001e49364d68a0e94fb0034007801100ce294452a8a7d0626492e4dc8a0f048a00b4017924388060d7a918c9f901ee0daa53ec06714a22954122802d0022003c006802f14fa10644dc835f0806283a53ece3914f9475e3038eb09c73019c528824507163fda53ec06714a209140168011001e003401791d712b625844bc8a2114fa0044007800d109a27e43098e38a3af2954008800f001a0d9c8eb89791ac648c45058a4914aa0044007800d01ee38e67418e39003d48c652a8365041a0d9c076806714a209140168011001e0034017835d077627144fc821501ee29d4918801ea3af019c5288245005a0044007800d005e475c53eca7d196e0d7c53683ed227a27e28ebc84b14aa0d94106806714a20914016802b005e0d741af83ed08a60be413283c0a10b0fe484251d387f20cec1548452a39f08a43b851b38c160fec0d48488a343492c507519987f20cf281ec29307d53ba646d88fa9c733d845094d5f8c36213253cc2f50895019e0338a48936b0a4c21d83ea8f9b0a641f4470586160e3421180fb06cd138e1fd903c891321346af845485c30e3420c8e3880d722fc4df866880cf0044007800d141e0034008800f14aa0e340338a0b00d629b4170866309120fb48db44b3a48621fa244c30b148628ec0168011001e008400691b31426470c4da87cd0bfe18d42c88a651c42297407b8a17142a35dc61b800301920cec1b391cf06d2179c2598eb1036e22c48e942e18022003c006899700d629b4006800f002229541c6830b00ce282c1708a61141e19c430f80d31d0646cc868898b142e0fb41fc83fb106e164441d85930b2a33c46bb89ef003e170419f86ad0cb619648ea850d091228143178d728913290c51d80211e62122453888dd149622d44368a7903721ee43cc42e180d629b4008800f001a00c401689970b3e19b42eb40958c8e3ac2035c011001e00340338a0b14aa0ccc1df830b071a00ac01786250356388450a8a1f144230dc6b688cb141e01ac1b28459041a0be413089c504864954090406b801a003c0088a0f249a29542108a431476108c008800f001a019c505806b145218940d58e21143e273c375855911be)) (q (ReplayFast.packedGroup 6 0x18ac5798aeb159e3acc57f82410eea2bec67d884d142e28546b88ce70e821ee471e8ecb9d962c2a71ec0a7014a1a7442c8e3ca51f2c1c36b88af1086175c57b85cf13b23124581872b1d3d1b5e3918725160e312458180a7014a02140438ecb0fa61b5a8c7c77516053b2609f83e89d7b1ab47a94eb398922c0c39587251d913a9e6248eb29c9f053c8c7857e99f3267c2bf4c4998922bdc7348b0698931cdc62480651c9e18e457190230eee33e457d4e4f8e6e312405380a100ca4a2c67c8afb0eee2b8c3198ebc99f31cdc62480a501421cac3978e4f0ec61d8467c8ad31d4e213c1344e4f814e029403180651a12393a75ecebd08f21412946c63901d54a2e23984aca513228c58351a1827e197a811c47309513abe7558afb135a2bac7348eaf15ed3ae62398cf69d571ff46844ea780c63a8410491a09c5f3a9c7a94cdd8cc6262a577ce2f134d0c7645c831c934f3374571928915f62bbc39189a695df337457189a715de2c1a752c4d70ed138f6755887a95df1f4c66e928915f64a2c4268a171aee33c40428083010e1d243a5848103b63ae489d8e3d15ce2bbc06385cd1d493ae65718d411d712bbe8bb8aee99bb4a2494689a9251e2bdc57d80a70142142428584b108da4a2c4268a1519ce000c2f185e9106e03b443f8417159e408c56d8cdd07124a46115878315a54a3e05380a30d321a743818af2a51b4a2457d80a701423c44284850b15ce12c4240928f126e287c946528f8b264a2457d80a70146178c34c869d15e61c0c33185b919e2285c946c84d251733ec56752898bb61d4c05380a1010e1dec9428ae2a50f15fc37452858a1247e428552838772214a940c40306420f8a756c8370c363ab216dc38505b60e0a93fc01b01cd258e4b183caa4fb0a543da527586ba0d640b59274a4f70c841ac927987fe1004039527786461ca41ae83590e961d340b5854d24eb0b240394c538e661e741638c531b7949ce196832f142149c61dd804ca4df18fc936c04d0a09499e2ce9266a4d71ca43a752698b5a1b0c09d865aa4cf18b42e752658a9e05bc0394f55a4c21a1c7aa8c3324c71014434526190d6219c2038c32a4bf30b4205886aa4bb163431a8700a4b708a43b5525995b6005400980171421495e50c8cd7032e042a928c7110f7a09d43cc83cf127227d2927c6dd0db61222538c323064a29c2926c87d1ab2291416a8c1ea4972e2c60d8b74a4831dac3b484c70462010a91acde7062a22d26c3c3650fc6361a915c0e101c6050a90bc59f242e3832912c60101aa481c6e08e2a817f02fc79c5215959e005400b801313f1482e185838d06c9481e0d486670dc9478e4238381070a065408651d18a16482c28351c982d603928e1cf39071143665dd90d916f902e61ae80b91a15468605280a104c93a9e44d8ea6a187117c8615195810a020c0438cb18b3e3d4a006c00d1961464e0069206a20300348c950f5801a4722698c00d1a611f2e00687ca9f8f00347e350d5801a478a686c00d1a1934f60068d3c9eeb00347ba50af801a4402390c00d0e41420e00690aea053003486a5019801a4062808c00d2021409e0069026811700340454ff3801a3fca807c00d201d2a7e0068a9e81130034044403f801a00fa046c00d011901060068040a01700348054043801a010a551c00d15453fb600690289eb700347ad4695801a1a527aac00d1ea936f60068dbc9f9300347e44d0b801a342a705c00d1c1537f60068dfc986700346194c57801a315a654c00d195101ce0068072989f00346274c2d801a30b27b0c0d30356004491d812121ea23440254ea7814e028c7534ec18fc61e52669c16f02c60f9a521c00d108a01040218cd313a2290c3b789d51d8218e47f64ec1801a334c0208043108a1dbc4ea89d10eee281267bc54d0951290e0068a43130230cc0068a43108e48942e7854d19a612a42e98043007a05ac43585091046290a669c7d3148529c6006884714e130ee29f852494e318b48054a4394da2834912886710da3a2c45183ed1412282c5218a7113f230e61d881ab091129d60b0814094e3109491a4a6d8d0246e2521c00d1485299615c829694bb058c0a14a518ab24742526c35b06be0eec1024a498b263c0a521c5ff1566211c8054a3b876a0812410c69d0dc51db6246848718750916006804100861dd41224693835e1c1a122c9d500cf1cac3fa876c80430034020803f06120c2c1868a11119a26e2008c1e1061e0cfa007c0f70235003600692510041003601085ff0022003c0068a132386465403385ff0d25019e2ff91c30d023d845328a6d0c1a2922010c021149100b6395880b068900860168cd300ce29c4008800f001a008452883b7076a3b02018c807111d00860068011001e00848d08a12805f063c086402b90321c1a010c0d300ce29c41998cd3048a00c40158011001e003401083f9247635dc4bb8a17104227141e182fd147a1e145368a050c7630e2010c0d300ce29c41998cd3048a290c008800f00420034017823d03ce0f0c52689ab135e319c4aa833f068620f41f683fb141e28ec0338a710e821ee44518868949b33dc53a80d3005e334c199823d0786297452685bc94bb019c5388011001e00342c9801f21062972526c24501a6019c538802f03ce29344bb890319a60ccc11e83c319ee29d4008800f001a) (ReplayFast.packedGroup 6 0x2b7c212869d15b62bac1b48f32a5230cb442452898b3a2122933cfd90e9147660328af70f922c1a8c7c32708720e0288cc5e920c3331c6cd503b803203927ecc06515ee1f4c5834f1d8036050270bc6171c2d3c5636b80850106021c4eb4eb787462b3a757c619159d16be2d788489d23034c1c8833c9b671a846d94e758c861752733c6430b9d394619788489c3f10949054ded83a208ea684c1c9040925c64b883fc99cb0a543d8406580ca2b3a65ec5a519c932c61118380991f106474844e188aa116c16982fe80cb32c40328afb191e2bec2708639231d13862708b0b15f6232478e8f15160532c65738cb100ca2bec8c784e116163abc4644cb189c22c2c658889d09c22c2c39b80a7014a20c43fb8dec996301948c78afa86d316a42d3898080cb13845858e7509c22c2c658880706d23adc57187371096028c36b80a7014201943b48d8f098e1904256850a9963138458587371ca10da665e8b0306d24a4470f4369997a2c0c75b8ae31cce1b5c0428083010e2b6c1cb8d091fb2285461b8369061232c27ecc397014645245794ee786160da265ec4e1197a2c2a75bc4e116161e0473acb03197b227465e4e6789c22c2c36b820d1ae9387e36b84e11aea2c2a684c0ed01ee335c5754c178146399a577c30b1fb1276615682b308b526a629d85350dd522be15582fe8c7b1a8488c44e18c7a028c39b86d7182e2bac2708b030f061dd43c08aef15a62bec4d48ae31b3e08ac32087f50ede276427791950bad138631e88711cea387c45784e11d6e2b9a270c63d182e2bac73a8087010a020c746913b159e034c5838d09120e1fd42704e8d876e4a244294e758c7a1cdc0318afb0ef22b4c1dc8e8d15ae3d041044c178e6e018c81d8c17160639d457d877915a60ee47468ad7041139d660b8b031c3e3b9c73a8ad2982f1b5c3c187750f022b4c57d8c1715c540ee05280a120762c0c3c1877515a62bec1da8e04a0770edc42a863315c61ddc3c28afb1c3e2b4a76fc0a906793ade36b80850106021c658ccb110913a7e18f91d89cfb0c9c7c749c78c02271a457c0a3064e0c7c0308ade8c7b18f4569877915f639f458388af15b618f4569842501462bcc3c28ae31dce241c57585ff0c721a745678ae7110603dc749ca2f128a4302457c7e3115e342458348af8c7a39f4569463d814e029431e87e3115e2c0c944883098a316b42d5898095af0294050826b038e09a2457c63d0fc62b6c0518af310e2212c1cc88af142a339c56b8c3110b2314457f4ad795b618f43f18399115e285461b8aeb15ae3a7a636c47509b1314605180a7014a20c441687c311552b5e36b876b0ed2083411284d3247a260418485a9109122be0518af30dae21343ba87810c162bec5718d8f15d518f656d80a315e6029c050863d16060e644578a2f1ac621343ba87810bfe182c57d8ae30a12133457548af95b61094042808301462bcc39b86d7010e220c7a38f05160e1a6434e8aff15be3d4c45787c315d6169432c865b0a4604fc4c082950f621fd474f463d95b6109431e8ad71e8e2bfc58388a321d52b5e56d8425014a02840428a2f12b625146288c6d15ae0eec135826903e208ec75b906115d531b64ad894f0c7a0294050838d0616482c76f8e93041a2b9c575826518da3d5a628c95b084a028c57980850106021c34c869d15d63d4c628913b071a0c2c76f836720762b9a628c5a50c7a3142749c38d06163a4a830ccef159e17fc1cb8fb318c93ade56d87371dce3adc5738edf15ae3d069448ea09dbf256c4a780a501420e34185920b041a3b7a766c945145e30c275bc63d00ca499c2ce862d1eae12a42368eb70bf13af60fc874a9d5700640a04ea790fe060c2f24e65a3a6311271bc39906d532f605380a5197938be0e783ea9c5b16ac4244e2581ea1a9c2f24da38ac2368a6a6c00319ce3532634c5ad18d136ee0fc835e8147028c5834c518dae196c42483211e813126190884893af3e3c7a9450381ce0d7a051c8a7014509062128c6482a7148c32c40a384822c0c76680a7014638dc38380850106021c28181531891140e3e98e6482a7029c0518e370e0e38bc435824116062c2c34c85030bfe054c56b840315be213442d906082a709045818af70a06275c0a98ae70c6a38b24ebc5ff19bd054e1208b030a0617fc42682411606164c05380a31c6e1c1c34c85030bfe000c2f2886b07da1e0450f8d6d142e35dc67885930bfe2a1c04b8a41159e03c40698e250b7a0d0c00884870eda079c458815311a2012c09042418a0618ec57182411d562bec7348c508483140c31b8ae70c762b8c73280a7014638dc38386991cd21f0c57b848b16161ee405380a515fe090442c87110e8236ec4eb48c799ce231a717ce37010a020c0438e2e9ccb38dc4334e5799d23d1a67dcce7186e21fc41c8c6498933af457546d799f61b5c57b8c49160601949458e651cae3a9c57d86d715ee019467d928b18922c0c58380a7014a02843c08ae30a0a1d8445388309caf3a9c57d80650dae33ec9458c49014e02843208e570c893a9e36b8ea6a51f0d740598d0a9d9711e426c4eb388f2136a71ec89b10d533ee67d80650dae4a3c8118c4916062bdc05380a11c7a2bac28484cd1d3d38f667d8c4916062c1c5778eca99f7019436b928f204612046248b0315ee2c1c38685ff0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a7e03191930fa63dfa6b2c063070a1dbc6b2876aa53b0ec4590529b8ade4a662d28661197a196494bc1631d453f2e0cc8fcaa52b21143b78ed305e608d233fc0630cfe1a0c039529391ba305e41c8c16a4fb182470d52678cea197a92fc4251105496e5e785ad0b56283a928c839106e1a7478148658f8621928eac7b50f5e0bbc14b486580c621944348403238e475481a8b8d0812464c2a0816f23cd48d63be8b2ea413018c00a8013002e26e28ecc7af23b21eca8fcc4191fc70e6477e486580c6471c8ea83c51a963f8c204816f10ca464c2a091e780c61fdc80787b3111e476639982ed052d4756031867b0cfa464c7e351c780c6497c43351bd82da0d6a8cbc0630fa63dfc686519580c6128c88587490e9a2b0c2a782c700e545864228843032e45828bec56b08ea149228fc01d0a3e0a6287ac0630a3601cc33981310cb543c60838388a02b07cc80a50ed811e024c26b909f8036043284dc81311293a8e0c78ea2a10b04dc1f45083899217d2835c7e516b140ce220843f227540ae17c8268a02704140444ffd832a03127f6d28504bf018c12f804c9fbf158c89f4fd981ee2c3a7bdc06116913d0615b83069e5f164c5a786c116a13cae31983689e4f08941334f158c6217d2788c949145a221277cc2c507c5314e03185230a3604dc09f807318a6022a76acb4906262d1a75dc5410a4d39fe1c68e7e9d732e0c0f38b2e9d6f198432c816302813abe03686969d4702ec0a04e8d80c622446b2888c9cf3018c00990f49cdb1044330865902c6152c34b4e698c3206ac76a8e229cbf089c1c04deb81a60e8c6f54e4582d61052720c3b907d6073c11b4e3f8b2618047638841097612e44b08efc9c6310fc407888e9baf0e34300830b01ee034c0d58c651ce2046a62ecc5d18c936d60318015002e004c5074d838a0e14242a284ac9acb065464f4c6d85e6020a628c1090bed020e031808283c70ccc0f14241872e0902579c30b15e52aee1958aba8d23018c0af80728d1b1a340378690982f20f491a4b0b8c1a35923b6c0270ed92c1e01d920883c721c40f14b0390b241aa57dc85d24a12bde19391e695e70e446da4aeb9b2243c2563c845158d2b9e2d0902a95c729cc84f4adf878a40ca56dc3a121092b5e3ea91bc95a7185484d4acf90863fb2532c80124b5294604f8a5093b71cbc80949d790b63ff24d3c85b1ef51d0e399927c8daf201c7ef45eb8c52465a1bec2eb21d90da62b58c6c814f1d0c75c40a583922992051c0bb23a9028603180150026005c4ea40979bae021a017c0bb005d021e0318013002e0054551408580c6360a041c015210501965d88bfb138e2f02031c087010a020c031913b1d6e019457b8b071e56028404b8087010a020c031913b01462bcc36b80a515ce17ac5758dd3142e35dc71a919513b502960518af30c2e0da441c8309109a28546738b0701462bcc36b80a7014a021404180871fb220cc41688990fc62c2c43d869d13ad0da675180a315e6185c583806515ee1b5c7ec87490902213450b8cf11aee0da43318d2106f902860328af70dae076c72040978142025c5734369810e021404180632276019457b81db0e8e2bea050c087010a020c031913b15b60e347188b03134e17fc4268a171aee0c2c583836915c6019457b86d7094639143a681db232a45f419f409780c638c41df8acf010e0214041913b15b60e3458189a70bfe213450b8d770616019457b86d7014a02840698edd03b61d341358481012e2b4a4d3c0a315e638c45818087010a020c031913b15b60e341b48ae300ca2bdc05380a10a161424788848115ce185c4268a1719e2269c2668e3e934f38c40328af706d22b8c78880a70142142c2408ad700c60efc4d34ad7810e0214041806322762b6c1c68b0301462bcc5738617109a285c5698ebb012d2a1e48489ae9483076c8e349a7814a0284042826915ae08ea4c0c4a30bad025e6bb8cf1010e021404180632276028c5798a87012e29042de85c1107e19943338e79067d018e4c08b0300c6269c56983b3159d269e031838b00ca2bdc05280a11cbd26067a08ad300c63a341ca8ada8bd7176c1be836915c601948bf8af6869f10ac817406380c62bac1b48ae30dae029c050834f0a1614142f584c51e5d0d3e0318aeb06d22b8c0328af7092e39b478a406380ca2bdc1b48ae30dae2c1c0318ae709462604722874d108e0d3c2eb406380ca2bdc36b92671c622c0c4d38adb182e213450a8c37142e33c42c98b0700ca2bdc1b48ae30dae02140418063010e120424b85bd1cda031c7a9884918a207e43a5835f23b2100c56f829b08320764106902e9c632c1c0328e6915ed305e1b48ae300ca2bdc0518af3182e2c0c7938eaf15cd269e4d385ff182e366458149a7863e269c4c0c06515ee0da457184a30dae212455f85a1130207e43a649a7960e0c7c36b80850106021c4d389d793ae2baa4d3ce8d1606028c2ed836915c6029c05080870c82269c2858509161638c48fc4ea380ca2bdc36b8e419fb21d2a6dbc01903f2342a1b4c369160d2bfe1c68e4086d3019457b8e6916060da477c8b0a95f73a8c19d436980ca2bdc7348b0301462bcc3108fd90dae029c05280850106021c3c3877b0e9620b45698afb03b607cc3f18d411b6e44ec57f83a510b2213450b8a151aee339c71a8f4710f6) (q (ReplayFast.packedGroup 6 0x11bc04653f3863e0d729f6c59f27da1972835d06b16ad4fc65f98b7516ba2f045f68b270fca2bbc76c8884a7df1afc00b801320154fb69dc85d2a7d711b426b53e997e61f945f653e78c2a2eda9f2c3a5071a2dca9f1c6c50cb24f862d585ad01194f7e9ef885b10b22e1a9efcb8d10ba2fd29dcc0b527714f765c5885d17e54f6e2d585ad01154f665f38ba10eee2fba9ebcb8b16ba2a3c5a153d580de01c420953d38bda135a9e8cb9f0ef62fb29e7c32d05e24f3614781d8a79710ec21e8014a7931de459953c790b62e2a9e2cb8916f624fc58953c385ea0bb43d853c1a75a2fea9dfc199032219729dec441087e00529ddcb2f0f062e0a9dcc15f02814ede036829a980b30145ce8bbf0c122f629dac7732767074442453b1975a1c5c5d550b197ee42c45a153af96fa164c5bd53ad90b22fca88dd11b17e14eae5f087e517bd4ea650a8a2119ce232c43f8859110e2d647f58b22a74f0eec1ac53a597ca2fb49d1c77916854e865fd8bc10d3a2f6a9cdd39b17714e7e5ea869d17753d0e7a18be10e2e2f7a9cecbbf0d3a2f6289bcbdd226e2fe29cdc69d17a54e669cc939b162e18345d3539b8c02181c58e5399976e2e8c30c8b18a72f101c039539589f24e4e2a284a6a7234b948854e539ca6035a9c7cc7906c94e36039851b201d4e2e19087b10f8a3f24842d27921094e260ca818f07d54e1e178844aa70b19e47ab53838b3e2f420a9c5ab02a54ce600a9338a70310243ed8868a4870c84921537f88062e3290bc59f242e26c432f537da61a0d7a681c5d70b9e031c2ff8d0306794dee3fc87fb1cf14de62728bb49e4f07c479353778c6a4d929bac31b12354dce4038894a6e321141ae4c198e4630629b7c1f3194d4db62408c0aa6d71c8c3b55369899a1dc2978c89925e14d9e195832914854d963919194a6c70f0c1c0536183260c9c1f58fcb05760a629afc32b002608cc878535d887e4aaa9adc04107114d661948088a6af0fac175838898e7201463950838c56420a9aac22707114d4e21f8441002d4d462ea8ac301c930a62638c28a6934cdc3659348a41b0ca4111920ca69f11040818388a57b204495e534d8a461eba9a5c4d300854d2699b86c900254d1e30f861b16294836220920ca68b06ac5ee533ba2064cea9a1cc6d0edd30563918c14a683287c4e786e8a67f134c3b9533d820e4c7a99dc1990aea0bd499cc013002e2822881c57503320bd400a41a5834a440a99bc1070b5217f299ac7ff100239e2999c83110520b0c18353318a464752997c31f076a3df2996c4d309aa004c021532b802e004c00a801e8e4308cc39085fca653233c0255327809a1422992c31f076a397a991c073264312942e7531f8e5e1cb401f531d8ed608cc04b531b8aca135a98cc3071edd4c5e0b785d6a62b2fbc5a28b5f18162f9a989c439112943d635990f4a6231fec987c30310591d5e16c81bd0eae08726c5cd8b0dcd4c36192832314114c2e3d987af03ae0a5a247c7ed091d4c267b4888f100639e2983c22b07094c1630f8e20a6034c0432d53038b3e3834980c659026e146c0394efd92b6247438c8efca5ff210c3db8a8106f94bf61dc804ca5f718b47844fc5880a3f1271ec6811c794be631c8db0a5ef0ec41cc8b10831b1c2c0c68700a5eb21745bf52f3a3c6088c02052f19c164b8497652ef8c722322976c86910ce1a248c952eb908616842d184a3003e4ba60f9874ca5cf21ac43392e18fb2464a834c76b20d21dba148c29100294b5e409888e8b8b1714204840b25ad1716423835f25c21714698886ca5cb16742cf8bb4a5c70fa40c88142a5c3211c071835ea5bf21b496ec40725b7101403952d990d6219c2038d30a5af210c03990179a62405a96ac4051eb531366268364a5a7226493051c38872470c44a52d187820d627aac8a71ea94b3e1d78b349c1f21f46ac8e0e841f0e5418a820f24794b3651692cb928e269a964c14300e60644202828907c54b1e6748f04a58b1fe43fd8012a5874b0c59d877d17bd4b0e3ba8783167949965f287831685018e0319264a4e3018c938527580c649d293dc06324f549be031926e9eab018c7aa526180c6498293bc06324ed0036031800ca327018c8c9510180c64402698c0631a611f2e03187ca9f8f018c7e350d580c64352686c0631a1934f60318d3c9eeb018c7ba50af80c642ba390c0630e4140a60319028a033018c80c501180c64042813c063204d403e031900e802b018c00a401380c6004a00bc063002d3d6e0318f5a8d2b018c34a4f6380c63d8a6dec0631b793f260318fc89ddf018c7774a2b80c628aa705c0631c1537f60318dfc9867018c6194c5780c6315a652c063194932a60318ca8809b018c026404f80c6013a64fc063193d01ce0318072989f018c6274c2d80c630b252ec3e907c6064452e4c478b26311c92252c18b2a165c63c52bf8ffe4af62658770a577018c0418013002e00540218770a5731ff46ba87690996021295bc7c30f654ad603186790cea01ca092c8dd024a23a2959c2c504114ac61d180c8a55f018c8c98869255b0b1c1af512780c6005c8934f4f80c61b143638f4ea557223c6368388a553018c0ff8d410e9a153493a527980c649e2953c2c5254b05bc20952a385920b1c1b0526d80c649b2950c063185a1ec2015c817005544a603180172251) (ReplayFast.packedGroup 6 0x10ec21e9126aa87550c9f151278142449c3be9128aac7256c90555618d8a3202aafcb9f096a2f02a22d44510cd55762028c56aab710dc21a80149d930cbc76455599b86080462b5557a56a175aa9fc321027e54fc6345555a94a1752aa9c5ab0cb6196409b851700e5554609f8c6923de0f9433092b5287e05bcaa7c5410d2d54ee51c953b040555360099126aa97005400b80132656183c5025549908e0faa939c32724e50d163fd8344a87f19bca1f4ef99df2080aaa3c3690bf9487e00b8e79243d551629087f90f5d550699b954091d747bc95a421183ba0c3c10888eaaa87147404655158a3a005a757c0711d5d540ea8a86172a053eae393872901163eaaaa0d5390bf954fe330854124f254f66a983e905da0a624eac2c5082927164ea8a0b0efa2712a9dc2c507cd54e63938729007d54de2d58017027a1982a9ad39b2a0d54ce9fd8b18aa63107c86e552fa4f20c84281552d966608545b2550ba82e0c8415c950aaa57010c01f85faaa5310146495527865a0a241f55525915252f2a91c6bf0d86005aa29c62d28a5548635786b3002d547e5cf8b430f0a2f92a8ecb9b0f0a2cfaa8dc87b0fca5402a8cc71117e551e653a9478aa2f0f0c1c15515971e18845d34e4d96ca393458b551388322e0aa63d4c710f554465a681e716654b6e436849925b5543e5ac8bad17ae37ac591550d81ee3b9aa85d27907c554262128b72aa0f296c5b65505844e0bdaa81c61b1729386e2c98e1aaa03296c5b84a598b56410c52c94a1002d53fe44e8f68a9fb2dc45de8af3164553ee8058ff287c30f843da4f45908a195c7a254f982d60312a70c32d29c153de363832f027e26d4a0754f584420bdaa79c593160553c632c865b0a7e04dc03954ef884a2dc2a76c13d07d553ae3979290a9d315c42ba8772a79b0cb439793cd045e0052a73c40510d95166a2c8b42a9cb10945b754e383562c82a70c29507d5537e2529416a9bb2fc4a6dc783167d536609e86b30cb94f369e68014a9af271c5dd54c1a98204327fcc0931ff15356a5282daa9a721ec5178ef70b7953462cf947f242e26c49f9c09127714f9e18f83b727e621240e68a96a0fb41f45c893e717450dbe44f836ea99f2f645ce8bf9180a2efc9ce8d9b198e386a679c21519e54d9e9b38848a99b03dc836546fa8de46fc3098b90a997107c5bc54c790fe531ca2d54c9810639e41c354c78fca530aa15c5ad2855531605d803ea1bb43745c64d198b4a3462a61c41f170953060cb94c0a73b4e745fc54c1831e1972870d0e1176552f635994bd0cb952fe7828b8aa97b06243834a598a422962a5dcb810d3a2df2a5cd20921a64ce21e8c31f076a0d620bfc3d1079605fc09454b7809e0efc13054b197763ac4590542b908e0e2404194b100813e1e7c38bbf175e181c5924f87a8563e1aa5ac7ab051619740988072a96752740395107917e441a86ccb7d16ce106486c54b1908e08b41c454afa0ae2bc29e2d3c5169152b620c8b64a9570c4c5b954a9810e276c55154a7843203e45834fd99fb22d3aa52c0b3007d528e1e08a96a9431ebc17787b4a93f004c05080150eea274269dcbc117622d7469d8b26a93b203c14387b0a93704ec044535986564d62a4ccbe5292f1dd45f65495912a523c32c549383f60d62a48c6ad1e11523e2b789b0a91b107c56f885b09860f3aa45c42516c1522626183caa90f17e4059900aa90b1ccc14887b0a9071ccc14587b4a8f704c409d947b00e552062fc8849020e1ccc01f547f8cb251c432f547d86fa0e22a3dd0c7011151e69dc835ea8ef2f045f68e1b173d3b567ac8ed4a8eb2ef45eb945b1b3551ce83c9188a8e3064c9dc546f9632183c58a546d84660e22a35cbd9164a18645d75469971610ac5ba546797162fb45f98b750fca309aa32cbe3173a1e145a054638c5235caa30c41f1705517e87e84a90a961962a2ec41f1715516e20f8b86a8b3079c5ae545780260502a29c59f25f6514c2fc542985da0b9c16547cd886a0c9c3e64c1d88e611bc2d587b5278630741ef8661033250a2a2ac28d0f69514e35f8e78a8a3112ca0fc199283d513e424944d865e0cb480550cda19a2ee2a25d19d273d509e4228733284d4dee73c937b0a421ecaa24cbc116ba2dd45778b269fb71b047ed54178642505aa23c1951cf1511662b8405215d510e324888b0f5d50662d59418a88321247fa83250111506600d8523283150fe3398072a87b2ec42c98bc0a8770c8c192900aa86b2eb4a1a8bb2a8731f8c3b95437975e2e245f88bbf17d62d6c2c984e50e2e0c348d25435a33a2eaaa19c16d02de0d7aa18c3b527e550be5be80f7162550b679f8660a857187c3028b18a85315d400b5427818a0222a12c77d1685508e194832b011950865ed860b17815066a0c8660a83f02440c889b10cc150768c98f18a8370c4c623541982c606440a05417a4f20d7a9f7c5a527dd50560c880890b5a196aa09c2f5205a4762762cec52339504663493f50cb1503e009856d234316b48d0540d97421dec5f74da5864a3692a05c0a30bf950263078605171d501e29f846f094d43665b390d9166950165c48b5b061a0f32a01cb5d280345445935117863e4a3c1c24a47a22e291a9ffc77f165d42ee18690baa7fb01845c653fb87de24fa66dccdb14ad4fe60498442a7ef1f9444253f59362))) (q (q (ReplayFast.packedGroup 6 0x1bc038851b0cde43d4462562180265882b45ced906d557667b880f7073657644dd56898f0a2cd2b43c937123d5a160e38040947f12d451f56818b4a5a042fb5683876e3fd418f93e710920b6c39894a4ad0317d41b49296acff2f0c3f28bbca0d741ac5af567d97361f945d053aba7562f9ab3dcbad0fca2ecab3ccb9f2cef1dfc5a155ed8fba57b21c7c38f16b54a5e32c92970cc1567618c959ca907315c32687d1290559d60a9949b0cb559ce20c9150abf70354afd51f181f203348f850b7a16e2efab38c7df03ee1d3a59ecb3d167e1c5c5998b35167e2cac2c995daacdf2e045bd8b491bd62c4ab36c56f0a4d59ae5de8c65164559a65eb81ab1645599e0ff9430accb00743938f18acc71024b25566187322dc29fcc09127f1597e21f8894acbb024400d851d02821982b2dc2c52cb305840394cb388a6115416781751965595e2588a88acab2dac5b28b471c462c42b29d5950a361ebab28cb550e1e2d5a540c84318ae1934540564f88324962b26cc5710c6592e0fd83d0ac933b2c2fe5647970a1dec5bc50f5a87e43d432c556f8262197294dc57325354cc60a98eaf0a46054cab79330a16b19e495a87cb216a0ae43d856458a422a02b21c89105ea584a8fcc31323f1104e62782bb082559065c58bb117822dd42c98313123558fe037854f118958f65d88bc123e62d72b1dd623111d5896b128beaa88b1f4ca225639887a0224ad2c5ad2b49511644c9444ac6f1f5c34a81372acd580e3929544a3cf1fdc3e091e72c0620a2b1ac201256a399ab19c161082554b62a086609c9b2eaca968e4cac5f1fdc3e0962eac6338347da8191277158be39293c30f6202943a754f798ae1f6c931534d9e9e201421d934d29ee58b619788eaaadb1484b13956d1855579e29095e6ac570bb495b864921d558a644c9600ac4f3f24aa2562599e62dcab11c441087e5584aa655db90ba576a955c32725554a4e25c9292a6132ec43028bc0a55710e498492aaac43005400b89d0ac3f4b4c62b87db080a322a475c64b11d558767da8a9706ba07d495a561b97a62ee45b69611163d58665ed8b751782584459348938122024c40184431125585e00d801d08fa3c6274bd457002e3a5ab0ac43f111d584e2208db4ac2306ac007560f808e0bfab06cb8b16ba340e1f783a5061a340ab05c43b204e022a894c01322521e0c4e856098b3e581e32d93b90bad58160098017141d580eb0086c50b1d479e037807123cd58063fb888c94b31cc42918a588f5b210c09f87ad1d9157fe3d8884507d5555e0369556abfb1b0444651e7a3ce01ca544c5ab1511479e28d91e6abf703343b655f982ee06b24bec97d233957de41f84e291af235c4c455f58c4a187c5d355f396a6189458755f185d6073c11d55ef827e0232827c85b209d57b633d8866abd71a7492f55e9874a2d5a683c85b083e0fbc1868d06a5e7169497955e795024c0a831d06317b54bce2d585ad25e557961c98e4aa8770a540ec4f939f2650eaaf1c93f16514dd68559375115957863e295b2aa9f19840b6954eabbf0cb41f455dd85da0f92aedc30d1235231632c88c50cb957664b0836aabaf0a141f155d58cee382c875886718663bbc0b092171f69574e2c98b64a3bf005c8ef502d9f921fec81655d18032039a676cced142d394676b8e50ab9f47b47244f9f90b23e7aae6c1ab01ad572e09190baab930fbc1d28452ab8f2df41868b4eab8b2e041868b52ab872e4434e8b94ab83027c04d86ea99630ca4658534da04e167c9a68a0b0f8e3f2429192b5240556fe8698b48866f0cdc2de55ab8f8e56aaadec59f0b9d56ee1ff81fb06420d62adcc08d0a4d52163999545290a0052998c01d0e624cc2a42c7fb290956de3fd8014ab6b1cc42918a80ab67146c3a155518a3605b40394ffd865e55447fe8012ab631cc42919545068a54daad7d1bd00e556b609b8660a10b0c848428072ab17162cac555ab87fe0c1414681fb0595267e1d691888dcf267c37355a9827a47bcab3534da04e282c398934cab4f169409f832f2aa234d41f586c30526004a813c733065a409aad2c32f2aa1068602f88db1346307c2bf81a0ab4741e486955a1886e10d4aa646e7983e15fc0d186e6a6074ad4981558f864249e4ac7559f8f8a146c2c4849f0cea1542acec31b160d566e04d809d08b156660308b82ab2f004c8944e4f8cc6315c2dd86e50dc60a7c72753978b1215427e2d58f1f8a4e5aacad19310d9564e4ce857eab2352bc572861715e1563e1f283e3026e56328f0c85b23c12a263988a88ab1b0a34039558b8f8a146c3378550a17b315c9804d098a3615422eec8db12e242f460f455d85723422233c55d0bba119c25e558987f611520c4c18902bb05740d75587a10e3ed292ec66d24b9561608384c500854d1e9a38b170c4e2e3aac1c3af07622c32ac0cb850fca2e1aabfc0e11f6955f6abe820118ae292aabec2c50f921c940fc91930a364752abdc20118ae21b2abccf0516f555de04886b31e9155d62868794aae727cc51855718fa619c48dc556f8cc2058c3e550d583fe1c9486a874ea46b48d45c2556d82c619828c3d567256a461aaabc59f01c6555a683c967145e0f2c43e826d1a0d55ae24788d8aad34c0432e88470f4a0fa2a84d50917f1559e95a8e0ca24f10f421d8013224d559629391a0a24f) (ReplayFast.packedGroup 6 0x375c5b048b39fb222cc1b3895912be25246b6885d2a1d22ce4598fa29fb32d945a38b6b21c62c427d1c8931fb20fbc7d18b1f163a2c645668b2323e22174aed891d134a25d44a5896720820f548e9910721753e8e1f7915118ba2eda449cfa317451c06ab096291eea1984380867b0cfa5adc2938c33003a11f4a0e8c8a89b7224c65c84daa43f1dfc5cf51bda43e214226dd1bd2dae213cb4d9271076e224c26d889d26622e2c5fd94671db25bba998c5a5266202f2b6bc89310a218cc8de969b077659e6b3c8becad375a6c44988512d3a487e44688912ac2201490f569b913a5a7205ec5a50bee1c943e088490e9602f40e5952aa37b5ba4b4d889309b63b8c02785a52dae2e2c5fd93e91e0a28bc4ad91bd2ddf2fb4b7296ed96ea33cc5a153ff970a5b949ff51bd863e46f2b4dcbb12dd22fecb4d8b8aadd7385458e56e9913a214ab73c5430e915b7e0ff83d09d0b166c742527783f249dab6ecd3b0a6e01aa62ec0d307223172874cb870d3a2c0a449c4db21d2224c5f688a92db2350cb60cb9f009e5b94b3b489397162d741f7830d17622f042c98bed21d2136c4548893250621445a18b270c7645d4849894b27ba5b72449d0e916ba2f045d88bed09b6224cb6c96c12dab5b5484956c197f64f1c5c583ef0b265b7c593489391520dbc4468c3f1192224c42982f50c765b02b72c1ff07765b8e93b96e184d6099c181823a82bb1c1c0ae865ca1271c943e087490e96501c84956df861a38544a596dd92361c5c5f956db871a0e5c58756d99152466ab60c443077a064438088430b5a16ac9b78088a1d32e2c5d88bc12db22fec9d090e92db62dd2874d6c121d15b6e2c98313243a2c9ab6cc4db21d2327444e88051006590c11c8db4a1d32ec45e0859317da2f6c5628a7f1716136c39b8b5d061a5b645fd93a1278e51748698a2f145a12fc4a2891d128e199c03287190e3642ec05690e8adb32f6c5ae8bc11762327444e88032c8622445ba84171bae2c9ab6bc7250f821d243a59407040207e48ea56d58e4a1f043a4874b280e07f40f991d4ada7501c3a456d18c7e2322b67c1f9194d5b36a0396c7a94202943da56c1876e0c7c7bd91bda7ce46f432d56bf974e2e8c5d98b4d162e107c8b696bda0f2366ab32c7251e694ede9fc8894a15b106458850a98cc642b211cc89d1122214c64e8803100a30fc75082392152210c42385ad0b5602240fc8ca9276e0762854c191283e196c33085410a4e1c9c42483470e991c0632d86610a82149cb5a966489b7136c65c84db21522f945f68ddf115218ec38088569d030c4c1cb8e80ad1318ec42a5547965e1e145bc4fedad122e42380c8a90b1a1c243808169287e06bc048808f1fda20cc41887c7102946f63308eaf0a824a948de869689b7136c854c89d1122558464e88051192487c429838b082e30fc7a193dd17162ec4b218bc116ea164c189884112c242a290fc5a50c66487c0c881952a8e1982a01c4412655136e5f68bdb09b62e2c5d88be517f65174a0183bb2745136e26d8bdaacb70c4c4a489590481136e26d96c6a3c7164c7c9d0d3209e28b226dcbed09b63e4c8f156339bbe2f929f3c0e706b60d749ea965a9f27215431985a51f26502a8f1cb8b14fe2b145828bb117ca2fec5e093a128ba1c3c9e386010b26434c5178a2d14663bdc4a2891d128e273c82080650bc60c4c18c831b240e03b425c84bb16ea34e465d88b9116a0bc448888dd089244b41f88173079e09bc4744f93863e196c42480e726e20d6c9f381fb2c653dee18f85ad0b56478cb428d0a81cf02d40af80e689b72fb45ed96c709b63dec42a85a50bea3abc95292712d023e4c2628df30a16151c34b816d286629340e688489ef72f9426d86331bbf1ddc5cf4d578356107c4bc89cd145e462422c8d570dd610bc78283f107e60b542be8c4498eb0c2441f8c7506b5136e6ef84db0cc62ec4b5f8855076e0ee403093fd1ef65b045be44db909e2e2c31f866317625af426d96cb16b9136e75792a5063e0d6c1ac816d01ce1a5c00c801b0166152c2a38205197634e412a82f10a0a112404884daad8f2e2c5d896c717f550065fd945d28015b2e5e093a1244e2c9ab62ca23173d377e5f6866310a65b146928ddf2d422e0ab55c779165d377e5ed96ab1bbe0eec5d896c721ba5b26594915116bd5b1e20f94029bbf377c5f256ab876e0ee4acc8ddf2d555b16b6296bf97164e64b5f56bd97622fec2ff96bcad8b0edc1dc96c380c24ff47bd8b7d16f62e04b60cb130d3a489ab5fcbfb17625af65ba8bc127422926593831314915aee2a7854710655ae65db8f0716395ade06196b5803616b4b368660ad6705840b38f490cba158c38356b1a15e57b48c956af97421e145a256ad97062d545f38ba917a62c7c20f9150ad5701845c2563fa34a16e2a5ec8a50ce23a7443391930a861524a5e963ead532eb45de89c717ad3b6e42d8313042a0e5476d56a791464e0462b92e6a5c34b8443556a583e2342a659c1e119654b2e09192caad47004c4e856a18eee2de2a05c5a50cb619641b4940aad3f0bc411d569d97162ec45fd969b97b62c9c5ae9699a8ba4542b1ed63d164d5a5e5d98bc31e0e2ca2368c7290da15a56044808d01163a5ab49c59f0cda18dc2e74db7864636dab48c11101895a3ea528a96ad1b0afc160835e918b)) (q (ReplayFast.packedGroup 6 0x3872012d229186a227436386c50d32387418683ef11660094b6848b3976e4cac58c8c73082e4322012d399061a2274429838b004a13741f7859311662cf459d8bd3163e45d4913894b0cc6576c8758be0967b164c1f79399061a29044a58953000633f44e785e3295e12ec59e86632d7241047274b3d866643ac3bc8b3c94830fbc1868e15151e2c32459c89d10a60e2c1f7830d25064f24a7e88b32bb629029e4d0eb0f861fdc62b8305105522ce1f79399061a0ccca7e95db12ea252c5538e15215a22ca70ec30d17b62c9c6da83ef2192201470e4c35976230d4585c8a31616214261acba911460ccc61a9283279130d6a568c349483252cb754341964a034c8c58a41068159c61628750a45348a40108beb2dde59c4387957117c559c6b77802117122efcb388baeaceb054c50585ad2ce959c61f7830d0b265bc4b3856ef80422fdab38c91b12963854592565b81aa199c2dd522980420ccc5fb802117125acc5ff8bd9175e58a491453f1a75a4fc2b1ac60b2ddd57f642d965a828b00640a24c5d861631727bdc5a51ef54fbe36193ee98a7066462954278e62509aa4fc7c31d154d3e195934ea1e30cac8784d95900e57f439580311b2a2234365949eaa7b229c9c08a6925cd527e0428773010e0bb43db93c30a8645f29c7c36701f603e49c74d5790b6355a7b0c3a31ec11776acd85dc87eb15841fa41a1a0ae0682964c017293d49362cf96349ffb04fc7fe50df813a4932864c3a3219128fe3048a3e828b4b240a2494d89762532829c60121bd130e42d84c283d719c48294027804e07aa9dac3212a7930e63058c38a6c31cbc9da521d8b264872629c08f26c11e963d28c52a55f01c495752258cce48927e1c3211f8542d639290b4aadb1b14ab6560b8cfa4982a85c0712a1553462e694d0a82b0664a0a54279086509aa15c5ab28554bae2ce92ea9bd718646f55295803a4a5294cc6c12531494630692509cff0c2c73f51b3874a46ca908c3c5242140a61199028a05b01b48164e1b8c06386a38dc80f2c15084638d8210aa83210caa054918c525242a07d40f18d15066a0c81529cb31cbc72c55bd8b3a420a80ac7292029499e2cf9266a0231ccc8085531878a54c2a37c7292ce14f4e33b95bca677212ca37452d8ae24f4a28fc0930a3d1186296846095af1c8c56b45f191164cea05fc5f1017d30ee2378c3a80c70b2403156f190ba216c5f8962917f15bbe20e81a309115b5e04d809d08b5437e06a866721bd5b3634f81a30dc95b0e21387f111055ade5f7877517cd5ace5ff8a7b15822fac5d78bd9177e2d6c5fc939d0b260c341f7885b083e434c5178a2d1466251448e8947139e271c38c871b280a481c896910920995abe34e8f9eac47110474b5033990640cc646522980422d6c44c943727ca48a2a1bc8992c463232914cbeb17e21c5c5ad830d10ba2efc2c989491366576c4a5897507de2c045608a7b067a389c27180cd245250dc33196af23762f8ab57c665061a0fbc19e80cd09c6389c2c98a8f03d2078484488d9127a22b427084b90dba178a914c1db16022b04240876d24522f8ab01c7c12c055a6e5ae830d07de24fc5fb4d2b9a563852b4bd4cb172a2d2c8a88b14ab0b2e545a5916d1629547639287c90e925b343a5550f87de2bfaa5ec7250f9255f43a544c3883e3c1426190baa907211c2d685ab29065a140f9803f070952c67a18948a907210c2d58ca69e5717dc79585fca8cf21847e89192a83b52c45b753b3976e2d9c58c839723114cc65d18b171d022d92874cbc3171a2ca48708b770626481474050e3970a2e045be93af21d13c1e31985f72b0a17d226dc671297a3c1a12fd6af17cd008601084db11465a9c12f90eb0cc619c48298d251eea4a0cb614f75914643ac3e1886918ae5a9c3389053058220ac3fd8833058a214c42883bd09fe099411d94830e664eca12fc4db2d4e228c12f86711e0f3a744338f1b2d6630ca12fc4db11462144585825f0b4a34948298f749617228c85787d3232e219c3938c57058a0b043a893951065097e01084db11462c2c429838b25065a9c12f86630cf619f462b8c3310d20fb4160882b0ad22054b5b808f05ea0bcc0868389061201845bd8b7d16923c1c58950538cf619f462b8c3310d20b046ed4b0b89b65a9c4518b0b0b4a34944298f75077a19ec33e8c57060a30cc6edc8330ad2163a585c4db2d4e3b5401093df1146438ca988b0b215e1f4c4338c5710a20b04162863f106613e43a84b0bad4e228c12f8061095b2c2cb5f425f9146219c7ba886b18661f642d5816110a62144256865d1e9218fc6ed856b0ac6097c2824b0b9e86198c33e8c5718660c14434882b0ad20fb416287e3102a0bcc131838b20a62d3c5a98b0f168e2d7c2c9869d1615414eb4b887d145e253c48e833d0b26414a871cb7b17022df49d78b8d16262d8434e921c986b2d945d38ba3169a2c5c380d1671ace2bba010c4db186a225c44882f5135a58a4b5395610042110c380818b0ce200ac745402190a60e2c819935308824ef499592150026482405080211426164c0698a0707de1c5c19e95db12951c0626d96a72c5226b444b885110a60e2c61a889105ea105c221817303221c04421859121c5465eaf687d31a19441ea8e8be0a1c73b542ff863f232e3d0c4598b7b17022df45a48fa39626) (ReplayFast.packedGroup 6 0xf3e291829501110d061a083cf16912cf65b091d716250f3e01083cf0d5e22a459e8d4316f2013c9ff43cf80421abc5c28b83167a5a821a0c341079e3e4c7c18bec9f272294b584f8380421abc4548d432d822cf6454863b0b1a215c9389284879f0d0401086b10d320f3c5d58bbb17de164c5f68671114a2cf48e38b6f1e8609ba1e7c3412d4e0f3a59ec8a50ce221ac8c98c97238e008435983b71ef64eca1e7cbc100421ac44408b3d079d220642d8bfa879f3e4c01086b10d3222a46a190e90b2609bc5ba434180421ac435786b30d322d5c5a6913b16be216c1a0870f0e2e59444408b58868300843588b5f0d661abc89d82cd169e2d5c34c8b4d0b262b5452795bf145e2c3c303885b128a24742f18e252b3909be42d83132091025604a834116b62e245f5904d23ee2d6c5df8bf9273a2fac5d7859310b62ffc20f94cf21a628b451789450bc64f242588bd9138e28cc4e79207146a232c77b8bf704de1f4c1e78bff17b22c94320804d03563e0a94fc7d30e964a7cabd43cfad6259340ff946710d909be25c8947175e164c5608b0114f62f8c820894906360c6445688b511b2243c1f8912d079e0a84137845703462c1a9e4cbaf16e60c4c90e8b24a5c307fcb7151f78e1e1c5c5f18bf1297a2fda826c09506822d6c76d8bf69dfb06ac1cb8e811ce2003a76dc8992702315c745d2e11d1523d639288f4895b1ec4052874a812b0d04a56834123ee02541a0870f0e1a008434c84ad1ff237bc9e496a717622f945e08edb076e0c7c74f9277255208da76dc70f17ca1c5c41e883b0e1a20d48268d411dfa2f745b58edb16713bf6a98860114fe2c145628bfb16ea2d0c869894d072a3bf451753c996ba2c2cb2844ad8e2e008434c86c50d8e5004a7e93c90e2e1c3459e962b177a12b4995562b919217fc41d870d2c5612b45b88f2f164558ae92c8f2f242953f6386965116b212b489d409586820254a56cb572d4e2fb204ac341012a47de5a496a7171502561a0809523ed527e21f9324a0c32c7c5b68f2f9d62191c7404a4991e2035a1c3c8892992089c1c383810656043204ac0210d32025452496a711462d7c5a7885b2b7e164c0308a2f25063b5448e4a499ff237bc5ae8a491a7203b45e08bdb17f65174032885b20c1292634c939917822fec5248b749cc30c4cb438eb0812b008434c86c50d8e227404a96a7169e2d4c797913b0c02438c40292292c562d1c5ac8e61161d02565ae80210d8a1b1c9e4889d1d421a649cc8bc116862dd45938593012a33ca9e4d2291cf2020c65d5229887e438a8fbc341169a3e4eb538bb09a0f0edc7bd966491674c94b414341804a48a445986b117f22e241868baf177e164c5f5869907de3e4c386870f0e2e2f8c5f88bf70f92341c77b894f06813e4e7c98bf8916700945f588b30e2e2fc43878be30e1a2e2491483332d663d3c5fb87c9293a315ca4f51e3986e000c382920b0bc6442610b8b06916700945ec8baf177e2e249148beb06665acc5fb8f4f061a2b045808a7b0d32201444c963b16e64f9420c8e3f10ba2fc415ad62b18e50096914802511660ad2440c881221122ce4598671114a2c2c8758f4291672fb434c86b1176220d4199870f0e2e22cc884d10923ee5b54a2d8bbd23c62e6a8fbd46117722e5c8f1c87f198e386a884cbe72daa2fd2459c6af0d661c5c3868333167a22cc826c7c117e522ce31d88a910ae163445988330e96005415f825b04052cf63878be491031f0445942b5a45200943588699056a2eac5dd8b8523c62fba15ac025056a2e2c7438b7916161ddc5c142b5a45200943588699167a2294338886b0666219c164840d02ce051c1f6830d16161f0c9ef82b5209a22045c88777177122062c9891f129224dc5168e1b174259f4440504d8c7647da15ac30d1746297c5528bb3175259ec3bc841f166622149418a2f16ca253c4ad891d071a31942cc859b05692cf691480250d621a6459e8bb09b9b385459448b3915216346e644699c2a2c7a0e1c303105500969148699004a20d441d883d11662ae45ea8bab14e62eec5c2860127920fbca008bef2986434c9128a2f145a25144a389c70bc60f341e58469221244b40e1904ca7932fb4459c70f11662e0c5858b8a9baf1f2487280a50f6122ce6eb870f106a0ccc4598b0b11463d0cacc92831ee922ce19988b32d7e2dea6ebcdd70d8e1b1434c940127922e2aa21c83118bf317c4155401913a1c345858f430fee43ac3e19443111d4f266da90e3087e2f045938b7507de2bca6ebc6c70d8a1c3c38693b11752393c256c4ad21c50096914802517762eac2c98b850d32375c7c98bee9baf2eec36386c501422f545d590e3082e10fc5b78dd716414ece32f80c314e945d65948eb116ed393e00980171c9d438e44e8805111d28160098017002a28127d1c38d07462c42727c01514250ad61c68aff067a078415a4025a4521a640128b7d17162dec5c08b0b1706393c5898b8116f62df45c688a30666489c33190eb21c63b5494196aa9c9f2e2c36286c7241231cc20b843f1f4530d639284ad8f824f0a012d229186a1a6401284ac9c3b2d8c3bb8b6c967b2f048f18bfa895b0c3419988b31616018445192832a623dd49ef84ad21d221ac7ff83ed145e28d448e88cb0b264eca459d40117b500969148c350d8a1b1c44e80251616)))) (q (q (q (ReplayFast.packedGroup 6 0x126c2a591a1141d23561dd92a891a30c84b588403215e137c46888d510be19f462b95590a0616b409f8ec91a920a14a28875091ab100c6e18d310fba1f7c09b90851a923f0c147844b033202447a448d189be100c19083b724ee0d64aac8d31026e3f0a26fc7250f9255643a5424b8496137c5e048cd84fa14ba3c5c65107cd17860d58b188497288c1258b0b17d9092e511884b012a092c3f18b0b0bc21e2c5ee94ff113a3274ab086c723bd1e2e3f187e521f62f5c3e096030e960d143d787b123be0ae409e83cf271a16b41978f831f96065ca7c4759aac236d22f0c84b012a288c1258b0b0eb217823afc083002e39e492c927311991d663f194ff113a327438cd56121d11786a53860110960254511824b16161f8ca53859316ba2fec9d093e90e4a1f04b0183450f5e1ec46da83cf0b5a3ccc5ba830b1e062c9a125ca2304965672248d1ef0531092e42580951446092c85784912af5092e1258a2f1446212c04a85e116be1a74b5788832bd62d745ac8417168e1c943e48327130a3f1471695b314011786a53824b145e288c425809509be497c5178bfb0d3a21ec44193ad16ea2c9c20b87250f82580c1a291a91b6a03b4a7e44df9616288a248c49110960254a7b8491049628bc511884b012a2d7c34e96af11062d642128725295a2d1a248ca23049628bc425809509221374b688b0b24be137c1dc8b7489bf4e8426e8bfb16ea21ec9d6832729061132248d4a7049627344bc8a231096025426f84910bc25572248d0af0c0212444d7890913051246aae90af047a1cdc248869923e62dd433184390772463ca568c6919621c9c02044918922557226fc24b145e27344bc94a71446212c04a94bd0bc206ac1d180d3047a180439b884b09be26bc4848121009623544f4878a8bc306ac1d180d30c02164c07b800f2352240461b80030bc2179a26fd1f30cc608f439b84910d321a746348b77064e0ee497994ad190e1c9c5044491a3e619948c585930c02596c6a281ab0746034c8d49057006e03c4248812111ae1c6478f90c28923240c4808d770006430c24884df13120c3c8cc805e8e33012c46b88cf11a2002425c87191246236c3af83f90426086a2f0c7590bc23b9aad6c1eb24c1497e5fd93a124bd52f6594869d2d5e220c59184250e4a52b4588532984822c7246bc04b11ae12424c3d329023d260e5ed8b2701a60e8c6f5961901da0c9c21c83b90705092e511824b16162d72125d4bd1446567451194a7130e1dfc39b8b0b0b26251430091911dee35141d0894f120a01949d08b272c7a34ec07890c301a606ac33284910242260c12588ad061e3b724c3c9872b3b2c2c5ed49878e6e212c5858601128a3bdc2c993a12c7a34ec93e90c30cca1e2c248898713d152f6a538a231096025485794f7297a55eea7f889d2ac2214c6da86c7077a590c64e555da9fe2274ab094cf242953f609e8e40a9ef53fc44e95612276533e363843d112152f64829399164e227406983a325065862a53d4a7144552b679983b925e542be44b90af2bda4b72a53cb0b1761155e2ab875e834f199c0d386e4a803068c37451a98c0237ac8d490c093bb0c9c4ee53ff8356455c0d053c99dae26129d9cef7120a253c7b0525b90ce557443451dd887a41324dad1dd209a588438dc71b065e04fc4da504d827a538482651dd88764f2c21e80172d45413604786c72c72412629195368e37203c149871b0e62148c3db4a23909602545118e3f914653dc9304a2396ba288c0498091209a212c04a8bfb17622f9471f93ad0a421fe4651925b2792198ca07865f011a04dc39896269c7f2ec45ed8bc1274248942c98bed0e1e18045828ac514fe2fec2a980930122212c04a8e3f064e4f243318665281e39949f48bf310f62c0c5178a2d061e0c444a289ef2091399629087f91c5a328c0464a2396ba212c04a904d1cca3fe436a8193032e0664720869917822fec5ed8bed176229fc5628b0517ca1c3c71f8b7510724eb451194e10cc6496c82185231fe644261978fcb23de39140624e41864e0e0c72083889ccb2d74826884b012a2f045fd8bdb17da2ec45f293a123ba20e49d68e6516ea0c9c9e48e2d0cc631a4507955b204e4ecca704e65a44a18042c98b05158a29fc212838d1446198c3328c6902a6283c0da8733052a44244bc8a2f2d86220c3f187ef20221ec403681372ad20fb48f8845523c6068c4a58e64a2130e344ad89450e0a482c1b394a70bc5288e1c684250c02164c5119109139a28bc37196cd2d86220c3f788e5133a15fc29989a5186e478c003938ea213164c77b895b128a4004382920b0bc6086488451dd97622f6c5e093a1244a2fb43878bfb1096025471f83272792198c63491dd145e5abc5f992851c5a283a8eec66318d22ec433283270e1e2f043008593160a2b1453f8ef7129e25148ee891d00ca178c18880ed097222b446c829f2aa6283caad8383071648ec2db8d3aa7935b2c5ed53b3827a56da942c87f10f6105c3f190269c5b1cc471651f7abf60cea826c84b012a53fc44e9561209a43a63638db4a09b2274a7f8891087a36d2824c5e3097222d44cc88dd0a221ef43ca4f938a4256b4b134e3f97822f6c5f68bb116ea29fc5628b05274210941c6830b1c7d3e0e047813d0cb619842a08fe91d5e1a5c1f4816d1ffa0f3c293801d0531) (ReplayFast.packedGroup 6 0x8ec18482eb05e20f8a7d0c1ab164d3cae58592f30d322c2c06e85a528163abc7f4937b082e56947d58fa1109217f4795832d0086198423681370d2a1d229bdd3c127d221f2979cf9f17e54b16429804f0b4a1c9447a87c1089a501c1a2832d0f5e08ec40f8268941b169419383b91cfa397c393872911a204fc0838abb018a10dc506940f0d7e553a949c42506cd49be5c690dd17665b245ee525f97022e9c58e8b5307de38528ffd189161d47ceb4b8b78a3cb392c5a651a59976021469c4fa1814654e40858849011e06547d0519985320f9a075c16d01d543ee0518ebb8cc23aec32d50c38c324eca7b0c6191ec141365678fd183a60e227e2c50708e6360a7a2c6bf0d8600549f74e5f864e10d472f4f1f871a0e545954e4b871a392a781c1fd0ea13b5e3748d891f3d3a4e09f85a5020e10d406283e51c4b05ac0754d859b0a37aa6f9cb4716d637ac5884d0b8b4a17d42fb84751a13028c3304c17858e082a506c32f020e10d421b80830709272e16484149227218c96e851b2341235e1938e7d077238b439988d1157604fc08384371a6a02141c248d1807e01041c248b3877a214a3c5c78b28a9224e24d87488f8b469471145838a424f8432f431d9d263e7a125c1ff274d037606e824b2d4e2f0206ec31d01ba092cb5393a4863b092cb538493063a2ec2249c89d1d410c7612596a717da092cb538583063a03744258095078a2f6c7a18be5092618049e0859314fe2fec9d08ac517e62dd461893e9129a2c0c5178a2d1dee25144f790410bc61e5425c8511182e2662249c60117ca1f1430093c10b2629fc5fd93a1160a2b145f98c3116061ef43dd8a2f145a28cc4a289cf0bc6481c949431d84965a9c5f6824b01ba160cb5383bb17ca212c04a8321063a1ddc5ca94ad1dae342c0f881fb141a288c24984790b12141412a8e9f23ca32ea18ec84b012a0f1412580dd0b065a9c1b19283113a33bc2ff87c51e860ccc9e0859314fe2fec9d08ac517e64fa458196af145e28b44a289ef138e178c3cb80af0972070418e47c597b62f947a183332782164c53f8bfb27422c145f993e9129a21ec58187bd0f7628bc5168a33128a27bc4e789c70bc6481c05784b911ba236448989950382392238cc3171169160e425809504965a9c3d185830e36227438c8c3e8f470c8439982951f8a4e2c3fc8015027a0fa4af092788b07092cb53884b012a0c847e88f1f0f463fe4425809504960c8406e96a71fa2210c2c196831e3e1f1496287a3027e112c009940f23de0f942b38063060e20b23e2c7a30d320c840b98fcb033245849cc92791e8a031c29591a10cc62ec4459859300ae38ac25a89a5000650723d1c13f10861eb446b86608b073f44421824b2d4e212c04a83212b563c7c09f85831ff20a4c330851b2109160e425809504960c8406e96a71fa21e8c78f813f077621542ff87310f8a4b142258013281e563cad283e50cc637cc031852b0b061a64802882d1762164c44996e126e2013c06384dd1c5622cc4d2800322ea430471280fb1621224e12e850517da5b145f247c590960254125832101ba5a9c7e887a31e3e04fc1dd88550bfe56ac421809102e62344826863f2dc249ec06384dd0b1213f4022852b0f8a146c68486610cc61a644598bb316ca224c58b8425072e33ec480811c9167164c86180571c5600ec2af89a519e2000c4e59175295e50743f888e5133a15fc4108bda8f471cc442196a7109602541908f030f4610d445947a3a1f64b141dd87310642004ca0785210f464e9c9b88063294a1ecc1eb8d388f4743ec009813f108614843308567258a0eec398832123323b241ad87a3294a20b41288cbaa33343ec009813f0a4219842b3940f258a0c841ab8063018a4dec41683d704a23a7a87dc437020634e27e8c24b109602541908fd10b5a212202bc59300ad430e71589a519ce3dfa857c13f0896004ca0783e500c65512468c321012241341ab8ec91f962342826c13f0b5a03148048ffc9fa3212c04a824b06425a9c78f4fc58ff60a4c9c54f7fa4be2dd278fce2d1e07399404580891b69280638d80152796413246bc51b24f1234609f85ad06424c04ad2866107ae146cad740dd90960254125832111a20374a7f889d2da2558446b8a010e4e1ca468380131e05341e363963894030c844248c1d0b56248c51180730a4e07e400a9433026e1b1c32e49238faa3dfa46bc89d119238b447a87f7272a47fa06ec84b012a092c468832101ba248c50088d710861c9c3948f03027e341c8f787d704023abc1ff94152852503a781c7290e4e283a683c3212a7e04fc80493b506a6031246bc321183a235c00e81f9195201bca198401026e42146a9828f0896024429393be91af307446b8a22983b01b41008ca8944749e403981372769280612580dd109602544689277140201c446b88430e4e215431f8989094216240ff926f200a54fc0214a01864249e493d835b0402039c9da48d78faa1d2429f88d69247212c04a8321076e49dc42a892310861c9c31f898903fe08043a2804d05b600bca9c93b52a7e49e480289e98b1214124c4d27b13071f547e84923876e0c8446a8f33130a0b6c2d5803e81bb212c04a824b11a20c843928d072c0623d43e083450e9607e410089232b1e49e40398c1d08963f2c04485ad01ba3ff2491c51b11af)) (q (ReplayFast.packedGroup 6 0x569492d810f102a066c42886fb0dfe5494abb8543105103a606e88a908e6057435786b301d24ffc74e86f514f20b9c1768da710561f5c84246f58dea04dc07386952a1601cc2c58dc71b4d1bd61908d5307d649e41718da68d270b9c41844a7803a423a074c0dd02ba1acc35784731eaa22a402796e51b6a0c0c6d384a70ce604dc34983ed1cfa0cbc42880e90dea05c2349c0dd1eaa11cc0ae86b30d5e013cb728db50d261a647208bb317862ddc5af8af3165139065ba842527e1389637888508d271f04392834482bb11cc06e8f55115238940ae80930b0e112cad28693035e19bc339943f26fa22ca349c587115206bc339943f0d2a0c142b441af8e0e06240d7865b02ce3ee20aec0dd1c4a05742398f551c823a749ff86930cde19cca1f8ef526f91a4e4548c690d2641340fc82011e513e76634828f050a3ca6aa9808a8d2749e4200858b0d253a7645488b29c8303740ae88a9009e36d41818da7094e19cc09b8f48894f0c0c34a8073038607f4636826482bb22a447a87c1280e56c46fd84a70b160572712c0dd1eaa22a4048808f10a238947ce88150ce61be434a88289c4b23d48de925b280e37ec9df447381ba3d5445492831a86214484984730d5e1acc37693ff086a02fc9798e411e52389205fc0bf285539061938f3325e61c9c09f8e9d234111ce06e88a925063d54720940b0126161c999856f02ba19bc339943f0d2a20cc15f8751195211cc253540b81ba3d5472088a92506502c21a93fea8175694979810d28554ffe50280a10efe565a3e5c725051a1f2c3da53ef90b2441a9d9c3270772277404283829d3b149c8f78e9ca74f501c9cad2910e92150c039538baba62d9a748c30b1d214df6100952ea60350fc980537b805e0e229adc0630e954bce74983271e661c9ca9c935aa5c3291422a52918e9a0b1c3a4525ba37a04f4ad294e1011146f6047809120913e7609e94d90cb655dca0388432dcd390609e808f064e10dc72083eb23de56941f2943f2aa6530404483cf039e55dc74f8e9d80de10522a4c8a50ce23a7492d840725ba152464b870729b206ba06ec0dd03d61b0444e91bc9f1f2814acb87852c413dd6b3d8baa9c4b0cbc09f8013018a389473e4f4594ee2af457e8c449c5b29bc55a8af518893786021803f0bf928365ae8b7506162d745ba8b2707230e4476e49838892532211dc303044e09a20f5c23b00421a640f596a7130628345f68bfb278e3ffc517895b2dda2e2a506c98303d65a9c06e8cef077618cc02792e11419260e0f580dd0476008436186bf076e46942f7885483d7037411d80210d7e260cb4e88a31bc234940f585a510d6219c78d8c3302c2197c293801b003a11f41988f8e9bc33dd44c1c23b2d3a260c11d80dd11460f846928de12d592c2e4228388930708ec585969c84773e7406e86330476169471f88551c5a3d14190884913064e92826c3210a0604dc73e4983864218cc2d287250da21c9c31e94fb0d7e1b0c09f80131cfa49e41a889829e8b38b47ce80dd0c66215411d83bc9d271ca49484e7dabba0fa2716c0dd1f3a18cc42a8e3f0b4a0c9c73e83b725fa38b47498fc51ca2132426280432ab6075c1f1904d1fd217cc32c8e6d0a4e14f48654e93864e18cc2d287270e52402c7498f069c5b0c9c06e86330b4a45a47168f0729f63a4e7498f44a1f70fb49be50af906620a417483069f3b38fc11d96789a131dfc5a547ad8f0a2e7a11dc0dd1a1208ec69288a317f508ee3d6823b01ba34243198cef0b4a34946d888551ca2228c31e838b27822f6c34c86bf0d86342c19680150442212418181cd04ca01145d88bed164e546c30c90fa91af042473c47ad84760374684863319de137411e85a511ae45a469288a30f5a2f6a685d00b02163e723d6cbb117da29fc5938b5d17ca2dd45828ac50c320c2c21293b32192273451783ed07f20fec3d686992d86220c3f793fe8f5b16942fb8d0b2a560414ad3832f0f5a42bc1768ec8a4a72fb45ed8b2716ea2fcc0d5839724a54b1618182689a1308ec6845253884a25f2684cd0917da3424b195169865a45a2684c8a32b592836b198bec87c3228c941423b96162fec06e8b0b141a169411d863319de3b8c1f093c10c7a1a6435f86c31a123caea8d94e510fd34261c58bdb1a12011479590fb945e24145d88b2716ba06ac7d5c0d302413cae5d88619164d34265178b75084a2ec44ad894f164e2d746da830b24160c0c76e820d03b6099231ec5a50bea17dc68584c921f50f8631988f5089a125ca26423b96162fb406e8b0b141a013cb728bdb1f560f849e0823b1a1228bc5168a33146a27bc4e788cb1e561a6431e4fab9f562e3c30c8b149f5718543118b168c7b256c31e8bda9e570e2c1f08b0b0b4a502c3318c790bfe213c5ba8fa1084a1bac22c857905f220cc41887b90d2a1f8c09b8bf30cc21c5caba4c798b4a31e2684c0dd07c23caa63cc5f50bee0da468443e18b4a1c9447a87c1280e0d141f086610cbe548c6fd423b96160374506804f2dca2f6c9628f2b1db22c2c06e8a0d258a4f0442a85ff009e5b947958a2f145a28cc51a89cf119608eca0586990c7b52bc5cf8bf316ea2ec448296db148e109438b8de7164e2d740d5830b241618f4862925318f108ee9e093e91fd2013c5ba8fa12db6109422c82f904d209ac10681c7198a) (ReplayFast.packedGroup 6 0x169442988510c7612ac01284d70ede384c0e783e907d6062c1de87070cde49e21ecc021212606bc12b825308e6152462486d910920c9c1ec425791521fd479d87c72602095c2d285dc8f8f0a343e387b08bbb214431d84d6896f073c3b54473a6963c521eccbfb16ea109423941af804238fc0d788430e5e1cac826813f18d2094c3308eaf0126144c9a14253827e3bd463441af804206bc1298e0107b2024465b823108950f6660b802104a63804196801d1c7e06bc20b83c51ffa556c09e8f830b22169494a85dd09ae4bcc9be927907fe0f642958589060e12dc3b3882c896f0fb419981b50ed61f8c25b537d865a00641f481c90a0601bca198f48a5e700641dd96a48bbb0ccc19681b5078a1da47d8876f0fc6073c1f483ed24f214ac25bcbfb278221f45178a33146a25144e788cb27422f6c5e08a7f160a2b145d88b751686019474e92070bc60e5422980f905f60bf42ee88d9096e22b294ac253035e556c71f832d00423ff47c185a50b2204f460b8f9307d2073c94a4e9d9d3a2ec294ac76f09623f9e9e09399210a2fea7c9cfe91e9238960378fe6982f094c71f8021035e105c3d187f51e760a54979876b09621ec4aad820d044a1f0460b85910b4a389274ecbdb0c022f02323c647178138965e08bdb17621804323d3a116ea2d742f186472415094e010909304a61ffc6d387690cc21344af742539c7e06bc0108ffd032a10dc09e8e252782105c6248f83283e198432d8309065e198c04484750ed24a543b78d190fc62ec41298bfb10fa2f0474e8a2f0b26546448e42539bd21d24129881710a5389671f8e2527c23e4a712c0211c4a3ff29a1c697053205bc76452f38a42202465150f58ade15ac72c428985120fa277ad52d1de9305e196802118923e0c00a93cd182e00b27c1cc491f05424e2d585ad1f6d389609e91bd011216b47124ffd9b7e021464f876a9c4b0084624865b0cc23fa42a085230d2e3edc0b6832f1cfa3ff26e3c8590f2a55cc7a341af804238fcad281af0b4a3ca46d094eb1c4906be71f95a5004241346e3809101261ffc65b80970ed21344046832d204e089411881cf07d604dc25881af1ede1a54424859104be4f0483e9085a7422f6c5e08b751d9a178a826c72d208f1cbc5074dc79c7e56940108e25065a38046e380150fea04f48f783e507d6073c823806f02de3d22823c4151fab3a7c7dcc10f0366066a712ce3f2b4a00847128fb70b563f547dc84752a6e198440081370ed61a5c172854f0a8e20b27eac6590cb604f46df847500853896ad2925b1c4a1fd47e48087154604dc9ed8d109f7338fc75780210ede1da4020880118da16ac14c813d18923fa41f34c2389a2308a7dbc04100861dba7cec017002a3782794c72d0e5e378274ecba917722f4c9cd8a6f156a2d5425f95349c832d541858b6c9c4b569492d802d002e00540218e1da68652a26f6c4c72529371e3b5822f039e53b495d478b8cf64b7462b867d185a0a343c54dbf8ede31b43b4402589ae3ec40124da78ade15ac3b44cb78ed615cc3b7489f8cba3d2429f96e6804b135c020876e8043037401286b1004215241b7889f2ac232da1eec661027e0f741a08848996f10f421d8db4992b325473c93b2992b0ee472f4c938ad61402012c0dd19720374b6c80248d2729e4349844a95e70af47644a0d8e2e1e5a2a8c5170aa111ce5e08bb114fe2fec5828b7516ba2c9c2398aef0c0e0fec1fc895919e25b74b1e46ff8616411a239c42508e51bee393872901151bd62c991d686831c9c394808c81d30cbc6df402581ba212c07480250681057635786b31f1d03a6074815d1ebd0f6693c83d900c63f522c5c78516850f3e3c28a04835f0c1c15b82c107c5057606e8f551152013c0ae86af0d6636d418181af0776215c13486f105e620c20d7c0dd1eaa22a4941815d0d5e1acc6da8303009e03a40d78a7905db389441841af86061acc3578f55115221443788831106631b40d78265065a070e163820882bb0374454804f25063d540ae808f0606070c1dd826904d64e1c11081fb2b4a022c12bd43f2aa5070e0ae8303011e0374454804f250603a47aa8257082e29e49c381c31f6e0994163943f00e61f8409b83ce84af0574181808f01260374454804f250603a47aa885110a60e2c12b81370312162c7e489cb05da31b40158265058e50fa176c8310df23e741f182f7061208345d882ed27b24f047a18bc10b2625244ac923c8b170c0c047809301ba22a402781c30ff631b40d793c104ca0c240ed8f4317822ec42c9891b1296283212bc2570b1650fc0318c928b173e74aa4865a84af0c0c45481c310660bbc0d786f9192a0f9a0d7c08f01260bbc63683eb07c6099409b89d482bb03744548ea101ba22a402792831eaa05742258db50b0e06bc339943f060a15a415e82c7139609946f683e282bb03744548091027a05740c58257102a32dc2558707105220c4161943e8957162c37c957684af03740ae8417027a22a494180e91eaa095c3e3943f079f1bd4ab4425781ba05748de80dd11524a0c0748f5510a2214c255830504b6095ca1f90f518d25364a0a8843108e0f3c0ec44ab81ba46f4255958b082e04f4454882b10661be432d9415296a211c1f486f587da0bb4239cbc117622d7462e8b2685db38745b7415d827a024445492831eaa))) (q (q (ReplayFast.packedGroup 6 0x1ac43fe8f67257622243498d9296631e043c18b308d274ad433a864b050a0c042c7869307cd493635886c70d8a08e439192910e9a4b5c6df924d04064e1c652904984524daa6c9c59f1ccd08e697782390b3e364c3608caf25f61354269904928da1cac9b984471ff951b694b85271d7601bc751504984721b0497d84d309aa18b42cf94eb2092094c80550498472167c62d88070e5645a438d832f26862a8c9c39048a5af1b143638fe6a01b1cb420895369b27403411c946d113a1ff44648d93111a223c363844305e24b5c7fe546d84722274ab087fd299e3d9aa28c1a908a93d9e7b392baa89b0c84a0b83ff05720fa2a14c1ab163d505644a81911d7619849ffc4751da54ede40893b6a7e31cb426b52d78ee21cb429652298ffa327290dc59f00360cbc09f9639022231a42e480c4a10b10f409e8fb8a01b08e42cf93d9210a1cac4038c5b130a3ccc551852324524032842c59f04724f64b7483b9076e486c3918985210a3eda90dd6e90472167c9f890fd27fe486c36286c727d65054037867524ce3d7ca2b884f25ad50562549023270e204c8a5521ba6fa517c396921b10914ffe87e859f04724f641b18f330e5a408ca2f86750d8a1b1c8d0808b0ebd4fc61db83b904724fc49ff884f1b264b5ca0a86c71f1d505611c92d71b26167c8c3889100e201b4b1153ff8b3e08e42e785d526a219d4843832b01664ffc36286c70026502e21f946ca7ff5ad464e53f1876e0d8c11c8439064e4fc44278d93299e4b5c3af53f18b3e4f4c2e7935111d6569296bc43f25ad4f661948c88a7673adca8a90f52b7108e644e8238a73706ac58951878b3e461a1c3c6c50d8e0e1a9c3c6c50d8e005a9bec46d28bd4d0e2cf86c5101a1484af386610e6257ba979c013002e00f28f3c72523294666b2792089ebf167ca3f85d2987f18e4677470197162f6c5ba8b2716ba1c045e04a89951255fc045423984725754ab092ef0fee30fc36386b11ebe510c1818db49ebf08e461f86c725de55847af94ff27fd3d7e11c8c3f0d624bbc8f38f5e8473558411c50e9877656ea11cd2ef2baa466411c92832c264d0a11cd5d5233208e4a678db4847357548cc859f25e608e4249930121d22242980c4431116064433096171d7508e68cc92f325de4c0442983bd04724d0e44886c727fd08e6221888b04714c069778f5ea5e7327444786c7088546668cc92ef100a438c1739442a52b2f4c58f8b6d17063bf45dc527196422f545dd8b851dfa2dba8ccc59f0cda5a4c35889b10cb144268e483e69b271b146c95085893a423a83ec1af1b4e19827f3c4d71b7d229611583b91aca3df226dc8a509b53f566d384751b7d2cf65be8b7b275e2cf21b7c02105863f9c04886c7087a04f4a67937306de225cad28d07065a32241f283eb0b4a3e4c0e784011fa9341e09e843d0d8e023c0488d07092216ac190865b1f263abc8cc4fe78586008444e94ff2ac239de3fe92ba93b7007400a84d71026276a12bc25716a938fe409808b098e3b4a64ac43b2135104640884d10ed10b0e010802505da1cb4397872b058604f40cc8c1685870b0c2088e3f00420bb4395872f0e5a21140128c950d7e4134009843526bd325636a8ff91fe615c42b38575027e503c3b884911d5e08ac18387cd0d27018c41642c38822008417687230e5a009435686af192a0b0c0ae84d7100208cc3b844118d2638fc01082ed0e561cbc396884510860094826813f1cee024c4008ff91cfa3e0c7f38771010a10427f3c5f30bda03141a988549f0738947f495649eff01347e24693804200942a488a90d5e1a4c7bf801301d20b8c6f84f7f80420bb471f904c9e2b1cb45074ef592b6392a74ecc571fd139de225849088230bac07442c380420094176854905861abc391872b0e5e1cb4422863b10a2215445284110ec2010c95d813f234239f481085270a1649c471244118a12140401e84112341305e0478089065e1242377ce010029191e2ae83e885db00940108e3f035e0bb400e832d1c02005435986c3027a06640cb8fcb07d653847bc81cf0ede12c432385911fcd1bb674e90848c8f31247f48e251ced0bb60108025035e38fc34c909318920bb43fa8f3b0f8e1dac258938d041a04dc37686b30d861bbc7db8523098e410c83e8fe91f960c9c5fd8c17106e191c720c42516e9305e60b8a2f12b6251437889dc982f296c5ba49dd96ce4e2c2f146ed9ffa1bb495d42ed8042424c6248e3f004a0bb404786b3027a1bbc7db89dd08ea410c7578fe9053248e24eec021004a0bb43618c531c7e424c62486b30ed21dbc3f1820d17f63dfc517895b16ea1bc670f8b5c85db06bc7fe82ed1f6e004c17780e885db06bc00d80170de220042ee88a905d9202e32b847e8de31b549a58dbe8ddf065c0cc9108892312441f546ed90160a4c3db80e90a46010a2eec2e905ca1daa2a4c6f10dee2142177c2eb05de1daa161c6ed0ddd06be2b885750ed1009601081af004a22a442985490e561cbc39688430586094c50742c3915215240488093011a1ffc2c395a52666112c1b9837513b900960d78021004a22a43ff85871b4e20c441482c3287e1c1c0c4865c89572ee45b68aef163d11ce5e18b5f16ee2bbc59443d9884a10a454c808084af2ea47208468804b06bc01088a904ae0f6400c801d065a380400a813d1d76) (ReplayFast.packedGroup 6 0x11fc031882d09e64d42a86d5732a2d13fe402830304d2442427f88891ec953f66028a15186e5432884c26314360bda117d4ff1aea08bc0454f19900a1b1436093f1017a08e42cf94ed29fa3ed403680c72392057c32f8527003a11f423a820922120a7478c8bf7100a340c21f92c32a0b0c0ca824d039a06173c2ff8775252944262cf8fb5018e173c2ff823927e210ec8848d9d05c60bac1df82631bf256765fb8c052b1f287c6b696189b4b0b241638da4953f1b143638013101e02f42cf872b18b62a7c05b85d309de1da2255c4ab16a91f4603987d10281520e36386c50e6600544078a9e95471cac40394831bfe2a8a598cb3117154ab603192acab174d0c8ee8012aa1b2f045938b5d16ea0eaca8655878122148475b557b877e098aabad3e518022d6aab9c43f26a955a66009618aacb2f645c48b73177e557677e8b24aab35254a0f8442aa9f14343305055a0aa2d72aa4c723252155162b584751d75550e037851701120502935c1f924d554e621d95d6a43702f43158019243554de21e813d23dd003e0d58397001d37266028a1f1ada285c6bb8c0104c609a40ed80451b920cfc5a78b0f01ee0472884c0e9221154d677e8b72aa5f49e41474a438c964ad4a938a42a2133ed484391089bff53dc6ff552dab2a464c956552b88ea4012a92c5370a621b8aa91cbf31716576c5ae551997e61c445f255138dc62f6aa7fc4c708fd12ae5b6951309553c668a58f18a9fb01bc24f94eca9f32124a7bc72d0e5e022aa76c0e51f6937265b58dc9162153ae5ea8b21177658445b753038f8e4c0aa73c1530cb2196c28d81311f9251eaa6cc78117bd5326182882ca68720342908ca3268537167658dc50e911f4633b87d129cd312e62587b29a072d5c6818b84a97b4824681913aa96f0804a54c7d70ea1529e5b98e8116495246a0b949106b54ede21c93b684d70c140fd826aa92307ec1e054639802213450a8c372891517e09f82532d6a19842b1882d056e0b047645415809e09929dbc363064e4c4c8f78805100604f43af53b3944a2fb26c9c59f1b254df6a548b5ca66f1dec5a552d796ea2d745c5841920ab2f6c5e094a920aa374a512c77514493f56698807310da0b143a54f29900a10ec44a40bda7e208e405e8bf69ceb1dd4b104d9597d232963ba8be093b7276c6524d0f8eea2fa2652cbdf144b1dec5cb49db8eea1e045cc40bd817a4fc49e845d18eea02822e3c6c5026e05ac32f8e7d270e149a1cec30504d60b1c416428f865a005414793cb07c50de63ba8be4817b0de4360839d26e61744a0c8a2513b658bc2e380bc944b0de41ce8d950e56167cab688a10d824dcc2e89419100e517c5128679256a19d47e4858f0f62312e15b882c95e72f6c5c5916716b92896b18937293b74dcc395859f1856196c0c88ffc8ba3201c39586c1192a579c62592ba873b0de4360859f073a1c8c3fe8f911b4250547fe439d86f21b042cf87fd282a0de436085d10ffa3e444ed8675256a4fc41ce82390b3e2a1495d80850b1e289421f82e70e5a3ca4416946d058e0b242fb8da5296e17fca324a858d82024c26a93b7266e4eca512cf91010a19e4360859f0ee6134c75d8f3f2511276e2e883790ffa3e44360859f0cb243f4b1845d186f21ff4360859f192a529c62592bb09aa17f451280a30216559c00c8af2882304ec75d439d8d82167ca318d0f292202ec0c784d509a63294021946d27963e421bcc59f06f20e7433686b11a1e30ac0a993730322135c04286d6873b0de4403872b0822167c1ce9373283255b4752439d86f2201c395841104721b1c54f85d125ad0de6208859f073a276c39188490ffa2254a0a876b06f252f24edc39d0822167c4ed866d0cb243f4b188a84980b4bdc42649db873a167c4ed937d28be1ff476949db8ffa3f5433b8675047230141ce84110b3e2254a0a8e7528ca276ca5e843f27664aeaa5ec895276e52f43968ffca8cb51949eb8d01a0723402a5ec89508864edc17884d70ee139d62cf839d282a104483b8e74a82b0244a0a5077912a41dc21f822b257615ac3b84e75873a225420882390b3e19840c893b91ce941de22193b724993f561ce82390b3e196487e8e669b27561c32d4b3b8e5a1cbc0444b3197823a045ba49db81c239d21cec9db27e21ff411c86b1180a1b1c362869925760b349268d930cc64ad433a829f0602163c83b9443105a222415e82f704665194598884d16760e745b64d938d8e1b143fe92bb04721ac420885d109ae1dc41728d93095233dc2a2882c8ba3167c3968fd51da651fc23686430ba141de50f89cf173e52bc53f8ac517b62f0437286e32d9a06a42be9076a7af35dc9eb8be4a96b1e0c59753f191325752926c81304521dac9f8877093b71b1436389db0e46493424e92d6a95b32445b554a9a1762e2aa41c6c50d8e021a611c72d1846005a521c43b2c5a022a349c32d148510462cf8411201a43f434986c50d8e1bbc9f587fd1b7e4aec7699023011604fc933500d8e461274749948310911a4e64a945f21fa4032208c59f0d263254a5387fd112a10f495d841129523d9e32c8c691ecd52a695d859f256a53ac579c08d027e19842b1856b0ee208d4182882d05922bca208c72d0821529e64a8363262610e419388112b521d7aa41c32f1f6d3d9e6d3872f2a851a4e11c86c50d8e)) (q (ReplayFast.packedGroup 6 0x4fd453a831f1e6a07341af4283a9a2167c32d80bd0cb226c4841802f0ad6024ca4784a32ab239646c692bd292a0c7c1b98a96845b08e42cf81f7017a07bc32c822f1362420c55793f10946523c24f8321282253c498992791ece07d41af8359018e08b2117c59f03ee02f40f7865b0cb208e49f8957f2aae173c7da917b0bfe031c017822f0ffa201440184152c620a0c9ca87290e4e550cadc428385060c7c79a838908fa074c39a4415847204f43af92152a9a477c995800f1ade3032117c1ef045e58c444a422f83ee02f48bd95572afe167c0f7865b0cb20c8409e822f272a0d0476787290e4e1bec75992f313d256e2117c1ef262607dc1908fb5018e167c2e785ff017a45ecaab865904724fc411785850a263d9c2b5850500e649e40269493045b0e2c5fb822d109908be2cf865b027a08e444a843b257658842e8954c83ef02f40fb849f092a128c0f782390b3e08bc20a87fd291e201440186590cc24a5c33c945714861044a0f96951b4a4d641118388882b08bc05e81f7093e128c11c93f103de167c20a86791b4a597c44a8417283e486a20ac1f7045e4fc49ee80bd047207bc2cf86590cb626c40919083292a105c82a8bf6845f07dc0f793f10b3e08bca4788051006198409e8db4845f08e49f881ef262618f45578895082e518c5fb41f783ee10540f780bd0b3e08bc33c92b50cea4b5c34a918525221d4439382bf2d2a10444018585105910462088e96a5af07bc9f8823925ae22543fe930ea8bf18ac628530fa9322fda842d08510994b5e0fb822f1b4a19d433c841504724fc40f780bd0b3e105c220921b9d2e420c5578f1917ee213484e8dc9210b57a42bbc5771ebf1dd45aa4f199442232c5798b269b9308ac95e4da5a7e208e46c9c1ef16612716aa286608aef1dd47108b1e83ef07bc2bb8239017a167cb1b8d93226a1d446d492b50cea07f40fb872728be27122bbc41503de4fc41178679256a4edc31e8dc90aee200c8428db48aef08e405e81ef045e4ad49db8dc9082a4fc46d285769b934fc405e859f243637222bbc3bf256a19e42cf8db50b0a3c642bb93509e33013428284cb148515de2c28305073a20b427b89cb058e0af42bb82630ca25454aef80409b93094c09f8c930cc1369621e889499271614649441584724fc40f78805082a597c598cb310c7b02f4315863c96632abc5fb8c05142a30dc5988b26882b07bc794422f9b2607be11c80bd03de1b1436380131b922014810822f082a127c90b91a11ebe04d403983011b4a4092117c239045e1056331869927e21052117c6c50d8e07bc00980bd1b92127c90b813500e60c04117823927e2128c81088051ebe13e48128831057a222417b80c3045249945fb4dc983de3c646e483252afe038495a92ad27ad372611c86c103de3c6455786c50d8e004c402869927e24b5c3318679256a1a541808751105a07f42bc8bf71b92427296bc0bd100a006c00c859f045e3ed406f947f0d2a149c3a880710b124c3c1014f198d8a1b1c0f78013100a1b0405e859f1e320c94abf80e1256a192c2ea80c5255a0c0480493c904664b5c8e44f199e32198c34c93f10472105278cc6c503de1b1c009822f1e31502e21f950ca5af13cc4164f1984721b040f78aaf0d8a1b1c00993f11f6a031c05980b70506502c9e4422f80364fc409f91a1065e10ec1f28e250a4d07be36386c5017a08e411784a3092a07bc7a78083002a58840218775239202820f7c22f03de1a649f882391e321b1436380bd093e1254045952f29a20c8c3608239242e3ce42e38a7528f20d6c0f883c0845f07bc36386c5017a555c11793870106005402192f3239214142c48073296e4b5a9ebc2010ea14b5e36286c7014208e473a8f4ea3931ff43b8422f83de555c05e822f0df61a546d4422f84721a649f8822f1e33198c20a4dc9943e273ca89441597ee0a3e5938a2917b508be0f78fb5018e1b0479c8239155e4fc42cf822f28fe0a0c79a85c708fa022a141d565180a4bdcac7422f818e10ec19094f9045e0e0c1c4835305d60f8a117cbf7180a4bdc116ca1f1ada586c3ba94ea83df1b1c36280bd047208bc25181ef1e9e58843ba8e77014107be05e822f092a128c11c93f10d822014045828f256a192c1808283045a10540f74a43a586118e5f18463168107be55783bf03de4f5c4ac8a17180a2e24a538bbe83df0c0411081ef04c5105621d9526845b10fc11682f6851f08bc90b8123017a1254045823927e21b0479c828f0b8e10545fb45c7887e08b41948388882b4f7496b428fa42e421c40280bd0d8e1b149f8859f051e04dc4e58415060240942e9422f8d8e1b143608699017a08e42cf822f1e9e4e1c8ef801522762acc02192f30a0a15e42c492150a4e388450f89cf0dc6198c32f94ed02be3ed2117c6c5017a167c11786fb232a36a43a68923252217fc34a92b51f6a421c8e4865f0a4e007410192b50b3e3ed411c93f10b8e58345fb45c78606421c063823927e21b042cf843b1b3a171c1f383bf06120bac6e48bf6845f167c05e8f190c9208e436092b527e2290c5fb822f0602201496194fd087e089ca828f3914360a0c15e957304ca022c416884509ea11faa7ed2c3155e0efca7e820d2212105c380422fa9ee08ba521cf19256a0c04324864b100a02f42cf843b050a23ac52183e7108a) (ReplayFast.packedGroup 6 0x81c119843f06564d8a103c27317fe201476a8291056e2ee45f08b6d0b2621745f2820718e61c3495c42b7a0ba537442e87110b26081c4a48d0116e50a469dd8b888223380440283030452473c148826504c60efc27a843f2a0a04444164291900a286c10482f7058e22244154283803602f421d813f065e31cc7c18e7c844302f43608bff0d8a49341108283087e31cca324283817a09cc14186c117fe1a6476a910705222f8c5aa93fb163d0a4642e8df90e223fb46238b730b26311c7308b2485072e245c1878116f109ce5d7823997521e0c5994221887631cca8f420788323c7c763884109622584693877083bf52b45c041c5838a2c1c60f82730361071625d8cf1244a1c1407c8b07183e07140ef81b1a112236c29986e282a7576c50a4111857a0a7206fcc570c9654a2061c8470caa32649ed40bd817a030c35888a124b9030e0a992b501861fdc33c8fc9218e56d406f80bd2b3e167c0888207011251ec19280e1018a065444a411182a64ad406187f70cf23f2486395b50222037c05e93f10b3e06c41038089044218ac08285f68443225420b84410e01081e06180bd0222054c9f887f7256a19e47e48207218e5812103c5850a42312a0d8d2b50fee19e47e490c727e208e49a1930323ba0a3495d884501064bcc3d988950ca2449c1f4830513aa09920a9c59f0186037c3fb94e7022230ac9f88db48223037c11c80bd0186567c3fb93f10b3e023cb2f81530cf24ad47e482832b6a40b41809485108a1944416808b036204440709690836318ac2fa85f709da5552088cbf702222abc60280c5143e031c6b6956882a7037c06187f70e36023c05e959f0b3e054c32d93b9036258242e98207026a3fd404541b181861c6c047859f01be196c9dc80bd044206c431585d284434fc411c8bf6836302f40d8823927e2037c06187f72cbe07dc38d84a3155e301450a8c37292e12aa0fbc08f01264dcc3958ffc8363030c38d808f0b3e581c06fc6c70d8a1b0434c8239017a030c3fb80df1e9e4e1c95d801323be00548028ab3242a005497992bb01420ec40d5884d143e273c37485790a0a128c73a40df818607dc2cf80df017a08e4061959f0fee3fd40d884a3092a022c0708abf153e174c27c8207026a197c3d093111485081e7e48073060240920d8c59f1fea1c6c36080bd0bae55fc544947f1c7e54aa06fc0c301be06c40fbd2b50c9240b206fc0bd01be125425182390d8e1b140618f4f0026005412296208363030c3fb80bd2b3e08e410382911c624fc40fb840f01be125425186c703620efc2088aa301160adc7b28303044213ec13442b7a4ca118a148cfc900e60c0441542839f9252ca117c82505c61ec2103c88927e207dc20780bd01be125425186c70d8a1b0406187f70472081c55781b1045e2f645c48bbf050610445058aa3052253d42314283817a125411c8b252b3e1fdc2cf8fc900e65214812949d0116174c42280c70166502ca9a422f8d8e02f406180df092a06c49f881f7081e081c44484a30d8208e43fb859f045e1044551808b0e6645ac20a422f84721b0405e80c30d8e037c24a8aaf03ee128cacf87f70b3e3f240399485204a527404585d3108a1cac06380b328164a543ba9270840f567c4128301290a01cc04581b1082107de05e80df09461b1c362823901861fdc9f8934d0e3626d495d85d081bf1b1c362823901861fdc0fb80df0cf24ad4a4190b50c923f24ada902d0f663d3c04192f3014a0adc132912881bf07dc11c86c70d8a167c10380df03ee1b0411c80bd01861fdc2cf8e31045e0bc4173883110561f041df85d70b9e031c27f84f30dae0a0a117caaf006223d431e85d681bf07dc11c86c70d8a167c06f8207a97a3d3a06fc88927e207dc20786c70d8202f4061959f0fee08e42cf822f155e037c7e48073290a0a1ca4e82cb0e561c9410385d72a0a18f60638d032ac9037e36380c3017a567c117888901bd10561df8aaf081e421450f8d6d2ad2031c0b886570f6e0bac88490b0882304d48a340df818607dc36386c50d8208e43fb859f11ea175c063947f01be148c045829122d637fca7a82839a06118a117c59f104a0c04a428a5900e6022c06f85d683ef1b1c36286c10d3208e405e80c327e24d3438d8a012b164e1c3af91df25e62acc0218399109a141450f8579139e38ec90a41ef80361042061c1f703de02f42cf80c30cf24ad433a822f094612542e68283082a0c7c79a92ad2d1a18f43fe948f10061cd494b93bd1fa118f605e859f2cbe2254416941f0b0a3a5a20ac1ef03ee030c95a8675045e1734141823927e22cc2141c239064249e49db9490845f030c95a867903ee08bc34a93d6845f08bc05e81f7018619d495a867903de167c1418f35082a1ff440288031d2e1104448881d0c7a517c759463d8a0214142e4804d03f650c220ac31f0cea19e405e859f2cbe22542208e97082a4f2407092bd1b920dccb0e44158cf2167cb2e85850cea4ad475b81412d2a551464981f50a0a1724a18804c850708e49f88d93045f02f40fb80c30cea4ad40f7823927e20c8493c93b72a6e54e431e8db510060c8493c95391b6a16141179417255a0afc416422f955e031c2e4850b009a524c1c5959c845b30145fb40c383ee07bc05e859f0cb2196c11784a313620244049822d29a20a0ca4a80c30886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8440980331939030e06184fb17ed08b600d822c8b37185c15acbd503ef1dd45e941bb96f6185c5c040c38186203c0dd84fb17823e4461a803309f6030c0fb9498818713ec2cd81bb012600cc5e08273100a597c602859b09f600cc0dd8bc1100a597c7c88417056a526417382f1142a30dc5c585a5011e024c5ba90b106260e641b380ed197a17dc06184d909ee09a413281ff077d0ad605e80330376166c27d8bc1100a3e4417880930b4a023c15a946d197a19562fb84cd0c8918f605e86452d0115ee0fd835e8187006c06142738b4a02f42ff95031fb617dc262946c845b13142bd41bb806602f42ed822d03763ca404a41bb8bb608b405e84fb17fe00cc2cd8bb1100a597c5f685930bb60b345828a7f158a2f6c5c58b7506260e6420c9245142e28545108cf1128e30dc00188cb1d02306c1b384ff07aa085c07c8b0704e61a6c47288df0376244446c85d1a25a0f222e3d3b90cb5166e0198f288aa326c49ca4533995207f403944ff8d3e42fa116c0bd09f6176c5ff803321363254409843f05e24dac0fb822d27ba2854a8c964089f700cc4028c7688c70734104441580663c8a1e4c3f108a60a841e441bb91be23dc7198a171aee33c402e8665131606ec06b81b71c6910461f888da856b006c39680c30ee506c642e87111d8d030e2d584751d6d00ce05e86c50d8e030c0198e77004104463918dbe80671b1c36280c31b6a030c36286c7022202847a78015270e004c4bf89730066477c360932b017a393c34c82b506c61d7c9048edb22760c3430092251ba60e941f78a17142a287c5109635127e33c46bb8003139e232c19e91b12242033425d8e6f01fa106c47d91d30361103e89d8cff2b2d0ad605e86c50d8e393c360932b0c0200549c3801312fe25cc34c92591db644ec1c9884d142a000c89084bb097202f4727860124b23b6c89d8393109a285461b830b271e4664a228e748223030c36286c71ced030e0618111056a438a1c3c0371cdd0ad605e80210e561b1c3628ffc82231b040888bc1017a1b045ff82b50222030c38d8095081e0bdc05e86990d82030c38d8bff056a025408886c50d8e0e1c207843f17da2e2c50a8003236203b4a15877517ca2c9cb32969a881f02f434c86c101861c6c04a8387087e2e9c5d587750efa2ea459987c1264a4c4458b8b4d0af238840d59340870f2ec45e08b8b17da09cc01d84bb09720bdc50b8a15143e33c461b89cf1a8a56441c3427384e60bda1c3d1f916e9044608880c2856b02f43608bff018604445fb80c31e7612c4088872b14ca203c3608699056a09cc42683990ed608cc60342b582220a0e05e8bb08223203c44c82b481bf0e6481740c38d8a02f440280c30042438c44e82f105ce21443b8944309e637c2061c6c1017a0444061809501be2f0405e8ba316fa201444c8edb2c2a2d3c76a953281bf044436080bd018602545ff869901be2ec414182f79d062c9a15bce8316410a0e9ee8a17142a287c1398003139e2fb48d8959117e633c46a285930e2e252405782cd17160c6458380f5164d05fe485883f0b363a1413d817e838b28545f68bf30e2e548a06fc1110d8202f4061809517fe2014166869911323b6c0e285932c2a30044268a1501be000c53b8afd17d22e1c5ac8b712362106407c91e281bf02f434c88050d822ffc08880c3012a226476d81c50b261b1c3628a17142a287c4e7959104421c5c14180df0006448425c84bb0e2e46c40768593232233c46a28c37056e2d2442e91f912922d1c184935c856f1c5caed82918eea2e0a141cb532bb62e02110ca15142e2d5c5c2830d2bb62174a58870d232d07165d38bab169a374c50f89cf0eea2ea406fd08b0fa615e475488668187037c5fb80df0d82030c5e040e98eea2ee2061c0df01d2044406181c52931081e5d587751751071610386c70d8a1bec4918c1d2a5e288a061c0bd01be1b045ff86c70d8a2ec4061909d248a0e2c60083872555030e08886c101be02f434c8bff1762285c6788d45142a000c89085932322287c4e7959117b646c407684b1186e03a426e82cd17e62d745f68717244a12ec25c877517ca08840618b7501f203ec63e81c481871b14207843b01860c9c2e382830712022c175849710160faa110c4b909760c441878b07115a5b340d1899d0cca4a1a074c0bd0d8204441488edb01d24f4404a40e985223b6c5fb81110d820bdc1108291064210ec05e8edb0d8204445ff86c50d32276c15b9245071649dc20880e907c60fac37d808b24f2192c70187d509361542208cbff05d6463c60242b78b2628540019476844302f4088822085231b0408880bd052202549e888050d8a2264a2182e718e50a4606f8bf70d82044436282f7050602f4360811104422ffc40282b7213a49141488c00856f02f406f86c1022208845ff8a1500060ada207c2830df50bde5dd877b17210ade36086990b2651da148c327044e470a06fc43b01be4b4a110cbaf1f0a2eaa088c6c102222014391876b046602f436286c71ffa31cc6df84b117fe1a645d882730459044605e86c10d32044476d8bff17622fdc402822124c909ce50a800322422f02110d1cf0962527c5e09121126e287c922839916e9081e402843b027e03a46a982e324f2162441680630a864682088c6c70d8a1b0434c80bd0442380471f82830222) (q (ReplayFast.packedGroup 6 0x17dc0fb80bd0c8a131475d813b008648349614087800e00cc06185a501be05c47c88891103a025404380bd04e6088494c8d190bea523c076864525ee30142828a1f008a35b4593811f03562f6a110c033000e030c2d280df02e2021c4488f9103ee025440b949904421314a368ebb0bee04ec27780430ea207cc85842219b8a52620fbc0070b4a00cc06180df044205c62d281950322271465e40df80263e7204ac0070b4a030c01980bd04a602540438f9d027a341c00e8eba812b10f49e580171bc1021e0198c8c800f02f4003837901be0254403872b010e14843f44087800e0de401980bd01be02545ec8bff01862fdc395808716e64dccaa681910316506420b880717122efc05e8baf08c2143428d846b02e207dc5ad4171a882464c5409653185a05c4063955c83ef2dcc189872b177e164c9f283ef20a60d048f881f688d7375c5f141f787de35dc19d833d19e21cac5808ac114f641045478b4103ee07a40f095fb0cc62364b3a88ad0e2a08946bd846a86830c4c4ac8d5083ef33c46bb91f70b71037e1bc80070682037c406960303ee5262256c521101a02f4ac38c2b0cc23abc09a8fc923b107de290881281bf00cc061800701be0d04b098ef081bf02f41a0837917fe2f045d880df17da2f6c5c58b75073213fa06fc00706f2037c39280c3100e1f0425640df8066030c00380df010e3bc422092c881bf02f41a0837901be2ffc5e08bed03ee2ec414884ff0732105227fc593109a285c50a8a2119e2251c61b8003119635145ba86c50d8213fc18984191836566c1ea83670432085c60f80f9121a174487740df817a0d041bc800717fe00cc9b988070e56105c3b5820d1716301450a8c3701be2dd20e7c1cf0469204e39587e9ac8a1edc1be876a8df72e9c5a69167162d171e0ed950e810f4dcc403872b0882021a230d3bf150219821bcc00700660de4406852119464f84ab68661108a04fc732437986f210f41a080c31b690de60198ef1000d0d060199629000d0bde3be8b34856f1df4599428387261bea0a9c20d26d5001e0a9800717ed08863fe8894838b0adc3ba8e83163d05fe3be8b38800f08840a982f7000e00cc0618153017a08841418bc102fe2e2c4098803112a154c0488bf317da1c5c2c98bdb27ba2ffc50b8a1f038a33c44f78949139e0c6c18c84610cc60de42e383410fd2210c32c856b0ac6501c32093268fd30c7c79a8c1d27c20a6c0fc927706e607621a0c7e910860d0432d8659026a144c34a93d700e51fa679a874d03f24f822e3c31f076a4aa4b3388430b8d11865628a7f160a1c4c27296cd018e11845f2966728491186243800b1162266c60f846104f21fa4642481382a6088417b80330186054c05e800704420a0c5e0817f1b6a11044488895102e164c5f68bff142e07146788813090226c427286630cb23dec1da9424902752643a8874903f207fc3938a0f046e4d3a141c15305062f02405c72f152d0a0e110815302fe4f7400380bd17fe030c01987fd112a105c2208db50ebe213450b894705061c8c9b5823127c23b4483e812326f90a0e06180330ffa22542208db50ebe105c5f993dd2a322f94141866324ca22542208dc90cae41dc9f1475f87622c9a141cb8b17b62b1453f8b050b2621346238a17143a2854510831919e2232c82084e507aa122c2438b9f26ea372446c81e5168508860a9828282ff001c1b180bd02a6030c019931308720c9c3fe88030ebe341c09e822107d63e4c20081c9039e075c654918f076a4b0a003c0bd02a605fc003871b97821c6c5f647a183fe1d4238dd3dd17622e2c5f98b750e2e1c6a003c153000e2f02110c13d087a0f92003c15316ea02f45ff815302fe0a0ca4c8399248a285461b803317e62fb43d08221082e001c10c909106d5001e1cc9245142a000c3628b0517b61c5c50f8d6d2c320e649228a1719e2288446583d5142a000c2c984ff0d82351461b8d77183e23cc40588391fc63194003800901ae474c877480ba48a285c6788d45142a000c2c98c471bce0c541858b071ca51e860618033017a36d4683813d087a0cb439483eb07ca227c0e4935a882b1dd45b64221900622520bfc1531782054c01987fd112a105c5ba8957164d054e019817f286e05fc06180330442054c6468c83280508866468c8308824ef49a98013140d054e20a817f0066320c1108717017a00cc06187a10b26202c4098edb20663234220920902a6374a409d1df08823232405c43919191e866468c830882393a110c033017a2eac5ea8be92c3e164c44c8edb206608846e9477385720a620bfc415017a05fcb0f80948e030e5c592417f882a030c019817f17d2587c3d08ca482ff1054061803302fe2eecb0f87a101d105fe20a80bd17fe05fcb0f870116de2d8438b8edb10ba300476a8c468e0300cc0bf80c30ee61c0438b8edb1daa311c42e82910f43320c76d8899232e210c646930111191dce2c988991db60e6411092448e370c4c1cc8c468e033b6c600417f817a297c5528ba717564ec45b283991db62d34426830b142e28545108d77128e30dc465961f16f6217420c902f19e6576c1f791b323a6572410c82ff02fe24ea360c4bb0d811bee1858c468daf08ac9b546c5807600dc53e8aa88d831a6c890469f818e490a32bc72f044a32da27dcb9d09162f8a061c0bd0186) (ReplayFast.packedGroup 6 0x17045d24a758e461d2440087ff1a8211b400b876f046a366453a8a2b0212066469c4395976e0e545b583b71ce62f6a53acfef092e18fa1cad0670ffa2f748f0872314be2ce43b7820d0fc610941ca8b1d01ee5a2c43e4a5f9d42205c6a04a5590a222a44838bda948747bc72283e49447296c2128ef5145d28265fd8bdb164e2dd45ae8b8b141245b2072c62d0b3a03942e985d50a9612a400d846d15ce042c50dc1970be90396316859d14361a6497d8caf01664d44072846d00de12a250dd08712e6288c4a5895319ce273c50d8bfa944725cc31688550716031c5118bfb16ba421c0278bdb164e2dd40d5830b084a0cfc22c81db05f20994106923d12be256c4e78a2f1435288e5fd897b139e25d46739087143718b42ce8bdb164e2dd45cf86230356296c3728bcf2782198c54990da941325d4673897912b63ffc85192928d274b7434983e4940328045b54a079e0a522c43e4a01968e2c448b68b6091e72f745af8b77171a437473f8d6711e527a642c8bca93ab10945b44289865a0a224dac3a3214125fe316859d238232ba4b9c8a31d85242e3c08bf891ef00845e848f3a2ce2ca2349c32f0d25227e2ea850b108616742d1881d2482474244ac1db0685222622f84bc90bb22b41fd88d8904b1c7c4a4400f95de1834738800e9027018c97648118e5622923f4c4750eb3369c293471b832e1b1a0d8c1b117e9141626384970a0911fe422884708fd1b3e0748bba8d8f1b3c00386d48d63153c34746978b262ed2125c2fb083643da082c0e3020a18e42518dd5158607e438a410581c601b45d08b290d621a5c6cc8b77072e1b1c1af824b03f22d14023871b0cc619fc95a816317ba188c0d58715158612743a2874714120314076811f120a273437286eb0d3240c42bc85f5020a1dfc5f79335265a177441647158b421c5238dc5d90ba6127438ac5a314111b1e34b80e300da4e0c69e46978d8e2ddc1db869717a11b1e5e88b290b62378c07b83970c6e2f740d585ff0d622e84036806f0b3e1a5c1dd8b45008e047c4808c371d022e342268e9314451a5e358955701c60d743a386c70d2d1ac6986849d0d611a5e38d8bef0d2e1d641db87148eb3211442180e326e20d6c3a293168e3736a431c84a310862b0a38acbef1742013cb7292008d8f1c8c36387490e9612740fc8abf14111b1e3e98bfa8d63555c5e8469797423504900463d87722f4416190dd07762d7c5bb8bb316522e341f78c5d17862d7c5bb830b16522ecc1618b8d07de38544a58c371cfe03b46b9926e8ba34bac8f342c786420d6c93d80e3058e01ca289ce0b102e21b227dc1d5108a2b1c3d885430f6d05e633b8b7e82ef05e40bb836688d728bc6b1924481bf28bc1cc8e16817b13ec5d74007817a037c01080070d6248a206fc0070d62037c2359600895b08043a5440f9cf2020c20740df88d6558406f414982ea05248ad40df81be12b4aa6846b0a262fda281c77d167d0f7e5898e91169105c600b8013002a281a06fc4ad000e1ac423583df0b4a3f04446817101be327c2b7929b197a198421c80a287bf12b42358503017a174431e871b07be1d6231ec4ad08d6140ca6787588ba3001c3588f208a07144c25680070a0634fcab892c88a27001c35888910ce206449df8c972aed140e00386b11e4513fe49889992b9d133e4a48d0506c912b600386b108d62014446446b9142001a230c3ed04f60f2a1efc6c71aa90f764029614806713cc3b840078066001c05e922900410d06048810f1f72066c03781691e9109ce9ac8c29098e49b2129d4330a05088623a84d68187004c75d8eb70026550c2934087926e179a003c08717ee00ccb1480331906021c00380c3006655340b88c8c828304f475d4087800e1694019808704a60d0494d8f9104e605041108cbd2a823c4a1b0c7d710590886019929b0b4a024406180bd099215ac26785651d6e1964330929728463abc6fd81350d2a20b43a8830704b609441c24141868200cc003808725363e4413982530b4a12b41ee8417017a02440618e6d044232f42fa929926920dd42ff85130ac618f4282804d0282196c75792a50d2e1f840b6882d04ba0d8478c9084828301349ee8123277229d40a0920f105a09741b09085142e251c9be4221a5363e442d284ad07ba02442b5822087bb02442d284d5150a144c94c4379abca2dd2139c033000e021c1398341810e00cc1a0880326250d0604383792c06001c1bc8253010e0d044018f908683169401983dd1d2614741a04379810e001c1bc880d0a4234d452a8ca3026e04fc1ef808d1f9231021bcc0070b4a118465e808701220de4728810a88c30de41298087000e13249d94379817a001c2d28253006639b40438091018613544088c2326c20d060618033017a02346348eaf053254fc74e8ec884e74a6c9fc8f9084a7021c0198c8284434f2475b4095a3ca2d92043c0070b4a030c01980df010e02542208ef083ef57d458b86171639025600380330b4a030c06f8087012a3bc40ca85f70bfe477405e8c050322196c59386610a361a5c0b68a21119606440ca94272832105c2d2944115e504ee1128d74812b00ccb1480878066030c00385a501be05c47c8889103ee205c0438109197a17dc04a8dc5098a13bc75d93590ea204ecb428388812b001c01980c30b4a037c0438109197a))) (q (q (ReplayFast.packedGroup 6 0x3a545cf4a55a9824efc69c49f9803e0edc7398bce8083007c1db802509261e8c54d8d990c5a0c7c08691a5070a1ffc118804109a23b4a3d1c01f076e124c6a7804f1ce65ba418f8663265e2294983823b032a4c7c224940f179d124e52f801f076e39cc5e7836f2dd20c7c6cc8663004a4f9c7bd826b0f46124c2f786c320520e123d1c663003e0edc18f8e73179e0dbc9f38f7b0cb5124e18f83b71ff237bc74f8d3904625a3c00d8f3884d74c1c32d865f0bde15b438d40479e76134c551401f94be011c1dd8e7319de007c3168b75179e0dbc5c58313092622041ca8633009e09ac2d28663160a29fc5628b2717b62ec45fd83970356199433388f910fa3ef43f189f9041a0df41b2895b0f462fcc5518523194127e673982690ed61dc4181904d09aa49a495d48f9945e28d44ad88cb24963e5422c47a392f228bc8c4887d07e255aa323c8430b5616b47db822520d1007e02383bb1ce62dd452f804709260eec7398bdb0c8e1e8c00f88d586de2f3a00fccef0bfe0eec61f90e9009e3c9c00f87ad0cc62c6caa98c6913f1007e3318bb52aa631a400f47ad97f64e849288c0114b51e8e52f8047077639cc5ed8cef0bfe0eec739849317f62c9c9e387a316fa1a746008c308f474f1c5e08c311db23a02323d009008e124c1dd8e7317f6124c52f86cd0d320eec739864714b64f1c9e0836f0f461eb2323ccef0bfe0eec7398647164d1eb6366859f0642212439688f91fe5191e517894512b61a645658bc0808f009432380471192001c4258ef311aa2f1a023c6630c8e1eb452f804710aa0e2c52a8b2716862dd45388bfb035610949d08bc119f6183407b92511b3625d44808a2f08b2047c4ad824306d53006517895b128a2b2a5ffc59f27ea53ec044941127d92276396889c95df0c8c6444a71944e29c47ab859d01c23224805404794be198c32387ad0bfe18b431c804695973ecc1204047964e2d0c5ed8b7517f64e845e08b9f084a06ac1cb804701ee33ec7c6490796523bf45c6489d88da48ba3d6c8a325cd191e01287ad0c8e092cb538907020b2f1c31981048f5b198c003889d1d162f3a0efc6470496241c319802503bd092e5e78acb004a191c51385a506de092c55193c10f5a28bc5938b0514fe2b145a18b7517622fec5c58df714b6186434c8d5720de2e7a3d6c95b164e2d0c5ba8bfb17ca2e2c1cb906d0f5a2a12551cf3b0e563fd4786804284970dbc1ca8acb1716092c4ad80250c8e2d0c5ba8bfb17ca37dc836902f0f5b03b41068cb50f59092e440839512f228bc5ba8bb117f62c9c5a1824b158a29fc582899f1f7a0fc46ac91528c8f2a8c1b780250c8e2f3a563ca5b16cd191e19088a324c2100c4348c332866058c3234aa394be00945518ac72d4e39cc1c58aeb96360e545bf93991a9640c45758bc316ce0c4c1378a5b219a28bc51687f512b6133a575cf2f16d12b1e5518acb158e2c9a565ca5f17b52b1e1ca8bc117f62ec49e3869d1b3628bc4a291d716e92a8e59896a728792a5e5db8593174d2a4e34e8d9b198e448252fc02511523a84428863b14be077eb5381de950f2b2c2f34a75a1c2001c5984a5f915200944288ea10c76547a46ac785166d1d363888b708ddb0fa41f1819114f10e5686e953129150d1e817942f06d50bb65658bb4858f2e7c2458be483bf2f1c082d0a7166d00963918025003a07e4859810520ce205c42881df0c7618dc65341df820a419c3fe802524ee0edc391801d03f242cc40b82c710a217fc3e987c127821f8c3ea838b064623541ca8bfb03be031c5938b75084a4e845e0961919f62402163cec31a4a329a0efc35f282e281c1f68a92820b077c454810483bf1c8c01281f90e9a0c8c46a8e01003a21442778ca71d864c6c26b87ff2665041601281f921661f543e087d324ee0edc1c5872319520c8ca19889d109e205c9e0936b041a041457580e31ead0416a19872311aa0b1c07181050ba60d7ca0b917307da3ffc5178a3512b6232c4cf81de858f1c8c5fd82c705da2f3a163cb8b2a620b1c8178b74858f256c51793a11ffd009639186ed00360d1c45482c7004a366452f906724823f3252fc34711521bb440b8a74804b1bb452f84d30dda297c2368c0b068e1c8c3a4881726d608d410688a3113a12c457782c711521cdc19987531ff22b1c0128aa316ea2a1c5e04a5f8e46419c52f8a9696631a5c5d24aef892e131c6058a96858f0d1c454889d11461bb43918c1d15ae12742d0807311ea1d2456180e32aae04149e088170bfe18b442785d72062419c331806309620b1c1ad831f15de3ffa1a3c6ed0e46350c7508853152e11b423b8de9068e2122577ca2f146625144e78ae7159617a2573cb191d7e2eda563cbd1176a2da45d28b3717262c6c34b84252bb12a8e5d0931516ee2f0c8708b2921ba5762543cb9f164e2d0c5d8945d0b265762542d531205d1bb63918fb7064a23545428a871a86214454b8aa30c7218ec27790650dd92a8e98d84d7153e08d465b46ed8e463edc19288d5150e350c54b84b110a22a1431f84ef09e623d454f82351aea3c349e085910b5a1bb254fc5dd1be12a5e391922d20cd2a4e51a8a899196267e5938b43133e2e2a376c6ed17a12a1e3918fb7064a21242d688a3179d044683387ff02212a163918fb70b523c32540ca87024129f643e8a2f1dee) (ReplayFast.packedGroup 6 0x274492c954d04d2284c00393390d320e647198a1519ce296c42c8171002a005c009824484d3005c00a801313a2553436c86c704d218ac3c08a0484d31b1c2d28013002e00540218e790bf1092e003933924b210942258017002a004c7cf94b9110605c43f18725141e1e2c7e792dd149503961dd8040816f02dc5e782c32d3a33bc05b8bcf05865a741258020816f2f6c3b1859d01ca09a442a80b70692174a072ccef01ca2f6c3b1859d164e06ac5ba839717f610945828a7f16ba282418583c510aa0ef411e884f17da0e344ad86f11c96085c10c80ed195e1a642238bf327d24f04929951b0e2e34741fc83fb146a27bc465845905fe24ec49e892d119a236a223c59d11ea479c4bf438d97da2d745938b75084a25e45178feb233a0fb45e78bf3088e2bea072c0e517da213c42a40e58ea62dd45ae838d17b62fec2128b270ec606ac2ce8a0901ca08345e78c0717e6494c728919d07da4d4451a8a2308da232c57b8a0f09b2116419684f105f221240e68264980f16748b4875316ea2d74185838d084a111c57d83ed1c4a4acc22a8979129e256c19e8e4b018e03b42ea93850bf225fc278807305820992223c4470d86496a57dc59d14462bdc8b48db505263b249a88d0b021625fa57bc571099231e2072cb7516ba0e345ed8763141216745938bfb084a1bc44ad8979145e3fac8ce83ed179e2fcc8b480e5144613145078ec92b4e0a4c223844a944717d42fc86c30d7e028c73c8e071cf909a65ed87630c5a38445ed8763274a18b42ce9679232a1c9c39484a31826283a05bcbdb0ec618b442a859d164e198c5fd8b75109e02dc02683bd144e1754012854b095228642668ee50d323cec2bc93c104d2401a427c38b16ea0eec5ae884f0b3a18b465c80b71192174c2ea8bfb14122bdc511900d01c9288e66b8a1901da1a64511484f980e18dc5ed8afb0ec502de1a483bb109e0e2c3168cb911922824316859d1092513c05b925726a212740724a0997f62dd45ae830b278e2822427c34907762d74063872d0e5e1c8ca52884f0c5a32e466b88c901c9213e4278c07919221443b188a917b5213e5e08b2716ea18dc4278bdb0ec649540074349869203841de4349a09a0d2457dc007179d0d261de8a5f06922f6c944876295ef2f3c9e092b50e561fd43e347638db22f04593860d0ec52a8e61980e30bd52a6e1cc8e3295130c7c9544a71a4962e2c1898b74808f510c023933294ab2a7c2ee880118bd286e2f981971b7d27b64f689f9974216c436c91f305862e4a4f6c007172526ae06885ba83bf01041db81de933f0c7c1918e072696286a4b5c04d0a15235e60a84d304561c8c65b86d721e23edc1948f79202a235a483c54b06be50cc2e6868e91f33ffc81a96a7278d181e5bb8bc317662ca45c686071e5d1eb697285d28b832f448bb94d127a50aa65768007161109ae34e8b77000e2da2023c58f00e20c1a020ce73179e5ba47398bfb13f2011c00f8e73008200944838a5f10aa1eb45ed8633009e2ec42d286990d461a845f28b27173e0b1ca8c8bf328ba2e2c0d582a911f2170413589af12d62a22135cb8b28ba2c9c5628b05278e17fc79885b91e0a09ac41f8a2d183e251c13c83ca92d726944d78ce71196309c22b8a5516e917069f38b8b173e2b1458293c70bfe0fb44b58c1f04f20d6c06385c1134a27b4aa78c8491f3297cb748e730082241c5ed81ab17165174184831f03be2dd4613839711f125ae5c583f107e62c9c0d58a7f160a17fc46d857d04d63602154cb2703562e2ca2e8b9f158a29fc58286a10d4617fc3f6848f183e24ec1358d810b8215f44d589af18ce24244658a71047a0aa422b841187e61042154c2ff055a0aa43a0426b921a2c9c0d58b8b28ba2b1453f8b05278e17fc06380cb01a204a44b585b92c7e26bc184831311964f9c1ad835d16ea0fb416292a504d6267a4b5c965107e1654879827b07a625ac4e786eb0afa236c28883f115f5011e2d2804694ab08ac81549f99ce65ba452f93a10f59241e0208e7311a91eb6739804110aa5ba400f8a5f0bfe2f6c5fd8b2703561b944e48ce721a61e8e46a8b8a808339cc52f8bdb0082215431685ff1ce65ba452f8763178109a66c48a5a808301046a7804f10aa18b442985ff1ce65ba452f831f265e22941159307082e210c395872d04d203b401793c1103e1dc4258852d138a40c45e28bd122322f02020ce7300822f3a33ac1ab1621124e5b58b1d1d022e02020c8550c5a17fc73996e914be009402084930fc61fd49e086750e5a28dc1848321063e0e545fd887d145e256c5e0876326522daa3b1cb270f5a2dd233aca9b208e167c54d86748927167c54d8493068219d65778fb68927167c316801d0e5a3b4c3b5846d09a2555c24986c7146e0c84a164493953618b40478235063e29542e4961c8083009454d88550c5a353c02093ff0682369c75243418e5e2ceca7b808d257501060128d4f21fa555c2cf8a9b10aa18b473996e914be1f8c3ff88010fea010424984450ec6031c7da86510cea19241a08e9689272a6c24947638c5a17fc5518bdd16ee241c5e144938b3e0c846448f15189101063f18d4f21fa167c316831f2c3a031c6038af70ec6312200fc025003e0edc18f84930f462a6c0208b3b146e27e2603c25f154717fca5f8a2f120a29c65938b4317b6)) (q (ReplayFast.packedGroup 6 0x29744cb8a0f1b061dc4026825904aa4dc252ec723141f06bc6df499f933e283a05cc847017128467c384cd0c3b4d1c5928baf0c3a2e72507c84706464d2c2fc4a0b8b5a16ac04446558caa17f2046c1991e99022e39192a881130224046808b0025244e2ec85d70b3a190a021ca0f17f61fd4021882b060a20a439587b10f5e14f4039840f0ed20df4b05917c80871fd43958a5d0f861ec43d78a65081e1da46d382250026010c48980711421244e52e87c30e561fd43d887af081e1da41128a651b4e004c021820d13722ddc5fc8399141601cc1828447105a2e3489f83131836363c4b091372425010e23a80430e5601bc036812d22fa0df4849867d1226196c1978fca95672f9c4e88bf894bb22ac505ca1314152936098865e9427229c5fd4a11a71a2f42507c7c317f5282e3fa872b0ed6282c18287f50e562fec3e18a690f621ebc414886f06fa14f496e4a0b8fea2fe441588310f821634502cbe713a31e045d049b98456103a4cbc8010ffe004a4c1c2dd0fd623a2207c72b23890446598887120624e6420790351eb20ccc7ff8a2f146a2474465870f14020444b6d8aea92ff001c5e648d18d921b2c26691cf0025233667089d690eb2df41898b66905f1f4c6a0445f916243cc22f85bc8fa31b5c46b822b182a327c0ca838509a64d623c5c03700723b9c54c42df90f60b7c43f475d8c2621322fdc7250f92219c3a485998a963432220c4410025153e43586871f8d11a653a891b12960ccc1f7833b08d22904a88446988d22ea223bc7b3189e20bc23e85870a49103e5dc906117050f3e9fc888f0aea22421a4c0930895028645180a084d30c8420183e9276a01b403882bd0d1e370a129cef71c5504465908bef17762eac5b7811117a909162e785d30a9a1a42050c40310d6091405080070cee0b0a122c40310d221ac2a7803d064200640b88fc700e63f0c05a92ae82e301b40b68a4c8143100c434886b0a9e00f41908a5d057a3d6c039825302da072452640838642100c9719280807b0c84201886910d6333c69887df02c650cc0fc93b4802f41a423b876e802b54942dc40138f1636d41e78a1519ce09148ef8017002a004c041803d0fc60d22041c41f04d100f612291df079e28844658a1519ce00f4aa68083014246740b887c32a7a44ec1d28f53114e19c4437882b07da3fda1a4c017002a004c78282699eaa26e2041c3cf142a339c00a80170026010c041806702e21dc4125c7e31e8d091601e954d0b32103c50a8c370fa220e42fd8875007a5534466839906ca0d8c42c81710026005400b8997106e0d240018ce70b32010c04180670142092c3ae82450bc609a2466c7d110b205c40098015002e17ec43a8a1519ce21c41a494b91b6a28844658a1f139e1f8c2cc8a1124e61f0c468838b242a06ac22c91590dd11f4650a8ce710e20d2400b8015002639e404194b914b621fc9398a11082e0e222fdc349007a55342cc85fb145e358c60688711cf2005c00a8083002628443e8898324e60e12427c4032dbd1f4601e954d0b323a222fdc8711cf2005c00a8083002652e44418417084a284493983888693005c00a80130d321a741a4426984d24caa1e7c03d2a9a166420740c38d32275a01ec017002a004c01e88cd0bf500f600a80170026010c01e80c3140a282c36383cf0c724bbc283849f132e213c3e88bfe909f19dc6da47d18b3e004c70685d302be1f446da43cf879e49649958015002e004c021803d0186281450591df1426213c90a45fb8186281400a80170026010c01e8a0b1cf2020c65a8633004217ec46486d2909f04443c5c84f2671044607b92511d9a271a061c0c3002e00540098a0e818725fc0888f53002a005c0098a13079e49640218083000e008416193390ee23cec3b789b923324f7c75087e310860c4c89d80c307de1a6490a8d2b1109044600b8015002604444e887852b2d044600a80170026010c088878a944722a467143cf8026005400b83cf141f25fc50795d51ea5233631688cc879f0f3c4bfc8a31b690f3e427897f0772288c995878b2b2e005400b8013008639e40418111196a0f3c4e84a23802a005c0098a13109e25fc1dc9339242a39e40418cbb2276010c01e878b02223e3c70e8a0b108a477c82683890d3a1124913866324c1282e31d91fa94131a04875497f802e005400988d1064e260a466c59d2015213e0038f528f1700847a946f1882e482a311c6810ba516662ff8015002e004c021803d0b320284311954d0eea1dec37846238bfe005400b8013008600f473c8623140a1e2c6c18cc10c4628142ff8015002e004c021803d0a1216348ef932b0c1a48523c5c623140a17fc00a80170026010c01e85090b1a477c28385991cf2128c464802114261b4c30085fb2655188e2ff8851242a22a431191de8b3317fc00a80170026010c01e8e7901061dc43c5932b0b32282c42888a9103a477c2848609140916660098083002a39e400b80430bfe16643c5cacf0edd1bc6b108a050a0e1424251858d1426185c8ef4599802a005c0098043007a552c8fd8ab2881f005c00a8013109a30341d783a5081e2842223c06d051a4a821c6c5990e3a25221a4d32b132e09a62d28de0848b1b643638007267249642128013002a005c0218a0f048a514c50982c3137248548a896a72275091600b80150026) (ReplayFast.packedGroup 6 0x1c44b354105906a332486640a1914621442ff8853071607bc3ed8f5b18ae096c3e18dfd00c6198c61987d9076e0284750810510e226b41e78a750c7e05c42948845108e0c8c1928089039a2274a7f41cd86e23d0c0e64371a5ea2f2a0e6c3091082247c4b08cfd126e43647269379150e1204258847e820b077c9ef8f43020a40c45988171061224744208a2f12c223e20b8d43302e207342d7434788564fda198cb4716da2a2c59641ef8a8e228c433886902de214c42884f9071601cc8c992dd058220cc41585690df21f8c6ed86330c7213cc27b800703d63cec400876f03de0cc442490931f62384c1de433186e2074419841ef841a001c9ef8019130a16b40f78235072a1a640078885145e28d44ad88cb068e28022a3c8a310ce21a40b7884310a213e4039919325ba0b04419882b0ad21be46ed8639251a13cc27b800703d63cec4cb8801167645840f744f9914605bc03886850d12151c85783e11d42103212dc8a30fa613e4429886710d205bc16080730a96151c3a8825b215d16662cc886689f31f4c451883310a2219c43486f92d7605bc6ed807309f259c2179c2f305ca20aa485c633099a41bc2ba899e82bf0c84201924307d202d40af8082920f12743a7485d802248ec42e83428e2b1a0473d46d58e961d443938dfb10d9099e19182668d6321ac35888688d7b2d3c5a8869d000e2d7a35dc00716a117c600e87292d9d175624d874e8b8300845e744f790ce420443444ed86460c9404444d7920e21b2256c7df09590e76276939281771aec05d432f8aea1b1a133c321064a4754237808881771af400940b3865e022203fc4d72636365a020cbe7137208ac5fa8711121601fc0208b5f03860e2c1dc8bf91652099c1c480ed073a210c98f8107020602ec5e193350c261dc425880b3171a4f7c1868bfb010e29d45e885c1138a575437985710da902ce115890b00fe099c1c489b90082070c1c583b916520e7498f8103266a1dc42588bf9020e2f0c30980bb01661cbc42180ed092247bc18190ed0412099427b84f10baa29d475a439d80fe0e240768bf90ede1dac25889970212063c0cb8bc30c263ad42c88714810f021c48f4267921601fc02081c307722fe45f38b5f13722fd4388822b082e099c3b7876b196e3ff47b185f103222e349ef839d0e2b27145e8439d87de0c342c8891d1236259c4a583cb1c6a373413681db1766076438a4267882e242c03f804103860ee45fc8b2916be26e4115884304ce4afc1ce899700264da4181843517862e341f78c3917ba16345098df0873b06440cc8ebb17a1099e485807f0082070c1dc8ab2838708ac7be9307032a359499a931f0e5e1dc408381c32636013c1ce820904cd070e1158771257e004c181823b04c613d40e1882c8083242c03f822b076a36349978041082e35945fc931f020e02cc5e18b2906b60fb461c8bdd2a7a2fea485c22b0e5a1dbc2638ba117ce242c115872d0ed61dbc26392830772207c0278e04986b0074397906898571d142eb4c23987615bc3d84bff852a1c943a48bff18761d0a06dc11f024202a406d44a7996e1dbc83493eb094d1fee3fc87fb0025306e91d833f00220d0c18883fb187930662d48ece982718d43178a74869302441a44c0d86420fa2605c313240a40ba603c77517dd2ffe42187b10ade1ed2569c8091fc9150e3d887b70a86149253ec56b0f6d23de37f8a5a8b5316a42d3808891e7421c1f2468d908649e41a985d30a96175231ec43520790eee04880930891003e1dd8b5f0c7a2ecc97c8b770c7225cc5e18e8717ba2ca407b88f317a24f4c8bb849f092a031c843800f082e1a4a31ec3bb16be3a1c5ee85b11ce60ee431e8b77165218cc0698bc3001e03dc1ca91a906de40c21ddc3bb187e2eca1ddc3bb0b62010447b43e186de1a3445183e08c2b0fa41f1819108950f861b78bc514fa0dbc331868d014218544fc83e116d20dbc5da836f0d1a02845a8836f0cc62ffa4fccba510a217fc429838b135a34942ed83e1178a2da44fc8bd1084a301c5178a33146a3bdc482894f12b6273c4658a47240e2b4ca5786e50356068c587830b1c9640048e98ee901fd301e52d883716a22f147348b1a94fb0dbc5d246cb8d96004a30ac36f174a1a641b7868d0c2a223444882f5087a320c009461586de2f441b7868d0142198c2bed03116a24a0c5e28d25172618543518aad15da299c5b489d506162c6c06981ab21920fb41fd83f910d21f0c3e98bcb178e21642458d8114fa15f4ab54bff98aa2c6a1c8c30b072123e647c8afb97de2ddc5a28cf317192bde2d58d1095d70a54aef442d8fe210b443e46f1841a1bc2567c5a30b42022442184a325d12afe2638501892a140252ec72d09a617d435a899f8bf2286c2fa425984aa0964592899f0b4616842ce8089237e07e48998b9c933f096459285ff04aa4d945ce899f237d284633f932284b309542ff825926ca267c99d4a0f8e961d2410084a500e51a0e07186830ba5267e3918ecf157e267a12cc5a30b421674044933b03f244ca12ac5ff1f0e284430e82551086169c2d4808904b207e460c8d910e96013440c850884b317fc7c38a110c3a09542d485a70112210c6c1876f044a013212acf87142217fc2fc85f5032e095498f8a0e83ef07dca354255803628447c3861d0bfe17d42fc81970166)))) (q (q (q (ReplayFast.packedGroup 6 0x2e845cc85d707ba1ff47918843021f06bc023402b90e240c4015837110fd028659c8d9b166900ae1c58a35119600ac05095472b0a1e14586916d167102865e98b8322da2c7a015cb5323fe2d22007c8a3250607bc019886b1dde4b9c93087d904b6003c2c8802b199a05a2015c0a1001e16440f78c33114600cc4359261250600ac1ca87c325ce3b540b083ed0fb2043c5a88bc5163643245d240c5818a0222087c1eb0cbe196c2b685270e5a3d2a050c00f11462144019926103de1f0c31886371662136c35980210d5e1524043c9971b9e004a007c1ef1866228c019886b24c24a0c01583950f864f7c42885ff10a60e2c9738ed502ce0fb412d800f0c62466c31b8087129630dc48d81110e9a12aa043d3df072a3b543dc8257010e0734420891f122a258449b8c6708e64cc4362810f03b602845a38e151621028648e896707960f34420896112f208f460583672cd608340be941505f2209c228870701361a647888983124e1d5a007c1ef114600cc4359261250600ac1ca87c327be214c1c5885125ce3b541f6825b014218cc31c800f053604444ba894b24be021c0e6918904de1a7458c41119daa30dc48d8171095502860f78c33114600cc4359261250600ac1ca84450f864f7c42885ff10a60e2c9738ed5047a059c0b083ed028e096c050863f053604443868f431b42299400981cd129630dc1b3836501da08340cd85ed0edd073623482570e222c8c70a8bac82233b54420895504ae07343a9811085373b547ec8b6082230e5476a891d1082259c4bc895512c20444043836706ca0f341e581bd05ae087491b8924839b0e5476a8021123a210448f8979121225544b08cfd148e497c5d2811106ce00dc79e8b4b162a2b847b0411194022dda087c7411c4e3862050c1ef1866228c019886b24c24a0c0158395088a1f0c9ef88510bfe214c1c592e71daa059c0b08eef0fb2096caea897302d240c436688430b42168c044810f033604447a181cd01422dfa088c6571fcd028648e8841123e302c5178961126e0834239966b186a0d1ca0e402b914621442ff8853071600cc973926125063b540f78c3310d6059c77783ed0fb21f0c12d8007135a0f3c1b8802b0536028408292ef0ffa3d0c0b48591039a04445bf41cd96de2dac5b38b63096a09ac76341698bae33dc8118f4a82230dc476a884112c20732015c11100563272088c0bb0a923d92081cc7301763232050c871135a29d4003837111460f3c76a825b053604143fe8f431082247c4aa8961126e021c99880a1082e42b46468e150d322d3c7588b4681433b541b8884112c22d445b482ed1c95021e5b083df16f500ce0f787db0f86096c4518dfd1eb600cc40d8087135a223c446810505ce1b1c18383e125060f3a043c1ef0fb63d6c62b825b0f8637f44518169010e0f8494180a10221021e081825b03de1f0c3ed8dfd18ae05a48188f5b166200cc40d8c3302da058c33188a303be357418382e705ca0b8c2ee877119a61c3442188450e5a0d042588371018a03b404395c70bc626ec48480612cdd021e043837288d344145aa4373969e2e8c5db8b19219a1f120b4c8a3014207bc3ed8f5b18ae096c3e18dfd0cc62f441b9816913f10dce45180a110a600cc0f787db060e0ef4049808f05ce040c9af94f70bb905a63318372806707bc3ed8f5b18ae096c3e18dfd0cc6228c42980a100660f841dc8169022227e45e88373914615f45d24111966240c45a881110c0d05a60f787c30fb6315c7ad825b1bfa00cc1f083710142228c42983b91daa0e2c3318871135a05a453a829b020a1ff47a18949123e25644d98cfd2caa0dcc34c8891082e0bb41b34373967a07361768c8e820b223c0cc888c80670284451885304b607bc0198105135a073214dc0130d8e201464e41cd8fb63d6c43887c31e860e2c619816318ae018c1de8d9d0399082e5aa81b1170507361b88b7f16a206c6186846882d33f8464141058066040e0f787c304b6028445188510fb63d6c62b8dfd0cc6040c3198b51178e40c40828779166a2c3459c9227166504165d58bd51642489c5dd4103978e2f243bb8b9280670284451885110a607bc61981630fb63d6c12d87c31bfa018c0e68547020a57140198633135a13da019c105107e0c240f787c30fb6315c0318c3302c6228c42981cd0a8e0dc4050825b041621440b681691eb637f433187d90c7e09cc81886cd0a5200cc2b484c709e620c46f889970ece1d8414d8103033500ce31f85ff082e0dcc01987e3103222145178a33128a273c57381b10bc514a65c6830d16bd04160f787c30fb6018c61981631146214c0e68547014221440b681691eb6315c12d8dfd0fb214a431f810504e70f743fe8f231bb2004c0cc888e820b18fc5988371041640c43669599020a15a426384f309de20c46f889970ec21d9c14d819b04e6040e0ec803f820600fa2b4d2230ad21da43b88ed310860d041bb80c48ad320644cb926d03364a2c1bb876e820b17fc20b837300661f8c40c8105036312c4936928b0edd04160828b8d03622f0a082c1051e2100ce01988308a531f6c7ad825b0f8637f44d685288a8f0c9c1f2843707d21f341b9899703ae1daa294c63308fe13de27b96ad04be13e63c28b2b22be2cba27bc9ed171d11fe31985db16722e543c28df4839b028445188b282e3) (ReplayFast.packedGroup 6 0x1bb255dcb0f0f063a0c6028b550f0e2d342ff8f7716952ace17a9446953f41fc2534a939636034c5d24a8f8e560c9c799802d02861d0c14a90f52ab6004c9c48f7891231cb408342ed85da2242280c4291f751316262850095171ad4ade46b98d723142365c42925c11b2636486ca950f22847b4888d81762232542c99722c604fc3978da10ddd284e5098012950308ac3b84a5d908a4882520c2331616452a509c4370c3128264cb80850ee1280630c801289eb10dc234423b84564afc1958f7d260e0654009899705ce08ec8e784f5105927e636186bf002527b651294d8904b0c5441249e3932e20b24ddc78117c1006e3538ea68033006c0c78018803753140c7801a921318a448449b5914e28224d6cd6507010e4e1c9830b086522961dc87d0902322944088329063e013c104499f801e2e2a4c2c1950219260e7fa808892e7071c10149558d465002408c32b1021254626685a50d5a17d244dc6991b1521067cf8a2f128a278c2f48ceb1ad5204e544966724ee1a1e393808880fb01f440991c68d0b4944618860d0d3a30022a7cb8b0a9e0dc642083708a9f153c5c6889b021d153e45387c31c7240d2087c0070f861fdc875868714d21a14087854e923f43947cd8a4a922b0384424490b84560cac1c4490989aa17d247cc56105aa2392459c4ed06bd17162e281f90285228e06380c4912b1fc444a489d88523dca44ac42710f9220634c85f3287221ea42bc6a3148a1b92420c00727bd206e18880cd067d203e05d8890879f3c8c3fe8d2f079e041435b80bb095602147b2872d0ee2163498d480d8e5a1cbca5248058c5646523f9c94f1c2904b601f812d01891f7e54085ba87eb41c41fa47cd861a26d2300c60115251f1634e91188ecf0384a40476386c62a123b0c01d11391b06276968e83d700740f5442d90b610b2323c5a50c8d169e30086c0845f0ba4117422d8b4e08b230cc139182d069e30c81a68eaf16a4a43474d9416504232bc3230cad18f62d38a5c83bf03940ef45a38b523c1a2d0c3270c790cae61480e08287168419540e18652050a044c0e1011104ce0998088825b04b4044413982720222083c107011104fe09f808881830304044432b8b46022205ac0b50111050e19580888037006c0a140198032050a085c0190215043600c810c8df739045fd43df87be2d1a37ccfa117b5195e0fc81d882a71f8c0a94637957632c40444135826a0222303c881171516be2c98605193649122d6d4e12206328a2bec93f164d15a62c986051a99152630285931a2e4912059c32d0165151e436875107da225227cc62f1b71020e0b68f5b0cee038415c808289ef20fc30b85ba886310c416e888289e7455c94344db908a0e140e982da80fb21ac3458fc680f701ec03e87f2895706647fe447f8b3e4ad42e785d3242e127c348447797aa43e45ee447383521ba2234c9970ee108261dc820888a31d8c5ed43e1adb62c441d18b4687bf10945af426b96d609ac5b343738b0a14221a3c90b1b1d0b0e00382c3068e0dcc0078cb92d3908268e682091c090dce1a38021000e0b0c00783df009e0dcc1dc822b239a381461a8209857e08221b9c37317f50f7e0078347000e0b0cb6c969c86e72c9ca8c8b8b287a2f04afe8b74868f039401041cd908a0c8c0e6434182d60b141ab840c864b09cc003800f27810c1e5ac885916bd0bb621e801285cb0fa473e829885c74b647ad87df24c50b5e4f48bd085371694139c00f179d097e42388431149096e3648c8084af1bec5bd420b964e2dd45ae8bdb176259cc5c541ef901a203c00941eb8e524dba0f3c0c72ccd073618f8325269648ba0aec8a90c62297c1de8856821f0aec1608476817f2a3c6be916c80671c445e5402babb64142007c25b114607bc3e1803324c24b9c43583ed001e214c428838b0bfe00ac05f86332336057443893df2b32043c0e68b4f03c62df20e6c87100c22d249d78b7b1d722b7454e8a5717022c4c34e91a901a603c407a83431296254c67380031236353467e82df22420c3c22f8c1e83630244047881482bb003c451803325ce214c0f78851017e0ef4319802b071649843ed87c304b6057400383dd06e20c1c1398f4304162cdc3bc8bc882bb4f7c5af8be717ea2e3438881b0817f00ac451885110a6003c01992e7017e096c45183bd02ba18fc12f81719a7e040c1ee844082bb096c4d6825e817f00ac4518851001e00cc973926104b621c405f863108fe057427c96ac82bb47cc5c7410f88d21c440f18b86817f228c429803310d60fb4973800f03de1f0c12d802b27de498488380bf178e2cc41c58711021e2d2c5c78b7914820c3469b40bf8056228c428863f001e00cc973885303de0ef493087c304b6136c01080bf02ba15241738df0821f043c3c28169965e0c34595410f8f0a2c345998b3524322caa05fc8a30056003c0f78c33006621ac0b092610fb21f0c12d84db0d6600840ae85490d5e02fc54f865f0e5a149a015c8a310a2214c00781ef006621ac1f692e724c21f0c12d95d50c5a18e431b810f0056044620f8b7e821f003c451803325ce214c0f7886b10a20ef431b86392baa0e2c77787c30f72096c5e395d5021e2cdcaea92e716a257549308b7f03ce21ac1f68e2712a20442087c70d1e861c445fa83dd0ffa043c79141118ef2079c3a087850902)) (q (ReplayFast.packedGroup 6 0x26404d839b01da047c40ecd6d143e49121cdc20315a201e403b807500aa01440298a68821b2b341018ad100f201dc03a805500a2014c40e810d102638b41cd8a699b1a308a1cdc05300aa01d403b807900a2080c56888131c5a0e6c6114813876a204a1cdc635063e080c56883b504564cbc6b2880d23462bb2086c20315a201e403b807500aa01440298ae112124cbc6c68195213e0434a52966707352426570807900ee01d402a805100a6305a40ec07900ee01d402a805100a618a42ce86b90ede1ad45458909182e2b823b7c35d0eba080c56880990136004c9928227082e33fc076959b203e047a1aec31f04062b441da875d0132026c2ff8acd0c4a187c313861315e22b945708ae925ca1ae454580131cbe4c94113841719fe03b4acd8979120a046406387ad0c460d74953835a8ebb0ec456645cd90b221fa23fc7751c590e9e1018ad10f021dec57a8af90d2a1a1a1cdc7811c59099e3c08ae0846b038424a847e840701d403b805300f2014402a820315c62b9c3be8b00840731541018c5f1609080e58283a7047a099c0e58203058a1d74422908f0e8e0e6c42385991916229c5848af100c2173456e8ae91e6608d23aec05300f2015403b805100ea29a235dc4950b9d0e9e5738b0104ce08f43c3856f15c10e6e13383a715aa0c7c56c839b1599099e029807900aa01dc028807504ce38b45738c5084cf3154133910e8b9b026c04f860b0d3a1734374426784ce3194391876f038e207457645cd9afe2132133c26718a90ea666686bb102e44d2133c267099a2ba415483a90bfe18d45788acd0d3a415c1d98d7f0eb90ea69b2859f15d9099e13384c709961c8c63289230a4e133457484b1047a2b9458287d30e9212041ce8c6915aa0ea46358073057e0b144198c8b114e2c242e685ae98d7133457484cb096201b410186ef0b5e152434c86632ade2bb2634d29f15d9319e0a089c50dde04fa632cb0515ce2c0462fc05300f2015403b805100ea41d45344c57801e2c0262acb0115cf003c5824a698f0638b22e6c69d15e1137e07b811e84cf099c58243a7874e2b32256c7c11851099e62a8af50e561f243a4848121ca003c58083af0b9a12b413384df014a100c6e1866305e2152c5348ae50d1e15240b68ae915ce3b3a052d0e509be12b43e487492d8e029429f94071eb6565226fc4df2af9173611e8c5515ea1cac3e490e51472173262ac00f18a31e0c5804c4b8c262b325fcc72b247d298653086e48ddb2f7430b8bb280872f9c376804317f131265cc8bee98831cc42918a5928aa50fa499c72512652aee95a8aba987f01cc33f8d689877250c17f49518c5e254249fcb1b127e2e92610cac114f6308261ac3ab163530ae0d784aa98531cac2e64c238eea2b8a60bc77b15c5204639588109817001c5564c018c4a2ca25ccc77d16892d9e05983e8967b2d7c1d18b2896771bb45fc4b2f968a0ecc5944b0ba3260d641af838b018e33b4426474d94161d34810865e95cf211c6dd85a88217286466b819702152aee82186c70cb12a16422830918e12936505816f02d6293429180c4946f19b409e86b31c19149600e87330a49241e162816b00e5225e3a48c230f69029639290e50f925b1c3a48c3b0942125c04980a50a4920765058848901702cc424456f863e37b427644a7a11a129a223c327088d14963d887b50ade149207ac3e3086e10d400940f181ea03c461046bb8d764daa376c00f17f51aee31c93650946050c0e38de88d0f1c8c6a0463b908a1cbc396808910151846396872f011117363fa87b080871cdc425901d0eea010c5f744d789ae39f432d865f0ada004a26bc13d18d511fe42385ce86ef335c266850906ee20743b84447946e0dba1dec0b31d9d0bc67ad840905e10dae394868685e31a2c7ad8d3104020bc41af8845120e13b2178cf5b04021a2c69885cd06d50b8e171832105e23d6c33b885f0402135c1af836b8e9e51bc34342f1864217146e18d310fba038ca0b8c2b1091074626687230ede48bc0e88c86846b289c059415d965605745ad82352271090605d82ec846b05745ad8b0f168e3c7c5958b51000e2d7c11a868516a609044b08a210f063a0c3c38b55169a46045a54241968e2c3c07b8b5b0c26001c5af84470fc60f7c120836b107e08343768a150006395211ac15d16b62cac5a38f1f16a2001c5af8447077a2d3c3f18b5b16a22cac8a080071b1e133431788450e5e1dc403082351692023c17582f1150a0faa1decb51169e16940ae8b5b16562d1c78f800716be111c3f1804d0f0e2d2c4a88d911b1e1334422872b0e5e1cb42fa85f90ee23f14030847f20261afc051808523de2d220aec3bd168e3c7c55d8611169e1aec5a883bd10aa0574316806106de267a308cb0f0c222d3435d8b0f168e2d7c3428d4716a518465a3863b1696184407b85b10b261aec5af83df16a20dbc4cf885b191e57f44af895b0e1a24dc51785e71f5221f231dc85510a618cc31d8b4f16a61a145af889716b92aee55d802116a12aee59583bd16ae353c684444790e20f7c3be8b57088e21f45178d630ddb2c3c7418b4d0f062d5460287870c2657cc5a592e526ed111e5a3887107be1df45ab8b0f1072216c1838b5d16a22d243958abb142a339c61b8f2d110631940768699169e16942fe90bd09a6111c14684050166) (ReplayFast.packedGroup 6 0x2ac41798775156a00e401d877b154202ec55e8d6b13ca28c472340bb814e2aa431787c10e4a17446a08aa5152a187c05d41e7807202e454c80371cba00ec01c8775156a25744b089e5144235ac4268abd0ef6185c3e08725154236a455240b985e62a340538aa901722a543ba80bb156a17fc31286270c3e2ac45508aa525ca02642518a1103fa52a205dc3ab007200d401b803b0eea388455a8a1d143e27946b68d6b023a2af406987250f822a946d480ba817302e474c8a1f1ada0ec401a80370eea04740f38ab48173187c5528813017104be0978a95013e2b045628775156a1dec3be8aa1152220bc3e988a703fe211488887511562519c5528481094221b430b866316150e9e3938f34873718ac8b8412f84ce04bc55888a7158904be01d8039013e2b041d28775156a21c436c88ab025e2a643c5830b12b225744b08d7713ca28846b58e33157a2ab45528677123d04be04f8ac10eea2ad4053839b154a4b940978abd089a23d424e80e0825f027c5608039007635ac4f28a1d025d0e6e04f8ac1074a00dc7198a1f1ada37ac54642f38efa2a42154cc4f052a104a133cc0b159109060108aac814f029c556400d83fe00343a84203a22207f47ad40a7813e2b040538ab10c16001c564803b006e1a742f48937143e1dd455a8039136e27946b58abd0f821c943be8a911a822a54097d123151902ee3bd8aa0814f027c56080071592176c01c8037007602ec55286050b261b1475a877d0eea26dc5488ab513ca35ac55e87c10e4a350405340bb813e2b043bd8aa1230202e63ba8ab4814f0e9454a409f801e2b1204ec3150e31026e5da8aab1749023618f822b265e0ed46c68d65101a0d6a03cd4091722186c5d140778d7a2d4a03ac295051a04e4097851900e50156047809101ea1852029c26b13b9008e0288023006a3112028cb0518ae027c5828f5500a6015403a807700f2014404d8e2d114e080c568877515f2023410680a715b21d7456e83cf19222c244ad897904cd026e04d87d31609026e04f808d041a029c56c875d013a026c05c8b090176105c22c897912b6324412040b984062b440538ad900f201dc03a805500a2014c05c826715aa25d46a0868719ce1c945718e471e8902ee45082f3101d02e6046820d014e2b6413384252ac625e204fcaf105521d7413389791ac6445204cc62b09462b3c561408d81722ba405d8af1011a2b845668627013e4b9431480991c422b5434183a681331d7404c809b143e28846b688cb023e099c0768d1b1611027e0468ae1159a189c1cd80a70eba080c56880990136027c5728c050f02287450f8af5132635b465f81210962034c275936d15a90e6e04689088483090456e435d90fe220c41c8fbe84cf029c56c875d013a026c2128458802f210c00b40b9811a2b8430780b881770d7405d410385e2175c252849d232622ca05dcae9011a2b8431080a715b21d741018ad1109a0e6c50a869919ce02ec57a81030ef62be426a872326d6134c2078d750fc62c246138add15da191c6334103811a2b8405d8af500f201dc03a805500a2014c65f8c168177099c046c0a715b21d7442580bb15f2040c578835d15d2330c9b484cd10861cac397872d132e1ff404690131612186466b85fd15ba07dc34c88cc86bb182c35a418b8b32417a081c05300f2015403b805100ea080c56880bb15f2103c7a281031612062c3f180a715b21d74212959b20f23d1a0c5c20315a202ec57c81031612029c56c936915d210944ab8acc8207163445087fd1eca223205dc0bb15e20aa40538ad90eba01e403b807500aa014402984252b3625e44ba8d6319ce38cc7238ae515fa24cc23f40bb814e2b643ae8b05114e02ec58484252b3625d43ba8ce715ea391c2fd8afc8177080c568858d160a229c053875d00f201dc03a805500a2014c43881032a7a3d94120841708862b5405d8add021e566c0c58f4512ea3c2c38b8c132bb509064508a871ed2200c1204133959e442a08cc36b0bad02e63ae884d143e35b405c8acc821b04cc03940b9814e2b643ae80990136137a053c0b915aa1d74086884d1442232cb6b83ef15ba2c147aa80a6821b0d742ff80a701721d741018ad10132026c566861f0c4e2b94570859d15161ae40098227021a2b741938435071203b43118979120a046406385eb1609188eb6b83ed160a23cc311410d814e02e456a875d07de5b5c1868979129e0cf458280c70c45029e578911301722b543ae809d0132026c426839b143e288434c810d1ada273c4658ae92b825b5c22c866307da0fbc20b8b0515ba0c9c1f29087159a047c09080ed01a62b942ce85d70ba621b442485fd09de029a35ac10d07371d74801435d98962ba205cc35d04062b443ae809901362b3405c8af107362bd4b3380c7024235b450f88131c662b921cdc26700f201dc03a805500a2014c6118acd04062b44115932f1b1a065495f876e821b1a7415440b9959a0c7c1018ad1076a01e403b807500aa0144029810d103a02e4716878115c218bc1cd81090ede1ad4264928f0bea07c42d440b9903a043418f820315a20ed403c807700ea0154028805303fe1f446db80b9251e445c5718227220217dc317877b15c120760868ae5159a0d741018ad10eba026404d8ae914d22bd4b3380c7103a0482534cae9021a2b94566835d0eba))) (q (q (ReplayFast.packedGroup 6 0x1f043d7856310512626049808f0d8d261e0b6840b06b526162758927043526066c78a1919ae1ffc50d471595461c52437c7d910dd0536194814c92e3038408382da8a0f128c283850b0aca3acc8e8919492bb59fc5dd4957932a0eca4a8c0e10711080e3458202926b45fc04c82039a62080a499c1f12861247e04485d28413082497c804e8ecb1cbc3968107108a210c0c8819307121d942fe4909893a02ca152cb47054a2d3a35ac6b5130d23e639694fe91e71a243ec849f272d139e34c84e7179923260a1859d0462005a1bcc4a506f121460408c3a816f214445488c9016d23ae0368361057e32a2474ce2926c911062589066887f10fc22048e586821d3a470cda1132e457400948dfab7e2d7a46ec2ab0ead236e39987b491b357547b548c196a24a045bf48bf959e26023a6c3271182004a2e4c1ff076a26221bcc7d50ea105062cf808f027a050400e88d906f20c8424881990cc211f4424437991b2050400e813d0b3e0de433b90431c1a1d3428b88bf25ba1f6c43643798282007446c813d011e236c00383790b92314c51b845091b7023c09e88d906f217240038a370282167c330847d1e6611422e4c59f13f2271497d437991b2050409e808f0b3e17244fc8661138a11f4799808f13f2001c68c8f0901da17fc5fb8c05142a30dc5ae86fb06f123660a0859f237a148c3989043256a0a34a2a82c9247117260a0801d027a023c2e48327118310dc24845c9800e28dc9d08bf72782075e5ae86fb17822fec5ed887f19d2374a0a0c13d03ae383433b8a370166559c00385c91156050414680550582018c2cf866110921e9c41545c9827a075c70686772ace001c05991ef028228dc21b81950b3e45a406285c9016d075e0a080b30b3e06640cb88eb1182410a0a0c59f016602440a08199027a0fac30c81d71091230609e83e523de146ca708a4d00e522fe00e808f0b3e4ad414c90430bae48e428b92dd1c8922f6505813f0cbd0eae1d5887e917725fc9ce438fa06e2d041c78b72917307e46f448b58352068c66883b2916703e42b084ea8927124c5db48b187f65142456c5190765224626f83b2813b067422c4035806a0272028c051184103c601a805101e112ce01a805109652236028803511f1117e01a845e88230144208485d80a200d442e484b80a200d460d482f806a014461e4149806a01440a4481d806a014487743d980a20f621c3c051070d203e01a8e848fa300d402890c280d7014403547ad806a01447b0478b806a01447f14027806a009a373c03500a21b9a0d0c03503411dbe028803511751db602880351c1d123e01a8051091d0496028803502491d7602892c08eaf01444b84719806a437a36bc03500a21db2362c03514a11ad6028803523d5188e0288b068c3700d4879460f806a42aa301c05121110fd6028803507e90ce601a8051067117ee028803521ad17ae01a80512095174601a88bc801700d40054599806a22e22b7c0351161158601a88b48a3300d44564509806a014460f44eb806a014447444df80a200d447244bf806a014446044ab806a014446f4081806a014404044a180a222fa23fc05111c1017e028805e8827014446e43cf80a2236a1d9c05111b10eae01a84be85e71fec80742a58d0a2c3a02bc4b50c06015a133d21f17d9079e3c08b9e829b0e144c28380825f100c8fa86b0823b52ac5c4410b8f6e15b42a140bb97122df42d78b7a81730a445c240b18ade2122053c72d0e5e404a04fc051006a251c1898c2713ae10ac8369233086615848258081016202b449a8949134e0f4c15290fe8077426459c403987960f4c0a6912c806f198c6e14035806a2584510803a806b027c560803515320e6454680bb15622b140978039006e1e2c71b8c8f152a109454e8ac9080638f201dc12f158a027c560803515320e6454680bb15621a040538ab9109a17fc30986270f5a2aa4550810b099a18f43ab403584ce027c5608035152200ec55480b91562453c0538ab912a22ab205cc09f158200d454883af01762a3201dc09f158200d454883af01722ac4305910d007502e604f8ac1006a2a4408e812f03ce02e455041e7813e1e1c560411d8f062ad201aca8d006a027c560811d0c26079c097809f1582285471088131529079e01a80a715721b5c3f18723025e339c7828aad153a167c799411d813e2b041d880a715721c8c1158cb7025e2aa497287d111ae0dd425585f70c5202ec5584035813e2b0455a80350f022a8201ac1e7151a2aa404f8ac1025e00d401b83b10176184c558884d0c6a287c6b6811d234e2ab20f3c0a7157208ac0978cd7099a0f3c661412f813e2b040538ab9006a00dc55281e715222a3430f83b1109a285450f80031ada0bcc08e812f018e2a541d98a990456599c6c68ab502120eac550899726d10ece04f8ac118162b245528a8d0c3e0ec44268a15186e00e401b83b2879f384c44843b3884a38da1d5c09f0f022b020f3c09f15821e1c55081e7047a2a940538ab9151a013405d8e83156228542c6800305e61334317850885e7027c5608aa90c0a1b12120c9972639079e04f8ac107662a32097c09f158200d401b861f19b102e68c08aac807700dc01d85e90d3a099a053c0b9025e029c55487531d86090205dc035006e18940d58f8b109902e6560826701722a64546839f03ce) (ReplayFast.packedGroup 6 0x222c20b8273179a22640b88bc507ba1b245da8b7f074a0fbc6e98a211196114c17c88308ab73234641843e8a170d8c50b8d7704e62f3471a81db074a0c341f7833d1442232c5538bcf142a000c4a38bb50a16182c88e85e30bd22cc42ad888f082e10fc7f583cb0aa609e41c3455b84e62f343fe8bc90ef61dd45c98bc711b244422a3c4390a8e10e436c8269191a2f3a134c439064e200c197871b032609a22a3c88f0a1722645e7450787622c6a265cecf214912be07d8367030e46b2253c32d28750ea626685a90bf902c63918da90f821c8c6d483a909461f4c56b9377100a552405884cb0fd22aec5e740b18162128c6f487231b52419c65f88191fad111e843890707d110f634c91872061108e4cb936a81631c8c1d480b10e46128c6f4908f03961c8c42483a98752111c56784a32a9237a42118973147216743918da90fa61a546ba843d0bb218d4228443d908e19fc031816300c20fa45c543a9959e108c423843d07520f0a223c7231b522b3c25195491bd2108c4b9936b0b86128c40c896a887b1c8c4d684a32a9237a4115823112e6050c768443b86fe3592211c4a31172050a210c143123d0ee62e281030b960dac3a743b7868e382a1cbc909150900c6395803086ef0c7c62d436f9a4658921a3d2d525a50c9621e843b0026200c3e18c830ada1ecc1eb886884d3314c7178388825f100c19086b1025e50cc0b181c904d10bb61c592f71512560a10cc21908420d920bbca211196285461b842302ee1152163c781178d0b0e31784cd1c2618f42d481070bf10a6e5178a351ac6232c42686e108a9099e040894284b7175c06385468443128c31a858d0266142c0fe804c8267128c31a858d0cfe04cc4b5420b943e273c50a8ce710ad0826315939083bf07f488840e581ca1eca0cfc19f085225f20d9c561133105966d3822081df3da412d86c905d9037609480bf921a142205bc0ef07e20fcc40e401f82ca06ca007c00f003e5b645938a3717b602fc06e81df04cd007e00f8272804349fc735401f816e2e7c05f801f17ca162c0108811058502de00f8be5173e162c13980bf016e037451b836f03be082a05bc0dd016e17fc5ba801f017e28dc5fd8631179e0b0c1b786470e56267c4248313164e2f0407b943d17620b1c5cf8397191e48744ac895f0d3233c449b88c51a763dc4257965709d903761a380bf817e0372072c521002502fe00f8be5017e2fb407286391bbd039600f8be5017e2fb46d893a2817f2c9c00f8be5146e2fec5118bdb01ca2d0c0268785173e18e41b98d4f199a02dc37c838b076e0ddc5ae945917824e8405f860d17160c9c1928209018e0ee42e9829b0cc6447c4ef43b98b3e09ca14dc0e5009a007c5f28b430f0a2e7c31c80b7199a28dc5fd8b2714462f6c1b986f91a9e0e2c1bb83b716ba51649d080bf17160c9c1928209018e227c24080cf1782183453f829b0ba6198c3a086e50f7227244e98a8f19ce232c5f9889d10f627643dd824d891e0eca104c7851782183410480bf17160c9c53f81210236093407683b922ae27344e4894f128a339c19f80111b360b7c41f84171a9a178c7bc838901e212c4119845d1e7628021dccbc10c1a082408d80ed017e2e2c53f83b9145e28cc51a894f128a273c465833f068648ec87b883f07f6109c7a881a087730c9c5e08d9b082e0e24119801302822f3a104c901120a339c4e6889d05be0ee2072c01f01ca082406e43b98dd2455c16d4325864a2f3c2cf8c5a85b7156c26f959285371c3479940dd944628dc05b862d08a100965778088803f007c511829b0e4628dc5fd802528ba1bec2238272804b0a6c00f88a910a60e2c5938a5f16ba2ec4391802517820374139836f133e0fbc1868c5d23fa2dd42409283094d0a6e00f8a230b81007e0128bc101ba2e7c51b8bfb17b64e843048451053609cc2cf801f17da557c16d8327089a2fcc42083b92ced0b6e06e8025003e2fb4aaf829b146e11445938bc1173e2f6c30493a117f6267c303945d21a61f1451a80ed11962bcc40983b7063e49dc16d401f84e61be451b802508a22c9c5e080dd173e2f6c30493a117f61c8c223899f28ba434c5198a35139e232c372801f15e50a6e51b802508a22c9c5ed80dd0c7e3664133cb5d0a0e2f3a012c267004a0a6c5938b5d0e4632e45ed82730a0e18b405b923111c1141e51b8bfb10aa2ec2133c5071686037413345078a0e168c1dc8d29068d168e05b862d0b81141e65c8025114a02dc31688d504150d1e010827281bb141c65c85a3179e169406e8723068d168e51b85070c6632e43d186f91dc64bf45ed8bfb07521674251910b23ce45948658663064a4fa42d1857911351e8e2838633016d141eb6c8507146e1142283c5070f4618e447447a3949a0edc1dc8a372db201843d14a4d946e141c5938bfb1a9e5a245d88bdb004a2d745e7885586de5a644cf450794a2293442a92fd0a0e1702528c6390b81293651b96d908a1073e17581ce88df1c9c237874886470c8c6dd4a37800e09ca508cd4b206a2e320bcc06102f1098eaf882628513184c58d41458d123d6c33b92dd028a0a22292c6891eb619dc14585248b13162428549dd8eea2f524e2c8fd09d50dce2658372936f1dd45e342a98cc6152212fc7330551082612f93d90411265651c8ef88063398c61580309327)) (q (ReplayFast.packedGroup 6 0x2dfc1d283b784e62f3444c80ef176a10fc1a3c899076d0ca65e780a916fe2f440ea8bca864b21b46e5828d1eb507563fb8899064a223a0bac3110ac105261398bcd0eea05220a7c6ab0956270a0a4cbc7021f1c946d4410b979627a4247887a80d32f3c1398bcd059e167455b92e50b2201a45e5810f17a245cc0a48a15021505261678bc519ce000cb5785cd0bca2f2420b89d501da3de20a2c68b0289043e0a492e525e222645a88e0b068e043a0a4c273179a0b3c9728bc525e2374c5a8410b8292213206cc2cf01b101a65e780690e660074405810b179209cc5e68775178e1f245ff406982162f241398bcd16fe26dc5e787c1029e14940fc9595094a01a20a7c0a916a1042e08588070e66053c0ba81d519464bfc3b541d58216201c399801d0ad612dc2a141758216201c3998768829f201c3998c5b26c2075453e84fa82172f3c0858733029e30ac2e5414f8216105c1398bcd059e2f145e88733003a053c4268a1519ce30dc001817516d20ca44058b7f0bd21822194c59125ca45cc2f18d9b110612c441c8d8682eb00749b3859125ca45cc2f1888309621f8c72c414f871605d45b4832904623592085c273179a17645b4814f17a2042c2e585d916d209cc2ef8b7f179a17a44268a150c130b3c5e2873319ce30dc68f834f176a4b941068ad309f621222f4c273179a2f443f18ce1184d177e3fa90268bb3042c2e58733003a0ca47bc823101da0e041c58bcf04e62f3416793670b224b948b991aa8b970b3c5e28273179a188455b8a1917250a263518a1519ce30dc919876c839f1884466410b859e1b345e88733003a0a2436985750ae253a40858e59044a073a144c59d0d3209cc5e682cf178a064c0cb94e11ef2335c5bf8b69172618843c08bc70da22d4414488cc830f2f3c0c385c3913234ba0c3c1870d3210e40b841879e462f3a0c1c183030e46c22e0c6050e2648ec2de8537090e0ecc2b0831109c5168e08485fc82fb10641f7830b142e28546bb8947186e138c73f8c91067a239c1e680cd02fa04a44a4890f0b2a15822b3c72311923cca2adc6271bc9147e139878117990b3e1678bce8a2b1f5c88844b388060232244c089078510860a186bb08410f766a480e724850e7e3958f3285c320ac37b882c859f54f45a880a91eaa2dfa157c1ad09110a261398c351799092617a823f833215d40094213861648ca086c58d105101d6149828d00ea004c28a851f021906760a18d33084105de3c08b9282eb09cc5e6814f873e2c6a0a5c7751791052613985071799044644c87d3191649842a592dc81bb03e431140d9978a09cc8978bcc81530fbc18683c504e62f341d280a917a2284408881131e0a434c6ac80ab08aa114c522888d05aa23c425589c301ba285c0878d77128e1aa419e83f5217606a40d580d881bb09cc5e680a917a20f14508811102263c141f783a521a63564055845305aa1154522884d0ace052425987830efa1e1c9228bc717922e4c0588ba481570fbc186897912ee253c4a3833d079642ec16c81810156052c06e414984e62f340548bd1078a044450881131ab2434c78283ef074a29142b3814912ee114c44682d5122e24ec25982ff0c2601640d6414987de0c346bb8947067a0f2c85d811705b20522089c3ef061a0e945178a2d146a253c4a388cb1c6a0cf41e590bb08aa474c2298249029e0b3c0ba90b881530f140548699055e2f1435b8289176902a61f7830d078a09cc5e683a505c2156c5b48419033a285c50a8a21021e05dc6bb8c37119638d419e8c91191e474c2298213047e02a408983dc833b06741398bcd074a21342ff8567178a2284384858d1726189c58d455b8ab62f3a2b3c6df055d0b861f7830d078a09cc5e68289127e2ed41e28273179a4b942b38bc5055e1a642858a2111962f3c170855b16d1159e45086290d6e346c74685f4851309cc5e683a5021e0a24426443f988e2e92087cb7f142e2f3c51088cb142a30dc6bb83ef04e62f341d2830d087e1a642b3855b1e46043c5b48bc9178a10640bb82190efa1a6c8e9885108a5162e49d82fe8acf09cc5e683a516fe0c341f78a171aee0cf451088cb142a339c4a38bd114220444353845308aa42ec0a787190156332a087cb7f179e229c34c8a15186e09cc5e683a50ab63c8c0878b6917922f2c64787170bbe576a21fcb7f142e2f3c1398bcd074a0c341f78d77067a38d451088cb142a30dc6738a67055e434c5e28bd1114e043c0b88bcb06e22da41c68c91191e0b8474081b701f2053cafc859912310abe5bf8273179a10fc5da82af1ba628546738bcf21a605c45e8443f84e62f342ed843f0a17448c58d443f84e62f345bf83ef074a0c3450b8a15144235dc6738c37119638d419e8bcf21a62a9c5e8817116d210646488c8f23a6114c8b3823f042602a41eec0ff05fe250447f42af84e62f341f7833316d210641cc8bb51ba6285c50a8a211aee30dc4658e351922114c0ed820d047e0be4abd8b3682e32dfc44c8273179a299c1ee855b02e21b2455b8bc5176a10fc697888f17921fdc5e583710ace2d4418683a507de374c50b8a1f1442142c6bb89cf119612d425d8e35067a460c58d81ab22ce0abc8ab841b0341159e44c8171178a09cc2b38bcc887f09cc5e6889902e22f1421f8b510acf4b9c3318a29163510fe2ad843f0ace) (ReplayFast.packedGroup 6 0x35dc01e8b7f074a1f8c43c87e517961f4c39287b1052a16a47998b690616387c7258c6323a6085c17f81ed08b20cfc0d5917880eb026c5e4801916a200bc50a8ce7007a2dfc018887f10f63e7c20b89d50fc62f2c19392850f861c943d88e9b00ea0f947e792dc813700645a8802f142a000c673803d16fe00c443882cf178a05644ea8209206221ec3f180cd178e1c8c799859100d23e9c04d40cd806221c4167820920622ed40ac8425084e09cc5e68bc500322d440178a1519ce140450b8d7719e20e94533810b235a1a5c2b491db09be13ac2e088fd019a034c07e410b806209cc5e682cf178a00645a8802f142a339c4388209206221ec01e8b7f02b22754193841701b2140450f89cf174a01a47998c5b0e5e1cb45e5810b0fd626744de87811726082c29587830d262cdca62890a841715fc37184730cd5082658d85db00620564212842701b209cc5e682cf178a00645a8802f142a339c2808a1f139e35b450b8d77074a299c0d58d790a1213ac47e82091bd6063c8688100841300645a88273179a00bc50b8d77143e35b41678bc500622854673850101b2056421285db084e273c0d58d7909d623f410484df137a275420b803d16fe2e9403481770d3228a48ab866a84130fec72d92b10201063e6f5860302020fe49584177864e3ccc62d872f0e5a18640838721071105661678bc5006200645a8802f142a339c2808a211196287c6b6803d16fe366c43f887d1ab22ed434c817716d22c6c0c7806902b24cf4799418f859e2f141398bcd14ce2e940c3c3a5116206ac6f58feb08b203b41fc82d50caa0ce40da85a882ef09cc5e68031059e2f1400c8b51005e2854673887f0d32366c5da8d591442232c1d28501186e285c6bb8cf1007a2dfc533830b0426392c8e9850901da2c6c0ac8ba50caa180c2c88e2282b309cc5e68069143217f45c984d301663b3c163402f84e62f34167850b178900661398bcd059e2f1458d86250762337c5e7803119ce056420b803d16fe352400c887b0fc6061c0178417007a2dfc6a483331182100c01889d5064205dc1c483b51f5a0bac11b818f01ce18440348f32831f3524921950b0aba0a6439180751d35061e0ac8417007a2dfc6a483331182100c01889d5064205dc1da8187248607242ae85a91d9e11345e48f9f1795061e201832101ce48ac03480911f96042479981870bfa1844765401999ce056420b803d16fe352419988c1080600c44ea832110e20b3c34c903102ee0ed40c783dd248601a4071922b030e3ccc00c80910eca59220c7cb37059e40c41398bcd039215742d484ca830f039c915806928bd05de1ad838301ce063c9154159859e2f140188501163600f443f887d1ab20b3c5e281ab04e62f341d886250666213450f8a211ada273c465845908aa0b5444682ab127625bc4ce83fd00b605540ac86eb0afe156c17f413b8c2e262c27b85970bd504161398105179900f61398bcd0a0e00f2082c775011a2f2201ec273179a0b3c5e2912f007a09cc5e68bcf0062213450a8a1f1442339c4e788cb1e0a041409d8b1a82e3107c38c844f121a0f3c150914482771f8c20f82cf178a06ac22c86eb05f215e43e9882c820b09cc5e68031059e2f144268a1519ce434c7828a21119600f4105841f178e2c6c0d5918908b20fc416a888d12761e0c17f40db9ab20c4c04f80050bd500f61398bcd059e2f14018841f007a21fc5178d63226100f61398bcd059e2f1401e83f307e2198c054841f10e2299c34c90310d3a1a8c35086db0dba213450a8a1f1442339c6b688cb1e0a116416a888d0a1223c449d8603174a2c6c06d8105178e1dd45e48a1902ed0416104960f172500f620f829b249e434a018c031179d00ce1b5874529bd00c60188bc700662d441398bcd059e2f14533803d16fe04ec1f691930a56061c08c8ba502e209cc5e682cf178a2c6c31281ab07620414426411990860bc42528118820b28844658bd100622f1c01e813b07da04120c3c03316a200c45e3803d16fe04ec8c987dd0a56102c1f68bd104e62f341678bc514ce2c6c1d881ab030e288405688cb16d2041622a84170209061e1398bcd059e2f147198a0f174905c65b48399153602b61898419142e28545108947186e232c64783cb079a115422982a1015a22d20a7c84509da0d2c2ea413b9df62f4201ec03316a200c45e38bd1113200f2018cbcf04d22e941398bcd059e2f1458d8e831442232c50f89cf142a30dc0d583b10c2e00cc5a88031063e0c845b48b7f083232446478e8108aa116416880f306523b843758559029d00c61348ba504e62f341678bc516363a0c51088cb03560ec40198b5117a200c41f6840308aa2dfc20c83b6820b05c434c8c8c806309a40198b5117a20b3c1398bcd0f021dd43c18b9317922cdc44c81870ffa04ec7918d2f27024b9c3588031020a23444c4816305ca110a21fc1a3030611521dbcb69030e052a194cbd1179e0fb43318c2e84d309a45e7413b8e5e04ea034c069028509a65e8803325e22d42019cbd104e62f3405483a516fe2f3c1348bc9030e2da4185832903aa00cc1db432997a209a45e48bcf06522f1a21cc48120bd0ca63918f231856170a134cbcf17a209a419441b383661442134c78d059e02a45bf843f06162da421c8899191a03bc134888e887f1c5c1398bcd0152))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c45140e580c6001c30380b3022a168408b8a0b028203140b58a4313960f5c21b80e48283001c3038063022e168401f801304d2160a08bcca329c21484aad4115801e2d745fb83ed00c6001c30380b30df62dd412481151946097c018852102de1f045f28117038e1dd42078bec822f001c30394e10e660a5408893cf010a356c0a0823f0cb50456007811517ee001c30380b3141603140768e4b12b625844bc8a2108aa213408b8b26822b003c5fb8839067a252c6bb8c3712ee285caf28455109a04545934249801e38940b58907148601cc4e5825f07ae0b043d8872b2d3e55ec8584063800e181c05980630a3614843d387ab0f3a0fac1f493c307da49e40098141001e20e45fb8b5d0afa2ec211fc00f2aea20e42d28a0b17ee2d745d88bc126122dd49228a151a2a30dc6264063800e181c11f86610cba282c14a88db00c62baa11fc0070c0e02cc11f85750b5a282c45e8663287e4ad412483eb052627e438d8273018908fe14691ef07d20bd416487b5108608fc330412f8a4616ac097865e8537003c5fb943f256a2f6c30b8bb0851f001c30381370ca20a3c09f8731201e001c3038299827a1fea147c651000e181c09e87fb194509a600780070c0e04bc059828f20223f2409f826900260a4caff82e7105620b437e88aa851f181c0b781631cfa2bac1348012825f001c30387310a460a6c007812f0cc62fdc57b869905321acc147429995ee00740038607055656d4a1f82990d8d0aae197943f2a42310414682c905ea0f9a097c5230e62001c30382ab15ee1b0c4fc82930b4252843db8063025e0f9a155c5230e62001c303829b826e04f41794299800e09a2139c00f17622fdc0639309106e1d7c4c5426997f64eb45e78a0b0a4219842b8960317ca003c5fb8f3b292d08de5ed86f909e5084e1ff828518190826115832b0e4626b209cc59d1e660c9c0e980c5027e04e4009843507060e249aa823305d603d410490450bed082600786d30c521a341e141d3864e074caad8388805f2f740178b3a83df0c4c9028c8e83db216c20f907a83bb19dc00c41d583921dca0b6c0cd1675057e33c8018819b001c0664157a40600620a5c0b30f52202a0a4c13f003101a62cf8068825f07bc53c41118e66129a082c1dd0add0246048808f0e9903665ea94d7175502a64cf8b8881070dac04d402f9802213200cc0d90032033416b8273179a020c5a88105178e2f3c0178a171aee0e9441c80a907da439c19d40a98032033416b808316a202a45bf8105178e04441468bcf0f921c940178a1719e220dc52586631eb631bc5d24111979e006406682d70f921c9444b410584e62f3400c883901062d445e7802f142e35dc085851f1726033416b8cf1059e2f140548b7f106e1f0c082852b20824b745d2886d1eb60a3400c8bcf019a0b5c3e18c2902922f22085c3a52491041628f82cf178a09cc5e6801901062d441d2802f142e35dc50f89cf1442232c0668bd1020635b46788a6700be1e0c4d189c1163606ac3d6866b14c1040e41c83fb11620cf443b918281df0c1416540cd820609cc5e682cf178a020c5a880a916fe00645e7889901de2ed41a38ba50c2e03345e3802f142a000c41b85e30d323c8c0a5410384e62f341678bc501062d440548b7f179e226407781d5019a2f1c0178a15186e12c42a38b690eea2f242e186f1239103468ab86e50766055c1fd833c819b03345e7808316a200bc50b8d7704e62f340548b7f074a006441c8efb02220fb47cc40cd8fa62f3a041c0cd01062f3c00c82cf11322194973812f06e103360668273179a0b3c5e28083174a185c5e78019106e299c5e88a1105ae0c84201924306b61f0c1c58dc31c66198c50b8a1f1442262c67889cf119616e4240810313aa04140ff8b1b178e06ac0688a291d5a4104375845508b21a841558074820b2f3c00c82d70f8628441398bcd166e1df45e4802d0c2a23d42ae4103803220dc1398bcd059e2f140418ba50c2e2f3c50882d717a21f0c6e18663019a100c190835b071638cc50b8cf10b7228844658a1f139e262c6a5833314ce0ed459b8b1b0356034451486eb10ee14c487b88dd08a903361398bcd059e2f140418ba50c2e2f3c00c8837018e033450882d70642100c3e18dc30cc605b44c5868f07160e641d7854b16d22cdc86a8105178d033606380cd0cc62f3c6178bcf0032100c1b8889910c903361398bcd059e2f140418ba50c2e006441b85071315020e5e792f102062f3c0668f5b0032284416b8083051a057a081cbcf019a3d6c1788bc7003209cc5e681031422490c0fd903e82074bc45e740cd979e00640668dc325e22842066cbcf00324bc43e182d68137175c08184a50e8e565203ac3cf19f1006600c8bce807b1f043928da90f5e3f7c41440318e66339200cc273179a026c5e4877504e62f341678bc5006200645a8802f142a339c280809b179222546d984eb124e14244b284df119e036450f8d6d143a279450b89ef074a00f45bf8871178e01d434c9031019a21f44ea842502162f2c38b8b1b03561df40ac8d6b0ef612c45c9804b2a8236ac549812082b3086c0de80091c91042e19387c9089a2ffc2d440cd859e2f140188bc700ea1a74438903104e62f3400c8b51005e2854673850101362f2444a8db309d623f426f893b124228844658c37142e) (ReplayFast.packedGroup 6 0x434c78285011ab21a6427387ed00a2169422e8aef0d2f041c239466d92720f4a0c8c7370536097c16784cb167621643dc806903ba21b41f6866d0152107c0cc81f7233a28b44a381910bae174c33b801902460f0c8c9849f0d2719c414c4191967602a420f82cf03ee4674516894707da01a4347868d0b9e0644328856d0d2618ac3bb82988d271a642ff8b3b083e0b3c0fb919d146a232c1728989102a08fc0d5845722b23b5a0c8c16b01520fb442c812327723a8c4d383cd07860644163830906a60e0a0cccb3b0152107c0ee886d00d20b3c42c873705ca19cc0b5868f0d1a173c0cc865127723a8c0c88693004b17f484384d30049066605483ed16760b9434c856d0332265c36380130bde17b411f86971ffe018ca394697948208cc8a58a8114ba0e1430882f283332cec054841f05ca18f40cb81990d270a3c6cd8a3511960fb411f81ed231209241c58063069a0e0a347c65328e20062346d02113624fcc32846739676077443683ed00d20b3c2eb85d30cee194c00c819302c23a8c78e86728d170eb4175467383ba01a400c812309ae02a420f885905ca19cc2e682c7145a28d49b3894711960f0c6c685ad0cfb08fc1c591888cef408429f90fd291e1944aca902502c23d72339c1dd00d2006426b8123259a1732336c1dd10da0fb46e192dd047e2cec33684170ce60fc2330c1dd00d20b3c33b832d0cde07dc3308f9e8cef0c9c17282cf051e5abc33d81f68ce70c9c0ee806905ca19cc14786770cf73ccc397872d029219e624889890ca119de16788590e2207dc27996af0eee28b414c89ef11e6127c28685d70f36421c7c4467380d20cb414c866f0ce31ddc0fb466f9e6605dc39784fb0e5a1864509466d84920b940ee8069059e2cec42c907b1fd60a3c4ba832d19ce21fc330c69909ae194429f9087096d197e0d481a31121197617584e107163df20e1c24907163e8c1d081c305d5032e06585e880430ed418f886d07a20d6c4c381f103f616a47ad80208cb7198c4318c748ae3139428acdc11dc108261c5820907c108862b8884c8267088428a8132884702142114381863e19741c28381257e04b40ca87230e5a203400986c106b610d411d865b0fb24f5232ec72f046226b232dc3b51372082411d92a300e61f84205808c8cb308a4234465786e251d21c7c7f9071d1956038952c8137171404d412d86ea04b2036c06d0f95006632f80188ca7196400c46518cb60062327d49b003104d609a80188c93192400c451d8a3a0062326c67d0031192e3288018826304c400c46478c96006209bc137003104f609e80188c8b194c00c46438c9e0062320c64d0031145e28b80188c7f19ec00c463d8d86006231dc6b3003118e635780188c671ab400c46318ce60062316c6710031189e33780188c3b19b400c45218a42006230cc6bf0031148e29180188a37146c00c460d941600622d2c5a5003100a6014884a8c17024c52a4609825e59ba303c371298d037607d80dc871f1c944c94331871e0cc221dc20704bd0dee31a8c3e81370bc404d412d86f610ea078c0e10259000600080f085c7100c17145e9805220ba2efc0712899176682d828e8bab406c59d40a58e4a02922e5c72d267d170e2ce880481eb0c9c07a44c58c5613122d6c7230c7516ae1da8a8887b3109c1ec459fa0c60a6a1cdc59d0735166647782d6865b1a248e54145865a05122c1c4dd13d915f639486568ae7508414d41bb837602a22b8d5f3049115aeb3082ce8acb499414d455ba03a2cea1cec46d073914c66e882d6874b0e9429845598cba00622a3c9f90031150e33080188a630ec458741c384562a049b58d9f08f221140e145258ae631b440a82f5071113662fe85651bba136227dc8450e5e08cc39684fa8a3f1c9c39481068a17216c43f450783560ec4374915908b513ee083838889ef038c072418787de5222007c00f030d13ce007911a86df003c1b74489801e12221c7c00f071d139e00788ba89af003c27344cb801e25fa25bc00f1225129e00794a2823b003c08e4473801e1952028c00f00a102ee00780ba889f003c8b74443801e318212ac00f04a91066007861c84b3003c12c40bd801e02f2207c00f2b410ffe007962487fb003c85b43f1801e54221ebc00f1ccd0f0e00794048783003c85843bf801e3e1a1dbc00f27890d2e00792d0868f003c89b433f801e3cda195c00f1c110ca600783c085e7003c1e142eb801e2d02172c00f17b10b5e0078a7a85a3003c32042cf801e2fc2165c00f077d0b1e0078b728557003c455429b801e2fda14cc00f17390a560078642851f003c5df4273801e1912134c00f181d097e0078bae8493003c5ad423f801e2c920fbc00f17d505be0078be282cb140416f84de82830b7c1c3413f801e2aba097c00f03ed045e0b2876881fb03f425c859911fd04561d8914881cb174c2eb862b19ed018e00792f70e022dca003c063179e001c9e040638032001c3038063027a0394059813f052a1ccc08a87b71b7a00c43d285212ab6112a08ac0070c0e0a6403140e5800e181c0318137051e3f2452c4063825e001c30380b300c603941f283e915d60a3450584d704d2282c0cc81950cc2554406240e5801e2fdc3af800f000e2fdc0318607016620dc07283ff24f2100428d926704be22f45d88a0b0cc60a6c33082691316)) (q (ReplayFast.packedGroup 6 0x18fc0394277981a39f40ea424d9dee1ce42df41bd8a023564284408f811e075402a40bf96760b3c1f88429084e105c2d8883f061202a439b885905ca0b5c11f812f01e60924069830f0622008c30186670a1217a43f586a129a5008e21484271cd2008c35080bf0255008e06983a3035610a42138e691c461f7c35089af00460fec47140f388064a046a480e706b60d7c1da855c80131cdc14d8125015206442d882cf09962cec42c87bd0f760b9416b87b9049a07dc00485970b260a3c079841707e210942138429047e04bc0de824908064a04010855d07b906f60d585a90746034c4818a2d023636cc4e2810081e703cc16382cf09962cec12681f7233a28bc77b894f0d6206440048593051e093439b829b024a02a42d882cf0f7a1eec16b87b9047e04bc221824908060082079c1910012132c59d824d09e607dc09282cf10b21ef43dd82e506c603cc3508885145e28b44ad89ef037a018c1b241bd96760b9435085950b2e13cc0fb82cf10b20b5c10b860f0ac20ecc498866723da32142aa81a91b1503ce2ca85970e2221643de82e505ae06f43518885145a27bc07982170ac213fa079c85905ca1a8c4428a2f12b60db4079823e837b0b5c3ae8ec50b26165442c87bb0e2235ac3bb873b097a26344c889650c3612fc2888277190a23b44fa400989962cec12681f7024a0b3c42c87bd0e222474517919d16760b9416781f709e62c0c35086a30d3a1c4442c894913c224744f88425084e1424275892f131e119413e81bd001235ac3bb84bc88cb14244b288590e223214724800908ca35ac3bc898488ff1334063823f01a609242019243011a15740268f8101e909360c885b1059e132c59d88590f7a1eec38882e505ae11fc14784e72732164c48e89cd145e2274903824d10f511fe14d8125015206442d884cb0f72084c23f84170b4a19bc1f842138b4a370c1908aef1092193431f872d00e605242ef8213101a151c239447f8322132c59d82cf0f7a1eec172824908fe25e451781c28b5333c46bb84428387092442c82d710fa356426a87e30fda197c1d981c32b11135642c8501091e21f223fc3c30f7a1eec16b8ef7129e08fc221c0d30746138c76e801107661cfc30785bc87ef253c7d1891d0b6a004430743c38b6204ba0f0c5b105ca08fc239812781da37aa092c191059e132c59d885905361ef43dd871105ca0b5c3dc847f024a1a6427386a30d4216a412486a9083e049c4a783c30886142413c891d0e22165c2ca81e100be12844cd89111c9204a433689f483c316542cb871107ee425c1e581e112d2002c4f9899b1c91110e4a78603079e1adc84b81e10c350f0e4a788590e221fb448e90c50b2e1aaa093c2490b4a0b3c42c82d712ce27c409383cb0d7e0fdc1264127849216941e285b105ca0b3c16b827904f6142430d8603079e03541fb83c30246049c328854300a218fc22e85272cda135422181c319e91aa612482e516761a8435182cf0e2213cc35446bf87a61e6c091850d0a851aae16b850900a20f3c0f090968d532164782841f07de28bc516891d218a251c2cb86a9079516a659d82e50d421a8c23f82cf10b21c4416b841f034e07dc279919d145e28b448e90c5128e27bc2cb85a90d5309e413d80508b530f2c72483f312ad069e59d841f09ce169434c85b110b21cdc0d382c70b5213b426985fd01da458c3f1887d145e018c4ad8c8e8b5316942d8857b88e60eee2d288490e5a2bbca62880d0ca2129c326863f232615ec03941a7863e1aaa092c7b9059e1eec3de829b0996064423f83c50e22069c09286a904921b042d4932f1b1a08ac1dd810915661bbc2e581068b5316c459d841f063e216417287b905d608fc1d685a510922bbc396810708e6151c11983850b52198c43683ed06a646240628977024644922d4cee10d7e27221bfc2310b5208cc1bf8def08e51b0659d828f0b26107c42c891d145e142a35dc41f0d751afe673850a8d77118417246b781aa3bdc4a785bf0e7e425a092c1251675061e163842b078a061c7ff4125858e21643de87bb0e221ee4092827b08560b944eb8a2d1466251c4e783cb07da21b433186b39dc208fa092c2c708561acc3f587ed0f2209bc16b85970b2a183c2b083b3024a0fcca4646b38b62216417282d71e2222143078a330766273c0979206834f0a6c16787bd099606443dc87bb08fe069c0fb46b18ef20baa357c2490d530b9459d868b883e11868a8823e834f2cec42c82e505ae2c0c7cf85970b2a28b45198947139e107c11f8ee1034e198c1d9886d08c2146223fc2cf08fe2cec279830d04920c641e2811d063620fc1848f05145e28cc51a8ef7139e232c34584e70b4a21242d882e5047e04bc35486ad8cce26aa354c1f70e6e0b5c1d985e90a3216f43bc845d018e0bac49987348d172cec20f85b103ee1cdc167885905ca0b5c32e85a5109208fc0978ee1034e198c1d985e910da14642de83ed08ba031c8c4873512661a2a32ec5b105ca0b5c14793990c02481c25c88ac88ff0c341248319078a047418d83090b622cec17286a9146628d44e788cb0d562cec20f830d04920f1408e83090b620b5c12a823f240e3b840d5847f0cc61ba44a1886d0af20fb48c48457075a0be4175865d1b1a0eec559882c8d571a6427385a510922bbc34bc72d0d2d1aa620f885905ca) (ReplayFast.packedGroup 6 0x1ca47b640eb8e4e3bb2067c23f053600240b7802305ca0b3c3dc812504920b8c17880a90322033c0fb8ad72b29033e0b780cf083e06ac42c897d233a0fcc51980eb139e26a2092c2e503560a6c167885910e2008c004816f05ae1ee419983a3024a02a412389d902563fac20b83f104fa0c9c0b18a2f145a07dc279894f13de1c5c1588e4300bd0ac629583550a5d04ae09280a900120b5c0958442848f049405482cf001205bc14d833305ca06ac16b87b912f225d44bd894f19ce273c13e919d048e07dc22180b1067e26a213ec871082e0fc40ee866125bd091e1d181ab10b241ec4be828f03ee16741cb8ece824b0b3c004816f05360e8c17281ab10b2008c3dc916d083e0fbc0f6897712ea25f4147894719ce07dc2ce83cb0e462b5c3c887491b42220c24e852709ad03ae16b80eb0566017a075c41f02de0b5c067805f23120a9c4b140cf80c60eb440982ea804700240b782cf0f7208fc0668b3b01d60bac01180cf024a0cfc09f839b06d636a2092c16f048e107c092424782de091c092c1250151091e17281ab02de0b5c1e2811d053617141238a33146a273c46589a9033d091e8ce8ed103ed067e1d681ab13b211541f9805e824b0b8c14d40cf801205bc01180eb05d6033459d82e5047e06ac41e8839059e0b5c3dc824900c20c2c187831101520b1c09582b10cc606440cf81f7048e033c34c9173024a1942123c3ed10da0a6a0cfc24906160b1c07580cd00c202a4004816f02c6008a067c3ad0fca3e7c4be819f145e28b451a8427120a253c4f788cb13b2116c12380cf08260ecc2b0892d09be09f4287879a848f0484123834285630b3c1728839047e033459d802301d60184054812b04920c2c163804d05d600240b782d7056215e40b181f708860ee42ff8cd5067d110e1fc83fb00bd0ee61d681ab12fa067c21383b9139225d437289d90d8a25b43df43b999ce1dfc16d42b180c202a4179823f05ca06ac59d82e502c613cc6c584e722e6110c79941638162159a095c7b90a5612f414d4023847e03ac17583ad019a0b940d58009059e097c097816304920184069812b004614d429d85391b0104ae15882b31b5e2762011cb3b05ca0c4441f82d700be199c011812a82c700240b7812f04be08fc3dc83b903f2058c391874909020a6c41f830905ca0f4426586631b861834768811c899714542dc43d19832139a0b1c12f04be08fc07582eb075a033459d82e5035620fc00482cf05ae07dc0b1897d233a0acc5178a331dee273c4d486ad00bd058e0668b3b001205bc1dc82010f72105c20f80a90536370c6a4816306d90ee6004816f025e03ac06682e5107e0b3c3dc90b303ee097c11f82eb075a2cec0d587b90ea2120414d82ad12fa46741f68a2f215221b2156cb3b082e107c1ee80a8806707fc6a080330ea103ae066800902de1ee414d80eb055a02a408e830d049207fc2e282f107a20ee49909192855b2cec171824906160b1c1568379097b4b7423cc1dd10d90ab611f824907460b940d582cf03e607f40a18f5b10da0fb496e84a515ae096c0fb894b12fa339c20b866081d7002414d82e5047e06ac41f830902de0b5c3dc825f025e0ab4124830d06160e8c06980a9058e03ac0ed81fd08ba21b41f692dd068614ac4a98d7719fa25dcb2d89d900bd1176326836c81d7092412f823f05ca117496e886d0cc603ac73484e70daa1d443a585a5092e1ca428f84658292031222ec2e508ba39a434c84e70b4a18fc7998c870ca21c9c0a4445d8cc61d443a5849b0a7e210c394844b82920062156c12f04be002414d80cd16760b9411f81ab107e05bc16782d70f721a1c0ff81f709e6112c054811d083e3c14b3383d1145e28d406383ed23263bdc46584570a5616ec156866700bd112e59d8dc30806490c33183d1018e0fc42dd8c59233910a617184030851110e28f84da87c75abc663927c874f05241f543758b4a3b3a1aac26d25ba0f8a095cb3b107e0b9416b830d062204ac02f8a2f1dee596a18bc869028318fc96e401b851e20fc41c89cd139225146738d4d0036050213bc5350a7614e44108dc11a41017e02f89fd0f7d050641f8839051e139c0a085e484a718fc436424d8c9a1834ae88322845b3b441d38970832317fc097833f231a04fa092c069210e175c24e81490e523cca05fc45d0a3100d60a486430e4e2122004c009107e04940c882cf09962cec14d87bd0f760b9405f8035061e0c440958a2f1dee08b4069823e845b16c4172815b0cce17a409785bc82b70b94711823e82570ccc42c82d7233a3d1c2808d5909aa023c0fb87ed0cbe0ecc4868603038603541fd812b02b625da01ac7b9059e1eec3de829b099606440928009017e02a459d82491b86110c01a9243018e1ee46e18663107e16c442c82e5049a28bc8ce8d9b03ee084c147408f90b23d1c3f681bc806b0e2c33180a90492100c2d883090e6e0b3c59d885905ca0b5c1aa808f04ee08b401a823f025e03cc0d583750c8e190c0a488490e5a11e40fb85fd233a25f41478a2f0eae05541294035845a058c1b68b3b2a1607ec22582cd006908b60b181f506d900d61638317062a0bac33185b105ca0b5c323814908ba00d42b789a1082606f40d48a33139e1e1414c8a61045a4e62221c12501520a6c2018191001216c4184842986b20d6c073827686db))) (q (q (ReplayFast.packedGroup 6 0x534031831f0716464c1ad835901c601cc0fd9582829b018c0a6823f075a0bacb3381ff2dbe0dac0719017232505361a0838b00c60914b318f5b063e088c22480e300e60cb40a680890a2e23ca224c35b0bae127c8c94245819a0912111c59d02860536111814c848b0914147819506830bac1d6823e832b07742ce8063063e0e2c02784490806464c0ca85d7126643f424c81070ca60e141138546832b0c7c1a0868f032a145c044444980c60c7c1c5835b05cf21b4130c0e3186506561118cb1070a09840ca82e7089109162ed838b0a7a08fc1d682eb2a7a01a40ee829507ae43f434780192b7609146e1453d80d207742ed829902de018c18f838b06b619542e985d70806464c87e854d0032194c43381930de60cbc4c4930b0ce619c229dc4e7073209aa29cc0690ba6175c379853f0ca514d60398f5b0ba605ac436452fa6f60f9228ac49511f1128633584a1137d0b26433886b0592194c3288c972cb1143e290865286571c3419587b089ff1e643cb87eb0a21139600c865303263cfa26dc13709a640440a444d38a461cc43d744d18e5e3c5a244c8450e6205241f443eb80e619344364317a59600620f9c72307d607ac18b411183e60894088406d8a4201b43a1848888871cac4048442899313243d744cb8f5e1f1c264c51b00e50fae03480eb07d507ae0f5860c897b1c8c6d04489872e183429084758c72194a236c51b0ca5115e3f192a0888714843d744398b22194a209c1ff076a445a1f5c12507a3052432843b98d32194a1d5ced103f2183204bc723132e367c833915d012e4fac2689318874f1694799439d8e4623821cbc6270c6201ca1b0c5870c721c1a1aac1310ab10c5eb69865285eb11d48394277853600243dc88a7029f18b443340cf82de04943a58843108a1c9c062405f81c21224a6a405b90da00fe1a085d680473b84172400982da00240b787b900b61c8c02f824900463af418b40238012008c1678859019e097c02d805f049209dc054814f02de04bc01f82f5039a139a1a1c7230ec21d2217ac1cd0f7210e417a43178012008c16780cf04be016c02f824904ee02a4097816f0e461ee43a4848110b2053c1e88c1905eb0a3c2c984e5068626920a7c16f05ca0b5c3dc866305365654436814f083e42cc18b81f9128e183460c8a2d1da2484414742778012017c124805b019e097c0b787b9064242cc0fc82f504ee198c6e1829a85eb164c60c828e84ef002402f816f00b61c8c3dc87490902092485981f90642033c097825f00460b3c2dc89a51832139c1a1405f80b600240b78723059e008c067803f05d60bd4054827700be16440ad880a86a7150c32885410eb10bbe05980130dde0bbc1d3415b944e28ac31e88e080bf05bc39182eb04ee017c34c8a2b0b4a202a02fc2eb04be0b941a189a51296056c29d866700bd056e0ad825e84ef097c172828f09ce4e642c98277068626944a5965b00bf0b5c56d805e86872164673891b0f1e21ea17ac03f03c50946326807284130e4411f41d585ca0b5c14784e7075500fe02d800902de1ee439180cf059e00fc0ea876b04a241d414d41d585f205bc343824904be21c43f187ff103e07541f883e11e8e28d446584531dfe0a6a0eac2e504561a2c0548327081e235c1c4828f09ce08fc07691a8807f1ee4004816f019e016c0c8868704921c8c12f82cf10b221c401182e505ea1f8c4cb820910660aac83a81250e92076c0ea83430456305423680e1007e0e2411f84171ec64544054434382de1c8c3dc874909021a1c124885910e20b5c16383f107c23d1c6628a2f041a3bdc4a7833b07da0fbc22180a90a76185469080b3051e134c65f420982de1ffc3f186870e4621c43a48e03073a082460a82c707e233141068cbe85eb1c8c4168749073a419a0c8c723100208a41818771105a0e743a4405b819e097c011800902de0b3c3dc81f709e6064402d824705360a162d2871710b209f409282a70d32151c7cf8303145a27bc15982f50c9a18fc431807303fa0a1407742f590da006496e850d08de14f43cd80b3105a09b417a83ea8567191c0a4886d0e4e224c96e42a7824a09e409b81490e4e11bc3a485330a96194a13cc6510a86193431f846f0a4e59b4039856303470c141b0405b8012008c067819109e607dc12f82cf034602a4163823d0e2e21640b782e505ae1ee414d8f05145e28b451a90c5123a251c4f788cb00b60fb41f782b307e621b4124864d0c7e07fc03980ef00be09b4297405b8856216402d41a3815200240b78023019e064411e82cf03ee1c5c279825f10b20b9416b8f05083e28bc5168a35218a24744a388cb00b60fb41f796df0491016e2cb83cb079a09e4153827b0c1e158449d89f7121e0bfc3df845700b6068c09443178f72198c29d866710da0fb41e582a700bd064627981f7019e097c1678859004600240b781910152091c0cf85a5064e3ccc74987270a3e25c40a481410ca218642a3840f26ad05062d28e931e661c9c0a483270a3e0314171835302823fa20cfc2eb10e20b1c1f8819e85c716941938f331d2600d473e874d0a8e55042a184c906d109f618b92d8848f0a3c27394f2833f08541638df91989064617280cf09e600247828191146614d429d89cf047e04bc792419185d60b9416b823f1e0a107c51a88cb033d04ae3bf82ea824b) (ReplayFast.packedGroup 6 0xfbc8698cad047d073e01283e1025a077414a869902720aec1dc8b9716da073c5c143b982720e54012812d03ba0a5434c878116962de442d83598226434a0bbcf330e5e05da15dcbd30f022e520bbcf3302ee1cb421a8437020e4cb42fe4139832604b40c6802503ba0a5431e854706b21a6409c82d7053209240b78277089e0b9415d8a2f1466230c48289cf067e08fc2d883a303561ba42748121018e460c2eb81d3090207a43a042bb859e216443d887f09e6105c15d83f086b3077414983590f86146c96f413982720d5e42c89bb1735074e3729157094104e6096833f004a04b41d2818d03ba0a5430c863d0d32213450a8ce703a6174c2eb85ef21fa09840ab8223186610141ed92db109204e40a48463279a3caa0e9c18d004a04b40ee82950d320e944268a1519ce21fc20b85470c32421c13080190b9e17bc0e983572a0d074e1938f330cde4d540e9847d00bd0d5e01283a5109a2854673878114b62d8a15dc4fb1e650a563288653210e43f425b418d831a0a520c9ca05167506360ee8357025a00943e1886d1e36064c20682bb031a0f5a14ac1dd05290d5e0ee8356875b296c5b54357852a0d363e1886d06834b74178c51b00320b9e26d813d0ff50a560968341025a009414a9087053b09842e7412d825a0a743e98a6c825b229c340863502590a76034829d21fa3d543408025003246dc53681610fb6103214ec6810bae1a048db8eef14d909163918f32832705ac0b085d721fa00620c6d0fd20461ed2096c58d031a1c2c0b391b68233421c13040e580d205ac0b082610bad0226843865080fb2f7420f8b80804b0334a9e807d23260394196849f0d12046420183ed004a04b403485d70d1e146c28b808915de04fc4268a150326339cb5b81c7883e52ec3034193942a288467388cb08aa59a40e3816da896181a072c07d0806464c20480e5063e05b41228371025a009434481192a7a0cfc42685db0a560fb40c98a0529961e04a3042458b3a21243ec86890a361ccc7f88653020e18f42a38359282651f20c9ca17142a287c510894719ce35b44658a4708a611540c981c7a68a2ca20c9c87f10fa356452282d50ede06ac0d48171162505b6a9e807d2326100c14a868900d206740b685d281cb033403e9193038e039428d88f281cb03940e3807d23261f3c20186890232102c034851b0d1e139432980190bae174c0c98545052a3aac2a39311094d03960e3807d23261a2420180690a361a3c07241c780fa100c1ca919307da009409683712a7a071c196813f109a28545108ce7186e232c2498245165230e45e142459b3644f458c41c7804a01f420191930d120464a9e81c70b3a1f64222840b081206744ed8aef053a09142eb867704c2126427286530c9e129c2a389970606310a122c34d0c2221220e3c295033b01a40ce85d281cb01a434485d70a721534976407d83ba039403e4083882e4a041ca407d83ba01f41228083004a01a4435886d0446174c2eb8817092a13bc276835f04c204d40f881c70ee24b0a130c01920421942122c1dd05cd088e619886c840b30cc6e1419d80d21a3c34685ce80fb077403e419986be07d41af81fb094d01f603e80e58f8621b203ec0cd00f9026e28e847480fb54f403e808310da30cc0718295048901f638a802501060cfc2ce812d10d621b403e8c330fb2205c87e84a922c65adc0ab884d142a339c1dc860680fb167413085d6804b04b401280e500fa06641f684032326218c08c809b019a464c11f832d051e100c05483ed167606744da82e4833b107c42d94731b35026e066807d013601a428d868f0a71026e0548b3b083e216c172819d051e366c51a88cb013506761728b3b063e16747f889830bae08fc87e918909ae568a0ccc0e50f8611e2072c1dd01c904668c984030b8a1f742528119032b23942eb4147833a01ca072d53d047e0b94167812d25e22cec42c819501ca0fb4201919301520cb420f91892d7a0a3a072c195010605bc26e92f116760b9411f81ab059e009418f82d710da1f6c619814701c60d7c1ad83b505d608142ae801d036a039414784e7027e088c0cc80a88447434c5178a31146625140f289cf22ae1ba41d98075101e3d420ccc137181903962ce80e4832b0b3c9788b3b05ca08fc0d5812d032a0fb4201919301521f6420f897d03ee2b5c0cc816e832b0a64041816f032a0a541118c3301c6091625b85d308e233da111d2f10ce2370c0cc41958106009418f859d10da1f6c61980e309ee0d7c1ad801d147505b628d868e804b4bc41f88b3b004a26d417287c3025a08fc0ee82c70d0a0a3c2ce8dc32b2a21b408e80a907da216c8c48977128e0f34091851b003100960b6953d03ba0b1c1728223048a020c096859d05ca0b1c21282cf032a17348ce84d70ca207dc0518cd721fa00942eb4245858e109416786990b9a0b94041812d032a088e1478685047d06569738a35119605bc2ce823f035611541f6886d0a2630cc41184f7098a458c349414d87da026e8c4823e81071f4c17885c52b2a026c041886d00de01c41ab9018825b0334122812d065a018c1c5814d2b06088c344831f1092020c0ca43598ff64ada096c38b00c60534ac1831f2a7a0914344822306b204b440983ac825b0c7c7be93070c2204b21d6c3b1163e1dd4590435988920d0614a85d2848b)) (q (ReplayFast.packedGroup 6 0x943e4810e804b00fc0178055016207dc59d8025025a09dc16784f30e2e0224054841f1b8e01842868acf04061a3c45f4089807e00bc02a80b103ee128c59d812d05ca009412487d31b5644444218845047e04c41d181ab051e139c09f96af145e28cc4a789cf1f4a096a02ac025007e092408180a907de0c34096802f00aa1c943e48b3b03ba01a40448a4b1e36065424e80eb0256245417581f7083e216c1ff819f12b21f8c4a3914c82571c943e4853321ca049409a96c70ca23f7c988854681d72cec054824907de03aa081c05500d2073a02ac03f167600941248277059e216402a80a9061a107c08181f709e63c1438b84c31b8e28bc48e81230a1a16440ee801882070154044802e81d70b9414781ed047d015601f8b3b053200bc3e98055025a00bc01f81f709e603ac1678285025503ae167871710b209dc172828f09ce5abc1f18a2d0b2227bc0ee877f0f2a0bac28680eb024a112a01fc0cd007d016e1939389071100fe017812d004a1f4c01f8103094636a4888884300b6080c0bc41038206009409683a5028a04e4a064145867e213209cc025025a040c01f81dd00d200bc3e9886d02723c6c4338a1519ce051434c863d0a8e186430387fb0b1e1c94117882c828b01a4328865302c20da475185fc82730e9455b884d142e28544a38ce70326434cb23413187360cb449a8a39088d04661878174807f00fc01787d3004a0e940ee806910da0fb496e84a50bae173c06385ff1d1e076c1bc403f823200bc01287d302060774034886d0262128c01f911082634cdc5ab4119825a00bc01287d302062d5c5a98b5f074a077403481cf10da2d641f6877b169636a408c8845219e088c20b897c820700bc0448055805e1f4c075907515ae02c4012856725ba02cc4368f5b028a3f4c15f82b91832265402a8f6f06922822044c7d301d641d456b872301620774034886d1faa0b1407281610a6a30a43fa86510a5a0df43b8402f819a04e40c6808917ce01a40128529167a2d7c5c683ef025a00bc50b8d77067a031c081862b03ba174a081c0250a522cf45af8b8d025a00bc50b8d771676042c51088cb143e273c9fe823d17ba2f0c1a38aa707de2a0c2d88b290356459c8aa81d309c2106c34d8266811301a409c81030c5600940448249031a02a420f885b03ba174c06381310d3221fc517894f0f9a08fa098c1dd22f6125431585d3033a0cb43288123277202d4348813109861ccc1458456820700940448249031a02a41f7841f10b604b4172828f20f608fa044c139020618ac0c681dd033a022442d8bf9017105963ba8b848113022434c8139020618ac0ee85d3031a07a4517894f1ac6009409683a5018e04e40ee818d0c5606740b28115046a3c04589423596aa1dd45fc8b5683d3151c34c81dd22f6125431585d3033a21fc7ff84170ece08d40f4916b0be64d5402f416597022d4c03e8358811304e408181dd0c56174c01280888207009409683a5156e213451088cb143e273c50a8ce7142e251c6bb818d0b6207740c988df19b6059441c91e110b62e0c081810b2736074a0b2c025025a0e9455b884d142e063450a8ce7128e07740c98139143e273c0b2887f1ffe51840f48775298507a662d80e10a4614520c9d4bb10b6064a0b2c1dd09ba04b401285b106e2195c0c9887f10f601f43f590d302ca2c4c4ce89bd0356455c10541938d3201dca5d8651083e572a0c6c0690272063408cc1cf02310636012812d03262cf45f3802f1442232c50f89cf1ada285c6bb813917862cec0968ab717ba2a0c0128b5f0b62063459481ab03d22ddc1938223082e46cc1928fea83d306ac18580f70216396c0e94193839e04e40c981198c5600940ee81188327073c0c9813903d228d44658a33139e04b4273828f05ca009412482d70b6208fc09f83a30d0a06ac16383270446105c7f588b1064907a61678859025a139c43f841707e20c9c1114193827200940ee81cf032618ac08cd17b0232174a0c9c12d0272073c01283a50b622adc0c6884d142e285450f8a211aee339c6b689cf1196064c0f48a47052a0c9c111841710fe17349d481032cd20c961fc81d28447073c0ee802504464b74203849f0bae421c81d867884470774111813707c90a56012812d074a2adc4268a15000630dc6738295106e20e442c8bbd16e253bc2f187050862220c1ae855f054b02045014295825a2adc01283a5109a287c4e78a1519ce04e426e887b2a021fac2d88a5b02ca26744de820b0cea455a0c9c12d031a07a40e78025052a0c1c0c941cf83ba0d320c9cb4f03ba366c43d84170fc6064c0e7906a852b009415241e983ba04b48f083ad10fe21ec20b87e3032611dc0e7c7c306820c920c9c327073e19ea0c6c1dd004a1a6432881370446101496e849f087904e603481930272009409685b103ba0a5434c833f031a08fc16b824902de02a417283a303560fbc8b6897912f6253c4e791551c4e07a40e9418d825a04e419f8025074a213451088cb031a56145bc418d804a04b41d2818d02720cfc4268a211196287c4e78a1519ce077414a81cf07721a6415d863d21a62c4c31081dd0ff61f0c43683ed0a0d0ee601283a50a8e1a640ee8371033a17fc2f785ed109a2854673860710fe21ec20b87e31481073e012812d03ba0a5434c8139072a073c12480a9058e) (ReplayFast.packedGroup 6 0x2644247893b11e221e4199875310b21a740128ba300562adc7198a17142a28846738c370006232c3c08783098202840bc81a903561b7404684b300a502366788de701ae04ea03ec02b17a62774046802b23c200945d38bd703020e945a98bfd142e28546bb894719ce046c5c0807d03ba3c1208dca1519ce0e942d2869902363d1c212817716d5046e2ed87eb0fda1dbc0bd8185174e287c6b68b1d025e31ec08d41818b4a176c5e991e1174e2f5c34c833301aa2e040d68b6b03023c140dfca2f1ac62ff20c0c31307321c443f587ed10f21dbc0c0818503de41b42cb895912b635c44a38979134e0f4c1e4878307e61e4413d85e9004e1d020d6caef063e1a5c42440d58b4a2bbc1098403186604dc7e1408d80562f5c5e989dd00562edc5e9871123c200945d380d5011a0e94ae28c46811b00ac06a807d17022adc5e991e102a206b443e8a2f1ac61e0c426808d16720aec1c5853b10c208ea0d6c02b176e1a9c3528ab723c200945d387ed091e02042758929182209a40d68a17144233c446583d4835b26f40158bb70e2200945d38a6b04d2311c510831b0632232c2b081ad090e464c2a4852b0cd10546973938108b903560158bb70d4e1a940128a9717a61c448f08ba714d605440df83a516a609a46238a17142a0c241878cf11aee27bc673887d082e109c15884ab09d6137c4df81190b82121c06a86690a9106fe015802517a647841908403011a2854673887d082e10940798b6a811b2adc046415180562edc35386a5004a2a5c55b871123c22e9c53587ed091e21e404084eb122e24a40a883a516a609a46238a1714420c3c6788d77119617041ea80d3066a0aba0a8c02b156e100c0a889791ac602363c1884d1672023429d4151880624ec0158025035a01643c18b3905fe023429d8150835b24ec48b8753176e1c445d38783167202345b5853b04d2311c0bc8a15062a06b461b821d01ee38da0d8c63f08d9065635d80a8831757dcb2d40e98b32293a043c53114c501fe1f88f4680f3045458b4055a5b209f43268d30805703a40438b3b004a097c7aa80a900560b3c0fb871709e6216431682772a7a092418683ef00f201542868795047e1fcc4f84079861a07dc38b841f10b20a3c1fe859312ce27c478890bb0f2a1a64091850d0ab100ae7aa8087015218b4453818b010e229c167862d237605bc227953d0492009412f8079051e01fc2c9802b05d5059e6b88cf112920cdc3a0414f861a0fbc8da8e34810f03a4453814f010e2f9c603808700f20586020855a810f229c043814f8fa6053a0aed19d1775021e453862d03163d54a9e8087004a05a40ae90850c0a1b3a0aec8a70c5a54f40ae8a1519ce181c34c82c90c1a46e48db801d186605840b3855906c2149a0b4c37116f62d347ba841f022655e2043c079114e18b40c58f5500fe0dc40d8953d207218b48db83ed010e05a4a30408786e2021c0b48bb9032a2e0a0b4c37102d21c44a6d41698f062cd40b48c46810f2d543c18b2a80ff08ac31688a710ce021c2c68819104e367c3b8872d00fd06c6a9e88a7004a2ea45bd8b4d083e044c86987832af21a6459987e3037d01e607488a70c5a46ec03c802504be2cec2278f55036202a416385932bfa08fa0d8c1b1051d01e603c81b1914e18b40c5c5a50c660b220a9cce7186e281c0a9836482bb3c6c437407980f203a6453862d21d502765bd8d13169901e604e815d1eaa009403c8bb317862ddc5fa8bef0e2e043a04ed53d07c101e60ae80e91eaa0dc41ca87d3114e01e42c6810d10661f8c0d882f905d2281c0098a2f146a15d46b188cb109a17fc04e8f0a80f305747aa8371072a009403c884d142e28546bb894719ce50d443f8a072b0254f40ee906a82bb03a43e988a70e46062a074c02501d22ecc5f38bc316ee2fd438883991eaa043e1b8941b171903a60e7858d114e0094a9e83e102ba3d0c0748a17142a339c3168f550c0e043c76a8699129216440e940e9887603a4922895c81d303a421d41d38e0e06260c4865082bb54f40e78f55072a074c0ae41e98bb22ee20aec62d1daa043c2c688a7004a21ac43383ed1866059c38386991ffe057408983b683a7073c2c68087914e18b443588671866059c1b087070c76021a0c6c13d0c761942074d24501d206320e7c1cf03a6160c5d041d3804a54f41f08079109a28546738a17128e35dc0e783571e56074ca1a887d1eaa41acac081dd87de0fd20e9ca2529c9073e50280252a7a0f8403c884d142a339c1ab8f55072a3b545038fff0fc61a640e7862d142a30dc50b8d7707c2229c43582c907da16442678330839f54f401283e100f2213450a8f5519ce0d5c7ff8699140e1f8c45381bf8c5a0b24268860c833f14a45af83ef2bc5060e31784cd030506762d286331e66147c2fb400dacce07fcb6f816b28ce34c4006417582ea09220cad2450226285c2858f051aee251c1fa4193971a029487285c716bd06365f48bbb29ca11ac7a341838b4a18cc2fa417988b222bc22a4071985a040c038959482eb0e8c11f4145837e086a09cc3f51e0904c6012841707e204b619080f28257121c3028311023217a4275818307a9043e42d854e81f71a9c07d91ac820730b426440eb895e0b7415240898c1a3cd202ac6330c5a1694329403f84021a7a017c60d07a10096066802f00aa)))) (q (q (q (ReplayFast.packedGroup 6 0xe1a075ca1f139e28546738a1706c621647cf85cd10f60b7c2808a73082e1fac255850911fe03ac2ed812d16ae046c59040eb99ce216443d87eb1f3e140416f8617000633c45dd80d90b2603ca06fcbd71f3e2f52046c207011a0ad40bd80a195362db2046ca1519ce3cac42c8d9480fb01f405081e900a601f404680a117c2216406f8025142a339c86985cd10f60b7c2808b83082e1f8c3f5812d01d6169433740eb895623fc2848a1519ce434c5c183270c2e06fa06fd50701be2db2050c08d00fa014c075813b022a1e04719838b074a560c0508b148277014c03e808d01d6285450f8ce71ada434c09d85a5039e2e1c19381770c7a151c4cb8233086a0e2427d85f32295073e2d280530056009442c85cd10f6105c3f181d3039e151c11984fb0b9622044a841d38b4a0c7c0d6884909f6151a09dc61700a600ac50a800319ce009409d8bbd0cae5aa489080ed09621e045cd8783167e08ac27a890a8277185c50a8ce721a6009442c87110b9a21ec16f8501082e1f8c3f584ab0a1223fc09d83a5037e0c241938c4716f906fe50b8cf1010e2854001836303022d3c08d8b188303271c89080ed09620e0c54082f282774cbc09694b481d7185c60280eb142a339c61b813b0ad653bc5b89501110620e43f1923d0f0208349b48b9a827700ac50a8ce701d6176c01288590b9a296c43d82df1ffe140452987eb01aa12ac28483df11fe2c4408dca1f139e35b450b8d77031e3b82075c6170ea600946028617142a339c61b800302362ef42b594ef16e2540489088831072157c075411b8c2e287c4e78a1719e228540018ce710b21c4443d82df14b6140456387eb2716271c079c949208202bc1c3878103560b6c374408d80fa014c0128bad10b202345b280f300f216940128bad10b2434c43f8b7b0217105c33740f3804a00ac5d48859011a2d9455b80f30f021e0c4268b8f16660e2c05083a481e700945d1802b156e2ea442c808d16ca285450f8ce7139e434c43d889d1b362dec3f5848f082e26744de83270f021e0c1058b330a5608ac96e852e811b296c03cca2f1ac601e203ec053005600945d391e100fa06fc43d407d804a00ac029808d17a62f5c38887e300fa00ac5e98025156e2a5c5db80f30f0609a459c838b074a028415d40f3805647840128ba7142e28544a48ce700060c24869887f218244845c0841701da12c41c18a8101e60bca046d1e1174e06fc1d6407d97a61e0c15d8b3904564da2029c05300fa1a8c350802502760e9410386171c66285450f8ce71ada02345f08bdf16aa216444a84eb11a6160c3be804b163e50a47d5408d804a01f4029813b074a1a843518207011a3d0c08d8d0f1c6628546738f470eea109c275841710b238cc50b89ef1aee33c430b8a7329862d5c193818b0562042c571411b874a1a8c43c8d0f0fca1fb4247811a811b38cc50a8ce7011a2f845ef8e4716d902367a1808d03021dd4a72413b80a601f401282070276074c0ee8be103d228546738f051e8e2e0c0f6c417025907a608a8b1e83bb01f40298025040e04ec0e981dd082e107c096816483bb343c7a38775145e358c08a8b2083a706040c2c425082a53920c0c18117c22db406f8f46830305ec50a8ce71e8e343a0bdc77515362dba09dc6a3275621e468787e50fda123c94e811b927638cc51088cb0f06538c0bc408d9a1e21e443986a30d421a743f287ed091e2dbc478893b07322a6c50b8a15144230dc465878302f206a40d586dd0119035e5178d631809014e02985a500fa1a64015802501ae2ea45f0811b074a38cc50a8ce702763c147a38b83084a05dc5b6413b975238cc51088cb143e35b45aa8a6f0d461a8434c8879001e2c7a08dc0251752169401580d5035a2e0c5b6839902362a6a06bc0530b4a01f434c802b004a04ec0bd83a5030238cc50a8a1f19ce30dc6b68f05039e0614a778b7101ae3cb20c2c3a51c6628546738f47084a06120e7c17708e603b43044185874a38cc50f8d6d01ae37ca0c0c025175a01e442c8a1519ce21f4abc842502ee2d920bdc5a50056009406a81ad06e2281c5178d6300f2185c602413b80a6169403e86a30d421a64015802510f204ec1d2817b1c66287c5108d6d1196060453b8b59001e2c8a0c0c87910e61f8c35186a10d3a1a643f6848f030211cc084916311c21cbc0834181927623c43888e331442232c50a8c37142e1e0c0bc81a903561b74588808d9bce023418585ea82f701e4510817b1196095a0bdc177012b285461b80d7012904ee015802501aa009401585a5035a018c012802b0b4a06b409d8aef0fc638cc0c0811b0f02458c0bd8b628303009401585a5035a2bbc3c0916316f205ee27683bb075104ee5bd8b65073201e408dca15186e41b406bc0ed08e5014e03e869d00562ef45dc90cd00a61dd49cf40538d3a00945d18bb90056014c06b410b82161ef441f8119090e059a06bc3a51c66287c6b68a171aee33c403b869d14c61e043c187ad1631014e012869d17462ee401580532976035c7828a2f1ac61e0454d8e3303d2570c135838b0141035e34e80d707622c6206bc6a3091e24ec3f6841f0d3a38cc51088cb0f0617840bc40a184560e02029c0250d3a2e8c5dc802b064202847198053142a339c7a38417084a03cc13540a1805614ec25992ce80a71a8435187ed097e) (ReplayFast.packedGroup 6 0x339ca1a8a5b186221f434c8ba30fc616941ba916309da0252008c02b004a04bc0228b3b003613cc0fb816f059e00ac012825f05ca01242ca85930b2e018c1b18021049208fc16b81ab0746034c01380111f3e3b5c5178ef7120a253c3bc812109d21eb2008c6a10d460042013c4270ef2467451787770fa1004606983a30956014447f801102023612010c04516760b3c42c802b004a0024227801b09e607dc12f8049107e091c03e8a2d13de1e542868a0d1466273c51788c302a20ccc0b78063047e008401187790b661d040dc82a3004d00860fb816f0d3210e4431885f00421ac2031c02504be2cec42c802b05ca0fc403f8779145e28d44ad88cb00a70b1c41f82d7047e018c0d58cc5043205e410b861b127901260228b3b003613cc0fb816f089e0b3c01580250012097c17280490bb616940298249017a0d8c11f885905ae03440518f9f145e28b477b8905129e059c3bc80ca81a3034c4a4891b120626944a587790b7a032e24587ac81471a8c3508699074606ac42c830f0196109c8ce8dc712fa28bc28683fb1dee028c32940cb861e0c44275805111fa121c0808167120637aa05ecb3b10b20b1c37f807e80a7011411f804516760b3c42c802b004a0024227801b09e6097c0b781f7009201f451689ef0f2a1434517891d141a070413682e51dee410402985a505ae06ac35680a30ca61a6430c8ed70aaa02f405482750eee01d205ec40301e9028e331864d0c7e16e42dd8073053e032a03ecb3b1e0a3d1c09880a880a72cec42c802500fe28bc516891d13de0c2408e8a0d080609b41f4813701ce08140cc836c8093216417282d7051e139c123831d2d5e25340578a2f145a3bdc4a289ef208244845068795097207040d9401b804a011412f802b0786011422782cf0056009412f801b0b22164c147804900a61abc05481770c32103c33740538492097c41f8b3b10b205bc1f883e100a617345178a33146a253c4e788cb23a608fc4a782e505ae06ac01183f701a1014e16383f104be164c14785910d32097c0f08473120203b461b8e4a80930114012825f0036164c1478753089e0b3c01580091676035402480a907e201f40298a2f146628d4482895b139e232c163883f05ca0b5c11f80630356008c1b2918908b21ba48ab85b5082204844f3824309d21e2203ec591004a097c2c9828f167600ac34c807d145a01fc3f1916309da15ea03ec9ef00562cec34c8591004a097c2c9828f10b211cc1dd80a309da150c8b1850d1d8101262d2816f035a074c18f8aef1092186431e872d010a265c0838cff05d64da43c28298803701f4022816f089e0b3c01580250012097c59d82e5003616940248249023602f451690d30b9a042c05440bd90b205bc12f8cf11aee25248ed904f02ce596c18880a9090202f42f4823f08fe0e8c91d4049808a00ac0128009059e113c03e801b0b4a2cec42c816f04be0b9416b805301aa2bbc5178a2d146228cc51a80a91dee24744f789cf11964104184811d240e21240d681d30e5a151c1bf823f020e0b341c28cff07160bac8c481e50f0a0f1c0d087eb0f2d006e3a98b3b10b205bc012825f00560b94147811f0492046c00d89b3145a21ec86985cd0fc602a420b83270301006e14782e5244a216447b82d719e235dc4f7894923b6059c8208311090e122c36b85e90232002c2e885190ade26644f589290f1213fc1d082fd04e2217410f85b701a6012400d824f0dce3534495411f851e2cec42c816f004a097c01582e500a628bc4a2891d138e448418480ed0962047c6c682eb0f0a0a64709860d10920b447bf411f804a097c16386f5047d01f6022802b09ce169434c816f089e0b3c012825f16760b9403e8249023605dc0ca411b84922cec42c83f1058e0f841858949123625dc51689a51296474c82081c280fb011401584e7059e05bc012825f01aa069c054405390b2296c16390d30b9a07b40544045805600940298bb317ba2f9c02285d5153601f208ac1a902aa298422d8455133a0b4c26f40bf943e35b450b8d7719e21e043d6404580a601145af802b004a2ecc5ee8a1f1ada285c6bb8cf117ce2a0c3c08783017d0116029804517ce2cbc1cc807d96ee0104603404580a62f9c6038045142a30dc0128053176600ac5ee861717ce156c3c0804117422ddc03e85a501aa13345c68c8f0ec603b410684730c7a11a203eca15000629d48ba8bc2808b014c5f38c0700a605840128053176600ac5ee8be7008a0dc403e80d5060e1e0c50f8d6d142e35dc6788a830f0202fe3d68b2880fb014c0158bdd008a20e45e1869b00a62ddc1cc8025176600ac5ee861717ce1e042ad823d1652287c6b68a15186e06ac07b86b4808b014c0b08699143e35b40128053176600ac5ee8be7008a169403e8b5f0f022e8426685fd024e2ca203ec5a516ee0e6434c8a15186e00ac01280d515de2e3464780ed07522742022c02500a62ecc5f38bf50e22285c5bb8de7073200ac5ee861714ea20943c0855b17422f0c53a8a1f1ada28540018bdd150608f459482d1035603dc08f85e7008a012c2588d83017e233a029c07d004a081c02981c481d71dd458f408d8a3229242de405380fa014c50a8ce7011a2f847cf8bde811b0094015805300fa081c50a8ce701be181c0468f4301d6343a079c50112920b6c05786e90356)) (q (ReplayFast.packedGroup 6 0x2cbc5a2851f16520b3442681ab1452287450f8a210cc627944e788cb10da1ba41f68a3d08aa0bf420b841d0c060e24284820d0fce155a047c05b004e006c0088bc301962fbc04783711732030404ac1510fa63504b6f96670f42210c4318094811f016c00d802701962fbc5e1802b002203441d2884d142a000c0478e1b174203545cc40d7ad9a450c21f40d58fa60494041860d18a60acc363832f0b0a15b44168019060a1172068c84f173100fe01f807281972f0c00887d320ea1c8c01a802106e2030629483a5188d016e01380110056016c0438097074a213450a8ce7015e181c34c80bd00c248d205ec5a500221f4c05e884501c21d2424d846f0a66193432940bd8b4a00443e98279010e02bc8b288490e4e147caa084d9026a193c292882d060a3d741298072815f16948b283271e661c9c28f8149015e00bc2a3843526ad02be02a886305c5025e00880870b4a1f4c0158025063e3cd428f8097001a1a642a38607145e358c426838b2b06089c1c2400d8b4a3cd428f91650fa617f42fb8273001a13bc116875106a2080422e886c812f100c1718dc2810f16941ba839d01c218f40848d2c80b7009c1b1801b002200ac012805b012e0e944268a1519ce01e44268a1719e2021c50a800319ce216405e80df05be3e7c43d8501177603645ab87eb188e16bc05783870a120c3c069845e817b1a649cf808305ee1a740bf4097804e004400d805b00ee21640158079145e358c741884d071649dc30680970b262c6204bc38b1dee054448e865b2b061f4cb3387a1012b1a343474079838e05b203bc01b00221f4c012884f1b86198c326863f00e6560c100884d24860f7450b8a15018e105c6788ce70e26057202dc8590fa600ac01290750e4600840ed83a5109a285c50a8d7719ce00d402d887b21a602ec3f1844080b701dc71a94ba806b417c3918f330c1a08c48c281c91c261dac04b8f6300b5009e00d80110056009c5418bdd16ee0e6454d8079006a2d7c04a80bd06e205f45c640bd97de2ddc54d8a171aee02d45cc4005800a03fa05ac0550b4a1f4c15381250a8e0acc051886d1cfa193431f88450a65028e1f6886315fe098484a409597de2ddc5ee8a9b142a30dc1cc830b0432000c54187d31786169c0878055012a43042d78e1b097203745d0878b036a105c30680a310921c9c0a4849107ca2624431802e814721147cb80b2812b2fbc047c6991732020e3e982a7024a183201ac07900562f745bb8a9b142a30dc50b8cf1073200443e98025006a1694047803706e2020a047c5a516ee1f4c2a38089171a2bec6488c8f03fe1e84181820d01da099402784fd09e217e2044c3210806370c3238e7c810700ac5ee8b771536285461b8a17128e00443e98037171a2bec1ca83131a8207fc09282790e4e048c05a90fb079900de00887d30642100c6e182a70c9a18fc0398201069500d65bb8bc3006e043c24083211b8649ac331864d0c7e00d43898073018e177a03cc02b17ba2ddc54d8a171aee33c41cc80110fa6009483a872320be076c240807916be2bfc1f6886d0cc6193431f85490b7214cc5e1859103a2289c6fd40798d0e011401bca75178616e401b810e804f00ac013804910b201e41d2884d142a339c79586a30d4203a4008801b00a2176c3e9807d16de1f9450382850efa2cb203ec84d1442232c50a8c3719ce285c6bb8cf110b210946f38e4710fa2d5c3f6830b241622c48e985eb103a06dc1c84079804e21646028a1519ce3cac602802b004e01243508011003601442ed88590fa61cdc50b89ef00f22dbc3f2919d140e105c1ec80830642370c15889fb04da193431f879700e60a7c3df40799442232c50a8c37142e1a8c3508859084a0e647238de710fa13540478a730fda24ec03c883f0c3617ac10781ab02f101e63f68a7310b2285c6f383991442232c50f89cf19e21a8c3508825129215bc18995811b86198c326863f131616e424280730906045414f8ae280a3012442c805101ae3caa028c26b273e2a6c6748e4680932dac5ea839919c2391a013c859003600443e9802b20ea1c8c82f81db0902009c02483a5109a285c50a8ce7186e000c02885a506ea12f40e589b100c61a6431e854718563ffc4cb9049056654ea031d07503961c8c3e986530a86193431f80c10a660d0a028cd7719e20e9442c850100a2296c43d82df158e2d1c3f589c72316206c1c340518a0235dc34e86a104d601dc2128de706160e442f5887c8093009c3e9905f09021a1c022802b1bf2213450a8c3719ce285c42c80491ffe2b1c1548dc2809333c404388590d3a09ac59a8425041e023c30d85b91292198c6e18874804f1f4c82f848110b200ac0128b6b084a0e644268a17142a339c61b83ad10fa35643f6802716a60a0c1c9876e804f1a1c0138a97008b07341ba402799e216e44a486630626370c5c0401b803600945d9802b174e00440138f75175601141d28169109a285467394351f3e5abc20b86991746169479991650e4e147c82c8141005d011642c8ba7008a01e443d4045974e1a6434e8ba30b4a3cd428f85f704e6003415b4027804a2ecc0158ba720ea1c8c0ed8021074a2d344268a17142a35dc0018e3516f60c9c79983750b2218345d18e130d3a3c3a010c1f90111006e0128bb310b200ac5d3801116ca10941cc884d142a) (ReplayFast.packedGroup 6 0x1d543e18699112a007c3f184d309da1a8435184df127625242c881b123265654331864d00e60a7c0108b6d14a605ec51088cb0ef22cb40fd8c03053e08f40fd81791616123432f40218d461a8444a84df12761a741cc8a9b0efa285451082ff186e232c22c81ab01b5007e189841480232f7c5b78b8502f60e641898289119900363e182e70806370c606864d0c7e5632004c0010f8600ac3fa872b08863a6c26987b10a3613b48c995950c9a1924325810309960a2c15c8287088a0d7c00994a5003e066a000c02b004a04bc0008b3b00560094004825f05ca004401080350152107c006803788c20922006cb3b0152107c167885904be0b9416b8095006e07dc2798717233a28bc5168a33146a27bc4e788cb0f2e09ec13a800d240e00fc30783b30cca1aca01fc00d1dee00dc0fb841f04be0b9448e831b078e005432e85a522ca19f411640158cca0052006c699001a139a01bc3ab20e900d60108001059e2cec42c802b004a002412f82e505ae004439b8037049200d40fb84f3015e1c5c14784e7048e5abc2c98a2f145a0f8c4a68ef7128a27bc2f18795097232ac08c8d21133219942884035810e00d201bc02100020b3c01580250012097c59d82e500221f4c39b84031b86198c326863f00e608fc1268201048a490c1ee82ad03ee13cc05780c7081e1c5c6e3828f09ce015c2a98cab0ae1008600082cf1676216400887d30e6e00ac1f882c7004228bc516894f12b6251c01b80a9023a00fc12483e100c20fbc85d8e7f06760cf409180ed03b6031c067403f80020b3c59d8859004a097c0108a2f006e047486280a900220b1c51a88cb128a256c77b8a2d07e200ac17282d70fa60ccc01f82eb1bf20ffc1078c8f20be0114240828f09ce0f54565859301f2023201fc2cf10b208f43438d4103ee13cc3868053129100de0088001058e2cec0108a2f12b6253c1f8802504be00ac01b82491c3e00fc175821503ee41d40ed8208807f0c2c02a82cf10b21f4c39b8125010602d430682b303aa028c7d74037802200040108a33139e009412f802b05ca1f4c1908dc30cc608fc2148ee106521a64041402180020b1c1678b3b10b200ac172801100fe30c452d84f3051e1a6402d4001805600940978011005600045fa8021006e0dc45c3945b007e195c43f80970d3202f4030403f970e0dc451781131ac62d644268095075e2cfa01bc021002200dc04380ae806f0f14010802b00022f5c0128bad17ea29dc00887d3177a00d434e8be9006e0e945ac884d0b5e489450b8a15143e288425d84b9096a35dc6738003139e232c5cd96c301ae035428484eb167e24bc08c8adb0502084419c40379b86198c5148b22804300ac0008bd7004a2eb45fa94ef16e215ac54d8a17142a28846738c370006232c00d802106e22e1c5038d590a020c4c16e80db09be0a943be81ab004f24ec0bc4021800200ac5fa8025175a2f5ca778b710ad62a6c50a8ce7186e000c00d8bbd142e35dc008802117d2009c5ac80b50a05009e000802b17ea00945d68bd729de2dc42b58a9b142a339c61b800300362ef42d280110fa600dc044854680432dc43e98375042602cc5ac80b50685006e2c9869d1b3603ec44185af1072368c16e835d05490006008802b004e20d43868717007e000400d85a5010e3cd45f78b8516ae0184a618113017a1a642e6401b800200fc01387170e1a20d400d8011005600845f78b85298601e451781131ac62d5c176884c804320ec38687d3005641d482f802103b612041d2884d142e28546788d7719ce16e4331886d07da47a45af8b530d7a56fa000c03f004e1c341d3803f004e1c5c008803517de009c38b8011007e00d4539802b17aa2eec1b1871d0e3e20f441a801b273e01dc1d28b57109a46b49128a17142a35dc6738569113a0b7c0008339070e0fe476f40358fa600d483a403f804e1c5c41e883b106a006c008802b00a200fc1ca804917ba2ddc5f783991536016c50b8a150c7a30dc4cb84ce809300fc02880270e2e20d400d801100920e944268a17142a251c6738a071ffe1e4c34c805b16ae3fec1f78b8480b716943e9905f06ea12f44d8806280930e542ed871f0e2e20f438688350fa600ac6a08df9109a285c50a8cf1128e339c61b8a071ab21fb43c9804500922dbc5398ffb170a140404f80b7252500fe01387171076006c00887d3007e0e944268a1719e235dc02d8bef011e2d7a02dc02b00221f4c00d8027107600fc1d2884d1442232c50a8c3719ce285c6bb8cf101d2014438f8717107a20d402d80491e562dbc5ab94e50a021a8491988b123a60ce202dc375011e02cc1ef824b22c501460138717106a006c00887d3005601445418bdd16ee2fbc5e18399153641d482f8a1703b612046bb85490cc6199443683ed23d202b49bf8b5e80a3009c00d80110fa600ac028905f0902016c6028395107a20ec41a87d30056285c50a8cf1128e339c2dc8a071ffe198c3c994bb10da0fb41e5405b907620d43e9802b007e0e944268a17142a33c46bb8ce700b6023e41d87d320ea417c0ed848123d2450c2dc405b96a61af452d8b46807f0c842018dc31812198c326863f007e262a013c01b0022009c02d808f010e02bc5c6819f00b60044013808f010e02bc5c68bef0b4a00ac5ee8a8300361f4c012831f001a025479a86990a8e))) (q (q (ReplayFast.packedGroup 6 0x3b541ca80010f1a00945c68b610376295c5bd8b8116922a6c50b8a15143e28846788d7719ce30dc00189cf1196474c271923d06ce006c1068009170a1df410c82170016296c441951d106e1fbc26e8015067201d44aa400b9536288446586a10d461d7402440098fea4daa002c0010056009400282e51676097c00480210152107c01b80050002002401080a906c605bc59d87c30056009418f805303ee1c3c006838b0062008c037852b0c7e146c00585a50362006442485471d46504c82c400b883e142c51989cf145e07dc42d825f05ca0b5c9cc828f07fa164c3008a3f129a0c6c18c84b90016268c2bf89550dd206ac0164031863e139c02185a5232656544248ff50c9a1cc4039964b12e10036002816f0002002459d80210152107c01582e50f8600342858a351196008c31f814d10d900b62858a2f128a07dc42d825f05ca0b5c9cc828f07fa164c30085e506360c6407e4023800a2cec0008009004202a4015841f0a1628cc4e7802504be1f0caca8663004608fa006c05303ee1f0c02191932b2a1934039964b0d610026002816f004a097c59d80010f861e341f882c7001209241f0830b001a0044054885b07de142c0c38a2f145a28d4136894f128e232c1958aff09c6474c4d38de71965004600087c3006200043e182e725ba2bac3068011005a356c1498489278500b696e83e7051a0faa006c005058e0024124830b07c20fc40b7802504be2cec01582e505ae000434c84e70d421a8c02185a5001a07dc38780110152216c1b783ef007e259c4bc8a2f0796114c78282d9054222342c540118f860b9c96e801f0a860a342918b66801b00043e1802b0fea1cac0168bf90f621ebc0548fdf00c22994268882d060a0a5a004c005058e0fc40b78b3b00021f0c0158009001a07dc054870f10b600441c58df9007218fc28d886d07da010c43f826f145a164418b40438d32139c2d281b080731f0c8c995950c9a01cc18281fb04c603ba008c025005604bc0028b3b00020034054885b02de00240fb870f023a0b1c1f8802504be00ac17282d70f1a004443f826f145e28b45198a350b2a165c4ad8947139e232c3b1906d0432481c10b8561121e24c401c912d079209fa008c0051676000400680a910b605bc00481f70e1e047419982c707e2009412f802b05ca0b5c3e1878d0d32139c35086a30b4a06c4aca86630c9a01cc14f803f12ce25e44e68a2f002210b442d870f09be1424478890d125e0ecc246963f0b2e1d74094834f07a625648d78d7119e21d042fd95cd135100fe4ad891d0eba1d8a002c0010086000400280210056009401f841f28c201141d2803502c90116010841f00a6059201fc001000a00843c6803f00a2185c02a80450aee285c50a8d77128e339c148885b085a06f4497814f1ebd011602a803f00a200040028045076203aa022c7530c2e00843e1884d142a339c148885b21a63c146cd86990fc60114269864d0c7e01cc3ba8bb90b4a3fd408384d929924b0a02ac03f00a2185c0008005004200ac0128055074a213450b8a151aee251c673803516ae2e141f7885b0272434a01ac0210f861fd401a84d301c2316c2d2860d297602ec2588e5880ab00fc0288617000200140108053170a4a7442d878d109a28545108ce711963c146ac842f054a0b54a71845880a71f0c3fa872b06ee1ebc322864100890146002802b17a600ac0008021170200d44ee4045ab2a01bc0d8884300e100fe0008005004200ac0128ba916f63f7401ac7c30fea1cac4dc87af00c2146c1bb86412b2900863e182e7004200c631f851b05e21d0c30640218b420c9c96e8aeb07ca0fa43068437051a004c03985210c9a055a00fc1b104a21942002c00100560094002950327322fe42cd802b00020094002950327322fe421d400580020014021401183520fcc22a400580021e340158025003e00d4002839508760e9415a80211daa213450a8c3719ce285c4a38d7701d2281c2808d5900221fc42848291125e1d540a78949168e1d741b24005806a0614015803f110e20e441b80010f860b9c01a801f074a1e340228005082a00043e182e7109a28844658a15000630dc673878d0036318c1b3821901da012444187e309a600c4059860d018a031c4c58663005e0bc496e8d6107c9012635086a30956020447f894302f206ac36e9179131500164268a21119628540018c3719ce285c6bb8cf101d22f7c5b78b572082006c1b283670316474c1e78bbb11f624944ff87830b4a02fc0248883086201ec002821c80931a64351865122f23372022c035004a081a01fc001006a007c1d2884d142a339c0c287c310fa21fc3f1869909a600c4017864d0c7e01cc26592dd051a122201ac0250056007c1d2884d1442232c50a8003186e339c50b894700021f0c3c687530fea1cac3d8826d005a00d41ca803f0f1a478442d8b611706006c3c08b7d17f22de201fced5074a281c01f85010eda0b7416a8b612b922d1a01fcb811a262d4a01acb65169a10941858b7b10b60272016c0010f861fd439587af0a36134c173802d0062132c05992dd07ca356c326802e803f00040068009003e008642d80b8803f00ac0048001001a009421d8395056a1e340088021142e2854673801f1ffd00863ba80a0803f00ac01280090002003421d8395056a1e340088291140e) (ReplayFast.packedGroup 6 0x1c418590d1001e17aa01dc057001a002c56b87230a66057c03480b1047a009401c8055026e18842b38651109a018c34c8a1519ce01ea00ec13d012200741a94021800e014a00cc72302b60ef200ac4ad14721602005c0370016037a008c0350b4a16840228010801700dc02b80590032008411e812f109a285c50e8a15143e33c46bb89ef13ca339c0018d6d139e008c03b802500b6031c06080c30a12020425f84ab12ca24a44c888ff002a176c005806f014a1c5c03e8f9f01a635ac3bd888908ce16e40c7805c8017213450b8a1519ce000c50f89cf01820054033823d001a00d41c7800a802b031c6788053014e02dc03280792242386c03a80150eb6035a005c84d142a339c060802500ee30dc2ed80110172018c035830b06ca002c7254011864e1684008801300fe10dc1f24021847a00e40124019806e0084624802100c2003491a803b156e213450a8ce701ba019c00c814322e602a201dc021007600840309235001a00f44268625161a1df4590403d8b3a019c50a8ce70032016c0378e4700c60c9c2ce8f331d261c9c28f805f08c9006601e87e300ea01c434c8417006a00640a540df80b602663be80508043009402b8099156e213450a8ce7047a003405380dd019e00e4193802081bb016c0538f9f00dd026600680670132036e06c805a8133128c315917f01321a540ef911100e6162412e96ba81b31dec02a40218f8211340928142801b003401b4007800e008206bc00701e503560038152800300042cf40d3800e0562055c007015503460038112819f000400381d68197001c91940c7800e36ca061c0070a0103060038894817f001c44e40bd80021be205dc00108a102e600086fa816f0004a1e40b5800e0e32059c007140d02be0038282815b0004b1e40a9800e4a12053c0012741029600093e8814700041e040a1800251a204fc0011a750276000945c812f001c3b640658002019204ac007188d023e0008a70811b001c38c408b800e10ca044c0071299021e0038d588107001c48d407f80023fa203dc00714b501e60038c3080ef000453f4075800e21ea038c00710f901be0008bf280d7001c43f406780020aaa031c00116e901760008b2680b700045f6405980022f6a02bc00117f501560008b9e80a700045e0405180022d0a024c00117150036000800d17c901162a385210a8500360009497019a00045fd8001001a2f92021c11702ad00c630e8069006100360008029004a003402181e7000e00045ed84dd007e2f049d085731ba6075c50a8a1f1372339c4e78bf30a0221ec3f5848f133a08da021c001004a00a411e8039001a079c000803f164e2f04309884d142a30dc02289b90085011600086fb2891010e31a858d157e01a430e818d132e13440a4829c807300040038a7f1716517418683ef02263c148698d590156572401c845505aa223449d82ff00b201748e9912b02e1010639587f50f621634086882d045e3d0201fc9811432133466b80a70cb2151a01cc0070d950036000829b00022f9401683a500022ec40008be5001a04bc000800d109a287c6b68a171aee33c401284dd14fe2f6c014823d0f5a2c9a01bc00105350036000800d053500d609b8fc905cd0036006802a80630624381400d801a0004a4b402980021592006c0cd00020a6c006802380022ec2006c00117ca0034011800117f2079a011c00117ca00a4018800d07c2001c0008b752a322c9c18580230b2218cc61281e6805300340148183169500c6006800105862f94016c00103cd00a63c08b54801b000414d800d005200041df8bc116ea2c9c07b86fb1dd63012006c029005a0f841df8b0f169e00345a380f71d6a21342588a15186e0f7c033820d1c6d00b6000802517620f84000800716ea2f94a8c8b27287a0c2c011402980021b6414d802d137208e4016802513720efc1d2884d142e35dc678800100522f92016c001004a00c40168bb08063010480e402d8002001c1df83a5109a285c0158a1f1ada291c51088cb142a000c6bb8cf117825464593943d2c7a34ec2b4894901a6476c91d848d025601ac21383d4805700045f2402980020efc59394591a76034c014402580022d72003c001000d008e30f80d30e79008634e85af248a12c450a88c70ed1007e17a87e320cd006e17a8156802316942a380108033148c2a140118a1e194409e8012801b2d342c98b4e800303340004005863e0ed40454001800200ac0128005001a0084052801900c2004405440198032006c01087250f860494a8e90e50e92183449196c703fa125c29985210c9a04d4436801f120e03c43634011804a0004002800d0042029401583a50032006c55b884d1442232c50f89cf142a000c6738a171aee33c43e18b8d16f62e045a494bb16fa00d406b8b852d86004200dc5a50899006601087250f86038429196c721c900465bd818b170a295c9d78b7d017600542d384b90a1213ac08c90e5079e076c923400d8002001439287c30056009400880a5001a09241f08b3b058e02a41f781e3024a547487287490c1a248c0ed81fd092e14cc71381351296007c67380c2801b009400087c3000a0044052802b001a018487281250c1a07f4a8e87250e92125c4918533026a007c34c839500322ddc376819318fe301200cc3a510b62b7c51781131ac60882006c02b074a)) (q (ReplayFast.packedGroup 6 0x6400f823d00ae01741d880bd0176000402c8bf9109a01bc50a8a2119ce232c26a8039004d001e066800d000a017402d80570efa1dec0288055000e00ec018802300de029405c8e571d0500463f1820d1ca900263918013003618340048231005e384c65480330ed600447b183e480170014009800715ae0084194801d00e6005c00a4007800e002c1bc8695002e009201cc4270071007e20b801f017100ce09e92bf08d24f342638148801700cc005403b916e002a018c5c9001500be2f8800a805b09540054025a82e002a00fd32f0015007693c800a80373b44005401781c6002a00ac35b0015004e190800a80231004005400983f2002a003c1ff0015001600283b100b9001606680150026001c02a80570092001403180a10626002401180171abd00260058015001200843918ad700d201cc071815f0bae127401880e50645001600580150026001c02a80050021001e00980150162008c02b804900ee1d4c00380630626006c0c18053077e491407d8095119a285c50a86a519ce30dc01780cb20da02d438f88b28037012400a80570026001c0318313013a02c4097884d002f035450a40078162008c0108723124601cc0128241002e014c9228007142a0164673801d003e3c1200bc4cd0b4a18f42d14013805600b402b802b009200543a980130046005c0c18053016e491450a8ce7186e00ec0318313005e1c4404140178016004c02b8049002a04bc4268a1519ce30dc78290d30fc61a6405393690b4a08340d6808e8027012400a80170036003c009401780ae00ec0318017027e029c46640178016260401f80168077006401440398fda01c201ac259001500c600584ed026a03143ac8559035e286c0cb8fe680130084256837d001100be189842b0196022c04b402580161c8c012860d046207e49b5879f0af900961bb800a8043002c3918c1c8027002c2c68635157e13b4034861d0d06004c2e7837b03ea0ca4018849f069649d431d82c113c5003e005858d0c6a2afc27680690c3a00c42e98683002618ec308800f06f608944cb81d9060a0af4170401d872e18ec1aa401b803218d402683730c6a163430e8031002618ec3774019801608ac1da8380802f0ca42d64015819a002c02b8049001a00540118017014622dc05280b3145e358c741805c802f015c02d8099001622dc00c80a5002d005600580570092016c006801b00c6028c45b80a500ba02cc517877b12b60154a66801500a5006e005805b1026026200cc00b0bfe0c7c0ff83b52dbe599c2d5812f02d649fc42183bf08264a3c20c86370d7213e40424017a58e213200ac00b0b860dac1cd4013801618d4210400f801607ec0f8867f028d003602d87750055002e00583a502e9002e0668037001a003c391800b00320074009863b027a005400b818d0a8618740234015801a007405883bf109a285c67880150cc602b200ac13d0c761c8c0c685590c1a11ec49187590f8204440204013803a265c00d8017002a18743188397004a1a5401d80450025005e30680691c02005a00ac01b009e265c00e87230042004c8ae82cb005e005401e86510ca604dc2a8402f84524b12010c7230b0e18e401a865115ae04dc47580728037265c391858d004200e400d40219b5a010a00dc58d132e1c8c00d804d0a0a248c00a88eb00e604dc0ab80210ca1006e0588997005e004c0c891cf0f821a543ea801a805f4afc31c809b044a00ba023c631274d005e0f58016808b0c0441586fd1059010e377860c807b010c39186950bba0b8201dc01d0e46024c2c38639002e00d401cc8eb072d005e391860d002e08c454f40358e4619443298137274d00964cb801d03d600940098229032211a434a919f0c62055a012c5870c7200940d18396804b07cc32881370d29008631c8526803b1c8c31985a51b4200740ad8021027a06341a986310fea1f0426540218e46108c177401d803a1c8c6d085a50c66060c5328013027a06342a18631072e501c34a8f02803b169430e8629201a173a00cc057004a003c3a9801900ee014c024809d00720fbc06890d31e0a02fc18680870156572422a82fb011a025c02e8613109a285c6bb80b51c4e032408240198016003c0c180390f0e0152008c78700a1003e01b8057004a003c00c801100b601dc0118053016e0efc037924501121c5c50e8a15015e02544f28ce7061e0c4406080bf0c4602043be8d6b12520512008c05b00320044007802300de0364005800d003a4c1402e401d8c5e28546738e47033a018a00cc05b001600343e0801100da1c941a2801302e60064007802300a602dc1df92450112285c50a8a1f19e2339c6b680c10956137c4df88cf01b2002c05184dd077e008c36c823d00960174056809f034a14dc3344019806a1c9431985a50ca2189c31885330145004602b8037004a00e411e80a2801f00dc005800d0266036a005c03700b2015c0058019025e213450a8ce7001e003439180230042018402480670e4636842d2801103a202e430580710fc6011a008c5a50e4600441ce863d00390066007800d001601a403087230092006479980a7019d003e02b803b001a002c39180230042002c01d8025047a00e4097884d142a339c061802300ee28844658a1f1ada30dc00687230bb636842d28a650026151c09e81770ca202e40318663010e) (ReplayFast.packedGroup 2 0x1b80cd000e000401a805700ba0ec4002801306ea014c00480630172002c07b80b700062132004c007000a058c00440018002001c014802b0f02015400c8063003e015c02e800f0306008c0168053016e3a0c07b8003942a339c61b800300e2004471b4001800e00a4015878100aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h45 h52 h58 h59 h62 h64 h76 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2839 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z889,Z3823,Z889,Z889⟩,Z1513,Z2224⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3235 u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1028 u5 5),(R Z3936 u62 62),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1693,Z2367⟩,⟨⟨Z500,Z3432,Z500,Z500⟩,⟨(R u120 Z1193 120),Z4009,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1846 u116 116),Z2482⟩,⟨⟨(R u7 Z701 7),Z3623,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1370 u123 123),Z4082,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z2035 u56 56),(R u52 Z2661 52)⟩⟩,⟨⟨⟨Z35,(R u120 Z2895 120),Z35,Z35⟩,⟨Z925,Z3864,Z925,Z925⟩,(R u32 Z1539 32),Z2240⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z3298 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z3955,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1731,Z2390⟩,⟨⟨Z553,Z3488,Z553,Z553⟩,⟨(R u121 Z1249 121),(R Z4026 u76 76),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1892,Z2511⟩,⟨⟨Z746,Z3691,Z746,Z746⟩,⟨(R u32 Z1386 32),Z4112,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u121 Z2098 121),Z2732⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z955 52),Z3900,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1579,(R Z2272 u76 76)⟩,⟨⟨(R u65 Z411 65),Z3328,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z3973,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1771,Z2420⟩,⟨⟨(R Z627 u69 69),Z3548,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4045,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1940 70),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z809 1),Z3749,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R (R Z1426 u76 76) u96 96),(R Z4130 u62 62),(R (R Z1426 u76 76) u96 96),(R (R Z1426 u76 76) u96 96)⟩,(R Z2143 u58 58),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3199,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z3918,Z998,Z998⟩,(R u1 Z1647 1),(R Z2328 u125 125)⟩,⟨⟨Z457,Z3378,Z457,Z457⟩,⟨Z1132,Z3991,Z1132,Z1132⟩,(R u52 Z1802 52),Z2448⟩,⟨⟨(R u70 Z667 70),Z3579,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1321 u122 122),Z4063,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1978 7),Z2632⟩,⟨⟨Z854,Z3786,Z854,Z854⟩,⟨Z1471,Z4148,Z1471,Z1471⟩,Z2188,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2844,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z3835,Z896,Z896⟩,Z1525,Z2228⟩,⟨⟨(R u71 Z308 71),Z3247,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z3941,Z1035,Z1035⟩,Z1704,Z2372⟩,⟨⟨Z519,Z3439,Z519,Z519⟩,⟨Z1216,Z4013,Z1216,Z1216⟩,(R Z1850 u116 116),Z2486⟩,⟨⟨(R u71 Z714 71),Z3641,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1374 u123 123),Z4087,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u120 Z2049 120),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 (R Z2906 u116 116) 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z3880,Z931,Z931⟩,(R u32 Z1544 32),Z2250⟩,⟨⟨(R u1 Z370 1),(R u120 Z3307 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3959,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1742,(R Z2404 u45 45)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3505,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u121 Z1257 121),(R Z4031 u76 76),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1902 u69 69),(R u121 Z2523 121)⟩,⟨⟨(R u32 Z755 32),Z3710,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1390,Z4116,Z1390,Z1390⟩,(R u121 Z2106 121),Z2739⟩⟩,⟨⟨⟨Z163,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z163,Z163⟩,⟨(R u52 Z964 52),(R Z3904 u76 76),(R u52 Z964 52),(R u52 Z964 52)⟩,(R Z1584 u96 96),Z2304⟩,⟨⟨Z424,Z3337,Z424,Z424⟩,⟨(R u70 Z1103 70),Z3977,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,Z2425⟩,⟨⟨(R u6 Z635 6),Z3559,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1298,Z4049,Z1298,Z1298⟩,(R u70 Z1947 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3758,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1449,(R Z4134 u45 45),Z1449,Z1449⟩,Z2156,Z2784⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3206 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1002 u116 116),(R Z3922 u45 45),(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1656 1),(R (R Z2353 u45 45) u62 62)⟩,⟨⟨(R Z471 u76 76),Z3385,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u71 Z1146 71),Z3995,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u52 Z1818 52),(R Z2460 u64 64)⟩,⟨⟨(R u70 Z674 70),Z3594,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1346 u59 59),(R Z4068 u45 45),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1994 71),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z863,Z3799,Z863,Z863⟩,⟨(R Z1479 u125 125),Z4153,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2195 u59 59),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2849,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z3841,Z902,Z902⟩,(R Z1530 u96 96),Z2232⟩,⟨⟨(R u71 Z312 71),(R (R Z3260 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z3945,Z1043,Z1043⟩,Z1716,Z2378⟩,⟨⟨(R Z525 u76 76),Z3446,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R u57 Z1226 57),(R Z4017 u76 76),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1874 u5 5) u45 45),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z726 71),Z3651,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1378,Z4103,Z1378,Z1378⟩,Z2064,Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 (R Z2910 u116 116) 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z3884,Z939,Z939⟩,Z1552,Z2255⟩,⟨⟨(R u1 Z383 1),Z3319,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z3963,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,Z2411⟩,⟨⟨Z610,Z3521,Z610,Z610⟩,⟨Z1263,Z4036,Z1263,Z1263⟩,(R u6 Z1918 6),(R u121 Z2531 121)⟩,⟨⟨(R (R Z790 u76 76) u96 96),Z3716,(R (R Z790 u76 76) u96 96),(R (R Z790 u76 76) u96 96)⟩,⟨(R u32 Z1394 32),(R Z4121 u62 62),(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2117,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z3908,Z978,Z978⟩,(R u32 Z1608 32),Z2311⟩,⟨⟨Z434,Z3352,Z434,Z434⟩,⟨(R u7 Z1116 7),Z3981,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,Z2431⟩,⟨⟨(R u6 Z647 6),Z3568,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1306,(R Z4054 u45 45),Z1306,Z1306⟩,Z1952,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z832 65),Z3763,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1453,(R Z4139 u45 45),Z1453,Z1453⟩,Z2165,Z2788⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3211,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1008,Z3926,Z1008,Z1008⟩,(R u65 Z1675 65),Z2358⟩,⟨⟨Z478,Z3412,Z478,Z478⟩,⟨(R u71 Z1153 71),Z3999,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,Z2466⟩,⟨⟨Z682,Z3602,Z682,Z682⟩,⟨Z1350,Z4072,Z1350,Z1350⟩,(R u71 Z2002 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z873,Z3805,Z873,Z873⟩,⟨(R u32 Z1483 32),Z4159,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2209,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2888 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3860,Z916,Z916⟩,(R u32 Z1535 32),Z2236⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z3292 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z3949,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2382⟩,⟨⟨Z548,Z3472,Z548,Z548⟩,⟨(R u57 Z1234 57),(R Z4022 u76 76),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1884,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z732 71),Z3665,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u32 Z1382 32),Z4107,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u57 Z2078 57),Z2725⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2925 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,Z3896,Z949,Z949⟩,Z1573,Z2263⟩,⟨⟨(R u65 Z403 65),Z3323,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),Z3967,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2415⟩,⟨⟨Z618,Z3536,Z618,Z618⟩,⟨Z1286,Z4040,Z1286,Z1286⟩,(R u6 Z1924 6),(R u52 Z2553 52)⟩,⟨⟨(R u1 Z798 1),Z3722,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1410,Z4125,Z1410,Z1410⟩,(R Z2138 u58 58),Z2753⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3116 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z985,Z3912,Z985,Z985⟩,(R (R u32 Z1612 32) u64 64),(R Z2323 u125 125)⟩,⟨⟨Z443,Z3372,Z443,Z443⟩,⟨(R u7 Z1126 7),Z3985,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1795,Z2435⟩,⟨⟨(R u6 Z653 6),Z3574,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1317 u122 122),Z4058,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1967 7),(R u52 Z2604 52)⟩,⟨⟨Z840,Z3776,Z840,Z840⟩,⟨Z1457,Z4144,Z1457,Z1457⟩,(R Z2169 u122 122),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3231,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z3930,Z1019,Z1019⟩,(R u65 Z1682 65),Z2362⟩,⟨⟨Z490,Z3422,Z490,Z490⟩,⟨Z1163,Z4003,Z1163,Z1163⟩,Z1836,Z2472⟩,⟨⟨(R u7 Z694 7),Z3616,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1359,Z4078,Z1359,Z1359⟩,Z2011,(R u52 Z2651 52)⟩,⟨⟨Z880,Z3811,Z880,Z880⟩,⟨(R u32 Z1492 32),Z4166,(R u32 Z1492 32),(R u32 Z1492 32)⟩,(R Z2220 u123 123),(R u120 Z2835 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2840 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z892,Z3824,Z892,Z892⟩,Z1514,Z2225⟩,⟨⟨(R u71 Z301 71),(R (R Z3236 u59 59) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1031,Z3937,Z1031,Z1031⟩,Z1695,Z2368⟩,⟨⟨Z512,Z3433,Z512,Z512⟩,⟨(R u120 Z1196 120),Z4010,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1847,Z2483⟩,⟨⟨(R u7 Z703 7),Z3632,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1371 u123 123),Z4083,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u120 Z2040 120),(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2899 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z3866,Z926,Z926⟩,(R u32 Z1540 32),Z2241⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u120 Z3301 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3956,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1733,Z2392⟩,⟨⟨Z580,Z3498,Z580,Z580⟩,⟨(R u121 Z1251 121),(R Z4027 u76 76),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1895,(R u121 Z2516 121)⟩,⟨⟨(R u32 Z749 32),Z3696,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨(R u32 Z1387 32),Z4113,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u121 Z2100 121),Z2733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,Z3901,Z957,Z957⟩,(R Z1581 u96 96),(R Z2274 u76 76)⟩,⟨⟨(R u65 Z412 65),Z3331,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1099 70),Z3974,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1772,Z2421⟩,⟨⟨(R Z628 u69 69),Z3550,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),(R Z4046 u62 62),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1941 70),Z2573⟩,⟨⟨(R u1 Z811 1),Z3754,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R Z1427 u76 76) u96 96),Z4131,(R (R Z1427 u76 76) u96 96),(R (R Z1427 u76 76) u96 96)⟩,Z2147,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3200,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z999 u116 116),Z3919,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1650 1),Z2329⟩,⟨⟨Z466,Z3380,Z466,Z466⟩,⟨(R u71 Z1139 71),Z3992,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,(R Z2456 u64 64)⟩,⟨⟨(R u70 Z668 70),Z3589,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1322,Z4065,Z1322,Z1322⟩,(R u71 Z1988 71),Z2633⟩,⟨⟨Z856,Z3787,Z856,Z856⟩,⟨(R Z1476 u125 125),Z4150,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2191 u59 59),Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2845,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z3837,Z897,Z897⟩,Z1526,Z2229⟩,⟨⟨(R u71 Z309 71),Z3257,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z3942,Z1037,Z1037⟩,Z1707,Z2374⟩,⟨⟨(R Z521 u76 76),Z3441,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u57 Z1220 57),Z4014,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1851 u116 116),Z2487⟩,⟨⟨(R u71 Z720 71),Z3642,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1375,(R Z4088 u62 62),Z1375,Z1375⟩,(R u120 Z2051 120),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 (R Z2907 u116 116) 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z3881,Z933,Z933⟩,Z1547,Z2251⟩,⟨⟨(R u1 Z373 1),(R Z3313 u96 96),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3960,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1743,(R Z2408 u45 45)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3508,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨(R u121 Z1258 121),Z4032,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1905,(R u121 Z2525 121)⟩,⟨⟨(R u32 Z758 32),Z3712,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1391,Z4117,Z1391,Z1391⟩,(R u121 Z2107 121),Z2742⟩⟩,⟨⟨⟨Z164,Z3052,Z164,Z164⟩,⟨(R u52 Z967 52),Z3905,(R u52 Z967 52),(R u52 Z967 52)⟩,(R Z1585 u96 96),Z2306⟩,⟨⟨Z425,Z3339,Z425,Z425⟩,⟨Z1105,Z3978,Z1105,Z1105⟩,Z1778,Z2427⟩,⟨⟨(R u6 Z638 6),Z3563,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1300,Z4051,Z1300,Z1300⟩,(R u70 Z1949 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z826 65),Z3759,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1450,(R Z4135 u45 45),Z1450,Z1450⟩,Z2158,Z2785⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3207 u122 122) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1003 u116 116),Z3923,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1661,(R (R Z2354 u45 45) u62 62)⟩,⟨⟨(R Z473 u76 76),Z3386,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u71 Z1148 71),Z3996,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1821,(R Z2461 u64 64)⟩,⟨⟨(R u70 Z676 70),Z3595,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1347 u59 59),Z4069,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1997 71),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z866,Z3800,Z866,Z866⟩,⟨(R Z1480 u125 125),Z4155,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2198,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z3854,Z903,Z903⟩,(R Z1531 u96 96),Z2233⟩,⟨⟨(R u71 Z313 71),(R Z3262 u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z3946,Z1045,Z1045⟩,Z1720,Z2379⟩,⟨⟨Z528,Z3452,Z528,Z528⟩,⟨(R u57 Z1229 57),(R Z4018 u76 76),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1880,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z727 71),Z3656,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1379,(R Z4104 u45 45),Z1379,Z1379⟩,(R u57 Z2067 57),Z2713⟩⟩,⟨⟨⟨Z88,(R u120 (R Z2911 u116 116) 120),Z88,Z88⟩,⟨Z942,Z3885,Z942,Z942⟩,Z1553,Z2257⟩,⟨⟨(R u65 Z396 65),Z3320,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z3964,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1748,Z2412⟩,⟨⟨Z612,Z3522,Z612,Z612⟩,⟨Z1269,Z4037,Z1269,Z1269⟩,(R u6 Z1920 6),(R u121 Z2532 121)⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z3718,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,⟨Z1395,Z4122,Z1395,Z1395⟩,Z2122,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z3909,Z979,Z979⟩,(R (R u32 Z1609 32) u64 64),Z2313⟩,⟨⟨Z437,Z3353,Z437,Z437⟩,⟨(R u7 Z1118 7),Z3982,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,Z2432⟩,⟨⟨(R u6 Z648 6),Z3569,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1307,Z4055,Z1307,Z1307⟩,Z1958,Z2594⟩,⟨⟨(R u65 Z834 65),Z3764,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1454,Z4140,Z1454,Z1454⟩,(R Z2166 u122 122),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3225,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1011,Z3927,Z1011,Z1011⟩,(R u65 Z1676 65),Z2359⟩,⟨⟨Z480,Z3413,Z480,Z480⟩,⟨(R u71 Z1155 71),Z4000,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1830,Z2467⟩,⟨⟨Z686,Z3613,Z686,Z686⟩,⟨Z1353,Z4074,Z1353,Z1353⟩,(R u71 Z2003 71),(R Z2646 u123 123)⟩,⟨⟨Z875,Z3806,Z875,Z875⟩,⟨(R u32 Z1484 32),(R Z4160 u62 62),(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2214,(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2889 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z3861,Z919,Z919⟩,(R u32 Z1536 32),Z2237⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3293,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1054 u69 69),Z3950,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,Z2387⟩,⟨⟨Z550,Z3477,Z550,Z550⟩,⟨(R u57 Z1235 57),(R (R Z4023 u45 45) u76 76),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,(R u57 Z2503 57)⟩,⟨⟨Z735,Z3670,Z735,Z735⟩,⟨Z1383,Z4108,Z1383,Z1383⟩,(R u57 Z2080 57),Z2726⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z3897,Z950,Z950⟩,Z1575,Z2266⟩,⟨⟨(R u65 Z405 65),Z3324,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z3968,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2416⟩,⟨⟨Z619,Z3545,Z619,Z619⟩,⟨(R Z1291 u58 58),Z4041,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),(R u52 Z2554 52)⟩,⟨⟨(R u1 Z802 1),Z3724,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1416,Z4126,Z1416,Z1416⟩,(R Z2140 u58 58),Z2759⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3118 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z988,Z3915,Z988,Z988⟩,(R (R u32 Z1613 32) u64 64),(R Z2325 u125 125)⟩,⟨⟨Z446,Z3373,Z446,Z446⟩,⟨(R u7 Z1127 7),Z3986,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1798,Z2436⟩,⟨⟨Z656,Z3575,Z656,Z656⟩,⟨(R Z1318 u122 122),Z4060,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1968 7),Z2606⟩,⟨⟨Z845,Z3778,Z845,Z845⟩,⟨Z1460,(R Z4145 u62 62),Z1460,Z1460⟩,Z2170,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3232 u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z3933,Z1022,Z1022⟩,(R u65 Z1684 65),Z2363⟩,⟨⟨Z493,Z3424,Z493,Z493⟩,⟨(R u32 Z1168 32),Z4004,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1838,Z2474⟩,⟨⟨(R u7 Z695 7),Z3618,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1360,Z4079,Z1360,Z1360⟩,Z2016,(R u52 Z2655 52)⟩,⟨⟨Z882,Z3816,Z882,Z882⟩,⟨(R u32 Z1493 32),(R Z4167 u62 62),(R u32 Z1493 32),(R u32 Z1493 32)⟩,(R Z2221 u123 123),(R u120 Z2836 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2841 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z3830,Z894,Z894⟩,Z1516,Z2226⟩,⟨⟨(R u71 Z302 71),(R Z3237 u59 59),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z3938,Z1032,Z1032⟩,Z1698,Z2369⟩,⟨⟨Z513,Z3434,Z513,Z513⟩,⟨(R u120 Z1202 120),(R Z4011 u62 62),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1848 u116 116),Z2484⟩,⟨⟨(R u7 Z704 7),Z3633,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1372 u123 123),Z4084,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u120 Z2043 120),(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2900 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z3868,Z928,Z928⟩,(R u32 Z1541 32),Z2242⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3302,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z3957,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1736,Z2399⟩,⟨⟨Z583,Z3500,Z583,Z583⟩,⟨(R u121 Z1252 121),(R Z4029 u76 76),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1900 u69 69),(R u121 Z2519 121)⟩,⟨⟨(R u32 Z751 32),Z3707,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R u32 Z1388 32),(R Z4114 u45 45),(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u121 Z2102 121),Z2736⟩⟩,⟨⟨⟨Z141,(R u121 Z2943 121),Z141,Z141⟩,⟨(R u52 Z958 52),Z3902,(R u52 Z958 52),(R u52 Z958 52)⟩,(R Z1582 u96 96),(R Z2275 u76 76)⟩,⟨⟨Z417,Z3333,Z417,Z417⟩,⟨(R u70 Z1100 70),(R Z3975 u62 62),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,Z2422⟩,⟨⟨(R Z631 u69 69),Z3555,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1296,Z4047,Z1296,Z1296⟩,(R u70 Z1944 70),Z2577⟩,⟨⟨Z814,Z3756,Z814,Z814⟩,⟨Z1428,(R Z4132 u45 45),Z1428,Z1428⟩,Z2150,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3204,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1000 u116 116),Z3920,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u1 Z1653 1),Z2340⟩,⟨⟨(R Z468 u76 76),Z3382,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u71 Z1142 71),Z3993,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u52 Z1811 52),(R Z2458 u64 64)⟩,⟨⟨(R u70 Z670 70),Z3591,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1344 u59 59),Z4066,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1991 71),Z2636⟩,⟨⟨Z858,Z3789,Z858,Z858⟩,⟨(R Z1477 u125 125),(R Z4151 u62 62),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2193 u59 59),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2846,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3839,Z898,Z898⟩,(R Z1528 u96 96),Z2230⟩,⟨⟨(R u71 Z310 71),(R (R Z3258 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,(R Z3943 u76 76),Z1039,Z1039⟩,Z1710,Z2376⟩,⟨⟨(R Z522 u76 76),Z3443,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R u57 Z1223 57),(R Z4015 u76 76),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,Z2488⟩,⟨⟨(R u71 Z721 71),Z3644,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u32 Z1376 32),Z4089,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u120 Z2054 120),Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 (R Z2908 u116 116) 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,Z3882,Z935,Z935⟩,Z1549,Z2252⟩,⟨⟨(R u1 Z379 1),Z3317,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),(R Z3961 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1744,Z2409⟩,⟨⟨Z607,Z3517,Z607,Z607⟩,⟨(R u121 Z1260 121),Z4033,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1912 6),(R u121 Z2528 121)⟩,⟨⟨Z761,Z3713,Z761,Z761⟩,⟨(R u32 Z1392 32),Z4118,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u121 Z2109 121),Z2745⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z3075 u58 58) u59 59) u64 64),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u52 Z970 52),Z3906,(R u52 Z970 52),(R u52 Z970 52)⟩,(R u32 Z1590 32),Z2307⟩,⟨⟨Z431,Z3341,Z431,Z431⟩,⟨Z1110,(R Z3979 u76 76),Z1110,Z1110⟩,Z1780,Z2429⟩,⟨⟨(R u6 Z641 6),Z3564,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1301,Z4052,Z1301,Z1301⟩,(R u70 Z1950 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z828 65),Z3760,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1451,(R Z4137 u45 45),Z1451,Z1451⟩,Z2161,Z2786⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3209 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3924,Z1004,Z1004⟩,(R u65 Z1670 65),Z2356⟩,⟨⟨Z474,Z3388,Z474,Z474⟩,⟨(R u71 Z1150 71),(R Z3997 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1826,Z2462⟩,⟨⟨(R u70 Z677 70),Z3596,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1348 u59 59),Z4070,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1999 71),(R Z2643 u116 116)⟩,⟨⟨Z868,Z3801,Z868,Z868⟩,⟨Z1481,(R Z4156 u62 62),Z1481,Z1481⟩,Z2201,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z3858,Z907,Z907⟩,(R Z1533 u96 96),Z2234⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z3947,Z1048,Z1048⟩,Z1721,Z2380⟩,⟨⟨Z534,Z3458,Z534,Z534⟩,⟨(R u57 Z1231 57),(R Z4020 u76 76),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1881,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z729 71),Z3661,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u32 Z1380 32),Z4105,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u57 Z2072 57),Z2721⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2923 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z3886,Z945,Z945⟩,Z1571,Z2260⟩,⟨⟨(R u65 Z399 65),Z3321,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z3965,Z1079,Z1079⟩,Z1754,Z2413⟩,⟨⟨Z613,Z3524,Z613,Z613⟩,⟨Z1275,Z4038,Z1275,Z1275⟩,(R u6 Z1921 6),Z2537⟩,⟨⟨Z792,Z3719,Z792,Z792⟩,⟨Z1403,(R Z4123 u45 45),Z1403,Z1403⟩,Z2124,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z980,Z3910,Z980,Z980⟩,(R (R u32 Z1610 32) u64 64),Z2315⟩,⟨⟨Z440,Z3357,Z440,Z440⟩,⟨(R u7 Z1120 7),Z3983,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2433⟩,⟨⟨(R u6 Z650 6),Z3570,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1309,Z4056,Z1309,Z1309⟩,(R u7 Z1962 7),(R u52 Z2595 52)⟩,⟨⟨(R u65 Z835 65),Z3773,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1455,Z4141,Z1455,Z1455⟩,(R Z2167 u122 122),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3226,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z3928,Z1013,Z1013⟩,(R u65 Z1679 65),Z2360⟩,⟨⟨Z481,Z3415,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4001,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,Z2468⟩,⟨⟨(R u7 Z688 7),Z3614,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1354,(R Z4075 u62 62),Z1354,Z1354⟩,(R u71 Z2004 71),(R u52 Z2649 52)⟩,⟨⟨Z876,Z3809,Z876,Z876⟩,⟨Z1486,Z4161,Z1486,Z1486⟩,(R Z2217 u123 123),(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2893 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z3862,Z921,Z921⟩,(R u32 Z1537 32),Z2238⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u120 Z3295 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),Z3951,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1727,Z2388⟩,⟨⟨Z551,Z3479,Z551,Z551⟩,⟨Z1237,(R Z4024 u76 76),Z1237,Z1237⟩,Z1889,(R u57 Z2505 57)⟩,⟨⟨Z739,Z3689,Z739,Z739⟩,⟨Z1384,Z4110,Z1384,Z1384⟩,(R u121 Z2093 121),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3898,Z951,Z951⟩,Z1576,Z2270⟩,⟨⟨(R u65 Z408 65),Z3325,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z3969,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1768,Z2418⟩,⟨⟨Z622,Z3546,Z622,Z622⟩,⟨(R Z1292 u58 58),Z4042,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1935 70),(R u52 Z2557 52)⟩,⟨⟨(R u1 Z804 1),Z3742,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R (R Z1422 u76 76) u96 96),Z4127,(R (R Z1422 u76 76) u96 96),(R (R Z1422 u76 76) u96 96)⟩,(R Z2141 u58 58),Z2760⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3123 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z989,Z3916,Z989,Z989⟩,Z1640,(R Z2326 u125 125)⟩,⟨⟨Z453,Z3375,Z453,Z453⟩,⟨(R u7 Z1129 7),Z3987,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2439⟩,⟨⟨(R u70 Z661 70),Z3577,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1319 u122 122),(R Z4061 u62 62),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1976 7),Z2613⟩,⟨⟨Z847,Z3780,Z847,Z847⟩,⟨Z1466,Z4146,Z1466,Z1466⟩,Z2181,Z2796⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3233 u59 59) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z3934,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1685 65),Z2365⟩,⟨⟨Z495,Z3425,Z495,Z495⟩,⟨(R u32 Z1174 32),Z4005,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1840,Z2475⟩,⟨⟨(R u7 Z697 7),Z3619,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1362,Z4080,Z1362,Z1362⟩,Z2022,(R u52 Z2656 52)⟩,⟨⟨Z884,Z3817,Z884,Z884⟩,(R Z1506 u62 62),(R Z2222 u123 123),(R u120 Z2837 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2843,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z3833,Z895,Z895⟩,Z1517,Z2227⟩,⟨⟨(R u71 Z303 71),Z3246,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z3940,Z1034,Z1034⟩,Z1701,Z2371⟩,⟨⟨Z516,Z3437,Z516,Z516⟩,⟨(R Z1210 u96 96),(R Z4012 u62 62),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1849 u116 116),Z2485⟩,⟨⟨(R u7 Z706 7),Z3639,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1373 u123 123),Z4085,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u120 Z2045 120),(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2901 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z3875,Z929,Z929⟩,(R u32 Z1543 32),Z2243⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u120 Z3304 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z3958,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1741,Z2401⟩,⟨⟨Z586,Z3501,Z586,Z586⟩,⟨(R u121 Z1255 121),(R (R Z4030 u62 62) u76 76),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1901 u69 69),(R u121 Z2522 121)⟩,⟨⟨Z752,Z3708,Z752,Z752⟩,⟨Z1389,Z4115,Z1389,Z1389⟩,(R u121 Z2104 121),Z2738⟩⟩,⟨⟨⟨Z161,(R u121 Z2944 121),Z161,Z161⟩,⟨Z963,(R Z3903 u76 76),Z963,Z963⟩,(R Z1583 u96 96),Z2303⟩,⟨⟨Z421,Z3335,Z421,Z421⟩,⟨(R u70 Z1102 70),(R Z3976 u62 62),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1775,Z2424⟩,⟨⟨Z633,Z3557,Z633,Z633⟩,⟨Z1297,Z4048,Z1297,Z1297⟩,(R u70 Z1946 70),Z2586⟩,⟨⟨(R u65 Z821 65),Z3757,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1433,(R Z4133 u45 45),Z1433,Z1433⟩,Z2154,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3205 u122 122) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1001 u116 116),(R Z3921 u45 45),(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1655 1),Z2342⟩,⟨⟨(R Z469 u76 76),Z3384,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u71 Z1144 71),Z3994,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u52 Z1815 52),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z673 70),Z3593,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1345 u59 59),Z4067,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1993 71),Z2639⟩,⟨⟨Z860,Z3794,Z860,Z860⟩,⟨(R Z1478 u125 125),Z4152,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2194 u59 59),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z3840,Z900,Z900⟩,(R Z1529 u96 96),Z2231⟩,⟨⟨(R u71 Z311 71),(R (R Z3259 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,(R Z3944 u76 76),Z1041,Z1041⟩,Z1715,Z2377⟩,⟨⟨(R Z524 u76 76),Z3445,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R u57 Z1225 57),(R Z4016 u76 76),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1864,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z723 71),Z3645,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1377,Z4102,Z1377,Z1377⟩,Z2059,Z2701⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2909 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3883,Z937,Z937⟩,Z1550,Z2254⟩,⟨⟨(R u1 Z382 1),Z3318,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),(R Z3962 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1745,Z2410⟩,⟨⟨Z609,Z3519,Z609,Z609⟩,⟨(R u121 Z1261 121),Z4034,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1915 6),(R u121 Z2529 121)⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3715,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,⟨(R u32 Z1393 32),Z4120,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2112,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3097,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z972,Z3907,Z972,Z972⟩,(R u32 Z1601 32),Z2309⟩,⟨⟨Z433,Z3351,Z433,Z433⟩,⟨(R u7 Z1113 7),(R Z3980 u76 76),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1783,Z2430⟩,⟨⟨(R u6 Z644 6),Z3566,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1303,Z4053,Z1303,Z1303⟩,(R u70 Z1951 70),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3762,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1452,(R (R Z4138 u45 45) u62 62),Z1452,Z1452⟩,(R Z2164 u122 122),Z2787⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3210 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1006,Z3925,Z1006,Z1006⟩,(R u65 Z1673 65),Z2357⟩,⟨⟨Z477,Z3390,Z477,Z477⟩,⟨(R u71 Z1152 71),(R Z3998 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1827,Z2464⟩,⟨⟨(R u70 Z679 70),Z3598,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1349,Z4071,Z1349,Z1349⟩,(R u71 Z2000 71),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z872,Z3803,Z872,Z872⟩,⟨(R u32 Z1482 32),Z4157,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2203,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2887 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3859,Z913,Z913⟩,Z1534,Z2235⟩,⟨⟨Z315,Z3291,Z315,Z315⟩,⟨(R Z1051 u69 69),Z3948,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,Z2381⟩,⟨⟨Z540,Z3469,Z540,Z540⟩,⟨(R u57 Z1232 57),(R Z4021 u76 76),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1883,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z730 71),Z3663,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u32 Z1381 32),Z4106,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u57 Z2074 57),Z2722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2924 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3895,Z947,Z947⟩,Z1572,Z2261⟩,⟨⟨(R u65 Z402 65),Z3322,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z3966,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1757,Z2414⟩,⟨⟨Z616,Z3531,Z616,Z616⟩,⟨Z1277,(R Z4039 u45 45),Z1277,Z1277⟩,(R u6 Z1923 6),Z2541⟩,⟨⟨(R u1 Z795 1),Z3721,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1405,Z4124,Z1405,Z1405⟩,Z2135,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3104 u116 116) u122 122),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z982,Z3911,Z982,Z982⟩,(R (R u32 Z1611 32) u64 64),Z2317⟩,⟨⟨Z442,Z3359,Z442,Z442⟩,⟨(R u7 Z1122 7),Z3984,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1794,Z2434⟩,⟨⟨(R u6 Z651 6),Z3572,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1312,Z4057,Z1312,Z1312⟩,(R u7 Z1965 7),(R u52 Z2601 52)⟩,⟨⟨(R u65 Z837 65),Z3775,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1456,Z4142,Z1456,Z1456⟩,(R Z2168 u122 122),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3227,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1017,Z3929,Z1017,Z1017⟩,(R u65 Z1681 65),Z2361⟩,⟨⟨Z484,Z3417,Z484,Z484⟩,⟨Z1158,Z4002,Z1158,Z1158⟩,Z1834,Z2469⟩,⟨⟨(R u7 Z691 7),Z3615,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1356,Z4076,Z1356,Z1356⟩,Z2005,(R u52 Z2650 52)⟩,⟨⟨Z878,Z3810,Z878,Z878⟩,⟨Z1487,(R Z4165 u62 62),Z1487,Z1487⟩,(R Z2219 u123 123),(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2894 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3863,Z924,Z924⟩,(R u32 Z1538 32),Z2239⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3296,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3952,Z1057,Z1057⟩,Z1730,Z2389⟩,⟨⟨Z552,Z3486,Z552,Z552⟩,⟨(R u121 Z1246 121),(R Z4025 u76 76),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1890,(R u57 Z2506 57)⟩,⟨⟨(R u32 Z745 32),Z3690,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1385,(R Z4111 u62 62),Z1385,Z1385⟩,(R u121 Z2096 121),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z3899,Z952,Z952⟩,Z1578,(R Z2271 u76 76)⟩,⟨⟨(R u65 Z409 65),Z3327,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1095 70),Z3970,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1769,Z2419⟩,⟨⟨Z625,Z3547,Z625,Z625⟩,⟨(R Z1293 u58 58),Z4043,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1938 70),Z2560⟩,⟨⟨(R u1 Z806 1),Z3746,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R (R Z1424 u76 76) u96 96),Z4129,(R (R Z1424 u76 76) u96 96),(R (R Z1424 u76 76) u96 96)⟩,(R Z2142 u58 58),(R (R Z2779 u56 56) u62 62)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3198,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z994,Z3917,Z994,Z994⟩,(R u1 Z1644 1),(R Z2327 u125 125)⟩,⟨⟨Z454,Z3376,Z454,Z454⟩,⟨(R u7 Z1130 7),Z3988,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,Z2442⟩,⟨⟨(R u70 Z664 70),Z3578,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1320 u122 122),Z4062,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1977 7),(R Z2620 u59 59)⟩,⟨⟨Z850,Z3782,Z850,Z850⟩,⟨Z1468,Z4147,Z1468,Z1468⟩,Z2183,Z2797⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3234 u59 59) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),(R Z3935 u62 62),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1687,Z2366⟩,⟨⟨Z496,Z3427,Z496,Z496⟩,⟨(R Z1186 u56 56),Z4006,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1843,Z2479⟩,⟨⟨(R u7 Z700 7),Z3620,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1365,(R Z4081 u45 45),Z1365,Z1365⟩,(R Z2034 u56 56),(R u52 Z2657 52)⟩,⟨⟨Z886,Z3820,Z886,Z886⟩,Z1512,Z2223,(R u120 Z2838 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
