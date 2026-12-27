import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458733 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7181475885) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 3162451) (lf 2885984291) (lf 2885984291)) (node (lf 103916399665325) (lf 138553095848026) (lf 103916399665325) (lf 103916399665325)) (lf 9076798002144061571222)) (node (node (lf 647199) (lf 17114783959) (lf 647199) (lf 647199)) (node (lf 101716168335525) (lf 3506557) (lf 101716168335525) (lf 101716168335525)) (lf 6644342851) (lf 105180088500219139439820828)) (node (node (lf 1237015) (lf 141304359002337) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 14630469639) (lf 12819243183) (lf 12819243183)) (lf 1044949476048404616) (lf 1585320401457348688)) (node (node (lf 981871590655615122) (lf 3277083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 117659019165736) (lf 1515577) (lf 1515577)) (lf 14027448525) (lf 56631493189671))) (node (node (node (lf 1597603) (lf 17114718443) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 3391835) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298010295745849426076) (lf 139653412798566) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 123709622493337)) (node (node (lf 401425) (lf 141303956054201) (lf 401425) (lf 401425)) (node (lf 58826892337187) (lf 10200743941) (lf 58826892337187) (lf 58826892337187)) (lf 46734412128323) (lf 139103322218653)) (node (node (lf 963857191810515078) (lf 141303956119745) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106114751766697) (lf 10200743953) (lf 106114751766697) (lf 106114751766697)) (lf 120410416439491) (lf 9445746397716005126304)) (node (node (lf 10805813397) (lf 3195179) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280873) (lf 126455917625396) (lf 136901614280873) (lf 136901614280873)) (lf 6107586627) (lf 9076870068535266164902))) (node (node (node (lf 1122439) (lf 17248936169) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 3539301) (lf 125906229469349) (lf 125906229469349)) (lf 864796144299262110) (lf 104576584825608357357895706)) (node (node (lf 12013707411) (lf 2072701) (lf 12013707411) (lf 12013707411)) (node (lf 129205167022243) (lf 15033171973) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 69825498701855)) (node (node (lf 101715094462601) (lf 3547567) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170899) (lf 15033171985) (lf 12148170899) (lf 12148170899)) (lf 14027432139) (lf 15369789603)) (node (node (lf 6375596055) (lf 3473719) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550600218) (lf 14228652116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 46734814781461) (lf 16712016103))) (node (node (node (lf 1417361) (lf 1007667) (lf 1417361) (lf 1417361)) (node (lf 96218610196643) (lf 3482023) (lf 96218610196643) (lf 96218610196643)) (lf 106115557171361) (lf 1810525)) (node (node (lf 83417800140907063963435012) (lf 14093884496544365527102) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 1105937) (lf 12684992683) (lf 12684992683)) (lf 14564253893) (lf 140202833862815)) (node (node (lf 32437673631771) (lf 3326223) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447589) (lf 102264782405656) (lf 103916265447589) (lf 103916265447589)) (lf 7449731143) (lf 6778560549)) (node (node (lf 10625473221738958618640) (lf 3195205) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 846779546229620890) (lf 136353669906516) (lf 846779546229620890) (lf 846779546229620890)) (lf 990910679573102740) (lf 7449960491)))) (node (node (node (node (lf 286739) (lf 8389435437) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 3391829) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100906021021) (lf 128657893703776) (lf 139100906021021) (lf 139100906021021)) (lf 123709622509781)) (node (node (lf 1433745) (lf 991336) (lf 1433745) (lf 1433745)) (node (lf 97318121808009) (lf 3408255) (lf 97318121808009) (lf 97318121808009)) (lf 5570650179) (lf 123709890977997)) (node (node (lf 47830836387863) (lf 141304358969537) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 15301640199) (lf 16040452267) (lf 16040452267)) (lf 1663051) (lf 1585320401323032608)) (node (node (lf 1946378261) (lf 3391779) (lf 1946378261) (lf 1946378261)) (node (lf 3825541145) (lf 126455112319016) (lf 3825541145) (lf 3825541145)) (lf 15101206733) (lf 13208337187768711561254))) (node (node (node (lf 172037) (lf 16040911055) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 3342685) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216705583) (lf 138555109113976) (lf 69823216705583) (lf 69823216705583)) (lf 16711950553)) (node (node (lf 1450129) (lf 1121531562716496056) (lf 1450129) (lf 1450129)) (node (lf 58827831861283) (lf 12080021509) (lf 58827831861283) (lf 58827831861283)) (lf 11953940561512599404548) (lf 8265136760400524181660)) (node (node (lf 31337759301653) (lf 3187075) (lf 31337759301653) (lf 31337759301653)) (node (lf 7084346957107568115856) (lf 12080021521) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 981897982156300482) (lf 6913040483)) (node (node (lf 14832345237) (lf 3178801) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184537) (lf 139650057355316) (lf 136902151184537) (lf 136902151184537)) (lf 14698586323) (lf 57731273498665))) (node (node (node (lf 1122313) (lf 16040730801) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 3457383) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019871287591070) (lf 122610379350219)) (node (node (lf 14161207443) (lf 17181941980) (lf 14161207443) (lf 14161207443)) (node (lf 1053944579064422562) (lf 15435874309) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12027736546106338197510) (lf 69825364451407)) (node (node (lf 119307817394325) (lf 3227913) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 15435874321) (lf 1482805) (lf 1482805)) (lf 14832771277) (lf 15772442819)) (node (node (lf 12819112095) (lf 3309881) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559979) (lf 15302393956) (lf 105016045559979) (lf 105016045559979)) (lf 12544200348022960848916) (lf 1908965))) (node (node (node (lf 1679493) (lf 1666398938913718322) (lf 1679493) (lf 1679493)) (node (lf 783718705347707014) (lf 3473779) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197728417) (lf 53332555816989)) (node (node (lf 117108257235091) (lf 141304358887647) (lf 117108257235091) (lf 117108257235091)) (node (lf 846773498580123812) (lf 11274616839) (lf 846773498580123812) (lf 846773498580123812)) (lf 15638143175) (lf 140202699612367)) (node (node (lf 10404224882845128286226) (lf 3326229) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163571348) (lf 119856968712216) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966989007) (lf 128108474179749)) (node (node (lf 123705863954585) (lf 3211591) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504349) (lf 123159664394326) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446358086) (lf 109412288176132714901618730)))) (node (node (node (node (lf 1204357) (lf 61030076833871) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 3539285) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472877) (lf 126459138850916) (lf 139101174472877) (lf 139101174472877)) (lf 15101272279)) (node (node (lf 1695879) (lf 8121024568) (lf 1695879) (lf 1695879)) (node (lf 101716705222793) (lf 3539327) (lf 101716705222793) (lf 101716705222793)) (lf 15235326147) (lf 139103053766869)) (node (node (lf 84023517438318590189256710) (lf 17249050873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 15704342535) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 123710025113761)) (node (node (lf 4093911069) (lf 3227941) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 139649252048936) (lf 66524279119913) (lf 66524279119913)) (lf 1728595) (lf 131407277777063))) (node (node (node (lf 1220741) (lf 140203773485287) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 3440993) (lf 95119098552483) (lf 95119098552483)) (lf 11732696719070832476190) (lf 9150593986187843240088)) (node (node (lf 1812111379) (lf 8389615707) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 1572869) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 9298167940976408625308)) (node (node (lf 10330428900450345598996) (lf 3260675) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187619) (lf 1572881) (lf 3557187619) (lf 3557187619)) (lf 5167996997) (lf 7181492323)) (node (node (lf 2214846491) (lf 3391797) (lf 2214846491) (lf 2214846491)) (node (lf 1116994424494424216) (lf 119859250413626) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14430134467) (lf 1621361843598295080))) (node (node (node (lf 6198790635083801870468) (lf 140753462165712) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751782947) (lf 3457387) (lf 2751782947) (lf 2751782947)) (lf 106115691421857) (lf 122610245066907)) (node (node (lf 1220629) (lf 16980345020) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 16643981317) (lf 3288703013) (lf 3288703013)) (lf 14430101703) (lf 123710025195735)) (node (node (lf 101715631349897) (lf 3260685) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538930286613) (lf 16643981329) (lf 33538930286613) (lf 33538930286613)) (lf 5436465227) (lf 7047258211)) (node (node (lf 14966579355) (lf 3506491) (lf 14966579355) (lf 14966579355)) (node (lf 103916399583387) (lf 16913006716) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237781) (lf 15638241449))) (node (node (node (lf 918828892453732484) (lf 1859795) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1384489) (lf 3449251) (lf 1384489) (lf 1384489)) (lf 9445602264933595545760) (lf 68725718605853)) (node (node (lf 99516339658901) (lf 140203773386943) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 12482723847) (lf 3154468903) (lf 3154468903)) (lf 15638143173) (lf 9371954918371161194702)) (node (node (lf 102814874558611) (lf 3375385) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228325427) (lf 128653061865496) (lf 4228325427) (lf 4228325427)) (lf 16040714443) (lf 1044961022799544484)) (node (node (lf 123708011454617) (lf 3195211) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570810925) (lf 136353804124246) (lf 68723570810925) (lf 68723570810925)) (lf 12617996332616565440534) (lf 129207851638955)))) (node (node (node (node (lf 1335431) (lf 69826438291535) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 3473751) (lf 12013887651) (lf 12013887651)) (node (lf 7084401006900703232156) (lf 139653278580836) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14564384921)) (node (node (lf 927837191354318982) (lf 136905775456441) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 1106053) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161633475) (lf 123709890928845)) (node (node (lf 118208171532435) (lf 17249050817) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702701) (lf 16912449543) (lf 11879702701) (lf 11879702701)) (lf 129206509478091) (lf 123709890896033)) (node (node (lf 10805813403) (lf 3424553) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703145) (lf 117659824472116) (lf 106115288703145) (lf 106115288703145)) (lf 5704933395) (lf 9076870068535266394310))) (node (node (node (lf 73735) (lf 140203773485231) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 3391845) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117039) (lf 51133398278171)) (node (node (lf 3422773267) (lf 8523833403) (lf 3422773267) (lf 3422773267)) (node (lf 129205167038635) (lf 14362001413) (lf 129205167038635) (lf 129205167038635)) (lf 15369609413) (lf 53332690001999)) (node (node (lf 88520954929301) (lf 3416479) (lf 88520954929301) (lf 88520954929301)) (node (lf 417811) (lf 14362001425) (lf 417811) (lf 417811)) (lf 663629) (lf 7181459491)) (node (node (lf 2080595991) (lf 3522869) (lf 2080595991) (lf 2080595991)) (node (lf 33539064487963) (lf 128655343566906) (lf 33539064487963) (lf 33539064487963)) (lf 8043744303020015894674) (lf 128108608659625))) (node (node (node (lf 368669) (lf 1153052362061512880) (lf 368669) (lf 368669)) (node (lf 6912548903) (lf 3211631) (lf 6912548903) (lf 6912548903)) (lf 141300197744825) (lf 999920078253867162)) (node (node (lf 29139004497941) (lf 1720444884832075870) (lf 29139004497941) (lf 29139004497941)) (node (lf 368677) (lf 17046683653) (lf 368677) (lf 368677)) (lf 127008023044291) (lf 123710025162959)) (node (node (lf 7969822186296669536392) (lf 3211535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464594523139899412) (lf 17046683665) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5302214727) (lf 55531981545509)) (node (node (lf 8191210140627843104918) (lf 3162431) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 102816351084699) (lf 123159530176596) (lf 102816351084699) (lf 102816351084699)) (lf 8117540287063797563540) (lf 16712016041))) (node (node (node (lf 253959) (lf 17114800375) (lf 253959) (lf 253959)) (node (lf 89464347826474012186542088) (lf 3391869) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1597507) (lf 68725987057741)) (node (node (lf 6641530511650192507012) (lf 1153061708313116862) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 14227767303) (lf 7449468967) (lf 7449468967)) (lf 14564335753) (lf 9371954918370892693662)) (node (node (lf 120407194820755) (lf 3522841) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396149973103820822) (lf 98967321215016) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 8781650092566125297862) (lf 61029942616103)) (node (node (lf 8265006124671624741008) (lf 3178833) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557187765) (lf 125358956118106) (lf 106115557187765) (lf 106115557187765)) (lf 118211661586583) (lf 129207784521898))))) (node (node (node (node (node (lf 155655) (lf 8389484621) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 3227987) (lf 6644080675) (lf 6644080675)) (node (lf 103916399665309) (lf 139652607492186) (lf 103916399665309) (lf 103916399665309)) (lf 9076770979996205891734)) (node (node (lf 647215) (lf 16577781975) (lf 647215) (lf 647215)) (node (lf 92919941079177) (lf 3539325) (lf 92919941079177) (lf 92919941079177)) (lf 5033746499) (lf 105181121531399715726917660)) (node (node (lf 1677910035) (lf 141304359002305) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 14630838362) (lf 16040468655) (lf 16040468655)) (lf 1044953874094915720) (lf 1585320401457348640)) (node (node (lf 981886983952629915) (lf 3178785) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639465) (lf 119858042454056) (lf 3825639465) (lf 3825639465)) (lf 15101206735) (lf 61029808136231))) (node (node (node (lf 873787397950718084) (lf 16040943823) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969251) (lf 3440987) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808193998979228) (lf 136355146301546) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16711885013)) (node (node (lf 663569) (lf 1153058410315186392) (lf 663569) (lf 663569)) (node (lf 58827831877675) (lf 10201636888) (lf 58827831877675) (lf 58827831877675)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 1253401) (lf 17248821441) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 10201735192) (lf 11879686313) (lf 11879686313)) (lf 129206509461699) (lf 9445746397715736690848)) (node (node (lf 12684894365) (lf 3244331) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280857) (lf 128654940913716) (lf 136901614280857) (lf 136901614280857)) (lf 6107586579) (lf 9076870067985174806694))) (node (node (node (lf 1237127) (lf 16040927441) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 3359079) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287689390) (lf 104576584816600607743361050)) (node (node (lf 14161191059) (lf 8389369917) (lf 14161191059) (lf 14161191059)) (node (lf 837765199746654370) (lf 15033475168) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 52232909938767)) (node (node (lf 119307280507017) (lf 3383707) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824099) (lf 15033573472) (lf 12550824099) (lf 12550824099)) (lf 13758980293) (lf 15772475619)) (node (node (lf 6375858207) (lf 3506487) (lf 6375858207) (lf 6375858207)) (node (lf 94905178115550791936065562) (lf 14362869846) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1531274456545771588) (lf 136904835915945))) (node (node (node (lf 1679505) (lf 811091) (lf 1679505) (lf 1679505)) (node (lf 127004935774371) (lf 3359091) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728441) (lf 53332555817045)) (node (node (lf 83418980732527781374738436) (lf 141304358953199) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 1187975) (lf 11879686309) (lf 11879686309)) (lf 15637995717) (lf 122610245099727)) (node (node (lf 50031738724379) (lf 3178773) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447573) (lf 12886147096) (lf 103916265447573) (lf 103916265447573)) (lf 7449862223) (lf 13134550210374361710628)) (node (node (lf 10625756950164884652048) (lf 3227973) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 855786745484361882) (lf 138552693194836) (lf 855786745484361882) (lf 855786745484361882)) (lf 1761367) (lf 7181459531)))) (node (node (node (node (lf 548883) (lf 1639368545190641708) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3424597) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 136354475212896) (lf 106115557138605) (lf 106115557138605)) (lf 14564384981)) (node (node (lf 1695889) (lf 8121024568) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 3441023) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 139103322218715)) (node (node (lf 5838675991) (lf 17249067233) (lf 5838675991) (lf 5838675991)) (node (lf 12819226791) (lf 15301927012) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 123710025212121)) (node (node (lf 4093878299) (lf 3457315) (lf 4093878299) (lf 4093878299)) (node (lf 8120639529) (lf 128654135607336) (lf 8120639529) (lf 8120639529)) (lf 1712333) (lf 13208364209916567142438))) (node (node (node (lf 303109) (lf 16040911023) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 3318163) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705567) (lf 139654620758136) (lf 69823216705567) (lf 69823216705567)) (lf 15101272217)) (node (node (lf 1712273) (lf 1153058409375531192) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 12080685108) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13758931139) (lf 9298167940976811344028)) (node (node (lf 31338296188951) (lf 3195139) (lf 31338296188951) (lf 31338296188951)) (node (lf 1466419) (lf 12080783412) (lf 1466419) (lf 1466419)) (lf 1053955576194228418) (lf 7181475939)) (node (node (lf 14832607389) (lf 3211569) (lf 14832607389) (lf 14832607389)) (node (lf 136901614182553) (lf 12886425658) (lf 136901614182553) (lf 136901614182553)) (lf 14295916739) (lf 66527500754985))) (node (node (node (lf 9739988966106397196292) (lf 17248886993) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 3539303) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196232862) (lf 122610379350171)) (node (node (lf 12013756563) (lf 17181941948) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 15436128358) (lf 1417261) (lf 1417261)) (lf 13893165251) (lf 69825364451359)) (node (node (lf 101715094446217) (lf 3178765) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661834789) (lf 15436226662) (lf 33538661834789) (lf 33538661834789)) (lf 14832738501) (lf 15772442787)) (node (node (lf 14966595743) (lf 3359035) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559963) (lf 15436611686) (lf 105016045559963) (lf 105016045559963)) (lf 1531274456545656852) (lf 15638241449))) (node (node (node (lf 1417373) (lf 2023651) (lf 1417373) (lf 1417373)) (node (lf 1035920284480454790) (lf 3506547) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115288670369) (lf 68725718605909)) (node (node (lf 99516339626131) (lf 141304358756543) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 11275395112) (lf 1433647) (lf 1433647)) (lf 14564335813) (lf 140202699612319)) (node (node (lf 10404368998033204142098) (lf 3211543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 828761849185206420) (lf 123155503644696) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040730831) (lf 127558718603460)) (node (node (lf 123708011454623) (lf 3227975) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860085) (lf 125358687682646) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755446358038) (lf 131407411962059)))) (node (node (node (node (lf 1335429) (lf 61030076833839) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3359063) (lf 11476983971) (lf 11476983971)) (node (lf 139101174472861) (lf 128658162139236) (lf 139101174472861) (lf 139101174472861)) (lf 136904298930391)) (node (node (lf 1433759) (lf 141303956300009) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 57349) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 121510733455517)) (node (node (lf 87421443301523) (lf 141304224751841) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 15704580202) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 141302345490593)) (node (node (lf 4093878293) (lf 3309861) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119897) (lf 102266661453876) (lf 66524279119897) (lf 66524279119897)) (lf 5839167571) (lf 135805726941351))) (node (node (node (lf 1351813) (lf 131407411994831) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 3490145) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405487) (lf 1794139)) (node (node (lf 3422724115) (lf 8389615675) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 1572997) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 1826911)) (node (node (lf 10330428896601853558792) (lf 3293443) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187603) (lf 1573009) (lf 3557187603) (lf 3557187603)) (lf 630859) (lf 6913024067)) (node (node (lf 2214846487) (lf 3424565) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120665752) (lf 123157785346106) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 14430134419) (lf 15638257893))) (node (node (node (lf 237585) (lf 140753462165680) (lf 237585) (lf 237585)) (node (lf 56627600613411) (lf 3539307) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744829) (lf 122610245001371)) (node (node (lf 29138736029715) (lf 140754468700348) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 16644087928) (lf 4094042157) (lf 4094042157)) (lf 15503843527) (lf 123710025195727)) (node (node (lf 119309428072601) (lf 3293453) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363464596172608782372) (lf 16644186232) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465223) (lf 57731139264581)) (node (node (lf 12819095703) (lf 3522875) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276715) (lf 17047224446) (lf 105015911276715) (lf 105015911276715)) (lf 119311307415701) (lf 2040041))) (node (node (node (lf 253969) (lf 1859763) (lf 253969) (lf 253969)) (node (lf 57728185999397) (lf 3187075) (lf 57728185999397) (lf 57728185999397)) (lf 9445602264933595480224) (lf 53332555767885)) (node (node (lf 117108525703317) (lf 1153061708850118878) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 12483354682) (lf 4228243499) (lf 4228243499)) (lf 14564237449) (lf 8265145767599913156766)) (node (node (lf 120407060603027) (lf 3408153) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228325399) (lf 136349643374616) (lf 4228325399) (lf 4228325399)) (lf 14966972615) (lf 125909249589412)) (node (node (lf 7084274890716363292816) (lf 3244363) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570810909) (lf 138552827412566) (lf 68723570810909) (lf 68723570810909)) (lf 122610110881991) (lf 130857656139978)))) (node (node (node (node (lf 1597575) (lf 69826438291503) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 3490135) (lf 15235113123) (lf 15235113123)) (node (lf 9298023808194401697964) (lf 128658296356966) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136903762043033)) (node (node (lf 1187857) (lf 136905775325369) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 1187845) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235375299) (lf 139103322218709)) (node (node (lf 711652314142883974) (lf 141304224555201) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783081) (lf 16912539772) (lf 106114751783081) (lf 106114751783081)) (lf 120410282221763) (lf 9445746397716005191888)) (node (node (lf 10537361557) (lf 3457321) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703129) (lf 119858847760436) (lf 106115288703129) (lf 106115288703129)) (lf 6107619411) (lf 9076870068535266394278))) (node (node (node (lf 188423) (lf 140203773452495) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 3424613) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117023) (lf 52232909905947)) (node (node (lf 5570256915) (lf 8255266907) (lf 5570256915) (lf 5570256915)) (node (lf 102816082649251) (lf 14362386518) (lf 102816082649251) (lf 102816082649251)) (lf 15369674949) (lf 69825498701911)) (node (node (lf 101715094462613) (lf 3449251) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840803) (lf 14362484822) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 15504023779)) (node (node (lf 4228112411) (lf 3359031) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115739) (lf 136351925076026) (lf 34638576115739) (lf 34638576115739)) (lf 1744981) (lf 16712016103))) (node (node (node (lf 630813) (lf 140753059315888) (lf 630813) (lf 630813)) (node (lf 6912532515) (lf 3285391) (lf 6912532515) (lf 6912532515)) (lf 106115691323553) (lf 999920078253801626)) (node (node (lf 46731190542357) (lf 1720444884832075838) (lf 46731190542357) (lf 46731190542357)) (node (lf 499757) (lf 17046741118) (lf 499757) (lf 499757)) (lf 127008023109831) (lf 140202833862871)) (node (node (lf 7969822190145161576584) (lf 3244303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608667668) (lf 17046839422) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6375989323) (lf 7047258181)) (node (node (lf 1318945) (lf 3350935) (lf 1318945) (lf 1318945)) (node (lf 855787295844221098) (lf 125358553464916) (lf 855787295844221098) (lf 855787295844221098)) (lf 990910679573217428) (lf 1925227))) (node (node (node (lf 385031) (lf 16712130791) (lf 385031) (lf 385031)) (node (lf 89464347826477860678582280) (lf 3416479) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4765294659) (lf 68725987057693)) (node (node (lf 7822122132367603810436) (lf 1148553160883421374) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 14228185172) (lf 7449600047) (lf 7449600047)) (lf 15638077577) (lf 9371950412022486253726)) (node (node (lf 120409073901723) (lf 3162395) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396146674166186006) (lf 102265856147496) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1712209) (lf 57731273252903)) (node (node (lf 8265006124671490523280) (lf 3211601) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557187757) (lf 126458467762266) (lf 106115557187757) (lf 106115557187757)) (lf 122609976533143) (lf 1071985919098699946))))) (node (node (node (node (node (lf 286727) (lf 8389484589) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 3277139) (lf 2886000675) (lf 2886000675)) (node (lf 139100906021045) (lf 125359358771296) (lf 139100906021045) (lf 139100906021045)) (lf 9076798002144061472918)) (node (node (lf 9961593105864873607174) (lf 1144050661371723990) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335497) (lf 3359103) (lf 101716168335497) (lf 101716168335497)) (lf 5570617411) (lf 105181121517887267174711324)) (node (node (lf 47830433718291) (lf 17249067257) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 15033171975) (lf 11745452199) (lf 11745452199)) (lf 1044953874766020744) (lf 12986944728738600452128)) (node (node (lf 1286173) (lf 3211553) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 123156577386536) (lf 3825639449) (lf 3825639449)) (lf 1712335) (lf 13208364209916567371846))) (node (node (node (lf 1089541) (lf 16040943791) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 3490139) (lf 55528894275619) (lf 55528894275619)) (node (lf 1564735) (lf 138554169589866) (lf 1564735) (lf 1564735)) (lf 14564368537)) (node (node (lf 1187977) (lf 1153058410315186360) (lf 1187977) (lf 1187977)) (node (lf 58827026554915) (lf 11274616837) (lf 58827026554915) (lf 58827026554915)) (lf 55531042086981) (lf 139103053717661)) (node (node (lf 18143619768341) (lf 9482770506747171569856) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 11274616849) (lf 12953460909) (lf 12953460909)) (lf 129207314800843) (lf 9445746396616225063072)) (node (node (lf 14832378013) (lf 3260715) (lf 14832378013) (lf 14832378013)) (node (lf 106115288604825) (lf 136351522422836) (lf 106115288604825) (lf 106115288604825)) (lf 102157552558725185994768402) (lf 1908841))) (node (node (node (lf 1368199) (lf 16040927409) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 3408231) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019871287689374) (lf 104576584825607806998102042)) (node (node (lf 10403111059) (lf 1711436586065559612) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 15301640197) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 69825364451415)) (node (node (lf 119309428007063) (lf 3178761) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824083) (lf 15301640209) (lf 12550824083) (lf 12550824083)) (lf 14832738507) (lf 15504007363)) (node (node (lf 10805829787) (lf 3522871) (lf 10805829787) (lf 10805829787)) (node (lf 94905178124557991190806554) (lf 14631305306) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1531274456545771540) (lf 15638257833))) (node (node (node (lf 1286277) (lf 811059) (lf 1286277) (lf 1286277)) (node (lf 127005338443943) (lf 3391859) (lf 127005338443943) (lf 127005338443943)) (lf 106115557105825) (lf 53332555817037)) (node (node (lf 86321931657363) (lf 141304358953183) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 10200743943) (lf 12685025453) (lf 12685025453)) (lf 14564335815) (lf 140202699612375)) (node (node (lf 50031738740763) (lf 3227925) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996881045) (lf 116558433779736) (lf 103915996881045) (lf 103915996881045)) (lf 14027448523) (lf 128108474425541)) (node (node (lf 106113677910173) (lf 3342661) (lf 106113677910173) (lf 106113677910173)) (node (lf 1548349) (lf 139652204838996) (lf 1548349) (lf 1548349)) (lf 52232641470535) (lf 7181459499)))) (node (node (node (node (lf 548899) (lf 1957999) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3473749) (lf 11476967587) (lf 11476967587)) (node (lf 106115557138589) (lf 138553498501216) (lf 106115557138589) (lf 106115557138589)) (lf 136903762043093)) (node (node (lf 1302663) (lf 991288) (lf 1302663) (lf 1302663)) (node (lf 101716168319113) (lf 3473791) (lf 101716168319113) (lf 101716168319113)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 5838659603) (lf 17249067201) (lf 5838659603) (lf 5838659603)) (node (lf 16040452263) (lf 15435874311) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 141302345490653)) (node (node (lf 6241361947) (lf 3522851) (lf 6241361947) (lf 6241361947)) (node (lf 8120639513) (lf 136350717116456) (lf 8120639513) (lf 8120639513)) (lf 15101206733) (lf 13208364209366475784230))) (node (node (node (lf 565253) (lf 17114718415) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 3375457) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 139654889193596) (lf 8523341871) (lf 8523341871)) (lf 136904298930329)) (node (node (lf 1204243) (lf 8523849851) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 12482723845) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14295802051) (lf 9298167940976811278492)) (node (node (lf 31338296188949) (lf 3219847) (lf 31338296188949) (lf 31338296188949)) (node (lf 434227) (lf 12482723857) (lf 434227) (lf 434227)) (lf 1679437) (lf 6778806339)) (node (node (lf 8117414157133615939732) (lf 3309873) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 864792845361676440) (lf 116560715481146) (lf 864792845361676440) (lf 864792845361676440)) (lf 14295916691) (lf 66527500738601))) (node (node (node (lf 9740061023700435124228) (lf 17248886961) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412526040113757855876) (lf 3228009) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691421881) (lf 121510733439179)) (node (node (lf 14161240211) (lf 140754468700348) (lf 14161240211) (lf 14161240211)) (node (lf 3020251173) (lf 15704342533) (lf 3020251173) (lf 3020251173)) (lf 14430036163) (lf 69825364418639)) (node (node (lf 119307280490633) (lf 3195149) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661834773) (lf 15704342545) (lf 33538661834773) (lf 33538661834773)) (lf 990906280989769924) (lf 8634112179769926238370)) (node (node (lf 10671579287) (lf 3391803) (lf 10671579287) (lf 10671579287)) (node (lf 103916399648939) (lf 15705047146) (lf 103916399648939) (lf 103916399648939)) (lf 121510599237843) (lf 16712016101))) (node (node (node (lf 1679517) (lf 2023635) (lf 1679517) (lf 1679517)) (node (lf 1035923583082487942) (lf 3539315) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7121298999747529801888) (lf 51133398294557)) (node (node (lf 117108525670547) (lf 140204310388927) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 12080021511) (lf 3288719399) (lf 3288719399)) (lf 15638077637) (lf 140202699579599)) (node (node (lf 102815008792731) (lf 3227927) (lf 102815008792731) (lf 102815008792731)) (node (lf 846776247694688404) (lf 125354526933016) (lf 846776247694688404) (lf 846776247694688404)) (lf 13893198023) (lf 127558718603428)) (node (node (lf 106113677893785) (lf 3342663) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860077) (lf 126458199326806) (lf 68723570860077) (lf 68723570860077)) (lf 1540278906820018198) (lf 131407411962027)))) (node (node (node (node (lf 1597573) (lf 69826438324303) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 3408215) (lf 12013854883) (lf 12013854883)) (node (lf 139100905971885) (lf 136354743648356) (lf 139100905971885) (lf 139100905971885)) (lf 123709622509721)) (node (node (lf 1695903) (lf 141303956299961) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 1105925) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161600707) (lf 139103053766861)) (node (node (lf 118207768879251) (lf 141304224751809) (lf 118207768879251) (lf 118207768879251)) (node (lf 1369121227842879504) (lf 16643981319) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 113813212455107) (lf 123709890961617)) (node (node (lf 6241361941) (lf 3211559) (lf 6241361941) (lf 6241361941)) (node (lf 66524279021593) (lf 12886376500) (lf 66524279021593) (lf 66524279021593)) (lf 6107603027) (lf 131407143297191))) (node (node (node (lf 1613957) (lf 131407411994799) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 3514795) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 52233044189267)) (node (node (lf 5570207763) (lf 8523833451) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 14227767301) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 53332690034775)) (node (node (lf 10330428900450345598984) (lf 3326211) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 483379) (lf 14227767313) (lf 483379) (lf 483379)) (lf 5436448837) (lf 6913024035)) (node (node (lf 4228128799) (lf 3473717) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 125356808634426) (lf 1531963) (lf 1531963)) (lf 14698569923) (lf 136904835916005))) (node (node (node (lf 368657) (lf 130857454665904) (lf 368657) (lf 368657)) (node (lf 3154452519) (lf 3309933) (lf 3154452519) (lf 3154452519)) (lf 106115691389105) (lf 120410684874907)) (node (node (lf 46730922074131) (lf 2089087) (lf 46730922074131) (lf 46730922074131)) (node (lf 401453) (lf 16912449541) (lf 401453) (lf 401453)) (lf 15503909063) (lf 140202833862875)) (node (node (lf 6789122479188201341064) (lf 3326221) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782356) (lf 16912449553) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6376005711) (lf 6778806341)) (node (node (lf 14966579351) (lf 3178813) (lf 14966579351) (lf 14966579351)) (node (lf 105015911276699) (lf 117661971955796) (lf 105015911276699) (lf 105015911276699)) (lf 121510330671253) (lf 16712016041))) (node (node (node (lf 385041) (lf 1728691) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 3219847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933327044768) (lf 68725987057749)) (node (node (lf 117110136316053) (lf 1153061708850118846) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 1572871) (lf 7449468971) (lf 7449468971)) (lf 15637979273) (lf 9371954918371161194654)) (node (node (lf 120409073885339) (lf 3424537) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228276247) (lf 138548666662936) (lf 4228276247) (lf 4228276247)) (lf 16040714439) (lf 127558718357668)) (node (node (lf 8264866511433774596240) (lf 3260747) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11658617006051033448476) (lf 139652339056726) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 122610110881943) (lf 130857656139946)))) (node (node (node (node (lf 1335443) (lf 13503516619794991923246) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 3539287) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9298023808194401697948) (lf 136354877866086) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15101272277)) (node (node (lf 139273) (lf 141303956185305) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 1089553) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8338874188302428700867) (lf 123709890928797)) (node (node (lf 963853893275631750) (lf 17249018081) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879702697) (lf 17046683655) (lf 11879702697) (lf 11879702697)) (lf 129206375243971) (lf 8302034753247350751392)) (node (node (lf 12684861595) (lf 3522857) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184565) (lf 123157382692916) (lf 136902151184565) (lf 136902151184565)) (lf 5839151171) (lf 8781695141208057757862))) (node (node (node (lf 319495) (lf 140203773452463) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 3457381) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 104576584825608357357961290)) (node (node (lf 10134659219) (lf 8255266875) (lf 10134659219) (lf 10134659219)) (node (lf 129204361715875) (lf 14630469637) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 53332690001951)) (node (node (lf 119307280507029) (lf 3482023) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550840499) (lf 14630469649) (lf 12550840499) (lf 12550840499)) (lf 630853) (lf 15772459235)) (node (node (lf 6375596059) (lf 3408183) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124558541550665770) (lf 138550948364346) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 51132995625029) (lf 1908967))) (node (node (node (lf 9887797121271134814212) (lf 1007715) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6912598055) (lf 3309935) (lf 6912598055) (lf 6912598055)) (lf 141300197744801) (lf 990912328639266970)) (node (node (lf 46732801155093) (lf 1720444884831944766) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 139271) (lf 11879686315) (lf 11879686315)) (lf 8486466157489704943750) (lf 123710025162911)) (node (node (lf 7969822190145161560200) (lf 3260687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101716973740197) (lf 92369177608216) (lf 101716973740197) (lf 101716973740197)) (lf 7449731147) (lf 7047258149)) (node (node (lf 53328528793625) (lf 3547567) (lf 53328528793625) (lf 53328528793625)) (node (lf 855787295844221082) (lf 126458065109076) (lf 855787295844221082) (lf 855787295844221082)) (lf 972894631594852500) (lf 7449960547))) (node (node (node (lf 647175) (lf 16712130775) (lf 647175) (lf 647175)) (node (lf 89464347826477860678565896) (lf 3441021) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5033730115) (lf 68725718556749)) (node (node (lf 7822230220957683957892) (lf 141304359002361) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 14362001415) (lf 11879702699) (lf 11879702699)) (lf 1044953874766020804) (lf 1843297)) (node (node (lf 120409073868947) (lf 3195163) (lf 120409073868947) (lf 120409073868947)) (node (lf 1396149973103722518) (lf 12886278184) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1513254010252525584) (lf 61029808365639)) (node (node (lf 1335331) (lf 3260753) (lf 1335331) (lf 1335331)) (node (lf 106115557187741) (lf 128657491050586) (lf 106115557187741) (lf 106115557187741)) (lf 9076798002144061571270) (lf 8389484645))))) (node (node (node (node (node (lf 548871) (lf 8389435469) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 3375445) (lf 6644129827) (lf 6644129827)) (node (lf 139100906021037) (lf 126458870415456) (lf 139100906021037) (lf 139100906021037)) (lf 9076798001593970114710)) (node (node (lf 1302673) (lf 2039929) (lf 1302673) (lf 1302673)) (node (lf 101716705222821) (lf 3383707) (lf 101716705222821) (lf 101716705222821)) (lf 6644359235) (lf 123709890978005)) (node (node (lf 2080579607) (lf 141304358969569) (lf 2080579607) (lf 2080579607)) (node (lf 12819226795) (lf 15033491552) (lf 12819226795) (lf 12819226795)) (lf 1044953874766004360) (lf 1585320401457250336)) (node (node (lf 2214830107) (lf 3277089) (lf 2214830107) (lf 2214830107)) (node (lf 8120639541) (lf 125355600674856) (lf 8120639541) (lf 8120639541)) (lf 15101206735) (lf 13208364209916567371814))) (node (node (node (lf 73733) (lf 17114718439) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 3277149) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341883) (lf 139653681234026) (lf 8523341883) (lf 8523341883)) (lf 136903762026649)) (node (node (lf 1319057) (lf 1153058410315055288) (lf 1319057) (lf 1319057)) (node (lf 58827831894059) (lf 11275378728) (lf 58827831894059) (lf 58827831894059)) (lf 11953868503918561476612) (lf 9298167940976811344076)) (node (node (lf 13745439023113) (lf 3162371) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460905) (lf 11275477032) (lf 12953460905) (lf 12953460905)) (lf 129207314768067) (lf 1859683)) (node (node (lf 12684861589) (lf 3309867) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184553) (lf 138550545711156) (lf 136902151184553) (lf 136902151184553)) (lf 14430150867) (lf 66527500755045))) (node (node (node (lf 1630343) (lf 17248936145) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 3424615) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371810785588751483038) (lf 122610379350227)) (node (node (lf 12013723795) (lf 141304224522429) (lf 12013723795) (lf 12013723795)) (node (lf 1053944578930204834) (lf 15301910628) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12027664488512300269574) (lf 52232909938719)) (node (node (lf 88520954912905) (lf 3211529) (lf 88520954912905) (lf 88520954912905)) (node (lf 837768498751226002) (lf 15302008932) (lf 837768498751226002) (lf 837768498751226002)) (lf 14027432133) (lf 15504007331)) (node (node (lf 10805829783) (lf 3211577) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559987) (lf 15033958496) (lf 105016045559987) (lf 105016045559987)) (lf 1531270608053633044) (lf 16712016101))) (node (node (node (lf 1417349) (lf 679987) (lf 1417349) (lf 1417349)) (node (lf 127005338427555) (lf 3424627) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728433) (lf 68725987057755)) (node (node (lf 99516071190675) (lf 141304358953151) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 10201653272) (lf 12684992677) (lf 12684992677)) (lf 14027382921) (lf 122610245099679)) (node (node (lf 50031738707987) (lf 3277077) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571364) (lf 117657945423896) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027448519) (lf 128108474425509)) (node (node (lf 106113677910169) (lf 3162439) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504365) (lf 119861129461846) (lf 33539064504365) (lf 33539064504365)) (lf 47834326425623) (lf 61030076801067)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438324327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3490133) (lf 12013838499) (lf 12013838499)) (node (lf 139101174472885) (lf 139653010145376) (lf 139101174472885) (lf 139101174472885)) (lf 119311441764505)) (node (node (lf 1433735) (lf 8121024568) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 3506559) (lf 128105521160357) (lf 128105521160357)) (lf 13624713411) (lf 121510733455565)) (node (node (lf 5838725143) (lf 141304358772929) (lf 5838725143) (lf 5838725143)) (node (lf 16040583343) (lf 15436144742) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 141302345490649)) (node (node (lf 2214830101) (lf 3178789) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 138549740404776) (lf 31339638497305) (lf 31339638497305)) (lf 1843409) (lf 131407277777123))) (node (node (node (lf 1122437) (lf 17114718383) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 3408225) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341855) (lf 16711884953)) (node (node (lf 1543675923) (lf 8389615723) (lf 1543675923) (lf 1543675923)) (node (lf 10994736881380318609451) (lf 12483338298) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15369543875) (lf 9298154428528259072156)) (node (node (lf 10330320810210796666888) (lf 3227907) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959857203) (lf 12483436602) (lf 3959857203) (lf 3959857203)) (lf 5436448843) (lf 6778806307)) (node (node (lf 1302559) (lf 3375413) (lf 1302559) (lf 1302559)) (node (lf 1116998273120764072) (lf 117660227125306) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14698602707) (lf 1621361843598311524))) (node (node (node (lf 11342651529) (lf 17248690353) (lf 11342651529) (lf 11342651529)) (node (lf 1368103) (lf 3391851) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 121510733373595)) (node (node (lf 7748434236364146507923) (lf 140754468700348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 368683) (lf 15704563818) (lf 368683) (lf 368683)) (lf 15503777987) (lf 69825364418591)) (node (node (lf 119309428007061) (lf 3244301) (lf 119309428007061) (lf 119309428007061)) (node (lf 29140480991253) (lf 15704662122) (lf 29140480991253) (lf 29140480991253)) (lf 1695823) (lf 1876069)) (node (node (lf 12819095707) (lf 3440955) (lf 12819095707) (lf 12819095707)) (node (lf 103916399648923) (lf 16644571256) (lf 103916399648923) (lf 103916399648923)) (lf 121510599237829) (lf 136904835899561))) (node (node (node (lf 1679533) (lf 2023603) (lf 1679533) (lf 1679533)) (node (lf 1035923583015338118) (lf 3252619) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602264933595545776) (lf 68725718605901)) (node (node (lf 117110136283283) (lf 140204310257855) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 12080701492) (lf 7449485359) (lf 7449485359)) (lf 14027366537) (lf 140202699579551)) (node (node (lf 120407194837147) (lf 3277079) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 126454038577176) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972619) (lf 1044961022799544484)) (node (node (lf 123708011454621) (lf 3162443) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860061) (lf 128657222615126) (lf 68723570860061) (lf 68723570860061)) (lf 1540282755446259734) (lf 131407411765419)))) (node (node (node (node (lf 1204359) (lf 69826438324271) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 3424599) (lf 15235080355) (lf 15235080355)) (node (lf 139100905971869) (lf 138553766936676) (lf 139100905971869) (lf 139100905971869)) (lf 16711885015)) (node (node (lf 1695919) (lf 136905775456473) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 1089543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235342531) (lf 139103053766813)) (node (node (lf 118208171548823) (lf 17249050849) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 16644104312) (lf 106114751783085) (lf 106114751783085)) (lf 120410416455883) (lf 141302345474265)) (node (node (lf 6241624093) (lf 3408169) (lf 6241624093) (lf 6241624093)) (node (lf 11511308765289616048152) (lf 116560312827956) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 5704933443) (lf 135805189808295))) (node (node (node (lf 1105927) (lf 140203773485263) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 3375461) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117051) (lf 52233044189211)) (node (node (lf 1812127763) (lf 8523833435) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 14228168788) (lf 129204227498147) (lf 129204227498147)) (lf 14295867589) (lf 69825498701915)) (node (node (lf 10330428900450345582600) (lf 3350935) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 417827) (lf 14228267092) (lf 417827) (lf 417827)) (lf 6241787981) (lf 7181459523)) (node (node (lf 6375612447) (lf 3506485) (lf 6375612447) (lf 6375612447)) (node (lf 34638710399003) (lf 126456320278586) (lf 34638710399003) (lf 34638710399003)) (lf 14698569875) (lf 15638257893))) (node (node (node (lf 630801) (lf 140753461969072) (lf 630801) (lf 630801)) (node (lf 56628003282983) (lf 3342701) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389089) (lf 999920078253867210)) (node (node (lf 46732801122323) (lf 69826438225983) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 16912523388) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 3162383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363446580124630417428) (lf 16912621692) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449747535) (lf 6778806309)) (node (node (lf 14966841503) (lf 3277117) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 119860995244116) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573217476) (lf 1908905))) (node (node (node (lf 647185) (lf 135255098540210) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 3375485) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602263833815416992) (lf 53332555767837)) (node (node (lf 117110136348821) (lf 1153061708849987774) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 1572999) (lf 4228243495) (lf 4228243495)) (lf 15638143185) (lf 9371954918371161129118)) (node (node (lf 102815008776339) (lf 3490073) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396149973103820838) (lf 139648178307096) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 16040845519) (lf 1892455)) (node (node (lf 8265006124671624773776) (lf 3342667) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11658900734477227884572) (lf 123159932829786) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 135804250415255) (lf 130857655943338)))) (node (node (node (node (lf 1597587) (lf 16040943847) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 3359067) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401632412) (lf 138553901154406) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 136904298930389)) (node (node (lf 270353) (lf 141303956185273) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 1187973) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 139103322218701)) (node (node (lf 963857191877664902) (lf 17249018049) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953460911) (lf 17046757502) (lf 12953460911) (lf 12953460911)) (lf 129207314784459) (lf 9445746397716005191840)) (node (node (lf 14832345243) (lf 3162411) (lf 14832345243) (lf 14832345243)) (node (lf 101716973658265) (lf 125356405981236) (lf 101716973658265) (lf 101716973658265)) (lf 5839151123) (lf 9076843046387410583718))) (node (node (node (lf 581639) (lf 9372022478413690945710) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 3506533) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 104576584825608357357961242)) (node (node (lf 10403094675) (lf 8255135803) (lf 10403094675) (lf 10403094675)) (node (lf 129205167055019) (lf 14630821978) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172895966150788) (lf 69825498701903)) (node (node (lf 119307817394327) (lf 3514795) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170915) (lf 14630920282) (lf 12148170915) (lf 12148170915)) (lf 761933) (lf 15369789635)) (node (node (lf 4228112407) (lf 3424567) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550665754) (lf 139650460008506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 51132995624981) (lf 15638257833))) (node (node (node (lf 1286289) (lf 1007699) (lf 1286289) (lf 1286289)) (node (lf 88859811084653856798556166) (lf 3342703) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557171377) (lf 999919527894007962)) (node (node (lf 46732801187861) (lf 1720444884026638398) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 1187847) (lf 11611234469) (lf 11611234469)) (lf 14027382981) (lf 140202833862863)) (node (node (lf 1269787) (lf 3293455) (lf 1269787) (lf 1269787)) (node (lf 103915996995733) (lf 98966247473176) (lf 103915996995733) (lf 103915996995733)) (lf 6375989319) (lf 57731139018789)) (node (node (lf 53328528777241) (lf 3178821) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295844155546) (lf 128657088397396) (lf 855787295844155546) (lf 855787295844155546)) (lf 990909030104334484) (lf 7449960523))) (node (node (node (lf 385055) (lf 17114783975) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 3473789) (lf 97318121824421) (lf 97318121824421)) (lf 5570601027) (lf 68725718556701)) (node (node (lf 7822230220957885309060) (lf 17249067261) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 14362402902) (lf 11879702695) (lf 11879702695)) (lf 972891882010476680) (lf 53332690051105)) (node (node (lf 837756402579759250) (lf 3244315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1396149972701069334) (lf 116559507521576) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14027448525) (lf 61029808365607)) (node (node (lf 2617548835) (lf 3342673) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472891) (lf 136354072559706) (lf 139101174472891) (lf 139101174472891)) (lf 8191327264458147414166) (lf 7181475917))))))
set_option maxRecDepth 524288 in
private def p2458733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24044644d5990d226bc5438a629aaf1b8c292865e9aab0ffc4654d538962175a6a8c6750b95353e3e18d4d874e22926a5c9af12862a1446c4d49904e23d26a3c6a31191351619384749a8729ec53c4d4190fa184c69fc921114534f667b89ae9a7718344534ccb805a00a46654d39873a229269bc617114534d648f8ab09a6731544d74d31886e313a697c7d519fd34b649c8a449a571adc46e4d298d661802693c7ab111d349637386069a471e9c4474d21880a232a68fc2410ed9347619384769a3316a468c4d1b922a232a68cc6870cb126e64a089b89a2f1f2c3b64d15874e3412689c41100e13446491885a9a1f24fc5074d0d947a29845064d0b86ae34265078d07946a26da682c3270535340e53d8a089a0321f46694cff874222a267ec86b0ed933ee25d877499f30e64120829499ef2a1c5424cf5864e0a52679c6e50c0d33c633388c499df1ca43b14ced99c22292675c3bd1397250c4e54ce9805600a41ab4ce789aa3322672c4c11991338e25d850699c30e741ab8aa899bf1ed44514cdd8c46228a66dc69b1191336626285e90ac61e1266bca1714e22a2a66ac39d19a7247c4524cd189aa1e7a4f5ca6f13d5333e39888688d87166c36184c50bd1333639d8c34999716542e34cc98b4e182c3014cc7904e2162662c08512ae24a44d483149987103c23b4cc1923a228a65fc903197b103c4654cbb910613543e086170f3e21c43014cb99302269652d89a4996f0cbc1f58352996b0cb41c1825906ae1e24659c9af14872a1c5214cb190de21b42ed85dd06d206ac657c54b00e132b60d586ad0a8a1fe2655c40b00e132a645d859510d1329e2a288c8994b169c3068600994704941bc4c998aea3262650c2c10ff5327e13187c30f3d32764148098993721ec43b4c99861e0262647c879120a23ca624c7470045238e4718c09115e303445a8c0f191e31244644c978bd6042c5b54c9590ea0f3c32c4c9385620f7a647c8e3181222bc60688bb17ee1a545a18ac30d2e01c42038c8e992320b447f88f2991f22d46078c8d91fe232a644c10f021a311a640cb6b01ba2e72638c3770f0e31a64e08a4994c22922633c0d10b8931960b683dc91c7238c6348c0e98c7031c43b48e3990230344718c63057e0b0415c8b43160e2b0c45b8c6717ee149c292851f18ca008c04c807102fa0d1434b8c8698d332046068c69190230344688c7118c6238c6408c0d05722d0c561854500e2067c64487ef189223d2640c8e318c60afc16082b916862c1c56188ad1162303c5fb85270a4a147c6328023013201c4640817d068a10fc645c1ab07b9322643788cb11ce0f72643c3dd03ae1962640c8e318c60afc1608b43160e2b0c45688b1181e2fdc2938c81004632160be865898f310d41ee4c73927a28f2636c10b06f1318612c8376988317ac2e288e998f2284a471cac3160e318c16088e318ca2fdc4588c0d116e303c6398c6c91c7318c15f82b916862c1c56188e911c6303c45688b7181a2fdc0bd817d02ea026462d80710fe61a542bb865691c723a45a18b071586238c60688b117ee05ec0be8c6118b61fca471cc6311d20f646398c410fda232c4718876988331cc46588fd1882302a474cc7311d2197c5fb88b7181e22c46068c6d9892232a474cc7318c60afc16082b918da2fdc45b88b1181e303464287f311d2232a642c873119623ac1ee4c8387ba21bc47a4c6d96862c1c561865d1902303c4568c0d18da1a5c0384c7398c60afc1608b43160e2b0c1e88c73181e31a460688b117ee319432f8c818dd61ba404c4c7f927226c41aa4c7d90fe1d0c43b4c7b81ae171263cc943140d31de3b9876b0f9e091262bc00f045a315a639cc6307a20b0415c8b43160e2b0c45688b7181a2fdc204807118db1a5432e8c658b6e16d40114c6396862b0c6328c6d10e221cc1f08c7318c6303c45688b7181a2fdc20484070cba31d634a807098c731cc6328c6d10e60f8c5a18b07087e318a639cc6518da21cc1f083e316862c1c5618c67181e10fc21e80990a3214946394c6d960e2d0c6368c0f18ea31843fa4c7598da303c6328b07158610fc1ef83e306860d1401187f916862b0c293851d18e72fdc4588c0d0812101c0384c6d98ca2c1c56188b717ee1fe42938c6707c231ae1a183450045319e4568c0d0812319a632cb43160e2b0c636819d18d605ec0be8c5b0fea31846078c6718c931ae6358c6d98da05f41a28bf707b622dc6078c71886e2f1a636cb071586316c6388c5d00460d0c6364c7197ee22dc6078ac3160e316c637c8210fe931b61ed87f5039e2d0c583830f013215c46324c6b97ee22c46068c6987fe2f1a633cb43158622b445b8c0d17ee101c28f807098cb2d0c5838ac30ff21fdc3a4874b004605f40bb8bf7116e31846074c638fee318641c88370131317e4ac892d80ba24b44a64927924e003a62ec7490a4e1fe262dc7490e96008a62cc00f18af01744938a731295315654389ba98a7101c4684c518a4a1ba432b4c4f867a0fe41ee4c4d884e236a625c4d50bf931264818bc6988f096c12e8c45801e02144958a7512b1310e4ac808498831fcc39e8c050e8630fe6038c3d8f4e222249dc93b14f930ee248848f0fe530e6131879e986f12d43b94c3589761daa619c0f50bb930c66178c31071609045be4c3187020d9c617c3871729) (q (ReplayFast.packedGroup 6 0x2b8c0308a9f11121e943d687a71c5e2c9c5a5829b1c4a082c5ad824b116a1aec0738023099e140424f85c7140e250c5098a850bd6367c1b9888c9cc30e844524e5f8b26171272ec1dd0e0d225e5a787fd16ae225c72dc91916653906295865e912f225c5a787fd11962d5a44bcb4f0ffa2d5c720889699e722046794e3591fe232244bc89716a62cac1c9888f169e1e9471a8b329c5f02a405287a50f5a0a74593489782461d3c05580a900be2a7c717891110b638f444b87bb0ba203fc07d835f003a007c061874d10ed3966295865c9caf1aec46c4e55866a0de2729c7a51111394640787869c9f0e044464e4d8f5a2222725c59d124d38be7178b4e9c9311d471fc8f110ad026e3ff8e3f0b8a128c04d4e479232234a722c2590f11390e2cb859918b139062078b329c7f172c2e187ff0b2e026a56fc7bb1222229209ac135153726ec543897081372b7c54d809b01aa036c62c4e3d9222232271dc8bd066a21a271cc691119138de40688549c6b02ac05487fd10b624645ab492b94ea24aa62fcc5f010938ce085837a8a231fa429985109c6322245a94e2f8ffa2d5a716c0d906a9357e06e8d5e998f02ac05488ff198d252e4a5805c9c570e044474e29815602a442d4e27942a17b2712c0ab0152209c42a4e239c2e2d3a710c6170c5e2cec5918e1f8b26387606e85c49253130424f8500924f24a44934e1b87ca11ca70cc0dd06a9385e3fe8b469aaf16bc6ab4a5d810a20744af8a2b14b9385643b84991bfe193446442a385460aa431f863d02c6059c287850b18b127be53989ee883b123c2a184be88371074035841a9c2716a432c4e119232351e4658d470825383e394872b183a207c6114e0d915a231453b8943150a3132705c58d10b5344e063811a8827104c6894e098a8e1daa703c82b1c0b099c3cd4e019c021a7c4644e0383de1a8438f4e019192232c3508d129bff329c2944dbd89b636f26fec883004213643cc879f105609a26fdc6170c522fa26fcc54b097d37de41588589beb029c0558b3b1686184c3914df38e761dc26f8c8c91196104463a4def8d6e2ffa6f6c60109ca181a6f5c1c703a611ca63ac69718e937a62b8856510b1379e4168de58b0a21626f1c3a503e2056a6f0c62b0e45377e20783689bbb134c3cc4ddb87ca21cc1b44dd98db21c6a64ec82b1939375e3de879a9bab0c9c2374dd3895e1dc26e8c85b060621426e7c2351b9b1d043b64dc984c20a626e3c20b06cd36f641487989b4712d43b54da184761db26c8c4271b3d34d66d08acc99df0b9c0384cb18746229a49ecad1127a34d41c08cef1b8e32c455483831b2132c643e8ab913362a846d1802d005232c455a85931b7a171a6e3c99b154233bc6d18381114d368e313861b156a2ae46de8d6499df0e044cd8dc5154128f667b8a76927b2b4469a893c94130f94465493d94122aa44cd8aa1005600a46e48ab91b8e373443d8ac9065a0d5c4da89b7127a24fc51e8a0f1b4622ac3d28cef0f9a2b126e6c99b1542372455c8dc7114a229c6d18dbd941a24f451e8dbc9b47189c6d14dcb9042323a6e4c99b1542186c43e8dc9114d34d669a8ad09b93266c5508dc787522ac26dfccd70bd1359e5388a16941336fc4cd8aa1074600ac0138ab11a6a37143d28d671b1a21ec6588ac9156a35945048a0d127224f44cb8a3d19de2b143e78aa504b209e26b3c99b15420e8c6e286271ace2ad26e2c62f1155370e47485e89b832a1c5094d679aca282449c8d66996321bc54d802501ea32c41b482e706d536fe55c887d13362a841d1861b1a6a229a6dec7a50f761f1c5648cef158936ee20a88ca9b731cf443b4db78d16233a6dac3931119363e39e876c8aaf15542ab4d858732351268ec3991a39354601680291aa135e619e83f906cd266e4cd8d8492c30e64193846c926f021449b89609337042c4cd4d7787d60efa670c8730fe9266e55c899b1a6a0e0443e88a50faa3382676ca0914f628ba670c3891549266e55c8d351336184c3068ac1156a2ac4670802d0052172c330867511922b52670ca09141e24e449f89b710fa359c4528ced073a33826b3c9970056009c3d28d791acd33861968aa8933734d455c8101156221f46c68aa9065a266c49e89b519c1266e43e88a3133635dc6c74db3903223626d8c40511a126760be83e2928325044ce499994e226626d7ccf7146d36b649d88c49b5726bc1ab4da980e212f43b94cef805a00ac677493b927626ca6d3c93b1415369639487889b47359455a4da18ffa2b126cfc6bb11b936763768d9b907623ca6ccc4d50f31365e67b8a2c9b2b0c2c04c4d938f76228a2abc55711b136463ea8aa493ab27541fb4d8f8056009c3d28d678fb2359a6c6c39d114d26c653d89b099db00ac0148cec99c300ac0148ce1114d35de43e86171aed362e2c787d710b5362643e8d878faa229251cca7b147136165688d83871a22324bbca3512ed360643e8ca49aff1f4c4514d7d901e1e326bdc4b70bad35de451824f197635da4bdca7312f535e63dd8d7795921f6412c8aa49aeb075c2244d7391ba158c46d4d7187ca23326b7c33d07b935b6042816b12b225f653a897c8a2b145424e4d6b8bd2158446c4d69880a0f726b3c2791549359601680291abd345e1208d169ac7245c4644d61897a01c26afc5930b8d357649e899a9ab7) (ReplayFast.packedGroup 6 0x365e6cb8702946728d45194ea78b4e312a740c01f02fa3902737c8730fe539262cd8e629c7f1ed439d876c98fb22cc1f588c481373a0404d890d1665250e05580a91ca6215204dc66118fa2cec740809b166602ac05480a7128639241c0839d137722345a94943815602a471f8b2b065a2d5c05480a708ea11cc1c083e51cde29dc727894316a626ec43c83a7075223d45938b23104e042c5a5825906f539be05580a9118a22bc7378b4e813731f404d808b010e1a4434d86f29d0331f404d808b010e1be434386fa9a7721f469d4c7d9d023acc63e8ea716ae2d6c35986611d5a2cca740ceb301360e047408b531d7b38a475dc7a511153ae640688569c8b1ca47224e818c1a3a0275bc08715c604ec05e811a9d673acc5a98eb5923e2cca759c09b1d632234757c0a7014a0e041c3838d16562c8c30780f502b93ab645680a9014e11d423b842507ca2374755ca3d11893aa66a18a2e9d4f026c04580870d221a6c37b4ca18e963282752c15f0c7d3a7e0688e9e9d4703bc1b64c7d98fa2cca750c3af01ea0eca74fc49f0bb939c605580a910ad32ce624887698fb018c372805f0db61ab447f80ab0152215c372805f00c61b6c35688ff1ce22d3c05580a9014e2034478882708ea11cc5a5838107ca0ffc207873110b62cbc59587a5065e31f44478b5298fb1e941c087d50f8e2c9c5a3822b04b20d4c65987868137026c74a87a5111231f274ec22b0ec53a6e3f683e29963186c6584e99815602a442a4e978f8e216a74ac0ab01523a4e72d885a9d23185c4544e8f922a2cca746c0dd06ad3a2e12c87869d0321f46bf4e759286298c19688689a5b096443487871a5a2992712c3771c432a2c620ca71137d24e6545889794e2291a385ca8f1a1e170a318c7430fe50d7e05480a70702330c599409b8136018c02f86b10da21aba04dc08b010e026c38586f88137018c02f809b0d621b54357409b813621e447288ef16a602a40538e4f1271026e043870b18821acc571809b112e2d4c3188e210682048444680a9014e02941c0815516660d7c48184769c432cac7448b52912f198444b88fd0fa6229244bc62f166e2cec5918e810b2639ec710478f943628d44e1409b813621dc393808701161c2c379864b18821acc05480a715c62a7c59989030f1e2d2c44b873f0e821cf40118b4f1c4a2d4c3188e7508ee103c5958e89870e223273ac14f028a033a712cb3b166e164c0438ae300be2a7c71283a9073a047c07f80ce9c4b240c05480a708ea11dc4528425086e103c3e78b2f16562c9c12c8383065e38ec1bb8a6514f626f244bce75112e31f63e98b52912f1c2c4818c41110e18c47388b47014e029444b8c4918fa393c0aa4c7d810e2b8c0904c49803a007c3a6478f920621dc3938b371676164c63e873b18922d3c5a38897019e0404712878f11ea10dc59785eb1c763a1e50a8a7b14c93a1612c8b269ceb02ac0528ca9092e12442804ca9815602940458ae300c62a7c26e84bf0a0131265718a9f0e8a3122385c70b18832cdc59d8ca916a6310435986611cea360c5914e758b2602ac05380a502b6055c1c080d11cbe281c4a18a130bd2223c26087a50a0932a6045808700c6017c654870d0df223f43584ca9966e029462080a71cea056c59188a71676164c35986610116021c437887916b61be437d8e630d16284c5ab8943115a281c53b8e5f195239de1f288c49ceb2cec59b86b30cc239dc73a8b229d070d5c4db893f927e283c72f4dc39b86397a73bce771c2a2caa740cb2b1cef0e745994e7394120d5270ac5931cf931060808b3716761acc33080a7014a39cc5958c4116a6385406880dd1646393c0ae4c41966e19843598e731656040459d85931cee2c8c06e8c409cef029c052808715c6048405e815d1ceb0ea45994e73814e02940438ae31ce639d45a9811f0746057273ac1011676164c05580a7014a021c57185eb1426250c50385c3093e047c0ae8381111e1e942834e7382022cec0688e158b26310204dc08b010e018c02f86470d5e1bec35489010136232a654c0d101ba0da4595409b8c8e018c02f86a90e161abc043808b0df6240473a8b3f10ea21c44368b3716761acc33080a9014e39cc73b8b23013624e623a8b328137022c70a8e7f1426250c503809b1c3e2caa04dc593011201842028361165e0b0c3fc8b4f142a24e45328a131286281c2e1849f0ee62d1c3958ca90676200404d4e7f8b26398a73cc32d06a939de59b80a7014a021c5718e791cee39fa73ccb3b014e02940438ae31cfe164c05380a501a239e2739c86d166e2cec2c986b3014e02947398b231d02034473b8e799cbe0d8c503815b1286040473c4e81814e02940438ae31cff055c06481209cef017c54f80c301f939ce73b8b531ce62cac73ec0dd1cbe39ee503810b128639e650985ea9cef0f94599840f16560e34085832d01ba17ac732ce6506a939d6010801d0c8e018c02f86a90db616e2739c8a7089a02240438405088139c605580a91cdf208442b4e6d8b26170a735c6b50e0139a610888769ccf34cc1bc4e659b8226ba542ca85169d24a649485e89cc7042c2f54a858ffa398c5ab4897912e2c8c3178a849cc724447144a85912e2c8c542862b16852a1644b8b23150a186459d4a8596a62d3c44b8b230c4a2cdc2c980d1029e1d3c05580a9014a))) (q (q (ReplayFast.packedGroup 6 0xefa222c1d303ae3292221c4450126110a77bca7d146219ec77b88c49e1f10bc36788dc8d4b0c2416246a18d4a1a8c038428f8d3e1a84038428d851e0a342834f0d86d60d9c0d380fa9e1700d43b84f098faa3982783ca6510d13c163e38bc89e070964638c73118e13c0611a876c9b2b01146ca4eff905e10f447a4efd863a20bc42c4ef9920a3b6a774c031006a177276dc87d0c2e35fa76ac7c70ee93ade2208e998602214a743c30110ad3a162d3860d0bb538ee58b80989c6321e44408bf08933196432d84990a552d3e394872b1835282e71d8e871cc5255e53989569253123c295435f90d23a1c2f4409b806200d42ef405f80be0d7c04d80ab014a1984345869116862cdc2c98e85169638c43d28ec51d322d6c406881f0d762d3c45a88d9151629c45058a171252170a718c9c51c613a164e28e8516a53a7619783529a1b170c68687629cb723f470b4e5790f224144514e29915a395a49fc0dd127e2a0270bc87911e5330e16087f894272a1c50985ec98b7207c3cc4b2f9b4e170a571ca71141529e629387f2947720c447949c58fa63ad471449bf94e228ea02fcb3b1cb62d4c30b805e92eb29c44ba405f81360d7c59d8e5b16a6017c2d7887d0bfa13043008691166e2ccc0438ae30116018c48a8cc3114e228c59583a9074e1e94591811b1a262c9c06e8eed10ee1c9c39e8743168e2d2c1158cb480bf26fc72d8b531676017c031860d0c261ac24dfcb571676396c5a9887d06be16bc04d806100be198430081011d3a3bf459589c514f22cbc2108c7d14fa29c44df8c5b16b6385c21288f712122cca70bc32d06f22ccc1c08909114d316e5978c7d14fa29c44df832d0152029c044808711aa109c225837916660e042364a7986be396c5a9809b167621f42d786010bfa02a40538a9f15c631ac249848d0cbe17741e783d51d6e11b459949c58cc20d7c72d8b5316ae026c59d887d0b5e180474e8efd153e2b8c4e2811510ee316c5a78edb1c2d2716595832d10fa16bc300810101520294044808700c22a7c571808b00c62c8c08d8385018a02f42ee8eff16b622b477c8379137a271453d89dd14f22a4463e88c511b62cbc1f2880d1d023ba476a4ef98116018c77c4eff90fa16bc30080c5003a17f443b8eed0cbe1cf43a187eb049609bc76884e3052e24241d688a89dfb396c5a98efd16753be621284271df22cba77ec87d16663bee48f8d8c9df33a041f188771db31fc432f4e9d8136396c5a980ab014e017c0318ed90d613a5639487a91d39396e59d8e951cb53a9e3058ea69d5f21043f94e5b911a396c04d80ab014e017c0318eaf071a1ac459186150e453bde0c887029deb1cc44078e8a9d6331041bc4e5b9cb6017c0318eb10d613bce4ee89c49d2b394c74a4ef18e7a1daa76ac8770fe61fd429382191da93bbe30887229ddb007c0628e4099c71e9c5a3860b19c53bae45a88da9dd3197c3f883e09dcf1fc41f14ebd84820a4a6fac0cb02fd291e1d2846c86bf026c05580a700be018c1af8a470d523af43574a4786be026c6fa8a4716763a9e4418ea6998f08ac1ab4a47948e2d4c7298cc69d8b23fc738c8271d89331e738869b16862cfc35a859b1bea0d7c05580a51d32331c4068b5b116e23645458a71142e17a4763c4c10a093ae65248a189beb37d45a54e8f868e21da6faca4716a637d4742cc3d168d291e738835f01363a3c5238b5b10f223dc76388a6948f39c434d8b43167e1adc45b8e8f1bea2d1c1af8eb91b262d2c39488d9151629c45238e290f4a1f547424d9390f6364a75cc0ab01523ae2747ce8f1ce13b9649c88d89dc72d2c05580a90ffa215440f8b4e9dc3098c3cd4e7181360d7c02f80631ce21ab2671c7a519c539c605580a71ce13b6676c87229dbf0cf46dc4edd8f6a1e6a76dc7cd19c53b664908b329beb026c055835f014e017c0318df50d5a39c63918e5b92462cca6face5b1bea39c2671c0ab014a338a76bc5090fe53a1674287869dab31ac1614ebd8e46246c5994e97910217f2749c5290ff137d61af809b0156029c02f80631bea1cf474b8b531d7a3a4c3544ed38f9230d275ec9170e453a5e05580a912223a5a749c8890f4a30d26fac0ab015237d43d98e929beb02ac0548089011620fc47f8ec09287169c2fe435f8136250c37e871706be2cec6fa8b530e2e185475e8b229a0f1cec12087b90ee1283e5078d0706a93af61c68ebc9da322044794ecf8f1e0de21afc35f16a6018c02f89430c3e1abc3168b23166e2cfc2cd87170cc23b3c5ad86c51cfa2cac6618b329d9f250c1af8b530c5a2c8c031805f0c3e1abc59b87170136198443c88f7084a2ccc6618b2b070a3b3a661c0a9014e0e746614ecf821603741968e5f06f23b3662a8a069d970de4644837692b7256c0424ec98e761ecc3b5435f9286017c031888d06be1abc310838d16450d7e38b838706be2caa763c8cb089a2cca4a1cb3f00be018c35486ad0c4a250a762c87f11e5250e4a1862316a53ace5188a71142e398a4a1ceb312862d6a761c59b0d6a398a4a1c8ff015602a44a18827169630f45a38ec18f92216a759c5cf0c163aca75fc91910ad3ace5a186b716462cec2cd8ebf14e22a2c7594ebf8156029450b85e90982394c2804eb3916e2ccc6cf84250152029c6da8b2b081e24642394ead810a257452d898703c1) (ReplayFast.packedGroup 6 0x131a264c03f099112a601684a8894f00b42534c9f8e8e327a025c027009515f6051857c809b009c02640e1805203827dec7cd1d213dc616f8f70888b21f42224d55922a3552799c39d1af137e61cc8f329a2700d46fc4ce78086344a26ec88319cd0ca602384dc81f300c407c40fb806203ea07ec03101f907ce0548328814f029c0f941f9814e07e2028c04100a107ee05381fa83eb029c0fa4c99808e326208dc0430235047e021811e823b010c08e426d808a09b2134c04504d10486021812081ff00c407f424d806609320fbc0a703ed09ae022826a84df011413744bf806a12fa125c0330495091e0198246849300cc124424580660912794c0a71e5124a62a18928883b00d420e4f3f8f9e22a2797c233047a0b126f2c1ab0d6232760378422846b3cbc5f08e4f0469145648c8d54846b0c9c11a8afb166e10d479f8bdd193a1efc4298de51e7e2f7411a8f2f17c221bc436886b15f62cdc219843501322adc229888d070e0e345cb8b651af20da40738233047a03c40118071099e12ac28a4fb9809e056a79fcf2f17c23ee479f888c9f6f149432b4f8d8a4a1fe2797c23515f62cdc219843501320c9c48f8f8c9bcb08d457d8b37086610d404c8f2f1f6e0c9c64e87bf1bc9333e26d87a294cb29ec5328cce9f7714943f94fb7864e2f74797823515f62cdc219843501323edc7dc8bdb0f963d527dccc3d17c13ede11a83271e5e2bec59b8433086a02647c6c7d51ea93e262bb856910b13d56429856b10b53cfe79f8bda9e5f3d547978bda9eab247c5f08f3f11193cbe11a891917c63cbc3df8b3715f610d464e843301323d546ee4f538a4a1d0c41987f29e97398c5b24f2f923e2f847c4891f17c23c4e61e8bdc98d714942bc4a51870a31b211ac327046925665308a50846b08d44ac8f2f0f4a3d2a11ac23512b2353c6354959846a256479787a5166e2adc7c683ff07fa0fec5f180711ea63c4a7c6c91f18d72f847278be1166e2bec11a8959193a0c9c23681e716ca0e346354f47809e057211acf2f0f4a2cdc55b8f8d046a0ff41fd80711bab0c9c7a442359f1a2f7479787a515f62cdc55b8dd517c21e9c1938bdb1e2a11bc1d28f4710e608d26eac3a71ba93e36797891f17c22f743d38f8997b63cfc63542358ed61db411a84b9047e01c26dec8831b793c663d28f249e272f6c39d8f109b33220c6cc4c6b911a2f824acc32718d625647974c6b864e3c6211ac76b0eda12bc11a8c6b1e26008a79fc381070e3e2278ccf2f0f4a3cfc23184691e3126ce53889b29e7f247c5f08f3f12463cbc3d28afb166e2adc7c683a507322d946da8b969f6b220c43b4fb38d8a2f5a7bdc23f0ed93cfe48f8be11246393c7978bdd0f4e2f6c23687a515f62cdc55b88550b163ecc7bd823f10e601c40f68f3e949f29ec5274f7b88da21547d9823f00e207b47bd84ef0ed53ece14e84ef0ee93ec60cc84709a9f21ec6a74faf90fe23d27d4c87911e925663d28852929b22b47ce8815010a256453a894d100a200c02e4f8d90aa0c9c2c2846d1f1a21cc1ee8f3f038a013c04c826505353e367c682650f3a139c14d4f8d9f1a02644378fa89f1b1e6c3cc8f6d09a6133c7c64fad8fe63eae2a1876a9f5307141ee4fa783a20f727d2c2b907b5255e4ab80849f4714643f94fa187fe32327cfc8810db623da7cec67b07e623127cdc2fb05f20dda7ccc42f1f2f1b0446e4f9581b20fcc1aa4f93832a0d527c6c09918d63e341ee495380ba28ac4a94f918d8a3e3e2cd85e89f1b05dc0114f8b8cce2f5a7c4cf33172d3e1e43c88a49f0b072c23a4f83865a042c1c2837b0f1e17ba7c0c4930fe53dfe48f8d869efb12cc3b54f7b9e7e11b414d83431e5209bc18283de9ef3247c3ea8f249e972cdc55b8f4a9eef1ca45ed4f73864e1f5c429492b9256003a7a3cf4708e53cbe79783a71c562f827afc76b09721ac27aac7431ea1338667083da93c729bc4f14f31857e0f6a797c3271e5e3ccc5cb8f5516ca0e143e88f5f166e2adc23783fd07f601c425c888f17c23c9c435876a9e5f3d545b28f2f1e622f824f0c9fb14ea2782797cf551ee621bc7af8afb166e2adc43d87d9115618a4193846f08ea0fe41fe83fb1e5207d41f180931ee23cbc14a4f559ebe3d547bac7d91b893dce1938f72942f29c450b85ea9ee73dcc5b28f5f08de0fe45cb83851b0e223c5f04f739eaa1f647ac4f71841a092a7b7c04f02a93b1e2bd8ec69edb085410983da9ed721cc39e8741058a0f6a7b4c4e10ed53d9e40684c10f313d96027862f02b53d8e0858b649ec3093c14a4f5f923e3d527aeccd71cc53d6e39f8f349eb318bc4544f5785be0f6a7aac88917c13d4e40f8f518ffa2f7a7a7c25b0e6a1e1a7a6c4b90ee91dbe11a876e9e970ff41fd80711e93162c42d4f479e520f727a2c80f11b13d0e15c83de9e830b041ed45ff90da17fa79fc3dd1e5211b279ec4cd0c053cee1c2888a9d2321f47484f39870e222a79bc87d11513cd6257876a9e6709046bc4f31871a222a797c21304dd3cb626685fc9e571b9447d4f29838a06640fa4f278f9e2292792c32710a53c8e3ec8e909e43148c3f94f1f8b0a215278ec59b17ad3c6e491858f10b13c6659b8ab708da0ff41fd80711e2f162c42a4f158b1e216a789c17107b93c4625c876a9967033465949e794e6279a652c335084e)) (q (ReplayFast.packedGroup 6 0x3a7406f80d707ca0f9c49788cd129e198482a49f58b2a198c4fa8a15145e17a42f587010e0624f40d983830146154c01f822b0b2a41b4396872f20ca281c50889dd137218fc31e8e9d02c6059c297903ea0cb1cbc3968729007e397c06b9064a0db028c1158595065e280450188691446343c4dc863f0c7a397c74e81630a5e03741f3906b83c241a649a898693eb198c2ca832f1a06287c5108ccb0b86397c31f863d0e521cb4397872b094a037c06e80d702ca419c2f48dc1145a1c04381855103c2144c4fa8986a0cf00fc2ac90658992003c4f65063845616545fa8be920b62ae657e8b3915720cbc51090590e520e045f6906190f6417e3e088a4a0bb409c6018bf717062f9c1c1859304562cf45808abd20b2416e5448fe4a0b30cbc68189b114420d5c74e872d0e5e037c06b83e7124e252c82bc67320ab12942e15007a00e23e4406902f17c22e3460a8bff17762e9445f8595065e23dc43f8c1d0e521ea469650538a26414649789f2a09f1ca4510504d87222232825cb9d20932e6c35a8b98a08f2f645eb86b517a94116394872b207a1ad4821cc071062302281ecbef10622fb2803d027208240ac8178be115a2302c58a8c1517fe2eec5f88ba50cc61654197900715162a245478ae31402287c519903d1cbd3a0e06e8e82a08330ac8068888a07f0f9c62c503d8e5a1cbc31f87030162062406e892702ca40ee4c181e0a073165433187010e06155c4a8898703c2061c0c7863f0b8a2b8c511503792fa310a81ac7010af62142819c3911c9a2e7a818cb7d07222e52817c88d205b0e2c1c38b78a05722e445b8bb0a04f409c8148bf70d8a2fa2814c6b70d762f9a813cc0f17ea1ad46015025866a0dda811c2b30fed4086605866717fd407e2b485730a0940767fb84970c05406e27584f110a9406653087fd14d5405e07b840d06d1405608585eea0270e341c58b5ca02321b42ea848f0cb9403e60786671805403660c87ad1721402e184830d0439402613387a2a00f2eec7f28c2aa00b3054801c7fd1845400616087f49fff1f243b54ffd8ade1fca7fdc7bd0f313fe645988af17713fde02380430c053fd60ea811e9fe73f945b04ff18ae60ca27f7c8b1115e2ff2728c7311ca13fb6604866717f93fae7f28baa9fd307440bf4fe7984e1ff460c4f0b80663c2a7f2c42711b9391660c8b911c8a30827f1c0930df13f86019803106d53f7e3a586f5867e21da378c6f5012a1bc27eec091011a1be27edc8b3115a2efa7ecc5ab0e9221da7ebc85f10c217ac7eac78f06f53f4e25b84fe9fa312b427f4fcf83aa04827e6c7450f313f2e1b4836f067e091a7e4c4f502b93f1e10489c09f8b042c5b44f719e0e1ab42eb4f078bba06a42eb4e01868216b443b4dfd916222cc5d84c9f85ba1fd258fca350cce29c257dc01d06822bea58dc06d02fd2c5e019803106dd2c4e02380450f452c3e394825914421e24585c5e706f52b5e1068ad6960f1cf43fa876d04322b5a581c22b196d2bfe32487f295f703bc57bc36b06d20b9c1234af38c462bbe3e088a895d7149c24e4ae78c462b863e688a895af0b7c1224a9f8e8a37f254cc91b1c01008e55d802294f72adc53d4a75956629d2539cad714e529c65618a7094df2b4c5374a6d95b629b2535cacf14d529a65558a6894cf2a8c5334a639596298a530cac714c1296e5538a5a949b2abc5264a35957e28d254ac87b193d026654f809894572a745154041805e010201bca97006d276e01289da950f00cc7b84051805e0142025c09d0095013604e804c809700e4025404d8072013204cca990131006e00d80988033006404c4017802e0262011caff004529ee57d802294eb2bdc0114a739636008a538cb07004529be58b802294db2c7c0114a6b9626008a534caef0045299e573802294c72c3c0114a619616008a52dcaeb004529365798022946b2c0c0114a2b95c2008a047c08f004502360468022808f011c0114045808a008a020c041004500de01b802293b72a5401140918122008a021c043004501764ed805c801f276c007496993b625a2042ca2b010924ce515893292a3296c4a8493594b624d2498ca5b126127f652d89fc93eb296c4fa495f94de257a497ca6f125d28965378a4c932329bc4c8496d94de25b24b2ca6f12c92526537894893e329d44f849a194ea26824c4ca731311276653989d8933f29cc4cf4a0194e22802510ca7b1e0d257653d895c943f29ec51049cd94f627324c6ca87131927765438a1e92ab27744aa49d393ba274a4bcc9dd12f1286e51a8a24940b28d450d420994c20822434ca6d10d1280e53588689403299c434498d94c621a24c5ca6910d1169650285a4931328042d2495f94061692104c98b041125764c4820892ab2634104408592be02124a8c95d010901764aa805c929f253c02e493592a20172007c935001d24ce499800e926324c4007492f925e003a151c8bd054537f600d8dfc991300ec6444c47807a311a7e1c88d181532ce0658cb29ddb16dc7764e818b6e3a027e0c9191be13eb639e8fac9f7f22e46c84d7d8e6235f27bac3ab1ee9352643f8d489a9b1f3c6a64f6587563d926b4c33d1ad1381e3a38e069c07246c70141118076044218ac0a10629078604f81e083c7027c0f140e38052038a626c8b9189908be015822e84bf00f412f44c7807e) (ReplayFast.packedGroup 6 0x2fe255cc87920960cbc212900717e62e045f38be91cb608ac2ca8663208a2ae44c689bd140e416a803c32f084a164c80386b5157a2c0459e8b83180208ac8215007865e10945828c0d15822d045c290071cb608ac4de9033131a281c4d7906f0b86128c8204483890622fc45e8b83173630045fe90632107396c187883713ea10ec5e249f5967e006c00b80191469120e24189f52105421651985e920ff40f438049f593ea2dfc5cb907da09a2f824fac9f520f32fc45c0904d173127d62ac89f516f239345d249f593ea41b65c19063a09a2ffa4fac9f51d122e324fad04d13e927be60e904d171115665c28c0b209a2e72241c48317b6305c5628b87161230145cf8beb17f2396c331832f0b2627bc6818a1f144217142e1863d0916035c29885590bd2370451687010aa2418a832c4a9001e27922acc6630b8614c42e280d709162c24562855920ca304441887e3182527be2c9832f0cc62d145848ac5142a28bc2f485eb0e021c0c2a981b320da2634501898b140e286c2e285c30c7a035c23d85350952277c4f78957124e144c12a8221054a0822836c6630e02154c5848ac5090e40f450389dd0c7e18f40b3852f20c7418c832c7350e62414a831cec5182140f624385530b8a170c06b853520c5120e212848316fe2f5c5ea8b9717c6166c1978e5b207a28844de838306ee09647628bdca07b1ca43958bdd10622f7a241c879084a120c5f98b8117ce2e645f48e5b045616541978663157226f482d8a07131a1ca4395903ca0b7171406e8b670c5e229c45183810f8231845f64483884a164c2418abd16022cf45c18b9b180208ac19790439cb6410c4c68869140e26bc83785c309460e0c83682511de60dda821c7290e562fec4188bfc8907164c43c84252086416c5d38e5b101a419424184c9866a2882241cb2915da2aa43318593142a28bc52285e90bd61c0438185530992281c68789dd0c7e18f40b18167090614bc83e8a02a0cb1ca43958ba110622e8a264caed155217142e180af024a063c2518b5f01c218bc4b188a313ce249c3d28f4f0991416e331859310f2221c19789f5171e396c8328a2114060d7c4de8a2f1a1e1c042a9905aa0cb1ca43958b8910622e2a82dcae9154a2c942c985c50b8603742518b5d0c5e229c45183810f823b2c5c450438b2610945828c0d15822d045c28b9d1cb608ac1979007137a28542f49033140621a46878a1b137241bc31e848320830e0c1bb825120d940ce394872b208527ce813905b207227cc82088dd15162a245478ae31ace28cc8329079210642142cd85e90bd641fc5bf903317c141fe50f8ccb0cc6171431e85c30e021c0c0c780af090614c4051907ea10b2fc48198b80a10730548198b86a0ff00fc83f5081865e288283ccb8317fe40ce819888ca0cb2e1460590331f85416e8138bb3175a2efc5568af1176a2e4c5d88baf0cc640ac46e905b0b2a2a2c6818a1f1ace39b472f863f0c7a128c06f80d7210127ce813903920ca2f945ed8ab515f22f5c5ea8b9717c623742cd832f15162a246b38a01143e1cb4397872b1192198431f863d02ce24bc4f987590bd1419681c902720ca2fac5fa8b8117ce2e645f488dd0456165455c8a88a0e70ea44535065a072164c8328c0317ee2fe455e8b01167a2e0c5cd88dd04562a241c19058a0cb164c8328ac5161230145cf8c190cc60cbc46e8a8b15122b8c6b38a01143e170c72f85e9090e18f429880d720f141962c9906517522e745548aed165223743318a8b15122a3c5718d67143e28cc2e18e5f0bd217ac31e8703094a128c0c780af20fd4196443906511ba303c4fa8b90a0cb0cbc2c98a8b15122b8c6b38a01143e332c2f490070cc618f42ac9064a00f30345c2822b20e50eee80383bb206f21e447b43bba04e0eec5d98bad177e2ab45788b2d176a2e4c5d88baf0cc640ac2ca905b1a06287c2e18e5f0c7e18f425180df01ae42045028dc1151e28b446e88d90e0606d42ae82fb206e05a2840c5e90bd641ec0dc8a2102d20cc4497897ea0b72eb45d98bb10b2a40ac3318b2d15e228545178a890bd217ac380870311ba23642a981b305f624dc4a889ff1302120431f8a2315c6170c252857c890306cc05b818702d10eee81c902709022ea45cb8b9d173e2aa45768b2917362e64331859520b6340c50f85c30c7e18f425284a302ca058c0b3907f0bd2281454788dd11b210a41dd855d18862884397892aa0ff156483d8a2120fb0cec49789f3129e2004289507b8e521cbc8335039917222fc6014481865e409c2408be517b62f545f18bd70b362be459a8ab520b6287c510872d0e5e1cac46486610c7e18f40b28167125624bc4f987590bd2281454788dd11b210a42ae8c428eb31564299851289030cbc8138759158a2c245a28c0518322fac5fc86630b36416c6818a1f1442170c72f863f0c7a120406e80d702ca14c481c85e920f31564831c4a913be279c4938735099140e65028dc1151e28b446e84292071417667b8fe48eb30cbc813905d0b2a418c5c28b91164a2a94574866320b6340c51085c30e521d645c4905920e321ec838507794422a22831c22b0b2a409c443906313ea303c606907320b541d6653849d0a962322839cb4115822c141978d0313622884394872d0e5e301c43d906d20e30e0482f506f8cc22322836c32f06ae)))) (q (q (q (ReplayFast.packedGroup 6 0xa8c31f863d02c6059c0b2850b0a1a24bc4a7895b07ce10a41de455393de154a55cc6b3020236024f7c9ef208927ce2d1892e93df27cc4f780af1572414484490c18722424e3d6888aa0b71d8c621853d1259414682d86b720a1416e81c848320b630a48608c1ea0b7416c84990c18c1a364a85fc60d10fa228a85ecb49161a317a842c22b1d3d27ce4f98c2c9d3f28e44d887631d3e0d5a4f7c0af210a27bc35990bd170a302c5ce83911d4e349c60350bd93de1acc84280af217a1adc5c18b9b17fe0e447538d2717f542f64f786b3210a02bc6158b9117520e447538d27184142ee39b90b98b422882846c25704a631124f7c9ef211a30b2858c57b0e0142365ad8adb1c222f4a671c73b0f6630d24f7d085015e40e44f78ba7171e427439d87b3217127be4f78ba5111a423481849ef93de416c444888d0f56338c8188aa71c2127be85889ef0e7642e675384dd1b3215dc0ea86f6a16f127c3b550b58722222a858c7b3216142ce1f3822706a542c63d2888918394216057860d10fa35c63e388a2877729245468c4c876f35c41aa40afa072409c1dd874f076e02bc5f18c01181a2e9c58c8ad517e630b4331832f20f33f94836c59315162a3c5718d67210a2802057c0af20da30ac5c8904d175141b60579079015e41b4857cb79174a41fe1c5888ca0db409c057906d20fe42b65c28c0b07223f0a83fc32f0e9e40e4332859b15162a3c5718d67140228cc2f4803f215a22341c88b7f154a41fa856c03f17c22b4483fc66320fd419e39e87f31192232c6539096815f409c81c80af181e2fd45f28c031752198c2c9832f0f8e428c61390670e620d7c510898d098228545178a070bd61c0438185c50b8615ec092849f09fa42ae3178b76a0cf0cbc5fa8be50b26303c3318ad9184221ec45290a716ee037472f8a071b8227744c685e90bd618f439b8739020a419a853c3a917a540fe4e78a2305460ef2057d027207202bc5ea8be717322fa42ca832f0cc61f1c8518bef1fca2a2c5448a0112d3287c3f1863c815f1d3c81390390f8e428c81f8ba3172e2e745cd85930cc63f945458a89151e2b8c6b38a1f146617142e185e90bd618f431f8703015e11ec2858163024a12a4070896913c940fe19790a3204e40e4853859b207e302484a8c070e7621ec4528fe5151631046b385e909821e7c12783812153109c81250a7865e2f5c5fe8593212a2fec43d88a5070242945b480dd1fca2a2c57189b30b8e0d5c24f821f1be542961d48bc4a07f0cbc85190272072166c81f909509062e2a851c73d1192232c3b5854b212f06ac354503fa04e40e484b859b110e1d3c2f485eb098224f481f873b10f6423c3cf830d04d2082c3b6503f807e0cbc5ee8663207e3f92850ccd711b1427e06e90638cc6171281fca8b151e2b8c5008a3320fd0ede1dd90272072418c1db8c01174e2fcc5c78c2d0b3640fa84ec483183d40fe3e38fe509062a2c60f8d6710f6398c451862716e9120e7f284270706096424143b793e60edc81f44839c4240921dbc3b70905426e3e3876c967f109c6304b3b875222aa1dbd027167640e41db8b3ea13305ac071896512fd1d662138378876f0edc3ac50958e62203c5108a8911b10ede1db87272129425e5028a8f1fc942563e38c34876f166c19788870b760d7c510898d140628545178a89135e286c2f588dd127a0edc10f9090a1272b2c5a58d471795424625d8ed4a11f1cec3da887b0f3142365958aab1a8d422e8178b8ca0b7416c5e74665a0723f921ddc6f1076a0eec3329089982e2f245638b471a8d421e7318b6c8ccb1bc41da83bb0cca418e8318ba7210730a48268b8e96772aec59d5063a0c640fa825c42b0852317a59fcabf167e412a831c75920c641345e75063a09a416e5698b531a8d1996813866515762fcc59dcb3b1a8e2f0a332c66520a32afc59f8c012097351c5e246658aa61994822d03f174d410e5458335140140fe5958aab1a8e2e52819c16718b119963328ab9971e1d665538b271a8e2df2332c32f0b36221c81c8ab90cca40cc6168d9f15161d645005033865e166c81f8a21151240ca81fc8870eb240ce46e89f28eb31cac397872d0b362a2c5448d67143e17a42f5863f0c7a00fc49e816720a21d62332c32f0b3616ec332898d140628b44d78a050ab240cc2f546658cca19a4330822b0b361ca4396872f11922c645aa8ad5185a307c6cf887b15162f4482089b31ace2dd42f5838f020a40fc74e50418c4e41ca819c887127a08ac197859b0cd219941c18e63021a3a741ab80e307ce25944a743b7837e156401f842911b215844a8895712ce261c819863f0e06058c1db5033865e19a4332894b07ce0d6474e80af071e038a55ccab9084e30b255cc42713e50ede1db81e1071e3a724f9cadb16b6351c5e945598146027c3834553981a120e5618b431a8e2f1a1ddc3bb084a27cc2418b7b176a2e4c5de8553209a2eea2a9cbb10aa622ec6e58bb88aa7396c2ac8bad176216542a989fd865a28822a9ce5b0ab22ec45d98baf0d6a2eb42ca8663142a28bc2f485eb0e021c0c1968553175a2ec42ca8bb30cc626345018a071436170c31f84a5090226044fe857c8ab31ca43958bb710622ee2241c483208e401c55c904b20da156435a8bf1209a2e0255ccab9117e22f4600908317f9401e6028beb0d6a) (ReplayFast.packedGroup 6 0x17a483684870ce6252c1bb8251021a249a59bc99704ed25be24180af12de22e45e988b916b525be4b78b369ae318bc6b850f78b262fd282eca0f1cbd2d6e5ad8adb1be12cde5ad8adb1be22f4a4b7c96f20ba43dc5c68b37206143de82e896f072243dc5e750fb8c321354301505d92de43ec82e42ef85de0be413b50fb911a43de5698b531be1439e4ab8c431296433c25285caa0bb25bc82844a18b2e12842e1505b8aae1c02828c88d179d25be873838321ce414482d90fb20ba1b0435f86bb11ae0cbc46588c921ee0f942088661138a26bc63a8c551396009454b8a9d077e0ef417a895112b625bc1bc8377016e0444128892f0b2e41ca82ec8cb07ca3a7482e89aea1f741441da880d1196232434b841905ca1f4c42950f98c2e364a871ccf71fd5416e10f822b20b6232c4648411138a31d401a8ed5158d416e115880d076a232c464869708320b945e487c710a5414682d90511899416e62690e721c61aec35f86c1065e2a2c4d9905b21ef232c46483e5082227141aa8c7501ba43d655d90891545416e54589b321062a244e68227044200ac197863321ea10a45988af512b6310c46583e506aa035c82d90eb125d43d654589b321062a244e68c41065e18cc46583e506aa0efc06b80dd02d625fc4b6811106f1438e87388d9151626cc85990f521c542261d4887d211143d621588d9151227345458c41065e232c1f283bf21e706e41bc50e3884e18cc87388d915162a244e689b321060cbc67488cb07ca3a741aa83bf01ae03740b5897f130225ec4c181e121e610444e290e3044208ac10f8a8b13660cbc6748035152e2b1c497859714021c9c3b950f3951e28cc59889350ce61c0a878c62f1b2543be2ac906b0e0543b63e388a4a1d7165c39b8a00a1d31d2c15b87f4a1cf2cdc5be50e58b2617aa871cc75119143860858b5ca1ab164c5005083865e0fa406f8354966f2a9c5938df0890702bc24188b921aa30b2241c0af09062cdc84150df839611ca86ec01b002e011286dc35503120efa52ecf9b14b9416e4be89a1055a0f0c058816a9f931cf43b94e9f8e761ecc3b64ca384561ca440d905a8d0b10444654483815e18cc59b8be3171e30b42d484830d661aec5f9860d217e360408086850f8e305a342c7a507060cbc115842706f226f474f87290f76307a241cb8f07061a1460b8fe517c60cbc5458c4119462fcc5e8842709060de460f887b2082042c5ba4ca3a17e1ed484e4685971e0e0c7f28b8f17c62f44115832f15162a3c4d98c4114663a741ab83e907ce1a1421380d103b6328c5ba8627075217747e488aa8d0b2b545aa87030e0e14dc02e8a290d09328e1978ca2a1ab38e45f24b379c722cda868c2f51ad92cde55b8b371be22f0284cc0b12131154e2b789288547367c86a83be815f40e42a980af175242bc5cb8b9d1736198c2ca82a3173e435c19a90d0a1af2e745cd86b71fc943465458ae31402170c393906f893e414e3e3876a85470cd435b8aed15523f94331859515162a245478ae31402287c51985c30e5a1cbc395863f0c7a1c0425281670aa2414a057c2a3215a154c1518bd917ee16545c28c0d015e43448698b6b01ba435c4db8d0f20de171286cc7b50ed5434e43e90d2a1af0cbc73950d593a62a42869c61b114e0ea45e350d190fa0e041c788a70c362daa1dbc5c50cc20eda833c49f0b8d0a8e2a980af20720a8c5c88c0320ce4134615505984564162833cbe50cc616545c8832f20ce30643328b77071e342c70e821f140e2634393909a8ccb21f4332506790fa0cbc115907316ee199630d90a7114d0a8e2a980af20720a8c8338664a19f19dc339892ca19b0e44859c32f216543161ab85c190c617043b15067a09a0a8a332d0390cca2f8c6008c290d6e419c7f250898c36229a833c87d0d6e198c2ca8ad516320cbc5458a89151e2b8c5008a1f1466387431e863f16ea058c0b381650c3642248624665a072419c33286b71db62ffa865c87d0c3635c2864c221044e390a852d0a5114d41ce1c78d0b81ba342c70e5067951e28cc5448a1f15162b8c19783b520e62f845688b1517fe165433186b71402387431f863d0e4e058c0b381650a12422460a87e31846419c46588c90ff206ac17083090d520b0c2a5820d0ee54226245872b0e5e24ac007898513ee0784382852f0aa2144a839d0890d6e41ca863c87d1a6d4226844907397ae41cc5fc90c390fa185c6b850a38b2e1664493507390fa2a2c571832f178a428c43188c90cc238745b4861b20e5428e115887d15162a245108617136626fc45188a70f4a0e043b185c106ad422643e8a8b15c6422486190c70b2a198c70e90c50c362dc48518b6ca18b228c45390c507522db43da848316dd431624190c4a18f2f6c5ef90a38f8e428a861c87d15162b8c30b832f1146229c86185950cc6425470e90c507522db43da8b6ea18b2f243da8bcaa1872f6c3da848317b9422643e90890702185c45350898456414654589b314123a72151cb8f0546422a822c73b0f663662151cb830d6e2dfc331859515d22a94592832f05462e2c5be9045140e277467b898d0c7e18f446e88d902ce05942458429101a1574833895b170e1cbc497504590fa414445383a92089414630d90458b8a27be06e8b5c85472ba45528b25065e3f945458a891402273450f90bb0e72)) (q (ReplayFast.packedGroup 6 0x26444d38981045e05ac3fe807f0559434686d8ae9164a0cbc1f586c10d7e44ac53e8a771366272c67b8355077e0ef446d80b121a144ae35d8b810d6631f4330888d171a399e43e860d217e175c27189428fcf0ed47ed83830fcd34a62b7821f0df20874049826c92bf006453747e79a5216a4319832f07d6436c88c81b114fa29dc4d989cb19ee33a474e90b306aa2c0c1df83bd1b3e236c46e822101620bd4360816b12fe26044b289a501c60ab440787e71402257c003912716722d145a487b5217d06c686d832f07d631f433c91091cce23745458a89151e26cc4e68a3319d20efc2ac81b09ccf31f43308887065e0fac35d8e6722562ce443e860d1d0a2d6c0688c7e9ccf24f47338ce8a2571b041f5910918fa19e486d832f224a24d4001803b13020de40b589bd139a0efa86dc32f07d6436a88cc633065e0fac88c8a7d14ee26cc4e58cf719d23a748598355077e0ef46cf88db11ba088405882f50d8205ac4bf898112ca269407182ad0fce28044af8007224e36d45a851198c660cbc1f58c7d0cf2442488c912d22563a24568512d91ba2a2c5448a8f136627345198ce9077e06c649690d313f602040d8857d0e0d44ae892907d911a2c52694d07d07060cbc1f58d2921b73e7453e8a771366272c86d4d29966a2ad4319832f07d634a446e8a8b151226cc6208d43139a0de463e83bf037219e48694d2995f22cd455a8633065e1aec892912717aa350c6948b64a2533e7449d8f94a24f1afc360832f07d6449453e8a771366272c67b8355077e0ef446d80d321a1449635f86c1065e0fac63e8679221224b44a98c4314aa449446d8a8b151226cc4e690d3077d449619783eb102e0bd41de880b139e26cc5815109865e442288fc92d223e310a891c32510b544864078c1ca23f1afc25085570cf241ac383511d8fca0ab24cdc029004e266c099511b902a0ab288cc88d16a1445e4db89770265445625d85d6a2273a74859910f84423162882c4b50bad434e19790b306aa24d4058898102d5416e057905b181e2e44332c3830cc942b60da87028ccb19d463e8a7d13662b8c19783eb076a3f6c4468e9d06aa2c0c615821f01ba30645bb866517ea164c7368a01093e1c9c3e68770a0b70cbc05783eb076a3f6c213905b15822d045c290ad220a01fc869838f178e2dac8448be90b261b3c88788dca1a70cbc1f5911311ba2a2c54489b31ace350c4e6835518fa0efc06e85bf03722dac2f590d317d1444e19783eb037a1b3c1df8be9139e26cc1aa80dd2217434c5b55105a15a2e14319910b07062d04560832f07d6444488288daa2230cbc1f5881710360bd46048c07077a1d0c3dd89cf13663a74581821f0eda3012885cb850c66442a887ca8b151228046a189cd18fa0ef433e867f0fca081c1678953134e0ab2885cb0515822d041c1910aa21b0cbc53e8a77136628044e583bf077a081c3f382ad00b2089c0b580d706b1442e19783eb220e35cc882ca8b151226cc6a189cd210642cc63e83bf0cfa44144bd894aa20f0cbc1f5895112ae26048838c7d0cfa19fc4a59109a1660b3c675cceb135d441e1978a7d14ee26cc4e59105077d416e19783eb0cea31f453b89cb19ee0efc1de88db11ba0bd482c867518fa29dc67b88dd0d7e1b0446d83eb065e272c1de82f5077e2a045198a7d13662b8c6a186331aa231ec82d8b2515d22544621898102d6037c1ac85c5040243f282dc38320b5440606f8358a0b72b8c63d88dd0d82236c17a8d9f13660cbc74e908321660d5411080dd20b634a488050598d7e1b04845863320b14416197908306aa035c0b550598cea31f453e89b315c60cbc1f58d5120b20e4458a8b51188625f463d816b01be0d642e2822121f931ee2cc8c7aa0b319d463e8a7d15c635445408a3314ee33dc4d9832f07d6223474e908321660d5458a8b510442035c82c4d6b8d9a35aa881c5610bd136fe3668dbf1b65440657e8b3920b1416e5908ae520b3120c250c6bf20b5120e4ab84a1188502be057848320b143fe3de8d98a0b32e9c82c8b948943252c250892aa19f1cbc396892aa0b32cac5558df0890f1aec8724483815e120c6068487178d25be39d873d180e203c60446ff8f92214a243cb43158637c2241c0af090625bc5c78c2d090e2dd46da8c2901ba0e3c45c8ad516aa2c64197905906aa26bc4db89cb19ee343c37f8221044e3f9436086bf219e310c21483bd05ea236a867d0cf1c3a43f62cb859912551bfe06e832f071e18cc6da8c2920b20d544db8977135e33dc4e588b916aa2c6421383bf077a367c46e88db037a0bd45f986b30d7e16bc43e8c4312fa1bfc0988101213b185c30046ff837a077c37f816b0b3241ca82cc8b920b2109c84e8bf30d76164c7aecf5d1b3d427611590c3182d41661c780dd065e0d5c4db8d0f135e33dc62a83e707d222e456a8b551632109c46e88db0d821afc1bc83771f36040c12889571886256c497894b219e12826c8c2130585121e5c78383090e2f42694c5af10fa186c5ad4487971e223461488b90752121c1158c1721122fcc35d87c7114a21ec84e44879a52121c74e4d29911a30a44d78cf7117242246c88bf2890f2e3c446848718512d6e4de8a8906f223740808d28890f0f9c1f488b915aa2d5458c832f21122fcc35d8593084e23745458a891882359c50090590bd6) (ReplayFast.packedGroup 6 0x33a845c1d10cb941a60cd80bf01f1416e0cd85de9fcb096460e4fc3967e2fea7c9c32f1f25120e40684829f270fa47c94e6791723f92716c91916611546057908b209a1542541c03b007a0dfa2a8c551185119e619783e91c59154648c8bce89070a7c3fa41b992322bd2057c3b5015e3f6c0dc8ba916f22e742418b970cf22e6c333855121ae2a2c5448a8f188228cc7334551890615445cb4679837202bc1da8fdb1752120c5cb8b2915522e745bc86331f862a0c5458a89151e31044e68a331cce19e433d8335084e0fb44a5897b20d20e2482d8378a0d30cd421383ed16be189c83443ed87da0b3c1de506996be41a41d48b94a0d319e45548b290cf6252c4bd8427066a229c43d8ba104b20dfc82dc0b711860efa807c8191e9d399e6a188c507da0fbc8078e6720b62e642138335071231b282dc87d0c1a229c1c08427204a09646c98ba09ccf2e545948aa916be42248208b9910f60cd42138ba104b20dfc08787030e02078429c9068950706e405783b51fb62ea42418b971f8616a45ce8a831fca198435986bb1cce2e62541c483172e2e745418a7d18823f94807c6b30d762e6443e860d1b02229c08083810eb30cd43ac4a839fca2a0c6264551974a2de42a888889f8706e48574e4981da06b2666c8dd085210ac462870109420fb429c8c5e8ccb0e5444646378f921db22a8c7a50f5a1eac5cf8ccd1741120e5948aa9173a19d42418b9b0d6e165486b8a8b15122a3c6a18a1f1466231431f863d05b614cc1f783b900ba28044fb848b0fc6144c2a8870089072de424183890c6e2e945ce867516522aa45af8b951c922a2c5448a8f15c6359c6a18a33118a0fb41f7908917321aec2c986649c932e7431b8b95084e2d7c5d28d9f21122e62541c8c507da0fbc5414637a05a120e5ce888d174a109c2418a771a8633dc6cf8b990b5e21f419a861716b5120e5ce8b79111a2e94213867516522bb455488c507da0fbc31b848311ba2a2c5478ae3188228cc38187010a72252c19a8379204a049412890a30b892c1e5958017003600645344483973a2de44468ba50c6e19d446283ef07da109c5948aed15521b0435f83351506236c5458ae318820de4812810304a209542414a83973a1aec5cc887d0b5e1afc3608b2915da2aa44068a83188624b44038803173e2e8c3e3873d160e21da541c80d1036205c5d08ba30e86261e3dd8d988c6f2d7c33a88c507de0fb42138b29155218dc5cc86bb0b26367c5458a8f15c6359c51986659cda17ac381853d126a261c0d981e08c6f42245ca41b9815e06e431b8b9107062e443328be5201e31f453e8d671366300c19783eb06aa2c0c0688c19111a30ac8698a8316ee1f1c85f8e4917e92a0e868886d20822f4a332c665181d18de0dc83b5015e3f6c54183830c6d3e2e33a8f8a8c6f06e405783b51fb618dc541cb851706109c6f7463783720cbc05783eb076a3f6c82d8bf7084e3f0c4d789b9139633dc54183bf11ba18dc63e4fc3884e3f0c8528bd9065e0fac1da8fdb1d3a42cc1aa8b03043e08840688c05219629dc67b88dd21a71f1c85f9026a1972fdc5a08ac1160a0cbc1f583b51fb631f429f86610ce2253c742902717d223742cd8a8b151228044e68727077e1db40b387b5125e1ccc60350a597ee0cbc1f583b51fb619ac63e8a7d14ee26cc67b835511ba037488590269be712ec6f9505b83720ed40578fdb084e436c6f78abd16022cf44468bff20b626bc4dc8cf71506449446e505b9bde2cf45808abd21b6416c19783eb1d3a42cc581822117f242945b4912711ba2a2c5448d43139a31f40d883bf077a14fc2c8895321a628044d3807f223942966f790a514ee33dc6cf90cb17cd42963138def036221b4852503b8ab212843818957031e40ea495d12901a624aa888c5a70bb924ae35b84a10e02310c496892b0a5e168431e5109834a0572883c88d17fd416e19783eb084e37bc55e8b01167a2f5c33a8c7d14ee272c67b83bd11b623746b982f50d82441a6f7c6670d6e31f451e88dc98e719d463e8a7719ee22346f788dc95bb144c4fb805d15ba003a3f3c55d091631120dcc7e717220e0c63940b7837202dc0b54c73a0b61f9c5f285a917220cbc05783eb111a30ac6398a7d13660d545818c1901a22f943118d3aa1a3189c69dc4bb0bb931ce5f28b910b52223461583eb18fa34ec4da8c7317ca188c33085d7093e44546c98c191d2a30826b6c7290f521d8a69dc661065e0d54694c0d1144f188c2ed47e7a0b618cc1da80af1fb61f9c5c2842707062d045608b05065e0fac4468c0b144e29f453b89b3139633dc1aa83bf11b623746b98189016244440de8d6c944f0cbc1f58c7d0a7e4424340818d032a0efc1aa89b3139d1a063408935144d1f9e82d8633065e02bc1f583b51fb6109c3f38b7f164a2a942d490d1070234ec46e8a8b151226cc6a189cd18fa3e741df83bd0cc219e40af829f059e253c4b2899122562e346949011870a2d72694c5a90c4e229c2ed85d710d621bc43d887d202203440748e130cba296c6948358a2570e4c8958888a25b006452d512b859e44b40718359040244aa896c00901620d64895c75d045d34ee1c086bb170240b469d8b8ca1a32a94592832f07d6436c86888dd15162a244d98d43139a3a741aa8c7d077e0ef41668201016219e44a78953126a))) (q (q (ReplayFast.packedGroup 6 0x479455151d582ba05640e381f6a39f004400a801323aa29cc00a8013002229d448a91cf119547ae1ce8ab2a3d328848f3ca151cc547961d48ab2a3c7025c22051d5a3aa019403488c110ea1ac43118ee8a3c30e9c55951d5a3aa2aca8efc0df23bb12948ecc4a318b1475648f91d4a3af1dcc56351d5957621d404d8ab70022004c00a91d514e62b0c33a859310de0cac8ec83e523ae2aac19e839d155e22944598015002600443e687c1158e298c39488c523b7263453b51d7958621d404d8ab70022004c00a91d514e6476433a8abb10de0d241a383cf078e475c56d88f723b61acc1d48e1514cd476e43a809b156e2aec4378031005e0054034801111ee23d43598fcf0aee3854551815503ce026437988391cb1476633a8abb10de00c40178015002600448ed8a69068e476456d843711ee23d43598fcf0aee385455183a902aa11bc0f383030131476e1ce8b16a3b32aec8ebc6bb0cea3854551886f075218bc45351d5956624548e788cca3a715bc32e51cf802600448e751d18d5223228e7c40f07fe0d1a8e6c8750c1a3ba28e5c0150026004408583791386281473190e50b3629ec71c8a34a393072c0fb51578c12455a8e3c3a3238b03d41b451c38bda3ae43c451c18fa6141a24ac4950ace0ca28dfc4c3098a31128dec415082e01c2657c8cb1192105420b8cae99df232c464876d035633ba8d8cef310d1429e2ca909e85db46c424f832d10f6308443e8bf507020bb460c90a716ee042c5e983a71722096425d837b17ca26f42c980dd1a06171a8ddc58f0a090bb61c0887b10fa2fd48d8849f236e0bb28dcc48d065139162c787248d731ae480a42ed98421ca43a7832d16b22c745c8825904561ea46b68a371482290c62a89411c8a1e1c1bd8279098a3e6c087810b05d946c685391b0a36b0de463fcc7f137946c6436889b16ee46c443e8bf502160cb443d8c21070246d44d78c5506f609645c891b7874e2f4a8dac32d113221ac1c08357043e1dc45e98c19074e08ac5c851b387ba0b841f151b181a203742ee8be4a35f0bc410282aaa35b21941a951ab8396029a8d4c531094d469e45988e317652d0e5a18019002e29c28d2c72f0662280262bc22518ad316e3a18c5aa3471cbc1988a20a3430fac33583551a1217128cfc39b1af146760e6811aa3371d143a38a6aa3330de417b837aa32f034c19983549ac3176c2ee81ab1ac132ae80b8caaa32b013c2815193896e44728c8c0190036010a8c7c1f102b946363e48cfaa3171b246d95189903e1e6a8c3c031006a17828c2c325048937662c38dd8a307216c8c0c2e30ed945fe3628bea9b5726346d5517d8b1a1c928bdc32508e545e62ca863ea2ef0c9442b517584020b341565173840608ba8b8c0dd026545be4909040a22f00a4013893d19d2445c550516d9a1e280a8b5c72b140145a60f8871ea2cf164c5bf516597861b145e25161a2c2310a8b1c5a90d0e176a8b0d0cf1319337e43d8cdea2bf41dc46d515d8e7224ba701c9c51c05456e1158278959f380c5fe8acf1be1380e54c873d1c0545660188035156e1a6c2f051578b4e176a8a9c68b1191380e01980350ee52afe7018011157e1a2c2d791530cb207ac0bf5155807e00ec2f642ed92ae2514025427d84fa09e41768314a2a71a2c368871ea2a301744ff5101865e0fa4880514f87222f3a8a6c88b179d452e5e58ea7178544f606e8cc69897184462550af815e44f4857891f17292bbe43d8aeea29319ec1f788c4a15f44f485751478e7a30d28a2c2592049450e39a82530f0d450632c90690bbd44f605781b1172244f45e9513f8e6e202a89ed04d123e30aa89dc91517a544e64a4894ea26f16542e1513582be0f0a893c737125d449648c8bd2a23b169c30585d6a21b183c2ed50b38bba21c43b945518b521a442ed41b1815e15440d8891f178d081e103911c950718bc57041b183621544057891f16f906c685983eb0aa222e419780af0362109c6f7891f178219d463e8a7d14ee31044e58cf7077e23746b988db037a2a0c598832f14ee272c1de82f5077e29f44d99137010a254462189a7130244342cc90fd02d60884880493b927631f286dc38f1c31426649d8354836342cc1f5855111720cbc2dd9125226a1adc36084272252449c1c190db036229f453b89b313960d5484c83bea24f1adc45c838f224e06c2894c5a70b52409a893c8b9065e0e3c89486b707d629f44d9913716622bd489351359172109c6f788dd1512350c5e285a9226944de014802b06b13aa663e8ea90e0144d61c181b09e6f186c79b5133875244be43d912ea263164c2f4512f8c5e2bba895c617189544962a8891f015d2bce43d8af2a2332774516510b8e522802868c6b7178942ce2a880af2166247c5e850b38aa22444057508b9fd2197282cc623222940ee74290691c2540be2b6852a9257422c32b45518aa240bc5c68383125531ce74f8c1c9257302c1f588b9065e24ac2138be118e619d463e8a77139633dc1df83bd11b6416446e492b96a22c545688c0b171a0fac45c832f21a22ffc81086b71bde31f4215842914fa29dc54089b313ba33dc5198cb706aa42cc110892b2075416617a9058a1a322e421390db0b7622e421391188cd319a486850d798461cac60a4ce599ca1e12869c74b10ed43460b1863ea197287c32250a583a2) (ReplayFast.packedGroup 6 0xedc5338463004621f445383a7015d118e5578427066a1aec8e543b7806200bc00883a9211205740ac81e70241016648a8ac30026004400a921b14d20cd456d8059154643d42c98463137a340c4d883b688c72b6c1d489152436109c19a802f00660de41bb8101049e488468d8465052602ba02cc9150026004400a921b14d20cd473989150026004400a8a351172109c19a8b17135e33dc62a89cb06f20ddc083810b0206008c43e85af10ee1c9c4c68a090b2e22e454e8a97004a0efc1de820505e243f44988933188626044d386bf016e238402c911a8137004c0088015243629a448a8aaf1172109c19a846301361dec2dc86130c5a2afc55d8a67146a042c06e8db706f20f9463f45b98026004400a921b14d2026c23189150b72299c06e8b1f1406263468789af06aa0f9490888cc963f004c0088015122a2c7c5358e03158e1ca46c98aca963f1cac3988ac719be2b2a55fcaaf084e0cd400a80130022184c3168abb14ce1b148e545b9875216e23bdc09b122a005400980110b2616540118a350c261b4455f409b802a004c0088a7b0c3e456204ccaaf00ce026c3bd809915551dee00a80130022118c903846307d62b6c2138335002a004c008877b0c26187c3168abb156e299c08580dd23691dee4908adb084e173400a801300220e9c1d48a670fa60054009801114b624842318335006a35044518abb10d6042c3b58379158e26f44d88b028b9b1f4c45545b9806200bc8c74463806200bc1c08385070e2a8c569844d8c5a463a04dc06715b62abc45c8427066a2a7454b801500260044561809914d237bc1f58a35013631f47068a7d14ee26cc6208cf713963e646cf8d73077e0ef417a8c4312fa4874569844d070a247c87a444d86aa0de40c480b68137005400980110cea026c2d48a7a81332c5c018801500260044019921706d6393c5374067962e019c0188015002600440198f0b08c616e453985cd084a23ac21b8439087623bc16180990ef62aac1b5844d06d91dee008801500261ba451a86ed1576166c36f8b1f0ade15cc55788b30d66361c1f5877b0fee29aa3bdc335153a2a5c012903f188228041bb87270e62093c3d18aca8b9b24340088013002a3c2c2e68a6f1fc2473a2e6c879121223d22dccf0b120616e47f08ad31f52118c0088f0b239a3f3c2dc8fe115a6004c00a921b14d20e145519221120648645538d4f070200bc019843904de116c14945b99e16118c8e68abb00223f3c48186b3002a004c90d8a69065a488c537877b0b2221b447a8425087210ec04c86e90b7217345338ecf82163b3c73145cd806200bc91588cd0b9a056422b8156a45700c40178451089a0552911c0130022005490d8a69065a473455d89030d660194034887911ea109421c843b01321ba436f91cb1546410491086a908a223328e6c903110247323bdc90308c63c2c3bd8425239f473c47a477b8026004400a921b14d20cb448186b3162e473c43b88f50e4e10dc21c843b155e026437685730dd22aec51a88bf0b3621a41af8ef306ee223c12787a50ef61e8456544639e16118a8e7d1cf111d468648688f29c2f16548d04463921a004c008801508c629a46c38e16a43f21b44794d8787020e1c1c18ad3154e21e46c34e17921a223470b8ad2a15b1af48565215821e17aa231cb17006200cc1b5836d08c6113447c4f0b9e16485400a80130022488c90f43f5926a275c1fa4463962e00c4019836b08c60db28e7c01500260044435887f239e298a914cf3914dd489e3758656a39f00d401991cea44b1b8447b522388760054009801110f2242447b86b30dde07540e58abb2442299c7318a1d1de6042c017801500260044019921714d20cb41c2837b049e488c55383a70fb20a62911c259104e2b2a910c031005e0ea40aa51a181ba468290bcb17006200cc90b52159e16488490a843b121a23da910c0150026004443c921f94de48767f0888ca42b005400980110dd61bbc90a521b962e00c4019840f06d93f8658b8381070e3f8290ccb1707020e0c7f0cfe11555485e1ce836aa42b28d42cd8abaa4270fe41ed4f97917210ac7cb5211802a004c00886610d1628d42ca85c4a41f246c46545378a6a14dc7364197832e064c72f520d8c321802905c91b119948164648a7291af22b454e8a97004a235c17d8ef7240a1c0a8ebc2bf0fe9026e00a80130022198433a809b14f5473e3d391d68b7b218c54e8a97004a19f433f85bd0ec620241118e42962f473c1c08b16a413207c87f47559a0628843aa85c2962f00540098011162e481e4468a6ea40b06d462f5203911229ba900c8290f3547ce017803323e547ae0eb81d107bd473e55980150026004458b8a6f005e00cc446888907161e948f98aa69e1720bc4168098962f3c2c555833d23d62c5c8e7806700ca244448f841ea39f3b6c8e751ff8c2636364908d8ca3d73c2c8f58aaaa3fb1e648fdc79f105609a28fcc72d0e5e249a8f2ca0f0b95478630d83ab114d3c2e3e98f0aa39b23d437786ed08720262785c8731e162b1c8e791cd156e21bc01a802f002a004c00886170a0622a426084d514c6478406e91e4a3c31ca400a80130022478452d91f784561ea465a51f590121cb43978c58a3e70c9c14e51cf90de473c8f8c91d23d947be31488a29ccb164c06e8e651cc547b63148d7ea3cb)) (q (ReplayFast.packedGroup 6 0xdb2055c5270cad018e03180ab16ae017c59989191191388e0ee8702892f125c1944b2b82fa0f82055c0ab00c71d040318b530e76223405480a5011209bc1c58387164e2ccc75e8b2a8157018c5a98b470156388a654c14f01fd02ae3a180aa831f063c5a5d1510af92a164fd857c815730f45a5406380c62d1c39e873b0f8e02ac05480890116215442d8905107d018e75a8623150a1d3c75a80ab014a018c93786170fa632a424b8500a4cf18bc31180fe9d6b3ad49334a858e861eec542526f892212fa936c17d0cb949ae1378296a4d3225c745526790d635fa932c93911b5498e3d58888a0ef28844de8c6c98c7166c83b8db68193032463147a190d61e82930c15b02ba02f4090525f81ea176a92ec76310ca0d5a92dc5052372141a7e7c87f1f9d2c2e4338b0aa4b30cf41b384038802100c03852578f4a363a92ac86b0fe9494e43783dd07c606ac1708070a4a30e841d18050a49f0144280524d94362a3a924c5a72491492e3a08772a49318342eb49f38b4227ca867ca1f116e18f48bc88dd0aba06ec058818905f625444ad8c43130224bc867816906762882923c8c9051e491620388caa35b26fc4d991ad0ec5490e2c7861d0e3549063df923f84ca1e6a91ec91f247a11c40f28070a47b247c192846ea4771bbc91cc43b11ed48de21c88f4a46b24246a751ff90fa47fa919c919064e216a529c9d314a548c63439156a45f163c4918724a45b2acc19b892ea457017452b880aa3a716a48e98e12a4472c8c00c801b002e299a2dcc32d0b71125628384950a0548860d380f8a43b32bc1bb837904b2042c5b74caf97da45145d74011802232ba655c011195546f600891bca32300448c84d478022351a677c01119dd35860088d60a1bb004486e4da9802236a2047c011011d3f760088fdc811b004404640438022010a048c0110121011600880449fef00447fb40478022011a589c01116254076008901c8d430044350428f80220a3a786c0111e1938460088e109be300446f844138022104a7e0c0111f8131d60088c7498ef004463b4071802201c290dc1ab033e0f7a90cc8b70d8a236290bc62501f148463128156a40f150c29451f3833a05fa8e8c69b1ac5473e16f82c2a39b068423951cb834a07d28dac40f04053af61cc8ebca31f1d0c43f87a2a30f0da41b683a1048d456644187a29533004454c4c578d761c02114c4a50946315a111c729044606dc11442d58bda157c2f54229a11a310c13b82d5125906de12b82ef0f0d04c608485eb036e04c2111c2290446316288dc22506620d5a888c6291b25443e3148066a1eb1f54455503f8faa330249dc93b196d3f863a1883523ad3f3e41888f49f5323fc47a4f9b8b361ad42f44f0b87e603641ad4ee98d9a36ca73dc1eb08e939ce238884d08d9380e2cd8e029c9f203c7754e038d8a17aa6fdc58710a136de45b86c511b9361e47f88f6963f166c35a85ea962f19d47364adb922a2292569c5930bd92b2e32b8ac78aee1fca561c8370dd223ea55fc1b5036e237255dc8fb108223da55bc8af11892ace19c85991441155638485550af92abe0e883e29557198438d4aa7915e2992551c66b1162231254ec9111b252a6e2ca866b0b892a5e48e8d92802300445594a0f887a0f6a4ebc67518f924ce307911091af157c3c248cd857e1fea3f3c30f08911dee15f843d07c516f6113910e80d31f0c454402f894624ba012c7d50759005606e8a0f1c3d004e48988c8802300540098011004a1f9c569802f1aaa29ca018c5951c3e1b1473d402f8026004400a87e715a600bc0188a7a80cb28546b38d43143e2a2c01ac8c507ca0262018c8c10b7a188c0328035006201a42ee91870b521ab22dec0350062187c49085dd10da35fa019c13315360dea017c7e715a600bc563803500663b52017c0130022005401980250fce2b4c7998a69065a00bc52089b90b7a296c1c1822b06ae03743bd402f8fce2b4c017877b954617361d4862f00cf247c2e6402f8026004400a8033004a1f9c5698f3314d2019c56d802f159621ec46687c10ffa29ac40f87430ef61fd2466c3a70f8647ca017c02f154e16f61d387d523e500be39480dd070a22b41968035005e08ac12c87a9196a0d5c4048807098226d44d789b713661f4c5248c55131a28cc281878706ee16f42c98dfb1032235a3f3c025162e00c40198e8915560fe41b6477b857e207c231c2690f350fde40a8956838310bc1bc81c111b90ede0588168820f10bc08383788407246446540af940621a468789b90b8e0d5c3af888e813716a42ef40998d6e22dc46e863f084a057c1ee405987ee24d44eb40258132009400a8013002229bc53980130022005490d8e8914d100960088013002a02645398aaf00ce2b6c48a921b14d2026c5618059015e0e142318023004a29ec30685a71dd100961c286b71172109c19a8a9d152e009433185951c3a342c5038cf718aa27744c688e106f218f41018f9b020e040c3f340af80ce2b6c0088013002a0264539809b00b218cc48a806500d22a8c1db862723a101660088013002a0264539921b14d2245402c838507062a8c7ba8aa680b300440098015013229cc48a806715b6026c51a8e39156e486c5348aaf015e016406e862f154516e6394835e815f004c0088015013229cc90d891500ce2b6c04d8ac3155e) (ReplayFast.packedGroup 6 0x17e02f923ca4a3017c928525380be494a92cc05f24b1493e02f924ea48f017c923401180be00428dec05f23792b3e02f8ace9a8f017c6a34cef80be33ba6b0c05f1ac136a602f8da88033017c00c401780be005a00dc05f00351a8602f86a0851f017c1474e1180be38426f8c05f1be12a6602f8a988827017c2094fc180be3f0263ac05f18e9014602f80509933017c64c407180be01c29b1c2db07e94d862cb8599188d4d7e3de882909a61aaa9aec05f0116005c00d8019008e1aaa9adc05f0d261a3c038535990ea16ac2d6836b0466010a655c0f519554d5e173824a92bf017c00d895e9c77017c37486eb1c754d562fd8ff4a6a70964603535190d630d29a7c91d1db5100e02f84029957017c8e2836b19560b9c9a6c1ab083d3f2e078839b1f9544b602f801b22594d2e2b885af0cbe33cc32b9349833e4b3a9a3d3470c02169c2d980faa68f02f408d4fa783ae3e9a4eac38304b21ea4394822b0ec628dc5208a4318aa25044dc92830f120ddc1bd81b704ee0d4c1ab8561037e0b4c0c9895713a94d1643788730f3e3f341868268a687007c00e84bf00de092a9a0c05f0d321a74038533f92724a0a99ec68f0cb94cee99c8c2d1162300a99cc8ad116e300299bc7f90fe60c241615335823a0762999c05f0032005c00d8a4ca65b1fcc99687f6a66321ac47687f2a65f20843f987f711ea4cb63a5932b860e0b0a994c05f0d2a46f4465532783520da2774c05f122a37c229bca8b14621aec4568e290cea3e64774881b0e023bdc4628c430a6e0b6c496532580be3c44677406990f601a2991c3a7123e43d2852c87310e2075485253218ada124c294531f8042148c1624cd18f8a334298ec345068629a298dc83d11f54c6608081191732121c66b8c4ca59f073496753178f6e1e6a98ac17507c14c4e15c87f4a6231e9c5d0530f89a217f2920c7d724814c364918f24a61707c43915309933e252a8dfd1bf14410ede321863d037a0eda983c82d11e54c1621d8439160d4c0e02f9177051d4c0608c808ca5ff074c0674b4b8cea1aec2c988ad15162a245478ae31ace350c5198e6d1cbe17a44628c57094a064c262880916954a1e94392fd80be0a4402852fb87563d1a97cca8918994bde213833506fd4bd6089808ca5e70b740f947118e22215a978c52f0af94bbe05c8168a5db098c14c52eb8c2617f2974c42725cf2884972ca8911c14b8e2b988cea5c30b9c1ed52df80be1f4c2c7862900ce1c6c1d483a700a24704282848d1a254b763fe8ba2a5b70cd45c952d98a8a14aa96bcbb504562dea96ac1d308814b4e32f8657033e05fa968c06b0d614b3e062817ea323017c00b91909f173e2c5ec866b17ed4b3620e865f0cae067c965c54b0d614b262518ecaa58f069c21152c58b260d7c43484c509863bcc76552c3860e1fd2960c6ed106e23ca95fc83911e931fe63f8c6ca57b017c00c801b002e29ca95dc3292573140c2828547097d4ade24f8502a56b013c14e5241809e0a6a916c30d0117017c045503d90422fba587c7a9161d4076431903c83630d240d84e65865a39923d0c86b20391e7602f819b00e11aae3d0879c8d4f1a9c03686aaa23f22b488f51bf90ca48b2114c02b0451452601f91be87db22cc1f650c9805643226f7c8b31bdd06c646a81b0a12b22d484a508d807a423270bc32f1c2d39961c28e649d5b027c75650bd959242f283dc8b3229119a645f86688917122c83d50bb917642ea8e7c5771ff94076438901c9b3b22046ce51a9905649028c5c8b7231543ee44190faa0131d1c8044ca591723292661c74b1985463e418918ea33b11f48d442ed90f20bb2103c2cf040d36461828d90a33708348e750dd818a46726eec7432335365624f84fc96a7140c2b38506968f017c00c80170036298a593c05f0032005c00d8a74938b37744ddc05f002e006c00c8b12919f017c6ca408b8032437202fc05f138a2d4a044c3ff119d021e33a8d0a80c7087c24f877480bf022c044808700be3a24583405f938a2d4c4dd805f168e018c3e88b2680c727145a989bb00be2d1c0318d1f164f0e2c59352b38cea42dc73652b184d21e7a957c34310ed4ab635b86670e014aae1c38354a553007407c52a79d7a38a2952c7c719a94a8e3be8e28a54303741c28354a53f1afc6d9529d81ea4a6e1cf836aa53321fc43b52979616398a94ac7b510f622a2949c91f16754a461068246a51f18942ed4cf38b5e33ca771c01d01f938be1cf862501ea3d1a35cc4c50d71375e410890d16af10dc47a435b8ec20d6a599c32d06f52c8e43f88271bad02964f284a680c30ffc468405f81160224043805f160e27145a98db51646222402f89c516a62ccc3a780610f4a1eb459383a5014a38ba02fc05f16ae27145a98889187a1e9477149bb938a26ea02fcb33081e1d3c02f88d094a30cb4528528d803e03e2945c93911bd4a2675588daa50f47048dc8504814b02941255285848e0d9a941c7290f0d02a65458d6721c9029605480a5053a082c14d5281853a0a6c105824aa4ff1aec636878f20290be617c8c42a4fb23740df85eaa4f719fc4624ed79dae18f293cc7b5114949de3aa84a8a4eb16d443b527395ae426a881c1090d9e17aa2b1c563220535ae6e08cf71ad532162db8c84a4e308ec1b651519516236275eca8b15c642dc2e14eb581f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e1c6088c131c9e24e477a508ba83a519a6b1c021003a358c4388765097e1074036908b0cad358e3e48d62a8d342bca188bbaa8c33f6c45c8bbca8bb0c3c9614d639c5613b42788021097e1074a2f806d28ba01bc00e801902fe0c3c32d87f328c2197443685af0df2358c3ec824d1b1a110a6b1cd6328c9519e9878c2ca8cb1e949ce54639246215aa16cb4f0d661e94a168763146e33dc46e8bd2a85b50b460c5461803a05fc32d801906020c3c4758856a8bb5174a2fc1d7039e196aa2ec01d0032233c0bf83070cba21d410e545b812a516604b844aa88f066c0bf4e2ba88e16a47158095003a474ca2bc17f0336515627885da9aef0cbc6bb5453842a21daa23c7c9288d51465ef873117b94d4e9a98b84a89f16bc74b544d88262342a25cbaf0b262eb2a24c4f109c617f2a23ce2b012e0254010801d097e1074036817f26fa112aa0ad41517b54df6374865a9c57025c1a1937d23a60f5c71587410ed21f2c3d9941e9c571f4c715540d969e1d8c3fe8ba304562e2a715d37d23a60f2c46887a51c5615bc661939d911250ca987c8ad116a309222ac45908aa215a8e2c39b238938ae9be91d307962344a06817507ae16a43d286570a2e15b429285710aca01c427887bd0fae38ac38d8923273a08dca1f4e2b80e223441a1849f261e23441a18e2b064a221473482e89c57249442b82e3286638aca1fc891286550e63fe8bcc9c5738ac92c5433984630543fe8c28a61f2d3c04b8095003a109498785ff0bb621ac08d826d01ea0874a1d821f2862308c60a8c1d0ec636bc7275431a05a222aa16cb4f288e2224890d1211845508e609880f182150368e981750b52025401086e92872145c2b6856509e213d43eb8e97281a242c38d540d80e210dc0fb85db1d424984834823724b14df63e987c926f922468188890a6fb0d0c04b8021093e1e9425f841d00da01bc2a38cc30f7a1f5ca19887128724df436985770ca25034126820d1b620f841fc942ea81b0d0c1da8097003a508c468942d28614df6010841d28721e9424f84bf00da1ef43eb943310e2330c5a7842526fa196ca0683d7101a50fc10f9435286e5074a23c8db288b2a2c4df94438ec651064448c14a87f0d0ca1ec097283d50ee7f38c2ca8731ba4416940ca867330c32e865707961b8c3749432a86f22246145435911230aaa19c343076a00744689431110a39a4a16543193aa40164449004a85f07cc4928856a85b025c04a836d01f6467c224538987424e22a15c3a106cd275660b8b1916aa307c5c78ba7065a2752a14cc2d17e61aec6065419a8322faaa13cc070d762fb2a12c7471935508e1a183c9283d508645a8ee4969f2d3c60987311821507e136821ca83b22b44578c26a8372fc435d8c0aa8331aec6025417910a21daa0ac67518094df6a09851726f9504e32d83cb11a150464de888916e629445f8540f8cea2f1a6cdc87f1b35503632b85a9097e151c271857888131024038540b9106180aa04c2591c65501e00d8017035206ac446886f07020e1c1b48a68a80b01c4a01c51f0fe54c562019314a80307340628120a7ff307c3358bfaa7fb01b40378420a7f7248c98540ab8b6a02aa9fcc24107320dba9e6c019279945f6491917ca7ef0c9c3df829aa52f28544de9296a7eb16a48e989290cb94fce73685c30b2a2f9a9f8c4ab0a02150424e460580e24e6430252ed84664bb29f7c2b70ff14fb62a593989bc3163c6f053eb906223ea9f4c877067e0d0402353e790e60daa9f2c2410f721db29f1c60f24bd4f86307893301ea176c2a586a1237a4f7e11e836e926703d4499503382c640ca9eec30b04d148969128bee9f5320bc7d453db896a1cfc3b5530f8c164c3a9ecc5dd1e0e03e2387c70f0e1a175a9ebcbe31ea33d445ed53d586360a4a9e7c4d9008d4f2e9e593cea7a748b43cf53d189b21e8a9e7c1d70aee0c3c9e6c017003629b29e5c57703ae0c3c00c53c9905220ac8c853c78af621629e2c991129d4f0e3fe8c10a783209c48688f8a77f149c99b53bd89b2136c00b8046a777006c00b801900454ee64a2804ca76f014428253b5906e23ea9d9c071097a175a9d8c7470e8a010a9d7cf0d01f601ac12353ad8c424d042ed53ab84760daa9d4c825274f0c7442a40599c2a3a3473286750cee19cc1168058a74b164c1af53a38fee1fcc10d82c287ef205c1fb53a1887623d2302c0f106d117fe2ff8604a73f19ac321539d80e24e6e42682e8a73310342058070a72b4e5432c53978b52384c9cac65702ea147c0384ecb988228043998ecaa727247c76d494390fa18344a14fa5880e3e929c8c38d16c546ae39291ab0e354e3e45e88bb17614e3631187d31cad4e2e43d87c115b53b964078ee51ca14e26119836699b7244c66d5387922a351a9c2c23b0ee548963fe8beaa43f2434436921f105e20b400c843b24490af615e8018a43f21b490f88f503ae1b7c21c8018a707240c6a35381907a23d2425c84b0e3d4dfe1fe83fb00e14df6468937b88124de62038070a6ef142c62f537590e21fd29b9c8cb080e1a829b8c7fd17e54dbe1b38ea106d94db63fe8beea6d7245c923532b87ae4caa9b4c823104a005a9b3d3670e921d2c52d53678fe61fe41848823225933c63198dfd19e14a3e074928ea6cb4d945c387ab18214d963d387ad171148f660b87ad171d) (ReplayFast.packedGroup 6 0x1a3403854c597c6164c5f954bb90de0cfc1a08ff6a3cb2eec5d283eb23c952c657194b0a9730e6c1b354ad97c22eec6118bf1183a2e942c98e6d0e620cbc8b651e597c22eec5c68b73174a03741c7832f23c94fe69fc88c518522e9c6da8b74a7f329dc67b888911b630aa985c1a903560db28e7cbaf02162d827c6d39927f137c618788f2888f1f24223445788ae11643914903920637c222ac90f2615112e2bb801a888f111c22984550c9252a40eb8f8d26b613b40eb844b03ae23ac478917708813e362a58d1324de473c00d4455a972111c22984f109ea13b4a5685d5095a52ec22a445d856e00643a58f8c88ab1a1c2d487a50fa61ef43eb888508aa209422581cf0cbe1faca62946888ab110c343935b0b5243a48bb845508ba0574a63808d15f651a2a64c8891775531e225945d2952023c08f88730c9e033aa62ce011fbe0232a61c3eb17295306067808ca977114c22384ed09ea13c42a58821187612fc2ea869126b643a4a5d94bf921a45daa5dc821191e1f5c3d294bb08824b540e481570766023457d914da29a52f68188bcea9771f5c41087a5060e0c04a2e88570e96023ca098afb070245328a2cc4111162eec5c69145183952e627185af2972220437284f10bf952e622384532972075c32494a9089552e62d7844709c613c42fe85ff10d6074ca2e844aa8cf4e641b44e87861e3a1a223c453088e1a44a3354598bfe4b3c32f5445a57a422600d8019002e406275fc095039e24a432f444788a6152c24f841d09c613b4689926f003e16d4278945f28ce1a2c32f81d72972111c75f94590df13afe43e860310ee339c22189152111111ea5c81d718ea511400d84470aee0c9475f54458d1631d43d286b3061e0c2c0eb80970df245645a78301060e51dc212844308260ba410f9435288a2372a5cc5b50042007c47588ef119652de8de8e8ea96728fc68794b191122f847368bf0a95b344c2da841d003e51be32f945f833e073c0bf4d63908a0ba2229c7c908a52c6e201836c88a7517ca3a8b1b295a114ca528d630f4a12b43e980912961114ea2f85a91636114c6b1843329664a3c3e987a528de2f3aa56d45f28ea2c6c2298d630156321404780910f4a1f4ca58545f9636114c6b1841d28be49b4a5794b3296a15dc00d94aca96b1fcc3fb887107ae1972a59c30f1876023aa57c6570cb621c41eb87f89637114c58d876528ba358c3d294af239e1f340eb80170036480aa57c45316361d94a2e8d630f4a02ac3e6941124063ede2db8fb7002d50460e7808d0b6e196258dd4111ac6114c58d9475295e112aa58c88912bd52be6b18453163651d4a0885a918a2006c00b94ad9ca61f4c53754ab8b521964a239454a823358c2298b1b28ea16a424f8097061e5174a548c3b0e4e21ac28f808f09e2138c27685db288e02f47098cc928221be4180830f28c6110aa4cc38d16d9504607785a9251e0c0418384250f4a10e447588c92932087c12487d9111230545d287631472504258dc41d28be52a458d94810cae473c2bb926f00de4cb258dc41d1636006c32e84bf10e201bc99b54a9861e408c99654a7990a525432b54a5802e15bc936c5b724d9528e9cc8ea386823a8a229c7c908a552868bb8070995f32bc5c0549fa7320db2a4ecbbb174a0cbc1df549981de03b420d82e900e1266e4cd8aa0a92f512c5d78e6316c151fe8578bbea8e333dc449cbcd1c9e2f2a229cd630f4a114c2d4947528e24fd40be83cb02ea0f5446894950cae5264219843728fe4e74a4b86f91fba15dc2b484b1092201c44499176a8ff1b8ca3f549988a651c46b193f502fa52541e588d128ea526422484ad011d526e40788e0a93310f4a41947ea92f1b4ca3fc01b28fd5256494848f01214b5e96b8b92a92730945d38bf3183e2dd44078a5129233884470548f870e2ea2a46d3c31835522e612880f183d51c622993f5039e511c2d49454a82721343eb890d0492106c174445388a61074a339413119223aca38945f12321122a44c24905d1521e80c8a72a8e3114c20e8d63061e0c04a36865d02fa0f2c1ea808f11a251c2a42cc2f179d51c624884ed0f4a215c449939ca6fb222ca194893912621da229c41d28be358c229937d08961074a2f9483163651c432d537d883a517c225841d29062c6c9be54838dd2195ca40c5b50b6e02429bed37d0036005ca3fd019257951f63fe8a609637006c00b8b1b097d114ea33947d1be2114c468547d883a358ca36865728ce51c4221547ba3e62342a3bd477117222d45dc5477977e22f4613547191d62322a23c0bf288d3fe67fc8bbd117a3092a36c5b50b6e023aa2bc6030df138ae036806f083d358e7158d6328ea0064a2b946d28e251daa36c7410ed251b2a3bc7d328ed51e611b82e8a8ef515c6b193f5079623447159475003210cc3d29005a00a2f42a2bce2b1ac651d4a2b8018a8eb075c0e78e12a8e707bc0385457a8ae51c63a5945ca8af024c6b185a9003a515c9fa4d638f92358aa36c343061651ae15d821ca85b10f421f80189ac7358c7158021093e12fc20e806f28d61ef43e981d7003210f421982bb119e0d0ca168db128da08743eb824ca8df4e44445546d90e223441e5865ca85b1f5c3d28425198650cc8458343285a087c10e88710cba0f2ca18888b07020d9aa35ccc32826519e3e99464a83b)) (q (ReplayFast.packedGroup 6 0x1e942a8892b0a3e10743eb84f104d621143f791e528d247242ed51e583d648ba8e4c0f701de4e640389479011909ae0658551125613c428f87d7083a03043d284f51c26176c36b946901ee03bc13545518fae1542772c3eb078536bea1a8889177630543b18daf1ccd154606587a50aa220949b488230032296ca888a6e8aa3032c3de84ed09c613c407c80c10aa212dca5585db25b614946fa8ee50fea21ac7f286f9124648bc8bb94729fcb180c05e8ff69dcb176c96d85251bea505c15982dd002e2d1c999946314b629bc857925f2026349a6fac74b057a1fd22a8c4bf083a01b403786570cba1fcc3fb8fe9018a21ac3a582c30c06025c18f94630df103e606080cb0f4a03e468985d526b653e43eb84ed0f7a15440498df51dca193c3f587ef29c2532c7f2886f011a033c57b811307653f9619f8237283d3b96750808d02f2197c0ea94e10682033a750c74b27dd37d6492885705ba0b8c17287f510e60db4a344551924a154441293691046006453a4551a1d2215c16e82e306320b943fa87f710e614948f240f98fae03e21d7c92b0a3e024c27a8e1303aa1b5c06783af285d13d60b7817904d70ebc03840f98182032c3de84e309ea13c43d2826b0aa224ac20e87eb0bb63a8407c86d70dce533ca7040f98cb2066c05f92cf038a17fc0ad8885299603e22a8c26b019613b427880c10aa212dc7f285da8aa3024c25f841d00de195c36b942e84d7032c135882510462c9a135c0cb0f7a030427184f107961e946fa84b70bb64b6c2929413297e1d2c3f88551239209ac0388319062137d65e88fdb097e107403686570cba1fcc359815f1bea4b3c393886b0e96180c7729513058e3fac5458a8914025004a254fe58f4a3f9436b941329c342bc4488bbaa97f1fd4a0982bd282e0acc8e4541780e20b0c076808ea82703dc077807121d229d296dc6572a1e19728a6c81f0c61030606588210182344c9ad84ed297e032c06084e309da53844108d1326b643a43eb85d5229a1bac57f864910e61fdc81182df05c247961b691c8a29b032c1e588211a264d6c3eb85d50f4a2aec435886f0fea0b7c170836d2299472600b912d12be2c1c802d0c114c1030606588210796314427680c1121a23e447a917710ae1bac435831f0fea006416140c18fae13b427880cb1042030443587f30fea147c20e85db1fca239442b82fd25e53f9632c94ab0f3a02fc1d7d0e90119030627883cb0196208447a83af10e63abc3fa841d0432176c0608a74875f0f2c0658abb0dd6208447a87d709e213b4a7d8bd109c6513c27a88770e9615448e48fe5075e498480284b70bb601c4a2394130fe21972802c49f200a302c5f0867523c94016a5e888c9fcb3b942ed80ef14e93b9625f841d00de38ac32e8247109b511c1b6455180da12fc2ed80ed14e90b1e19692da81971e948029477019616a42d78d130f7a1f5c9ce8fc11192245c5e982c711123f945c642c79112308c6058c1d17e21aec77240cba8ca540ca7a84f10aa212fc037841d0cba01b47f4801d058e1ef462480cb200a1f5c1e5826b109a505aa8ac427258921360e886e329fe2324420884caa2730ac5c895118716223a2a8d3f50aa2543e0e89446927324e4470550d97d64db45f9550b8ffa307aa84c4271779541e27884ed0e3553d632b94f5083950064e694c3194940161e587a5280221b42d48abb1a2638d4a7e882f11ea2434802550584562e9aa00d4011c6a540e3488d12a80313c427694fb079653dc486940129fa20bca80c31f10ad53f637486eb2889500648684f109c6513c3eb84f5259a2aec47c84b710de20bc416884529ea24a434985d50cbe5004a7e94ff038a11d490883b0a9ff005c0bf54fda73247147948472a9f71b54485871b29f31a1c68954f7a9e62f42a7ac65729560254494484d909a0c42a79d439179153c61ce8368a9a753b4a6945798da615e21e5c7d3079553b619e94f088bb0c1c18082e887970f2c257845c8897124424785b50ff2517461d83d70cbe075c22554e9910617f21e5c45d095a0f2aa38c387173d114e15c87f887970f2c223cfc129bd0f2e229854b0f7a111c22e848f091a13b4a7487d709e212442da849f0f4a53cc966865f0d1a0f5c0388c5d079550762bc801a87970f541e583d710ee50749fd94eb1109507643b888528762d3c21294ed283a0c04174821f0ec651c451b54f388ba12440eb946528ba30ec411801aa9d310f421f801b0dd220b42bc445d8fae1172a71c4491d7f075c75f54db868a0d0c7fb445da9b612ec22994db0d224d6c2ea84470a961e94a718433086a0fec192845d067a53a222ed4ef05721174a4454efa86250caa75d0dd0bfd538e229854b0f7a13b427194e329b64d6c34885d50d0e16a427884470f4a249474394eb29da221422481d302f6075c75f94c110ee53bca78c34304915306439874b298153be15c88770fea2114a6954ed8892074c0eb85fea9d74d6c19e840329d32c6c16f823707c2539e0be9202a9cb2fcc5d38a5116e9538e223843729bd5386374883718d5537e3d294dd91122f3aa27c6e5289d2c6e19e8b1aa9b7114ca6cc7c91a25535e1eb865ea9ab074c8c85245a48a31d2a69c3d3078e0ba2a68d0af2665533e44294caa99b2eec63e8ba4a8df16d4a3754cb90ee3f7c1a0808ca8df007c293946ea98f) (ReplayFast.packedGroup 6 0xebc79c8d6390e6194c77343afa73a150c20e937b075e20846b187f50ed20ae41fe8070875f4e74329940d07c60ae415f87ef00e20ff40d38769075e5292534c21701820f2c7a087d714d13d061a18f4094d303041e587a514d221cca7383dc94d31f2427184f104d6085c12680c11eae0f2c3d28a691042358c3f987690ca624346414a6994d2150c329841d07ba0f7c2ed886f068a0ae47f28fdd0ed201c40f7922e94d349b4495936714de42d45345431834e033aa06c345286229ba9cec65d07a30f443fc522786864e726b1c6eb068a05f43bd94a484d71f5c1358f57042e03041269395057219640bd86570a4a0f2c3d2922707b63384a768d62a44f321464a83fb05ce1da43a59001201600623b4c89114dd09ae0608217049a4e5415c87650fea1da46b182170182093432b85250cb205ec9ca82b90eca1fd49168769190a32541fd826b14e9085e3eb8216947f203c5e6457984c20c4210bd227018228fc3de82170f923d5c3d288d10d66127c1f283ff286a22445d28c23171a30542bc8c1ca44f1f5c3e48f570f4a53ba51fc7bd018250341a187c9049a0ed47ab83cb093e1e948d687d7056a0f6c20383fb179227543fe8a3e842f1f5c060824d281a1f243de8f57079613b49138e35299e05d41a194fd105e0aec1ed943d08460c641888857042e54faa1ec82f121a5402913c0c1068609341e58551235a21ac15a92e1244d503612680c11eae1e94a5385531e7349b45378f3914d14dae5d48db516ed489e060824d068621dc913936b0dd223942769548a6d70d0c32b91ad12520ad4a1e51ad8cae19642a1817500e1314e6298070a2a305ec1f1514f868a21da51fcc231e722e8a328c267003109ae15a821c849b1f4c2d780c11eae127c3d287c90f7a093446883e507fe38d413587d726d62224a1a8b8d182a2e9460e8c23283615e6115914f101e22d48d69150849b16a43e4841d0b6e03043d29545079603043e487bd0b5212fc0378f570fae09342d784f100da138c20e84ed093e1e943288a3f2a8615e251fcb4f2882551c7b6940d147e343c3fe95149edb54145c7457990ea21c42bc84231246545caa446518b6e1e949014579aa8621d443883dd1eda1944a35871b108215e29cec2c107c53d5e06083cb067a4e74a43854b0baa4d6c2018f571635521e2789486a9b30cf41fc91c4a90f4e742d485db01de03dc0608db1079612ec25b833d080601c41ed82b50572521a9ced4d90fa64e72aa5c67517bd552600c946b20160bfc42b5547a8821d8c44494b317c230a433a8c0aaa7f239443b539d8f9203046d883cb2a7e49b43d2939d2a8b330c901554382f61b5c32d546ba8d6006275ac33d07f2467c75a554190425012a9fc33d0a861074201876907b635bc58d817d0f3a0ae415a94949fc7025c7f1553d8b524b6c2ed553b95163faaa9cc25916f954de5458c410eb154d62d492db27ea24a404a9446aa6718b46c640c18fa60302a98d40117b9505ea0b8bf2aa5f503c5e05401a802307aa96c36d06ce0e8c07d552b9fb62312a94cfdb2a4f2314a618baaaa4b02345935523978654862c98bc0aa3f2034626551d8d66399aa8dc10b0eb154661dd8ef4aa2f1b4c38d5515984a2fbc6048b1717bd544e5e6880f179554461c0836eaa1f03140214d258b5e3492a83cbbd176619d45d6541ba83630aa87bd0f717c953ee412936900322d1c896926314dd2b2e2928aca862f0c5c1744ac78a4a2b1aa7ac34114e9538629286d30cad507e5e0941f17a1533e32c865d0dd224a2a65c1bb02d553265f68e6316dd53065f78e6316e152fe5ec8be9173a357c5b554ab87860efc17982ac9dcb22cc77254a3975e505c63e52278dd602541e58abb10da489c32c85431252208427a54739cde01c2a34c82111f1515e6748aa89f6306747d85449866a0d7a8e6c1a7239950be2ac8b40a83f2f1c58b8bc2a82f2fa433a8bd4a82724a406586e911f103063e480c0a01326ec8048b12817b02f402154018cea301a9f7c7f306121fe29f5ca891ccd47267338bb6a28b2fcc5f18ba71abe2dd2737c83905661fd2715c179011936be43f93ea8aa323ec065865681f308f41b340cb8ae224a2060c0cb0182540c13587d701f109ae43885a91192107475740f98196138c27880c12a0638d44648fc111a2210448b80f9096e46f48578baa81f3540c25f841d00da01bc32b865d12561fcc9d18fe9018a21ac04b94568183032c1e587a5018221c443a85a90b5e16dc68984bf083a01bc3de87d70fe61fe4757933710422114411820d057a03e436b950681f32034a34943528c203e4135847503ce3c32135c38104d62eec5da8d23176d09ae4448ad1162a2d4460a8c1d17e22f84a0d8e0f066a545207cce2b06ce0e04a648c4d084e451454540c181960f2c24f87a5018203e4135854b09e2344c2ea935b29f2138c3eb83250f7a51a49cc85511b5e21042398deb03960714a6085ff299d36bea3484f521d202341a080cf2946046410f82df0fea1c9c6d794351112506a2a8c54b27321ef4689935b064a1f5ca7c80cb07961544420847308de0e6c8e545518a964e64689935b0baa1e9487485510a4a19243278e6f0fea21ac4399449238a047c06792029cdf4e6415982df002e2d1c1b78a6f14b60e046934551a0461fdc737919b293d09ae07c80c10196))) (q (q (ReplayFast.packedGroup 6 0x85ca76454d8a3e162c25b868f0a9934669bf935b109652c419294d2909756c49ad41478b5218743438d192486212ca7080ab1082248c0cc81c5042e051c0538df50bb203a402355b5a15e2ed2ad9c017225956c615c95b10fed063e3308c750b8a1c0c38082cb031d56c632783e093f31c0c3808abf12ae27e429c857c881356847d28408ab5f46f446855ad8efa17a2825d07b209556ae4fc857cab530afc67055a7904a0c7c219871108e55696201833d2b430f741ed81752b41567e10b959e95d71d24575425784ae206c94155a38b1e248c8bb955180e207bcaa855a1857201c2acfc51f2b3b1a242a6559b807e00f43c4559998ea4e52acbc51f0a9949ee1f9927aa9db16a430e94eca5230b7c9485595801a094c2638788ab27157c2f28485098d5646491958f83e23782ac6c58f0c221c6aac5d1af0fd156263439242ab0f248c2c786110da245dca63871a9947206465141478b5234642c7861d0d0e212c0e28199042e029c27f81470bb156162668046ab07146c047558181de026aabfd57f05ce1cf411d91bd0a3e4cdaabfc24318ea2342abec38d16bd55ee4ac8a8caaf31894619c5a9186555de30384e90c0155d61c38b96aab716a407b955a8907273c54583bd0906236aab9c3eb065e0ef2ab8c38b16f555be4568bd0aadb4d6c709556b84b20df2ab4c52b24d95296a528c848a431484a4153078dd24c1aab3c5b714e955964168856a48b49144645563812a1122595c345165555866d8824318e9557e20183dcaabb51740eb954aaab74d6c2ef5443867a05f4a218c84aab3133424e5557817a1772aaac5b50cb2195c0ba851b00e1554e0be8c8523660f7432f935b298e06ac2a286b0aaa3531c27bc72109ee1c7aaa7c7730ed32b5c3b482448c0b0e6c302554d868a29baaa5c01712bd545641291d69e63517479854c78d12531aa82c61527f54b869708244a9fb149441187f2a6fb10cc9be54ed8d0e175aa67c3f1118952ce40d8956a8cb46cc9ad45218a420242a2cc52100354b4603792d0a89f1cfc3a0808f1ed5510e32f8545080650fe6b783e1060e0b129cdd0dd0c0d4c7639f874114e949be173842294c7298c537926314b51da617383de8c8f1cfc3a0804289db0e7457b43cb8cbe05eca2242c98b6a006c0bd865e842f1ef4060c7d301821f2410b943f09e2138c33082c9289e127c3d288ff0fae0044a3242c981821f2420e82170a9612fc2da8647287e197c00f8697079605fc04984e309e2516463a926f0cc20b2462e82e126390b2625f8021093e1e945a782c9296613b400891bd2736087ca2144eda8ee2224a5643cb81821f2420e82170a9612fc2da8647287e197c0bd8c75080e13b427183cb0fae1da44655465a966222474acc1d171a305474a8ba48ed321043b49504a87f1f4c10b854b01821f2425f85b50c8e4b34346841d0cbe007c27884ed24de50fc0bf81c50e463abca32543f8182085c2a587c924de107425f85b50c8e4b34346807108a65192a0ec42717a545ee8bd8070a5d721f4975540d8e3211ca901c25916fd03063e980c09eaf2c6c19e82df2a292756aa38c048ed30ac4a0e4317808e010c2ff40c1895a0c5c10b869109760f2c3d280c11eae1f5ca1f935b05725034439874b236605f43b44317895a12ec10b869126b61a4c2a583cb093e1e940608f570fae4dfca58831707ba0f6c0be82b524050c5e1da94ed06860d1418b809113aa023484454b1a6fe0ae47a08249245150369ad87f90c9e53f4a0691b2a4530c949bf82e899db0b843fc4c93a6fe0f7a563cced1cd9191e3e984470c8d1d962038c928c8f1d94a6786468ecb191c2488021042e19242a5849f0f4a30ec62e8ac727de2034a9f954300361d94914933700d60b84358931d9d5e232a914c6eb0d66198415c8c75286a50dc45688d929622a2a3b2c4ad0c8f085c32586470a960f2c3d280c124a648a498e950318ea1d94a7e834524054c762a5931d0f9212fa98ec54b0c96494c278864726b61a1ca7e91b3068a12ec98e54fd86860ad41f1531d811e53f41355229842e0f2c0608f570f4a194caa5834524524c72aa5c54b0c96494c32383e30eca0ae49ad8d12aa935064aa3c7fd18115516313925eaa871b8c373801aaa7f1b4c36b801aaa2f0cf443b5511aa963022a3dc33d07f20e749c0c3db05fa11ba18bd37f062e01c29bec31f08e528fe7948470842f1f4c10b4891947e236210bc217091e16d4448865698a71ff4a0c484da3e62132425c84b0e39224610b848f0b6a007c62988910cba24aca3d4fe997c2164c5f84e7390fe4e02719ce3316c922461e5821718a6123c2488f39095e16d432e801f1fd20664035892b23e64b6c01087a51ce61f5c123943326fa54444484e739ce61e941c0937caa27544c46c4c53842e12ac62954ef972e08ac5bf537991a212c49bc4c53842e123c2da865d02ea314ca775505aa0a4e6aa8ac40307b55416a7683da862f0ac418b54ef842e123c2488f39299d539e5e18bc11cfe2d8aa67c4af28c94b765cf92dd174d521e1158b8ca8d70e2c5be54418ffa50529b3c5690aee215a79cc5b512562b2c773d3ef00351d963b2887694d321e44828efe875f4b745cf426b9fee3f72126c3d90ff1085e3e987d714d20f2c060821704d6194c3e4824d1eae1e9427683ae8ca7330c3299226875f) (ReplayFast.packedGroup 6 0x57861d28474a80f0064a0355dfa3b2023a802c017160e401489655dd8b52575632c94470bbd574eae995d49e731d242938f38abb732dc5ca4ed990e205f476c8b2aabb310f421f8b26abaf1c0493455d598ea38d2ae9c82110d61fd41708c8caba321ac6b18abaaab701acaad55cf90de0da2aa0c6e51da14cbeaa0932f00e1573621d86eb11f12bae2da8aeaab9723fc99455c9887e50b400d801714f5571e08a8042a65f21ac28f932eab8b1bac59355c38b262f0aae0c25b12b956fe06b8228ab7b41a49fa55bb8ce6172aadcc91b22a556de15c8b2aab630c14109826eab4705f4048508191724202acfc6250bad565634a88c8ab0f147c9bd54bb8a2e146c1945329a65223229f6c23d00e14f5630c893327aa12b4a5d53d59266497c9f691c4945309849ea468380ba28a43414293950e0a4aaa9c2c10439068e0d081a306d13cb64378f2d2975554634485890e35553605a80e2aa03540460c525f8c4a497aa80cc3d1841051e0a38e53185553ee6fa93cd14da0afc59554ed86860f8286fc1d721bd534e19688b50e5208ac1c18ef5218a2912a5ac30707b952ce197898c8e230c7c412871091a710444694b4380362d0a8a7c8252045431651c89b1218a2882624cc49229d3d1645a8f44a9633fac45c8baaa95f2ecc1978b9ca9534dfcad05479844a52aa1a7c34f0b8d4fe6193839912464e6423742f7a5060bdc46d4e438b96170c06f8e42a09722b435f86c120f6412c4a594b311b54efea57865e828f1f5c0a3532b880208f419e8366a64f02442954df58e9653f46fa8018a62b00843a493be9beb20946fa52ff92463472934cbb318fa2e72932c3a503e211da74ac51f1985346653d867514e1194e1a2955325fe005a2ecc7490a4e53f4a8a82c888ff4c9c0384447867a4c5403842ad88020c8c15c823d05d106fe0da8704828f111c72987c9182a30a48018e53185222b43e48217171a30541568ba5045606fc2d4814729be11fc5dd90af07d60cbc30e86870ca6176454580d113660d6223fd4df0f92394c1568c15174a06fc0a385bb185222b410b8c1d0e522d4456894d3181634645458a89137e350c74a88091f3a201c02e89e5094e11fc757c32d140131ae8d9956c92bf4764537884b8e9229e21ddd4d70fed051e2a682170d66051c857941b1776257c5e7937f18d63d0493241bf9ca60ab45d28c29115a1f2410b8c15183a2e345a88b1515a21e945f083bb29be212c60590af0cea201c4048bbb26563abc5718d67112e095c27b926517e2164c5a584870bd231ec8d288dd037e4522932c5af2ab229bc6abc5af02fa0d14aa98d5707c61b9c15f8016a3b31d2c8004eaf915a28c453e8a8b1f3a36cc46c805d125a206c4ff8c430afa2afc382484b855a1f2472983bb29be2f8461488ad182a212c5f885930ca620244038eae8ca72374329842717753abe5d28c15183a1ca45a88b1515a22a2c54489bf234a28046a18e95066649ec8ec46538b1e567c9bf88d911ba203421294632b46194cad0831f2a7e5532425c9230b1e1b44308958712be1c8c41281eb2a950eee10b86b3077642bca0d8bbb0b5e55644af8bcf18d60f0453784f799863d0428f937e87830d14aa943bb8d662e9461488ad0f4a163cacf8bcf1246568caa8880d104620941dd954b177607ac1f5842709ee378433093f8877731aca5842ad9ca630a43e48217182a30743948b8d16a22c5456887a5055a55e4a768b7318160eec5dd83c1179e212c5f88e6715162a2454788971a8628cc404825720f639744038e1b80ba24b44ff8e1a9cbb206426287849c37310c2be8e5c909715349cc85a90c16556488e85dd26b603bc192947914dd0f06a7685a90d66506c3059559223a52ec2ee935b01de0c5c3a582b7046e43a410e882504d90eee2a6833d080656945e78c6b0a4a208c42594b4855b394c61487c9042e305460e8729171a1e945f08bcf077654045dd82ad0e5222b41e088191b6627ae9348a8a8783302c40488070cea2d4456889eb15122a3c6a18a3320f601744ff83c093d7302c4038675115a2d4458a8ad111b2237440d904b150228cc4fc43c1981615f438042ad9ca630743e48c15171a30a45f08729179e0eec6058809042e54045dd87a5100e19d45a88b1515a21acca0d86bb0d7e1b042d7955912be109c156806d0a3e197c96783c12aee21ac3f98eaf29f620344228e0d038a386a1e0d4a9039e552a156c8ad0e520ab440d926504ad0ab6621895b13d626843ed892d030a41ec1f786b114fa29dc32c88971396057caca82ad0781540619e83f92a024cacad28c4f07b6147ca57817b057e1d24aaed4fd00354cae6058be1185222b45a88ad1084a31ac46e852510462d2c66194b50fee2fc4968932b1aad5406359941b0b5e55644af8c6b2b4a313c28f94ae98d710cc21a954a92bf208c2c284d118d50eee2c7895f12462eec1dd86d70da6552c41295008777163cacf87a52b4620341dd8e8a92bf163cacf84032b4a257c36b86d32a96557415f874b0e922cac53754af998605f4537495f8806569419e95b1190a02aca578a6f0a4a1d2c160951507c205ec4af55b1a98e0ae462e8b2b07c229bc3278cc2a72f4d6c9cb5479856e51e2aacc7490a4e556268cc8d911ba2034212854d26fe568468c94b11e8221cc1a2911d272e1fcc2938fdca9a7)) (q (ReplayFast.packedGroup 6 0x78c09742a389da334cb16891f1cd20a8c5db8c1f17ba30846089531174259145f6832f1fb6164c193875510a62a244068e2899a758b468042a3ac5a247c45584ed1cd2334c43686590cae0b1c0af9651282e18bc79482a315aa2c645aa8be3182e30b4a148ba716ea54243949461258b0e1496242a38cea0a8c5cb5651923e22acb28862f064e3ca46f4847708ea06740e78421119e0b9c14a4cd3ac5a334a151d507065e3f6c33a83eb17ca59341938475084a0a8a734c91f2c5a33541ce886d1156196432b96632cc239a2b31c0fb2b9e59869cc851f0b16145c428885b060620fa07dc0bf033603ea734d5cf0292511c0e7847089db13b448f8bcb1cd22f1a9a6c3ab115139a6b30887d2c5a598c45484ed123e198465c966110fa58b4b3188a90b5e17f496884ed123e4d349288f2d099a344c8e085490d6206a49858e69230d598e30b966098cf0cac4338c6706d15986276891f2cb9597e5e99461172a0cbcb2f8bd0997318cc5d58bc107022f243948cb8acbf549c53e94c3ab86280265ac7290f5232d2276c4ed1db6596a65ccbd328c22f4421382c72a52530c53e8a771366280467b89cb0b32393c7cb88db077a0efc5ca95db103645d48418cb8acb72f1c5d5965b179559765d5965b97822f445e98fdb084e2f0c6cf94d397922ac45988b4a89db19842768381073a0e9c1d48edb2ca54c563d494d289db58b427683272cb113b6b1688a510fa1984b28962d114a21bc43693152c921ac42a285490cbe214442d8303107e0254a23817f003a13b298ad62d262a0c9c1d39659acae06ac0d28476acaf1ac4b2ac54910b54c5676d962d262a1984b2883810752594e163964d215e512c5c992d71a162d82b27cc2d2c9e2fcab28c8ab0c5e0b1cb2690af28962dec5c992d720e62d82b27d509058e2b5458c8b55182e30b45c79429174e1ca4a308383258959368578baca62b58b49688cd5073a21ac436887d11564b3431780512c921ac4a7e93150b16592e1948500ac9310340d495ce996732ccb23c01f0b6e583c32f5645a15e2edab21d16d0b8559067748bcaac7f2444994563d884a2942b1dc30b04dd32d611580dd196958e65f28bf5002a2ddab1bc26d061a1fd237ac7410de958d60468091011e3902b19c5a90d0e187c2eb524b8476492ab18c11f019d58be17182e506d957ae00b95eaac5b1f4c0c7562b9c420df2b14ca051405589e1058044a2cf459c5c0504ba0963332b12c5a90d0e187c10b85d6ac47007c08d5621884e2eb2b0fcbf5101e2fbaa11d423183158765ef880f17c9542ea858c1aa787306c9e18c1ea033005c00d9018ac370b8c1738472a9bf531ca6f5547aa8e3032b0cc38317494d2632b93490cbd585e5b98ea182160e241bd464d98ea193475055bf81be56fab0ac4390876552a86ad0d517e1584e11c8772ac231cc45e5560f8ae214aab06c0e70119582e010873f1d1d32e665c816aac132e7c3948ba0a3c702548f1534b921e48e2776c575269503160628eed0cbe151432c560781564b4498a5605a6b63f2416f87f4ac070c3c21d9333168e006c00c93bb002e22cc53d8a61066a164c394898cac0320dc7dd441f8fea0b8420f415b8392074c0ad54678732519aaffc43908764af2afec32108d957ee28f84f4abf323fc71c55f7905e10e447c55f5921a2f3aaf9c43d164d57c621f808d078316dc1e055e9886e5762ae9c7f505724e5aae8c73d29f9063e3e4818eaae711d423883250841537e32c8721033307140cc94fea95b1cc45e653bf8a2e01c2964c5450cbd400e5ee92031c65257e58383eb2665176645995728367384c04d81cf288d063e0a3818f2bd2394c0a3818f036638eca1982bf105e10f4a8a95d10fed13261a294648367394c0a3818f185230540d98abb10da0f04af9884112be400a0d9c1471ca6063c21e843f2a9630a460a900329fa21c429285d9277d063e0d98fc11ca6051c0d988ff29aa2fc471c8be10b262eec60e8c150e522d4456892c909921acc36a8e3b18163ea419a95d3031d132647f8e3917c2164caf8932f148a308c45e84c8a593394c0a381b311fe53545f88e3917c2164c5dd8c1d182a1ca45a88ad1066a4b2435986d51c7623c46059455031f308c45e8a01131a0d7c5188a07098a1ffc0c78e34a8ab0c1c3fb864911914b260a388ff084a535471c87a5265e38d43308c751b76521460e872917e22f842c98bbb066a308c45e8a21148a28544de8b51162a2b44a568cd925914cbe47f88212ba623ca0d9ce531776307460a8729028e30a445994df121a53545f8932f28aa57cc3598e3b05d60cd436a8be10b26288450a8a0114622c54605867506be3bdc262870321ca398c0d98eaca8ab2434614843b087257d4aa5532f9ca6051ca6f8c1518522434afb95f31c76400c0a3890d105e23d4435831f15fe5154737932eabef394c6148c1529be051c21d84392a962434afad30710d653f480155f391f2208480155f18f4a23e4406878704b21f5c5c64f2b91023caaa59c8bd296557be3fe92bcabdb0e4458155eb8032006c53055e99c6a31d42038c8ca9ab1b94a6a54658c965192a88d511184955de2cf8c46aa8340c444654d58b5e2204aa09577260e2aec41794d4abcf025404b882d088223e2720d4ff00363902af2c6d50d1a578e0f78720a8ab16a48e694550135) (ReplayFast.packedGroup 6 0x3f04b1f891105aa22f45d58f75215d22f606289111db60314b1f82c705aa51dc7e089112c5a2eaca0e88bd19a7232c65988c910d631d445182e505ce216c2758ed4917b58fc4888e3d215e3f045e08b4f1f82198463a83231196214c7aa83e505ce203441f830d052a0e045ca963911b62a2c4d98a0106aa164c06e8b6685ab03147e0963f265e3be4b16887911fa228c72d9037061e109422081cf05aa21c42c8862f117932ceaca8cee917b0b1c9928b4f17562f0c5b18b95179a294445e91b0927f25ec0b548939ec62f5216ad307265e232432f92690d2a32cc2958021093652dc64641e397562f4c21395371125031616a85af10fa078cb1686170c0217f426884cd269224fc06289290c8e1daa49fc73d10ee1db4063820f062d0a666578241053a0a6418d826e8ee30aa428842d5ac5a1dc416a839d127e24846694d959e962f5268cc59f1c9532be11d8dcc8f031e041bf4c7f8982365249fd62d03c61dc416a839d09da3354734886b2c923d7a366d53116de1a0e49f8c7c87cf2dacb058b7085ab1dc40f1962d0c660b1c68c86fd16760b545de8ad516aa2f8c5f98ba716ea0e140859607185a54243ac8c7f137a0f9c1f48d031c3e451429d868285ab58b459d82c71d9a1b3416a8bd5175e2e645fa8b67084e0fac06e838506aa26bc62a8caf155718a499146cd96761cf4ae8876b0c52163c8dc9653276d0b56b168ecd167624841638aab0d9a2cb45db8bad15e2512c5c98bb916c22a9c06e8385021625cc4de8a150266041c8cc8b3305aa255c12c93b88d9b2484b168b3b1d9a2aac16386cd2c3a2e845b783eb084e31fab0ed62d16763b344908aab0d9a164c163961d17462d7c2138aa7021626f41bc838119a558761f585932c5a2cec490842718fe2dc455389bd0c5222ac9918381243a2d7263fc0dd070a31faa49c80f154e2a2477546cd9fb60b1c5ee8ab5166a2be45cb962117be58745b283eb14a20e144de8c41136227345538a8b232e32dc2ec859d11c2080415386cd0d9e3112555c2c7177e2f945d48b7707d618a42c7838515560052766c6291cad346668c8bf3174e1dc40f1962d2c0e30b4a1494612a12524c39e876b2c9a127c5ba91451d9a2942a49d5092c9a524ab03c91f10f240dc98395fea5f718bc97d5079ac9e2f9268cc2c70ee2078c3a7962d1a323f6cb2d9607176e2b245868bdd2a62301c5f68ba118421aec83c565b858e1cf43b5876d043e5934b2990af16c22eb4a83944b17260e146855653923e4c8c193965189d6216ab27cbd9172e58845b28fbf1c422942b26c62f2525581eb168771058e3464b038bb3175e512c5df8bb92c171aec84a5607ac5a078c3b882c71a3237a48575603937a29426f4c91f1a9a0c9c1d3886b10da596432b8de912521daa68cc91f10f240dcafb88a5260e10ec1c083a912be006c98293bb0032005c9118d19002a29eaa07c62d281d559e14e8299063a09baa7cc62d074622aa3b8c77103c658b48c1540f875622aa8c1c91d0c52163c451871b10d6460ca63477197a21dc45e553ef8e7a42da871d3ef23361fe23b8cbab2c5a078c3b890e31782503c31783a329f222a2a07c7712c5a078c5e0940f29f321ac5e394f58cea2f0c5e985931d7a3efaa07d62d03c61dc48718bc1178e53d439e876b0eda12bc11d95670e7a1bd4a0754f596c62f0c2c98bcd17a61cc435d8a0aa1c71dc4a7a8fdb1766541c5d78bbf2a521aec8718a76a9eb1dc40f1962d295b2f045e38fdb0cea52b4b2f873d10c61dac24f8b2ea95b19d4a56965ea97f0e8c5414b2f965e549aa57d1e311f5503eb0394f510ed4b7e0d281d8a50f503ca934f0187562a0a3b8d62d1cae18bc482903710f2078cb1688a5191e20b44178dcb0882073c7808905206e21e4b1688a5191e20b46e5877110e216dc2da8da101191dc60e78ebf0cb2197c2a2852b0e7e21dc1ae87709e030eb493488710b6e16d4780808ca4d3196432f85450a56591cb05512d92424b7a825c91d0c5244b44554b3b924218b459d4e91898215ec27e41e383c6247496f81e3123a58b4748887d0c26228a748c1e31d22412cb16912da25a24742c78de10e3605448e08505091a53e2896d62d218f24742c787230e3606940538095250e216a825c62903c53e1e39490769d23078c48e962d19a718a44554cb98e5226f44e08c4114422924545859d0b3e39746d28f0f188d26161c28b6289db24247c341e383c621e4b168905191e40dc983882f114a395c1c0861709da0e741d395ff08764c14b01801700364ccc00c89af225a2c0c53044ed97a2078c6e594f283c7078c5e58bc703c62f44669898503c613b47488bc10cea32e2748c5af10fa0e8c32c861721ba1802680c4270cea2f245588b3115ea2df44048259100e40944de89c31882350c5198a8b20f6412a669c1e32cb526164c281e3178d26160f18bcb130a58b4748498583c65972151c6751781078e276962d123e39a40f18381074e0ea4b2282a3181a30145d98c0f173a2e149a98b03084e34cc81242a3a18e5934b2786752ca5078e2768e69123e58b44558cd3054630345608b05168230145ec8bb3180e303c8d38b9d17d252bc1f587290b264204500898d12e6285453e8a07135e49a433f867d0c5e2daca5f80dd2206436c1ac8b85043e08b41148327053a24b40828049130a)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc5dd8c1d17e22f849e594ad1f82277a37fc839121a0c7c37f53cb81fe2eec5f093cb295b03fc5e750f5874e43d2a51c6290f9a334aa3dc629123a1f4c455858f0212216c3b6801905c60a1c122546f8e522f22a29ceaf1515334e66988a29c8b0eb445546cd8c52391207fc04901fe1b5c36986cd258b17343e990798c52163c9918dd180a2496a669c2ed11551b365938109923a1f4c2c78dd081ff012408480ff2c8203fc5f68bdd176e0d2460f8bcb20f2591466986cca0f3307c5ee8bed10f21ba43758909168e10e447a8839169e1b343e38a678752229207fc3490e521cc453380ff1dd241e45da8bb90f8e596a83cca6701fe0d2480ec7d3215e3ea648f83a7064e3e2437c81d71f0903fe07f8baa965f363c8cd87f481ff299c3948349165e246c5a795b50faa03fa597c349215e1f541a48bc9295a2f42533c72910f21ba43758b2f1212407437586e90d663f047b29079002e006c9dd8019257a3ea4a298a66a03b514495f8cb2965f1bac3748b2f11fa21e43988727164e2f3441c945d11e92cbe5e086b317562f0c5e88729178e218c42e83490cea549c5978ea914fa00b45718d67203a17a27d4c90510f2005c00d80191ae229823c2c87928ba392a084c10917962fb45ee8bb7180e1e147748c1e821301247d48108a57f10e495f4fa99f821acc7d48baf175a541c70a85cd16c127f64fe8a14a0f31ba43758f6526653ea62e683491f821acc7d492c520f1518670f8b76a58b4b145fa8bf32946515651e8e66a58b4b145b58c0d28a70fac73252c5865e1e1456a8b55163230b45ba950911724b123c2c5930f0942de7318b76a0f341e45ea4fa98d661ba43758f652776488c6598e6507d63f0495e4f6590f210e47254cb3802e006c6594e4b920a357e41788f499a718bc02787d9203e1be40ea81cb1ec932ce00c8a7a82132eac0248bc102121acc659832f06922f4448d90af0faa03fca3b8bd31fd6530c5454cb3809204245e0812f120a1bac37488790d662f445e18b2716c6164c4178fa928aa282c5e6491b92221f1c669412f8fa618bc72b410997562f04ae18785178d04162ce84c306bd0126062962d183a392c65980490e523054398872717c2248c08289b71a1e563c5f88b73216e357a082cc1512462eec319891b18520fac1978be12b1e2dcc06e90db06aa0d645c68381043e0c9c3ba829d09de216a024ccb31c9656e406280491851018e190823f1cb501260628be117760cbc5f88593116626344d78a0707d6012460a8cb31c9658b4491810501ba357c0318358820b563c5b940499966392c0628bbb2c5a56e41978c1d185222cc1f58be117e2164c5108a15131629244c68971135e281c491958f0b1e2dcc06e90db1abe387c1aa8359171a1294330867f0702087c3af8109064e1c84082829d03b60124097544d897201c2a1fc90b104250462c788509c9703145f08bbb183a2fc4b16834928221c9c3948731182a308c65989df1206363c857876b097208fc63a944c93bf302c58a8ad1185219d41f587350e661ca442e8593118a29f45408ae314662c5c9f08c7b124e260c4ef8e4b0a6a12a2a08c0c517c22eec9e58cb2a7c3037c33b85c4a7ab079c23a53cb98162fc42c987851f8230a2867c595219d328e3d48ca2929b205c4a64c63916e318a9a5c6fd03614d163e493248e27103438952c1873e4d2a92bc5952689367644092c0999b20c43a18fcf1b3a220447986ef1999245e48b8dbb051e2322666d45d1375088e3d482228ab3156466650cf8052433a70dc5591c3501661c280588a6f354429b465382fa194a80ec03f203936fe1209256998b13146df40a1814233129c0c43327014c0e19e943e9f97248c981471380d63f2a388c7130e214ee639e9604a76f23fcaf353ab886651ea12bc7a904ad48a603792289eaf01bc7ab539f8baa54d29c4c1d7282134ae45b8d2aa697169c9f0534591624e7a99ec021268939ae3318e6a9e5b21d4796531f921e579298dc5a727a94c6641c95dea62f1b849a552b58b6a5562772c32f1dc94a3ea3780aa9aef22cc6bb5269867e4e22903c5ad251d312e4418c4aa3331cec98b51458b524cf2668c87f26352b3e4418cd09237246c56748d39232234a7b1c90d2bed3d7e3a096129e970d24a424ecd867e4eaa758c097263d39a646a946091e323c49e54cd9891e481a3c2c32f0cea22cc17cd1db18f9042666c8b51162a2b4410f8225045608b45c6892d12960c9c4938e5b09862dcc3c487850bda042417c4e5b874a4ad2725c5931c3a1c0438486bd03c132ce0628bce917b1aec7a2489b985e2232326c0b12955120e8ed952685ab1cf4abf876c850b3ba45e9426d9e9a46f20a0cb9d16be042c24340c585aa0314b168911117a03fc39e8cb281ff244446588c918ea0b8462e8edb05ca3d541948853104a0b9ca8180ff1eea18bc13688a31156140c435886d10de05040a587f9043a193c067804081ff244446488cb18ea0b8462e95032c7e0b1c3458edb05ca3d541948853104a216c17383e50d2e19847e080ff17565074326886b0ff2193c857886f10da21ac429880d10b6317472583811136140c142821d00824da406781011782120c5ce93191751120eb1c88b91d62120a725c8ab09f20a72326c8a511460eb427c829704de19343a59452917b03144889153018a) (ReplayFast.packedGroup 6 0x1cf4ab08eaf8ee6085c3b649f994d22414983953527751df63be8bc292df193c1ef477d979627e444380c11d5e203448d877d12de303c43c8a69120a323c98386eb168525be40687c7101e25bc60495d10eda54543f987f516860b7c0bd8ff3280a16dc1a28fff1f4e0754a18477d910e03044fc8eaf12362f045e88b952b5a2cc4558880d0b261d3c5e986bb103622b44078f05179a1cf4ae8958f2a2a1fcc3fa8ecb164e127c50a81af1fe62c5c2f480ad140e1df48a4833113193abe4fc888701823abc5458bc712362f447148bd32b5b21e45348905260e576459386eb11ed507e8d982c49d5f2f042c989f915c62e5448d8bd1283e127cac78eaf1799565643c8a69120a4c1ca9a9222aab321e4aac558f8f8e3bc2aacca69120a4c1c58395358dd6540e21f88f69d5f1cc44578eaea39321e45348905260e472465986eb206d53d633b81df0e05530e47e9244a96f10fca5b52c5a58a0d140be877aa96f05ec91380930dd64c64af854018c5e4d363ec934ca633149c16452c590720afc98c87492567149c3fd52758dd20eee5618525106e3284a4083baa39310f4ae449f9910e03044fc91bf92224912843c5251046410c65080909fab0d147d391b3258e033a4fccb9517a22f0c5e08fd517a62f245e589f9178d41be46c880d23b127e6456867515622bd45988b4b1b3e1aec2c98cc50e520cb4500842d146227e2821c74924e93d663e98f58a03b56fc1a950199d5e29f27eac887018221e45348905260e57144828a69206e10fc7ea92bc9fff024c0bd86590cbe15146f292d10d620f840d486531fe614ac01082c49fe7149c160808c9fab241453490371b9650b421f90189e2b18a43e688aa824b049406286d3258904965d58b95024a031436987c71b2b2474314858f1156494492d4d5f8f9e347a092cbcb178651bc09246ff916622e461641259782031436a86b31abe2f4a060c049024a2f845f88c1d17762e9460585930dfe30ac0a3941b1172365439387290e62305461180c1185219d47658ebd142a56b446c4d95824a1bfc6158bbb28362fc45f08d5f8b261e1645c8f148dff1e140928049174a2fc45dd8d5f183a365439886ff18453b2e68192b28dff243441095d12b9a1bfcaa54d9597c2302c5dd8d5f120630a433a88b30b260cd4b21849f11e221ac7ff4d5f983a240c19a8c150e522f842c98c0b185222cc33a8a21131a26f45228a070b8a034448688f110de357c5c687a904b21e1c406961710de21ac60a839b06d64a443fe87f51845357e5f08c0b185219d42c983351166263450385c501a21f5c1938f4928cd23c648688f1260e38ecb0a8d5e91e3243447b93072c290b561208caf2acd0306abf82d501821dca3c2cbcf024b012406286b30f0a365442e872710c621947748125180e2f745f69401183e46fc61088f11a061d5458b906f182123c654491c8824b1e1402488f11b2a3ba439380c50e521cc480e8125182e30941ce9042824b01243c28d9511e240743948ee910c604945d78bb32a0e2efc7f98bb4824b01243c28d9511e252dc80e87291dd22194431872710ba031435990870f8e3ea40928bf5282e3af47334125818a1acc0924ac197222ddc85b82590712042c7ea4125873a1f1c95285cd024a2c145608b41181e2dac5c28cc5084e399c1c48eca824b19d40928ebd07ca0fbcae780d10b8a281c6818ae31b8228bc53e9155216e439449e8558a10f2fac60c8c05084e367c5458d670b9a421aa5bd01d0e520e7439380c528a22f6c821d5d10f8e1dac37c84b903ae4e6402f4d95818a1acc6ca8bdd17da2edc2c98ee9183e22cc8df8c21176e410c8e451bf8dd21bac7b28b469b2b23c480e8ee9018a36545d7944b17662ef4a838bbf237e3fce5d6891f073a1f1c95288ab10d63af4714880d1fe652b6275876aa37f2efc5d78bad17662ef47ed944b198a2cb45568af10d662ed45a587d30b9a38a47878fa916c2206c4ad8b7b0216398c12c87a92386285426191be9fe71f1c7f94d958fa63654062901d0df215dc2b48ff3923e21426cacd95123e4074774839d018a1acc0eb81cb08e20f947f98bf517e6505ca2a952a9fe7031435985931fe630b445c8eb723d317345ba4ff3818a1acc2e688b30b26049475b8b6a824b164c33a952b14fa29dc5408ae31ace33dc5198e5f21ca42dc38181251fe5365680e8ee9018a2f8c5f288b323d21be45f188b317ca0314359962111ba2a2c6b394ad0b9a3652a56cbe3116603143598be52c422374545889718820cd45ea94ad17b61f1cae88fa917be480c6be85e706fd52b65f188b30d662f94b1088dd1516225c620833517aa1f4c7d48b7f24061ea41bf85e70f1147a648f839d0d66075c0e584752c420c9c46e833524062a2c620837f0b9a224a80ec39d0fa613b2478c0c51726407437486eb1eca2c1a3c2cbcb175623c40248785172a58fc5e0872917921f1c3938bc729ea2f42765cecb15151e1606286e90dd61cc43938bcd0f0a2c9a478cbab009223c45e04e77942a277e6818d43144239dc63348f1818a23c44ef86b317a22f0c2c988b317a63c568218e669d6f0cd48f449dfac7e2e52478c0c50fa61ba4375890510f223544788e4b164d23c64788eb68093012407f89df1e2a52b29e5c923063e20944294f158daa051c36b86d32a96248c18f8f1493bf)) (q (ReplayFast.packedGroup 6 0x400c4de89c1188228e45248a8b1dee20247458f99194508c605481431f82221c060859311be2e744718b05180a303c6068729065a28844cb89bd148a08c45c2935304561ea41c18257101209dc1bb8e5d085e0282118cfc1123e0c9c3ea83a71f5259644528c85015621b45389395058208c491448df8b2602a40a18fc1110e03041da8a6d0cea237c5158ac10d762ea45c8822b07060cb468585cd16ed2b0633a872911be164c2e68141158222b41968e15131a28045908ae5140e29dc29b414196522bb45d48141142a359c6818d430a6d2b061968ac0996722b4a298e28945719d45cf8c190d7638542e68b6c91bf3f0448f83270faa0e9c7d488a52cb23214055886b10da21bca7e93950cb201bc1fd817b2b4237d4429951529f657ac2128a2b13b6203435d8b4b11bd29b65d38c1715aa50a42e68b5500b22dd227bc6bb2841016619685931cc628544d880588153050c44380c11dd202a479983f9073a08ec12187c7254a247c276886b275613dc98195bf02fa38243b588510966024441f44f78f8e22ac121823b2ba2563c24f844b09d6214440684f714da358c7148a8b15c62c5c53d847f1965358e538847f168529b6536847f29f513de539847f25790f9e29294810cb902a60a18ee9110e03043e3891f015221e421b91c91eca5564276930711ee54d41d486b3257a2d0c91186751c2902a60a18ee9110e030427b8de901522f745ec8b9717be2dfc5f29203065a22f41c186bb151642546208897161635f2054c7c70b2602a46038b9d181230345c29353065a2a9c1c189bd1666042cb268b6a8153164c845874f1ac619d40548ac9161a2d245d08c211836509c196906d1c523c3c40a8817129a256c53e8ae3140243ac63d915c8153358c84587c70b9a0f9c5d48ba316be1aec08580a887cf19d42c9832d20e61c9c4c68a071c3e0f9c5bb5073865a19d42c98ecb1d7a26f450a90730d762e445bb8383281141cea6088bd216d37a60a187c71dd23ea46f44d638b26422c60f8ba72852309419687311406281473191e889ef1f1c774873d2ba2563c24f95150eda344c56b85cd1e2212bc9bf8b2b1ac6421c8398cb309ee29ea843cb4309ee29c2839c5930e7a1db456b87f5101a087c33a8b17140e33dc7148ba917222ddc19690729ac74af453984f7886a13da689c7c72ca52a0e70a8b70815302a47a249f9865a42523bec3a91505117643c89f88287050c5e1402f95c628042e18339066e00ba225c4b3089656920a1c45d0efa58fc0a194f6913321e44828f08912b551c6024143910e03043be85812b5a050a2c0c33d0e960b04a8a87f5104600640bd83e11d2a100a0a1c77d110e030419e889510d6421c2238fe3110e03043be833d2c7e22544358143210e16049b4844702fa112400b91b30ad207cc3e988548b03111c359817d10e20cf4a618fa703ae42941f28d6301a249b433095b4888f05f44388ed92652197a0a1c89510e221ac3be888701820cf4156908702fa050c7f182bf0cbe147c2234143910e03043be833d08ba58fc44a886b210e05f41d087d511521d24438889926d2112400b94a52b4a0f041ee86611a2616043598ff107ca21545e092592ace4f9c0a180d12ab94e7608790e4a4b30a242804a75aade236244cc88701821df419e963f112a21ac843817d07421f5445482ad10e20254a61847f2a4250acab3925901a2162c27983e50a3e5714acb48958efa58fc22e888701820cf4a8a939d14ea007c2db817d2aa650c443b80952986548407595c9112a510c44c95b71ade07ccb2b9388ab930cf4a8a9553012a16dc0be94c32a42034492c83670a3e0f94ae2926c9b87164c6e1539d910e03043be9515067a58fc1d082ad14ea16dc0be9553012a530c23f95212856496406883e50a3e4e74ae2c65f0cc21accadacbc12abb164c72f8a0715c6370453e8bd1216e22b44625553a9fa005a23fc17d0b6e0cf404a94c32a420d945958fa708fd54860be85b7019e3fd432954c381ce044c0674a75910e03043be9515067a421c53a886d2a42530aa92c3e51d55530e293877d2c7e221c060833d2aba025449582c90cc21acc7d383e50806500c2a5880d15d613042f48a151ace350c5458bd1118a469c7148bd2a10f410c843808f2a49510e0be833d08060d8c28f80cf1fea197aa18d291048e0b9c59553298a3e100a23fc17d0b6e0cf49ca83c10cbe0f2428f847e8287039c0a180ce88bb221c06095ad08b94c7637595f0913f1cf419e823b2aa5117644380c10efa227c19e94c30f8e4ca4ada943110e21cfc3a0931d02fa510c8d9824325a210049c4845d2949510e19e944302fa3fd49818363019d50c66d095c3286256faae1c2430ed956fe201807102ea4c0aadad3290efa530c3e38887018232bcadf806f286221c439f95b50972162c120924f1fe2510c02355bf867a100c92c8369048603ec98155b9a4da29b2994c88701821df499487c7195e50c443594bea8631dac2a19430ab6b4964ab0c4b91da9530e44380c10efa227c19e873d0f8e5744ac795150eda08ec12194c32b4a100c038844b08923e9c04685b701d6194aa61c51f286312cc2a5926d14e94ca61d18ff3867a100c92c8369048603c4038489f867a4ca420294c31e0a36c434a869718ea5584a9692590b6e05f4595889f1ad20ac4a7187749e0b) (ReplayFast.packedGroup 6 0x18a448e87d30b1e22ac79b82911b2a53e436990c69e6f3cdc36b81c90e450a4601186290fa62474451886b1156163c8c1904b0da6496c8b687d30522216a8c1c7d323061b4c36b947a9e6f1f9c79b8448a2db39140a886cd0d12192c929515d92362cac1a1808ea1a71cfc3a0808ea1331cfc3a08090933b0d144ce50878b0e1b4c42c832508b6531c3905073923a214a801c86b23ad3f9e038831910a53dfe17f88529efb22b49444f5ba6e22faa79ec86d24a61962176c2ed17513cde18088589ccb2f945fa8ba91cca2dda798c73d2a290ac664282bb056255540474f2f86060bf43fa4f23865a4a8276cc453298d3896654817b0782489c0464ca98126025498c4023804621f4654890529aa34da6f4c43711ed340618f88529953008c9c980c498bf0d140be8017019e246c0d38ca8959b2b345888b4d18bd31265628b09168a317a560c0470086181a466c3851d191d361d38f7e86bb10cc15f83de854709bc14d41e3812a024c0bd808d05920b142a28c92823321f479140c58232031435980230b5e0a8cb1f874d119a0d745e5947710fa3ef41c0861703c6040430184c117a63fac5458897179a54e46be4a5d9c423faa466c7d315062f2c5e98bc11cd22f445d58bc716c62df41c48d0086bb21f42d787c70e7a21dc3b6861706ba2b823a6c2a300461bd643e87d50c2e33fa151c0230232031435982a312223b6a323c7d514b90a8e5e98bd11cd22f1c7f58a891a860a8ca9441198fa6008c30b887d0b5e46fc4548119067a49441d188770c8e124426884cd088e422c4b78c4917a21d3435986e70032084437a83e51bd23f9a37ac33d2a5a05d448d44478b5e0cf443b8cb3008e05f422386e726aa005c06783631235191e1d1833d0c2e21f42d7873d0dea1cfc4b7826b0dc61b9c0be80171236100c1b095608233008c30b887d0fa622a48df8119075a2334a7b91bf0fa6185c43e85af0c8e1b8c3738ac11aae3d6c7fb4d578e824aba560c5af068a05f408a8017019e039448d8de524de49b44948ed4923752d41f046478c0217f408a84cd0c8e4abc7fb48cd8046185c43e87d3115204641d691bf0b5e2b04659891b0d661b8c37388cd1fee0d140be811510ee180c0678727098203446ab8c2117222ea48fb8c189aaf2f445e382a31aad23363a485272a8620944664d57915a355c00b8425057e2374a928b2a923716bc9668601256a571a225c85b10a20c0c0f9411997a6046448d80231db62444a7b4119804621f43ea861719fe16bc52e8cb31db624445e38bd1115a046435986e30dce046c6ab834502fa005c212830707c223741f28a891a860a8c462411b9fee046c79e411988960c5c6428de50b5e180422583170232355c76c9553060e2caa6f4cd6314ee33dca894d63918a5104a884d13863a0a6a659c34321a5328e5b887fd16d9246e5e980230faa297448d887d0b5e185c6978fbd1582422c4b786b32a260e043a78a8f14662a246a18a8b12ea2b8c5e3942f13362f045e88b63179a2e5433a8ab729ea387406e83f11006165c2e5805d13ca12a24b7c5af0bfa180422584d112dd2b0630b887d2b1e36e425794da95070e8c79b4a71820229b63ac8baa94bb0eac79b4a2b858a0f7a4b7d0dd11bf197c96c86588923140c24892b8912b2f2c5be8bcd04b2508223fc8d10a364dea22ec48d0ed5112e2d785fd0c02124c86e865e82870b9c79841418c2e1f6445140a992de114a011c887018202a422e80a90286221c060814117d63f045f9847f17324db47998581089650c4011929118b911fe05481431f822fcc0a08beb26da02a45f48bf502863f045f988ad17da05045f5872917aa2bf444380c1065a112c5c0822b0f5220241c18259218a265c5228a8904ee4a0c12b8f9910320282225cfc1123e0c9c3ea83a71f52596464280ab00461d2c46f886d114905060548143110e030477481411e660fe41ce823b04861f1c48f92a5275621ac22593032b7e05f47be80228897090c11d95d12b1e4eec225847f011905060548bf502863ba45f988ad17aa505c5f6888701822e643e3891f065a0504b0f8de917020e0c12c85cd16ce037427b83e511c6109444a887306860d143b584af0045238e71288da912b0f6c1ee8ad702fa3ca43b68473064a513a27bd099118908c68b68e1c82831f1c39e95d12b1e344ca8a876d27762b5c788843502f6324a054c143110e03040548141067a3ccc1fc8231086e226494883da846305040a1839d110e030419e83f906d2247c9d58f33015208c424383e10b9a03ea243cf2f252108c61ce833d07f20da479985cd0fa603ec66a83e110d621b446f92908283050c7e0891f110e03040a08879086e47247b2930711ee5564a9a92bd0d662d0c33a8e150b9a56520a0c0a902863f0411893c30462050c7e080a9110e03041da8141046a2f645ed8bdf16fe2f9490187a909ed050644a8b4f14da3f9c33a85930d7617340a08cb3101e2a0a118c0a902863f043ed8231090d237e7e0891f064e1f541d38fa92cb253f49ca865900d60fec0bd951508ee022c92081f4890f2c345a48bdd180e2e846088c21183e54c42c988ad065a1d544de8a15145e2a2424384a11c523e646cf837314b908c605481431f82221c0608231156a2cd457c823517b22e5c5ed8be316fe2f9439487a9070622b435d832d0b9a))) (q (q (ReplayFast.packedGroup 6 0x20dc2928fbb0cbe1d24ad14fff802e006c0204fe383ee06840d285da9867189c1d18c33042e22a27eec6231a5d3f565759581011d3ea61d0932a9e931ba46cd4e73887239ca66ec7cd19b9317e3dd8c5e99370d0464d4835906a48fa786c87b225538ce9d78af69bcb20d43fd4a699e6e21ec0f18a69120a54d2515c17b087e1bac0498095263a3eac2da833d0cb247249688a2a94d3078c79b887b0f762414534930718bf209c9ae4a73874644ba2fac83d011e133c7e64463834607da204c43d19a1078e79b81e308121d143a3874308c605ec0eb8eaa88c73cdc3dd84090e8e21c40f1887b1e1a118c48f874d19aa22944518a731bca1b8c2fa8c5e9bcb1be47f1826926bd29ce3a3874527623f740228cba88c73c348df8f370f7610243a187470e8a21cc43881e310f629cc0be8e33012e20ac7f1891b1bca3d2435588cf08c53d262fd85f3019e0d8c4544de5993a3794ab44f0d85923cda72cd57b0fd138ce2248faa88c70c144ce440983c63cdc43d84090f76247c719846310ea22947d3845f1e924dfa231c1e31c661b5c79b87bb08121b9c7d481d702f6024c43d8e59103e489c2314e599e6e1024719809303c61b5c373817b03ae1eec7d48e5910f64abc755c093011a0d147d54e598f7621ec0108269099e1e7a703ce07003138ce2048f370f76247c43d81e32512431c71984d50df138ce94492d9003238ca53cc8ad1d562362204c1e30d663cdc43d87bb237e4a2453c80210686381c00c86d70dce05ec0eb8fa707c6489c20483e5041a084c406879f098239642c88f0d17ca2fd46078c2d28763b2c50a85e89e1b422c53a8a891a862f4474f8d629cb33cdc92c8de5193a396253ccf3710f6078c3dd9289237e194c92c8fff103e316c989940502ea3c347ea8a7925413c362308f0d26b93ffe79b887b0f76194c92c91bf03c63ffc04986d702f63f549509073092624ac9688de5058a47aa839cf3703c63ffc0bd81d7237e21ec3dd865324b23f5436b928924de19742a990d929ed3ffe43d87bb251211847ff92a1002e32644ce4fff90f61eec944801f00363ffc41582ff20e54a262b985770f313ffe37c93cf218d3f560ea81d71fa93eaea0f83e29e1b20d415f87fb133a149c0234e338dae54fc00b92a085ff0c0c17f879a99330c14184879a992b2fd45d48a5116ed271659d89210c52141487a805089af38cc5ea449997ca51845fa41e39e6e078c164c91d2221078e79b91bf03c621c43a3874314e605f4642821d0cbe4b4404b85171ffd08760be8c991909078e79b87bb10f60b2470381e3012a27120f1c4d71e6e21ec3dd82c91c0e0d0c8df81e3084a118421a817b192a16442d79289259213047868fab09320f2420184010b1607cc10e8e278f2a215210ec3e5211621ec3cd880d043a0d8495a912f17ca2fd46078c27185a30645bb86750e56042c4ef8e2689330d0c00e83e1041a54b4036930b09313eae7888fab04761ac40d48b1a9e1b00741d082331e194b261a187bb10f61e643cf880d0416084c1f083e50eda50ec95ad08b11b62a246a18d6317a14a2616481e3237e0d0c79b887b0f76118421a817b09ae47241f0820d213653da8e4cde5093232760368c9c89af0b2479b881f23b10b2679b87bb10f6194c164882920f21e6432f84d72b450b268df81e31e6e21ec3dd8461086a074c0bd82c92116109464a8ebf0cbe196419583450cc2023424987991a4a20345e090d92876236ca868bc91512164c3aa42c9a37e3cdc3dd94fd1e6e21ec230843505913ffe35882c503562caa740c0972ac532669648e80992b3cdc92c8ffe8ca716d42db92a0859305ec654808d0b6e0b22230d0c7119e32643cd42c99e6e496443d86590cbe37942a285270d624a840d483451236194a0f1cf3710f61eec8df83c108c216bc8e48dbd23ee078c1644461a37e0f0479b87bb10f629cc2308095012e271641489c494e71d143a3873b1bba51f45394461a37e0f0479b87bb10f64ad448f81e30686381c00c817b07ba22941d484612669078e48f91bf07823cdc3dd887b192a4a842da928925a2078c00d92d9863e20ac42952b5a37e0f0479b87bb10f60b241a18e070812006440f817b23660f741f1820d256a01b40d58498a56b108c78683a3023a07ec0ec4f0d9eb23c32164d1bf07823cdc3dd887b192a4a842da928924de124c164865f105605d43cd86b105fe152442a52a1808a011c3cf52898cae19640bd90c724e7124c023526fa37e4b4479b87bb10f61e7c3cc8045105648b42da82c502f649646f283dea4b30cf464d4d4f922a353a929cf1100e1480e7918b6a8113245404451f7868650928ebc01b00322b028e4c7450e8e2b028c1c097012a16d4a2c8656a2a30cb45cf4c95878238947f0801b0032011c9e990088cb7133c99e44098f36099c109915126b902a634a937b18ea0ae405443d1992a21d4204851f11a20f4432d4c9590ee3254468516d97b62fac60c94192261431e3cf922d0f3141e62b8856d0f313eae32d8fab09313cde0928023120f21e448391ec88af24743ea940e852315b427e412580464d3c07fc023110e0a4407f81248523008c314829100ce17343e9858f073a41e4369912d08ae3cda825c0fb07c13746490862921ea2cec6e84f378c5224843e688a310de21ac87a955126fe49cc1ed42918046) (ReplayFast.packedGroup 6 0x8cc426417f80e205fc11e8323003a49aa15dd39f0b52195c4948097096e1162065d38d0b52054c2648657056224a42c280cb096e41e419e94a7235a100c11b926126dd0ac62d481530992196432b938d20f257e4ac082b1105e20b415d94f70ed61d0439f9461264d0aee0bd8b26856313249c690792bf20ac40d9934911f50ac626481530b52556cac0925f0cae4e3483c82b10b0a460c28b856d012214040388403046e0ad4028832305d10ac62d4865902f657cc2d4865902f60cf488e958124be195c47d887f164e283c158840300a2162ca5d850085630cf41588a0f063a15e4ac1840282a713249c690792bf216a40a984bb05763d8c48683cb2442195c32f869326b60c946f394ff1d7e4f048a05259937a2cca910c90d019624a4642c58510a10f2e4868f63097657e42d4843711f2504c41683ca8577503c0a9c4c9271a41e4afc85a92442054c15d890d1656209c4168c850d261a3c720843b11ee21ac3b59141a8663c7e446888928e20e1c9884e8f911a50ca642c5a9267a1962595c90d0b525734aee869326b61a3c1928de71c810aee0a9922109924e3483c85a91d1e1a4c9ad868f259237343b587750e7e0b8cb1a8291105a3c7a148c1791c8107d65e581f5187a2e7a11cd47b0cbd07d661e8db516d9054e91084c9271a41e411c92c9121a10dc14888f911ee20b443791410d264d6c19283fb28a611cc15d846f00363ffc0fa804702a6140a11cd38d20f216a48a08ce30eea30d49ad868f047e08e439f8b2b14c50a46afc85a9190a08740be865f0b0a0a42910d38d2bf2132483c8f631d1e19849ad92211ff253dc3ba821f047e52f45e8952724b229f24b7c8810c1625ba8cac625232949b643f8fcca44313247b1882f271a41e4afc8409087a23ec435876b286630bc9108bc89d1f4504264d38d20f21ba43758e8f002e20bc2648553255e12dc9fa926d2a7a05cca0bc0710632406a957d35b06324abca0784c8a42f137c42a50798f7a063a264ce8f242e1f24264947d2b0113269c68e8f242e1f2437486eb002e20bc00f801d0d6657e483c866126b6132418c877510aa214c11f857b282e2434aa050798f9220bc00f801d0b5241e404d92db0a561dd4037858b274e09127facff5019d505e6058ba517763aa461452178dd21bac7478017105e4e34a6092c8a0f3007cafc817d24da0d1421e83dd0a56162ca1e8c9c9d1f1bac37495f920f212eca229079096e12b425d8e8f0dd61ba4afc808f067e513c9cf921726b608dca4f94f6a42f1ba437584b7095a023ca27939f067e154c9c685a927ea497c8f9953d109a0da42758233287a0eca83cce8f0dd61ba49c6955b242e43640458019008e3ffc5359417031e14042c5807126da1ba437595f920f1505e41387bd0d55485e90b8e8f2ab61bacabc81f52bf2505c9ad831929ee243421c840b08e5505e747955b0dd655e40fa809b2592243418f843908ea0d8c2394e8f8dd61ba4afc8e8f09765114417938d282e530695a94b5921a0c7ca0fc18f10a5505e747940f89764b22747c6eb0dd257e49c68e8f1c76436495e8019160e29ac0238fff0ffa57ac3e485030c4a36d49114e8f9d1e485e3e490d318693a3e417938d0b523a3c9ad86490632485c0c792c9255f24344295217a81e485a910cd232a15485ea0f8b2304ce023a747c6e92bf24e342d485d7242e505c04d86252442066c32e852b0042126c9578e8f296a243418f8439239952d6a1994af97965374a52c7a717914abe41795f9087a4abc6415073809e496a804c6eb0dd21d2c00c883915fd381637586e910fe1d0c418900924de2c4c2718e048edf41cca5b80168aa31f443b74521870e55f222cc87f0cae154406589291d7e11044798521273211641a08368a8fb4db49ad547b8ada124c46f4fb9874a3ee2a30c06d0a3602340bf51418b52567c8a04a0f8562283a642c60b0c4a00746425453887e05ec8d952998e764a62a27c4030575381643f940f1c09510e2498ff08a7714ec29a8700a88330945de94b3174d50ae612872b182d507e267849c9d1f21fc747541780da12dc90b540f8e8a1d1c04752178b52175c90b809aa81352dcaa553cf81564f3a7e4c2431f9141ce41b8525194241ca8a0c5a922814f4e68c8a20a79f195cafd8658a653063c99441058e6604129d7d4cb07854eae3fb82dd10a94dc69628b26a2d318848b4536d84861dd29b4c4410aa14d7e191823d053938de2bd8e36965705f410e96470cbe159442a82dd05ca2caa9a4c86b0ed653da99ed33d039e577299ec90d2bf216a432c88f9105a0664aee809b0bae05bc834814f2ae54cd607a836ea6571bac3748b26a65320bc4868d0085770d0c00c82bb285a0f6a6e6c2391b9905e60bc88dea63b10ec4dd5319a7222232140c32108da0a0417452d98e8a1d1c04652c9abf253da95ac90d1ce54abe48694f6a4df21fc37486eb1375132621e84c9011d49861918854a0f357bcaf5452190fe41e43a38520948f079c52352599366576c5d551f7a69214ac46f806d259d368e39d88770f6a47dc1a28da2a47f099435551c9867a2c6c20082df07c146fe47d81cf11be197c2498fcca25f20eca57505f90f2241482f512b904e323a642c5a9003e0d140be95f1023e32142e880ce9fc73f8c9304da39b464a8286cc6e90dd6006a839c5a90dd2)) (q (ReplayFast.packedGroup 6 0x192e106876c89e705d49df4267819602ac43f8267225e209c47d844110fe223444487a5237e21c4329879b04c651aa133c1f511121e9413384f31135099e065882710fe02ac47d843f0f4a4d74a7987a510fe02ac04d923d1b06099c5ba9481009e134c2c292cd0a0113ce39d887f09e6545a0fac90303e915e643b85790cbd17d616f82c483eb07d45e7457982fa42622a6c17b087e23ec4368f3d0d2a196227ac03f00762b4c57e44f39b42194a264c73b27c906669dd80170036006499995eb160e164c0cc8a6a84cf1d1c13192008197026c0658f37107a02ac64740cb8156032c7b18bce8197032c055962d09923d8c5e5874f111222343d58c2f04ce2232264c0cb01563d8c2054461866a1d5222cd3c3083f30f45e443cb8eda08fc038430b8d7a4852065c0cb015621fc668883d08720c2c1809199083e0f2ca19441f99a20c2c3a18b228797223498c8381248251aa065c0ab019620bc0c788ff1d320f2a20dc21104950f2e41788ff11f1032e76280ab8dd61ba405580cb0136317c79b43b38f6a1cec86340cb8dd61ba40558e3b01962d1c0458b27031e30f4af58889111a1eac1c395b3160e0c9c67c432390422142158c889111a1eac1c395b31bf22c1a065c0ab0dd21bac00c90d9002e011c045918f01964af4413926f0e764222065c6eb0dd2240c59340ab8156032c43c82b11c950c664848bd08563026c79b874310f21bac37487c108c1032e05580cb056220e4a5a42b1a56a032e04d86e5019602ac96280c1031e2f2c7448b95111230f444687ab04cf0e0415840cb979e02ac3a1887f111a22243d2883528d502ae04d80ab01963cdc4848e728197032c99480aa81974ad4055c09b105e02ac79b88791c9624143dd8e988157032c372809b015603040c78267111a22241c08bcb187a1eac158cbc916fa0c74120829d009e4c62133c09b01961b94055889b018107d6ae5889a81572f3c05580cb031e226ca7b82b10dd61ba48698f112b86513cadf40ab887a02ac71a40cb905e1bac374887f01961cec8d481f504cd032e06595cb29ed0ac6417843d02fa26746b782fd1e2e100a065d07904ce20bc18e826501960ac414b82e989ce2152158c82f150e0c44475885284cf52f482841f99d6e2dca0fac73b23321edc13390c728da133c9f441b393ce131a0ccc72b2965032e3e2923e815731d432587648137026c36a890b2b11026e0658821271a41e4055935b013624340fc409b81564d6c06588210d2643a4425819901361534afc85a905d206cc0fa808d09ea0d0407780cf03a623ec435841f0fea466c75141b385d2032c410938d20f202ac9ad8693036643a442581990a9a57e4a5b876f05623ffc02385d50ba2140a174d38d11362f3a0fac0cb271a41e40cc80ab10424d6c59381b38b0a14949d540ab8b52032c628938d0332026c41093cf003241e49ae8fb7015606cc4868f2514c506ce2d480cb18a2066404d8821279e2c9a0ccc09b271a41e4065854d104257e42d48093258a3d8c0cc86610d264d6c0fb94731096453c15983191bea21ac439873d0c9e215404781f5036603bc067811f19560e0482841b388360ba410f81b3049107d63058e970c02137caab41b3836618940748f47070222345d28bbb127630a20d9d319179d06660cc85a90136196406580ab10424b1404994470a9a16a42ed941702e606ca0ccc0cb258a024c2d495d501374e3483c80cb10421ba43758199121a026c71d81f526b607e6192885283eb4e3483c809b0b523a24583925f1b06488a04dc90d0a9a20842d4831f08723f9c42c8693239a026c27585da83331bac3748b27019607d40658199271a41e42a688210b5207e47f380f72ab6176c275885083f316a40cc925f271a1b9406590790a9a20844728fdf03f212b4047834101de176ca0b81731fe907e62d48fdf258a1b942ef95811faa4b6c2fa94428333032c995819903eb4d6c324914e833306649c68bce83331bac0658323095a0f2c0fc95f90332106c25d8459076638140fa445981960c8c25d854d00e239bc3a1840b979230f45e543cba40e06ca191c6eb0dd24e3483c80cb10420664191935b20124ee4324884b229e1fdc71d808b1ffe466c16e829720090c8e37586e9164e032c2a6938d064601c473787430e7a52bc5e743b382e63922191c0cb03321bac2d485df25b603b429381b39bea023a0ccc6eb0dd24dc40654153803e0a42065d38d0b5241e4264815301963d8c48681b3095a12dc1e593992442195c32f869326b60c946f382910332517c23941b38992032c4868f6302a64e3483c95f90b52556cabc81b326b61a3c192840b1bce0c8c720843b11ee11bc43583810ed63a3a191c40b067a10dca2991cb08e506ce26480cb121a054cabc896f2ab63d8c9c690790b52195c32c8f2906462cac0d9882707664e648bd43b38b1652ec42d8501064e0142191d579121a3d8c21b83f902f625849e088f908e65164028882d1092592a065d40f01950aee9b2888a85634e3419e840316364724a298369047a08dc0be81f70766010402192108197032c9ad8153271a41e49b692c882ff0b8c42a40cb82a613249c690790b52195c32c925f056224a404a809701964e7c2ed84f305764da49cf8929012a12dc25d938d10de05fc1d995cf15f647ca0bfc929012e02540bf8173292a) (ReplayFast.packedGroup 6 0x79c7b748f18ad615dc39148ed8166064c62c48e78f9a4d42424d6510ed520f62ca8c028fdb103c68d46eb8d3e46f2372d1b700d23cda2f6c86706720cdc2f6830b22911b5643d8ade8a9b3fac51e95288a2f1cec7da44f3995e09a2060c24f0d5502a66c18b6e81372f245b183350181012605480490daa026c8958f368093012437280a90daa08740c7943e8563327c429421d90fe28ea0fac16b2955012605486d500921b947a4882d11f207d4b16908723c507d60fa86e500924c1c41680a90b0e21b4279854d0dd650ca024c1f50fda02a436a954b0dca012410e8f9e809307d43f6954b0dca20f45dd83350dd630a404d8c2317c202a45f885930a2e58b460e80490e622a9c5d28a45179e23c4b0a81eb2b9a21ac6c2880d171a3a2c3d48c150b1e3c44ae1931f00e107d605486d50dca07d47a4962d056220b484388f885630ac405486d50dca579c0fac2b10a2e1fb437280a90daa58b4473886d03ea21ac476843b03d65734446838108ea212419294de83eb02a436a801b003207d2476cbcb111a226ca358d1f083d239e47b88e7262e022c00c8b471ffe223493183811a0a56ca473cb27039222346f093908a2f02a443f86d50dca145a279c0a90daa13ca3b7d3911a450ac637288e711da1fb437288e7107a2d1c593818f05621dba476c0a9031e2132475c803100a253a473c0a90daa39c246fc01b002e0064535454d8a9a0b8c42b484d8b0e20b442844f3a98e195c2798658907b02a436a843f02f654d479e886d0d1219623f6c0a90daa1b943b2962d105e3a6447c476590fe20f447946eba2a602a2374c73b27d11b9648580a88a9b21ac757426783ce5782055c26904261fd2054c0a910f2026c79b80ab04ce145e41388f284cf241405441f5802e237c969801728c214aa060cbc3179a31b439591b081530304054888111e22f3a065c17b11bd030605580a90182032c7768ed1121a07d2065c0c10196574406080a904ce145a243c73b0f661e62065c0c10152220493a80c10152032c133c437105a3caa065c0cb29ed07d677691e31e55032e05480ab11023244060c0a9018216bc05580cb110207d437580a9110202ac2d780cb03ea4c6408b920c818302a405580cb0b5e22040fa821d11ee24340608d25022e4c62060c0ab0152032c2d7888103ea087447b890d018213348fb86010c324c6210ec5af03a6073c11c8cf283eb005c8eb40c1815222042d780cb0156026c10e81f511ee030448691d702f628ac01088de83eb220421f942d00362b02060c0ab015222046c340a9813607d4054826701823d4c0fa80a90156026c13380c10e86032c3748bce85ab340c4d8901d0b85099e05481f50dca0b5441b82671586121c4389600890f149441b809b18a24b4499643c182d608041e142d58156032c0fa854d07821cf4374962d0eca121c21d80191ffe3a2493193052b660e6416a448783ea121c2a647659d122e844468889071636fc5c446eb88760f42374c87f1b5e20c498e454d83ea0f042a6962d0e7a22346178d1f28d515360fa80a907821cf406588310f662cba1e0c0cb0782102c2a6843b168e30f4af5454d83ea0f04205848781560f4648694688783026c37280a903ea032c055887f1b5e20c43a189bb084a10ec94792d503922f045e185930f7a1e6c127889b178e2f445e48bab0cea22cc19a8d830eaa2d8c4de8377070251ac131960d1edd0eee1098268815307d406580ab01360eec0549409106e149465094812906197c968817502fa01c41e88a6e8153121c1e0954b195210fc054854c87a31d24a0143bb83ea02ac1e883bb10d621b447686e90a4a535c3fd43bb83ea02ac1dd86e9abd20f460fa83d110d658041e886e5015607d404d80cb10423894436886b0fea0ae49ca940728061ac21e8c0ab03ea208447d43c1906e0f02054c17b244e02a404687ed133902a605483d08dcb07d4055932e890f21b443792452b32239c7d243c18a4a3284a40959905721fda133c86b1f7507d604d80ab04ce07d41e086bd01810f060fa8267019602ac21b88f1121a21b447c882d0dd6552a0fac6e504ce07d4065962d07822fbc5f68e8917323d6c3b2926317010f0637283c12c5a07d47fc82670196121c374884d11d63a245d1876520fe2e2a475c88d111223ac3d588eb0e620e042c989e70eca55c45c283350cea2634b218a0714ee127c72f8ab70ed603446ed49e7871a0e1c1c0902d16be0c9c4b7d2411cb6240e105826e91d73a241c58ba10eca2e22426d3c30edf2434446888907024d9419387a71bce0e34af58b6d08764f52374cc1f111a0e2c1c38c3d171e2e9c3b28c16890f58b4065809b17c62f7c3fe8bdb090e1ba43b2c32719f232bc1374487813655d444643c1815607d413386e5086e0f04065818f121a23dc47c886b10da20b43b2876b086e243447b886f01363c7c1fc8c4f07b605d42438eb48ecb026c494865f0cae05d496546eb82f63cf446f851b0cbd1ba683f8b7e8dcb099c05586bd90fe209c8d0426784ce2f3a2bccc07187a301222cc74715ed099e04d81f504ce063c28b8bcd17862f042c9845917962f447fc8731178e2eac33a833520a2590c241946b093e1af228bc09b03ea099c0c794f7019602ac4468381185e4e44a358caf05aa0cf468f8a2b1ffe3fcc43588710a2e15e235ec2410ee9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2414813873b0f76335474f876b093e13843ca8aef06c206b40ed8bc10e0628f451843b390f6121c41483b28f431eec39d887b25421cec2d98c9a8f2f1cec3dd876b1056347c43d848d256113ce43d84870f761cec68f879f105613ca3cac87b11462474454839d178d1e4e8d992c707b91be636985830e351bce53e8a23115a399c5588b310cce166c31f863d0bf322b4462853303164d8a2fbc6f30d66360408085f72a52198474280d114da34cc2fc45f78bee29f2379c8ad0c1a169c37980d10bb619842a646f39cd23fac54589b317a217e61638b9506aa0fac5d545f7988229b22bfc8b5116e2ff2274d0d1178d03e607c8070824f0cb451b8a4118aa25044dc8b3304f2049c1ab44cb923e35fa24ecf8b180230343318be288a3244c923431ba3f244fa148d1a30662202c140c7391441092e43d87c31149056e26092b6828f075409f413d9856523c4464113899e12bc28040e5809e0e945698045064e4fdc72d82630116079c08980e500d60b7c173823f050211dc0ad81d3086a10ec48c89230c4a18640aa80d101fa030c9a1813d0f2a1394930413d803e1ac416381d7084a14042bd8847028e3fec62d872728760a447fc902711ba2a2c5448a8f1402350c5198121027a2f8a0a3c42510d61fd49c4943b1ff2409c46e8a8b15122a3c5718d43146604f45f18139181904f67c595d681cb013c0228327074a4fdc72d8263022601c412580e52c4e12bc76440e5874a03944ce411380de162c12584b91c4e1402022c3a5009e044c18d813d0f8a2b4c976814700e20c9c9fb8e5b0642022c0f3815501ce011426796268643162c4148854828f04f43e28320827b04f40a3429b90e621d424e413d881e0c6c09e86250c561f5c7e08e472466152435441478fae0e940278d05074a051c068829b04fe0c6c3c98299061a3c5a14dc113074a3dbc1b784651cb5051e09e86190c4a18ac31783a5009e051c26084e909ca28ec193829b121a3bf414c429b85362fc4151cbed187a2faa14dc29b17c230a4605941b0cea370a14dc29b1e262f6a14dc8890af2164c14d8a151a061714a9886750f4e305a14dd16d226230f435d8c20828f0c6c1518147012e0a6a18dc113074a03c40f68f6e8547024c14dc7d7064e0a661d2896e828f0e94027814701ce005c3c9831b0fae0a6c9168f16828f1f5c02783a5054601161d2804f26be01c41d2804f064e162c92085010956011209ec113074a013c0ac813d1f72039c0f3814705320a8c22884cb0afe132c14c81131f72079c02783a502b203d43e284c915a6006c95c457f8fae496c281854726be01c2265c7d702263ee402783a502b2039c09e81470532079c1518451008e133c92d9567047a12462c5807088a317fc2668316864308f41908e5a8533044c02783a502b2039c3eb83a5009e0c9c2c2829b1cb6141410584cb0089051e02781470fae407a0a3c1131f72079c02783a502b2039c6f1813f0546561402783a502263ee40f382a31bc604fc0ac80e7027a051c14c42a3846628a400c4299809e0e94089815901ce03d43d08045159e1f5c14c92b8828f04fc01085b10f42502c301888110fa1bdc0a3956727e24fb209fc6f300921be209ec3a501e207b47a341138fae044a09cc121141e1712090c5950b262f9a089c113027a0e940278121012a045c0f382991c5e04e401092ba827304f41d2812103ce3d1c089804f03a6559c1b289608243044c09e83a5009e04e43cb813f23221344090801d04de341209fc13d0f2e114408983a5009e0c6c72d829b046617dc08a84cd0bf217ec5604139822604f41d2804f01ea039c0788139054602f409f8503099a0482151c021046632bc6e480190242134495c413f817a12ac9cc807106420a8a089c13d074a013c3e292ed15a6044c8c884d30f2e141428180f501ce02f42b584af0922366409041138f8a0e9402792ed027a044c0e981e7011a3d1c26780f10a0a140c2a393992bfa01c209ec3a5009e28ac3e292ed027a025409f939914d62b0a09ec04f074a28ac3e28ad3027a186431291910afe1f14569919109a6298c090801f097e1614280457f94561f140278a6b0afd2b4e132831b05352b0e089808d099e162c280413f827a28ac3e28451074a013c976813f06de26ec8c8811303a602349d8846d099e29be13f879e8aff134c2bf850094d704f451587c5074a013c97684ab0086267419393c92035298e7c684b91a0d28f657193f294771f4414c4a2b827e0e9402783270fae490472d820b05464e641d2804f0fae162c119832710aa0a6c186826e941f3e2c3318c0085470a8c4ddc09701260c6c14d88cf08d91e5e1d2804f1e8e141428181ed0a8e1e4e9cc93df00e117de13780970126283a228c3a5009e34141d2886f06d608ccae7946710d621b4027827f08a23d1c2fb82650f261e5c9f889bb133a022c2bf901b0a0117de1d2886f06d608cc2fb809304dd11461d2886f06d609fc11995cf28ce013c0f881e708a211a47ba8a2b02b2186451d8a3d012e0c3444280490de623e251ec08b0afe216a51dc3a510de0dac13f95cf08d21e4c4294a2b809e04fc51582650f2e022c2bf8504945709bc1868852941f0ca44f3c01f024117de1d2804f25f605547a385f70c5622141378049012e1bcc7b149bb874a013c02196271ede119414d499d8226) (q (ReplayFast.packedGroup 6 0x35b20ccc623099500dead98383065a0d249e6891f0032006c00b8a4d084e00dc0cc8d9520824eec9118a51021626f44e189b1140a380c51a8fc1257a257c1aa80d1158653420ccc01b002e0064526842707060cb4435887b1c222d1c95e825906ee26f44d88cb71606087c84d95ea806f4f3400d80170032293445c84272b660e0c196891f13b600dc53d819910f621f45a38125277609644fa81210d8a0ddc6d08105137a340c50f908127e631ec31e87290e6a14c483241998032006c00b8a7b149a56cc1c1832d0692247c0238daf07661eec62d8a61114a08ac1d4922319763a340cc89ae9b5f006400d801714f64f3421395b307060cb41a4891f168e049412c89f506ee16544de90810e4e1ca4af587c711461db48c288489b2b18346ca4cbba322022c65d4da19e6e27d400c801b002e29ec330866b240935fe3148d7e9b2b169c7fb4d8791ce2b9a6bfc7d3237534ce21b83dc9a0b16247e94cf98b1e13fa52dc88d164e22243d283810036006400b8041011633e45a387ab1a0a296a67cc3810036006400b804101160e2c67c4d2596762484834839d1155346e2ce8737144133e69fb8a5a99e70e8436a4ced8bfa180c37386e321ba4644673891a99a317742a58e8492071d345e8484f8c4e013c9a68f75075621b47f180950126496c427924112060a72666c61109aa17fa658c1ab0d5d151e2a3854b0e4132ae5f286751859010e08b81151c0e010a2fdc8830bf607548634ca9a512431c0ea940a994322dc86788d8993f21f46584c9b90f61cec8fd908e98db01442834b13a1f643fc08b93c895ef21bcaaf40a7a4b6025480f871b0e4606940534af390fa21ec31487cd0b1e24746ca8f1524a221442ba850495bf06ac3a4854b091e33b403849e59e7256e2070cb3d00922d62005cd431a0622c42ca8aa30b860b6c0c9853d129624d402e896713ca295c00580e1069a2b7c18d8a208017002c059927695bf340c2e1853d18f60a44493455b9162002c058925722f2156c2894acf8a961ab2561c61f22c52b0616487bb10f633545e38ac10f7621ec66a8ac30d6644ac5e94ac395821eec43d8cd517a62b0c22e8049120a2b3c5f38bf9199a25ba567c7bb10f6335422e87951586209c482885310a215ec3808a2f143e2b3c2ca8adf1b961d0c6668fcf25120bfc0eb93ba95bf23047a890bf2a192b3e458863d0a1218c4a794ac3959e2b043ca845d0f7621ec66a8bd3120a209c81a8a311ace230480a8ec30982316ca1d804913392b06460845d0f7621ec66a88d515ee2b0456f8ac317912b7e3bb86b30d76452a561c8d50daa2b0c56088c115ee188c456925107460e043ca87bb10f6335463688c50ffa0f945898a8b18822f343a1881f0f36093c56f8a29141d2b7e31186d507420b2422e87bb10f63354579833d003a03bc2d68adf0bba176c8c3854b18eb01ac3564af39bba2bcc5e64b1391b23fac5e6880d067a1d0c8ec8fd91c022c4a636ca7d1502359c5198b631786315c76390149587230446a8af70b4e2b0a62fc3e514f12bee7618b6c95bf50c47514ac388ba1eec43d8cd529e6316c3a1881f1f022b7a36ac2c90f7621ec66a905f15862f1c36a90d117a51b563dd887b19aa1b5457d8bd098a30cd4b214afb98a22bec3dd887b19aa1174a794afb8b5e1eec43d8afa98a3417c1648ac30f7621ec66a8bc718a21eec43d8cd517852bbe61686b718012b0e3dd887b19aa2b0c5e1861715dd2b0e5398ac295e7316c40f91d924e61fca561c6d515e61eec43d905f059233545e885e306922f1c5e994e715862f144568d6714d254ea628c6bb17a530be5118a7d151618f431f85590bf12b0e2cd8bd116c62b0c7314ba397d22fcc3338be695f7316c26c8ade953b29a424e47958f7621ec66a82c90f2a0e8436a8bc717a219d47ee8bc08f2b198416487bb10f6335471e879517a22f1c0248afa8f2b198471e87bb10f633545e88661153a2e8c3ca86670f7621ec66a82c9178a16a42ed85d7185e03bc5978adf04d6529c9cf4b2f8e8a2cba617c5a9067e50923cac7bb0f292e8e3118a9c965f12348fe4b2b97a22bee3338bc4953b19841648a9d00922414464849c953b198471e8af68137026c57b861715392bde3dd809b10f633545e8845d0f7621ec66a8bc909aa316ca1c4adf8f7621ec62d87431fbe326c0234ad399aa2f42055c743103e3f84055879a8137026c567c7bb10f633545398b628137026c5348a6d05921eec43d8cd5204e0d240918ac117a22f4c5e18bc529ce2b0e6b38a8b0de529b64888d2081370b2422e87bb10f63354a918a7314da58fc36a8381178e2d8c5148bab20722f4c5e1809b066a316c260927e94db1eec43d8cd52a4629cc5608a6d16c52b063dd887b19aa0b245e34a6d94522f0c5e98e690d763d72535cbe90b262f62531c6c52261290687b8049108d28f617f885294770f841ed81cf0fcd28ae21283db1451211e423812117a928a6a0e8baa941f40948e7837c933b2fe4600896f8ffa2ff23cbcfc517cd117622e84f384763a7a22ec73b0f7613cc3cb845d211d1e5e3cb84f2908f048478e480b97a219ac5e047a1a83a4092279c87b0f761cec6af84f30f423da445147a18e7647ec24344f38e761eecae1925309e61eec39d887b254238041a088770b6e1e8406680c3123a21ec488849d0d4e) (ReplayFast.packedGroup 6 0x244442d886b114623244659655035601c427582e71da933be7048cee9e1b0c347bf4ea38c2e1f0426a8f0d0aee3a8a5abc87912122d5a824c1f1124611da788c7c91e2140e618f843908e9119e42a846710a140d65c590298ffa2e1a80ed16b1715405e0f889190736103c23b8325051e3fd2804c1f10c561c924e8c3c513a2190a802cb9920921aec0248ba88f1f042c1c48e630f1e1d627ffc0f122111ba626c86e89ffb493431f4ff9a49a18f27fbc1d7027d39863e78e6090930e749c544e19192425c465428b8f8e21ec39d8e9f1d92364c27584e1109221443cf828b05c61e441224341867e0d0404640eb81d602327fac40f24153f4e36f8fd29fcf15dc09f4915922a35326afc86b1abd3f8e43e85b32a2d3f5639e909a9fa71b8451a49d1943627427e7d15d123608641a2c34501193f1630f891d19a53ede39e8cb31b721dac1a284b501193ed63e988a89f3f210c420872503961c6a3c8c021003a589c3c8876c9f1b208c4128a349f0316cc28b4f75867a0f82667c33523624092593c87111431fd42b887f8888f20cc667426b91423dd443e833d012e0afc48d83db061e4374135836d06d24dd46598877088e091c3a4860d00de408c5348528888f025c19e8cb310ee180c1238749088e01bc294902284d70cf448d82bf07b6437421e809310fa02fc0cd80fb164e169c3068fd91b021b44659826a91430cf4450836706d24a441ed83e1039e3e0451a48a19eea21f419e8f8d25220b041b685b310ee1d2404680bd017e0f744508a3503ae4272450c87d012a11243768d9d114218027c6c87d07b60f8402081cf21ba28d437688371b3a228430085ff10e215b43fd4f8190fa02fc0cd80fb0302183437193469eeb21f419e8f3307f20e74948836907b639041f08433146a03ec86e85a70c1a134430145b38b6616c40464f6f91e623d477f81d714693d76438840306c6176c7adc54b0bb93d2607981ab0bb53cae5f288e98c4e4a4a142c663180504667a48ba902322f943ec86232276334a08cd1b7050a16ec08c87d91e922ea47958c0f1806409c3318bd3122a3dd44744f498fb20e845368119177e2fd489d824b1eea22ac4528c2116ee188c314886b14823cdc6af9027207230643948eb69e57244c3148cd2806f29a43538911006d01061f083db039e112201bcf4914d21a9c5368f2b006e01047ba866114d21a9c5368f3d97862e5470a8b6280832f0479e8bc7172a2f140208b629cfb2e745f48e7d16d53d267958bc09e8f1bbc51a40379e562f043598a690d4e00dc43c88f311ee0c3c21f8c91146913a670e8b62806f29a43538a6d204e13a46018c0f17523cf45bb8037214d3cf643e91e0806f28444dc803716ed13a65348f2b09d1050643e81409e5729a46aa86a69e3b0cb411840ed81da023278bcf3717ba2fec018866101124ffa466c32d11993c5616094ec9e27248caf14eed8e6642e2763c43b087228d22a8c5ad0b56023443884bb0aa13ad63a284d929d21b64751d40b0bf653a274cd34127653a5e3b6876b048612f4038469d81ee1a742ed4e738e761edc738d289218d39be35b8bd894df21bc1b3428b851629ba720c43507b533d621a8a348b6b16dc2da808c81f35264446408f8f7e33d2046c08d011d02461cc9017273203e2047c091011e28d271dce3b224a39044928327103e1efc42a874318561fcc2b280e51cd3360c5bb4e4b903e1d0c42a85410fe539260b7865c9c8338ec4918bd29c7b16344284e3b9c760c9c5e94e3b8f7e207c4294e338f7e3c92713d37f086a11ca30dc3a90c3622aa533c7bb10f6299a703c62d152d23a65208bf5093223a485b4e0597c219ac5ff4de3905620a451a4de18b1e1c826eec743105224347fe821c9bb7134c7fd4dc98e8646226dfc90f1ce536be19a8bae9b43209c87f49db8c56013c4ed4d95841609a266bcdb719ae380a634d35b24bd299677a8c6914c925a65e9804917892176333886310ba25a26c5c03b007a2cca6adc86f114d0bee46c82fb11b935161d28d449a671f3c2764d15873a24844554d0b96422c947ba8b5089371fdc3fa88570936161c2944cbba3c623d42bb88f6830702540c19630968f335ca734b4386d24a4482541e38d22078a593c33d0302246c2248d6e960f33dc4ee809894f721f448492bf1b3a005c21d86ef206d14ee29d85c294cb0e2c12c90a88abf36cc40c855f0f1524064328331066624bc846895b10361e1a375c9011ab61bac4654a619176299252dc4a1149b3ab43814a35802e296caa54a098cc6165468549f590ea34ca4edc58f0fae14124afc3270fae3c6a092c3271246362a045ce030d8a4282023cae3214d01068538a11137200de5048f2280371f4ca00887b109d005e00b8b26803301bc2254017802e4e4c9dd4017806e21e43e98cd5160e01244fa80190036005c02380411afe4e342e68b4314f6488c33186b51c2900de3e9808b0036006400b8041062e00dc5838cd510fa4eec437886b073a247c45593cd236a4af436a80471afe17343118b43244629ec7198125108e40a47318ecb14290c5e3ea8d14806f00dc9e6895f03c627d400c801b002e29ec02380411afe17345a186f72446198c01893bb0c2e0c5a4afd5b30706006400d8017008e01040cc887b168e09643e985cd0c46140c4739223093e298411587a9024e))) (q (q (ReplayFast.packedGroup 6 0x22b42ac484f805231622a6cfdb0a991bce35d86f286371734427400180020c6a09cc5bb0271049e1c4812699db16bc6764d63a61e358a476c02911d9279602489e48037115c00d4149916a0522597c021165d29963d58a648dcb01243724eab82ee3aaa7f2c5b31fc93ad62da94a698d316c475a46318b5231a2062c049018903fe02480fe8b5b20c431840fd8b564412077c5ab01f90236077808c82e305c4046417782ee0232074c0e90119039e073808c82fb05f404640cd819a0232063c0c70119030e061808c81fb16b404640bf817e0232056c0ad0119007e00f80fc8303007c0c0411d803e047200ec01d0301431e5c1866b16fd202e4058bc48d8f1b1c9ce50b99802303435a8bf2a14b0d146dc50a18f9e451a34dc69b17b9427e3358030a13b2f142ca8bc086230afc1884837921221e495f88f311ee20dc21d80168193032408e509996c60e245be4e019c023f640465097985a2ef45f98b8f0f1e2dd2847c42508e132ae6558c0ea11319d470e5087aa1253920b9c1730119421665780eb06d11bfe37f8fdb177941d63088600a0d7164c6b550518092246c78a94e2868b0d0c1a2504b85b641aa7f7c10116653ed6229935a8abf0cb439483830f524212050c7a904b2265c4de8a45151209dc0e082570abe02827bfc25907061ea48ad40418126010262cc63f0c7a062423e8c589e2f38846304a4d8d76281c6818ae319ee35ac5178ef71e1e0bec5264f09886e11c276bc87b24f1045608a93b09b5b36b41a94e758e5239d2759c5a926b6175c2ed93f5096e1e72751c0f523a93a4e3118fb49c731f546f7861f123a22ac6f783ab074238e2737c91f1e4939961c28b6a82f316a40bc865f292a4f6271ccac32c661a1cade40698c4e0eac0344d999d4636626f7cf370b6f21ec3a685b69b5f3cdc6cdc87b0e9916de00894f682f316dc00f809502f1078e5b08b932a0e512c11840899b360124845947703c602245e688b517a5366e6d789848ecb40dc6cd8765087e28d2612ceb30e0d26167f78985184936be0c18d551b5e2f3247ec8fd169136be0c18d5511762f12677c3e112360b125a4d373119115fe2bf8c271176300a36dc6db1da12a5650f8ed69223303c5f28c0312222dda538c4271bdd283e19282e121bd009648e88a3004a229a504c6ed105a3b42502cb751c3a2f8a4c2c8bb180113a62748bc0907320dc41c8a3492230cb450448d3905a3b1a142c28517c9046e2d88021003e21f430b84cd0bfa180c0ea811a907b26145ca47ed8d6e3d1234dcb6f17f6301c84f8ba08ca72f447ed9287178113ae286937689cb39bc5eb449b97f616545ee448b97f216545ed4463970616545bf434780de01ac35488d285db0b84172849a80231f4c00842d5812a024c41f40cf819e0232060c4c101810a2647a81d711e50a1e51a813f105e323a10cc43b08e508560cf921b07ba086416241f783ae23d20c1d38f177222fc5fe4155907a2f920a9cf1716dd0526213949a806f0e841b440119222232446581ab19de054c43c887b10fa00dc008854b00e2104c9bd82e105ce0b94514885b10a63d5440681491c72173c34d85d5204e33641a388ab0ff20e0417684ef28ee20fc470829701262a2c1d681f7188229c490841498a9603fc2c786a8806f054c43d887910de33bc48888c9119606ac10a806f0a5a329cb2a869f0d2a1a8c2a48851060600dc3f68a6d08960e84455811902aa118c0fd8095029220fc871836a82ab21e43f68a6d1452203448888c90d4621f434a88470d3e409c43d886f10da1984143902b11c22a2c5448d67143e05545648bdd17da30445db8bfb226217ac086863d09161e120aaca6d1222232434a902b0d3e409c3f68a29101a238454586a3108e0a1c0aa8daf22162faa0aacd6715c60e8453687ed11921a8c34a88470d3e409c65388cb035619842f585e90202130483a815501a2397c5e0415586060dac8718233051220fc0468155030500de4888851101a21f44238879204e0f943308287006e355419384e520560b52272c5cd1cc90b56163887d10f613945d08bdd17da30445a48b0d17122edc1c1905d084e0b5497244e589ca2e7c5c38bb507060964213949120491396163887d0e52280c4c68a211a1e28144d78a8911c25884b2184f5005a128c2728b9917022ce45d78383210631ec88944e5a26213042e6924e806f06ac2258037083108560a989111192232c0d583e500e246f4209937b05ca216c2c7821489c345fc5fc43479e1a09bc41f80211d2508564888853101a0b1c43c8a2910fa21b410a86a9204e188c45585dd07020bb4068902b11c22a2c4d983551729085643d8879122238e4062415399de244446488cb0356229445184eb070201c48de841326f60b9442d88531eaa1c5440686170c5e188c27284e10092031462d882b0f3e054c10a88770ca62a541d64215842a0d1a0a9c24f009251dc00e85b702a609a451486b3023223845458c41141d33be48888c9119606ac4358871114613ac03891bd08264dec172885b10a63d5438a862324ce13942708049018a316c6f1882b25b242940a944eb922222940d5806f2caa1a7c351854908be112c01b8f0908310a1e48887c709d633bc43588a51192232c0d582e508be01c42a585491daa0a1c2254cef8f8e244499244eb8f8e244442d8cef0f8e) (ReplayFast.packedGroup 6 0x53cc48f88c114a2437c1a486fd1d52328c6f7804910f229cc4ce8483244a42fc72b4ea9a15e0ea42764def94a20d2437e90ae94a353cc4608ee92876294491287d5064e247c42d90bf0af63d446f78675133a1adc7544ee990f239be3a694f294a31f5437e91091cde19d47a884271cce2a2c6208a51194623a4a794e6f8faa0fac53c880d1cde53ca72bce171ea1120e4ea8667075e0fac19783b50b36120c2e68199194600547a84483969e060c2414a7390f227544608049133a0ebc3dd8a73104e1e643cd84c1049e36849128d3f8d6a3e0a539c01121be1eec3938a73182e3db4774913b1a7e189c72b90ae9a7f29cc00890af120a417c6a48d3f075944ee0088ba7065e0ed45f194c522962dd489d8e8ca29700448998bd0a27751044d74ee9802238869c98bd094e729cc9128edb120a42ba539c87b23e2178c39d8e2119463ba44828a73215d3ba639d8e2121e2328a710c0110e76489486f887b1c4253cc8f69061073a1eec43d90af104e3ba49d082869c430044482891d28762754a8d8e211f7d37ee24594151ea221ec3dd8cd5075e275448f88c10b9a43e465192251bf63852245c537182622bc4608b4f2276328c8a58f511e6e26742459105075e03748a8898d140e2a6a8a5d13b0c3e4c8c028891f269e1f4c2c78d7f1ba245062ba8850a277221c89d513f8cd6002a89dc8c1286617345e44e7180923cdc04d8a691bde42bc0f14dfb8d76401c024943a89b3248c6f18dfb09b1340621d93c09873248c36c86dd09b3378c6808a3485030cdc140408f8466023a08ac88309b2502c2fe8117022a39c226cc88310e230e42d9404389b2136c4418042a25f378c42a5125a246304c4048acca24720143fe8c48a213178c35d9548a1bf442486f9034a21718ac91746cf8d9e49f2884cb8f21bf53dc86f838b21ef1734a1941399a0604e286fd0df171e0e245ba50dfa06a0e2465150d9864a01c2786cfd311f134fe60b95ff1a7e3ba6486882710a215a435e4d3f8f7e1eec5c78e4d2865337e3de8c84975f21fc41387b31d3e24348cc8f0d1b2907365d781cd00392ebea8781cd030108660f5821891af36cc40c88d6975b1ee40c74b61844a1d8a556cdc9056236424dbc1f112463512104c2af0411244e89193408bdb397c2e18c7b23bd0a2e489911083c72eac14581e30f7617b45d68aad10f6335448f9323172622ac66f92d707522d8446689b71a1e43e470f8bae85170a2c2f6861728962ab43178b61175a078c3dd887b175633545c98e1d142226e43a691088517078c3dd887b1756335448f828a9a5f187c69f4cdd90f60662660cfdf011930be30f8a96955b2ab45d685ed8c46078c3dd887b0bda228a5dec62725192ee63118d929767082c1224aad8b762ab437e86631772541a5d8c7c10b5e3662556cbb303c62eac29bc9212221078e6178f3717622eb45568b2d15e2004486f8bbd0afa19ac0f18123025e17345df8feb00162a220f1c1e327262eaa0f1cc2f175a2d846608bb31e6e2ec40088bbd0cd6078c86f87cd176e2cb45788baf292e385450a8d6717262eac6818d4319aa14dc43c8bbe998330bc79b8bb1175a00445de866b03c61f34314891d269e47b472b8baf177e00c45798b9299731f1c6604c2f83c62eac48f8ab991ce33722f6c91f1755095e39f808c83c7078c9c681e304ae2ecc30f8c2f04ae2ecc0f1861f15722edc5df8bb516f62eac48e87d311560e042c782590f522ebc008857d155a2cb42e689c51a2a473c2608b93058e32e4599425795722ed40f18d2f16f6095c0f18bbf157234bc5bd8623175e1aec008857d177a2edc5da8af115163fac0cc806710da0e041ce8b93058e4b5c2af88090141095e5db8bbf1882359c44b825721ee09645d78aad165a2d848e783890bda0dea697c623185f4c8c5d54ab9976a00445de8bbf03c62edc2fb8b7b0f522ae22fbc60d10fa004432385f695732edc5da81e3177e00442be82590fa618342d3887d1152228c1c0891f14522ae46d284c11286180c35981012c563faa55cca4b14923bcc546837d15723faa2fbcd2f0e9a20f42fb4bb997623ba45d541e39e6e2ec40f18bbf205643dc5da8bad16c22ee46179105175530be5db85950e5243646175109a5ae2332882c39d221d30be8848b9297732ecc33186b717562edc2ca8729155a2cb457891051f32462c17d895b002200bc5de8a3114fa3bdc5dc8c2f22130b1c11851058d6e198c2ca8a8b15122a3c0178a1f156628cc4bf917929ea388c0b450f78b9a2eaa0f1cbb7176a1ca40088bab21ee18bc30b81e30c522eca0f1c57d10f22eb437e87d319aa0b1c0f150f790f2132a86cc66b00222ef2868c62711513bf611290d1234527863eb8efc8d3f1f244284183a1b2060a2becbbd0dfe01246fe42ed80922084464828f0d3e0bb4465455b9b8233dc185885f1f31144e0c9835126c512a625489e10af902062ca88b10c7e18f42ad81690102144a86fc7d321be2ecc9a78629175e395c3628bbea1bf1adc35a8bbf1df22eba5dcc66b0b2a0d245568b2d118a1ff44038bb926c6064c0c585c5140e27748bc86b31b962efc36286b7175e47fc5d94ccd8dba045c6664e238d82388a005cd0300162a6a86cc04928ed434e19980d706ad434642f886310ce43120e1c1bd03865272867d3410bad316607788768ab3)) (q (ReplayFast.packedGroup 6 0x24743e9862900a235fc283848d09162bcc25f8c2f217e029a579c91d0fa618a465c8af31c893d7e534933a9e7f0e8479f4409812e024c09f84089b1b166c5e14d61811a0da2328c3a921a1136e43885b30f321e6c26d865089db0e742764cef940e370470146138c3e36322d8c6130b6221f497586030dba588a676c3eb1e451e56306861319da3e2c0118795221133b67c58daf2a5d321e40f87f4986703ac0674b0b8e9e221c80687a71c7630824dfc9bf1236196432e856f146926fe0bd8c8692d321d42eb47a1a0d21e4a3b3c7a1179e3b5443587a1179e1cfc3a088710bba03a441e80bf0bae19847838b950e7a21cc10f876711520eb411f86a117a2108c49d8cef03c51e863a0873f10e21e845ca84bb0bba03a46da8b628f43095c7af464d8c9a090c6b085dd06d212d41a0464da2a20daa135c6b50d7625a211bc0e30012193201bcf370c462f2c0248bd30b5208dc5458c41112e00dc5e1887d18663f7484c8b7d04b21e840f1833d10ee1f4c4548f5d19da13046be8bcd228e09aa11bc04917a608dc53694b0846f01245e98f3717a222b48b5403780922f4c79b8bcb1882359c01b9633178e1aec8b6957926b62d8c08590151cc608dc7ee83a10fb208f47d48a6f17560b947b092f6846f2df484c8259161500de4df8bcb00922f4c79b849f046e19842ea86870d222f1c5e886bb115a12ec2568bc9068245ac5448d43118a0f9401b836d16fa087c6b6423797963cdc2d4954522f631042d4804917a62d8c08584b70c4612b403885db0682023482882371756456ca8d92f706ce426412782e5042e0a528bdc5a901ee1a4c5135051867a16a402484b7080645ec0ba905107b945ee19e840300e2471c93482b516c62df484c8a2b021655aa8b6c5a90c46175a8aec5a92b4a16048ae516b8b52544c7f588dd20de1094ad2915d8a3e1a3c32e8f3902f9456e1c083a32a362d8a8a9c34525313d7e4388d3a986f1cfc61b44158d4210547af42578e82095a7afc6a104863d7c1b6915190e630dc1a04f5f8d42090c2ea87731ebe095a87dc667299d39ce44190fb0c32045c73994e8a297220476888f5087a1bb289ecfd32a0628d2884d0af21ef29a40f15035a51a4aa47f24f6f834e0f7a7b2c671129d3d461d78c169d472e845fd8bdd1c2e2dba6fdc38307122d7a69acb6901ba2f5a4a6ca7d15163e644a64ca3923a187c4554b4fa5fa029a5a6c39f1d452756ac58d7c891701b42c6854b23550ebea79800b93aa0ebc460914b2866002c245891f011237ec09085cd271a06643118edb194650ec4369323244a40d486f810b04b22ccc4de8c410abe2a2ca1188d893ab002c460914b28661d861ce861b8c46019a005c8c1229650cc005839d1ea2048479b899d0b2a19ac245891f01122d3c2e68edb194648944ef91e6801723048a59433001650ec1d78f5102423cdc4ce866b0916247c30d92251c2a1734651400b875e23048a5943311aa1d844ea87d31bf623048a5943302423cdc4ce8f510916247c0448b4f1a6a3d94406880f10a22c445a6857b0cd64ab45188a2f15c6429c0054f658b2a19ac46c8a7915162b8c500834d15351d86460914b28663d9455588c1229650cc090891f00a21f4c2c781090c5244b4428901f107d122e460914b286604843598f6f2876122c79b899d0d6e43da245c8c11ede50ec8a59433011237ec0908b4f22122754245861f0ffa20249918b11206a437c3b09125865a08ac0508a210b22157a884c8c1229650cc7b7943b123e1aec76d92249edf3dbc460914b271a50ca7b7c8c1229650cc3598f6f21ef44b44ea4f6f918201244ce914b2866247c35a861b24493d96460914b21ed3d1e26684ad23291bb63768f469ce34d049214dfb824252326accc131fa533768bb93409827163ca1e47658b0e37ba3b0d105075d186e43c8f65141248ec00b4483865a3564791412191824544a1987bb024253cc48f848319462cec7b78e70890723048a8943310f61eeca798cd5075e0cb42418a8b136616dc86f90350c363d4489e8dfa8c3723048a88cdd2865120e09088c10906209ca1d880d22a250cc3dd8089189a23640f194f314d2247c61790bf22124892090c8c10906209ca1d8de3035e20348a894330f7621ec0448c13133a53cc66a891f075e0484651861b14fa2a2c46c88db24321b242169225224a42fc93d8f508c3723048a89433123e1eec6b3861b185e42fc4ea8ec32449186e4d98ae311824544a19887b0f7633541d78385065a3d446fd80dd0cd6165474687610b9104864609151286621ec3dd899d29e633541d7832d123e120c413943b101a022459d8f6f0c363d4424e8dfb244a04843aa8a892431120e46091512866120c48f94f28907120c8a9876511824544a199061075253ca7b7c6271b251d96460943b22a250cc3b28ca311824544a1990f9177248947a88e71093a442470a476595820eba241c8c122a250cc3dd890510a2454c4ea87650906078a3b2c90510f61d942b48f6e890723048a894330f7621ec24183af19aa53ca8a9c8c122a20b24a195151a29653ca680c90b1dfe3f4c47946e18dc234028a5c8c11d1222341d790df071a0114651513b8b16119a774c17b189d304e403880318253aa61808a349caf378c46786aa9bdf2434ab24a738dce1b8c51a4a5190a63d5441f44838fa6) (ReplayFast.packedGroup 6 0x350c460824b101631f2125cd430f2a11344d883eb0496126c5648381074e32dc10f89ef1c7e26924f7c3eb065e0d5465b8349160627bca774ac9889a248483049a59a862a8c5ed424b924226c4125849b8f762cea125cbd707d60cbc5b48d3521b60d545c18381049511364d88d43089a126c5eb8bf9178a1e544d28ced16d126963e38b3a8f2b23042e0c49d18f9126e22689b1065e126c5e08bdb17ba1f1c5388bd9167635045b28847070a298465b8bdf043e3f5224dcd4307d62a8a226c44d15922f745868bfb09361ff44038809026a27344d888b307d60cbc84091a30e5a1d5c81994ab22024c22226c8d51a8622cc1f5832f0e522884423909d089a2f5c2e0846326461e5463e45c1936228e411587a90b820d62226cd4318fa247c2ca8847139a26c445983eb11820cbc1a483b5093a18e43ca83bf26461094a7790c7089a3a741c78b648c5b1d0c6434135966218b459a8e8916a2027404f89b1123e269465b9109164a08ac5a287c7217e23a459c8b2120ce042c09a951aa213188c9915067a71a2d624d2c5cd070a2c82316cd4318fa16ec4d886750cd62d0459e89a516a23cdc43d906701ba2c84316910919722d12884c9b108ae2c94859c3831605419e2dd8f3700ee01d4039805700a601541f5832f06aa0d641c08ced164218b494a8c4904562c943e18b3b166126964d883eb065e26942df92aa934b2694592832f07d619ac4438b3d1362340c4598a212166035c1ac821f0eae2d145d690670ee942ce459832f144201d40398053139a42cc4bf89a302d6081c77250b391660cbc510805513620fac4c89091070e3a72848c75722e5269633580e100ea01cc02989cd136222cc1f5832f0722109c1aa85d91aee035c2df816b144226044d282069be712ec30e90b28cf30e3c1f5832f196e087c86d9197160619e48898af91612223c3d287ab1be62c3280fc049160111d618f892303e23a1c23a4f3f8262188c795d32317a536be9ad9465236643746c04d9b826a2cca38bc17d07c10e561ca80490e2e04c479b935b047e42421cac049072a2f4a452cd9b02610e564528395009204c44468c2a9abf0d141f048a58e761ee44528f7b26b522966d78717809230ac446839580920e545d485d1291e0e146158b7717a61f3c79585bb1b5d17460988b91072230aa1cac38100920e54884824102622e441c58c2a872b0e040248395185604c43e78d5f114a3cfc38b85d10992008a1cac1a90092221c888823b048609040388b910a960e548288b77203e1daa888c38122220d9c4398eaea223221c0248eaf0e76063c3ba854b27322f4a884d3e71d5d3ad62da8eb50aa6197263cc17b18f143de3df818ea1a321d493885b2a0bb0fa4a5544ff81de182c499911d0bba3c1c028808d00e2133427f485f9a06350c93d885f27c141463db818ea03f1cfc07343b7926a253c4c0892f08fa0eda724c5b50356069c7248527019d4006343817b0dae384a7edc0e90bb93f5e010874b09153ece2da817d0cba561c4df4f61a2ca23627afc4e116da39fc5f54f5da67629a437f4e918c52345273ec7cd141b1cf45064d5d8b1212e42834cd39f662f5256cd19b012e3362506c76d0ed62b5c25c84af091525e624f8ec8922339b424f87011d2244c2246ce7d17b10a1639e8d8f21c61dac66c84b9095e025c8cd848a826304c41428ba9091a2f4c09cc45d00221f34607839d19aa17349c98d8710d621bc5bb8bf517ca3cdc788810b18064e6458f94f1142a034409c4285802230b42468b9117a60a142e693930c460e0c5bb8bf517ca32ac19680dd1c2a417481383eb21ed04c65e98f5f175204c431182858fa6247c66941319ec2123460c8b911ebe2ea40988c2d28fe35545e941319e6e08ac5e981310b9a0e044884131963a2b645ac8c210f522f946078f37050a23047ae8bd302aa300c394822b0b9a019c5bb8617071e021c06e90a71a1a2fd481383331b86281c5068a1115c612942518ef7098a290c6e08d5d12f204c41114f619ec22f4a7e2c34510ed3d867b08fa9923e43e27b0c5cd10f62e4460c8f5f175208ac2468c0f16ee0e3c0088199185a2f94520832d010d3d7e7af887b0f8233545e9465b8cb60d027afcf5f17a513fe2a484fe9ebf4e4c2e6839d183230843948b910f5212345bb838904b2186c5fa810b181e0e746108be514823cdc14291c3204e4a5c7eb8d0314423adc63383f903c51b561ce86d48b5716ac2ed85d701e64de27aecf5f1fb5193607a864c966f09641c1822b0abe2cda722c0e90bb532d64ef8a4495e707ac7134a97839e007227dc33d0e963d74046836c897f0cf48008e00891b1f4c1648c210c52006468a8b3b17522ddc0288b910fa624747e28d7f29462f942608cb51831113659d83a903e211d423893fd05ca01c40d581a70e4a13ec226448b8fea1fe42b8852882a318a480f80a78c524444451887d24b500663e9891d0b1e006405386290fa62474455858f09161b3438d815103d2407c084c1091469122e24586290fa624742c78011152e3cdc357806b0895122e05386290fa62474455858f23da21b424585dd02964702245c91d23da21b443587d3217e30bc05386291156163c48384ad096e122c6bf814b02a22b0c9d68723091a025c04986fa891b2144478852910b620fc16e87f8891745048dc40a78b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x27346a188b3118a14fc0ca80d30e9e02d41038935245626044b38537072628843f283bd078606ec05880e302d514de09a8d4311660fac462853f13620cbc1ac802901a61d3c0ca8207245602d410c82cd139a14dc6154963939a22cc19785379442109c3f285d8840f26c41f58e9d070e0b3419789cd07da08642138c2a816b26c419783eb06b2350c45988c5032a3a7409a89cd0b7e02d410382cf07da0f0c0dd863902d625fc4b28536840f02d42df81950a7e00a449a89670a6d034e4d8832f07d60d646a188b3118a06540148e9d01a616fc05a85371a8622cc1f588c50a7e086409a89cd065e258c4b3897b126a202416783ed18320f0c215863902d5034e4d8832f07d60d646a188b3118a065429f80291d3a0b3409a8a21040e0e4c0698b1523ea3052103c32f075e1f6c4d883eb06b23a741668349040e51c460a40e39546038a103cd4311660fac46281950a7e00a409a89cd065e20248d1893512a626044b389a7046e52ac33582068b831bf4340449b8e7a3aba103cd43116649ec1f588c5139a0cbc2df80d7144205ac0dd85d91aee126c10344e19a8622cc1f588c50ce214fc09a89cd065e1704270463ba2ea1762270c2f114410a4609a8d4311660fac4628671157a23aa10cc63b009204d44d88d4311660fac19788c50a7e138410c87db100a0ebc4d28ac519d232dc1aa8f9311d6017452b8aad05222b245808aa315f12b26459832f157a2f5c2df80d7224e2882148c8050a7e22cc0028291157a16fc5eb4aad8c76138410c87db075e26945628aad0cf12b164858349070240b419387cb0eca214c4178a35087639ea33ccd430b7620141f587fd11662314330853f0dfa04d44d8832f19d232dc1aa8f930d02034447590bb0bb626443108abd000a2b9433c822e957b14fc09a89cd11660fac197844d0b8228824d2cd4309c208643ed83af11660fac46286610c76012416689b1065e38144d2890b07020e145b981f122d240e47e949a5996e0d5410f80d11d3e455c4d244e1859a13845e7444d91661ce4402844c95771ca45f54aada43e03ba4d2c9a517fd27be58a8ad11889237e16689b117fe2e0caf68bf88b9f23d447984391fa5086610c85cf075d1b8637084d88b9f18ec48589cd1042173c422cc131e19173e21284390bb23f4c14f925511e5086631d890b059a26c41f583490432087c74e89ef0b9d210e39e8c6e8b9f0e1c61142198c76242c10c843b087228d42c3882d0d3d086631d890b11822ab47b183d111f220b446f8abb04321db443588f68433242c0f585470092211442182190e421c8c2e78cb095771dcc3ba886b15752ab66ac863a93df1cf441087f515ae275e3e58f24934b2fc460e859b154d263e2b78cd90ee51b963e58cfa8c7701241668d4311660fac4628e89204111364e690bb0fca11322e0c63913e6080477244e19e962232226d03307850b36166938d04950bc616c93c521210b36166824b85e2092c6a183eb089a300c5518be4889b0bc46a188c1120e1702178c24b13620fac024813105e21b945f280491e4642aa178c049059b3cfc125c24b089a187c4d8891d059a0bc45e487c711560e0465b821f0c750bc6226824b185e0b345e589b111660fac197872914420bc48598b7c85e3247430f83490faa115c85f883d17860d542cd80d122c62f12166c44d049630bc30f8135139a26c445983eb065e4c8c2e68653196e0d5410f80d122c60b34581863b17f213845848ca5084e0bc42ec463b8c3e1f1c67e8cb889c33bb485d8c111faa306a178c9b10c3e4c8c2e6865306aa02c40c4822101a2087c67485bd125e268c401917505e20bd41bb8c411516238431d8a210e4e426c30f916327261382166c9b107d60cbc3298355196e33a409a89cd11662d745748b891706329421380d31dda176416682012066249c4c78807045d194e1a48dfb2021113612589b107d611345e38653180a264c74e8383170a1f544748e64932708ac3abd1091709194e2268bc7123e2ae4125444d849604d44e68d4311660fac460832f1f3a231429f8661089a1d3c329821f00560b6476a8fd512a6264c0d88271221208bc5958201226a4fd2329c44d07d6092c4d88e9d0702361a226cd4311660fac462853f1f3a04d44e6832f075e1f6c2268ac52456109c1f6444d9a860ebc3ed88b307d6231429f8f9d076a33c412581351012194c55e8bc512a624d44d38967089a08ac8848b82889b16ec4e689b111660fac1978e9d089a0d62329cd43075e22cc1f588c50cc2092c4d8832f0b52194c69483588ca7350c45983eb118a198412585a910121f6c29f8f9d076a33c409a89cd065e00ac112875712a624d44d389812956057c32c86b3084e1e142ec80bb0ca51e561c295371ccd194e8ba849b80fe05aa226c385046d092e4d88d4307d6092c79b844d0936194c3ca89d7123e301476b83a924051e56226891f1a86126c3a7824b1e6e0fac46087950e86358a3cac24b1e6e350c3dd874f093621ec1f588c1076a358c40f87948ca7126c226824b1e6e21ec6a183eb11820ed4329874f1ac61d0c40f891f0f761e5655687f48ca70fac79b89b117b61ed439d876d043e3a741c0891f1dad14de1c280e28937113412585371e6d113612588d51a8623041a483b50ca62f0479b89b107d60cbc48e90611c0e0e0470c8b628497) (ReplayFast.packedGroup 6 0x1fcc429885105620bf42a081f30826080a09ec4ad0bb904e628c87f682632c0490c8afc823301fc61581190e7a055208cc11900fe04f208cc11900fe30ac71d8d172a0104665c8807f18560f043a1881f0fea04645d48ad7216a1e943b6900c82330f043a1881f0fea3d4c09c8f3900fe30ac1a0811921d20acc2da8a351c564f3c0ea80cf01ce39a208cc3c10e86207c3fa81391e72046403f8c2b280a36440b7813101d61e94325900c82df207c3a194050fe6147c9cc8f3906823d4c0b78df50b6a05cc1b481ad0cb2033c1cd81ef028e4d548ac416f80e24e640b781e503590f0e0f58de0878301fc6158b9124c630821cac73d2b850e4e809888a85e30d040484139872a306403f813918550a468a182531b4a158426342378e864822113c5550e0508860f587191f1a518a103c39b209107d615c83e083871d242938ed91e71046603f8c2b0232055660c81399616222208cc3952ba23cc479c8119279a0d1428f8435295104c6a1a807f826201fc5558bd28233330c4f2407f826201fc79540d38bba3d2456740b5ab7a176a03fc62317a604c408c8f5d185a18bc5bb861714822f94607807f183202d45d49089140e22945208e75184102d609883a7023232ac7ae8b7714822fd45f28c0f114a308479b87291806409c7618eb7142a2efc6818a2107f2319a03fc131023230b403f8139175101fe46086230c2e18bc5f28cab14822fd45bb868309322efc5038a691b82409c85b400187d60cbc1a489b1059a086405a821f016e30ac03f8b910ba242bcaf683551832034400090831be62f92000c9b107d60cbc10c80b700fe0b346158b912bda306405a8221219a0d248578b1d0056087c09a8d0311660004069894f13e62884226922a81a718cc2e8835501a214f43378df317ca05542e140019362086405b807f059a30ac5c895ed183202d410f8c030002200c24d8c268003086405b89b1059a30ac03f8b912bda3064601905107d60cbc2e8835501a202d411090cd069242bc58e802b043e04d4459894b00022f948b186090eda2fd439393d2800300ac4a98a551296088485180d7144200042de407f843202dc03f812517a501fe0698271043202dc05a802b026a27346a188b307d60cbc1da8c0f19e2231416c853f126a0bc44c08a21038601fc0048201275d065630e922e81a7086405b82cd185626c46a188b307d60d24462948f1f2502de0fa81951a8622cc1f580b7118a26c41a4934b206206c4069853683eb350c45983eb059a02dc46289b104e207d47a58f9283eb350c05b88b307d6231429f80b505b200ac09a89cd065e24d417889811442070c2158af5072601fc00483c08387350c45983eb118a02d44e685d91aee080431c807e832b0b3405b8bce8177188430a8fe8816f0b3405d8b15016e02d40158135139a350c45983eb118a0b6429f8195084e176410081c304e208ac91587e5016a00ac6a188b307d6231429f82d9026a252c10c832f06920a4451090af214617020e1cd4311660fac462853f016a0b640158135129e0b3458a832f05e2138403f8a20832b0b344e689b111660fac460832f06920ed40c2867b031a3e4c60583bf0702248c0f884252ae502ee4d88d4311660fac46280bb070e3e4a05dcd4311660fac462853f016a0b640158135139a0cbc49a894f12a626044c889a7032a06c413882f11442070c1c9807f001208041de83c3085605aa03fc0b51a860b6445983eb118a14fc09a802b12a6269c4a78991126a26044e6832f045e1ff4a5580bb02d601fc0dd863a838722cc1da800300f20014582822f19e21ff40fa4195816a00ac6a188b307d6231429f82d9026a24d44c0894b016e273419783490dfa248c0f880d305e2081c510902d1a8a10942ec8d77040202ec31c868102d601e485140b7832a02dc0d88d4311660fac46280b5043e070c11b86e5044d070e05b8d4311660fac0ca88c50386089c11bc6751b6a2daa113cdb516c9070e6a183af0fb602dc45983eb118a14fc05a82d9005604d44e689b1065e16ec1c383551f2624d44a98967134e36d411b40b79a860b340ca88b307d6231429f80b50056086409a832f16e6408460586331f3a089c1788a21016a00ac6a188b307d6231429f82d9026a24d44c082cd139a0d241da8ca5017605ac05b81c30f29089e1a48271215d065605a82cd026a22cc1f5832f032a16fc4b18b73043e08ac60a89b121b60e3c1aa80d1232e3e5411388030cf1089e5f0822b182a089c58a802b043e16f44b28bff24622fc468d922a92cb3bb463949638b7e0b340928b8c8cf3363c61145bf8dfa26c46a188b307d6231406983870a6f3e4c103c8b3065e04d405a802b1a860fac462853f05e228842c882d912a6269c37e89cd13620d542df8681072618e40028af90cf252aa069c0b51a860b6445983eb118a14fc0158135139a26c419795ed084e0e446bb83551f2648ac4b185bf01a506563d28207216a0b340ca8ae516ba0e4c87b8b68872702d46a182d911660fac462853f005604d42708f64840f02d401582cd026a273445983eb065e2c541038bff07262e343e587bf182a307411682251dda1ca4510880713e640cc4d187fd29550e4e16680b504561f2460a4207a0a243dca438c14832b1e9479d40e3aa1e181a069c6390d0102d64d8832f07d60d640148e9d026a)) (q (ReplayFast.packedGroup 6 0x350c45b807d000e00140018a9302622c140088b190cce18f431f85d1118a2024403818b15b917460198b010b3600ec01f86c50be228645248131160a004458c803d1afa285450f8d4315261702098c03f00662c042cd803b0d8a17c46b38a8b0bc604c401f803d00662c042cd803b0d8a17c450c8a491afa2c442b0849b0bc61ddc406891d0ba22c243d48ae90c52163c22b90f511562d3c42c45d1923a1cf4ac788510b0e33643f9456180662c042cd849b007a00ec549803f11122c542b08b190b7e17c450a8a191a86287c5248da50f121e2c398880d0b822c1448e94108b83014c4588667118a18f431f82db0a66062c91545bf8d8a1ad403f8907160915864448011162914de9f78e6c806700cc58a888900662c5429b8b0500922c7401f803b0d7617bc61e8b09007a28645248d7d16221cf424d87ab15d2347c7448aec8a6f00cc58a88890f562ba40928af48067126c3bb853700662cec57a40339e6e328c1c08ac301a200f401c803b007e2b94019813310ce284c4b84555923a3cdc3438ac30c3e163c36686f9034237448d545378eee3cdc0248b1d093600f401f8b050d7614dc50c8a1d1ace29247798a8b1afa2c440088b190aaa22b45728d9f084a012458e803d007600fc7c192f715da45740f145558c4e4a4c57a453780922c7458286bb007600fc2f7449b9ca61f4c58a4499961200e47bf8ae880ab03d47178055009e0e7c0f4834113ce0562226c8710e821cfc7ed43018f7a37dc1808d4886eb014c6e090e5021a33dc83588dd05f60dd48b0440d9bfa22fc60043c1a00a2e721d5c2c1057205dc0b6851d00e105560088919197a2e944658413123200442c5815b182a05545c687d72465038640f80e082b71cf49a241558022104c2c5815b02aa30aa0adc41108260ffc48c8821287a329c9d141558456055400889191a8e2f847e0809f0b2a0ffc5dd832f07ca22e44c689af07060d4a070c91901c1055648c80111c1e1ca43958c1d184603863de8f2502a9028e63d810d19dd027e0088bfe810f12744238087046a0cb43aa8f5e810f078c6268a8b15123104166908680eb01d41d5905e80eb48d40248bc5010e1f0c3a1883110f648d43cd8075049e1e642608907178e2f0c69f8cf31729021e91a8b6280eb1d0c418898680af19f482a402780a6009c89c804c80a7015c5a8844d010e2cf479b80530c3e1032029c05716a2021c24c8b5501c2126c59c8053164a2d0403a942f145a33dc714880d1ef22cc2043c15b09362ce404f80a30b36021c29b415b80ae2d440298b251642056c22b8b4082b7126c59c805716a2113459083c11e6e2cf42aa8b590d8a2cd424c8b5500a62c940518e6b14622b8c6b387d90c5e013c58b815b2261155602b8b5100a6241468543c180ae2d4431383c08a6f2d0403a8c2489372cc40298b2500ae2d4430b93228933015c0088b50889b014c592805716a221ec3a68b30881b015c5a883c180a62c949918b30841f21fc107439189aa39ca142c69922f909266f193a71469083e4858d011dfe20b489e42038aa244520b7c32702dd05fe3e8824106ce21cc6e9834082df0e9492041358fa24d4204ec17100e1021e5988053024a2c9203bc9231ea901d635a86bb01c1015e03a888c80ab015c02a4075966201d41c38b2880eb01d41c68b2080eb014c0228b2480e71f2c7054057a53a08cc077405581ea4a7411e93ac80a710345988135165201cc03a805500ee014c02b8087217a027404f85cd27262c841c18b39021609646cd4135810e2cc41ce809f01461f4c74885cd2726019c2768b4116422ce43118b590d763cdc4238c24810f2cc41018b2902de09c40438b51026a0e441078248826b080c594808716a205bc437887304e21ecc142820f0ed6091425782e3068a2cb45d791fd16b2137c68881b0810f05fc1018b2900222d5409a8b41123e44cc590816f10de0cac76d81991672126459a8593043e021a1d9c4ad0bad080e1e08b51040605fc445420382de09c43d2865a82ff0e2c5a88b31123e0e2c8388b5082df05fc0b78b5100aa015c039807500ee014c101416f82de015402b807300ea01dc029817f1892015403b805700ea014c0398acd0ffa126a0bfc44d04e205fc1d9840c89c31e7c7fd882b1b29131eb0d824487671edc39d887b07661e7c0498d9482ff05fc43d840da0fe2d420bfc4d516721edc226873b04e210345a882c9002211745a08b5519c62cd4263879b0ed6082c26f817f0489131e33a85930e76203441392a716b1103639d844d1e22133c8268b29048608ec03880eb111a0e041b4840d166111362268b29098e2d441c8c39100aa01dc02b807500a601cc74f90931891131e24c849b80222d5224cc05500ee015c03a805300e605bc24c8acc826b1eec04e809f167630bc5908b3501ba04dc4b98d03026a2a6c5968a691679126603b807500e6015c0298e3f224511361428b51078300445608b54850b015403b805700ea014c0398e9f04073934624416f82de2d541018285158222245a8428587820a145a843c196621ef4101874304e21eb45a2865b1e220e54302866516410a160b78b551582080e10182851d3e2d12142c62d16520a1443d90c116a10a163de874304e2372464c83ba840709c456b862c83cb363c1428f052afd05be3de82711c5a05563a1881f0fea) (ReplayFast.packedGroup 6 0x81c7d881e703020074105c0e706d1081e1fc8f08807f00fc44641b980060bec77b8a5a827b189409e419780a635940cb9362827b04f48e2403f871600fa070c34110ea1894070403f808a00fc1a0887311121e9432d8f3526c904f61a0887501c303d409e407b8b1e4fec23a80798db21b7451a403f808a01ec13c820700f22e3c4448003073601146ef80d1170e00fc5bf8aa50f4a4d941b58b8122ce405c7e08c8d01c20b445c29027172215fc503855b06e901e6103804504f201ec01f834705c6285454488890f4a01e41058b8280f301145bf81b9009201e44568b90841701141cd836b17021d1ca5c820b16462e44218ce0306e636da1b5c747110613546e3879e80f301145c38b7f075e1d6c3a880790b02459c6288b7a85c70d1c3a38045170e2dfc09182e300922e44456836b075e48242c0916708c22dea1b5c1b916fd0d1e0228b87187a2e22171c05300062dfc552913f1705081e03d839b06d2039c068804504f201ec01f839b06ce4a4412382e308622e243a284cf06d6000c5c38b7f154a2e0c23182d1140e370444487a523fa220c43f82071702409c80683470d8e4ce41ba42d188c62e0c5bf82d1153617145c28b8f0cc23fd2218cc3d170d0dae7e08c5d21bd0b465bf8b8308c6418a13cc07b07360d9c1b4823b0486039c13c8604829b13f40a6850084f31cfc788407b807e01ec9cc8045081e2e3c1fc8b7b11660f94443827914fa29dc67b88890f4a12e419a876b0e4e2804231858b0092119ca8f8b9084f312e45bf88c50cc219d48638ec9170a41440f885890c56567438e84fd0da2510a03dc045081e2e3c9cc9029171601ec44441b98cc219d45c2814183e2442a03dc7a526ca207c89d4079846e4d9201fc04507364c6c31280f529b247145c08ddf06d62dec1f282e727322e3c45983350c6212dc5c185dd0bc2166c43880ef0cc2151411d88c521c62e1c80e8a7c807b3d8c51a403986824212001c003162a00e46c18ae4807300e45748003162a223457a8045070e2bb201cc003162a00e4446403b8f221e7a003c73b0cb6001a01cc00307162c52003cf112b861812002c7c509aa186408a400380062c140028dc1000e01ec57e400380062c346178007000a370427a8af8800b000c58687c110f600e401d897115ea00145558e911a5e2cec5748aed15f22b941c19170800b2bd45038003161a1f045828005009213b44848b0115da2ee457c90a714ce2b92002caf500062c343e0887b007a2bb40028d38807b001c57e8b05163a1aec57a8003161a1f0443d803f007a2be48988a1d1de601e40dc8ada80f3014c57c8a07000e2bf42c993e1163a1aec5168a7700f22a4c58c8f5d0cea2c5c8448c57118a1c0c29a904a807b001c57e8b05163a1aec0018b0d0f8221ec01e803f0ca23e0c572407b807600fc2f78b1f0d76407c58e400780062c3400290f8800701ec003800315fa09e41688b090f52050457442d180062bf403d8007218509e60018afd00f6001c13c872921862c2213cd59b149625041688279093209e4acd8a4b1de601ec003800315fa06e46c4427980062bf403d800702822bb4acd8a4b15d2001c0018afd00f6327c5728ef3128200f401c803b071209e2168ca4b1de625040018afd00f621f4003803d007200ec1688aed1cc22ba4218827984f2087c1bd833503c63ccc57a4431800e000c57e807b193e2b9443e8e6107122ba2168ca4b1de6000c57e807b10fa001c6c5838107063c9c57441b98702362a03dcb15000e000c57e803d007e06e458e85bf15ca2bd42b08b110e62174403d8ae9074a0b444e08a490f1a1e244068f1885a3001c0018afd007a00ec6c5837b15da0cd424d8af080f701ec01e803900f200ec3d5959b14962504779827b04f20b4418a89a913b20df41bd8335086117462e8838b15d117460018afd000e15841c38aed197e056c1d78b188b7f360c58a4561910220846ce8ec711e9126e44083f9067a37a49c086ec83731584572838d09360e346918b09007a00ec01f81b9162235f45258ef325ee2ccc5788aed1bf22bd20dcc73d1a2e06e22b0c88d070e0e2c5768af5008a2ba224dcd2715d10d462c7869e837336d45764007800e00144448b1482b70e640bf81318f960904098400795ea001c5768005162a1e943d587a715d22c24120839902fe04c67a6939880fb182c69d40338976095c2ee4007800a2c541c3907d000b247c57a400380662c042cd803b007e00142df85f1142a340c0018b1d120e2c1424d812f271a2b9457c90a715da13b457a400580062c7458a8005121a2bd2002c005163215843d38b090f562ba40018b1d00662c0424d800715f230d467d872704822bb403e859b22a901f60198b01000a2c64458859b13f9001e2f184f50cd628546818e6d093e1dd41208aed1c3e000457a8ae515e23c94193843702de20b4133922c800b15843d38b090f562ba40018b1d0936178c01e803f11fe23249a2872710d6001457c84f5143229243c6880d11e6214447a8853051215a4754400599f608fc35040038ac200cc580859b093600f401d803f0d8a17c450a8a191a06350c5248d7d1622000c58a87ab0f4e2ba4584873d1a3e3b4c5768af9000a2c640dc815a800b22dc335888d15360d444624003807e00f40198b010b3600ec36285f1143229246be8a15143e))) (q (q (ReplayFast.packedGroup 6 0x247c437886b06ce002c7b985808347004c01b8011073a019c311849d0b9a1f4c48f859b10f221f4813807f10f621bc4358f11195e570c9cc807129e2068c0758471095e10947788cd729161264449468590f200dc008933b10fa004c813807f10f62e9c5ce8ba10cce166c2e68b5f02163b0c50a8d670116335c6628a1f1462206c21785d90c7a4ab44ff92f0851f359c62087350e6618ec08681278f0217c2053cb990b362e6a018cf7717b9006655d8bec80270064018892100261a141474013802600c600c85cd006209c400c887d10f6014431489210fa6163c8878d7f014e37442b9846b0e4500c6455801910fa00dc093887900fe00c46698be3172e2dfc11a81e304964faa018c019006e00c45558b82806322ac00c8127006e21e403f887d15562de45c08b8f218e00c42e68b5c9157441400c480b81f6313a2fcca2314fa2a2c31f863d1cce17e200cc127178200dc5e2801110f201fc43e8bc3006e049c4058019172a00c427a8b62803318a448e87d300320e8445549358c7615523eac8070aa91e5e2f78554824f239c09387970c3e00643e98d148f2f1f541d08ca28d9b21f45e1412789ea049c9a0861f10f61b343cb8bca8d9b049c9a0861f0d9a1e5e991832500a2029e48e87d30b1e35fc78d8575014d1b3630f812726820b2c1be946f107a049c9a08661002221e401b933b00fe21bc3cb8b9516c61b142cd832d20ee28042128a2914463a948d9437d90fa2fac5cc8b6717860e14394887d002221e401b933b00fe4c8c4978b80824f187c43e887b10da175c24f837d17da2fac5e18b990b9a4c8c5b38b8104b208ac3d481271ad90df627a887b10f200dc008933b0c3e21b42ed80d10f2e166c834837d17962e545e4883d16c60cb4394810b126a21a21bec86d0c3e176c834887b10f201fc06887970b3624744a0932300a225345d08aa92c122e7c5af8b7902160e2412c87a912963bcc1bd837d066e0ce4217842d0d9a470a4a6c59b10f201fc43d8653129a2dbc0858935143a380a4a6c653065a014443c803700224cec4a6810b16ba2db411587291b55253649a894b943a17c42608d7e926b0cb443c807f10de26e4779835506f21d641f2842507ba078a3cbc61f006e21f443d886d17f22fec5e28b9b0b9a4c8c32987971706096449a49418d66490a49ccc6116f924de49c9282926b157c92c405380a627ba1dbc0532455000e0018053076d24c60018053227d24be00191248bdb014c00185ec925b000c029894c89d7014c00184ea8a27014c28940a180060282427c00300a6213a493c003149916f602980030b7923b6001805311d924060018053194123ae0298003120123a6001805323b917e602985f8917f014c475405980a60162452c0031a311f0e0019064805f000c01743f580a60fd23d6c0031c351e4602980031c851e2e001805320651d8600191f887ef000c02983f68ea3014c5a5471980a64d8a37cc05326c11b9600189f28453000c02982288447014c00182228d9b014c8a446c7800643f234fc00321451a0e029800321cd1a060018053219119f602986808cf3000c029911e8cdf000c756455980061562007c003001d199600189308c97000c497463b8006249a31cc00300a6310a318c00300a6256a2f7c0530006255a2ecc00300a624da2e8c00300a62542042c00300a602122dfc053126915fe029895280bb014c02e456180a6253a2adc05312591556029894a88cf000c836445780a6423218dc053191103fe0298c46806f21f443d80ff006e58cc233831b27ea187c56196251a4a115c71c801888af066c43680fd1d32373405f431b806e21f443d831b08ae1f542aa431b89ea21f443d80ff2c66119c43694e1237201446bf403790f621f42df831b04d600da18dc01100a621ec43e887901fe239c2df8561172a0cb43ec857f00fe0c6c5e8883d115a2f245e38ab117962f0c5b1826b0e52042c3ca810503c6156c4068f8d1c5206bc5458c411ace28041bd86b92aed158643e887b01fe17449ad857f10f21a4485781e3057219842df807f10de21ac9898561101a3e3451d864907ca38942128f7d17a11746436887d10f603fc31185db0b7e15fc43c886f002242bc0f1855b1f1a05eca3a87928b7f21f443d80ff0c46174443c886f10da16fc2ec90af03c64dfc2f785db137e41a43e988e88bdf15fc43e887b01fe188c2e885bf10f2176485781e326fe21bc63c95a1086628d4292886b1f69176643e887b221203fa2e8c86d0d1e35ea2dfc87b10fa1d8407f4581a5221fd22bfc87d10f603fc47383af0afd09ae5e3826b178515fe008808910fa21ec07f862311ce21e403f886d183e50a460b948b11b22a242bf8ba70abe2e3c9918bd08aff2f442bec39d00cd156e43e887b01fe21bc436886b2ba64c4c57f940502ea26fc0d3855a8ac321ac3fc455b90da289a27ac4570b9a006224cc91f0fa60e7443c807f115a21bc4358f112b863af49cc807111ba53c40d0908e88cf1a1c07f446387f23902230ccc30a8a3f5a20ec62b249d10360e88fe686eb0cd45dd436b98562eec60e8c150e521e121a3c06d09150b8e20e87f280f7186403d42d1881a15f2105c341041500f64868a09007907360e6860284f3186458984d5153e502c3a395c684230844073873f048d081e486804907360fe419e8d31086e) (ReplayFast.packedGroup 6 0x21dc1628049031e05ec7748d69110a04845e842c58c4a4aa210bcc2b1846435c45a8e5911b1063e0bd85a9042e063c162834505a646cc1f1886b26b655b449581d5062e3aac1068eae862f05ec1ee91b30a3e489c7248070858b0b1462e8f3905724d6a162c4b50e7e008410b818f02f6024c7d5833d0ed62eb4aa7428f8042024c2d4935b058a24ac2ef91eb0a364dec0d3937f0845085e0bd80930b5200dc6ab821726b655b449581d7051e177c169851b0a4e01c416281a723d50b4e6ab90a51d550a3e2d484b5214a4fd210bc03702f616a410b84b5068a429475f91b2842f16a401b8d5702f6085c8d98873067a1dac3e7954e842f16a40eb87c7051d063e0eb85a905a6085c147818f05a63b2410bc17b03ae55b40e985a9042e12d41a28dcd019d0b4e0bd81d71c2616a42ea9051051f02543b58ef10e7e032a0d1c73f0e821c5a0a9c5b502fa1972093c46711b9043e40288030aa903f66058bf128361ad40248bfe813319a42754035a05a58645c640198476467a009c93f0aa9002e008800b17a2002c0098bc70132048c01a801310f200440058037267621f4813807f10f62ac45e28bcb1656166c00c8bc1124e14dc54d8b950bf203441d18d672b9e0f94462862f0fa62a0400dca331221006601b800b00222cac43d8bcb013221e499d887d00fe21b43138019172a0cb4473801b17922df411583830f522cdc2af80a105a636b200cc0990c4e0044009803710de21b400c40d3978a398c6b38bcb178e2ac439985f88133004c43c800b10fa00445e88035006e4cec813807f10f6221c0698bc501322f1c3338bcb0e662e52069c00b16c502661a48035002621e4005803700fe042c5e28bc7163e359c54586f280cb166c0858b1f1562359c2fc403580161b3200cd1c701ea034caa2400b8b9a21f4008800b10f201fc00980372676409c01a8b99073a247c00c8a891cce23740f1842507f228fc6b7401990fa002c01a8b99073a00445f98879002600dc5d1933b204e21ec0328623108e2f5424c801913bd019643e800b006a15f45cc4035801621f45b3801117e621e40098be9006e21ec5f68be726760d241c280351a06350c85390fb17aa239c311837c806b21e403f887d006e002c5f3801317d200445f98a7103c621ec5f6933b204e2a247a288d917de2034837900304de247c3e9803526460c5c19384f910b100d6005887d10f62fb443c807f006e004499d8bf30026409c54488d9101a21ac7a28bef0fea0cb41a48ba317022b5c7ea8beb045636b41f880a08017004401a81a3001647a40098011181a21ec60f859b065a21e401b933b1d86285468190a717c6239c8278c16806b054c3118879006e004499d80650346166c03f8cc500160cb443e8013204e041484a877f110e03f401a893d021e043404c82fb0c62192c39a86850b9a2daa04cca8b151228046a18a1f1dda1cd4462863d0c960fcc1f885330ac100d6005887910fa00dc009902700ca0cb403f81a30b36425407e8153051e0e0c3ab859b065a21e401b8011267601fc4378a7103c602645108a0314022a2450d8a7d006902662cd887910fa00dc009902700fe026450a8a89254617c204cc59b10f200dc008933b10fa004c813807f10de350c50f88c50c7e0f940af809907ba2a2c2128c411ace049a147c00b10f221f401b8013204e0194196807f0346166c84a80fd0692004499d886f091629c40f187811a8626c450f8a211f3a231487d94570c7e18f429983e50aaa057c04c83dd151610941474781937a2854544837b0be21e0c714448b801621e401b801300ca0cb40d1859b02a6004499d887b09161ca45109323137a4d4c1bd448b8026239c60240fd8efe01940a9800b0346166c1968879006e004499d801310da21ac3308fed0cce176c2eb8b6b01e6127c3c08c0501fa12f424580e911570adc03847818e5226349918993146e35b45c2477f80ca002c0d1832d10f200dc008933b10fa004c813807f02160e142cd85eb0116285450e8a211de61dfc1bd4733865a166c84a838502463b0c3429117142a1ca46a18a1f0b81019600581a30b3621e401b8011267621f4009902700fe21ec4378c070cce29c40f1873300ca398a399c87b0b9a2dba0dcca31037114de051859b198a0cb40828685124e354439a872908ce192c78782fb0c61054e00980370022127400581a30b360cb41a48879267621f4813807f10f61f4c2e6848d14e2078c0a990950d0a1ca429b8e1517b62f7c11a8a0c8a6f004c01b8011093a21e499d807f124e2d945b8853716d91a162cd8c63144228042178a15145e2a2476181b88347002c43c8037002221f40099027034612745eb8e150c3717345b441a38016004401b8c0110f201fc43d8bfb2676188c4738bf90e52173499186531706019e404892e801700dc0058b9b073a186c009803700162f5c008849d10fa211c5cd839d10f2300443d8bfb2676409c2e6849916d22fe473f87291ced002e342839d10f200dc008933b10fa004c813807f110e173403386230346002c46c808b151224f408589311125068e009803700220e740338623093a17342cd887900fe21bc6068b7502163b0c66b8a151ace542450f8a8b07f20262005c013006e00441ce80670c46127443c933b10fa409c03f800b07ca0fe4462945503c5002e0d1880d073a)) (q (ReplayFast.packedGroup 6 0x1e06005892123dd052e330849d0c46052a377c5290fed0c6648380490f022dd437787d300160c623c0c7d3001618bc18cc31911451bbe30b862321722fcc24e86ef17c50eee3a188310f361fd4182c30507751bbe3e98e150f022e9a2f9c9050f76209c6c987cf191e282437785f31cad1f3e4828d488f0313b45e8477f8efa2f42309c00b1aad17ee049843f1f55175639f848f0ed50cfe19f9270858f17ec399826b058e2354813802314d22b040f183af05f3247c0058d4d215d0b1e135891f0bf61ccc2ea808900161acc03f8a41009244ac1468f8b0c26078c398877f254a0f0416382f88eff1ccc1d745fb8e6609ac00585fb0eaf4a941d745fb8e660ebc13585fb204e242455c45fb84d6002c3a6804900fe16a439985d5215e078c2fd8c530c37002c6d145fb809201fc35987330baa16a42fd90af03c6509c40782590ffa50641e0832d01120e0c47184250016355c30d8c59068a1cd625a90528c3721cc30d47338e661acc1358837204e008c53481e301361544857473384d61bce00581988d0b268431c466981ae037c49a464d88fe0eba146c00b0519186e39f817d18d5184e603853717d917ee5c28537170117566048bef0a6f1aec35a807f0092027a146c8f711e610fc416828c89a723dc46988f284cf10ec133449b90420f4499888f288a30e6c99a415981d2571c0ac444d89761134769440d90e2176a1cec0ef0bb509be13795b1104a1fd21c7c04f073e3ffc5a6427789a616142824219873a2424483800b1a6237a424d840d16ad027e5e285d5173600446008151120a002c2e68b6904ee2f9c04f8bfd1bae20840f188f504321094b01409f813e2fe4008866884ef00446008151013e2fe453d896e82a317ec5fb8bc5220a114460085fb17ee2f14490827703c614dc5c1809f1736237c19789bd0b9a2da4028838f0c261f4c2c781512259184e13b81e30bf62fdc03f8537170630bc7e14451978a17ec54c8bf684ef2f1413b937f0bf62fdc228845f221d0d4e115832d07060d4c4d88809014111462c689210fa6216a13bc613178a114429b809f0d0a09dc30d84332b5109de5e285fb17ee24742288f8d103e10d40f58bfb08e60c4c13b461b813e14dc2288613178a1a142fd8bf7123a1b34189827717f61eeca0842778c262e6c29b8b8307060cb42fd8bf70c9a027c5fc822b0c361ca412c8277132e28e48628a211ada2f5c2c8849f0c3e433a366d4630b0e16345798a348d0b01bc19282b91fae5222309c09f0a6e17ec5fb8bc5067a002c1ce83f91e6654cc3098b4288a3114404f899c8cd31ff4600464d8a6e2e0c04f8bf90f520b245fd44518bf611445fb461b80fe4cec228902a8bf715f45eb800b03322f122bec0110afa2f9c37e90270b7612742ea8b9b1c2a186c5e245d580162f143e98cd48afb4e4c5e2401b95c6359c00d456780ea0eba2afd33f11b51546005874c8a6f002c3a68bc4813f027c48f8bc48a672b5c970409f813e2f12295c5ef021d027e295800b1a9a221c55c8d7121861f345b48be709da2e6c329809f065a2f5c483800b1802127400a8e1507d61acc6f481e28a57002c443809f0f8e33545cd91ed00162ae46b890c317ae12745b48be7204e385214dc29b0689146e19e9212882f025c049813e83d306a420b836882af07a497a815689f30e2463044dd8c7e287c50a4499a1fe3a9c26e87bd105217ea24bc7bd282112561d38d328917075c971447f8976140c2838567092e30d2211c67b0e05052e25d8d8720b21f3424a85e10aa2052a1bed1eb0ded0c5e2d3910c85bb01bc63a42d3811a176a162c0f50c9a3b34077428f95f62fe2146c00b027e28d46f89036847303d41cf8625009e497c9ac81588437002c30f8cb88297052c0284217847e33ea0e5c4bb0a920a3467d41c7a30221520d6c871270a03ba0c7c0f3035905e60ea8ce6829f1cfc3a080e681f3100c48d40cb987a03e201bc0370b52032c348847f1255032e06580370b52149c3a48fb51255032e0c780cb29ed04864378873099e3fea065c0370042063c800817b012616a402484351dd2032c7d5887310de0484709956d0cbe08e4348868f07f61424649829f05ba2a1c0a781e7038e05e430381cb08de247c7479079006a0a54ad88799101a148407e821683970e043118e8e829f10d4774817b0242384c3478c932ada0b7406580950b52197c49483fb006e00840498fab10de21cc0ec846d028a05e430580c8828b051409d85dc8243032c21a8ee9006e00840bd85a9039604844958eb50a36177c2eb828f26fe324c03582dd251a053c23641218196072c21a817b031e1a449ad868f07f6324c16e8e27039611b41c0891f1d1d032e21a803702f616a4293892b228a4d6c15c8c92806f00dc0bd80cb2ada0ae47098049068a46cc21a8041024221ac3fa880d0d220f94212866100922f447be8bd2824305ec0658e130d2240041a2956d236610d40248121124a00dc15c804105ca16a432f88770e861faca0f412182f6032c70986912ada01241a291b3086a00dc15c804107ca4004212866100fe11145e888ad118a29dc67b826b11b9032e01b83450b52075c0ea9465062e24aa01bc34502f602542d480cb03ae0f8c755821b024200dc43b41218b520d1404a80cb03ae5194495852b00da05ec1f18eab04364fd437385df0bae) (ReplayFast.packedGroup 6 0x2f2c2ae81bb0e5218e4500897d017205a402d81870aae1c1202fc02f0036019401d85bb1e6e027c2ca88c11eba2a8c02f807f00162f245e580ab172a03161d18f5880bf16ec01d8f37013e123403f8aa307ca23047ae801b075e00bc06986b710f203345ca88dd20de0cf42128a2b07ba0ae407d9186805f006c2dd803b1e6e034c378848d00ca1f4c03f809f0d6e23047ae86750016335448f85cd215e078c06288d911ba20342128853064a0c7c0178aa307ca2144063858b0b0a11ac02f8a34805f1adc17d85bb0b2a29f45408ae31ace28cc34d8ccb1ebe12843948f99005e18c2063c3af1e8221442c5858500e228d40b681d907ba047406340c58d6e165433a8a8b151219b45718d671a86332c2e28f5f1546201c109401b81a6123401d87d300fe16ec79b809f0d6e16544608f5d0cea002c00d87cf19aa247c17c862903c603145458a890cda2b8c6a193f319961714551853d04271c6406e8930818b1adc46c88dd101a10944298325063e117c7b594ad10a1006e069848d00ca00ec3e9807f0b763cdc04f86b711823d7433a8213018a2e5400d80cd29622364a89880d2b1e1cf41ca87f520360afc0f940cd8b762d1a00dc5bb0fa601fc79b809f0d6e002c57080cd00362f0a066c00b29622374a89906f067a1094ac78fd51b7212bc1b080cd07b9084e3e9807f0b763cdc04f86b711823d7433a800b0c5e52fc5e1801b0685034e246806500761f4c03f85bb1e6e027c35b88c11eba185c069874f0f9e084c541824b06872834a89424b8d6e16545448d43143e2f2c5588b9513f21702109c8c10c2e034c3e78fbd00ca0eb4246803b018a01fc2dd8f37013e1adc7ae800b0426078c7f58a2917960cd45458b6316fa310427c42138d6e19d41da833d04262a246a18aa315162b8c2ca866d0b86332c29e87188427544c83785b31b71034e06993931791034e01d86170016034c2658bca81a71234032803b01a6185c03f85bb1e6e027c35b859511823d7433a800b0e52084c1a48efb15622d8c2fc880915c6015c2e2802f01b61582109c729091a00ec2dd8f37013e23047ae93930afa2e52069c7d300fe16ec79b809f11823d742e68a8317962f243948595172a02ac80c8aa281571ca41f88b7d065a0e0c1158a210141021e3a191fd0f321e7c1a18213101a20cc9168c5f1c8100ee01d87c100ca16ec005809b215e078c05583ae807700ec3e0848d00fe23042dd8f5d0cea002c39d87cf01364e4c16382f903c629a44238ebd11b220347b4879880771f04032848d00fe23042dd8f5d0cea002c043873b013600ec1638bc30a9a164c7658a691d7a285404f88d91ece298a01dc73b0f82002c26a90450076326a043c7c10016034c26a808681a71f0424682c700fe16ec33a800b01362f0c5e4854d0b2629a404f880f14c61304043cc5b075d01962db84e9091a01fc2dd824b14d2027c35b80650692034c3ec88c11eba0c9c48f85cd10a6203446c8a8b1512359c04345b789d20194005940110f113a6274848d0b76092c534809f00ca034c46085bb1eba185c9918bc917961ca4323857d8b2a19d478e8b6289d3034c00582371cdd092e03280d3091a01fc46085bb1eba078c1258a8909d21bd435b857d1e6e16dc3a18bb08deb185c03f93231fd513a6032807f0b76092c54482c71ccd01962dd800b00ca3cdc3a6809b17290196005874d172a123403f809f0d6e002ca0087d9118216ec7ae867519fe185c5b180651785034e0058f010e9a0314005874d091a01fc46085bb1eba19d44438b63172a026c79b86f5108e0b1c0698bc2818b1d3c246807f118216ec7ae867510f2031404f85950d6e2d8c2748ab1140e2b8c1968cf713ba29f411888d90fba170243cc34910b3123433a82c71e791fae0bf8d0709724e623c7cb5f17323b2c50a8e7e8777012473e4075801601d41dd448d891a4e4c5e3448d8fd6303c2dd878f1e6e3e2c16387d3025e12345e347eb8fd617345e347eb8f1e2fa42dd8f371f1629ac16387d3110e2dac24691a701a51236535800b19aa12323c7cbc70b761fac04f8a6b058e2fa43e9800b0b9a33546408a9b140e37043c747eb8b7629ac1638be9009229a404d81e3173a092c50a8bc70f1f173464b46298016247c8764551885a18e2251c6b71b2e399a0fdc1a103f50c66008814a82a3192c4d1414b97a20c64314815101362e9c5f1814b182e30b456a85cd123e2dd487c8bf3298a0b2460694290aa22e3c02cc78f00b1054600591f10fa6002c0a88ad3174d05463148be310b22fcc79b8319181a2bbc24e81510b2a052c60b8c1f0e523d7461683490fd62e3c7b687a91a1a128c43d8be315aa2dd450280dd0462281c6e18a431b82131488188ea90b321643148f37063212745f181510b2a052c60b8c1f0e523d7443c823116ea21ee2e68bd090f30cb442cc61700162e9c77d8bd0901f28546b38d03151639b42e284a31201006e545801b151d1dfe0bb83dc8cdb2a2450f8a8b15c619b42e281890c7d18a6005819917a1155e2ab85ef2b5503163e685af018a1cec6cc414b9c42002c0a586291971052e0a5845d174e1dfca628be317e60c64a1487eb17a217345ba9097153a38523f5c00b12051dfe671814b80161dfc5f987cd0632002c5ba8bd10f0250a43e786231e6e2f8c0a58e15254a2e9a3e7c00b0995))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c82443618482068c68b419383260fd21a1c09f220d0be603f936b18550b4e53e8a77188233dc46e8c94859b03bc2eb85db096e03b403842a181de0b4a14bc0371e720d140be83e323a60afc51a42878d220a1c1a28fb282430c9c40f8e4b0122048417841c9864e11bc68e8f250392378a147c3411c010a3643f91988067014400587cd15ce188c25d87cf08fe140c1d685a7099a00cc9f442878d223ce2125c8ad146229f45458ef70e0223142ac85390e3108fe6148d8316e9088e43187271529086e312844c84274d9c9db4203887e10f451a882d042632442b782030fed084e43587f504070f2446541f79102282477f8a350dda540a0e5cbe10b2a29820ddcf891469068e0a793e6833f072c1228cfa82db10e421d816d146a116c3b2416d887210ec51a8587105a3f4c4858721033e33740b6419f887210ec51a844f1bdd05b621c843b146a20b42c3890b1fa61c847e58c1f086e2edc4838c1d009205b45c48d1d064e49945d083871d4505b64838c1d071610e421d8a350b0e242c4168ebb10a104be1928e268237163c30e943d1fa639c4391832503d61d9451a41098e8221cc56b824503460b7207fc7c9097618742c780ff0a0e08fc02840ff8f9212ec30e858f2682080c63640db864e4992069c11b068a002c8508cb3021258ec7408445146a3e3418e82bf025e1f640059357052e215427384ef1fca177205ac0670692000c00588c1178e2f04311938d0fa601fc06d8bc30b4e034ca00811b0bee05b43308b2b016a44742ed903b19663f9453984df2751034e1a480031782188c3e980db17862f2c07f8bc90b4e4e345be87a901a505b61a480031782188c3e980ff065a169c460800b271a3a4c1c0807f115a0eb408d85f7068a0ebc6598109084a3a042228b5b146a350c15f88c507ca04be38b891b06fa543c30041098b4e1e842ed85dd1b5e152c356819f191503fe25d8767186902d62d38661165602d488e40db80ce000c5e08623271a2f2c03f8bc70a6e036c0f1800b1d260e0445687d306920cb407f8b7d075a0424448906f01de3edc06987a9179104260018bc1271a01fc456862317962a2c5448c41112e2c3c2268bc881ff0cb429b88ad1562002ca008b63021604140848a8b1882359c0838b331cc61ae42cf80fe8213000c5e0800b28022d8c29b88ad156236cc17d88d911223e642f790a1179204246a18f9d100e00ba084c10b137a285459987832029036e03f88ad076a0b345448fea81a7019c5e5807f0362078c4568b7d00062f0406d810917920d4c1f880d28213002c3e38fb681b72df45e58259070601fc033800b179a225477a86b3058e292c3008ef31fdd034e1c18729125d019e483807f1796031c30f88ad01a62df41c1821b17921ca403340d585823d0464e8fd681a7031c066c61f001640fa063c003178102e63a3874501ce1162055c7f525e6215a00fc01f2b8d01d66f18a3d1469009600580248007000c00591f080cb44b403a86d900c901d63e9858f059244b44e285731ba1019636e810880771cf47f182c12c6e227a00dc5091985000e001801b120a22643e98edb09da00ec19e828d00ca3e9c20184010b16112a01dc0030036241476d82c70fa613b4097803b0092027c2ca81e300ea372c4108905001632ec0fb828680eb2f0c5b18bcd2c22282a032c905051a1f4c1438fe71909000e0018ef90035017e1c1805e8007000c097801a800700ec163801b0092027c4588595091a19d4032807517422aa45cc8e7f02163cf450a8a1d1a06287c77985c50b8618f406a847d0a62000c3a7849516f20e2412c87c3066e0dea001c01b0092027c246867511620b1c2ca806500ea2e6473f8a15143e18f468185c30a62171406d80d5155200ecb048b9f14423adc19b8809000501d603285bb00760b1c00d8049013e22c42ca848d0cea429c5038dc12992539c03a86531c2e078c5ab8e7f065a08c4398903c80eb006c024809f00ca12348538a071b820b1c2dd94e7092a01d41478bea80eb006c024809f00ca12348538a071b820b1c33a88b10b2a00eca6487291e39019601d82c70036012404f88b10b2a16ec0058b6f16be0cb4032807516da1ca43ec8a21142a539c4828327074e379c2698ec71f0a04fa03ac065058e006c2468675092a3cf2032cb5f15422d9c01d8b6f058e006c024809f11621654246867516ba194c02f8b6d00ca1cc41dd8b7080cb012404f859516de2a845af8b5d0ca6017c5b68259065a0414510886914022634b218a151446281c185863d18f64f841dd85310f8616f45b88955054a0a84275405f865a041439485b904562884434898d2c8613144cb8a15148a26e450384a50616434c9f08222807700ec3dd805f003500ee22e80650156006c39d87b5007601d402882c70092027c4588595091a19d43c780b9140e340c57189dd145e29f431f8701154631f40af857b07ca078c08989f522a502e62ca867512f2170a055c03b00ca216203ac03b00ca0b1c00d848d0cea01d424a84c91e7901d62b3801a80cb17cc00d405f80ea0eba01dc01b120a43c2017c8090aa9006e246807f0b7600ec79b809f0d6e034c00d802f00be399c5e194d31795017e017801b091a00ec03f85bb1e6e027c35b859511823d7433a81e300be29f453b8a8119ee277451988d911ba0bec5e4863d0c7e) (ReplayFast.packedGroup 6 0x169c659860d01860ae405385d71d0a073c069c873068a123c22940a78016030c2d3860d014e101c15c806f01a646cc439834508a6317456f84930d5a180c2fe85b1028a1c3445340d38016030c2d3860d014e0fec2038401057201bc65983cf0276034a053c2b907b60f7c439834508a6317424981cc802f476407781390572029c4398345002e18343f98c3b0a3a3c1c03840178272029c1ec83cd068a0cf4439800b0186476401b82bf057203bc08f87f318761474249852300e2005c783861f0c4e032426581470de207640d281a10bbd051e0a5800b190622747e683aa823f04e405383d9068a0cf4439800b0186476401b82bf057203bc5ab811f0de2051c31380c902a64a340d081d91e4228d20a9c00b014e21cc06191d901de04e415c8037068a047c0a3862701922d5c37883d9057e054c2ef87f30a3a148c03892df002d054e0538c3b0689051e9c38c3b0bae3dc42a287f2823f187c9a08c3b0bad029e8ec81390572029c31182cc814f030c0a983dd07ca002c8ec8c590e861c9c0778db91fb204e401b809f057219840d586a1268201c40a588b1023e0d1c06782870202051c47d807f014e14c446240a780fe052c399809f1162030c0058c4f0e9a0f1c5548b99014e285c2fc43c791620cb41d68bed17d60d4c5c043ad8b3658a42f543478272002c06191d905721a840a980ef1fb20d1a08fc00b0186476409c82b90d42054c1ee81ab00e203bc7ec8095023e0d1e66086f30f25047e077811f019d054e09c800b23b203bc7ec82b902e202fc03881530a960c1e31185dc82a7002c8ec8c591fb202fc1a34037857e0ae401b939726b628d42b791d302a60f648214139818647640058139027621cc959834482773f640be83e28273030c8ec800b027204ec0e7cfd9017e0f8a09dc13b0272030c8ec80ef10e60cf41a287fb091e175c313928d20d23dba09dc1390186073c8ec8ce10fea100c9bd937f10e61d2405f8792827304ec09c81cf8a8a1fda09cc0c30276486c09c937f19c104ee8ec80ef144d04e63fa80c300e23d5c4398fa5068e034e19486ac8187002c06183d507ae073c7ec80d302fa02fc62c86f3060e0d1c09c88fd0d463a04377413981860f5c069800b07aa3f6405f8c59039e1bcc183834702e205f409d8e81120e04e435643478c46103209dc6f301860f5c00583d51fb2034c077817d017e073c18387f70a5233642a285de81a7002c06183d51fb20f5c659874b0b520d1c54b40c38016034c061813b19660b0478a8fd7164e0d0c0088c9c85a70b04230413b8186034c00580ef0de60eb47ec874907a60b4c3068445060e1fec24784930a46492478385dd1286180c81a83e70dee1c3409d8d5a85a7002c1d68fd907a60f1c3a486f301a6027c21282d319b623f4813807f116e23745448a1f11a219843fc85091b1a18f2169c00b075a3f641e987490ff2052c00583ad1fb20f4c3a486f301de030c069809f084a1474247852307ce01fc16989691ee21984284809f116210f45cc80a70d8a3fe46db443d985e019a169c07f029622c41da861f0c4e1ccc41e82d3178e1fd43338b95101a2f0c87d848087cf10fc21e8016875b0044379800b01de3f143a180c302960eae05a8b948653187c27a8024823f03bc143811f0c4e3d6c29742878c1a3342061c00b067a3f6414383f929e23c540618cc0850f29b40a5800b067a3f64143887101de169c78a8403097e0c1c04a8cc30a86150456083290c461f4c27e428780160cf47ec8cb32a2e3b7c66080cf03a60a1c18387f705720f248c3430790721f9a143c7f11eea100c2a285430bbd034e00580490b5200dc65982870892034c1838f750806147c8a242878b520d0c1f385250d1e4d6c32f937f05720eac1f088731f75034e00585a9196600dc02484251d0211243f383ad1c2619742938fc50a5e1d0c069861f0049034e00585a919660a1c01b8049027e183406943ad809201fc00585a919660a1c0a588ad0cc21a1c9ad884b1f8a3f3c3a183e5118a408c53b864919ee2374163860d1b02571c069c0d3075a3a4a29bc011075e052a297c0ef0c4e3912240c6b70b3622dc90c8a8f143618f431f8a33151625d4045899b0e061c040c384810a5e25ec2aa453194fa359c7018bc28a333e8c038450b8bae2ef42ef450383c62eea277c07f185513a6287850b1269139e2ad8a848347068c68f44d38c4a34ea265c8d119c20ae435044b7896e23d2101c82111fe323410188f526f612de4358ca70fe5125656b8e9e86370c6c3c3448d8e7a3b4a117c1ff045d11fe1fc833d06da0da41cc824681c71d2c3a487f10ade15b40718f7488fb1d243f9446b813a1fca22ec3f7189900f6440890d007a1bb44179236807b243444092390079116e48684d2816f02dc9f5444f9e82489c0e8819d0039113647f8d488767466c74f42cd81de0ecc16642178fa2085a225c0ef07660a8221dc00125f10eae18781d70aee28d2039c32700e5027615f82b9075628d428c8eb101390d0e2198cf4813f027c1a143f5864e0e6423743bb82e20f721cec8070ab50e2e43f890f1b7e4c5c2e7883b14690df60778d5305410d961198365073904f60f88621050a4e6409e409f813e2ffc1be838b17050df65e2809f17fe0df4022838d16d10e3e02282398c4a0e3c11c437d813e2ffc1c38b9a86f7)) (q (ReplayFast.packedGroup 6 0x2c1d08fdd02fe090413680868067009401d80110066021a012c537004a00ec05a800b1fba0294008814b271a0224163801703c622cc01b40a58c46002c7ee80b50076005c0f185a7213202fc008938d00fe1bfc51480a520863f7c1508cc126b61774b1780c7151631040618bca818f1f4c00b81e31fd63134359880d242e250a061c3351271029600b8a290dfe01fc0f183352132029404f86b717963fac78b8b7c817f0d0479684cd02f2332205ccd67049500de03f80171452426452e8036816b0e8c0058f58814f21cc05c40a581122f1a01dc0110075022618c80031782005c0f1890700fe002c30f8c2f123a033445188a707020ca41d18a29269e00dc6208a8b1cce58b48b24037802e078c19a921d0eb243845e14017816a02fc0a58003014e002c00b819916fd005e05a80bf0296000c01b800b002e06645ee4067951624b47144017814a0e0c05f814b000602d4196803700ce005c0448259018629a44239451144226f42e684d681871bcc05a40bf9aaa02d60528037016a0c62053c319014a00dc005874d01690296008814b0006002c05280a703322e5a053c00b0022052c00b8756814b2e54008814b00062f0401b801700ce002c3e986231d264944326409b841a17d2045c6850555019e00b85372726019c0124087818e052a033c0670e7e1cd2033c5a70016355c03380698b4e02f403e406780ce0d1430685a7006e005c6c080cf011a03b40748ab91b0e12ec3e680110e1e01a47598217006501a688a82dd033e1ab2033c5a700ce02fc03e40678b4e184a01dcac1029500de008814b002e0ebc671803700060c6201bcbc11f52005c5ef8a69013e02244238bd5006e2e5c1968011059217340a58bd9208e2d944498e63075a217450a40378432026a012c0c70631005e00b80250632031c490800b23d9009600b8a69013e002c008814b000622c455a8025046a2dfc033803b17b600dc5cb94ef065a0e0c6eb807f06a60fcc1f880a114723bb46b6880700ba029201dc0110296000c00b8025046a002c39e806900fe00ec40687f523b20ae495282451fa901a6012800b1bad00ee008814b0006005c534809f11621f6c27288d91512350c50f80690f8e00440a58003002e009411a80670eee00ec5348a0c80d3000c272874f17b22ad404f88470b81019e008814b0006005c012823514d212740058bdd00d201fc27280670f6a021c40f87b50e86002c76e8fad060a4c843fd4067802e00440a5800317ba207c8ec80170022052c0018bdd004a019c034c83116ad019e00b80110296000c5ee8bdb004a08d4033809304d201a45ea8a6916fe00dc5cb8383065a53bc3a18bd9013e22c424e83b5001601fc6d683f10f8244cc3cd880d090101a63a1800b0b663f1440f93d080cf00440a58003002e009411a8fe10e86002c51a82690f76480201bc0110296000c00b8025046a29a419e83f91e6653c49488f7507b6118c07d819b03022a5c07340258022052c0018017178100765e08663178d006e18293dd07bd005e0618017101a029c01285910b52027c077922702be00dc00d938711fa01fc8948cc3116e3d8428490cb1511006e01b80c3004a03bc91385a902be113c04f8591014e005c0a5801b01aa20dc661807f0e6622c4406850900d2191200dc037014e052c39980250b52027c45880c301de489c0af844f0582164400b880d0016146c00e88f700fe29d45448a1f0036191200ec6230186009407792270b52330c7a0819d003a025466c82d3002e002c2f08363023d00de061802501de489c2d48f41033a00740e282d3089e187c66d871d0e3e248406a84030a82330a012c017001632cc012803702ee3e3201bc0250186002c7ec874907b21fe424780372436416a01bc02500163f641ec87490ff2123c28e8509196600dc19e815f00ce142c04f80a7002e203433086ad11fa01fc81388b70c8201a692688d880cf00940058fd907b21d243fc848f067a187c2ee80d100ce4a32012c00b0186005c09d8fd9004a01a418384b101a601c2034c00b1966030c00b813b006e027c0128fd9067a0cac3a48479014e0344946862700ce0324399808b01e60ae43f780710a5a12c414d85d718ee198441084c1101a002c034807f0b36052c458888714ea2a2c5448a791ace280450f82db179217c431f872f127a04340c5893481e71d241ef87f9195a123c2eb4037806e3172064cb490b56231c7a186a08117029c0058017178601a632888412081019e0058fd9014e005c40681c322de2f0c04f8cdb120e4cec03f86c51a96002c8b78319067a0cac5ca806700d2186c5be8bc90706331a012c00b0186005c09d8fd9067a1d2465980a70116069c0d480f303420f7c14b80c9057e04e42e9811d028a28d40058f9f1a5e00920a2c5770ad61c7209cc6231e0d022e00580c3002e04ec045848f0fde486c2ef408b8c46002c65980c3002e04ec3a487f9006e01ac05385db0d424d040d2808b023b208437881d91f19022e04f80a7002e040408e8821101a002c04588a7023f2104454408b80fe052c45883a901162f0a053c0170186002c2d38cb3014e047c0b8813a823f169c30684ad1e0d029e00585a71966005c06180a700e20a1c08f813902770d1474d8fc48273002c05380711fb212c428e84cd0535047e05f8fd90e92147412640a78016) (ReplayFast.packedGroup 6 0x29460a8bcf015630743948049013e00f45f8859b002220844868025019a0dd40768a0322ee286c04385090b0a453c24d87f7141e28d2066c003013a034c0528c15179e02ac60e87290092027c01e8bf10b36004407e8821185240840128dd7019a21ac5d287f3065a14245018a1b0c7903b6001809d01a6029460a8bcf015630743948049013e00f45f8859b10422434012801106ea280c50d80870a12126c20b93a281a7208410188ff11923234076841101a6104a076c8ff119203b41018821009206ac20c82e505c2084c3fa87491bfe1fda076c8ff040620846dd88cb119246f4069c4b70a8a4cb2052c09d01da2f2407980a51796000c3d38f4b111d029641080a50e864c4c06980f3069203b400891d901de21fc24c8ddb0f7a3fec20495e926ba133c47d817703aa00c41a292c7019d034e0768011013a2f2461e8bcb046e09ac11b80d301da2f04024909d01e62cac5e8809d17922ac4012809f178620242d685090c7a288c57191a50bd903ce02480d301da2cac0088bd1013a2f2405283b5004a208404f8b95067a30f45e5887f0e8608dc1358bc30b3647647008bc1100e16b4284863d1446286c5718a81032e2312076c0a5013a02ac0668f1e81ab139c38040d3813a00446028bc7015630fa066c8211bae21ac8ec80891a61029604e8011014a02ac2bc80a5015602740668bb7187a2ed2066c0ab007a0274024809f019a166c15140cd8156004401e809d0092027c06980cd200e1ad461e8bec81a7307c61e8c16819b02ac410890d013a0094024809f0cce03344448a2f0f4a4d943808327278d033650f863f1a86088c67883b9144102ae01e890d0022208443f86bd1bba4e8409f40a591120274008841f17961d0c43f8049178e2cac5d580251042027c3d28799098208dc1358bc30b363e6ca24822314290046001809d1042242c05280111e1a35245e58bcf1792163c4f0946b1a45004600880a5121620845e58743043a4b0c7e94011800602945e780a5015657a45d588211216029436d8bc31042027448580a5084a02ac17686db0092027c2cd858f004a1ddc19a8bc90e5228844de80110c560334a358938819b1f5c83940c98fae013c315925a818f000c5e740c580064e445e740c380062fc40fc8bba8157161c36f890b014a2084479886b012e21443eb80aa814b242c08d890b014a20842e788ef071605b4ac880c3086e109404e8a99004a1b6c46a8a41018a4d941c940c580060dd45f88b8d182a2dcc1c48f868187029476383270ec9029648588211089027606180c51086029404e83c907a602d6618888c813b02d406180c5108620848ec873d0fe60274052804919b2150c2b793b515ee226a062c8431042476439e87f3013a012421b890d13ae34c41e88769131d030e39e88210fe6210c02487c90eda2b6477840b58f923bc2052c0030f920294afa8322814b208439e87f30f9201242a085650baa14a2043c0030092027c5f8859b01fa009461490210c7901fe001803d179d01960019432806f16242804025804a2614024908a80630d143bf4025804a4cec4108003004a027c4588c29267600c460b80370e921fcc24980650f4a1e9c9368c1e80cb000c012809f116250da01bc003004a027c4588031182e30a499d8087004a4cec1688065006e0d1404f88b10ef61bb47e98031182e15bc09f843f00fe0194012933b11ca027c45882d11bae2f4203fc003013e22c4614933b1f5e01fa01bc003004a027c4588c290062305c168803701121d0c03f408988d61fd2043c5ad00ff30f460f4065804a019499d809f11620f445e84065804a0b4404f88b1267610dc5e84031804a027c4588bd10006009404f88b118520b4499d873d0fea00dc3f9809d1a6200c201dc5d914bd00de01291d905a1009602486ff004a00ec0be82c10e961fd401280490dfe00ec0be834502f605d401b8cc30caa1d2c74a8acb00e228d40a1900a8077009401b8f38804b012401288ad02322f4a01bc0490dfe193c01d817d0e921fcc02486ff007605f43a4864f02f63b9c02486ff007605f43a4864f02ea15d401b403b8c9e012466186fe804b00945e8403795d6152c2298070804b012437f8037004a0d0a01bc00300921bfc6148c4f006322340018c29070e2e9a012cc2d261e4cecae88c1700621d0c0128c1e806330b498794fd267500960018c3d1851008e4178a34802f000c5688bbb1846059c0b184e88023000c3b78bce80171e9c2698b9e8007004401d87d3004a242400580171a6e000a00bc02507523712001c025120e13b446a8a410632005c0f18003058e2f545b28b97006e398a008c03b004a005c0f1800b00fe00443e6878100464a948574023802e078c21380250f9a1e04005877d074e24547de814b00060b1c5ea8b651126335c3ca809f172e1fac01140118076021c008803102960b2401d800317aa01fc00b81e3004a2f647df8a8900021b545cb4031804a005c0f1828b1a9e21248574011810e3cdc423807f004a005c0f1801100ca052c813800300621e12043c025002e078c005861726463bec03290ae8077002c0cc8024806f000450a40258022052c0018bc1271a005c0f18025011242bc008814b00062f0403f80170022052c2fb80250112005c0f182c7016e2e52012c00b018a0092019c049013d009601980250f9a))) (q (q (ReplayFast.packedGroup 6 0x1adc7fe88d884db3dd448d809a83af3bd405540418126026c020418183020b82009c74f00ca004c2818515018d01fe09d86b70b2a425200bc7bd04d9004e3a7801709de019409d80130d6e0cea009c11f0e9e019400b807f0636004c0eb42dd85ba0a8451a433b818e097e48c816191962324170841280271ddc27788b510021ffc3958139084e0cec076801307520a9c3f092e711c216642c986c70d3e2a2c544896b132a15544d98c41139a0fa48418ca51e460e0c0b0825f02220dfa1d4c01301da109c45a872b0272031c1d488e1101a205440b83b1027e00d411583b907d233ac88043b98ab6155431c869f140221a44e78ef321e60f121d4ca8b151243ac4e68ab30c760ef41f48554802703b421388b50e5604e400482a9044a1e142ca80130752031c1d8c9191c650ea609f803504a23f1c8124013901a378c47081af15162a244d989cd2202004c1e241d7823e1d3c032801700fe0c6c27780ab0006075c19dd1b5018d093e154833a83af22d43958149151643ac4d9842725ce2a4440087ff027203b498a813f07521a7c014855507d24404791875d01a624dc127816f03ad0ea639582a9044a0cee12d8954813322d42ca866314024b9c51184290856026431e431b876a05da03fc74f00fe0192144ce33027d07e60bb92e883af03b40bc8e78816705940b18796802f1d3c032801700ff03cc02fce11018d005e3a7811f00ca017c00b807f0219017e47f805f0d663b4407e405f827600cc331859511fe20043ff872b0272017c0868e31007a452c47a82890a0611041d48e87145e42c202fc8ff0bc6017c4798289082e28d42b48851076203b40eb80ab0fae07e409f405f827600cc33185950b7622ec47f813910fe38d464680ab03560dac2a488510fae0ec409f805f01d9005e09d80330cc6047c40087ff0e56178c07e882f105a28d400b80330b36047c45d81391a06287c51083a91cbe170c8bc832b0a0602cc427815f03fa17ea00bc74f027600cc331859b023e22ec03288010e56178c07e831b0eb639b4b218a0713ba18f48bc80171f42031a00bc5030676005a18dc827015600cc2f180fd142a3e3c261859b0bd61b0c522880d0e5604e418d41f98066178c07e88bb0276198c2cd813900bd075e47f8ec5089a105c0eb81f914690ec665f80c6875322ec50f83a90a1e18f21d4ca1f144245e419d878a8603203482241bb83762e5207fc21b01fe4632140ca1f11760a04530833909d202720eac66b0b2a2a520ddc0ed111a06ec48680ed0702148401a8327009e1f5c6f38e5b25024c14173846e83770c0407687c903aa21ac01e845b037622320eac7c901da07544468521006a0ea4193882f05310ea648689d7006907563e4890d060203b443f88271b420754982888d037623e21d3c90d104e38cc5d74301860204945bc430181da0ea41d583a7121e1eac5d0858f06023f4c9e043ab8a4226dc01a43a981da0ea429083a70f4a4c14487884c875310e47e993050b0618ac22a43a7911603b20ddc0ed02f2105c4868521006a0c9c13381ba874716548ed8aa2829b12ac2c5814c814f1cec05343a180220eba13bc6c504ed01662c9805886a722b41a941c98f52072204ec867013903ae3df80ea871f1d2427d40bf8c1602fa003c7b7000d0856035821481134764044405580aa0e3a10bc873042d0836441820c839f220c0e743938c661bea1c5c6330d590dd631986ae86d718cc35441818c6606021b1c6330d4d0d863198528813f197404f43478cae027a194c659013d05f60be809e82e705cc04f43238c92027a18cc68f013d0c1e349809e85db1a5c04f42e58c9e027a0bac175013d05ee0bd809e85c31a5404f42dd8dce027a16dc6d7013d0b4e369809e85a31b4404f42cd8d1a027a164c68b013d0b1e344809e85571a1c04f42a38a4a027a150c6e3013d0a6e293809e852f147c04f42918b6a027a146c5af013d0a2e2d4809e850f23040128f9c84f3230401288c4810319ac04042778b36203a02cc6bb00b107260068290813b218404e4067915e019a075c399039103861a080ea817f038405f41218fae0482136c00504f1001e0de8006849b22c487d421583560852123c8830dd109163e583ca847f14d42544029805219a202ac62b00a9010672080408447107427e421d8052144a10cc6b710b900ae01585bc81cb1f14072402d805a23a210bc73b08b1084e3de8276841b1d149e84203867a118a0fcc82919bd078e43684da83ab20a46ed41cf8e86111a031c7d100c5044e3db8112839b187468241cb8e8620d20e1c7431bc901f62d3807c837b0e7c1b041a9904e0a320a9c01102a50696a3880a4834355d4079419fa91e13ba0cdc65f013d066645c88dc81972154428831f023502a606580a881d701c4075949f28ce091a001c0032241065e001823e82ff000c0e541798006521201ac003006903f600180fc82ef000c1ba40538006014a05dc003017505c6001836a82db000c86b4153800638ea0a5c00321a9051e0019614828b000ca4e41438006533209fc003171904ee0018c0a8273000c568411f8006308a08ec0030761046e00189248233000c614410d80062fc2079c00317c103b60018ba481a7000c5b940cd80062212055c003183902960018c14813b18f432181bd25dd01265d3866717390046001809d01a6) (ReplayFast.packedGroup 6 0x18e431880531362293c77989f112da144414f82010a3603b401a8b33119a0442015c013014a017c28180ab027e04243d28041003210b4217842504b20024079811f116a04ec09c809901da032c08c8675005604d406f83f309ed04d64018805116a043c45f857f0bde25244d686bf253e012c18a909515161a044cc8274819701fc12f402b81ba1cc445a88030cea13dc11883f30b32165c087802b0bde3a3469e929e8133140c08f80ab0e62235400480f3116a010400980a502720d241fc833d013204d419f836d0486146c6b791b501361a9408c80cb1006162c038818502ea1c641d141358736202a04cc503067a0fe40048013014a35e41b481df01323fca084c13f07020e2401a80d307f20cf47f983690133053c7884019827e02ac12c8003023e22d472788e315160e041c48035112e034c1fc833d1dea35f400c8ff306d21e94260814d01cd017e09f811f01561cc4001800901e622d4020813b0272017c2138259018e097c08c867529263df4626951911c60fbc5488273021e093c34f405f8e6222d409c85950d6e198c500886925ce0264511842b08520b6416791790c7a059c287850d08ae255402940098082004c052811f018e017c004850319c6000c05581190212056c21d80ec821322d409f842704b2238c1c4821b01a501a62138f028013004c0528ce3001100361a287b30e7609146e783ba8013017c08c80c700260294020813b023e02ac00180690012043407e88bd1516310400694d91bf2034c09f808b84b23a82006c8bd1512350c54588971006201445a80a5027203b41438d1b212a043c45f88a5144a003403ec7b11e9d00362cf88bd151e28cc545889715121cc409c802b04a625746be821b054a13143d680d2801304642f18009043612ec3e48ed3231a182c03e805116a621cc3a08257068614ca004c0ab0e620ed42dd88b50272056c3e580ed27b60d140048dcf015a05f40458a8b15120034500408b851622d446c8e4f0d66109419483dd06324dfa006c7311006201445a8d43149e0a1c08785bf133e1694244848513a900260768803100a16ec09c8a451a862a9c143808b021e00240068988811722d45248a8d11b21b0494f8e4f148a293c39883b50212022c24487e882130a2c39883b5116a04e45228a491a86293c54688d91c9e4a7c35986c101161fa4288850913ee0d1c02e82b5050e03b2045c2f3011501a60558119116a029409d86670fda2a246a18ab7154e3bb41f285910b36168c086806909763b4c8c6860b030204242eb406981561fb45448d431516225c39880a50272056c3e580ed050e043c45f863b144a07f49ed806904e202943d8813519c9084639d87b91ef5082e7c080fc83bf03ec13641818b4e182c25d911d24963c1c20a84ff00de0e2a020c041018d02e629c853f0a7a2b1c62b404182ee02e41958013014a0cb4076919f07f20e6c00c8ff3041601b40ef8fa111a201040c0826c83bf0cb40768013014a02e48cf824307360fe419583691bf2084400c820b1fe612cc3b5813f03be03cc433886510c204ec08f81190cea081c2778cb503ad077e0bb80b929b206b619680ec8173219c19588610026029409d80d302ee0cb407683f90172077c33082b5035a08ec13680ef063506b600980a502ee0cb407680b903be105415a832b26160e2c00980a502ee0cb407680b903be0ad433083f901a6219c430813b00de152c0d6924b26060c6e0af831b021a03f41b142b586320c1c038824324520ad458d8c370119077e05c8013014a05dc19680ed07f20ce419b80d3065604ec08f81391b62046419d8033051613bc1c181df0cf6043c31d847907520f7404f83290ade0d0a1d4c17502fa1d0411d8da9056a48a21c1c28b0d660ca41a387c902ea175474b874102f9077e08f880300260cb419a88670656029409d81390496359c731810d0a2e02ac0018f4514f22a3c38c8a3303be108a19dc32d01da05dc6d8811901a6219c430813b0cce0cec01e8d31021a03f40af836389ba3b0a19dc11f002602940bb832d01da02e46d881190276199c401833501a6219c195813909de1adc1258d671cc604342d385170636000c53c818b0e31075e3d287b303ad02e6079813b065a03b40bb83631b62046433a8013014a37e409f83f901a6219c1958861077202e41e3836d04da057c18d810d01fa137473f431b865604ec01e851709de000c18d40b981e604ec19680ed1b62046433a811f100620140098339066e0cd4069832b014a04e401984ef0172145c055800304b20cec1c186b30d821afc7278329085a0ea21dcc0f30276046433a80d3077203cc09d81190cea0cb407683f901a6219c1958861078e43441b6810d01fa09b473f815f09b90f1e079813b023219d407688670272034407d85c51a622b8c27783b18d6e092a1b1c0d3065a03b41d891b50cc203cc08c8363077300cc14680b909dd0ec600980a502ee0cb40768df9027e0fe41d891b502310ec633080f300260cb40768339066e0cd4069832b014a04ec08f8139118220144018363006613bc05c85170156000c12c833b0d821afc1c18e4f084a10b46b783a980a603ec23c833f02f90e0e4338a8b15122b8c44b8d430b8a170c6be8ab708f623b219dc8031e8a29e45478719146653d205cc32d027604e408680fd017239fa18dc86710c2)) (q (ReplayFast.packedGroup 6 0x214c42881af064a16341fb8071030a043a036c7cb12460c9c0f58e0b1c4d01a60048041824a031a014c0f30cd6200c40285951176288c57190eb14021ce4014813080570ebc004890b005620341a8402b8026002400683af023e00ac19680ed018e242c21b8c4f07f2081c28d80fb067e3d5c35283508057083c055873101e619ac2ca88bb02fe26345228a07018e083c055890b03ee04340798437005626dc0ad80d31c3e03b2009c00d01e6002408f81390306140c0bb80c7026a019408c80410066004c335859501561cc40bf898d140629144d78a1b00d200ac193815b0eca03b40a38ced136e034a015c0f30066165409f82591a5a1e343d284c10b1e00ac11140699022204c3ef80cb24ad010608f81350232200c40281770a06060c00680f3027213bc21380690cd6021c545804107de31347338d73021e205c36585ee80d313bc09a811900ca031c0bb850303060034004811f00d201b43d984d9024e1cdc39c87dd0fca1cec3d9842701623132098c0f312f21722058c0f302722a2c5448ae3139a0f141de818b11861dac087849f0c7602c42e44127835e04e44348a0113a62a2c0938427078a0ef40c5845d021d01b6034850309de109c08f8135023205dca4980aa80d3002400680f30b26043416888630b22140c2778427026a046403280c702ee060c08f8139026201b443588830156000c0b28347065214240af8069029a0614087869f05520f1452987e8829b140c967814c80d316342a195050ed6034c3d287cb027e0e24034414d884e047c0388163048a17fc09f8615029a13e40694165884e0b1c1668071048a0c9409f814d18c213e41c0904901a505364de89c10002292407681d72b8501b62c9810d05a21644491806d03360ca416382cd00e2058c19286070bfa37ac30a87152c46583c8bb406d8b26043416885911246053403681ef059a1c7c1a3861502c64e6a0a6d2cf20e904c60798593021a0b442c88503084e04640c1811f07ca05940af819d259e0efc4e78c41112e05d4303814d0c0203b430a82470262034c05584f9027d05d64358f1100e20914173817482cb0b4428184270232047c0cd8329058e06ac9cc8163084203b41738001137a29140b2886b048a05d63b6816783ae04fa0b2c6070bfa185408080d3070a0de20b1c493205d0536281815f259e35dc30089cf0c2a26cc67680d2824f28045458126826b002454c80c6824f1f8462640d58e7200a2043c59521d6280439c87e50fc61e2c4e84041939e2a2c1df83bd02ca058c3f082a70aaa238436485ee807b1094239846f03e20472009c7b30dc10036004800d23a20192006c0ff001300242778087018e047c0098041001a00cc0558731117600f404c4087801213bc0638087007a03f2043c00909de00cc06380870b3600f408640cb82c605942954087801213bc06393830232047c40188050082003401e80330276046433380ab0e6222ec09c898d140629dc5168a1b156e021c31f818b0a1a035205cc63d22321c0a04cc13b01e6198c2ca80ab021a03f40a59643020a28c41af8e6b098a08fa015c49f2c85003600980a50e760024277887f001a1ecc74f81a9104e1dac24384df038e215413f8bb2801b004c052800909de132439d887f0f663a7c0d488270ed608ec134848705fe485a004c013014a00ac04c80ed001a13cc004400d802600ac04c80ed014a003443783410e761ecc597876a8013004c020811f001203cc015809901da02e4052873b0f661dac24f820b1f0204342c98e6d0196281a05cc13b0cc219d408c88d1081e031a04cc02b002602943d9873b023e0104004800d0132140c05c8883024e164454f8fc4824f02943d9873b0172220c09d81270d6e2a7c1468fc4824f02e407988b50276032c503813515162a245008a1f0fc6049c05280f31c3a18f4069828d072104d60658a2d140e03cc45a88d911ba0bec40a93e1024e387438181b50cdd02e607988b5027604e408680fd0b2602e40658a2d024e04442338701215a0bec2ab41278cc219d408c8061018d032e45a8cf7131a1f7446c40998362003600980a50056031c0048041023e026421287b90e76109c281876b1e2212bc9bf800c8133029403e84c901da03cc45a813b013219d40658111827604e408680fd024d032e09d8675064e029426480ed0f721cec6de8a350602201413888b502723bac7be8a8b07ca0fac1f989b30a0622fc21a8991148e034c1c288cd045e238a04cc0a50f721cec08c8919264901f63dc873b1056099418e86ab10aa137c3b5402b8056031a02fc7cb10b62944429830f06120f7c1ed817510e63824122402b8082002408f80ab01e6032c00980a500820024015805f023e03cc05580991bf203b413880030276046439888b5027201f45448e4f253e3e6421685d90bde18e44fb810f24f60fcc06f8a7d14fe26cc8758a0112b20d6436382010a2101f64018805116a04e46a18aa724f6043c45f855b0d3e289403e8e4f253e3e642a8407d9516225c03e40998026029402080090056017c00180f30276140c0638c4d1512350c12f81190cea056c0a1407f8bb2014c4fb877080bf047c055807f01e500ae063805f0a0604fc08f80ab0e62000c00480f3116a010400980a50276096400c8425085e10b40158d2d284239442ca85990b2e164c35f8a451496) (ReplayFast.packedGroup 6 0x1c40f6801e81ab079c06a411790e61d240be83e0822b56c414940bb81620a5c99b809f068e074405d410f85460d0a074c00b000d03967f0874323b21fcc151829b052e0d0c51a80cfa6fe00c2058c743106602c2021c0430fe5002e01a800b00c205e4032c0e5012a01b2005c3871742002c1f28061006a05e41c0832711121e943d381a5009e01cc0318299137621540f6849080931fcc9898043852e01c2005c889008620340878035070e01843d2804927b6373c07780e90016338c5d040498f4a0e1c030803502f206943d3832710aa2e842c280e48087019444487a5021e00d41c3806102f204540128ba70086350c462866100920a2c06793db1b9e03a42ef8317001612f45d082110e7601c43b681ed02e60ca404f818f082e154c9bf919b0c59033e1c38061006a05e40d28c3d1742013c312821301c9010e1c38b9d0f4a00d40dd8ba900c22a2462688d917261acc1e091290d6e183c02193db1b9e0d14ae3817d01d2033a021c7a5070e018401a81a5187a010c5d04115821e38440bc411380e63dca087c1a1006a0e1c0dd8ba900c2048c0bc8381064e043c8248b9d022600945d38675118a29dc5408cf71466222425087a5022a2e4c08b846d03b61c242bd807310a9045e01a817900c20d0c21a806c822b231453b8cf71f322a0451989cb084e0cd47068ca5077a203417a88550bde15ec4c18709030e0782089c32720922e740dd8ba91232391c23b866103b614540b084a31725043e1c38179021e2e9c2098e5302f224646ea8034821f06841c38065173a00d40dd8ba902f20c9c0308381115a19d44628a77150233dc51988890f4a04241e086b7051a005c03982991ee6025c234801e8213236471b8700820310b421786788087220c08a80430c0102ee51a82bd0385007e30c804f017603540ae8a35003e069c4dd40d5822e02ee30c8fb8804724341938f251eaa008a058c2a30fe5026e39d8dbc81270a8c1698346810f0a5c1a3401f9dc6007a039c16f0fae0c9c186829910520392036c7d7064e025c2c2912f05310196290803502f20eacac889db091605ba030c52101da0e14069403d86860f72015c31d10a50066037806b06e9004e16382cd00e100360f58de28013248c03940078012004c00380c7005200341fc87c900560b1c16690d9003100ae3e4892300be163c1a8885b060628d41698571068e32bc148400d818e0024009800700522a6408c8923006613bc043811f01da0cb4034800d058e0b349bf8071064a00643d287b30f9602ac09f8259007a31c200cc9231eaa216c1a1940c801b03b4003803309de031c004801300522a6408c8087023e201445a83b5001a03cc09c80190282034c79189b51492256402f806109b202ac39884830b22164c08682d1065200ac86e8d7d098218442ff40618f96059a02fc92305b60f0a01bc58705a61c8200cc007006613bc00c842f085a109407680c70012004c0148a990232248c08f813907ca0fcc08785ef0a9e00dc0f8937d146a05ec16d83dd10ea0ca201bc923006e28d403681eb023a11c201bc033063e11bc08e807d00bd00660048013018e00a40038a99023201a4076832d006613bc043811f100a22d400680f30272018403283e507e63bac471810f1516310444b90eb06f2040400c80d3119a040c0ff863a8033248c01984ef023e07c406d813f0032075c26c817b05b600da034c0ed124600d41c287cb064e034c7aa8343136d01961968923153204644018805006613bc45a80611e460d5406981f100ca01a42c980bb021a0b4438f4069865a457a032c73701a9018601984ef116a0ed409c89b5135e256467b8c5511c20ddc1bc86b3020200ac4c6873101561ecc26c817b03d600de21a81d88057164443185990b2e0d1c28487e9235e08140a84029818e001c009800900ca0b240304007818e004c003811900120ffc9074007801a03cc2ca8013076a002408f8139075e2014335802b09de01a409f80c7124600dc087897b0162001c0f781eb09b202ac12c8281148a35f4260858f10b6088c192944c800f047c0068013076a03cc2ca83af100a19ac01584ef00d204fc01b8139021e25ec05880c71176002409384d9035e001c50f809b01a600a408686c50c7e18f40b487e3156500a626c88c1187200a2003c997000d00a621a80931246541430a858d0e3e08541ba4007818e002408f800d00260ed40798595075e2014335802b09de01a409f80370272043c4bd80b1024e13640d78777117e28944a489230ffa22ec2c781090f5e216c189809b01a6012c003959104f603b43598255065a13ac014863c8137248c2c7885b064a1364091805102260d1404d843526fe31940384127823e0ed42ca866b09de04fc0588923027202ac097825905024dfc522937d1afa04241a8883f0aee23c4ac8861101a604343629296816304e43d981d701560a0452240378056031c0048069075e0614058812700e200dc3e4812f8b1a248c42d8851063e0b5451a85770aea151c11140378b1a248c0f581f100a21f2425c835110b600dc18f85751469049e49183250197163c76040b1830a00240638923075e004c3d984d903d602c409780708163031c00483af0026026e3d984d9086a07ac04989231d3e3b2404d84b30a8e0d1455740878012248c1d7811f0272203400187b309b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f52051c02510360bda040c0251472340c6a18efd1442202493d817e80af003c02b888926ca04945e44057801e002c44593650f4e04945e540178c22163cac687250e2201e2007c113024e02bc00b8133022603b405280af00ae002c007813e80af163c0a7400f803a043427780f3023204e4063801d04560cb42c7862b0f7a207c3ed812312460504ac880371e3638f433086b301460c4c1ba818502f61cbc3968761001e19944a289f71302012c02b8997142a09d40608f9080af164c6818a1f0002015c0408e5e82f700942c993a518fe590a0a7c62b0f7a207c3a1804f05c6141a00bcccd0f7a005c6f181e2815f05ec11b800702f602bc11b801d27ad02be0bd8237003a3d440a7800b02f60ebc012801d28562dd419680af0b2216541688c4a829f05ec11b814e82f7002c08980a501da03cc069810d018e248c003881f02f60a2205fc3fd017d05ee00e832d023208ac741866b006f248c40f87430f7a163c78d8e3d05620c7c038801303de3c4c01b817282f3207c072416382f6017c8d9801282ab248c24b414f803a4b72012c01d004902be06e80ae826b0d0c51a81eb08e1007600e91b5022600740aa81338226001a096d3651111011e0238a2281d30cb406e8d0313623c8c1ab911b05ae1d7c34f95bb0aa9009e06e832d140621a41188d0f12ee26e433986770b8e23341168229004e040c09940bf868611ca05ac12d2151021e14682dd010d02c62ca8663160d021e074832902f628d202ac09110de02fa021c25b055e257200ec0c71136031c00e802b911a4c644448381026a1e9412081a2803b2f2400e88ff1a42010c00e8e4d16fa2224015815c80871bac00ec0c70226031c021801d016a2eaa00ec01d00860ed472981e48087010c0be805502c6021c063941d17a62f042ca8bc717921adc0a788890ea61e12043c0c717560cf400e8db1008605f402a888d070207a41b58545229a102a021c0c7003a010c04380b1113501f6316807d233502f640f817881631f240f240438086031a043c01d017a007400f937b1e2a0a4404380b11aea0afc08b945c81634dec1ef82b901622342043c01f26f6021c0cd82b90536357a05ec2e1052e05846618290810f021c19480b185da01c2021c89b081600740be881f0e8602c43f9811d0fea0a5c1a091bd2b5e0bb419182e50086012415b82df0566110c1b68a3501ce02f40fd81d8803b007406341838ce614ea0a7c5951a56198c385401d803a2f3205ac0b5113500765e9889b003a060c5e58187175629945be8d1704824c64439814f2535061e00e80b5867a101405a4183803a226c2648181826a22320bcc883233100760638bd302fa01540c08179116e2f045e38bcd179200742ca8c3d11121cac7268bcb16fa060c6958a8b15c61d6c2e14183911a4c641b98371000a0eb45e1417988162f245e6872b00aa2f040c08e4d263222343de8b7d000a0e040bc804f17864d7c976859303061e145d541839b62101419e930305c21e741b4418188160604446946b000a03120c0c17d04d5021e170808682ff0ccc016834f0ec505f60638917022505d60bd82db065105ce16d8a3482cb0b04018403b80762072015c8ff1d8a209c0b287bf00561bb20b4c32f0dca1e2c4d1905d0ac1059e2b6836082cb21fc47f8d491d8a32ec7fb41639136031a02ac0c700aa226a0b0c297013e007e00f817b1f1905763d38bca80ab031c02a888c82a30df4038414d9fb233041b641478b4e4f8a02ac0c5026a4b0402a4135a8d6031a098c1f10c420a12097c1f90a05044e005888c81d30a8c1a34099910632a42fe40778e7a1d2c942406d858e004c9cc8325044211da034c7d70529019e439874b0e923582030c2970ff100d61b38873068212bc3b940238112313a00fc11d23b205f2005c00b003e019c07e813b004600cc0cf803502f20c9c07680610702013c03287d700e605bc14c8e5b02262154ad882612c7624642bd858b004a0464034800304de1cf420d93572bfa33840ed85030e0e0004517406991b210ec547850314664dfc38381db1375019e01a812502f1008e0058179004604640aa80e88047007c01a8179001603b403081230046067c097850300ce01a409d8667021a1b142cd813900da359c185843115122a3c6a18a1f043228cc143824d0b82201c87740698e4e002c030803502f20e041bd89b700d20f241a188a102d9019e005812f0a0605e401a806101da0cb400f88b10046067c086859b064e048c500806701561efc03689b700ee0d0a036ca8b021a1b14458813b0cce3e640dc4067801604bc281817900c203b4196801f11621ddc033874f00d2086c04c40678eee002c076832d003e04342cd88b114022a2c53e812f02f200d40308023033e0c9c09c8381034a013c3eb812505320a74940813b05d6087c1658067050e201c94f806c825f002c00f810d02f200d403080ed0046067c36280b680470c9c48682670fae008a093c011000d047614d847c81ab10b440d825d0abd01b62bf85610ab6269c31c82af1f322a2c5448a012b821b92031c7471dc1007e01a8179064e002c0768061070201ec03287d700e605bc7b980d502760a6472d88552b620984b1d890d123201b42c5819f0232007c9ab80070b661fdc670850314e20a6c00087f52b8e2a24435951d1bd9007e3eb80630436) (ReplayFast.packedGroup 6 0x3541f9867b065a072205bc4ef016e0462042c88d0062043407e84ef027603b4052800f010a027604e85030eee029408c8139000e1ff40208743103e199c2cd87f30a12061c5118a1f1436359c5448a810382062c143814f14b2158c40e409d89de0274076408581da02ac0428729000e036453b8cf7030a06e421280ef026e166c19681a281b3046440388090ffa0ed43948139050e15544cf832d004a0abc06c8a8b1512069c45282252b8103660eb819f0bdd03560dc80ef01aa04da042c1190ffa0212041c7fd023d00c644680a5001e00c404180590155020e3d284ef02761ddc3d4813f0226001c069808301d902de00089bd08761de4854409d816e0462041c7db023204e43ae809d0a0604540418a7d14ee26cc67b8f0b01a9020e35b81190cce04e404e880710121ca4143814f01b203545448a8f14660564041832d0086069a0acc1390232139c95640d5829e1adc33388071012075c0e084e702b218e451680d481b328c454581d70382139c31c80d5836e1c1204ec00101b22a240a781d71f2e109c31c881b031100c6446809d000d006e3a1888300361e8c0e7820d277a0d0c018409d911a003c052809d046e02aa012c02501a904be01281688213009409740b9804a02e200ec0250211006600e801880ff009403f4111804a04420eac02503a9079600e838a83c700741ba40c3804a030a0f0c0250aad065e00e819683bf009469641dd804a17e20edc02520ed076601288d683af009494f41cb804a1b3a0e4c0251b59028601280a0838f009449341c3804a333a0e0c02505f506fe01284f6820b009408241bb804a238a0dcc02520dd052e012814a828b00940a241b7804a2afa0dac02522f106c60128754835f009487541ad804a35ca0d5c02508cd06a6012898a834f009450041a5804a21a20d1c025131906860128a20833f0094787419d804a367a0c7c0251b65062e01288d88313009446d4187804a18f20c2c02511b9046e00e811a8233007408c417f803a2dd20bec01d0d6105ee01283c4813b001c277813b01da16ec3ed8085022a007409d84ef0232201c04e8a7d14ee2a0444b8cf71466028c0b7801d004a04642ab92ac82df00947cc4159804a33dc0a78f990c710276012801d0232201c404813b0cce0ed42778139050e23140a780250b7e26042b086b70e5202745178a451512235c05188dd09ce06fc31c409d804a278c3948a39013a3bb451084a716c21b9204eca1f136228e404e834d0696467492e41158b4e04dc00f834305420452042c01d004a1ca407681190272140c0008a451512235c0518f97010a18e44d3802507d60cbc404814f050e19ec53b84f71b5a272c0c49478829f20241ce40d9804a0fac197867b01b213da087c28b003e04dc087809e81bb248c06e413781d2007c9bf8c9307ba0ae41a2807105360c1c04f41138c160c9c02783a502de3d1c0894043865a1ca42b0857f0dca269c11280428263007c1ee891b06860b7408ac2a30335044e14c826102b1040616e819a81d30c640b040df9246036c098937e81bb0aac1689242804f248c7c6885110a6161c01340c19246030205fc923017d030600b93410d320c9405f82211c4e3e3205fc58f19ba005a031c60900c502be1d78743103e1ef43fa82b110a60bf40f94073875e1d0c40f87f50f7a163c42a8f2f25e5018e3df8c691106207c62d81cb00c64ef403c93010c0100ee0128dc119ee166c36292191ad61b3c17d803a80cb1efc1d7881f2619016e0188a3480af248cad38078805b248c3de802d0b1e244a025c1ef017d00b63de861d028247940288de304263c6c013c31f1469003e0058113018e044c00780f3024e007402b80ab023204ec33a80ed014a04e4277802d027e1f5c193802701a601cc027816f074a0a6472d811504c258ec10f93571276140c67083ae804f00740128119065a04cc27780a50e5204ec33a813901ba009c27b85990b2e0fc402580e9137a28bc544810709421be41bb842d00a61a0c684911a809700740128119027619d419684f707e20fac09984ef014a1ca409c880701aa001c09b85550fb6089488d825b133e08244da402d804a1ca433a880904561ea4403802d026643142b0855b132e28bc5228a89129226ac4fd81b7094209f4113863903ba012a016c86706620ccc02d802d1a19015e09380ed00ae04fc03280d300b2007408c813b0cea03f470a810c80af00740128119027619d4052822b065a04cc6d683f100ae016611b800680af0074012832d09de046409d8675027203f4086859300b2249c3aa9057145e2a2408088dc809b00745e8404182f20eba007c057024e002c02b800f014a03cc02680ab0f52010409f405b804a0cc4433805b24f619fc06f80af01810206092813e809b13bc05580ed014a02040d6804c826f1a7c3ea404d803a0464404801d023203b4099804d018d04ce01283f30cfe037c27b404d803a009449186110bc6163c08c8139026616542cc859705a2564439180d303b6201c06e855b0ac2251c4f4864b1dfa25cc522813703920132099c01d004a1ca408c8139144226f45228a8911ae028c403855b038218e2057c3f30cfe02bc2e240c19b4e1e42057ca1113720d6a040c01d004a04342c984ef01561ca408c8139198a020450a8a4515121b3c05185ef065a052c53e880924f6)) (q (ReplayFast.packedGroup 6 0x2ba037c0010e8601bc3fa811d25220d04a4f80f711560232064c4c9000102ee11e80e080df0a2c3a1806f063202ea05cc0010e76570a05bc0010b1e1ef4315839f009e276c9768213099e0924073815681431ef426c400d8002257c00692fe805b0494016409b837a000204ac03f0001024e000873d023a0d0443b8291047618da013c7c90196009a042c001004208ec19f8341261603ec194407f8002021425c924b00fd0216000828d00e205f41ca8fc90652138c27894ea80ff01bc39e8297266d01e614d9336806b00049cc8071048600d4000401b801e006a03ac0010736183c162406380021874225405b8cfe0fbc13c4055801e2a8c0c98a9a80970004168892303e20e6c30a806d0e3d011e000823d04664d040a8403d80020c9c1cc860927f20fd46c2858d0d320d940f58dd928c648b4034401d8002015418c91928037199c1d8400f86920002005c35d003500260ba8093146900060058001111a049a000c0850012000417c4009807a00240238001111a046407680d301e6427c086400180c6000400e800f00fe016c0254063810a003c00e800100fa012e446800680130214007801d0002032c49187b30136220c39d807480032234063888d0002011c00e800f001200f408c80f30cd613bc08686c5124603b43e4804b01a6387c0038a07004e277409281eb036a057c031404b924656440f8807f009607440038063886a1f2491384c70eea12e425780ce80971f2405b40098002011c00e800f01961f2449180a10012012c028807b002a4dfc22f96548097028430880ff0f92163c49185051aba13440f18a35063e012a00ac9232b2207c49be80788013028430880ff12460024193895f03c607bc478804a80032234063888d09de0324023801d0a0604640768001137a0fac19780ab012a003c07f80cb01e60434335801501a6018c05c40cb83d6248c2c786dd1ddd03264468503018e003c00e80ed023200044de832f015613bc05c87cb016d02e659f813e816f009c00340a39f1a45da050c6110b1e248c38d8079063e032a04ec2651a2501fe491800926fe036a03ec7b30c5a4f2c1d940638b1e0322023c01d111a031c00780070087248c3e4858f004e032c0f582db064a004c390403d803a03fc007401d911a031c446803d001e018c446804301e6011c09d84ef01da04e408c800f007a1ecc39d8327003a001a023c88d018e2234007803d008e018e02d8006808f003c023800680b712543164047903e039403e8e9e8087003c671803d801e010c03f90af111a03b427780c701e6001c09d81190cea140c09c874f007a2a2c5448a8f15c6350c42f8a3304f20f941f88062807b140c39e813b023219d4055874f03ae0cb40b78133008e00f4086811100b638a2023c5950d6e062c0e0880d0fe6142405c8187008e19ba01ec28d003e00f41fe937f00920a5c4128100807b0a3404e803d063e0b7203fc043111a13bc06380f301da003c03f8007064e04ec08c867502721f2c3a7873d065a0074050810d01fa04440d5818b00b71094406805a803b00745458a8915c6429c498401d8d6e19d40c5801d101a075451740a18e7a0a3404e83e526fe07240b0821f0a961dd204ec28d003e00f478a82a105ba09bc1a18825062101fe09d81190cea02ac076800f0f96140c0a1832f07d6000449d8a7d14fe06fc544821f12b2035c7cb81d71b1e047c00187310fda393c0d7842900fd018e3ed83b70a7214f438085c30d6616442ca803c80b7007c91387f50fe6012408e82bf05460ff402d403d803e066c14d82a3068a00f2021c88d001e12340034031860e01c2007c88d001e0044014400f808622340638031111a0464031800e80872234063888d008602ac01880a50f520202021c0430109025e989851880cb18742c791e50282490c02883930ae63f4404e4053812e208c3664043911a001c446804309de2234018800f00a60464031c0650059014e44680a501561ca408680ed02322024029859b00c604fc115832d0342028204ec9230c3a490c2c7819523ca05047f881ef1f1a01440e694a080a7223408c80a5100e202439480310dfa03b400785bb0556043c281832f000229145448e5d0146018c09f822b1606109c49d89af0332014c0d185e50f11018e092803080a70464076850307d60cbc09c867d1f2606344d789cb03463b940a2859d0b3e0814215805280872234003888d09de003c01886090b4e223407680a5023204e449180dd0086018c3a1881f027e02742818fe123b2022498980790d9a006c9a084650e3d027611580011276109c4cb8a890ce206640c481ad029e1b2c17786388087003c018888d0232029406e880710121f6c07680ab0e52010c06080ed023204e42818143065e24ec53e8a77044a069c4e585a1025d010e05280ab0e52046440388090fb604e44618671029e155404e8503065a00941a9813f01be034c05b80430c6a26f4544818f020e18e205bc1a5035206847798a491512041c0ec85ee813b1ca40008a451512076405184270c721b2c0cc4031911a049c0188085911a031a018c085111a00c408680fd09de04ec076800f013a02940558007016e140c394810d01fa13bc09d8119027216ec40488070eba03545458a89136631046a182870b7e259c19681a106ae16442cd954d2c7a04da06ac185084a) (ReplayFast.packedGroup 6 0x4ec33384ef0d6e02ac138817702e2109c73385a30b422a2c5448c411a86201c83d8809029e15544e3863b04b640941bf809d0256128a009c00501060032004c005003a0024002801f01e6007449180ab014a1ca4277850302ee109c012813f0f520964009810d0b26077c0e1800307020e24036814101a5004e00280ab000e001405287a9084e1ca402580d309f227045248e8b101a248c2c7801722ee004a012c005000e013c00e892300da017c7c6895e803f001400e801f00130024003401f800a007406e810d025e034c155892309de02ac2818177003e047c4a08149151631040458080803f007406e80cd05560a2c0628062803b00ac002800d014a13bc055813b003a0094079801f0ea2043402383ae803f0014017801f008e027c04d810c804b0074012802f006201da017c005000d0096002801d051601cc04880e9000d0076002800d005604ec05580a50e5213bc2818177003a03cc012813f0f5209640208a8b15121d4444b81a71a863a2c3c48597005e20640d94025800a0034015813b01e619d40528729008a034c012808915162a245478ae31882069c6a18a3300b6201c404802f00ba1d6c34f89ff0b96096c05a8226811300140068675084e02947cb81d70312206c3bc85d90bde27fc0178a7d15022b8c6208a3321524bdc094812b0b961294113402f800a00340528807005d0096002800d005619d40528729004a201c0208a8b15122a3c44b81a71a8628cc0178e230d3e403c2f74041801a001401580a50e52201c01284271f2e075c0cc85ef0bb227b40178a7d112e069c37c95931b4900be002800d0056029402d802e803b00140bb85030276029427780ab003a04fc3d48259007e034c07a810d01fa3efc0b88a8b1882225c97b85e71b4900fe002800d005602943d4802504b2109c1c484f9037626f462088191a862a2c404880720f63e5c3cb401d801a00ac00281770a0604ec05284ef015609c400e810d01fa3efc082817115162a242cf8c411a86201c404907b0aaa15fc31d89c904b642a497b810b013900ae0028138801b0464002c00d000a065a006c00d000a02da006c02b0192022401f802b012a08d4030800d00820ebc2ca802b000a00fc03983b502a6223406a80b10d6e281c53b8a2d03062a6c10e8aa2808300fc020802a812b022404a802a81b71cfc06740b7a0262232034c0c90e7618b43d9881f060a3bc40bc87f30d563eb461d81668093011c0244009801201a405b405392460454030804f00a502de039801f03ea002204dc4250339025e21a81628113001498c400b8e86018404491d90015025601f8061000a01cc3df8091064e0c8407583431246026c1ee40878e86207c011d313004647641a18131016e025a03bc28b00e601840668095027a4a4403b40318b4e01cc074801f01b6246c07c8087057200c2087c061021e10d40b24053864e014c09a411588660afc08a409b9e5202ea04ac073051621da03bc74b022d0016002809501360602000c077000101b60368000827b0534000402380460002033c067000104de0a38000814f029c0004133851e0002071c0e3000104860908000826311fc00040eb81d60002007c00f049504be09e8000825b003c0ee411b9f92000208ac51b0001044e2288000807300e4000411182b60002087c2030001041e1ca800082030e3c00040ff8cb6000207dc341000103e67ba80008123024400040f7842e000207ad31b000103c6ae7800081df536400040ed9d9a0002073d39900010396499800081c3181400040df801e1c6206dc403000103663898000818b3f7c00040bb92c2000205bc0f7000102be07a8000815303c4000409f989e000204ec00f072d023e1b7800080e70cf4000406988020002030c3f90001013e1cc8000809b0e6c0004005812a01341d0800480930334000804f05223b7a004c013001100160008095000a06f40c04005812a0134002809500c2001404a807300910026000833d003e013c0044061a8d60aea024c09502360014057812c800b02540268005111202dc04a8068800b012404a8bd3012a22240478bc902ba00145e383af103e1d0c35b888d03aa285454484311785012604a804d009200fc1d78001067a0ab400f804f00260026148809f00120a5c07c404f8002007c0304049812a2f4c3eb809502360ebc000803f003e0184000803f003e0cf4148804f1eea246c6b78d750892066c0e987ef0fe20a6c054804880c30b0478a874b00c2100a047c001012a08e45e0404f800200fc1f284030b1600fc00f829702c221440cd8661101a1acc53c404780020a341fc833d026100fe01f802b00022234a3587bf009a03141c081bd009e0274976935f058618b4a79403f8002223406c8001005603244468381007e011c40f808e808f22341d78046811f000419387bf1c964e6406d808f099e316c355828314dd023e19387bf1c961d0c04780c901760ba47fd40bb80024e6405d8a6e81b700043df93f726be364431640a998660002047c00104c6023a022c045000100ae054840b00560002034d4a51795011e1c6817e807b0b4c0b9402180020c9c49185a70c121a74023803d00d2516cb1d88cf004207ac14282f08153000444680a901b300fc80940d7800218140358034815300040ad803f015103561c68b6a819f1f2479a408d8236))) (q (q (ReplayFast.packedGroup 5 0x34015813b01e619ac3e48ef1093e007c89b4009800a001c2468000800700140638005000e000c0248000800700140638005000e0014009880d0012000439e800309de010c0068005021a03cc2c9813b0cea38a43e48ebc8027000400180cd01250026000873d00060a2c06680c5026612d414d811b266d000e00280c7000a000c0238006800700140038005001a00ac281800301e60004088813f0e9e13bc05587db0e7a05dc12c8427002631340dd8a8907020e246a189cd01a6016c1f683b70a5a00d4004806b015203ec076807880270014000873d0006044409f84ef0156203440c881b01261fd43f9811d10de0a7c14b8027000a00ac00680e70a06109c0bb80f3051a02ac09d86750012034c27c89bd138631046a189cd1466003c83d817b1c461acc2e8807f13020214056816a8013013406b4003800a000403a80d3000a00040018049000d000e0028001022204fc1c480ab04b213bc2818177084e06ec2468002800300140638005014a13bc05580090026248c00d801d027e1ea401080f3002a04343628001023e000c00b80d31dea3ae473f4017800a04fc030804d03e211c4212928b1de90006002800d021a1b14079866b014a000406982771cfd000608a858f00c201cc491804d2012564409a80190aee15bc00087f2802b00240108013003600740028061002a014400386110196163c0308923022a015c00b8a350e46006426881ef00e2152c67c4021800a0024009801b003a008406680070b1e01cc49180651fb24d0408780a2804300140608006803b0014029800680370014006802b001202ac052872909de140c00d80f30cd6165400e810d0d8a05dc084814b1032206c5118809100e02cc0da401d800a007409f8009003603cc2ca8503002602ac052872909de109c12c81c307020e2403d80d2803b0494009401b800a0024277801b021a1b142cd8013025e02ac05287290185006e0028013025e034c28180ab014a1ca42778177084e006c09f87a909f227045248ef51d16047c40680be8037013c0104013801a00ac0028009014a13bc055813b002600741da807300c2006c07980b1140e29dc403880900a9006e002800d005604ec35b80a50e5203bc0698025027e1ea4018880d004604347618d670035008e3058022806327ac0c540238b4e00940308115004621ac3a480670202043c9488a3501c61fda012c061009e019c0118f8d086a027c0e280ba803b0014004813b09de1adc00e80f30b2a05c200fcae300350076002850309de002409d86b70156007409f817702e200fc2cd80d3021a039409b80d90a96079200ec00d0056001428180a50012) (ReplayFast.packedGroup 4 0x4ec33a803309de029400480d3002a043407e8e7f1ace003a00ac00500b20002004c0050056003400087bd000603cc09d8675006613bc091804d008a029c004810d01fa164c00781c71ace397c2f480d10982004c03080f109c2023a009c005001a164c33a850302ee3efc0d88a888013186414684d50131000e0008ce3000a049c00280c7001a001400180a500021ff4043811e800700140638003005a0002001c00d0002000c0468005000604fc09d850309de004c06980a502ee0024006802b0712109c35b8e6715162a246208d4306ee3954403880920f6094408185550ac21b943b087848007001400180c6802700140638013002200ba009c005001a03bc281812f02760134057800109de000c07b80130cce1adc7338a891a8654ac1d783e5103e16040894013800603bc004c005000200a440f806e800700140008121000d00060028127000a031c00280070026002400180010e7a005400b8f8d019e043a00bc92306a10056002800d00560184079866b0b2a01cc1da84ef02761adc0588a0714ee28b40c18aa30e06064406f4013800a031c0028007000a0004001800900261cf4277810d0d8a03cc2ca85030f923c4406d810702ee039c03880fb084e00e407083811d9e034a009c005000e0004013800509de00040018009000a)) (q (ReplayFast.packedGroup 3 0x3cc09d8675000200243d9873b09de002c08680fd0b263b2c0078ebd142a28bc57181c10396315c0c181e080170014000800901921ecc05c80070c5a207c05e800b1b21002600280c7000a0004014881f02aa0014006802b0052004427780a5100e20243fe800301e60024335859500021ddc09d86b7025a2b8c11b810d002600ec1da8a7700a9002600280c7000a005c069800301e600540868593001200cc27780010f7a00dc0b68019027e03fc1c480a1012e140c0bb842703b500660928008802f0024026858f2b2211d401e4015800a001c000828d11061d0c40f87f3053603ec43b4009800a0034015800301e6) (ReplayFast.packedGroup 1 0xa031c002800700060024000806900f9000e0008009074e0014015800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458733 : (runProg 6 (evenMask 217) (s2458733,get4 s2458733 0) p2458733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h32 h44 h54 h58 h59 h64 h91 h100 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458733 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u54 Z2760 54),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z798 1),Z3697,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1512,Z4138,Z1512,Z1512⟩,Z2219⟩,⟨⟨(R u7 Z296 7),(R u121 Z3037 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z979,Z3878,Z979,Z979⟩,(R u1 Z1650 1),Z2351⟩,⟨⟨Z474,Z3293,Z474,Z474⟩,⟨(R u71 Z1144 71),Z3961,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1848 100),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3446,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1375,Z4038,Z1375,Z1375⟩,(R u120 Z2040 120),Z2610⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2834 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3735,Z847,Z847⟩,⟨Z1532,Z4157,Z1532,Z1532⟩,Z2262⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3097,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1011,Z3903,Z1011,Z1011⟩,Z1698,Z2371⟩,⟨⟨(R Z526 u91 91),Z3309,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1200,Z3979,Z1200,Z1200⟩,Z1889,Z2485⟩,⟨⟨(R u70 Z670 70),Z3519,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1416,Z4057,Z1416,Z1416⟩,(R u57 Z2081 57),Z2645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2890 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3783,Z886,Z886⟩,(R Z1581 u91 91),Z2300⟩,⟨⟨(R u65 Z402 65),Z3158,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1048,Z3923,Z1048,Z1048⟩,Z1746,Z2392⟩,⟨⟨Z561,Z3339,Z561,Z561⟩,⟨(R u121 Z1252 121),Z3999,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1935 70),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z704 7),Z3577,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1452,(R Z4091 u32 32),Z1452,Z1452⟩,Z2126,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2925 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z925,Z3830,Z925,Z925⟩,Z1625,Z2329⟩,⟨⟨Z442,(R Z3237 u59 59),Z442,Z442⟩,⟨(R u70 Z1091 70),Z3941,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1827 100),Z2418⟩,⟨⟨Z583,Z3390,Z583,Z583⟩,⟨Z1306,Z4018,Z1306,Z1306⟩,(R u7 Z1977 7),(R u54 Z2560 54)⟩,⟨⟨(R Z760 u32 32),Z3633,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R Z1479 u125 125),Z4120,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2169 u122 122),(R u54 Z2704 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u54 Z2771 54),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3708,Z814,Z814⟩,⟨Z1517,Z4142,Z1517,Z1517⟩,Z2250⟩,⟨⟨(R u71 Z302 71),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z989,Z3882,Z989,Z989⟩,(R u1 Z1658 1),Z2357⟩,⟨⟨Z481,Z3297,Z481,Z481⟩,⟨(R u71 Z1152 71),Z3965,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1852,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3479,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1383 27),Z4042,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u100 Z2048 100),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2838 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z858,Z3749,Z858,Z858⟩,⟨Z1549,Z4165,Z1549,Z1549⟩,(R u100 Z2266 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3102 u122 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1022,Z3907,Z1022,Z1022⟩,(R Z1716 u36 36),Z2377⟩,⟨⟨Z530,Z3318,Z530,Z530⟩,⟨Z1210,Z3983,Z1210,Z1210⟩,(R Z1900 u69 69),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z677 70),Z3545,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1420,Z4062,Z1420,Z1420⟩,(R u121 Z2096 121),Z2651⟩⟩,⟨⟨⟨Z141,(R u120 Z2895 120),Z141,Z141⟩,⟨Z895,Z3789,Z895,Z895⟩,(R Z1585 u91 91),Z2304⟩,⟨⟨(R u65 Z409 65),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1056 u69 69),Z3927,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1769 u36 36),Z2396⟩,⟨⟨Z566,Z3353,Z566,Z566⟩,⟨Z1269,Z4003,Z1269,Z1269⟩,(R u70 Z1946 70),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z720 71),Z3586,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1456,(R Z4095 u32 32),Z1456,Z1456⟩,(R Z2142 u58 58),(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z945 u91 91),Z3839,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1629,Z2333⟩,⟨⟨Z451,Z3245,Z451,Z451⟩,⟨(R Z1105 u118 118),Z3945,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u100 Z1833 100),Z2422⟩,⟨⟨(R Z601 u5 5),Z3420,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1318 u122 122),Z4023,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1993 71),Z2583⟩,⟨⟨Z772,Z3644,Z772,Z772⟩,⟨Z1487,Z4124,Z1487,Z1487⟩,(R (R Z2191 u44 44) u59 59),Z2726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z828 65),Z3715,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1522,Z4147,Z1522,Z1522⟩,(R u100 Z2254 100)⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z994,Z3886,Z994,Z994⟩,(R u65 Z1676 65),Z2361⟩,⟨⟨Z496,(R u120 Z3301 120),Z496,Z496⟩,⟨Z1158,Z3969,Z1158,Z1158⟩,(R Z1874 u5 5),Z2470⟩,⟨⟨(R u6 Z647 6),Z3491,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z4047,Z1390,Z1390⟩,Z2064,Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2843,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3760,Z872,Z872⟩,(R Z1558 u32 32),Z2272⟩,⟨⟨(R u1 Z373 1),(R u57 Z3111 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,(R Z3913 u32 32),Z1032,Z1032⟩,Z1724,Z2381⟩,⟨⟨(R Z550 u44 44),Z3323,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1225 57),(R Z3989 u32 32),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1912 6),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z688 7),Z3564,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1425 u91 91),Z4081,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u121 Z2104 121),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨⟨Z188,(R u120 (R Z2906 u118 118) 120),Z188,Z188⟩,⟨(R u27 Z900 27),Z3806,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1616,Z2315⟩,⟨⟨Z421,(R (R (R Z3209 u118 118) u122 122) u125 125),Z421,Z421⟩,⟨(R u6 Z1069 6),Z3933,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1777 100),Z2409⟩,⟨⟨Z570,Z3376,Z570,Z570⟩,⟨Z1281,Z4009,Z1281,Z1281⟩,(R u7 Z1962 7),(R u54 Z2542 54)⟩,⟨⟨(R u71 Z727 71),Z3595,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1462,(R Z4100 u32 32),Z1462,Z1462⟩,Z2156,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2942 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z951,Z3861,Z951,Z951⟩,Z1636,Z2339⟩,⟨⟨Z459,Z3257,Z459,Z459⟩,⟨(R u7 Z1122 7),Z3951,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1839 100),Z2429⟩,⟨⟨Z612,Z3432,Z612,Z612⟩,⟨(R u27 Z1323 27),Z4027,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R u71 Z2000 71),(R Z2591 u122 122)⟩,⟨⟨Z784,Z3663,Z784,Z784⟩,⟨Z1499,Z4129,Z1499,Z1499⟩,(R Z2196 u59 59),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z3721,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1528,Z4152,Z1528,Z1528⟩,(R u100 Z2258 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3087,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z3898,Z1001,Z1001⟩,(R u65 Z1684 65),Z2366⟩,⟨⟨Z513,(R u120 Z3305 120),Z513,Z513⟩,⟨(R u120 Z1193 120),Z3975,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1881,Z2476⟩,⟨⟨(R u70 Z661 70),Z3510,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1412,Z4053,Z1412,Z1412⟩,(R u57 Z2074 57),Z2641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2847,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z3776,Z878,Z878⟩,Z1569,Z2283⟩,⟨⟨(R u1 Z385 1),(R u57 Z3118 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1039,Z3919,Z1039,Z1039⟩,(R u100 Z1731 100),Z2387⟩,⟨⟨Z554,Z3331,Z554,Z554⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3995,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u54 (R u6 Z1921 6) 54),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z697 7),Z3570,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1434,Z4085,Z1434,Z1434⟩,Z2112,Z2677⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2910 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u27 Z907 27),Z3820,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1620,(R Z2325 u125 125)⟩,⟨⟨Z433,(R (R Z3232 u59 59) u64 64),Z433,Z433⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3937,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1786,Z2413⟩,⟨⟨Z577,Z3384,Z577,Z577⟩,⟨(R Z1294 u58 58),Z4013,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1971 7),Z2551⟩,⟨⟨Z735,Z3606,Z735,Z735⟩,⟨Z1471,Z4115,Z1471,Z1471⟩,Z2165,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 Z3026 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z975,Z3874,Z975,Z975⟩,Z1640,Z2343⟩,⟨⟨Z468,(R Z3261 u125 125),Z468,Z468⟩,⟨(R u7 Z1129 7),Z3957,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1843 100),Z2433⟩,⟨⟨Z619,Z3439,Z619,Z619⟩,⟨(R (R u27 Z1345 27) u59 59),Z4032,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z2005,Z2601⟩,⟨⟨Z790,Z3689,Z790,Z790⟩,⟨Z1508,Z4133,Z1508,Z1508⟩,Z2211,(R (R Z2751 u118 118) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u54 Z2761 54),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3701,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1513,Z4139,Z1513,Z1513⟩,Z2220⟩,⟨⟨(R u7 Z297 7),(R u121 Z3039 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z980,Z3879,Z980,Z980⟩,(R u1 Z1653 1),Z2353⟩,⟨⟨(R u27 Z477 27),Z3294,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1146 71),Z3962,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1849 100),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z630 u69 69),Z3469,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1377 27),Z4039,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u100 Z2042 100),Z2613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2835 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z849,Z3737,Z849,Z849⟩,⟨Z1533,Z4159,Z1533,Z1533⟩,(R u100 Z2263 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3099 u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1013,Z3904,Z1013,Z1013⟩,Z1701,Z2372⟩,⟨⟨Z527,(R u120 Z3310 120),Z527,Z527⟩,⟨(R u120 Z1202 120),Z3980,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1890,Z2486⟩,⟨⟨(R u70 Z673 70),Z3521,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1417,Z4058,Z1417,Z1417⟩,(R u57 Z2083 57),Z2646⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2891 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z3784,Z889,Z889⟩,(R Z1582 u91 91),Z2301⟩,⟨⟨(R u65 Z403 65),(R u54 Z3178 54),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1051 u69 69),Z3924,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,Z2393⟩,⟨⟨Z562,Z3341,Z562,Z562⟩,⟨(R u121 Z1260 121),Z4000,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1938 70),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z706 7),Z3578,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1453,(R Z4092 u32 32),Z1453,Z1453⟩,(R (R Z2138 u44 44) u58 58),Z2682⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2926 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z928,Z3833,Z928,Z928⟩,Z1626,Z2330⟩,⟨⟨Z443,Z3242,Z443,Z443⟩,⟨(R u70 Z1095 70),Z3942,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1828 100),Z2419⟩,⟨⟨Z590,Z3412,Z590,Z590⟩,⟨Z1307,(R Z4019 u32 32),Z1307,Z1307⟩,(R u7 Z1978 7),(R Z2565 u58 58)⟩,⟨⟨(R Z763 u32 32),Z3635,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R Z1480 u125 125),Z4121,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2170,(R u54 Z2706 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u54 Z2776 54) u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3710,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1518,Z4144,Z1518,Z1518⟩,(R u100 Z2251 100)⟩,⟨⟨(R u71 Z303 71),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z3883,Z990,Z990⟩,(R u1 Z1659 1),Z2358⟩,⟨⟨(R u27 Z484 27),(R u120 Z3298 120),(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1153 71),Z3966,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,Z2462⟩,⟨⟨(R u6 Z641 6),Z3483,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1384 27),Z4043,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u120 (R u100 Z2049 100) 120),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2839 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z860,Z3756,Z860,Z860⟩,⟨Z1550,Z4166,Z1550,Z1550⟩,(R u100 Z2267 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3104 u122 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z3908,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1720 100),Z2378⟩,⟨⟨Z533,Z3319,Z533,Z533⟩,⟨Z1216,Z3984,Z1216,Z1216⟩,(R Z1901 u69 69),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z679 70),Z3546,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1421,(R Z4077 u32 32),Z1421,Z1421⟩,(R u121 Z2098 121),Z2656⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u120 Z2902 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z896,Z3792,Z896,Z896⟩,(R Z1586 u91 91),Z2306⟩,⟨⟨(R u65 Z411 65),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1057,Z3928,Z1057,Z1057⟩,(R u100 Z1773 100),Z2398⟩,⟨⟨Z567,Z3372,Z567,Z567⟩,⟨Z1274,Z4004,Z1274,Z1274⟩,(R u70 Z1949 70),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z721 71),Z3589,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1457,(R Z4096 u32 32),Z1457,Z1457⟩,(R (R Z2143 u44 44) u58 58),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2936 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z948 u91 91),Z3840,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1630,Z2335⟩,⟨⟨Z453,Z3247,Z453,Z453⟩,⟨Z1110,Z3946,Z1110,Z1110⟩,(R u100 Z1836 100),Z2424⟩,⟨⟨(R Z602 u5 5),Z3424,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1319 u122 122),Z4024,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1994 71),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z775,Z3645,Z775,Z775⟩,⟨Z1488,Z4125,Z1488,Z1488⟩,(R (R Z2193 u44 44) u59 59),Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2819,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3716,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1523,Z4148,Z1523,Z1523⟩,Z2255⟩,⟨⟨(R u71 Z311 71),Z3083,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z3895,Z998,Z998⟩,(R u65 Z1679 65),Z2362⟩,⟨⟨Z501,Z3302,Z501,Z501⟩,⟨Z1163,Z3970,Z1163,Z1163⟩,(R Z1875 u5 5),Z2471⟩,⟨⟨(R u6 Z650 6),Z3495,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1391,Z4049,Z1391,Z1391⟩,(R u57 Z2067 57),Z2638⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2844,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z3762,Z873,Z873⟩,Z1562,Z2276⟩,⟨⟨(R u1 Z376 1),(R u57 Z3112 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,(R Z3914 u32 32),Z1034,Z1034⟩,Z1725,Z2382⟩,⟨⟨(R Z551 u44 44),Z3325,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1226 57),(R Z3990 u32 32),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u54 (R u6 Z1915 6) 54),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z691 7),Z3566,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1426 u91 91),Z4082,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u121 Z2106 121),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 (R Z2907 u118 118) 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z902,Z3809,Z902,Z902⟩,Z1617,Z2317⟩,⟨⟨Z424,(R (R Z3210 u118 118) u122 122),Z424,Z424⟩,⟨(R u6 Z1071 6),Z3934,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1778 100),Z2410⟩,⟨⟨Z572,Z3378,Z572,Z572⟩,⟨(R Z1291 u58 58),Z4010,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1965 7),Z2544⟩,⟨⟨(R u71 Z729 71),Z3596,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1465,(R Z4101 u32 32),Z1465,Z1465⟩,Z2158,(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2943 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z966,Z3866,Z966,Z966⟩,Z1637,Z2340⟩,⟨⟨Z460,(R Z3258 u125 125),Z460,Z460⟩,⟨(R u7 Z1124 7),Z3952,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1840 100),Z2430⟩,⟨⟨Z613,Z3433,Z613,Z613⟩,⟨(R u27 Z1328 27),Z4029,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u71 Z2002 71),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z786,Z3665,Z786,Z786⟩,⟨Z1500,Z4130,Z1500,Z1500⟩,Z2201,(R (R Z2747 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z837 65),Z3722,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1529,Z4153,Z1529,Z1529⟩,Z2259⟩,⟨⟨Z315,Z3088,Z315,Z315⟩,⟨Z1002,Z3900,Z1002,Z1002⟩,(R u65 Z1685 65),Z2367⟩,⟨⟨(R Z521 u91 91),Z3306,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1194,Z3976,Z1194,Z1194⟩,Z1883,Z2482⟩,⟨⟨(R u70 Z664 70),Z3512,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1413,Z4054,Z1413,Z1413⟩,(R u57 Z2076 57),Z2642⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2849,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z3778,Z880,Z880⟩,Z1570,Z2289⟩,⟨⟨(R u1 Z386 1),(R u57 Z3122 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1041,Z3920,Z1041,Z1041⟩,(R u100 Z1733 100),Z2388⟩,⟨⟨Z556,Z3333,Z556,Z556⟩,⟨(R u57 Z1234 57),Z3996,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z700 7),Z3572,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1440,Z4087,Z1440,Z1440⟩,Z2117,(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 (R Z2911 u118 118) 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u27 Z913 27),Z3823,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1621,(R Z2326 u125 125)⟩,⟨⟨Z434,(R (R Z3233 u59 59) u64 64),Z434,Z434⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3938,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1789,Z2414⟩,⟨⟨Z578,Z3385,Z578,Z578⟩,⟨(R Z1295 u58 58),Z4014,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1973 7),(R u54 Z2553 54)⟩,⟨⟨Z739,Z3613,Z739,Z739⟩,⟨(R Z1476 u125 125),Z4116,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2166 u122 122),Z2700⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u121 Z3027 121),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z976,Z3875,Z976,Z976⟩,(R u1 Z1644 1),Z2345⟩,⟨⟨Z469,(R Z3263 u125 125),Z469,Z469⟩,⟨(R u7 Z1130 7),Z3958,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1844 100),Z2434⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨(R (R u27 Z1346 27) u59 59),Z4034,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z2011,Z2604⟩,⟨⟨Z791,Z3690,Z791,Z791⟩,⟨Z1509,Z4134,Z1509,Z1509⟩,Z2214,(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u54 Z2762 54),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3703,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1514,Z4140,Z1514,Z1514⟩,Z2221⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3050 u91 91),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z985,Z3880,Z985,Z985⟩,(R u1 Z1655 1),Z2354⟩,⟨⟨Z478,(R u120 Z3295 120),Z478,Z478⟩,⟨(R u71 Z1148 71),Z3963,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1850 100),(R Z2459 u64 64)⟩,⟨⟨Z633,Z3470,Z633,Z633⟩,⟨(R u27 Z1378 27),Z4040,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u120 (R u100 Z2043 100) 120),(R Z2615 u59 59)⟩⟩,⟨⟨⟨Z35,(R u120 Z2836 120),Z35,Z35⟩,⟨Z854,Z3739,Z854,Z854⟩,⟨Z1534,Z4160,Z1534,Z1534⟩,(R u100 Z2264 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3100 u122 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1017,Z3905,Z1017,Z1017⟩,Z1710,Z2374⟩,⟨⟨Z528,Z3313,Z528,Z528⟩,⟨(R u120 Z1204 120),Z3981,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1892,Z2487⟩,⟨⟨(R u70 Z674 70),Z3522,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1418,Z4060,Z1418,Z1418⟩,Z2086,Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2892 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z3786,Z892,Z892⟩,(R Z1583 u91 91),Z2302⟩,⟨⟨(R u65 Z405 65),(R (R Z3181 u58 58) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z3925,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,Z2394⟩,⟨⟨Z563,Z3351,Z563,Z563⟩,⟨(R u121 Z1261 121),Z4001,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1940 70),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z714 71),Z3579,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1454,(R Z4093 u32 32),Z1454,Z1454⟩,(R (R Z2140 u44 44) u58 58),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2927 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z931,Z3835,Z931,Z931⟩,Z1627,Z2331⟩,⟨⟨Z448,Z3243,Z448,Z448⟩,⟨(R u70 Z1097 70),Z3943,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1830 100),Z2420⟩,⟨⟨Z596,Z3415,Z596,Z596⟩,⟨Z1312,Z4021,Z1312,Z1312⟩,(R u71 Z1988 71),Z2570⟩,⟨⟨Z768,Z3641,Z768,Z768⟩,⟨Z1481,Z4122,Z1481,Z1481⟩,Z2181,(R u54 Z2707 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3712,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1519,Z4145,Z1519,Z1519⟩,Z2252⟩,⟨⟨(R u71 Z308 71),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z991,Z3884,Z991,Z991⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨(R u27 Z490 27),(R u120 Z3299 120),(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1155 71),Z3967,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,Z2464⟩,⟨⟨(R u6 Z642 6),Z3486,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1385 27),Z4045,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u120 Z2051 120),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2840 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z863,Z3758,Z863,Z863⟩,⟨(R u27 Z1552 27),Z4167,(R u27 Z1552 27),(R u27 Z1552 27)⟩,Z2268⟩,⟨⟨Z368,(R u57 Z3106 57),Z368,Z368⟩,⟨(R Z1027 u5 5),Z3911,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1721 100),Z2379⟩,⟨⟨Z539,Z3320,Z539,Z539⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3987,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1905,(R u57 Z2496 57)⟩,⟨⟨Z682,Z3550,Z682,Z682⟩,⟨(R Z1422 u91 91),Z4079,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u121 Z2100 121),Z2662⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u120 Z2903 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z897,Z3795,Z897,Z897⟩,Z1614,Z2307⟩,⟨⟨(R u65 Z412 65),(R (R Z3207 u122 122) u125 125),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1063 6),Z3929,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1774 100),Z2399⟩,⟨⟨Z568,Z3373,Z568,Z568⟩,⟨Z1275,Z4005,Z1275,Z1275⟩,(R Z1952 u118 118),Z2537⟩,⟨⟨(R u71 Z723 71),Z3591,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1459,(R Z4097 u32 32),Z1459,Z1459⟩,Z2144,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2937 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z949 u91 91),Z3841,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1634,Z2336⟩,⟨⟨Z454,Z3255,Z454,Z454⟩,⟨(R u7 Z1116 7),Z3947,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1837 100),Z2425⟩,⟨⟨Z609,Z3425,Z609,Z609⟩,⟨(R Z1320 u122 122),Z4025,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1997 71),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z777,Z3651,Z777,Z777⟩,⟨Z1490,Z4126,Z1490,Z1490⟩,(R (R Z2194 u44 44) u59 59),Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3718,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1525,Z4150,Z1525,Z1525⟩,Z2256⟩,⟨⟨(R u71 Z312 71),Z3085,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z3896,Z999,Z999⟩,(R u65 Z1681 65),Z2363⟩,⟨⟨Z504,Z3303,Z504,Z504⟩,⟨(R (R Z1187 u32 32) u56 56),Z3973,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1879,Z2472⟩,⟨⟨(R u6 Z651 6),Z3500,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1395,(R Z4050 u32 32),Z1395,Z1395⟩,(R u57 Z2070 57),Z2639⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2845,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3763,Z875,Z875⟩,Z1563,Z2277⟩,⟨⟨(R u1 Z377 1),(R u57 Z3116 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z3917,Z1035,Z1035⟩,Z1727,Z2383⟩,⟨⟨(R Z552 u44 44),Z3327,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3993,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1918 6),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z694 7),Z3568,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1428,Z4083,Z1428,Z1428⟩,(R u121 Z2107 121),Z2675⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 (R Z2908 u118 118) 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z903 27),Z3816,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1618,Z2320⟩,⟨⟨Z425,Z3211,Z425,Z425⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3935,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u100 Z1780 100),Z2411⟩,⟨⟨Z574,Z3380,Z574,Z574⟩,⟨(R Z1292 u58 58),Z4011,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1967 7),(R u54 Z2547 54)⟩,⟨⟨(R u71 Z730 71),Z3598,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1466,Z4113,Z1466,Z1466⟩,Z2161,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2944 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3868,Z972,Z972⟩,Z1638,Z2341⟩,⟨⟨Z463,(R Z3259 u125 125),Z463,Z463⟩,⟨(R u7 Z1126 7),(R Z3953 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1841 100),Z2431⟩,⟨⟨Z616,Z3434,Z616,Z616⟩,⟨(R u27 Z1334 27),Z4030,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u71 Z2003 71),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z787,Z3666,Z787,Z787⟩,⟨(R Z1502 u32 32),Z4131,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2203,(R (R Z2748 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2829 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3724,Z840,Z840⟩,⟨Z1530,Z4155,Z1530,Z1530⟩,(R u100 Z2260 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3095,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z3901,Z1003,Z1003⟩,Z1687,Z2368⟩,⟨⟨(R Z524 u91 91),(R u120 Z3307 120),(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u120 Z1196 120),Z3977,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1884,Z2483⟩,⟨⟨(R u70 Z667 70),Z3515,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1414,Z4055,Z1414,Z1414⟩,(R u57 Z2078 57),Z2643⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2850,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3780,Z882,Z882⟩,Z1575,Z2297⟩,⟨⟨(R u65 Z396 65),(R u57 Z3123 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1043,Z3921,Z1043,Z1043⟩,Z1736,Z2389⟩,⟨⟨Z557,Z3335,Z557,Z557⟩,⟨(R u121 Z1249 121),Z3997,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u54 (R u6 Z1924 6) 54),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z701 7),Z3574,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1450,Z4088,Z1450,Z1450⟩,Z2122,(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2923 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u27 Z916 27),Z3824,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1623,(R Z2327 u125 125)⟩,⟨⟨Z437,(R (R Z3234 u59 59) u64 64),Z437,Z437⟩,⟨(R u70 Z1086 70),Z3939,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1798,Z2415⟩,⟨⟨Z579,Z3386,Z579,Z579⟩,⟨Z1297,Z4015,Z1297,Z1297⟩,(R u7 Z1974 7),(R u54 Z2554 54)⟩,⟨⟨Z746,Z3620,Z746,Z746⟩,⟨(R Z1477 u125 125),Z4117,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2167 u122 122),(R u54 Z2701 54)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u121 Z3028 121),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z977,Z3876,Z977,Z977⟩,(R u1 Z1647 1),Z2346⟩,⟨⟨Z472,Z3291,Z472,Z472⟩,⟨(R u71 Z1139 71),Z3959,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1846 100),Z2435⟩,⟨⟨Z625,Z3443,Z625,Z625⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4035 u32 32),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R (R Z2034 u36 36) u56 56),Z2606⟩,⟨⟨Z792,Z3692,Z792,Z792⟩,⟨Z1510,Z4135,Z1510,Z1510⟩,Z2217,(R u54 Z2758 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u54 Z2770 54),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),Z3707,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1516,Z4141,Z1516,Z1516⟩,Z2222⟩,⟨⟨(R u71 Z301 71),Z3052,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z988,Z3881,Z988,Z988⟩,(R u1 Z1656 1),Z2356⟩,⟨⟨(R u27 Z480 27),Z3296,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1150 71),Z3964,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1851 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3472,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1379 27),Z4041,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u120 Z2045 120),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2837 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z3746,Z856,Z856⟩,⟨(R u27 Z1547 27),Z4161,(R u27 Z1547 27),(R u27 Z1547 27)⟩,Z2265⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3101 u122 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1019,Z3906,Z1019,Z1019⟩,(R Z1715 u36 36),Z2376⟩,⟨⟨Z529,Z3317,Z529,Z529⟩,⟨(R u120 Z1207 120),Z3982,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1895,Z2488⟩,⟨⟨(R u70 Z676 70),Z3524,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1419,Z4061,Z1419,Z1419⟩,(R u121 Z2093 121),Z2649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2893 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3787,Z894,Z894⟩,Z1584,Z2303⟩,⟨⟨(R u65 Z408 65),Z3200,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1055 u69 69),Z3926,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1768 u36 36),Z2395⟩,⟨⟨Z564,Z3352,Z564,Z564⟩,⟨(R Z1263 u91 91),Z4002,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1944 70),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z717 71),Z3582,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1455,(R Z4094 u32 32),Z1455,Z1455⟩,(R (R Z2141 u44 44) u58 58),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2928 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z937,Z3837,Z937,Z937⟩,Z1628,Z2332⟩,⟨⟨Z450,Z3244,Z450,Z450⟩,⟨(R u70 Z1100 70),Z3944,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1832 100),Z2421⟩,⟨⟨Z599,Z3417,Z599,Z599⟩,⟨(R Z1317 u122 122),Z4022,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1991 71),Z2571⟩,⟨⟨Z771,Z3642,Z771,Z771⟩,⟨Z1486,Z4123,Z1486,Z1486⟩,Z2185,Z2713⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2817,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3713,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1520,Z4146,Z1520,Z1520⟩,Z2253⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z3885,Z992,Z992⟩,(R u65 Z1673 65),Z2360⟩,⟨⟨(R u27 Z493 27),Z3300,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1156 71),Z3968,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2467⟩,⟨⟨(R u6 Z644 6),Z3488,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,Z4046,Z1389,Z1389⟩,(R u120 (R u100 Z2054 100) 120),Z2621⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2841 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3759,Z868,Z868⟩,(R u27 Z1553 27),(R u100 Z2269 100)⟩,⟨⟨(R u1 Z370 1),(R u57 Z3110 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1028 u5 5),Z3912,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1722 100),Z2380⟩,⟨⟨(R Z549 u44 44),Z3321,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1223 57),Z3988,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1909 6),(R u57 Z2497 57)⟩,⟨⟨Z686,Z3563,Z686,Z686⟩,⟨(R Z1423 u91 91),Z4080,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u121 Z2102 121),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u120 Z2905 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z898,Z3803,Z898,Z898⟩,Z1615,Z2311⟩,⟨⟨Z417,(R (R Z3208 u118 118) u125 125),Z417,Z417⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3930,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u100 Z1775 100),Z2401⟩,⟨⟨Z569,Z3375,Z569,Z569⟩,⟨Z1277,Z4006,Z1277,Z1277⟩,Z1958,Z2541⟩,⟨⟨(R u71 Z726 71),Z3593,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1460,(R Z4099 u32 32),Z1460,Z1460⟩,Z2154,Z2688⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2938 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z950 u91 91),Z3854,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1635,Z2337⟩,⟨⟨Z457,Z3256,Z457,Z457⟩,⟨(R u7 Z1120 7),Z3948,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1838 100),Z2427⟩,⟨⟨Z610,Z3427,Z610,Z610⟩,⟨(R Z1321 u122 122),Z4026,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1999 71),(R Z2590 u118 118)⟩,⟨⟨Z781,Z3661,Z781,Z781⟩,⟨Z1491,Z4127,Z1491,Z1491⟩,(R (R Z2195 u44 44) u59 59),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z834 65),Z3719,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1526,Z4151,Z1526,Z1526⟩,(R u100 Z2257 100)⟩,⟨⟨(R u71 Z313 71),Z3086,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z3897,Z1000,Z1000⟩,(R u65 Z1682 65),Z2365⟩,⟨⟨Z507,(R u120 Z3304 120),Z507,Z507⟩,⟨Z1191,Z3974,Z1191,Z1191⟩,Z1880,Z2473⟩,⟨⟨(R u6 Z653 6),Z3509,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1401 u32 32),Z4052,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u57 Z2072 57),Z2640⟩⟩,⟨⟨⟨Z88,Z2846,Z88,Z88⟩,⟨Z876,Z3775,Z876,Z876⟩,Z1564,Z2280⟩,⟨⟨(R u1 Z379 1),(R u57 Z3117 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z3918,Z1037,Z1037⟩,(R u100 Z1730 100),Z2385⟩,⟨⟨(R Z553 u44 44),Z3328,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3994,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1920 6),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z695 7),Z3569,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1431,Z4084,Z1431,Z1431⟩,(R u121 Z2109 121),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 (R Z2909 u118 118) 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z905,Z3817,Z905,Z905⟩,Z1619,(R Z2323 u125 125)⟩,⟨⟨Z431,Z3231,Z431,Z431⟩,⟨(R u6 Z1074 6),Z3936,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,Z2412⟩,⟨⟨Z575,Z3382,Z575,Z575⟩,⟨(R Z1293 u58 58),Z4012,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1968 7),(R u54 Z2548 54)⟩,⟨⟨(R u71 Z732 71),Z3602,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1468,Z4114,Z1468,Z1468⟩,(R Z2164 u122 122),(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3873,Z973,Z973⟩,Z1639,Z2342⟩,⟨⟨Z466,(R Z3260 u125 125),Z466,Z466⟩,⟨(R u7 Z1127 7),(R Z3954 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1842 100),Z2432⟩,⟨⟨Z618,Z3437,Z618,Z618⟩,⟨(R (R u27 Z1344 27) u59 59),Z4031,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z2004 71),Z2594⟩,⟨⟨Z789,Z3670,Z789,Z789⟩,⟨(R Z1505 u32 32),Z4132,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2206,(R (R Z2750 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2833 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3733,Z845,Z845⟩,⟨Z1531,Z4156,Z1531,Z1531⟩,Z2261⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3096,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z3902,Z1004,Z1004⟩,Z1693,Z2369⟩,⟨⟨(R Z525 u91 91),(R u120 Z3308 120),(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u120 Z1198 120),Z3978,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1886,Z2484⟩,⟨⟨(R u70 Z668 70),Z3517,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1415,Z4056,Z1415,Z1415⟩,(R u57 Z2080 57),Z2644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3782,Z884,Z884⟩,Z1576,Z2299⟩,⟨⟨(R u65 Z399 65),(R u57 Z3124 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1045,Z3922,Z1045,Z1045⟩,Z1744,Z2390⟩,⟨⟨Z560,Z3337,Z560,Z560⟩,⟨(R u121 Z1251 121),Z3998,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u54 (R u6 Z1925 6) 54),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z703 7),Z3575,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1451,Z4089,Z1451,Z1451⟩,Z2124,(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2924 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z921,Z3825,Z921,Z921⟩,Z1624,(R Z2328 u125 125)⟩,⟨⟨Z440,(R (R Z3236 u59 59) u64 64),Z440,Z440⟩,⟨(R u70 Z1089 70),Z3940,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1826 100),Z2416⟩,⟨⟨Z580,Z3388,Z580,Z580⟩,⟨Z1301,Z4016,Z1301,Z1301⟩,(R u7 Z1976 7),Z2557⟩,⟨⟨Z752,Z3632,Z752,Z752⟩,⟨(R Z1478 u125 125),Z4118,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2168 u122 122),(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z3036 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3877,Z978,Z978⟩,(R u1 Z1649 1),Z2348⟩,⟨⟨Z473,(R u120 Z3292 120),Z473,Z473⟩,⟨(R u71 Z1142 71),Z3960,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1847 100),Z2439⟩,⟨⟨(R Z627 u69 69),Z3445,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4037,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u100 Z2038 100),Z2607⟩,⟨⟨(R u1 Z795 1),Z3696,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1511,Z4137,Z1511,Z1511⟩,Z2218,(R u54 Z2759 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458733 ok2458733)
