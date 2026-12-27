import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304358772929) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 123159932829786) (lf 3154452519) (lf 3154452519)) (lf 140200551866551) (lf 139103322218701)) (node (node (lf 1204243) (lf 3227955) (lf 1204243) (lf 1204243)) (lf 7315234859) (lf 1630279) (lf 141302345474265)) (node (node (lf 119309428007063) (lf 17046741118) (lf 119309428007063) (lf 119309428007063)) (lf 8855301943827497320592) (lf 7315529805) (lf 129758144315562)) (node (node (lf 12819112095) (lf 128654135607336) (lf 12819112095) (lf 12819112095)) (lf 270248416591036442) (lf 6107586627) (lf 62129789599792))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 22542605918217) (lf 131957099724906) (lf 22542605918217) (lf 22542605918217)) (lf 292766964886405152) (lf 52232909938767)) (node (node (lf 1946361877) (lf 3195211) (lf 1946361877) (lf 1946361877)) (lf 15906218149) (lf 40136872591368) (lf 811043)) (node (node (lf 10404368998033204142098) (lf 15033171975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307680279) (lf 5436465227) (lf 139104127639757)) (node (node (lf 53330676293661) (lf 17047126142) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 47834259308566) (lf 9445818464107210014896))) (node (node (node (lf 79790579942186610048679940) (lf 3260687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289445) (lf 9445602264933595545776) (lf 123710025162911)) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (lf 12819243183) (lf 128107668906121) (lf 7449894951)) (node (node (lf 6241361947) (lf 1474577) (lf 6241361947) (lf 6241361947)) (lf 35737953558569) (lf 14966972615) (lf 8523751535)) (node (node (lf 1335331) (lf 125356808634426) (lf 1335331) (lf 1335331)) (lf 9298023808194401697948) (lf 1117015867454570648) (lf 17249018089))) (node (node (node (lf 9961593105864873607174) (lf 3195173) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082665643) (lf 111063963566275) (lf 53332689952801)) (node (node (lf 7896026205551422750854) (lf 13422362629) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 91880723694654925561987088) (lf 120410282221763) (lf 1117020815994978472)) (node (node (lf 14832345237) (lf 92369177608216) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 132506252353743) (lf 140203907735759)) (node (node (lf 55528357437477) (lf 117661166649416) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 120960977551514) (lf 69826371108926)))) (node (node (node (node (lf 1204357) (lf 141304224686273) (lf 1204357) (lf 1204357)) (node (lf 3691372583) (lf 139652607492186) (lf 3691372583) (lf 3691372583)) (lf 140200551833759) (lf 1135028616763637916)) (node (node (lf 1812127763) (lf 3309885) (lf 1812127763) (lf 1812127763)) (lf 4094009381) (lf 5839069255) (lf 9445746397716005191888)) (node (node (lf 7969714099905612644488) (lf 11275395112) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 14027432139) (lf 62129722712109)) (node (node (lf 14966579355) (lf 12215287862) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 6241689621) (lf 141303419363561))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 252227970163589156) (lf 136355548954736) (lf 252227970163589156) (lf 252227970163589156)) (lf 141300197744829) (lf 69825364451359)) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (lf 3288719403) (lf 128106595147973) (lf 59930162520133)) (node (node (lf 120407060603027) (lf 15704342535) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913945622) (lf 5302214727) (lf 132507057823917)) (node (node (lf 106113677910169) (lf 117659958689846) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 122609976533143) (lf 9445818463007429755056))) (node (node (node (lf 7379382255801213173892) (lf 3195157) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6789194545579406164104) (lf 9445602263833815416992) (lf 140202699612375)) (node (node (lf 84023517546408279781031942) (lf 3219847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452267) (lf 8560262138234951729288) (lf 7382777894)) (node (node (lf 4093878293) (lf 12482723857) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 1712209) (lf 69826572574767)) (node (node (lf 2886000675) (lf 16912957498) (lf 2886000675) (lf 2886000675)) (lf 35738356244535) (lf 52233044189259) (lf 141304224653533))) (node (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 6778560579) (lf 436900847076114464)) (node (node (lf 18143619751945) (lf 15033171973) (lf 18143619751945) (lf 18143619751945)) (lf 97318524526761) (lf 129206509461699) (lf 495455339820105802)) (node (node (lf 2214846487) (lf 105563317338136) (lf 2214846487) (lf 2214846487)) (lf 9150449853405433495704) (lf 132506252353737) (lf 1144046262788374734)) (node (node (lf 125905424130211) (lf 131954818023496) (lf 125905424130211) (lf 125905424130211)) (lf 96111964126363120197550110) (lf 53332555817037) (lf 140203773386943)))) (node (node (node (node (lf 1335431) (lf 9482770506747171700928) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 136354475212896) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751483038) (lf 53332690034767)) (node (node (lf 3025491222364862709779) (lf 3178821) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879686315) (lf 113812943986883) (lf 9445746397715736690848)) (node (node (lf 7969822190145161560200) (lf 12482723847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 14027432133) (lf 62129722662957)) (node (node (lf 8191210140627843104918) (lf 14362771542) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 50583038361620) (lf 141303419347177))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 139654620758136) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744801) (lf 105785658228184424664121374)) (node (node (lf 810733705035423876) (lf 3195229) (lf 810733705035423876) (lf 810733705035423876)) (lf 3154468903) (lf 114912455614601) (lf 59380406698020)) (node (node (lf 120409073901723) (lf 16644104312) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091735) (lf 7449862223) (lf 9298240007368016167084)) (node (node (lf 123705863938201) (lf 131953610063926) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021021) (lf 999917878962077846) (lf 6577340466))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (lf 8560118009301034123400) (lf 5570601027) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 11275378728) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715651750) (lf 58829979623499) (lf 132506789388489)) (node (node (lf 10805813403) (lf 15033171985) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 62128917192781) (lf 69826438324303)) (node (node (lf 6644129827) (lf 119859653066816) (lf 6644129827) (lf 6644129827)) (lf 35738356211759) (lf 423388398255423514) (lf 16980353213))) (node (node (node (lf 139273) (lf 3162411) (lf 139273) (lf 139273)) (lf 129205167022243) (lf 97926681079912863791333380) (lf 141302345490653)) (node (node (lf 88520954929301) (lf 15704342533) (lf 88520954929301) (lf 88520954929301)) (lf 132503030849705) (lf 1053955576194228418) (lf 486447590205374506)) (node (node (lf 4228112411) (lf 139648178307096) (lf 4228112411) (lf 4228112411)) (lf 33539064487979) (lf 8855446076609906933904) (lf 1144045712696787118)) (node (node (lf 125906229469349) (lf 119861129461846) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117051) (lf 6510321741) (lf 1153061708313116862)))) (node (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 819750800968704134) (lf 131956697071716) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356162593) (lf 69825498701911)) (node (node (lf 84672462880915) (lf 3227975) (lf 84672462880915) (lf 84672462880915)) (lf 11879686309) (lf 927851487757353094) (lf 6778806339)) (node (node (lf 50031738724379) (lf 13422362631) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 15906480325) (lf 132507057873101)) (node (node (lf 53328528793625) (lf 15704948842) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 52232641470487) (lf 132507057660081))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (lf 128104984289447) (lf 106115557105825) (lf 140202833862875)) (node (node (lf 47830836387863) (lf 3342687) (lf 47830836387863) (lf 47830836387863)) (lf 7449468967) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 981886983952629915) (lf 17046757502) (lf 981886983952629915) (lf 981886983952629915)) (lf 101167352037526) (lf 16040730831) (lf 1957999)) (node (node (lf 8264866511433774596240) (lf 105565599039546) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472877) (lf 119311441666201) (lf 2072757))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (lf 58827831894059) (lf 3615931174303144902723) (lf 9371954918370892693662)) (node (node (lf 118209782145171) (lf 12482723845) (lf 118209782145171) (lf 118209782145171)) (lf 35737416605737) (lf 12175328513094859710530) (lf 132506789159081)) (node (node (lf 10805813397) (lf 16107044881) (lf 10805813397) (lf 10805813397)) (lf 106115288719529) (lf 101553901350691461298487312) (lf 110621361578709332567638062)) (node (node (lf 93469629776035) (lf 131954281152576) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956063) (lf 122610245001371) (lf 8523726942))) (node (node (node (lf 1187977) (lf 3178801) (lf 1187977) (lf 1187977)) (lf 1417261) (lf 8412634141899923931268) (lf 141302345490641)) (node (node (lf 101715631349911) (lf 16644087928) (lf 101715631349911) (lf 101715631349911)) (lf 132504104607917) (lf 6241755211) (lf 131407411765419)) (node (node (lf 6375858207) (lf 109962437656616) (lf 6375858207) (lf 6375858207)) (lf 2287666513556575436826) (lf 679955) (lf 62129856716849)) (node (node (lf 8412526037914533249156) (lf 131955757547606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117039) (lf 139103322218715) (lf 141304359002337))))) (node (node (node (node (node (lf 548883) (lf 141304224751857) (lf 548883) (lf 548883)) (node (lf 3691323431) (lf 125358956118106) (lf 3691323431) (lf 3691323431)) (lf 140200551866543) (lf 139103322218653)) (node (node (lf 1543675923) (lf 3277107) (lf 1543675923) (lf 1543675923)) (lf 3288703013) (lf 47833655337027) (lf 123709890961569)) (node (node (lf 88520954912905) (lf 1105937) (lf 88520954912905) (lf 88520954912905)) (lf 3959873587) (lf 6241755205) (lf 130857655943338)) (node (node (lf 14966595743) (lf 131952670539816) (lf 14966595743) (lf 14966595743)) (lf 279255615845777434) (lf 6107586579) (lf 62129655382064))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 26940786663433) (lf 136355146301546) (lf 26940786663433) (lf 26940786663433)) (lf 106115691421881) (lf 69825364451415)) (node (node (lf 10182728842672787832836) (lf 3244363) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 15906349229) (lf 43985364631560) (lf 7181459523)) (node (node (lf 102815008792731) (lf 15033491552) (lf 102815008792731) (lf 102815008792731)) (lf 30239992635415) (lf 5436465223) (lf 139104127639725)) (node (node (lf 53330676293657) (lf 102266795671606) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 51682885550102) (lf 8892402629997261095088))) (node (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521160357) (lf 9445602264933595545760) (lf 140202833862863)) (node (node (lf 47832447049751) (lf 3342703) (lf 47832447049751) (lf 47832447049751)) (lf 16040468655) (lf 8560262142083443769540) (lf 6644359207)) (node (node (lf 2214830101) (lf 1474705) (lf 2214830101) (lf 2214830101)) (lf 35737953558553) (lf 16040714439) (lf 7584211023)) (node (node (lf 2617548835) (lf 128655343566906) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401632412) (lf 1117012018962432152) (lf 17249050861))) (node (node (node (lf 1302663) (lf 3227941) (lf 1302663) (lf 1302663)) (lf 129204361732267) (lf 1613893) (lf 53332555735073)) (node (node (lf 1253401) (lf 13422862408) (lf 1253401) (lf 1253401)) (lf 91882494582086001678942224) (lf 129206375243971) (lf 1925227)) (node (node (lf 14832607389) (lf 12080840728) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 123709085556937) (lf 140203907735727)) (node (node (lf 10773096719422698307588) (lf 123158724870216) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 69823216705567) (lf 122060489179290) (lf 141304358887647)))) (node (node (node (node (lf 1335429) (lf 141304224555201) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 125359358771296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084410014100092207262) (lf 1135030266232406172)) (node (node (lf 3422740499) (lf 3277119) (lf 3422740499) (lf 3422740499)) (lf 7315234853) (lf 5839052867) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576596) (lf 1474567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 13758980293) (lf 59930565189709)) (node (node (lf 12819095703) (lf 12483723322) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 6174687300) (lf 132507192074449))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 252224121671548936) (lf 16913399920) (lf 252224121671548936) (lf 252224121671548936)) (lf 141300197744825) (lf 69825364418639)) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (lf 3288719399) (lf 110514274869385) (lf 55531981545509)) (node (node (lf 120409073885339) (lf 15704580202) (lf 120409073885339) (lf 120409073885339)) (lf 252231819058266134) (lf 6375989323) (lf 139104396091597)) (node (node (lf 123705863954585) (lf 123157516910646) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 122060287959238) (lf 811091))) (node (node (node (lf 7379454313395251101828) (lf 3227925) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123428) (lf 1597507) (lf 122610245099679)) (node (node (lf 100615582834835) (lf 1089553) (lf 100615582834835) (lf 100615582834835)) (lf 12819226791) (lf 8560262142083443769480) (lf 6577242150)) (node (node (lf 6241361941) (lf 12885426193) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 62128917192783) (lf 8523735147)) (node (node (lf 3422871587) (lf 139650460008506) (lf 3422871587) (lf 3422871587)) (lf 35738356244527) (lf 423388948615282762) (lf 141304224522429))) (node (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (lf 102816082649251) (lf 5167980613) (lf 53332622835744)) (node (node (lf 252219172996694036) (lf 15033475168) (lf 252219172996694036) (lf 252219172996694036)) (lf 106114751783085) (lf 129207314800843) (lf 495455339820105770)) (node (node (lf 4228128799) (lf 128653061865496) (lf 4228128799) (lf 4228128799)) (lf 9150449853405299277976) (lf 8265082710607389065360) (lf 1144046262788374702)) (node (node (lf 99517413499043) (lf 136352864600136) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405495) (lf 53332555816989) (lf 140754603065566)))) (node (node (node (node (lf 1597575) (lf 9482770506747171569856) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 16913268832) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588483047582) (lf 69825498701915)) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (lf 11611234469) (lf 118210990497987) (lf 9445746396616225063072)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 12685058197) (lf 14832771277) (lf 13429734148749316948012)) (node (node (lf 1318945) (lf 14631207002) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 6174572564) (lf 132507057856721))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 92919941079177) (lf 17047715966) (lf 92919941079177) (lf 92919941079177)) (lf 106115557171377) (lf 105785658228184424395685918)) (node (node (lf 1237015) (lf 3342685) (lf 1237015) (lf 1237015)) (lf 4228243499) (lf 128107668906183) (lf 55531914428452)) (node (node (lf 120409073868947) (lf 2064391) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 14027448523) (lf 8855504637150434525356)) (node (node (lf 123708011454621) (lf 136351656640566) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 122060220711062) (lf 2072825))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (lf 8560118009301034107016) (lf 6644342851) (lf 140202699579551)) (node (node (lf 118209782161559) (lf 1474565) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 58829979639883) (lf 132506789388457)) (node (node (lf 10537361557) (lf 15033573472) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 62128917192777) (lf 69826438324271)) (node (node (lf 11208532131) (lf 123158187999296) (lf 11208532131) (lf 11208532131)) (lf 35738356211743) (lf 122610379350219) (lf 1153060608667254972))) (node (node (node (lf 270353) (lf 3195179) (lf 270353) (lf 270353)) (lf 837765199746654370) (lf 112713432342723) (lf 123710025212065)) (node (node (lf 84122774184073) (lf 15704563818) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607919) (lf 1053962173398221003) (lf 495454789460115498)) (node (node (lf 6375596059) (lf 12080971816) (lf 6375596059) (lf 6375596059)) (lf 33539064487963) (lf 712787) (lf 1974385)) (node (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372719) (lf 6510321693) (lf 1153061708313116862)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 819750800901554310) (lf 136354743648356) (lf 819750800901554310) (lf 819750800901554310)) (lf 292768064666533936) (lf 53332690001951)) (node (node (lf 1220629) (lf 3293511) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 963883583311200390) (lf 6778806307)) (node (node (lf 50031738740763) (lf 13422878792) (lf 50031738740763) (lf 50031738740763)) (lf 34638441930803) (lf 15906611405) (lf 132507057873069)) (node (node (lf 53330676293663) (lf 16107602032) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 47834326425623) (lf 141303419314385))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (lf 128105521160359) (lf 141300197695649) (lf 123710025195679)) (node (node (lf 47832447000599) (lf 3178861) (lf 47832447000599) (lf 47832447000599)) (lf 7449600047) (lf 128107668906181) (lf 15369543845)) (node (node (lf 1286173) (lf 10200743953) (lf 1286173) (lf 1286173)) (lf 855785096552431766) (lf 13893198023) (lf 7584211051)) (node (node (lf 8265006124671624773776) (lf 109963645616186) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472861) (lf 123709622395033) (lf 1876149))) (node (node (node (lf 1679533) (lf 3178785) (lf 1679533) (lf 1679533)) (lf 58827831861283) (lf 13356277955) (lf 1843297)) (node (node (lf 118209782210711) (lf 12483338298) (lf 118209782210711) (lf 118209782210711)) (lf 62125695672361) (lf 12175328519692063703115) (lf 136904835670185)) (node (node (lf 12684894365) (lf 2064401) (lf 12684894365) (lf 12684894365)) (lf 106115288719513) (lf 114912858317001) (lf 140203907735787)) (node (node (lf 1351717) (lf 136352327729216) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 122060556427466) (lf 8523726910))) (node (node (node (lf 1319057) (lf 3211569) (lf 1319057) (lf 1319057)) (lf 3288703019) (lf 1026930679425286276) (lf 123710025113761)) (node (node (lf 119307817394327) (lf 2064389) (lf 119307817394327) (lf 119307817394327)) (lf 132504104607913) (lf 7315497035) (lf 130857723322570)) (node (node (lf 3468267126628559306774) (lf 119858042454056) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 279256166205636650) (lf 6107619411) (lf 62129722499121)) (node (node (lf 8412526040113556504708) (lf 136353804124246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117023) (lf 123709890977949) (lf 141304359002305))))) (node (node (node (node (node (lf 548899) (lf 141304224751809) (lf 548899) (lf 548899)) (node (lf 3154436131) (lf 131956025983066) (lf 3154436131) (lf 3154436131)) (lf 140200551866527) (lf 1135030266232520908)) (node (node (lf 1812111379) (lf 3178813) (lf 1812111379) (lf 1812111379)) (lf 4094042157) (lf 4899528771) (lf 123709890896033)) (node (node (lf 119307817394325) (lf 10201653272) (lf 119307817394325) (lf 119307817394325)) (lf 3691405347) (lf 7315497029) (lf 1941613)) (node (node (lf 10671579287) (lf 16912810024) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 6241804357) (lf 132507192107241))) (node (node (node (lf 1122437) (lf 3293443) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 16913350762) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421873) (lf 52232909938719)) (node (node (lf 86321931657363) (lf 3293515) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486564) (lf 43985364615176) (lf 7181459491)) (node (node (lf 120407194837147) (lf 15301640199) (lf 120407194837147) (lf 120407194837147)) (lf 34638307581975) (lf 6376005711) (lf 139104396091621)) (node (node (lf 87045020344130017658339344) (lf 105565330604086) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 122610110881943) (lf 9445818464107209818288))) (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (lf 128104447385737) (lf 9445602264933595480224) (lf 140202833862815)) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11745452199) (lf 7969930299079227113608) (lf 7449665575)) (node (node (lf 4093911069) (lf 12214255633) (lf 4093911069) (lf 4093911069)) (lf 66524816023607) (lf 16040845519) (lf 7584210991)) (node (node (lf 2885984291) (lf 131953878499386) (lf 2885984291) (lf 2885984291)) (lf 9298023808193998979228) (lf 1117015867454455960) (lf 17249050845))) (node (node (node (lf 1433735) (lf 3309861) (lf 1433735) (lf 1433735)) (lf 102815948431523) (lf 4899512387) (lf 53332622934096)) (node (node (lf 18143619768341) (lf 14362001413) (lf 18143619768341) (lf 18143619768341)) (lf 91882494649641645491191824) (lf 129207314784459) (lf 61030211084363)) (node (node (lf 8117414157133615939732) (lf 100065759117336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 132505178579145) (lf 140203773485263)) (node (node (lf 95119098552483) (lf 125357748158536) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 1810525) (lf 141304358887615)))) (node (node (node (node (lf 1597573) (lf 141303419248833) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 128657893703776) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751548590) (lf 1826911)) (node (node (lf 5570224147) (lf 3309887) (lf 5570224147) (lf 5570224147)) (lf 7315365933) (lf 5839118407) (lf 9445746397716005191840)) (node (node (lf 7969822186296669536392) (lf 1474695) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11289668611578869858322) (lf 14832738507) (lf 59930565189677)) (node (node (lf 14966579351) (lf 12886376512) (lf 14966579351) (lf 14966579351)) (lf 104466222637226) (lf 6174687252) (lf 132507192074417))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 252227970163589128) (lf 139654083887216) (lf 252227970163589128) (lf 252227970163589128)) (lf 106115691323553) (lf 69825364418591)) (node (node (lf 702645114753925252) (lf 3244369) (lf 702645114753925252) (lf 702645114753925252)) (lf 4228259887) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 102815008776339) (lf 16107044871) (lf 102815008776339) (lf 102815008776339)) (lf 279253966913847318) (lf 6375989319) (lf 139104396091565)) (node (node (lf 123708011454623) (lf 125356540198966) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021045) (lf 122060287959190) (lf 811059))) (node (node (node (lf 368645) (lf 3277077) (lf 368645) (lf 368645)) (lf 8560081976655523119240) (lf 4765294659) (lf 140202699612367)) (node (node (lf 118207768879251) (lf 10201636888) (lf 118207768879251) (lf 118207768879251)) (lf 16040452263) (lf 8560262142083443753096) (lf 7382548518)) (node (node (lf 6241624093) (lf 13422362641) (lf 6241624093) (lf 6241624093)) (lf 66524816023593) (lf 53331750395977) (lf 7449960527)) (node (node (lf 6644097059) (lf 109964048269376) (lf 6644097059) (lf 6644097059)) (lf 35738356244511) (lf 423388948615282714) (lf 16980484317))) (node (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (lf 129204361715875) (lf 6778593349) (lf 53332488618016)) (node (node (lf 252219172996694024) (lf 15301640197) (lf 252219172996694024) (lf 252219172996694024)) (lf 132503030849709) (lf 129207314768067) (lf 4058770143806306730026)) (node (node (lf 6375612447) (lf 131951596797976) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 8855378520966094717072) (lf 1080995317913600174)) (node (node (lf 125906229436579) (lf 16913072200) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 6241869901) (lf 140754603065534)))) (node (node (node (node (lf 1335443) (lf 9482770504547611443392) (lf 1335443) (lf 1335443)) (node (lf 783718705347707014) (lf 139653010145376) (lf 783718705347707014) (lf 783718705347707014)) (lf 9371806279240076607646) (lf 53332690034719)) (node (node (lf 10403094675) (lf 3162439) (lf 10403094675) (lf 10403094675)) (lf 12684992683) (lf 118211393167559) (lf 827491)) (node (node (lf 17044376608787) (lf 12885426183) (lf 17044376608787) (lf 17044376608787)) (lf 12148056213) (lf 15906513101) (lf 132507057873125)) (node (node (lf 35736342749213) (lf 15033860192) (lf 35736342749213) (lf 35736342749213)) (lf 104466155389082) (lf 1761367) (lf 132507057856689))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 106115557171361) (lf 123710025195735)) (node (node (lf 30238247673875) (lf 3277151) (lf 30238247673875) (lf 30238247673875)) (lf 7449468971) (lf 119310502125705) (lf 59380406452260)) (node (node (lf 837756402579759250) (lf 2064519) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954168998) (lf 14027448519) (lf 9298226494919463764140)) (node (node (lf 123708011454617) (lf 16912924726) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138589) (lf 123709622509769) (lf 2039989))) (node (node (node (lf 9887797121271134814212) (lf 3195163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1400875) (lf 5033746499) (lf 8265145767599913156766)) (node (node (lf 100615985488019) (lf 1474693) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622121) (lf 58829979607107) (lf 128108474212521)) (node (node (lf 12684861595) (lf 15301640209) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 101553310987325458780586000) (lf 8523735119)) (node (node (lf 11476967587) (lf 125357211287616) (lf 11476967587) (lf 11476967587)) (lf 69823350956087) (lf 122610379350171) (lf 2089087))) (node (node (node (lf 401425) (lf 3244331) (lf 401425) (lf 401425)) (lf 1053937981860438178) (lf 125907571876035) (lf 141302345490649)) (node (node (lf 119307280507029) (lf 16107044869) (lf 119307280507029) (lf 119307280507029)) (lf 106114751766697) (lf 1679437) (lf 131407546245323)) (node (node (lf 4228112407) (lf 100066832859176) (lf 4228112407) (lf 4228112407)) (lf 34638576115755) (lf 745555) (lf 62129856946257)) (node (node (lf 6641602578041397330052) (lf 125358687682646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372703) (lf 12839366271999406604316) (lf 140203706269886)))) (node (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 16913301604) (lf 1384489) (lf 1384489)) (lf 292768064666533920) (lf 69825498701903)) (node (node (lf 1677893651) (lf 3342663) (lf 1677893651) (lf 1677893651)) (lf 15906250925) (lf 1646665) (lf 876643)) (node (node (lf 50031738707987) (lf 14362001415) (lf 50031738707987) (lf 50031738707987)) (lf 34638441930791) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 35736342732825) (lf 16644472952) (lf 35736342732825) (lf 35736342732825)) (lf 1423171021246398492) (lf 51682885648454) (lf 141303419314353))) (node (node (node (lf 1122313) (lf 3211535) (lf 1122313) (lf 1122313)) (lf 101716705222821) (lf 141300197630113) (lf 123710025162959)) (node (node (lf 30238650327059) (lf 3195245) (lf 30238650327059) (lf 30238650327059)) (lf 11879702699) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 1946378261) (lf 10201735192) (lf 1946378261) (lf 1946378261)) (lf 104465886920854) (lf 14966972619) (lf 69826572574827)) (node (node (lf 8265006124671624741008) (lf 117660227125306) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7084401006900703232156) (lf 136903761928345) (lf 138555109966004))) (node (node (node (lf 918828892453732484) (lf 3277089) (lf 918828892453732484) (lf 918828892453732484)) (lf 10994520702001000833058) (lf 13624713411) (lf 53332690051153)) (node (node (lf 6715326495144419672198) (lf 12885426181) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 62126769446957) (lf 120410416455883) (lf 1117024664621449416)) (node (node (lf 14832378013) (lf 2064529) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 123709085573321) (lf 132507192090831)) (node (node (lf 55528088969251) (lf 16913006656) (lf 55528088969251) (lf 55528088969251)) (lf 34638576148511) (lf 999920078253801626) (lf 8523595838))) (node (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (lf 3020251173) (lf 1026932878448541828) (lf 141302345490593)) (node (node (lf 101715094462601) (lf 2064517) (lf 101715094462601) (lf 101715094462601)) (lf 7084346957107568115856) (lf 5436448837) (lf 130857723322538)) (node (node (lf 10805829787) (lf 123156577386536) (lf 10805829787) (lf 10805829787)) (lf 279256166205636634) (lf 5839151171) (lf 62129789829200)) (node (node (lf 1368103) (lf 16913186902) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 139103053766861) (lf 141304358904033))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304224686305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3691307043) (lf 16913219674) (lf 3691307043) (lf 3691307043)) (lf 140200551833775) (lf 1135030266232520860)) (node (node (lf 3422724115) (lf 3277117) (lf 3422724115) (lf 3422724115)) (lf 7315267629) (lf 5302198343) (lf 141302345375905)) (node (node (lf 6789122479188201341064) (lf 11274616839) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405331) (lf 7315628109) (lf 62129722712165)) (node (node (lf 12819095707) (lf 139649252048936) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 5570600981) (lf 141303419363565))) (node (node (node (lf 1220741) (lf 3326211) (lf 1220741) (lf 1220741)) (node (lf 31338833158153) (lf 139653681234026) (lf 31338833158153) (lf 31338833158153)) (lf 106115691421857) (lf 69825364451407)) (node (node (lf 99516071190675) (lf 3342667) (lf 99516071190675) (lf 99516071190675)) (lf 1433647) (lf 119310502125765) (lf 1876069)) (node (node (lf 102814874558611) (lf 15301927012) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913945638) (lf 7449747535) (lf 132507057823949)) (node (node (lf 87046200935750735069642768) (lf 109963377180726) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472891) (lf 119311441649815) (lf 9445818464106941382832))) (node (node (node (lf 6198790635083801870468) (lf 3178773) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128105521225897) (lf 9445602264933327044768) (lf 122610245099727)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226795) (lf 8560226109437932765320) (lf 7382777926)) (node (node (lf 6241394717) (lf 12215001142) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 8781650092566125297862) (lf 69826572574799)) (node (node (lf 3422855203) (lf 136351925076026) (lf 3422855203) (lf 3422855203)) (lf 1564735) (lf 1794139) (lf 17249050813))) (node (node (node (lf 1695879) (lf 3162407) (lf 1695879) (lf 1695879)) (lf 129204227498147) (lf 5167947843) (lf 53332622934048)) (node (node (lf 18143619768329) (lf 14362386518) (lf 18143619768329) (lf 18143619768329)) (lf 91882494649641645356941328) (lf 120410416439491) (lf 61030076801067)) (node (node (lf 1302559) (lf 102264782405656) (lf 1302559) (lf 1302559)) (lf 9150449853405433594008) (lf 132506252353741) (lf 140203773485231)) (node (node (lf 99517145063587) (lf 128656283091016) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 6510321755) (lf 141304358756543)))) (node (node (node (node (lf 1204359) (lf 9482770506747171700960) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 131956428636256) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751548574) (lf 53332690034775)) (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (lf 3984766962290204688420) (lf 98530627489893313900199942) (lf 9445746397716005126304)) (node (node (lf 7969822190145161576584) (lf 12214919222) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685090997) (lf 15906480331) (lf 62129722662989)) (node (node (lf 14966841503) (lf 13423247432) (lf 14966841503) (lf 14966841503)) (lf 104466222637210) (lf 5503483924) (lf 141303419363537))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 252227970163572744) (lf 16913465464) (lf 252227970163572744) (lf 252227970163572744)) (lf 141300197744817) (lf 105784551419033653416149022)) (node (node (lf 810733704834072708) (lf 3342673) (lf 810733704834072708) (lf 810733704834072708)) (lf 7449485359) (lf 128107132035271) (lf 59380406698052)) (node (node (lf 120407194820755) (lf 16107233392) (lf 120407194820755) (lf 120407194820755)) (lf 279253416822489110) (lf 7449731143) (lf 9298240007368016167116)) (node (node (lf 106113677893785) (lf 128655075131446) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 118761685827734) (lf 679987))) (node (node (node (lf 368669) (lf 3162391) (lf 368669) (lf 368669)) (lf 8560118005452542083208) (lf 5033730115) (lf 140202699612319)) (node (node (lf 100615985504407) (lf 11274616837) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 1663051) (lf 136905372803301)) (node (node (lf 3394471143134332141588) (lf 14362001425) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 66524816023577) (lf 62127843418185) (lf 7449960495)) (node (node (lf 3422904355) (lf 117660629778496) (lf 3422904355) (lf 3422904355)) (lf 69823350956091) (lf 414381199000682522) (lf 16980484285))) (node (node (node (lf 927837191354318982) (lf 3326247) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167055019) (lf 6778626117) (lf 123710025212113)) (node (node (lf 252219172996677640) (lf 15301910628) (lf 252219172996677640) (lf 252219172996677640)) (lf 106114751783081) (lf 981897982156300482) (lf 495455339819909162)) (node (node (lf 2080595991) (lf 16912678936) (lf 2080595991) (lf 2080595991)) (lf 34638710399027) (lf 8855446076609906966672) (lf 1144046262788145326)) (node (node (lf 99517413531813) (lf 139651399532616) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 6241869853) (lf 140754602934462)))) (node (node (node (node (lf 1597587) (lf 9482761497348356702400) (lf 1597587) (lf 1597587)) (node (lf 819747502366670982) (lf 128658162139236) (lf 819747502366670982) (lf 819747502366670982)) (lf 1581121) (lf 53332690001999)) (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (lf 15906218155) (lf 118211393151171) (lf 7181475939)) (node (node (lf 32437539397651) (lf 12886007872) (lf 32437539397651) (lf 32437539397651)) (lf 846777897163456660) (lf 14832738501) (lf 139104396091627)) (node (node (lf 35736342749209) (lf 15302295652) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 52232641470535) (lf 141303419347153))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (lf 101716705222823) (lf 141300197728441) (lf 123710025195727)) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (lf 4228243495) (lf 128106595147913) (lf 15638241477)) (node (node (lf 981871590655615122) (lf 17046683655) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168982) (lf 14966989007) (lf 9298240007367613317292)) (node (node (lf 7084274890716363292816) (lf 139650191573046) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472885) (lf 123709622509721) (lf 2072805))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (lf 58827831877675) (lf 5570617411) (lf 9371954918371161129118)) (node (node (lf 118208171532435) (lf 12214902838) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446959) (lf 12175256455500821782594) (lf 136905372803273)) (node (node (lf 14832345243) (lf 15704342545) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 101553901283135817486237712) (lf 8523735087)) (node (node (lf 11476983971) (lf 128655746220096) (lf 11476983971) (lf 11476983971)) (lf 69823350956079) (lf 121510733373595) (lf 69826438225983))) (node (node (node (lf 663569) (lf 3309867) (lf 663569) (lf 663569)) (lf 1053944579064430763) (lf 918844288368394372) (lf 123710025179297)) (node (node (lf 88520954929289) (lf 16107217008) (lf 88520954929289) (lf 88520954929289)) (lf 132503030833321) (lf 5167996997) (lf 130307900137643)) (node (node (lf 6375596055) (lf 102265856147496) (lf 6375596055) (lf 6375596055)) (lf 34638576115739) (lf 680003) (lf 62129856946225)) (node (node (lf 8412490009117514285188) (lf 128657222615126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117047) (lf 123709890977997) (lf 141304359002353)))) (node (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 139653278580836) (lf 26940786663461) (lf 26940786663461)) (lf 292768064398032928) (lf 69825498701855)) (node (node (lf 1946329107) (lf 3162443) (lf 1946329107) (lf 1946329107)) (lf 12684992677) (lf 43985364631620) (lf 811075)) (node (node (lf 10404224882845128286226) (lf 14362402902) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680295) (lf 1695823) (lf 130307900350637)) (node (node (lf 53328528777241) (lf 2064564) (lf 53328528777241) (lf 53328528777241)) (lf 1423172670715166748) (lf 51682885648406) (lf 9445818464107210014928))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (lf 97318121808009) (lf 7121298999747529801888) (lf 140202833862871)) (node (node (lf 47830836371475) (lf 3342701) (lf 47830836371475) (lf 47830836371475)) (lf 11879702695) (lf 128107668971721) (lf 7449894983)) (node (node (lf 4093878299) (lf 11274616849) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 16040714443) (lf 62129856929871)) (node (node (lf 8265006124671490523280) (lf 123157785346106) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9298023808194401697964) (lf 1117015867454570696) (lf 2039929))) (node (node (node (lf 647199) (lf 3178789) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 13624729795) (lf 53332690051105)) (node (node (lf 7895918115861830975622) (lf 12885991488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 62126769446953) (lf 129206509478091) (lf 1117024664621449384)) (node (node (lf 12684861589) (lf 17046683665) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 132505178595529) (lf 132507192090799)) (node (node (lf 55528357404707) (lf 139650862661696) (lf 55528357404707) (lf 55528357404707)) (lf 69823216705591) (lf 122060556427418) (lf 69826371108926))) (node (node (node (lf 1712273) (lf 3195187) (lf 1712273) (lf 1712273)) (lf 4094009387) (lf 1026932878649892996) (lf 123709890961617)) (node (node (lf 119307280507017) (lf 17046683653) (lf 119307280507017) (lf 119307280507017)) (lf 8855234388183685070992) (lf 6241787981) (lf 1071986469458493610)) (node (node (lf 10805829783) (lf 125355600674856) (lf 10805829783) (lf 10805829783)) (lf 279256166205571098) (lf 5839151123) (lf 62129789829168)) (node (node (lf 2751782947) (lf 139652339056726) (lf 2751782947) (lf 2751782947)) (lf 105015911309471) (lf 139103053766813) (lf 141304358904001))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20da61ec6230af6167261dc7ab0d5d30e60c18446903b20740034c37816612042d8483185c20154418887a986b1a5436387b108ae123a619c26f071930c604a8153015d30be0ea81fa985b01140834c2b83ae0e32614c7390fe9309e10386a10d9130963098b7894a3155c5288060984709c41c64c218b6a307e30685aa983b19243fa4c1b85a607f41244c1588c6120460a4c1982fa05440dc4c1784aa2a02606cc0d0d8d30562a484c498271dfc0ed82d30491304624b85aa981f13a42304c0d8f561682605c80d0ad21e9a398c395071a055452f47278e521c9a397c72f00b61cc2604c879112b231c44a4c0786060f7c1be4c05948e1f6c207c3cf1349103620780690819300e24485a298030f9c5ffc62d0fb9180e300860300b92ff62f38613171d10de291859c885310dc214833497f7016402d83bc97f30fd4067833697ef14542b54bf58d2a2d0a5f9c30317e30f241934adb80722b6a5f7c76308061fb25f6c2f10ec61e9a5f5c575170d2fa620487ee97cf102432987ee97cb24c40374be3831616ca41dc8c710752f8622e84f097bf183c2ce4bdd868a0ca25edc7f50fd60fc440b4bd980c2031442088c110a52f5e200833c97ab11b424f4bd38e221ac25e8c1fd0d952d2e16f878292bb2d2c4ae4bcf8d3a1d2c5cc4b75802e025c5ba4bcd86ca10fa5e5c3c70fb52f2604b838e978f1f143f74bc5890216aa5e1c7390fb52f061ea8aa0977f12245dec553093d2eee30987d897730f3c3ed4bb789122baa5bbc70716ed0c9619286cc976b0ca453a8326907f20fc0304bb38ff62cb25d8c01702662dd25d7c57b17152eb6059859e97571a545ad4ba98f5a1b225d3c73b174b1a743634ba38f4a2e8639c87d8973f1dbc37d4b9d8e0a1aba5cdc6951733080c3644b978aa619925cac0d3021d2e4e2b98b46972312042624b8f8346199a5c6c5730b3d2e2e05d859e97130b7c3bf4b8788da162a5c2c5730b152e0e307866497031cf43ec4b7f8e721faa5bec5730b1906660cc866a96f715cc3d84b798e961f625bbc6970d612dd627885e296e70f3c5564b718e961b1a5b7c73d16db18643ec4b6b86060ca25b4c5530ef92d9e3a586c896cb0d4c2244b638c1a176a5b0c3c906512d7e2bf8b5d86161ec25adc2030d952d6634b870b08de1aba5abc4890b412d5618187b096a71a5c531c7070d5d2076464881c903f207c2348a62907b20f40304a5380aa294c4334b51817616825a7c2890506108227dc6f30dd613ec26b4b4d8e962c625a5c7b912852d263828a868f0b1e143e9482f905e015240dc3c70719206640d8818968f12242ce4b4587ee111a5a1c46d0d5d0f0622e850b08f90efe1e08057077d2a8e1dd8aa296830d6419a4b3f8366180c3464b3d8fd61fbc1fd8a7e9677146c02e86030e692ce628b8476966f145c23e4b358bc6176c2d980970bfe04d2599c5ad095a16ca598c17f03161112530c5ff14c12cbe29f85330f4d1fce1fc87630fe52cb61fb87ee96570d940da810e965316ec3484b2785f61102592c20d049d2c8e1078338964318f458fc4950b612c76307866696370f7c5644b1987aa1f6a58bc1fd06712c5655b88e496271864588c3d50fb9222e03083e9108223044454b0f83fa1b32586c69d161712243634ad78a4a2b5a584c35f15792a961af8aa4960f0bbc21f4845917220a6030882910892c161e38ac89607154c3354b018266178a57fca9d11d92bf630687dc95f7116c24c4af982660e52393c72700b92bde3aa87d895eb18743ef472b8e561ea2567c72b159d2bce1fb8aaa95e315cc577c6950f612bb63a08aeb8d2a1b1a574c48915cf1a543654ae58d2a1d043644ae387d60cda570c401071d2b7e3ab87da95bb07f419e4adb859601ba56cc61d0cd62b5e29387d895ab18343ec4ad38b6a16b2568c6350b592b3e396805c959b18fc3f74acb8fba14c43ed485591922152564c6190fb92b1e1d3838e958b1d043ec4ac3878e1f72560c59d0a5e1f6255fc7470fb12af617d844695770eb41c74ab78046007c55b4ab98d3a1b2255bc5730b1d2ad63238ab389d6178a558c7570fc12abe1f88a48955b184c3ee4aab86a60cda553c575154d2aa632585b2954f008c00f858e954b0bec2244aa387720172550c7410fb52a7e4698a9d0f7623b254ec695004600843594a9b8c9216ca54cc4870d8d21ae462886a952f18442a585e70cc92a56246859d0a621b1a44cc8c511312a4e34e87b0952315ec3108a8f891a1672546c4810d8d2a2e40085b50c7e1a42544c46d0d652a1e34a86b0950b15d43d842a98552097253fc54314fd2a0e138870295031a5c38386ea94ff0b3c0374a7d8d2e1bca53dc261072129e63b08a778fee1faa53ac0c30182290a539c4050ca61fd2538c1330bbd29be1f7838e94db12042a34a6b88d21aba534c0bb0651299e101832694cb1fa41c74a63903a001a530c5fd00b9297e37e87030546143c02e4a5d83b6076241ec83d14b70154418c81f1061296639d86c8903320640034a5789da1c0252ac00700aa2064529c8c7105d2946528883a913f227c528c8c71151293e391872100b929362758a4b8c9a176a524c3a1071d291e1ef87da948b139c2304a43840e0824520c00700c22074464883c947f20f40304a3d88ba1bea51dc35d021d28e606985ae946f262451ac3451319) (ReplayFast.packedGroup 6 0x20ec51f882f198211bc2c944678aee119c2c54ced82260df2641c3291886320c0634ceb95ae1992674c46d0d69339e3a089d899cb286439e8a1699c7275c39e89d899c31a5c4fb4cdf84ce1bf266ec19b0839336e0c1844499b3004c007803899af00fc1164cd5807e1292669c70f0aa21df2668c6970e161baa667c53d17c131c64d0899511a6242c4a0899f132631c4666c7b7132d332e14f81f498e3179c2ba86130b9a1f7408d83e106ee31c2664c73915a9331e3508a40998b1cf45234cc385a61e02660c5f30be2296a2c3c7ab0b0e1aca65fc741148d32f62408aec997715dc2bc8818995317c46544cb9879e1f7265bc20317ed32d63898055117d32ce39e877c9963034c2d64caf8d4632b62c087b0995708040ff8a40995315343324ca78e4a1e7a652c2df0835328e069833699430b7c3c04c9f9442154c4f34c9d8bce163264dc84b10ad32661ef8328992f15ec3d84c958d3a285a649c74b142d32461f183e11079323e411884c990f07841cc82d904ae321a646c7050d61047608e8a54991701dc039866a991311c4003889298e731cc08f4c878e1a0a3a642c70d11ad320e428883e9903069463fc82710b931f62f88c7b88de162a63cc30311dd31de41088a298eb264c307899098df1a646374c7390aa28fa638c5e70f6216342e685cb0d321a6c33280850a422902637c69b148131b62ba859e98d326341a68972985f25cc1a3898897f32fe46178a010c4627ca617c6130c3227c25fcca1513fe183c5044bf786060c9a5b3c6510ca6004a59fc5370a82132a57dc2710e612b1e2a8854b107925d605d85a2927324e44ba835112c924e61a4834712c124d622e85e092630d4401f822e925f060c0dc492b85920b340ec4927989a1bea491c06d0a7a1c0c46f8272923f00ec01b85ae92371a745b34909881e242248bc3cf07be2692207c7dd1206103a489c90313622e044d7490f8e761ba2486c189026924264dc8b111345241634b86ae92070f7c3ee4901943e261c5d589b691fb019c031865891f31e243c886fa80f31cec506404980f2012247bc0d9066d23ce02c813491df1a5410188eb8f621b2c2cdc59b0655239e37d88df0e6d238e276846091bf1bec14b870291b7068c1a5842086830c0c1e4834114cd235e0f08a86803723dc00d48d191ce243a466c8df1219232e46b8908919323f448248c791d6240a462c8f91191230648088c6917b23cc46248b791c62302458c8d51179229646688b6914323bc458488f91a2229203ec8db114101be1f58ac6806b232c4474025804a00d2014c02915f5012e15e807c809300940254047804a011a020c02500910076038801c805b01c4020401d805a0072020c02d0081004e009806e80230044037400f801e01ba00dc92f0035243e48f801a921b245c00d4909921e006a482c9350035240e491801a919324c400d48c79272006a462c92b0035230648d801a917b243400d48b7920a006a458c92700352296484801a9143244c00d488f9206006a032c0650035018e031801a807700ec00d40398072006a01ac0350035019e033801a806f00dc00d4055911e0152003c88f000d21be447886e80c322dc0304825916e209244dc8b71149220e45b889a906b230441a48279182209a411c8c1104520e64628838904323144104863918a218a428c8c510a1212e462884a905b2314416484191922102440c8c9117921fe46488b090e723244504871919221ca430c8c910c12126464884890cf231c438484f918e219a421c8c7109d0c36441830c908321fc186483991020c32030c84300c120d6420806080ab20e402a483390660152413c83500a9001e4138006904b209400348239046001a410c821000d29d60178a74948700c45214b3d80762cf259cc73b16192cde1ad8bf88fe71ffc3f9455590162cfa063c02f018d0b9603a82e485c701d417142e780ea0b9a0d2c0730349069e03981a685c301d417041e38042078a064c02f0191031601780c4841700c4105448f8066123a238c02308e1010e03b8554803b00740214041803a01022acc0770ab1155e03b85568147007c0514afb852630ba03ec07d18d101fe03f8bf68ae300ec57d402b80562ce22b7c02b166d15b603f8570893700ec24d44998076126223dc02b08f5012e01a804a8ad701fc2b542ff80fe15ba056c07f0ad9009e01380ac815f009c05742fd80fa0bfa0dbc07d05f901ee03d81b6837b01ec0de4047806a011a0dfc07b037d012601a8048855309ec15441b980f606e253fc03b14fd037601b80dc81bf00dc06f421980720862070c03701c111de01584768163009c058430180fa0c020ddc07b0375085e01c8216843700e410d42158072085223ec02b08f911e6015847888ff00ac23f41fb805207ea0fbc02903ed07e601481f883eb00a40fa4c1980f63062618c02718612f862858be0878300ac1e04c6b83ce07bc13a4c6985220c02633c1630c16016c1e24c65808a043a631c4eb0bb531862ad84c498bf1a3c34481b50b8531760d7844898b71e8429c87a898b301142654c578b6a16aa62ac0450221314e0a8844298a306241c74c4f8ace1a3a626c7190e360172625c269071920ee41d806098930a5c13a4c0d89123032623c6450fdd311639c860d0fe1310e15d82b9064d31061f38c3f8c3e1f7241bc055116e)) (q (ReplayFast.packedGroup 6 0x12a422d8478908b35d451f462f908a18ba6bac6990f6135ce34686930a6e02b26b8c575152535be1e78aa09adb22a40214d6b8c8218f466c4d698e0e1df26a1c0771a85359e1f088029acb11b45a94d638bca1c143e945558aaa17e46ad85df035a04d404b8ad09ac300cc01785a09abf1cf43ed4d5d905600726adc5f90c6a1a326acc04300aa22ba6abc835147e22d4317857514b635062358d238bda162a587c5b7196122165628cb913b1201636387ab0b39200e3a487da84432b144cd419f9342067c4cf8221100a26341e787db10060e064cd874113410b6e65c898c856b0d2c113c1a3083d08864cf89a11282242c469899512e6067c4ce838105b6263463483cf19722b2c3ed8ac90c1a187c4c8888512c60ad44c480d30b6612043db899708da2b9c113822109410ad61818329190615e40418089056a1632442c3cf0346348c20f839b07320b5451f8cc114b6153433642db933a26544b989411216234c20b880913360b6c3068619132222144b18aa10c1a0f1c1ef87d713120d6c06985b3067624c62408b0e910b26542a9849d01c600fc2e28bc509450b6e2a98ca9172e1f743ec85f31a821d1c64882db12620a2c3c14381933a26544cf89731342067c4c7838118d230bc1a888091aae258a1c0c98f132a267c4b989a1033e0e044b1888507be0f3c4c4898d1012355e4cd8ac50c1a18644c88bfd8b7232c2442c7dd159218344c885b9196222121c0c9951342250448588d312e6067c1c0898d079e2ff40d18d230fba2b2c564841f07360e6430f82d508ce28fc4148001000a0c2442a889d0242123c1c181d103921b2a1c0c99f12e6105c404899b158a1edc4cb8741148e334c3ed838105b633e6388877e870318744a0890b1a4e0f84309861f11a6119c52d81dd014233e41c04d558d4207fc3644d5388ba142c23c4d418fba1f6433583e307c21d1c0a38d409a470f3c6914d518aea172a6a7c3cb079a29026a6c5510a0a1df26a5c5750b151a8e35188208907120c6a24d498106031a6a3c87d05c21e026a2c57d0b39350e03a8780958f01dc5634d41991634cc3354d3f83fa2b9269ec5730b3934ee5628a2a9a73342c44b848e9a6f1bec3e485da9a6b34d42ed4c7f8bd634da0d2c6670cca05a40d2855118fd34de08c85cc89f3173427c85d09a6b06242f04d33834a20d442e4d3184260cd2697c5530efa1e0414382e09a5b1a843d842b587060df413f82b5198228fa695c45f0a761262694c2550df9349e1f183e1147d32661818c989a4b14242b54d23834610724a1c943001e004c00888b09a430394333416f82de02240904d1f855a08b2447c011111d347600888c48b47168c2ce808d0189346e041857f0b3d3466252894c9a2f15fc044859e9a27216409046e78dce097a560c62b15813446297859c99d718ac57b4c718c3a33aa0cfcc711342267c0cf87b3133930d634b8998910b32dc4c4481f93321cf44cd4587814203ba2c2c7411335067e4cf89411216234c4ca89730b0a33343ed87dd159214c4306861f1322067c4c68c69044e07740f08757073f20ec51f8cc11a1616342c5846f08d220bc04f881c844f250448588d319ea28fc67e822712c6068c20e839b073233bc04e8587103d089e442898e833f25cc2c28ac913221f74306819f03ba07841cf8351185e089c4b180d30b6616b424085b9131e11b4250439f8fba187c3ed85311282242c469839f12c61d5c233439f8fb61d5c56489910fba187c30687db0a62250448588d3147e3304442898f08da342c2c5419f882e25cc2c28ac913221f7430685c7033e0d44617896301a616b42dc8cfd131d067e56489910fba187c30687db0a62250448588d319ea0e7c67e898f110a258c65b8cf50c3e14c467c819f186922162dc85ad0166034c5b58988873f161c41d8a3f110a207c1858085013e0e7c1be4585933e250448588d3078e0f8c1ef83e1079e26244c687b7132e34444b18d1306a216140ee81e108cd344e4a188d50c3a2b5c3ec86650e721d1c3a885e51336266438b86fb09ca2a8c3e94467907628fc66084671a161632233c0a1013a20bc233881c8b0b267c1e7898d0f6e265c1ef898907c20f8c1e389411216234c2e38d131a22258c68b83810b0a2bdc61aca3f103e0c2c57745858f5615cc359819f0b0a33aa1c0c3e107be0f8c4a0890b11a6187430c87d7147e20a444e819f0b1e207c236830b1869067e41f8851147e21543d587af0af21ac406480eb033e33bc09082810701345e4a0890b11a602742c3881f147e345630e8af6903f1a643d886b30612207a34cc69b0d322072688c35b1a220cda689c3cf131a0f7c4c483e107c60f1c4a0890b11a60e5c1b78d1312c633e468a8aef0f561ac4359828d0b0a199c332814515ae33ba68ac0a1013a161c3d8869b0d322064442839f9a2a0e7a67cc61d0c3220ec51f883f110a214468a839f198205140a48cf90b1934561468a869a270d6c22082d3045207f419d8d118166034c67f89909a1f1d2c5064d0d890207f45734d0b8aee15e440e4d09907628fc41f8821105e33042334d0783ae09ca682c5e508c6162a681c57313fd34064ef83c9136d33fe30c8b8c99fb1a545444cfb88da163a67cc579019203aa67bc46d0b161eac5444cf5855e0ae41144cf388a61ec2678c7d30bbe33b61cb8cec99df) (ReplayFast.packedGroup 6 0x896674822509493c2e0ea81f6904f209c1ce4f09951a1312783c1db0b26026c18b4f0584e21bf2781c0b315353c06107833496d70f245b54eff9982162a77ec5d9071d3bee3ad87ff07e21fb261dcc3b0b153be600c847c9def11f42664ef58ff6102a779c69b03861ac2778c3f716813bbe383877e9ddb20642f9882e9dd71d5c3ed82b71db53ba634a86ae991b076c6464ee781be399a772c287051a1082771c5070a0219b2142c28505c53b8630f8edf87b21f7276ec1fd1db71a54364493192620cf276cc1d303ed3b5e388882e9dab184c5884ed38af6188c5a34ed18fba3b3e0ba859e9d9b0d141964d9985ae3662765c3c717853b260eb83949d8f1d2445cc3e50fb518c641488b90c6134462988d109d8b1eec36f4ec387ae2b7a760c62315893afe66487a48a4b1494298877c9d7b1c145fa4ebb89da176a75cc7b912853ade3b786fc9d6b0a1c20d423b867a08ec19b4eb382660e4a758c8ab0aad3abe09985e0861b208c1864ead8222043c04980e09d57155c3354da38996368c2664ea980c221b41054ea787d63a9c0a98a489d4f1eec02b83eb06a60c5c19a838d071e075c0a881f7046210fa752c2fb0f413a8e1dd8a4e9d430eb41c64e9f8e0e1ba22cdc7af0b353a764d189cb179e270a733ce6706713a6e13887009d330ea41d5805c900720a446142ad855a200a74bc64b025e177a74ac51b02c60172639c151026d294618487b082e3184c5dd858b08de11b46c187dd18e219940b882bb14a105062e885cb02e205046394e9387f61fba748c3f90fd9251e4a38011001e004c4654e8f90120bec3d44e8d8cbe1072745c9dd13922fc44da4e898ad220343494e878046008435a4e859c360c14410493d927a0044009800f114915462a885f11ce53a0e0d085f30ccd3a0639d89989b330b7441e4d45889a3512004c0091b3135ae0048d6a9b1700246c5471d80121c7266cc00919b12bee0048afa80cb002403248fd801223f2493c009124d018e0048062806f002401b40678012019a01cc0090071247e004891e8077002401d472780121c9a301c0090c051cc60048730989b00246264b3b80122cea567c009159d2a8e0048aa294c30024530405d8012017252fc00914bd293e0048a4e9cff0b4c1264e7d82aa04d273dc29304e539e631187d89cef05740dc4d8f8a4a363a73ac62d07b21f7a739c6190cc939be26d845899eb1a547368e6b19ea39ba738c5a10a5a167a735ca8711ae39aa737ccab147e08a41438a5a99eb080467a86c89cdb0784735c1dd14a939a61ac833a9ccf388419b4e658fee1fb2731c18501bd39862448bdf8af62f7a72fc0b30679396e05c8e5a9cbb046c1e6817a9cb718945c64df78c7237da72cc2d903c208a272bcadd0d91391601f8e44829f0674050814e9cab18a43ee4e5381b60cf2728c75b0fd937fe10a82cd1bfd393e221843f0f3a203a724c57b1c9139363a587da9c9715242634e498c46167a723cad70ab1391624284a09c8702cc0754e4188021fb271fc3d9107938f631187dc9c771fdc3f74e398af6183c2cf4e378ae62d5a71ac4eb0eba1bea719c5730b4138c62ed8e2f8a8a1bea716c7650c9a1fd2715c16b02da1f72714c7f50f121fba713c35b01a62b8a712c0d30b6e2b42711c33d06b6037a710c2cb0429387e3ff83f70fd9387615b8e1c94a7294c1054e1d8556106a70dc3070af21ec270cc5230ab1385e0e183269c2b19b429285569c2711b45a187ab0b1d3846234858a9c1f15d45774e0d8d8a1672705c40307193826141841a9c0f068420e4e058eb6205a701c26f0729380629686c69bff0b1437e4dfd859e104a6fdc26f08060e526fcc209064d37de3fe87ea9beb1f74565862e9be7183c5c54df18ea220ea6f7c3e7065205dc3ee4ded87ce02dc19448878c261f742e683c702260e3a413c827110d2c9e4048b269bd337a44644deb889e135a6f4c7b91161235634b87b0801b030c2cf400b86060caa004c8d5001a002c00487b9119137960988de50bc5379e32785da9bcb1be41ca4de387e237861d3838c9bbf0fc43f74ddd87420e326edc2c305f9376630687f4987f0f8c61f4b3d8ff62cf257ac74715e9051620f81450835375e3fc87ea9bab13f427f8b849ba7373c20e8dd1828e050c5be4dcf829a05245be4dcd8b7216b26e5c781083219b26e4c7471b8f18743ec4c4385ae310c3bf4abf8c562afa6bbc1b50d1a1a3c2dd8d769b8b08441f9833a9b870f9462187da9b830f541934dbf8f621aa42c54dbd836a111a6ddc64314f136e60c981069b6f32ec6dac85f03c536ce16f82289b631c5c37d4daf88de11a452a4dad8ae62e2a38fc187081519de24c85b2837f06fc03d867703021fba38ec71f0e3a01726d5c2030d3e0cac06088209b53016402b87349b4f12245a84da5891612345204da388b6126a6d0c38f052a0e526cfc17d0d15367615881c904b9366e1948d8d07a620ea4a9c4010719231e4a98011001e231a6ccc5df0bc6058c286805c9b2f00cc52d8d909b2b0adc5724d93830a03726c8c52d1b1f05e451f4d8d86520adc1954a598d3a29626c5c011002600da6c4c62715ed346603b80711a31361e31387d89b0b159c3494d838aea17326c0c2f90f4935fe0da84428aab18d42aa4d7d838a09f412f4d7b8a9e1df26bcc2d7083535de29980ac9aeb))) (q (q (ReplayFast.packedGroup 6 0xc0c64dc7b10d2e33344cf4c438632045444a864d132619444c8857b0c862654036818f0c1a2634205836d0b3e2e2c06080c31d06179c2c68c9b1b0528d64ae8115112a14f43f486fb0e0a237c3818651132219344c9857b0c862654036860d1282242c51a898908020fdc4c58e7b1a0e26344cf87b70e2e293c7968997009604ec3d6830b0bce2e4c2c586b1171e263c23784691cda258c4b9835d008a09225d6cbad067128d608a88950a7a1fa437d8651132219344c9857b1eda267428f860d078e310c51a83f113160c0c4cf8f2d8f6e31de5778996988715ec4a088d31216167c2ce899f0182030c24587b70e2e290c5da899713363b6c18287451b4922564cf8115031e250c7c689890806262c18187b7132e3dbc57741159eda26744cf87b7132e22547c689890d06263451a8c4318ee26643f587f90fee26544cd81151d021c1c2a5877c988722547c68989133e3db44ce898d146a31dc3f58c430fee266a63bc99f0f6e265c44a8f8d13121a541e3894111a6242c39c82cf0d8e250c240818b080a16cc4c58991060615cc54a8f2c912b267c3db89970a3e29e463b898d1f221fac3e18895022a1bec29d8f92822b266c4a088d31216266474081149f272574036806b18ee225418c840b133e29e47c887eb0ff226543e287c70f861edc4cb86fb0dfa29347a283c109be13a41c5826904e2264c02e88b10bce15d42c5858d08da026c4c78165013206f407b80fb098922564cf8a7913363e443f587f9132a1f143e18c77131a147c3db89970d2a2504469890b131210044c5889513321bec52684cf1326179c2ba85cb0b161ec42e7861508de11a4184830b0232206440e882f147e1c4416e87450efd225634a873b0e0e2ddc76d877f0dd63bcc15882dd11293e4663b898d133e29e44cd851f0f6e265c34a894111a6242c39c876513321c1c08a89890802262c5bb86eb04b2095c12d889597123b6c0f1820b109e217a08ac7070d2a2e645a9846f08da11a4543877f184e1b1c14182d703c6217c4328895107632ec40c8837091e030c08a8307013e024263bc99f14f2266c28f87b7132e1a54469890b0ff60fdc1f887eb1312262c39c876513321c1c1818e1b0f622d645a98e9f0dd615d42288deb04b631da7c6c409080e250a6dfc3031509310e7b6899d133e1fac3fc89950f8a1f0c3db8997078e2504469890b0df61bf42678255058e250c0b38187080a10242ef898b1312264c18183450bce15d43d88dbf06f6172c34d8c43073214941cf4f898406081c0f14f858d3a1ba27bdc1b50d213de602285c09eb31d843f54cf18db21ea23e8c2ed0f491a0e1fd83f9128519ce4ae87d10d06183433987d30e2e2b3c4cc81b30e96110c1e387e08ce7257430186730f330be422446838fa21a0c4ae8acf0f9a06cc347879908911a0e4ae87d10fa617e4301899305f211247c684410d061a141e38f870e7229fc2d589910c461f823e8c95d0f6e265c1d387d10f9e2a8c4c585671eb206b42138439086a1e9439c8f7919e2262476e833499e31edc4cb869506060f7c3d88cf11ef53de639c860d0a8a336419a898907be1f827acc95d074e262c55185670f9e1f443db89970d1e1a4c3068f590f4a1ce42a28f8508463b6c3f08f8903fa3de27c2c4471f1a0b3c4a14f5992ba2a8c2b387d10d261a3c1d3898b0f9e1edc4cb8f6d0d2a0bcc17d84331f1626442b98f591eea250c2a2853d1f0a147425d86e09f1f15cc5aa4f8d92ba06b422484470fa22a8c0c78c4e9ef30cf47bc4f7d8bca17e47be4f8b8c7a19044a14f898c1a02cc2d28b8d13213e1e4ae87cd1b02180a7c2c95d0f421e7c17c85670c062a8c3e94f83831602627c0c3e115bd34962998d249eff386c5214f7d8b163dee2ba89929ef30f7c4c4432f87be0c0c1974f77833e262a7bac18d031e0cda7b9c291036d19ee4ae867b036631343d24f7184222d027b7c5730aea264432489929edb1ed43d9899e9ed72d0c4c74f6981ae04bc04c4f6789022dc212fc1cf04bd3d964d08f638e9626627b0c6fd13313d7e31b89429ebb2de44cc4f5b9716258a7accb5513113d5e5fa898e9eab262c18189889ea714342784f518bc6176c0ab81349e9f015c3054f4d812e04d2791c95d0fde3c8c3f54f4b92ba003c6c54e819d02266a255c4ab096214727a4cf450bc6176c0ab8f478a26182a7a2c5330a120bfa7a1c489177b11b45de4f418782178c2ed81570a2e182a79fc21106693cf60dd81bd02b20114086473192ba09bc3984f3b880e3cd279cc6511e6f1d943f54f358ece1fb2799c2cf0ed93cc63288f2f892a16aa796c48b17693cae53a859e9e5325740088013001e2322793c49b1e4b1324265851108f93c8e0c58a7e9e4301141294f1f808a094266cc2cd0ed11dae06d85ac8ed3257466c46078ed201b43b546058c0a016430341a599160692742c7ad1d0939b60108e6c9b4b00cc6d24cab806232aa699c0731a653a7e34b8e9e924715144914b718d3a2dc26c7c0771b1d36460198d909b8b0d646e24d07858a341a73dc1d51cf5364e04b8d92919b2574008800f00262332731c0971cc52b6e4ae8ada99b3004466c4f1d946633fc4fe4f1b86a60fdc19a4f1997960cd278bc3df17ed3c5604d85929e27100419a4f1181a60d5c19c4f0f8e761df2786c0170269326e0518c9b023d) (ReplayFast.packedGroup 6 0x56c0dd4fc788021fd208bc63b022d3f163af82f10f453f0e15f82fc9be31d4c6f84fc186b62b8a7dfcbef0fda1d847a54fbd8b763c440698ca3166e2c8456d4fbb8f3a1e4415243b3876a0ecc02e4fb98bbe176c09584e500b9312e1d78c4a92cb3ee44b4834512c93ee61a7834913492e0e2f38b829f6f1d1c6c34fb584da00427d9c4270fd21a3a7d8c76d0fe93ebe1d283a300b93eb61d883af00b93eae39d89f89f530fac19a4eb5851a3ad2704c2891c113a8e3ae875f001d25764ae8ea29d2b257474a4b3d92ba2cf2004c95d001135ae4ae8d6a9b1725746c5471d92ba1c7257dc95d15f5249e4ae892680232574008400f92ba003a009c95d00252d9e4ae8b668e4f2574393460392ba180a626c95d18992cee4ae8b3a959f25745674aa392ba2a8a530c95d14c1011e4ae8046808325740204a7f92ba29fa02ec95d00b9297e4ae8a5e949f25745274fa78aee15e45214fa592ba0e341c78269025601725cac35d17293e8e14f81fa9f430d746514f9f8ffa2b3268ec95d002634725f2c95d0c9a193c5f24f9d8fda336419e4f9b945a0f544ec4f998d1a1a4428980ac9d33257474c43c382c60f0a7cbc2a305420c5a7cac95d149e1bf27c9c5ab0b6616e406e488f92ba004c4474f8b8a7e3df62f18a9b0bb63d860ab8bca98a3063c6284f5787aa1f7a7a6c7010df60b241394cf985ba33e203ec95d0022003c009807c9cf70f245dac3451769391e16382729aaf14ec22f84ee996717ec2ef4c8f803213a413a411792ba139402e85fb024a177a04fca5b103a027c08b809098df036419e41719776179c2ba874102e12f2e0c28f4c960b2504469890b078e04544d080b10a3e267c3db8997179614f429d8c6f132216ac582899909d6264c2ba87db0fba184c31489950b6a263c236858b0bde1a543ab8b4315120a2c6ab4c6f81622f2c08a89a1078e38f44c984eb1f292f2e5e5811513420f1c3ed87390df63e525e5c99f0f6e265c058851f022a26841e3894111a6242c3828c8f17961ce465989931c7a1f744c8860d0c2618a42d58547132a16d42db8561131e258c4cd8e13168602743a48c6e9967267c3e6811513420f1c57e85da979704545e589a0991f267c3e687050f6e265c058811513420f1c2a085db132638f44c884951ead2c1608a89a1078e3932058ce470e0a39ec08a89a1191e0f1c3ee86131326183458289910162062c0c38cb30b65391e058898f1ec2267a647cf6d1c8e1ef47c98c8e9c8f391c058898f1ec31edc5fa89969d97063c64d4e478e0a323e08a89a1078e1f743068c8f132626540588e7b0316061c72385df0b663e5c4c84e7b822a26841e387db0e72250c1638f989c8f061c659cd2b0bc5323e4ca80b1131e04544d083c71c7a1f6c3ee89910c1a323c4a1818b030216cc2408cb3133e1edc4cb846d17aa3df42a487750d1e201c4cd4cb3822a26841e387dd0c1a38f44c88c8f1286062c2d98481132a3e2c2db89630c521f6c56585750162263c4a0890b196622ac51f8749133e1edc4cb846d17aa162c27f8e46996702c44c788d31216267c3db89971c262d0c04e8698991f04544d083c70fba18a43ed8739159615d471e80b1131e2504469890b054e0b1c4cf87b7132e11b42c585ef1aae2fd4382870d1ec102c60588e7b1322323c5828995022a26841e38e3d13263db47cb8ecb030e250c1638f9b0f7a3e743e18afd12ba1c14344868d0a9215a40a8899b149e32cc4cc4f9d822a26841e38f989f3704544d083c71f263e6637e8f949d973b2c2ef4f97822a26841e38e3d132617e44cf4ecb822a26841e38afc816302c4647c1151d962682058cf6d191e1ef47c9811513420f1c3ee860d1cf6264458289950b7602c47cace4d133102c64ae8b05132a04544d083c71c7a264c37e86fb058e13b427289430316061c2ef85fb0162017404c82671161323e73d8991160a265408a89a1078e38f44c985f91f2a39344cc86fd058e250c6478c9a9f2b257408a89a1078e39ec4c88e3d13262c144ca85f90f863e544cc87db0fba1cf4306899b0bbe15a456781510d1d3e5638b899b022a26847c8c3c715413dbe0958392960b045458289a09e5b09a437e4e7b9ede16d44ca8f2d0b7239ec4b14f2d92ba3db408a89a1078e234c48582a7059e0b1c72689990dfa1c147c989970f7a2a1c38b8a4f133604ec3a087df0efe1df430f8283158d39ee7b785b5022a26841e38943031e062c2d98b330902129c2598bc3022a26841e38e4d13323db44ce8f2d132a3e443db8f930d7a1bf473d8aa107de266c409879e9f2304544d083c71c9a26647b689970f7a2bb44cd87170f3e1e8c40482d3044e26327b7cf911286063c7b74f91822a26841e382cf058e39344cc86fd1f223e4e08a89a1078e39344cc87151542266a7c8c11513420f1c72689991eda265c3de871713361d0457687df0902307a7c5c9431f163dbe0c585ac86e70dcc2e64f5f8c7a3cba78fc6d91e3d3cb61a78349131a0fd44c44ccd8692262264dc1870bbd323e0c78f5e98871edc4cf4a358bce2e3a44ac0a30b19045651a8999022a225432889910c9a264c2bd8643132a1834469890b1886262420083f71316263464d8c7f06120c2c4cf87b7132e179c5c2858d171e11a464780a2988728d44cc8115112a19444c8864d132615ec62183f11316)) (q (ReplayFast.packedGroup 6 0x63c2b780191246004a83bc9c9136a32dc4c24fe5859e3f92838c06d08292bf64e489b513ba0d044c2447780d6061c5f085e2881b108c28b84630782297481b856f08fe005c25d84bd08ee2bf42f187b32162063c3068a61081a004c208854520e240ce17c9092881b17e453082cf058242cc36f860d05820b1c1e39079081a2a8c15281db20ee40ca83cc2cb031e01b432c82c1078e16bc1989078a1671f143d250b1831e17943f387e90c92193400982c10f4a41465c2902e95fb108c2b7903707820f1c2318afd20a242be21183c10ade005c855c4770bc5419e5c289fc95fb005c23b85e3031e1f9c3f4864d00260b0464a87a514c511de0ab81870269108e35b90ab084611dc1e383c120ce3abc2ed90af0df61fa42a2801315f942be1678a3d00c942ae35b90aaa15b318c00750ab884611dc1e09067214e42a449185daa1530f047d150a7859e1bea211c6b708452bf657e88c0a12329c484885daa14b003c29e8eaea14728944da8bcf1309421e4c8898b1312421c4cc4e9d9d3a25da40fc81f134142865e585dca13f27bc5c989fe92cf415c4de8b8b12cd42764e789cd1672276284dc1090662044284cce4d13ad425e036840aa12b204c3d286dca1232f8422e8066923f191c009800f123d420604b80dea0ff1d2c5125035897214442b54423a06a108a839cb9313f523f648f88fca0ab41cc3e94f0d801e006a211c4231e1a0f041e39080a0a72d4c00d4f0d8782419c5258f288847108c1e083c70806176c81a905088470f04833903708c6108c83f90550822414c78685db0c1a15148489071878e41c2848c809212610943e950558782419c82a507f8782419c1e3907f210341442ed507f878241565258fa38bc23c36009800f11e611f2211d03714ba0f0423b806d00d20b3c16582c10bc2176c82a84bb097a4204786909107e6424c7d186590f66108a7d1c80b0fa6109c34944238dbe41fc3dc87d31f46108c124507f885610c483f509390121e92848c069078211dc2f090810bb63c3420690550976183416082cf00da40dc52e83c708c641c483187a50db2201c32c85af06622f2c02b815503ee0c5c5824f0d80d20fe43f38bfb8fa61ee45fd81551e1a11f2840c3c10bb64204841508f83b60922831c09520c54236306908b878e413a844c9c9144a26d44fe9087860642162b98a92a107118c818508185820b3c81b90810f4941fe2d7809720fe364a840c3c70fce414283fd063022141e6124904983b6412282ac47b08fe005c47950378972144423f4a5d8952116c23d46b9a0f2287223bd0370032415452e86b920f641fc0088131031e17745f084e504e211dc37e86d10edd41fe165907d84d6076283dc403080a004252ed055206e118c1e08a5d0bb541e65128707145529760c78011080609ac56d8a5ca0ef32543598c930fbd41d61c387d2a0e70e1c2f050718fba41be50f8a2716a628b252ec3c71d3629748245033943e40cc51350558d6e4152836c7dd0fb61d0481e506b859e0b1c37e5055803211f41e0805920a941a640687a4a097412c5185049992a1acc8248a1ea0ab4154833c18f030e177282ac01520a9419620484070021418e0a98134a0c3067c4e450378d6e40da82fc57313f141765158a25130a26d482dc73b20b31a745cc4fcb87ee3f2a82bc573137940de81b806b0782005400c847d00b2415609a85e0a0a70f042f050518c1a413e3ee8a32a09b285c4fa89e509122dc2825ce4d1445412664a87db0d66324a821c7fd0d1140de81b80192086411636b86cf08f5410e35b90370032118c23e83c108f6016c28886d91d36325403683c70bc2176c1c5860d0c6e19342a2904303b2076c3ee9044a08f1acc50e50458d66287a821c21907d640d4820c1b710261e9281fca3313fa18645095039a07227d281eca2d13f2186450749e9891227a2531ca2b144a298c50e4c958d2a325281bc6b7206d40ee4fd8619142140de23183c1206d40e630c8a0aa06f3a6c81890358f722c12819c6970d6540c65158a2516a62872817c9f513f22d4c4fb502d9322266c4cc8b39131d40ae1e085daa053266c4cc8b53132d409e35b847ca04b0ec402e4b5196a2028a811ca43064d408602e901f89ca249a80ec6fd0e32313480dce991edd40660c2809701c1405e4068f7aa02b0f6c1ee8a3ea02708043a786c89fc700447f14d85901a3612808c2ef201f0fcc223500d8eba1d7c7a5500b88e6131c804c50908c1401e034806b0ed92ca62b48b2881af035c2d9500583de0c5a08ec119023932961a68ca4a0070f04263500181960daa7ffc4090c8a1fd27fec189072a314414a82749ff7034c2db85b1159a1fac2048a7e9ff3034c1ad833a9fef1d8c7324ff584220cf27f9c4070812004a7f8c21106753fbe17782489fbf3f7c3298fee81ab102406a833c9fdf3f7c328800e9ca710247294fed81b60fd419e4feb913220ca7f4c3eb071d3f9e55187d29fcb0b043d24fe3801e004c4604fe18a8a063c16780108b0f06742c34fdf81b216ca7eec3f515b60d4c1f98f4b06710a763d3879f053a06da7edc86310653f662768f4c9faf004c007801111a1032604180c89fab0e6c5634fd3876a06e27e8c8170fdd38662508e1909490c06128824f05320c027e7c7650fe93f361aa8f3e9f97205c3f54b6796ce16ca7e4c317020e) (q (ReplayFast.packedGroup 6 0x1b7c8ad88c91d36079c303907922b9457e098863b0bb9457683e820d1e51456e31c85daa0fb41f4008504b9366276c1ea904aa2b3275c4d783d50839410e31c9042a2af1d6c81051558df644343b751538d6e0f028a8cc932215453e4cd8cbf1311452e4b98b9913112e7e8868e31173d428685085ac88ef452c3d98476a29b25fc4ea83411359452e23b91498f6a267a23bc6b708ed451e5c289cea28b27f44f68b0d14492efe4fe8a2b14262efc4f651438c6a176a8a0cbb9131944fe0ba8a3ea27b2c2c4c7513b93760f3c4e65139a0fe1f62896c7691e960cea489c913225a270a89bc097006d44d60cf89be9a0334044e5512f831a44ba899c3d5137144c681d8a30a25f06142ee5105a20a1f62896cb81138938c62758e30a257098c894c2eb0549449e7da90aea24b00dc01c8e689c5f13ac7175123937e18644de4fe3919a01f465c8fe2a1fb01ac87e864b0bbd448688f863b21fa177a88fc4eb0c6e176a857c6fd19b242bc3b7511d8bbe17843268be092d727dc5c5896aa2371e04143877ca233193c2068e28a213003c0949108a22f1d6c3f84c5382aa314a88ac239087d444e2448b5aa223084c19e510f95722892883ca59141909ce02b812900ca09ca87bcc8b12a143a6220844506ca3062869c6b30d5e1c447edcfdb03c540ae4ec83c91361259e2c7814b0b1511de2b7847700d634d45f084e5204d11e60608da4881f11e420789ff136e36b44b8447992ce268a23bc47908ed024e049803688f315bc1e090e90bb511de23c856f2056183423b840d08c61b7c1e085e121e6118c326864921021ee47aa8c951b3f2dec8174479a20e15bc869863b08f2177c25d84b91b3d434e87b910721a618dc79483c1221b1bec1648700a217270452389aca21343ec02e5107a1ee43a47a051058e8226c448189c4a203098c8808064a20709cc37e50e98ade11f41e0805900b643a2880c20d03b143fe0f281d8a1fb01a43b790e4a1f71d9c87cc2630df943de23b9082a1eb183487a5081a1021b5a87ac46321e741bc878c4230fb142061088335067a0d7484050ef8fea439c2ed50ed90221a3c0be807aa1cf14fc5f050a993720f544d14e658eb6399223bc56f21ce11dc876875f0eba42a2876d0e308ed43ae7da86fca1d3178448680151e99439e1e08d34a1c334d4272806921ca177c0c6863b0132438482050e5824a04bc870805ca0030cf419a9001006d438e1e086faa1c3337c03150df93fa2d1c4f64bfb879226d25d1c337066a00dc1098f4a88ef11dc2068463174615bc815847b097612e436c8c9508fa0f0402c85e1121a2f2c0c4808121be201c34987d317f61ee421a83370ce6261a86fcba308f611dc36c87b91eed261e4af88ff126e287c4e58a31130e26dc1818203068e1ec4359857712023b6c19381dd103a14bc80a50db8f72067a5d1c47721a6436c23d84b90ade18ec31b8a3317c211f42f080590c1a379c86e880d05e62e8a86ed04f16f23e8a86dd0d308ee103423d84bb095212e436c90d50ade11f41e085e100b2016c4868bcb031200542d7865900da151410a904106760d4c7bb50d5a1aa28ca86cd0b70b1d435e4e483df136943564e48a25136a1d2c52350d38ade40aa867c9c1079e275223ccd5308f2432e28b85daa18b2f2c11d509b93920f3c4ee4fa393860f3c4eb4477881a11dc2b78e291fee0f04327864d1f4511de23d84b908ee1b64206891f0ffe38a4776876320ef0bcc3d24eed8c9a193c7944de7801e04d248fc9c9145e26144da89dd068e0f2483b4477881a38a4327864d08ee3fdc36bc7691e960cf223bc40d08f61b6425d84a9218e3254231856f08fa0f046f385db0bc2016427a8639026a2f2c040833d03fa287447d893312b6284c4c289fd208e2b9c5c281e103ba122c776440d8d6e1032211c7410e962882206c40d218a247c23b84230a2e118c23f86d70f6640c283cc6370a8d1b3e36786d708f111de35b84769dcf0b1c16082a488ef10348628477123f1174380906b147a0e2c2f1818f20f111de211851708fe12ec81b8ee7218a116c22e840d0bca118c23b909b2196181c48f9051219e0fb400986470a8d433e53083af08260b1c2d585d50725247e1fe891f20a1432e8639050a1373b9c841508d880619340094ee7a18a11742068423211a2984773904984d21c02773d08d081a108c53083af0bfe17e428b847f0db212f425d9037218a116c22e801908c611dc77383ed2066004c3dc854503f2178c1c590d29dcf0ebc86790492196104c00c801707fe06ec3dc80af21360dac7735049878e0b1c1609049054942362118517081a431422e845b206e433c1e38463211a3d042f185fb02620e2c1c3805d14ae4124869cfbb054a3f943c690d18a8e004a846c40d218a117422d9037211a433e2018405002619343b08546a19b1b4c36c847888ef063c23b4ce199c227d2865c91f0826062c0c785b0923f0ffc2d586470022247a864c649218e29fc3f550c78c9216aa862c42321871adc2b750c1a0d609a437e870109d61dba85fc18b1e9542f639d8b88881b1adc20647e98ba61fa437d50bb868e299a855c01709da42aa85cc5fb00b942de2b989fca16b26247b18a46a0e301ac83850b3859e1faa858c19f20ae162a857c1d900c93dee4008f7aa0f31514009440d881a108c85785d3214e) (ReplayFast.packedGroup 6 0xbb400d83a50bf241dc30685e508c611d45c289f913e62e5c4f042ed815e1f44206801b0baa0e945309077114a409c53d82ed0bf217fc22d85170bca1adc23f84bb0db224bc64a860d08c6261c51cc7b91eb9261e3068a1513be162c5c7857912e228e44c3492f90122a8c2228441125e03e42d74a7b875e29ea452c7d100360e942fc8a610baa145c2f2840d11491f4600d83a50bf2298483b864d0c9e1fdc81a80130ec61f42452c4630d6e11fc36c8da1081f1ee485843a5815e118c1d2801b0a2e103c305816302ba02bc83b85d50c1a103433886490c961adc519838f114a4372338c01b097b17942319066881f02bc00d85e508c618d420790510c6a18e42079077015e183423a8d9e881f006c28b85fb00ba19bc33890771f920bb43d287390c72183483c40afa0ee006400b801b0ba6183428b840d147a295c717910d0e723f2481380130c9e06340c190911e9a015c14a82910c1645547a6805711f21edc3dc844508fe02bc25d84bd0db2042410a833d081d4246327860d04d2298483cc7d9146541de861801aa08f2e244c247b58f6a4182813c6470c96004a7e4c6370c76004a776d09d13ad367e878909e96bf0e3415e84408fc73ebc7e4805c89730bcc222401b80361ecc8a4801a88bb1f643a584b88037006c22e87e30bb524361ac911516811f8e00d845d002e103423187e3121a178469a84771cfa1f4c35b87b916be3bb43268649192a1b7c8408f551b3d3bb687a8b5f8c1a1fdc776490d8036117423b90270c9218e4486908308c611d45df490da04e18e400d845d0c9211dc3f180170bc2243409d80590896118c35b847f0db232548238a1d00422724499895b130a284c4fe906703c207742f8882f16be2062813c01b08ba11dc23186b72062103400d87e308ba11dc35b85e1002e24340a88d351cfa183445290dd146522968138e4f114a1b647bb835321a9409e4068637088a0bcc00948a58dc20bec21f835921a91f8e00d845d0bc204ac45286b71a6a1034813864d00263fdc36e86df08e601741d782e90fa61f8c46050278036117445287b908ee183477648a58036117423b86b72106006c22e85e1025611dc45286491a6a193400986b70c1a118c64a904703b6409c239905393fa41162b990dea04f017413082ed054a3a643de4f9b8fba12e45c08f9a9f9309848944efd93660f544ed4eb793ca2e4c4fa4ba193ce2e4c4fb48c184c2446415248a58036117423b90788f830a441c646cf84c20e322ecc5370a8a1e9225cc9d7162226ba23bcd351c6244340094213a1e228ca00dc21300361ecc2319045074b1adc8184213803611dc20683a5042629c42ed85df1f7204c41c4829f09721f043f744b98a161b3c27591270a161b3c27580651d6d084e00d87b3081a11dc2ec915304250e9600d8477081a1ecc1d288c10bb511ee36587ab168d0e96206847718463bf4109ceaf1191006e23d8477081a409c10983a520ee142c7d685d90036229446443a58426103423b847b204e176471883a51d5e455437d87e30fa623221d2c40d08ee3bf48134213881a11dc23d90270bb218345d08213219a142c75785e107121bfc39c875b1f91084e5d0840d08ee11ec81385d90d6e084c37084b90749176674d85d920f90e9683b850b1f5a0e9445288b0874b41dc2ec839504d209bc37c805d074a057c45890e121492e8623d8477081a308c813847b08ee10345d0875b1dfa1bea5d0c60d174223062858fa4803741dc2ec907d0c1a0e54134826f00ba057c00d90532149006e00d8ac511812e8675786fb1742230283bc5e107121c02829c18d0131229632781331bf6429223dc47b0c1a22941098eed9eba268223dc47708f6084c206915f04ca0e341d7899e9aa718348794ccf841e0cd412181d8914b11ec35b8477081a447409888a5199e1b646a98a4b00221d8c135820d05e20b42667c8a508ee4474098847b0d6e084c20686e10972333c3268eed1fee0042776d11d02563bb4135838d1b5a0f1402d847c9b5b1d8c3ff9076999f103487748a58d6e084c231902888f711dc848860d199e3abc45e915b08ee1adc2069091199e3abc10990530bc204ac0338065004a00dc69a860d0c9218e44688eed0fee1f4c7ce83a708f602bc4658dad037612ec4525053a122333c75788bd1142118c829515f8bb6177c285812b00b945764d783d513ad456e5bc88c0a04f176c2859026a28709940ec5119846a0b427cdcf9b1361317e4068c5ea1b327345a689a6914b0424452507d84e20e527e4c7d91181084e861821309761adc23d42138f6a11dc8a982131f9141e6306913914653f263dc8eaf11923a6c51985db0c1a44e252ec74b16d90c4e5b689f684271adc206847722a6118c3dc8eaf20f211ec86c88c91d36325425e8a5d14964464863801104d60e342ed904703b60e84306801120fa084c0708313061e3f244da89fd1b5a25ba86cc6b708ee1ee48a98eaf08c6232474d9030a0f31adc23b87b9206e11ec8a98eaf08c6450c83c86d92086456c8ae8c951d5e076c35990d8a2bb11dc8a987b91d5e1adc83c847b0db240dc8ad904322be3abc51985db0c6e2324008907d0426428a86ccc9511da25544bf8a1f114227d450b90d9192607043ec8b7b0c5a021c8098da516e1456e74d88c8a0f311dc8a9915f0d6e1ee452e90371d5e))))) (q (q (q (ReplayFast.packedGroup 6 0xd3411151b3901a0ecc84e87390f1a1d743af8b991e5226d40d68b64a35b08043ab8edaa3470f1c84d919b9d323e92111c69523562a74306919d234616d4111919b1369468e4fe862b13fa45d43168dd3107945d623790671c4b141c3574223959646ac32d860d0b8e16542da8e250b5618bc4b784811c561b2c111841e927715a44a2834d06a2252c8d1893a928b01d4038822d040625148d6894b101a0d4c1d9909d0f1a1d748ba51ad80ea01cc8d6841ea19b43344d2509d8ad2203484e871b1b01427602e81b3213946c6134805ca35f1c6427285f70a3946b603a8073078e0f3c2108949072e0e34611838f04d204cc69c8ebb006946ae01980310d95436e30690f3179e1b8450e91a52352436c4e051a98e2e469c13483af14ae3acc4508c231c6a261c1c981870021469e5308fb8a34b1c5c2fc88070ad21f4c81a868902b616ec2ef85db02fa1394551807aa34716ec80b516189ca1472111c22322c1468644c919699bb015452d88af147e155c715866a973b118c5ce801a99a3296c4138cdd147d22361498f0a87d32e345bd857302ea022c2ce832100c23694446830907d12f3e6688bcf233f1ee451248db869a187c30e861911b61f6c3ab883f1132465c1cf919d9d6a235a46dc34d0c3e18743eb83d71aaa466441f88d703c20a1c146882d045e236c00e519b84061b2c61b832ca333187c1cf5197800a07fc24786caa32314ac6f54cd1979e43cc370919119a2464e3dc8984a3031d2c76d8b711c9a2d3429683d702f2018441f886d1132082c22b81cb0f6133463dc8b7912b6325424e85c7153a246c5b88e4d02f214b40ff8203040200c43a58d91107e460443888991772115c66887b0a30305e42968203040200c4030883f111a22641f4845723261ec2668d18100a6097466844578a5a165c22b848ea32b0d4c19a519386160dd4655845514f946064398871230146465e7918f8f7246368798a1c965320340da8b28979f2f3c4cc518b874e1f4a8c4c5bb230f05f48c2c15100f5460e2b485b50d112f3e8798c950b8e460c20b89731216234c4a0874b16e2404c5e78d550fb214b472681791b220184685888d0f620fa40cf830b0cb636943175183a1e6246c72682b70e961f645b8852d006232542e38997153a25044b9898d1b222f3c6aa83cf16b221c44398d0b0f624606420800309ae1ba4379870d1b3945fe69c8688a2fb0fac1c6517b92fe2e644d65179a1e61ef28bbc493007545d67ee8440a2e73f7419b516b8ace01727c2c65b0b8925861a6834f12c1327e7c28a21141a327c3be5141a282262a49cc33f22d624e28b8c9c5148e26c25d1c8f7174545be2f181570e3945b60658036a2d702ac18b51698d3e1b1a8b3c5b3096616b2606c1570bc50c9624483251819459609485de894320a445784a0a2c305dc8b05163931e2e4c4c84dab907e1a846d54d1f8402347a8b0c16d01d9128625084a309fa15628adc62d0fc1454e4cc8989179e25ca37bc6f707250e8e21187da852f0e8c14b838ca1db1a74375481190221a242dd90ec9dfb3bf451851499a7a27f28a1d0a514e1444e4c7911312e544a63b182f305a1449e20184051285245e48b8a4aa23b19347ac5119871e1754714511593da12244fe50f58ec21e92879c7b71e9d43861ff83fd002143761ca82d10262004286ac4ed08c21bec2a19154897b04cc25e8a70a1a3124c23050cd9c4a25a2861c5df0bb604ac270805ca17312045128ba7145542c60998a711b420e3c2f18d3902c61434305509f826241de6d09076a13b34e481a509183fa296283cc3a31856450a83bc009071d40d634784bf0d19409e0b183929a3b003c68e4f4f8f76267a6cfc73919bd35d669c8fb89aa741ac6194d398bee42e25fdc5b7202d261e8358986947b38d451e83c720d61f6c33b873903161bec5e3cd2b0b6528f64c38677026237946598da12041261e3af87308cef004c7a5867689730fb425c42e5907621e4172492f890207f42d58ff90b89245e27380669183139c00946b780b63d3a25ec5e30a1a3a64207c38f07260b1c13a440d9b0201721d2c5e302660994130803b092e02be00981310bc5006e25e87b3003602bc25e840d178e1adc1e0801b0a2e11f405784bd0bc617fc00b847f097635d42f28463074a16ac09a806b081e4554828440f8d6e006c28b80af097a0e942fc8d7508fe12ec2d585e508fe1b64231840e874b1adc1e0801b0a2e11f405784bd0bc6298481b8d75081a0ebc8248131074a1b7c303854700260ba446043a58d6e0f0400d851708fa02bc25e85e30262298482483af0bf2112c23f84bb093a40dc6ba85e5081a118c1d287b90b560e3414882610f4a004c39c851f134232547ae90390d663b6c54e86c70062070c5c28d390b150e963c483a5071912f600d84bd0036145c35b80af08fe12ec6ba85aa8fa3245c68047b5970a27da338cbfb139112a63ad8a3c88eb27745128b4d13690e9613090d085db00ec01b85b0815f02bc00d85d50a2e103417686350c92191c32583a5097612a436d85af1e9611d43d987b488eb11d453d8a6088eb182c0b1838e874b006c28b86b708fd0e467d7839085db02bc3d98670815f02bc3e8864900360e9483b82ed0bf218342f284631aa611d445290f1142a2e5c4f748a5a1e228b23e8c01b05da02bc2f2846320a2) (ReplayFast.packedGroup 6 0x3a8c0085025819a40062e285aa9fb300647ec4ea38ebe43aa6cfd0f3143a015c123860d018a1b646cf86b7207e177c2ed8bcb178d367e123860d018a40944cf89c91d7640044ee8ea31772367c4645061826a177a820c1e504ce0a92800c1ef05ee015c02d835f101a0ecc800902722560c5c85680269d47177c88f812f001e3a8c87c50258bca4092813c365036a1122812c5c7018a087436c824704f2196c80dc8fb1266256c4f689c90d2a11b45448b850b161ebc6db81c3038a3b6c3eb85310eae0e0c0b9862ea00320340d68aa49f9304bc71a8de6848f43cc06286d9048e1c14727ca1d17eb2fd44f64247a1e6091c50e481389ca3a6a123c0c50c1a393c7e482471f7218343c6881304e209bc800860b09ca178c09988b0a003058409585e309d622c47c1d0b11f06003a409c8132036182a409c12b204d091e062860d1c9e3f243c682471f711e362768e35130e02ba123c0c51c9e18347e488130f1a09041238b01178701648104b0180ba3a640b0831690271a5406286d90c1a393c7e4881306be0e845e1827104de40042728b01116e009401c908f151140068cd83ef1c6a3ca25e1cfe7071a13941e38bc30dfd204e0628e4f0c1a3f2480f826f1c9e204c06286d90c1a3f2481284e50a26178c3d2875d2001409602e90250256178a812d0f309d61be42b59094a03f3f9c80dc4e50e0140060988f289fcf406c02e4fc98d6e337475d8a7104d222c466f90ff0e723b72727c60d21e6031472787bc9f5f0a9475981db03ca2a2445b4e4f99ba35d2706c567235d33761d482f704d207bc1524bcf8256177a47cce830cca296c29188ab0b49031606288f912fb1ee44ce493f814203aa0ccc05514b622bc0cc49078eaa12343634199947e155c0cc48f9818a28ba334c1fd0669169651f8557033619a21f4c4ed21a108b600e822e84470c2c6d2407380e601d420f40c5844643cc5e786e1018a1c5c00d8e4f07d208b42d248cf9f5a1c5c3e987891f4a38d447c8d5323523b2c87584ed214a22822d2c7dd078e169455187b91f4a067c4e045a5878e232c867422d8e2e006c72785f9100e15a48d287d30c7618dc551822d0ebe3a8c7e4801111410fa638b801b1c9e12743b983e90b4a25f449f8907119e1a543ec8af70fba1d5c1e38e0d0be217cc3dc8cdd033e09e44bb805d07623e922d2c3e90e2e006c2d249458a461b1a2d2ce4f093a169487b86950fb21d5c8d589448b4b1a543ec8757153a46ac87b85a49c9f1c5c27285650bfa14724a2c7dd078e2bdc34a87170ee6251470685e50f7226344048fe69c1b199c3328e2b107622a42ab846f0a021aba4a2c9d315461ee47d291348b4b1f741e38af70e2e127465c83d921b616944a284e50aca14724a2c7b91316232e7d28c4b2049169641d882b069a17945308667171e09e420c801d073e077411743e98e2e17e440385690f7246943e98e430c7618dc551822d0e721d7c7518cd90fbe3b6c7e48011111e0f1c1019001119508b63d286fd057a0a6c0db40c5a1e628744c28223018a43dc11642879152155a116c22d018a1a5411190f3179e1b843ec87390eaa1d5c54e91ab0fba0fa44ee828712761f741e38695173a27f4323864b1e5216948308faf1865169632586471e520bcc1e383b31c1a435c1a98ba319462aac22080470b4a1e6c262428784461f6439c8bcf050e24ee02c901e850f088c062822d13ba1a5454e91ab0fb21d5c3aa87dd07d22f3c4fe899f078e0ecc70690d706a6393c6518aab02fe306473b85de845b031411190f3179e1b8420b88130fb2468439c805b0e3213942b290410f4a0af437f40c58d2a088c8798bcf0dc215a4721822d067e0d341a38351050e18d431d8637018a25144a542878ad2390c143893b128103160628945901a15a43ec87dd0e720f1c20685fb03663a2422385bb05e624f2062c915139e23342b98ac1054e2e343d887dd02ea0312143c695235646b42b48e430fb22bdc3ee8739213a43344e78b8d0ae605d43d880c5907e022c42880c4845b2f3c87986e10ad2390c11182870c6a18ec31b822d23422512206cc4d081938361d991b1149125168d6869523562a743ec8af70fba1ce41e383e9139e3f5c40682f30cf611141d98990845b01c403a894f045a15cc70687d8850f43cc5e786e1044625148d191ad0d2a46ac54e85691c861f6457b87dd0e72427414383e9139d0a1e3ee83c70ad2390c1438909233626328d8c38d025646c24a2c5691c8625144a051a38ad2390c8d0c4170fba468c4cf4223a1e62f3c37082230c1a469430687b9160a067c4c58c4b234d465e0d18ee30cda13f4774517f8f72250286dc7b9132940366258a609c871c6400d91ae8447088c4c242878ad216d456880db201a46cc38d879122fd088e11190db0c1a43cc3708287068e0d4481f89b517fa25ba46dc5570cd90a1e8d6869523562a7424e88db12b640fc4ee8a130b2a187430f91a1147e20ec41f804f00a6235c0f0828710562264359822f0452465c234801d03fa080c6858cf5136a267c04e83530b1a0ce432f8e4297470d4c24a84931fba2e8a8d9c5ab0b5a125424980d921d60bb28d0d1ad0d2a46ac54e86190c3a187c8cc91a1107d236e34a91ab153a12744ad88db1425088e87986e10ad2436c34a860d179e2e744cf91af127646b48d989dd2346)) (q (ReplayFast.packedGroup 6 0x2ee47268a4713b60f1c7d789b300b20d642ef8bcb066d0e1e06286d9048e0b6c074828114460e1c5bc8281144644c42ef85db1a5639341e383a51dfa20241d382fb21d10e967d09000870f091c53880e905b603144038bcf159e177c3e98389070e0e9c1d790c3118a333c8254281944627ac2fe8a610bf239341e383a51f5e271c14085d50c8e192c53d8d1c874b40ec83942818bfa3eb453082f70bf20f1c1408efd101243a483b42819f4236841c685c50bae0e942d540e985b6091c074860d147103a616d8247018a1b6487980e9081a0a0450b89e5192624944aa8c950b8e246c5b8904d16162de4726910b03fa0adc240852d078e05e486785ab1ff23e14317428186da285c4f28c9312aa32542e3891b16e22de472682b70a5a12146c8887110e6176c27d84cf1b3a0a04374440d85b643cc06286d9192a0874206854d0b8e1d2c8d588cf16f1153616d8881048d103616d840d018a1b644f3874b1376246c7268a4703fa0f1c89d8b41134d103612382db1472091c87980c50db20b6c0748c950db208742e3840d0a9a1e32467ce0d08da34623c6ca8916860a2c3c6454d843a1b6420685c7100e1ee45e78acf0bbe1f4c0988397074e3eb41c385670d1e1a240c9807b01f616dc11d8a3722b21d2c03891ab1c191036470891913ce1d2c2a685db099e1ba4386840c8a9b253448c8807179e2b3c3e983a723022732074cc95043a171c2f28a610bf209e446780e91926285c82691510fb62ae436383c7125e433a074c21d0ee6171c8d5854d21ee2de43ee8af713ce28344e180e91a4d153654e91ab081a46ac2368a891a32162c2a691ab153a28344e1861d0c3e344a467cc9506da233c4aa8c9313ca285c50587db15721b1c5bc861d056e12146c8887110e624266ce84fa919f1e3451c48818f7226623c6ca9d235610348d5846d1a321ee44cc854d8e963832206c94d13ce278c7268b711236186430e861f16b20adc414883b105e2274247845708d2259a16dc2db048e031436c90f30a9a10344f2878d138232e448187dd172627544d683c713ea0d64323864b1ee244b23c6c71700361e34467805900b645843c590208f1b29842e99048881b1b645e1840d0fb21ce449d87170f721b8c71787d90eae1ce487b8af70fba1a548d58773195215ac0b38a3f109222044ca8ee322760bec849440d97861e3438b88071c8618d431b863b0fa62a8c3ee8fe3121210341e382111cbd10362068c03137a32e44e74bc38fb21f7439c83c71196312c5e148bf9f5a1f4a3c6ca610ba61f6439c88de8a9b0b6c1238717018a1b64879878d2352270465c87d913aa1ce440482fb0a9a1f4c84985db0a122a8a3c6c6d90d2a22fc71f87d90e721e3475d87170dc6177c2ed84e509d61ee48728ca98ad61f741e387d90eae1ce457b90f70d2a46ac54e8773195232e44818d27109222044ca8ee3213a2732654c9bb00fa2d0c54482f10516424c654478d8d2a1e3271fc695153a46ac3c685f921ee298413c85e50dc61dcc3ec87dd15ee1ce43ab854d227632a465c8d2713a603a6424888101d132a687b89bf137232a47418e3e9f5f0f1c1e783df13b63ebc4d9454d8bf229842fe87170a990b6e8798247018a0b6c81948f786b23c0447b9124a0671ee44cb454da06638d42b542db8db20b6c3068695117e1b642a649e193c218644f1454d8a9a2fd45db8eff8f72264245fc7170db217e44038e430fa638d43c685df02aa017414a8a5f0f161d7c347817d1bcd0b6e306869523562a742ca85c705b62fd42a687db0d8e3b6c0bc82b70a5a22fc2368a89168634640e1828b147e342c77f454d8f722fd434a91ab153a1b8c3b985310eae265430f846d15122d0c68c828b106a20a451f8cc10a993b8e54e869515122d0c1458cc101d122fe4a8862e8a9b213445f80e98d2a11b45a1858b0b261c4c2bc80510a9a3b8c25280e901454296414889d08ad42764d38faf95460d645934bf58f72263a51ec6b30a0a1c4a3c6c7170f1a469c1d782f704d23eba16dc7170bf2201c88f87d31d76177c24c81550b6628f45e54247848e2fd489c407785b6262a038c07700e2253c24484a2881b1b644dd87d90fba240c39c83c72276269c1ac82fb0db2390c4068447088206cc0d681b500ba1034020829f0ac20924108876897eb43cc3de86e3048e43cc06286d90ee64274499895b143a27b45fa89c90d2a2bdc544828b0fba0f1c84d8d27214a22045098ca90e25429672182fb06be20341d984409c87159c721509d848e031466e87d90fba1ce41e38bc32335337638d8cdc9c1b246c5b88e4d056e14b46c8848502f220fc438887310d613ec0e4820b07be3674386827d0d61091e8798a1d048e43cc64a80c50db223ec499895b144a27b45fa891b16e23934544846d16b21c3415b81c31b2e364468589669b3f29c402d83a903de0a9413282610bbe176c09888c108ff019c2784247a1e628746cf87190e36091c87980c50db2087423f8e0ca12b1a3c80dc1510bbd367e8c68d9f0036091c06286d9043a38364f6869515122fd4145846d1392256c49988fb0dc61dcc2e38e0d1426187430f8d1318fa259c65a4d138f5e15e46db81c3038a3b6c3eb875707060dec41a813f1a2538364f6869515120a2c4ad88fb0dc61dcc2e3865b1c1a406c02e8507027632d2847ce351d47) (q (ReplayFast.packedGroup 6 0x3acc4de8a4720da26a41e380cb0675050e30c8cff16fa199c0a181a482bf28ec87980c50dbe1b74022815f0e0a090a0afc15f147643cc06286df0dba119c004804b008a006c5cf8f45197a13120afca3b21e6031436f86dd08ce00240258365008a32a42fe8a610e460bd4572823503fa3d1417f82490a7200a437f41178ab64552025c365008a17e440581b50b762cac81a8d5b0c6e18ec75690111e95002602584670f9e03140af8815009643cc36f821d0dba12746548009192a333c211846705d2274c4eb8707022e16e45b689ce85d308740228423093a333c76d81fd0062350c5dc82e91722108c0228a0d13860e242dc89f70c3233fc3ef80b3078e08ec8ae43899f5a2bb4240801b0846181c11a85491e8a156c3c090551d5e17842ed846105a60e2486e88fc85d317f41748fad0e0e270a0afd0f3018a1b742dd804b0dbe087424e8009192a333c211804508ce170c38389d7046a2ee42b18fad1385012e87980c50dbe1b746548009192a012c0af42e9932a266412185b916de264214fc7af0b19057e10e849d199e108c4cc81090e0e2ddc0ed815e82132c144cc8c170719012e025870521e6031436e86df043a12740048c950b86333a025c4670bf21f4c06290f30dbe087436e849d1952002464a8ccf0b76119c2fc804515da08d424086870cf2177c2d58c31022204241ae90188013119c02587cf0011057e3a08045048612fc3bf8ae51692306a004c0c515ea28ec02582e921e61b7436f80451952119c7188b9f1e8a13947d68b491a7e0a7c1de815b02aa057c0048c55185a06342dc8658853f0a7c14d824896931d04022835d046a30142dc89b9137e268c4de86191ead2bd602584670f9e43cc06286dd0b7628ec02582e90dbe011465484670036336c7d6874116920ef40d8815f15ea04425a4c74105360a7c57281fd04922bd61ae8af4947732a4062899a80970ba46548467018a012c40a87d30e0a293c09d899b21e6031436f821d0d2a1d0435880211dd2350c3bf877d15ca0a0c27e82a59de63f6a08bd0f3018a0a9436e404b85d232a423390f3018a1b7436f899b022e012c38285c3a1e6031436e85bb054b1b7c02282438e821df42a482358d2a1d045ce8f088097012c0d880590b76011400d90d5223e448411a824306ba1d04136cc0513722c644d14243821e04447a580a5012609b4857423580b2170c7d28f4b1476104a025ca4f0036435488f8b9f09ca0174890804b054a098c4a14117a1e6031436f846719520ba436e85bb008a076c01482350486346402b81fb169206c4088815300ae1bf43808cb30a7e1dbc08b86351fc234c47564d19949e38c47ca87390ede354c835833515eb30144c542e99a32031423385f914c209e42ff90f30dba1b7c0228ca91a8e266c3a0804b1dba09241ae88d31a86301448889bf1372268c76d83d5184e3d5c1048af480971c8c02582e91f2a1c0429f876e9a8f298439185fd2182232a68cc0c508ce17e4530872304f217fc65490f30dbe00a411a8243053e3e5438087390a7e175c3b78393054e41ac19a88d322e230146a18911137e26e44d183d5184e3d5c57acaf52331344e2dd8363015606c462a4cdb8ac64582667c42312b224b44ec8a2123021f62654c7b908cd2e468c08b7888cf119c519481190221a2a23ac061158e351a233d0f3143a03146548467145640fc5624467a1e6031436f86dd08ea32a44cf8d3b172228ac1af8595093a08743a088fb1266256c509896f0c3a187c6698aed15ca07f478c89b50d2a309c1048467107e013c44c90d308d2123a5c8c0450d2a16e43068a2b173a2bb47a48b90995346340628ca91a7508361068fee99530314515874112b624cc47d869521e61b7436f821d15da2b94240852d184232a2459c055116617d2654c9fd0ae618b42458f7f17871f6c3d882b703963aa25aec27103b111d606290f30dbe2d744cb90f3018a1b7c36e8475043a1a5451589dd0e822e7453d87d90c1a28ac3a08edb1426256c4998695093a1f645508dc90c3e40fc8c083c707aa0f5c0308a25216221b41f488c90382082a5aeca1d1456277457281fd14561d043ed83c707aa26d41aa833488eb031423a860d1a7511d64cf8475018a29ee51589dd1ade2722408c4af0b5511d68798a1d018a43cc36e86df14f62d744fe847514e2176c2ef812b026220442b1855d00ba2f0c3978d9f09e20ba44604bc39d76440479444758bca17dc69c8b7d1d32026c18b835508ea3a648cd8269072604c42eb8dfd11cd2d762da85ab09022bb45154a7b83de079c69c90c314e223224f5c3a707da43a41c740c5818a26843dc80c5146524ee2bc80a2925f149c4a2491990121f4c22481af159d23e641788e199762d7440c48138e32204a46dc1f703aa407a467c82f14b620ec455819b11b51036403840c918b1ee44d0478d8e9a1b1c29688f884cb09940f58fba85b7122c22c428185020b6a33dc18f19b510362fc87d30f26103456745c39ede04ac2a6c2c7071d10362fc9094874b0bcc3af867a870f1cb41dc87d285b7390c38b805d0fa605542ef42818e5a1f4c1d780570bbe2f2c14a8ebb234a38d437e84990f161d7c2d9868f0d12379c0d585c2848f004c46340e986be07bc12440c585b603a451180c50c1a2de2062c0c50db2091c16d80e90502288c1c389c70e96) (ReplayFast.packedGroup 6 0x44743f587ed0c9e06942e987d3052a297a0d2d0a71285045e00481a50eb6337c0fc83bf022e44743f587ed0c9e3b9c0098245801e232208bc009022e1adc0d283bf0eb6337c0fc8fbb04c60914326864f1285091675d8e291192326c85641a580121d6c796415f801e22c20acc0090eb606943c88795189a1c6c38c838902be07ec1da83690db20d7c552844102b20fe418b81e70fd64474306800f002609121b4c3690eb607ec1de8ed903ee3c2c38184eb0022119e1fc9128877b0ed40fd8e1f0fda447449c83c707f2003c447807d196e251a1b4c3f12335057e3dc81a50e0a057c36c8e4e85d310141c487eb223a1834846800f048b3f5c5c988b682bf00243dc815f0eb606943c887190e3631343c986e105d209141b4891f0fda4474832436987120da402385c1077a11f42628a4d09350da61b483bd89da1c0c72387ec848b1d6c1228f0b0e06174c3f543898c921faa1b4c0ab119204a404c85df016603343068368848b1ee43ad85e502c2058c18b891f06ae3cec3f687eb223a25bc7f984090c1a0912174c719189a1ee4095919b1bf6101411ad11d1e5107ee1fd864f0fe106960d280090f721d6c0fd823500b2015c7ec86fd05d2232405482731192177c04c860d0c9202cc1b4cb8d13f90ba6847864f21ca177a11ac1fb034a00248ab87b90eb6337c71a86fb21f613b44648fc9001e193c2ef41fb834a00243dc875b03f6016402b812b23363f9c6fd84050df609c48a184ed119107ee004875b22ae09a480e41a582be00243dc875b034a1adc3ff81fb0dfa1bec2e987f11c8e0fec84741fb87e21fc42ea8a48834b057c35b85e50012069437082350b8a07ec7ec8e350932431c155c9fd170a0a964f6846d143907ee35b81fb00b2055c0b18fa51fce37ec570840504e238d43f48677002624f400789471fae02ec71b88b6848b23345c788c6846b1adc1b182351fb207ec0b0816302ba0c5c0f382450222041c2df8243819a00da11ac3630d6e07ec02c815702c2058c0ae8fa5160237ec20282450222041c71a87e90b7e169c8128d8a834b057c35b80090eb61b640d28243046a05840b18e350dfa1bec78585d3062e0da471490651c8d090e36c86b70012236c11a805902ae058c5808ae106d108d635b91570011069636c815f0d6e00243ad81a50dfa455c785816102c60c5c1ab891e83f71adc8ab41a582be1adc004875b130e38d437e86fb22ae09c42e984ed0bae05847c188c882bf002408bc75b1bed031643d886103c5012e3a28edb05561dfa004c00919522682004d0f308ce0024819401b913621f2004c0c508ce32a4004801b009643cc06286df0dba119c65480090e0a0874527813b0d2a266c2c2894111a6045c4ca86b10efe334c57282830549045e4698941093a196c34a86b11dd21dfc3be8aed08de0a0c2918d5880371c142e385e514c217e43918423133625044ca899918762d6474f877f15da43c47268dc91bd60ab44398d90801332a406280090036012e211804a821318d462b404b9336012c4cc401b818a00248798c951952119c36e849d0dbe17f42fc8423043a006c4cd894112162bb40fd8ae48037108c7d681091335002600d90f3018a1b740af811721e6031436e86df043a119c654801b02be002411a8695093a2a8c3e990d5101646ac0d2899b0e822bb45728d4303f506967188aa31f4a0fbc0d24235846a045e272811722c108d611a881504861f4a11ac23504873eb41214235a1aa38c424d82350487266c3a09140846b43548908e310fa63e946a990c10022450c8d380250cea19e4262400982be0024654846721e6031436e86df046a090c2728b9e8487006c12183e921fa2a8c4cd874115aa38c42ef91671832364c7a5906b1219069655187d31f4a354c2158adb218200448a180250349090e4058cdb0b6a1f4c7d68554846b43cc06286dd00360fa4233815f001232a411a88150fa6266c5cf874109ca43f47d68ad50bbe459c04b8e7c846b006c1f48cdb0c6a16d489085df230a20420afc6951952119c87980c50dba127436f821d0bfa29842fc91ab046a2a8c4cd874115ca2bb46a1815f03f707ec3ec415f84d2295c0af42358d2a17e48d58d4713361d045728aed1a8601dc0fdc52d132a262c30f8d67148e42945e1415f85ea4104458814384d23aca025ce9f1702133c5b14009828628ec3a0869521e6031436f86dd08ce00240258365008a057c54e8d4315ca2bb40fe81fb0e0e28344fb861919fe241c24587df016629d41e38e69135d057e02580450b72057c3a08417043a090c3888a9d1a862b945768235090215242d587810c1a0aac1708665198221ea0afca0d0e0e090a0a1ca3b21e6031436f86dd08ce00240258365008a32a40af84bf097616e457281fd03f61c140a18aa30bfa45820a1c74115ca07f454e82e9028507ee3a08c13150d050e8b090d51c621f4c57281fd15da1a548d587411a862a741b28417043a26540a1805d027606bc0d281fb00523ed41248167024a0b4c2ef87810efe18342a587110fbe0adc23a41fb83b21bf4120876f059e10fa0d2c1fb04920bbc217876f1196440a0a1c74106ca105c071827905ea410412480290dfa06943b7848d0286186467f82a7198244fc3ef42e986ca105c07185e514c209e439182f5208209240148a57034a050c4ca41a591a2)))) (q (q (ReplayFast.packedGroup 6 0x2c44d642958ffe0a544f286d912fe0aac326864f132e0ef44d6835307ee44b43b18e1e877b0d1c101830311d50aae4bf8b2d135a45ec1a382030e722fdc1e387f0852b25544768b0d09121ce43a686cb052a387c4d6429586061ec42be857f14ea290c30d8c02837f1ce45cc41a58ec63a42058cc03090629d2038c3bf0f72287400480b1052a18e42e181a5077e1ee41408117192a01c437081bf0bca34e413c88fb1266256c4ee89fd130a45d44da9067068a2e6423487390fe223bc1e38e851ba620ca038c2ab00120a5432d81a5077e1ee41408117192a171c36c855500e223ec1de89ec80e301c44a64295801202c40d283bf0f720a0408b8c95052a1b6415585d30c9a193c33a8a1d0c1a43dc4fe88fb12662774509898522ea26d42b98b8d1d06404c6428a95018620f22e9c2ab052a1b640d283bf0162045c64a87b9143a00242e1828106da27f447d893312b62774509898522ea26d42b9834d202632145cc8a950e721fc41e38dd319a10aae1df8117233d0a5608b8009034a0a0415583bf192a1ee414a459b8d96166c549859f060a0c1c2e9467588023efc7ce45d3818636921dfc009034a02c42e983be8c0f004400988a08ba7193c3268bef1285170e2008e28877f02c40d280091c52100c202911d12850ef672789fd22ea11b42b9870d12ce22ca155ca17141a279c4fb8ba1091211b45ea865d0f690a063248281077d0696058836d022e325400487f70ffa0694306864921ee0aac36c8a2511f624cc50e89dd142627f48ba89851d0615cc5c6834d20262a546428a5b227e3342155cc95052a2e820d2c0090fee1e243fe80b1022e325415581a5077a289450e80090ffa1b643c48fc70fee23ec499895b13ba284c4fe9175136a26141a2901304061b2c72c848b16f6386c1828e851b4a20cc30d8e82877b3f1c5398c1d22ce100c7a584951f26005453886b709790aae00480b10f121fdc3c8879d0ffa045c64a86e1055606946cf83bd144a0a564fe8295142516fe4f289f5135a12242b98e3706471b2c19187b0877b29cc60e85df0bb6100c1c5867709ba3f9a0d2c1a500110aae370821d00121fdc3c480b1022e32542f28a25077a0aaa2aac9ed08da419a1decc1d1f8e0f1c50e88fb126627744f68e4f136a2a24236870d068a162c3d78e171b6d02c600483bd01621b642aa864d0c9e1ee44c58973131a250c1a08ff7080e2622140c38922ce44747148763217d02c60048281077a0efc2aa864d0c9e169c3dc80b10fd9169e39c87630022003c0098fd7116e2edc450455580120a042aa83bc8b4b279458589f48aab1ee488e80b11c5112ee46084f0877f19241c4911d1c521d8c1398676877b0a0400483bf0c7212ec36c891f223a0ef20dfc5690c7240d482185bb203606fa25dc00905020efc25d8639143a27b44fe8b7f176d12ee31c8acd071209cc864911d0ec616d433b43bf822e0a0464a800911f624cc4ad8a1d13ba27245098a25077e27f414a85730db21ec454a891f130a0c248098c87223a0e7c0b38f2908ef1d8c23ac4070fd90efe32483891c5244743b182731e510ef63f58e290ec60ed62048f2884e719240c5818704e6178a140c117192a00243fb87fd0502183432489fd21ee23ec4998a1d13ba27245098a250ae645d474182950f62167436c83090616122c4c28821190e20ca140c11700121fdc3fe8c950ee623ec499895b143a27744e48a13144a2d6414089fd0ae61ec454a83091c520f1c14a849d0db226141a69013190e374c1cf8a5b0c36066c4558eaa852b15cc54a8a1d16b2256c49988fb13da393c86f8489161611b4386861b0d960ae44b3883c8503045c00487f70ffa289450e8b59142627244ee895b126623ec14a8281192a1dcc2ef85db1c5209cc0c380b31796025c8318e7d02760ed424e86d9123e2614069840706620d348098c8712de3ca418b81a30a3e076c07588cf0b121aca1daca1d0dc227b46958a890b56076c2e28363062d0a5608b80090fee1ff464a87730bca23ec499895b143a27744e48a13144a2d6414a89fd20ce15cc23684690f622a544f6830906161b64470881d130a22a48098c870b4a186c1cf4295822e00243fb85e50ffa289450e8b59142627744ad893311f60a0464a87731c520f1c14a849d0db2459c48f89850166034c1a6919d202625bc3c681a3127e233a14ac9c9143a24cc47d86e113da393c10e846d15121c342c9858b03b6026c3d78db70386096c365837b09020e5c2d985ab062e04042e24281801204547144273a2ce2f1a0fcc1b30d1d057e2018afb00c9045e08b871703f105661398134822f057c08b86d900121d6c0ac83b5050244743f587ed0c9e423c1de87d30dfa0a5472343bd94c217f417b856b0f490a0600486390bf20a021dac0090eb605641c481170db227f44f683690c1a2e4a1b4c75b0fd50ba6276847682b300240ac81a58fee1ef20afc1170db200240fc8e650fee1d6c2018405211e0ba208bc15900121b8408b81a50eb61ffc0fd908f06d23f6488e87ed07f2057a1b4c75b0ffe07ec8478d810abe1fb41fc801302bd069677d8008822f0564004875b022e06940fc8a611cca1bf4765908f1c8d07e60ac87bc834b056408b800922ae04ac00481a50c9e19343ad86fd04de250a0d2c0091c522acc893411780121d6c02b81170fee) (ReplayFast.packedGroup 6 0x11a45bb87070386231c470885e84e71f1413948db885600243f4c7b90fd11be68b38bcb012e01647c9849309e11bb64ec8b7713a90e7e4e08b77138907964eb8345135d04561cf8c9503ca08e437a8b7b060604544d6439f992a27044e289c30e0e2d4c5bb873b073e09f437646f593ea27e47d58e9e873f008c64a89c1122227144a489bf1386268c4de90570e0e11a439d8c270096296454a839f14ea186c2cf459b80d6425a14ac4070fe9079664a859a82b310243fa4151932e3a04777899a822b1cec74f407d885601c403e87b70dbd01f621587b7085601c400486dd00fa1fe42fc90351bae1d943b381510bbd01f6215800900fa1fec3dc811480fb00240ac87670eca10ac3dc807d0bbe3aec2ed84e50dea1be44a18ecb03ca1f1c3f741e5824a04bc02e81e500c501f621587b900121d9c3b280710dba179453087c504f209cc3f783c711b628dc14a87391382236448889c5129226fc34a807d1346059c76d820704121b1c1cf854b0a5a199246dcf8d0fdd23463fd87ea82b310ac00487eb0fea1f143e18d370bbe3aec5268ecb0dfa139488490eb02b1233e2818e24919b1a544cb48c7932e078c54348c193822bc44de4295931a09e403989971216265446989910d2a15cc5c28dd316f631f4234829491630d5c06f4115822a1fba455c8011659223e2db80dc90f72004749486f8a863e2a41ec09716ea178c28685de88573d3c21548158d6e13b475d916f1fb120463dd87e9960a1fd23dac495218d1e4e34e890e8f0b13ac46f46759f961fd2215c07100121b7c36e821d0856287434a87eb04e645d433a83b5098109ce13987ee8ceb287434a87390d8e120476d8a2b0b8e147c3b2853f0d7228948188f7d0982012c77986e90632082c33a8dea876b1fbc16783b48edf13ac4734677891629d2139c2cf04e6459c53f8f8b1e9510ae50e8695001219dc40089dd139201c421586df0dba1dbc4fe91750ae62a5434a880113ba27244ad893311f628ac10e87850e721f9436386c9091607f43ca879313691e561818e7a8f270cd41aa899e8f0b1a544ad893311f61fd41e38785136a0c0c1a28bb51ba6001423490d28f0b3ffc2038f288edf16d486385ad090202cc36387390fea0f1c1398f29080e26d41818bdc8cef01c436f821d0b8e205c20b8677192a1ae45158a1d1392289439d804b20622d6437486eb0efa1dfc2908deb04ae006e00d82e08cef01c440b842b0dba1b7c00486770e721d9c3f28a2b11f624cc4ad8a1d1392284c79486951db6334c0b386c7173a07f45a089b50f0a0c0c61382090ede27f42b9848d091628fc53a809f0f1b1c4435882830efd1e160fe848116821a5426083e91efa035c272806302c7182c0b081630d0e267a3b7c5df030a459a343c35f03ce0c5a33bc071102e10ac33b80088473417c5aa89b083cb07940ec8239208119de3fa85d387f20fec79445c385ea10fa2aac17f066d10ae03886df043a1b742e3851f0aaa325435c842b0b86174c39c8a2b143a2894260903114b22a0402591751d3e0c646f581c9041619d643788a68ba701c436e842b0aba15545158a1d144a1cec74f8ba7099e29b22e1c49518ad10ae0388555192a1b7c004842b0b8613043fa853f0bc6292c0ab90c48b8732543f28fcb098327244fe8f8f136910ae03888170aaa01b403586dd0dbe002424a8f7d0b5614fc26087f5085e3f2c2158f93002a086c12481db0b7f28ac50e8b771449155603880090eca13ac2aa88e70b4f146c2ed455589d600243b286fa81631014858806280e301c43db8009016201c436886490c1a414a058c009016238a20a8c17d02a2379a155c1770c61045e28685e28163002403887bb022901c60048071022e0aac0588be50977100c7fb40b18fee1fbc201840501610efe27583bf181a2932132c3a904c9045e03880090556045c7148ff717c9045e03882ab022e286a140c71720d5045e00487f7022e26cc140869513f615cc5aa89c6881b1fdc1b443bf989a38d2155c071145d045e20484070163447468e40718012045c64a80710ffe0a041df89f5142e15cc0588a930c722cb44d685bf06061b644e083f105550efe0048071077e18e420684bb07e238a2206c6390ffe10342fc8aa31bae38a42b38fb28977002403887ff077e0a0408b8c9509761b643ff8639165a0a044e489fd136a0ef44c244bb8c721ffc2aa85e518be1e2c2b3856103f61fc42ed83f90975166e4fb89c31f1e26ba1dfc00900e21ffc1df83f10b360e9c88c87850fd9166e0388009077e0fc43ff8281022e325451289fd0b3638a4306864d0c9e43dc47d8933142626147948573171a32148098763152a387c4da8347018623bc182839e8b3727f41f887ff0db227b45c98c4516190efe00480710ffe0a0408b8c95077e1ee488e859b0db226442d3864f12860fe47fb45a797661fcc7148c2f07f601f44a3800f18f2223a2cdc7ff223a0a044c8859b0c9e169c70f8f5516f5166e3ff8e290fd60fec2d343bf801201c43ff8281022e32544fe89c90ae61ec418189b5133e2cb45798e1f223a193c3b18f4a852b0c2447c40b193ea255447687ff14160a544e083f10162279436c897f05561834326864f077e19d44d643bfa0260d1c101859a85572cb43f8873922f502c64aa88ed0ffe2c3424487390e9a1b2c3f88e1f0c1a)) (q (ReplayFast.packedGroup 6 0x3adc5d08a9d0ae634f45c68e8316b22a544f4848b0e0e1cec52c8b890efe3bcc53a82dd14a53f2e32489910c1a2adc69e8b8d21ee02cc4cc8e811a6e2ae424681fd14ea3df44c44fc981662964246848b03fa29d419e89a49f7f205c7ce89b49f7b266c0a8d0f7192a266448588d3132a3a044bf898d132e26440a886c919a634dc4028e83091a2e3416e8d991de620bc05f8818913f15cc5a9846916b201e454a8c9b1ad2227c0214fbb9dd2287273bce7708893ece2af87a29c5338a42f14faf880a1fd27d2c407222137ae1ae80451bd53e6e03584eb1ea13b6676c87f49f1728dc4ce4f87880e3fd2666cccd12c53e165128793145538a629d845f1b1531961b28c6489c30164270806302691b3e20186ce9c1738a47054f83852210fa7bec40706793dbe28184fd0cc93d86512869714393d4e36f8f3f808e131a79aca2b143a1cec6b44f2d8e7629643bf82831f113c861fc87670fe12ba64f689fd15d2287278ccebb0bbe12640c28a9a9e1f0d5c19b4f0b87a6290a784c6b9142627b45128a2b0aa63c3a77ec81711b50bde17b81ef04a53bbe3ff87ee885310a44a94ee385ee094c15087a29db31fac1fc8816979b06a45e64eaf885613c46c58059179534fe731833c804b003c009802486030c0466c8d3e9d5713b47a84ea9938a2fdc4d84ea7826210147534c6794c2319a753c0691a713a5614882749d2327741ea89b49d0f1cf45404d399a720e5273dc1eb1fcd3396134871b0df92ec66728a1e822f04cc5388117176139ae39e8e9e9cd3004c0088e0c9c9f27d450f90391a79392e29a86909c8728cc83f8e3f95d62872718ca331c5f24fc3ed4e2994e209ac13090c300c938962b989a89c3b339c3ed4e1799f204c4858907d00c533e6034806b19f12ea617983f31751383601d80370b6537f65158df796d227b26f5c2f11bcf08441284cfd99fa28722a6c54d0725375e3d4879f058606da6dbc60d08b9368606d8f4a9a8f16ac2d68d2b1a8d367e26584c90a220bfa4f1c329193244ca3b4ca0b141e278c6b28a0c86031da41804d8b8bc63d4c2ef46a38e0e286c3514d8187fa3cfa6b7c7071711356e4bf899a9ab326b44d787071361353650f8a15145a27bc50d8a269a8f364c2f14d3f858609421e2c38d05460f12591c0d316451f2e3e58fad09ca3aba635c03700720ce25d4c4470882056c0dc4a8f98d622324bccba9064d135e26b84f7151d204e4ee904714551bbe13886ef203a1d7400881310726204c74c46ef8ebe09bc80e46a3971225e2207ce9900ba04ac20741d18c2e186c41f8829114e2e4437786e903a21a8a5ebc7691e962f5c4a3480390061d6269ccda104e934de24591689a63193c20287ee883319ac3ef84190f0102c620280b082bf057c0998dfa816304c483e80690c9e02c467cc4ed015d057e3b3826f02be13b43814ab18c9a38b427587651496178c35b873707161bfa2a8c5730b3a12342a88ab11cea20ec67c882e9a331adc39b4cdf88061d9c3984cdb8fba1f641e3873915f5334622482c1088511e60618478996f3db465b4ccf84a6093c15f821a996f26743dc8a2e996729d452c4ca9908e028a64dce9f16b2135a649c35d1fe10a061408ff680ff1e9c03f87a0991f0fe479a4a1b8e76286a645c00f0026004445b4c798e2a41aa639c5bb03561a3262cc5bb0ad23162395c5650e55315e3ea906c85cb202c1724c13831e304a49cc77312710eae1d58ea6988b0ca406180c1204530ee0398cd08333322c0cc409f9a16027a618ce871cd5306e3ea8f9a93d70bbc4f546738f5a444a172c7b90ce501d603a82e4982f00846db4b5f87da2d7a609c0691ff919f64068f86840b1a8410243a58cfa0e921dfc64d077d30361fa8b40979f17fc5e74c058d3a404a5f2c3571f792f763248f7c82bf1d9c0af487b8c8a21ea074c2f501d12f0e8558eba977f18fc7fd47d186da1f421c3c809070d2e7e31c8dd689ef13dc8c84b9d80da323a5c8c4f71bd52dfe0be8c7296eb0a8c74a4b6394b620bc51f820510312d561b28f20969335342384b0185060a2c5a786610f052bd630d8af18336199a102c745040a1b2256ac7451c3a1b2226dc743147d116622c859d0c2e136a558c3d715612ace3a78209157129b653c8f8d1c75297e64a87b0947712047254a1b8e0e2da24f2c4810a92130a286cf550f610d0e1e48343060629a204ac00f00263d4437c80590a1a4182013c09502a6009a4bfc9970e0e2662463c8c712e525563f587650769253611c89c4927f28ac3a08a32927b28643a08a1e8e6f146c39b493988461cec513491193da11b45df4607801e181a487c1d3007123e647c85ac921b22a42ac48fd802e037203ecf6d00f923e62d58d2b085523b64ff874b13ed23ae6498a1e91cf17dc26e85da91b71fac46d87ee91bf159c1d941fba00e07ea46dc86f1e6510ae2ed8f610bc504563fd87ee80fb04543dc807d13390456517807d80e20024215807d04e61edc08a48c79712263237cc53f09e109ce6eb85f90ff2176c29f8f330fdd0456038807d11b6401c36e88c704e6177c2ed84cf0a7e1be408a48c780e201f446d87390dbe09cc2ed853f1e661db47e685db099e26644cd8e9f132d09ce46d873900e21b7c10e86dd00fa10ac00485e514c209e413990510f72008c64a898b1332266c4cb890b1db6) (q (ReplayFast.packedGroup 6 0xa9c06f8cb70036088c3b382950f720e7a3cac61707921e540018bd28d472adc2b985951382268c34a8c7d1182386c22cc3051d0a36942348458855715cc6b08ab712a226fc5058eb70d2a16747198a9505550e7e55b89950d46250430b861b082e28dc7aa85731ac22adc2ca8a3f1182265c1cf89888d4715cc6b0859521ee16744638c448447088c32ec7b91335088e11188808b4b0cd4458833c873f0f2465942238ae6037c65b8c950b8e2a546b08ab7054e2e9c39d8a591a8607f42d284d70c360184414886510da229c11189c1073e1c1c7798b891e5a082a26bc73b1a862e9c2458a59192a2adc2b9859f17422d8c6ac89ad0d5e2d6426b45a5996e006c4df8a0b1d6e1c1c3c98407067a133c21540df8036037c4ce83ad875a34b207ec61b105228fc4498b49170a197488d8cc081bf1edc201815f082e1654153806900da171c64a8fbd0e7233641648ea115f23df43638b0b090226647df8fcb1e260cf41ca80df2102040407e86df1b3e27a435185a49f9732542b98b0b152a3efc4cd861b082e28dc2b98d611a860184432898920b6309c4cb8b0196ee2c040f14fbf992a283c44f8a0a9f7b100c7c3c01b0fe93df62ca8fbc9e571d8c53b4f0b99b2396619e833506ae20f406f45979a6e1e52111c73b174e34dc2cb84fb0f62096c1114e0b9e8a400a696ce0b0d9e29825b1c48b091a2d8c7954cb38ae631f46e98cb297a7185c30d8573068a2adc6b08dd300e620d451f883b10b204845e9830306f20d0c44a882e86f30e6420d827b06f1225641a884d0be22252659c0731b32296c1cc841a97a727144e08c7d0d32296c5808bd299270e6452d4bd99f2a1f248b2464d88be3d4200dc64f0c9a006c794801b0c9a193c75c46498e8a3b6a00dcf6d00350a060178bd88037006c3248281186227f4306801b050230c46498b8d01662bcc4cf4c93803619241408c3113fa006c0af828118621834153895b11f627244da830308f315cc3d886a11a7a11e45c64c318ff6323a140c28113ba192414089fd0c1a192400d815f196e0a0464987790ee64524019848109162e340598fa521ee2adc2b984071efa284c74180b30dc6267c7e687bb130a0cf450e834d03fa31f472c8cb51861324e40b8f3b0ef3452401989fd091a122c4ee8ab721ee27243ca89b48503006c1408778918f1234245879513111de63dc8d2d131a006c65987b90c1a192465b8f0b13221204019840721ee2adc5c680b31f4a26542468f7d118e1de44cd48c7867e3fc463447799d060c641538779147e2f645c781a30be233046cc839908411de6059819b079a02e4335841f12c61dec3bc8c93118d3df62b980811a3601942c7846311c53c2e69e89909a5b006c3dc815f131532ce306801b02be192487b82a7188a32cc78589cf11ba26942b98b8d060603040618d2d1b493c2e65986491dfe00cc3068649054e006c0af8cb721ee311455b848d09161e54776c7b913113ade01989ab091a122c3ca4cb38c1a192469e8efe988b415c46c89bd134616742cf80c101863694350830516f5077e2e080471e4901fe1a28bf680373db4324807f07f2077c00d8ff713f9006e32481df13ee27cc03f8417054e171c4fc8fab13fa29643db89f5205e1c1c5bb8d6908d21dfc876821f04fa152c00d8c9a83bf01fc1fc82a70c1a077c7fb87630ffe0bcc0388e1f0f4e15242b98417171a358469e8573142626d424686650cd62e2c06185f31a65077e03f83f90c1a077c5158a2515bb2e3469e90f714a702cc55b85730d3a296456e86778cee26d20efc60d171a01fc0598a5303be192425d4a538ff60fe4327864d1f3912ee3dc908683bf1fec1fc83a7071a0b243f6407f9eda192403f81999dfe27f203fc64900fe18340cc81df22922e3487b8a25156e15cc34e87b1011602cc15389c909820c242038da5066e02e41ab896e83bf267c0ccc60d14a601fc65b87f70f72193c32690f7131a34f4245848d171a02cc2b98d61156e262c3ca8989080e3e7203fca53097619244fe8a53097601fc24e87730c1a31143dd84030ae62adc69e8b8d1ac243dc0598c95054e28944ee8a13143a3a0c2468b5903be26d47c38337067a261419f835703fa39640cc896e83bf123406080c3147e369452d870d03bd311652984bb133d01fe03f87b90c9227f403f87b9188901fe4cf8a5300e21d8c32687f700fe0b047fb4c458c9218348224a539eda3f2c3dd8a52851f3b9416c8b4f051d2e862b9859f0166101c848833c8cef2a5433b8a5896c715fc3d783451e163112529c6490c1a43dc52988e513e627dc4fc8fab139e27d48178a1b1d062e9c6b48cd30e0e11a42a5877f091e0b747f54a538c1a192487b8c951f960a9c3268a530ae62adc69e8b8d1ac212040598ba1144228344eb8a171d062a5463e8b63135e101c19b8fcd06ae1b7c2e080471b3d2d8e24580c301822d8c6d2871103bf077c3584ba19f962e843dc8a2a974318345c680b31a7a2adc2b990f7192a2e8454a848b14b229d40fe8f7d13592e86324860d1f962e340598d3d09022adc2b982a714a643dc64a85c716b21c1c5a9846308d232cc26b8407066e3e1c1ab86df0b82011c26444d79ac22e843d8830b0612001c45384d70f252e865d089a2996732547e5864f0c9a100c3dc80b31f7e2e8654a8cb294a743dc64a87691dda) (ReplayFast.packedGroup 6 0x1cec6a185730d3a2a5469b8a5916722adc006820914ea28fc5c6886101fa1c1c7968b7683e31a740f8415182a23bfa326cba70ee627d4817870716ee35942348f2d091e185e441886489770b74384877e82a31ee40a844ad90c22c020a8c7b702a10eb66a18ab70efe1df46ea8d9882a3054444f89a5075a27520a8c5c70e76265c3b987070efe0b5c7e58150875b1cec1b3c2091db50c0620490651fe63c32161c61b171a05a4335428d819e3c3a126c83b1032030473842278c2e34f20f8c9f3137e3e3c4d5402f806600bc719891c83a3263c07fd02908da265a032cf6d00ca28bc032897c81bf005c0e8406580ca03fc3b380df044e27f460e8c7900360a34113806501fe037c4fe89c90ece307403e8bc305820b2c1e387f3052a01b44da8a1d13ba247c1818695068a0ca40598a9b0b5a126425a84ad049a32347e240ff803601943b382271db1019614682270036037c4fe80650fe61d8c14a8c1d078e03fc16082cb139201f4034806d136a277448f8303068a0ca40598a9b0b5a0eb424c84b50b72094412681f106cd03fe00d806d13923254034895b11f628944da89dd06060d143d88e8b065202cc54d85ad09020eb424c85b90d8e25bc3a680b71f4d019600d806d051a037c11389fd00d23b6403e8efd1e66336407f8ff918de3d445f082c300da3abc7d2806485873d2432685ab0b8a131c778804681ff089c00d80df13fa01b407f883d21722a6a07fc301044e006c036828d01be27f40348ed919b20b0c39c8f331ea22f8407f8d8b11e61be207fc01b1ea2133c77e807d003219340e88a9b0b56171464f80fb01fe0404382843f04a21af43dd8cca8603089c00d80df13fa3b6439c806d00d2284c64a84bb0d8e20f42408a9a844f006c1468f2b044e1d9c3f5830100d201b41a1c7c321d50c061a1830088970f047a28e0b1ef2130a1a1c7670fea1fac1638bd920d50c060348eab00c90b8e4c78bbd132d089e146806900da006c1a18227052a101c66c8c6f1ea23d145f082e314421a743db82950e72101c3638481153616ac069830113350b8e036806900360a341a18227080e0a5466c8c6f1ea22f847a282e30f6e0a5439c8407192a1b1c2408a9b0b56034c4cc83018b8a3f347a942e380da01a400d828d0686089c203829519b231bc7a88be11e8a133c39c831900fa037c153869d0d921b1c6a18481153616ac75780d30896171424e84c7008e08747e6898b0f261bcc384825b041621a44368883091e148c296899511a633043324227803601b4146834311b61fec1538069060224b447a8a0f138a276451089b120561a74181834521761ec47548329040e02cc65d8a9b0b5a21e41d68d8b0932044c2dc837912da0b8c113430191020a341a187b706010eb600b864c8603006c46d87fb00da01f403483ad0602307416582c10e762e9c2408b35153616ac267883d01ba3a7c07f810104a24532180c01b11b61fec03683ad00fa01a439c8ba709022cd454d85ab099e20f406e8e9f01fe0404180914c875b01a403683ad174e120454d883d1f2514864df89ab0792274a214cba70652120478143ad937635944e04343851a037c034806d003627dc4fc89bd14b207f41a184071cb226421a1c9f70d3a3eac48e88e50b8e26a41818c271c361ec42bb882111461edc4fc8fab13ea1bd46b4852119350a3600d8403075a0a3420180df00d201b400d89fd183a1fbc66c82c9102e10a41a1828d0036100c06f815f13fa3074034873921623d3c25dcc950d721b1c2408f931bf90d0e509828d8806006c3f787c71a5907462498f9281bf32dc06f801b0b8e0a340e887630fe60a542b98595054e256c47d8933142627244da89dd06060d141e4834317e20ca40068dd3040e03046d291490c2e20ec41a889510b220bc0b7837883a3006c06f84bb03a1135e30b869f0d4220740608e371c661afc07e41d18036037c0e886a7054e01b476c87391e66088e5128a2b12b623ec4998a1316722b7430b8d3701f9074600d828d0b2a037c15387d503a21dcc3b187f3052a088c371877912b623ec4998a13139226d44ee86170c36200c2cb41d180360a3406f85c703a21d9c14a84c18b2a287434a84c083a315cc64a87b10d72358455b82a7144a28ac4ad8a131392298c463873b0616074426b44bb8ece3b62146c01b08060eb425d4289956e373c417828d05121ac225dc01b01be057c20184bb0d4e0a9c5098a25145615cc34e8a950e762ce45d38d370ae6358455b8d4301fa294c2cf44bb854e12ec20b8a25118f28ac39d8a59018a287225dc4031fa108e611c8a0e875b1d8c3fa400d8c360032111cf610981037e3db8595075a006c79580df097627644e28c31044512ee1d6801b1e56037c25d8c3111831ee44c644bb803612ec4eb83f9022912ee2ca82a700361cec52c80c513aa2ecc25d48b18606297a1d6c01b1e56037c2b982a702be100c1d688b113a6252c48a88dd13b2275c44f869d0e762ce43538a95174e34dc7e480fd171922c62018114913f26641cfc73b14b2265c062cb770e0e070c3bf821f050603141704239992a282c5068d65113d088e510869d00d201b411c82231335037e3db80de84470a542038f0a81bf037c65b8573054e006c3ea85c7156e35841118767052a0aac1cf8959138a26c41a2830317e21e545b1859c873f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fd45e1830120ca102424d800f1ea21edc123800f004a22847058f43191500363db801b001a04543dc8682801b001c00d840d03f600d401787390dc61f542e3800d1dd901ce75d8d0511c5003655b8573012a0034090830300e6252c4ec89d5044e309c69b8edb041229d434a8c7d147e1e3404f4073956e02540908573001a0d141e48073028504862b9800d129226e44e082271a6e3b6c0908a43060e2ed20fdcf87006a006c46880650816006c0f2c7eb0f8a3b2a0a1c345044e2adc0908bf70b2e082436287951a7904861e483d1147e20fc43986a2812b26fc4e9852105560c0c1a28df881030c0c19480c11046025442c812106f1018e18c84011c5a385c5eb4035806a001c00d80630eca0efc5ed406380c6101401a80651e51018e01a801b000e385c0328e2d1e5100d600380650036018c03c80351fae101404040798eca01e43f540819c5a1fd46f28fd680c70c642008e2d1896232c5eb8a6109ca04c42ee40358f6e001c04087650e72019403184050069018e00d80650fde018c01acd37156e15cc1238947001e004c0088607044e003401a86951efe3b6a031ccf9026241f403191a70f96050a040c01b1f5e001c3f5807900ca3ae203cc4eb1496469c3e482690dfd001e003807900ca006c04083f7165a1fd43ff87390eda14fc4fe81e503f61a9c00d8b2d0ffe0fdc3fa8739144a443c11181fd180a2d044c241fb83e207f4215833c83cb001c040801b165a1ffc1fb87f5200e01e485881e500361fd40fe8739221d07c664a86c883cb0fdc7118f128103020403c908882a32d540e9821a810301e44fe8079000e0fc400d8933142628940408eef14550256419882f104209340608d8c800f001c03c8a2e800f025400d85c700ca01e44fe81f1139227740fd82c30ec21fd41e3851f0ee6289434e85731426267c3d8830b061211642f885f30f7615cc34e87b106120c2c4ee893311f6256c50e81e5000e3eec359870d1fb5001e234844b000e22bc0a84459926623ec4ad8b8515ea112c3dd8a1c889711a4003881d114e28fc5c882590e9e29f2161c5c70036019403c809513fa07c44e489dd03f63ca420487ef0fea1e3c39c8a2500fa267c14685c10586118c5f08b850bca44bc19e81fd15710b0e512869d228a2a3426141fb944a1a742b9893311f6256c18c8a2b0cea1db439d851f157234dc1cf41f1812a0c6403c806500363f1c20087ef102e1d8484f8bd6812b01e4844807913fa01e404a81f103f61eec4c441fb80f202544ee81fb14550a263dd899883f728940fd869d068a15cc509800d044e256c0178ab706da006c2e38ab3147e21c44398289078e0b0c5be858f0bca33045c88a71122e3ad40e086f1055209fc20d42c3868a374c1138573001a2acc51f88490d3a2adc2b98b7b1c360c146d28b5085131d843fa41fb80ca006c7948131080a41da0f8c9dd136a0d140178ab7192a15cc1b68a2b0036256c5098a25143a089c0068b59156620ec14481f10ec21fd41e38dd3083630ec141870d0d6107c6032801b1e52031675381310032362a04ac07913fa01e40178a251426020607e89b480f3019400d80790ff61edc5d98459010203143f587ef07f629e404a40c5992a2532040c01b00f21edc64a8bb30ff601943b981fb0586147c04089a90c9a27da040c065003601e45d987b7192a1fec3b981fb08b232dc161851f00fa105c0628a0d135e285c4e185731e860c0c00689e70fde0f1c85d8981176626bc22c895711e21edc3fd8b3d0fd6112c39c8d370d92290c0408f50818b32548d587730e7629640f880fd1ab226b402580c488b31fec6ef42c39fae251c1238011001e004c8d580fd117901e603c897c83cb2d642b9869d0f620c24185834d190e374c02a88af02a2301468441518c360b0c5c9855680f301e40a8801b03ca29e432e41e5803601940f282398f7229b20f2c3011f61056671d876c80f3054418c80650036171c3b981e500f2273c4fb8fab137a264452c81590a3e1eec4fb84bb0d3a24744a788e50ee627d4817870716ee11a45c48ef3182e0e7a0acc76d02b23f5a03cc01b03ca01f40a8831900ca171c11c851f00f215cc0178ab708b2275c4a589b90d3a1cec59c8d370f620c2c1848821000e20644518893193613ec5a48257228e259c2f8882e88b305440f2801b00ca01f411c88810f72171c18c851f0ae600bc55b869d0e7629646a18d3713160e7e3d8830b0612353c1858309103a001c43488a709f609641b8839e80f323a449089bf141a01e44e985730d3a1ec4185830914b234dc40e800710d2229c27d825906e20dd41cfcca5041508e63b9876d0fea10248328ff3001e009401d88bd167222dc4a18d9f18d60d5c2e041e58f7226443dc81e513ae1edc1cf845913a907963dc899902a20194200877300363f1c3dc82390e721db428f853f14b207f4789833d067e02cc0f28b8d0f6e1a748d58a591a8625fc4cb8b8900963bcc2568a3e88b31c1c02542398ee6171c3db823883cb2bd42f28a4a82a325f400d81510cba1ee45828e3a82a3054450689f7135e079422c8227891a089a22cc9d7141a171c37a8c271a6e116410483d112f111662b9800d12ae24a44788a3f107e21cc40e8e8508b2386c23c86a709ad1bd63b987b91d0111662b98957125223c464a8a170f62386c63e845881fb) (ReplayFast.packedGroup 6 0xd60038639144a28ac34e86c7090216ac2da89ed1aca4632017c025000e1fe440087fd005e28944e489b513ba28ac18183c9068a10a2017c025000e1fe40348639080642c460e8739005e120401a86c70512325201ac0070ff218e40348025080642c40178481183a1ce45d2402f800e18e454d888f0b55009600387f9004a267c0038639052a0b34203806900da3962015c5a5133d009600387f9145e001c3fc9089000e1fe44fe80070ff2196c3fe8801004a1ce47a7802f136a2adc64a857312b628944ee8a2b143a3cd471f8d651a6e2a541a28b590cee010c45488ad1d0a366a012c403000e18e43fa401b8c9e2fa2003cf6d000d00360078d8b1ea2003c27084f0800f001c517897d000f001c032801b004a00d4031886f183a019c33a800d00fa01e40158a9b17ba3f7c069833309ba14cc273847f022a01fc0ec827705221ca43d1407f8d7607a479f402b803621bc60e83f700fa01ac03284950a76125c29a8f510bb6178c21586b7005604a439387a30d7a06dc11e8231067101e6031801b000e00944378c1d00ce0fdc01a8675001a01f403580651e8201e454d8bdd1fbe034c19884dd0a6604542638047013e177c35b83c30c161cd40b0807e813f011c8318e7d026a36a403fc7a3047e0c5c4cf407990de30741fb806b092a14ec08a8f510bb6178c21580150d6e0f0c83181290f7a06ec7888357062e041c1198e2080cf00d47a7801b000e0094031886f0fd601e43ff803500ce13ac52686b70e6e1bea033c01b000e0094031886f0fd601e43ff80350d72019c5ee84cf1f09019e01a8025000e12547844063806a009400380650036019c03184011f8e1fbc3b0853f0a8614e440b85db0bc62a6c2d5812b01a6182c2e285171e9e3f1c39c8f5303e207f4778406780ce00d47a74067806a0094003807f0eca13ac55a8e2d15622a0c09581330716019c6268a5680ff00d4012806b000e006c04f807f07e2307485887390ec23e4c0ac407f800e006c04f85ab153600d47a0802500d601943de8a4500fe005406e8f93020203d406284dd0bb6144c2a387390ec20562062ce99062e2a3c73d409f992a00d4012800700ca006c24085430a76125c29a8c1d17b6176c2f183f100e21adc095838b00fe182c28d87a3036e1ef40f38bd103b101fe032801b00ce29c435b8275097a319c75940358f6e00d203cc86f0b36307201ac025000e006c53c803509d601e45ee87b9090212544ca82e3133500d60128007003629e403f88db006a133c3dc899b133225fc3c9407f8036027c012840100fe3f1a04fc025000e006c53c806b00ca027c43788db1dea307204fc02500d6001c00d809f018a125454d8f931b2629c42f187c50a7e0e22062c5c51a8d027e0128007013e16e43da409f8036009453c87b903a101fe3f7853f006b1f142ed4025800e019400d8117006a027c058807d004a102406d87ef02422bcc54d85ad0f7a01fc08a84a7066e0cf41ac843b042a06440e981250e3a1af203fc0b101a204bc54d8f19102a1262012c025013e3d3a012c007006a027c00d8f4100ca045c058802507f601fc062811507d2307439c8f491c7e120406b8bdd15523d4c70684e5030a058c2ef41158b8a23e2062c0b101a204bc54d8f1909321adc39b8fd8804b027c003801b00ca045c01a80b11392001c00d8065022e00d404f8121031616b40588bc3153612640978965030e177c4b785e309ca182c0b083c7096a01f450980c513ba247c01281e7133d009601281a303fa39fc20f40c597863da4706409f8f6e006c0038065022e027c0c58a9b0902045439c80c4822b001c00d8065022e079404fc7b7000e307439c801b00ca045c04f80db12622a6a04fc0350036001c08a8065013e045c0ef8aa9016603443dc89651eaa262c4c48b611319077e0038c1d0e721204062c7b9018904be0688dcc818b23343634035803601940038117018a050c60e87ef006a01f43b6878703f6036c54d85ad03be088c35b81f50926129c6c586bd025e243c19e41f58ae212642e287bb0d7a00647d081f48447036c54d81431d2e43bc69a86bd08be243c72941df800e006c032811703f6036c54d84810286307439c81de83f7001c00d8065022e050c60e87ef0eda1e3c3ff80c500fa00d40fd8bdd155216ac87380b301a217144b284c7007a25bc07689dd0346284a0fdc01b000e019408b8143006a307439c84811e9e077e64a86c682b328ac35c8df70ed1050e0c581871c522a6a08bc00f1cd1027e8d3872304d20ebc7598a57013e308c70640c5800e019400d8117018a39a204fc40520f6004c7064035800e019400d81591839001e0038cb6801b13ac3b28f9b0bc604a449340078036001c01a800d0eca38b4275806b0f0a1c0c72380151ea100360068f4f001a00d400380650036027c0a183f700fe1fd439c89fd00fa15cc7948a1d1c7e244476d848103fa01cc6068b3703bd050e00d8065000e027c006803502422f0c8328409048904863fa8e050fdd027e00689fd006a003426040958e8a0d9a03fc7ff222d009603f89b4801b001c006801b0eca1fa2006ceff0f6e003401287b91f190096003801b001a00d4012807d0fde025424d809f20661ce42068bb71db607f419e80cf0b8210ac7a283c109862fd204fc0650dad02563e28eba804b006c032807d081a)) (q (ReplayFast.packedGroup 6 0x2ac07d805b01021204257849b08be024c03e8603013d01f603e80af1576181203ec5e500fa032c2c64093831a1a2c06e4081831603ec04d8081012611cc26285630a26142406ed12f0f720382040c18b01f6063436a86d900321ee404080dd098a3d14289912f01c3284c06580fd0b19037600c8463078215bc89780d58b1e032e2ba857313e102062b184c50ade1a2a039c0f5008a01cc03580d10f76020400c8f26810303d41b28073035231540678045062a333a039c0f501660d9402280dd18aa03540da80731e96125459f84910a86020400a80cb0f72086c128843d085a1fc4080407381ea03541b2804505de2d5412881e7042201cc06684930b52383206ec0f506ca011405380ab01e2045404980dd099212442498f4b01c20bbc6f341158032079c3dd8b250022020424a8f2481bb024c23983b300ba0bd406e40fb8766170c02e40f581f616e407a8365022a04a418b813507e20e3c21f8bc92032061411885a4826b04541b285bb01ea16e407d80450f7604a409a87fb062e001c0a1843f0482057e4fe8a13140e05662f380638c1e018a0a1c0070f7604d43fd8605062e07bc34387e70fca0fe41fd83f7085e3d2c80c80dd02ca12fc259805d0a8e137c8444135826a0c5c0f781db0d0e001c224844305de0fc41fd83f71e9640643dc860502ca01742ad85bf12461d9426f8f230a8d04d63ff8aa482530edc08a80070b7216ec059811793fa284c71c8a06822b16e42dd80b30f72040678e8a1281fb179c50340dd81ae094421f83330435035e036806905de094456d843e81ab0d940228c55099613240d7851101630ecc802805c80e7086c036806900e5027e71989fc810300dc070807f83ce083c127407988c60f0428c8f4d0f5240c2039c49b002e0382032c2d507960ad2031cb8517be19942318a3a803715d450440138af637ca006c00d00261edc5154013801a183400387b714662e04512400d8c1a001c109801b0c1a001c00988a50c1a001c00684170c1a2b1464a8007126e26dc5138a151a9a24e45cc8707093a1b1c07e8b771ad2152c025906f0efe11a414182e11812123a009c7b91336006c3dc863b0c6e18d4306802f10162e044d789f7002615cc489896b074e0fb40da838d057a1112017c0071341006e00d80070c1a1edc51989b5005e277200dc60d000e006c60d8a3080371834003801b145a27644d8802f88463d5a00dcc950c1a001c00d8635001a306c306800711fe257c4db89df13fe24e43638b631db5006e30680070036306c4db401b8c1a001c00d859518363254306800711fe257c51389df143e2854837893914361b1c6b4846f08d2152c24784bb1d063faa00dcc1b126e289c50a80fd13fd003650f8b81142d001e7b680070c72003400d802f0eca2e7c47387eb0ffa027c4ce402f803600bc0038639001a1fac3f787671a3a0194517402f80f2006e00680070c7201cc79b80070c720034039806300360da4515401b801a01cc00386390036018c4ee85d30fdd006e031801b082e001c31c865b0faa171c4aa89b500fe02c4566802f01661c7c5688a9b0bc616d4695401b8036018e00386390f72018c3f7894300cb01940034073801a0204039409f8f761dba040c0070ff2267c3dd80070ff218e447387650ffa1dba039c00d010201cc0038639018a027c06d811680e7003404080070c721fe406289fd1e5203740038fff0e7210243fc85731266256c31c86c90d8e035c0fe84810402035403989851192267c1aa8f0081bb1a548c640d7800e3ffc39c840902ce15cc32d87d50b8e2a54364863103fa397c5c640c58ece0a52040c0070ff21ff40068a2b000e1fe44da800710021fe44ee800710021fe400d85c70102027c05980b1868a2dac4e4409f800e18e45688a9b0b6a1a0475d84988103196c3ea807f936a27f44ee895b11f624cc4e4857307920d141818dd31d160ca41048207018603046d28d3d0c6234442928d370102009628285071709006e0af80b11e51003603f801b001a009488e8a28804b00343b98a2f000e18e4139401b801a009400386391a3a01fc00d81431599006e00680251a3a01fc69889c7003626cc1818a23210a27ea03fc00d00f3001c3fc8a2e80cf10043f740138026003c00888bc806b1eec77b402b8a4a10dc3be400d804a001c31c8035001a2b343f58143022e29fc29f90c910de2a6c2f185b70802364a006c025006a0034003863900ce4224455801b046a00aa033c025006a00340338d310469019e00386391bbe00aa006c067004a001c31c807904e636ec0098011001901e603380070c721fbc2fc8b9f00f21db40098bcf159e41d46c54079800e18e42fc8b9f0a7e176a033c0070c721fbc032c5f91d9500d600387fd10021fe45128a2b0e7600d4015ca2b144a1cec34e893311f6256c4ee85c713fa15cc363848d09161b2401589c90b2e0e7a015ca2b144a1cec34e86c903fa277425d89fd0d8e24cc47d80070c72171c1b68065136a10047e390b1200e00aa032c69d0d92122c24685730f623a1443a88a31211018e0038639173e0b3c3f7402fa1662b32012c0070c720094017806300ca019c3b183892111019e003863911b64222032c06d076a0a52031c0070c723cac139402f804a001c31c84030fdd009600387f9145e00bc01280070c720a5439c87f90ffa) (ReplayFast.packedGroup 6 0xed6179900e86cf2cb443d8366873f387c3b08011066d0e2e0da83898b761a4a1bcc3cb079a0e647ea436990161f4a1b3c64302bd0cce79c8f3b17ce057a198c99118ea18640174325831e00da188c1b70f450c063098b80815302a46f442e38c860b8a176c545006d0b06221844905820bf2171c64502bd06362a0818d02bd0b563c587890d26060c34442c38eba1d7c0af42bb8e8625143be42b58dfa14fc38042ab831e057a14bc35915c50a561fe8e028513072c34a85ed0bde02046d78fdb0d650206388808084ef161473c418787260e340c3841284e71014201815e84a3194c0af424f871e0a5c0ab805c849b09c41c941f9901a07e2123c69f195909161f7815e8483063c5f1423f8e32159c3cf423d9a4e456c51f423590162a8c221423385220bf2118c9b11736260a113c9bd060626a2111c3571945087e3fe863f0fe1086e4818599193105862dd804502c100ee249803a8427277c00389d0841b2074685844d0b1d08060228cb101a62e540c18f3c83f71f6415d87dc83eb0d9455e41e982be190c79b41e58812057a0efcb3f1b3d07467b7858a837700fc2504191868e080c5fb83db07ba0c0c5488dab0779058e10183470d921eb4195832702ea1a7c3668d55064a02ec0608da51032357468f41418af6188c0a0859d08aa13620b0c5690db2132a0afc15f12850336548857b168e12245ab86250199057e3dc8f2882a30bec36c8c0a8287183448141358ad2131208ac05704d23e52066c0c114ea1b343658745198d00ee2dc804506c603440668115007504a6050858c80f71a24348815d00f5045e269874d0dd104163a08bba82030e6c64940fd8ae627ca07dcd0301eb001c06540e99a021f4485440e1854a163a06ec5671bad035e1088ef08163271457689c0815f1c3c76b409f890a121c5204093889a123a040ca870efe3bcc141821f1fb501f650185e7141501e650385e7142501ce6588339066e190431e8ada80331a943d84011831a00da007c7b9001e026c1b2801900e616f42dd85b9008a1eec616819300f200440ed8a1d1426057c34a80070d6640fc2c4866680f30024509803993fa281c2f38b1c802300641b28c2d062e10e45aa400f80e616e42dd800f0902038400389fd207e34f2007c07300f20414053809f0102003c03685b90b7616f400c8365008a024c03e825100222d540e98af3062200e44078b6480f3027c040800f00da01cc2dc85bb0b7a00641b280450f7602c4616809300fa016c2ad825100222d542638aab1f82074c2188078813f00641b280ab035e30b2040c019008a0d940d4810700d201cc2dc85bb0b7a024c03e8b5500220c441fa8bcc80fb024c16982fb01c2001c4fe85730b1e118c2638a2b0a9224fc3c0401186ca01140a88250801f01cc2dc85bb0b7a00641b280450022029c00787bb01620bbc6e28093001e00dc1288adb19b20b1403e85650f461464263407d81c2382c85890890b4e1bfa008c0730b7a004403e80091e5200640228365020e0bbc06b831116a901f603985b90b76038201cc365008a0bdc01c805c802301141b2801100e616e42dd81050f7602c407085bb0b7200dc2de8045001200e470588c908e6176c28984c680730d9402282fb0aca3c7c2638473007101ce00c8365008a043459580dd18ca026c05381a90f7201cc03e80110102027c0708f6d0012368c2648d9f0a220bdc02e409f803201141b2810d014e01cc63281a900fa004404087b901360374595803b08be03847b680090bb63d1c6d140818b62124c176407d80e6006458f8073008a037403e8f6d0012020417a805d0ab6137486584cc810300640228365021a3db400480a701ba09445aa81d3007207bc248900b00b901f63dc8019008a0d94086809b16560382039c7b9003201141b2810d013601cc59f85410a6e1b6c00484c508c60202039c01918ca06a40228365021a029c5958037002245dc022801918ca06a459580728023079c106801080e716bc01bc655000e196200cc7b9013e006403e80d1019a01cc36d800901ea037409b80d306ca011405780fb05de0b2c12480e903ce017401b847309c6434207dcf4b082a12541d0839304d209c402e803708e63182057c3f91e623d2a00cc09f01ea01cc03e86d501a2033436c8365008a1cbc00c9083015d035632885aa803303d406e807d01a601cc36d80090daa011400c849301aa131423983b300ba07bc0748ee7043503761b280ab035e315206ad03708c2142429984f2813f01f406880cd01ea0d94022809f015e124c262900901ea0d9406a8c55035e02c206ac365015603c407d40af806e079c1068f4b092a131429b8f2e813f01f406880d3019a01cc36c80f506ca011404f80f1035e02bc7a580b108e600dc0f3820c815f01b4057801908e6086c074805c815f00dc34383a11e623cbc519860d2209027e03984630db6002407a836518aa026c040c58f0aea281a03ec0730db600241b2807d019e020404d80ab01e21ee405780dd013e118c06a40dd8aba158c7a583f301f5027e02280f50f7202cc2628481013d02be040809b00e61b6c049c00901c1020603986db001203d405983650102315203ec0730db6002407a80b306ca011403e8ead010306d43dc81168013001c004407d80e6406407a80b306ca01140358069031606a40c68c550136))) (q (q (ReplayFast.packedGroup 6 0x28cc297803106c20ecc45b82a70b8e27241818c991e2e0f7c5238def02df02cc5658df5021620d4030821b0156216443b87b100ba073413c86e7027f0dec1c1813f02dd22ae1e387d7198610fa006c76d06c21efc30686370c76057c455800d0f7228cc48189c907420fb461948b787da0e3415e843e915716ec0da85690fa23a22452c575193922862b185f70d1521be56184428df31be41a3876c87171f2c1604033836a0d843468033071618f42b1815f07663342422c569202e1f443e2c63d10dd1be600791928adb06d437c451d8fe6057a1dfc80107d20efa257c7ed0fd641ac12844ab86b60fdc65144618c7a2c3a202c35d164500ce3208c72806300c40198ae7124a1eec485412d8a5e2e340608ceb0fba07ec190884480fb10141c68269071e048c02e889b18a21fbc3e28405184604b40918a4f0df61fbc3fc875b0e720614003806900d61edc3dc88a10a3a11842b68b33090212ac25786c70d2a280c4fa8a0b00fa018a450c45b08e62d9c8b1889f8662265244dc27104d204b409184e300b91ece3d9897c912b1b6475248938bce2faa3c3c56102bd1dd6400877488571b642b48bed05c6054439482fb0ec2057c0d6842b16ea1a3a392c7fd0e4a2fbc3b0878683f307e43944127824e0172447c3651afd129623684a48a5f45fc4ad42e1855a0b820ffcd5503fe2b9c297848e910738543334685835a1a14161906890f70d84209487585ea0172437c64102bd21a63a586e884c7098c0af48619002323c43048498c7e2004790884890c3200440a887b0eca057a424c8011e7221ec0af483d8d2a27d240ac7ed0fd60fe417147e58ffa1f92401c60d0ba11fa62bd8a928fcb21ec1618c8f0e3d11462288cf28fa30bcc40681b50826111c5ba8fe48f97016c02b86088f930c5c3e3c7bb03ed1f060988a6e8ccb152c30886648f6b16e400484cc8f53113c26c47a1918a28ca2c4c6150b111a6e34d8a508e7f152c39f8d688f332e14231866513ca34f23cac1a3069603b21fec38d07fe0ff40af4793814e026205cc0b91cb91cee515873b14491e3e4e489b5148e28ca326c0d31946399c13890e10b4e3f8429e8702877f0fdc1ad81b50c9a110c14d83be8f1b196441d8df11b0d084e3078619042518863108625107d1e2e3078d211c71100e3f587ed080609423c3c2e309591de65158e8714491dd631f85ab1c963e6226dc74509b51dbe3f5847505c51db63dc89b4893f11b42448bb7093e1dd435744ad895a1fba3b5c2d30f491da6022807f0ad216ec62c84cd08b6029c8b6810c8e6b19043b5472f8d960ae4363431f863e1ec2128c65104a11ca640682fb0e4f15a467847258ffa2fbc38fc2e30fd51c763ff90f48e13192c323815e8ad71e8462d877080330c1400c45138a2615aa37cc5bb1d111bd63168ed08db70fcc1fa815e8daf3f7411146d59eda28ba361c80d0766110c22081b30d7b0be402e46bb85c61fc2352c30311a90eae1d5835307d62b8c52486a38d46061400a46a3a26e061400b468790022d12215c1ad08551a0606c85ac8cef2bdc3aa8e0080e716dc03946598c523b7a0fcc7cf03f107d60da880d03e901ce1ad80728cab05d43ee43258a7a0c92327c7ad0d860caa286c5750a1919360da835b088d191636c8bec885b10ec3ad87171cca41ac216840a8c73233c63d42af8aa62da43c18525055e20ea0f0c71103c233a2318cf11161e08446b5417f85f61ffc1fb8af30c622c240bf8fd28c630fdc1ac844083f30bec2b486d902a21ea438b87250e5a2b3c59d81f90366151433d8445059e057a30dc3d917fd181e3a483d70fb518067b689c68ba7187c71586668b8327243dc898a84030d742dc82008b7f1fe40f48f3b09830b8c3f744a78e7643b200fc01f0981020602980808577001c25341378d2a0aea08bc69d022d049e0938de8825b04b46f440d981b237a2052c0a51bd1029e0538de8826704cc6f44017802e04da00ac015026d16f61a58db28b4f12542dc85b08b4b064c345459b8aba12542614597927e1ce461487ed0c7e205a2c4c5e715e115c62ba8d408adf15d42f684fd0b15156e0368069006e03121b3c8011e760d9a061c62501862e322abca071426183c4fe4521836635ca28dce91146512ce25989888a23284c4ee81a312dd07a679d840903d1141667389de89e73db44ce44f18b5a16cc2da849889cf06d42dd868a85d316d4590409787d6378403783a716be11042218c5304660a4402e8ae31e02025c6f4827516fe1c8480682e889c30cd415f836689af165432d860f09ae40f226ec09b1b7101ce069807289af001c50244c18b9a172c09e844f14a912fe0598e48897b0fc422144b59a1e2852259c98d07aa2682256c40502bd129e20080670fda1514803876d1f3a0b244a983950762025c09b421985960862250c63f0fd5126e3288f5889231d943b3815e890f282c5068707141d10de6dd81e5086d11fe3008aa288bf0bcc84944598aea25ea225c06b00d21dc221dcdbb086e11dc0f244399c7a264204cc0991bd110de7fb82e31c7510be61a8996885b1fb40c787ea88570fec22244298a56097443b889b00c218a427b4413836a2034224440d80d22ea21f4c47706cd0f6e17983f9088d093e28d8b75049d0f2617687ec878710fc3e083bf9f860cd21dec7611f8d0ede30183b90f31) (ReplayFast.packedGroup 6 0xd8418b800900ae0a6414986a3087e0e4c838409980e207340064071801a002400d80350f7216e43b686f9001e0d843df8481092612540388099035e01742d680f1048607ac18b40998f7e16541b080e30f76032c2d680d102be0fb4221843f05e6203a038c3610cae16a40d4818f0216110c21f80ab0d7a203a01ac5b906c201c432882510ca60fe410b81af00ba0bac22087ff05fe03dc24985a90d9e04e404c81030069026618b81eb013103de2dc85af01ee077a10bc25107f219442dc800f06c2110c21f87ff05d60bfc02e80ab02160c5c2d484c303ef1eec77c81f680e316e400783610b5604bc06f85ad092a057c3dd87f307f211f417f84cd01ee10fc1758ddb0fe9006e00685b9001e1efc03881af0352017400d82170b563b1424a851c842f06bc02e800f06c21efc12882eb07f211043ff8ec48037003c3df8ec50352002400685950eda1be4007836101c61b4417c801b0882085c32b815f039a0fb424080ca842f16e424a81cd044e0a842ec401b85f21b4437c800d001206a42dc876d001e0d84071879108621e2410b81cd0c1a195c29e822705261bfc64a801b071a3a7200dc3031206006c3d84227844e0c5a10bc7890da2165424084950196057c1328261042e0b42038c7b9001a16e41b087bf00e2124c24a84b70286043c08880d10156057c02e82eb03d610fc2248ee707f21e4440740718f7200342dc800f0b560d843df860d00e209441fc816f1d8901c6038908b02df110c3ce843e80e31efc3d0880f10dd00261b0800900e20ecc00685b90f720644119827902be16ac306816f05e610fc1e3827e857b017405587c884ff001c82742798b72191c2d5423381a2192c2d841f39d3a02245194191800e00342ca876d0df2003c07184810f76032c3e0819080e300243dc87bf000e00342dc85950eda1be4007836101c6016c038880f02de0b041d082330b55050e0538243021501c602d800d0b720d843df80710aca050c1d087c1116e064438484c30a2e457a0a1c5650f7e01c4003800d0b7216543b686f9001e0d840718143021607cc261823389021eec06541f380b22f2c28585170bc1050e2b287bf00e2001c2dc859501c61eec0658481099603cc2d740cb8a5e00c4480808d0606291c48183df011237bc2988001190502364e08bab12ed022629780310606291c48183df1932370c6f7853119060184046808910ee1ec4603838304fe1b9a004c7b90f7e001c00685b90eda003c0658071001208cc24081f301e21eec48085ad028617020f9c1a9001a12540af82f3092612043df8071001206bc00385b90eda003c1b082790766017418b8f9703d607cc2e08243021a12c43d18739148e240213cc00d09021efc0388009035e16e43b6800f0aca09e430685ad01ee1ed42858517214109e600387bb0b82240c480423380e200242dc82330aca132c135c0f70b5d08ce0d785b906c20ecc305805d04660c5c0f585af01ee2f2c1218935099108ce2dc822781e216ba0e6c5b90b5500260d48191039a1c240af855f001107361d0800f06c20fb42a6838d04c209bc135840f0f9204cc081900a83230e84249849502be0fb42a6838d04d604ca065c1a9001a001c3dc83610f7e203c0b78f49001212540c880cb02bd00262dc85b1001203dc26541918f72001c49f878e82df0034384860d000e1ee43df880f06c2032c00391050f41032e1d08b5e801b1ee43b6800d000e003c1b0816f0196064401cc7ff000e0d841d08aaf07e200e4629844103520be400b8015014e1f22065c00700f2032c0e689c907422abc1f88113071a086c21f81930cce360c500421b857a08ca0e6c0070aad06464e480cb8a5e00c4065416f8a5e00c4003800f06c206d440080391392032e503898513fa23ec0c84039874212f2006c039001a1db437c800f06c2038c3d087b9019627f4512908513fa284c3d7861915920c842cf40cb893a05bc1cb83b3074213940e680cb060627220e6c5e513920c0c1ef890306fa183408985dc82df12740b7821b13fa33ac6008ab70ae61eec0e6858f0a06089c18189c90f8209e415381fb02be183463142798a5e00c41838305107e28fc742820d08d2393a113c52f006233ac6008dc316f6114441d88910d2a11c20e6c52f00621eec4fe8ceb1802026c0a58317111a07346e18b7b1076211c0518d1b0d2a40e20e6c0310a5e052c18383030146272442387c1071a20ec1e383ed039a07ea10dc7bb01961ebc181858d0b82026c3e08317111a0e341e383ed0fba07363ed815f0c1a1ce43c28fb882df179435b87bb01961ebc181858d0b82026c18b87c9111a1bbc68c901e8197284c4fe852f0062370c6f78c71107622445bd8e730ae62adc5c2861908a637540968470807300343b680390f7228ca01cc0e3082e1ee401880cb17f201e43ee81fb07ce281c4fe8a131b062b044528039027a34ca006c7b9001a1db43dd8a3313fa032c5038031156e3004311812d143900362dd81b5001a22843dc865b0eda1be40e6816f146630041138dee839b06d400685bb039a003c37c876d0cb622841d987b90436057c2ae868b0bca0d843dd8279013622f65be89fc84f30c5c085888d20320e4a10dc3b302ce1f040b7c9c90a5e00c42e38361060628cc64c8dc307be3c5c0b78a46839b00343dc876d0df206d42dd88a10cb6)) (q (ReplayFast.packedGroup 6 0x10945ba871c8f1b0fe41fd815f0ffa1d8440a478980c221f23c2c36518b91b0e1a985670ac21b6c36147698f723d8a3a3c2fb204d1cde75a8e09150d1c262c1808c8df319646c4810a8653064445141ab81060ca206ec05b01b9043e37e8f730f49033e0d580cf021d18f60af85610c7a2fea377c46d12091b9e08c81cd8146073442644ad97de126c12884ac806b047401a46df8fde3dd41e4411f810a04f408f46cf858222a235ec5e7170d1ade3d886e90dd60c2426a84d104ae11c22f6c46f0bda2e1234cc65903f6050a33cc20f16b919be03c8bea8caf195c0d3428795ae042c143465782062172329c04300ab0154457462f88022bea310c03f0f29182e438814289af135c50740c982aa1a8a032c03f00ca166c06445dd956608622ecc497181d16a607b887c8b37214409c417d82fa061408744a78e0e129a0c1cb3f002200dc0c1810e8acb1b643b4456382aa0a522afc747028515461f782c2864b1fb419286fa8a9301b4034803686d304e4435820a86971ebc23e40ef95460da2064c1a306961e5406480ee8a7b0364733452f89ea136228ec70713a9143e03687610621142e1b190048a07100469f8ae089af135c4fc44f590e6050a0f2c40703c9139e0fe8f1a89b7042c6b6407780ee26821bcc2c7083e0de421044cb83360b1a05fc0bf02dd13263a082ad0efd130e03683590db62c1a25ece990a9912de76d8a1e896330bc4ce447d8646168223cc191027111ce4c8857b132511c60b780ca88cf11b454486af05160c3222cc10b019504b67c486b2806300c409644538a5e320221ec0310a5e1882218c0310a5e37d2214c0310a5e1e32207c0310a5e136a157c0310a5e0aba1edc0310a5e222a00fc0310a5e007a1d6c0310a5e10a2040c52f01010836018820c820314bc080437980620de2144c0310a5e0a22057c52f015d08f629780310479027e018852f013d058e018852f02c50336297803101990506297803102810e2e018852f1b5d06ee018852f03750c562978478861b14bc7ed42ff80620eb2140c52f05010bf6297883085d714bc65a42d1806214bc2a842c7806214bc6cc42c18062238215ec52f116501d60188074854300c460b42998a5e00c431742938a5e00c480a411d806214bc08e427f806214bc6f842798a5e3e9a135c52f104d05c6297803102e109960188e8484c300c42978e6c846714bc0188cf4846300c46c742278a5e364210cc52f1b49085e2978d96842700c468541f7806232ea0f9c52f198107b6018869883d714bc0188cee83d300c42978d2683bf14bc0188c9083b300c456341d5806214bc64141d3806220920e6c031104506fe018881c832300c4410416f806220620a1c0310a5e28fa09cc0310a5e20fa085c52f006220ea084c0310a5e20a2081c0310a5e20d2030c0310a5e018207bc52f106d0156297805481e314bc41940d18a5e296a065c52f105d02662978caa811b14bc521403d93a6084c4e7403580620c32019ca1d1ec20a94359401b8eb63cec0f486ba801b1b642614009801a00240da85b9003618d445083b30322042200dc361001a002401a87b9036a16e400787bf00360e840198801007a1f2c3dd86df14661cdc82e8d5305fa10fc1e383ef0fb6057c39c90e30b3500f600487b9001a0d8401a801b074200cc40081b50b7202342b1868b007a28ca046c0090f7200341b0803500360e840198801036a003c3dd8a33007a139c2a4808d1c5e22ac3eb8231143102361d0836121e21f7466d83c7057a3e0c1c6403d8c1a190431e90f10fba057c137881a806b06d42dc88451d11006e00680090f7216e42ca876d0df2003c07180350766006c01e87bb0066200451989c9019630dc64c40338f7206d42dc800f06c20e2c019403d8b7219bc33c803280371db400680090f7206d400d403580121ee400681b50eda158c00dca8b1456272465f8a3280131db437c800f093a1ee4004801b07660e8427a803d0d4e00c403c8a0711f6284c4e488a50aea0c0c12387b10b1600d43508083191100f64e48a07143a0c0c70740358656080c4c2401b80121ee400685b90b2a1db437c800f06c2038c00d8035062e00f42408493092a029c3dd8099020603cc2d6808d01a2314432980ca81a3057c32b87ff07b5023602d87bf0582203c329808c8133120404681a901a2043a046c059002a057c2a6892b0b820c0c0788a5f1f6a1c0c28790ea807b0d8401a8317003600343dc85b9001e1efc11385ab0b5e1834079803d02861eec79286df02de0f1c10c81d9058e0944827403d88e6402426240358036016c00787c703b607b40ea81d3011a0c5400d805900121ee400685b90b2a1db437c800f06c2038c04c8015006a0e4c12883f908ce1704181810b0b521efc2dc86df01ee077c21f803d05a608bc4c2410b87f216e408585af090203c452f8767191e10f416840f18f562d6c22c409983520344085408d83aa07b400d8059001200342dc85950eda1be400780e30b5604bc7978481002a057c1c980cb09020fe404687f50f5606fc22c408d87f21fd40468767116101c63ff849b0a3900d60e080150726195c29e85450e0607ca00dc009001a16e400d803500e2026407881a90cae09ac59f40f180e200342dc85af013201c40068009003600d42dc800f06c2034432b8b3f0a6e03cc261831703ee) (q (ReplayFast.packedGroup 6 0x351486f8f6f133e02cc130835701562614616815b062d0a9e4e483bd13f906360a9871b0e320b1406a875b031a001c11a82a7064327242ba83aa854f0a9c7b687bc854f034c199800704463c443f38d070e06355c2d9418d9eda313409d82c50036090c20b80d5000e08d43b98a13031a23ec5178a1d0a2225bc1a7873700f219bc5c7866d232e184443a418d82a60b144e48f6d0eb60f1c3fa8251054e183406a801b058a090c3828c4d0276105c0038235079a23ec5178a1d0a2225bc34a834f171e2a1c2f4866b169e032c497810a82a7054c256875b189a0c94204813b0e321c14162824301aa28744da834511f6001c11a86950d623ba44cf8e99078a1fd41e3881b1c120634183838a831b1ec41238a670b0605bc6da41538812006c626813b0e0a0b1412180d5000e08d40a988fb142628744fe8557136a3ba42bd83450d2a11f454387b10916071c183816f1c723dbc19087370195054e00d82c5000e08d425082c50486105c00d87050eb63f1c317855b031a39043cb87910e361c6462680d5143a3ba488a846302a6131c02281ba831b10040c6833d066e08541ae81ba8943284c5ef89fc885b001c2ba823488133db41628a2e878b09443f38c32864b3f1c422856304a1090e12182c58e2e1fdc00d875b14ee12bc192424393ba3bec4ee89c900e2001c11a82c50eb6387c06a83aa80371d6c3fe87ed0ffa1f941218273085a27243ad87fd0fca090c139842d094227f406a801b0ffa1f941218273085a001c11a83bd8af60eae4da830315de2872187c57b15dd0b162bd89fc84871d6c3fe86430fd508de7aa8c7681ab03543fe875b046e31e438f423781aa1ff472841f18812284a06ac0d50eb6204206ac75b0e2a1bec267860d0f6e001c11a80791aa103265398f0504de057c12884e90a76090c2d9401b8ffa006a033cf6d1e9e1ef47b68007080207c4162823701923c4c7a783bd07560d5c187860915c2140c0c2825102be019c2a180d5102e16d41caca25143a28ac1528b52858b07c4200800700da20cc1628f13078a0e541ab830f0a050f167b6800703e21004036883305923f1c1e283bd0c7e205c1d5899e877b07c40038725072a01e41de87631f8e18342a480d30a6d0ef62008007046e03247898357061e2b84281818504a20ef40af43959eda45e2107c007046a18341288c6d13f907c6200833d03fa3d3c003820f03ae0e543e481891f8e1ce40f8420f8d463d3c2008337067a07f410a8297041e0d5430487391db6265a351cf6d1e9e100419b833d058a0e3418787bc8a6f0eac4ee896f171e284a1e2c06900da10040038e411f3a0b2441942379a721a8c40a420f88023d3c19b8355052e0cf410783c5046e08ec3928827182609443d58537006d0f166d48c490789209e2008f4f1f8e1d663ac8a1c8a6f14dc3d146a39a7209d402b86a2903b001c11a80791b051f261c6883f07291d6639c8edd0679191641386fc8c133db43f6881d0fe9054e4cf8e9915c2254c422815304de1f2410a83570a05145e3ac81091185102671c89fc837725bc4ee8007046a06ec5098557146906ee003823506321dcc4b7865b0ffa006c51281bb0ad2102444586450ec2057a204c7fd0812311a0aec0450db2001c2b485bb05c61a4434484cd02ba145c304488b8ede26d20ddc9fd0af61a744f69115161a1cbc72d81ba89a3162c2c680a1071500d604784d509a200d236fce1d13bd11d61fb86df0fde11d419a82cd04a111d63f5847504a1195e003823489970684265432b828a107c56586590cad02de18180b70655182e305825c8d33179c4e945398a8a14e434540c983ae0324615453f9b121a621fec4d509a211c20c3cd530e021bf40c3853f07f921d60688eb09087246c334c20b0392001427d432d843a0dac334891a81470ae442381ab0146052470341ab810e06aa15cc8430216352415c832c8f8f1ebc3e3484b8b1a0a7c3e3c57903a902265658303011200040ea45a78446079406986510b4d03c6078838b10961f1a327c4631dd1114e32785a080fb308c1c7838d00fa049c24886fa83b30764229866a90df20241d383f11c761fb4176818914c91b3636486cd0d3e123a42ec1031169213615b83da81bf037c12141a587ca2b7a041c083037d01c63ff8071034a0942038c7ff1d2601c2422c9531f8e09bc128483f82aa005241dc1390616064241bc46f1dd11f2e0ba87ca906b34342d9407b8ad216d403d46a18e822afc2448b0b0d9a1a841b4483387fa03260648394906315140af482f901a313c07740b5993237b405a808c904f1bec093c26f04d2226c0af84df173a049a11ac827132506ce4058aa3046a11040d98874848b0fb4122482985f60d7c22048278f72281a412c7c5161d208e15b86cc88270bec209482187a6050a40ec2e3102d206e7798305064d20665f28008902b03241c642bb8ff216fc15d47f383860da23d5c4010ec20bb400881890f551aae23486ab04ca1ec2015cd1100551f2e0bc8b8c8f8f163c4b380a28f83174c63883da8f7f09bc0af41bb9a22122436587b1039606ec1b446b78f620c2c35b47b58d2a2b9c397836887930f2459647ab98263b2419e479d883605ac210479584063b323c7c35119ad0f0e0da835707420fac221880d07851c761a283d51d1a2c42212c76704a10fee1fc83fb02be) (ReplayFast.packedGroup 6 0x158464b87a70da610ba01ac2a710020fe417785088023267c3db85370ff600445828f551bc20e9c1c787ed0fde0b240c4883080231eb43fd83f717661fb439c8545006a266419983670022395a01acbb30ff60fdc3f685450e72183418c87af0f5a265c46986570e0e1bac74f86b104aa073c13e84d309aa00d46f185cd13160c2c35b837504b206440a3813902f6059c05983b68a6f195c4668a848a432004287c50f159a2642287c8010a42143c3f7452192e6262482d88611331143e4c482e30cae15ec30682ef0a1e0d947ad450f85c60fe440086570af6183422381b51eb5142619f8dbd19990e7e1fb839e8a071dfc280878089df0e140af42cb9e220b2c11141b1836211f434542e78c5a195460140018d961cbc1b48001050104b630c812c85c30b84173404d809e0132019c6e3006513861a984e086971eb41a540e18aea038205cc197017113b67828644881701c420540158b8e005200bc5c7002d13ae2e384ee846b178411a44e58bbe08d2099c1330469137e2ff823489bb175c11a4125824a08d2263c5d5046904ae0958234826304c411a44b18bfa08d2257c64b046912a631d8234894318dc11a44998c6a08d223ec5fb046911ee2fc823488ef17dc11a447389d608d221dc64704690b46276823483ff139411a412d8e820b42040c695025901360268080800b00140ff40338d4e00ca21bc5c70cdd0f261fb83c88173189405c442b80b214821dbc1e51f390e2e1ab856482ff0ef40bf430d90160eda011c02307150086010830c87e70fcc7b8440b8e4a21ba15dc725057510263ff8b2c880b1ffc21543e986a645ca03fc35500fd0f16202863083f3202c0fc43bd8ffe0fa21c2c5b51ebd049e138812686771fdc21d424388ee09420c1c24300cd00be2ed8234800f26341a789630676227c017898f000e26840c18220800f0cec0038473058a26441c2889f067e2eb2017c33b13220e14017433b98d20b144c6834f12c62c147d0402f932a0b1419f8595113e165460180b306762d1c1e38473159200ba1c2c595113e07f41c2898f091211ea1c2c98d069e258c2ca889f0306266c1c28ac513410e16003823518d226341a78963008a265419f8e390166179c5be84dd16390dae2f1823486bb122440285a30eaa1d5c2cd4183858a31a436c8deb008a0cfc4cf835d0306033c2b48c59100e250c2a185410f3e329c77186890e2e2cea0c1c33f058a31a44cf835d06d6268402286d9132a0804198899103061edc4cb8a5d133205c469e8799046a12042f28ebb1e490dae36c8deb008a10dc100818304710d7663480450db216ec2dc899513220d744d0800702b208d21aec5b90b76227c7ae85b9132216ec4ca889f058a31a436c8deb067e0d743db899702e208d45c680b30e2e38d40af833787fe0cda1aec7d50b7216ec44f8076867335d411a4325961e1f14108832482bb1b646f587fd02b90cb62d9853516661262192c0d306ba0ce2190c33506a60d640cf43119eda0cb2162cf6d1f150a9e7b684b085233db42cb41219eda0482119cf6d0ce907067b68c5e837b3db41b541bb9eda28420a9cf6d13b503567b6880e81933db440b40799eda1712031cf6d0db9016e7b686e08037035400d82c50486016c0dd800700f2105c11a8a1313fa054c06486d9008a018a0ddc6d5000e08d457f8a13143a27f42ab881d130a16245ef8a910bda3a0c68b834d091608ca0c6c0c913f9054e88a84a08193001c11a857b0aae06ec4b78b8b136902a626c85ce80b71d6c0a9818d058a006c054805b09521762054ca7304e6057c3fa8dfb0c1a044c40e405b8eb6006c121841702a606340e0805b19ba001c16286050ca21fd45398f050dfa1bec322838509be032402e81bd015205920e0c2c5133d063600d80d5058a090c02d8773031a001c1908234831b105c003823500f2056e47d89c91426287434a8575170e162c3d889ed08d211bc1858309040205bc28888a91105016e3ad805b02b61cc4162801b1426056c3ad82c504861fd4306818d0382267c1118267971e25ba0e0c01b058a001c03c418d9eda105c48f415b80b6054c835405b9eda03543ad82510fea056c0c6815f0316016c8b386e080b71d6c0ad81530486105c00381c11aae016c284831083831d6c0a986fa831b3db40a98243082e03543ad84950a7614d437086ff0f460a44287415b8eb609443fa815b031a09cc0a98243082e1d6c37d8ce504cd06363ad82510fea090c20b818d0eb61fd4162801b04860354003877303ca147c2d980790381099e299850e83830f1c05980d30daa0c944b785c1082e2bfc1cc839b142628744c28511232e188443a866c82b73db43ad82510fea0f1c3f58153058a006c121841701aa001c11a879b0dc2056c0e08f050dfa1bec13382a703ca137c03c805d0276459c06985c10daa0c9447d8a1d12de0e642ba858b0b1a02741c54325882e2584288841c854f09443fa818d8482102a0adcf6d0dc209443fa83c722ce0904059815f0a8e13a406c86d5130a1e544da415382a6313409d8705058a006c121841701aa001c11a818d054e056c50989c9143a27f42ab896f037615ec34a8ee9171e261454387b10bd20c2c6a2826082b7001c11a80d500360b143828153031a3134153813b1392284c50e89fd0aae3ba42bd8695150e1ec40ed830b1c72))))) (q (q (q (ReplayFast.packedGroup 6 0x61419e42bb94a20b02158c1fb08510a7e23b847d00b909ee17982c90f49099e09884a909c909662b084a10d1d093e1d9856717f5055624c802f09ca05545e58ad3178d08ce08984e4840b33b427241cd9ae2195a0cdc11709c904be159860a802f137c00b40df996216b409780de832b133c017418987d60e347d48b5f088230ac74a40178962017200ac017002a029a0bdcee11596050a0b6c7511b8d00a640487b9074e046c6f0838f09be12c40148131098e01743f1907905f2057c0998441088a125c0dc80f90b65058e40482fb13d615aa0adc14310e61a5c53e84fb08aa2dc20a4c1bd0669046e404918a822f12bc21d815e81ff17cc09440f78342066c22c40bf872e0dfa034c0690f7227f2034c0690f722872034cc950cae1ee450985e70cae284c307806713922894386870b11f615ec5c2846900d102462458d3c80d31ec46c183090239004e009801100d20242036c09d004501a63dc84071f9a01a403687050d721d9c19980c521d618fc0648dff1e35024600887b9012102f64ec851d13ad024612880130cae1ae450e8a2b01221a54388870f0eca3f1c11989c90aea11844b7838513da0a943d88a8912ce1a6c18580211c8a0982009c011048601c44ee86570026079404882231f3e284c2f387631bb2099a009c657048615d403889dd143a006c03389c911f6289464a87730a3e126c3fe8a130bce1ec40ad858b0d360c2c4c28c050025024612881e502be1fd406d8758810327dc38389f480fb15ec42f8863021610f42cf8d45017d004e234858908f1004608b80ff0f5e02f44ca80130036266c62189970022263404886e3119a234c32b808100fa1ac402586af0f0613f407b841f08422d3c1b7826b0bd6052414f40f789fa066c33186610286172c43987a880fb020407f80bd132a004c00d899b1886265c008898d0122233446986570e1e1c4403e81a101a203dc444819b03421ebc0a1840f15aa1e041ce86630cc20dca03ec0130e0a03fc008898d0122267c20f8421078e0dbc1cb807d1315020607f80bd132a004c00d899b1886265c008898d119a234c32b82dd05ae0b7c08d870f0eee1dec2658edb15d6072c0b1813906d2218c183808d089a02020b1c0bd132a195c30a866a82370b7c16b82dd132a1ac435781c703c6217c085819b0c2a3dbc33385eb0041045e05e89950026006c4cd8a970cad03fe621853681eb123c44b889d037e081408440bd8026310c4cf88cd0b7e02f47aa842d0f6102f64cf87f900262c143f78cdf05c502464cf8013002213cc16285bf000d004e4cf86570aea02f462189970026195c008898d01221fdc07f8999119a234c54980f50e721d343a78143021604e44548117120a1ac40e3811b1316390435589888237234c32b836d06163d540c8833b048611344ca8bdf1321045e32b88d30e161c3437280d1022e262c7aa8119100608e208bc8d301a21dcc008898d0e4a26540f981a1110503d662189970026266432b8a93017a00444c680910fee1dcc07f88cd11a63b6c57581cb01ea1c2c3868117131612b43928991132a227c7418b83091a21d208bc8d30cae0db41858f5504720cec121860d132a264463f8d3708e103d60e589050d62045c375844d056209f40a18871037e0c2c12e40bd9886004c32b8011131a02440b187250b122652048c999132e2334469899b1d02356c76d86b10386012c0268e9f1502045c5c481e309aa217c4278867021605bc105825d02360f342c18307035602f4048401381fe263c4cc84f31886265c4668011131a001c162899f18d20d3c0c487f90676258c4cd8e811ab616ec5df804501ea004c3638967182a35a207fc49d00222634279899f02da310c0ca899f02f6266401a80ff1316195c008898d11a607344c8824313123d545f98a93048e1c22121c7f7048608e20e6cc43119a195c7308c97132a0cec7aa41959886265c07f899f0cae1f543fb8725095a265407d86bc8313004427982c5133e0aec003417b893a00444c684f3133e058c0b6c2c5000e0d3c3fc833b12c62efc8164163802226344c586570236266446981630aea00444c6898b07360e646218997133e195c4cc88cd11a62a4c34d830b06e20ff437985d10e723a043068a7682c70f3408d837f06fa106c20e827b04b61ebc185819502da0ff42e840358d3a1d3454c40138d3a195c4c588d30aea1ada008c01100e20622008c189002226244c88035132a195c71c80c1002615ec44f88d30036266400c899f0816262c7aa85e716fa31fc65781cc8023267c01a80111336265432b8bb300e226441cf85e716fa0d6c3c58962806b06241de84f3006a05ec0b1821f999a07d4153417b806a2004287899a806b13cc01a8ccd02c500d61fc82e30d0620040da80350ac21a3c1fd8747054e058a01ac68307f20b8c0bd81b5133600d40e7c5b70ee900d62908657132215ec0b184f3006a0b8c666898911a60fc43418f5502f6263c3d8869f019905ee2ae85bb1ef5058e0c48989100213cc469865702f625cc0e78f5507e201c44c881630ce61ce42b486bb0fe236b4306824f175e15b44b141cf8cae006c4cc897314ce0f1c0e787e91321073e00d8999043e1ce482c41898022266a0bdc17b00e226420bdc405131e262432b857b02f607d46d3896282f7195c00d82fb10020fc43418f550ec2) (ReplayFast.packedGroup 6 0x11c627d847119c6275c4ec80bd1372127432d8d5f1ace0f8c2574471893a196c28784710e0e1cf4269450f938a108c5dc44fb93aa2ec45dc89c0893f1e0c5a582dd03c511be23484788463077c24e865b090616541188a27145a287c383869720de11bc49c877d0d8e04dc24f44db945a24e45138a1f0d2e1c1c358906f096e070c0268d6f0d8e04dc0f18617012508c63dc8d5b03be1ee41b6849d133626642118c9509b627543be87d91542132411888710dd612ec6ce86c889b7263432d842309a71f6c30383d9095f1df45a98ad708de136a24fc093008622644564081810227e2241c7b90cb6077c6ad84828563032c15e86230561120e24e89a11322266c4c6881f0ae61dfc3be8e7505ae3754241449796ee23540e383b6890700ac26d43af915212ba099c47b089a0b2424c84e506520b441d782690262057c099838d059e43aa1f2c54f0a0e1e0a1bec34517e50a0e34a849e83bf077c462423d828a09aa0efc4d3139a1edc4ec88dd0cb627542368e1d07ca26e46b383e319ce1f6411e837d095a15d4313896702160a0c0ef437d93720f8c6b3837c847b359c2368573157e2e1473c823d12ce042c43f85f5015e35ea041c57309062e3467d869b01050f964ea8e1d13b20db41f2831919ce1f6424b81791b2a0f6a1f2ce1d13b211b446e89a507ca0f9c67387d9176e0df425685750c4e259c08580cb050702bc3bf828319d10df632d837c89db15cc01844d38f6e134c32e83d707b21d045fa90330cb611b427d87d915fe13b41bec37d053113b6236857309d9142614a815e89f715d455384ad0fb2259c31384f382160b1e16380af0efd13b655f89670216138e05782fe89bb12a40af44d389821f6a265c2ff058e1c44263c6530f0113063a0865c895f02bc25244ad8aea11bc69144a580860b1c3c1449b92ce17d20d9ca4f03650b2624c847b059207fc1688fad00ba0a6c095824c892f1f6456b852d17a9119e3d68305119e119a238cfa3074511860f687b088b30b0406541698c4a05a45c644558aea189c0ef81298bde04a2226c499059110e60218ca0885f099409c43b79702357c39e852502f20eda1e5c3cb1af110b642e8632885706842f58b1c885317a48cb442789c61bea202c1ff02ca08d21fdc98f1da6264203bc9910c4601da1fcc98d069e258a13bc9a104ee26421dcc4b308710ede0978a80873f071c010439d86160dd453e84d509a611e21b9c41b083a065c1b943919cf21f6430989f284c70b0c4938f9509d2098a1c4ca1513a612d458c89aa870b183c30989fe86fb1a543a18a9886f705e47674373833a0b1a1b8c61502850cce1e88820865f275405e86ae865311cc017431d8176392218dc8a514250926124824b0db2010217ec1ff0e010b4e0468139065e214406342c585a21bea15ac809084e41c420a87d30a263f92157c2b504d2412412284dd07210ab640084c0813f309c36486c70412027a155c02d09e50a9e3a4855e843f3b1c620855f0fb106ce0d986fa805b262400889a1005a266c2c28c43132e0aac572402d854e00b41cb833f043e0b12155c31d0fb50a8e37d8ce5036707fc02e416582620b0c276402d9312267c00889a103660594162833f005a16541518995036a202c2c287db148e0f1c4c583a708850a8e4c4899b054e00444d08ec7043a0b1420b8dc9188204e4030889910fa16143ed8d2f063a1b3202cc80b08f61f4a016c99f0366059415382c5067e01640da880b005a0ee417a844880b300444d0889f044100b64c4899f002226840d9899b005a0b14405860301de1f4c02c83a71eaa262c1ef8cc5148e0dec4cc873904aa3e52119cceb1802050a0d9c2a7058a0cfc0d9821f933e2c1459341b3931200444d082c5036626544cf8aa3074e262c1ef87dd0c1a184c2588233180d06ce0088165058a087c0da82ab133d00b60b282a7058a00b44cf81af85f62b3c40482d282cb333427940a586522e42016c99f005a310c153899b058a02944cc842f02ca26540da85bb10160a8c39985150665059624e8989002226844698d5f06360cd2052c2a71886265c162833f149e1c844ae81af036626540b282ad09be02944c542ad8022453c4d04165802205c44d040a5825609340b280a505a208d2016c33f058a0a9c10e898911a6310c07180111342265c15689951336263c4cf870516d2207c4ae816b0aa631043ee82af105600b425242ad933e263c153801113360b1419f81b510160a8c17e82ad103e1c840d9cb0503650bf6301880b066610ac28a805c855b0a9c00889a111a6310c4cb8705043a0b1420b85b7132211b42b98b850d6a259c3be877f050613fc15682fc85470bd4151902685a70eec3c241d9825613920c9c473094200ba056c68b015a14cc29c86fe82d70f1c2a9841705c22e5c5818193028e05ac21f82d30f061e04388870f0e920762170c61f0c3a1f5c3c0911b055a1e24170436f83fe00ba155c80d15460eec1d38acf08fe159c8388fe5055620ba19ac7410d8e1ec456285770ae615e4296861f01e90cce40586030d250bbe0958234859b09141c742c988f600ba15fc52d16e10a6e09984e4837b1fbc3b7876103c906de2b487a50f3e0a6c36c81b681f3201c2b48fe5037a1c9c3d282cd01f106f640385691fca0bc415f80f98ad2201c3dc833d066a06f407c8388830b)) (q (ReplayFast.packedGroup 6 0x2f607b81f30cd902063db8c95005a1e84211808113ae27644ea80bd065e03e48788a811d3e1bb426486c906da072413e83ac810300b43d0842315fe19740408595021e22043ed8b8109763b843038dc9028604240f9889d1b96154c5d384570126162a05fc0bf16a5043e2118bb9141a282c2439107097604f2040c02d0f42197457f8423021e02044fb8a170c323a0c096408188462ee464a87d909762dbc81c80810d9204f677983b6821f2ee45068a0b01fa121c25d849681f323744e98ce313ae27644ea89b90e7e2a0461f8d670fb60dd412d81430426235205fcb911cd501de4cc8301132900b63d9802d1189016e1348186805b1ee44c6802d034e03e402d87b70f721b8c05f86591d86362437c81430b820f3c03b813d10e22a9c2ba8997119a12b439b87b10202097c065811906fd02fe38b88070b820f3c65c8bb90c1a1ce469480be80b71ee44c683f90aea0db43db87b90dc619646c48ec3028621cc02d813d132e23344c884ad0f6203767248e3d0116050202dc3f90f721edc76186591b1204e444c8717130e201c0b483c71896180c3e98fad0ace06dc06e810f00b61ce416182d5093a39e436685bb03fa05220dbcec30cb2362409c886b0aea08741e38319132e23343d884831db61ce43eb8f05036e08fc213916301b208ea05fc47b09ca1f4c08980be868715d401f8587068633542c58e4509fe134a1a1c46b08ca134a16dcc8516b215d434b811d0d66163c2c5814b0d2e09841fe82da823b11a40118191023a17bc21e8d8281f303e446243118e0a2b3c357813b00450bc6069831081f31edc07c41558e96188c3d8869b0fc20f841f1839c81f31ee44c687b902aa03e44cc8c9505e23d943638b7909023082178caff0aea32543d88c95132e3d944c786c71db63b0c5bc8e4d19f6121411381cb010e06fa0aac0f90f7226447b28e7881f332540d3802d100e11ec07c8499089a139458784cf230e1a3c2b3834302aa1f4c38282f110d2275a1a1c47b100e08c445f40f98f72263407c82f18f7217047b28bb881f311ec01687b9034e201c11887d31f5a03e4178805b80b6037207cc47b100e08c43e98fad0ace0d0c1cb84a101f2057a178c567192a0ddc36c8727072e1e7c17884a10ee10dde4c88f6522790156050805486470f8c1f086970aea2354184830b06ee17446c184f9073a1b9426a85ef04c21ac2118c34308f62b3c3e7812b0a9a11c427241a78f721edc4d087b9131a00b40d381df04621ee4155841b01d23d541918e0f13590c8e13689e3064e1b1436085750645106e3dc89890f720aac1ea81698e2e201c3ed873919ca180c0b442318f7226843dc8205931a26241ea823083bf201c23d8499089a13948c18d2b079a16cc2db8d92834f077c3dc81a7134200b43dc8f5501d21f7430680770e2e201c23d87d3040a17020d3c7b9034e26821fcc717100e11ec20288be834f1ee425981a68773269c76989a883bf1edc46287b9077211ec01681df0ad2201c6db83978d121a3c8c484e4868711ec13341df8f7226843dc898d08ba077c118cf650fb5077e64a915d07aa1f5c86c8b0b1351069e01687b9055626343ed87dd0e7218341dc880708f613940958acf02d31f4c1cb8fad0836159c3b5402d8f6e00b2073c499161d00963a28a9105be138c0b4810b10b622a4012805307321294210828b034e08bc2de80e70d8a38ca012c0cb016200945a540b19baa194a016c7b3016212bc01687b9027b0fe41928c68805b02c43dc802c816319740ef8231095e16d42ca865b016223744ef89d5027a0c64673869515da2b940268481026626e46b388850fb619dc30683e30b620a6426080d300a211544b4413386da04cc7db87db0fb20b260bc884c827b02c44ea89df046212bc32e89a5027a291c4dc81330aea1f6c34a831f15c904f628280b183be12bc32e85b5093a196c16480b1143e132c09e84b715d612041a183cd893216aa1a1c1fd009a2bac34a89cb11fe15d434d87b113420c2c788897109a217bc14482df1942148c263413d8162077c11884af09960b2450f865d0b6a127439c83430aea1d1434a89cb11fe165432d869b0f622684185813d02ce0f344b88223059610421e6c3cd032e12b439b841f083a1ddc16f839b00422a1a1a1c47b093211342728735065232c42d682d1230e03641a1868c8997077c25782c90162272c4db8b6b143e16d434a80b313960c0c3d88575087312642d640b18592077c257865d0b6a1d045dc87d90c1a2f1405842c98592231209ec7430aea103c21684db037e17bc23485cd027a1642164c231095e04cc0ef865d093a196c21c903306322bfc3038fb70cb2042c454813910d6127432d8741059110e621c8bc1135910e657f86071f6e196408588a9027221ac3a087db07aa0b2634a8ae50aea136c21c87b082670b243918132850b107c142841c85ff132c38782fe89c70e6c6e8842089b7042c2608053075d134e15d80ca895f12bc46241698f9605a420f44398906014421c44c78a06131a260c14302160344057883685af0f5c16b8ad5028a140c13544af91821ee44cb87b9098219744c881df093a196c55b8e750ae633ac3ed860707aa0184085886d1152138c028896700861df465086a90f622b94241c1cb041511c6250815e8463077c118848308e2277c2ca849d09b5) (q (ReplayFast.packedGroup 6 0x2b1460f833083ef001c1d38123006d07b63ee86190c3e187418186951f021ec470d857705a5079667b8b8703ba084a0e8c55305c100de00383a7006d065608b81948347184c0d141a7805626520d1c5e71882068c10f41238aea179c44340f78f72266c091802b132a187454f80f68267179427241238f720882018c573188200c208ac483066900de09981231aa6065408b8c5105da00dc08a81b2832b0ca4272813102bd05ee016899482df16ac2d68d2b1b260daa01bc007074e015c09582ef03a211cc01b41238266001c3e18a4f13d6048c177847302bd04ce00384df0962293c02e8269055d03060f686ae812f1cd42774051800e202c1228c4b1bc2180c0b7402b8f6e1ee44d087b9132e00ac04b80c10cba2bfc003807306321ee42ca865b082e23342c28963158a2b9433b87db026601340bc82b70b82130414c805108a905be09187be81831ee457f80c113363edc07bc989119a16143648aa1158a05e409640c1800e202c23d844d093203dc27281ff05a235dc6c984f0812f2314819865d0f72025c2ba847b02de266204bc9990e7a2ddc5a98e6b1abe2e0454088d5038a0acc13e8375075900ae3dc89a10f72265c01580c1000e202c04b85c10cba06543dc865b02f506563dc812e82f726446b38abf0dea050c34d8aff119a09dc0bd8b7a81ef11ec0c94097800e0e9c1f5806f012e3784611835b06b209bc10a8d3e8183001c3dc899b018227d43a08ec1221611ec07b40c1800e1ee44cd82ab15fe196c0ca87af1c4a15d4060847b20ae03de1d38059149e04ac07b41958f7226443dc899b15fe23342c2898915ca2a5469b8c011c360232015c8c50f72266c4cb812f005505ee43f87ad061618e40df846909362e120b7cb811cd618340ca412f8ae62642015c999103e356c4c88b7711aa357c540802b0dea07141ba827d025d049609280068183359c6f783df1206291c64c8431054e03042cc84608247001c1d383ef0fa60e3c0918a4e824b12a409e84e501de049452741418f5a3daa08fc0f501c9001e00387b9002103d630883708163190c17181e51f9900de628803681531a740a040258aea1a6c332858b08d22a9c2568b870b121a5416087b1061606fc0a1840f0e5e0b1c21580f480431a540118ee90d661c440588021004a3282011c469004605bc16e83990f3a0eba036c5750b1611a42c68aa7095a1ec418181c910ae228c08f80a8808703fc036403d9152010c24f40078f72001c4d0402d8bce05ea003c03d005a001c3dc86e3132a069c34c817a834f2dcc0d3417b8c2615d42e981b70b16172c0fd8d89089e14ba063c853018d001e3db87b31182001c462405b8a62145a003c05b007a05ec00381d9079e1702003c05b007a05ec0ec8773005a07dc3dc80071316067c65c8c3f1f020684565821d021621e414289970cbe1cdc0f5c10b108e2a7434a81eb019618e48cb893a83ef00b486d41d98e2e05940ec84b10809076614a8fad071e0e4c1ff826902be017423984df05dd074609e84e509be01720bdc17b118906860d0839b0839072e01082eb150d06ee34a81f7054222ec51e8a8682f700b43dc81d101d2263400381bb1eaa234c1368ee1159605ec0e587b1131209e419341d1807a016c3dc84b30e2e1f6c3ee87390c1a0b14782829b09be0a8a002c00503ba2a220e5c6950d820df44d6417b9346270446c83450d2a06943ee861d0c3e05ec39b813903e607243d882791b8107263d78e1104c906ee50589ab137e0d141818695034a2dec6f78430836f17c40e841a78bce184c29f865903472154072c57501c900f63db803c830f0f5c72641698e1a2d3c3584153817a0b2c08b403d807a23120a4c70d169e2a1a0a0c7b10696386c00c85dc81cb163408f8d82807b00f451c40839dc21ec4143808b0cd6068c140408183f615cc37a8cff1a7a1ec463e814307b60c2c18480830502083414380e50cd500f6016803d0c26189c311862913a628344f98575096a0e2458c8a931572393476181fd03960f1c1b4833d0f720bc201ec0810c3a187c64a803d11ba275c4ea874b0d8e2ae484c82b7044e04b41ed815b06ea096c10987b0825b09e418f403d992a00f4040861f0c3a18343dc8205025a285c47587db1d860f1c030810910da229c18c86c71572120433482f10b6504b604087b90c3a187c1028c951eca26645dc83190fb60f5c030810910da21dc4538edb0cd2056c6428d9c817b3c440698834807b020430f861d0c3200b401e89f713ea33843a58b190d8e2ae47268ec31772089c030815b10e221cc4368d9d190a19a2040c02d13a6283404085951c9a0f641eb82bf053102060168a0d14161a5c4e980fd13e618ac31684b50d8e1ec458c8ab91c9a2ee476181cb044e056c1b48871190a097202dc12d0f421f6405e812d005a06ec0a980810f4218343098bb90c0204f402d84df03b1016e7d68081149e016c02e413d89620dba07cc3d907ae130207bc6f705dd02f63db88c10f72265c01687a10f72001c4ca812d13362bfc66980f70b2a03e430f861d19a62ee457f88cd1db62bb402682d70982050c08480bd113a154c049845712cd04b63dc8380821f04540d984df076204ac272854d022d03e63ef84191d060f641eb854b09e503de3d087b901ee334c58a83310fbe3a0c1ec83d709e503de30e854b0831) (ReplayFast.packedGroup 6 0xc2014c02b00a2195c01b806f1eee001c0878551005101be00b80510cae01ba014c007074e00a41c7812b159d01be01b8c951eca452a028c02b002e001c2ba80510816006c082405193422654028809f06da00b44698007082e184c3ec875103f62ab42f38575114a1f046c185cb0ba6006404284d508f101460158141134200ac0a0899500a21b8c016405193423d945dd40178f72001c07b8051048601bc07e83a7002e2684091899480df014407b8037000e03f41d383eb00de01dc611812704de36c416182151fd903f607b8051048600dc7bb4051800e03dc404805101fa0e9c1f5806f00ee06241ad8e6318320cf425c844503ae0be413a40fd81fa014418c8011132a268401b8007082e0e140cf89c3137a15ec1c887dd0ea61d441bd83da81fb014407b80370cae005c7bb4051800e03dc01b801b0e2e014407e83a707d601bc03b8c23024e36c41618dff030903f64d08037226a027e01b8007082e067c07e89bc80a303dc00d803703b23dda00bc00710120e9c1f5806f031204ac098835b159e06e408d844505f2005a01bc7b7013e1ee44c8812501ee001c0288037025e15ec09e89a10816041209ec0070fca2682097c0370cae2682092c0f700a200dc19d88c480a3027c3dc8051132104167aa8a5e80a303dc01b812500a20414003812f08163d542bd8a5e825f00dc4d04125806e027c07b800705f60d644628007101208e41fb8c39079104163dc801b1341014601b8657118900de07b809f000e01440fc87b9006e0fec05fc007074e08c402c40378f72027c4c88037017e1ee47aa8c9516f503f631185e71c7a174c0fd80e50f82215411940518f72077c01b8c95013e02fc3ea80f70f72014407e86d906ed03f600383a705f620240b18acf0f9a0bbc0958b2f059901463ea8f550b821ec471280fd11da291a01bc0bf000e03dc3dc8717013e00dc0fc8aff020a0ee40928051023615843ae867c824b15d41558f550b821ec478b883d0412188c18a4105800e1c5c23d8059070e04941dd82c3036500de3dc86e302f6027c3dc812f006e02fc3dc823681fb03f458d8e24817f03dc04f8007017e07e408287b907f50416003880905f60d6408a81f9013e11ec1f9815f0ac212840e040bf820a1ee47b1809f0f7202fc4c8410581ee001c1ac82fb1012041416183f50aaa111a082c1a70e2e001c17d88090f4a22546928db0817f2db44ca409f8f721edc07b81411342041400380f7013e06bc05f876905f605bc0698dc5027a045c2d98b371f4229fc0af8535212505be0038769027a1f6c1e38029041904f65dd8994817f027c08280f7028202fc09e816f142a287c44989ee82df03dc082809f027a1b8c0bd413d817e001c1b281af02820bec404803703ee045c09e8aa312321e142248b27002e06a415a82630586034c1969092813f03dc0a089a101ee0504082809f017e05bc567872d000e0bec36c88090e562a8c0f4801703360814106d0b50b8108161ac83f30892045c60c84e48337001c09589eb033505be00382fb0db220243958aa3112a15ac3e9844b059e39da05fc00705f61b64404872b15461c5c44a8e8f05862cc433d8b32813f03dc0a089a1020a01e407b816f03d2027c003880906b202fc20681170b5a16ac695802f06d6137c5e5409f992a041457f8995131e26247b18e1b1882027a0b7c10500f203dc0f481f7022e16b42d5816f01b634ac1618db083ef1c5c003875f221a349422f41e9820a077e4ca8171132d041607b8105000e06d40d783650b6e0c346c280ee820b03dc0a08105134105060388006820b050407b810503bd062600383a70311077e0038359192a265c00381f905f626644c78a891236076c0fe8248828303dc00381f9020a32540ef857503d21ec43828141132d07a600385750f62265c7aa811b0bca162c236898e820b03dc00381f905f6069c08281de834f001c38b82fb10120d641f981150586057c2b09092822b06b41fa8446820b001c38b88cd020a0b0c84986fb0ace15842758d2b01de23f433f85ae820b01ac028850c812f16d404b40f78f7200ae00887a10f6e1ee44cd87b9005501de00383eb1bc100ae07b802b000e01dc08281a703d22ec450b81f71382067c08a80d31b8a2eec08b8f670b6507de713811483d3069c082807701ee0c64015800703ee067c10e8423192a07a45dd8d67187e372487881390212186443588a713ee19a457241e981a637145dd811703d107de0d3810501ee01dc015842303ee270c3838b6913761f643068bfd224507de0828423034e01dc07b800707d6389c6f0825515020c4a082c105132d045681c8ac4820b01dc07b802b034e04140cf811506622b1208ac1e90c1a04520f4c0d3197a16ca08ac7dd078e3e82082c0f7034e262c082811480ef01dc4cb4115800e0fac0378c4b1bc209bc09381f680ef00ac07b8007022a01dc0cf898b07d6378412a881f1502266203bc02b022a03dc4ca80bf074637244c581e910e601da05fc00706b20e9c1f5806f1832378426185c31e0209d203bc99900ee02fa08ac02b01ee001c08a819f132a262c1d383eb00de312c6f0826f024e048c0fbc1310256057c527805d0df6151409e4115805603dc4ca8dc903ee081424e8aff043a0c64562861f1316359c09c886b0b0a233408a8eda840b2654576848100f2)))) (q (q (ReplayFast.packedGroup 6 0x105c00d8125153e1dcc32b80bf011202dc642808d02461a942c185810051023608787ff06a611d2044c10f0036049432b817f02460c0c6b8407b821e002457984ab081202cc2a4820e80eb18fc3fe807a80b7301416d405585b20a2c117405185d22b6a006c10f0f760032023c7a1030203da018c0a7021900360068a9f0b8200be3d080bf03321a540dc80178f621a6c34a890706161bd431c8f8100a211bc03a400b860602ec3d8857f0afa29a40058d8d07ba081c04682190d8e25d43a6805a801b00342ca85c10f4202fc04481230d2a196c18187b10aea0f7c18189031b862b2c6f78298801b02fc34a87a10b822a7c06d8f810cee003408d812b030a2ee40b780171dd211a40ec802f0aea091c34d883b0f6100be073813f006211f46264017817e2ee40b78e4d154232e434a86771f023ad400b86f9117612b43894017817e3ad43828a9f0cb616540738299027e00bc082819702e605dc07785e501da067c5c3803f0f5e06ec0e28382801b043c05f87a1001a062476d87db03fa0f1c8ca400d821e0d4c05f86950cee3e0454f8055002e16d40d6813b174615d412384ad001a050c023813508c61acc77489670516034200bc1050ee602fc34a8677153e196c07781d9033e2d0c0ed8705002e02dc66a8e4503ba14043678558802f043c1a982fb002e09240b78edc827f16d439a83cd08720b0c24a849321d6036209dc10f0b6a1cd45d183cc81b72a7c2e087a1017e03dc7c08c3f1a2a050c06d811b0256068439b81f303d5036e3d080bf01ee3e0468a8c3f027222640a181710d2a2a7c2ca826d0e7205bc0c480b5016e036c0028705189a084c46b813b18fa034205ac10f06a602fc0a986950b2a0fcc17d8117027e02d42d5870500f21ac47748b430db2076c0498bd1049504fe10e80bf0d2a0c6424082450d961ed407781c3033d036e0878353058a14f437d86fd08e6075c36d8320816b043c0a981170b5616cc03c80db0db20b0c7d9815e81132a7c2e087a1017e03dc091812f0d2a0c0c0d28aad0fb62b2c7268c3f1e2e32640308103011202d443b885908a204fc6be86b284db3b6c3ed81fd078e0c82090c0c902410856398821484d3126419c424787c63952066c2470199099e22987b084cb064c134829e8327099c0c9815e84730d646c0806707ee08e41288fce83a3315c3ec817909ae27840e889f30d421224411426382f6066407782e706b9091624984950db623da0c0cbbb0e9600b203dc56900f609140c08f9e84bf1e340fa425d8332077c71e425b81b60cda0d6c1ad101a15a4122c6410b6a1a420dbc60d0b4900be24c8193005e34ac16885b301b63a8c06c412781de06640b78b0d0249020e68a819902f606e40938b131a7a2e4c3ec81b70d7e020a121ce4d16f20b2448d423f84ce00dc0c9850882433ce42018273084a048211dc27f1172042a11cc29707e63682003c00706350576003815c8307001c0c14237800e34ea0c6c007031908c600386708453001c1d54221800e0e52107c007041d019e0038066843f001c40e4215800e18220f8c00703e108460038436841b001c88a4209800e390a102c007117900ce003803283f7001c39d41f9800e0a420fbc0071c6107a6003851083bf001c28d40e1800e03820ecc007054906e600390b68367001c88741af800e2ba20d3c0071c7d04860038120833f001c67e419b800e204a0c4c007127d06160038a7a82f7001c81f416f800e41fa0b2c00721bd058e00390a28283001c818413d800e1ae2098c00715f904be00390d68257001c84d4127800e3c72092c0071449035600380d48247001c4da411b800e2772087c007133d032600380c8820b001c4b740fd800e28aa07bc007142503be00389ec817f001c50e40b7800e261204fc037071e15341228097822e11cc1b54085800e19dc09c886b0212229c512907f184a210a03bc5a9050900362b48729001a1c1432740758f5e0c2c37a82190212050c61e88a71cde06fa037c007143a1dcc51290310ef239ac5c08d5f056614ac27b817909e901660038a131466310447d903f09da27f202ac80d036a0ed4412405196e2246c72682b7043100de0958c4d02c900c624c85b50ad2460c34584e5101a461a015c5b50ad2460c34983a50f89005e40682fb06b2045412482c304221e1c83440118d663ba4145839e800f1edc3dc80f70056004400b80070e2e202c1728b05006211fc30182f90d0a1112018c00710161f4c0778433086a159c75f882e805700dc4b980110056265c4cc8697002e02fc2e0800711a60b946428b5900621c1456789050d6204ec23481dd08b100c623d800700b203bc21984350ace41a4664882e805700ac008c011134100ae01580370632454a015c0170056001c4c4835b05c900ae01b89731332258c00b802b132e1dcc00b865b0062005c2b48697000e202c64288d3131615d446a869b06160c4426885e50fa6234c003801710160b9421a868f0c1a0c8c3ee4031990a234c4c7857516b211b401f8e1900aa163a015c9991312265c003880b005615a434b807704aa001c3ea880b1eca1bac73c8705132209ec04b402b800e0e9c4c785750dde11b46b1858a802f1ee400b40298606080c76d8a67180a02dc3a6829300ea06fc0ee8228802f1edc02886571342005c0148995132e234c4c48991113e) (ReplayFast.packedGroup 6 0xc6410e859507e600a428f8f810212227405f80fd0312069c34a8ae501261fcc35940b98c2608da053c0010f42029c05ac12f03ed029e08780a70632003c07182630f41029e00087a100160cfc65183c703121f6a052c0b7068e048a046c12306920412040c089017d008e25f802280a702dc1a881048003014c0008080802f1a5400b4081801601d608d834502450006029800b00ee043c03a831900a6002c10e87a102360d3c082838b078a43cc0778199041a02fc67582e71c661a54000407782360d3405b407580a61e84095807502f61f7203ac10f0016014c08d834f020a0b2c788822303fa1044120848115ce43cc05f405380160cfc029810506a20d2405b812300ee01d408787bb0f4203bc17d880d022a1b0c05f8081024a246c0fe8249010b076c0cf4081901a0b0c75e87a480ef043c0058053020a0d4405b87bb017e1a541a4812305f61e842e08a9f067e01d440681150e52054438287390586049403b81990372055434a80850c5629ac04040858d2a1674246848b01031ec435786e906160c24052407787e613ba03ac10f0016014c0828351016e1eec05f86950692048c3d085c1153e105c3b980f71dd6345461f8109010a22740b880b500ed014e08787a10b82002c19f8053024604bc1a380b70f7602fc0408075037208a2040c0e30f422a7c0f680f680a7002c19f85c1010203bc3d0805300e60234769819880a7043c18c800b067e170404080e30f4203dc1318f1104461b5c0fe83c712362ab43ed81250e72014a048c10f01ee0c6407187a10f76098c05f8223078e2ab40a94081821e038c54f8773001243cc05f869501022064594856d011a06640dc860d0bca02443d88b7d1b060c2c18486e68103043c05f869500120c643d08a9f082e03dc0b881531a2a01de0cc817b01022b22010c10f05e60be403b829f0042237c0e0408d821e1b0c40681b5076a01dc3478477053e0ecc17c887a80ef128426e4075821e16dc0da81f5082601d40c784150766159c3e88d8480eb043c127841280a710ec239836b0652055c493403f88763042014c10f1b420fa2011c1b5020e026c0704021821e20341b0887b036a0bcc17c82590886057c0c584a9020e0704055916a801b10ec5fe400b821e002c07e8023033200340778283231d0036087803f004606640068657001603f42e08a9f0052196c24e80530042046a032c48b043202643244053820a195c2bd8035024602ec1818266806b043c78d83670069008e2e0800d00ca043c01f8105001603f42e080290cb6003432b849d00a6046c03a87bb0cae15d454f80bf04521a54256869b00261ec477481370616008a03ac1190bde0e6c0a74053821e195c42481fb024a35c4181812309ce06ca01fc5c1001a195c02981990af600fc0778b57016643cc0878657033215ec11481af06ae2c5a01fc10f00a60664005800d0052170401f811b01fa2a7c32d8657093a00868c78a910af61a542f6869b16f60c2c010804f0736259c1e5811c80a700342e0805300cb43cc32b8575017e076411480131dd1014e087800d0b82195c0468123060615d43dd87b10d2a02fa01fc0fd153e195c029805500b603bc091803f0331016e0da81ce80ab043c0da836110020fdc270868680a7043c004800f077d00fe18180cc8053002c006865700522a7c2e080fd01ee041401f811b03d215d42f3858901fe1994336856f06f100fe07e80f70cae15d42f380070b1619943c5809d21e6043c32b8575153e02fc11482110d3611a478d81bf03fa225c2478ae6806b07f40fd81b2805343cc014800b01fa0034012c0bf023603dc2e086570bce0092014c0f70b82003432b85750bce162c879810f0cae15d40ec822915e602340598e390331002e00686570ee6006c2e081250052046c032865b00ee02dc053810500b6002c077803f0d3a2a7c2ba8343006a014c12b82d900aa43b43c786f10d8a135425182bb1219002e08280b70ffa046c00d81250d3a2a7c3b986570faa15a403a86d1033203ec6b8800b06120c2c09180b9180a086436586c70b4207f439c80b3067a101c14e405b814e041403b80b700ca00a408d800d0036049434e85c1153e195c05f805b01de321c1a1405b817e02dc00d8125153e195c03a81990af6016c52f40a7a1e601dc05b80650052046c00685c1014e0d0409140a7817e1ff400d8125153e195c5df81991ae2016e184830b00b501de032800d0036049434e85c10cae01dc6df812280ef043c034c7fd016206f2032c0290236003400d81250b82195c07b8077016e01a40828c050682029c07780351cc2162403240a783d2041407b811b0ee6127454f85750bce03fc5c7866d0c2203d42b788750202095c1474069821e1eec03b80290236003432b80bf026201a4046808880d3043c05f80b701ee006c32b819900d215ec3078e3908563ba45438a5f1a8a3dbc0458260811b169c0874077a1e6023401481e9020a087407b811b001a006c09287730cae02fc0c684290292029c2e08a9f024608c455981a100ed029e05f80f70b82195c0098ee90aea001c34d8042811b043c3dd8029001a170432b80bf00f6022610880ee80f703dc36c80450aea05641148201033100a600685c100520ef40918303003607340924029801a170401480ef01ee195c7308071033100a6879807b020a)) (q (ReplayFast.packedGroup 6 0x2cc3c9401d893a002408d80e300020db418c802f03720664761869515821bd408581390c721ec4415801d007a00ec724808b050100f60cc8a9f040a2e140438469013220e40e3822a80773b0c0a1887f10e2196c000836d0bca17d411f814d028e04940b784211aaa0aa40ad4023801202fc01080770f42046c54f80e300020db407b8ee10046077c0918ac915961f6c051884b0be61c742f8873704d5008e08780f7001202fc3d0811b0ee6011c0a980228063043c1ab810d0166034c7248198805f043c1ab8f111946034c12d8050802b00540874025806e15341328392802b00dc00a40218012038c10e8021153e046c05f87a1004a15d401780ef03b22e1c4b3858f0cb200c403a81df024638f43ed8acb0356119c0ea4031821e15d41e281990c460592017c10f000200943d0802106c60024022838b0db216ec2b48d1302c200f417b84cd00ba116c092825d0782146474d803b0061009608787a10012046c01080e301ee009455683c703be0f541118262804b03dc3d08021001200940ef8aac8043002400080bf0f4200bc0108125007a00fc0ef8e4c807f000401080e7024d00f63d08f6702c100be3d0800902362a7c071800106da03dc01780ef1dc200f403a81df02462b243ed8acb0146384c42585071d6a17cc135871c807b043c01780398f42038c18c815304c500be07b87a10012046c00080e3004a01d40ef81231622310456487db15961834051816f109600dc099402581ee00243d0811b0ee60804011c17b0fba0f5c0414021821e337401b829f002b08d40c981ff0979002e08780370015003e08781e70cf1002e138824d1d321c6417e4009821e1eec087800106c2002c0078015153e02dc05f80fd0f42008c2ba8021036a0f0c0048123009203bc0ec857119f6259c04d81e11d8e044406885b704660662010c0230002002c00780150f4203f41b680f701aa068c01081228047043c000800b001e02fc05b83610742008c0da83c30012088407781d9004a3c1c67b402581de03f40f0865b153e00042f28025057a052c4b38e1303721c140c985b709320dbc13780ac804b1c3c2a7822507c9008e08780010016003c00a87a101fa02fc05b8a9f06c20e8407b80d500422d7c004812300de3724077805918823b1c0ca81430bca079200ac10f06c20e8432b8aaf07e23774446821b062e10fc05581a900290086087836107420fac220821b22f9003e08780010742003c05f80ef0042195c1f88023042100860878001001e03bc0ec800b017e0d841d08141004a0084070809b010a0c5a010c10f001e03bc05f8063031200845db8198804b043c3d08001001e03bc07e8a9f043a0d841d080e301ee05ac0fb40239002223a010c10f06c20e842db849904d207bc17a850b04a603cc2d6400b821e00041b083a1001600e43d080b7017e009402481d9005e06d4406887b0972110c1f7863d0332008c010402f821e03bc00083a101ee084400b812500662d640ed8317013633ec2c985770af217cc1304017821e00041d08017006e01647f48122804b043c00080390f42105c1b680090632389c1e1819902f633ac5c687d90fba05d43ab83da8017043c00083610742003c209800b004a2a7c3d080bf024603bc07b81d900b208446208017024a05b44828b5900661c3411d81db01960c5c2f98f14804b043c17d83a1155e0fc43ff90e8802f043c1d0809e8017043c000800f07420d84209841703060242000c001005e005c0054001821e1eec017800b00ee00bc0058075021e00941e2803d000202fc07e80ef05060662000c10f004a01a4000403d821e00940008657078a15d4058865b01c600bc005833f093a01140ae85bb019e2a7c2e0811b017e03f40cc8695095a1a6c54a803f1dd22a1c025846900fa0aec01e403f8d2a1ec41858657095a04f438880c501e2057c4b3855d08c6047426284810e5d009601280010102195a012c02f000200fc01280fc807f0004017865700f61702017c02f0016014c087802f0002195c00580a515e60efc05980d303e100be005803f005e023201fc10f0f76043c01f800f005e000432b85c1017e048c07783030422016c1878198807f043c00780010cae097c3dd8080805f043c3dd810f000200bc0bf803f006b043c57980b30cae00d40f8403f821e0004017817f1e3607f41fb80d704a200a47e780bf03f63b6a017c10f00022bcc059865701a601540f84001801600bc03b800b005e000400bc11b069e0412000c10f001600bc00b80e900021b7c1a2876c802f043c3dd810f0b8200fc1e28017033100fe00085c1005e1e8408d83cf0fba183401f8c56805f43cc017800b00a60104017800b0b82005c0cc80730149005e55b8016808300bc0058053000201043d080bb01ed0106017800b014a1e84005833f19460f1c3ee860d007f043c00087a100160cfc65183c70fb602f449e402f805e000405a87a0805f043c3dd803f0002170457f8041005d005e2b987a1002e02fa020c319043a0fcc014806b0a3e13bc3d080bf01de062411b819f03ee3e0476d81790fe500fe00580a7011a043c3dd80a70126000418c87a1043a105c01f818903a100fe087804100c601fc3d080f701720fcc014811700f200fc3404093821e1eec00087a101ee024c05dc1990c3208da049c0010f4203dc2e08c3f093a) (q (ReplayFast.packedGroup 6 0x8240b7891b0cee2de4726822702f221c40028c851aaa085c6ce82130142056c53e85c90b190016005811b000632543d08677024a061c5bc8e4d02f201844368209044e21cc5a6891b02de120c6b886688007002408280bf0016046c1a7800301fa046c3d08a9f03121a54572867703ee07f402683c703be03e40ce80a11cbe03aa001c009020a002c08d80bf002e000400a84ad0aea1e8432c87730dc60d3c54f836d0d2a3bac33b86f900c2042409c81430f6222ec436889d114e008c0cc800f016e0014001884103220f5423487370e263ba2001c5750006021c045808f09b2163407080eb0ba217942da8569036d003e00080150ee61b8c10e800f0041008e000836d01b900860048105023612b41a78a9f0246077c18281c90e6e17bc0e5400f843a000418c802f1b02003c241825b0f8a2b9c161815f090215842d9854709d2036200ac0150076009200bc77300021b8c3d080f7005a00dc3d08009020a002c08d80f703d22b6477086e3005a0d3c05f8a9f00021a547758083021604240a1859510f2227400b80b7000a084c07f8c7d01963b9446b40178236087401081df050900462ba8009020a02fc54f81d901c2259c04e80af0181002e20b87a10022002c092816f002e203401184170022002c09287a102de005c05f80091db6058c0fe803105f609240ed8033150e1c143944017817e1a543d08a9f00020db407b86771db62de472682430c3e04b2008c0bf0d2a1e8454f800106da03f411b818903ee1b1c0bc852d15ca3bac09683da8017000401c87a10012041400b880d004a008c091831d033200044068023024600e40128575017e1a543d88305001204142568e1b0dc62a7c6c481a50016050c03681bf0bca17bc234802b002239140774023800200e401183eb00ad005e37187a1017e03dc0168016804700240008fe922fa00fc013888d00790086017825b052a025c0af401d87da09bc02a400d80360482005c62907ce1f72004d0f3001a00240058075003a02dc01180fd02362d2c0cd87390a4e01040cc80bf02462a7c1018a87004223bc57381dd07a60c1c03240418012046c00580fd05be02fc03a80e30002165402080450806032431f87f5078e008646b8ee909fa0082022c12302361e840ef86071daa0caa020c1230236195c3d081df0c0e2c4420f8e2b0cc20a62011c01d016e0024005800d00ea02fc09180fd02362a7c387871100420f1c1e883d30d2a080c0118b9915ce06643a1848b085e23ba011c69503f22e62010c0090236002c07e82df153e00041b6823d1949007600e8021043a0024005800d00ea02fc09180fd02362a7c2ba801f8d2a04dc5438ee90f62386c234830503a606fc43283331c12078a00ec01d004206642bd800b001a02fc09180fd153e1a5404a87b1060a0c1c06182190695007605f86950e0a002c09e800d0042008c000857501fa02fc388870f02462a7c0718e1b0f620c1407885ef12ce16340ec801f0b72183400e40238246002403a800b01fa046c07187a103be181c76a87db0eee0caa010c0090016003407e86570f42077c550400da1e600240058001001a01143d080590002002400580450f42008407e8f911945003605f8023001603f4004811b0cae1e84006819903722b04303861b027221ac02081890335010610e80230632002c0c48edb150e070c105400d8cae008400580fd0002039c0208ca304b603dc0c48adb16d200340774023a1e6002c07e800902362a7c00080bf004601143d0804700ee02dc7db82df0c0e196408580af028a0f1c76080490331011e0008009001601143d0804700b306643118236808f002405f832504020222011c00b027a02fc07e800902362a7c07186570f42011c03b80b705be181c0118199037233ac30d8139021620b4057896708da1ab411640238cae008400080e70c9a008a023c6570f42002c05f831901fa002408d8a9f043a011c0cc81b919d6186c3038139021621ac05789670d521ec40c484831db5011e32b80210016328c1e381f6808b019c20080470922085200ec01d008a037c7828765092209cc0be907c80af20a408740559bba043a028caaf021d0126111810e808f0a3408740419e22043a01fc353021d00f618b810e80770ea408740398742043a018c35f021d00be1aa810e80430d5c087401d86c6043a005c10f0f76002c000872501ee002c00d8c950002019c0918125017e195c004811b153e00041b68ab30aea179c70d858b0f6200642c48469039206fc42b811e802b0a7c00a400ba1e600240718021023602dc05f80770f42007402481d9007200c40ef812315961f6c00586590aea038471e896703560ae4654400b81de002405b811b005e1f6c39c800102c6002c02b8268806303bc0ec80bf0012046c071831900761964070809b006216dc0cc8ceb1c7a188c72483d71a360a0201dc0090236039c017c1b903322e1c4b3802e807303bc3d080090236038c07b82111dc2008c0ef812315922b2c3ed80a30f8e33ea011c039021d007600480bf004201dc05b87a10236038c011801d03be048c56587dd007619643118ec30d2a1e540818e1b018d00ee0048077016e1f7430687db0e7200742b485bb0362002a017c65b153e00042f28015024a2d6464282b08017043c09180b70012046c00081630f2a002c6268037058a) (ReplayFast.packedGroup 4 0xcb721e600140018009020a0004003834f00a6023408d82390069001e00280fd0006195c2ba80bf153e0004005811b000e0494033813d024642f400f40078006001407e8009020a002c08d86570aea02fc34a87b100222a7c003800f0cb600340cc8a9105060bfc3a284da802315d4094400f817e000c00280fd0cae15d434a87b10016046c003800d0cb62a7c00781370e86004c0d38edb024614b429482031c360a242e5400f8006001407e80150b2a002c08d86570faa02fc54f800106da042c0a1800f0022013c24e84da802b02fc02580950026048a007c103085a130442c85ef01c9003634a865700120414256857500022a7c1b6816700be396c24881990c7e1fd47e383c702461cdc1b98e1b060a09ac0a684d0800f002408280030cae000407b800d000e179c3c58198801702fc34a800100720fc41c68255094e0004028811307e202fc092801d055a049432b80f7043e179c30686110c1e18547e7806d033200a40914005801600140cc400b8012041400080030036019c09181250cae15d454f8e5b0151001600481050002000c00d8067011a195c2ba8123024a006464a80bf00e21c9408d80f703d2001c2f381690086352a001c7a10016046c0048105000604940c380bf16b2325454f800106da)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h42 h44 h51 h52 h58 h59 h61 h62 h64 h115 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3300,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u51 Z905 51),Z4132,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1573,Z2369⟩,⟨⟨Z368,Z3557,Z368,Z368⟩,(R u6 Z1067 6),Z1746,Z2473⟩,⟨⟨Z563,Z3938,Z563,Z563⟩,Z1213,(R u6 Z1921 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4043,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2081 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z954,Z4158,Z954,Z954⟩,(R (R Z1613 u64 64) u160 160),Z2393⟩,⟨⟨(R u42 Z434 42),Z3663,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u70 Z1102 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z602 u5 5),Z3963,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1334,(R u7 Z1962 7),Z2787⟩,⟨⟨Z755,(R Z4062 u26 26),Z755,Z755⟩,Z1508,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2907⟩⟩,⟨⟨⟨Z162,Z3386,Z162,Z162⟩,Z990,Z1635,Z2415⟩,⟨⟨Z490,Z3823,Z490,Z490⟩,(R u71 Z1144 71),Z1845,(R u51 Z2607 51)⟩,⟨⟨(R u6 Z642 6),(R Z3983 u26 26),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1380,(R u71 Z2002 71),(R u51 Z2811 51)⟩,⟨⟨Z792,Z4083,Z792,Z792⟩,Z1530,(R Z2272 u106 106),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3489,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1032,(R (R Z1687 u105 105) u113 113),Z2444⟩,⟨⟨Z526,Z3915,Z526,Z526⟩,Z1184,Z1883,(R Z2697 u115 115)⟩,⟨⟨(R u70 Z677 70),Z4015,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,Z2045,Z2840⟩,⟨⟨Z858,Z4103,Z858,Z858⟩,Z1549,(R (R Z2327 u105 105) u125 125),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3305,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u51 Z916 51),Z4139,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1579,(R Z2380 u106 106)⟩,⟨⟨(R u1 Z379 1),Z3603,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1074 6),(R u51 Z1754 51),Z2482⟩,⟨⟨Z575,Z3946,Z575,Z575⟩,(R u57 Z1234 57),(R u70 Z1935 70),Z2757⟩,⟨⟨(R u71 Z727 71),(R Z4048 u26 26),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,(R u42 Z2135 42),Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3328,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4162,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1617,Z2398⟩,⟨⟨Z453,Z3689,Z453,Z453⟩,(R u7 Z1113 7),Z1828,Z2547⟩,⟨⟨Z613,Z3969,Z613,Z613⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1971 7),Z2792⟩,⟨⟨Z771,Z4067,Z771,Z771⟩,Z1512,Z2214,Z2911⟩⟩,⟨⟨⟨Z189,Z3413,Z189,Z189⟩,Z998,Z1639,Z2420⟩,⟨⟨Z500,Z3868,Z500,Z500⟩,(R u71 Z1152 71),Z1849,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3987,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,Z2011,Z2815⟩,⟨⟨(R u1 Z804 1),(R Z4088 u62 62),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1535,Z2278,Z3198⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3500,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1039,(R u42 Z1701 42),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z538,Z3923,Z538,Z538⟩,Z1190,Z1890,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 Z691 7),Z4019,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1426,Z2054,(R Z2853 u115 115)⟩,⟨⟨Z875,Z4109,Z875,Z875⟩,Z1555,Z2331,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3312,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z4144,Z929,Z929⟩,Z1584,Z2384⟩,⟨⟨(R Z391 u137 137),Z3632,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1086 70),Z1773,Z2486⟩,⟨⟨Z579,Z3951,Z579,Z579⟩,Z1312,(R u70 Z1944 70),Z2766⟩,⟨⟨Z735,(R Z4053 u26 26),Z735,Z735⟩,(R Z1478 u125 125),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z978,Z4166,Z978,Z978⟩,Z1623,Z2406⟩,⟨⟨(R Z473 u106 106),Z3743,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u7 Z1122 7),Z1832,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z622,Z3974,Z622,Z622⟩,Z1354,(R u7 Z1978 7),Z2801⟩,⟨⟨Z778,Z4073,Z778,Z778⟩,Z1517,(R Z2221 u123 123),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1002,(R u1 Z1649 1),Z2425⟩,⟨⟨Z507,Z3906,Z507,Z507⟩,Z1158,Z1860,Z2685⟩,⟨⟨(R u70 Z661 70),Z3999,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,Z2025,Z2820⟩,⟨⟨(R u1 Z811 1),Z4093,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1539,(R (R Z2302 u61 61) u173 173),(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3517,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1048,Z1716,Z2464⟩,⟨⟨Z554,Z3929,Z554,Z554⟩,Z1196,(R Z1901 u69 69),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 Z700 7),Z4031,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1433,Z2062,(R Z2858 u115 115)⟩,⟨⟨Z886,Z4123,Z886,Z886⟩,Z1564,(R u42 Z2340 42),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z949 u115 115),Z4149,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1595,Z2388⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3645,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1095 70),(R Z1795 u115 115),(R u57 Z2496 57)⟩,⟨⟨Z590,Z3955,Z590,Z590⟩,Z1322,(R u70 Z1950 70),Z2782⟩,⟨⟨Z746,(R Z4058 u26 26),Z746,Z746⟩,Z1483,Z2183,Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z984,Z1627,Z2411⟩,⟨⟨Z481,Z3757,Z481,Z481⟩,(R u7 Z1129 7),Z1837,Z2583⟩,⟨⟨(R Z630 u69 69),Z3978,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1994 71),Z2806⟩,⟨⟨Z787,Z4077,Z787,Z787⟩,Z1522,Z2258,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1019,(R Z1661 u161 161),Z2433⟩,⟨⟨Z516,Z3911,Z516,Z516⟩,Z1174,(R Z1875 u5 5),Z2692⟩,⟨⟨(R u70 Z670 70),Z4007,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1406,Z2035,Z2830⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4098,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1544,Z2317,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3545,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1057,Z1742,Z2469⟩,⟨⟨Z559,Z3934,Z559,Z559⟩,Z1204,(R u6 Z1914 6),Z2742⟩,⟨⟨(R u7 Z706 7),Z4036,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1449 u157 157),(R u57 (R u42 Z2074 42) 57),Z2869⟩,⟨⟨Z895,Z4128,Z895,Z895⟩,Z1569,Z2358,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3301,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u51 Z907 51),Z4133,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1575,Z2371⟩,⟨⟨(R u1 Z370 1),Z3559,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1069 6),Z1748,Z2474⟩,⟨⟨Z564,Z3941,Z564,Z564⟩,(R u57 Z1229 57),(R u6 Z1923 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4044,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2083 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z957,Z4159,Z957,Z957⟩,Z1614,Z2394⟩,⟨⟨(R Z442 u26 26),Z3665,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u70 Z1103 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u57 Z2505 57)⟩,⟨⟨Z609,Z3964,Z609,Z609⟩,Z1336,(R u7 Z1965 7),Z2788⟩,⟨⟨Z758,Z4063,Z758,Z758⟩,Z1509,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2908⟩⟩,⟨⟨⟨Z163,Z3388,Z163,Z163⟩,Z992,Z1636,Z2416⟩,⟨⟨Z493,Z3825,Z493,Z493⟩,(R u71 Z1146 71),Z1846,(R u51 Z2610 51)⟩,⟨⟨(R u6 Z644 6),(R Z3984 u26 26),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1381,(R u71 Z2003 71),(R u51 Z2812 51)⟩,⟨⟨(R u1 Z795 1),Z4085,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1531,(R Z2273 u106 106),(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3491,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1034,Z1693,Z2450⟩,⟨⟨Z527,Z3916,Z527,Z527⟩,Z1186,Z1884,Z2700⟩,⟨⟨(R u70 Z679 70),(R Z4016 u26 26),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,Z2048,Z2841⟩,⟨⟨(R Z866 u26 26),Z4105,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1550,(R (R Z2328 u105 105) u125 125),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3306,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,Z4140,Z919,Z919⟩,Z1581,(R Z2381 u106 106)⟩,⟨⟨(R u1 Z382 1),Z3610,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1076 6),(R u51 Z1760 51),Z2483⟩,⟨⟨Z576,(R Z3947 u26 26),Z576,Z576⟩,(R u57 Z1235 57),(R u70 Z1938 70),Z2759⟩,⟨⟨(R u71 Z729 71),(R Z4049 u26 26),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z4163 u62 62),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1620,Z2399⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,(R u7 Z1116 7),Z1829,Z2551⟩,⟨⟨Z616,Z3970,Z616,Z616⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1973 7),Z2793⟩,⟨⟨Z772,Z4069,Z772,Z772⟩,Z1513,(R (R Z2217 u105 105) u123 123),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z190,Z3415,Z190,Z190⟩,Z999,Z1640,Z2421⟩,⟨⟨Z503,Z3901,Z503,Z503⟩,(R u71 Z1153 71),Z1850,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z651 6),Z3989,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,Z2019,(R u51 Z2817 51)⟩,⟨⟨(R u1 Z806 1),Z4089,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1536,(R (R Z2297 u61 61) u173 173),Z3200⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1041,(R u42 Z1704 42),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3924,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1191,Z1892,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z694 7),Z4027,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1427,Z2059,(R Z2854 u115 115)⟩,⟨⟨Z876,Z4110,Z876,Z876⟩,Z1561,Z2333,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3313,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R Z4145 u62 62),Z935,Z935⟩,Z1585,Z2385⟩,⟨⟨(R u65 Z396 65),Z3641,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1089 70),Z1774,Z2487⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,(R u122 Z1314 122),(R u70 Z1946 70),(R Z2777 u62 62)⟩,⟨⟨Z739,(R Z4054 u26 26),Z739,Z739⟩,(R (R Z1479 u89 89) u125 125),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,(R Z4167 u62 62),Z980,Z980⟩,Z1624,Z2407⟩,⟨⟨Z474,Z3749,Z474,Z474⟩,(R u7 Z1124 7),Z1833,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z625,(R Z3975 u62 62),Z625,Z625⟩,Z1365,(R u71 Z1988 71),Z2802⟩,⟨⟨Z781,Z4074,Z781,Z781⟩,Z1518,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1003,(R u1 Z1650 1),Z2427⟩,⟨⟨Z510,(R Z3907 u26 26),Z510,Z510⟩,Z1163,Z1866,Z2686⟩,⟨⟨(R u70 Z664 70),Z4000,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,Z2028,Z2821⟩,⟨⟨(R u65 Z821 65),Z4094,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1540,Z2304,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3519,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1051 u69 69),Z1720,Z2465⟩,⟨⟨Z555,Z3930,Z555,Z555⟩,Z1198,(R Z1902 u69 69),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z701 7),(R Z4032 u26 26),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1434,(R u57 (R u42 Z2067 42) 57),Z2859⟩,⟨⟨Z889,Z4124,Z889,Z889⟩,Z1565,(R u42 Z2342 42),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z950 u115 115),Z4150,(R Z950 u115 115),(R Z950 u115 115)⟩,(R (R Z1609 u64 64) u160 160),Z2389⟩,⟨⟨Z421,Z3649,Z421,Z421⟩,(R u70 Z1097 70),(R Z1798 u115 115),(R u57 Z2497 57)⟩,⟨⟨Z596,Z3956,Z596,Z596⟩,Z1323,(R u70 Z1951 70),Z2783⟩,⟨⟨Z749,(R Z4059 u26 26),Z749,Z749⟩,Z1484,Z2185,Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z986,Z1632,Z2412⟩,⟨⟨Z484,Z3810,Z484,Z484⟩,(R u7 Z1130 7),Z1839,(R u122 Z2587 122)⟩,⟨⟨Z633,Z3979,Z633,Z633⟩,(R Z1373 u123 123),(R u71 Z1997 71),(R u51 Z2807 51)⟩,⟨⟨Z789,Z4078,Z789,Z789⟩,Z1523,Z2267,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3469,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1022,(R u65 Z1670 65),Z2435⟩,⟨⟨Z519,Z3912,Z519,Z519⟩,Z1176,(R Z1876 u5 5),Z2693⟩,⟨⟨(R u70 Z673 70),(R Z4011 u62 62),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1407,Z2038,Z2834⟩,⟨⟨Z845,Z4099,Z845,Z845⟩,Z1545,(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3546,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1060 6),(R Z1743 u106 106),Z2470⟩,⟨⟨Z560,(R Z3935 u62 62),Z560,Z560⟩,Z1207,(R u6 Z1915 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z709 u143 143),Z4039,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2076 57),Z2875⟩,⟨⟨Z896,Z4129,Z896,Z896⟩,Z1570,Z2359,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3303,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u51 Z911 51),Z4136,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1576,(R Z2376 u106 106)⟩,⟨⟨(R u1 Z373 1),Z3598,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1071 6),(R u51 Z1749 51),Z2476⟩,⟨⟨Z566,Z3944,Z566,Z566⟩,(R u57 Z1231 57),(R u6 Z1924 6),Z2753⟩,⟨⟨(R u71 Z723 71),(R Z4046 u62 62),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R u42 Z2122 42),Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3325,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z963,(R Z4160 u62 62),Z963,Z963⟩,Z1615,Z2395⟩,⟨⟨Z448,Z3668,Z448,Z448⟩,Z1105,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u57 Z2506 57)⟩,⟨⟨Z610,Z3965,Z610,Z610⟩,Z1339,(R u7 Z1967 7),Z2790⟩,⟨⟨Z760,Z4064,Z760,Z760⟩,Z1510,Z2203,Z2909⟩⟩,⟨⟨⟨Z187,Z3390,Z187,Z187⟩,Z993,Z1637,Z2418⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,(R u71 Z1148 71),Z1847,(R u51 Z2613 51)⟩,⟨⟨(R u6 Z647 6),Z3985,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1382,(R u71 Z2004 71),(R u51 Z2813 51)⟩,⟨⟨(R u1 Z798 1),Z4086,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1533,(R Z2275 u106 106),(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3495,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1035,(R u42 Z1695 42),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z528,Z3919,Z528,Z528⟩,Z1187,Z1886,Z2703⟩,⟨⟨Z682,Z4017,Z682,Z682⟩,Z1418,Z2049,Z2846⟩,⟨⟨Z872,Z4106,Z872,Z872⟩,Z1552,Z2329,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3310,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z4142,Z925,Z925⟩,Z1582,Z2382⟩,⟨⟨(R u1 Z383 1),Z3611,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1077 6),(R u51 Z1763 51),Z2484⟩,⟨⟨Z577,(R Z3948 u26 26),Z577,Z577⟩,(R Z1237 u26 26),(R u70 Z1940 70),Z2760⟩,⟨⟨(R u71 Z730 71),(R Z4050 u26 26),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2892⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z4164,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1621,Z2401⟩,⟨⟨(R Z469 u106 106),Z3691,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u7 Z1118 7),Z1830,Z2560⟩,⟨⟨Z618,Z3971,Z618,Z618⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1976 7),Z2794⟩,⟨⟨Z775,Z4070,Z775,Z775⟩,Z1514,(R (R Z2219 u105 105) u123 123),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3417,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1000,(R u1 Z1644 1),Z2422⟩,⟨⟨Z504,Z3904,Z504,Z504⟩,(R u71 Z1155 71),Z1851,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z653 6),Z3991,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1393,Z2022,(R u51 Z2818 51)⟩,⟨⟨(R u1 Z808 1),Z4090,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1537,(R (R Z2299 u61 61) u173 173),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1043,(R u42 Z1707 42),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3925,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1193,Z1895,(R Z2723 u181 181)⟩,⟨⟨(R u7 Z695 7),Z4028,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,Z2060,(R Z2855 u115 115)⟩,⟨⟨Z880,(R Z4111 u62 62),Z880,Z880⟩,Z1562,(R u42 Z2334 42),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3315,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z947 u115 115),Z4146,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1586,Z2386⟩,⟨⟨(R u65 Z399 65),Z3642,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1091 70),Z1777,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z581,Z3953,Z581,Z581⟩,(R u122 Z1315 122),(R u70 Z1947 70),Z2780⟩,⟨⟨Z742,(R Z4055 u26 26),Z742,Z742⟩,(R (R Z1480 u89 89) u125 125),Z2170,Z2898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z981,Z1625,Z2409⟩,⟨⟨Z477,Z3754,Z477,Z477⟩,(R u7 Z1126 7),Z1834,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),(R Z3976 u62 62),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1991 71),Z2804⟩,⟨⟨Z784,(R Z4075 u62 62),Z784,Z784⟩,Z1519,Z2254,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3443,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1004,(R u1 Z1653 1),Z2430⟩,⟨⟨Z512,(R Z3908 u26 26),Z512,Z512⟩,Z1168,Z1869,Z2689⟩,⟨⟨(R u70 Z667 70),Z4001,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,Z2033,(R u51 Z2823 51)⟩,⟨⟨(R u65 Z824 65),Z4095,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1541,Z2306,Z3211⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3521,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1053 u69 69),Z1722,Z2467⟩,⟨⟨Z557,Z3931,Z557,Z557⟩,Z1200,Z1905,Z2729⟩,⟨⟨(R u7 Z703 7),Z4033,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1439,(R u57 (R u42 Z2070 42) 57),Z2862⟩,⟨⟨Z892,Z4125,Z892,Z892⟩,Z1566,(R Z2353 u62 62),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,(R Z4151 u62 62),Z951,Z951⟩,(R (R Z1610 u64 64) u160 160),Z2390⟩,⟨⟨(R u42 Z425 42),Z3651,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u70 Z1099 70),Z1799,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z599,Z3959,Z599,Z599⟩,Z1327,Z1952,Z2785⟩,⟨⟨Z751,(R Z4060 u26 26),Z751,Z751⟩,(R (R Z1506 u26 26) u62 62),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2903⟩⟩,⟨⟨⟨Z141,Z3384,Z141,Z141⟩,Z988,Z1633,Z2413⟩,⟨⟨Z486,Z3811,Z486,Z486⟩,(R u71 Z1139 71),Z1841,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z638 6),Z3980,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1999 71),Z2808⟩,⟨⟨Z790,Z4080,Z790,Z790⟩,Z1528,Z2269,(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3472,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1025 u5 5),(R u65 Z1673 65),Z2437⟩,⟨⟨Z521,Z3913,Z521,Z521⟩,Z1178,Z1880,(R Z2694 u115 115)⟩,⟨⟨(R u70 Z674 70),(R Z4012 u62 62),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,Z2042,Z2835⟩,⟨⟨Z849,(R Z4100 u62 62),Z849,Z849⟩,Z1546,(R Z2324 u105 105),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1063 6),(R Z1744 u106 106),Z2471⟩,⟨⟨Z561,(R Z3936 u62 62),Z561,Z561⟩,Z1210,(R u6 Z1918 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4040,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2078 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z898,(R Z4130 u62 62),Z898,Z898⟩,Z1571,Z2363,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3304,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u51 Z913 51),(R Z4138 u62 62),(R u51 Z913 51),(R u51 Z913 51)⟩,Z1578,(R Z2378 u106 106)⟩,⟨⟨(R u1 Z376 1),Z3602,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1073 6),(R u51 Z1752 51),Z2481⟩,⟨⟨Z574,Z3945,Z574,Z574⟩,(R u57 Z1232 57),(R u6 Z1925 6),Z2754⟩,⟨⟨(R u71 Z726 71),Z4047,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R u42 Z2126 42),Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3327,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z965,Z4161,Z965,Z965⟩,Z1616,Z2396⟩,⟨⟨Z450,Z3670,Z450,Z450⟩,Z1110,Z1827,Z2541⟩,⟨⟨Z612,Z3966,Z612,Z612⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1968 7),Z2791⟩,⟨⟨Z761,Z4065,Z761,Z761⟩,Z1511,Z2205,Z2910⟩⟩,⟨⟨⟨Z188,Z3412,Z188,Z188⟩,Z995,Z1638,Z2419⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,(R u71 Z1150 71),Z1848,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z648 6),Z3986,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,Z2005,Z2814⟩,⟨⟨(R u1 Z800 1),Z4087,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1534,Z2276,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3498,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1037,(R u42 Z1698 42),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z532,Z3920,Z532,Z532⟩,Z1189,Z1889,Z2713⟩,⟨⟨Z686,Z4018,Z686,Z686⟩,Z1424,Z2051,Z2847⟩,⟨⟨Z873,Z4108,Z873,Z873⟩,Z1553,(R u42 Z2330 42),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3311,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z4143,Z926,Z926⟩,Z1583,Z2383⟩,⟨⟨(R u1 Z385 1),Z3613,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1079 u150 150),Z1768,Z2485⟩,⟨⟨Z578,Z3950,Z578,Z578⟩,(R u122 Z1308 122),(R u70 Z1941 70),Z2765⟩,⟨⟨(R u71 Z732 71),(R Z4051 u26 26),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2893⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z977 u52 52) u148 148),(R Z4165 u62 62),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1622,Z2404⟩,⟨⟨(R Z472 u106 106),Z3696,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u7 Z1120 7),Z1831,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z619,Z3972,Z619,Z619⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1977 7),Z2800⟩,⟨⟨Z777,Z4072,Z777,Z777⟩,Z1516,(R (R Z2220 u105 105) u123 123),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3422,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1001,(R u1 Z1647 1),Z2424⟩,⟨⟨Z506,Z3905,Z506,Z506⟩,(R u71 Z1156 71),Z1852,Z2684⟩,⟨⟨(R Z656 u142 142),Z3995,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1394,Z2023,(R u51 Z2819 51)⟩,⟨⟨(R u1 Z809 1),Z4092,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1538,(R (R Z2301 u61 61) u173 173),(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3506,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1045,(R u42 Z1710 42),Z2463⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3926,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1194,(R Z1900 u69 69),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u7 Z697 7),(R Z4030 u62 62),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1429,Z2061,(R Z2857 u115 115)⟩,⟨⟨Z882,Z4112,Z882,Z882⟩,Z1563,(R u42 Z2336 42),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3316,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z948 u115 115),Z4148,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1587,Z2387⟩,⟨⟨(R u65 Z405 65),Z3644,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1093 70),Z1783,(R u57 Z2493 57)⟩,⟨⟨Z586,Z3954,Z586,Z586⟩,(R Z1316 u89 89),(R u70 Z1949 70),Z2781⟩,⟨⟨Z745,(R Z4056 u26 26),Z745,Z745⟩,Z1481,Z2181,Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z982,Z1626,Z2410⟩,⟨⟨Z480,Z3756,Z480,Z480⟩,(R u7 Z1127 7),Z1835,(R u122 Z2581 122)⟩,⟨⟨(R Z628 u69 69),Z3977,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1993 71),Z2805⟩,⟨⟨Z786,Z4076,Z786,Z786⟩,Z1520,Z2256,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1013,(R u1 Z1655 1),Z2432⟩,⟨⟨Z513,Z3910,Z513,Z513⟩,Z1172,(R Z1874 u5 5),Z2690⟩,⟨⟨(R u70 Z668 70),Z4005,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,Z2034,(R u51 Z2824 51)⟩,⟨⟨(R u65 Z830 65),Z4097,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1543,Z2311,Z3231⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3524,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1054 u69 69),(R Z1741 u106 106),Z2468⟩,⟨⟨Z558,Z3932,Z558,Z558⟩,Z1202,(R u6 Z1912 6),Z2736⟩,⟨⟨(R u7 Z704 7),Z4034,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1440,(R u57 (R u42 Z2072 42) 57),Z2863⟩,⟨⟨Z894,Z4127,Z894,Z894⟩,Z1567,Z2357,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4152,Z952,Z952⟩,(R (R Z1612 u64 64) u160 160),Z2392⟩,⟨⟨(R u42 Z428 42),Z3661,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u70 Z1100 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z601 u5 5),Z3960,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1333,Z1958,Z2786⟩,⟨⟨Z752,(R (R Z4061 u26 26) u62 62),Z752,Z752⟩,(R (R Z1507 u26 26) u62 62),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2906⟩⟩,⟨⟨⟨Z161,Z3385,Z161,Z161⟩,Z989,Z1634,Z2414⟩,⟨⟨Z487,Z3817,Z487,Z487⟩,(R u71 Z1142 71),Z1842,(R u51 Z2606 51)⟩,⟨⟨(R u6 Z641 6),Z3981,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,(R u71 Z2000 71),Z2809⟩,⟨⟨Z791,Z4082,Z791,Z791⟩,Z1529,(R Z2270 u106 106),Z3052⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3488,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1027 u5 5),(R u65 Z1679 65),Z2439⟩,⟨⟨Z522,Z3914,Z522,Z522⟩,Z1181,Z1881,(R Z2695 u115 115)⟩,⟨⟨(R u70 Z676 70),Z4013,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,Z2043,Z2836⟩,⟨⟨Z852,Z4101,Z852,Z852⟩,Z1547,(R (R Z2325 u105 105) u125 125),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3555,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1065 6),(R Z1745 u106 106),Z2472⟩,⟨⟨Z562,Z3937,Z562,Z562⟩,Z1212,(R u6 Z1920 6),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z717 71),Z4041,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2080 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u51 Z902 51),Z4131,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1572,Z2365,Z3299⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
