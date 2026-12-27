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
private def s2307654 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68726792478765) (lf 155653) (lf 155653)) (node (lf 8265006124671490523280) (lf 3211615) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 279255615845777434) (lf 62128917192777)) (node (node (lf 1679517) (lf 62129789829168) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 12885426183) (lf 128105521225897) (lf 128105521225897)) (lf 106115691405471) (lf 136903761928345)) (node (node (lf 47832447000599) (lf 8523726910) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 138548666662936) (lf 11879702699) (lf 11879702699)) (lf 4899512387) (lf 53332690001951)) (node (node (lf 1946378261) (lf 3227927) (lf 1946378261) (lf 1946378261)) (node (lf 30239992635415) (lf 139652339056726) (lf 30239992635415) (lf 30239992635415)) (lf 129206509478091) (lf 876643))) (node (node (node (lf 1335443) (lf 132507057823949) (lf 1335443) (lf 1335443)) (node (lf 24741763391523) (lf 1089543) (lf 24741763391523) (lf 24741763391523)) (lf 4094124061) (lf 8855446076609906966672)) (node (node (lf 1302663) (lf 132507057660081) (lf 1302663) (lf 1302663)) (node (lf 10994736881380184383522) (lf 16643981319) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 9371806279240076607646) (lf 423388398255423514)) (node (node (lf 7895918115861830975622) (lf 141304359002305) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 105565330604086) (lf 35737416605737) (lf 35737416605737)) (lf 47834058006599) (lf 140202833862875)) (node (node (lf 12684861589) (lf 3162407) (lf 12684861589) (lf 12684861589)) (node (lf 3825655849) (lf 16644866168) (lf 3825655849) (lf 3825655849)) (lf 5436448837) (lf 7449894951))) (node (node (node (lf 319495) (lf 62129856929839) (lf 319495) (lf 319495)) (node (lf 3154452519) (lf 13422362629) (lf 3154452519) (lf 3154452519)) (lf 139100906021021) (lf 6174687252)) (node (node (lf 1204243) (lf 2072805) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 13422362641) (lf 3020251173) (lf 3020251173)) (lf 106115691323553) (lf 6241869901)) (node (node (lf 101715094446217) (lf 9482770506747171569856) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607917) (lf 15302344762) (lf 132504104607917) (lf 132504104607917)) (lf 40136939708425) (lf 9371954918370892693662)) (node (node (lf 10805829783) (lf 3178813) (lf 10805829783) (lf 10805829783)) (lf 66524816023593) (lf 8707854109071898132676) (lf 132506789159081))) (node (node (node (lf 368657) (lf 132507192090799) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 16912449541) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956079) (lf 122609976533143)) (node (node (lf 1677893651) (lf 8389361724) (lf 1677893651) (lf 1677893651)) (node (lf 12684992677) (lf 16912449553) (lf 12684992677) (lf 12684992677)) (lf 1597507) (lf 139103053766861)) (node (node (lf 10404368998033204142098) (lf 3227913) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094058533) (lf 117661166649416) (lf 4094058533) (lf 4094058533)) (lf 128107668971721) (lf 141302345490641)) (node (node (lf 53330676293661) (lf 3211591) (lf 53330676293661) (lf 53330676293661)) (lf 1116994424628641944) (lf 13893198023) (lf 495455339819909162)))) (node (node (node (node (lf 286727) (lf 13429788191944845393964) (lf 286727) (lf 286727)) (node (lf 3422855203) (lf 3342687) (lf 3422855203) (lf 3422855203)) (lf 105015911211163) (lf 114912858317001)) (node (node (lf 385041) (lf 132507192107241) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 14362001415) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117047) (lf 1117015867454455960)) (node (node (lf 84023517438318590189256710) (lf 141304358887647) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 105564391079976) (lf 11745452199) (lf 11745452199)) (lf 112713432342723) (lf 69825364451415)) (node (node (lf 4093911069) (lf 3244315) (lf 4093911069) (lf 4093911069)) (node (lf 252231819058266134) (lf 131956025983066) (lf 252231819058266134) (lf 252231819058266134)) (lf 120410416439491) (lf 7181459491))) (node (node (node (lf 1089541) (lf 139104127590605) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 1089553) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 4362575917) (lf 680003)) (node (node (lf 1695903) (lf 9445818464107210014928) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 17046683655) (lf 129204227498147) (lf 129204227498147)) (lf 35738356162593) (lf 122610245001371)) (node (node (lf 18143619768329) (lf 141304358904033) (lf 18143619768329) (lf 18143619768329)) (node (lf 91880723694654925561987088) (lf 123157516910646) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5839118407) (lf 123710025162911)) (node (node (lf 1302559) (lf 3162411) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 136355146301546) (lf 35737953558553) (lf 35737953558553)) (lf 7315497029) (lf 7382777894))) (node (node (node (lf 1368199) (lf 69826572574799) (lf 1368199) (lf 1368199)) (node (lf 3691307043) (lf 14630469637) (lf 3691307043) (lf 3691307043)) (lf 1135012671898730668) (lf 1761367)) (node (node (lf 5570207763) (lf 17249018073) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 14630469649) (lf 4094042157) (lf 4094042157)) (lf 141300197728441) (lf 68725718605853)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827497320592) (lf 138550948364346) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 43985364631560) (lf 53332690051105)) (node (node (lf 12819095707) (lf 3211583) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 6376005711) (lf 1080992018976014504))) (node (node (node (lf 630789) (lf 140203773485231) (lf 630789) (lf 630789)) (node (lf 2066251531580122365960) (lf 139271) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 69823216705591) (lf 118761685827734)) (node (node (lf 1946361877) (lf 17249050861) (lf 1946361877) (lf 1946361877)) (node (lf 1433647) (lf 92369177608216) (lf 1433647) (lf 1433647)) (lf 6644342851) (lf 1135030266232520908)) (node (node (lf 102814874558611) (lf 3244301) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825508373) (lf 128656283091016) (lf 3825508373) (lf 3825508373)) (lf 8560262138234951729288) (lf 141302345474265)) (node (node (lf 87046201075363972919820304) (lf 3162443) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638710399019) (lf 16040714439) (lf 130307900137643)))) (node (node (node (node (lf 548899) (lf 132507057873101) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 3342701) (lf 6644097059) (lf 6644097059)) (lf 103366643761306) (lf 132505178595529)) (node (node (lf 647175) (lf 141303419363561) (lf 647175) (lf 647175)) (node (lf 1400875) (lf 15033171975) (lf 1400875) (lf 1400875)) (lf 105015911309471) (lf 51133398278171)) (node (node (lf 100615985504407) (lf 140754603065566) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 123156577386536) (lf 16040452263) (lf 16040452263)) (lf 918844288368394372) (lf 69825364418639)) (node (node (lf 6241624093) (lf 3244321) (lf 6241624093) (lf 6241624093)) (node (lf 105015642742935) (lf 15302656096) (lf 105015642742935) (lf 105015642742935)) (lf 981897982156300482) (lf 15638241445))) (node (node (node (lf 565253) (lf 8855504637150434525356) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 11274616837) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311901) (lf 5839151123)) (node (node (lf 139273) (lf 9445818464106941382832) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 11274616849) (lf 129205167055019) (lf 129205167055019)) (lf 292768064398032928) (lf 999920078253801626)) (node (node (lf 252215324504653832) (lf 141304224686273) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 97318524526761) (lf 136351656640566) (lf 97318524526761) (lf 97318524526761)) (lf 118211393167559) (lf 140202699612375)) (node (node (lf 6375612447) (lf 3309867) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136281) (lf 138554572243056) (lf 66524279136281) (lf 66524279136281)) (lf 14832738507) (lf 136905372803301))) (node (node (node (lf 79790579942186610048679940) (lf 7449960495) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 1867781) (lf 100616656707747) (lf 100616656707747)) (lf 1564735) (lf 52232641372183)) (node (node (lf 5570256915) (lf 16711884985) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 1867793) (lf 7315365933) (lf 7315365933)) (lf 141300197695665) (lf 68725987057741)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 417827) (lf 119859653066816) (lf 417827) (lf 417827)) (lf 119311039013063) (lf 436900847076114464)) (node (node (lf 14966841503) (lf 3326271) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 6375989319) (lf 61030211084363))) (node (node (node (lf 9887797121271134814212) (lf 9372026984762365821102) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252227970163572744) (lf 10200743943) (lf 252227970163572744) (lf 252227970163572744)) (lf 69823216672799) (lf 136904298930391)) (node (node (lf 83572884127876) (lf 141304224522429) (lf 83572884127876) (lf 83572884127876)) (node (lf 7449485359) (lf 109961363914776) (lf 7449485359) (lf 7449485359)) (lf 5570650179) (lf 1135030266232406172)) (node (node (lf 120407194820755) (lf 3162383) (lf 120407194820755) (lf 120407194820755)) (node (lf 32989107339284) (lf 139651399532616) (lf 32989107339284) (lf 32989107339284)) (lf 58829979623499) (lf 141302345441489)) (node (node (lf 106113677893785) (lf 3342667) (lf 106113677893785) (lf 106113677893785)) (lf 34638576115739) (lf 44535523156041) (lf 1071986469458493610)))) (node (node (node (node (lf 1597573) (lf 130307900350637) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 35738222026797) (lf 132506252353741)) (node (node (lf 9961593105864873607174) (lf 132507191877809) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 15704342535) (lf 58827831861283) (lf 58827831861283)) (lf 140200551833775) (lf 3468402267056396386330)) (node (node (lf 118208171532435) (lf 1153061708313116862) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695688749) (lf 136350717116456) (lf 62125695688749) (lf 62125695688749)) (lf 1026932878649892996) (lf 105785658228184424395685918)) (node (node (lf 14832345243) (lf 3178789) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552431766) (lf 138553498501216) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436448843) (lf 130307497435301))) (node (node (node (lf 1613957) (lf 1957999) (lf 1613957) (lf 1613957)) (node (lf 1026915284316102788) (lf 12482723845) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115557187757) (lf 6241804309)) (node (node (lf 1187977) (lf 679987) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 12482723857) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744829) (lf 6510321755)) (node (node (lf 119307817394327) (lf 141303956119745) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849705) (lf 109963645616186) (lf 132503030849705) (lf 132503030849705)) (lf 963883583378350214) (lf 140202699579599)) (node (node (lf 4228112407) (lf 3260721) (lf 4228112407) (lf 4228112407)) (node (lf 3825541145) (lf 139654889193596) (lf 3825541145) (lf 3825541145)) (lf 15906513101) (lf 136904835899561))) (node (node (node (lf 6198790635083801870468) (lf 8523735087) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 819747502366670982) (lf 16107044869) (lf 819747502366670982) (lf 819747502366670982)) (lf 69823350956091) (lf 51682885550102)) (node (node (lf 10403111059) (lf 2072701) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 16107044881) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545760) (lf 105181121531399715726917660)) (node (node (lf 50029859659795) (lf 3326211) (lf 50029859659795) (lf 50029859659795)) (node (lf 3691405331) (lf 131954281152576) (lf 3691405331) (lf 3691405331)) (lf 119310502125705) (lf 123710025212113)) (node (node (lf 53328528793625) (lf 3227973) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184537) (lf 14027448523) (lf 61030076801099))) (node (node (node (lf 1286277) (lf 62129856946257) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 12214255623) (lf 128105521160359) (lf 128105521160359)) (lf 96114251527134608588390430) (lf 136903762043033)) (node (node (lf 30238247673875) (lf 1153060608667254972) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243495) (lf 15302066200) (lf 4228243495) (lf 4228243495)) (lf 13624713411) (lf 69825498701915)) (node (node (lf 981871590655615122) (lf 3293455) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 128657222615126) (lf 1499191) (lf 1499191)) (lf 12175328519692063703115) (lf 9445746397716005191840)) (node (node (lf 7084274890716363292816) (lf 3342673) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 279256166205636650) (lf 62128917192783) (lf 68727060930667))))) (node (node (node (node (node (lf 286725) (lf 68727060930637) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 3277151) (lf 1335331) (lf 1335331)) (lf 105016045559979) (lf 101553310987325458780586000)) (node (node (lf 1679533) (lf 508967238280806448) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 12886007872) (lf 128104984289417) (lf 128104984289417)) (lf 140200686117051) (lf 1117015867454570696)) (node (node (lf 47832446984211) (lf 8523595838) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 139648178307096) (lf 11879702695) (lf 11879702695)) (lf 5167947843) (lf 69825498701903)) (node (node (lf 4093878299) (lf 3277079) (lf 4093878299) (lf 4093878299)) (node (lf 34638307581975) (lf 123159932829786) (lf 34638307581975) (lf 34638307581975)) (lf 120410282221763) (lf 811075))) (node (node (node (lf 1597587) (lf 132507057823917) (lf 1597587) (lf 1597587)) (node (lf 2751766563) (lf 1106053) (lf 2751766563) (lf 2751766563)) (lf 8389107771) (lf 8855446076609906933904)) (node (node (lf 1433735) (lf 141303419314385) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 16644104312) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 122610379350219)) (node (node (lf 7896026205551422750854) (lf 141304358969585) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695672361) (lf 109963377180726) (lf 62125695672361) (lf 62125695672361)) (lf 5302198343) (lf 123710025195679)) (node (node (lf 14832345237) (lf 3211559) (lf 14832345237) (lf 14832345237)) (node (lf 3825655833) (lf 16913301628) (lf 3825655833) (lf 3825655833)) (lf 6241787981) (lf 6644359207))) (node (node (node (lf 581639) (lf 8523751535) (lf 581639) (lf 581639)) (node (lf 3691323431) (lf 13422862408) (lf 3691323431) (lf 3691323431)) (lf 139101174472877) (lf 5503483924)) (node (node (lf 1543675923) (lf 16913465572) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 13422960712) (lf 4094009387) (lf 4094009387)) (lf 141300197744817) (lf 8389369947)) (node (node (lf 101715631349897) (lf 9482770504547611443392) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607913) (lf 128655343566906) (lf 132504104607913) (lf 132504104607913)) (lf 44535120453641) (lf 9371950412022486253726)) (node (node (lf 12819112095) (lf 3195197) (lf 12819112095) (lf 12819112095)) (lf 66524816023577) (lf 1695823) (lf 136904835670185))) (node (node (node (lf 630801) (lf 140203907735759) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 16912523388) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956063) (lf 122060287959238)) (node (node (lf 1946329107) (lf 68726725247036) (lf 1946329107) (lf 1946329107)) (node (lf 15906218149) (lf 16912621692) (lf 15906218149) (lf 15906218149)) (lf 4765294659) (lf 139103053766813)) (node (node (lf 10404369013426501156891) (lf 3326217) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094058517) (lf 119860189937736) (lf 4094058517) (lf 4094058517)) (lf 8560262142083443769540) (lf 123710025113761)) (node (node (lf 53330676293657) (lf 3227975) (lf 53330676293657) (lf 53330676293657)) (lf 1116998273120665752) (lf 14966972619) (lf 486447590205374506)))) (node (node (node (node (lf 548871) (lf 13429788193594314162220) (lf 548871) (lf 548871)) (node (lf 6644080675) (lf 3178861) (lf 6644080675) (lf 6644080675)) (lf 104466222637226) (lf 123709085573325)) (node (node (lf 647185) (lf 141303419363565) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 14362402902) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117039) (lf 1794139)) (node (node (lf 84023517546408279781031942) (lf 141304358887615) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 109962437656616) (lf 12819226795) (lf 12819226795)) (lf 125907571876035) (lf 52232909938719)) (node (node (lf 6241394717) (lf 3277083) (lf 6241394717) (lf 6241394717)) (node (lf 279253966913847318) (lf 136354072559706) (lf 279253966913847318) (lf 279253966913847318)) (lf 129206509461699) (lf 15906709733))) (node (node (node (lf 73733) (lf 139104127590573) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 1187973) (lf 95119098552483) (lf 95119098552483)) (lf 4362575901) (lf 679955)) (node (node (lf 1695919) (lf 9445818464107210014896) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 17046757502) (lf 129205167038635) (lf 129205167038635)) (lf 35738221944865) (lf 122060556427466)) (node (node (lf 31338296188951) (lf 141304358904001) (lf 31338296188951) (lf 31338296188951)) (node (lf 91882494582086001678942224) (lf 15302311990) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 98530627489893313900199942) (lf 140202833862863)) (node (node (lf 2214846491) (lf 3195179) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023607) (lf 138554169589866) (lf 66524816023607) (lf 66524816023607)) (lf 7315628109) (lf 6577242150))) (node (node (node (lf 1630343) (lf 69826572574767) (lf 1630343) (lf 1630343)) (node (lf 3691372583) (lf 14630821978) (lf 3691372583) (lf 3691372583)) (lf 1135012671898730652) (lf 52232641470535)) (node (node (lf 1812127763) (lf 17249018041) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 14630920282) (lf 7315267629) (lf 7315267629)) (lf 106115557105825) (lf 6510321741)) (node (node (lf 7969822186296669536392) (lf 3195139) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827497287824) (lf 139650460008506) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 43985364615176) (lf 53332689952801)) (node (node (lf 14966579355) (lf 3244351) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 7449747535) (lf 1117020815994978472))) (node (node (node (lf 368669) (lf 1144046262788374734) (lf 368669) (lf 368669)) (node (lf 252227970163589156) (lf 1187847) (lf 252227970163589156) (lf 252227970163589156)) (lf 69823216705583) (lf 999917878962077846)) (node (node (lf 204821) (lf 17249050845) (lf 204821) (lf 204821)) (node (lf 3288719403) (lf 100065759117336) (lf 3288719403) (lf 3288719403)) (lf 5033746499) (lf 1008927827197264028)) (node (node (lf 120407060603027) (lf 3260685) (lf 120407060603027) (lf 120407060603027)) (node (lf 4093943829) (lf 131954818023496) (lf 4093943829) (lf 4093943829)) (lf 8560262142083443769480) (lf 123709890961569)) (node (node (lf 106113677910169) (lf 3195211) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399003) (lf 16040845519) (lf 131407411765419)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057873069) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 3285391) (lf 6644129827) (lf 6644129827)) (lf 104466155389082) (lf 132506252353743)) (node (node (lf 385055) (lf 132507192074449) (lf 385055) (lf 385055)) (node (lf 58826892337187) (lf 15033491552) (lf 58826892337187) (lf 58826892337187)) (lf 140200551866551) (lf 51133398212635)) (node (node (lf 118208171548823) (lf 140754603065534) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 15302197288) (lf 16040583343) (lf 16040583343)) (lf 8412634141899923931268) (lf 69825364418591)) (node (node (lf 10805813403) (lf 3277089) (lf 10805813403) (lf 10805813403)) (node (lf 104465954168998) (lf 128657893703776) (lf 104465954168998) (lf 104465954168998)) (lf 1053955576194228418) (lf 128108474179749))) (node (node (node (lf 1122437) (lf 9298240007368015970476) (lf 1122437) (lf 1122437)) (node (lf 774711505958748292) (lf 11275378728) (lf 774711505958748292) (lf 774711505958748292)) (lf 8389107757) (lf 6107586627)) (node (node (lf 270353) (lf 9445818463007429755056) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 11275477032) (lf 129205167022243) (lf 129205167022243)) (lf 292766964886405152) (lf 120960977551514)) (node (node (lf 252219172996694024) (lf 141304224555201) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 106114751783085) (lf 138550679928886) (lf 106114751783085) (lf 106114751783085)) (lf 118211393151171) (lf 122610245099679)) (node (node (lf 2080595991) (lf 3178801) (lf 2080595991) (lf 2080595991)) (node (lf 4362543145) (lf 139654083887216) (lf 4362543145) (lf 4362543145)) (lf 15906480331) (lf 132506789388489))) (node (node (node (lf 79791760533807327459983364) (lf 69826438324303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 1867909) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 51682885648454)) (node (node (lf 3025491222364862709779) (lf 141303956185305) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686315) (lf 1867921) (lf 11879686315) (lf 11879686315)) (lf 141300197695649) (lf 68725987057693)) (node (node (lf 32437539397651) (lf 3260675) (lf 32437539397651) (lf 32437539397651)) (node (lf 417811) (lf 123158187999296) (lf 417811) (lf 417811)) (lf 128107132035271) (lf 53332622835744)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 7449731143) (lf 61030211084331))) (node (node (node (lf 1286289) (lf 1144046262788145326) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 10201653272) (lf 97318121824421) (lf 97318121824421)) (lf 96111964126363120197550110) (lf 123709622509721)) (node (node (lf 85771907383428) (lf 16980484317) (lf 85771907383428) (lf 85771907383428)) (node (lf 3154468903) (lf 117657945423896) (lf 3154468903) (lf 3154468903)) (lf 6644392003) (lf 1826911)) (node (node (lf 120409073901723) (lf 3211535) (lf 120409073901723) (lf 120409073901723)) (node (lf 30789681315860) (lf 119861129461846) (lf 30789681315860) (lf 30789681315860)) (lf 58829979607107) (lf 123709622460577)) (node (node (lf 123705863938201) (lf 3178833) (lf 123705863938201) (lf 123705863938201)) (lf 34638576050203) (lf 53331750412365) (lf 129758144315562)))) (node (node (node (node (lf 1204359) (lf 139104127639757) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 35738222026781) (lf 132506252353737)) (node (node (lf 1302673) (lf 141303419347177) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 15704580202) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551833759) (lf 423388948615282714)) (node (node (lf 118209782145171) (lf 140203706269886) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416622121) (lf 138549740404776) (lf 35737416622121) (lf 35737416622121)) (lf 1630279) (lf 105785658223678075989245982)) (node (node (lf 10805813397) (lf 3195173) (lf 10805813397) (lf 10805813397)) (node (lf 104465886920854) (lf 139653010145376) (lf 104465886920854) (lf 104465886920854)) (lf 5167996997) (lf 15369543845))) (node (node (node (lf 1105927) (lf 7584211051) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 12483338298) (lf 1368103) (lf 1368103)) (lf 106115557187741) (lf 5570600981)) (node (node (lf 1319057) (lf 6577340466) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 12483436602) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691389105) (lf 53332555817037)) (node (node (lf 101715094462601) (lf 141303419248833) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607919) (lf 117660227125306) (lf 132504104607919) (lf 132504104607919)) (lf 963883583311200390) (lf 140202699579551)) (node (node (lf 6375596055) (lf 3309873) (lf 6375596055) (lf 6375596055)) (lf 8120639529) (lf 14832738501) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 110621361578709332567638062) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819750800968704134) (lf 16107217008) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356211759) (lf 423386199232135190)) (node (node (lf 84672462880915) (lf 68726792364093) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 16107315312) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595480224) (lf 123709890977997)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 136352327729216) (lf 3959840803) (lf 3959840803)) (lf 128107132035269) (lf 123710025212065)) (node (node (lf 53330676293663) (lf 3260741) (lf 53330676293663) (lf 53330676293663)) (lf 136901614182553) (lf 14027448519) (lf 61030076801067))) (node (node (node (lf 1417349) (lf 62129856946225) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 12214919222) (lf 101716705222821) (lf 101716705222821)) (lf 96114251522628260181950494) (lf 136904298930377)) (node (node (lf 47830433718291) (lf 2089087) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 128653061865496) (lf 7449468967) (lf 7449468967)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 981886983952621714) (lf 3326223) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638441930791) (lf 131955757547606) (lf 34638441930791) (lf 34638441930791)) (lf 12175328519691929477186) (lf 9445746397716005126304)) (node (node (lf 8264866511433774596240) (lf 3277149) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 279256166205636634) (lf 53331750395977) (lf 62129722712141))))) (node (node (node (node (node (lf 548869) (lf 68727060930605) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 3293535) (lf 2617548835) (lf 2617548835)) (lf 105016045559963) (lf 101553901283135817486237712)) (node (node (lf 918828892453732484) (lf 62129789599792) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 13422362631) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372719) (lf 1117015867454570648)) (node (node (lf 47832447049751) (lf 69826371108926) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 100066832859176) (lf 12819243183) (lf 12819243183)) (lf 5167980613) (lf 69825498701855)) (node (node (lf 6241361947) (lf 3162395) (lf 6241361947) (lf 6241361947)) (node (lf 279253966913945638) (lf 15302606938) (lf 279253966913945638) (lf 279253966913945638)) (lf 129206375243971) (lf 811043))) (node (node (node (lf 1597603) (lf 139104396091597) (lf 1597603) (lf 1597603)) (node (lf 3020202019) (lf 139269) (lf 3020202019) (lf 3020202019)) (lf 68723570860077) (lf 712787)) (node (node (lf 1695879) (lf 141303419314353) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 16912449543) (lf 129204361732267) (lf 129204361732267)) (lf 35738356260913) (lf 122610379350171)) (node (node (lf 1253401) (lf 141304358969569) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 117659958689846) (lf 62126769446957) (lf 62126769446957)) (lf 5839069255) (lf 123710025162959)) (node (node (lf 14832607389) (lf 3227943) (lf 14832607389) (lf 14832607389)) (node (lf 8120639543) (lf 17047519358) (lf 8120639543) (lf 8120639543)) (lf 7315529805) (lf 7449665575))) (node (node (node (lf 1122439) (lf 7584211023) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 14362001413) (lf 30239724199971) (lf 30239724199971)) (lf 139101174472861) (lf 50583038361620)) (node (node (lf 1812111379) (lf 2039929) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 14362001425) (lf 7315234859) (lf 7315234859)) (lf 106115557171377) (lf 6241869853)) (node (node (lf 6789122479188201341064) (lf 9482761497348356702400) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7084346957107568115856) (lf 131953878499386) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 43985364631620) (lf 1843297)) (node (node (lf 14966595743) (lf 3277117) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 5436465227) (lf 1117024664621449416))) (node (node (node (lf 237573) (lf 140203907735727) (lf 237573) (lf 237573)) (node (lf 26940786663433) (lf 17046683653) (lf 26940786663433) (lf 26940786663433)) (lf 34638576148527) (lf 999917878962077846)) (node (node (lf 172051) (lf 68726725247036) (lf 172051) (lf 172051)) (node (lf 15906349229) (lf 17046683665) (lf 15906349229) (lf 15906349229)) (lf 5033730115) (lf 139103322218701)) (node (node (lf 102815008792731) (lf 3178765) (lf 102815008792731) (lf 102815008792731)) (node (lf 3422855189) (lf 123158724870216) (lf 3422855189) (lf 3422855189)) (lf 7969930299079227113608) (lf 141302345490593)) (node (node (lf 87045020344130017658339344) (lf 3293511) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1531963) (lf 16040714443) (lf 495454789460115498)))) (node (node (node (node (lf 286739) (lf 132507057873125) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 3195245) (lf 2886000675) (lf 2886000675)) (lf 104466222637210) (lf 132505178595533)) (node (node (lf 253959) (lf 132507192107217) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 14630469639) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117023) (lf 52233044189259)) (node (node (lf 100615582834835) (lf 141304358756543) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 117659019165736) (lf 16040452267) (lf 16040452267)) (lf 125907840311491) (lf 69825364451407)) (node (node (lf 4093878293) (lf 3178785) (lf 4093878293) (lf 4093878293)) (node (lf 279253416822489110) (lf 138553095848026) (lf 279253416822489110) (lf 279253416822489110)) (lf 129207314800843) (lf 130307766132933))) (node (node (node (lf 172037) (lf 9298240007368016167116) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 10200743941) (lf 125905424130211) (lf 125905424130211)) (lf 8389140541) (lf 6107619411)) (node (node (lf 927837191354318982) (lf 8892402629997261095088) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 10200743953) (lf 102816082649251) (lf 102816082649251)) (lf 292768064666533936) (lf 999920078253801626)) (node (node (lf 18143619751945) (lf 141304358772929) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494649641645491191824) (lf 128655075131446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113812943986883) (lf 140202833862815)) (node (node (lf 2214846487) (lf 3244331) (lf 2214846487) (lf 2214846487)) (node (lf 31339772715033) (lf 139653681234026) (lf 31339772715033) (lf 31339772715033)) (lf 14027432139) (lf 7382548518))) (node (node (node (lf 1122313) (lf 8523735147) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 15033171973) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1135011022429847708) (lf 52232641470487)) (node (node (lf 3422740499) (lf 16712016089) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 15033171985) (lf 4094009381) (lf 4094009381)) (lf 141300197728433) (lf 8389402717)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 450611) (lf 109964048269376) (lf 450611) (lf 450611)) (lf 119310502125765) (lf 53332622934096)) (node (node (lf 12819095703) (lf 3277119) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 6375989323) (lf 1117024664621220008))) (node (node (node (lf 630813) (lf 1144046262788374702) (lf 630813) (lf 630813)) (node (lf 252224121671548936) (lf 1105937) (lf 252224121671548936) (lf 252224121671548936)) (lf 69823216705567) (lf 122060220711062)) (node (node (lf 237589) (lf 17249050813) (lf 237589) (lf 237589)) (node (lf 3288719399) (lf 102264782405656) (lf 3288719399) (lf 3288719399)) (lf 5570617411) (lf 1135030266232520860)) (node (node (lf 120409073885339) (lf 3293453) (lf 120409073885339) (lf 120409073885339)) (node (lf 270246767323545620) (lf 136352864600136) (lf 270246767323545620) (lf 270246767323545620)) (lf 8560262142083443753096) (lf 123709890896033)) (node (node (lf 123705863954585) (lf 3244363) (lf 123705863954585) (lf 123705863954585)) (lf 33539064487979) (lf 8781650092566125297862) (lf 130857723322570)))) (node (node (node (node (lf 1204357) (lf 139104127639781) (lf 1204357) (lf 1204357)) (node (lf 3615787041520735256611) (lf 3342703) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1548349) (lf 123709085556937)) (node (node (lf 647199) (lf 132507192074417) (lf 647199) (lf 647199)) (node (lf 58827026554915) (lf 1867783) (lf 58827026554915) (lf 58827026554915)) (lf 140200551866543) (lf 52232909905947)) (node (node (lf 118209782161559) (lf 140754602934462) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 128654135607336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026930679425286276) (lf 105784551419033653416149022)) (node (node (lf 10537361557) (lf 3293473) (lf 10537361557) (lf 10537361557)) (node (lf 104465954168982) (lf 131956428636256) (lf 104465954168982) (lf 104465954168982)) (lf 1053962173398221003) (lf 15906676933))) (node (node (node (lf 1220741) (lf 9298226494919463764140) (lf 1220741) (lf 1220741)) (node (lf 1026913085091496068) (lf 12214255621) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8389107741) (lf 6107586579)) (node (node (lf 401425) (lf 811091) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 12214255633) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421873) (lf 122060489179290)) (node (node (lf 252219172996677640) (lf 141303956250849) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 132503030849709) (lf 139650191573046) (lf 132503030849709) (lf 132503030849709)) (lf 927851487757353094) (lf 140202699612367)) (node (node (lf 4228112411) (lf 3211569) (lf 4228112411) (lf 4228112411)) (node (lf 4362543129) (lf 138555109113976) (lf 4362543129) (lf 4362543129)) (lf 14027432133) (lf 132506789388457))) (node (node (node (lf 79791760605864921497911300) (lf 69826438324271) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059360931) (lf 15704342533) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244527) (lf 51682885648406)) (node (node (lf 10134659219) (lf 141303956185273) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 15704342545) (lf 11611234469) (lf 11611234469)) (lf 7121298999747529801888) (lf 8389369933)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 15302393920) (lf 3959873587) (lf 3959873587)) (lf 114912455614601) (lf 53332488618016)) (node (node (lf 1318945) (lf 3178821) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 7449862223) (lf 59930565173323))) (node (node (node (lf 1417361) (lf 1144045712696787118) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 11274616839) (lf 128104447402149) (lf 128104447402149)) (lf 96114251527134608856891422) (lf 136903762043081)) (node (node (lf 85772108734596) (lf 16980484285) (lf 85772108734596) (lf 85772108734596)) (node (lf 4228243499) (lf 119856968712216) (lf 4228243499) (lf 4228243499)) (lf 3615931174303144902723) (lf 53332690034775)) (node (node (lf 120409073868947) (lf 3244303) (lf 120409073868947) (lf 120409073868947)) (node (lf 32988704571412) (lf 123159664394326) (lf 32988704571412) (lf 32988704571412)) (lf 12175256455500821782594) (lf 9445746397716005191888)) (node (node (lf 123708011454621) (lf 3211601) (lf 123708011454621) (lf 123708011454621)) (lf 32439015923739) (lf 53331750412361) (lf 130857655943338)))) (node (node (node (node (lf 1335431) (lf 139104127639725) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 57349) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311931) (lf 8265082710607389065360)) (node (node (lf 1433745) (lf 132507057856689) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 16107044871) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7084410014100092207262) (lf 423388948615217178)) (node (node (lf 118209782210711) (lf 141304359002353) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688745) (lf 139649252048936) (lf 62125695688745) (lf 62125695688745)) (lf 47833655337027) (lf 123710025195735)) (node (node (lf 12684894365) (lf 3227941) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 15705342058) (lf 1515577) (lf 1515577)) (lf 6241755211) (lf 1062977070777794724))) (node (node (node (lf 73735) (lf 69826572574827) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 12885426181) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472891) (lf 6241689621)) (node (node (lf 1450129) (lf 2072825) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 12885426193) (lf 1417261) (lf 1417261)) (lf 106115691389089) (lf 68725987057755)) (node (node (lf 119307280507017) (lf 9482770506747171700960) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751766697) (lf 119859250413626) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 8265145767599913156766)) (node (node (lf 6375858207) (lf 3227961) (lf 6375858207) (lf 6375858207)) (lf 8120639513) (lf 15906480325) (lf 136905372803273))) (node (node (node (lf 7379454313395251101828) (lf 140203907735787) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 819750800901554310) (lf 16643981317) (lf 819750800901554310) (lf 819750800901554310)) (lf 35738356211743) (lf 122610110881991)) (node (node (lf 1220629) (lf 8389492828) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 16643981329) (lf 12685025453) (lf 12685025453)) (lf 9445602264933327044768) (lf 139103322218715)) (node (node (lf 50031738707987) (lf 3178761) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 138551351017536) (lf 3959840787) (lf 3959840787)) (lf 128107668906181) (lf 141302345490649)) (node (node (lf 35736342732825) (lf 3342661) (lf 35736342732825) (lf 35736342732825)) (lf 864792845495894168) (lf 14966989007) (lf 495455339820105802))) (node (node (node (lf 1679493) (lf 62129856716849) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 12482723847) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405495) (lf 123709622395033)) (node (node (lf 30238650343447) (lf 69826438225983) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 131951596797976) (lf 7449600047) (lf 7449600047)) (lf 111063963566275) (lf 53332690001999)) (node (node (lf 1286173) (lf 3162391) (lf 1286173) (lf 1286173)) (node (lf 34638307680295) (lf 136353804124246) (lf 34638307680295) (lf 34638307680295)) (lf 113813212455107) (lf 9445746397715736690848)) (node (node (lf 8265006124671624773776) (lf 3342685) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 279256166205571098) (lf 62127843418185) (lf 62129722712109))))) (node (node (node (node (node (lf 155655) (lf 13429734148749316948012) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 3318163) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 101553901350691461298487312)) (node (node (lf 253969) (lf 62129655382064) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 13422878792) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372703) (lf 1117012018962432152)) (node (node (lf 84022336846697872777953286) (lf 69826371108926) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 102265856147496) (lf 16040468655) (lf 16040468655)) (lf 11953832472922519257092) (lf 52232909938767)) (node (node (lf 2214830101) (lf 3195163) (lf 2214830101) (lf 2214830101)) (node (lf 279253966913945622) (lf 128657491050586) (lf 279253966913945622) (lf 279253966913945622)) (lf 129207314784459) (lf 7181459523))) (node (node (node (lf 873787397950718084) (lf 139104396091565) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020234789) (lf 1187845) (lf 3020234789) (lf 3020234789)) (lf 68723570860061) (lf 745555)) (node (node (lf 1433759) (lf 132506789224625) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 16912539772) (lf 102815948431523) (lf 102815948431523)) (lf 35738356260897) (lf 121510733373595)) (node (node (lf 18143619768341) (lf 141304358969537) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446953) (lf 119858981978166) (lf 62126769446953) (lf 62126769446953)) (lf 5839052867) (lf 140202833862871)) (node (node (lf 8117414157133615939732) (lf 3309863) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558569) (lf 131957099724906) (lf 35737953558569) (lf 35737953558569)) (lf 6241755205) (lf 7382777926))) (node (node (node (lf 1237127) (lf 7584210991) (lf 1237127) (lf 1237127)) (node (lf 3154436131) (lf 14362386518) (lf 3154436131) (lf 3154436131)) (lf 864795044787617948) (lf 6174572564)) (node (node (lf 3422724115) (lf 17249018089) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 14362484822) (lf 3288703013) (lf 3288703013)) (lf 106115557171361) (lf 68725718605901)) (node (node (lf 7969714099905612644488) (lf 3162371) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855234388183685070992) (lf 136351925076026) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 40136872591368) (lf 53332690051153)) (node (node (lf 10671579287) (lf 3162431) (lf 10671579287) (lf 10671579287)) (lf 94300641436780481776779288) (lf 5436465223) (lf 1117024664621449384))) (node (node (node (lf 368645) (lf 140203773485263) (lf 368645) (lf 368645)) (node (lf 26940786647049) (lf 17046741118) (lf 26940786647049) (lf 26940786647049)) (lf 34638576148511) (lf 122060287959190)) (node (node (lf 1946361877) (lf 68726725247036) (lf 1946361877) (lf 1946361877)) (node (lf 8707709976289488486564) (lf 17046839422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570601027) (lf 139103322218653)) (node (node (lf 120407194837147) (lf 3195149) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094107669) (lf 15302459464) (lf 4094107669) (lf 4094107669)) (lf 8560226109437932765320) (lf 123709890961617)) (node (node (lf 87046200935750735069642768) (lf 3342663) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638710399027) (lf 14966972615) (lf 131407546245323)))) (node (node (node (node (lf 548883) (lf 139104396091627) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 3309933) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 123709085573321)) (node (node (lf 385031) (lf 132507192107185) (lf 385031) (lf 385031)) (node (lf 8560118009301034107016) (lf 14630838362) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309487) (lf 52233044189211)) (node (node (lf 118207768879251) (lf 140203773386943) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 119858042454056) (lf 12819226791) (lf 12819226791)) (lf 125907840344261) (lf 69825364451359)) (node (node (lf 6241361941) (lf 3211553) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091751) (lf 139652607492186) (lf 105015777091751) (lf 105015777091751)) (lf 129207314768067) (lf 15638241477))) (node (node (node (lf 303109) (lf 9298240007368016167084) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 10201636888) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311917) (lf 5839151171)) (node (node (lf 1187857) (lf 9445818464107209818288) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 10201735192) (lf 129204361715875) (lf 129204361715875)) (lf 292768064666533920) (lf 122060556427418)) (node (node (lf 252219172996694036) (lf 141304224686305) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 91882494649641645356941328) (lf 131953610063926) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 118210990497987) (lf 122610245099727)) (node (node (lf 4228128799) (lf 3260715) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136297) (lf 136355548954736) (lf 66524279136297) (lf 66524279136297)) (lf 13758980293) (lf 60479716769830))) (node (node (node (lf 40134926082057) (lf 7449960527) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 15033475168) (lf 96218610196643) (lf 96218610196643)) (lf 1135012671898615964) (lf 47834326425623)) (node (node (lf 5570224147) (lf 16712016057) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 15033573472) (lf 7315234853) (lf 7315234853)) (lf 141300197728417) (lf 6510321693)) (node (node (lf 7969822190145161560200) (lf 3227907) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 483379) (lf 117660629778496) (lf 483379) (lf 483379)) (lf 128106595147973) (lf 53332622934048)) (node (node (lf 14966579351) (lf 3309887) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 7449731147) (lf 1925227))) (node (node (node (lf 630829) (lf 1080995317913600174) (lf 630829) (lf 630829)) (node (lf 252227970163589128) (lf 1187975) (lf 252227970163589128) (lf 252227970163589128)) (lf 69823216672815) (lf 123709622509769)) (node (node (lf 86321931657363) (lf 141304224653533) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 105563317338136) (lf 4228259887) (lf 4228259887)) (lf 6644359235) (lf 1135028616763637916)) (node (node (lf 102815008776339) (lf 3326221) (lf 102815008776339) (lf 102815008776339)) (node (lf 32989107339300) (lf 138551887888456) (lf 32989107339300) (lf 32989107339300)) (lf 1663051) (lf 141302345474209)) (node (node (lf 123708011454623) (lf 3260747) (lf 123708011454623) (lf 123708011454623)) (lf 33539064487963) (lf 1712209) (lf 130857723322538)))) (node (node (node (node (lf 1335429) (lf 130307900350669) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 3252619) (lf 11208532131) (lf 11208532131)) (lf 4362575931) (lf 132505178579145)) (node (node (lf 647215) (lf 141303419363537) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 1867911) (lf 58827831894059) (lf 58827831894059)) (lf 140200551866527) (lf 423388948615282762)) (node (node (lf 100615985488019) (lf 1153061708313116862) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 131952670539816) (lf 1450033) (lf 1450033)) (lf 1026932878448541828) (lf 105785658228184424664121374)) (node (node (lf 12684861595) (lf 3326241) (lf 12684861595) (lf 12684861595)) (node (lf 101167352037526) (lf 136354475212896) (lf 101167352037526) (lf 101167352037526)) (lf 1679437) (lf 15906676901))) (node (node (node (lf 1351813) (lf 9298240007367613317292) (lf 1351813) (lf 1351813)) (node (lf 1026915284114751620) (lf 12214902838) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 95509714830349899919622172) (lf 6241804357)) (node (node (lf 663569) (lf 811059) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 12215001142) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421857) (lf 1810525)) (node (node (lf 101715631349911) (lf 141303956250817) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783081) (lf 105565599039546) (lf 106114751783081) (lf 106114751783081)) (lf 963880284776317062) (lf 140202699612319)) (node (node (lf 6375596059) (lf 3244337) (lf 6375596059) (lf 6375596059)) (node (lf 8120705081) (lf 139654620758136) (lf 8120705081) (lf 8120705081)) (lf 14832771277) (lf 136904835899593))) (node (node (node (lf 110512261243017) (lf 8523735119) (lf 110512261243017) (lf 110512261243017)) (node (lf 783718705347707014) (lf 15704563818) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356244511) (lf 47834259308566)) (node (node (lf 10403094675) (lf 1153058409375531192) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 15704662122) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545776) (lf 8389369885)) (node (node (lf 32437673615379) (lf 3293443) (lf 32437673615379) (lf 32437673615379)) (node (lf 3691405347) (lf 128655746220096) (lf 3691405347) (lf 3691405347)) (lf 128107668906183) (lf 123710025212121)) (node (node (lf 35736342749209) (lf 3195205) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184553) (lf 4058707078566841499718) (lf 59930565173291))) (node (node (node (lf 1679505) (lf 1974385) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 11275395112) (lf 128104984289447) (lf 128104984289447)) (lf 96114251527134608856825886) (lf 119311441666201)) (node (node (lf 1237015) (lf 16980353213) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 123155503644696) (lf 7449468971) (lf 7449468971)) (lf 13356277955) (lf 53332690034767)) (node (node (lf 837756402579759250) (lf 3260687) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 32989107224596) (lf 15302574166) (lf 32989107224596) (lf 32989107224596)) (lf 12175328513094859710530) (lf 8302034753247350751392)) (node (node (lf 123708011454617) (lf 3293521) (lf 123708011454617) (lf 123708011454617)) (lf 2287666513556575436826) (lf 62127843434569) (lf 1941613)))) (node (node (node (node (lf 1597575) (lf 139104396091621) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 1105925) (lf 1351717) (lf 1351717)) (lf 4094124077) (lf 8855378520966094717072)) (node (node (lf 1695889) (lf 141303419347121) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 16107233392) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9371810785588483047582) (lf 414381199000682522)) (node (node (lf 6715326495144419672198) (lf 141304359002337) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446959) (lf 102266795671606) (lf 62126769446959) (lf 62126769446959)) (lf 4899528771) (lf 123710025195727)) (node (node (lf 14832378013) (lf 3309861) (lf 14832378013) (lf 14832378013)) (node (lf 4362543159) (lf 16107995248) (lf 4362543159) (lf 4362543159)) (lf 7315497035) (lf 7449894983))) (node (node (node (lf 188423) (lf 62129856929871) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 12885991488) (lf 2751782947) (lf 2751782947)) (lf 139100906021037) (lf 6174687300)) (node (node (lf 1712273) (lf 2040037) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 12886089792) (lf 3288703019) (lf 3288703019)) (lf 141300197744825) (lf 53332555816989)) (node (node (lf 119309428007063) (lf 9482770506747171700928) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030833321) (lf 123157785346106) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453701) (lf 9371954918371161129118)) (node (node (lf 10805829787) (lf 3277113) (lf 10805829787) (lf 10805829787)) (lf 35737953443865) (lf 15906611405) (lf 136905372803241))) (node (node (node (lf 237585) (lf 132507192090831) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 16644087928) (lf 1384489) (lf 1384489)) (lf 69823350956087) (lf 122610110881943)) (node (node (lf 1677893651) (lf 8389492796) (lf 1677893651) (lf 1677893651)) (node (lf 15906250925) (lf 16644186232) (lf 15906250925) (lf 15906250925)) (lf 9445602263833815416992) (lf 123709890977949)) (node (node (lf 10404224882845128286226) (lf 3211529) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825623061) (lf 139650862661696) (lf 3825623061) (lf 3825623061)) (lf 128106595131529) (lf 123710025179297)) (node (node (lf 53328528777241) (lf 3162439) (lf 53328528777241) (lf 53328528777241)) (lf 1116998273120780440) (lf 16040730831) (lf 495455339820105770))) (node (node (node (lf 1417373) (lf 62129789829200) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 12483354682) (lf 101716705222793) (lf 101716705222793)) (lf 106115691405487) (lf 136904298930329)) (node (node (lf 47830836387863) (lf 8523726942) (lf 47830836387863) (lf 47830836387863)) (node (lf 4058562945784431853606) (lf 136349643374616) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1613893) (lf 69825498701911)) (node (node (lf 2214830107) (lf 3211543) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680279) (lf 138552827412566) (lf 34638307680279) (lf 34638307680279)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 8265006124671624741008) (lf 3162463) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 270248416591036442) (lf 62128917192781) (lf 68726792478797))))))
set_option maxRecDepth 524288 in
private def p2307654 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29842288cab88460fea64bc6010ea5315e623810101ee315a63fc62d0dea1a6a62bca3518ae28f41e68c8b18e730cc51c4c57805e00b462b4c47948a03dc6398c47073a31fc1d18a3498e729146398c478ce2311c5264c73948a03dc6398a3d192e32a651a8ca7869a30c261ec031005a30f2652c34d06e5328e3798c2898e7291407b8ca318e62932651c02d0056078c09a4ca18de6240a64fc4f70a6932760ba8412993720840424c99861a102a64bc3cd18fd325642b88fe98db1c0c4824003800632346368a5c99271fdc46f4c91904a22ca647c821116531be4128c6e991b22fc5284c8b88fa0e52644c493081931b61de8c6c990f21644804c85873a0e52641c26d190308ec1cd4c7f944e287c3338669072e0e540e885e718fb0c3c0564c7b8e061d4c63cc5cb11fd31de37988fe98eb19bc3334c73987e2924638c71d0ccd31be413808498db00b4015813498d70c342094c4d8e4e2452622c415081930d642687ae930b28644c24c2b920617544804987813205844b9812b9436261a001c1b301ee04ac0018c2b0202311451e8a3503aa30d45268c4d08a212245328c5d8dfe240a626ca3d146a00bc016802b189a0ddc20a84d909b60f2418b8c5c989b28d451e8c6b02a2313451c839509921032635c15118620d3c51c8c69887a1032633c6ff18cb210c47f4c3580ca2894000874503d226344a489851869318e2288902989b31345304c618ca6174c47f4c5f909223fa627c34309b931160958c45189d31761348a3098b700bc016837698a700c40168c54989f313c0f18a4d1856040451a80030256289c50f802f005a314c53284930932126c51c80ad18b6298420e837698b71cac48f89111072219c52a8c598f021ea2627cc2b01ee05440958101146a078c5268c4f18a6299262bc8bd14c210b41bb4c558c4a190a629cc2b006200b4481864d0c85314620e88e0989f313c5138a1f122a244c395872d015a0c441cd4c4f805e00b448f8a61189a28e4206841506ed31360178c2098971cbc624c58d0d6920ae4158084988f00c401688bd14c230f63668646985730ac2288003025603dc6228a3d187a28c46238a3507920e52623c12b06fe30c2622c02f005a129c1bb4c438e621aba615c003025606cc0328001143a30ac085897f129a261c61f816098831be44814c3f8c4e01a261ec02f005609b261dc7330cd930ae1a6838480d300c40168642800704ac0d980f700d230ac080800287e3105c1fc43eb87a20e5a1b6c58f0d69000e61d80650006000450e82f9049a268c4a6898702be0fc41f5836c987728d411d8c31117222dc4f18065144a000450e839b069e28e40af8493130e29944a68901187325cc42c8098986f110c0424c2b825606cc0328001143a30ac085897f129a261c61acc3302bd30ae0958381186130a628d866c934b210c48049558f7629422ebc7310cd915ee35e88e08957148c3d343f3942e2692034c12b005e00ac1388c2b020228d40ea81b302a203dc5138a1f00ca28940008a1d05da0fcc51c815f130e25344b9897f0132170c0348c2d1852078c5248a55149a12ac20982b1015a1c8c0e944ab944e287c248848f01590fce1768c2b02020fcc0d98065144a00c40168001143a12ac04c8973129a261c0b0862d0c8512ae03484a909560fe445b88b913c501a617681b300d2019c0328a25000a00046168161130a261c4c58949129a25544c689b312fe27bc0f4832d185221142bd85d698570fcc09581b300ca000450e8243021625f44bf8981129225344a8898712ea057c615816098670d3c618c02f005a0dca615ca25005e00ac50e8241013209c44d9898d186212a46154c3180ce019451281e9065a1bdc2fc86b90e9930ae018802d09560fe4613c8b90c85278e29486530baa1e9a4d7c97507eb285c4f143f383660bcc61383f507e6019c0328a250006000450e89af02c2090c6158a450c5a30b404c8973129a26ac14e8c2f8f0222ea616c62d0e0e14a43294c2b946a0bcc11d80f700ce28940018001143a1924085897f130225344a889ab12ea0a7404c85c3109e289c50f839b1202299424d8499015926be1798067144a000c50e8987131625344aa897312fe26bc04c829d048630a21b6c02f005a0db2614c001143a042c2948781109e1e9a613c06700ca000c000815f053630964c58c23942626ba610c34f08460dba60fc62711753076272859b0aea141c4f48a1913a930662f48c1898370acc3fa4c19862602b260bc923122130562c782b3004d304e151840e9823218c607c91d1221303608281031799302e0758af6981305942064c07892e1cec48d4c0582ea1aba601c48108193006080838697ff090c1c24bfd921e10325fdc6e101092fe62208bdc97ef1fbc3fa82e50b6602125fac30f04392fce03881e712ce286c4c74bf192e62fbe0388bed929a259a5f5c83b0f512fa64a480e517cf251c0094be58b1e1fca5f1c0ed17c3004c0388947143225925efc971143227ca5eec81d103602125edc58d17b31cd43554bd788d224025eac42d11bd2f4e2968bd18b1213f25e7c4090d5d2f36124824b1797004c04c894b143625ca5e4c97301312f1e06e80da978b13e43f64bc3879e05325e0c1150cd1175e29486fd0bf2175a5dfc3a5076e2c825dec177002a02125ddc03501ae06540bb809b0109) (ReplayFast.packedGroup 6 0x36ae20e8aba9b5302ec05c811507a6053267ec0bd0176248467e4da7907636963c087a69b470d341b74d698a3635a26cfc4511b3e22026d0c13101ee19a26cfc8391225129e253874e9b3b13fc2b24d9b9b2e22ba6ccc7ed1b2f20e447f4d9590e61fb24d7c52b135e02626c9c21f1b2303ac1b94d8f84861ea26c6c6010e99362e1a688ba8eaf349c3ab4d8999fe2aba6bdc115079605326adc0bb01720e741de8aaf129304540a647578eae01dc03986f10e3a1bba3abc09f013625243ab874092a3103455d494980ee01cc4a486f10e421bba4a4c09b013e1d5c39e86a50d461a2c5638acf1af61bcc35b80bd0172027403a894d117a230447588f311ee35d434186850fda1fcc0928bfd15760ad41a780250406086410d8d5b0f8e0a141e78ab70c4a29ac51380af0caa194c31f8d650186041427180ed0026251c4a7894912a226344c481611b12128c0f2874e9b132adc55f84531b0f105c1fd4d858c4a34226adc0bf0172027c53780771456356a3abcac70c4a1bcc35b80bf01721d5c329863f0a3613fc6c1c5650a4a2b0a6bdcac71af61adc68280bb0172051c6c0c0dd1ac935fe193826e9afb078c3a74d7b8de603dc5638d798c4a19526bbc1010ca935d605f80bd10ba203c4574d73864e22026b8c839115935be35b877a9adb189431f4d6b8dea1d326b4c8390f4d359e41e88fe9acb1894320496580e215d44f489649ac7189445d4d61909a23fa6afc5930d69357622c8c409ab7145c29d85669ab321343d34d57907a355637f88fe9aa70d541c34d518c0221fa6a7c5250f55353642687a89a9718bc5f34d4988a60e1a6a3c35d1175351612187aa9a8718a43158be09a83149432b4d3f84860e2269ec355117534ee2a081309a730774073812e9297286c4a54bf197e2026269bc1010cad34d616682c7096534ce1a683869a631f943ef859f0ae934be4268cc09a5b076c22e84b09a0302f405d83b7074a340455f4d2b81ce0dc262ac0eb18a934a620b84ae929b2534693c8c115a534961db834f082e0dba691c88911f1347e2058aba9a3725940384d158de61dea683c0bd01760e741d284d508fa2ada4a6c94d159e341c56b8ae30d9a2b4c68a8ac319f62afc68d8ae715ae02fc05e809f013a01dc03a88dd11c21fdc3fc841508462b6c55d87b3115a20e448088ff08a21bcc37c840b15960adc35580250b25346e56b8ae3129a2b3c3668d1f1a36348620a88e09a3f120c55d8d1d8846238268dc0bd0176136c4958cf515b5345656788bf144e02f405d80af0a7a1a2446e88e119f61fe43ff8801082a10d42118abf15b601c455d8965129225c468a8ae71256346624184da9a2b213453580bd017602bc48088ff08a206f438184d501320f2c2378ab69a272b3c685c6cd11b925366838ae31a161d744648adf129a2b1c337867315862abc1de80eb15ae344c3fc880115b624ec55f842d19f60dc436b88b91a2a190a4a6cd0b11921d74683894d158619f4557862515be2b8c56b83bd01d6230c32086431a26236c27f87f70ff20ddc56d821f1a2f1ecc3ce494d9a16232456f86490eba1d146838ad715c6289c057809f013a026c03b807500e614f434381251a261fe44008adb125224ec5738abf089e10b41db8cfb0d861b5c56586af0d56164c01180250ffe01c40bb82b712ce102c4a68451131e240c257871303cd34565358a27015e1414280863d00e20ddc1b8896504120d4c5f34d1395ae027c04e807700ea237446f86c3082a10b42118acb157e2aec355892d1276164c5738adb004a20f415b89011a2311442054be792922f9a687c451082a136a685cd07017e02ec3bd86f315ae2b8c05e807700ea342c3618acb0e422b9c47f8839107a2b6c45788b10f1620d2685c6f31a162b1c38e867315962abc686c62719fd342e3128d03155e19f45618d098a4a194a683cae300ee01cc35b86f10eae1da467c8ac30cde19f45638d05955e340e3128cfe9a0333f455b4cff81d6190267cccf911b933f624484dc99f32b5c05f80bd0fee1fe456d8cf9116533ee21688e099f32b5c05f80bd013e02744668adf15a61e2c3da88af15661e0441c8875077624543d487a70486149455b8ac70912124c3398abf15762abc20e834f19ef03ac1b84cf58ff223724f4ca1913d1112e27c85af0a2d1126225807f0891323e30c8c8e986f111461b4cf387920e4a678c1f50dce1de2677c911122a123460c4ced8b7e0214373883499d716ec2884ce9972219c45bb4ce78b76145a672c0bb017e2b1c56786710ef9338e1dc8ce1809e04d22a8c6670aa219b266fc1c1039a136a5fdc6e317f5337629984fc99b717942ec88b09233122c432891899b3218c30888b099af122448a4cd587aa334e0fb814c99a319f43be4ccf94c223045284ccd8686135a653c3a5194d332e4598307115133261288396998f1c94298866a998b1bd43a74cc388d23172660c45f120132fe6468a5c997b08ec1cb4cbb98a6291265cc85d182d32de37f8cb588be240a659c09908e632c64bb8a13139932be11d87ac995b17bc3bd49c39436270a63cc78100d314943d34003800629741de802f005a0dcc45c806898af172463c49ff943227fa623c33709a925ee504895b8132256c4bd487d90fa1d4a001c0f70006311c0808a3518ae0e741da8a3d191628e445e834f072a)) (q (ReplayFast.packedGroup 6 0x142303c0b70c0d181605b860480ab00ac02a4e6985aa39a2712c0bf1c4936a633c8da8993f012c64f4ceb807233aa673c03919cd188e05f86228a77012c29d4537809614da29cc04b0a7114d602585348a2b00e428a405d808a017230ec0bf0c39188605f86208c3f02fc30f40f1806a03c2079c03501e50d1e05e8346868b02f41a2434b817a0d2a0fcc0bb03f107fe05d81fe80b3011402c42018176080202dc04500b507ee05d81fa9833012c60c411f808e047a090c0470241096e024825a8247011c09145118072144207ac03501e90d2605e8348847300dc11c41fd817607f212cc04904b10976024825c84af012412b45178072145a289c0390a25146601c8518846f00dc11b4235806e08d2119c0370465393605d8e4c81af00d406b4e118b5e3842225c03908953b4e3388662928f1e0c3c280130452251c50c89989da3078c1da84ae9d9f06943788ecd8106113a765c05702993b262c686aa9d8f1dec3ba81f70d0d3b162c687ec9d8707c426f4ec18bd617744584ebf9156177c4594ebd80ae15aa75dc58d0bd93ae61d18c009d6f19bc3314eb580ae053a759c231051d3ac64f485749d331fa43594973832613624b3ce9d10a602644b98a1b12ce3a6440087ff00e13abe28584fc9d5b072c2064eab8c321dea754c81110260212753c2ab081525c64b880989d4b0b6415b4ea38a4a3912750c72d12293a7e167836e9d3b1b4c74dc43511c13a6646f88dd086a10cc36880709d2f0bf417d83849d2b11c4749c70512053a46073843506e13a3e0c7837092db01c4503896c9d1b1c2431686529d17068c3bb4e898ff2237a743c6890ccd1dce3b988b29d0b22ac2dc88b09d07071426e4e8181ee0e2273fc6d111b939f60fa84da9297252c0094e7b8d6e1aaa73cc7ad01ee146c3354e778d7a33d25f6c32900e22fb44da49d9942e276273ac2ef05da0e12739c2b1081539c610f8e589cdf20e44404e6d882a102a4ebca1b13ad39ae3e1868111ad035e06b819501e539a610c82369ccf015c0a24e65887a24f2731c21b0815398635e88dc9cbf20e448d4e5d8612104a72dc2490f0a1ea272cc7f70f3932c64228847013232c423b4e578f8619d446b4e558df235825efcbdf0131394e159840a9ca314bc3344e4f8e62246a726c1bf032607ea722ce450f4d392e20a88de9c931f0c46b4e47901a203c4614e45916a195a721c93b0c3622c264dc4130816065c5fb482f9046326a416c82d010620ba4efca1913bd39061aa846907f538fe5eb89011c7b11645904e3b8a4a196271cc6d311c206243a74e3788e238d638989029c670c3415b4e318dca1b9c0424e2f8b8e194a25cc4c909720e4a223c0810106111a716c60110761fe443f4e2b890e38a608883949c4f2d0c20e8b569c4b16e430e4e2386aa388622983849c3f14fc3a64c7d809231f270ec865092a244a70dc33910ca22c270cc49b1229385e1a7834d163d385624d873b1229384e55180ac92e328644b84e1189f2164a707c6f50ca5383648d891109062512705c099020e25dc50989829c130edc2584e0788a2246a702c34f06dd380e249839a9c03108c4724dff8fee23726fbc23b0f5536d619388869b071adc6284d75817e02e428d8d82982b22fc569494d929a2b7c45e8c1499cb0c9c2584c1595c6253456f87570d6e37dc3a28ce5127236d24a6cac71a4e2b8c6ba894d15ce2b8c60a8adb017e02f405d86b711ba23843fb8415115e20e4480845109b636d26fec781109a363a6bac6b71b6a305456d807300ee24ec3784cf9869a0e941c3494d982a2b6c3ab8cf9123a35d448888391b621e9c28d894d0cc537ee28d8df981ee19b267ccae31bee305456d8757017e02ec35b89290efa2444337885d19f22b0a6fbc07300ee1bc26fac02301b2357a6e8cd0f120130566938c149b1303ac3234d5b8792137a60acc1500e601dc57186f10ed219cc55786b71ab62adc1d880bd01760d340758d1d06e22aec20a842d157e136c2288483134a2b9a6adc0bd0176347455d88e119f6105455f847d09b530566e887570d6e349c6c48667022a2abc331851b023603dc5718a2b14de356c67a8d1d15ae2aec6fa82b3182a009c35a852f08122b0c0758cff026222d40278cfb0f562acc55f823b19e537d65718cff116a23743d387f71be720e43f74d89956e37cc07b8d2715c61d5c35b86631bea2b9c6fb8d891072246c2288d329bef1d5c05f80bb00e601dc1d586f1157e24b43be4d898a362adc3d387ad116a08ec1218ad31566362405e80b91bee0f546da4df7851a1e441424df58a362adc05e80bb108623843d6890117ae1054121845108be2aec5598def157e0f5426a4df38eae199a6f8c451120137be04d8a6f023e37b606c840c9bd722dc3d34de988a212c26f3c0eb025d379628d86629bc7051c5574de190861e9a6efc8391201377622f89a492a3114422c89509bb718b46844dd98a36194a6ebc5250c0215126eac6f911fd374e22c89009ba301cc03b8d270ddd373e3d988b29b9b0e0c3d64dcb8f5622dc1c24dc9870e30341c24d01873a34024bac9750131371e07b81449b8b1ed45594dc39242335a6e0c02302ea357a6dfc0f7070d36f607b86589b771adc4704db99a4232226dbc0f70ca936d667d8abe9b67086c15b4db190ba1e0456b4daf8f662b4a6d6c8b70f51) (ReplayFast.packedGroup 6 0xfec1fc80e5130d3f7e07286429b532adc5578da9158d3f763008b669fb7210c5ac4c2582c2309414e4fd9973e20f45ce4fd787b20f345754fd59a9a0a727e9c88110fe0c747884fd185521fba7e7c4171f9b076c2574fcb869e10847e4c0ed06e13f1e0e284da9f8b007c00d80489f87013c137412d825a09ba7e0c23b04d53efe027854a9f7b210c5d8498785ee261a7ddc5e31c213ee617082328fb31f647dbcfaf17313ed641c8c769f671e0c7d8c78517953ebe4608b909e93189c31f869b0d2e240c47f815b0b36173c7a44fad90862e527d5c4ff0c851f663ec8fa997723e9e4608ba48fb31f6437c8f2c9f4b23045c24fa38d9e1b2c5f74fa187763da61a78f688fb31f64796cb851e5723045c647d992061164235846d1e7e23fc1a786270d723e6479588bb0d2e18fc320874f001602443ec859b01da3cb27cfc8bf17453e764218bd69f37088c1138d429f331ae46864f978c5218ac5f34f958d963dd27c9cb1b1f2323045894f8f822a05227c6c635129d3e2e22c89029f13090c78f4f878b9e2fc27c2c5e71dae1cfa7c1c1150ccd3e063c38f7f8c6622ea7bec1e50ea93dee120823f17953de62f7874c9eef25c44ea4f758bf61d327b9c1d509b53dc640f88a89edf0c9c2564f6d87963dae08a83949ed3107c7b3c22706dd3d9619388849ec72e9c3008b689ec327a468d4f5f8c8203ac7954f5d8d7219027adc327076612b27acc469070d3d5e6178b149eab35dc5974f538c5a22ea7a8c78117393d3e18e88849e9b21345ce4f4b88da3d262358bf09e8f03dc1ca4f4582ba2f827a1c97f020d3d0630085489e7f02dc05987529e7b2e445bb86f517092b2e565801f003600745034f3b8a0e004c4ee4f3789de190431f80e50a7e168479b4f39869e22ea794cf2902bd05fe0d680cb02fe057a79bc50713aa3cd63c28be69e6726044ba4f3183ca3cbe4ac89929e5b07942bb89db13253cae31386b90e9a1d3c62b896b132607940bf869a9e5304ac5e44f278c4e195263dc74f18f61b2c5f84f25876e0eec5844f2387760e945824f219e423c8c5c1870916e93c8e37c86ff16e53c865cd8b810dea2e3a78fc35507093c765cb86bd17153c6e39c873b003d3c662ee85e70ad53c5e229841d09593c561598c9a9e2729745cb8aa115ba2ebc57f874f0e9a077c0ec8f118bfe17e45f84f0f96862d5c22983fa9e1b3c3458283c515d53c361d883af15d13c2e0e581789e130f1402782709e0f0c34188821c9e0b2cc45a38ef1176d3c0e75487ec9e0302ac2f187f5151e0ad277fc04b008e19a277ec5e70a7535363c08d4c9de738f47794efb88b211a45904e3d92063bc471e4ef9975a2ecc77bc83b0fb93bd60e581769de72cdc65a8b1e9dc33b845cf4ef188d2240a777c0a70e813bb605280a10e813bae448889b0fd93ba60e781209dcf073c0914ee590762e4a771c0b900b93b863fc8b9c9dbf2bd40808b2694ff3b6c53f4edd82360e5276dc42311bd39a61a382df05a61fba634ca070d7a29ba555c08102ed2a9e45d87ab0c9f193c1c44aa38fda2a3c41b4a9f966229b410d8392951708645454a9b96560f4c57c4a979a3606b44b84a7f94fe2372549c58f09f92a3e3f682d90fe92a2e16a823295070d5422983a717fd29fe59f86bd1679009e52d802694f7291c5414a77947e29fa539ca3714f5298e5318a7694df293c5394a6d94be29ba525ca6714d9287e52b8a1e9437290c50d4a19945e286250bca53142d284e5198a12941b28ec5064a079496281a543c47d18d102b651580ac940b28ac50249f7945227da022c033008900ee510803a93a700a44e94a23806e39a202ec03300b90166019805880b700cc02d40538162014a028c0b100a10156058805480a700f40294051807a014202ac03d00a902b651180ac803f007c056401d803a02b200dc01b0159009e54f802695072a2c0134a7f9506009a53dca7b004d29de553802694e72a4c0134a6f9546009a536caab004d287e54d802694372a1c0134a1994e6009a50bca97004d284e53b8026941b29fc0134a07951e009a502ca6f004d27de53680268147028c01340a18142009a025c04b004d01260248026808b0114013403b8076009a4e9ca1f004d02960528026808f011c013407193a601c2009c9d3002527464e989d0932f274c4cb496393a6258a04cca070131255e503895693df281c4fb49e5940e27924caca07132927ae5038a0492d7284c4b54959942625624a9ca1312a5276e50989ee938f284c4ed49b9942626e24a7ca17129d26f650b89bc933b285c4ce4981942e26024b0ca1712c126ae50d8a0c9353286c4f549a1943626aa4cdca1b133525f650c89c692f328644d44977943226824b7ca1912f902664bc809892d725dc04c407192de01c24b4c96900e125664b5807080272564009495792ae004a4a9c9530025253e4a780129963210c6584c0d807e30325e6c041179933be0258cee928f00bc4a34d39876a34e276cc83b18f130d63c08c349cd70f6c7354ed7879638aa76ac92b123133c64998cf0821300fc084432d816a0cb2195c0b506550cbe05a832e83cb02cc0f241e9816607a20f3c0b303cd0ca605a8328845300bc114410b807e042a083c03f020d0936020824c8a57010c29545078062141a60ec0311839180e05b860280a700ac02940518056))) (q (q (ReplayFast.packedGroup 6 0xeec7e54ff188a23dac1ce83cb1fe1019e37f909700ce01bc84e8b7d1512427e1dd904ea13b1bcc7d08aa115fe0454333867708b211ac381870512e226340f287551ed20eec5da8b6d0c022ebc4988b5aa12f116423586ff0e061c1484b8b7f148a2a245a7893112e242745bd50998cce045457f5097a12e00c40168646a12f116423587030e0a42641ce8ff1079629c484b8971213b3c4484dc98d1ef93fc647e84590e061c143798ff0a13323f484c804300821eb284cc45908d61144381870512e226340f287551e223dac84bcb0115de24c457e5095884a237c16283f89e9f212c7a7509388da11ac5e450918e9e1d340f285a51e5d3d661aa8f58a11f16b430e508d883a078c25750878a0a152a096c6cd179225c48168bef1366003400888030b4a16a419687550c8e3dec09650399fca25c4830898d0b4a3df2134d03904d2421c8474a7f94fe4232847d089170542365c1908b88460d3c68e907787f61a3c4814a7f88463814111834f06e23da45c1846b08da2b345268a9107ca29fc68e85ab0d922fbc4b68bc91362283c386907720b23e0462f8806a1131b0c68e5087a06609a2842c6bd1a39420e2bb89f100e229a40095081917e2a5283fc8bf170906ce0d980cb02c141f6177826ea0f706f437e8bc8a0f306d48295077818a03241ff88bb05ea417a83ac12b02c141ce00e8a12a0e30074536506f994e28d27bac6d11ee941b64b78106a0d7196432980cf020d41a67b58b0ca0cf030c3188654a0c32fbc8308bc8a0cb21345d450638bea1d4a830c7031fca315c3688f310ea5417e3eb829ca0bb00b401580030261416e2a58ac0a09f1164235846d209d41667028f6920af088c5f050558c62032c32a504f9ed22fbc5e48703209d414e1a78f6906e22564062905193160582827c98f1792315c0f28752a07309a481c904da0662e6a825c8bf174940e6134903920664112824c96d13620a72823c9711a3a1b5436b8f691a3541161a7842311be0fe448087f70fa60a4441c87ef17251f6e3ed829ca08703b41ba50418cf23e0a81cc269207240cc81e503f8f7a235a81ec8bf172131863888c608ba7174c329503b8e22325280cc8bf16a93f5e45f8af89b533f5c6d488bf16ee40645955039a07240cc588503988d611b43459033152229345668b97206f0eec1a784231a3a237c7d08e051f960dc42d5822301ca18e468d8969129e22ec4c289790f0e058481ac29d07fd40ce3668d1c9fcb1c0c7f2502b92e240ac5e4503181d204d2817c0e3129540b64b88bc91f4640b48108640a05b03a4070902b9a36140c4a5502993522f22813c703192909a61348fb6a00b21345c947d99aca17ee2d3864284d31f642fd8b1b177209a48028b00a04b3e8c811ccff204318a4315894aa03f25c45e48975129e346c7d18502a00b03ac1dc8a6115c22a941a7868b1f963da41b98223200936de10d82b484d32c6c13483bb176a0e8459983b316ba0e74571901b16fe317431286ff08a236dc1ca42698d162c6c134901d9f3e2ed280dc3d90cf2406676b81150cce0e541cb872f090a007412b426995c22a941348b5d08b2405e61c8d2484d304945308ae1154a128c7fb8e0514c22b847b484a3154a04947fb901308d611b47e58c7b0e062f247d189711a3625747fa846916660f2c228834f082a405c45d84d704220c5c134863f0a0a014a7fbcf691f96088c61c8ff708da11ac47e8c7aa02f18945bf88b509463da47e5812514c22b84552834f20261144236846908d60fa463d8b330e060f2c08a8ff5073208ec10a45fb8bf61f6280ac23f00a609b2803c4ff0c7d17ee2fd8fa69da3105c7684fe78c4a2e027c8cb5f08a62cd22fdc5fb1f213f8637f8d788bf717ec1ce88bd07420eec1d983b916b63f9c5988aff12062b7c37986ff1fc22df42428487022a19b460c8901072e095c426801d04362ea42c687f49fcf2bfc59884511fc20e5407b81151af22df27f0c6ff1ed62df22fdc34f0d163f842518f91200e30c47e58f6906e6039407590031ff6404c236846b18f61c0c7fa8971179200444ae898d1366346c7d181e50eaa17ec2ff8053065a3dec1344c7b9fce079463d5013869e0dcc07580e51ed23f2c618890112061c1438190091fea25c45e4895d131a26cc68d812b1f4607940b08755080217ec2ff820d00a60cb4134501192c2014a807c0b1016a09c2806c843175d402e0a886aea0130bc417d826aa00f1a2c0178223044e3f2c8018ffb200b3fdc61c88fd08da11ac64a8ff49ff7230454a4c3992061c0c38289011f96088c017834f1ff6089c0178fa31871400e4608ad09ff73fbc7fd8629200318fc7ffc4e911753fee4a9894f131625d40b08ffa9ffb23045d04ffb85ee10027fcc8f90d5e3fa620a8fe89fef3f2c47f89010e0a1c0c2358ff592e225d45e48d1b1f46140c7f9cfef129d3f867f08fe29fe33da47e58a3d15022af41a789011c7e11ac4b889751792263468d8fa30a063fbc4a7822306e603ac57781e5022a1d5433385fb0cee2d327f7c62b01ca1902281c6290a0618fa7f4c15107f53f8634584591202105c7f487030e0a0d3c4608a9515a23f827f6c34f06e203945508add1e670e1c74b8f3302113fae5568a7107f6261c1fc4fe9920611647f14fe7931a263c4b88fa31fcb315c3a64fe391822d527f0cfcb06e2) (ReplayFast.packedGroup 6 0x8fc3d450e189f216bc289504d80ce413487050e98c4e1a5a873c96112d1439622a84571795438603390e11749438e3a681b10ea9438603390df91822ee286ec5ff0b5221fa86dc6270c7d43663c3894ea1af147486350d583c2063c3a750d392de2f9c28e906aa1a3030c08450cf884642e61a790bca0bf084c82f4067a17240f4033507992da26c4211834f20f143363c18f7a9bb318946ec50cb937643261948884a17340cc85c50bd877233da83ccc2120f242f2863c62f0ca5431619188051101430e016802f06e94306401887ea17f02d44424f11816e3c4285ec3ff04460a7285dc14b029a066c0fe50b980ce3e7e45e8f9ea16f03dc6bc50b58c4a194a859cf9d166542c66328bb0a15f278429550ad9f96261a854c6011109429e3f688ef0d55405e1dc8d2b1ed22fba7adc4171eb529fe80b86aa80cf019c53f90a1a0662e5a822c94b212529fe03390a1152229345668b11077629fc345904508da11ac81b50a1a066019a84fc6cf01da359284ec97905393cbe3a7874d035a07942ff8f2ea13718046c6818b0ea5413e2fe87fb10fd40b62bb86a0a02f072c3594ff183ca25ac4c94fed8ea6168c3a74f5f81ee04c27a0c25507253c164218b8898f7010c01e8f41150930ce1a78c7a80cf019c7db4987869e0dc41fd83f901ca06dc4c34c23a1263fb42d18bee84d311ac236902b12d6280c38a8625011f1e1445d406784d2019c047890308da11ac22c8c23156229d458786270d723d7a611cc231f323c145c54c239206427435c86cf0d9629245468ac9213e2e2a047c6f90e0a1c0c5248a8d15922c3c5c68b8b011e3e8484b8ff108d61164849896b16a23e8c4c9893103ca2e24788875480cf09a40338c23120611646198b1b161224c47fbcc65162d30ce619890308b223fc84d8f05920611ac2368f3f192a40b263dc4211d1d30ce47f890308b21b3c84d890308b211ac23688ff07763e846198f3f18f62a94540893110862a72611c6b7069e1bcc382870318462ac45188a7516321abc0a88f0515d20ef40758371083e3e8c8498ff69e0b29d45188ab10e061c147828ff7920210041fd82c305ee3e8c5e44f0588d242845824c239e0a308a7f6c8fd212621fc7eac5ab17dd3c161dc874901d63c1405881349e0b0ee438187050d16023c5da8a5d15423f544808ed116b624c45d7884b1e0a2f227eac08f154229741dc870321263c167b48fa298471a2c6118f0515ba2ad47bec3bb1e2711a47c44f058dfe1c0c3828f05176a29745508b3108d20e845eb8fed082e107c5ad8fa312622f244258bae9e0b1c0c1a783bb1f4230cc7d1901708d229e48494c238e8e1bfc37986b71e0a308c0588aad158a0454333866d0cee146c2a48ac09e0b2bfc5be81151faa1aaa61cc4fb0bc214d2611c6cb0d9e1bfc38187050de61a2c1a783bb1f4230cc7d18d1b130a308c7f88043000e29c45448161022a0fec33384170cee3fda611c45108b2424c5408a711eda2a22033c26907ca019c61c8ef11e0a2c1455a8f13184530e61a787050e061bfc61c8ab1146229d458c8b051e4611a45eb8fef1e663c7c74b80eb19fe2f241b98205204130e661c8f7ca01b0a742004c398d163fac0478bb5166211a461c8bd6811f1c0c382902d08d6023a7becfeb0dfe1c0c382868b1efa2ed4598846907422f5c7f6841720193df61a790971efa405e7f8803f00820e3453c4ff1877630cc80b8ff09efb0eec61987030e0a11a423584591df62ccc53c893112e2413c597898d0bfe3df2033c34f04d2019c853890308da11ac22c8f1316362ac45188a7516322c241de80eb12622c5c7e583710e9a107c7884f138772240c22c846b08da42a45da8b5b12623da40928f12a157088c1b950a99fd63f9481650a7869e429c58d8ab1146229d458c83bd01d6191c7e58371082e107c5848931162e2694381870508d623f484989711e222fbc4d985a90652220a695c34f084234aa853c68b1fd6429c480808f176a30e6768900c811f03ac1dc87030e0a0d3c816808f18720dca853c46b0e061c148168bb50e0a1c0c2358ffd205b03ac1dc834f1f4230cc1b98223205a00fc01e813080cf09a40338b1b1632429c48188ff08b22c244988843162d429e5748a7514622ac41a786f30e0a1c0c37f8b0d022a199c33686770a362c2c8508901214e2c5c4988b091e4a105c7f78d251f960fe410382c105ee40aa853c601109625c4852c95d214701442a450a18dfe2c3437981150cda146c228845911fa2c241e58caf0731019e1348067213b3cfc47f890308b2308c84dcbb5201b2d6c498900ca0270a443f74c2392061164235846d07763e8484b8c3318f61d3c3a68aa515020794498898f153a17fc5f7406784d2019c4808feb1845019e0338feb816e02cc3aa4c238dfe1bcc1a78c230842425c1fd8aff16fa054408a86b51fab199c33684fb0bc219dc29a4c238e061c14345834f18462bfc5168a711fde3fc420b8fea98471c0c382834f2026105c1d984ad07f20fec18d83210d163fbc0b0898b184625ac00480411fa9404e37f868b20262df45228a891fe1404e38187050de61a2c08a86670cda19dc28d8ff7176a2a845ad8b6d12622ebc425860112e2426a7fbc3bb18663fc401e8aa515022a144988f4115393fc61dd8ff72025019e03386ff212e2bfc7f88b7ca12f)) (q (ReplayFast.packedGroup 6 0x29c48a3515d8e2242f45795019a28a406481a4da99fae36a483f515b81ca253a80cc4692132420464684510de60f9468e91470d6e1b0c388915b08b240628adc9390ef207bc0fa88bf16562e145bb83cd0d5e3b740bb51538846347446f86d50dae3da44b68a0f100e0d3c3e95151a17a2ab28a2c903206a426464690812291426645f8ad0a06b22fc5cf4f4984d241347a49153206a29745508add213245141dc8aff0ce62df4389871122a9451681a9151228945663889146a2a32b745508a5d08460d3c8a3871122a1455e85e8afea13342648a9903507422cc41dc8aff0de63e0c5be87130e222b745508a5d22ab108c68e88df2202200c36b8bef2241426684c91548d1f108c1a78d1d0d1e0fea8aad153206a451656e8aa114ba411e211834f07f620ac61581b7208d42668a9903521320ee457f8d1d220211a45988add1542297437991450e223e0c5be5099a2a640d47b4846916622b745508a5d0de6108c1a78d1d11be30cc4018f4b0e222df485e9098a06b108c1a783bb1a3a237c880836f1056200c3fc8223134a30cc1a78423218623f485f8d1b20f225e43479034a2a7108c1a78baf153a296456c83bb1f42347446f8c330b5625b4507880722a61f4e1fc87d31201454e68e842311be16ac1dd8c3308da11ac7a5870d206d454685e8b7d0ce62bfa7a4c26918ca3d228a7c1f71f1d3d265d7890315b2296454e846b08da3e8484b90370d863d228a6c6b71a39452e2778be6a29323fc42491479a3a44048a2c6d70daa3d2a7c7c3cb1f1d450e18f84aca2830ed467b42699f3e09a289fc5d90c3d44f63c188baa277153c27b851292f725ec38a51258ef21dfc2ee861ea24722d43d351178f12253a806c627185d3c4e4c781e8984711644d2426984d23e4a2fdc9f30c0509a682685fb184617ec771900d209a44a41348bb516de42c41dd91251602445c5bf87d91e262cca134d04d18ca09a47fe51219792424c88642699dc609a44608a9515a220ac5b3912112022f5c2368fa107760d3c61887451f9644bc891804f15f22ddc3ec8b2aa2430eec54a8ad110563e841a78c310e8a175489d870f224144ee1dd8ad11f420d3c6188fcb170a0f94379874516ee2a54678912f0ce606c457c913981d6338a85fc0b7217d449e05d80bf129a1dea890cfcb225d20ae235910c905320a4415426991822b441dd8fa10e8a210c480834f18622a5413450cd83ee0f2c26c5011835a07a27fdc5050a891d5e7fd80bb017e1d5c3bf47d983ee19cc6bd45fba09a17ec88f87d9176244845ae47d9a022449a2fdd00d0bf644a43ec90239ffa2ed23ecd04d204641343ec88c107760d3c61886f307ca2ddc3378cf1170a1c34387862711762b4454a86630cce146c07b9139219933c667886dd22321abc0f7817701b231c2866c843219a1eb289cc627069e03940ae80d29ff702ec05f877c8fb314f43a287d8938f010c01f86568fb30eec1a7862511763f2c38489c720063fec1dd8fa1069e30c413487d9226f20f448047d98e121c4438983bb1f420d3c61882691202212c3ec513592ba014a4e3c62501d6340c32184e90b4e141c36c89c713f544ce2d08f4aa253446c5d845fba01a413463285faa2331b7438e8778a22b180c03889f8a0870d3c210904297d32fa468d45fb975e2ec44818a5b15b611442348b2f0bf62bf40fb867d079613642218c371c6218543bf45fb91fe0eec6958f6915b2296454e834f10ae424c7a580eb06e6088c81085fb0c8140368269115201a308e88f9127225244647b48c23134944c67c18b20a25f25ac5e48a030e2a189c5f7912d8a0a1b0431f4c238de6116477d8aef18462d3c895c6731f054466894911f069e3da46188d2b134a116455e8a81169a013c8919118a253447c1a78baf153a296456c8b5908b2105c7b48d2506e20fec1fc8c2b1202088c0db80c503020bdc04c896b1792252c4d8898b053a3e040b0512798ca449a890c4592241449e7c58b58a01b3b8c1a78933154a2b845da8bb116de0eec7b490b1224a2c040fb911716fe19cc6bd8b3308d20e1c78f8bd7047a30ac0dd82fb107a026479989b10196403288bc3bb1ed22ec488b89a4a24b0eec7b48a6115c22a940278d2b224644644d2512398ae17442a4511991fa3d2c2fe887f0b523efa88ad04d222a4464808893ea23f0eec1d98b5aa023446c88f912313491f664ba90110fb1448e37984591df62d6c57783bb0cfa3e846118f83169d308e22c8a81157a28f46115121882e3dba88fc34f118242f488ec41716a9446e4608b9ea23324cc5da8bb12047408c4d247d9979226840958fa107760d3c3128fcb130e22ec5f787d9069e0dac072826d02c2084480650238de611a45999023160219f488c8f8316fd44667d083bb222f29845708aa518471d14134c7090e220d3c7e58c231fde09a2811c8fd1f420eec5308ae1154a0d3c69590eb222e424c6119022a22f315c2e888850f5a09846c851159206116447f8fdb11fe24cc7de51138a4a44463d388b50ca5443e3668c50a21b212c480510b92e2442688091051a36441e368880311b944163699103884e2382880c42521ff201446f50fd85e20bec13750fb859e237a87cc26f04da0b1c19650f79002237a87ac12904dd43ce1ae83fa877f0efc878c1e3096143be28d8caea1db19dc7c150eb8f0a) (q (ReplayFast.packedGroup 6 0x46fe2378e97120146f615887eea377117c1c251b98ca219b453d51b783ee13728d8c033006e46c28dac72b182146ce0ea84aea3630d0c14751af9af2291a8d6c6af140d46ae03d8033006e0a2c1478303069146a64218880a34f1b3452751a58daa2f828d1c80f0fd946864938a76a33f120c4938914a33b0bf45f8519b8d9a23828ccca19232f18946bb5195838e1aba8c9c1c909391d7e29a866c840308040fc875f038624528c8c819102e02128c7c2430f060e24081894e906b020403f88349a6f149469b518d8f7a15b28c5c5270a522f2a8c4c6b919fd461e40688a8a30b03ac32151838c3615aa8c0c4f70a7545fe30d877ea2fb103416b8412a2f70bcc106829aa2f310c40ee84b2a2ef0e1c861845d12e1445646f88dd086210bc2d19114a2eb22dc1b75173838a07e28b8c493081545be567801d003629ba8b6c6af0d6a06942d88084a2d7010c5f79154a2d322ec1c383850f0603e48b3c0fd179945962118370a2bb24b46265159838e047a8aac5d121a706f45e450c3870e0be41c450538c5e147432b504581be0d4c1b850378f76015c2b45023975a2fae3c08bea80bb408c134904d208a01741f288d9089224ec2348451206e2cc48678aff0cfa19cc0fb83cb1dc6137416e844d0342051407b9052a12f007400f8046a0a72df43128d4116d940de235846d206e108c1a783bb19ed01768298269209a0f9481188d9208a112449d875708d21144595915900ba2be2829c269209a0f9481188d9208a112449d875708d211448ac90531662017457f5053a2b2408c822905307ca23648698448a0f307dc0a7505b8e1a3252822d023084609a41a7904d20b642f422c846908a24114235846d206f40dc33e9052a06f3474361834f0846430c5388aad206d416e811845908d21144134904d20b6433c5aa893b22a9416e22c846908a209a4826915920b641165ad893b2089416e811915d20a70eec211846b08da0d3c7d090971a3a237c86183710d861b5431c863d1176416c82990790fae0ffa8aed02308b211ac236915d211228f45408abd206d457681190d3a09a09a449d87570c36347435b877f03ee28bc02c90d2a2b3433c81151458c5e252a869c93b0eae186c3d9856d0f2a143c4598341010a07d48a6877ea08b2cc48668afea0473e7c1f4c45908d209a41a7904d20460fa420a90d3154a2b845308b3316ba2ed41dd836f06e2088c06e8cf701ca2c0433e867303ee0f2c7718b6f16fe051431280f71af2195c388851d2089434e20a845908d211441a7892f21a6297c56f8b3116b630dc3728619217a2bfc33e867307962df4763839522671bcc85b50d3925e105422c846908da0d3c1dd8fa118620dbc1b88223212e03ac07288c116aa2a545298ad115a62be42218c370cfa19cc0fb8e310b2e18645b38b770ef6346c37990d2a0b702dc058905a9b531c3447f43e988b211a42368451069e1d141f48aa515c229845da914507763e8469580eb06e6088c6d4915914c22b845528c9510ae1c442e88b7f0f5a19bc1318b6f0a92151c62b913287d33ff4497845908d211b4228834f0e8a0eec7d08c31212e230454a8ad122aa03ac67b837307d2088c6d486b722b223e43fb880f173a214c47f85cd0fc144863848b76a04709a4826902308b211a4228834f07ca0eec890841519ee45745718b3316ba2c0449d805d83ee0f2c26e82dd089a06940d0877f029e186c02e515d869e0eec20a8cf708b211a4460892f0eae2d545298af9088645740fb8e3122c718643bf515d986e00cc01a8a37145e07dc1e5814ea2430eec22c846908a20d3c8908cf7228a24bc460915596aa2cac8668af8a2430eec22c846908da11441a787450842107c8908aa515c229845ae9145127603ac1b982231b521adc8ac9155192945667a590930b4e40843214da981d63fbc6818641204236a28aac6f30eea1de430d81d519c62dba890c46908b21144497875711822d545298b2b22421adc36e8e31170a0d0431384d70796454667f8af8a24324bc3ab88f918de07d489051498682136a8a3c6270d3545165998b5d160224ec8665131868222ba890c4db11421dfa678c71d19e1411e196826a9b5325fc4c7810b03d204ba134d04d04d21a3c58b8da9134940667a483f89faf108c1a78d1d2202240c36a86d717de0fec4158c2b036e2f227a4c20705820a726d4cda9117e2c4a6d4cb1714ea28c45588b191b523d2480c83bd15d219cc7eb501994ea28c45588423069e451c1b8871101d62c343398ae89e931bcc2348b05162e29d45188ab11e920ef45748f831faf45645864f498e8a1bcc2348b0508b211b453a8a311562347488091470daa1b5c3888bef161a263c7c1866703d22ba407b8de69b532c5c53a8ab114624522646c20b04511a3e134834f209a3d248a2903520321a3c33f8671191a28b41dc8c30991b0d3c2119151191a0ee45388af322ba1c4c8aa4c8d869e108c8a890468d1f108c1a790c3213232341d983a121020ee43798d1d22021a3c36a86d717de36a43898711224136a67eb8da922622d3a646d15f191a411e68e86d722021b544b689b10846237c3fc834f208e0fe441580090539457e42190bea03340d48a28423069e406433f867122a2457c1dc8a71145a45748a3515f869e108c8a88c3122ba457a8b0c0eb0261457e211834f217a) (ReplayFast.packedGroup 6 0x297c5098a532402298c1d2834d145228840148ff314b6090c1c483851a9a11bc50f90791072215c3f78bc9052246e43c28783129603947f783730daa1b5c8e0c22717dd46e65108029117640841118214a0f303dc00c8017002a23fc3d686f30a3646e252dc34d074a3fcc5148a210032005c01480150fee237446f86b70d9a1b5436186d70866346c503907914b6203452b91c11d2e472e4298970a38328a4510801900fa240447f846f0de625c435585c30b2541e6514802917de27d47f9907910fe485c8d3cc570c0541e65148a2123813fce23883870376240a773c0c502bd297e7f99213234e28dc6348a671fe6484c52f9079074a472c35b825f069a23145148019002e00a400a86d50d861b5c5038ee714321a1c90c8cf701d61c7420a843311b60dcc35586af1a3625a42b78173133a08a4102820b040e0e1445d87e308a247fc50f840b0b864822773ca5f006a00cc00a83d503ee19cc0a281231dce481290ed0c3179141e68e58a430032005c00a90791432487452d834314a60e941a6807b0066005c01b87b52422203414487f70476237c1c2841508a2102c18482b6a43b0d341d292191d2228a4510802924361b5467b8bef11b6485c8e0c8492381486e21990fea43311c407e8386a42f28a4510802911fe240443f81bd08de17dc2fe8bf0a397006400b8015242e009c8d391cb24321eec5295219807200cc01b856d0bde210c5298e5910fd41e61ea9078a3970e941a68019002e005433e866f1432291c67b86d50dae10cc8e55217874a0d340198019002e005401b83430f8246c414483d5047628641c4810114f6469c90ac0390066186c337856ca4273fcc6348a67146e484c1a68a291442006400b8029002a009c47088dd086a10cc4018d1b12d2210c72d8fef1f2e44f44a7521394a637fc908c039006e1ed43ce520f8c4e1adc67f520d8df2240c34d845102a210328ffca29144200a47cb8971040a081c2378e751d2e0bfa8ccc43712b22712666c9311999297e52f8ff38032005c00a920294bf28ec6348a3714be3fca83bc6d511b9297e5338a5f084611a41aa8a29144234744808ef1185641dc6198986a0f300d4019907894bf00d4019839d07460e945178a5f212319fc83c4ff3947640cc5274c69a1224804634848309161234056872b23fe293a634c015002e00649008a6321221bcc7f98a37122624b44958a4f004e31a439b87310e6a291c77380ad233247fa905c4e50ae9466601a80330032005c00a920b099e13240a29198a4171b3420582b119ea295a8ffc015002e00648ff8a6298d3293c00a80170032298c03c8f0b18d247fc690840ca4130ac405650919fe642428f3c4bd0ef147960828654a39b102c3f784150fee239a848c017002a006448d8911090624b44908a3b149e40cc5314ff3946e006400b801523ca473424680a9107228a45108029069a424453d915d0e76293c48a89211256298c01391e71cb6482463488bb1d3a238446e87830866200c7f98968a413006400b80150d9a347450691f982e647e435a51e7803201f452b859323cd481e00c807d0fce164a902c1730d5d47ee0b986b123f31fac209514b80aa04c2848ca3723ca473400c8017002a47e4536848d0352128c8fd8a2f22962454379872d0e6e4244901ca632403230452951fd882a23e2848c0150032005c5278a29005231a471c88e111ba0b44848514b83d60e941a6848d11f600d40198019002e00544968921125624245278a63004e47f432a865301ee040c0a281d307aa0544509914b141a05cc5038c690d35452e5148a210052108c70288bb2212088c8a551fd83d60e941a681a90946006400b80150dea1bf450391fd01ee074c0b991ffa06628ea8feca29144200a486191fd070d47ee00c8017002a47e453683a5069a12340d488fb094628a451080290202430c1c391fb122a24b4490892b149e298c0138d770dfa47f64b58971139a442423b51fb8de635da8fcc48d0032005c00a8927122a1bcc39d81cf038a291c8cc803500660f640a2516581d645928e6d1e5239a294a8f5c019002e005439b873b23d5473624680790032005c03e80151182298c3138625239a281c53d915d149e1bc481986af02e628328f2ca3700f2006400b807d002a4794055848b10d2164c52991f91182189c31291cd140e29ec355915d0de1473600c8017002a189c31291cca3cb28dc05688630bd6179443391e523f3295c8fbc34d185d47d624191f3887a102a8f8c8c114c547be45f8a5ea3cb295c00c8017002a009c8f2892d1242298c8f3d1e719e9479603c801523c947b62418914a3d7281c3168a46a3cb24548f2848302ed47a61aa8c2ea3cf006400b80150d6e1aac63451e58032005c00a86b50c4e281a8f1c307068d3f3e22b8fcea35f03dc08a91ae9d2711b474951e1877a33da8efc6270c8131b64248c6ca3bb12c40c484aca3b7247c48851d98b42168c6b645f1945e293c5148a21006a00cc01481d503ce051c4c6898f0cfa25c45f785f11485475e8ea84af0316061c6b251d5832206346b251d38cee199a8e8c88509521d528e7c8490e0623fa8e6ca7b0e62281a62fc71118bd472e51480290c4a04046bb8387218645ac32b513f83ee1de43bd867d227d47263908914a38f1fbc50f51c584a612141cc51c388a628ea8e0ce971791))))) (q (q (q (ReplayFast.packedGroup 6 0x10b41db84ad064e28cc25781d5064a148401a80330c4a475c292865701ee320c5178dbf879e0512641c6250032005c00a88bf14da0edc4608a631452288401480eb207e340c07d864306a217c636a92468637006400b8015117e23045318521145200e40148037242a480c5238625190628fc21692650f3a48443d98a13148614946848657037603dc6df91af07360e5c22883e3095a12bc8eb812506420c6c2f881e70a8a263c2828beea35f006400a80170476095c18887ab06121e048e34dbf8032005c00a8c83147e23046df51539236224448a4c838032005c00a9203148e18944608a630a4246c48a98c83149e1b3467f8a2f07960e541c991af04ae1bcc37f8ed514cd454e00c8017002a46c4509921510ee23045318521145200a4228848908fa299c8a98a3a990724ec00c8015002e46c45099203148e4854312852124d2290c292865701ee0e541cd83cb0476095c1818a190f56320c45b90bca4d3006400b801524062304531807b007200cc01b861b0f66159c3ce853b0fee203405588df056e498a901d203242b006400b8015117e29b41db83bb14ee46c451952038032005c00a88c114c61484019926914ee480c52787d9242a49c650c8a0724df03ac92152038032005c00a926914ee46c450988c114c6148401c803720663a743668a0d11ba3fbc3fb879d0f66290c9018a2f24db0f2c935c1151915480e00a80170032230453186cd01d633fc32388b90c5214149018372a42b006400b801524d229dc8d88a131182298c2908039006601f401b893b0fb21c7450c80eb24d61e7490a87f7101a290c46e8ce30d6e0754355877b0c26164a935c017002a006401985210fb22864075893b2362284c3c587b31486013c09880f70cda14d42f480ab0c26095c457839b09760e5a934c019002a005c4608a630a4200e401b842d24ca1e7490887b31426290c5ea8cfb0b561b5c36686c3149e281c9338a1901d642f482283771172480c2808642a4cf04543398c70a4cb005400b80191182298c3fb8bd4a4c7005400b80191182298c20a842308162832930c39b0796048292fc30f04ad49761e581f709a9320e20a85210032005c00a90cd09b628640ea804f026a04cc1b580f71905496e290925987260e6c08a83e2a4af24ac92852558d6e2372929c1ef0eed46c629083c90f6a46c2928c4891225493617c924ca49f083c102836ea49b0bb4256524b86b218ac45d52498b8e181a923c50117c147ee433886923f602b268ac1d51a29491636188e0a487189c3618640a4830c9c8544f6788523d9a91fc495081548f637e918b0ca548ee214836f24730b1c256523781ca034a91ac42b03c212ba918c85d1289488620a9220a44730ac79952018562104a290d2010a4146e64b49079933a08a252dc5d10f4d148652d8521149e28fc00c8017002a36fe5318a378d9a33ea290c07b00f2296c8dc844f246a299c00a8019002e148453d872720f228bc9188dbf14b628fc51b807b0032005c00a845108a628342059223123548c63398035006607b408981469b7f28dc1a68a5b147e0e7c00a8017003246e45319079145e148453d8dbf085a19cc01a8033246148d652d8a3f002a005c00c91b914c610b483c8a2f0a4229ec3398a37069a0e7c01a803308be0e1c07b9231a366051a8dcd1b914ce48c43798a5b147e32d451b523194b628fc51b91b914ce117c1a6839f1b7e48c2919c3090fdd48c683c8a2f002a006400b852114f619cc333522f85621fd2904c313093d46e683c8a2f002a006400b852114f619cc393891f122224548dc8313245e48c409b811324121df2918c673145600d401981470cd607b460c522f946e41e451780150032005c2908a7b0ce60d3452d8a3f073e00d40198dbf029546e652d8a3f146e01e400c8017002a1144229891512262834395872d0e4246e2916c2b1092a104a915ccfb0d6e1de2914c6c319f5489e21684ac8a4328dc1a68a5b147e0e7c84385212387116c1258384a10f0d341cf845d020a0e1a290ca5b147e28dc1cf834d0032005c00a9079145e470c33e8fc9148618945148a21210e257c5e485210ca6195c2e481030a8a1524282850100a2294c901836f085a47c2901ca29144200a482bc22720ad421e52d8a3f146e0e7c1a69079145e470c33e8fc9148618945148a210052421c4ae896112e2148432986570b92040c2a285050a0225a44a58429044a0dba7e4c42b1f91421e00c8017002a421c2169202a38324a4488508786e20dbc0728a29144200a48e0894b044608940289086a38328a401485010a3a35b42a285470b46470402852258e221484329508797de47648434d29873e114c6945223861a02b443382b6a443103450651c38032005c00a8a370c9241e4517834d14b628fc1cf807b00f200d40198a531182298c227842d2442051c07b8123038e0e1c0e6840d2385488683c8a2f14b628fc51b839f00f601e400c8017002a07540f684af08a2114c22f8a0d14ce103420581790e42246c48a830d0ede0adc76480aca43f1bcc4885079946e0d3452d8a3f073e006400b8015240241e290bc903185625ea909c44f081948262ef80aca3ff1bd46bb51ef869a0e7c81f51b99e1631ac056507994c640fe2168cf698d319c43334a5b94a6296c8f74a5f926e40fa52dca3718d2299c00c8017002a) (ReplayFast.packedGroup 6 0x29ca956c931068622ca955c8e10e9212ba954c90118562ef41788bc8a54f2d745a48e2116654a9630d893b0efd4a8e9258357129d4a862d4929f80e2284440349db8aee276c4c5529d955e007400f801b14314a6e1a6839f07094a162ff86cb250907860f086cf0e9d4a667c48b3aa2db0c945f850c789c6431a00ac01522d9425e00a9096905300544145191802a46427e2c0151f893c5600a8f14814700540514eed802a3bb2781c0151e05028600a80a0808f005402340a5802a0292024c01500913bfe00a8efe80970054025482f802a20ba718c0151c61326e00a8c9a9d5300547544ced802a33b2637c01518dd30de00a8c3697f700545fd4085802a02125fbc01517ed2f7600a8bdc97f300545fc5297834a066420752958b5e1642949c19702ed4a4616a82b4a51f1c2447f528d8336136a945c19f03f54a261d28da2a1a7172486952878e26118c48252858dfe1d32941c42d11cd4a0632b85d10ca9402612090090f5149fe07f8655036204ba93ec6551a2a04ba93dc0eb077a0ddc10f8e5911bd49e600a8049008e0d341a78a731c06283293bc48924eb0f241cc525fa4be0e52939c11d072949c63df88d6a4d324744895265838e0482931c7091acd496e446877aa4671494707c62d1c1d48ae07b839aa44303fc3858d78a3831c848e0521588621b244705211882a4912903c11d0735480e42e8912a3f703ac1bb51afa35e095a8f5c1ef09b947363668d02a38f269401351b1891245728d7c311246546b626c84d5114a24f2529c62d14a546ae42689009faf17bc785c317115936fe1a88be69b7317bc2b34a67862e12b252bc0f71979294e3848654949f078c0974a4798ae181a521c6d511cd28fe4ae8050947703dc0974a2f917233fa514c493122528862318bf08be31c24481431b923a2452056c62d0dea195203cc6251a8100de3668d6c806b163442f87ec80671bcc48a4015802a294a014c4152335006608a86730cd1005e3128656802b17c400c8017002a23045318079006a02a40148a0702f21b0c68e922111c100a600c8017002a23045318035015600dc2c6802911ba1adc36686ab0e3e293a014c017002a00644608a630636009c01a80ab006e02b421a858d243600cc11d8a29144200a43fb880311b61fb44b48fef10721ea4515c7830a431e144a740ad8b1a238446f86b70fee01f6355807b8bd61fb201bc5f10032005c00a88c114c60c6c013807b14ae0adc3fc926311bd00d600c8017002a2304531831b004e00dc533921b006a29dc019823b14522884014807d0dae1b545f78521015a0ba442189a50f5a455447f4521802a006400b88c114c61b0c50386cd149e1adc53385f10636148439186af02e6071c51d8395079209a203ec0170032005401a8a77006617c44608a630a4234744708a0d082a498c2068309015a3b5c0b99270806f005c00c80151182298c18d8027006a29dc01985f10a4200dc67a8d1d143e283403e8a2b015a3b5c50c80eb1a0619049218a7b23d6281c8ae8a429457005400c80171182298c18d8027006e34745068cf5143e17c4290807910ce00e448d8f0b1b7101f64348309239900d600c8017002a2304531803514ce00dc67d403990ce1cd448d4037806617c400a8017003223045318521007200dc35b86cd0d86293c5038721123601f435786ab062217940e39207072a1e7413c8256806b01ec03c88c10946113c01985f10032005c00a8a630636009c5148a21007200a401b8bd519f6486c3fb88030dae1b0c3ce8d1b140e00d4231845908c228344b8840d0816170c0b98309015900ce2f88019002e005445f88c114c60c6c290839b072603dc0198a671456291c6bc86f30dfe28bc5278121079604fc09b8a3f127e48aa515c015002e00644608a630066299c2f8852107260e741cd80f7117e0c6c0138a290052045450c80eb243604bc51586d70d9a1b544b48bef133a263c5de81e9094610b481f925b19070ddc1a8825f04512ef60d781b1120528ae00c8017002a2304531831b004e17c42908393073a03ac5148a21005233ec32088e111ba29dc45c8435100633cc1b98f9b142500ce2f885210736006400b80151182298c019811d022a28640759243140e1cc448a8a43125a28fc2168dbb00fb17c448d8a2b00f601e400c807d0d5e1aac5de85e523f6164a521c5f11236006400b80151182298c18d802700f201f452786f120661b345068cf523f6287a019c019002e005418d80270be214841c9839b01ee00e40198a470c4a195c6bc851b0a4a1bcc50d891b107228bc09083cb027e0f3c51f8565142617bc7b24a2f8032005c00a88c114c6148408881c7143203ac68192430d6e46b22f8c4510032005c00a88bf14da2304531831b004e17c45178a3f076e10b45218f6f1425290e03d8a330a4200cc01b91ab071e0a22519c305069128be01b80390be21e743fb8019002e00544608a630a4211f476d8a3a8be3114400c8017002a2304531831b004e14845148a21005200d453b848908fa299c7eb8a3a806b006400b8015117e29b44608a630636009c1db842d095a12bc193832503aa28cc3dd8a43145e29ec01a8a19207e41140ee83511172005c00a801901d623045318a29144200a467f85f10c8500d62908035006604546df4a2f8032005c00a88bf14da0c6c01388c114c6)) (q (ReplayFast.packedGroup 6 0x2ec0578a2719ca2adc0808d770cae4a0437987770d0e14f498e88db263e10bc68d896922ee4c9645b852725454c7e08092810e8a29ac0578abf127624b456d8ae726324c7c164932312b627e43018886a647212c990c46f12014c7e53580af144e01c45f789f91792180c425910d11054c7608092810cae35dc6938ae30e8a02bc51388df263a2afc49d834d15b6430c600880522d54c760578a27263a0b2c0388bef14124c7c38b81d708ba12ba98fca6b015e117c95484aea63b29ac05784ad08b6117c22e931792b64c4e504871699cb0c646938ae3118a026c04e809f1a0a1b0c56586d50dae1adc3128649017e02ec0578a27234e2afc9898ce518c2174c57389290e422b6c3bb931b0d0e01c44b489dd0a7a4c5a987c0eb026945e6249839499cb0c646938ae3155e469c55f88c50136027404f8d050d862b2c36a86d70d6e189432480bf017602bc513917912521c8456d87770d0e14f498d8bef12be4c3c07f81d70caa04cc0de8ce500a94c6e21790fea61f026c04e809f15961c846938ae30e8a29ac05789f51792180c18f888510720bf448d8dab895a124c6d5517986322abc8d38abf0c4a2b9c98c930f118a0c643248ae71b8a1a1c29e8aaf0c4a349c5719319234e24fc55f93131a0a1b5436b8a6b017e02f40578a2713ae2fbc21788df22f20b2c2568ad308c21ecc4ba88ad10724c5e45b862514d6289c3d387a90a4e083c063c507129e031c32151a7918a349c5718d050daa1b5c18c8625155e19243a28a6b015e289c49d892d15b62b9c6e28c610d0e14f498b884b26322f244b88bef13e620148d388df0592221a98cc0ff0e26195298bcd2715c61d1447f8713262e201446f82c911014c5e53580af144e4c560388bef13f22f248d3910d1109174e2ea85d2a627349c571903f155d4c3e53580af20762f2497bc461190d34166828318a5eb1c2463243198632467660a8ade9a3f1fdc3f6431995a62abc4a68ac71a4e2b8c53580bf017602bc04e809b144e027c18c866f0eee1bcc393871d15ce2b2c36186270c8203a431f924511ba451c34b88ff1206166c8ce4319955e4c3c98b8d1f15864c6c49d8adb15862b1c98a9319263a2b9c6938ae30632237c47088030dae4c4a18ccd2715c6486c075809b013a027c565894d14d602bc513843508462aec35786ab02ea4bd418c88db0ff2200c3208ad71a363e5c2c792f6a5eb23fc6b3883915ae1fbc2c792f4a6372abc9878d2726362b8a98ed3171a4e2b8c496931b957e29ac0578a27085a309c67d8bd50a0a1b5c96053199a4e49bc57153159a4e2b8c53580af013a026c513809f0de61c9c38e931515cd4c5e4a68ac71a4e2b8c53580bf017602bc04e809b144e027c3ab877b224e19bc379871d15ce2b0c98acacb0d86189c32080e90c7e491446e91470d2e23fc4818505233b0b440da85cf23394c4e53580af144e4b046134d1f9a3e10548bcc7f71a4e237c5714d1f8fee25345638d2715c602fc05d809d0136027c68f91790ef5347e3fb8d2715c6347c56d893b17aa2afa68fc7f7129a2b1c6938ae3017e02ec04e809b013e347c561866f0eee45e638e92e91595347e55787f700ea01dc6938877106645e44a68ac715c6027404d809f0a7a03ac9218acb0e3a1aac2c787e90a221e2c68f8ae7125a2afc216927a9a3f240c76d84511a3d4c4620e88dea61f0ef45575179958e02ec4a680bf0de61ddc3378ac31a4e2b8c3a28a6b015e289c986831915ce24b455f83c326161c64504895b063e45e444388810bfa0bf4038842f09594c2e0dd81b11bcd0c669868d2715c61d1446e86d70d861b549858318a61b17242ea887ea61706f44d2431994d602bc5138715140228245f7895b0632212c440530988be3002983c58f0d554c164258bc8a607015409a4d9f9b3e12b2980c32709654bfe43987eea5fb1e9c3d6878504994bee4c681e6a5f302fc05d87770e3a371456352f78406281297ac2b31409309e1de8cf701d6309a979c2cb09594bc61cd827907294bbe0ba8410a5db2afc6288abaa5d7027404d809f0d9a1b0c567872115954ba636188dca5cf1b3467a52e582ea1aca68cc0bd01763462893cac70e4e449a971c6c319fd42ae1a890aaa5c311bc42589049bc702ec05c86250c8603740758de2a5bf053c0a680d50245371605f80b925be2b4c6e28ac30c4a194c28d856b0f66319456d4dc594d602fc05e80af144e14946848659222222d4318862f1072210c426885712061eac56d8ad7037220347bd8dc511594b7e37f8acf0136027404f8709159602ec37980bf0eee189436e8ae30d6e1c443898a6b015e289c31f84ff1aea190446e88e1031a16a41688bef17924b7642c92db8f5a0be448052d98c0a1d4a96bc56b230215b296ac099134e0932969c8170a1a4b463f685e909f94b3e1a188aaa59b11145ee464f9172193a965cb1f169637f45a1525fa4be0e5a964c2b30fe528564ad8a1497eb1f9c1718bf519354b1e24a886912354436177910ca58b23744708803084e346a961c43b02da069a960c5010c7a0ddc1b882cf04120d4c5f052bf8e6605c435752bd8b7e06940424f8d8c663e3295dc19302f13ca63508697036a061479452b9884610cc239897d1a354ade7ba874d0e9e17d40c48bf0a56b1cec959c48d12294ac62458912a55f2adc00e801b003e) (ReplayFast.packedGroup 6 0x347437981b115763a1c573893d0e063a744708bef082a2f2426d884b1be13a1e18c8acf0d9a231424187cd1a4237be18c80bd01764cc426a83d51bde3a1a9afc8770c92253418c8acf013a026c04f88fb260a1bcc37c8acb0d564c7497f530586322b3c8e78a6b015e289c71c875311fe2fbc5de9304a6bb008c0bb535b9a264d666938ae2a6af02fc05c86770ad94d56490843d1a3134fe07b8d3ea6a703ac1d18370a6a3113426a534d813a01d41ca83971216124c9a6534f81ee02b29a6cdb70fdd4d2e15987eea69303dc2eb53479f2e22ea9a2c25107254d0e12e9341804203ca6a9c4531aa54cfe354840ca67b1054822533b895e12cc177832aa673217449584831225344e18c8d12a66f0d341c45335891233ca999c5f9109221fa998c0bd01760f2423e84d49d730d3475c532f8dfe42d28c0d18d230215aa98ec319159e027404d809f0de61be4565931d0d5d4cb616582d109654cae2d585a50ea94ca6164832aa0c71c0c83153278e0a4c7e2318902a63b163c8d353138cda4c26877839aa5f328dc571521f88be090c94d51a7813601cc8d38021056605da8d3c09d00ea28140ba82b49b8b1be465a4daf90962212687c45107352eee0c584ae948f10b41a6837092a318b43848d088eaf00840bb43198eae0c6405f80bb013a026c04f86250c4e2b1c4a68acb0ce61c743bb47579b5e2eec57383190eae19cc5638d2715c6254455f867d1586318452380af144e343c35b86d71b8a2b6c90f91a72436346c4b78d41024a02ec05c807301ee041c0a280c101e536be18c875717762b9c3398ac71b5e4bae48192c1837219528d3cc6114d602bc51391a6a43f29ac0578a2707962adc8d3ce371f0f4c8c90d8bf09b8b254455f83190eae19fc33e8ac30ce62b1c05f893b1d8e1bcc6844d0f97762b9c18c87570ce62b1c4a88abf1a4e2b8c68787110e26371456d893b017e02f405d88dd11c21fdc20a88af263a136a6e2cbbb15ce0c643398ac7148e254455f8d2715c629ac05e80af144e237447082d1082a475468d8971264620ac55b8abb08fa4972687cd2715c60c643ab8673158e2eec5738a4714d602bc5138d0f15b6317c46e88e111fe240c32a82d123aa212c0dc8bf09a1f2eec5738951157e349c571893b017a02ec4708d0f12051d5e5238951157e2eec57383191a4e2b8c05f80bb0172027404d809f0eae24ec56d8dc5158e25343ec877725f22adc3798acb0d86190406e814f14d602bc513839d069a3fcc470921b0d2e23fc97084351f0d291e6938ae30daa23746938ae30daa254455f8319100616a456d893b0eae19cc6b68ac692a3349c571831912a219cc33e8ac715861894893916d148d449e2188c158dae2382523c31912a219cc563862517762b9c8938a4714d602bc63092f712e1291e18c89510cfa2b0c3398ac717762b9c60a8adf224e349c57181250e8a02bc513895d131a27cc68d81e7085e45e41e080510a4a237c2a48805148d45e621788df059612ca8b6c6d50a0a18fa4a8cbbb15ce349c2518319017e02ec05c807500e63714563894d0eee1bcc65a8903156e04540a3844f01ae2542893cbbb15ce118c6d78902a14b02ec05c8073029e053406a80f29b5f2eec5738319013a026c04f87130e1e2b1c4a68acb0ce64be26d5c31f22d93396402832511012eee6728d2715c60c64852892515be24a456d80bb1b5e1adc05f92eb0eee19f456186c30c4a24b455f88fb0e8a29ac51385251a12195c0dd8dab0f4e2eec3c287830c86151406185c900264c4a5ddc5250c4a195c07b86d50dae29ac0578a270a022eec55b81031cb62f9c98d8d1a9b5729ac05785d3108e4c5a5ddc09b013a027c3618acb25d61b5436b86b714d602bc5138bbb15660c9c1e08dab123620e444088db258136ae2288daa977702ec05c83cf028a45e403a807717761aba6d7c319214a35b43128daea14b2b1c33990a49b5f0c6427f8daf1aea429605f80bb158e253439387769aeb02ec05c8d751aca195c06e80f7028d36be672892915b624b455f83191a4e2b8c53580bb017202bc51386730cfa2b1c56185250a0a140432986570c8203dc0dd80c301ba05146d789e30f563dec5e68ab3079e2ada6d7ca6b015e289c3c288e126362f9c8ea8d1a99cb0c640928d2715c629ac0578a270eae449c33e862515864c7c6d78adb0c7e140432085251a12195c37981bb0186339455b921f10721eb472d8243179a2f9c2fb90a49a3f1a5c46e856f1a3d36be8d38daf26114c7e6938ae3017e02ec35b92eb0ef54c2605e80bf115e1e2c5694daf86321d5c33e8ac31b5e449a8d3d12706321d5c33e8ac3017e02f44588daf907236c40344ce5922a12248d3431999ca0c6455780bf017636bc3bd92ed8d6e340a8d3c49325d936be6d78ae7155e0c646938ae325d6340a6d7cce50eae0c6432480bf017a02ec8d38adb26121dec37988ff107222c498f8daf0d0d4c7e3d88ad2a61333943ab83190c92305434391a715b6349c9848ae2a63b11446ef53098d6e02fc05e88dd0fee36bc45951a7955e0c643128d2715c64c646308ce514d602fc05d80af144e340c90d86b70dae1b545f7877b17921bcc42588fea33b086c2094d0587520d349844ce5a33a2abc67283c3234e2afa672c8c51a4e2b8c68286d50d861b5c35b83190c4a2abc3248a6b017e))) (q (q (ReplayFast.packedGroup 6 0xf54147828d043e08ec1b980dd1d02399a057cad301d63644323809f843e13fc3ce409d9a3a2aec690933080eb0c6456786cd1a3a2aec6908d0680e72afc1dd80731a4e2b8c18c8acf1a261fdc366825f00ee2b0c56980bb017201d43ce84ff1bc635b431f80dd01d62b1c45c8aaf0cee35ec0a38d3f156d01d618c8acf0d9a01dc5618ad3017e02e403a809f043e1e6c1198567004a026c55793570a75026e5178d9080e7027c04e807715862b4c3d98adb00e62b9c439884318860c645678d1315be35543fb8ad7129a368447f4073825a01dc56183bb06322b3c12f88c5157e29ac05e80bb017202bc5138073156e0f84121834d07120e1407b84510372026c571892126aa136c55d84151ed2119494483710446037406181470cee2b1c0768ff50c4a48f204dcad300ee2b0c3d98adb07760c645678abf025a01cc55b834d04860e241c281b911f629ac0578a271a2620140ef8803196243ac6c787ad0f063a74038896917de279c8c789c90a56025c23b407395a601dc56187b315b6027404d8319159e097c0578073144e12241e58aaf1a4e2b8c6898adf100a3a740ef880315ae2aec4b48cfd0992322420582b304ae0e6c6f68121140a05e4297850b152533f61dd8a6b144e3464489841510724114875894f0f061e9c2718c2683bf0c648198ace825b097c55f80bd0176027403a8073025a095c0ef8d9d156e33f49a84d9d957e077c569807715861ecc56d83bb14d602f405d80b9015e01d40398a2704860d341c4838501ee11440dc84d509ba1054490837106de2b8c22680dd0186089c1118d1307ca05144018cb1155e363c748878317c1077e569807715861ecc56d831904be2314573904d10862aec6f88319017a02ec26a8e6509b904b655f8021004a080c0ef8319159e2abc569807715861ecc56d83bb14d602bc51380eb1b3a19246f1812d09c637bc03790dd204a21148574def81d601dc18c8acf14d602bc513850713aa27747cb8be719fe0d4c3678373044e01c2096c3bb15a601dc56187b315b60c645678d2715c61b34096912319fd378e18c8acf14d602bc51386430c8e22e436586cf1f360dca6cec319013e026c4628077158602fc05c8ac70a761a140908d9d1bc5077e010809b00ee2b0c18c8acf017a02ec05c807301e642940a2867701ee048c5638fe11bde2b9a096cd13100a0c6456786cd14d602bc5138845108e21e43a687550362077c0964def891233f426a802915c536c62348f1e9b470e7c6d1407786322b3c03b8abf15a6340646092f898872304571407795a622fc03b4adf8ff2344a341c8e10e9e0b445de92b684cb1be435e874c80ef4d6456f8319159e2b4c53580bf017a02ec0578a271a261fdc6f7807715b624ac68088af116620e46d8885d0f6a2b5c55988010ffe43ac3d393631d3a147c29282431a362f9c5638ab709123db426d933d155d01de68987f706322b3c34184ff013e01dc30087f915ae151413288390fde1fb45e28591234e1494563894d1885099618c8acf26c2344c402880306322b3c30084a3110a3a7418c8acf0c021a0c27f85450ba2146c2a58a6b015e027404d8a27013e25b468d8bef133e26ec4af930512e2455419486fb0e0206ec1dd8fbf04ca2b2c563838b155e2adc08a85d6a60b0c741768051077a29ac513851f0f5222dc3c2822917ce49ee06f83729bdf0c645678d1314d602bc5138ae71d3a37bc56d8601100620148e793051a361c144b88dafa21a36ba6f7cae71bde344c3fb868315a602fc05e878f115937be18c8acf0d0614f404e809b013e01dc41c8d5511fe37544a686f315961aac27c85109aeb20043ff8bf08d0735d456988c115c6344c3fb879d06322b3c36688bf0d062b1c29e80bf017a347455d8cfb157e49ec56d88b3115a24ac41c8ae71202114447088ff082a1bcc6f7527b95a6230457188bf15be0c6456786cd1aea344c3fb879d19f62afc68e8abb0d062534563853d10ee1fe46c68ad70de64c74241891524f637be2058def151549ee5698d130fee1e7410f8415099249ec9448aaf156e04549a6531d813a027c57388731b431fbc98e87ec8d07192429e8ad3117e1a0a6bacad326b6368429e8d74a6a312249a88e8789260e4a6bac8c50d072b1c5698319159e230457186830d9a18946818d75155d36865698e8715b61ec43da8adf15660eec7438adb15a61ec418c8acf0f6a2acc53580af144e4d7c55b88c115c61b348198cfb1fde2aec55f847d1eda2abc6d080eb009e33fc28d8135116a18a43d5854903b217d47bd4da1863214f4557868901d6013c6d0535f95a62b6c3d887b51566090c1a68389070a06e42288319159e4d7c55f8d2715c61b349b2892b26c6244a9b2c319159e2b8c6898abf08a20de453580bb015e289c573846f1d3a238420a82d1235a40e409283e0a6bf2b4c56d87b51566090c1a6838508a246ec57393631226226c9af5363907236c43d4535f86322b3c56d80bf017a22bc48e92f89d0f2b4c743935b917e2b7a955c83b10fd3a1e18c8acf0c022b4c9ad87f71d0e2b9c4608ae30ff2200c402935f15ad3a1e56988c106322b3c7438abf118a21dc571894525564d863668d8ca5570c6456786f3122a11441db842d25553a1e9ad8d2715c620144018319159e231430088770a7a29ac05e80bb015e289c3668d8d0eaa) (ReplayFast.packedGroup 6 0x10ec21c8084a7df110421f8084a7db20ec5bd53eb88fa0e4a9f4c5250e122d8a979c2d125e548e61669238874f0e9c1ab823d23754f9e153840aa59b217c430801a80e701cc9664bf580e62fd295ec073257900560398014a12f01cc84b482980e620a28c8c0732321406e039901a9e2b01cc78a4f0380e63c0a00ec0730039006e039801a803f01cc00f4f1b80e63c6a417c073105d38c60398e30993701cc64d4ea980e63aa2676c07319d931be0398c6e99df01cc6774c3780e630da5fdc07317f50166039805880b701cc02d4c1980e63062042c07301092fde0398bf697bb01cc5ee4bf980e62fe29f2d3e3174622f45d053e3918222fc5da53e18c5218ac5e653df80e6102c20682ab02da02129eecb8d0be22ee24a4c3cf12914f6e1708236a7b30f3c7b553d7876a4112838c073003e41c2709c0730e6a1cdc70953d592962fbc1a88aaea7a7244c56f839aa7a32ecc22f8b58a79f351445b8388a79b090c594509d875642729e5c7790efa16dc30f53c98dfe18943668d551d3a1d3c67f8fe512062ef417e8ab6a78f01cc5ee87eea78b198c3368677023d1ac60398441087e10140428bfb0b0e1ac292dc88b24b541ce039801f20e54f0e2f293c18d6a175c35593bf83324e829dec0d5023d3ab60e88eac8beb148c2fa8548a7772b5c4b453b988be24129dbc7f30fda0c3415a53b580e6007400d801f14194ece22993b1875637229d7c30b056949c61eb893724e14eb605582b10b294eae2f084fb0b214ea636f86aea74f00942c582b682a701cc2c380850dbe059c35740d397de252c071815301a54e9608d839aa7471de43bd866f0c3d4e860e3923ca73b07340e4939d0cd94e7e0e8938aa73b30e435a539b88a232829ccc92f11514e5e22889a4a72b05b4208539380e623cc5fd939185561fba9c7c7251b394e363e08ae2a71707243575389883a49129c3c6b91af94e163c087dca70710bc19284aca70307dc3be509d883a0d54628931122023c7c1fd83f90b5606143fc8d1b249a083484e537f84920e12773c69f0d2e06dc773537d90c624429bdc7c111654de614882e6866b0cd445753778682137a9bac6251a794dce03988f3226238c29b8c073115622a41a086191c6230dc47c536f823202829b6c1cd01b54dae7bc88b09813029c03f8345090213146045181a3024da6039827f00b14d9e2358c86a6cb0f6c75a53638bb2423a9afc8cd118e1dd29adc3cd26b3073c0e88394a6af0b4c1a2535580e61d8c0fa8ea9115d4d461298cf2a69b0a443ef533d8cea30e2998c51b145d4c7633a8c7ca60b0b8420552f98e26240c0dc865aa5a701cc2c7858702da05d40428bf50145334e1ec8cd2a4cb01cc3de861b0cf6297c3ba83d907ae01648e2d18d0ad613dc67351a78f7a19ec2b150a58b62164a82fc6b50d5606640bb4c7d917e22f433186671a02231c8e28fc5204a417c2f08c3909f615b4932891b039a02bc63e915906160c14852810f00ae3bfc10e823901060b8c8d38592a14b01cc33184fb0bc2199c68088cb118e22fc45e90a500b202fc01082870d5e08dc2d892b980fe1bc2951c6cd11c5499645e86630cce34048e2905f09f617844938f9f1216499405381c710de1abc3f586b7082622fc948cd1d168149968ac8869061a164c04080830b62113c357840b247b03640bb4d0180e624546808910a38b3e7c86988bf124e462a8d3c91b0fde07341859158a31733ec5aa515980e6006c84b515586161fd2869c6cd0d862e0a852c073212e3bfc852811ea15f043c079814ea14b31f47a0505f80e6199c4638927117e22f47e290250d6a1aac0e380d903323b3c37881770b7e42942b685310a5e417c84b50a580e63e7c45f8b91173e2d9c7168b9d0fda4b2496385e9003e285a82fc045092a40fe156840aa04b3fc435a86ab033216dc3784ff18bb216b43104fc588961ad435581991f7f16ec3784f9b84a60e4a527c0eb076a293a7bdc1fd03fe066c02b814a9ecf01cc1588c9a9e6f3ce45a44f2f893237ba780c48d092e2d7420b8b489d031ce4732c867122137be43489129bc70f6426c4db799fe2c026d0c31310dd367629886629ab3385c45d4d3f981a1952693c073003a007c00d8a629a3315a42b585b50a2d341e4928d071899344e3fb87ed1dc1341e03986710e4e199c48886631a03073460c4cfd924a244263ec07309361264057801d003e006c77f909711a20e5a621c739122a246c46485e90cc52b9e02b828e95c7015c1464adf86220272569c11d0ccd0276039809c90db22d479b486b885a2b4a347c25f0d1d09a647d82688ddb21ac055886c8dd31ba404086ec95b73cfc79743e991f60fa256bc8b725452b4e21a92b880bb097c02e468f91f61a3a567c04323152b1e0178f9a80cf23ec0334ac380823dea2bec57d25a52afe1a7916495770f0c81f4ab781663fc2559c3b5207d2abe1d98f6694d717ac7804a2f8f023562513c0b721a528160219154929b0f248e24319858a417a0efc3091b6d04b610c9290817f03648ac40bd8ad2176c2b640bb80e6007400d801f14ed02e606c9264815f01cc63e409d803a3f1203bcbb91fc22dfa039c319159e2b4c680807280eb009429d407395a64d6c55f8ad300e62acc6218319159e2b4c03b8ac30f7602f405d80b91a261b343fb8075013a2adc1a680af155e)) (q (ReplayFast.packedGroup 6 0x55e65a187f9168955de5d687f9176555d6a7b8b3b1aee2bb2ab9cb4f169a3b645ac4d87869e361aab8cb4b175a2e04ab7c34f2a7155b68268b4aaad746ac5ab556996962d7c5818bb72acf0d3c55d556581561272ab1ce1109f20292ab0cb3316fe3ae4580555f874a2cd2aaec72f003e006c77f555ba2b2046caacc5330095555e06c8120aaab21345d555538ab616d430e55519b0a2df2776ceff1dd9553e00d8026aa971acc0ba88cf008e497a9aec79326ba553c225954aaa9f112ca8a8bd92a9b007ca77c01b142d4d769ae844b08a21254a775549977e2cc41cf8b5aa6bb4d74aa4554baa821aaaaa4c44b2a2a1144aa494efa9de1aaaaa4c44b17b25516aa286b2aa8f342c59f5545803e006c5558516aa870d3c6b15537926222ba9aec44b0d6654dc3559541014e122c48688f9088e065c9ae8516aa6f112c355953708961aaca9f95418de61144a6f553f8e4254d2a9ecb4917562ccc5bf953b86aa54e63128c2ea997532c5da5537860a0c4ca989537115d065606c8195017d54de228890d29dd06560ca814eaa6b2e8c77094f2aa673b8446f55318ab616d428c552f8a9e13dc28a5527885a2d52a78c32716a953867708ba28f27538401294f12a4e1e4ca94952d003a05cc0e886ad1c22161c15985110fde1ecc439552d861e54ae156821caa53125424b801caa4f53c4a70844b0d56074400e84952a4d101620288f8aa4f11449649516a9e31e3ca7855259206240442194d8aa472d1c8f08aecaa430c4c18587eeaa3f2c745db83bb163a2ffc59a54f1804a145c225808129e1547620e8e88aa3724ec4575519a9d22edaa8bd4e7174953c6a78951583a2072435654f1804253c2a89c49b09320072a88d04d168106560ca8176aa1f2ce459d8b431db22d12a86d04d1691542e5c08d4f16e154261a78caaaa0f2d249fb8baaaa0b2c645ad8ba9176a540e193883b2a031fe4440419b829605340cd80f2a9ff18945bd54fd97622eac58d8b3329f720eca7cc7811b1d4f369e68b10a83b1224a0e54f78c4a2ceaa7ac55d0a9e198aa79d4bd11b953c60bb86b2a9df1bcca6f54ed973a2ddc5b394eb8a4a28baa74d1ab1751539e7a68900a9cb24a43ba54e38f7a1ec428a54e18f1e5382a64cbb929922e6aa22cbb717722d7c7929444a9c3112c22886ab0de61cd4a6fc903174953761a28941115d129e25393c8a9af2dbca6b8bb0a987530c5cf54db97722dfc37f8b98a98353045bb54d997662dec37f8b94a9af2dfc76c8baaa9ab2ecc6a68ba6a9a714945b554d19772533e6a68baaa99b53345c054cba9962ebaa66c0371735532e5d492e7172d5326366863ea98f4b2437685eca98b2df437f8b96a98731945d254c18dfe2e42a5fd4b9174552f63668b90a9771b345ba54b997221b34a5bc63f0c4a2dda5e7cbcf043952d65918b2f165a38b459454b3876e52c61a68bfea95f1aac2f28910a95b2f54a55c8dd0d9a2d4aa54c44b0d55529e3c78516a94b110404254a3873a0e941cb92aea2d305b40d084109f6745a445d846f1f6552865e68384a93f16fc3f6549d8b7613f2a4dc0850b0e3c0aa4cc1cd038e104aa4bc30f093d048e0e380d90245525604080830899524e49d9380a92311942338bc8a91f06ec099548d848221443d45047847e411aa45c7290e4a50ee00e943aa2c724ec8b15489866e521e24284dca90b0454336548397f6110c37186dd150e11f40b984d709b60f2c0fd548190be21848ac547f915e22a418082d30f6a0d12a3ecd6d0c7e189c5b9547b814e02a44374cd18c363342a3cc7390e764abaa3bc1190cd951d64d98328a8e706f498684798132273c23c5471939e11eaa37c187156d3d160aa8f44a8db0f047b7546b8e761ce404e5469821a0f8aa33c49b0e5a246aa32c7f91ae5518e5ba924116c151860e584131d5a0b5c15b545f822a19cc3358c4d1222126c60c545d930a057aa2dc11528b30f2c1cc545790ca49a2a2ac4231d11514e02d8284a8a3094c1cd544f8932126c00f544d84a60e62a24c3cf2891512e39591daa88f50e439d9446a893126c0888398a88f50e439c801aa40f126c9035445885a12baa21c11d090e0e6aa20c47d081950fe61b88f8a87b0c14457543b8036007c52550318bd60744189801c83bb07748185439823619b2a1bd159072d50d645888a905be0d12a19c99d12d150c62c793b6a85f007c00d801d14f550b64a28914a85731441fd94298d6e402a924c5472492152a1a4c28d05160b6c1a4542790ce246aa12c61f0eed508e1e29421809e04c2136c3c5009e09b2a0fc499072550764a28910a8373b8c0a64f1b9e3619b2a0cc4931235054e3918152a82f218419c88aca82b0f540fb8148a8270c0c1a351cb90aa472a7fdd1d91ff550461e58c8aa81f3874489886322b1129e37f86cd11c2129c62e540d8d861a7a452c8a511360b9aa05c6af0d5605b42c38084a813117c3d089009fab10b491384af17aa33ec16592a903163f52a03c3d307a20162a02c43f1d4d500e48f8c4ca803500457783ab15d550061e183b1164145ce3bf91730ee935ae35c8d6aa7ff07b424d811103a54ff620083fd06b60d74213842517c14a66592929916194fee1f687de9b5321246d453f980b2159284ec45321390abe157801ca7ef1e0479c53f584a21f32451c8a30ef14fce437891aa7e3) (q (ReplayFast.packedGroup 6 0x2ecc5dc8b352c3a41440628370ad1702a4b1987330d5d514e1e4801b04a6253419b810d28a55a26b4387232c661abab43c58d0e3e1aaaadac7ef15be56d443956858d5e1acc39a8e10ad070fe4b40c1b502c159fe28f8bccacfb2ce46eb8b3eacf72cfc9fb8b92acf31e0c82c567796222e549808b52aceb2214165887eace70ffc1fd82f5053959c659d94bb1a3959be29287acac5b006c0b5962cacdb10b459b566b96462cbc5968ed9164959a642e8916a0a3440446f88e107fe0fe42d5846712b241429ead3d5179125ce0cb8972accf09dc26a4f0faca6108c7448f0eaccb14946a2529996762c945a784532531598e6848b22acc309541cd565f98b22eaab2ecbeb17254a360d0928c856b01fc0b580a30569596e79f8accacb32a0c598565789ae136c1ea8e4cacab466cac3565396b2114c59754f1a9e22c4ab28c3551661366e6738d9b015229fc7088587294d58560818acea9532df4b288b309c7b52a471e957597022cd48cb8b02a95355d458f4d9ba952366a06ac0d5008d52a6673844b2c2a1aaa6cdcce729521bcc6cd87930f8e112c35996250e6a1cc4b13964eaca3465c57f564f9c2e3d44b26cd6316ed592e3f6830d0fe559261d283bd15d5591e5a0964597ae2caab16d62d0109590e4218b2f1de22d12b1fc2a52c7e028ab20c2b50fdd58566738517089602040419614ac7f093c10e563d965e58ee1d28370ac73007450b563796fe3154580563584560872b19c0a72c6321ccb08562f9a3a2d12b16c869054a1fbab15c171014158a63799624ac4f5884af95625974a588eaed88feac43094c1c9839b079e555ab0fc91b2c1a1aaaa9fc44b2a7e1aaab09d4bd174558362f28e10ab372cdc22f8b1ea4d321749344d9b99ce584c6cd960d10c2217cacd560dac1a366ab0ecb4b1772586e21183feac330abc3f7561785521fcab0ac6b31dea00849db5613889629fab05ca7f0b0e029cb0886af039e1c8c06d960b29b958460b381712c160212b07c1c702e20e6c10d80a0a8d30e6c1c99469008d583622587ecac173f44050560996fe34245b755ff872a0e4c023825522b152e629386529b3752e4aff96090a2a156c67387230e3e2e9470885170d66020437995f929be24ec19d8d9aa9bf537c6b09544ac1352e428a96078f825442b01cba52c06240ab02cb4908d22ccab01cb2b08d22d02b00cb4917562ccc4268bd6abff339ca5455f7968211645aa55f1969211645ae5545968611645ab54b98f2652e4673915328ae112c39b87352a8952e628a855d0ab657dcaf8854f2bba1f043c994b91256454cafd88652bfb0cec45755fb8e6a1cdcad555f9803605daafbc7211252339c3ba54b9abea13fca5c55f596922ed458d8b3316ba0ebc2298f88abe31e4c8a987370e6a57c4a2b95f3813a45641cd55f18a2a15742a795dd09fe339c22586ab0e4252faaf2c45316a9576e421884d174d56c645e8ca0ab471c7c2f645138f621ef428947938f1e1e4aa98c30b060a0b9aa8bcb5714d71fe45ac479394d6576c3c984f90fe654845e284090d6a0744ad847938f2616ec28c855d2a62545caed84f709f229ac35b84ff2b4657c4af986ed2bca52dcafa847f003e1cbc2f655f597f610fc24f830b0cc61a9420855e5891e5794a5b55f3abba52daaf8c7932a2e1adc65055ef892a1cd400f55ed874a2caaaa0c2ab0fe5545e53595db09f213dca9895ed08a2550435a840917ca545aaa0ca6b2bb613e427b95312a8257b624a8497003e1cd443185ecabd71ed43e08512ab470744ad155e99e4646ac58a94b11659547e59a834d2a3d579e05f866aabcb1244331872f2bc70074aae55e18e62577460c8910abbf1cd44338ebaabbb1cc433155db8f2657663c78ce6abaf548415595d58fde1fcc2c68872aba707348ac55d187c2137aae7cba916322ebca7d8b30ab9b2cb43fc8b2eaa072ea458c8baf2a062d6aae5c83b1ae529ae3c78a6aab93560c5c055c79a3a2d1aae2c3af17fd567e011858f2b3d570e58e90bd1605570667f8b02ab7f1b7c04255799a3a55e446e55bd8c4a2dfaaddc34f23c156b605495acab732cec0808aecab6f0c4c48844bd897a12fc3be55b5843a028a9c0c92d270156ce58c8baf28ca2d6aad8c5eb003d3e265a48b331f122c6aad7cb4118a22d52a1ec313287956b605584a0ab57007cad4c01d29dd568e05481c91c221ad2535c79309fe112c673802314d61ad4ad19540ab4f0d04a9b55a588a2545aad1c6b70e6252daacfca6b0d695456a7088dca6bb35b45bf4ca1a9c223745d14a6b833207240bb47938f1e29ac9ae879308a2112ca8a92e50d56567c3f6890f0bd6007c65055a18f7a21caacfc313178a028a535c78f14d5567600d8ca09d933b2400d4a6ba6ba1e4c22595152b32566c53586aaab37112caa2559986261fb29aec78f26b932866508a4aaac73014ab186aaab2f006c2f192e4a8ab2d1c5d48bb528aa2ebaacacbad16e22ecc76c8b80ab272eac5998dfd163556465d68bb916e22ecc7168b9aab1f19b43318679017d56265a59589177155f65d4957d17694b2e9658b06ab1b2d1c5db868f1631479e25f91e6ab1724045a59589975a51545d95587972a2e4c59494fb162156165a482691771560e1348b3a8cb72deca69865aab032dc4abfcd85170155f65b68b971c5a2ebaabdd05d1459) (ReplayFast.packedGroup 6 0x9d427c844b0f1e1acc0118ef5032629fc94986f32a8a537c5d255458de6580cb039544ac0724ec38f84db0676007aaa2c7cb0686177626a83c92c050cc6aa288fe84eb048c27c86b302da17743c78a7f0f265a6439a801f28ae1f143e38509010a10fc19888f9121209d2b7fc83d1aa1456e8ad8370addb2d5c5c98a4f15f55a6609184f90f1e112cb42c6f32a7d582e0809336abd72dfc3129608aac70c0c173554b927a595aa71c439294d5356b668d6d16f5529e15196988f731bcc3dc53e79662117c5ad533f9ac23eea8d0cb67207f36145bb4fbb96d236145bc4275854609d41734d9b85a6102a2eec78f118516be151840a8a2b17742f588ae8a272d5c65a8b2c889729fc03e964b003d048e091844b0d55048e09188bd1b3640fc2898fbb14fe105409187930b5e468439a801d23c61e3c46396ff05c214543e18238a3c7248c70e51a18a261bcc99f87b98f1e58922d7cfbb25ca029453185af294e1ee4a99503f8a26048c6cd8793117a40fcab193e729a940fe7dd92e514fe478c39a91a1207e00728d0ca63294e285c3dcca1f004e1fe405187b910de284c41d89131ae64682a53c7b1142d478e7dd8a7f29c616bc20582ad003a1cbc38f878f23c516be7dd92e5143e285c9728a4b0f7216ba97fcd61162916be509954b0ab737f453945138246366c3c9855b294e301435586af281605cc20382e10a26231c48a45138b5e144c2c696970b5e144c2c680a325fd529e3c98d9b2e221e3c2259708a67f538c091455b9b361e4c2ad970b0d55156e3c98d9b1ca61e3c99f97088247048c6cd8793294e1e3c2ad95eb2bfa16bcb88970f2bf557ae3c787931b36048ca5397112e121e4c6cd933f294d156e3c98d9b0246529cb8886f32d0a156caf585af25ca1acc20387f110722174b76455bad0a1e4c6cd8123294e5c443c787cb0ab6582ab88d2c90d525bc2b05d5fd0b5e4fbcb05970fa3ea285ab05d5fd0d52104c15582b10fd6021421d81a1142e582cacb56858246366c3c98e53294e048c6cd87932d0a217499f87ecad0b1bccb42970b8b5e4f7aafdd5fd0d525bc4379841305560ac404281a12e1657ecacb570da67e5b52b85c02718ca292ab42d2e50fda365c52555fd8d66101c3f955fb839e036a8fac73702ea48b4acb4123a3ea1bcc091878f2a7f5ba45d254e7909a2c528fac1231b365c2c3c7879329aa0a9c20582e1174a5ba48fa823b2e0147d67a88ba529ce23f43d450e184a20e4c13e821c82475c2c3c78d9b0f265a140b9812323ea1f048708bd9003a2194156824f06720c528fac1231b365a140b9970b0f1e1e4c3e5855b23ea1cd4a9f9457003954feb42816d2bf60ab420594a9089e020c28b54a990ca24acafe51f58f26587a091cd9b2d0a05b40b9970b00421e3c3c984ff0f8e1f142ae855f0a9e5774b0f86f30e6a1c8400e82ad08161054a9f91f503fa03ccb138123028e52a46138af8ae17366c3c795631f765c269728a16a9ab1aac35785af02da0212811c2a72e02102c11d93f508725bf4a6a8c6520455bf6aa496fd2bb6240462c9707965a117c5ab56fd95ca29945548bad17725bf462c5705808e01241ce83a5073229caa53c6ab0b5e529ab81c6f328764abc65a80baa28b2f243189144ae030a9c10e56ff922a244c39a8f0710dd09d613a8314adfb5bf45d996f516bd5bf641e88fd1faa2d629e8d3d1165d5bee49d8ec6adf331e4b7bcb4d1a5e2c8a4b2ce8919ea1fe40c888810fbe1f84164878712c95bd62168e88ade7540c7928c5926032e9c5ab930116295bc61598412addf2cac5aa845f29cd5bb647f8a4aadd72ee45bf8bab29d62dbab74cf4d11fd5b9e4268d54adcb0074a958f07060622bab71cb931aaa2de2b70c01d04aa54aab6fcb5b29d2117c59856dd82e61c8c35656db81ba190aa95d52b0039539639094e4adb32174a4d56d7a5920294b6ac7ed2c9621ca225c78f08953bbe0558eeea9873d34b2351e3974a5304a614d9b9b361e3c28a87c30f7a478cb69cba504d22d02859cb4921662ec2b68c8430f593656b25807d1b29478e8f188bd1b35584e5898b5515062caaa97c34b05cd478e3c98d9b239213fc3c785170a2a54bc04080830aba1ef43e195dd2c26249c48a8913292a1cdc8f184d709b60f640fd5613ac265b149ae5613a392584ab67d4bb16fd5b365d886cd1729472649291c89b371e3c6cd56cb96ca2dd463c8b92ad9333ec59b56c7abba393c2f48534acfb108cb3e4dd796fe2ec45cc8dd716dd5b16470966d884659b2b61c8e111ba389c3fc8b4518a22d62b60c71d0d555afe7ed88fead7b2d0c58a8f7d16595a8e5d68b1d166a090cb514a03914e13724e6c84d0f0228bc6a688ff00860be42e881bd12d6280c4e6871508e601a402e8b0aad77062c25956b997562de401b8b92aa8b240c4269544ad6f02748ac8398ad6b3f9c32156b39d122cbab58cbb3175a2c74a7d8b34ad5f35345a156ad84d22d12b55c26916855aa606c8046ad4f413459f4f919f222d2ab52cbad2d471e04a8556a196921b3459f569f9fce5322b4ec45f166d5316a628bb6ac87590c47f569b96e259bc5c04281a35a0a0426d407d8b1a01f2b4cc33305cd5a5e15795b4ad2b0abc10e5275808e012493a407b8b1a01eab49c3b716bd5a4612a91aead1f210c013568d85ba1132828ce171696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37b676786b71e4a564cb9385132ac6237422888fd037a1e04b7b8a2f0ffe3534021851b0a46147c9e682f91aeb19b461e8ded0d16103420586a7052213f43f280470aea080c4f8895b002627ae9258ab481c7038c3d987b51aea27acb7d86190d5e05b471e808493d735d407187b30f6a5114b608c390ade1abc32484a30e8a0f94345866d01ee02fc4f5971b176d27ae4f58b1916da2bfc1dc804f22c127364e691aa93d70de4b8f91ab109a27343c088ff010e2b844f587dcaa330d346c854458ce607dc2ee49eb8f02353451787e5100217448bd871513d626c26bac0e30f661ed4b91940908a235d2a04d5191e4a5c9c5728a6515522eb458e96a516e22ee45c08fe716be5114893878113c609045ea916d1a1206c44b892f31a3535d6b7c940914ba2a8456e8bb517522d6ca8c8b7d08c6118481d91271aea2f52b7cd6a32d4a08ecb7c54099e4a5c9ca0496f9047635345bc8fbb11fa1edab7cc39307360f8c09f81370bb9502679297270a2623f4b8c87b72df22da45968b57281201a2b93d56b23562b5454c8a551faa2eaab91c0e30d5e05cc3d996c1187230143da866d0cc603dc33983e3023e1e44b91823b072610242479725843a45642c48046ae475c8c5db8d4d17515c8eb91971b963a2dc4b8d8b02ae473534b8fcb69162a2becb8dc0eb284552ce58d8bb516ba52cc59955d185c2113a071c6db0dbe02143da80e32ba238f671e845108fa5464af4951e9c7b0d0449d93f11c7a136c92e81ef22fa102caab82a705aa554c1cd55d18db61b7c04287b30f6a57443318c392e421e442a755d18db61b7c042834112764fc4b8d876b0ce611f4ae8546994e629b45098bd1875e52c2071c6db0dbe021415e86b70e8a1ecc3da8bd114c22a945708bab16362ee45b78b5d0f0221346b096eb0c9228bca4690eb2356147c2918a0508c6252c810912f01c619025e8c1230f6a1ecc36d86df010a1adc5e88c1328d2146c29b8539004a02acab182572e3e5c8c1cd80f7002d51a635b8c1311c2558c20a971f28d15c8eab196a3109a5be2a34d17d081605d4353817305aa13f420582a70546554c50f80a51436284ca3487810a4a35149574bd18f661b6c36f80850d6e2f4461c95632e465c7e228971eae475c84736ce6d11c15c8635a8175054e0a8c025853304e92f4636d86df010a1ed409186630cda1da43b386732e420734a1e849f22b2046c1c887912e022f44023572187c61adc8be81750d4e02fc1c984fd008e3484731571fa35644ee67d8b5e8f1f28bc5d44275803e05cc35a412384ea048c3c786b709fe52da2aec42d16b509d609185bb0f1e09d428c855d2276198aaa9d55304ad5c7677d8f90ae371b7c3b5876922920212b8ccb0d16f253e4592569f968e31445ad5685989a1da4aee56298eda136ab01cbb917622d746ee8b32abb3238446e9563085a29aaab8ccfb16b5558e67d8b569c7b24ec1a093f109b6135c0fb83e0982733ec5a747b798b21eb42928b688f27012c023866a8a9f0d049f882e684eb09d409186a50b761e4c71e871d0e621cbc39995630aba153c3db87c30cd24564a88957118262feaab8c6f1034a1032ab1c1230b761e3c28c54dfa7e2103a71ec275117a38f23dccd851671157e59c8b0b16462a0c5a64335967e31445a942758abe537c39881230f7209d419a86dd0de61adcb14850b2ac6588c5cd8d8d16e1558eb118bb2a9bf048c35b84ff296e0cd409187b90dba09d437986b709fe142ca6f55538612558aaa2cd8516d9537e6b68b7b16ea36345b043358abe0cd43c79684982710fc609433582461ee436e8bfb04ea1cd439b891d2aa6007c43283348f73157c09186b70f721e3c65054d5a6ba535467a96b88f73048c2dd87b90de206940cf855f04ea1a9437987931c7a1cc4399878f174a1034aa294dea0732a645c98b2d1d2a40e271ed6030f73048c35b84ff0e3a1ee4a5b4bc591fe2e923dcc2750abe1c842859571024616ec36f80850d4a1e4c8be455f84ea009401181230d461bcc2dd879309fe2f145f2807b2c9620e477a9715003e1cdc0e781c50f724edc03f82d705a61bc4b6a93b700fe3bac46084db0a3203cc2ae855f0f82051c12b839b1c791ee639b86f305562fec47f969e84eb5764091c12309f209d445e87b90d555c5e6b98b1a8cb753fc32d56ffa9c25bfc5d857158e5e1ccc00f48718bd621c277ac71f0e46007a3dcc7b9024613e477a844b2e2955ceab98b56ae2b1e3ca9a57138d9a2ca2b7fcbab16de5bfc5cc570f8d9a2e4a3dcc12309f2112c3c982751dea47243dc570b88160c0426b54a7a7e2529c04256678676136a77ac12309f2599c13a87bd0f62008c28c80811dea1acab33c2750f62048c27c844b14fe599cb4257098de65ba2b33c73523c6007a289c8ff109a144a13ac12309f209d4355553f8792599c67948a386860f2426a45dd91461dda13ac12309f2008c3c982750bba1acc53f844b252623e43c7953f2e121cd43988f510f8e589c70b964cae1358a4a9fc6f3123a54faab8c71d0de655c2a74cb4729d2017458c5571a67e55c2b4cc84d1f7517762ee87210e62580e27f878f297d5796af28b408bbb048c27c86b304ea29fc37987930f1e580c2ee8ba52c0f57dc48145dd80463bd40c992930f8e177449e82808bbb1bcc38f801f066e1772b01c7930246) (ReplayFast.packedGroup 6 0x6942d886f09827038c60995038de6588aa67c2910815304e07194cf182653760b994d5a2fa5372a67d5db1be1304e3c88c12a65f56fc2b04c1381c61f340918c13175e2ed45d49503299e5354a8f94dd02da0214997952b298f08ec5f5532f8c1215fc35594c72b7e146c298932eaa3f10e47319700a9ab5354a6e817502da29b404285830d5613f4adf851b0a5e4cbe5cb932f16f95356041807f22fa529c0ba8bd32991533e23e95ce98271f34aed81231be2533ca6e816d010a304c10194d5003a54acb7088ff05d208ec73194fd1e465bf420a88e12336240435b9587037a1854a8f867d0cde55ecb8c87110f5a35343d4804315aa2c5459688b7231e25d2a8fc775099e1ddaa6ad5db0c1215fc2e094c72b7e146c2988a2f2dc5304eaed8df129ba535460954dd802a1032a6ac2e90a7a576c0ba816d0146021427085970b061aac27e86b72b7e146c29794d50a0e275c517962312022b5454c8b9320f62de2609cc13056e3272a67d5db1be21f343768123010601fc8be81752a3e02ac15194a7081624fc47f841505ba0c5411d96fd2dc20124a6e94cf0f9a5bccaec919b03aa1adcabf85618ef615843bc54dd8a5e5374331551fabb637c48be817518260a9c10e801d081608ec20a8439127e23fca8f94cf2de657648cd81d50d6e1aac2ec877b2aff5974a6c551f9b3a14c4a6ec6770cde19b407b8d4d2dd9304e12b8bd3003e45648398a1f07361e046c792ae97a72f4c05240e38f6a1ecc07180352752304ca1d8b7129ba1bcc399957ea9bb00d49d4943b02e653748fc86af081a45f40d2949aa9bb1144248951e9827304c07187b30f6a1bcc9d496cb05560acc12b96eb0e461ccc75695eb082a4ea401a88e111fe1adc41c95fd2936161c21d861d29b95bae01a93a92d960acc155801f22b231dc41c959d0fda526c22886a9081a0e6c21d9702ad973ed43f7535d839a4d72a64c01b20e14d760d180da9827038c9d480350f661ed4a6496cb035205cc35786b50d6e161c2c78c1314c22b8458d8b6f16fe4d742928d650c4a005c7f7850101ba582491280f71586036ca6d87ad14c6054c41c8fd098271adc0b988e1082a4f7c208845109020aac4818cfb182656fc37f8b52ad97027400e801f22b2006ca178a13143614943128d090dfe45bcb6588390fde0aacb6fd5bf28155b2e48087ad08a2090cb52c39b14e55a8ea908e72ab7f1b6cadf54c98f665322b33c673292553263af8035275207640b986b51872198ca2cc66d02261a229d4d52106594c1698282328ebf00d43af84512a4224040ec8839039a1fb495bcc390cd91d7e19681d902e647e49d4917d29350cb64308f6683b3007c8ac875e81c70cb43d98b710f6a2eb40ec80e2a4b311f4a2c41d98de655fc58e8781291a2ee45548a6515ca1bcc38e872f0e662e6ca1d86cd11c223743a784151002075495b81af03b607645af8b0308fe46b41e5951e93d711fcb33432d865a038c37987b3267d1e3e21990f6865b1ecc07186f30e3a0cb2341c43311c10cb647f884d120623fc17e965b153229545d58b6917261b343418d0a853725c44d9832c81c71ecc3da80e305361e3cb7589eb2d462e6cb528b7117023f9c366847d0476149432b8cff01ee516458149eb93d62de45c986ff1f7527ae4268a2f1a9a5b2c92c88ff0ba25b3c5628a45161a2d843828fef0a3e2b0a3c7c29b0946038c3d987b507ca1e3c5728a6515522eb45cd8b1d16e22ee43c086cd1fde3a7447088dd291a105416887ff17de25a468d89c913d611f420582912d32253c7cb850129915a661118351047e08524f5cbb7163a0eeca8f8b3508ee0d3412181b907111e3e14d80e30f661ed44f58b19175237f4598847d17521e3c6a695e98a3608ec331945b0d1127ae14d80e30f661ed409189eb0d5630e4af486630cda045434455e981c61ecc3da959302460a6c4f586af0d5630e460286630cda1a2409c8791027e57a48d6841511c21b34a0455e982e611fc204825b2e4951162c480a4a573162400f49eb8d6e35d44f5944511c2105495c544594c22b845cc8bab16362dbc7f2884d145e35347f788ff0a3e1c1456152b988fa103420581750d4e51147318f6d07361a2407b92b90cc5511615b830901460e6ca2d84fd01ee4ae628d8a2f2e3d35d604192b893d71adcac988e12bd2114420a840d03321bc4041859708a21adc470841508162a2c20681730d4e05d44f582031cc654ac2e186b711ba238416894091aea2b5454c8a55165a3a5423784351fe935d622886b711c210542058291109a1e045178d4d11fe1f94021851b05f21c142758d74a8132c445c98dfd165127ae15b82e9014613f428d88dd11c20b445178ad51532295458a8b2d1726351474a8fe5086a3fbc3c2902a85371ed43d980e305365baca0489eb17355026a0496eb1bda496447e9698a4b33554b654dedad9e304a14dc0e30f661ed46f686ab0ade30e41f2866d0cc61a2408a829b1c7b2e6c5dc89eb946e2d7a14dd6df24b2564c28988fd037a5c1c3c096f7145e35343f287dd0086148c28f93cd05f20834162829b187a26c404c89eb12ad37b607187b30f6a048c35b8ded22762ee26f6c6b7128237b471e845124b255c45da52599e4a5c9a71ececf081a102c0cc86f1010616dca3f830d056e398c92c4ded9bda2c645d48dfd1661)) (q (ReplayFast.packedGroup 6 0x586402356eb95d25b9621195baad7b01744804f7586f228e455c8b392d7a20e442c87ef0fda163c61c96e50de61c744818b3f2d421d3c7ba88e1035e21aab72d4390cda283408e82aead7b2c1c1dd8b39157229f41bc88ff12021144b5e8b3f2dca2bb4b508f6d2d895b9638181bd0776013c83e8099139e28dc23956bd837a2ae453e86490d161d149338aed009e41f44bd8c570a46152283ec24120f9328e651904d0e3a5abc41c87ed1872198c3368673017e45368a686aead5f5b944804ca39c2e3c8c3248a7d15722c1c58f824317fe3fcc1c4846f01ee328c41c88570fda25ac2c78c39130619a461d866d2c321c745068689018204940844ca381ee23fc65187aca9d3013c2a3c5470a92168430349cd837a2b0a3c6c78d0245032607187b50f6603245db8b4b17722eb458e834f08460eec1b88c2f0c723472064c68b01922b845a48bab2a1a564c426874506f22732064d4e925960de434580c9209a34743a296af15622c5442689cd9ba62732b57c42300ba0eec8d58901120630ac6198ad51532261a064ca3915722ce45838b432d5e21348d58a2f11fe31e428d85d10a3e1bcc0de8b3b15860d4c3368c2f01ee0454064942315d94b2e96596bd109a46acb72cbd700ba2c12071c78b01c55b2e9f89440accb1fa420855fb920623fc42193d0abb3576c480559d88720b6616c840aaa071e043ef53e7a7ce2edaa58d59d16dd4b4624b8493092a006ca584bcf8b264b9253dc7b30f6a038c968879114f6114424a8493092e096cac390712a061cd45e74a7b8246454c39a87372bf629ec00e952b1c3a0ab4731892b082646b60b6844e94f71cd439885390e6e59948d6892b1c3a565c00f8a7aa35b105439087310de6113c0b68413056e0c248d6839b01ee35e46f6cded16fd46b63798fbb9f7657648d690b52d9d5996205840d056e05d4354960389fa028aafdc7210e621cd429c86f322fa05d435484fd14f60a9c10e951f081608ec20a8fbb0f021eacaecd2971bda2384292959d8d9a2d9253dca7b143e49e4a9c5587ab2e3012a81d445003e4abc8399159143e286c02587810bae599453d54b188a2125424b9070a88b51145ec5071a55e41c45e89072a5a31ed407186b70f224b44adf950312563b3c9ae8451092652ccaa48cfb161252c45905503ab7e3874aa595031d9e120c8a986a50e6e104c00e82b6aa07552c9ae84510926125ca949502aa971cd49be55039c3a0adc977841128d21a949be801ea6bb10343529152a5a3020c6ba87211252454c4888e1d08a2124c24b889310c65b946e0801f28d14a5e5b7852516fd46b64708b1b16661e046a24ef990c622ba071c8c101c509f6248848f003909e6209831502e60072071c12301c609e494b827d2046292c8d6807b1df254840e8943aa52f4b2415990390b0e16343f7822f010a21cc0b695212de109f613c80e304fa01ecb6a858f1df21144a9081d1003a567277cc07b2daa163c35185872bf65c3213ec27901c6048c77c9023235a09f453196d717620acc11785871086502c042890108a24a5a13ec12301c609e477c9023235a5b5c13e85870b1a0acc11787ef281602144399521252d46b60ba957f180a1ad4aeb95210b0e1634042935d003509f60919023014a028cb6b802710e6161c42187ef12020aac545845128160214adf827d0d6e06940cf8cfb235a29da77cd0391df22ec4421890108a255fc53190238b1e13f43f685e92da93be681c90231df140e696482b3043a16343f7831110e5408e0ba957f180a1ad422895210d6e1634480801b19f612047ed4ef99df2163496880a49df35b542c7804b0142028c02380272b6a19b442182ab14f6502c6aa95bf22dd09e607183e504f22ee45d68bb310761e04abb8a6515ca33d4744921b1df21f7c0c8859d12da26c48bd8bea9b7714bc27e427981c6576ca818df104f1329e9338aee98271abc355816d0b06021213cc27917521e040718baf176a1fe4aed934d081610547444281a4aa1aaa13cc79104f2304c3dd80e32bb61bb409194d502da05cc0428dbb0502087411d824f003a15fc35585b70bda146c3d6428182da02140b986ed055a101c10d801d0afe1aac35b95bf0b6e17b428d8281145e2eaa140d5db120224f4aec88e111ba33ec6798281086a10cca5a8e4d194e11bc0928a2f15aa40e26ddc16d010a05ccabf9023081610546dd8bab1762298c2c184fd212f146c6d34dbba12e36ec05150979b76286c0528027143e076476c942e9b77160c6dd502382da021415b840701460c042c186ab09fa1adcadf851b2a96576466ecbab1b4e2ec213ccc130f76038c0918231204645f40ba81732b0e1054203843905ba337413c8049212e580c12996caa12f576cb7582532d6e16246ddcdbb0d553376aed86ed062a5b2cb7592f10726425c02383cf0b12337409056eb92024f447449706ab0f45f40b9817508160a4415182d32d96561c9789097008e162435584fd0d6e35d4b90955724ba5762ac3c17302ea576cac388fead972eac5d88b6f1a4e298c76c858919ba2dfaac3d5db120206f4ac390bf2d962a6452a8a1f165a138400f93231cb6170c2c489750d56253c35b8feead971fe467a87e12b9f1adc2b786aaab0f2b6452c8b6b174e009c59787811a9a28bc270924b0a462f32abfc175180a45f420686b52b7e) (ReplayFast.packedGroup 6 0x28bc2938ac2a0172c4c6c78b2a9ec701ec4614dcd81ee04ca52bc11b0a5e012a1f3c7450d11045e4268b4280f7230403d40e3a70a2e9c5c98f6310fd032639186ae80f7045c6e687bb07ce2ee40718b4b01922ecc5548a6515ca56241a7807b22023b6c68e87f71006402c52b8839108e21143f782912c3a50e40da818517e1295e5b88b812d36295c751500b87920f3cab44fbda016542203dc0e30192045cac48dcd07ce2ee45a5878d1db634743fb86b7204601f46ca85872d161e4403d943b2a424bc26e6c11701c6032458e8bb916962ecc5db8aa914ca2b941a783bb08460dc407680e511be34744018639227a41621f3c0c9022e2ecc5dc80e316960f9c12f8b3506aa2edc554955f08460dc494491011a3a039431c894711750f9e071811701922edc34596b10f9e0f9a54fc6d70daa346a332c71d0cde19921f3cbb316962ee459a8b1d075e44041aa8bff08ca29945728d1d08463b6c6108c331006088c8249050822f0f9c6e687bb0f1a03245da80e3168e2ebc4218fbd247a438454f89011ba623fc2288b5b0de6531476d87f720461e441c992f127ea428c93a858d022e514a870cadd154229741ce83c916b611647ea4a9f9f7a373491e837907ce03245d7884301c62d1c3c689011ba623fc2288b5b0de63b74a748a9f21c249d2a74c58f20464c1c965c6b50332464291ec3e70192038ca2a4fbd87ce03245d7884301c62d1c5eb8b309b9b0f9c06480e304d22d1a4d7c10d008d25963c187a68cb72c1c5a194f9163d0f9e07180c907ce196c3dd958504d214f43dd89652d5a1e3451c8ab9108623fc379921b120211443c587911f7a26bcac18d55167e37341c9839b01ee391485185870b1a48f435b86d72d12456417486d522d548f6b628d0307962bb2851d6d51b2a1ad405486df247937368d7948f04aa57524d7c07b0aaf19b42ab866692cb5ab470b8f2304d229f455c8b07163e210c6c7824326463fcc47f878307121eb432885d1135d196e1f380c901c61e343e6896521461e2c3c890230f9a373422892f101ee01ec96588fd1086196a965c25f06f24b2c6e6845111fe1bcc68e86b70d5601f435785872c66589a03dc11b023a011cb4b858d00f6417a965caa515c22dbc5d88b7f108640ecb574dcd869e3732864c1990d69428e3c68b39168a210c3c587912046240447f84510de64bc407b8ea31676046c08e8a0d20be1634b4b4fbda60e408c35b8dfe92cb03243e6825f07ce038c4b28e171b9a5814234846b14f228d455a8b2f1646440442184231db634748f086d711fe16ac7a5896922d6315c4b090a29b9b24047de84231db61fdc856496581c6385c06487cd04be28e453e8ab916922ce45a28b1f10860e9447f921b1cb624049918ff308be259436b86d512da2fbc4dd8a272191259690d88431fde238446e8435100640ac4b4916b18ae253c3d384e90a8917f62928dcd1d450f9e07180c907ce1eec96585fd0f76576c47f86f31202374c22892f112ca535cab98d1d0d6e1abc9d080d9038e4a4c0c9953e92cb1144978846d08d61bcc345864927b2046c08e905f1872198c344874512ca2a945708bab16de25ec2918a2e92cb1144978811d0236347476d86b70d5e4e8494981932a7e545a2fed5db0d1628e453e8ab916922ce45a28b431db21fe447f887f2b1618042fe85f7037a259417a897aa5971a2c96595db2c02108c5eb96b316594f261d28b22a597576c53e8ab916922ce45a28b43163e3b643fc887f11fe562c30085f708e211bc4bd43e7abb61f34b5695852d564b2c1bc93c9209a0f9c337871d212e198a1f3d5852b921894ac58c2f07ce3a229e4d6ab2d5a1fe4aed8a3915722c1c3c0887f11fe562c0de8e8919ea52342d1886a8193038c0648bb916961ecc5b887b5163a2edc5548a6515ca41341a7842307764f241b88fcb2b8603949338fe7117645b4b3c53c9963a0eec5a58423069e2dc45548a6515ca3b8c59a82431f4230841b88fcb2b864cdc78f822301ba03dc7c881f7028e19cc5c08fe72a16463c8b6896887d305ac35740c981c6032440687b507d24f245da454792b627e42a353c9968e0d3c2118b1900ba42b61fc89011be70a446f943e981c6032440680350f661ed443b83e9279242b41bc868b29d229d45588b1b16162c342118d1d069e40ecb5788390fde0a44a1c83ff11fa424c0c28e3b025606cab57c525120201a43d6846b08da1e1496a54e9ad7a20e442b88590fde0a4402e8903069e0eec7b4943918620fe42008aa515c22dbc5bf8421036e14947fd8bf0a91f086c8d7543988460d3c1fc50ad8d165abc41c87ef05225abc7918857287229d45588b1b160a108c23490ad1de150e67918e1700ba0fe42118f88a79328e453e8ab916922ce45838b3b0776149481d943906f2523c41c88590fda163ca7b801725f2194c4ad896b11fa27e44c18fd5166e5bac9e494e8add70de40838aed01823b5cb0c8a0ca91f0eec81d852500d23a8c48088ff0f5a22dc3c181bb04822b0c04c80c3139e0dc42168472a87340ec29283bb157229f451c8e17163e2ffc7f98d4508de3dd64ba8ca38f0a463a1f4c68b0c92328c5528ae116922c6c5b7950d07d20eec3a28f8924ce2c040278901120630ac42c897b177a523a651cca31eea413438e92672dd65af441c87ed0b1e30e4a1c866d023a))) (q (q (ReplayFast.packedGroup 6 0x53496f9159091e4f7a71fce3f166e330458f576f9856261abb6cbfb103a1b84aeb94a4aed7116420b834f21595da630a95688aa7154c3bb576781323c4486557658bde2212bb1c59727bd5d86242962093fb01c44fe86d8a5ab240445d82f9041e4b52bafca2305095d765c8975b946e2d52611cbb116ba308c5a445538aa6198abaccaed15de31445805757a4122a8abaac6db0c2a1dd21f3c07b07ce2e92b2bc43d08fe595c2065753879211f41cc5751926223e426f81f118dd5d3e68d8d479f2e351c5f3574d86ba0d6c5f3574b801a0d6c10383f907fe115c0b055a785561042ac1d5832b4d3f1e0e88fc6ae8f4e540b69709861610329aac33b10c24d52b0ec80f006a587447c86b314fe57f4b2584452bf158764078587287d57a6413844311f1569eb0e880f010a23e40cb86aeab07209c47c843f00fe1abc9d082d7260e560c01a87ef0a6a224c430866d0ef61dd4afc81ed0d0d45be00f916eab174fc423f84da9deb1bcc6b0475f92f245ea1f3c07b0ebe5c243af8f631dea1f0403d958b2b4e2e745b38f4d152a2b447a8868b1a9a28bca7680691ac246acb23823b05f2146c2e88451037a57dc331945b07ce25eaad3c3e5173a2d9c7a68ad11ea21a2c6a68a2f1ac246ac17c85d10a3e28144d089a90d5634c42b7917b058a1f72ac5cf510d162fec36e82bd2b163d345ce94ed2986240462c87a708a257a4afb558b9ea20f945688f4d16ce2e745c8890118b21e9c6b0870305f2147c5028ff9934226a4775d17b1a611d7e3af8f631dea1f0403d8ff916ce3bac5a08f8b1de2240c6c28b55165611445bb83c90e5e1ccc9a896b69dd7203c091958b1dd6020404195691126526aac5cbfb0d465502817d3ef11f13fe63af8f63101e3bd43e0807b2b162d047c588ff16aa20e449883431ff223e4a9b86ab0b5a30da3afc07b0ebe2e827fcc6dd17f61b8440795a68ebf01ec7b186f3101e048c77a87c10ebe530436e892f2c3a23e47758c3716821abc5aa95f71ad305446c3475f96ce2a545688a510de6562c5a0875f17221c0c7fc86b717f635a415e88b50f061e14320863f0a0a5d1c4809093205e3d2a7fcc6f32b162d0440793071ff2114447e95f72e92591a7fcc34f0d5e05447fc8d8712622d526b4c6f32b162d043718d692e8e2404b2384512bee5d261e493451dba49d2ba3cbfb057a1b845c887050e062a54568880f04be21dc41c88fd10b202644dd832b2e8a2d54ad3d5a7006a1872ba2c417076e12b2ba1c34f167d5d065b086ff16c91d7e40786dd125e5a1c47c93070d5e14d40cb866d0ebe4e82b9fc0b701622b142928548aabb2534aae561d8c325872b9ec6470c7e03b46a1573b814a164ab9cc8dd1db65a82b9bc1930d5d5cce01a9733003950c60129430ae6b07cc343573390c25862b98cba3297a3472b97c6d5253d35a62c784fd1ad23c0ab96cd1d167d5cae0bb86ae855308ac15482e6ae530f540fb84deae4f347450657258b1e2a3ab91cb3918a22d32b8fc58725915c6e0d1808494df1b34537536daafe4db400d570d8b1e00d49d48274ae0705b435a5701a7520072b7ec16d0d5d5be69888b5aade7342c5cb548397f60d04a414ef59dea01ec5d056eb82ea55fc62584130e660ac400d56bda592394c2c393f0ad673f54510c461144158e611d8392abab124424794c8aa1731445a34dbb8b1e36ea997d3f127bd4b361ae8acea09302cc05a84b09deb575403d90490f964cbc40781232a2e3bd49664eeba7de203c47c889127be00d477596a32b164e7cb0c858f2b2e285a966c90308a24b3461b93df2a214b3622894a52bed3bd640781232a2e1b74497861b2b0623e4391871f186e542c43092cd1dea58e2b57c01b20e5545e40785870c2e1b842e054a5a7be5014a52550b915e1fbc18082dd06894cbeaea807b20921f2c29e887714a22b4454a8ba3265e2e44a5e8e391a16238447f8c950e9a0b4442c85a52a2d4cbe58988770e8a186cb0e96af16aa186cb0e8a9515a2294447f8c95120620e442c932f0e3a2ddc312950b0f3e194ab57ca9515a21f3c1e08f8b11fe2d0442b8859224e240c2288463179225c44d5898d27be105446f88e10daa201c113932d06ee03ac0f356ab93e61812b4dd3f11ce55a5ea028bfaac3b2044091961cad171b4c21888e0994f329c590532f8c3624ec997881322614cbe04281f5265d58ce1558084ac3b20442c386db0b812eee2188bbb11c1580602180410f555756379807b20921f2c46195832a22562e4079589055610fc5f292ef142e394c01a93a90822072400e558997f6502aac1c80f0dba24bc30d88f90ac21dd40ce867d0d5e1aac0df8587186e07e2ab4c5870b8154fe36a8d6d0b52237260ac4351829545e0388bef13f22f243028bbd0ea5542e6bc8d630c4a06e4066865306fe026456789cf06b611ca510d127144153e636b91d511c113b62e8864b09da14aaa74c93b28a707dc668504980f641245ce53f5887a23e29c2c67d247b06fc89ec19303f1428e30d866f0ee9412603d8f512092128c4268ad1152a2c4c47f8a2f291a37f4851504980f641243e550e1a2f61f92824d1ab08a228bc28d8d4d0476213447f86f31ea25bbc8248663072619dc1f150a3a35617440de805d1965414623e840aa09321345288ad116262ddc6b1862511fe0d4c63087131a9a) (ReplayFast.packedGroup 6 0x5cd65d1807b2aba1c84ad786b70d5e01ecac1955d2ece56bc35b87212a9624448a9889310ca0724a72877b00365cd40bb576982a2552c488915310ca11440e4950927695d9e3908c4d238257bcaf0954b10ca19bc0ec572390ca5b6624c8912ad1324448a988652bfb126c6935145869e0edc20b8fcf1176493c8a255ef8e6207340e482350d69560e03d891d125255766248ba2aa63088c68d88bb20ce352a624d4bd2b5d08d62ab92b6824701ec42e81231136203c11a93391891545e0fa877a989301ec89e87f712221cd49588c491a4d47d61ea84dc98933b6c9da42358246204c03d8c49046a1c84b6f423580f6048c44d8c491d5205b4916885d101e1fdc48887350e6e08d48fa801f0176349c00e8a6f250508d639b87350d6e3b3c351840d18361254af78234a5a3125478a80a29893048c40787f7114b2e8c16bcedb17aa2cda15ac2b502ed048e03d885d02461f0416b892b068622bc62488a528d21cd430e4c498102020cb6c48a590ba24ac45242d79892048c3e0807b10ba3d8c96895172a96244448987372e6654c447c87ef05ae4ebaa98cbfb0dc20cfc30e88aeaa2f01ec39086dd2b054b4603d885d1ec6470462481230f824b4488c939528d21bcc6c2546990ba2442968c07b10ba3d8c452444b8b1e112a7b1c07b123a230a624c1230f8201ec4619269123a217424a84972e664cca452c721122108d600d8a6319f629da091c07b0f96048c11a885d125644f4b9988a52862495caa5891308a2122ca344bf78e9a5cb2452c85d125644f4b9991310c22495c48984510916007ca344235a67201ea091c07b10ba08d409188c317f649a43f7939f2e664eba091c2350f96048c03d88a5123a545c5fd902e914b08d403d8bf72db205b403d8c49114a47d439b873510ba1fbc1588cf1803e285a624d733092e5bc25fbc07b10ba56fc7678bf72a964b444894bf780f62fdc04096d897ef01ec042816d114a24349ef48a580f6454c62492d0846b01ec42e807f1fa208d448e954b1222244c39b88a50d4623e416b8bf6914b5664aa6423580f633c4aae885d1fa208d422488a52a96244448987372a62007c764c01b1ec5229603d8cf11aea5574224885d1fa208d445282a51d921cd439b954c9d934c1c8a98f6327163b22aaec07b10ba4e42a34c01b28d14b5600d801f25a94e565b794b12e454cce24b91c11222552c37995ef00364b56a178d85143547063988910a27b123439b8916a2332dfcb678b4f18a22cea871ca0d18a229da7b1ca63141a29dc5378c509b2b5c8c5b74d5b821e011a678c85d2381250e1a78b4a8ebb015c1ea86770335154e56d8d7887cf211c43c90e3179101ee03d80731749026e0d681e680e73d8c03d83e70f8a14f43e3825f15a22a545cf884300e62e4404d8f51173a28bc5f58d612356473c38282f912b6279c27688bb06fa4b5204dc07b07ce1f1c3e28f63174201cc5c88b9f10862a545688a5104be1d7457c83bd0aa6128c04d89430fee206c5ee881d11024ccc0be8cf1168220ac7499767083e0b1c7024cf182fa1fdc44084a3077a2a545688a5102da502cb6586f316560d3490c92e12ece0b241639288928701ec1f387c71ec62e7c5d088430f8a01cc5c8875d0aa6026c2518af9077a2a545688a5104be048c4a18b41069e20ac7498d2b239e5d9c5fcc41f23c1250e8118cf11b29026e57c83bd152a2b4452886b70dc22fec61b82bd103a03ac04d8647168243748e789011f963d2a3aec07b07ce1f1c3e28f6300e62e7c42180570aa61d745ee81f1103a23fc37994c10cee35ecac496468ebb01ec1f387c70f8a3d8c5cf884300e62e442a9875d0aa62e7c42188ff173e210c37994c1260e19dc7c186ab19e2591a3aec3d50946015c0928a510d6e1b845fd8c37057a207419e82a902465dec5bb86771b76285c087977d029a5574b234553973e210c4a18b551ba62d0474c976d11f24e54afe4073973e210c54a8ad104be1a2c3a280731ea22e7447f8a2f17d646ac2e881bd05f225ec325913d185d01ce5cf884317f2154c5aa89330eba1fdc5ee8e9900e622040fa9647062e356a3aec9330dba048cbb4943e8aa71b745cf88431ba62d042a9881d18ee502a2a9c6dd02465da42a993ef0eba408c03e853a97f32e7c36e884300ae19f488c8b551ba62d04b44881b17ba20745fc81f328161bcc38e871f0e464ee4bb883cf16555a2636e81232ed24fbc3ae93df204601f4b4496a3093e499c29d578391723f2274ccbdd0dc63a62678c58719e15e06aa18b7c92c7258c4ee55bb875611746e44e9997f23a62a52cafb2b762d0a50cc71d1d6d154e0918a190aa533c603e8c3727be1204678513d869a4b523aed0232d1201f447c93df2d46575c00e95872b1201143ae87610ac933c661b88f927be5a8c25f80af2bae0074ac380452949286649997690cde23e49f78cf08aa7048c6dd97690e3a19bcb4486af227a154a04dc2ab17ca0cf415482ab2efa0b9c50c821f077a026abbfc3bd15d95df615592eeac830c2410d825ca94b08dc1428337098621cca529640aef71bfc7f08d650e9e061c56d57799e722cfaaaecf8303d65572bbbc17501495dd61d28b2ea2330f5402b86dd126607dc33e8cd50ac2446438f872325be52248ac577391721902bb7d76f12054e562c393ee9d3305b474c9394aee3)) (q (ReplayFast.packedGroup 6 0x5e3e6bc9785a5021c5aa7ad4f51b76155cad4811d29e729445688b9f16822d5484e8b2aa71701ec4aa892d1136048c9c554bf838607340a6538b923629445688b9f16822d54ad7909d0d6e2cac9839467093256a27ddc6b7271525565d1812312aa5384a7949559746048c3e2889b00f63eec43488390f8e5c3c98395a9168252fca5e853d12aa2382a5fc6af038e155a4aac427084a23744aa8ad1173e52fc401896913b2141c27484e30f4d5c3e35b92909f77048c44d8fbaae0353fc69e8b2ea93f161ca4f4fbb80f63eec48d4d5f8aae57749d0852f1abd565e246891aaaa3122c48d42a981421124115c22b043a09dc15455458392246aa9ac6b52c2e05c453152c7891612346935153867a1352887c3c909aa3ef60e083949f7725142458a7b891a56aa48cc48b2bde456244dc07b02462464496889b29c23d4453d8ba29ec753847a88a7b94f61aac2b78bf791be389c3ee883b168a4c445ac4a7b8d6e56ba48cc1232a6a226e091807b10ce163444d8aa30b7e1aaa44dc58d00f6219c3f648899a062dfa091c07b02461ecc53d8b6d11121bcc3989550911301ec0918919118229ec44d8bf71112230442e880d1ec52fde0918a7b00f62464aa5889b80f6230444d889117ee5c3c7b1d2c72e1a1fbca6482b327292fde44d88c1006a5c3a48cc12314f601ec48c87b30e622df437995449233048c4608a7b168e048c3d987b5163201ec7b1973516fa552c5fb8b31048659645ad8919299244f441c885d0f6d3d8e53d8bb5168e01ec494892b221e2e5a5fbcbf722a6126ca644bf78932454a53dc1230f6a1ecc03d8bf711823ef437987350e6e1cc439095972f0a29ec410882f02da3d8c96a8495081a10549f88fbaa5ab007496a55978f662034acb970125a95e16460970e9f7b048c5fb807b2f0a1ecc3da8fbd2e1e222653d888912215c3e44d8a7a9f7b217440692c72e1a1fbc01a82b31f7a4e54a17801b255e27dc01d8a1b1426274caf5c52504860ebc31280171a1206ec6a287ad116e1e148c78e970baa25d29cac4972afe02827decc0703b12fde09188c100f63ef439081230f661cc439b87350de657ac9ca970f11c223745fb97890fee17bca54507188a212242459070a72b4e546c291189f7b048c460807b1f7a454abb4c6af0ef657e60df81932bf15a2636696c49f7b048c3da807b1f7a5cd4a34976916922eac58d8b7f2d121e045538b32af1b1e04553576980f63ef4bb4578b8b621ad2bb4d54b1222219442e97690d5e1ad435b85b10b265b1424692b8af13108c9da4fbd82461ed403d889b125224ac44897891f7a29845528ae116ba2d245d58b1b173257d43c0948d0936126469385c32f0f0f046928fa11f9e3f2c1118ff49f7b01ec49484512f0e1adc7de96a0af13114401a95210fde0a44bc495fd2be95e26b6294392d415e1e03d892b2d895dc624a9456aedb1a948be5597a7523aa40b6922ca19316349ae90c917b5048e0918ba0ab07203ca905531923a51a2327c48d0916193a9aecea90069443e8878b5a9a472194489464faa96532215dc41d26220fe43fb9012824701ec0918f51057624acb9a8b77173a18946918ba30c9e30bc3908cd71656560c1aa87c11682120cacb4d2392563ce45a08483087a4d746918912a7ab385c6b1464f96ee2b44528892b172254c45a0848327aa2d9c3e08b132b2e1bcc39a87370c9e3d8c595464fa91a0ebc121864eab2f335c48b883920154f565688a51125631e42928839109e1eac48b92570de64f545955531952a2b44528892b220a565c5b387c116265db43799530954f0ebc1218355154d54c61dd8edb08460d3c7d08c210ffe54c41b8576d9626335c595900b075e090c41c8f1f2e7f114448b559795a2294463c85251072213c3d5959724ae2caaacbc355117618bc3188c0d179a1c0471d52b190ca4ac29eace3b21ae3032999d73f1581193e3d5864f185e1954678c35706b233c27b1c493281e4f4a678c105159d0aee03d8f632e6a0aec0918f512eda1bcc39a87370e42596c99987c1173a2c4c5aa8b9116ee52343128d7913c6194c29393d50d6e3874acb801d19e14f560f08a9514a252dc7f7874f0e9a06b42d093d4a66701ec7b1976d0e6e1cd415d97711c3a244c00e9332af0b124c8a95071803641c2bb6c07b1ec60aec8a984972a965dc448857358e625e14b9a570fa9623614b67558396ce2ddc59585250c4a01e4a72c7ab070222ea223d70f17550aee091807b2b06539415d87210dba111a15dc07b02460aec398964d9ea222565a0834f2c990aee03d958329ca3044bb697850246111c5fd82bd0f823d4448891531072219444a845105763c9451c8a7d15722d0c59b8b3f16764ed4a7b8b0723ae06a44f1948d21d63fd2bc2d1c10aae552c8a988652ba55db603d958302463d44b9a976d0de65dec81f954316c15dee59d8b3929ee3422bb8c8652b555db603d95830f965394091844717f60cfc15d8b40ae6f2d9c0348b768577111c5fd88272a9624448a988650dc61b845fd973703921ad42c98025057623dc173821f2ecf34945aa5737abf2007c6af4447aa9624448a9888910ca23e422386ab273e4ae42c957358e624704aa5915310ca57bc0ec54e5ab0601ecaae87212e6a1f04a7286b72b5e57d4b44d54b2d11539630d87210ac2539433e97370401) (q (ReplayFast.packedGroup 6 0xc1c224842305ce56fc3558c392bba19cca528e891e032d64ab38afc9baf543c6eb8f891b424572703c911123624b42288dd719570d3cabc94291955375e5a28b431b2b5bd459b4bf38bd2179427e80a4978f1fe477b434b925a335a154c673023d09de11a874505021e34091807b05521f346ca878b0f222f1c41c88691c0e09dc5d88a6115c22d2458d8d2703521a1475183bb069e0af45ae83271eca105c7e48881096616948f08bf284ef21a441c8dd70d0a0af4751834b1e4a112417387eb291e1aac8ca86b50d6e567c0e3839b1c2e09dc94c4ea3925a4aca6ebc01f276a006c00e942f2f1241cc4fb803b004e274c1dd8edb24f20dc46b1880301ca03b4b3c4277ac5e42fc46e880311c23c8c21182769b2b219c2c6941d2b7e1aaa154c281046a1e3403d825f0f761e2c48c8bc7107221a41548a61154a2b845a48b6f1a4e1a1478082bd0a722dfc549852500d254d47fd87ad0f0a1e0c3f5823b2c6a02840608be7128e410c68d42a980f62f1c43482810f1624643dd8123046a1e346eb86850106187c7808539152646543f58d950d5e5da40b8892d055136565e3807b05021e2c09182350f7624644348dd70d0a1e3478085391526465441c86b7231e2454496876f0d4e074c07b8d9511c23a8c2118b3aa32b1ad4b0b962aa31f1234b624f01abde31347808c390d6a1aac0e38fd18ed231c2780c66d2d0a46526ebc01f15be45649da978903b2006c00e94a3069e0dc4a1789f70076009c4e98d6301ca03b476d87850f063606402880317c12f1e03d82810f16246411a891112361fb43f7892d2a42161c2c782911b022d246938955069e584434281cd1e0255247e88371178e02826c0c07b123611446eb95ef2c221a140e686af1fa21adc0508d1d01b6360459d4dd7a8724ed248cc8671d891a16adf81530d5508d6140812300f6246411a878b0f22375c3e692cb1b4221bc48a80a7061a0c441838f07128a463c48a85570a76011c82f852f0ade160caee93c50cee0e4c25c839d05ce0214342817d17622a945708b4916362eac5808ef7069e30bc6c887fb158d4b2e7c4918f8d0a443e5bf86252a0d375e1408235123220e4091807b0f76375c7c48da110de2454188894519e6385c3428bb114c22a945708b4917322dbc5d58b33209e18043c083a51cb659d445d8fcb1a853e262f493c29baf535cbcc95788d0b55e435b96cd088e1aac3fc8eba8a7703646fa86b50b621aba11ac91910720a043c6812300f6219c43482350f761e448128e071bae14ec342918f16fe29845528ae116922e646938b1b0352443c31283bb1c2e2ccc7c482431b1e11941c481032ca9463e4348867107259c43dc910f04b6463c35b86ab0d5e1fac0b89790a31f3c8c70b962f11c2237485f82d11006347413bcc5314fa2c1c58f90eb1ac6475413b510f89363b5ca1646858d0a4fe2703cdbb0aae45640e38119023a011c35a825b0fd608726ebd3071b9335d470347b9803e5e4a13bd18f12d108d648c807b10d2219c41c828102461f3412f823504ee2dfc6eb8d2716de2ccc751849b28e909de140878d123201ec433886902461f3411a853915261e2c31188392f265164b3882770d6e52c435586af2ad214943f5816702e21eb404280a1047658d213bd67126662384b17972d082a31ec13b967d1a3a00c470b8b390f722c7c28086fd074a17f46e44277891a4cd413b910e846b4b2c0ec8d750d561abc0e38234a8eb03dc9785459928a5b147dd8914a59701ec0ec95ef1c0e14d4a2c96c69c0f163c98392cb28612466140812300f6226c703891928ea1eeca7e54758246381c5d88919175620ec3c08b4900f6226c599835517322a9453087cd16de097c3008911117625143149675110a2fac72d84a31a8e0bb4a3a4ebb8ade3bda48cce0700f6048c44d8b3312322c6c1d782430f9a2d241aa8b9915c22a945308ebb17fe2dfc23384650c4a0e2408188bb2cab1e0c3c2894b159e41ec32949199c0e01ec091889b16660a0412f87bb2f1a24646ebcb6f16fe14945d88b990c022b845528a61002e041408081031bae15246c2850100a21bf45e6895d1e6a1eaa703c07b0246226c14097970f76381c32d84232ca941c629895dc8cb7196c5a2883b1685381e14097970f7601ec091889b1c0e244448d8945091a41c2703c58d0fea1fb414887f71c0e237435b96a12e261ab41aa815108013aee48c8531204a3aeabccd6cd29625b3c76c8446af2f048cbcb95790d6e5b3422386ab0ff220ec2b780e2af2f0a043c6812300f65e3448c853915261e2c488891b2a4225142469792af2b5864b1680a2af27007400d8a6f2e4d246603d891112322512bc6c58d0f161fb277bc7811ded53ce5bd8ba7165e5e3458b49199c9e2464af7848b0aae0762a0ec58d151d226ea0e891a85032e8c03d812311365e4c140979529e624541898a7aaf2b245418995a9a89e126cad4428190ce1794a708280a7174e2c48a55fd922a0c4cafe57939136244403d5791843a0282a7ac58d15454ece2938c0ca7170c4caf7855718324f0c8ac489b91362e8a7b1c35527652556a3384991a4d226e03d8955125a048c7b1807b12aa24b444d81230f8a1f1c9c5890b10d21d1447d868b29ea53cc5288ad1173e2d045bb8b552b5e440431291270daa1adc0389307141256a40d492f101ee) (ReplayFast.packedGroup 6 0x5b1c3e1855f2ad24f0cb7994b72df25bfeb878ba2adf34d7cb43861eade72e745cf8b671db22ddaab4c22b2d8e1f0cab488cd277d585eb0b9591297a5bfab63c55f2da55a7e5d2967dabba591ab3cc6af0d5630e4ac75655973e53cea798ba4ac9f52dc35796870c3e5da40539760ac5b09a45d2562bad5a2ecab0bd4e12b222374b7f5611861e0972af7cbb110862ee2aeecb9f10862e92444c8891601565e2df8836aad31ec45d255679702340c5815565ac262d02aabd64717495546aed883b175954d611593bf11a61f32a83c01d2a9d54169df88d3122a1f3448895ef1d020c4c0ec54f390862d046e98b54a96f161c36d86aaa8b3249c48a89110916123443395aaa27b249c66b47b1a8b22d9a2afc22b0f62157c65c8ba5227a08ac3d88ba2a27b08ac3de913d27861ec43df8a51152a2b445a08b13069e108c85e8af90bba2d54afb83b31fa917762ee8a03926a1ef43df8ee307b207dc33f814d0efa4b7c0e68a028bbb0f343de87bf1dc607dc33f814d029e177408686df01e5529610b8048a9471894586548fad425b129dfd3bf0ccd44f611587b10abe32e4a47455f84561ec489e855f291f1efca885475974a51665bb94c11b0944f611587b10abe1ef49e1913ca8534a4c6e953f98046047a9e1c67118e24efe3318c3927154a4e5c0884d16f144f6a768ba49d772da44268b7094f73d345d2455f8456248c48888652a965cd448a87b114f656a42af4a6daa26513ca77455f8f6220e47a887bf0f7a157c41c97188abf01a42af42db85b60b8426d47cd92224efc48a463b8c321b6c7634235a8f644f2115c07b024608d431d822b175e2ea453687cd0f762db475d8baf17522ed43fc957d2526244462693bf9f123682949cb47125a5be27e8d6c127163f4275dc83b18f22df23e6c123046a2ebc1158ba914da2ed43fc807b0f9a4a4c2ab8ebb27171aac9df86b4a5272ebc5be8ba9176a1fe45a395050c4a4a4cb7943ad82020eb41c45293869647a45984a6d918218ea173c23105cd08ae31d88c1046a2ed403d822b25262f6c536886929923a8c9bccb970d9a571a949c2350d6e571c5da4a6d846a18ec115807b2f1a29b4acb94c894db554403d422b8c7608d4091807b2526219c43494c926f24c1c35786ab02e2059c2c387e70fd629b4042822f089208aca975293846a2d6c5da8b4700f64de49838bdb0d5e1aac2c393110fee4a4a9bcc235176a1adcb4f52cb9242245294cc4531da14a4eb089795299118ee11a8ba0856b122c24694c8846b048c03d8235056a2254460863aa3bb53fc9fb8ba6a32b34945ab518f962a1e04aa18b0c9abf2cfc59b8a4f15d923de2f28592912b476c36e891f11ed18ee09187c5056a08d403d88950c7624849c5964c91ef1aac2f28da1122918ee09182b5112a51ec3e288f70c761abc35585e5231e593a31dc8f702460ad444a947b0f8a08d403d86b70dc21b8c6af863b1681357e7c48d5e91ef048c15a889528f61f1c3e288f70d5e1aac2f28da110de58842ab911d822a03dc5c88af9149e2d52612cb9516b2293c57e4895846a01ec488892111d61abc0a88895184a44745a0518f8aae4e8406c8081278a14bc2c9489580f608d448888eb0d561abc48d939f1242048c15a8f510f8a410c95c88950aae046c1c893a1008e01fc15c821d043e5d9c5a050a796ae0eac59650739ac62d3a612cb411c2e309231dce17296e55245aa84170c7537d605495648c773d441b8863b1e71357e2ab8d5f0cee37d408f50438932246a15ac23502460ad446087c68ac302ec69293b4856b08d4460823500f60ad443388690ac2248453d89148ac301ec15a886910ce08d447b86af260e1aac0a885870fce1fac8218b410ac24e7c11588ed1229158605d85611b0d08ae0b38171010a08ac0505043a0862b7c00d915925260e6c48588f8a0874e7c0e392f091ef08d403d8bfb11d623cc47b8915050311441408b40984b196c1fd42eb895a12bc17581ab1849381e67f8aea9baf248448842b5846a01ec488891b11d623a485386af260e2f6c9cf87ef0b0e58b4b0c82b48f230d4c6b1465babca2caa2b0c0bb08a64aba140cb55069e349420b9745043e0fe418b937884ef105c5ac4235824601ec11a874504ee0a043e6853d0ac22ec45308aa515c22d2458d8bab29fa20ec3c0834b16ba0f041938f651102369ca4685a50ffa171c30189f313ea25c45f7845723b9158611a812305021f3413b807b0cb61e4441c947b0ac255e476d86b70d561abc2f281511b4221bc56f8e070736375c9d09557032619f43bb85ef1e1e1fe4a7f93f69e1f2e9c58a8f6516ad158632d892d06964e2ca7995790d6e158421181f71d125292703cedb0846385cae68f0f07f5375e337855724ce577408d83e30a5e3d040254791a086246a32dc65b168a2c1c5a1834b10761fe46b98b36850309dc11a8281024601ec3dd8791176229845528ae116922dbc5d58ed910761e041a78b7f117618a48278da70a3657749e086730ade2c043f28ef7077a34ac16282992e9d1e4614087bb04ee08d4091807b1c0e375c3c8892d122a410e2288caa8f2301ec091823504ee0a043dd878b0f22381c8218dd7089241ccb358cab08a655ca839d47b20e617946d0886f2c4e0c3418386af05ce56fa839c6ab0d6e55e2821cdd71f123684437915d061a))))) (q (q (q (ReplayFast.packedGroup 6 0x3fbc15e8be2af6b0cf41188ae6af6724b446f87f712320ad448a409f81d6315404f8374aed75dacbd8c8d927c95ebe33e81ed0ef15dae1d4979f176a5dac5ad57ad8a1e0212bb5c3a90f022ea45a38aa115ba2974bb58baf224e1e143c19101082e0d3cbd5ccfb0daa5ea2bb5c3a917422d1cbd1880d2f4e5dac5db4ebd8cfa186c75e57a99a3625a45f3899d01ca0dc41ba83b304515e9e4949468af4b115c6c357a387525e86bd08b46af372f9c4c689d52f3616843008506af432e8446094f3172d5e7e1d49781168d324630b8c90ae1703b43678640acaf03b4320496790aa259a962d1012589549647d9524a6e707449b9540d8c4e503291bc353246d554643b9550a9430e1c0828103294145160209144930f17544c340d3a042034a7e9d0bf1fa5445605b91148ee724ec3b9536d82ea4db2954c0b5255121b6021886cac430cdcb2b405d91f60172501ca0311a90a6e05a829aac1f11fcb854195838e0652a30c0a72c414f3e0e4960ea6e7029ca3052d38fd24b4a932c93b26e5341e49b926498fb341c63e535584864f3a5fac2b317e9091e3c282468ecb1d949aa50c98e6a4322b8ec48719e55bf637196fc8a9f020c2a7548d8f02523298ecd0726394f0639893c0a6e324ec9b852378c5648dab0ec9312c394b4643492d09d471cb475156998f0a5a62b0dc34f2c35567eacf9306a7ff1cb49ff5489879252228a7c673229d517e393945ea34f186c8d350ab877642aaaf4c3e52e39522e49895e8a3b71c848ed53a78e4e522a95dc0ab274d482e2cd920aa52b06fc95d44f989f24a5295ec2e525795e765f78d1b1792091c5f34ae787aa2b9abcdc62519fe1d343aa870103c952e668d8ff517ce1c04a5c5799a1ba141abcbc2c7059e34d43a588869f9b115c7e65795816602d425957938e025e460ed874e848f211c12387a8ae6b211c92687a8ae1f21145e456f391fe5b4e3cf8d62ad3f21441258c58acab30bc5ab564f91822ddab16cd6311823d4201ac80d00695596ba19538a9e740cc5da4ab3869e2acc20b91e117690ea645e83a8a8b33d4445d533d8cce4cf43364db98a3636e27aad4ff16f62bf4a6c8f54906316cc4184a578cea199c52b8662a78722cc75f861c875322fc1d4536592222454aa588652739479e56f828c9a9718c46a551c581c22f9a8c0c68126c933be33f8ceea2cb149c61a4fbb8c062212677c3db11ad305e20b834f22812bae4238ab69537592c09687f287530ea45d141c1926a186c0e088d6897b24d433d88d71f76305a1d4d76904562bac1d48671097a2a6c49c88d707ae5b4a54dd769075212f45759654897b19c43338ed3124a34021d4caeb2ed208ac1d48939168212f454d913d2de65c3cb27962c95372ddc5b38525173e5a7c6d39459173912f649c867b097a235c5d283d704d1235649c867f07b2235a25ec9390cf6235c1ec83d700b247246778ea30916479c25e85690c1e007c67343a995d65da45cf8b77153619ec1d48b2b11aa2494a7943a98cfe2be45aa8b4106aa57941d491c495372bacbb48a9b124a595254dcb4116aa107411588d715360e745a08b2b2aca0d54af283db2301235657596552ed2472446a891095d72bac1ce93c3079a0f6470b8b4122ca2be29e1caeb2ed224d411597350ce2199c9e1861b03833eec3be8775033e07040fc573596822bacb9a842315370f441bc8a9b21722c4ab9acb4115d62d54595845306aa5cd41ed8a8316255cd61ce918116ed471633f918198022be27ddc9350c3633443ba81432389305e49a861b0efa1dd40cf95bf03f202a40539181116622c4409887495d72d04bb4822b126a235c575867f0cf6016c3b98423069e2be485e8b128ee70d0c146828f042e4f6c11b84df05c61dca575d76915d608ac49a88d70cfe305c5288a9515a22d5457c8ba508b25cd260bc935239232e460b954b0932126cb954efb96ce189469b4aebaed208ac5754cf788a60ea41aa8c0095d724d446b867f1c2e3eec67b9791166a2bac5908a35156a29e477d9734af230e7c1d18aee99ef108c6188cf716062bbc5388aad1df63f527ddd1c9182e219424e8fbb1a3942361aa8b21211a2baa9cec675273a0762bc6c49b285d5cae00d801f20be23dc04085b12e555da65c88ba325231b3494857678d02015c7e290250ad95d8669e8b28ae9f0e7c7ea5735876a3f52b8cc45107f55c06b628b48adf35cb45cc56c787ae5442ab4ced116b955766818aeca81350245cd5535aa0a54d437855058b7e5412a9ac1a5033e137aa82c5b71165155e7688af8845708ac45e8556a8cb3d2c4804557845622fc2ab4a6d961a2d3ca328b7891a7244443395fc8abf24e433f81f707b24f2c05492de8aaf157c115956911a629b4a8287c30aae19d43318d01124e5592a82d505045529b6469956914da08ac3e18e1716ee18946178b9d28b25592624d701168929b65d1855f11a6385cab4822b173e2d045b38b2b16ee14942118da7173a51645aa839f189247244928df5122221a424e81c3279619fc67b8af891a755a4115855f227a234caae91c9124a114448888d50f862e7c5a08b131eb62d5246ac49b09322e7c5b38b770a4a369c5ce886714d9234e11588d30aae19d408d811d0cc614c42978d0122b21e4c46a84991e81234e1159535277e234c48a8f2f1d02126c0ec55698456) (ReplayFast.packedGroup 6 0x537a7e2c19b1f8a578cbae96792fb2408c50b9837add605d4240847f18960762c1ac6f102da1ad499e858f008d578ebae847d117a066c1e68c8b023a3b741c98f6b117e578c39786612d6e2b7caff830306123d9c205841327e21aa472684fd09ba142449b9616abc7578cbae847d117a22fc1e6819b1ed6322c08e983717460e4cc1a94d51c9a585c49b84d930731054c1358378cea295c6ce8f41003960d699780830b0e502c2df92c9235d578e0cd975d079a322c08e847d1dba0e4caf18f9b268a027493a85890a661ad4355816d117a1bc42db85bb0b7e17b454986ed126e0d0c3df88b29b6704541e98db2b0670ce4129828c9b6736cc7b55831a09a4ed2b84d709082148be2c7971510c248bac17c48f065960b645988a9060e0d12c15c6f30a25556633a83d12bc655647cd8d9d305304748ac4e519dfe047c7285827a97a2382c0bd58f0d6947be59591ef15f15566af183d107d619b499e839504a21ad424880af02ea5562af1c3d11f36605caf1582593f21812c0bc3d11f36605ac11c6290c8e608603889dd0a0d607e11d821f051160663318667302a14c4c0c46218cc6199c61c98128b6b33ec59945698ad615a42da8620ad3b0e1c7ac969cb03b2cfc5a98af7082e45021a4c09d0691606e45f9616b03302fc852c6b5214a1aba6e6cdcd0cd9605e39787330cbe02741f555e38e5e1cccaf14f9b891e3e6a699c39f1a656056331866709f6604e05f86b4b023123c24895aab01b40e4b51980785c208e2bfad7d90d5e1aac0b9858d25a60762bedc31310e55f1e3318c390d555ef6183828cae3f102ca3ac2e5089d332608a8cc89ddf23c49f7858725c936ce0578396846b137426b819d03f5066ebe1975d033624dc43b88c500e608d424197bd2a962454bf686f3142a36148cb8a1b2f7e5fd211ac2352eba066c45f8db30c4a5c7cc084db3918a01ccbae819b046a36cc45f97c728ea2d926d9c47d079a0e541c997bf01725354209917d1dde36cabe3c235117e2e74b738ba4846b22fc5c8975d033622fc11a971f96562e9437f919715f25efc8d04235aeba2314039847d079a0e4c1ca932f0102020c408971f293646bca4087bf2f8e47e20cdc8bf2eba2314039819b301a249c2418915046a244c39a8adf10de601c18688bd0c4a5f6cc08cb9323ee2ca2bedd4e109063e7c20584152545066e45f975d118a01cc45e980d124e120c48a97db245a5fb43799805003e456450a801b1b0a465c0228a1b253a0f64340819ab01b22fc5d2980d1721603e07b8fe0b01b319c5cf580babde23fac04c58d0d65601e1e68e86a72b60149ca942e9b5b36b41c255cb96aa2c4cae58b9cae2f2d74b8b8bb0b00b48b400e95292fc9600ea4f8084b0030c2414357ff810201fc4194e03aa96349a50ac09d22b2380c957485b9e7e1d342e58a1510b55ff68be82b6aff718046d58884afe7340c62a80fb2fe525962938964aff3257468d8053044e09c24b1c05512c6141abfbc7f70ff22e4c916891925a245babfacafd23c6248caa597ed25395fce3658f3aafe3116c56757ef82da104abf6c7372fd7125c48a575d917e5d72bf4c34d08be0e7ca5057e7863e2202968c4972fc948b6968817524595f960b996f127295f8e24a954ca72b029c39b97df27295f8624a849701755f7e2c78274a5a321a415892d12fbb163c3fa57db8e6a00e42c6886717b21ad46ba959708121fc2baed75d1f3d5f666ba9596afaf12544348f66afab240c47f845110723c52ba7c45f2e9d5f366b08b92ae0713fc6b6535d8b1a5c0c9ae57bb869a358ab0ac0a702e61abc35a85b11d9e35d4378841103464db4b0a8593004a0adab0ac58f05660282aa6d529092e5532709c1052c29348e33f92de8c9f24ac327954b1c260ad4691464f9256193c48a57a1851e0a2c181825caf0330345f554ab89325eea04fd311295501ce04f86f32c0e2d1cbd087230e3e1c84a648bb700e65f34bc0878117422ea4be98c65175d5f4e49d833b101a218445557cdac0e027cbd08721168e1bcc5db8f8b16b55e86b0397a0af93421c94d865304922b3ab98c3cf2899560eac19456ac0f027cb9897a30e421c7c39186f32c0e412cbe489390cf65f3413497d187ae3922b03c6f30e42412c45f9606a2ff19ec8bf57cdaf9a1ef433d861b24e25f3e02c92d6af9b24e446a81f707b219fcbdf87bf1dc64b7c0a7814d021a4564079833b090a4a323b9c3d70ee649c2665c9350f7a186c66557cb96aa450457c5731917a5cc4bd157c9917e4682b98c8bf2e615f1e49b83d706863b043a081d11d055f164608b7eaf8722fc5bb4e259162389445557c18036007c00e88bf142d37be2458deeaf7f0f643408a5eace359c45bf57bd89165eee4918d22af7302e41ca57b78c720dc250dc01b003e007450d57b3a53a3cbc57d57a7901a5482a47c8d9291d5e8e45f8b40af3f31445a7576b8c5e22ea856d3370c771e8c32b409f875208acbd1976b2f3e027c5d78b4717421e044608bb517522df431d8bb7215a1fdc76d50ad88462b7452e834f1542317c85688df182a486c4018f4a8c772d1c21197b2813f2e843c08ba92f4e2edc406893b168e23045da84230f0a1e0c1a78b7d0c4a2a8456e8a5d013e2bfca298b6d0c7645b481d8be3260e14443ce821f06ea03944a5909321592f8e35b95bf0c82)) (q (ReplayFast.packedGroup 6 0x127c3918173240a156c34255cbaa42575c24f95bf0e46502aad1cbb92bde2402535c8dd19f629aaac8c60f0a5a4ae4ad1558f97a6142c05255358e460f5aa7ad57f01562324051949daa5650de54597ef2ba15086309871f11620d0426095bf0ef5502694e942f14364abcb57810101d60e8ca10539d9ea22ddc312936b9b162caa9b2ce7d105d280e50187231a451dce49a87bf0ee633bc02d53538172104a99ecb0916ae37f459052d596c23aec3db52918de61c7c39192d4a4e30d1416982dd08150b663098ebf0eea56fc95e82d8a45f0b8c11b51e78b5e0212859c3051161408e40693a89827301415682a31826028a682c0bb285e50ec9578d0525390cce199958a9f8b24e446a83d903ee19fc96f8efb8f920a0c26e4d2387b207dc6914eed855646443f94e5187a20fac05783949b672cac68ccb771df62be263ec62516492fd636d93f11496120423f95ab178b1144a7a8a77907224045d24a4bab7e5df4729881094270d349a94937980a1aacb43940b102200745fa96a305c240e2466ca6314e6274c01d8a7713ee5d3c52548c98b1e4c1cadf92bd2a81231e22f8b549023285c2c793070db614645518a9317e614e233acbbd095d156eaeb82ab257a10421ebc23502e655fcb7880a0846b029c05497de819305cc248917d2b7e03220cdd4e12b962e7a07ac19b01ea1cc41d4919f117a08d41eb892326ca578448a42358e6222f463e855b1192470448a84950926306411a939c8ab702a460384972fca51ea1ebc0a92c2908d62f2981681eb066cbae80f507521bcc3978733117a0f5c33a8235126e1ef44089271306255b4826833b2d4e5a845838b1f1bfa2d0c430936a846b22fc45e86f32d8e56ac11a8b912c862d2c8198bb8846b19d46d98485072a0e4c3308253060601642b488c704690f5e45f819b01ea0ea4399872f2eba156ca88893707ae49c41a187bf0cf2389402d91e6902324dc1e68db304ea0274a1b455b917e22f40cd80f507521ccc397975d2d8e56acb0b855b090a3b741c995ff06120c44bee455b97224a448598bb8899f03ac1ba42758676121411a425986221fd207ad75d0336578c26788bd1022096433a855b0e5e1ccc45f8275126e5efc3de805901ea394400e82ad08fe0cec20593f10872408c74240f58e661cbc011817500363464b84866101e909d6a0494e11a1609d22adc19b04b219d445e8811099e578cbae98190cc6199cbdf8113117e14c4297853b22b2538450b847f055a102c20a88df04eb564c5dc4259902222f426795e32eba066c77182750de61cbc3998eed126e22fc7e282590ab6008cb8a847f0676284c18a8e25119a233cb0784dd27e210ec20381fb0b0603cc0a586b30cc25272509c8391789156e29a8a130ab53f165d1801d08fe0ab4c1c840a942724dc0ba801b2e1211fc19d843b08260c3471288cd119e19a426e810f03f5156e5258a130ab6287a776d6232b2109d645e84cf2bc65d740cd96791aea22fc11c827500423bb4240847f04b6087420486b5267a30e408f86790cc53bb640888bf2bc6066ca6a958f0a363bb277fca5515322b545f84e5794a22a545688bf084eb22f40cd95e32cf235d4408975d04ea120423f81d9056e395c52f92b90a66605a72bc175002a4bba13ac811117e578c45e8ba32eba395c49b819b2cf235d4abf827529aa297c0b6958f0de214cc00f833b2a0a233cc1c960e9ddb2e945178b9c9caf22f4408981a9b7716fc4194a5f8096011c3364811917a578cbae819b102219d46dd97bf1cae1cbc399922f14be3f1477f4e578cce3674c0a80bf1cae53540108481023d36ee0cd88110cea22f4267975d2a6a1cbc3998a5f117e56ac23f82b11ece4cbc56f80830b0e08e43f9952b0b7a36ec77655358cea198c33385310a5e395c1599499117e56ac23f980d1ece5674811c2391e0d395e3c980d52dd611fc9b64811917a133caf1975d033622fc72b88110e5e1ccc9178a5f142e3f1600e847f0659297e399872f2dd611fc00d4811833659e46ba983710220094159935d047214d410e958f04b60054b8448118336297c2c38811302e5c340254e57917a22fcbae819b2a6a22f47e24a5f833660d4b3c44cf83365d7445e83d72bc622fc811872f0e66133cb8886750f86297c37695ab08fe0cdc72b9767055a093c13c57679ca205d48be8413046e600272bc05715ce0a3451182171cad5c461eb961724e20d0c3df867900b60a3414780af013a0c241278e57a7b6102a267c19b20461ccc39788bf2eba22f41eb95e32e2219d43e18e5714be2e44ad5847f066e0ac47b3840b265e104c56f8415099e161c06b828723025b5410f87f725466102b88c19b20461ccc39788bf2eba22f41eb953524e20d0c3df922f0cf2016c146828f015e5baca5255358e661cbc5c895ab307a11fc7b3983b2e21408e45f819b2eba22f41eb95e32ece59e48119534aecf22fc0cd975d117a0f5caf186750f86367452f86672ece02fca6a84812d7b11fcad5502383365d7445e83d72bc659e48118fc5917e5d740cd8fc52fea0acc96496bd0fde163423f887281eb036c21d80f4b0832ccc1a68b33160260fe1d18d90b07b2e44ad5847f05625bac50b858f17ca1fd4c1dc7f71072342cbeccbb11aa22dbaa9ad617204724dc1a187bf2a6909d605480a702e6028413a82b70b62) (q (ReplayFast.packedGroup 6 0x2dac6ab8b6883b3007c00e8a5e838302ac05492b90d5503d61a68b2a809303d402489250e4247241d48495092e22fc064954b2b5503260248f9f117e22f407a8721124a24441d491c9233e5f8c43385e529c21aac5aa86b72505012607a88c50092581c38e83a8809322fc45e80f500921c743388ed30cce0cb4064893903823674683975522b211fc16c41c18e3a199c19697c718721b6cadf93f12e42102c23e847f0c4207640fb819b8bb61df2064c0f500921c743388667117e03240cd87bd0381066e02480f50ce21c740648d9d0cce0cb48ac827f1da614bc45f88bd03361144a4b9209060a09e4c0c91ad0f860f6c5714279919a5b7caeb8aa300fe51d4525419b8e3a199c19691592afe232452f86ed055a09e4127819a865b05cc0e694d484ff22f452b9559023a09f4b708a8b286e102a064c04901ea1c7476986710cce22fc45e97c718721adc36d86df2b7e1ad4b9081730192188413f855b29022e8c5d288e1085a4cf213fc6b502e65854bab88c8819303d4024871d1da630e435a81730ce25f1cadf97210dbe1adc28d8667117e22f482081f9019224d4a40877d1ea2184c0ec848f081610544708bb92aaa1e9a064c0f500921c747698c390d6a05cc33897c72b7e1adc45f88bd019230645478ca0819322f438e8ed3187219c4be395bf2e421adc45f840b11921054a7088e31745012645f80f5009224e4064827f0de61c7c391832d0cf62cacad595e32bfe233cb0793f10db61dfc0fb8e6a865b22fcb5e88bf07d656ac196939c87d72cac7e28e6a84ff012407a8939117e22f413f867b1a0e5d5416c848108fe56ac30787750efa1adc0fb8d0485b34fc4a6a957f07ba102c0b9816d0dda20b4a71427f8092032445f80f504fe3b8c16c8a03273a4d74b6f881307ba4ea4240940887bb233499742d9917e0124064827f1dc603d4595855f1a3109fe02488bf117a03d43b9827f08a212043b78bf5126d09fe07a8049117e1dcc06494d502e63f146d940c981ea24e423e83cd19160e4c13f80c90e3e1c8cb5b40c9879a11f407a893919de03240fb867d2eaa4fc426c427f86120c0c20984dd03ee02e2064c3cd08fa03d449c88bf29aa33bc06b88d503ee19fc2ee8efb029d012645f88bd01ea14dc49a80490e3e1c8c06482d90cf61ef430d88d725ae42cc13f83dd028645fcbb695be84ff1ef485992e504fd0b6606480f500921bcc29b88bf25222e942898c630659032607a80490e3e14dc49a80c90cf61ef430d88d7280e4b5a064c0f500921bcc29b9291305e560445f96e8809322fc41b80492dde2e92024c0f5117e14dc064883707d6012416c84511f3e1efc35b84bd17491efe30980ab126a1aac9af85e5286912f6480884d2ac50b6607a8537117e032402483eb015649c416c8395106e12f4a6a42d9926a233c46882d8897b03dc05c83d3072608ec40840c98f7a12f2024c8bd117e03d406483eb0f7e123cabf94d50a6e24d429c8bc519de48f405c88d10efa1de41cd86190d4e095428c84fd00912f161f588bd106e03d406487bf091e0f4c7a0925f072603dc11d8bc49ca335045b84bc5917e204696a807916ed1efe00f8d2722b202ec00e943b013a006cb5789d3007627dc1cd83b308a23f521f5c0f5019214dc49a88bf0f7e20442ad84bd178a184c7288175247a02e43bd83eb0db656fc1288519067e2fcc4584e518d5e1ad4adf833f19b533bebdc94d4978b456472848378a6e22fc45e80f526ba5b7c155881327521fbc41c8ba52b5637c41eb455b926a1efc6774537917e03d429b86f30ab65892408c3d11f35156e45f8723117a1c7cad588110562156c8aa95cb241220da2adc40b082605b435286a928ea481229bc8bf0ab658542ad88bf0a6e11443b7d5d9174914de07a88bd019222fc2ad86ed0a6e5354abf876f117e29de45e819a8edf0f44b139461268a564450b455b917e22f407a876f119a23242ad95cb062620de41b82e51546292e969970891932334a6a957f02da4f7c46494752ba240e450b48cd81061b6ca05476f81ea22f445f876f08a26044b43858d0db629dc551476f81ea22f40648537117e53540b680d70ede2334b43858d0db656fc9ef94752a812336ad582b11ece102c56f94f48edf19ec3e183d12c4e235c1ca96870ede460405c4537917e03d429b86f30e3e1c8cac095ab2bf6588c408c48f1ece0ac456f8c9d07360e4c1e98ee88a6f22f445f8ba30a6e53845ea8b548a6f03d445e88bf1496204429b8539178a4c1a408d5b5102245542ad95cb0a320ac441b82e305ca2a4ca9692ef11992046abf9535102224dc7298f15178a2b7ca4e55b5ab6a45542ad95cb0a320ac441b82e305ca2a4c977963eab6b55fca9a8811126e0acc78a95bf178a2b7cb1a4a4b81ea22f445f80c9126e1b7cadf82ab178a6044525957f28ea574446495b4978b56fc15586df0db62f142c68a4b28ea1fcaa40d4811d521fc28d6d5d92d6109e613c840b08260b748d6561596562e9446395d8abff24e433d97d111aa5f3aaf1c6150ec64fc419997470109538e51180852a3e538c50b95912b5539ae5bb919715f134165bb8d0315f109fe3de8e6b04fe341445888b3061a20d4b8f50b3a41242cc24f52e58f7a39ac13f8d0510c222c28aac6db0b0e5b749049155093d4816972844b2dad1a16a818ba68ab7) (ReplayFast.packedGroup 6 0x18942518c531af2271c85a965b1ee639ac5948cf1185d3dce3128b99166614a43a687531aee04143678ab69cd7237c3a984151ee52a3e149848b09460ba43798a8f1cd62a745ca8ba72d9a2ec43c086251c7235944f18f379af237b43a74e6b8946389454c8b93088e35946bc90b50e9e049c29481ad28dd38966bc90b52cb6320607b8c530c4a538c973878117d632048bb8b32951f1bcc149873111823d446bc80f7151e389462486f3118235e4b2d90b50c4a314c5ce829301ee389454788c11ea22f7a712c92109161cdc39a93d2982f4af426d4bdf9e72149c7ef4a8f9242122c21e840b061a244a354cba7088e2a3a149c049182e1cc409186a9052601cc5ef911916762d3c432891d2db22c9470b841708a64784ae28af3231e015c692929b0672607a6f6c1ad024e2ada6e0c6cd03c25e4c4b8842f1a352f7e5ef82930c4a2f865f08b93168640cc5d54be18f023cdcb44977897bf0a4c60b886505d21bcc48e86252db22f7c52a8ad516ae2d0c5968d7908a6040cbe44bdf852618864608620905b3ce459b46218c4a1e0479c8b408c0b2e5c5ad8a3717690a4e60b97710e6237b43798c1710ee5dc431286a90a7a0ba462990b51af2271cb2d8be105261b3401b874d0e9e48142e38605035a2f7a149cc172ee21bcc43b8c53216a18944e3965b17c235e407b851b0d5214f41748bab16ba1e040f085290a4e2e8c6e086211666040c0828c0d0525188639a8495281220b41cd80a30612142c31084129b83149c294835306a22b3c5f3979303b627cc36592d897c318945c98b531732149c5ea8c2f182a20043ff835306a22f82354c73105d21bcc35480731c4a39ac6e08ded088e1b34ab24e25982e048c4328735123a389418294568d53305cbb887311bda305cbb886f30e62410424a87310e6a14e437986252c121b3401b88e109fe1aa420a91c8a9eb42d488c482d804612540ba9457105a5c2260bc049182d3e56b678cf516fd3b360f086011f2a42a42918ecca76718ac3148f972042253c4f093b30a5617e43a696750d9625a29d9c6011f2a59d468d517793c64ecc5f54fd98c6222e41d58fd929413f7e58f89e32f013b367668752982f305c5d48b5b175e2e84b7a93e2873f149c2948625073e45dc124908713aa2b3cbcc8fde982f1cc437994d5182e2dec5d38b59216a5564aa24293aa6a2b3c5e4829329e955665ca8a5915b20ba41a98351159e5e4c46096ccaa8b1cc43c094ff117554d629481e1210e040c5678bc9042a0894a7acfa317de47643a64c178e6253d460b8b75167640cc904d64f16fd305ea7a86252cf61bcc62990b5138e596c3798d7905d248245ab8b43076e105c2948527069e305c7e683711ec6039470552098de635e407b86250f022fac29485271e7208ec6069209163d53d6379873129aa53d45ab88c1088e33ec5d554f58de61cc4a6a94f5169e5bd4be254f58e621bcca6a965b092a314c85a8d7929ea54b607b8beb0a52149c11d8c0d07362c82a7ac6f31af203dc85a8c532cb6125439b87352dea2fac2948527181a23044a293d31665538e07b965d0a52149c11d8c0d07362ca2a6ad4972c9952768ee8b44a92f12545cf8b9d2cb629445bb90b51af22fac294852701ee303411d839b165541065b28d8516e9227e44f9040a90304cc556528ba516136aa3ac92b122148fe91f86b4a8a3125c48d543780ae0a22a04c4992cc1501e1e7805730654e76241932ea6db015c96b535f96fe2c0459983bd2c154d76054858d20bd3286650891aa67b0f7c14352e58932514296acbab1dee2ec2969c231050d48fe2f084fb21493b2e1ea8eca82ef02042c180a102ed16be24a85ae9827304c91f52b9a5122cca948d3b110762592938cbb108462d12904c49907353bf627d8efca40b169c2d0874ca3cf01642b351c9ae8e479a8d6c48b10d2245a8cfd2d12991460698386af0a6a071c2eb51558f065daa8a2d68107fd04a65528b9916de2dfc5d891130a4a38ec84d8601108a15243a981ad02522ada820c3010fdd40e6a3d95449fb311745e64fc5a9c223745cc8b6f17562ec430092aa9b9b146c2a18dcc9df725143e64eb3867a3aca6b8c5ef1ae13706b628a6115c22e645bf8b6f17562d745a487810a4a31e43d588511b813ba649589149da712e48b84ecd83b636aa735ca6115c22e645bf8b6f17562d245ae85250f0244443d58dc1909e4512354c08307d61cd439b8dc1092a5c240ba840d08161aa4b0182b685c70cfc14782e31159370600e82ad2a52102a6d9c4d92d1a13726abd7592d8a34665cc956916913416792837099df33dc5994ca19222122c4a248a5a9c222925facedb167d2f3e16b8bc59692361c5ae4ae38c3a22b2551c42d06e12a3e5c98d8d16d1295e9c58593214a02049d04a4b83c62bb2501c0b9073524de39a8737003d238e00d801f0089233e2288e5e86930d2456f97bc9193163c82f4837968a3c7c597481182e6125c408482d87d63b3c5e7481397f63b3a408c0a70bb914662dd85188f870b4c15b47bf96ba117c5994773964a31f4329476f96f653fc32946218d5213f22eed7fd082516d65bb8b2b1d722be22afc8d5127219ec2b597d100b114de15588130fdd12f67ec8ba4875305d41d48c0487d7020476643a9af16370216ccb2116665c4c2da427fae124db213ccb6116ca)))) (q (q (ReplayFast.packedGroup 6 0x2f7e559808f1e6e15a45ef81e116a92f7e0478bdf16ae122c9654bdf9ea218944e38c5305d2023c7bc89e310763b646d390bf12ca3dcc5aa86551b862f7a7bccb53167e370cbb04ab3811e3cdc2b4862505d248b424a8ab316a62af45408a3d16b22d5c3c0883b1db2278c6d389652a5a33c67b98d78956712549654569918219242b480730c4a0ba4047868b18a6271c559886920862e446788ad9168a2cbc1d583551c4224dc549865299e30ba4324856900e6023c5598869208633c249bc6fd08a63d8c007893699e3314c5c88cf11ef202cc55a8d2915713de637e870109462efc70b8625138e314c5a08fcb1a4a5e5c5958ff504923882678c625138e128c324965b0ca63f7c6784ab38c9215a4a4e8b9d0ad21a2c5c88649107642fc3128f5113c6271c62982e929aa1c044ad89f115662d027b9c70112b62f244ee97991ada1d1cb3a8fa28ad3230424a922d0c920ba405380ab1ea23de441c8adf061a32747b987a70a363f64743839b08260484b13813f02761f1c2b497369fb33d4431287a900d21e9c4f18b91173e1c0431289c7217e25d459590bf0ca2259431289c718a62b5c1cf4f79892a3dde047891a9ee71924a4b4f3790ca303a69fc9651ec52ace41d8da712ca192c69888bb05324b322d7cc130b5e2fea549c5270a523f6469f49378dfa1c0431283ab18a6271c8eb904912d625c44c5816116820d5478f841900de346a20cc419095a0afc1fb406f80de1b2c81582051a491cd620c8bee87d34f1c47783e88e6313ec82f408f80921cdc39a808f003a24dc00d916f0e6250bc3798a931a4e29bc5598a1520664ed2559c01d0036012c4e9803b008a2acc7358027024618946c2863f143613fc7bc85669cd718946c6863f218e48146b28d79216a35dc833874f020a14a40c38ab7048e3cea559c01d0036012c4fb89d3007618940228641006e361485a90670e9a5e4c27f90c7240a286c29485ef0ace048c0138f3b0a0e091c7bb4a93811e1cd439b8293918256aa047c049011d04a601f8e0a811f0a4c9168731011e0784b38808f05262acc916873100e6128c17486f31cd637b437982930e62023c0f0922d00e62acc735862510d2495c25182e917622b845308aa5169204a429e90b51af2146c07b9409129a2a4c58d834f1f4222ec312970b216a149c2948d790f0a5fcca5c86cb15b539ae434925703c248b45268a91159a2e6459f8b95216a35e428d852701ee50244a68a9317ea5cb4588880311b61b5c1dd905895670a4c9168731011e0784245886905d21bcc7358b7516765b3c5bf8b251e6e2acc5bd4f3786aa2a245228e3911ba44043a6874f0fee3c443f7846703560a442004e6b852648b404781e10de639ac25182e91c2637b636686251c72359485a8d79138e1d343a785c71bd9384e5708a611692384c5994e6b852648b417486f3149a2b345948b3f1c270d546e0c62511761e1485a8e131af12ace495833b024639aa0f0c9211bdd023e3988293245a0ba4379808f03c22d745a986cd15022d3ca7a8e390a523cdc6b241e18e62023c149922d22321bcc39882e9052648b4039808f03c237041bc8f7329ea010c28d85291af203dca04965b09322a4c80a80f706f20ba48e48ab31f9e382a80ad40909322e6498887f725ca46bc1cd4f73967e5a846be8ab914fa53d42948d651af25e4c7b94dc1a232405443b82e9208253d402185290a4e314cb2d8dc0a0832cfc53e8ab916925a84a7a85290a4a00dcbc9874d12b64814c1241e185d2251479794f500864464294852703c240565a98b3720662d720f0cc532cb607846e0cf6315072ccc13bd71318a107866298b3f168a2d24b5081e1006e5e4c3a692051e22370487f408f8526560c149922d0e6201cc17486f32cb6023c1bc8499150609dc5a98b4f150228f431290b51af214a41a7851b01ee50248e48a93202a2f247058acf19fe36441128fa2a02b35e407b909f216a14a46c28625147a2a0417481ad01fe3fb4577973116123e845f794b912be088c80a42778526023c379922d0e6201cc820964f0a36010c24c83792cb648b41748c531af203dca0491770a522a4c8e4918f04ee0d3c7e791e11c1547261ce944d1e49463e0f0837905d23f3c5e48e0b1afa078c3658fa31b5610642594a938c4a030483380a30c8613fc54951779af203dc02183792cb60ba4ba18529076e105cc0e837123c25cc48339677035a382a820d0b52c9d2a0e149922d0ee723045a0408f8de60a4c91687312cb60ba4678877315062d3c51e8b210c4a35e41aa8103020a023c5674a838ee61cc4b2780430de61cc41748293245a01ccb2d8cf118a62a0c7efc5290a4e3d8c6bc8e17177e105c8f083711f9e3dce8338e0a9507010c59485290a4e3d8a3b9c6f30e620ba4149922d00e6596c678876f216a1dcc5228a8916ea2d3c1d5845306aa2a0c78f838703c209241aa84530756105c6d183711f9e48ec0618ff5128e21143d34cf1a9ee28e459d8b1f0ca619540818105159e1e141ab8d62852701241494a8fa5ce2eba149c7310526122c3798a8f16ea33c4a2b886512560cec0918b7f1cd722ac45887f70bde39aa678c731151e2de45bd964f1f292a3e149848b05d21bcc547945710ca24ac19d812324ae22ac45887f70bde33c45c984470e99067626b84dd27e20b940ce844c99e3) (ReplayFast.packedGroup 6 0x126ca89944f2a9d0a661ad8d4684ef1ff4191888083c325c45f381032501047e37e90b481c72dd459f937516510306021803f002e2a22037c049011e01bc5cb80c1176a038c245864f12362ebc43492e71751038e0378b5b01822e5c5da86cd011e038c24a950a81c7245448d8865128903060378ffc813f0d541a4406f8182038c434806f0b5e047c0478ed52232393cbd3808f0b5e047c06088692086038c76a806f2232393c228822b060a029c05581e11746027c3fb97332b3222b414c908f0aa203dc06c810f0d5e500435b833518a242341c38b2083c3023c4348ed51c9e08ac5a496a1166e37fc59f8305014e02acb999599115a0a6484785ef0aa21d540878a4a81c7023c0608869023e3282060c5af023e023c03783e901823b5443290431c9e11441158305061e0ba407181e1084e09dc5904427818216bc047822b10ca01bc08f83e91c9e0c1476a904308a20ba4071830f03c20d541a4968916a50d2620e942a83c308ac05380ab16662d74afa835507560e1c07b85d70cce0d2429a85590cee0f7c14640e3967e28e453e8ab916925a845a18b37163e449c46e87810756492c3fb87ff100222b44ac896d1a3617bc4c189b10eaa1d340ed81e312e2042442785cd21c20e2a060c08f015616bc037811f07d2029c650822b1df6368456f80c128b64e9482f8e1101c604e60558a572812028a071d0250e62198c3448567266a0162060c5af023e20dc0608b9520662ec2060c5af023e023c41b806f07d23bec2518ca1015620e417490bf084e038c060853b0bae146c66e87ad0f4e30f488480410f063cd2071c701023e023c05585af00de0fa40538ca115be0c1c41c8da120be384407190a5155623da071c08f20be15bc77d822b004a1cc40f085d70cc61a240718139027a04fc3fb84d5051a3ee43ce470185d2047c047806f0b5e0fa465088391df6128c41b80ab014e109c7a8918f0f4e14ec28d85d6884f42fc5268b9916522e4c8808e8919ea5404a7d84270e0120de59f8b4916864b9c5a243e99dca3b5488c411f811e16bc79b811f10d224441f480a7015623a4b0c43e9853221a448d891106160fa4a904299814e2324051411f8b5e023c64087cd1242047c14c8ba70f02410c41c87a70a36175c07b811518490a6604785af1902047c3e689210532230482188391ea21e9c28d85d701ee0454b7642998156029c04785af1902047c24c904315be4e9482f8e111fe215bc41c83790f9a2484115806f05d21e043d487a70a36175c33180f714ae045427086890a7a159c02c825f1abe3bdc3f287fd053209344d189a712ee266c4f289b3045214ac2e388851a4a0ca208fc08f015616bc64087cd12420ba4053811f153a29645ca8b4516b22e9c59796530f020d541d595c5117620dc1c3824901ee3e5c2eb866713660d24852853502a219dc20c8afd065643c208fc5af1902023c3e68921014e02ac08f8b9316862d5c8538b2d06aa114c1c380f70bae199c1a485350cee3b4457d411f8b5e3204460811e8693008c398411f811e1f3449080ab0456029c5a083491c9e0c3c1828da70a36175c331853b023e04f409f828d2c250d2604787cd124202ac5a0822b014e369c28d85d70cc614ec08f813d027e0d24b094d819b4e0e1c28d9348990301bcb2745af811e12547ec85af092a48b403780a70156023c7728e4f122a2b7c18689451da61254037922d0b5e3b94727883919022b6454e8a5917625b345d38b2f0f020d3445d88e111ba305421987ff1a36396c7cb4c81990216bc047849500de48b47728915128a393c18380ab014e2b7c41c957f217e472459686a99cb62eac2238a9914aa023c1d2834d1fde1aa43c18c151b022372354ca550f4e1ea428d85d7278a03dc3548b69070e17448f2c1bd2cfd4726abf92e71b4e53f428d85d70cc6047c09e83d502720a1426a821f082a4ae28c7cf5129c21e9c43f851b0c024f14bec94b12a293b965bc8f9516f5320624a808f0b5e48b41748a4d159a2e645ca8b2917263b943c089151b1e25142518cf5182a486ca8087018daa2fb22d7c495011e245447685ae83c314bc9e2406f811e19240f0806f00e648b424a8fd9299501be0f0808f0d16320438088651daa410c0379689057545de6288b5721ff47a459042bb8c4a2cfc5948b5306aa114c61782bb172501be312864905d22b845308aa517322d245998b5d06aa0eac2298e21070e15a48eb824902062b3ca7a86fd12e225ac037898b1a3640560d984188e03023c0f090150e01416637e87830f0a252c0818079002e1e7c7b94701811e0784640864905d202ac65088391b423894a4e86250c9224544a284a320822e4cb5c8b43220a37b486e91010e0141063c092e70ff230bc74493fb167d38965d58bb115c229845528b991db2389437e89651ee540564348ca09903023c24a8fd903c248b424a82e9202a3f7c640844717562e9c46e88e11bda200c40291d50e031c0437e8efe990318946408bb12d9a30bc47083631ac93206312878113c620ec76c8da712ca32027efcb99172a5fdc5c98ee51fbe540c20a94cea02b07840478495094650b2640c625138e314c85f8f73190219527efcb99172a5fdc46f4fd990ca246a7bcc23101092f7e32b8ab387021eaa2b4c70123c9078646086491566023c79b856917be2d645a281e123b9)) (q (ReplayFast.packedGroup 6 0x47c62987f11e3e34fc12587a5126e42d23f8c453168110661aa83870206254c612898b02c21062213c0e32992125c8fc9450846b00a4037808f046a1edc213939510ce16345ec86b51aea05b4c0147b786f2124c01c83d71429109e11a8029011e109c43390c91c19109e2138497046a01bc8b784971a4e120c51b97e08b5f527c3784427846a023cabf802907ae01bc01c891b122a349c957801f003a45bc41c885d13a600ec0138a6f128a128c1cfc9651cb616ba071c86701c6244211ac8c100520e7c433806f2a9a023c03789152b5608d40b996f101425624777977c873f2304047802912362444bf180e38b1a2f64ac488ef05561fc2014c42701c6023c1cf8cd712563b94014808f19ae24ac41b86250912246c41c87b713ca111cabc49e5a08247723dbc08f19ae24ac244891b10722eacb2f8e25047652346798b1a8053109c1cf808f19ae24ac244891b28f6038cabf89e5047620e46d6808f2afe01bc48d886f047620e47ef965f0f6e563c0148e629b5b3d443d449e589124984743439f81c60e7cb38839f01c654f44f28b9320662d0a6a3cae7042e09721cfc42701c6023c241839f1dd23b921cfc08f01c6109c241839f1b5a3b347748d47174d3b36241808f1dd22e526d6c0e3084e0e7c2418dad0d9a189461e8d6525ce305490d88dd01823fac0728b2d069a200c45d8a2b12d136b643b8fde873f120c0478aa517322eac1cf8ee91761368627d938a9abf0e945924d478d9a1894320802d25ce23740608feb165e0d347f780ed0ffe20046b18cf192d21e1c88b4c2592d2346c4a781e10206430a464c16107fd18161b88373083e46e22d7d09f1fde5e6c6b64427884e038c302442781c6109c2d79118905b041c32b470196ae1e0441645af8c4a109c0718be0884f109c1bc80e300de023ca0c8493122a251443194dd1429109e0718427223216bc3128701088e45dc5a14701a23216bc3c0870116422cdc1aa90728e03309451b88c88b5f2d245d5953b1665109e07185af0e02048c03788fb0d16109c5228ac515122dd4b678b7f164a2d3c5bc83ab0f02492c470912711ba105421787f70ffe25a40388d1b13022824678942f0b86218c6a389710e36116c1258d7d02120e2a6a3c1db1a5a3f5c3aa4cf182e6125c206442781c6109c16c4c25ae2633ea213c0e3084e2d5c3c0834d20e5109e6128a37084e2e4a612c3e9175520464088173004a4292380cb5917625b3467d45af81c621dc2d7883722321c04a9e8c5315aa1e365ab909d165916be07185af1f2a2de22d7c0e310ee25140608c530b5e2b545c9844717562d5c59690a72d72047cbc9878d08a2475c9c18c25108e25d477f850315ae4ec2612c96521ba4eec9d8478d811e24522d7cc531076369c76c839f0a522e645a997f70acb445443f439fa5ce16bc5994163949a2b345cc8b3f165242745a940e380de023c0b189211182370c1cf80e30aca244448a848d18225caa2b2cf511891038e4608b77011e058c6e188c1073e2e747a8960101c616bc595439f924247b20b1c39f00de023c0b1878d0aca2dec18d8c112f191e365d3831b1822126ca89944f0036287a2b2c39f02c633c42b2808f1822058ca4e456582c60e7c0478cf11822506441c85e90bbe124c63c8c5916d608ec743839b01ee30941e7813b027e15ac2b2878d0f8d33c63c0808f00de18946408ca10636126c79c93b499430cd49f94c81a832124c310c31b10dd058eb2781630c42292a527c8bb06ba0d6c872835d06b6252c00989a313e234c414b83ed28da09320b1c877073e01bc0479419092620e443785e90bbe058c5ba8b4f16f2316411d8e87073603dc5278af3079e04ec09f8b77161a3204a3141639fc6058c525c8c11739058e1cf806f092621dc04794191f5e20e443785c30bca0f943458beb04760e6c07b8c5314961e04b00855912ca42fc84f853b0ff65e7468d898502c532062b5878d0ac92aae16a82b694975e4c35b8bd8873f3ff41cf8b79165a0d34b16439fac9e0e7c4f2c78127a92326a9d8b3e873f0e7c037808f11922cbc48e97ed18224aba464cbbf011e0e7c21380c1119123de3d7932507092326b4f8fe3023e18942b48c53119231644b288f706361144824834d294123de1f2868b15b22f246068bcd0256058e84f8163246d232641c8c0f0c4a15a4629878115b254e41ac8357159e2f7a1cfc39f17262de459690a71192047e294811e91932d5c5c988f71cb62594464824b08b636b2464c6250ad22b5454c8a55179225d44a58ad71192492a47bcb930c4a15a456a8a9914aa211c5e4834d1ac6232682c8dc0873f0e7cb2787018182038c2d7956f163d16be41d90bf0c4a1e044f1896517d63b64629824b181a33c2071c78101c50e7e43b806f011e0e7c5928da717d608ec12587010b862d3c43b93ed16ea156472d87811b1e2c341d58a89158a2914037808f069a3f247fa85af16ed1c064379451285d16be1d58a89158a29140d481db08ba34b4a178cf9062e03f40dd8af31d9a1d3c5b086b70f7650dc602822d2889156619287fd11010e7e460839e8a7742fc629888110fe47646d5442796520fa63c097ba873f2d545df80c11722314c037808f07d2170c213883b217e2cac07a8ed91b4e25945f5845b181a0e7a213d049165603d494843e990ee21bca2895aa866b) (q (ReplayFast.packedGroup 6 0x23c26981230bae03dc07180470502393c48a886312890a062288cf905b1048e0718047005201bc04785310bd2178429985db1c9e383435586b50906048c6ba8ceb02da0a04417879d115a08b41a244d381c6230a140c06f011e02946028d75056e204c97740e39182038a11ad195168505c67c48df51c9d038e0238029011e05c44338e8117b600e40718dd717f623c4477828082e3011c014808f1822134c6e182350f9a05c42f0911d0bad08d604784d3008e124c11a941889a7011c0148b2b09a611442ab85d70fe303dc67c4557811e17a42f081711221134e0238029011e393c11ac91503c317940b8c8eb0d55011e014806f011e07640b881e125a208ac023849b023a24545ec85d70cce230c3f887b90a9a0e541cd83c909a6095c0e9821702ce46443ce4047811e00a40b8806f03b2078496882350fe21ee429e8557091a393c41c8a83045606a4324888b28ee4f0461d85870b1e1f9c07b81c7008e1abc10186b70de205f4b7c881117c234745facb013082087c075879d17cb13fc3234be180863fac70b8a39168a2c7c5a4977f15da548c861843319fe3fd42e893b2911700a4047806f03b205c40f092d1046a155c2468a831c9e20e43f887b90a7a08ac28d888b0d6e204640896f913cb1e9c3d688b50f061e14020863f006243747f78f3a911714bc95f86af14fe012c0e381670b0e1f9c33380850a9a08bc3ce47f1a5a2044c31085d72302372429a455782e2023c037802903b207849688bd908a2567c0e681c90bae1abc29a86b70c42355a11ac02902e20784047806f03b24b4411a848d1506155c72788390fe2146c61d81c72dfe1aba408d62f17611fc63d38ba30f5a2d0445a87830f0a01045cf8a5115a252f457c8a9f238a19023dcc689277d155e96881130c42175c8c085351aea565ca18423583c200a4047806f03b205c49688b410052023c03781d902e207845ec81cd25a2567c2eb85350c42072435786b72eb211445aa8c511a310786460808f005201bc0ec8171046a0784acf81cd0bae14d4310849b091a155a0f0c8c10052393c41c808f00de07640f0811d2612175a0f0c171011e00a4965806f046a07640f085570c43044c8e945579c2e2d04c0e8b550cb6155a0f0c1710052023c48a806f03b223ac8c04171811e01bc01481d907521814727891503c208ac437888b0f7204742eb86670c421fc46ba88110a5e1534852879d02e252941cd4811993e14d4344879d004a4f6411947f1823a175c30292bf2c3e29fc3ce84fb294a481a310c029011e01bc0ec87b9023a175c28d86051c9e20e431047b98052023c03781d90c0a393c48a886f112e222c49583a9045607843dc93c11876198cb0680f70226071c34494010d5e159c35b804d2eb204cc3f8879d043e5b14c2047f196aa56bc0f18b988f73023c014806f03b218140f089151c9e21bc49583a91072146c8918be08c433d443d34605839a072491f85d683b3006c0ec4235ab122074155843f25de2f9411a8e5314bd0ea6014806f011e0ea440881d8846b125ca94801f14bd0786014806f011e18847274029846a00a403941638b1a219c9ae86b502d63c0a014c08f005208d40b1886700721634054941d0fea4ebc010905e82c71fc411a802900de023c712816303c21224541891b107259c411586050f721b3481993b52aba0f2c71447b9a2de5cb45fa974311b6478476b8af68c0b2e645a48d27176218143c290eb0f522c6c11d971c8c0b1894b85834f03522a945308ae10f721b2c76b8b012c6e0ef407591e11b2213fc302841f043e39647e947b99dae22221cfc161040e0ffa0f0c08f00de00a46d681638fe208d4b38806f005208d43f8816313ca078424687b883c300a411a87f102c62794047806f150607843668d1d1506128c58f8b451cbe1b3453e8a39073d07863128a4d15222b3459f8b2922de2e541aa81a911761e0c3c28a9f0576211c0f04a9fa2022a7c96249e5811e4b1c541808f1732047c5a48b3306aa2984570891b107225944f283a5294127965d889651732047c5998b49154a298457084650bfa3dcc70942bb86aa396c4b28d4b03c22f9c125846502060e320b1c0290fe208d4345911905765a240b142bb97322d745a48b33075627920b1c163057621745ca4e258fe208d4bb44dad8fe208d45ec959f2a26126c7644bd9923648c448a4a83925659a24f2c62518a62a0c060811f0ad20d542298e212092475c1c3824b04922f24081812b202a407a476cb3f146e2d223f8c0290fe223b440a891891db00a411a87f116ee030404788671bae2d045aa808f2a622e445cf85c310ce246c2288c530d160edc1a7909f082e34947e79745247641241b8831f01ca3fd45e48207025605841fb47f191822ddc46087f100de56a4014808f00de1fc411a89e5122a2f647128b411b5a161c3f587e71b862d5448a953111d623b4357834f082e34940e381672f96087c1ca8085079e54ba712c06f2be536b635a8167279e2f743f94bd991d64c1a4f2c08f00de246cacf951309362304a7747f1918200a44f28839011e08d40378c530fe24b2c228848d2b3e4abc9da801b003a45bc1d28cf91e3e27dc08f896518191fc611a80c10d162cac5aa8b9116820eac22990490fe127967bb8235011e375c037849d011e2444475939e926f090c13747f18756) (ReplayFast.packedGroup 6 0xa4390874502c62364091887702ee122c48a427b8ff200a43908cf52b9e3bda0b1c0290e42043c091816304f60aa443291c12a790aa601487210f9a54f213dc0ab2bfa410a0b1c0290e423cdc44a4123821e00a439084951229043e0148929125a247c0878ba9176a2ebc5ad87f904e600a448f810f176a24a45d78123175104e601487210d5e48fc3b48662821f058c014891f125a24a405380ab0e4209ec9338499208620e418893a5021e04e482f87310ade3844b4285d70d5e4e84bff828105523c045a242a9850200a4390822b114a1e7410f8bc704690a0601485d701ee499c5a48b5d16020f0c20b8280821f09ec24c816300521c848218311061a20e4933891f125a24a48b88e87073610541ce80f705020ae456c8ba716b2296457e810f0ffe200489382a8857300a448f816304f61c8424c904310720c348b8841506223a1c1ce839b01ee0a04933892d02462d5c6728afb16ae449c56a8a55073a237c40182a992d226741f191e101d6320a140c02924ce1c845d58b010f021e9c28d86630cde2dbc61380eb1a7509ee0b18029123e24b4494827b0502027c1548a5515aa1e345a1409f968a594c04f42a98ff21e040148bf72d8615bc35b96c0813f00a43908b4516b2027c597428197562d245998b5d17620d5422983ab1b0109ee0b18029123e24b449480a70e421254abf8e4f1072078428d8cdd04f6295454c8ad5174e2d5c3d388b70f061e148938ce5085a5eaa13dc029123e1c840538163092a55fc0f0851b1c9e20e46d241e180521c842eb82a90cc5058e014891f125a24a40b18073221e52740f08a5515322b545a18b5716f2389c3128cfb069e0edc79c88df0b561b5c1b8931b0f061e145f441e18ff23b6c6ca416380521c840b1904306220c3441c8499123e24b449491711d0e0e6c2098415073a03dc0a8816d28c2113c15e81e1175256cc5da41e183c209ec5368b7a84f70ba431286570086314c6bc92370a4e09ec56a9301162a06c48758ace84f7048c61788e1182a2b641a891a483c32b845bf8a6117562d745d88b1b0f021e9c91b85290a4e597c6bc89cd28d9058e014891f125a24a40b18ba9176a2ebc5ad87f903c209ce9888b4683c3058c5d4802912522ebc48f81231769058e014891f125a24a43a2816302ef05dc5228ac516762dec5a78b7f213a2c920bbd53d02ee2c8458f95cd262105de3128c5302ee2b545d38b43213a2d5a0bbc781185e312476c83550ff220ec59b887f13c644520b1c029123e24a40b18b7b16f2048c5bf41638052247c496892902c62ccc5968b212dea2cba0b1c029125224b40b18839177e0304629862505d205dc1f48ad5174e2d5c1a6908715463f244b28e5b19ca03944a78c25159e25d4401930d222105de014891f0d161d14496816310720ba447d8ae114c22a945d58b5d0f021e9c294965f210e4c5c5494163892a00a4390891a827b18946b187830f0a309404a95ba821f00a439088df021e2372091c0290e4233d4744810f8d6e105460940e383d647d2047c7371c3100a6024802880df33bc58040478036429482f801b02ee164a014c04700522d1c5cb80e329e500a60238b9700de023c0149419021e2ed43db8ba90246218c5474123811e01bc0148047021e1edc1d4410f89262454a0c842703c23202014c04700de023c071810f00520a048cf4029808e2e5c0718bb50d9a00a432795708053038c0238029011e383409180a90bca17a4abe86b502ea4f12091c08f1c1a01bc437410f808e2e82071cffd008f00a4037808f008e038c0918f891c9e043c44d81630456134c09e85d72782511c08a83910afe17642c4973b0f7209cc10e82b905a6208c45642738f3608b48f3413d811e3e247278489045602a403785310bc214cc2ed905f0d561ad49c58d7519d605ac41788ad0f3a0d1413d8273072d043e04780470052048c7c480e3021e312c5ed935d02d616ba087c2d9011e00a402381231f1224440b8892b01c6111c2eb86630456043c33b80bf0d5e1adc6ba8dbb2af22fd2087c0e3011e00a402381231f1224440b8892b106e08ac22393c10b1215fc33185d705b2393c26184bf08a21ee409e810f2e76155c116828e8aaf32aca7e44478246038c0478029008e3e2448881711256393c228851b106e32ac66e42d9811e00a402381231f1224440b8892b01c60b642c68bdb1aea565c3f642d9811e00a402381231f1224440b8892b01c6538416c93c10ade4b54a8a84471dee5b3216cc0e3008e00a404785310bc21aac35b8fc48247038c0238029011e048c24994192afe218c2f285e90d561ad42eb86630d6e05440b680f7022a1bc434485970b7614f45e9820305b22a7452c8afd01d619047f7855685b3080c0479419107201bc3db82d913ca010c3548c3d25ce48dc57d8cff01d6155a354ca61160233fc07592370aaf18a479d86468247038c023808f09a6048c140c867006a3832091c0e3008e00a404782810906393cabf88630bca1aac35a86b702da1bc42cb85bb17e6080c0918bb115b22e9c54e8b2f14b21e04470834d117630542198d428247134c0918029008e02a404780e30502120cabf93c51c9e218c2f286ab0d6e175c07b86b502a248dc41c85c3217e0b642ab94b525ce1aa22abca6116662dbc66e965f19f247946c642d997325fdc46e42818052))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x29545ab90a708a604f65dd8c51212a1b5409e42b9821e00a415c83810272043c06382b900520ea42238ea3276a54ec95744478c4a43fc59b43a980521c841a5808f01750e06a178ea3169d0ae60238139018e043c01487210572023cb95891085730ae459d8b2506aa114c1a4c0290e420d2215cc0290e422454251845123260ae458f8625094600a439086af0d6e45da15cc6250756314c4e39049070200a439090a509c22b5c6174139818e043c01487212fda08d409c8c4d1222076460c95e10bca175c33998128273031c014872102720ae48f68b56857304e4063810f2fda0fb40148721046a2cb4023954b174e4c6c5d38b7915aa2a6452a81e1875610141d4413983c2043c02380c7027200a439082b92a9647b45ac42b9818e00a439081e1021e5fb48f680ba83c3043c02380c7027200a439082352fda1d1447d868b0572170caa58ad9153a29645bd94ff165e30bc3c083ab07022b5c29385570cae2824082837f12b621440f042b9a85e285400f801b003a1e0431289f713a600ec6b1838105722b5a1c0d1270532237c46e842f0daa25a214cc7ff100225a20f0c62515ae23dc29383810cad04e634580290e425fb40f08138846b124c48a41e180521c8467a86b7295d05c60148721088d04e643b886f02e2120c48b40c7808e043c01487211252031c09c8151053207845a1903903b23e2472784512a11078601481390e4205d40b981d9046a078459685e90bc2393cb6084510ed2193e3f886668533031c014892d1252011c08782990c9e09ec5ac464f8272054401489290e4240e40ec8f891c9e114413d8d871689109e014872120e24efa14cc0c7027200a44968929008e043c390817502e6076411a81e10bc25b0435b829919ea2d6214cc0c700521c84087813902e607640ba823503c21784b6086b719f6011a11ac0290e42109a063c029125a24a4023810f0e421d1447d868b018e0a6452a8ad5174e2d0c5bc8b571c4e42745969127080a2a7c880896917de26144ff899d13ea193c2e185930c0608d458a8f0f119e51b211acb5716861a2c12f82350d0b5d2c114464f90de519c1f6c01f0036007450f4299818e00a44968929008e0a6459d8b4f2a3a2dea14cc047018e00a4496892905322d6459b87f90c4a1e0441d88bb2a060fb474445658c0621fa16cc31d12e10a6602380c7021e0b640148929168a1074a7f8a59153a2b64496874511f61a2c46f87ff1002449c68d89ff0aca193c2e185570f0230bc29382988c9f00a43908ca08acb2d145978c492ca60d543eb83f885b3043c02380c705b2170c3fc80290e8a237c20e8a3914fa20ec2b242d98ff2237c98d8431083a28e453e8ab9276a53dc0d484051a360b6441f85afa61a38bc43f42d99b5625c44209500818f00a4496804705b2031c5ab83b716f200a44948ba7125a2d5c56a8a9914aa1c8498d840507522cb4a0c85e51cf633ea2c9cd8509a601e22b2d1270aca14ec6c281bb00f1101640190768753449c3128969027a2b5c45b82b98a4e2f7a063c047005224a4063827b16f5031e02382d90b8600a449689290d16031c5ac8abd147a1fe43c0883b0f4e149c67a8e891dee540c36b86d50aea0b0c7b040c7805224a415c878114b22a7456c8745008e24b416c85c30c4a02a4087872111f61a2c6b191270752561ca2283e9040633ec59786d5283220e4202880112d2346c4ec89ff0aae149429380c68aaf1dbc32b84d383761c5a202c8df0d0a1054148917087531adc53542b9808e1fe446f8415057220e4485840b0522540a15cc0290e8a011c49482d90b86314c3fc872128320ae41d4966a8573011c060931b07ca1a2c15c43a98a7a445495542b998a620ec15c8da685b300a44968929008e043c390868b10de51440b8c3e5285e006c00f801d142a02ec01389d30076287c3c0883b0f4e4c6c15c4047821e00a43908171008e3134488860503b230642f295e11f12175c35a8673092602fa023c10f02e2011c0148721075254f41a5808f1c060b621d4c10f02e2011c1d497ed1c050ea6014872123da0b62023c3a9021e00a43908405112a46d400f801d008d10161d480290e42245436e91db09a621bc00f96fd18de101485244d380521c8436e91db088f179435543a980521c8448a82818dba4e7a0b8c10f00521c84494892d123e2eac5d8878110760b6409c90391a4e0ea40b887a70a360a021d4c0290e4240e40ba83a9084f124ca0c85e50bd25a14b6043a999ba146c0f042d997622eac41d8781154a29845708b5d0d162dfc31287a70a52149c3d482d9169234fc52742d997622eac41d87810f5208ec5ae855916fe1e9c293862529ae2a945308ae100521c8434583e505722ccc24994191d0e55fc437947b0736177c09083cf0cfa04dc58d97170eee43ac3fd8be285731e043d485270a52189445d8ad7135a27b47754163882e3f2cbd4412380521c848ed83131229043e0148721021e0aa40bb812302c62ea45be8b312a762d1a154c499122905deadb8c4c82c7058c09180290e42043c11582a902ee2e9c4328ed5122e389c18282b882ef00a4390810f02c6048c11582a902ee3b54a4e417791b21d140bb8865122e0c1445588b10fee186c16c8b4f26222cea16cc2d916424c4458f42d98c4a1e0461783551672149455980788573324c45542a9821e) (ReplayFast.packedGroup 6 0x2d645bd8b45165e594c1aa83ab0279027e0148721008e00e404f80c128d22ec2087c09f00521c8491687b728d2043a063c2df05ca136a060c04700721a2c01487210246027c0b180c102ee031c0b887cf122224546f783811d4620e4228959f0c4a4ed400d801d255e27dc4e9803b06aa22ec3c1878522022a7c202897905762f9c0498157053a4ff20bbcf2f075105c6014872102c6030404f8b5d258e24520b1c0290e4231340bb81d9039a07240b140c1813e048c0b884a300521c8434580c7018209ea0b8c4a300521c843a288fb0d16234c599817104e631340bb80f72326058e63885d70d6a19bc61c412390ee027c0148721245a1edc08788cd2739027e014872123b61b74a988123122a027c0b1801b088e08ac05d905f296e1f9ca1f422b89461f3c01487210dba048c983891508a2027c1158163276a006c00e849d11c649e420b83b723c25ecc2b0946d095a087cb578317079e0a3a0b1c2810051027e74c86b111f100e60238029125224b448f809f01a600e45a28bb102c62d6201cc047013e16340698029084e170c496874511f61a2c01c8335169e2cdc55e8a3d153e27fc2c98b4d0c1e577c28d801709a642d2213c0290e423f420b1c16326210cd6023809f00722f540b1c7f7123100e601480d30b1a00e421387692d8100e60698029123e058c5a4834f0071058e014891f125a04661db8b5c807300a448f892d0156034c0548721007212745ae8b7f04562d242288aa5082e45041b783711eb65d1491d8b01043e039458d8317128e0f3c147828700ae08ec6a78b6e81a7163443380290e42306cb6f86b52e4a5dda04fc029123e24b449480470e42027c08c82b903c2034c5bd8b4517622b6454e8b59066a107448d8839088e0edc0b188b70f5249342ab4163883a296454e8ad911be358c3c1878518a21b541b782cf02c5111e00f950681a7011c04f81e100521c8415c891f023224b42238b5d169e2cdc55e8a81147a02eca338839153e2594ba6802915022af43e7874511f61a2c2118c1501a5078601487210572078408e81d8888f00a43908047013e247c08c868b04f6111c060c34f076e030420e80290e420ae43e7874511f61a2c6289101224e5e5435b93070c0a06a40698a45153e26144bc837106de0394ba581612ce5034e880862518a6034a302d1010182006c00e942f13a61894069c0d3153d111e34580290e42247c08c827b05722dfc69394670c0a22dc22346058052247c5528ae10aae115418f9744888f20e44b283b705d6111a2abc02928ce20e424d81a90c4a1d1447d868b13c61ea498b823b245635e2223c839154a29845708785082e0dbc0b18419864a0b3c44042eba3b204e443f427b85720de43a28a3914fa2ae45a48b3b29ee4ed413d81a928ce20e467283b723ae0bac45b840513c601a45f78dab13ea3eea175c96519ca475c9da81a9157229f451c88fb080a22ec68d878513fe2f9cbc780c315450ae6434904284f72ae451c88fb08a2246c41c8869276a06a46728405224e346c5f7897d13fe27d423d8097063e164c7dd411980521c8491687b6813f00a448f892d1252011c0878119013e2ec208cc029125224b448f810f0e421a2c06381e12716163c08c8b3316422c7c13d915910d2314498886b70fee1abcb0c80d914e509ee0148721038e360c35741198d1600a4494892d123e043c06381e101ee04645ae8b3706aa09ec8ac88691c9e11445df838684f700a439081c7229904663458029125224b448f810f018e078407b83ab1aa600a4494892d123e043c34580c703c20d341d580290e424e2c2c780f7070e0e24228823b0486393c58388690fd64ed40a981192c6a297a139c3ab1aa62d220f0c0290e4231c42eb866f0ed24c1c29a40c78f9e1d1447d8171018e2c945908b1f14f228d455a8c7d083a440454f91271c2e034e4ff8979130a22ec3c1878517ce59cc0d9905502ae5e12063c0c7169e2cdc55e8a81147a18941aa88bb22022a7c20287830f0a2f9c081801701a64a0435440c783c20d5406341e18756031c20e8453220238846a48bbb07f20fec10680cb05d5031e51c8a7d1572031c59d417196662dfc5ae8ae114c22a945a4862508a60eac1aa91d7254e0e1c1258249020a040c56790b5262e174c9868965083204e62d485ab1ad9043e916980525a2349c00f9159003602ec95789f713a600ec013804b0bae50bc063d31b03c1011e09c80c7008e043caa58bae821f011c5d48877021e00a439088948273011c5d4802912522ebc48f810f84f62ed2063c047021e00a439094c9018e04e43028c4c8273011c08794c9018e5fb45a3808f16620d545d4953916f9031e0238ba90052247c5da8929175e1fe44968b5b04e6043c02394c9092e00a4494872127e5011e0148721018e04e415c80471f122442023c13900521c8406382b90456170c023844716f22d0c0b8834b165a155c1aa862515aa2a6452a8ba711762a7c88084050f061e145f38103002e034c354c7a329220e32223c13900521c8406382b9045605c4223855790c6508448b4447808e04e40b8878100521c841a5827b189105c609c80290e42031c15c80471222552c0b886b72d850ae6063810f00521c8415c8c4d0c0a076215cc0470272031c08782b916f20fb45a1808f088e0fb47518028888f2cb41aa8ad51532)) (q (ReplayFast.packedGroup 6 0x210ca1d4a83a726587252fcc0112ab50bc3c9c9030ebb1bcc0ec429d869a486400f801d003627dc01d8bd71eb211a46958f1f1d2e30ac5e4812b134206cc8d5824908023904161829c85ab1424957834d0036007400f804522b2027494e82d507aa10541b78371043e037414284cb028914261ee916f004e50ec00f801d00361d7493a42d5803a007c00d82d514c64a741ea809f140e5f04022809d11820e0428442d587ba45bc013943b05aa1d7622889c685ab009ca1d83dd22de007c00e801b13ee00ec93a92af069a3fcc16a8a0d2f121e4c5eb846919860dc4062922285ab4a741ea801f003a006c022809d08161d7415b833d05aa0a123aec01d003e006c93a92af07ba45bc013943b013e281c25193df0b2e161c3ae4793803e007400d8a0d2f1239023aec34d1fe63a744fb89d3007629bc68588e10fee10cc3f6906110724c8204fc3dd22de009ca1d84a3003e007400d803b0d161be4620873f11fe114417e9275255e0d347f98ef1141a027c94e83d50eba298c21e8ccd2d1d1d7637c86bd05033a747f28ab70e9d027e00e801f0036027c4aa4027803e007400d87931436285c0148acb07ba45bc3dd80271f324a72013d159013a49dc957802915960f748b784a3003e007400d89d30076134c3ae8343285e009c35c82808f2700a456583dd22de48cca1786b92b5607643798d8d088e0d0c3c94a1f91c21adc8b143dd87ba111c1a195ab0f271ed450f43dd87ba50bc00f801d00361e4c9d38a5e8f270f74a1797c12992210c12f801f003a006c4fb89d318ca240437984510f2649d433992af253a0ec472d82931a4e10141a68e911b22486c8dc4a4f9182285a523c01d003e006c025804522b219bc33586f3274e192c63280268c97186c3e0856a87bb5f04a64801f003a006c4fb804513a600ec8ac809d07ba50ec014927715964abc316864b004e49e41d288bb0f061e14523890b043e286c527929d020235dc0b8865721861c2c5674a4f8cfa3352523c01f003a006c50b83dd2876192c8ac809d24ee4abc00e801b003e009c93c8029159618b445d97c129920e94316801f003a006c4fb804513a600ec04e87831216286c3dd828b07aa4a7408090ac921730b43168d090a4a3504385890a8f37242c32cc78329c9192e325801f003a006c3da8a168c970d0c1ee943b00522b2c3169159013a49dc957892d003a007c00d804b008a0a3414483d5253a04043258d411435192e30d856711661e6491743ddaf82532400f801d0036011404e864b14360f7429283430f360a341e483d5255e4a740808cf91c8a23f432c479b8c96286cbe08381148d192e00e801f0036012c022809d07ba0d0c49d861b0f820a242b388b30f36293a1eec01f003a006c013864b07da210c00f801d0036319448086f30e1211445039275255e2f5c1ee464b803e007400d87811ace353451791ab0c96114445d927506fa4aba536c3430f82390a527c5bd0a2d0f761ee8a0c948f25445654a1f803e007400d8045013a0a34144839d07920f5410f92af2a324a724f6c38907160d641ab97f090b719ec3de91828d331d343a7885b179217fc09589a902fe15dc34c49e580fe0aac9e349cd90324e42317c62f0f0e22ea4e3c01f003a006c4818c5d0de6255652f942e92332444489872b12a9242e0818c0d0f5a1eac4238fb09213069437748f78d9a2ee2478c0e90c8123be45c83bd06e107e63ba877d033e07e2471c5e90ad518ce1a688bb19f20e1431a863322cd234e49c867b2fa1233e564802915c91816313924511ba18fc168818d0b52346c0388a1106c6233c30288ba919f18fc2d48fef119b175c5f348a58dfe1bd444dcb3500522c9a39ac8431ba9106e20d8734912b2ee437c8b8c91172dd45bf86bd16e521f6b898b32907f18945ba48379fce00a41a448139f2257a4acd48118c3260b23f8c6c316b91f363948c688f73602c5dc47b78486148c42287ac8f1b094c99a476f96be2cd45238bb88e832cfc59c8d8d16891cf659a873784864cda398c51f0a462f2a390c87f0f4e17e430086f189c614aa358d0d3171a1ae45cc46a99f060e5c1ca87290e4a02ba304c34d183d18163c388068baf0d4440385938f1222ea12cc1df04b1155e0e784268a5b5ed4bd64509851a0a2c19e8236866b142400f852d0669134e1ea80571a8e0a32213c73d00521d021d4c1f11d690e06014807a84570d2411586408693189c3128b72866b18242b342bb97122e540568b7a85031bd4735427b8d72058e37a816284e7434c470422ba1a61ae45c641e18156029c19b828d015e13520bbc635117505c61de835324f5058e6b68e0f0e9a13fc6dc41578bbe17ac3be413d8c4e2e3a091c66702260762087c4a32d89034e0148b3c81833b6c59e409f8c5a47fa047c9091216074a023c1af035a0e1a01cc1db10fa34b2014c04900521c840238039011e219c2c680d31222109c039408f8072023c0148721008e058c488891510d2532424b8072811f00e4014891f011e011c04f81e100e5027e01c8029123e023c5a38b3106aa24b45ad845306922ed2047c039008e48b48cf4039808e00a439080391cca011c01c80c100521c84047946900521c848d68ea3088d023e02380390182023c087809e811f00a43908f2f011e244442e8446821f00a4390810f02c651a456c8a9d14b2) (ReplayFast.packedGroup 6 0x5abc2b0943b13ee274c01d82211202240c615885914be0ebc12195c507161edc45b835906ae2b5ca7281bb09c62b3c4ad863f14121b0c5414221803a007c00d9159013a293c2b0943b148e23fc42c801d003e006c4fb89d3044235e41bf8dc084435f04a6485612876027cb578a47192a23fc42c801f003a006c4fb803b08e22f2412183af1ac20fb4632844710720f944e583f51302128c4e9942f151e1eac92584eb1172408431483890a560424027826d04de088414d44eb813e5abc2b0943b003a007c00d924b04861eac47f8859192a012c4fb89d30076456445d8ad70a3e138c2758a1b0c7e3ca45378665140d2a3e4e9803b116a22dc3c287830a6e0e244a780c32486190450386b714de1c74a054a479396007400f801b2f82532404f96af0ac250ec4fb89d3007623f40de90eb148e297c1d782430f6e363c1498a17116e1e0c4ad8389129e282406192430c822a0e366871494bf007c00e801b22b202745274a47af82532404f96af0ac250ec87589cb13b2007400f801b13a600ec8ac809d048211bc3d48a73116a1e0c92c894f253a0eec0728fef20fa190c36a804f0a0d272e00e801f00365f04a64809f2d5e1584a1d84a313ee274c01d9159013a0eec60a8a0d07ca291c52f88ff037a272c120846f05de1ea4539826b116a4964113929d12d2299e36a8cfe9397272c4ba847314c7090c50b4a5f8ac250ec00e801f0036283452389f70076456404e885710b225d42388a4f92aa29ca506d7c12992305404f96af0776007c00e801b13ee00ec506978900ba422cbb78900948f1584a1d801f003a006c4fb803b1202240c61588590de625d438981d8942f325442b85d10f59285645b835106a6253c561897510b21ea24aac47d07351ede45c88b51b1e23f4ae24561803e007400d8a17003e007400d91f100522b2c3618561003a007c00d80291596027cb5792452486063436188dd05a2274c4fb86270c7e16a44b68a0f1a3627a44c2896913b200ec1f28a151dce139456b8507185e201c3db85768d33211c34c4561803e006c00e97268a070ebc1218f1f08ca119c1aa8c2d1eea2a9a149c243075e1ea445b8389070a06e43c187ad21d617f40808103159e2f9c89a907c813f027ca1d802915960a4c00f801d00361b0c22dca4f14c50a4e04f943b00522b2c31397c129920a4c01380bb003e007400d89f713a600ec122845b142a28341db9279082e190407688bb0c7e158491d869709d2082c2cd97a888b7027ca1d801f003a006c93c809f2876009c05d97c129920eac12280291596189c149801f003a006c4fb89d300763f2431f88bb0d2e13a43c2923b0b362554bd44245813e50ec0148acb0c4e5f04a648293004e02ec00f801d003601148ac824514e6285450683b724f2105c8f08641253a03741e791b30289091600e801f0036116c531809f287600a456586272f8253241498027017627dc4e983790756190431f8245141a12746a983551e3e06ec06188bb09d22f3438386f7285e500c8b74245af82532401380bb0756027ca1d80291596189c320829307ca140c25784ad030e06c412292391b45091604f943b00522b2c31397c1299218fc01380bb07560a4c00f801d003627dc4e9803b148e091468d8969130a25c47738e7509ca2b5a523c09f287600a45658627003e007400d89f713a61c1c2e686f7285e3b9c8b7898b148e25642828a1a8a070f94281809f287600a456586272f82532401380bb075619040c6863f0526007c00e801b13ee274c01d89550a0a091450d87070dee50bc523916e8a07009c21480ba848b189c31f85030b361a7c77380c5036e2624095894f17922b5c122838492ab19040c6863f13ee274c01d8d1b24f24a6c7f788bb042213a45f3445b813e50ec0148acb0c4e009c05d801f003a006c4fb89d30076490c31f912721c6314446e88e1142a0b442d48d1b12d226144f48ee709ca173456b85770faa22ea149c09f287600a456580270176007c00e801b13ee274c01d84510526349c31386c3248a449c87188dd0c7e10542178a150b52103468d845b08ba05444b891470b9a503214ec1032159027e01380bb003e007400d9159013a0a7404f46338b56346c16791fa8a1318b43848f290ca613ac2bb409f803e007400d803b13a627dcbe094c9004e02ec04f8d2707bb0edc7ea42d59802040445c835906ae2b3c32b429d88a2117cb52409fa2b2007c00e809d00360b545398d0f003a006c00f91c705aa456400f801d013a006c04f8ddf053a45bcbe094c9004e02ec47d91ab07da203c1db83dd159617c44aa42d5853a45bcbe094c9004e02ec47d801f003a006c4fb89d300760eac22f91ab07da0b54223880f069a4a6c67c89011072215c3d087a507ba2b2c31985f11fe6539431a8f3287bb24bc36e807b11f222ac20a8a6685ab377405d429d804e0a7405d801f003a006c8ac809d196a240c04fcd0f14e5009ebe094c9003e007400d8027074a142453940278a124abc16a8027082a284a013c2d5013e0f748b78027287623fc14ec6f30dfe07660ec942e813f009ca1d809f109a0fb204fc3dd22de5f04013943b0a124abc1a68e971072007c00d801d013e0a745068a07243227dc02289d30076027452f8451151e111c1a18a8300f6349c42b82891d3a25c410f836f08665d8c68d4a8f804e))) (q (q (ReplayFast.packedGroup 6 0x421458d8ceb1b85294e0868b0f0b3e2c441de8ae91e4a3c8c1ce847d1ed62c3437a862d14a647cc58d86bd193934ee7a380ac993b238434d841502a2103a529c39d1e460ef45748f2508fa3dac586810d161e34ec64e821b14a532767928f2308fa04341de8ae9073a327269dc30914a532765878f6b161a095c529c3991d0e03dc5298b1c821b167c1de8ae91e4a3c8c1ce8029209a2c1c23e8d3f0042043464e8d3b073134fe2cf8b1100522c747918f25209a2c1c23e839d077a2ba47b58b0d0dfe271c6a18d49288205b46a78d3f162a00a46b08b1c9a9f20bc5894d498b3e2c440148f25209a2c1c20a843d23362c6a6a1cf250b3e00a48268b071e4611f44e38d4316360e741de8ae91ed62c3458e8b1114ea129a5efc5bf257a2f7a6a1c931290534fe729844b2e09271e2cf8b11073a3c8c79283bd15d234fc0148b1d138e3dac58686ff1fed34fe4e38f6b16222c3c58686f5138e34fc58d8d49209a2c1c21e8d429a9324846e18ed71a8f313c4894d43950e349c94a810d072934fe35e874f11c234740ea84151a4e2c1a2cfcf25073a3c8c1de83a50b3e24cc58d893b162e24b458e8269160e271c57481f71a4e105421c843b1dae50441c9810d1a7e05e46a18e891629350eadf96870726006c56f8f669a7f104c10d8d3b8612095a693c4d51b36343ea0983928b3f2ba40fb859f138e137426c82dd28260e4c4e3c48908fa2c741348b068b3f2ba40fb859f1a3233bc687801b0c26271c08a8b0d1a4e020c03f83410dde137c26e8029257a114458e8ddf2261349e68c8b1b2b7e2c3c693921109b1349e22884890be22c7268ccd191c61271e57481f70b3e1adc58d89c709b211f468e8b06938f2ba40fb8cef1a1e006c309859f257a271c2288489096a2c746ef951a938f069457481f7138e1372687cae90b3e07dc24381111a1e136426e81a5138f0b74a08844c8b3f07dc67789c70b3e006c243811109b20e64693867d1dc60514696c1a101e6008412b4d2783ee4a94a0d459f963607dc5188ab10c261dfc3bd86730de61c7c3958b0d29462c3c58e86c30d361a5c47088dd0be2111c2cf81b510d5271e0fb8cef1a1e006c309877f0ef619cc39585e30bd6528c58e939b09b2271c21e8825160e1fb41a78f569a33110c9bb4d0f83ee121c4e386e50c324d643bd4cef8676521a641ccd71d46320a675d25710c6155c1ca4ce583ee32d633e877e99571e1445d820f0f55328649988f899071cac00d4c819d023cbc70a801a98d307442134c3b8e5630ea627c5eb084d31264018f4498771cb400d4c25839e006a60dc9b32675224644988910efe07143ba4c1390be218400d4a7f82a629fa3aec7c10eb9303676d8b4a980b1b0c4724c018fde17943f94bf783a2006a5fac42d23f52fce1e48c8a97d3123c900449f8c4e2e120e4c4110816072424f49dbaf261d340af85c513b52f8e24b849500352f8639d801a97bf1034ace819901092f6e1a6983e978f1c148854bbfa60e301405040e18c4e490c31f916d01d203849234bbb8566104256bc93b2a2d2b2e3c18f7e8443123424582208d271fe477b869311c92ace3949252951f23745dc4a83839e4b7a539c6c316e529be9d7830b0dd7120400d40a5810a1bac19e9728814720f45d740a181420294051801a94bf059c3594a4fa7e2120426d4a4783ee19f47654a1b8cf204543348f850ccd281e3618b8e93ef1b0c5c549d38ef61de430d868693970f2c6f88394938f24cc61b84d889e7168c6da421387f60fe434b88e5042613cc2cf82c51e891f5647f8bb68f27136426e89732d191d76a1b933c868f0b4c1a3466596760d54592464b8cfa015c325457996be00a45a844f580ae3e0c08a8949038a3dea275c7d50d2d116e014830b2a421fd440b93aa84db51e439d873904d9111e47f82fd12050fb61ea8c4e877f006c3958e64874f1c243294359966a4a3c59241d990f612ca05dc49b0035027e41b88ba80f7249c6f78e81256a5f02025c2c11eb65d1418f8f4920f226b201dc6d5003f1ffc46e401b803e007400d9159013a09b45398d0f00750116902863e80771584a1d89031202012c3ae942f2da61584be0801b003a007ca1d89a51206240461589c700961d74a1785f1140e01ec42c89f700761c4c5e4916f088e01144e9809f1436186c96b867d1ac6005c94e87850f0603ec4a5409f8ac250ecbe094c9013e5abc11080bb12022164615801f003a006c01d89f7120626944e3875d285e1c4c4b5899312e2274c1c583c123ae3fec0f38d1b064212c2025c5612876240c37981d9003a007c00d97c1013e5abc1108561287624041ac87a5117222dc13689c722de216441c89a5088e30ac48191ab009627dc02289d3007617c43898017140e2f244b580cd00f626a44c18ac3020e0e2c50d861b0ace50d427f892f1ada13d469386d50af10e2e027854686b322dc04f96af0ac250ec3d5801f00360074615890313ee274c01d8359285e149c3898a1486b315843c9943a84db5f04a64809f2d5e088405d83c10ac250ec00e801f0036012c4fb89d300764564121845f074e0e2c8dd88b711720d6465a8a1712021eac379865103762164a178bc912d619ac4a589830a3e138c0848a1b0cde45bc31f83bf06423e8a110c01b003e007422d8561287628344e5801d003e006cbe094c9013e) (ReplayFast.packedGroup 6 0x2d243cd86571956382c007815d0186106c36086408f37149c3cf88bb06b60d744a5405396fe30b43168ae1154a29841d588950a76211c4ba896100a61e6c00b87a513d91e6e616862d0ca21e6a029c3ab024a2dfc5708a611af23614b04865301ee014c33e851b152635fc58d8057206e051c27f96da912b1c2c0828d788feb2e345cc86f516fd1ee644a87b88fd3118c6d547e783ea44923dfc7bf17710c56158831484db09b4bf597c08297037407b814a8bfb2e645ae81e3160115960b296f08aab598c32a8d0902022bc21dfcf2f09360efa212c92506da125c24a83be86db249448a891310d230ea16bc45f169d054e47b8b9a81931b3467f40398052205440681530072464440b87f701920b5c5d892712d9a239a16bc17d0fee0b5cb9c8bb9154a2e645a495ef10563a4c43f8b01069e0ef482e91e1083e3c4216bc7f706da0b5c5a58b9b11ee380216bc36d118a24f43fb82d7134a114421283d5209a551a212c7f7033a0c5c8d4436d918a24f43fb8bb92bde56144408c2312020c5c1ea845103390bae632870310562f1a064c815101a054c01c80c926f22ed213fcedd268a028213ed5bf14fd054e13e8029102a203401c919102fa1fdc0a9804104fe0bac5bf8a4517022b1459d884311fe4c34202910128c90bae3fb880d102a46440be8029007209f40a9804104fe1d14345862518a60bac5a58bb9119e10148808a9f17de27fc4fa8425261a1c5c0dd865700f20db2212d0b51b0a14a41b6c7a50ac90bae3128c6118a6010442189a518ca42fc175887f110206f417c897112ea27cc68d83f30c060c8c2fe85251956093213fca5904fd054e13e8029102a203401c919102fa1fdc0a98a59153a09fe56c8bb117662d1446f88dd084a1b5468d936716f640ec7a58e3512e109f640c95bf23225b0438e801d0d5e163c0b5c16b0141054e0148815007246440be87f702a628e455c8b491696210c47f88df080a22043d68901059244348b541538fee203440a868b00521d1476d8bb9154a2b84af7887f11fe4c343d68901105611b44bd897123b214942fd40db8b8e1eb200ec8bf103256fc01c80292322205c40a880d0fee5b0438e968702a61fa4357801d03264e8c49f80db0e3a1abc012802903b602fc33997c70cc61ddc2f78555032a0f54ac2962b181a210c43f41db8cce19b4337853481b709543cb821c807322fc13f86f3232205b4014881900721c74adf87230e3e006c15886b30b1e1f9cb848c9b17d245a420a80af03b62edc5c08b3504fa028485b80da84fb54ac10f928883b709fc01c919102da2064adf86b30de6076a01cc0390052205413f86f323221fdc13e836d12062e6c47b88e686db05b420a87f7188a074492a98092e12006a13ed19102da11446228c930071076e3f48c63082500e640a880d04fe464440b8bb117322ed45708aa500522ee453086f302fa076c13e8b33074a4b841b686b70d961fd422f8429277231b47d1803917911fd65708a6107ca05f45ae87f5059a46623facb33074a0d34c20837301ba3b321b6c34d0e9e1d3402385f91e2210a41668bdb156d09f60b681db082a2eec379836c83b71bcc0b6827d03b62ccc1b6c36d189660245bf86b7034635e46b68d8d01ee13fc5b780db17a5076e5708aa500522ee4530817d069a0e940ed91e116ba2c041b892e101ba3b3435b874f0e9a011c2fc8ab686db05b45f4801b1d5a12440d284130fd2297a0edc3b708be0d346d192e1253631b4257923b040a076c7fa427dade22eec159903103a24fc43fa8b5d0bc609f4057952b1666087c6d1427fa32205b413f8bbb034a1aba13fd19102da0db440c8815177e3ba405092bd034609fa774cbbf0b1a3b9635a819902ea02142be80a09da71b5421696b312e24cb44c6863303cd396633e8677172a39645bd4cc783ee19f43bb481b8cde331a06cc47d23e62a1c21e960f09ae13644b9834705a60214645934501b2028415b929510365a5c22542df8b7e136426b819f05be021274cc6490e8a1bd474c94d89cb31d143248ed300523962769c745176219242518bb329b237b62238dec9a8b0ebc14993551a8a041445a88b71946174c74b89749d9b07c49614ec9831206443a746a9822a1aa274cc029171139ee1ec892709120e4c48a89131dae17ac56f4bf182b62fc2732d245171139665c48bb1172a1af456c8a9d14b2181411548a5a00a2e6a437cb29114a2c92220c49700350c3e2498235122617aca3d886f27a60c348b88413088203640bc425b861e096a727c7271221390e42596749c5f434c67d4e2b900a46a2714c73926f9389e67f8aee9c2b38545c94e2596ba2c045998b9925322d22710c86710d2006a70cc269167d385657d8f99170d384e59e8e119f322bb2438d46b10e132e63798cb89c1b29ec805476b8ed63462701c6e5186d375e19d95369b9338ac00d4db9846a0f4c24983951b5b073ca074da58152029c43a4d9ba36a353cb9180ba9b2b2d4422c8b3c9b072c5458594eb1619360606d80a09a9f515c61d831a9a93244c0e88910813f0d3c04f4d438332103269fd1211709106e20d90f3129533ae55c8a7d0131327648a848d0035294e0fb893b09bd09d60538274938f5c8c641459f8676122c26e410d8b3e0ef45748f251e460e744e3810d161e294c583904d091241a42448b110c92)) (q (ReplayFast.packedGroup 6 0x2b845528a61232205f45ae87f7176a00e45c6832512d211e46d5887f0bde01c44fc89f10c4e1f3c16486f30df606dc5cc8603045607cc3bb86b70c7e166434f422b902a20345d88325063e2c041e1822a859320544068bb115c22a94530919102fa2d743fb8039171a0c944b484791b5621fc2f7807113f227c41938b1b062e106c3e785691732180c393853d07be246c2d086b70eee07cc02d82c88b43189c31f86970b3314042bb45698d725e4223cc87f13b2189c2fb930d0b8a171c3d387850f061a84283894f018a190a20dcbb1171a2b845528a61177257bcad1905b0fd222020ebc81516ba20345d88039171a2b845528a61232205f43fb81d7177257bcad1905b10fe220423182d51b55075e40a880d17622d7401c8b8d15c22a94530919102fa1fdc0eb866f0cee2e643588945160217f46be87550de61bec37b85ff122236ac73741d7902a20345d88b5d00722e345708aa514c246440be87f716de0e3c1ef81d70de61c9c5cc86b11b190f7e41c886910ce21fc440801b0bee06a46d541d7902a00e45c6880d16de0e3c40c87f71222246c4a28a330ce6016c0eb82c92e2d075e40a8b5d176a2c041e1880d103228cc2288bb107be075c258832705922c6a1efc815101a2ec4422884708a22d745708aa514c246440be8bc91b562fbc21484ac871f189c89642c98f2e1e2c1478289071e0f7a115c815160219245708aa514c246440be930b225d014e4068815117e012c2518649176200e45c68ae1154a46440be87f70c4e014c5cc86b10c7e1ee447d822b08a20b2442388451cbe1bcc6c6874f240a06bc658847917920d544eb8acb0a0d0b26313863f09462b84552887f110217e417782c90e9e06bc67f8ab685932204177887f0bf2354437d8a2712ea275c1fa97990f061c82115c81500721ac45c68627232208ac0f88db68457205401c8b8d0c4e2ed45cc880d232233fc313864101ba128c5d88aa502fa1fdc580822b16de36343008d510baa1bec5758754845719dc7c78b3319f20d3407b95c51d962c6a029c815101a22fc5da804b2322014c49695a3101a2054af78bb9007246445d88b8d15c22a94530817d0fee08ac5808c650e1e1c3443f8881221a2f2416a8bef058e0b241de91fa85ab189c36085a10c7d08ae228880d102a57bc5dc8039232207d43a2864917622e345708aa514c205f43fb867304562dbc63286f30e1e1c3443f88810bde0c5c8868777225e4af416382c924ba4ae2115c815177219cc228919103ea20345d887f70456581447f887f0de617bc5ef8776845719cc6bd81152822015cac2405383ea2ec40298bb92bde568c22887f718ca1bcc43f88810bde0c5c60b877a80a7457474092c6809708ac40a8b7f117e2ed40298b0100722e34316880d17622b8453091910fee4bd45dc8c2d00962ccc1d88d7702021bcc385865708362d7449685691072211c48b845105a915a60fa87f710fe17bc3bd86b71111106e580810115c22a94530817d13da1e9429d404b902a20345d88039171a2dfc8c892f5177208ac3168ae1154a29840be87f7185a012c32a86570de61c2c1a58b5d0a7620e4423941917921e6c5a4404b902a2dfc45f8bb500722e344068bb10c5a1f3c20d845127ba12242498b5d1692105c79c834f1a4a0fe43c2804a883720545bf8053160203ec07f80f700722e34616822b0e8a18b44068bb115c22a9453087f725ea2ee42b4887f110225942cc8bc912961e1403487a70ca2106a2ccc2e9063e30ec1a58b5c8837256c4fc841a8ad330b43a2862d15c22a9441c88471cbe24644ad86f3187624b44fc8d0916ba106c6da92e51635106e30185990b461a5a115c81500722e640298b011f322e32029c81516fe20345d8803900a61fd4115841b09462e645528a610d6239aa20dc22b102a22fc5da805300721fd45cc880d171a2dfc3168bb115c22a94530919102fa1fdc3e78b5d1b8a383c61680ad0ad2149c7b18b99171a383c2938c2d0c5a2b8455286b10d3214ea115c81500a600e43fa8b99101a04945c68b7f0c5a2ec4599841b16ba1ac431f8d8d240a431c283822b015a419cbc9906d13a9106e40a8053101a00e420d45038156029c21382b888370f2c5cc8b7f171a1ee405684891e8d014e40a8b7f00722e3445f8bb5101a2ec48c888170fee014c20d85030cfa196459992f517721f9e49687368cb32ec45bf8b6f0a4a18b45708aa514c21964485450381ee128c0f98bb115c22a9453087e7148e2c6c44a8149073a0f2c599810504860d3414983850a0632c244acbb103464bd45dc892d19ca17bc307888704420c5c94647e783e62ec444a941503461f9c49692f5177122565b7852515c22a945308b1b1dc605341e58d451665106e40a8b7f083619f403c8b6e8e6f3cbc641441ba32207cc40a8b7f101a2ec401c8b8d08361cdc97a8d7917721bcc49693810ef2183c95e822109b11cde1ce83cb07aa2ccc39b8b1a88372dfc3168d4116dd014e0f9817d0fee2d743a2812516fe18b45d88ae1154a298461692f51772014c599841b1af23614b04865301ee19f42938a5f16365c5c6da884723b2180c44a89f5037206b44734a5f80ae2f0a473cbef064a382244acd790c5a2f2470589d720ce190c32086c10a0d106e5998c2d0c5a2b845528a610de61c2c29d8839108e397ca0c8bc908a2) (q (ReplayFast.packedGroup 6 0x23049148b488f2f19bc0698b4b1b3a198c333851b0a5e047408d93b504aa28bc5a19695182658643cb8b408c0b2d2cbd18b37168e210c47f86f30cc63e0c28d8aed16821e9c46088b715762d22069cc1701a61c9c33186671a02247c5a4892d005206dc59e40d3982e00a459e810f0ee62fd459f810f0c4e2d2435e837914722ae453e86410c0a23c42028e610af61bcc06986fb05a206343338bef01ee2f2470b90c2982f00a459e866f0cee30367088b3e97eb5e8c1d28b4697a718b451c8ab914fa2d044608b490d865eec3208d6d01da13a492288dd0f1610cc4019820978f06e44814bc38bc631a258dc1cd02412bae5ff88b71b1d2a5e1df836c95272c7c354810e94ff23c45a44a33967248cc59d4a0d916e1e8c1c44a098c4e35624f6ca3915722c7c70b8dc093af07dc1e584dc93ab088448a49d38f82386a24ecd9b10ba203c93495211a921272069c7030dee034c5a549198baa24624c3c6011aa2221c986891985e225c2478ca390c4e1ae432088e1031a18fc46e85a915720b4468d89850d3603140af81ab0e9d1f8624483c909ad009e1a1861b0f8229b4459880f103e209c6378ced15ae07d42f58fc709b60c4c01342ef85de2d021d8c6d711e10bbe5a38aed07621924adc837914722ae453e88c11692385ca9f95231af210cc21a87130e222fbc90e4015a0760bbc5a4820109462ae453e8cb3182a0052177c1b90e2635e200ac4512f462d1c100810f088e0bbc17a82fd0de61c2459e87e1073a5dfc0fb84d909ba1e4c16e80148fc3111c3848b3d0de60ba45a08b490402043c58f87e1168a22043fb87f91686246435b88e11a0610548668aec923352dc47d86af2d0e112cb188a0c8fc32c7cbd18b492a7e18941008649021e28e455c8a7d10ee239c4b480711422246435b86ab0d5e15bc4c387e1168600d450695f91dae274a4c3c8db0bae201c3f288b70f0e456a48cd53f0c4a238432088dd1fde0d8c2eb88070c5e253a473c2bd0f1e2d0c01a827d14192346893803b1a3628848e589009197230446548cd8316306a100d7a3168e2cdc10083b7021e1d143b988cb969628e455c8a7d169233ec1ee8bd5224e40ec44f84611da5227e2318e348553212c230890084032c7c10080ab014e1264154913327a50806bd18b47166e20545a28029167a19240878b1f14722ae453e8c3b122a244422883bf09364ed42e185df2a1e227c35b877b0eea075433e820115da05f41e186c1096248846d5489fad86168240ac10f163e5c8c61d89151222126c43193b48e7f24941e68c8309125b641888392821f168446c810f168e5a8459f8b1f0e7e2054a478895924e44f4244891326b6313a40ac81509125b2240acc43102a0e5446888cb0cce1cec9e9481580520454709473f8b4223640878b472d422cfc58f881516761cfc0248e128e7f0f4c33c81151ed601243348f830bce074439f4815969631742288d0315da0f4cc0783948fd32ef40f247218e0a2ef43a7410f8b422cfc58f8721021e1ee609286cd118a2364461977f01d6190445c8e130c8e23746c8838109fe39c2087caed0d9a043c59b87b916963b5c46e87f714fa129c59d93d9022a114424289cb1882283441c81171d8a2cf2390cb07077616843908b1e8f1718149214721967e236458386cd157229f40878b370e4222e431394f72e723a7459e87f70f162bb40758d910c8e16a4563478b80522d2c1e5811513960e5c41c925f022e086c3f747218d9a3fbc06486410c7e2bb44708d0b0b520dac39086cd021e2cdc3dc878b16951ee61e5802909122cf47b5879b872a4d3c59d478b8d9a043c59b83cb14fa342c2538b3b022a272c1cb887b1f811c86366863f2e1628e455c8a7d11c2342c21983631a3625b445d8a0f09d2233238cc3cf0cee13d2350c35301ca0dca34cc91f0cb30efc79785c5987624522d0c7731691166e41d95028a7f14fc31f4599973218045d844799f96261a187c029061d116e45b8ca28837231402e43df80920e02196c3b517e905d6183889e82d3073c19640a182d202820b7c16f0141046e08d80a081df03bc05040f182ea0282011c02301e103ce01180f282f3008c0bc417b804605ea010c02102f1048601081208593126c057424595ea4914580422b8d862c3a0ebc7f116a106deb36924480a708b414282870f76016a025c815117e014c5ae804b03ae00e45c68627101a19245d88ae1154a1fdc0db86c105aa0e3c31f8db5110e21fc5b784ff16360c7c41c95ef108a210c3dd822b059224444a2874507be106c12281a912b6282438c4245848a116c331441b8c1e14c42b143df8c4e1b0431f859b0d2d0b263798727240a2e62115d5ef10720b220dbc815101a2ec445f80530096075c5ae8039232205f43fb841b036e220441c822b08a20b2672f89130e4e2512115c815101a2ec445f8bb50fee014c4408845108e20e48c88b5d076e012c5708aa514c205f425884ad04562ccc2148a971a6508ae4068815176a2d7464089450e4e5064ba28b48836f1fdc4068815232205f401c8bb516ba2ec420d8b8d0c4e2b845528a61064a25a44ce81b7108a36ac16486f304550b2640a8b5d00722e34313856917321c9c115cde5102a20345d88e5f08a22d741938325195608a41158d25169108ae41c941916660eac6e587a11b1506de40a880d1762) (ReplayFast.packedGroup 6 0x30ea01ccc9510ae296a00ac77316921f1c00a8b3914722ae453e803901a6385c7f788e10866043c8b6863f117625a42808520821f2d24bd188c30072034c58f8b47074a23743fb810f15da23842198fef1c2e33ec3e38a7d0c4e18a4a7b8b3d00522d2c7f991bf0a3a200c2d2803b168a2d0c31b8b3f0eaa3f9455b46378e3a19cc638866302264e2c27d97331ab514760148b4b15da1f1c51c8ab914fa25a4830894f167e080c38e867318e2198c6d08d5a821f5e8c0758bdb0c8e490c10f84ff102a2cf2069c0392f46230c5a48b4711ba1fdc0698aed2efe03ac3208647248622e427f8b3d11da3642069c379021e2d2401c8cfb166e034c59d82018ce61aa2069c01516722d2401c88e108663fbc3e38a39157229f43128d651ada45b41b1850112d214846b14039af46230c5a487c7002a2ce451c8ab914fa1adcb5086c30daa2cf40148b4b01a6037407580e50c722bb431b8b3b11e20de410088df086659b41b18969007207dc1e58d6313023b8c28e8145129e03dc10187891af226bc5a186f3260d080647883792f46230c35b96a116921b0c59e80d301d62bb431b8b3b0c7203940148b4b0daa1f1c00a8b3914722ae453e87f711ce25a44b68981141e14744a782030bae1fe45a19687089626bc100451d8a3a414c97c8106840328e43e38ab912da283c3fb83792f461f3c403887713da4ed476b893f040127b6a9097312d220e6a473c7f700522d2c15e88050f1e2d145a188e72d0e112c430827d2f4e1fbcb0c8309135e0e6a478d7a30d6e5a845a486c3167a034c0758aed0c6e2cec0148b4b0daa1f1c5a38a39157229f458f8e17074a40ec7f991bf17922fbc465c4331d3e237a31bc0150e3a19ccbe340d396921b0c59e802916961b54b5086b72f461f1c5a3801514722ae453e80d3163e385c46583a5086659b45f78ff3237e2f242e1903b16765b0438e86af0c6e02fc9d081f70ce602043bc87771276187a31bc0150e3a4ada069c63716921b0c59e802916961b5436696a10d6e5e8c46187c7168e005459c8a39157229f45ea88df166e10cc68d89591326272c01c8b072156338c7cb88f115d900e60148b4b002a2ce41e480d307260e549a2823b04a603dc6a68b4300f200e4b43844b16764dbc9da49cb977a07a2069c0291696114406991ab2d0e2d0a478cb490d862cf40148b4b2d42005459c8ab914fa499c59d977b2076350438980f712e221644e5463796921b0c59e97a311861fdc46d86370c560d4c321837509fe23b610f881587021e7231bcb4911b6232c3fb96a12f46230c3e38015167228e455c8a7d0c6e2d0c3fc8299168a20541b888b906a2190c280894e902b5e8c5a383bb076e5dfc5838b370f6a24ec1a181f71dae3afca4493b48c6f1fdc5a486c3167a1adc22588db0daa5a843e38015167228e455c8a7d102a140431b88cb11da23c44b4894f06a222ec105837491e31fdc15e8805059e09f45a2837718265ccc1ce87ef135e4ebc1ca48ed8f8e5e8c5a38a39157229f4576977f2a4636fc31948cbaf462d1c58f8e172c752056bd18b47184e190c57688b929ee499c1b883a5163d1f1e5a088c1182a2d223dcc3a5069a3fca39bc8570955193e1a683a50c0b10d474788e085df117c1ee40d3890a121c9da4015802a034c58387bb16810abe387931e81a7005415780d306f2043c3a280152f46097c1c08b3d0a7a1f1c46088f116922cdc361862719fe55e4576867d0d521f9c39b40d3802a5e8c5a383bb04be0e0459e853d163e385c1218bff266e06e415787c70b4223c45e986051676034c5a542af8f662d02013c61b255a007647a8026802b1684bd188d911863054157853d003a1d1432787371676205459b893b29ee2d2c46c82ef120623fc32980150f3e5eea177c01d16760abc3278b4b11b214f43a287370f72205459b893b29ee5e8c81d861b14722ae453e86f30e121c4c59e8ceb12e2273ca298aed05de33fca9f84730d6e346c8d5890115ae0af45a1883929352056bd18b47076e232a3dcc859120211bc00a846112762cda39bcb4b167628e455c8a7d168a210c81d8c650e26486c60a84052629193e157801d167614f40148b3d16822f4c4608b1f0c9e2d243618cfb166e24b439b95788f2f24b43c68c828c9f24a440a42af803a2cec59f82af169600a459e86f50ee629fa157cb3f021e0de437f844713d9007632480d3169600740878bf5055e128c5a0810f06f25e8c5a38b3f14722ae453e88c11c2e2d24b508d0b0f723fbc60a88e11d2a3f94219864f08de418455b932a8c9f3ccc48042af803a2cdc5a088c111d900760698b4b2f462d1c337801d06f20abc4098ef30de6193a157c01d17ea0de40698b4b09462d044608e1716923fcc302893b055d181660a837914722ae453e8b452c86210c991921b080a24045f78f87144e285c442824317d90abe00e8bf501a62d2c5a0866f0c360abc33394530efa03dc57681d51bcd0abe37987250e5235849da97d3168509560fb893b07d9007633797a3168e00741ce8a932efd007658f8b410cde18143548aed11822d240759243167a286438e8c710a3614c4297811d0236295c9da8255055e0074b4a87ef043e20e46f58d908d530f2c35446058cde034c3028b450c36034c5a58b370f2e1bcc38e872906622cf460988f12f46230c723939891e3))))) (q (q (q (ReplayFast.packedGroup 6 0x1144338867f117a558253fc93f092e125400d892518762444431849308a219fc3388a7f16f62bf475c8b2e94ff19ec338893f0906125c24a801b124a30ec4888863084a55cc41c802917a62d845bc8a7f0ff24a0a5e9c67b0ce224fc24a89251876244421280290cfe23ec41b849310722f4c53f8cf517c12f4e33d893f0926114433f8af11d722c8a53fc6c316e631e45c3493f8ce219ec33f892506da24fc5e98913102a2454a3d8c3b0e560c3453f8bf5a6a64f4a5f0cb6915f634dc5964bd386da2a4e54988bf17392b4e0758af495271e04bd188fb0ce2027a53fc8fb106e00cc2aa493f8e8a238e45f8ce8902b24948f185c48883110448a43b191c621d20bbc1770c3a2e820bbc3b101a62d54528893f02ee2e940148b8514fe20543618627248a314431f864105a2346c038898513ba3b9c2728506902b24fc043808901162052466c317115d0e9e298856a82ef034c5aa88c507622d9c7a88ee1074e0e043e08039170a2c4c157921502ed0e9e1d88b671dc22a4c5c8861b01a62d547a887f711b2233458983a714fe00e40bb8463177a240425888391e1529fe069912716a9233653f88cc9527034c5aa92f7127e409c993968b1029233612f80d316aa3d4401c960125ee294449f8ee110ee10b467d979507ba118c40a897100d6233253fc0d3076e2d5252bc72915a50ec61d88ba501a62d5452b846314f6240252bc0d316aa0ec45d292f71ea21cdc49f912710290bee3d582fb0f4d19d62318674943300a424f426d9246478c714826c940b020430c85bb22e518760248a1881a7034c30e8ba081a7034c1d8c0291431034e1d880d317222d9c5d28b9d10022b447a88a51127e1cdc7a68d4d145e35848d58dd505f2147c8b58a05220a3fe250dc67700ae501c6bd81eb1f063c6400d43b187622e9429e80d31722128c7a88a51127e58048138b9d15a220046b08d4d235628bc38282f922d6256c88289e7196613b44eac37d11750ec60698b911ea2294449f8029170a0ec45bb80e18dea1af407043b19dc224ac1d88e291dc224ac4ea43b181a62e440148b850d7a0ec42f786f30e990ec637980d3172200a45c286bd1dc23d44528893f0fee52a40738b7701c3238416880e081cf1ce45f040e18c5a1954764874f1fd622ec34d81ad019a346c1f7945c81a73b843fb80e101ce186c06987f71dc224ec073861b01c21bcc46283b11749039e0708ee116ce286c073834301c21bcc5b38a1b174a240c22888ff1072039c770893b0fee546c3b18a5694371bcc0148727170a376c5bb40e181c200a45c28a1b09e349bc57c40e992760d0c52d40e19dc224ec46284a31ea21fdc5d280e11626580401c80e716ce186c0748341226222cc41c838111fe24043d48d8f170a29fc120817700be1b248818cb281d33b8407080e716ce186c7a88ba500722c4c50d8af9127623143fb80e902ee29fc1d8c8ff09e20ec253fc8c50fee06f4387890107632e1441c838111510d764008d61235645ac5174177927e2054a468b9c81d305f404280e9076218949218b77170a19bcbaa40e791b20e9c7a88ba5007258045898a1b15f23b8449d8745118a128c528893f0fee14f402787cb01ce0c5c1a0833b1e1209bc1028243048229fc454883911fe240403487a7037a205402f873112f632cc1ae817694ff0b3c30c8613010a006c0be81a91cad039e50d8af91ea22e9401c8ee1127624fc3fb88ab0d0220e417488ff120206f4073881481c356940704a5b8c364dea070ca5b03ea07bc7708ba50e8a3d44528893f01c2186430d8613010a2d9c00d82bd05d2580401c8b9d1ac221348d58a2f15a201a40de916b12f629f63648e9a81c33b841a18ba51276231449f87f72a3622cc41c83810f8223fc5c28b670e1a4a3c387890116ee03843ba86b711c2105426b83c9165611bc21a881494b73b841a1893b2b4a295e26d84dd07922cac50d8af9082a0d348f04a1b9436295c50c44f18c4e1b0c49f88ff1206111c8a38697036a173c278881494af1bcc770893b118a1fdc01483810e461c7c5d2801b0676365c4554a1b83ee3b8449d88c50fee514c50c8029174a0e0450d808306821a04455958b10720c4c5a089d72c89286e50c8029174a56fc3bc867329d928667a88b85248a189c9218363117523c630988f093db24a470e87d19876244234ec1ef1276226430c8a4e89e3017c36488e103061a7434d84f10b9e1f442bb8a992051039e21a80e711c2062c671493f8ffe2e72070cb851baa2e443398af90d860382478c92b1df123b6399872f00351a064558ebf10e918760248b850d86127c30e915081c33d4424f8b85173a1ffc4008ad114a22a5445d80e12486083c1ad80e90f5225643e8898b1dcd1876462861d0d0201244768ba514f623fc3798f831a7d239e361878a8d0319fc33c86810092239a476cee11246012424f8b9d1b724fdcbd1461d9742012424f8593973a03d4617435786ae164a2dbc5b70c390a5614a8d30902b2e744008e568d5319f495243b38e264baa1d3c6a90766538458983bb17420e8459597bf16ce3b8c40a8049170a0d245bb8525074e39ec5d248e79e7a468240ac7d9203639ec50d47c7890a121c00d43b396260ecc5aa46a995f20ee4589463786820212290cc3b122d147628e81c700411476b5481c702f1043ea4980d3a952) (ReplayFast.packedGroup 6 0x23642fc48bd9e8a0ffa411c62d185d1c6e167943319191bde04981608d470124844907e8bf31ac468e45bf9d46304c6f787d089cf34743618ac909ce012456e44e78d862b243668acd08460d3c8f08aad09ce189431c8ac506e2499c2c1c3a51569139e1a784230d863b6c3fb88c51592139c0728375043e2b441c08fab0f39139e1a788bb1db60224043805f09ce26244d681610632586a273c34f117629a45128a2a87af139c7ff42258b52169c4724215867624ec0fb8a5309ba4af4a1e4189810601fc377411f8a7a35047718dc681a722fc01488c11772047c35b80d3044a160c5d681890429089601488c117721adc01488bc83130f5c0698029118208945dc40d3918200a408f86b7173601f40148bb9117a00a45dc88e1082a034c8118035287612440c445838dbe56fc77682ab0d4e16342df8412823f00a41eb811f21bd0f5e014904b0701089635b80290dee44ea10accf51765047e46c80290d6e047c5d988bf00fa56fc36f8cf51bfe22f45d68eed05561a9c2c687ef2fb645f208fc0290bf21bdc5cd84a3166a0d3446c86b714ca2aa434588cf20663fbc5a58c151bfe160c8118035003606a424083d70de61a8c476874d0e9e55d43f98b81106e53348ec81250522047c68490b5218e3cec7988bcd10da089410a458391b2160a37bc6b7005256fc36d893b0682208c45588b31d7e1db445e869d2b16006a2fcc0290d6e44ea2c1c02917722e6c8198b4b1a42034a2a9d04b163a0eec5db40d380522ee460a8029177201245db88f719f62d7c5d68a6515521a2c4678fef11ba238440081c10aa6034c41b839d2abe0ef49358b0283830d8cbb940d380522ee45d688f711ba2004532868b119e1ffc68d8cfb16be034c7f787451552154c45a88371f2e080c0e0970908fe05b4078840b05220c2415180850a1a160c27e851b2d321eac58e824919e62cd20e0c2030bf200a4476801b0382114423e937f16690706206840b01e20adc6ba81c08bf305cc60145538c7e22ec2d48cf083133ab41eb41698bf21bdc3a6407d82d22ee46389577176601f45e541539ab6360203ec1530a7a2ee44028803174a2b94532818900fa2ee44028a6510062b945cd8bb70a7a054c60a8d1b13be154c31f8037116a18a43a685f910f214ac3d3455394ca2b9429e8189160630544b489d90946141c314864101ba154c3a78adb1702075479886771f1e06bc67c8b34831303ac3208c15304501f63798b9b02a62ee440287f910061fdc5728a651606305468d898513d222f468e81890e36320c00d858d00fa55049648ee4990711fcb258587265d1c6e5dc8b8f027a490c37b8ee70c7e13942bb41898de6120431083d71e4105a65dc8c712aee2ecc5e58bb9100a200c3fb815317362dc43008bb909462b945328d8d0eaa1bcc0d888e1082a062468d895913fe264c0f281250d1222f467f8f991a06559cb51813d0e36199c2e18169003531c60a98a8e97973e9c71e45698df615a2502c99f045124164ac89691316253c2728ee6917b34745a5435d8ffe0d72170c2e10342021242dc6c3170d20d630a850f0ad916fe5f484910035145e08987cc84b307bc52742398fde1fcc2f285908287102c248848f0035050633d856d0ad613dc5e5413b8f7a24d430d81410276020c2de982c82770504502867b0f7a24d446b861b027645fc3ba814303da07cc78c885b003613dc665882f0a2d04ee0a0867b0f7a24d446b8a0507a6186c45e8213117e339c27b804910b6242409d81430cd21df448280ab02ae50d20a0c7bd126a186c33d88d7140a46340a1877f0b7e22fc8d3877d0bce04ec0a083d3117a084c02493ab12121bbc03f8199305a08e441a89050a5e1ca46c0801b21665bc412c9694920b1bcc3a180a71d5a50d45d28839120916fe04185bf305924164098904940b186c49a87bd0cf6016442d856d09ee28145e5c8bf0a2d03fe07f80fb179531a645f8c48989b262c0af869e989702e4a204c49973a20ec5cf4c4596a21af45ae4c43976220ec5d54c1baaa22eca60bc42314252f8643087ee97a710cc87d9174952f12241e581f713ae136416e8d0e858f21fc44382c705e22fb2549c6f50dfe15e253bc02916bd28662928b4c8d071af434145f38dee1aec2f9874c892b2444489849501cd24fe61d8440846308c414449258d9225a2109c8bf0425066e393866303364f2a471c8472e1d20563618b268e7f20dca2c46718626574a32dc9131222125461d43d192225b6461d436da8963524b6c801a84270f441b682130e7e109650c859287a3084c338892508a2122c244848d18762cac00d83d102ae17a40fb866315f23ae45bb43d18426122c61d8cfc8427249410983d1093230ec488821307a2126424d801b1876249454b867110c6177c3ba86b72b610f4649282130ce2286448a8c4d0de630ec5bb94ab1a122d9c21283d11c9110964928213152e29da109c425042620544f688632fc5084e21288bd174600a45c28a190d86196cbd188bd1746549c59580f514a22a545688029170a34f47a88cb9042510967cf8b552a4e109432d8b9f084a5e8c595910100522e145288a9515a2286469e87830f0a361c6248bd4884b1094a9946718e8a238c3388925152e24fc5494671917e19c447d88370cf619fc5b38b2b1a6e2be253fcd3d164524fe53f893f0926)) (q (ReplayFast.packedGroup 6 0x1cc5d791e115f901ce03985f900e61a8c1ba842311c23b6c3fb827d043e0e04411879d09fe1d5a411c42300e6609a3abc6cd184e2bda1bac6a3214201ce3518423069e1d5c8ab807282ab21343ee40738d461d5c57f815500e623641f28b1906ea2cc41d1882286eb24ec1e4837490471d5c3518abf15fd1d5e0aa8073084623641f288e107221d5c3e9cc330bad1d5e49d839d2c920dd408645d7869e139c13e802f0846238476d85ab0e36106ebdb88ba872309f476d82cf084623842d5802f0d26139c1a7841a82ab09f4017869309ce108c1a781551db623842d582cf0722106e20d83bb18661f4c94f43918d465b94538824507022bd2122c27d1db60b3c21188e10b5600bc27385d7124905563518aff219e2c643da8ba080e701cc12286a31542170c13e802f0d26139c2118edb11c216ac167838117161b247a58155253d09163518381048901ce30980a9127609f410f86a308460f940398edb11c21fdc35b8ebf11520d0442f85eb0bca17a40bb8ad70f3a0214286850f1d8e091435687572d5219b2122c42311b20d3c8f0824480e7184c49d827d043e1a8c21188d9069e0f9457f80eb217a305c1b88b1916620e741a1828f050e22cc02d87f718e223941c889f7103601ca37bc145029219f477144cf83ee0b14529437586861f1c26e8c7103de03a400d805b30650c66152801a858b184c75f88b11d824af492d427d869e108c1ba802d0d26139c76d88e10b56063c411827d12b24a7c4c588bb0fae0fe41ff81b5018a32e213ec34f08460dd4470818f1db6381404986a3058a42541ff81b5018a1b0c2678161131226f413e8bb708d21164464427d869e108c1ba88e1031e3b6c16283ff018a42540da86c302c204ac26786cd08a2200415e83190dee381404984e711b20eec69283a5021a1ed44eb8a2b15ee2bec1228aef006a5f4c13e801a9457114446c8a2b135a2d7c0eb8a81194e424c81d8b4e94571b342288b9b1522424c9ec903b2975275e1dd810d074a2ca459082552c9126b61a189579276275a464c05d078d208e1a7842306ea18e44704319869e108c1ba88e10c720d3c45d8edb02ee1f3c211837511c2063c2d5802d0d26024c2738a95174a4a7c162909507fe03143c2878312a6255c4c589b1248a0c6237bc693084638143518baf077a2bf41d28b2f1a4a2d641a78375012623644708a9d07ca58ac5d980dd005a0e74b6681f7229e18e40728b7b11761bdc5b594d30f0a1e0c684801712961c4c7a146f79cb23ad2349c4e70d461bdc52e809310ee2a7c4bc8985182a2edc844842311c23b6c1a7868f10460dd431c80e50d2622ec18c83fa8def422437b4823805e3b6c21188e10b56486c74484e7069e25644b6871b1316267c4d888bb0452328c06888228def1bdc0178edb084623842d5921b1d12139c1a78c15153e25b44c28979133e328c3498371077608a40068823840e5a0a349cc150846238476d834f0c72039445d8161036a1a4a37bc4230126238476d85ab2436139c1a78375005a063c4ac896d12d2262c4d8863901ca22ec3498319155228aa18cc46b08da0c644644693a872542437b83188baf108c47086c91db616ac273834f135a208a049c4e7084623641a780290bae1a4c76d88e10b56320c6498c3118420dc461982cf12b225b44c589b103ae39947448ca3018a024c65cd24502c1024e04984571e9250e2651c423069e0fecb0d82f51e91324e21188e111b20edc0eb48238e3622ea349c5d7118a00a43518423069e1e4c5c58baf14aa2ea441186932e32457252ac92d1bde324a478c727125a46b452a4793918a23c43c98c93925a2fc47518867003529564968e811d46006a3c9c4230f2600a452a48f188461e4c01488f114ab216c47048f1918a24b46f748bd925a0e741dd83bd021a22f461d848b066e13740fb8afb1e5e592245ec3a5125a00a466b9245164d1e4e462892d0bae108c46c83e51d1222f41ce83bb074a0ef458b8b2f15fa12240fb89d70f261364a44833d27fe113461d801b0a4206942ef877a917b00a42eb84231d122e2454e8a591842139c2118edb11c21b2464982988baf231401484e708460d3c43b8edb11c21fdc2d588bd14aa1f3c4008177190623c4618837118660a640388a110bae328c9228a8c99470d3c31c80e521b222ea2ebc8010b5618e42eb48f192520e741dd810d06861ed447888ab10ca006c24691ea992716ac2738423069e1e244d688ba9907108c47080290d4627da45ec42311c200a435189f7117a320c21188e11db616ac43b84e7069e0edc45d8c3118662f4c617929e917b320c21188e11db616ac3fb88c5125200a4273834f147a2a045a888bb19261e245ab87ef052222f4b9f83f8917b0d3c46289291db6320c64988bb1876328c48947898f12200445e4ca38fee1144a1c95210fae2d5a649c85d2ca9320e21188e1005223640eb842311c200a4351834f13ee0edcbdb4c7189ae52540ce4c038d862e125f8c9131222122c61d482390462e2a2dfc9290b7d2ee642e87ee94ab2314494887700521a8c27384230b7e271c42d8ba9170e295459688e5074a189c7e58c21059e4a7c112863e852f1ed496741558d46297455084e72872542414b815517e1208e4118b7c93bf1ed41a183c9051d22f67c087d7117926b63488f8d040e586a462c0290bf3) (q (ReplayFast.packedGroup 6 0x2c4059855301a22b142c1823f15620f1c194cac10a4a0ca21e3c1f7079219f43dd8a4700ae3ad4bda8111106a02140d081a303c2006c3078f19198d034611f8ab10792400c57080d1047e2ac41cf80b101660e549ec83c681a311f42448ab901a22b922c1c06100c6021c044808b00be395a2a9d30f155914460398ae089cf0e7c05880b3261d11ee79f86f50dfe233a1cfc39f076e2af21cfc47b0a222b641cf8acd09ce457c467451188f60e9455a83bd155a0e7c566839d0a222b942a986ff158a49ac3668d1d1571154e1cf965a8a2308fc558834311f624ac3f088cf082a15ea1cfc583073e0ef4556441b8f6a323a1cfc23f15620edc55e81f7073e2b6485f883910862b944968489291214821cfc39d076e2af411f8ab101160224043806300be01841a1893b04aa1f1c26783918f6a395a11fd09915ba0eec84c8add047e2ab4075839e847f02d4058900315c209bc1218ab5016608fc2588abd07960e44562926b00e62ae21c8c3910a2208fc48186f3016602d42588abd0c921bfc2d78acc847f02d4058839120062b84137823f0f4a090c55a823b08a223f420d90b5158908fe1c8851120062b8447f86f30aa619246aa8acd047e2ab41f68abd0b5f24eca299332847f0184031909915ba0e44288900315c2154c4b288ff016a02c4137823f201e21dc53480b3144a0e7c09980c30ca22f9c5178a0b100e0dac46f45538722400c570890108a202d4058826f04862ad411d8ac50836154c556441ba8b6106a2a9c0b5016209bc1218ab5047602cc91581328a230e448af8ad887f70fec5704391872211ee8018ae087f7230472b43c781ee52021c8c39115b22b9484c8add016a02c41dd807307f609bc55c8ab50476124c1cd83ed157a24ac6d691ec87232b9484c8add016a02dc23d8ae1072201cc1e3823b04862ae456a8ab509262214443839b10721fdc3f787ed28320ac42f18c2489cf1af47f5447b95ca02d405b847b157a248444283fb1072494455a447b91b2426456e83c1010e02240308063016a02cc05b88851b6a0fecbca84b11076105c404847b13a22842225c6b90ea9106e1f68abc87f702d405883a1126d0fb6216979485b70b6c11943c7816a02dc3fc8886873f02c405983c502690e4605a80b1077609ba1c0c9730a390ca605880b70a910b6648088ff037a0b641948bc915924a3c5624329951a4a3c54442d98e221c345b9427da21a0ca2122c8810b5e0b62112c1ef0eda304ca8d418580e62d2a09ec131035a04d2069c415288101ce0498073030a154c7e58423069e024c03981850d462edc58e827d04463e843498aa9005e139c069813d12d23e3445d8c050f124a7a09ec68b044a1b1c09e863e81a70914211834f012601cc0c286a3174a41343498bb304fa087c5c783810722290c2cb80d312761fdc3ff879d175a5f4c01a844b0036144439194532b850e4613e802f01261a8c0398bb7030a2c747d084e71a36108c1a7855306e2088c5548f9701ca22ec3c19056848b1a8c0498073176e0614211834f0aa60dc413e8b1d04463e84554802f0d26139c5af8edb11c216ac0c7929f08361e1cbd4418581261a8c0398bb704be06141c882452d26175a1c8c18504be024c039827d005e139c211834f173615ec76d88e1059e16ac4ac898b0bf20fb4006820722890916049869300e62ecc1a186a3176e24ec1c8839d077a557c58189ad0f8e09142674391812601cc211834f06e20e44049869300e62ecc5d287b5084609f410f834f06e20e7c5b880dd12760d0c0c2825f005e139c0fb83d504aa133c1438451015e50e40e68207058205241148673133e20dc8b6896c873f0d0c3e08ae7072303ac58142458f6a2e920c2c0930d2601cc5d986a3176e108c1a788e1220a06146198b9b07f60ef4b49955f08a226b4581407380e6097c60a824480e70f1c211807311c23c941c887d2848b01cc76d842311c216ac13e82cf005e139c1a78959131617e42368459150209141f6800d073d17e613e9439040e0fb21e3c6a300e63b6c21188e10b5609f4167802f0d26139c1a78aa116b61164a1c9509040e06144b68d1b141e4d1c16787d7100d0da6394801a80e71a8c34980d1154201cc13e802f09ce108c76d88e1059e16ac1b483c72872081c94f87d7083709f40178edb084623842d582cf09ce346c1a79346878f09f40178edb084623842d582cf09ce01cc068836912b226fc351812509460d3c234805d0e360f1c20d43758c7222ea1b4c6a30d262ebc21188d9069e0f940be86d3030a30cc5cb83fb073a24ec0fb84511b65034603984a304fa087c34986a308460d3c76d88e10fee0b3c2d5836901a21b4c364818518660e441fd961b073a043422882070686275c4ab8b8307020a3c573804d16ca2e44114879d133e13fc4f7924881a33b6c21188e10b5609f4167802f09ce0d3c4ac896913162674068806704be0dd412283ed001a081c1fc83ff08da05821f6c27d1db60b3c21188e10b56139c01791b886eb002411440d184fa00bc76d842311c216ac16784e712b2262c68d836900e60d3c49d81f707221c6c2eb88bb021a0fb422894392a12081c068869102c202347cb43699db6108c47085ab00e609f4017869309ce0d3c54e868f048a2e248198b95182a175c38d8369117658f493394fe80e71a4c3518423069e) (ReplayFast.packedGroup 6 0x129e00384a692cf001c7c6486b804e21aa4adc007255125660038a2688b7001c22d4953804e2b3a4a7c02722d5252e0039020928f001c7cb493f804e3e8a49bc027202d11e6013800708f1249600380271fe9233e0038027158d232601380071e95208e003802720c1201e0038ab68fc3001c013902a8fb7001c78847d7800e009c83d4013800e004a3e9c00712a51e26003894a8f0f001c4a74757800e2f9a354c007004e2f22348c007004e25d2328c027000e25c22fcc007004e256a2ebc007004e25aa04cc007004e02622eac02712b116be013896c80e3009c038459f804e25a22c2c02717dd154e0138d1a89eb009c56144e7800e251a24fc007004e32c223dc027000e259a225c02717990fb65a98a93169d04ee2ad97bf02750efe33e91e6873f0e5c58d83928723217479783bf0a410e3601380072bd50da6b288b46868f1f042b143298de61ca439296231206006c1588d10808307dc33b804125490a06495859e84df07ac0898148801724ac714800a819f009c003835517ae3bc42348f59237e3fcc2ea8f330132033c06589b11176390420082c30fb5088633b8662842b0c041a341b3800e111c14041838d862e2205acd6516fd024e01293b681230fe42008183036502363138f5c808724b439387788083186ca498215007b1c941b4403583ee1aa2005ced50035001e84080068013244c488952101cd001e5508007016a2a240048aa9007a002c01a8a990f02580201fc3cb09123daa005caa115020edc55080b5151200245548007001629e4b00878119022a6201ac85d006900f60048aa9153a02d45448007008200fc0218da70f561eb454c88b7107232044898a7908a20e32005c041001500d67408221122500260048a79074a01040048a79001700fc99b4009807a02d45448009011a2a4401a845100164f6453a408d8e4a44aa01ac08d008628bc54c8c7b18822a7454a80351519002e1dd800a807b00f40488a74807b02345428007008200f402180931522152463d8c350f5a17bc54e8a99152a20e440687b51151024e05a8a8900120454339912b14ae1bcc00d8c632e61023605a8a890012024c54a912b0de60232068c3cf1991024e00480b5151219dc5e08531012229d41e793d90f8e13d2048c009016a2a24005839d07823dac3e38a80811b001c0208d4d11fe2a6441c8843153a186c3d991868017001c020803d008609bc0688c350f5a0c5c54e8a99152a20e440688ab115e1ecc54285ef0a91002653883bd007a00fc8b0400786522aa40148a8d000e2a0454a88c124522a92003c02706522aa40148a8d12422a944968a910d7a24ac54e8091001600240468007143a024c73086831cee3a74b0088032106256445a8c4c8653009c8408aa101a22a740218041186a2874b008a95116a23045528c1506522a0449d8a910d9a342c470863f05a24a82194c027182a0edc67d8bd517a65cba068c04100865b4205bc36711c102d601f8043002d02c615982ab02de05942c2808481170e6c1ca83cf235d02263e092ce810f2f5c43788fe80c71ac424f915080c3300c8c5405f804e00ac8738054804f009c84c8adc804f018403180870112022c02f8e57004e03440588ad9016a02dc56a90bf107259043f740b781622b64a638026816b1fdc0588ad9016a02dc443423f9ba2237a059c31109a502c61c8823f15621ed4013823b01a22ad41cf80b101660ca455e83431276323c1f68db115724fc4b94855287db0e4411f8ab106522af449d8343119e23045709243248a1054b9480eb15590ca6013823b01a22ad41cf8e2308f60ca21c8c3ed15990ca657285111571009e2258acd01a22ad42738ad90722175c57285111572009c22884530b5e2af2013c0d1156a112c56684e715b2175c572851115720d541948ac50e4e009c56080b701620e7c2a4851b1bf20e1a2ebc4e715b2112c566823f1562022c044808700c6017c030847b157a24ec2d7845123562b544808839259e203472b45af873e02c42258acd047e2ac405982550aa50e46043808900c2022c02f806309ce2b6411f83911561139e1cf8329158a112c56680b5016642fc8af883910762b9456a872711e2246c6f48abc8653009c194444b95a20fb605b80b30eaa1b344608ae0804f009c55e83ed159a11ec46780b3016e112a23dc0d108f62ad21f6cabd01a22ad41f68ae508f7117c23d43ed957a0fb42738ae1073e353c22890488a2324a44f68e1d10c624fa273c0d1156a0e7c05a80b309623c5c228845f15722b944948e1d0b890fb655e839f15b2139c28883ed15c114460688ab5016a02dc23d845308be2ae4572891f110a20e432d44e795b22af40688ab5016a02dc23d845108be2b9444288390bae246a013c0b5016602dc0138ab909ce2b64442883910862b9446784831226246c490892d0de62b8456686bd0ea1139e11f8ab107f6139c55643fb86860fea013c511016a02dc2d7802715b2221441c884315ca24445f885d78de6596a013c06100c6021c044808b00be16bc0688ab5047e2ac405980b70f82009c56687550d6e1ae456488cf2c3a11a48d58efe8b5f24c44908ad922be2b9200ec01d01d1160e4128c3688f70e7c82443fb87aa4e32050c0a101090346043808900c2022c02f806301a22af41cf83ed07f503460688ac50b0611ec5664583873e)))) (q (q (ReplayFast.packedGroup 6 0x5ca20c0c93b0f6a0d0c9b292ce803f1b4400f41418c62112a09dc2af20b6194203dc0eb15f501861928e2a8093020c4084033806601ec45f814102763b8c0308189038601240c0907e84271fbc9ab88ae83f307b4088814c838724d433f88d503ee0f640a681c303f252fc0e784dd114e524a0fcc3d903ee24d456a8d22838719fc0fb83d9029a424449a80a90c26348ca49877f0bc6179c28c81a309fa4d044d741898066018449a807b02763b8c0a088bf0a2e012483f818903020f6484881c3038b006c30987252ccd070e0fb81150676294c26e98070342096c185821d01e703cc6ad4189809241fc019814100f604ec771867f117e334c0c04061828204ec45f807b006601243e488d500c104ee024907f25d222fc024907f0d860504019855b07b619fc03d8d1d11c2462cbd18415127223540fb960f179a5ca409d84810506348c00d872502ae198c61c8d12828322fc02484f120fd04ee68e88e12f461054024838080f722fc351803311b2084c03d813b009241fc825903525ea2dda09dc0490cf604ec30d8935028207143ba877d03f2062491e819f0386484a0e2c67b027624d43de88d704da012410987431d5a07141f5890922fd09b630d80a903f23b049b48f1882831ef430d8d070abe179caff407b809241fc019867b00f604ec30d89350f7a4e3c0c097d11a0e0164394918d0282006c2de8cca830348a45aa407b8066012483f86c300f6234c8c5407b809241fc361918b006619ec9c7804920fe1b0c49c861d00f634840c083d904da02fc5dd840d08220aac537426d8066084c82583290ccd060649c867b0426235cb0781810f9a006a0c0d60f2b42006c7348cde80f70f3423e8381072a0e4c21d851d2de22fa412b4063806200b43224033917e40f40c08033124e5d6a019c26d00c60b240c0903d156e2d9c5cf8e2d173a01ec740892326c219e43798033122219c43334ab780c609b40c0903d0d9a4c7407390332f465f5c55b4923a3de2d52136c26d00c5110670e8e2901ce1102136c181059240f4366826d2f46108c47289230fee05dc42e800880c70604014907f207a2fbc45f806316ee29449198ace80c722fc5bb8c7100c640d445f8181005241fc81e923316ce5efc5aa4acf8c4e1b3460a863f2436101434b84e5112b2b3c28343d3a16a314c4368d6a859322fc0c082c9112a0f4a63dc91526b2351a1e9cc7116a90b261648063917e060401488d900c50b260c083d30cf204547c18f6b072e1ce416441b58df2240c22390270d3606d45404181917e31ea0afc0c50302057a63dc04920fe412c81e86f911fe20e431386cd1a3e3d32351c6a32f4531c60248e2e98d305bc2064c63855e111c3544c47988e079a626cc570ca25aaa623c5d7132530ce301807113f1017e02f8132984b1d2c2594c2193421aa22cec59d1729305e0cb851c980b1d5c4cc4c0381ca03b454a4befa07a5f0c37f86f5209600a483f448d891a038a534cacb14d12fb657a8b3d077a34aa1d4c3d507512f8612e964117c12f9e4c08690837f06fc0e3814c8aaf3c642ab8427038a0532542d12719f62a145ea4259aa36184c30c825900350e061e68c8b08fa0e04a204bcd927207dc6f14b1b90921aa227dc4fb16352f2654593049787244c5e187ec963714ccb6a4ae5901a1ed43f685d911512b8605580a7084d2b7634883f304992b6661b8ca095ab33bc00d4ad18152029c29a802504b92b3e03889dc959b046c92f4ac9891e3d0224cc4990aed17ee2d78a0f1011167674c8b7a893326a435442ed813226ec19540bb893202ea161c6510bf506467b78b12800b0014421930d11fd00166b382ed134a06f42fc89f10d52210c77b950311be23740c882c30b3a1a342c280050ae90bb6421888105da3532563c843158b443444040a398d2028a561c0ab07921f1c6234abd957a006a560c22708664a2255ec4910bb92ae65d483a516592ade0bb88dc8147028c5d44ab5ac920dba558c92b0912245a556c8010ffe154a554cb9716fa531437a802917150e867918b1907422cc2552c8b7075e0a4c22d8e970d212a86a728656953f1e1c3484a9d9a122d8a54cc7d313152a563ab8552952719442a94245862e009e9f884d6800f001c01382448e37009c38d4a91804e4a7a546c0271e612416003802712090bbe003802705dd239e003802711cd03fe003802701fd0b1e01382c686bb009c1ae4a89800e009c90b48e3800e009c4714a85804e001c7694987800e009c4c342eb800e009c1754919804e001c48c4a81800e009c659478b800e009c3c548d1800e009c4684a79804e001c82b4731800e009c3984293800e009c149490b804e001c4854a15804e001c50a43dd804e001c1ee4509804e001c2844633804e18ca1c5c007004e0e2a53ac0271b8129c60038027262d14ee003853a8533009c14c4a69804e5282094c027025129760038d4a9487001c01397a89457001c01397fa944f001c79d4a25804e2fb2510c0272ff1287601397e893fb009c003974e93ef001c0138daa87cf001c01383e693df009c4fe49d7800e009cbc3429b800e0a6a4e8c007004e5aca4bdc027000e25ea4dfc007004e28822a3c027000e151a4dec027000e5cf24d8c007004e51ca4bac027000e52424b8c007004e3d124b6c027000e3f524b5c007004e3eca4b4c02727c1) (ReplayFast.packedGroup 6 0x2c9c2298e231aa648ec2568ed104c24934061836582120cac4dc898286ab41fc5c58417164e114c1aa83ab094621dc5248b731a4a388c91d84ad043e08ec1028261249a0c5c587832b0eba26cc52e8a9c85fb2cf448e972306c2039c5b982fd12262174ab78b8685fb02ec228907f1716247459e83b7082e12b418b82fd0ae90d8618d8c1101750b1e10f836115a62bd41048643171213fc1638b8511be2d8c3fb8d1686c3049436b86d51492237c1e682cf0c86157c1b280e512fe13c46b18a7909de0d8485a43cd8dae1b5431e837106a20d4c46f82cf0abe154c4bf875709c6431c1b0c6570376041a131c073167a2e3c60a8415085a0dac5a8847d04c6434c36a855f11b6257c4c7836115ea0f2c0fb926b09b22dcc1a4893b20760ecc5c48ac70d510d86524907f171630542cf89d90b5e267c2168b5106d60d843f0864307ae0f323f0c073167a233c09e8b0f00aa3d7c5f94263885a2d440398b3d182a292446e8fef07b6190432386290b5249b42cf8af513b204f4283411f964e047c0398b3d0d42098c46d83db24da2b4cbb9837287b730545248b73069251f4a9f8d650b3e0d8c45d83d7053f1e143c342638d422c9c08f8b8f182a2924470837706de434c36a855f01ba18e40758ad306a225fc8a78c0316e6149c1d9882c823f01cc59e84332436237c4708b89059e1adc869837701ba18e4569914f07b600d40fb83cb16e6047c5b14211869a232c83f8b8b171e0d348df87b9182a292445f824904221aa42af8fef0fc108465a888bf149241fc5c58b8f053e2c3c1a691bf0f72305442b8039204e315c61588b504222e0c228826315ea09545c4840511a7289444248bf949241fc5c58b8f069a46fc3dc8c15266e285c32886a90bae154c2af89832a7e23747f785a91b12042214fc34d237e1ee460a80731582090c6fe8a170d5226842af829f1fde5a643f0487b8daa35b42d49282883b107483f8b8b04e2238240acaa705262114552478d967a120c8ae8b73125a29548f68ea312262e1c3958c3b061a0fa45938bf50f1a2a5a408d0df00523caa3f4cb8500522e923e6c5d51522271446e8436870f04141c387c9837a35e2274cc612a7e2a4a108c3830422240c6158651124a154ca9f897a84c70d340758bdb0c8204c413184e88f7b0f5407781448e4b121426d46a38e423f94540467f8562006a33dc4731502273c83189950fd119e639081b28c3b0264a3845d38ba614943d588bb041e0e2c56e44ebacea1612070c6bd1cc213ac07045e38d7a36322e7c7db0ea5172e10a840e806700cc7cf45c7916a347a2decd4719ad15d628a8c10801f1104407885d17862442000c00f000222522afc6c314921b542c2455b8ab6237a22ec45d008e12ba2add07f171609c436b86d51492236c402855b0b0a268c28c928906de45d41a89735049a1ea22adc6d714921b54402859f133a41fc5c582710e3608a41a883751545146643d88e30a2f12b40d784b289e732b443f44f18dae1b5452488bb0e36237a274c6d70daa0dcc1b8820b086610c683c859e87b70d0c49d847d0792135c9f8841b1709082683f8b8b01d6190c1de86410dae1b5452482091b222f6c196837707b222dc40a8b5111b6138c27288d90d621e9c77b884310b61f9c5034209a0fe2e2c07586410dae292436a921b0b3e267432188d90d62082400884e307ae13a41148361069a09c4744881516a2216c3f38de1171d082607586410dae1b541de921b0b3e27644ce8585131e154c1e68371208a08243ab43cd81d6190436b86d50192190c21683611176082c1e6850687b30ef40758d9102e20ddc1a887570866154a163c0eb20fe2e2c1de813d0c82190c28086d7019245b452482c7116e082c55d8371086616142cf898f133a0f361148ce32022508a163c6d720fe2e2c1de8a49117608241b083530eae18cc46f413d949241fc5c580eb170a0ef445a88b90c5218ac4778e9106e610cc09e8b89058e14141e68a790f6a2c3a1e6c21f149213fc282879d0b3e01c43fb880d0f0e27c45c382070fbe1f8c2e7920a827b03ac83f8b8b077a22e41b988ef08663a443158629116a292420282c70b0a167c3c382050f561ea42a0813d11c50b1e83f8b8b077a03ac46c8a490c86191c45a88b9069218a431588ef0d6e1ac436a86d715760dcc20a88db0866075c53c859f161e1e1c1028207079a060c36a86d7149201c44f88585136a23640eb86b1058e17dc2ba87e310b623c45c7827d23510f36075907f17160ef41b9821f170a14f4092805b1276277c1a187b5164e323c1448385079a114430984db030207bc56f43cd80e62cf45c2834312761ed4459882f03ea2b5c527958b1d82006a17ec81f170909c61ec83c1064e0f34138802b0d9a236435886b705fa43147b28d730aa616142f788db131e27d425981d5035e079c21888ff140e1b0c1ed85c70bee42d45b18b730e4e19bc3bb43db87b61942218c9f512b217241edc2f90702180a1e6c4312d750bf61e08271064e00ac17e81af085a12ca138c80309e500ae015802f04e10bf617e83cd1b6a20142c288e287b30f041939226879b21e42e588df0ca210bc2a940438ce607dc0214381878a3f0a194c86901cd0b26494833b111e1482141c0e904aa1a1a136c34d2185096e04c89ba843b0f5476141c391f6230453d41898686)) (q (ReplayFast.packedGroup 6 0x1e0401c8dfd235635840de8a8085933e945c680a501822e2449d841d170a20bc0fa84db05922e3c45087f711ba1adc77a877a888702843f6441d9f4a2e340608b89083a18649f88260883b105420e87f71f4a237c5c6441d882a03045c48fa5171a24ec05288a9115e0d0c265833b161e14845c788e10d6e1dec379803d16e62e144818a490f662d8c54e8e3b21ae325429288b50c6206e427a87aa85b324ec16c8c370dca1864412877b099622ba16cc93b05820b6463788a11cf90b6630c893b26e22b644539628858324ec93288f915ae31ba060cb851e5603045c78c1524360b02060ca5501810b0606082c1014a1a4c59e8f15083a1fdc3f687ef0562110c16388e1082a02c620680a185620aac058801b0b024aec05042c79492200c2a989ff12fa25bc2c2818f0e8a1adc46d82d9012e4c8c22386f30e2a189410482c715ea0dbc3508cc706a21d5c083905316c50b6625186a90b862124615801b05b211cc5598a130ce62bd2221c2b1055641fc5c581a90f72006c593858125760284b65441d91ba210c1e6ca4911fe240436a8ac50b0a256443f40c1970e1fe40528e890182105420582910b350b067d28b8d05821a4c1e68b3c87ff04f410443cd971e063c2f784a3108621fc3fb87f9170e1fb43f785d90b5a0aac9d693f1010a006c0b2821128822c9a160d07f17163e945c6892d0f26196c59e40a5a0fe2e2c1e6839d031e0e941dd83bd171a2c9c5878af5126612143e381f707fe2e2405282c10bde182c61b8ad909be1fdc18b8886814b24cc3738e310dca110c05242c183ee0b043bd43ff92660d0c309951b0b0606221e6cfa5171a0f341ff8b890c26115c13043cd898210745c78451079a12ea260c41d171e114449d84bb934a2e221e6d07f171610745c78fa5171a0f3422887452a361fdc46e86b701822404481847d0de62c9c3bd834d1fe633e474b81f71dbe2a221ffc41d07fd115e23f86ea883b24b45f843cd89862fc45c783cd0bde0c1420e8613114e228400d9371090209845c6441d862e2e244218884879b2e1479583cd1712107424184538d262cf220ec3cd17120ffe22889a5171d0f361e6830518764e6c5c743cd898212ec26184a30efa1dec3b58b8d079a01cc59e847d07ef084459343cd890609821bad30d12f50d9602381e886ab00f46ce42fd9c9a228a160c6f318762e3c47f890308a20954782418fa0fe2e2c1de8af5074a2c9c1db8b51073a063c9358260835700f4895418f83560e7483f8b8b076e2d441dd8b0f074a2c9c1de8af516e60b045c48a4900e653e490d8405031e2cf42c2847d05fa3a2445e8b8f170a319442182d9078e4fa496d431f85f21eb217ec1f7082a236c26c925d125a0c5c8d48b8e858326b423e826180e62cf2102c34314a506ae46c86b116e6063e47083671ac9061e5c789290881058661d89448207247c34c830e8137128c83f8b8b07ca026c0398d25171a058422884571b2a114c22a8b8f164e040c34c9403170e2dcc18f83271b4e2fac294820515b9040e1a7841701360f9425181611b2a2e3c2298b2708aa115c228907f17160edc1b88d2514922e0c0c384a9064e0c940d58b0f0de6040c48d8b731072063c30087db16c61c645f6418f90fe29243aa932b031e1c6c1ba41ab89520c940d541879706058422a845720fe2e2c69283b7069e105c1b8809b149212cc0c38261161e2abc3ed8885108a275a130c4b3030e292412f8261059e0b0444083ff05fa238a130c7db110a221c28c812b13361a120d5cb83149243542e74161882e41fc5c583b7095e0d3c1b8818701363d6c91d8d2507f2361c10381ab018a058483c89888137105c1f2907f17160edc251809b171e3654093cdd308f23e2a04dcb8907ca049c379835517061c9c04d8b72824f2e2420b834f07ca41fc5c583b7079a0fdc59384530136117469283711c46354c91d84ad249a0984061812706c90fde1b0807317190f360398b8d1a520d84593431f87ca0c7c04d8b88863f0f942518d95171e114c5938417069e41fc5c583b714920c7c12f841d1a0a2e3448f8d25155e12cc34c8d9f0446061c5c3862f0ff6290a18fc3e5094636545c78453164e105c1a7907f17160edc524837100e62e3448f8d2509661a640c38b871b3e1fec38d8d6285db221444082cf0b4a1612081c6490de62cf420b907f17160edc5c18f211f9a1bf404d8b890206114422a87d7123620e417684b30e921d2c8e842ed967a115483f8b8b076e105c5c1809b17123f3419284a9213e2e2452487db0b0a1d542d5887e820741fc5c583b7069e105c1b88d25246a48ec256831f020603146c341038bae262c1a78a4902c2249410383f681372cf40398b8d082e41fc5c583b7069e21dc04d86f3079a0d840818b271706114c22e91c32b8a1bf491d82ed0959157e4d9832a879b41fc5c583b7167a0d3c20b837109462e3c6ca8713095a12bc6c3818712b60bf6062907482072cf40398b8d125e1bcc83f8b8b076e128c1b0849d164e2e1c6a987810c9a3ce204dcb3d00e62e3483f8b8b076e0d3c20b83711a4a128c52483551f162e0c5c7892f093a0bf45c38b270c5e388c6a98d2919ee0814081818701361f4c4c94355967a0f341aa8073171a3e2c17e8b8e879b192483f8b8b167a105c1db834f10ee01cc6928371171a3e2c7e78b8f05fa) (q (ReplayFast.packedGroup 6 0x15860dc849e82c300cc48981611235126e5808b5d0052026c24d8b990fea4e1a24dc02901360de443b8b010e8a24a41c88bab0ba6186c24d879113a6218c2b0449b9252126c750479390ca006a0cfc0570f8200a430d867d18761df43ba856d033e16ec377479187a22cca2e9cb7f0c5a1e045b7929718f20bec91085d28f1b1be435c8d8c8ed7122463d89150ec60e4c18880e68ec72444b6c80e68ec300a404d421984322aaa3afc75f18691d7635c8b528dfb17ac2ef8776889f069422746eb8436031c73146e7a0b6318a372d7a3168d1a768258bb68ae315cc2b88a9483935a8c3f987ef039217940a1468590825f9a326c79112a518f66a6862f849a08340088d308b9f097c1f196391a9910ae2158d3927ae042a2cdce391fda154a2c1d32b1cfd15d6298801a8137026c796455b859e3f242fd400f923a003a08fc3530f0d026e46c809b023e2d443588cfa89e311ec47f43e78fb62a343a9431b926210f424183e70635130621e8921090647b41f3c913189e072c5fe42618f521eb43c1852a823f2e14795811f04c10d2617c8a8084c71b44108c8070ea9063e3f69363115904f622386a2823f0f9c04d8b83031e1b34260813d1712128c52488dd11c210cc27883490016084408f8263164d0f9e04d8b830d9a04f45c488dd11c216a4323947d06d6002c08fc18f0946084408f413d880a026c5c184f311b21ac42608a49027a2c3c6858c150aa616141f384f121d6251a279c433100a4a8a09ec09b1706236435884c1182a29246858405243616142a9813d07aa0f9c2788349128e49ac72d8b2689e322ec32087850f06300a1f3c84507cd13060e088e088a717fc860442f81f225aa1ffc46f190d002e495800b2562039a005c92b2566002a1fbd17128320ac407343d9832e00821e6c3b700d610ac7e480ed06ee22e41a883530c861904280818b0eae12cc4cc8327045102c642188b706a20d4c15487310f4d02960dc87c8813702c479680a516a210b4470809b014a156c5a8409b971202941e68b51171e144404d43cd814a2d443a283cd170e0f64324878125ee46ac6b0803907b7118c4bd43d9879a2e1c79680a516a229245b9903b113e234421790f6879b02943e78f2d031e2d443a28a49224e33ec5ea86d515222f54165842d17a64bdc28b803915090b1e4218c5f0a4a01a43d6878515b908263288a3f0a8d043e45587611159031e60b84128137026c59e40b1814a2d4483f83b7171502960588b8f014a3ed406340b1818e02c45c480a511f6243c3938c3b061a21a45c38781021e102c1a48f391679043e20a8e8910222e12063cb85018e2e3c4608b8d00e602c43c640c781622e247d28b8d021e20144018b85079a4e5c10480c7058e4fc40588b89014a20e42518a49134a23fc47081bd086a16142a989b507b22c9c23789590ca2221450b824304f90f6605881bd03ee029441c8a4906f20f2c9358d2710d62dcc1e382f927d21eb2163c0c71f4a2e34087820903ee02c45c4818f079a4e5c40288fb094602044708415058e084459383cb2882349c06b851d28290b1e47086731fde0f6a11cd6330471031e0638fa5171a043c10481f7014a02c45c48839079a4e5c1f2880511f61b5c48088ff037a0fdc1ec93f109aa0c1c16385df10e50fde7d28b8d021e08240c788fb09460f2c1fb43d981622e24401880514921b5c2a988db014a063c41c890111fe06f41ec83710c72063c1b880e506de292445d84f104461e0c3ab43d9814a20e44808a4901622e2440288030b0a27243fc8b87079a0f9447d84a3069a11cc17482c70bbe16b4b6a413d95ea292456986410c5204f43238c151129082683f8b8b01622e24401880514922bd4569820907fe305431488ef00e2236c4ee85070c8d0f362298b88818f1fdc0878b8d018e07d44148b84818f1fdc0878b8d126602c45c480a5107213cc49980b117121b9c7188bdd018e2e1c2289136821f02c45c480a51072237490d88df086a0f32058c0a5016222340c38b8d021e1adc1ec8ad7105e2e121ecc0a50de60f645c7886518750f666cb80a4830f2234447893b104a31bc61b86e703ea136c3bd831303a217ac00d410f9bfe02c60c386b701622d8c07483d901622d8c30d80a5107253a433e810f0de623fc5c743d98c362bd402c8ad319fe191c1a484ff0cde13042b6418781622d8c30d893b19ca15d45c680e9161e01cc59e818715ea2b4c1ec418781622d8c30d893b014a20e4337818718ee1dd21ecd07f17160eec052883914922dcc1a489651aca49f436a86d701f629e41ec457581622d8c0748b0f0c3624ec2ba88f919ca105421e8af521722cf22bac0b116c6186c49d8e31068222cc260c7b3170902c60588b84883b24ec7558ad8883700e44bd40b181623caa060c343083502c605880c1170d06061a691be81831e0405288390e8a01cc59e8c7918b21e9c5b98523030e23fc48081bd05f225ea058c93b10ee029441c84a314921f3c460885d18262e345c781ef11fe1bcc0398b3d09021a743bd86b711c2105421a84330f9a136426d859706860d046048084814b02940608b891f4a2e3420e8b8503022e1c4068073167a394c20580b10fd90b2630d87b31151060616480a501822e2420e8b8503022c3c7d28b8d1276128c0398b3d09762e3c48b852129521d8c4f544bba91a) (ReplayFast.packedGroup 6 0xc26019893c860300cc4a042d38066251215dc03316d90ab60198b7c854f00cc34342a580661a22139c03315fd09c601987c4847300cc3e5422b929a4132110c531044107fe014809b2cda15ec4628b3e801f1f4c4c140098012003c0ebc0331185060e7308b3e827f00a4313809a825b039c4868e7280df04b4004c80f123a01bc42e8c0f00122f0a096c00f16aa4ce4007806f172204b40078b410016003c014809b027e18b45bb413f8016003c014809b174604fc37a8b76827f2174007802901361af4014809b17461a6c2e3857b07de22ea096c00f16a901be42e89291226003c0968be31682217449485bf025a2f8c24e8e4f005201bc5bf8a7303fd01be43b885d001e04fc49485bf08a204b45f1849d030600a404d822b0d6e075c11c86c300dd08e630d89290cfa1dfc3ba81f318763aa4a1e41d7805224a42df812d17c612740eb422b84562d5211ac7c126d908ae6288ba284331f0402b867d25ad060e727818283ff5e7c5bf41838052026c47d81831656086441b81fe843322dc5bb8a51040730b453441ff840607fc53f8b388407199445d41ff8a4a2a820c1c0290136060c5998a3511cd060e0be83ab16a905f60198ba0825b2174494872b1221008e1a68a6916ed003e007892910ba008cbd387d08047003c4949202801f217440687ed0ade00a404d88fb10ee080c011812d001e20dc358818302fa246a0c1c0290d6223ec41b809b092641bc3c587f50d2d05f6379869682f748a4713412d83061ecc0bd802302fa203442e80291182005448d86b12f4e04b468e879d2e062dfa0c1c85d02f651d442e880d0fda008c9b1856f02fa21dca3f891d0052026c47d86b1106e060c3fa81cd8c7e00c43c5417b90ba20343f6856f0de623040c1402390ba20343f6856f02fa002448e802302f60c2c48d86f3030700a404d86b121d105ee42e880d02fa1fb410c80e7123605ec00d81cd256d05ee42e891b101a05f43f6817b00161784a428df482f7301c9a582b10036039c0c14023901a2174004891d00161fb40be80290046246cbd3817b0926125c2048403003607fc2c585e10b0219b43748239277a069a0bdc85d0046246c228880d0012247400580290d62355a011c80d10ba002448e800b0fda05f4014873b01ce1ce448681ff056205d4152830904561ecc45686e90b5a16440428449004605ec0d3422ba6c622b43da803307c600541c986b11a3a3892101c03310ba080c0058b5b101a0024019891d176a00a4717420390ba20343f6856f1182080a10cc7b30052002c33b82190b5a17649d584f9206e2a2c3ce42198cee22b418082d3068a015c2b5856d0a6213e2101c0330052026c5be862d15522ed478e86968307162c2f08d5b0cd905f64068bb8827f24a41c840c78066230c010c17d22e2124c063839b061208647318ea5004200a447d81830a22095c86992f10f3a13fc09f88370c7d060e0be91710926031c1cd8e6306120adc10c8ea50042554c5f9820282fb05f420a8021005223847328e8910b505f60108511082a00a4139413f81ce199ca0c866d0a9a218c64f40c7892600a409f80c7081504fe019813f092600a40be80ab061a0c24180941914523a1c0c1840d097208ac4f68ae10236198408a83eb07c616543da84fd0a161e54571422b806600a4249813f02fa0c3451483090306103425c841528321bcc07b802111f62514393883711c2195453941838052124c09f817d061a5064055802101365aa428e80810b2a060c570866109fa434c27f90da830704fc0148151092605f41868a2928321bcc010809b11f61444393892d28c220dc11a869b030608ac13881d6846b00cc5d48baf0aba3a220bec5dd056e01fc28e413f892600a409f82ad02f904fea4c813e82fb0a440be851118760d2c01082038052080c42d9562840700a404d86c314d505f6019802909261bac743839d040600841539419046a0aec08e81150036218c4a284c91912054428e817d0052434c04d957b1c2a238421988dd0532259c61785710d3d0aee01082a7283200a41ec8b7911160aea1ecc83901ee00a404d8f27015a2e4c15d868d0f021f9215dc0f70052238467a84150576322443181c700350a9e01484930dd63a1c07b86f3039e039c09083cb0052026c7938b4f111633ea010c4930052026c24d802128320a9c09f82ad043630ec073839b17324d3c5bf42a789260a9c1cd83d91cba17721ecc493054e0e6c11d802128322eac0a883d90a222fac5d843d98de600a404d86b1228d0a9e07b802128321bcc153802901361c9c08a8b991f322c02153cd7916fd008624980210f920a9c63585dc854f00a428e807f032e38cc8b840218936124c014813f043600841cd413f88160f642094021806600a424986eb1d0e126c41c8bab05220a9c186801b10c617ac11a87cd0fc204841e5813f026e251437e844f1a86008464447e18052124c3758e870136045458087d7125a3e645cc47d780660f8a3e6cbb10052124c3758e870f0203dc1018a6101360f3c1e48b0116ba189c3f285591a7230bc2b8c3530ae1126e24980290152029c3e681cf038e044408e94192bfa2af420686eb1d0e12e4a3d803309360f8a3e6c49307361f24a0c9373039646723e4c493073608ec5d5883918b11e465e4879c81170444045444388861fba2e9c0ef1b01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc0dd85c3020e2574028854902c632f43d6416383761bcc41c8843108e21e45af89b1025250641b680cb179d041e07b896f0ca2041c423835301961eb411d82f305f20e642008901166e124c5af414b916a18b43d3876110862d7a04ec3bd15de3c942ae8029073a0f4c04e814b03562d3a0a5c67d00ae07e400d816309fe1c8c00b814b0c851c8e32488b50e45058e30781630ad91c8e45c907287a715747928029077a2bbc28d8019169e149c33e805716b218941e9879f0f0a2d543dd90370ad613fc2f7863f0c8621fcb3a85ab077d0f4e2ae8029077a2bbc1e9851b003241ca1e9c55d00520ef4577851b00322d3c31285270a7a28f41a9835106be004c320864313ba169c283432f8dea0f4a13ec27d065d1c7e37f8dec879b11f41e6471d83ca1dba38dc85f15c9110e9a58442800b1fe4002431b80160c6a377c07f1dd91a2e34587428dd31a2c37741798d1605e2359c68b0dd11646345859081371acc04d46af8d5e026a078c0f1013505ae0b5809a8b13162404d46e38dc6026a353c6a70135059e0b3809a8d4b1a9404d416d82da026a0b9c17301351b86370809a8e331ccc04d46fd8e46026a375c71f01351b7e38e809a8dbb1b7c04d46db8dba026a35ac6db013516362c6809a8c671cbc04d457f8afe026a2c7c58f0135161e2c3809a87a71ae41e9402d805a2412176cc5b0c6500ae0158a2083030e940c0402f805e0bb21e6c3cb1a4d019603283cc8b7b12242de46b187ca590a267c93b099d1ab61e58dc88d574d7c80e43c5878a33821dfc02d180503fe1df85628007000c07f469b925a2a5a346c7c114351a260178a788d0f24cc68c452d8f7614b2018c031144d1996242935084431ce4110431b8a220c6a081c511020519864958cd68cbb00bc38d42dfa57a0b7a32ac31110e10076499801c8c2324ac4e345f58f765ed22abc7c1280d0cce0418332856719bc9c740a1856602822a5d06f197d14e61678c8c86db247c1b644eb923a366a1f6cd5f05590f7ebbf86e4879f4f2415d4397abda05f2182d55f0d390796b49869c821b04341f540d78a1640da04ec55d1e4a0ef457780290b8e2d3c1298057073a507cb49839308a20c1414683df0be2026a037cda716ad01ae6c68c970da61b4490d8447177a208a014c3b700d600a40378b4e8053035c1db8b53013a2d3491991130052026c42b8a7680df0edc1de8aef16a63c942ae93d9079e114432a402981ae0edc5a9809d169a0ef42ae83790a4a38ec9198d09013622d4318802905f65a4c5e3812880d7035c03583b7013a0ef45778f250aba0e7461c806f0bce14e40f28f9b27b219841e741e5966e01cc5ae81e516be247419fd72301cd07960f2833080df035c03583b70aba01bc5ae83612d2635845ab81e5901e3662037c0d700d60edc5a983bd0aba23640398b3700de5a4c33c8d610d6e31145ab97d5177d01be03780c681af0edc04e83bd15de15741ce86f307da0454336851b187213ac06b811911c20d9c3208397116a37da06bc09d0de60edc1f6855d077a2bbc08a8f250cda30e428d806b16a60d84b498a2f0df22d5c04d880f07be1aac5fd86e1067e23ac9e1406b876e2d4c04e8b4d077a2bbc792825f0aba2d643008193022a035c379866d0a3630e46d385450a921414028895d12be25844d5899109d61d540d881e5130e01ac60a880889d71adc3ae81af8d56026a06bc55d076e0ef4577809d169a2d640c9811516a61804792839d192e36340ea86b7035e146c61c8549009a25240a2865d01ae1d740fec6ad013506be1db809d169a2d4c5ac8c971e4a097c1de8a3d1b1a062c0fe81af03262bbc2ae8655079d07f630081e5131e26444b080510bea152c4039205108e13aa0c9cb53169e0fb471d91132136325c4238845035a201a04ec3b71e4a02740b1c7bb16a90276792855d076e0ef457787190cca0edc792855d077a2bbc38c83ed169e015c5a9809d2d7e2d7c014809b0eba058a04ec09d1e4a157430883b7077a2bbc38c8b4f00ae0fb41ce80a90c4a42d428d856709fe35b432186b70eba03741af809b028a22ec0fe81930f0260245ab409d8d0e3c942ae8253013a15741db8557023201cc3448491166d1a26642855c8d0f0edc1de8aef073a157479283970e32199607b83ed1af22d3a330c1d10bce027232acf250aba094c08a866d28d623b4b498c410135176635a809a8aaf0edc7f142e38a4a4444835885710b22f9a11ac7c1280e015c1718b530e322d3c2ab83ed046a17bc30887530036075408894bf037e074a11ac0570f8208d42b580a90a3636f485d42e38f82501c02b81f90c363af4497801b0bd2179c4548f7105c61dd44078cec8ba712441ca45cfadbe026a2e3d12b007a094c1e7419f8f82501c494819e8233046480e45ad8cda176c2a88534879f04541e783968b2b2cccb8988dc8b03356c2e940338066173a2bdc03320c90a0e01982828ae300cc55c455d806655221d0c033074115360198aa880fb00cc03e436980660da228ec0330fa913e60198bd8899300ccaea44b98066596215ac0330569127601994b2893700cc9f3449780661572227c0332df511260199454881300ccae34403806656321f7c033223d0176019805c87d700cc58c43e380662e5a1f0c03316b50f660198ba8872300cc1f0434b80662cc2185c033175d) (ReplayFast.packedGroup 6 0x3ac1dc87d50dca11f426d81d502691d661ec8781055a216c3ac893b156244c434e895110bb1ad436e808490b724ec30c86130eda1f1c26d83411132021455886dd12a21a723acc83900d10ec60be839f019224ec0bb87f70c361ecc16488b306760ec415687590c2221d23acc7f701d2186c35b85e9090b5c0c07f43b18f6624ec30d88b3067603a4a7480590592184433783b0834b0e7c064893b02ee1fdc3ac848502fa069430d87b30cde22cc265877c834b380c80e81a50872197a0d2c1a510b63b8c3ec82731c064074042926f0d69216e89583c90f6a03a4060805b1d660212242c85d0eb20e7c064893b02ee1fdc308848510b644ac1e48343096b03a402d98330d01121624284b50d01216e3ac81771eda048442d485d82fa1d6420a80c902ee1ed43d983eb1dc61f64139812121721b9242dc6e504e60fac20a90b89083361415d475b80d20aea3acc3d90f020ab431281770192184434e82ad073e032479c86e527e21d6413992ed02411d6630c893b03ee33443bd82bb12a21ad21cfc39f02f9131e49d88f91c621d6c3ac9265068217ac3e384da873f23040bb901d073e1ecc3da83eb1082131c06486df090a0cec4ab82730772483c422c27302422afc37244c785761bcc263484185761bcc064803d098f3614156439f82ee1fdc064893b098e1f1c80e839f00360cec4ab88b30eb2048432fc0730dc9131e30985eb11510e7e49d872d0dfa1ca46d2869d055a0b244a882ba861b184c56b4121819224ec0bb87f708fa216c09088252882102c0b6830d010a0d041518259003617ac422430d88fa0484205882512761864186801b0dd615fc0d741218af2031c23e893b27e21864090841302e60e7c05c86df0cbe06bc420857f00350e7e30c893b072a0e6c26284c710820e7c3bd40c19276030242dc7f70af2213e80e8847a4de09ca420c33b062222ba32fd3f10c3211f449d93eb0736131c8b1865f0ef50e7e30c88af0a2a21d2090d3f10c3210e423e893b061a0adc420821b073e0e6c2638121039e1dea186c33b061a22ba420c439056e00f410d877b098e4faa31bc6b50dba18dc42048458bca06ba420c93b1d7e22cc22b9628905b05cc37e86ae9053184c375877a904b05cc20647d392760d2c1d083a30f6a0d0c1398ebf08ae09520bbc17727c91e2e237865082ef1e2c0bb834b07b20fac6fe869c8ec7186c6e741778f161a742bd817686d31ed449d834303de323c5274177873205dc3da878b06d203243fb87d312760d0c0748c8f0d024fc44f5876303ea3de23e9c69d093624023c5c39906d21444064436987b20da43e986e506961a74234878a90230e8c13947f58dbe06bc3578197274231d495b47e182fa0e649f147d580e640723cacfe90d5d1d8e49d81890f6a0d0c14b805b0d020c4414446559242370c24487630caa516a064c7950d3a0f6406487d3a01a1d823e8c49724891ef60f887bc8f9b153448147cb89561aba3cac7950f931f241f147c38f6a1a04455831319311e560be88c101921f0c3e583d90f2a10241f1901d0f9a0d2c23e83c9072a3e6c9a2811d023612ac2ee801b0b1205b429981af1f7e13f23e6c7ff100232fc60a85852356409c74a846f0d5110260be83e31182407436684088f9740341ec47c9a7ca1f1624b919a8f870fac1ec80c9185e35843158cbf07c61c0c314870509ea35323cad53905591e2e8d583d8875b090c1d6477f892e23823a1c9bf23551cbe371872e81934f94064840187c228dc1f140c981920d3c37240c98e8603241f183cb08fa1dfc3b0869d08020e523bfc17d11820f6465f901d0ff2239a3b7c57b0a391d0e1a6834a8e7715bc0d740c9af62407413988b901920f8a39cccff04e51cce23e840b27d6583c26b8e630f851cbe37080848e474c9c61586a88d4b24c421e857923e6103437186e1144605cc3528085294e547c1a0801b01e2135c26d853303f604dc336470192620d0cb1086808bc31f5c1c9457992624fd22a4c2a50cc512ae38c86330035100607b81151fc20ab21fec41507f90d6e1ad85730d2d0d6e45d914706b625c21e9caf7015a2bca1ccc3d90ff20c2a1b6d0b516fd0cfe29589e113ce1e2412385f8827f04fc45d42f3923a0cfc1b042d58f02213c25542358d86189c68f41f9a5d2012a0f9c3a1125a122c19b839d236e5922070c62d01c21ffc730419f877a0f7c0398b0082c730bc1ec41078c4a1bfc6b28c610766111c49f86a8813b17248ec82d512f501be44085a511090146159801a803300a42ae8f25077a2bbc03780290aba3c941de8aef00a20e74324809d169a1f0402b867d0c364b5c11a819f16be2bbc32585e10bd21894577867d003228bc32b8b5701ee297c0f98f02813b00a42ae8f25077a2bbc028801907de21dc3a2809d16be041c45a803905f608240a5c713178e38ea083cd091a8248940dd92dd041102763b080090c5a144438040198a3600643258a19169d01461de8aef0aba00a404e8b4d00a2146c2928019169d01461de8aef1e4a1574014805100df171c5a74051873a00a42ae83a51e4a0fbc1de809d169a01441748b5900de052c6848d410de606ec15c82c716bd01465ac8aef03562d3c0a58d091a8207e400d80510e2230b42bc405183762bbc083895d00a215240b180690f5a1e1411d8add28920be44808b5e83f3)) (q (ReplayFast.packedGroup 6 0x178c74e921b1cc21d5437d8803151907ce1a596490aba07dc1cb839d07da2cd40f988c1166630ec4968073163e120c26c84dd0a420c5c11688392ec90fb612d89a4851f05b4357425b872e230401683cf06960ef451a83a104be15742518b3304b62ca430080731d3a486c03581bd037e2cd423a876113923984401858480d728d42f1806b1135096e1a58b3308a259242ae84a307420e740fb825b00e62c7c14784d922a613544968337060a359c47f84470ae220e44248a810352006c11a83a990ba0cfe2c682978dd606ba147cb3310ee157420a93f111be1fdcae692450ec2161c6cc830484b706f41a596490aba07dc5998451146a128c1ce807324362c7c12d8b3508ea1d8449689c914fa13642c2859727e1096e599921b00e606f41d0825f0aba128c12d910d04fa11cc4be89b284b723f45998073037a1bcc2ae802d079e128c44285f715020be41a59649005a0f3c3d6851b0a4a0fb43398662845b10542668d6f11c106fe382870311fa2214b3a910d04b609f20a6c587035d029e49d8c37088a10f46378e030c3256b4a1e8bf7083901d60a68a830ef100b6116834b014e5dd4b248075165200b4182855d10860e5c6ea81bf07da021c2538b1f087a2cca0dfd6490742015c2ae839d0cee06fc14781a1075106fe08981eb297e06fc38c81d284bb210c3d388bb18ca18a4312862b0ba21c1419f422d8696029cbba9649005a0c142ae822d03d607c412e8843072e0a3eb2486770742015c2ae839d0f7614b481b80bd0a36006c19b8caf05190a2e8578eca81e74d04079425d8696029cbba802d060a592403a886f18c908b61cb834b2c9215741d080a72eea00b41828057073a1eec0f084d310860c5c44285ef045a0fb433b8ecb0ad6044c2ba422d8696592403a8b29005a0c14253821791822cca053c34b2c9201d41d080a7073a157410b881f0fee165210bc5f501661f041fd805706860a3c10b8297115a24c430b8b3310fa0214b0881f109aa10ec68e8b1e814f15741d0834b2c920e743e083fb00ae0d0c147821727b6288c05340b387f61f041a180b2814f029c1fd805706861f0414782172c222ccc20580d780e62c7a057c7c1068602ac26940a787f6015c1a187c10fc20a3a016c34b2c920e8402b855d073a00b41a187c107f624ac2468cd9051e2b7c74280af042e4b3c0ce881f245d00b61a5964900ea2ca43b080d51666157405381f12eea0e8429e8a35072e17d404285970c4e1af42798c150c7e01c400089dd00e6141c3208011005903564608396814f01d45948761014e037404640a780ea2ca41d0839d1d6a19dc1f6886f0d721ffa03ac34b0ada183c1d080570aba19f466a839d00ea029c08988450035029e03a83a10aba0e7433e805703ee053c66a80a716561eec06b828b045a0352053c3a100ae19f42ae83ed19aa03dc28d801680eb0e842ae839d069615b430780570cfa33540fb80a70036044c400807504b920061d080570aba19f466a834b0ada183c1ce81f7014e006c089814f01ba2cac81b8c7d1f55029e02b80a68adb59241d080570aba19f466a81f7073a15b440080a7814e093c96f8d5b165614bc06b480180ae19f466a81f71002073c01e92de900319f402b81f7029e331c0d193428adb19f402b81f7029e200419e8b2b0f7620d42b5828b0ada021411684f701dd211619b8801851a1eec59547ff869659241d0839d0c4a35b43208d79216a1d3c06e80f71c3e075473383ce8fc3085cb088ccc8fab05b404d476fa50a1bfc300909b192e314c62f8d79035a2a347218806821b0eec086476d8e860ef45818afd18ce2bda3afcba70d262d0a3a1c2ad077a2bca1e8cb33018e2d22183c457081902ee05d87e0834b149c3ab41778db606ba064c6b723be1b6a05dc1770192069418383d1125202ea1e8c69d0af604840be88c107b240741e883e08bcb174451743d18ffe20043c08cbf0e86449c6e9890111fe025c2e6835b955a253c1a2c75f0fc90c1e1ec86f30e4e358434e41a5834a0c1c34e41a5834a0ab40be88c1203a1d84361835a860f0694379839e834b0f64064812102fa23041f081a51252407434e82ad0ffe200465f83070a521d0a183ca2f0d3906963fb80c902ee04840d2817d060e1b941a280bb0d390d161f0857b1ba50c1e15688c1018e1a742bd830707b231e415d43078d3a15ec30d87b305921dec3ba88b31b4a19f4183923d0036179494781fc860703c435740bb922a0f4443180ba85bb186c45788a905ba1f041a24137925e186ca1e830314b622bc1888136860724bc30d943d06720c0c09bc61b125e0e6c1c987d7026e32d239cc1c707351c9620586e486b70f643c086250de605dc0648cbf09d6031c80e86e510021ffc1ad43b1810601fc374439f91f61dba0d2c17d1182048435b877f203904861cf80c9127605dc3fb81a5076223e480e81210ef6184c3e384d9073a0f2c4224121834a1fdc06483b103ee0484372893b11f21f521d8c0c90d6e0ec436d86270e4a07dc39c47598c4e3ce2392c0c9076238c41a086db0c4e05dc0d2893b07b2136c23e93f70dc90ec60be81a5073e032449d81770fee0ec415d87590c22216c42788b30d021db4392484f86860d04771885d0fb2213a42dc7b51dc61f64139885b06822174937901c90b71ed41f582bb1dc61f64139804f1276) (ReplayFast.packedGroup 6 0x15743dd85f5203a0c2c47d8057073a210c68e86e51202114411683e30612153437c86770bda07c42968085017a161cb6a45ed89b210ec145422d8f7617d402b81f70cfa20d4279808525ea08b404182ac8bc7098c632830a8bbf30042dc45c5ac825d7a145c67700ae0a2a2dcc2ab2a82115c35394de8b67163422b444da496113229fc6cf0d9610dc2ea89c4867b1b2c86e8646811f03541cb833d0a7e1574241876104c6407415d830b005a0d3403580f30742023c2b88e2d0f020f8c7a9915d0559023e173808e8adb15b43b0408f8ec20aec04782ad0b6648cc1f145b38b2a120c49685c48b2b0ac443487ee811f023c0b7c0e7065246f2047c48322ba1d848f6891b284e388431181eb0226023c0b28085256e4b240b7850d0adb1acc2e0453f84c6197c80e45219cb611343c18786889b396c3d487a704961cc219ec26306160c14421833c879f19cc091433d867a0f3c131901d06160e5c90d830501e61574131901d197e01ac01683a1073a4c8c5eb86e50daa11341bd86d70b09113636a8cbf04be128c46986c910fe13cc05d437ba64623fc4ac8900867b0f3c13182bb067a0e5c131830b060a1134016837b0c4e14fc3d6444d84c6407468e86e501e6157403583a1073a13cc67a8570867b098c016901d060a03cc2ae83cf061601ac1d0839d1a3a1b9412f84a311ba02ec0be84f3264623fc387870d0899032e065869e85cf0cf421c82ab05cd13ce0fb848b08ae135421c915289ab07dc42e84cf0b0e4fc40778084899f592c00d86fd035d122e2c686ef0751113646e88050132432a224c0970e290f3e1828263061600b4079855d07c60f3c22487050e06113499186a8889b098c80e830507c6113418582bb0c0232fc24586d30da21614402887e8917098c80e83e3061632fc46e8803100a3a742c2447fa7e231a2226c8430615112618582bb07c6180480e86cd0ea10fb69918e95163623fa1e7c3e3203a3a741f1830b024a128c1e787050e064c8c40343cf87c60c2c09284a326463a5447f8849100d0b9617287ec8747201c995437b86f6240219bc7ed0a6e0b962c38084824700f409142df82e6304c221425b8166022210bc9330db623e20f0d03b1c6e1aa20d3c8ff1ae21d320cbc46f08e2208a035c06b072d053e1a18c6f1262096a079c02d2c922042077c16d1776069c077858f013501ae01683a500d5020e33b8057042e0ad40a7801b01e606840f0406b810600b41d0855d073a0e8c035881f105e407413983ed03e20d0c3fb8e4b09a901ae035802d074609cc04187f7074215741ce88c108fe0c240cb81eb03e2006c8c88337203a237c224841508ae135a0cbc8c100d611fc18483e3203a0c2c182802d01061fdc1d0855d073a065c19b801b05ca0b7c26c844d08d21b9421d93f1232216cc2b88d671cc21bcc1e7444d87c644dc48183d90de61be48c881670d5d0b963fb84571db61b920cbc3e309be137495e82e508a2115c481844d0de61be40cb86ae88ff230480e802d074609cc04187f7074215741ce81f70916006c19b807311be1b9420a847f09a9122e460901d0fee392c2ae8083118240741f687f70915133641286e4891701cc37292e910490fb622b865e856b044c10bc6771d9501ae460855d01060ad41d0839d00d60d0c410892b033901ae80e855d01060ad43b0802d074609cc3fb83a1073a01ac0fb892d09ba0b7c19b801b18765ebc3bd85b90c3d020e3fb802d0742157410b80830ec20e941d18273118240741f6872b03ee24b424586c3099a245c2418e010dc9133639588670bbe36ec3bd448b867a0b94b9443ed805a0e9480e806b0ec1020e041826311820fb220ec057015614c433b84d30ad60c5c2f7888287db1fdc685901c879f114416f81ae810700b41d28082845b015c3dd860f0cfa3ad478c8e8a81070c1410b802d074215741ce830b07c60e8c13981f7079e46442b880a30dda0fb404180850c1616cc84b85ec8107020c19e822d12010fb63798d66879f085c3fb808100fe23041e7883283fb4bd47ce86dd0dd616340fe43cf87c6230480e92e90751096e222821c842f00b41d0855d06861ed440f882f1042203410b825a84c70e94016425b860a15c41d0855d068600b41d2839d074609cc0f8822d235507f60fe816d0dc908b6228846909aa4fc437242178fee1d844958863074a22c480e861300d739841f1402d8aba0e841ce834b2c920e5c0358b2f06861ed40168b350ec224ac24681f30fee207c410819d0916006c10b84cf1651085e7308b3283e724ac1a192cf1d7e1e4a016c1f30e8a00b410b83a1072e01ac59787b50aba0d0c1168839115a4d8c42687ed0ae108b60f980d5074201ac597855d073a096c6f8822c84b724041a596490aba07ac01683cf03e6035459983bd0946096c00d82e900e63a7433d870511fd096e10b802d079e0d2c0f980d5166601ac59783bd0aba128c6ea80731d3a23fc0de867b05f235342b8885f0b1a1fb2116c34309aa10543a28b332e26238210bc1f301aa1fdc3a2859483e70d2c06a8b3307420e5c0358b2f0aba0d0cb24839d1652294c06093f101ad01ae1cb855d09460d2c1de802d079e096c0f98b29045a0c1410b8c6d0c0228d40358e9d24362404382884b04c6208a116c34b005a0f3c0f98b290c020ef451a855d09461d8406a8b330d7a))) (q (q (ReplayFast.packedGroup 6 0x17c45bb44a9925e1b6c357816d18de123647c841527de12b430c88cc8023230400844558dbe44aa21fd3d1165e2f4458b441da7b2123c0d543ef91fe1c343878c2f06a2353497b8adc8787057427342b58c2a143c15a429d869a5eec5658785053a1e1a1e0c691076f047c61743ab87c20ed41f782730b8e0faa008c17d003200421a4cb070b8e2bb2008c01116a90b960de8348802300445d241778dbe198a076c943117500be36f8666802300445cf884301d900465d2801105ca01940178b9f0c9214f46d482af05521a444b083f502ee57744d2826108a208ec1c9839b01ee045457c87d701d6097c8a541779bba2caa032c177103a01921cbc4b1265212ba172cba505ca05f214bc06f052d0b961728b54864f189448083b32f760d22172c0110f9e23645cf828714a22ddc00c82c392ca4a1c312903b05521aa4348811f11763f243c2853b0f121a847f785ab0ab50ad62c385c08517083c126428790862e7a097c6eb003500460088ba516aa12f4076cdd3168100465d2802f01da192429e87451ea2576c1438b55173e2e745288cc111fe240409782a908c6097c3d4803912f61a4456e8627185e004408f428787ca2e7c5ce95db1ea22d5443f88ff134a2b1c4ac89a10fbe15648bd87a8825f20f43fd9137055253c4231888518ae0b0a076cb77174a1d14017812f017600645aa853d173e2e7425e87fd0ff64a1c81d82a91cae1aa432891d51f9203b44cd89f306ee0d443018f65045104be0be8ba516ee576c7a88c53173e22045aa8b9d0d0a4a1c89b87a70f52006432684a5249d02c63798dd8805f2304017817c80cb1b6c13181770dbe1abc041858f087e0aac0b9801b01e2102c1899618805f23045d28fe311820ad422c911b025e0a2c5a0845108c611841728b67280a05dc528828700ca02c41c78da90276154c4fb86a9085200bc1b7431982da0212172c45f08c2118c42182e516cd0c16348811f1ac50b963e788d916ee317c04c8a0f2e6e0b1c29288b71ae63fec557880885c31bf400d42b58516240214bcc3311090a2e421911a850f0f041e183ab16262be42e38b2a850b2f7417241778dbe1b6c0bb85870b1e4fbc042830302da2eea097c8c1025e05f2131c6df02ed04be0978a4a849f140408f412f91822e9488d812f16ce0e3c5aa8c3f1ace1c34127412fa236098c46c8b670dbe20f4324874516aa413c2ac8d67226e00640328a512c2a3304127855313de06f48958c5712de3fbc57c8885021603ac254812e84c72304131424f9ace44dc0de883d049d09be35480e50f11098e0be8ba514a22d545ce8b6716ee2e7c25e904f113e40ec127c2a900ca156454940df81be03e4097411f86a2047a0adc15b2f4908b622a9142840b082c27380130f120c9c50888e3110201bc404418d831a0dba04dc58705be026a0f9c3310e122d3ca148b3a83e312440e94019876e00620d9c15118fd068e94788ff0df22dd20d0cc131e064f1c2c58318832b2e6c5a988a519822ca2079c6f50df22e0206ac589052d02ce13896410511029e18b838104764fac4aa84c51895028e0de92c0810716340d74025804a02ac2be82b681033e641394075850a0a1c3e0805a80d7161c3f9402d84c6020c051854d005a1d8418283a10aba01d41a1806b01e602043e083fb09a6093c47f8be10af502060168761060a098c04088390106028c2a688fe8103098c04180a30a9a00b43b08305073e028c131855d00ea01ac07980810741028e131855d00ea0e741d080f3040a07dc016876104aa029c80e819512761ad4a4a882908ad00b613193e501060e842ae8075005a098c03580f3024a128c051830501661b9406a807504c601ac2ae87d302f90356156870907c61af474a81b28167098c04182ad0aba0e84079806b005a01d405183050e123bc2051c343125612340f987b502f9020e2ae80750016020c1d0855d00ea0d0c131806b01e60e7405197b1203a02cc10280d52a3618640cad3f10cbd03563398255040a0d0c609885f0ce21ca4240826f0cd6599ca4a82e115a2224c14340b384c615741d080f300d601d404180a3060a02cc040c0810f6a0e5a05ec58f0fd902061a18081115902cebd883e3203a20e4609885f00e607ac08986e508ae02cc0e981730df21472059c6f30a390206bd8901d06864d8c05980810c1a197c1a184571e06304c44b80e281674d8c9e188970fd9028e13180a30dca01cc05940b7814e0952059c26327c902be49884b72b5a128447c85b72879028e13193e504c601d42ae812100d605f468587d307c5020e1d0855d00ea0d0c131806b01e60e743e080b307f602242698ae7115a59041279611126202bc30b901d01064f6c039872481071f042fa808503e2020a047c1eb056901d606a8263011e1a743b0901d0d8602dc92140438ec2015c0fb867d125a3ad4021807525be068c374872d0c2a4e02021c67d03ee3ad41168042811f098c0be8263017a028c05d857101aa407418580f30742023c016855d073a359c3dd85f500ae0654156854d24c607dc33e88351d6a4b7c04294bf03423e742664195a5ce0f8c0fb8194845b068c1454195883a020a05ec26301aa407407983a1011e015c035855d073a178c37980bd0d6e0e5c36686c307c613cc0fb867d148e065435740bd84c605f42f180d5011e098c03580f30742) (ReplayFast.packedGroup 6 0xbdc31386491ea222ec10182bf1c2d080e014854b01ea2d543138b91173a2cac5cf86b9011a3e642b48f8106ae05a47f787870f121a444bf90d104d904fe1978b90820705f400882030d32040c3b9834f1ea204fa101c01100321d841fe84271c2e080ca018451183e2d545958b4117fe48ec69283c31b0d080e5288b77165657941014427923e5f5c32d8c3b2fd638821fec42500210fe6313936a85ef20dc2c942bf923a1102024cead084d00460088fa680471ae415f40118092004401188c10f9e2e4417b875d057d0bde6ae820e857f1be43138721008a18fc34b844720b6139424c40239182008a0f1c7030e0a25a40f140238092008c1fe83e1057e0bdc20886e51f161a7217bc3fd00220f8c34e83e10046012415f84110dca116476882730de6153408a8f830cda19dc61c8d690bb10afe1fe869d0936240c1fe834b069a00b424d869d00220f8c1f08049004621dc379870508f2133437284b9082e0fe42568dd305ee0afc48c855e899b203c16f93ef2b4e13b223cc6f307dd0ff65aa8ba5004601241fe84790822116400a4479804601241fe84110f9e11e45a09367099a1c8a093c417024d11e61fe8011004601242088b3f1206374c01484788823203c16f84110dc2026a208cbe927de103420884910556006c042858d0dc61f52276c3ef0d5e1b8c04243fd974a01243e7801107fa204c5aa8b911c7e4c9c61588590d522d04266c9a104250ff61fe8b5483c71c0c38285d70132260c4dd839703c61d248688640891b1bcc38286af21a21adc32043fd8092008c1fe845f16550ff64078901120620e437980bd26960c0c37183368663104437186e12c6501163658044851f189c34b815f0ae6047c4c4420f8d721be437382af032b04ac0afc62702bd012646080491749057e320815f228d012602496e8819b4c9c45d8c4d019a1d4c0f181288093004402486f90e1a1c243878b5317262dd431388a5032a33046178c5923564bdc11d820f08a22b74198839a809301245aa413792d22752024cf51026e012438287030de60a3c5ce8a7b12024bdc228837d813217e44d389f106f21e9c62c851b0c5e0cc4336428f973a34bc595413780921bfc5bb404980222e42011c37d00222f2c47f813706fa00441f183e100922f2c37986f91ba61b941f780230dc60a3a011d3ef00922f74011808487df1b840a6437d826e0c2c008884317950b76b3287d4826f230409b8b54850f1c14381890104ba0df417c834f150104de0088bcb005229445c88137173e23fc38287030472240497b81c902a108e6bc1970a83931b2c2ff91d082a3395c4fb96750852309209bc011050e2f2a024c8c116aa00445e595db14a22e7c024864917222e744808d670ab24c9c15491cf0d5217e449f89e723a218046d384ed0de218fa024c0111796576ca6088fe80235ec40088fa680470aac0e4401191822d540088023026e01243e78151055e4bdc82d86a91342005422c8213869e105c80c8d2482a3203c497801508b23e2c6e986f31072404c0a8404991822d5400c82dd11824bdc157905b0d220fd440793a9125e123422894051c6223e49f7861907de012410982391072304c448853d251e098433e823b0bc10fbe30c8597082a4bdc157905b0d5226a43288c3f07ca1f3c0aa855307de2ddc746928f0a121e7c006864c87df00f42e3877b15f207540758d3506ed054636d86af11f205441fe4137918204dc5d24331822a00ca09bc8c106620fbc09b44b18aae06aa1f7c6271ea222ec1f7834f16850fbeafb91aa86632d540118331026e2e743138379096219bc1598a570036123c53d88ff07de1bcc895803289630abc52886271ea222ec1a8835314f62d9c3d392f70e610cc609b81f396ee29ec94741558c4e1b14b2b41379ea2008c008892f0db604dc36f82630d5e44ac2b7923d0ef6186419887f511f21fdc0f9815516ad0cc636d892f025e40ba09bcf51026e0cc459b9543169d0cc609b81f38db60cc437986af002a054422c8d86826f1b6c0088023125e04bc0f988f927de04dc11c84b116ae2d3ca758b4c8963105426642398472012209bc6db125e04bc47c93ef0c3207cc25886eb026e006a266c6190a3a006430c84cc8a3b1f0452d84b111520ce43758874899b1334228851d0de64cfa28ec6af035e15fcb1344cd92063454257412f83e61b6c63788f502da5c2409786ae804723045d28b550022008c03484cd005a14744098e17165638fcb4e83850f4a1e8431394e48a3b2cac016845f091b203c4978901107214dc718848c89a720e41648eba899b00444608023095301a416bcb2b02ef3d443044069925e1b6c36f82630d5e428c61c81770cda19cc05f4023918201a416b8ba5002200b470b8c31102630ac48186f3095217c40118b248953203c49786db11f21e5400a42d785ae2e9216ec80f125e1b6c04d902e85af0044034880f275224bc2548451280a38c447c93ef0136133416e883906b24a3c16b44cd918e12de5918951164901a64608ba516aa12dc36d801100d2186c497982b096112de01685130e121c345228b2508be008a258c7750ef64e1435741f38db620b2034cf5100d22e04bdd8b3480d300b45aa851300d22404254811703e611e620b847880d33d44b83845f11fa5bdc0348b24895300440168b551202240c41c86f30952)) (q (ReplayFast.packedGroup 6 0x17ac3b088fb0fce32047978837067b1ab413bcb9123122be209fc065027e09dc7a888fb067a20dc9b5433d80221d848ae8483141109de52a8010827f0194212801112421d8447d8277106e130470b8b77027e22ea13bce811bde039c64e406591822e944608064841709dc1a7833d077a4784aec841f084211b42358d9118e6473c492820b04b90cf6516833d15f50ebe1de916084ef2d0c51c878104ee316219ec78104b90cbe6868af680db0b340758f990022128c46c853f19fe3fbc7f28647116a18a432886910bf22704505878713e210dc103920b00da202c3f141958d6e2f92083c5b90b1a1bba032c065173d01fe008847d23e5019603f80650022041c0ca833d097a2e741d78b41209a0cbc08a894d1baa12ac998866c875f49b4197433d80ca2e420cac01100fe041c03284a3172206545a0868f1086319437994c1022a240433381bf0cee3f72197d4c118c906560328b91032a01fa143c115050e023c4a68574850f19dc5e0427790860a1c47f41958e6a0652083c07f06f2019400884a314a22e4457c80eb011a041c5a08195097a2e746b39137239e1c14540910d05f20cbc589833d110a09dc85583810e8e3fbc67f89bd0c5200c2197c1950515041e1de80eb14a21a3c4158e931a560d3c8e786a90ca21a448f08d91133625744c0841f0452395c49f8107001a191c085850522950656008847d150e50148f982b101420652147c3bd15f50a2e00883c9087a11f45438e4d23e62b0c8a99345056d06560b9816d00362f7404287ed0bd60fba03fcb9f165601fc7ce8b4080ff2e7c03f8b9d165603d40ca94fb162506565ce8065172212f400884a304be24046b3819504e318040df419594a23d4412e407f9656065458983af00ca2e4452883e500fe049407a827110862bac72d8243116a1e0c149846f08e2285cb8581910ca22704145419580ca01245958b9107ca0652024c011087a012211bc4ab0105065637c819480ff019403f82372a21065635c8e95032a0fb213cc6270d72483211bcb2b04f2019403f8b911e1a55ec1f280110946236407a8af9162642f46c882cd0f6e08da13ccc65173d09c6421900a846f14fc67f40b3a4422a0203fcb9f00ca02cc5c8807f0a7a152c7a880f504b902ceb3e87cf00ca004421e808700930ff414796a3010612ac7568c4f00922794142408381061abc0b9801a810f008c5c8407f80220194197807f054a128c0598271010d02ce5c88f5504f22ddc59586ff232e1dba043c4bd11fd01fe032805b065e01fc0598015010e1ac447e95248167019419780b30d6e016c03f82a5046e09c637980bf8cc6199c61c80bf0bb108de358874081670194197805b00fe0a9405986f30d622d02059c1af0d5e30e4af3407f802210f41fe828f11f201fc25f84c308ae1714600407f84e2004421e8e53280a47cc11b97a109a202ca024c011087a01fc0b687d509da1634024428f87fa00444748bdd2c420a3c3ea858d00350ff600886e30dc22f7404282ab0bbd0cbe1978afd15ee1e34578432f9f322e42028ca5700a10b76008866500790afe008893308ae50148f98e3108b1019646080648403189c9fb41f3835a24dc78940d98d221aa43c385850d823fba032cba503e60b740088a51173e210c48082bf0402019457c862702aa416c0758cff230a03242d380d916820d3c5fc88c8857f2e7c6328843120206f4528802d01ea2cac2138da915964c8c7ce8e5b02aa1aa44e1828b0f1103660088933087a11f406c91f311f20f2410a82be80cb004436d806502ce0cbc1fe801488b30a3c33f4427802224cc36d82630dbe0cbc35785870b1e44fc05f81da85bb2e9416e837903e619243a2801109462e7c25e8b9d1ea21e9c63285d117d644dc17c81bd15021d644bd42dd974a3d44aed8b9f14a22cac5ce91ab1ac21e9c5f581bd0ba204da145c0110946236407286a106e20b3421b41f3974a00440f9893305160b745cf801516ee4bd436d8167065e0ff613483c38cca006a197c6db067d0b76008843d08fa2a1c06c91f31ca60f2c1e482b104ae280a145c011173e2ddc42192f52c8e1b6c21e821717ba05b416e41f3974a2e7c7a8801112662ddc0f98b9d0c4a3ce436d828b16810afe73e8bdc8517004421e828a82cf059c008428b851623e2147c011087a120447c840d02ca2f720b3c6fd07de1abc56c816717b90a2e6b391370de611440d7959d10610046460801084db057c7f78a9884071e140c8c789020505461a68139865e358a084c351069e22dc616864d0d2218743d583f328da0a2a023c6fb008e1d3a081c97f0d5204241364013827217ec2148e9e802305f45aa80110ec2040c0148c3f0c4e080c5c886b90ad2004c0048361173a3d443798f39051e30ba009c761187e05545c885690d723fbc313863f173e05a4009815103221f3c15f40138f061e143c4801311c6277486e8a2b0a0d06463b08f9915f21ae4313837911f622ec79c81c116825cd4249861d27b2064215fc62717221ae431f815516ee0afc37a8c7f218e3ce402289db0d2d05465cf86270d7218fc0aa8c3f173a31247a88f39185e2fac14790dd038249340a8420382060044101800900521d842a5862716aa2e4407a8b2b173e1ae42b4816923863fbc17bc691053f2b2c14f88ba857f2e441978b76840700443b088fb0206) (q (ReplayFast.packedGroup 6 0x164008847d150e189c032861b01d6004421e893319fe1adc2bc818718de190c16c81f502ca13fc4f584db003622742f3856680cb004423e843d12662d9c67f86b70af2061c63782d903ea27ac26d803d014d0126460817d1182019400e807f0ec20124036880f002210f416f83310af10126024807f0ec200747a88e0c80ff019402480110c4e01fc18d8009011101fe5d28b9100fe012405b83e50046152c00884a30df223fc429844718821ae4313808d0d46451c34b872106ae03142b98a9e80ff01940648ba500ca03245c8807f0f9e008a03fcba514f63752024c8c1002204fc05182f300fe02bc21e8049172209e45d2407f814604fc00e8011015e10f423e8a8700fe394c05082b12346304c12b9442815f04fc05182f3003a01b2051c011027e24c405780a3087a11f4543807f086e0f2c05c8e4d073627ac26d821b06820ada051c0bf015e004409f837901461224a2b92570c4e218c19e40a397222e9400e8011094603cc8268b43167618b40d1890310aa214c0518a80817f02bc09f801d0ec2012403640af802204fc00e8009101e02bc05f843d08fa2a1c03f8e530142468c60991af0e7102fe5d2801d2d4e02de00e8011094641340958b3a815f04fc004801d082201b6826801480d30ab43168f3880930044498843d08fa2a1c21b816d02e60f2c63781fb0af2136c1a0872e803b230409f80690022007403680af00922e0459285bf069a1cfa024c0af027e0044036801d009218b405b8ba50636022205bc0110b7e2e92057c13f00da0074275842501ea01a45c0862d027e2eb40578943185d01b6034806d16ed022670b945880db04fc00e806d0092022400880b70636385c3169458816f00745d24089802224c40348009101e2e6c35c80f32ace361412d8b7080db0074008813f068601a41e4808917020074034813f00220d0c1e48089009218b40368f51027e02bc31680ec81130044498836109123a0c2de406d80220d0c498800901122e6c60986b9090e038cae040498fd2007609f8069002223ec05b80bf003a01b4024812f0c4e2ddc3848554825f004421e812f042d01260348b77009202dc70b815e80db0044498806c82bf3d446b1412b8e121ae42f88721088e057c351812b03c102fe05f80491ea202dc1fc40bf80923d4403480b711f604fc05f81670f8253b20b3c011087a0d0c498870118de23cc3ea816d19b60c1a05fc8fb1c2e005445d8c7d017e4a4c5eb4049816e004409f880f00d2012400e8a51010e12dc0b381a1857e15e4309885f24c9059e0168e17002a36c45bb824b0e1229d2043c011101e1b6c10b948b02ce1114609828480931f3c0438069016e012400a81a1017e2dda0d0c049027e005405b801100d2203c1a189310f621f04648825b186e23e435b85b508d2381a05fc83f198631f205bc0b7027e01a405f80f50c4e3d4405781a11e722cea0d0c0b7027e004405f801d01ea02bc4a88b39029f0d3c21340f5802224c41a183c907fa007403486db0cca006c30986eb089d02fe09f80b711f629ec03480af002a2ddc7a8834f1aaa20fc45d40b7827e00441e483431262022460984871f7a1372044c425101e00441a18931115e02249b191a2815f00441e4843d08fa3332036c1f7016e0622034c8c1027e03245d28069002204fc036814f015e070c1a180f5022a253405f84ab0cda3b5c9ec8c190036176ca9b40f58022070c06480bf173a555c8d584510d4902fe6ea8b90815f04fc0648ba5027e01a403680af0f9e021a057c0bf00220f540a780c9068624c4024827709560fbc61b9751043a137c666872f03d602bc0d08c13022a16b4a9b406d827e03245d2813f019201a403680bf04c631bc413801106861f044988c91186e03d4397827529860f2433284df095639343574275802205b4b1087ca84c700441a187c11262324461b80890d0223e46d28313251503d609f806d017e00441a187c11262324461b8f5100d204fc008862705ae0f241458ccd08a23104bbc40bf80220d0c3e08931192230dc4078089255a304c66f8fc70aa101b609f80c9174a01a4152813f017e098c036801112620f2414582750956199c3318c39035e176437193a080db00b45288069027e21dc5c88b2b173a2be407a8f4d17b6284c90c969f17ae01b205fc069054a04fc13182770956199c33180bf023a30e460991a284ef203c00888612c964d8c6eb426384ee01a609f8069002207dc0a783d50ce61a1c8b18ad880d304fc064806917490326005801080d301a409f8011003a0d0c49880c907920b741fe84310db6098c3578c390cda199421b93a1061a006a218c0c900d210c221bc011087a1cca218c62700220f247a88b9d1a9a3ce411d93eb1681109e3139458819304fc2548069827e004400e8343084a032403444258022203c1a18931079219941fe8c130036184ca9b43fd83de121c26e40c98022203c49880c907fa304ca9b87ed0c32184c2c88c3915b24fe43b3866887fb02a415f8a08819300b445b8af901d60dc406491fc87db115c26d430f8c4e33fc36286c117b6284c166843080a319bc028413f9182027e0be806591820194008892111f604fc1f68f51061e0ff48d8809f0ee50ff61f6801100ca248409f8489122651ec6e18761189e195413bc62704ed0fb60088065027e370c49084891226) (ReplayFast.packedGroup 6 0xf949368bf301da302c51d4187826e3edc0578877101a009459483ff0f7201940a7c64901462a2422880bd10c212ac11b84bf093902f605196f10fde1fb419b80bd0562163421d8186804b2034173847d08d203ccba48c01004a4fc209bc343015e1ed425c8ccf204e053c16087811ac239548d5870508a2130409b8284898311a4079974927e21624299850d09f9053e3e7880d0046028c0a786f3093a1abc25fc5d90b624fc20a7c8ff034e20e435b814f0fdd12f61e4847d08d25b2c2be827e89730f941a184a310ee068468586cd0fee23840d384150de6127407984b6826f04dc6a644b79a161b3447082d11fca1c8461e8c15038212843c0884d235612a6617847906ae2a0431489e905ea34c2250cc3d0d9a2a4459685a926560ffc32380eb100d03ce23e926d01e5127605183078bb21634183409189460bc4048841f069e01cc90483092de642d220fc5a10e3e2cea178cfb7021701cc59f40918122128c12f810b00e60b0417d87811d264d9c5eb821a82170bc42d08a3916861c8423c84f10e060b92048c0af101a1f3c1a187b5002a0d3c0398023204e3a4c9b380990bae1a444cf898b1306258404883c90216063c42f8c130f8e49ca085c25f0a7a01540854091850a0b847ac8bd71be60242085c34f0c92097c1bc868d04ea47841d78d91083e042c006822886af3a7400f835688f33a7423c449bae0e0f745ab4499972612ec5884495858237f41724487965a12ec58244798f1e007c23c8552827b1be435e813d188111ee1848d6105810d5e3c7855285cb46ac6b082e51a990ca6740849517c60ca41ab421588fa49b4a20840b1c9a085426d44799d2a11ec47f89010e061e2a234cbf30cca60a2008c0110ad90ec600883b080870044021445980221ba21b6c01106d9067e008819e8233004408c444f802242c2063c011018d0086008802082c300440b0444b80225c02222c011252d01f6008807c816b004405a443d8022310a21bc0112b4510c60088598884f0044c204425802217f2208c0110f7d0fe60088a8e87e700443f843f180221c721f7c0112b790fb600888f687a3004466e43618022597a0cec01103390d7e00886aa86af004427c43558022534219ec01117890cc600895ee86570044444431b8022308a186c01109390c2600894da86030044b6642fd8022543217dc0112aa90bce008959285e30044b5042e18022581216fc0112ac10b76008963685b30044af842d78022561203bc01100ed0b4e0088ece858300445d542bf80220c22145c01106010a160088b3284f300445ae427780220b4a13ac0111601098e0088b6e8257167c88682f907ea04aa12dcaa511750966225852111fa0e12109c93b0425068637c81a083af0044af891ab03ad092e9368b02847b1bcc2ec4225895616342ec421d8956176210dc01100721a441f985f913e22eacaaa8e550c79085e008834f069a2d245998659018d084ea8d82590c325a6a09fc93b182622a44558613027d02ce05985f0831b0d340c68ca483f70d3c1f841e1802222ec79c834d07a1075e0088b5d169257c410941c390061b1c46e41ab96a62ca422f896c834700445ae8b492be20d3c20b8dd31f165d1433a82f1123226cc91d832a8343398435e87f7034d061e634801a82ef236c773416788a239f20afc1f50091053e1588236827f0cec00d412f8c4e0a7a095d0a904c104a648081bd012e443417c88850f521eb4292886d0d861c5207ac097221a0a5a079c2fd288103b657b926d167d038e366835f2ee5032649d81f719de06aa062c34f069a1b94936834a80eb0d0c536893b07920ff403a825306aa2b7a05fc6b70d861b7c8768086816f28bc6a691ab05f2254a057c01103ad029e08a894d0355028e0b68ea905bd028636a85051b11027e1de8c1522da33fc8c288bb0a020d441a9811f0eae167c21982ed11bd0226312916d00f2149460a83bd230a03ec28087570006154c5e982fa810f1b7c337861b21461ddc357893b2479005e31288bb06a60d44bdd864d0252005a03fc3b309d101b60368b4f05de2c92036c6252a7e40ec1d9858513a21aa40c08b2080cb152c473404988760fb200ec82d22fa2172008c8c1013e00745898011009224cc03285bf2f6201fc0518015010e203c5d2862701121adc7018e31014233fc15e834116562be411284db2a4212840368fc716ee53a46b68d6516ce141428083bf047a36c2044c011009216fc5d2893301460054bd88087101e23e456c8089082a165c313834f14a23ce40aa8e051f420dc485e859f0446039457c87870ce613bc7468b768143004471883411c0624cc407822509b6028426384870ece304c16040a38022203c0d040a1802224cc263877d0c261f1a044c80f002224cc47c8ad90c32458c3ba81ef0eca132c28a801a80cb5ec400e8b1300ca1fa4024806500fe29445ce80a1011237f459540a1809204bc00a87450022236420a8c370b2e0d3c7d08fcb06de0dc411189ef077e233c80040898db600444998217030e31bc0fa88290f8e136c16c833b05c101fe00e810c80cb01940248011174a189c18d84eb011101960bb806480db00440fb89330ce60f3c01e861302ae0b02032c049002201940fb801d16560f2c34380351dc62d9c3ec8b770e1240fa032c01d16260124032814f1681019657c8b2b003a))))) (q (q (q (ReplayFast.packedGroup 6 0x17600b874510ee017404d8127036204fa093c0af034e098c90483ef0b4211147fd8fcb02a6361491287130b42333c9b381b50d523e4c7d085848137017400b809b041e09e42d082d9024d083e3a281b180e659b459b8a39167654fc225903b11be1b5c4e882cf059645e4196851725ee311a04dc0af034e0fbc2d0809b03474fdc160409b92761ecc30d880d01221d8c0f786fd068221743bd405d90ee005c02e81a70dbe09e42d081a3069e105c12f91e1029e44ac13a405d815e005c0c3805d0136333c13185a105f60b043c0834f1e7218a431587a90e6e08ec1078ee31f260bcc27a87d908da09d448381b12271083e0c3893b0dbe1ed41a1820f03ee19cc1ea877925a62172107c05b04ea364c144409b815e005c0c3805d0946026c106c073160e12ec5a1409b802e24ec0578343041a1fdc41781f5013508361a180af0f6a005c49d92cf0d020c4c188825500b60a3414483c9043e01cc70b8d9115d9061e49d86df2146061c36e882e80bb02bc00b880d030e19243a281a704c616849b381b51dc63e4c7be805d050a2a243ec8bbd227209d20dac80d12761ed41a192cf012220e40f7890108a20b841e484dc834f01cc00a418792761b7c8518763068221720a9c26324120bec63c82c0827f09e413192090b420b640d1844526ce227cba2903b1a4a099c2a34137a7e20214151814280930d0c060893b27e21f0c41781f510520122066c07316722cec08b8c791685026e76d8117047d0246406813e80ef33ec38f8b4e802f02bc03b904d002e4f9434e83e30d9a1dfc1f193e5026e1b9440683e327ca1b340228091003e0ab43e681a71aa9024631386f911fe20e43f6856f0d2d007e051801f08764fc419b858710c2087200fc01f019901162518379047a189c0da401f893a0cec2554017803e2f2c00f8077209a21dc0228fb7149a2cfc5a98b11085a487c4708b290daa1b5c36194ad25ee19d41ae8b931522026c1138bd316ea0cb401c8016808b21dc03b801f209a024417e8279204e083c97b9327008a053c04d82c105f61e048d58d6108a21bcc1be409b8146026a0a7c4110619026e5f4822505a5024636681530895007e03b88770946026c7d48b9b14ca0fb458e956d182a237447082d1082a07040488bad003e30bca468aad0b0a251c46789b5208d026e2518077209a02bc43b809b1f6e293459f8b11182a126440688e7047a2ca49e683ff0f722b0450b814f0ca2154ca9f8b74813701dc82684a3015e026c17e8f93204e12548138ccf094621dc3e7880d030e008c14280a3069a090cae287b9237e4cdc22886510d5217e42eb80bd1366279c4c1883921f20a4c87588ff0f5a09844a58541230a123204dc077209a128c43b8d0b01361b34470841505a230f443b8e9d01221b3447081c11d3a0b447f287210946083425b900d0941083674e86cd11c20b447f284a30e3e30f41bc820d0c7e191c0f1926d294612ec5bc420d8b520b9454841e381d601ec25d8ae881371b344708d0b05a23f943908c3d209a2c1c25d8e9d152216a4995863f0c8e22d4075836b2012201a03bc07727ca1a741f187c507c64f940578409013604de0908d0a81370d0c1f193e50f6a2034012834b069a04dc04d854d0f9a23fc0d3c451107202f209bc6f901e71b340d3409b901a033420a93f106de026c10f85bb0f390336051849d177618cc2558be108ae218418a4025901a0d0c1f193e50d9a1ed4012854d034d01de03b8fa9173629941f690331fde33ec5a58b5f182a0fe447082d1082a07040488bad0f022ab414c8c2f12fa27a44a3812f0c5220dc0798b3504920e1499b81b908ee025c4288294812321dc3e78a910b4a16a43a6863f0de6189c24e407784be21dc048828b026e01dc7db8a4d16a610b467d88df0daa1b5c0d583dd05de4bdc33a80cd114a2e4cbe687810f1e2ab4468894f12ee173461a87e5041a0932066cfb716a633ec36186d70daa1adc21688df149a02bc43b87cf01461c6c5488be905a62f4c167808316ea20fc6b186a10de6194c1a8895280ef21dc048813704be054c13c92f7264e01dc16087811a5e086a03bc87704f24bdc02283e5041e0a2c12f80af01461c6c0f14045a04e482418483ef00ee32dc85a8d8511fe01143cf80cc83c709e497b83e5041e333c32482d308220a14481834d070a078c69942d397d208dc00d82d3092210320a9cd0b0d9a238420a82d11fca1c8461e83e5146e30540e0871f169e054cab1956b0f02213472a84a882a721dc3e780231522028c2d285a917761d3432386f301ba03ac2ec8aef0b1e054a09bc2f104be5a240d14091815e21dc251809107ca04dc65d837f1f6e2dd441f8c152a7e40ec47383b3165208f44528b930f021e3c61783270b3e459408f423d901a08f21d9c3b3182a0ffcbdd8bd309d108f623e80a3017a104c41c87eb047a23fa1bfc13701220f941a184a3015e1ed443b84b906fe11ec0d084b686ff32ec3e7880d0046130c904830900ee0a1462e844706fe29d2261c6cd11c2069c20a86f3093912e6048813707ca128c0578379030e11ec366871f1fca0b945bc418788fa1f3c4068023017a028c41c96cb11fe161c11e4137812204dc0c38b93114a29347db84a32f9a24040de8c1500761e3c2ea8553132607a425c8b29069a0ffc617894f097f251c1248c348973) (ReplayFast.packedGroup 6 0x16841a780a2821f000c0878fa921122d2a087c017015e000c0878ccf0b4204c413c82d9082e12bc2568627069e0dc40728f3915961e143c4895a8263189c1a787b3012230bc160410f802e021c35b80031a3a043a08bc7b30c36203460982c9115a0acc0ba801a821f02bc03687b30122128c1068dff01d1021e0018087021e06d408b8121a4122544131411780e6044659d89511671043e0da810f000602fc66782790b420b641a7833d02b6416c9b38f8b0d2a057417b410f836a128c0438003002e1d1405780bf199e1684131834f0c4e307c3c082c102aa02443da8ee31f263df414287d904ea03ac8c2804f078a14140f983ae817f000c05bc87700e602d651c88e6810f02d4043801700061d140da81b124120b642f840b5810e005c05787b30006024401a808981123ea45a58abf16050226044834f00e6028e90495390581022659d8117251d021e057801700ba000c0438fa916964e245af4087815e005c02e866f000601b4043834f0f66186c13c82d9082e189cba284af062e07543bb8c2f05822034609810e810f005c00180af00ba06da036c1b70b410176337861b12764a943ba81f5007a20bc19d8762806724ec06093f10311000e00b80af00ba000c9f28cbf0d3a00cc1f089fd0696012400ec80d0146122c9d484c9003a006a024c0bb17a900ce001869d00ba005c057821d07b215ec3c08033055a1d6c01982ad043a0f64090853d047a0124139404d869a0eb2024c6250f0230bc62a8d030fba0d441a985a709ca00c2019c21d02420f6436f820f04e603ac3c095030fba0a442b781af0d6e1b7442e8641105e153c45c8d92805f1e0400fc8dd0fba1adc39d400380ba005c3a280af00063ea4532801f16be10b40178b81106e21ec67d88df0d6e1b5c0198bad0f020a645568c2f13fe047c29390b50cae06ec4f1871680671fdc43b87cf0916133c9d48a910b0e163c00d82bd25e61bf404284510aca0c0a017c0170dbe3ea45af842d14ca33ec35b86af01462eb43c0802f225602fc5818b7101d623bc04f402f966a0fc41a68639185d007e3a2821d175a01243c08b1d003e2e0441b8c2f06a20d4ca4689e3005e2dc46c28a7103763502017c83717023ea43a2853d047a2c0cab380eb18aa1b5493f803114e2431a00fc21d175a29943a28877030e083c5b88b0301d6013c855948d05aa44e409881ad0a8e1aa4348851f12960eda001c05d07ca005c00f8003005e00cc667827924120b043c08d6306a20d4c44f80b680671d1443b8033085a32ec60a8bd519f64bdc33a85ab06ba2de454880b5207645e40928c46806728f45a78b572a7e1e04426903b1ac60d441a98c150f1e0c9c2a981a5186900be3248003003e005c3a2806d04f20bec1608781005e098c47f87a70a464bdc1ed91aa805f005c057866f0f6609e436f8d2f23560a1422890ed006600bc13a808700a23e4c07b83af10ba094c19c804d046101b600b8003003e01741f288770dbe19243a2806d06f244ac60a957b011233ec5ea92f707ba1adc36a81af0ade02d43c0884d0f1e0d6c6b040b595f62a44167832c811308945ab406d982a144c01d842d17aa4bdc33a8c5b151225ec24d88fd0b9a17443c0878f068a2ab201dc513182a28f45908b572ad60d340c0803b0f1e30bc4a784bf0aa5000e00b80af101a017424593a9003606a400f80b501461d1443b806d199e09e490483ef20764bdc2eb85f90ca227ec4fc895d0112098c222807919563fec30385450a0228740018285022209d2044c279002e02bc406848b2752006c05187b30112053c088849105ba5bc427f8790811314f43a2825f028a015413a832b05ba07742d386d8810732ac044406d982a32ec406848b2752006c37e80a301061abc088885d057a01b2041c48b00361bf4041411197d2006c37e81ed022207c2041c153010633ea0a9cb4f15de340c041c6b70105051630d8218816b203424580a30dbe1abc2ec86dd10ba163c19b82ab182652640ed401f815e005c02e821d0092007c05a81531dc60f942518cbb1b0612ec5b48b79071a189429280792076121c65580f701f6022457d40fb88fa24ec0fb83cb24b233bc0a28d2d09b102d602e80af002e0874024801f0a7a08f407d827524120fbc7c982fb058203ac3c080b511760b74855835312ca169c01840fb815e005c02e821d009208f402c801f0f66186c29e83e5094624ec0f1823f215612ec5bc8afb0c4a54fc6b28c550d6e13fc93e856701f6146c01890b512ca1bcc2698ad7105d08fe65d92ff29ce2c34a518b150e261c4448083b30c861e045408c1d05ea1f9211ec93b29d207dc01a86eb0dfa2174199801a843b20342458457017a304c41686b5020e217200fc4a300ba0f9400b8745015e1b7c0c3801f041e012410e82c104ea3e4c131804f145e37ec1d7421d982a55ec0f1821d06e210cc11f94e716162c5411e87810f72113211fc4bb16d22bec05091390b0a263c4e5423d962a08963c0803905c90876abd88b90c821adc0d78c390cda03dc10e84bb16d2508c57d421d917222dc585809f15d1012606087b500924fc436e882f0c6d083e36f893b03ee599c33987790c32184c42e93f108ae452200fc6df101a028c00f96cb0d6a1aba02ec05d036b06147d4405d80ba04fe32f93e4824f24ec3da834307fa024204dc07327c9)) (q (ReplayFast.packedGroup 6 0xce9f286c3055a00cc681827280671ecc30d893b0d3a00d4a7481f70066013c24081cb00ba0f6405d857b1b4a1e0445492bd00b1017624087b3101a5bc416d879d0a1e142c23f404fa9d219f43d9861b055a18b4048868b07b202ec2f3856309fe013a02cd34d081d013e9f286c3201a19141b188e48077005c01893e500da000c057803b108d010692193e48077031480683d9101a4ea40e28481012500c601880410006016401d8ccf04f2482438485f120760db447f846108c6149c3cf8304807721dc9148a3d11cd00c6020800300b2017401881a9008201b400180170076333c13c82630c4e0e3c0aa905b25ee04ec348898d1366154c214808704ea19cc0278a57029d021e8c2824f2281017600b80af0f66186c018804100da000c051827900ba021c054814e80bb189c667866f0352017452b8275050a33fc1a686c523c222ec56584290f0a416c97b80d881531f5c05240a3802e00c402080032452028a052c11d0ba5021e394808680bb19bc39481ed0226015c3bb83b100b9028e39483f30c4e33fc5778087822631d202ec8352e36051a018c041000600c402ccfa924522d7a018c0590062010400180170e8a00ec667827904c63e4c97b82af027626341c781550aa610a4190822709663c240f3405980621924020806d0006005c01d8ccf04f2098c82d92f7055e04ec348898d13662604027827500b20de42158627071e46142a985010852047c8f0405984f20abc82d8ccf08220a146998903069a03e45658258809f09e412f874510ee049420e8411050a0e5c1a68fc903cd00ee43b80868063005c33780af0f66186c020806d000600ec01887d700b215ac298852f003601740a78017009e02ba02ecac9159900c608b825f0a7a017413c82750582189c075878119fe22ec360835106a60d3432192f720b60abc0188add09c630d202ec6c30c4e05ea01dc0af002e000c020803b00da01740a781151036006c247839b04760c447b3835480bb02bc00b8003008200ec036804f8d860f9467d8b090976045cab1403b8f66186c258864b0a62006c027803b082246ac160403ba45200ea027c80d282d01060368003002e1d14057887700ba29940208b810c5a028c0d48369163a02945b88ee30a4a0e3459a8c2d1a8203dc02780fb160502963168fa90c361ecc3618d6d19fe13fc58180ff016253a2051cb810c5a29947d480a316e2350407b86c31aca559c06e81f700661bdc58e83cb071a2cd2027c38b009e090487e87ac81472e043168fa90d8657047d486c30f66186c5c094e900661a2c2f38484808301747d4806d0006005c0208481012602269378b02808301740578017000601b40208b711f5224ec361862719fe2c0c93681f7006607140aa916d1fde18fc59a8b1d13d614041a684150d120dba02ec00310ee017404481210146254452088e681472914473408980ba128c0368003002e1d14057808903520da42408093014a09d466782631f2603ac3138cff230a1b1428090ab014644e2049c72903de24ec33981132cce1de40e9861903321162044c05d094601b400180170e8a02bc0448ccf04c6189c0aa809300b609d407591850a0202a47c99139009e42ac1d781ad014707a4051811f132102a63da834301220b046178d4d069a08ec14283c90519024e9368033038a0bcc0558092811301b4001801701120296abd887711cd024e609893b0036115c19d815f105e084a044c93b0ce607dc0e2833b13d6562c20a8a1e810f1b0c31381cc80bb005c49d806d07ca000c057861b0f660174667804124121c24043880d012203a416481a91f2620e488890eb12ca146c13680ff0d6e13fc01a82dc810f02bc02092090e12189c66782fb0582021c7c98c2f1d1a14a42938a15014a241a043c93b018203a4019834327e220bc0fa84df09b60f2422882de8083024c020405d802e02bc036800300ba005c24080af06d207bc3d9893b248a4ba420a87f709b60b241a08da51ca631a4119850b0f39017602087b3012214f449d84a307ca017497487f709a64a3c5bc84bb1619017649d80c101d20d0c53693f1105e20e40b3890080831ecc49d805d010e02a402c804101124fc426295048153017433787b30c3624ec2b588350a62116400d833b02bd022649d94e903ee27ac01e408780ba19bc49d80c1068629b422c81f502ae057a036c13f036a022404381a9000601b405f8ccf04f20b641a78acb1a4a07ec19e936720b6081c0ae8a9e80db02240368002811302240da409383de24ec30d80ce8113021c00b81ef1276128c0d480a900061d1405780b5069e01cc66786270112098c4a88c1f24121e143c087290582055440680a304ea19cc08987790cd60ec461c80930a69028e07591851b220dc428282cd0b0a16bc4c7899f03d244e4114408980e624ec0f7861b019e482466780890d6e028c6b28d03101a037413a80e9059219f4a748f931072073c149814907960a12044c93b03de186c06792090f6600d4952877b011209d40e8880d18aa0a0c27f80590ace1e7477e8a9a816b21dc05a85a0819f1ca4337877c810f04fc0018017010e043c09880cf1f5105167d08f92819f16849b3905b019e09e40eb82af1841033e1318951241216841a786b70c4e307c67f86410f0a09d406e80cf229e0a12098c0870d6e005668e80148147) (q (ReplayFast.packedGroup 6 0x10cc7f287211a163a742a58003165e11e41ff83a31521009e001807d004e0b8402dc9a52251009e0858e17000601f401680d700e6152c5a28843134a1814229921b032d00261ea80090ec212249a28027006a031c7cd94111dae26bc710801b0b161fb43fb81f9015d00d601a8fb70b4248241a78138806b012401a810b0f76015c039827b167501260398b40804f12241ea8f6a80470c24227401d800644a47db807d086210dc0df844e8013000c03e801d2bb60024936847b2c46167400296e280130de412f800300123edc16085a122521e044d2846b08da086a00ec00300fa0de412f84a3003a00249368027008a20e40118fac808b549447f81bd0b3a5d041388b75058e00f6292831e80670c64b65402780060024936952507ca0de4251853d182a32ec012871f0d9a008c5bd86a31072486c20282f90b0a27847f28260804b000c65d8c151f5a2dd45ca883f243603d403f40239a161b343fb88e10886034a00ec0af000601f4198804b2252269447f84510de60c24ba4811509f619b2004c25f0006128c0048073168a2cfc59c89a504e23192004c4a3050e0172001c003005a00743b08009018e008c494802500320f841ec86e5076a1e04139945f00d10096011801d000618440164023800600743b0802300521f4408c4023800600b400e892b073a1daa00ec003005a0e740118025003a09cc1dc83b507d60f841a1893b015e049c06087b5096a24ec417819d03ea1f1c16284de803b00949f28023000600b401383e1015e012465f93e510ee01cc473801d0dc9009e01e8025055a008c05780270576149434e8033145e0f62019ccbf27ca21dc03988e7043a1b92013c003005a0e7401180af007a00941568625004e1b9401993f707b100ce3d994e926b20242013c023015e009401e8033047900960118003021a0064012893b068600b41ce80af0182067c23e8026804b24ec1a18003005a09540c481f70f8e0b143da80ae804700f401193e507c60ab401291cd04e5009601193e5080200f4011854d055a2104057803d004615341f1869d27ca000c0168025209a1b941cf86cd0089009634e93e507f608ec6a683d9004a197a011c03d000600a41de80af00462bcc57b8b030006016cb73828e80b71bfc00183bd04ea04343da8343101a03ca011c003007a00a40168877004601d403683bd06f2016c23e80a3010e0c24904826307de3422051cb7516ca2e4c4528c78810f1b340548e6d1976238414883671aca19043238b7916c24a4c45a86290a0a0d5c3f290271d6101d6001802d005204340578023101a1ed41a18087031d008e001802d007a00a4057802300ea01b67d48b9b106e01b45d64075800600b401e8029015e008c23d8003021a00b42ab802907f6094405785f5007a008c15b80570f6a21dc03a847d0152102c2ee93f102e60cd40784075807a000c0398b3f168653dc036c0e3185d008e08683fb0f6a0d0c57380570bea21dc40680231f5202ac5328fa904a2077c473806c8047203408687b506862b9c02b83fb0bea01d47db802307ca028c35c804480471f3c12881df004601b203ac87700ea02ae05180a99976239a051c47d101a02f4043ced7182501d6251805c80db01ac54d80850b1e26bc3de405d80e6107c59f405b819a014e184920904c601060a582e2807b000c016805300da0eac001802d073a24ec064827307720fac1a183fd015e1ed4060805d00b660cc75980eb007a006c04280410c26217456b406d80060e740298019127600b4064810d06860ff443b83bd04ea28b405787b50182017402d98331d6600f400d808511ce184c36e8ad680bb186c33780e9012601d43cc834680a7014c057805d04e601b4075804080db000c016827307720fac1da83e107c64f94051903307bd01760578053000600b402e87c907c64f949368067a10a1b9202ec39d0f921a74936805d0dca01b4033405d822a49b411586e480a7014c0018029010e04341a180af0f6a0ef45818af7034209d2029c003073a00b40578087021a00a41a180530f6a017402d82a5306612ac3318667023a556a02ec003005a00a4086839d0686014c049805d023a046c02785890785014e128805280bb0174255866c814711f426040938a5e14c43e39748810f000c016802924da045402e80af073a21dc086806d010e3edc52688e6810f021c7d48dd5109a008a043c0030052128c016837900e604f45a5406d81a20d0c3da8115095619b47b587c70bd214cc2ed88ad105e05ac2c0405d805200b44a6810c8077125c005d2450ec1000e01d800300120164001800b0a220174001403b800601b400482c100761d82036c003001624a4220805d816e1d8202cc76124120b04316878103c1002e00180090ec2002c160803b8f02189c0f0400b8016000c3b0887700c9002e00580030012031c3b081ff058208042d0400b8016000c00487610c4e00ec14291f7058100ee43b80030ec20194005c0030ec2002c3138009018e00ec0d185a080771d843138009018e00ec02c805d069e2afc6178afa80bb4b8c57640598cc20f2c0fb82811875002e0058002809f14bc757403b8012031c3b0807318e62cfc5a18b3b0dea038201ac07314662cfa018cedb0305005e313920925c62bca001c00300624f943e880310d3a01b40018017015e00ec15687091082) (ReplayFast.packedGroup 6 0x165c36893f111ba1fdc2d282e70e9a0214379816d060d005e001807d04be152c06b8073168a210c1ff8e9d2436114c02e40158012009c3b08489007e0054361832e802b04343b080030d7a005403986831d3a3984470957b082a017c4018553130a005c63f80ad02fe331202fc7610d7a00c45bd81b3191100563b086bd11ba23843fb8415002a031c72983f7235e481c710403f804e1d840048003094600fc1de8afd15ee28b435e805f0e861bd471c8e61100a2b6c1e9405f801202340cf403f84be009c3b08009094600fc0368a4d15ee070c039921b14fa2cfc2c28bf3131e03dc0468b750c5a48846a081e900bd02361e48f9b018e122423480e7284d01b6013876100121af4036807311c210546068bf301723222036c02709121d8435e88e1082a00540638469190204b4a1340158ec21af400a403f80d2009e001807d06f20024251803f021a4134013806d24365494abd808f1f5a2c4457b8b7511fe1c444b28713142a2a04302808c811f00242518379008b210c6aa804480db00fc013904d0012000c15f807d06f2128c0368a4d1f5a38645888af711fe00144d286f3037a2e4c90d8215082a4fc447086b7029a36a453e8a81011b443417c838101e901b6324803f004e0024826800300fa0de42518045821a210c4d288ff0e0a1c0c90d8e9d08a655ec0958a80804f000c03e84a3172a009c001807d2d5a0afc10a84150602238201fc00300fa002401f876d077a2bf457c8af7145a210c02282eb07bd011657b8dd5001d00fe12f800300fa0de400484a3007e01b4039921b2a4a55ec0468fad16ea23fc02287110e2614f454082f901ea1ea445b8604811b0024001957b2a4a486c251807306f23a74043d1cf108631942298d550e0a09c42c28a8113c20be4130406d800601f401f80af07920afc004806d000a26945c9845100e65d2459f800f097a02944b9817880db00fc00480af04be000c2518005108626946ea88ff08a201cc00782712e921d7c59c858f009d00fe05783790012000c2518b9500e604f45a2800f004f1c7c5bd400f88fa11a4ba486330b1214cc0278548801300240138ccf1f26043401f8285069a090cae28389037201b43b0800f241218b4616825a801f009c01f8285069a000c004810d00da1d8456580af1f2644a4a7d82c10096090c1c495c503723edc66781250946192404383e50022127c20a8e5b06e2030c00790d0810f19243b081b9050a0d340019129199e04942d08f69010e1afc0c6842102d2088c1b880c30321021e2328ccf0fb6021c35d85f30421021e2328ccf0bf616141f3930d12e901b60868f9300060d34121838901ee01f419888ff0f5a1bcc6148308807f009c7db83cb007e1d842448f6d1a76482201fc0090006009c03e833105ae23fc9368308804f002409280030946009c1d0803f11f61d840368a4d172a2ca458893cd03862b041a695c500e6181456585af00e20e244e789e70372127c23b82930f5a025c73a907d0a5601fe2a18884802316542418e5301ce246ca138e2103d6044c3108c6903a63c6c61c8623193e00440b286ef010901b600480270946049401f87610d7a01b403ac8e1084610d446e88050ff2070c2a5805782d2015a036c125007e01a60018a59008f239c3b0403f8742000c03e803f149a3eb45ca8b2916224f3447f89a5069a2b0414981bd08de18143d68a17129e070c4bd403f807e210c6aa8843134a23fc38287031d3a486c229854b0256208a01fc3a1000629645978b17069a090cae28ac10c0a11c42378a17100e1aa42c18584804f00240138047007e042a023c4890796031c9368e870a063b5c12b8e211e2900fe01384890ec20f2c01f80730f3500c60398b44804f0024086800300fa00248268379024a128c0138a4d1f5a2e540768b1111fe26945ba87130e222a047a7824120fa486c4b287ad0a86285430280f4804f000c03e802724da002409284a31d3a011c90d8030808f000c180859d0cf100c68e7884318ca35542298705148a2c3441180711e9e09044f3860104c1009e001807d00125ab442189a51aaa11447b695c8801304940018009005a009c3b08031199e3edc8948285069a2b2c31386b91fde22ec0b4804702a2080a018c0270ec200240168003006229345ca8b2900cb070c1a686052436167c01ac6c31fde04ba018c03107ca009c3b080090d7a00d42a58a7d1cc21a0c4708e7702d2200c02bc0710baa27c44c58627011a070431f8ee707ae15da01ac0270ec200240324031804e1d840048125000600d40188b3f0d262e52018c6491c2e1d8401680030d7a152c018807314fa1a0cb178e77163e011c0b48803159601c42c289f10d52040c2bb90c30c6a032a013c00904be000c251807d004e333c1988fb72252007414289a5069a11c423788ff0e061aa40df8e5b0e8e3fbc12e87830f11009e25181250012009c00182bf00fa00b41ea825f00ae29347d68b95165226941a6846f08a2181490d805d0b2e0914037405d8b0a28941bd888480af128c0928009000601f42a58e9d00ae1c7c68586cd00ba2c94401872124364c8c41140578a96097c09284a300ae017474e921b10862694632845304e2065c59140579d3a152c057812509461eec02b8677011e1b344708721086601742028823151a0ba43aa801b0bde0e9a02ec6cd11c2)))) (q (q (ReplayFast.packedGroup 6 0x2c7459a873d04860d34ae2864f01ee06e424f8d8f21d61eb43c1851b080a01443358553131e19cc3ab836501be2c0a035c64907ca1d142518015934a210c47f81bd2436101460a806b069a11bc618897b14c60052034c0012436002436f81a70ec2007c057825f0106299459a834d0c9e021c00b8b0317b6101402885af00d22812043c7610006306cabb802f1759020e12f921b0c920f943a284a31086269447f8405182a01ac03dc34d18620052035ca3500a2013a00fc1a724da0024057801d06f20f9400087450946486c00f806b14fa070c04480759086269482d88ff0e1e2a0412382f90f5222dc3c18c310aa625f4010802715d101ae0048001034e007c90d926d015e007400186df00d6299458e8b0301d6101460a90ab0aa6251c67f86b7035e15bc03695771dee2eb2036c6df0d5e05b411b814d067e04da035d26d06f219241f287450946210c4d288ff009e55ec028d21b080a30542c2404f837a2724500844908e5007e90d926d08fa02bcba48cf308d2138411d8beb080a3054abd859f023e00d400f848b00f500c612195c50526158499b40219086269447f870f08e636bc12080f520fa150c3d6401590864c8c02e40018012128c0018001162e00c405783e5002a2bf40108b7b009a2cbc00e8bb3097640ec5d3804f01662164947404f80062dec0048b2f003a2ecc81d847d094653fc68193190d6e00fc023c82d067e006a01fc3e505d23d9c5408dde8043000c00a8afd0002043401883e5162e29640048745094603ac47390ab0ec21b7c5d984bb174e00fc5b58021165e0d34121921907fe4cdc50b86a901f2252c4b5402188fa008201fc0eb2156305489c80a1139626344c789470b0a2f4c04f402198ea3adc15980510a3614bc7b382b1023620e478381430f4e087c20a9174802b000c000810d00620f940578b1714b2002425181f7002a2deca7f88e70ec22ecc25d83b3174e2cbc1e6843b0872464424584d4802b04940018001021a2c5c0188a5900121924339926d165e0d341218ac12b8a193c99b80f70372239c3b086df176619ac1ff8a170a36175c35487ab1306161445a90d10daa1902000c0030012128c000802d074a0ef457e80af078e2dac0398b45003a49b45d98b7b207625441728017174d000612f800314b200243a284a300e62d1400a8afd01d6239c60a87611766000400f8b7b29fe340c81d953f18aa1adc010803f0a4a020a01fc50712c6277409a8997139500862708527218e195c37980f706060944ba940018006296447387611766305457e8b2f069a0ffc3dc803f000202840238a9280032f6c3dc83ff069a30540758021192a215c2e88001116a18ac31487af049230141144001982a03ac67f864311761b5400084e6808f215c01c8e5b116a1e0c53380268043175c348899312c20d94981401f879211f413f84690b120354299819509f900763f38020802b000c52c8015008e2eca00ac00300e62d140578a590012239c00a8b2f069a005c5d38c2f29fe000c00480af00e62d1452c88e7002e2e9c3c095db002a2cbc1ff8c150dbe0d7400f401787aa07dc27988192322217421d80ee802b04940018073168a02bc12f80090e8a49b41e38b7b29fe2dac81d94d30296195c10480f710b232bcba940098006002400a8ccf1f6e09d489483bd002e0a141a6801d1f26090c99b80fd01f201ac0278fa880d7319481387b712d5007600a8017050a002413a8fb70946097c027801c80af10f472f804b02dd009e2d7859f133e01b200ec00322520ef47db807d066210dc00e8c6508e211bc81381bf0dfe1a443a5896107ea01540138260802f005400482751f6e013c00b83790006005489480af1f6e128c03e82bf06620b5c8268c65204e375417286f30612085416093f10096161c03584070bb1005e00a800904ea3edc00b804f9f321d8200bc25f002a0024057800322523edc251807d066210dc00e8c651baa114413183092e92003c027858f04150056004800309460054b24801700ae29345ca8b2916224f3457b834d00e62b04ae28605071203f407c849f1b1e396c3c187870b3e200c46e85a310fd015e2518009002a005c04387610d7a01d402b408780ae5924001807d209a01144218c65134a152c1a687050e0611bc30286a92436114c2c24057ac92000c52c8b2f162e2bf41a68ac100ae011c03e405784860e2407c80fd2b8a285c237896b0ca20a6c3db90f50b35005e00480152c92000c12f80170ec2015c5268b9516522bdc0e1834d1596181490d85af0b3e16144cf806900db08a40b8878680d3092472d838901fa238a02bc0150a9601a400b87610d7a070c46e88e1100a1fe421a842300ad01a60348016804f0e0c0994017800601f412f8009002a592425180170a96009c7d68b9516522bdc5ba8e5b069a04049919219071239143d1864c804f5924039854b1d3a01b4001854b165e2bf42ce8b7b204e0d340808e951aee45540a08388802f000c03e825f00120054b2484a30c92005c5268fad172a2ca447f89a5069a06f423786052436017440181c306e9005e001807d04be0054251801707ca152c74e802700db486c02fc843134a021c229846f00b9009e0018009002a3a742a580af165e0ffc813834d08f23a545d386a9007e161436888dd0b4a0994013403f8866237c1678ab4804f) (ReplayFast.packedGroup 6 0xef400191290b4234ac12f80090e8a128c1988fa911fe24045eb9367037a0b84018920918be001432889b313e600fc04e8602806324040de86f304be1d14251801f04c600c43288099131a26cc4d389cb007e373497e4031999e315c98685d105aa1514b3a802d8b5217ea00fc66f0126198a003c003000244a466780090946001c0868f93003e0f94016892d007a020c10b828500624822016c01f07ca000c0009129000e04340578f93199e002425183311f5223fc48086f3037a00b4904870918be0a4c1728043050900b6339926d050a090c73c9336803f000c0009129000e3e4c66780090b420b5c1a7869b050a5714a7d8467058223c440a9208800f000c0009129199e002400f802d0ec224b401e8083042e0a140038049241100b6057801f000600048948ccf00120cc47d4802d2412017414289a511fe0d340de846f0e221c24348801712ca396c3c382c10c6230ba02ec001005a48247d480af003e000c8948009078e098c76c814b25ea10dc62f804380360b02016c0011f52000c19880af003e04948948ccf00121924053802d050a269447f834d037a11bc72d8043159636a40aa819101b2039435082cd06e1010e3a2801712f6009e2e883d0803f000c0009129199e00242d0834f003e48240138fa90ec2010c14280070093098c565890a80871f9c02c402780021684057801f2412000c8948009004e0b844d2402784be0de41e3800504c5007e00481f7000600048948673014e0a147ce8fa9125a066c003c3d5008500160a59367058d0006003802d001204341de801f004e0004002803d16062e043168ba5078e2dc46a080f717e500f63f380c6800b020c1254001800e00b4013801f077a04340008009000a00f4057804925ea2bca024c379078e4bd453e921b148a2d8442183e50e8a128c47f890120b61c3c540910d00de154c4ff8128807b001c016847d24da11a4ba4828f0a66162c27e86270d86401a013c007005a0024013803d009204340168009000601cc0cf8b4b078e1f9ca8740498012001c0168027021a1e5c5d2403d821a029c1de91b11605009e00f8007077a0eec0168009015e009c01e403facea09f4442403d821a01cc0cf83c70221009e0398348803f001c1de810d005a00240018761003e009c581841d015e005c1e39594804f001c016801f077a0434000837900120014013884300d22402013c47d24da2bec00e8af8803f1d840c28007000200b40048843003e01240138c650e261c440868379094601cc0cf83c712022ce401e8a80804f01cc59d401f805a002436f912b033d006e22883e509460de401f8a81158e1fdc00d401d80da217435a8bdf020d006e24596d50036161c0b996ca801b20e4aed8f671936011c155885c800f007c0d380010012486c00381c314fa0034654859f004e00743168965023e30bc45d805d08b60d6452a8b2c80bb32a403f401da436070c53e8ca90b3e128c3a283e500422c941a68e5b12ce30bc00e4027800e00240d3801f09461d1400083e5004220ec00e8a7d0386486c2c280011072069c004805d125a196a00ecb8114aa2de2006c4a30e8a02bc1f2802114fa070c90d8379003a2e04532862d0b0a154c2cf89c912f227a40068b1d00ba2594875811f0f0e30bc150802708ea01ec38386a9063a090417f407b94ca376c61680798d520c7414b40278c5a025438581592059003653e921b038602bc00e8a650b5e267c2cf85850c5a097c02e8965023e0a7c0068229004e0dcc58180c3078e394202ec8392aa2238c3858234804329f40e1921b000a210c4d292f51b5223fc0de8a450b0a154c2d7859f13921aa44c289e9133e4c8c563824705f200844b387a9045222dc3c1836f06e615dc0bb40078002007c0d383e509461d8402e807b163a2e045328007166a1cf41a68293020a127cae240078ec201ec532801f1702017458e80012436069c004847d106e305420280510aa601c42cf89dd011a43ac4b2811f0f0e0efc7f796b506e2141c46d8d8500f206ec003408d8ec220e4aa888e31ece06a464d801b05560ea203dc05d0002007c0d383e500121d142518843134a02341bc834d186201ec1498014811b0f943a284a319763054044d21b00a2013e42188ff037a2724027847305f259bc07a407ba43628c45868c15080a259403f405d8ec2000490d801f034e002412f805d1702299403d8b350c9e1014bdd878300fd01ee3b08009000202bc0d3801f00ba29945c0825f243611f4202807b12ca53e403fc5af0b3e267c08f8d630f0a0efc114837280f71d8441c95511ece005c02386b72acd017612f921b0946210c4d28069069a0ffc3278c31080a0172034c84311fe06f412f921b07ca1d142518cbb00a226d44e48a01009e09f42398711025253e414b401f8012069c0418069003e19241f280010e8a128c0e1921b14fa01ec0448b1d0e7a299459a82430b0a0d341c289c913c206e423b849f012e39d483e87ad00fe0982044ca7d2436070c4218da911fe1c3c044834d07fe30c45494089946a2c142c280879392008203dca7d2436070c041807b14ca2cd42cf834d0069020e241915c80f7097c53e921b03860f943a284a3108626946d488ff0e1e01ac51a8a810b0a03d4500812880d7486c03d406980121b7c0d38761003e0f9400087450946486c034806b14ca)) (q (ReplayFast.packedGroup 6 0xcb417688ff059e19442f28a90800b00149f2800108010016001807d000200a40078017000a29340d54005800601f40008029001e005c002825f0a9601cc0038010802f0004001841100b50016001807d000200a4007843f243632a4afd81ab1d3a1c14002932305522c82008c00100064f444b68b58801f00440008029000601f4abd8017001e09e47db842522520cc499382a91eca35cc11c932d0fb5003e12f800f07ca00043eb80292af60de401794ad2436210c4d28c65100611441c9823b0f521eb445b8605129e0aa40228b52802f000401480032af601f400b82791f6e1094894833104ea4c9c1549027086e4c3c11c8651039225745158054802f003c1f28001005255ec01794ad2436200c0038b5315ee2aec4e888b70071001e4d28c65037a486c74e805f0552001a008c379000601f40928011002e009429e801d000200a401394ad2436129c62f8c53100627445a940178006008c03e4011802e04940008029000601f40088ccf04f23edc89483311f26269447f81c908c2118c38186a90ca208e4920801a8023045401980010052000c01594ad005e200c4028011149a2d4c7d68b651eca17dc4e840118022240447f84510de64c4a019c02b000200a400194ad005e486c4018033149a2d4c7d68f6511fe17244e84033802223fc37990ec802300040018010805700045848a371621005e0928379000601f412f8017005614f40118025800200943668076805f00040018b95146e2d62013c003004e2dea015c00300fa014c00e8027005600040a5819305520b1a015cc6716c9009e000921b16ea29145a78e9d05524c9c002401d800616745b5804116f5005e000800300fa4f64228890106623eb4008ca371fb5003e000800306360004039948e8003000400787610022005c156862d004e00f41a5834d02c6003c52a8010802f1d84000808311e21b9410083d880230004007876100060c2c9f283e30d7a005c00882ad24661534156862727ca0f8c65f80372e163984401880500e227748638506802f4f9400180168023003c3b0800107c6020400093e500060074007876107c602bc0159211002100ae3fb8e60803b003c3b0800127ca019c1f1401787322372007c00300021a74185802b055a4bd4000800306161a74015809b0dca0ab40be800f005e0aec00b8ed907b1005e15682bb06161494421801707d60074021834b04861eb200ec6b5007d005e18582ad18ca1bcc00b801d054e217401f8033010a0d2c0fa81fd284900fe40b85870916133a017c00100060c2c34e802b01360ab4251802f07b200fc62f82e4807f0fa4156402f8a7a0004001830b0d3a00ac04d86e5055a210c0be800f0e8a32fc9f2803f07d600bc021834b182a240423890c500a2317c03c4043a7e200cc1559050805f1ad4017403f803a217401793f1010a05b4b848046805f205c15a402b80021a74001830b02fa003c013802f00564f941a5926d108d00be00180010616210c9f286df005e00c401f85b30ddd00fe01884391d4d00c636f85ce805f0e6401783d880574f9434e8cbf00561c34387932300a21aa2015cc650d39009e000813e803f163c0d7401d90320b9a007c00107c6000c34e830b108600740018001001e100c34e830b10860afc1f193e5003e1b34013837907222384480841508a2136426b8e4d0b95009e1f193e50d9a0afc1a58d210429007e0018001001e100c185869d07c632fc9f2926d003d003e000869d00060c2c42183e3001e00766aa82ac801f000405783e327ca1b3401382731a3a1b9400e834b1f32003a00ec00127ca0f8c366800311c210cc60a869d061632fc20285850039009e00083e327ca1b3434e8003061632fc2518125182a009c15d86011b1a23743828803100a2a343aa402780024f9465f800306161a741f18287003f0d2c028801d9d2a4c8c81386a8803700ac191858480131b0c3138da900c6014499187b90d51001e90d8e9d000b473c35491070b0900060008009000e00147c9801f003600f4041828504860d7a00dc01f000200147c980032252001c13a80af199e00241988fa911fe24040de8027050a007490492f518be006a013c3bd069a090c3db8a17085e4cda00ec0011f52000c894800704ea0ef4198890111fe06f400f83e5000a3e4c05780090e8a128c1bc801d20b62a048868ac705f209ac03782cf02aa01d200ecfa90662240422881bd003a009c00d401f800200147c98003000e09d400485a105ae0d3c018805924121f9c0268284800b000c0009129000e09d41de8009094600141f2801f241200fc3b0892d007a18b49108217050a0b7c45d849f02022834722403f8002001c13a801f241200140019129077a02bc667800906623ea421b88ff25ea317c0de801b050a04040c08e5b1c8a2834326401b9f520f9489484a306f2006c17282c0803f001412f8003000244a4003827500121d14251864901060cc47d488ff12021bcc0de801f050a060472d8285120209d447f81bd000644a4667842714260c3c166897b0452315c4ce89b7007d007e0418fa9120211441f284a306f20f24234839519e6170c07b823b15020ebc3d6801f1b5e150c13140058002001c13a80090b420d3c00287610062482402c862d0fce22ec142835f020218ea018c76100020024478900d05810016000800704ea) (q (ReplayFast.packedGroup 5 0x13dc3b887690b81003e00280010006002c3b08627001a320413b8727015e003c2d084932832015c7109207023a08ec3d487ad116e146c8f086690ce609d2007c001000600140059129000e1d84313800d190209dc3e78ccf00320d3c79c8d2502b62b2c8f0837104ea03942e38145040900360028003087a0f441b087a303c100260048004801700140038009885a002a003c001000a1d84001827916b228f40e1921b14fa167c0038b4f07e649146b283630069001e0028003000209e40398b37018e124c3b08c8104ee1c9c937942705720f3c5774005800e05f4002809b0dca002400393e500020f84001830b0d3a0ab44218cbf00a20aa49438c5f0d5100269f28001092e0f8400188df19f648a41cc86b70dbe007c007400780060004003855d00123ea45d98a6516be2cd4216834d08ba2384944860524362f548e18803001a167c2c28e5b133a1aa4114824301b63d92004c001000e157400287450006005c0088015147a2c847ed8009052654fc60a806a802b00440038017085a00042ae884300c2269447f88e108be118436a86d7146a167c2c2894f17aa26744ac87a71eca14e48ba400980021574590807300120052008c0070002157400b800314b20042003c005000600040038fa903ca2ecc5328b5f015e10b447080730d6e486c5ea8b4b0fee55dc401800d0d861b5c245859f099e163c0078b8112ca01fc08f90eb1485003e36f8031046e0c0c4e6822f1e0d00360ec851903161612003c005000600040038ccf023209e48948331134a23fc0de8461001a0fbc904903b058625941e0400d800644a44d286f308a21d14324800d04ea0454339839b21de19aa006c00104f2000c8948119134a11840de80eb001e006c0068325085246a41678376803706f404e806f10fe12942d48c26801f3f240aa88b7083500360de8ccf00e216144a78a110d52369c404930c800f000400c8379000e003400287452436210c4d288ff003610b467d8bd525ee316c2d5912700a227444ac800e803726940398001147a2d3c01094f90111003600287450006000452c8b5916f610b481d953f19f6237c36b89d1113e4bdc8bc82cf0ca20cb497d4007800a001c00d921b10862694006842d19f62f5462d85ab137e449c62b800f80723d94007400d8006000490d826906f21d1451e8b09001a3054028808708a9006e00380052436097c1bc87451086269447f86f3225600342168cfb17aa316c2d589bf224e00e4007c65d22e900364d28001243601cc51e8aef182a0144937804e800f000c0008b59085a2964002807312da449c9148cfb17aa2d1497b867508a2115436a8afd001a) (ReplayFast.packedGroup 4 0x80050ec2000c3e893e48007001c000855d000a1d840078009199e0a14313834d2386000c9048c2d070e0a743484003800a0004003855d015e002400191290ec2189c007800d00960a141a68c2f159622ec00884170b4216540058013071e1b041318cff0cde09d4110812280270024002800f00060004003855d015e44a4142834d0ec2189c6178acb1176004420b85a108521e147e48ccf0bf60efc2cf8ca5133a08a4ae28d7308a2015a008c785069a333c944845d06e203943c4820511c61062004c009001f0004003855d000a1d84001827916b228f40328b208017000400182770651001e000800727ca00ec0024007800a1d840018001015e001c0058ccf2252189c00687cf0096003c9048c2d02aa004420a841708521684249859502c2394c41c8e21011606a416e802d0a750046001800b2252001c0028761001e05549048c2d0c4e00340008019015e012c3e78ccf06f223ec00885a1092616540b088391c4206a429d8013116e5cd40844011800a1d84313800100320d3c79c815b045a2b2c1b8878504dd003e002800b0006001c3b08627001a0004057804b190209dc393800f082a105c2d08493283210348b894271c4205940e382ab0fd6076c333866d010a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307654 : (runProg 6 (evenMask 217) (s2307654,get4 s2307654 0) p2307654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h26 h42 h44 h50 h51 h52 h58 h59 h61 h64 h115 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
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
  have u90 := (R u26 Z1269 26)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2307654 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z3752,Z791,Z791⟩,(R (R Z1454 u61 61) u157 157),Z2028⟩,⟨⟨(R u70 Z278 70),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z3953,Z995,Z995⟩,Z1563,Z2269⟩,⟨⟨Z484,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z484,Z484⟩,⟨(R u71 Z1139 71),Z4030,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u42 Z1695 42),Z2389⟩,⟨⟨(R u6 Z638 6),Z3425,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1336,Z4131,Z1336,Z1336⟩,Z1881,(R u57 (R u51 Z2499 51) 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z846,Z3897,Z846,Z846⟩,(R u26 Z1487 26),Z2061⟩,⟨⟨(R u71 Z308 71),Z2901,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1029 u5 5),Z3973,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1586,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z522,Z3294,Z522,Z522⟩,⟨Z1174,Z4064,Z1174,Z1174⟩,Z1751,Z2411⟩,⟨⟨(R u70 Z676 70),Z3498,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u26 Z1377 26),(R Z4150 u50 50),(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u6 Z1918 6),(R u51 Z2607 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2810,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z905 51),Z3915,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1517,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩,⟨⟨Z368,(R u122 (R u121 Z2977 121) 122),Z368,Z368⟩,⟨(R u6 Z1063 6),Z3991,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1621,(R u42 Z2334 42)⟩,⟨⟨Z567,Z3313,Z567,Z567⟩,⟨Z1204,(R Z4083 u50 50),Z1204,Z1204⟩,Z1803,Z2433⟩,⟨⟨(R u71 Z717 71),Z3598,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1393,Z1952,Z2692⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2836,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3935,Z952,Z952⟩,Z1543,Z2214⟩,⟨⟨(R u42 Z425 42),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1100 70),Z4011,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1640,Z2363⟩,⟨⟨(R Z602 u5 5),Z3353,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u26 Z1274 26),Z4103,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1842,Z2469⟩,⟨⟨Z755,Z3644,Z755,Z755⟩,(R Z1425 u90 90),(R u71 Z1997 71),(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z2778 u50 50),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z800 1),Z3757,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1468,Z2038⟩,⟨⟨(R u7 Z286 7),Z2886,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z3959,Z1000,Z1000⟩,Z1567,(R Z2275 u106 106)⟩,⟨⟨Z496,Z3245,Z496,Z496⟩,⟨(R u71 Z1148 71),Z4035,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1720,Z2394⟩,⟨⟨(R u6 Z647 6),Z3445,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4136,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1889,(R u57 Z2506 57)⟩⟩,⟨⟨⟨Z35,Z2796,Z35,Z35⟩,⟨(R Z868 u50 50),Z3901,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u26 Z1492 26),(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u71 Z312 71),Z2906,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3977,Z1037,Z1037⟩,Z1595,Z2317⟩,⟨⟨Z532,Z3298,Z532,Z532⟩,⟨Z1184,Z4069,Z1184,Z1184⟩,(R u51 Z1763 51),Z2415⟩,⟨⟨Z686,Z3517,Z686,Z686⟩,⟨Z1381,Z4159,Z1381,Z1381⟩,(R u6 Z1924 6),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2814,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z913 51),Z3921,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1529 u90 90),Z2170⟩,⟨⟨(R u1 Z377 1),(R u122 Z3090 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z3997,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1626,Z2339⟩,⟨⟨Z576,Z3318,Z576,Z576⟩,⟨Z1213,Z4088,Z1213,Z1213⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2439⟩,⟨⟨(R u71 Z726 71),Z3608,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,(R u7 Z1967 7),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2847,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z972 u148 148),Z3939,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1547,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u42 Z434 42),(R u122 Z3195 122),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1110,Z4015,Z1110,Z1110⟩,(R u1 Z1650 1),(R Z2376 u106 106)⟩,⟨⟨Z612,Z3375,Z612,Z612⟩,⟨(R u26 Z1283 26),Z4108,(R u26 Z1283 26),(R u26 Z1283 26)⟩,Z1849,Z2473⟩,⟨⟨Z763,Z3661,Z763,Z763⟩,Z1430,(R u71 Z2003 71),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z808 1),Z3817,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1479 u89 89) u125 125),Z2043⟩,⟨⟨(R u7 Z294 7),Z2890,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1004,Z3963,Z1004,Z1004⟩,Z1572,Z2283⟩,⟨⟨Z506,(R (R Z3258 u123 123) u125 125),Z506,Z506⟩,⟨(R u71 Z1155 71),Z4040,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1741 u106 106),Z2399⟩,⟨⟨(R u6 Z653 6),Z3471,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1365,(R Z4140 u50 50),Z1365,Z1365⟩,(R Z1900 u69 69),(R u122 Z2582 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2802,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3905,Z884,Z884⟩,Z1497,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2910,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3981,Z1045,Z1045⟩,(R (R Z1612 u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3305,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1190,Z4074,Z1190,Z1190⟩,Z1777,Z2420⟩,⟨⟨(R u7 Z695 7),Z3524,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1385,Z4163,Z1385,Z1385⟩,(R u70 Z1940 70),Z2684⟩⟩,⟨⟨⟨Z162,(R u51 Z2819 51),Z162,Z162⟩,⟨Z926,(R Z3925 u50 50),Z926,Z926⟩,Z1534,Z2188⟩,⟨⟨(R u1 Z386 1),(R u122 Z3094 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),(R Z4001 u50 50),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1631,Z2343⟩,⟨⟨Z580,Z3322,Z580,Z580⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4093,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1830,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z732 71),Z3612,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R u7 Z1976 7),Z2703⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2856,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z977 u52 52) u148 148),Z3943,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1553,Z2255⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z3200,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,⟨(R u7 Z1120 7),Z4020,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1658 1),(R Z2381 u106 106)⟩,⟨⟨Z619,Z3382,Z619,Z619⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),Z4112,(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R u26 Z1292 26) u58 58) u154 154)⟩,Z1860,Z2478⟩,⟨⟨Z777,Z3670,Z777,Z777⟩,Z1440,Z2012,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1483,Z2051⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2895,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3969,Z1022,Z1022⟩,Z1578,(R Z2298 u173 173)⟩,⟨⟨Z513,(R Z3262 u123 123),Z513,Z513⟩,⟨Z1167,Z4045,Z1167,Z1167⟩,(R Z1745 u106 106),Z2407⟩,⟨⟨(R u70 Z668 70),Z3488,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1373 u123 123),Z4145,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1909 6),Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2806,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z897 u90 90),Z3911,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1509,(R u42 Z2124 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z3987,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1617,(R u42 Z2330 42)⟩,⟨⟨Z560,Z3309,Z560,Z560⟩,⟨Z1196,Z4078,Z1196,Z1196⟩,(R Z1797 u115 115),Z2425⟩,⟨⟨(R u7 Z703 7),Z3548,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u26 Z1389 26),Z4167,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u70 Z1947 70),Z2688⟩⟩,⟨⟨⟨Z188,(R u51 Z2824 51),Z188,Z188⟩,⟨(R Z948 u115 115),Z3931,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1538,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),Z3158,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4007,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1636,Z2353⟩,⟨⟨Z593,Z3327,Z593,Z593⟩,⟨(R u57 Z1232 57),Z4098,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1834,Z2463⟩,⟨⟨Z746,Z3635,Z746,Z746⟩,Z1420,(R u71 Z1988 71),Z2712⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2862,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3949,Z986,Z986⟩,Z1559,Z2259⟩,⟨⟨Z477,(R Z3208 u125 125),Z477,Z477⟩,⟨(R u7 Z1127 7),(R Z4025 u50 50),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1673 65),Z2385⟩,⟨⟨(R Z628 u69 69),Z3388,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z4127,Z1322,Z1322⟩,(R Z1876 u5 5),Z2484⟩,⟨⟨Z786,Z3696,Z786,Z786⟩,(R (R Z1450 u61 61) u157 157),Z2019,Z2755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2767,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z792,Z3754,Z792,Z792⟩,Z1456,Z2033⟩,⟨⟨(R u70 Z279 70),(R (R Z2883 u64 64) u184 184),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z3954,Z996,Z996⟩,Z1564,(R Z2270 u106 106)⟩,⟨⟨Z490,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z490,Z490⟩,⟨(R u71 Z1142 71),Z4031,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u42 Z1698 42),Z2390⟩,⟨⟨(R u6 Z641 6),Z3427,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1339,Z4132,Z1339,Z1339⟩,Z1883,(R u57 (R u51 Z2502 51) 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2792,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z847 26),Z3898,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u26 Z1488 26),Z2062⟩,⟨⟨(R u71 Z309 71),Z2902,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3974,Z1032,Z1032⟩,Z1587,Z2304⟩,⟨⟨Z526,Z3295,Z526,Z526⟩,⟨Z1176,Z4065,Z1176,Z1176⟩,(R u51 Z1752 51),Z2412⟩,⟨⟨(R u70 Z677 70),Z3500,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u26 Z1378 26),(R Z4151 u50 50),(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u6 Z1920 6),(R u51 Z2610 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u51 Z2811 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z907 51),Z3916,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1522,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z370 1),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z3992,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1622,(R u42 Z2335 42)⟩,⟨⟨Z570,Z3315,Z570,Z570⟩,⟨Z1207,Z4085,Z1207,Z1207⟩,Z1806,Z2434⟩,⟨⟨(R u71 Z720 71),Z3599,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1394,Z1958,Z2693⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2840,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z3936,Z954,Z954⟩,Z1544,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u42 Z428 42),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1102 70),Z4012,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1644 1),Z2365⟩,⟨⟨(R Z604 u5 5),Z3359,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u26 Z1275 26),Z4104,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1846,Z2470⟩,⟨⟨Z758,Z3645,Z758,Z758⟩,(R Z1427 u90 90),(R u71 Z1999 71),(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2779 u50 50),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z802 1),Z3810,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1476 u89 89) u125 125),Z2039⟩,⟨⟨(R u7 Z287 7),Z2887,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z3960,Z1001,Z1001⟩,Z1569,Z2276⟩,⟨⟨Z500,Z3246,Z500,Z500⟩,⟨(R u71 Z1150 71),Z4036,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1722,Z2395⟩,⟨⟨(R u6 Z648 6),Z3446,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4137,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1890,(R u122 Z2578 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2797,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3902,Z872,Z872⟩,(R u26 Z1493 26),(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u71 Z313 71),Z2907,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3978,Z1039,Z1039⟩,Z1601,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z533,Z3299,Z533,Z533⟩,⟨Z1186,(R Z4070 u50 50),Z1186,Z1186⟩,Z1768,Z2416⟩,⟨⟨(R u7 Z688 7),Z3519,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1382,Z4160,Z1382,Z1382⟩,(R u6 Z1925 6),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2815,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z916 51),Z3922,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1530 u90 90),Z2181⟩,⟨⟨(R u1 Z379 1),(R u122 Z3091 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z3998,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1627,(R u42 Z2340 42)⟩,⟨⟨Z577,Z3319,Z577,Z577⟩,⟨Z1214,Z4089,Z1214,Z1214⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2444⟩,⟨⟨(R u71 Z727 71),Z3609,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1407,(R u7 Z1968 7),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2853 u115 115),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z3940,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1549,(R Z2221 u123 123)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R u122 Z3196 122),(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u7 Z1113 7),Z4017,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1653 1),(R Z2377 u106 106)⟩,⟨⟨Z613,Z3376,Z613,Z613⟩,⟨(R u26 Z1286 26),Z4109,(R u26 Z1286 26),(R u26 Z1286 26)⟩,Z1850,Z2474⟩,⟨⟨Z771,Z3663,Z771,Z771⟩,Z1431,(R u71 Z2004 71),Z2742⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),Z3823,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1480 u89 89) u125 125),Z2045⟩,⟨⟨(R u7 Z295 7),Z2891,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1011,Z3964,Z1011,Z1011⟩,Z1573,Z2285⟩,⟨⟨Z507,(R (R Z3259 u123 123) u125 125),Z507,Z507⟩,⟨(R u71 Z1156 71),(R Z4041 u50 50),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1742,Z2401⟩,⟨⟨(R u70 Z661 70),Z3472,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4142,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1901 u69 69),Z2583⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2803,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z892 u90 90),Z3906,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u26 Z1499 26),(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2911,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3982,Z1048,Z1048⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3306,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1191,Z4075,Z1191,Z1191⟩,Z1783,Z2421⟩,⟨⟨(R u7 Z697 7),Z3545,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u26 Z1386 26),Z4164,(R u26 Z1386 26),(R u26 Z1386 26)⟩,(R u70 Z1941 70),Z2685⟩⟩,⟨⟨⟨Z163,Z2820,Z163,Z163⟩,⟨Z929,(R Z3926 u50 50),Z929,Z929⟩,Z1535,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R Z391 u137 137),Z3095,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1086 70),(R Z4002 u50 50),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1632,Z2345⟩,⟨⟨Z586,Z3323,Z586,Z586⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4094,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1831,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z735,Z3613,Z735,Z735⟩,Z1411,(R u7 Z1977 7),Z2704⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2857 u115 115),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z3944,Z978,Z978⟩,Z1555,Z2256⟩,⟨⟨(R (R Z472 u90 90) u106 106),(R u122 Z3201 122),(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1122 7),Z4022,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1659 1),Z2382⟩,⟨⟨Z622,Z3384,Z622,Z622⟩,⟨(R (R (R u26 Z1293 26) u58 58) u154 154),Z4123,(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R u26 Z1293 26) u58 58) u154 154)⟩,Z1869,Z2479⟩,⟨⟨Z778,Z3689,Z778,Z778⟩,Z1442,Z2013,(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1484,Z2054⟩,⟨⟨(R u71 Z301 71),Z2896,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3970,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1579,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z516,(R (R Z3263 u123 123) u125 125),Z516,Z516⟩,⟨Z1168,Z4046,Z1168,Z1168⟩,Z1746,Z2408⟩,⟨⟨(R u70 Z670 70),Z3489,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4146,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1912 6),(R u122 Z2587 122)⟩⟩,⟨⟨⟨Z88,(R u51 Z2807 51),Z88,Z88⟩,⟨Z898,Z3912,Z898,Z898⟩,Z1510,(R u42 Z2126 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z3988,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1618,Z2331⟩,⟨⟨Z561,Z3310,Z561,Z561⟩,⟨Z1198,Z4080,Z1198,Z1198⟩,(R Z1798 u115 115),Z2427⟩,⟨⟨(R u7 Z704 7),Z3550,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1390 26),(R u70 Z1949 70),Z2689⟩⟩,⟨⟨⟨Z189,Z2830,Z189,Z189⟩,⟨(R Z949 u115 115),Z3932,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1539,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3178,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4008,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1637,Z2357⟩,⟨⟨Z596,Z3328,Z596,Z596⟩,⟨(R u57 Z1234 57),Z4099,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1837,Z2465⟩,⟨⟨Z749,Z3637,Z749,Z749⟩,Z1421,(R u71 Z1991 71),Z2713⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2863,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z3950,Z988,Z988⟩,Z1560,Z2266⟩,⟨⟨Z478,Z3211,Z478,Z478⟩,⟨(R u7 Z1129 7),Z4027,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨(R Z632 u69 69),Z3390,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1327,Z4128,Z1327,Z1327⟩,(R Z1877 u5 5),Z2485⟩,⟨⟨Z787,Z3746,Z787,Z787⟩,(R (R Z1451 u61 61) u157 157),Z2022,Z2756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2768,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z795 1),Z3755,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1457,Z2034⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3955,Z998,Z998⟩,Z1565,(R Z2272 u106 106)⟩,⟨⟨Z493,(R (R (R Z3236 u59 59) u64 64) u191 191),Z493,Z493⟩,⟨(R u71 Z1144 71),Z4033,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u42 Z1704 42),Z2392⟩,⟨⟨(R u6 Z642 6),Z3441,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1344 u59 59) u155 155),(R Z4133 u50 50),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1884,(R u57 (R u51 Z2503 51) 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2793,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z850 26),Z3899,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1490,(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u71 Z310 71),Z2903,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3975,Z1034,Z1034⟩,Z1589,Z2306⟩,⟨⟨Z527,Z3296,Z527,Z527⟩,⟨Z1178,Z4067,Z1178,Z1178⟩,(R u51 Z1754 51),Z2413⟩,⟨⟨(R u70 Z679 70),Z3501,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u26 Z1379 26),(R Z4152 u50 50),(R u26 Z1379 26),(R u26 Z1379 26)⟩,(R u6 Z1921 6),(R u51 Z2613 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u51 Z2812 51),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z3919,Z909,Z909⟩,Z1523,(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨(R u1 Z373 1),Z3052,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3995,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1624,(R u42 Z2336 42)⟩,⟨⟨Z574,Z3316,Z574,Z574⟩,⟨Z1210,Z4086,Z1210,Z1210⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2435⟩,⟨⟨(R u71 Z721 71),Z3602,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,(R u7 Z1962 7),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2841,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z957,Z3937,Z957,Z957⟩,Z1545,(R Z2218 u105 105)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1103 70),Z4013,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1647 1),Z2369⟩,⟨⟨Z609,Z3372,Z609,Z609⟩,⟨(R u26 Z1277 26),Z4105,(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1847,Z2471⟩,⟨⟨Z760,Z3649,Z760,Z760⟩,Z1428,(R u71 Z2000 71),(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z3811,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1477 u89 89) u125 125),Z2040⟩,⟨⟨(R u7 Z292 7),Z2888,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z3961,Z1002,Z1002⟩,Z1570,Z2278⟩,⟨⟨Z503,Z3247,Z503,Z503⟩,⟨(R u71 Z1152 71),Z4038,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1725,Z2396⟩,⟨⟨(R u6 Z650 6),Z3469,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4138,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1892,Z2579⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2800,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3903,Z875,Z875⟩,(R u26 Z1494 26),(R u57 Z2076 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2908,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3979,Z1041,Z1041⟩,(R (R Z1609 u64 64) u160 160),(R Z2324 u105 105)⟩,⟨⟨Z538,Z3300,Z538,Z538⟩,⟨Z1187,Z4072,Z1187,Z1187⟩,Z1773,Z2418⟩,⟨⟨(R u7 Z691 7),Z3521,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1383,Z4161,Z1383,Z1383⟩,(R u70 Z1935 70),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z141,(R u51 Z2817 51),Z141,Z141⟩,⟨Z919,Z3923,Z919,Z919⟩,(R Z1532 u90 90),Z2183⟩,⟨⟨(R u1 Z382 1),(R u122 Z3092 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z3999,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1628,(R u42 Z2341 42)⟩,⟨⟨Z578,Z3320,Z578,Z578⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4090,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,Z1827,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z729 71),Z3610,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,(R u7 Z1973 7),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2854 u115 115),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z3941,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1550,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R u122 Z3197 122),(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u7 Z1116 7),Z4018,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1655 1),(R Z2378 u106 106)⟩,⟨⟨Z616,Z3378,Z616,Z616⟩,⟨(R (R u26 Z1290 26) u154 154),Z4110,(R (R u26 Z1290 26) u154 154),(R (R u26 Z1290 26) u154 154)⟩,Z1851,Z2476⟩,⟨⟨Z772,Z3665,Z772,Z772⟩,Z1433,Z2005,(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z814 u145 145),Z3825,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1481,Z2048⟩,⟨⟨(R u7 Z296 7),Z2892,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1017,(R Z3965 u50 50),Z1017,Z1017⟩,Z1575,Z2289⟩,⟨⟨Z510,(R (R Z3260 u123 123) u125 125),Z510,Z510⟩,⟨Z1158,Z4043,Z1158,Z1158⟩,(R Z1743 u106 106),Z2404⟩,⟨⟨(R u70 Z664 70),Z3473,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4143,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z1902 u69 69),(R u122 Z2584 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2804,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z895 u90 90),Z3909,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u26 Z1500 26),(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3985,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1615,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3307,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1193,Z4076,Z1193,Z1193⟩,(R Z1795 u115 115),Z2422⟩,⟨⟨(R u7 Z700 7),Z3546,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u26 Z1387 26),Z4165,(R u26 Z1387 26),(R u26 Z1387 26)⟩,(R u70 Z1944 70),Z2686⟩⟩,⟨⟨⟨Z164,Z2821,Z164,Z164⟩,⟨Z935,Z3929,Z935,Z935⟩,Z1536,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z396 65),Z3096,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4005,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1634,(R u42 Z2346 42)⟩,⟨⟨Z590,Z3324,Z590,Z590⟩,⟨(R u57 Z1229 57),(R Z4095 u50 50),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1832,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z739,Z3632,Z739,Z739⟩,Z1418,(R u7 Z1978 7),Z2706⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2858 u115 115),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3945,Z981,Z981⟩,Z1557,Z2257⟩,⟨⟨(R (R Z473 u90 90) u106 106),(R u122 Z3202 122),(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1124 7),Z4023,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1661 u161 161),Z2383⟩,⟨⟨Z625,Z3385,Z625,Z625⟩,⟨(R (R (R u26 Z1294 26) u58 58) u154 154),Z4124,(R (R (R u26 Z1294 26) u58 58) u154 154),(R (R (R u26 Z1294 26) u58 58) u154 154)⟩,(R Z1874 u5 5),Z2482⟩,⟨⟨Z781,Z3690,Z781,Z781⟩,Z1445,Z2016,(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2788,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3895,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1485,Z2059⟩,⟨⟨(R u71 Z302 71),Z2898,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3971,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1581,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z519,Z3292,Z519,Z519⟩,⟨Z1170,Z4047,Z1170,Z1170⟩,Z1748,Z2409⟩,⟨⟨(R u70 Z673 70),Z3491,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,(R Z4148 u50 50),Z1375,Z1375⟩,(R u6 Z1914 6),(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2808,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3913,Z900,Z900⟩,Z1511,(R u42 Z2135 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 (R u121 Z2973 121) 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3989,Z1057,Z1057⟩,Z1619,Z2332⟩,⟨⟨Z562,Z3311,Z562,Z562⟩,⟨Z1200,Z4081,Z1200,Z1200⟩,Z1799,Z2430⟩,⟨⟨(R u7 Z706 7),Z3583,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1391 26),(R u70 Z1950 70),Z2690⟩⟩,⟨⟨⟨Z190,Z2834,Z190,Z190⟩,⟨(R Z950 u115 115),Z3933,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1540,Z2201⟩,⟨⟨Z421,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z421,Z421⟩,⟨(R u70 Z1097 70),Z4009,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1638,Z2358⟩,⟨⟨Z599,Z3351,Z599,Z599⟩,⟨(R u57 Z1235 57),Z4100,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1839,Z2467⟩,⟨⟨Z751,Z3641,Z751,Z751⟩,(R Z1422 u90 90),(R u71 Z1993 71),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2869,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z3951,Z992,Z992⟩,Z1561,Z2267⟩,⟨⟨Z480,Z3231,Z480,Z480⟩,⟨(R u7 Z1130 7),Z4028,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1687 u105 105) u113 113),Z2387⟩,⟨⟨Z633,Z3422,Z633,Z633⟩,⟨Z1333,Z4129,Z1333,Z1333⟩,Z1879,Z2486⟩,⟨⟨Z789,Z3749,Z789,Z789⟩,(R (R Z1452 u61 61) u157 157),Z2023,Z2757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2776 u50 50),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z798 1),Z3756,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,Z2035⟩,⟨⟨(R u7 Z285 7),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z3956,Z999,Z999⟩,Z1566,(R Z2273 u106 106)⟩,⟨⟨Z495,(R (R (R Z3237 u59 59) u61 61) u191 191),Z495,Z495⟩,⟨(R u71 Z1146 71),Z4034,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1716 u50 50),Z2393⟩,⟨⟨(R u6 Z644 6),Z3443,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4135,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1886,(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2794,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u26 Z856 26),Z3900,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1491,(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u71 Z311 71),Z2904,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3976,Z1035,Z1035⟩,Z1590,Z2311⟩,⟨⟨Z528,Z3297,Z528,Z528⟩,⟨Z1181,Z4068,Z1181,Z1181⟩,(R u51 Z1760 51),Z2414⟩,⟨⟨Z682,Z3505,Z682,Z682⟩,⟨Z1380,Z4158,Z1380,Z1380⟩,(R u6 Z1923 6),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u51 Z2813 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z911 51),Z3920,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1528 u90 90),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z376 1),(R u122 Z3089 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z3996,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1625,Z2337⟩,⟨⟨Z575,Z3317,Z575,Z575⟩,⟨Z1212,Z4087,Z1212,Z1212⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2437⟩,⟨⟨(R u71 Z723 71),Z3606,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1400,(R u7 Z1965 7),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2846,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z963,Z3938,Z963,Z963⟩,Z1546,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u26 Z433 26),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1105,Z4014,Z1105,Z1105⟩,(R u1 Z1649 1),Z2371⟩,⟨⟨Z610,Z3373,Z610,Z610⟩,⟨(R u26 Z1281 26),(R Z4106 u50 50),(R u26 Z1281 26),(R u26 Z1281 26)⟩,Z1848,Z2472⟩,⟨⟨Z761,Z3651,Z761,Z761⟩,Z1429,(R u71 Z2002 71),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2781,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z3816,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),Z2042⟩,⟨⟨(R u7 Z293 7),Z2889,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1003,Z3962,Z1003,Z1003⟩,Z1571,Z2280⟩,⟨⟨Z504,Z3257,Z504,Z504⟩,⟨(R u71 Z1153 71),Z4039,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1731,Z2398⟩,⟨⟨(R u6 Z651 6),Z3470,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1353,Z4139,Z1353,Z1353⟩,Z1895,(R u122 Z2581 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2801,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3904,Z878,Z878⟩,Z1496,(R u57 Z2078 57)⟩,⟨⟨Z315,Z2909,Z315,Z315⟩,⟨Z1043,Z3980,Z1043,Z1043⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3304,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1189,Z4073,Z1189,Z1189⟩,Z1774,Z2419⟩,⟨⟨(R u7 Z694 7),Z3522,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1384,Z4162,Z1384,Z1384⟩,(R u70 Z1938 70),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩⟩,⟨⟨⟨Z161,(R u51 Z2818 51),Z161,Z161⟩,⟨Z925,Z3924,Z925,Z925⟩,(R Z1533 u90 90),Z2185⟩,⟨⟨(R u1 Z383 1),(R u122 Z3093 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4000,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1629,(R u42 Z2342 42)⟩,⟨⟨Z579,Z3321,Z579,Z579⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4092,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1828,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z730 71),Z3611,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u7 Z1974 7),Z2700⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2855 u115 115),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z3942,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1552,Z2254⟩,⟨⟨Z448,Z3198,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4019,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1656 1),(R Z2380 u106 106)⟩,⟨⟨Z618,Z3380,Z618,Z618⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),Z4111,(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R u26 Z1291 26) u58 58) u154 154)⟩,Z1852,Z2477⟩,⟨⟨Z775,Z3666,Z775,Z775⟩,Z1434,Z2011,(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2785,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z3854,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1482 26),Z2049⟩,⟨⟨(R u7 Z297 7),Z2893,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,(R Z3966 u50 50),Z1019,Z1019⟩,Z1576,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z512,(R Z3261 u125 125),Z512,Z512⟩,⟨Z1163,Z4044,Z1163,Z1163⟩,(R Z1744 u106 106),Z2406⟩,⟨⟨(R u70 Z667 70),Z3475,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4144,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1905,(R u122 Z2585 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2805,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z896 u90 90),Z3910,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1505,(R u42 Z2122 42)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3986,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1616,Z2329⟩,⟨⟨Z559,Z3308,Z559,Z559⟩,⟨Z1194,Z4077,Z1194,Z1194⟩,(R Z1796 u115 115),Z2424⟩,⟨⟨(R u7 Z701 7),Z3547,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u26 Z1388 26),Z4166,(R u26 Z1388 26),(R u26 Z1388 26)⟩,(R u70 Z1946 70),Z2687⟩⟩,⟨⟨⟨Z187,(R u51 Z2823 51),Z187,Z187⟩,⟨(R Z947 u115 115),Z3930,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1537,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z399 65),(R Z3103 u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4006,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1635,(R u42 Z2348 42)⟩,⟨⟨Z592,Z3325,Z592,Z592⟩,⟨(R u57 Z1231 57),Z4097,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1833,Z2462⟩,⟨⟨Z745,Z3633,Z745,Z745⟩,Z1419,(R Z1979 u167 167),Z2707⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2859,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z3946,Z984,Z984⟩,Z1558,Z2258⟩,⟨⟨Z474,(R u122 Z3203 122),Z474,Z474⟩,⟨(R u7 Z1126 7),Z4024,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1670 65),Z2384⟩,⟨⟨(R Z627 u69 69),Z3386,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),(R Z4125 u50 50),(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R u26 Z1295 26) u58 58) u154 154)⟩,(R Z1875 u5 5),Z2483⟩,⟨⟨Z784,Z3694,Z784,Z784⟩,(R Z1449 u157 157),Z2017,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2790,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3896,Z845,Z845⟩,(R u26 Z1486 26),Z2060⟩,⟨⟨(R u71 Z303 71),Z2900,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),Z3972,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1585,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z521,Z3293,Z521,Z521⟩,⟨Z1172,Z4063,Z1172,Z1172⟩,(R u51 Z1749 51),Z2410⟩,⟨⟨(R u70 Z674 70),Z3495,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u26 Z1376 26),(R Z4149 u50 50),(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u6 Z1915 6),(R u51 Z2606 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2809,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z902 51),Z3914,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1516,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 (R u121 Z2974 121) 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z3990,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1620,Z2333⟩,⟨⟨Z563,Z3312,Z563,Z563⟩,⟨Z1202,Z4082,Z1202,Z1202⟩,Z1800,Z2432⟩,⟨⟨(R u71 Z714 71),Z3585,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1392,(R u70 Z1951 70),Z2691⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2835,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3934,Z951,Z951⟩,Z1541,Z2203⟩,⟨⟨(R u26 Z424 26),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1099 70),Z4010,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1639,Z2359⟩,⟨⟨(R Z601 u5 5),Z3352,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u26 Z1272 26),Z4101,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1841,Z2468⟩,⟨⟨Z752,Z3642,Z752,Z752⟩,(R Z1424 u90 90),(R u71 Z1994 71),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z3952,Z994,Z994⟩,Z1562,Z2268⟩,⟨⟨Z481,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z481,Z481⟩,⟨(R Z1132 u151 151),Z4029,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1693,Z2388⟩,⟨⟨(R u6 Z635 6),Z3424,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1334,Z4130,Z1334,Z1334⟩,Z1880,Z2487⟩,⟨⟨Z790,Z3750,Z790,Z790⟩,(R (R Z1453 u61 61) u157 157),Z2025,Z2761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307654 ok2307654)
