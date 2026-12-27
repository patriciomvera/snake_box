import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2462393 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1153061708313116862) (lf 548869) (lf 548869)) (node (lf 3691372583) (lf 13422878792) (lf 3691372583) (lf 3691372583)) (lf 140200686117051) (lf 139103053766861)) (node (node (lf 647199) (lf 3195173) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 109962437656616) (lf 11611234469) (lf 11611234469)) (lf 1026932878448541828) (lf 1603336999258325028)) (node (node (lf 6715326495144419672198) (lf 3211601) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661834789) (lf 138552827412566) (lf 33538661834789) (lf 33538661834789)) (lf 6241755205) (lf 68727060930605)) (node (node (lf 6375858207) (lf 3391869) (lf 6375858207) (lf 6375858207)) (lf 9150449853405299277976) (lf 6241804309) (lf 132507192107185))) (node (node (node (lf 1089541) (lf 17249018097) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145800) (lf 17046757502) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9371810785588483047582) (lf 14967070927)) (node (node (lf 401425) (lf 3309873) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 128654940913716) (lf 4228243499) (lf 4228243499)) (lf 1646665) (lf 1612349146315407398)) (node (node (lf 828750302635262088) (lf 3490139) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 31339772796967) (lf 139653681234026) (lf 31339772796967) (lf 31339772796967)) (lf 5436465227) (lf 132507057823917)) (node (node (lf 106113677893785) (lf 1089553) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637226) (lf 122609976533143) (lf 8892402629997261095088))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 14362484822) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115288670369) (lf 14967087313)) (node (node (lf 10403111059) (lf 3227961) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 12886425658) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044945627757707400) (lf 1925227)) (node (node (lf 120407194820755) (lf 3457383) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813353) (lf 16040714443) (lf 7584210991)) (node (node (lf 11476983971) (lf 14362001413) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 1549304248285069336) (lf 25233924152))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 100065759117336) (lf 129205167055019) (lf 129205167055019)) (lf 13624729795) (lf 827491)) (node (node (lf 30238247673875) (lf 3547567) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607913) (lf 16644571256) (lf 132504104607913) (lf 132504104607913)) (lf 129206375243971) (lf 130857723322538)) (node (node (lf 10537361557) (lf 3391859) (lf 10537361557) (lf 10537361557)) (lf 106115288719513) (lf 132505178579145) (lf 140203773485231)) (node (node (lf 125905692565667) (lf 139271) (lf 125905692565667) (lf 125905692565667)) (lf 9298010295745849426076) (lf 122610245001371) (lf 1153060608667254972)))) (node (node (node (node (lf 548899) (lf 141304359002305) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 14630838362) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117039) (lf 1135028616763637916)) (node (node (lf 1433745) (lf 3309863) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 128654135607336) (lf 12685025453) (lf 12685025453)) (lf 5302198343) (lf 130307766132933)) (node (node (lf 1677910037) (lf 3424597) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286613) (lf 131956025983066) (lf 33538930286613) (lf 33538930286613)) (lf 14027432139) (lf 110016824881924623630434348)) (node (node (lf 14966595743) (lf 3506557) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 565269) (lf 132507191877809))) (node (node (node (lf 565253) (lf 9482770506747171700928) (lf 565253) (lf 565253)) (node (lf 128104984289447) (lf 11275477032) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744829) (lf 17114587351)) (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 139650057355316) (lf 7449600047) (lf 7449600047)) (lf 44535120453641) (lf 136904835899593)) (node (node (lf 32437673615379) (lf 3318163) (lf 32437673615379) (lf 32437673615379)) (node (lf 11437260579666835947542) (lf 138555109113976) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5302214727) (lf 139104127590573)) (node (node (lf 7084274890716363292816) (lf 11274616837) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466155389082) (lf 122060220711062) (lf 811091))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 15302008932) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595480224) (lf 14966988961)) (node (node (lf 1946329107) (lf 3440955) (lf 1946329107) (lf 1946329107)) (node (lf 11215841098488869093392) (lf 125356808634426) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 50032947060803) (lf 59930565173291)) (node (node (lf 981871590655615122) (lf 3441003) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 8781650092566125297862) (lf 7449960527)) (node (node (lf 55528088969251) (lf 15301640197) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 51133398278219) (lf 141303956185273))) (node (node (node (lf 1679493) (lf 3211543) (lf 1679493) (lf 1679493)) (node (lf 1417261) (lf 117657945423896) (lf 1417261) (lf 1417261)) (lf 6778560579) (lf 876643)) (node (node (lf 47832447049751) (lf 3162439) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497287824) (lf 119860189937736) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314800843) (lf 1941613)) (node (node (lf 12684894365) (lf 3539315) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 712787) (lf 1144046262788145326)) (node (node (lf 6641602578041397330052) (lf 10201653272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148511) (lf 120960977551514) (lf 210015244632126)))) (node (node (node (node (lf 1597573) (lf 17249067249) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 15704580202) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551866551) (lf 52232909938719)) (node (node (lf 1695879) (lf 3522857) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 139649252048936) (lf 15906349229) (lf 15906349229)) (lf 98530627489893313900199942) (lf 15906676933)) (node (node (lf 101715094462601) (lf 3424599) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363446580124630417428) (lf 128658162139236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 132507057873069)) (node (node (lf 12819095703) (lf 3408255) (lf 12819095703) (lf 12819095703)) (lf 34638576050203) (lf 5839151127) (lf 141303419347153))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 128105521160357) (lf 12215001142) (lf 128105521160357) (lf 128105521160357)) (lf 106115691323553) (lf 122610245099727)) (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 117659958689846) (lf 12819243183) (lf 12819243183)) (lf 128107132035271) (lf 136905372803241)) (node (node (lf 10404224882845128286226) (lf 3391845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107859607) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 3422855203) (lf 12214255621) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 712729) (lf 2072825))) (node (node (node (lf 7379454313395251101828) (lf 3244301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736881380184383522) (lf 16643981329) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 4765294659) (lf 17248788641)) (node (node (lf 3557007381) (lf 3277117) (lf 3557007381) (lf 3557007381)) (node (lf 106114751783085) (lf 138550948364346) (lf 106114751783085) (lf 106114751783085)) (lf 12175256455500821782594) (lf 13355938164705535475754)) (node (node (lf 4093878299) (lf 3342701) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 12396576851988690042896) (lf 8523735119)) (node (node (lf 55528894308389) (lf 16107044869) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138589) (lf 12765570287955625001034) (lf 208915598770268))) (node (node (node (lf 918828892453732484) (lf 3162395) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234859) (lf 131951596797976) (lf 7315234859) (lf 7315234859)) (lf 97926681079912863791333380) (lf 7181459491)) (node (node (lf 118207768879251) (lf 3424585) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187603) (lf 136352864600136) (lf 3557187603) (lf 3557187603)) (lf 1053962173398221003) (lf 59930565189709)) (node (node (lf 14832607389) (lf 3424633) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 6107619411) (lf 1657386792662171696)) (node (node (lf 8412526040113757855876) (lf 12080701492) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216672815) (lf 6241869853) (lf 141304358887647)))) (node (node (node (node (lf 1335443) (lf 141304224751809) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 16644104312) (lf 31339370061863) (lf 31339370061863)) (lf 140200551833759) (lf 69825364418591)) (node (node (lf 927837191354318982) (lf 3309867) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 109963242962996) (lf 3288719399) (lf 3288719399)) (lf 118211393151171) (lf 196819964149830)) (node (node (lf 720660063086346376) (lf 3277145) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416622757) (lf 139653278580836) (lf 12416622757) (lf 12416622757)) (lf 15906480325) (lf 139104127639757)) (node (node (lf 1297054836638056464) (lf 1089543) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 11584834533905444192282) (lf 52232641470535) (lf 141303419314353))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 1573009) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 140202699612319)) (node (node (lf 5570256915) (lf 3424567) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 131953610063926) (lf 16040452267) (lf 16040452267)) (lf 128106595131529) (lf 1117024664621449384)) (node (node (lf 102814874558611) (lf 3539301) (lf 102814874558611) (lf 102814874558611)) (lf 101167352037526) (lf 14966989007) (lf 7584211051)) (node (node (lf 6644097059) (lf 1572869) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 991305) (lf 2072757))) (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 17046683665) (lf 129204227498147) (lf 129204227498147)) (lf 5570650179) (lf 140752388325536)) (node (node (lf 99516339658901) (lf 3244351) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 14631305306) (lf 132504104607919) (lf 132504104607919)) (lf 113813212455107) (lf 131407546245291)) (node (node (lf 6241361941) (lf 3441009) (lf 6241361941) (lf 6241361941)) (lf 101717107974313) (lf 14027448521) (lf 132507192090799)) (node (node (lf 95119098552483) (lf 16912449541) (lf 95119098552483) (lf 95119098552483)) (lf 7084401006900703232156) (lf 12765570287405265141786) (lf 1711436585126035516))) (node (node (node (lf 253959) (lf 3490077) (lf 253959) (lf 253959)) (node (lf 4094009381) (lf 98967321215016) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 55531981545509)) (node (node (lf 100615985488019) (lf 3293515) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 7315497035) (lf 68727060930661)) (node (node (lf 4228112411) (lf 3539321) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 761939) (lf 1657386792527724592)) (node (node (lf 3154452519) (lf 12483354682) (lf 3154452519) (lf 3154452519)) (lf 11732696719070832476190) (lf 8389369885) (lf 140754603065566))))) (node (node (node (node (node (lf 286727) (lf 140203706269886) (lf 286727) (lf 286727)) (node (lf 88858040197222780681601030) (lf 14362001415) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691372719) (lf 139103053766813)) (node (node (lf 647215) (lf 3227941) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 117659019165736) (lf 12684992683) (lf 12684992683)) (lf 1026932878649892996) (lf 13134568224772871192612)) (node (node (lf 7895918115861830975622) (lf 3342673) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661834773) (lf 139652339056726) (lf 33538661834773) (lf 33538661834773)) (lf 7315497029) (lf 68726792429645)) (node (node (lf 10805829787) (lf 3416479) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 5570600981) (lf 141303419363561))) (node (node (node (lf 73733) (lf 141303956250817) (lf 73733) (lf 73733)) (node (lf 10920724719606218129416) (lf 10200743953) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9371806279240076607646) (lf 17114587355)) (node (node (lf 663569) (lf 3326257) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 131953475846196) (lf 7449468971) (lf 7449468971)) (lf 44535120453701) (lf 136905372803301)) (node (node (lf 1269787) (lf 3162463) (lf 1269787) (lf 1269787)) (node (lf 34638441930791) (lf 136355548954736) (lf 34638441930791) (lf 34638441930791)) (lf 5436465223) (lf 139104396091597)) (node (node (lf 10805813401) (lf 1187973) (lf 10805813401) (lf 10805813401)) (lf 104466222637210) (lf 14899929286) (lf 9445818464107209818288))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 14630469649) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7121298999747529801888) (lf 17248805085)) (node (node (lf 84672462880915) (lf 3277113) (lf 84672462880915) (lf 84672462880915)) (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (lf 1044949476249747592) (lf 61030211084363)) (node (node (lf 120409073901723) (lf 3539303) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 14966972615) (lf 69826572574799)) (node (node (lf 93469629776035) (lf 14362386518) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187741) (lf 1794139) (lf 17249018089))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 129205167022243) (lf 102264782405656) (lf 129205167022243) (lf 129205167022243)) (lf 111063963566275) (lf 7181475939)) (node (node (lf 30238650343447) (lf 3391811) (lf 30238650343447) (lf 30238650343447)) (node (lf 7084346957107568115856) (lf 16913006716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 12684861595) (lf 3424627) (lf 12684861595) (lf 12684861595)) (lf 136902151184567) (lf 16174948557) (lf 1144046262788374734)) (node (node (lf 99517413531813) (lf 1187847) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 122060556427466) (lf 2089087)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358969585) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 15301640199) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117023) (lf 1826911)) (node (node (lf 1695889) (lf 3375401) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 131952670539816) (lf 15906250925) (lf 15906250925)) (lf 5839069255) (lf 15638241477)) (node (node (lf 84626873552489231146975240) (lf 3473749) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339638464533) (lf 136354072559706) (lf 31339638464533) (lf 31339638464533)) (lf 13758980293) (lf 132507057873125)) (node (node (lf 10671579287) (lf 3539325) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 6241689621) (lf 141303419347177))) (node (node (node (lf 1122437) (lf 3162371) (lf 1122437) (lf 1122437)) (node (lf 101716168335497) (lf 12080021521) (lf 101716168335497) (lf 101716168335497)) (lf 106115691389105) (lf 14967038111)) (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (node (lf 91277957943850287122169894) (lf 102266795671606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5436416069) (lf 136904835899561)) (node (node (lf 50029859659795) (lf 3342687) (lf 50029859659795) (lf 50029859659795)) (node (lf 11437233557518980268054) (lf 139654620758136) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6375989323) (lf 9298240007368016167116)) (node (node (lf 1335331) (lf 11275378728) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 122060220711062) (lf 811059))) (node (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 15704342545) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 17248805025)) (node (node (lf 3556941843) (lf 3506491) (lf 3556941843) (lf 3556941843)) (node (lf 11216124826914795126800) (lf 128655343566906) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 58829979623499) (lf 59930564976683)) (node (node (lf 1286173) (lf 3457387) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 1712209) (lf 7449960495)) (node (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 51133398278171) (lf 140754200363192))) (node (node (node (lf 1417373) (lf 3227927) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 119856968712216) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 811075)) (node (node (lf 84023517438318590189256710) (lf 3211591) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 125357748158536) (lf 3691421747) (lf 3691421747)) (lf 129207314768067) (lf 62129722712165)) (node (node (lf 14832378013) (lf 3252619) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 745555) (lf 1144045712696787118)) (node (node (lf 8412490009117514285188) (lf 11274616839) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705591) (lf 122060489179290) (lf 210015244501054)))) (node (node (node (node (lf 1204359) (lf 141304358904001) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 16107044871) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 69825364451407)) (node (node (lf 1433759) (lf 3162411) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 100067638165556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 15906676901)) (node (node (lf 101715094446217) (lf 3473751) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464594523139899412) (lf 131956697071716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832771277) (lf 139104127639781)) (node (node (lf 14966579351) (lf 3441023) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051498) (lf 6376054855) (lf 141303419347121))) (node (node (node (lf 73735) (lf 3227907) (lf 73735) (lf 73735)) (node (lf 101716705222793) (lf 12482723857) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744817) (lf 140202699612375)) (node (node (lf 1812127763) (lf 3522869) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 119858981978166) (lf 16040468655) (lf 16040468655)) (lf 114912455614601) (lf 132506789159081)) (node (node (lf 10404368998033204142098) (lf 3424613) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 7449862223) (lf 9298226494919463764140)) (node (node (lf 6644080675) (lf 12214902838) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 8120885321) (lf 2040037))) (node (node (node (lf 237585) (lf 3260685) (lf 237585) (lf 237585)) (node (lf 102816082665643) (lf 16644186232) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 17248690337)) (node (node (lf 86321931657363) (lf 3309885) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 139650460008506) (lf 132503030849709) (lf 132503030849709)) (lf 12175328513094859710530) (lf 13355938164705535279146)) (node (node (lf 6241361947) (lf 3285391) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 114912858317001) (lf 8523735087)) (node (node (lf 55528894341157) (lf 16107217008) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472885) (lf 12765570287955625000986) (lf 208915598770236))) (node (node (node (lf 253969) (lf 3195163) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 136349643374616) (lf 3288703013) (lf 3288703013)) (lf 112713432342723) (lf 1876069)) (node (node (lf 100615985504407) (lf 3162443) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959873587) (lf 138551887888456) (lf 3959873587) (lf 3959873587)) (lf 1679437) (lf 59930565189677)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 5839151123) (lf 13577312605488510795824)) (node (node (lf 1368103) (lf 12214255623) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 68725718605901) (lf 141304358887615)))) (node (node (node (node (lf 1597587) (lf 17249050865) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 16912449543) (lf 31339370061861) (lf 31339370061861)) (lf 7084410014100092207262) (lf 12913148743045081579550)) (node (node (lf 1187857) (lf 3457327) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 117659824472116) (lf 4228259887) (lf 4228259887)) (lf 927851487757353094) (lf 196819964149798)) (node (node (lf 828750302635278484) (lf 3359067) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12148056213) (lf 131957099724906) (lf 12148056213) (lf 12148056213)) (lf 15906611405) (lf 139104127639725)) (node (node (lf 106113677910169) (lf 1106053) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559963) (lf 47834326425623) (lf 132506789224625))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 13422362641) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 140202699579599)) (node (node (lf 82814444134824463330082835) (lf 3473719) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226791) (lf 136351656640566) (lf 12819226791) (lf 12819226791)) (lf 1044949476249747652) (lf 1080992018976014504)) (node (node (lf 120407060603027) (lf 3359079) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552431766) (lf 16040730831) (lf 69826572574827)) (node (node (lf 6644129827) (lf 1572997) (lf 6644129827) (lf 6644129827)) (lf 11658617006051033448476) (lf 598041) (lf 1876149))) (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 129205167038635) (lf 17046839422) (lf 129205167038635) (lf 129205167038635)) (lf 97322144410151951708749891) (lf 1153043565163184288)) (node (node (lf 702645114753925252) (lf 3277119) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106114751766697) (lf 15302393956) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 6241624093) (lf 3457393) (lf 6241624093) (lf 6241624093)) (lf 101717107974297) (lf 132505178595529) (lf 140203907735759)) (node (node (lf 99517145063587) (lf 16912523388) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 122610379350219) (lf 16980484317))) (node (node (node (lf 385031) (lf 3211553) (lf 385031) (lf 385031)) (node (lf 7315234853) (lf 100066832859176) (lf 7315234853) (lf 7315234853)) (lf 918844288368394372) (lf 59930162274341)) (node (node (lf 118208171532435) (lf 3342667) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959840787) (lf 128657222615126) (lf 3959840787) (lf 3959840787)) (lf 5436448837) (lf 62129722662989)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 680005) (lf 132507192107241)) (node (node (lf 3691323431) (lf 1572871) (lf 3691323431) (lf 3691323431)) (lf 106115691405495) (lf 14832853197) (lf 140754603065534))))) (node (node (node (node (node (lf 286739) (lf 141304359002353) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 14362402902) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372703) (lf 16980353229)) (node (node (lf 9961593105864873607174) (lf 3309861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 119858042454056) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 1603340847750348836)) (node (node (lf 7896026205551422750854) (lf 3375445) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 29140480991253) (lf 125358956118106) (lf 29140480991253) (lf 29140480991253)) (lf 7315628109) (lf 68726792429613)) (node (node (lf 10805829783) (lf 3441021) (lf 10805829783) (lf 10805829783)) (lf 34638710399027) (lf 761925) (lf 132507192074449))) (node (node (node (lf 172037) (lf 17249018049) (lf 172037) (lf 172037)) (node (lf 97318121824421) (lf 10201735192) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421873) (lf 14967070879)) (node (node (lf 1187977) (lf 3195187) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 4899528773) (lf 132506789388489)) (node (node (lf 32437539397651) (lf 3211615) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307680295) (lf 138554572243056) (lf 34638307680295) (lf 34638307680295)) (lf 6376005711) (lf 139104396091565)) (node (node (lf 12953329821) (lf 10200743941) (lf 12953329821) (lf 12953329821)) (lf 855787295844155546) (lf 14899929238) (lf 9445818464106941382832))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 14630920282) (lf 1400875) (lf 1400875)) (lf 9445602264933595545776) (lf 14967087265)) (node (node (lf 1220629) (lf 3359035) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 117660227125306) (lf 62125695688745) (lf 62125695688745)) (lf 1044949476249731208) (lf 61030211084331)) (node (node (lf 120409073868947) (lf 3359083) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136309) (lf 16040714439) (lf 69826572574767)) (node (node (lf 1351717) (lf 14630469637) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 52233044189259) (lf 17249018041))) (node (node (node (lf 1286277) (lf 3490067) (lf 1286277) (lf 1286277)) (node (lf 837765199746654370) (lf 12886147096) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 6778806339)) (node (node (lf 47832447000599) (lf 3195205) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855234388183685070992) (lf 17047224446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416439491) (lf 129758144315562)) (node (node (lf 14832345243) (lf 3473779) (lf 14832345243) (lf 14832345243)) (lf 101717107875993) (lf 16174948553) (lf 1144046262788374702)) (node (node (lf 125905692598437) (lf 1187975) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 999920078253801626) (lf 69826438225983)))) (node (node (node (node (lf 1204357) (lf 17249067257) (lf 1204357) (lf 1204357)) (node (lf 783718705347707014) (lf 15301927012) (lf 783718705347707014) (lf 783718705347707014)) (lf 105015911309487) (lf 52232909938767)) (node (node (lf 1302663) (lf 3408169) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 136350717116456) (lf 12684992677) (lf 12684992677)) (lf 5839052867) (lf 15638241445)) (node (node (lf 88520954929301) (lf 3490133) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608782372) (lf 138553095848026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738507) (lf 139104396091627)) (node (node (lf 12819095707) (lf 3359103) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 1531274456344330260) (lf 132507057856721))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 12080783412) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389089) (lf 17114587343)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 12886392886) (lf 11879702699) (lf 11879702699)) (lf 12101424440460528091144) (lf 128108474212521)) (node (node (lf 50031738740763) (lf 3514795) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666835849238) (lf 139654889193596) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731147) (lf 9298240007368016167084)) (node (node (lf 2617548835) (lf 12080021509) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 712777) (lf 679987))) (node (node (node (lf 6198790635083801870468) (lf 3178765) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 16107044881) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 17248788689)) (node (node (lf 29139004497941) (lf 3522875) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914660876304) (lf 131953878499386) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 58829979639883) (lf 61030076801067)) (node (node (lf 2214830107) (lf 3178861) (lf 2214830107) (lf 2214830107)) (lf 31339638497305) (lf 62127843434569) (lf 69826438324303)) (node (node (lf 29140078370853) (lf 15704342533) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 51133398212635) (lf 2072701))) (node (node (node (lf 1679517) (lf 3375385) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 125354526933016) (lf 3020251173) (lf 3020251173)) (lf 6778593349) (lf 811043)) (node (node (lf 87421443301523) (lf 3227975) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959857203) (lf 128656283091016) (lf 3959857203) (lf 3959857203)) (lf 981897982156300482) (lf 68727060930667)) (node (node (lf 12684861589) (lf 3375481) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 680003) (lf 1974385)) (node (node (lf 8412526037914533249156) (lf 11275395112) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705583) (lf 1810525) (lf 1720444884026638398)))) (node (node (node (node (lf 1335431) (lf 17249067201) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 16107233392) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 69825364451359)) (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (lf 118210990497987) (lf 130307497435301)) (node (node (lf 101715631349897) (lf 3490135) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 130307900350669)) (node (node (lf 14966841503) (lf 3473791) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051482) (lf 6376054807) (lf 132507057660081))) (node (node (node (lf 188423) (lf 3260675) (lf 188423) (lf 188423)) (node (lf 128105521225897) (lf 12483436602) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171377) (lf 122610245099679)) (node (node (lf 5570224147) (lf 3359031) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 125356540198966) (lf 11745452199) (lf 11745452199)) (lf 128106595147913) (lf 136904835670185)) (node (node (lf 102815008792731) (lf 3457381) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168998) (lf 14027448523) (lf 9298240007367613317292)) (node (node (lf 2886000675) (lf 12482723845) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 5839069209) (lf 2039989))) (node (node (node (lf 368657) (lf 3293453) (lf 368657) (lf 368657)) (node (lf 129204361732267) (lf 16912449553) (lf 129204361732267) (lf 129204361732267)) (lf 5033746499) (lf 140752388325584)) (node (node (lf 99516071190675) (lf 3162431) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783081) (lf 13423345736) (lf 106114751783081) (lf 106114751783081)) (lf 12175328519692063703115) (lf 13355938164155175485482)) (node (node (lf 2214830101) (lf 3375473) (lf 2214830101) (lf 2214830101)) (lf 11511308765289750265880) (lf 14027448525) (lf 140203907735787)) (node (node (lf 88253503491431971867082756) (lf 16643981317) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472877) (lf 12765570287955624935450) (lf 208915598639164))) (node (node (node (lf 385041) (lf 3244315) (lf 385041) (lf 385041)) (node (lf 4094042157) (lf 138548666662936) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 59930162520133)) (node (node (lf 118208171548823) (lf 3195211) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405347) (lf 139651399532616) (lf 3691405347) (lf 3691405347)) (lf 5167996997) (lf 68726792478797)) (node (node (lf 1302559) (lf 3473785) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 6107586627) (lf 13577312605488510795824)) (node (node (lf 2751782947) (lf 12214919222) (lf 2751782947) (lf 2751782947)) (lf 11732412989545260630046) (lf 68725718605853) (lf 141304358756543)))) (node (node (node (node (lf 1597603) (lf 141304224686273) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145828) (lf 16912539772) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9371810785588751548590) (lf 12913288357382309134366)) (node (node (lf 139273) (lf 3178801) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 119858847760436) (lf 7449485359) (lf 7449485359)) (lf 963883583378350214) (lf 196819158614054)) (node (node (lf 828746454143238280) (lf 3391835) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 846777897163456660) (lf 136355146301546) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 139104396091621)) (node (node (lf 10805829785) (lf 139269) (lf 10805829785) (lf 10805829785)) (lf 103916399583387) (lf 52232641372183) (lf 9445818464107210014928))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 13422960712) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728433) (lf 140202699579551)) (node (node (lf 10134659219) (lf 3506487) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 138550679928886) (lf 16040452263) (lf 16040452263)) (lf 936859236700815496) (lf 1117020815994978472)) (node (node (lf 120409073885339) (lf 3408231) (lf 120409073885339) (lf 120409073885339)) (lf 104465886920854) (lf 13893198023) (lf 8523751535)) (node (node (lf 11208532131) (lf 13422362629) (lf 11208532131) (lf 11208532131)) (lf 11658900734477227884572) (lf 991257) (lf 138555109966004))) (node (node (node (lf 630829) (lf 3244303) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 92369177608216) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 140752388227232)) (node (node (lf 810733704834072708) (lf 3309887) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030833321) (lf 15705047146) (lf 132503030833321) (lf 132503030833321)) (lf 129206509478091) (lf 131407411765419)) (node (node (lf 85837127663781805736280084) (lf 3482023) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297269) (lf 16174948559) (lf 140203907735727)) (node (node (lf 125905424130211) (lf 17046683653) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 122610379350171) (lf 16980484285))) (node (node (node (lf 647175) (lf 3277089) (lf 647175) (lf 647175)) (node (lf 7315365933) (lf 102265856147496) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 1603340847750594628)) (node (node (lf 118209782145171) (lf 3490125) (lf 118209782145171) (lf 118209782145171)) (node (lf 92484965266054652776169490) (lf 131955757547606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241787981) (lf 62129722662957)) (node (node (lf 4228112407) (lf 3219847) (lf 4228112407) (lf 4228112407)) (lf 7084382990303170461848) (lf 679957) (lf 141303419363565)) (node (node (lf 3154436131) (lf 1572999) (lf 3154436131) (lf 3154436131)) (lf 106115691405487) (lf 16980353243) (lf 140754602934462))))) (node (node (node (node (node (lf 548883) (lf 17249067261) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 14630469639) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117047) (lf 16980353181)) (node (node (lf 1302673) (lf 3227943) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 125355600674856) (lf 11879686309) (lf 11879686309)) (lf 4899528771) (lf 15906709733)) (node (node (lf 1253401) (lf 3391829) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 128657491050586) (lf 33538930286629) (lf 33538930286629)) (lf 100344827939109294114947140) (lf 110016382146554406048989228)) (node (node (lf 12819112095) (lf 3473789) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 761877) (lf 132507192074417))) (node (node (node (lf 303109) (lf 17248952513) (lf 303109) (lf 303109)) (node (lf 128104447402149) (lf 11274616849) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 14967038159)) (node (node (lf 1319057) (lf 3277107) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 138550545711156) (lf 7449468967) (lf 7449468967)) (lf 5436416071) (lf 132506789388457)) (node (node (lf 50031738724379) (lf 3277151) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947558) (lf 139654083887216) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449747535) (lf 139104127590605)) (node (node (lf 12953329817) (lf 10201636888) (lf 12953329817) (lf 12953329817)) (lf 103366643761306) (lf 14430027926) (lf 9445818463007429755056))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 15301640209) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545760) (lf 17248805073)) (node (node (lf 29138736029715) (lf 3391803) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695672361) (lf 119859250413626) (lf 62125695672361) (lf 62125695672361)) (lf 1663051) (lf 59930565173323)) (node (node (lf 837756402579759250) (lf 3391851) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 16040845519) (lf 8523735147)) (node (node (lf 29139809902627) (lf 14630821978) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 52233044189211) (lf 16712016057))) (node (node (node (lf 1417349) (lf 3522835) (lf 1417349) (lf 1417349)) (node (lf 1053937981860438178) (lf 109961363914776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 6778806307)) (node (node (lf 47832446984211) (lf 3227973) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827497320592) (lf 117661166649416) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509461699) (lf 130857655943338)) (node (node (lf 10805813397) (lf 3506547) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 8855378520966094717072) (lf 1080995317913600174)) (node (node (lf 125906229469349) (lf 10200743943) (lf 125906229469349) (lf 125906229469349)) (lf 34638576148527) (lf 122060556427418) (lf 210015244632158)))) (node (node (node (node (lf 1335429) (lf 141304358969537) (lf 1335429) (lf 1335429)) (node (lf 819750800968704134) (lf 15704342535) (lf 819750800968704134) (lf 819750800968704134)) (lf 105015911309471) (lf 69825364451415)) (node (node (lf 1433735) (lf 3457321) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 138549740404776) (lf 15906218149) (lf 15906218149)) (lf 5839118407) (lf 128108474179749)) (node (node (lf 101715631349911) (lf 3359063) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608782356) (lf 139652607492186) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480331) (lf 132507057873101)) (node (node (lf 14966579355) (lf 3383707) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 1761367) (lf 132507057856689))) (node (node (node (lf 1351813) (lf 3195139) (lf 1351813) (lf 1351813)) (node (lf 128104984289445) (lf 12214255633) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 17114587295)) (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 109963377180726) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 136905372803273)) (node (node (lf 50031738707987) (lf 3375461) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579116744491030) (lf 6375989319) (lf 8855504637150434525356)) (node (node (lf 2885984291) (lf 12080685108) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 991319) (lf 203416228479026))) (node (node (node (lf 7379382255801213173892) (lf 3195149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 16107315312) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 14832771233)) (node (node (lf 3556974613) (lf 3178813) (lf 3556974613) (lf 3556974613)) (node (lf 97318524526761) (lf 136351925076026) (lf 97318524526761) (lf 97318524526761)) (lf 58829979607107) (lf 13355938164705535475786)) (node (node (lf 1946378261) (lf 3309933) (lf 1946378261) (lf 1946378261)) (lf 66524279119913) (lf 62127843418185) (lf 69826438324271)) (node (node (lf 55528357437477) (lf 15704563818) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138605) (lf 52232909905995) (lf 68726792364093))) (node (node (node (lf 1679533) (lf 3424537) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 128653061865496) (lf 4094009387) (lf 4094009387)) (lf 6778626117) (lf 7181459523)) (node (node (lf 100615582834835) (lf 3342663) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187619) (lf 131954818023496) (lf 3557187619) (lf 3557187619)) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 14832345237) (lf 3408249) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 679955) (lf 1657386792662171728)) (node (node (lf 8412526040113556504708) (lf 12080021511) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705567) (lf 8389369947) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 17249050873) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 16643981319) (lf 31338833174565) (lf 31338833174565)) (lf 140200551833775) (lf 69825364418639)) (node (node (lf 1695919) (lf 3244331) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 12886376500) (lf 3288719403) (lf 3288719403)) (lf 118211393167559) (lf 1062977070777794724)) (node (node (lf 6789122479188201341064) (lf 3178841) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685090997) (lf 138553766936676) (lf 12685090997) (lf 12685090997)) (lf 14832738501) (lf 130307900350637)) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584825526706189451290) (lf 5839052823) (lf 141303419314385))) (node (node (node (lf 319495) (lf 3326211) (lf 319495) (lf 319495)) (node (lf 128104984289417) (lf 1572881) (lf 128104984289417) (lf 128104984289417)) (lf 106115557171361) (lf 140202699612367)) (node (node (lf 3422773267) (lf 3408183) (lf 3422773267) (lf 3422773267)) (node (lf 12819226795) (lf 128655075131446) (lf 12819226795) (lf 12819226795)) (lf 128107132035269) (lf 1117024664621449416)) (node (node (lf 120407194837147) (lf 3506533) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168982) (lf 14027448519) (lf 1957999)) (node (node (lf 3422871587) (lf 12483338298) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 8120885273) (lf 2072805))) (node (node (node (lf 630801) (lf 3326221) (lf 630801) (lf 630801)) (node (lf 102815948431523) (lf 16912621692) (lf 102815948431523) (lf 102815948431523)) (lf 5570617411) (lf 122060556337312)) (node (node (lf 99516339626131) (lf 3211583) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849705) (lf 14362869846) (lf 132503030849705) (lf 132503030849705)) (lf 12175328519692063694914) (lf 131407546245323)) (node (node (lf 4093878293) (lf 3408241) (lf 4093878293) (lf 4093878293)) (lf 106115288719541) (lf 132505178595533) (lf 132507192090831)) (node (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472861) (lf 12765561280206010400794) (lf 1711436585126035516))) (node (node (node (lf 647185) (lf 3277083) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 139648178307096) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 59930162520101)) (node (node (lf 118209782161559) (lf 3244363) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691405331) (lf 119861129461846) (lf 3691405331) (lf 3691405331)) (lf 6241755211) (lf 68726792478765)) (node (node (lf 2080595991) (lf 3506553) (lf 2080595991) (lf 2080595991)) (lf 136902151184553) (lf 6107586579) (lf 1657386792661942320)) (node (node (lf 30239724216359) (lf 12482723847) (lf 30239724216359) (lf 30239724216359)) (lf 11732696719070832541726) (lf 8389369933) (lf 140203773386943)))) (node (node (node (node (lf 873787397950718084) (lf 17249050817) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724715757726105608) (lf 17046683655) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9371810785588751548574) (lf 14967070935)) (node (node (lf 270353) (lf 3211569) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 125356405981236) (lf 3154468903) (lf 3154468903)) (lf 963883583311200390) (lf 196819963920422)) (node (node (lf 828750302635278472) (lf 3440987) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1499191) (lf 138554169589866) (lf 1499191) (lf 1499191)) (lf 1695823) (lf 132507057823949)) (node (node (lf 12953329823) (lf 1187845) (lf 12953329823) (lf 12953329823)) (lf 105015911211163) (lf 12617996332616565440534) (lf 9445818464107210014896))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 14362001425) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728417) (lf 9371950412022486253726)) (node (node (lf 10403094675) (lf 3522871) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 139650191573046) (lf 16040583343) (lf 16040583343)) (lf 8560226109437932765320) (lf 1117024664621220008)) (node (node (lf 102815008776339) (lf 3424615) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 14966972619) (lf 7584211023)) (node (node (lf 11476967587) (lf 13422862408) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 8120770585) (lf 2039929))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 98966247473176) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 140752254009504)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 16107700336) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 130857723322570)) (node (node (lf 10805813403) (lf 3359091) (lf 10805813403) (lf 10805813403)) (lf 106115288719529) (lf 14027432137) (lf 140203773485263)) (node (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401632412) (lf 121510733373595) (lf 16980353213))) (node (node (node (lf 385055) (lf 3178789) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 12886278184) (lf 11879686315) (lf 11879686315)) (lf 1026930679425286276) (lf 1603340847750594596)) (node (node (lf 118209782210711) (lf 3178833) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 7315529805) (lf 68727060930637)) (node (node (lf 6375596055) (lf 3375485) (lf 6375596055) (lf 6375596055)) (lf 9150418326558640242840) (lf 6241804357) (lf 132507192107217)) (node (node (lf 3691307043) (lf 13422362631) (lf 3691307043) (lf 3691307043)) (lf 106115691405471) (lf 14832853149) (lf 1153061708313116862))))))
set_option maxRecDepth 524288 in
private def p2462393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33f62de8a2499f7210403180610c3e182267cccc3064e25844c188b699eb0bac678c84512be1eba420ca41108233c2679c3ab0fa921064208a41014e029403089a30f6a16c4512811901ba006c67a80ab014a018c4d187b3090213146794cf5948202ac052808b13ca018c4d18cf9090216b467a8a3c99f31aa4679c5ad147933160e88bc8922b121425e48bd8f62294a420ca4119e2182c6798a41108216c45124841945a029c052806113462104077836901ba0482420c0df148215a405580a7014a021c4f28063134628c408282eb003602f4090833f06f628a466288bd108224542cf85ad090a28f426186a9090212f267bc5af148133d624f84bc99e729043da8cf18b5e294a677c7370d3133b639d87e699d71cdc3fc4ce9972219fa673c6630cfd339627785ea99c724bc33f4ce18916337e3a3869899bb261441e89330cfd336e59f8cc699b308543b84cd78fae2cfe59f893299ab1d1c34d4cd386ae1132668c46b0cf9333e30585e2999b1bbc3eb4ccb83f61a72664c6630de211bc33e4cc78dde1f4a662c1fb0655330e17987ae9983198c5bac6eb0cf920be4be882e906320c42348b7496d32da40424cbf85d60ca265ec6d50da213e4268484d909a017a5a0cb4112e132ee178882c99730f941d04b6188da19f2416c82d16c132de37787d0996b101c2254cb385da32c6067830e995f19f45a08932995b091c12585d30ba2049c09784cf09962d72479c97b11e50f7622f850b09010f6e1ee806b07b532ae3ea897f108a26345a64c458ac631125efc3d717bd32a61af8334994f06943038658994b1fe43fe840b1739328e28d80710c0e1cca650c5170901327e05380ab0cb932760c2819108912dce3018b729937126423149458a8214d43d245cf8fae25fc422894512be1b3c2e787ae99331024400c75d1001325e20387fc992b0dd4649c1a7023d32463138654991f25d43e04c8d834e2f92645c2e1088932263d382b30f39321e2d789c0990b081411f4c83840e0ce2640c62718ff125c2d448ab915620ec63ec96f0f8131ee497873d108a26343f74c7983e60ce263bc7d118eb2f544bf4c738eaa2e6a638c98f125d24464b98910921f263c4874935975e24ba41fc9350fd220fc4ca4c6f810a0fd4636c85f12a6236a635c54b0cb531a63348c6789161a62293c5250a4d31961b58c0498c70dac5f2492392f6248a431c92b1073021441c886298c30ec41ca4c5f989a1f9a62ecc471391316e3d989c898b30bac1884c578c162f6a62ac60b0fd5314e0a283a898a31c7c038489185720e82421c8431121313e3a887e6989b2f544974c4b98821f52624c92f0d01311e01480271791311638f87a698531c8c6144c43880e2fa2620cb3f115930fe39e8c3d8cc21a6261dc6610d3930e6330873d0d3530de1fd8336986b10441d14c3385760262293c5270fcd30c646783bc985f260c4554c2d982e1f9a615c61f0b4924c64c1893098531c940384bd98f821cf45ec4c27977e1fa2612c2b90751308e39e87e8984318a43fe4c1f982e1faa60ec7470d41306e41e897090e325ec4384c198fd2305e4c68c15908a304e4b687c0982320f44b887c0981f1fac29987e890b70214099885b10e725f44394c0d8df22eaa605c3c5074530265eb87ea980f1d0c3f34c0585c2112a601c98d108a25543b84c01970e1a725ffc75b0aba1e8a5fec975170e1a6a447c83f111d2fee3d788a9131e257a5fcc63109d217aa394c72900e12fde4548845131a1f9a5fac96f17e7260c4c04bf1915620ec446821e97df10045a74bed907624f25f5c60b0b492fa61ab833697cf159432e4bc7978e223a5f2c2e108992f8e1b3833897c313ac2f548b3908622ca5efc3d500e12436420890c920f260c4834bdd96fa22ba5edc4850b55079e1b581e704752f663f48bd792da2f564c7898c97a71be44e44bd1975e25b25e7c97112e625625e6c6330b552f2e2448698979319843404bc792ba25d25e2c55d0cb5221e4b5888697870e4c462c84511892f06013802506212efe4b98992977b2174476c96b11d92eee33487ae9773121434c4bb7902a18a432e4b8f971e22aa5dac3d308992ece17683b106192ec6175834103f60c4434e88a9175f263c49d4bad88da1a025d5c6610cfd2ea62b587ae973b15145ce4ba784c61b9a5d2c6630dd61b425d1c6630dde1b3a5d0c97f173f263c4a24b9d857e02625cdc80b0ff12e6633186d4972f143c2f44b958eb62e4e40287f8972324c45c7c98312dd2e3607480e7168d2e2e193869b171322ec5c3c95d12812e161d181950bcd2e0e0a285e697030ffc1d14b7f8cfa2df641f893496f703941944b7983f60c9a5bbc83101962dd6417800a96b7002c0e98b5a96e718040384b71879a2d525b7c6e10dce0a44287807096db0aec0e14b6b838a070a5b4c85b16cf017c427c831109d2d9639c869a96c720b40658b619056002a5afc4eb0dc92d760058b5b80be20ac4bd884c96b30c9c4b68b57931e22d25aac71b0e3201c25a9c4e916a318dc2f14b4f877e0e8a5a6c3eb0fd12d2e24984e508c52d261cf85e6968f07fc1008b4580160214417897d10b52d0e42d808496831f4459fc83d13092cf63d787c112be263c4b64b3b88be1b7a59cc365023d2cde07b85a6966b2abc2d98ab096672ab4598c345152d2cbe0a3800d00e1) (q (ReplayFast.packedGroup 6 0xd45c64b47806e2d1a652c041194920ae013882a97a319845e84dfb8e7231a260ec669183937e61bd8d909b670d846bd4ca790263262166c81f194d03ae01a80ea85970284165419981420b3204fc09f03310b2605082c883ab009c0ea41d7804e075a101c0370405124601c849088e300a4238455181461542023c023008d011601180448093008c0244db1850236c2054c0a91bf132860188ca0893f010424f449d8082127224dc041093511fe018847e80a300ec02845678156159a06dc02d01b5037601680dc85cb02a417242e381520b8a174c0a905d106a605381a8809b00ec026404f8076013a5cec0411739040601e8100820700f4081420f807e083a082c03d020911ee018847a85cf02a417341f1805e07c2108c03f0421083601f820c890300c4240447d806211f2241c031090507be01781ee83d700bc0f541ed805e07b20f4c02f03d135be0168db290ff142c6b743dd80620f72415c6610cd619b400581d7105625ec43f4df984fe0b9a5dfc06f07c52eee5dd8bbf0fdd37de27485e29beb154c25e498d931a1fa24b0c98312c22eea6f9c1a5089937c627486de9bdf06842264ded8a8e14e43d24deb8f3e14ec3d34de989461dba6f3c04b09852dee1a18b7a929725744a54de5809604826f1c5470a8a16aa6f0c1e50485377e36d85e8915b25cc45649479306251a6eec15f088d376e0c783a29bb3158c32d4dd78e1e1c440384dd584b60e8242cc8590109374e14282669ba30ee43ea4dcf85520a9c1934dcd819a0ee41874dcb82b20c3a42ac05f125221526e4c16f0cad371e37687d29b8b1e7c28a87a49b87361c3b74dc199da31d46a44dbf834a1122417c82f001536f64c0869e9b770b24427c05f109e227a473c96b11cd36e614d8299064d36de13083a09b6b0eac1d048e592fa23926d9c0bf02c203726d8c1bf03dd36be0e083a09b5b012c08f4dab98ea1f4a6d4c64b0885369e0ff866d0d35369623c869698db1cfc3a0808518da0fe26d1c7470fcd368613183a09b3f1dc434d82c303e609026cec3ab0889366e30585a29b3318cc4014d97858607cc11c4d35890a34d26cac15f074534d62a584bc927734d449d4d93904a364635a87ca9b1f12642d14d8d89ce118a6c5c8270aca1e926c4c7711b0f1f4c6c2cbf312ad31461d483a102c62dba396c72118a11cae395806f0e5923a64bd88e8984f0bcc1f58394883f2d34556441d883e024c20e493f984e24fa6c1c2b904cd36065c7830c9aff18143038070885310e421483349afb01b403783d897a31f045e8869c9af7101407983369af325843d74b8b8cd22e2a661c1fb1715257e4c7895f198535a60fd8d690d3130ce01f8c329aef1d7420987fa9aeb0b5c3ae87a49ae710643fe4ba985da0bac5554b7f88da2dfc5d44bdd83a22f7468f4d71943202625f6c48b0f5e2fb434c485992f621625bfcb7f12c92f765ee830c9adf117c2774d6d8d3224d433e4d6b85da0c326b4cb89064d359e1d88d65930a1f5a6b1c6e90fa1353e3308d44926725cc23289330cf924264b98908982b25cc499486f92e621ba514cd4f1329018e0318a531082327c4128a38908b1be44228c3e91e325cc47840639482018c4208c9e93cb19a43a38bb480c7018c51c48b5982a22d2031c063104e293a45fc8e1117d260624280df0b5525c61af844c9283198437c8b6080c7210403185a501ee33f241dc7370dc1018e6b2806314ae21042f685a31076296c42080ab014e28e440a865c9077121451880a9014e1cf441d896f12ea25c44c1895d12e626044a089930faa1a7c3f48b4d075607ec1f28a351452358c51c8375088520ee39e8485015202944d189e50f820cfc1a4834b068a28a45128a2d0b7203c451e8495003e076c11c824303e61ab434f8a49127a1be441d4d65908216926b1c08713ca040406083a280c717f442080ab014e018403186090cba358640f8a389abf1ebc3f38bbf977e258a6aec7370dbd356e39b87e89ab30f9419a4d57932a1ddc4adc95d12b535562458c3c9aa71bac6734d518d4a1e9a42ec85d0109353e4ae89410d31353639b87a29a97202464b4d498dda1f426a3c01b028a33925d0cba10da1351637c867c9a8717b43ea4d4186c6112a69fc3b10fa9211649d884512fe1f4269ec1c104cd20ee41d89810fa12d063e086f9168134ee69587d49a7319846654d37975e25fa4c6c98d1a6b263c4aa4d3398ea1f52698c7d11a5f31d43f34d2d96821f02695cc11130934a63e08d279a3225b2692c0a7014a03dc1b4811e9a471ce4334869899df12146774d218e6e1fea68fc1d1175531c663888b4917b119425e4841908218a445e4d1d8e6e1f9a41ec93f107a346e4c987e69a3321144c68d178e7a1f9a68ac7690dbd344e374867c977b12445de808499f7033c1884bb583f61a6a45eccfb176a22f2688c2eb1a1f07ec3d7869b17db2fb44b04d0d864e264c45cc9731171342e4c98d0992e624fa680c1d1061a2f745d64bb59082187c522856b19f62ed45168a391a0228c41758d0912da21144af87af0cc21edc5244d0990822ed45168a391a0228c4683c3450f8134163d7895f108a340e454892f062216243404d0199fa029c0528cff81ee0d8408f4bb58c8633ec52d8bb50c1602a40538c13108a26343f58a3907ca0f4c2244bb58152029c19f8bb51471) (ReplayFast.packedGroup 6 0x3bce455830e9de3005447c4eef802a254a5e1c2ed17853bb659f87d29dd71d1c58e4ee9839a0c4a773c6c9049d3b9607b811c9ad735ac7258ee3838e2d72770c2ed1c960c3c41b80b110ee04ca76fc7b316313b76176898512fe22b443288c5072a0e4c0dd86cd049e01640e6813301960c4a768c2ed07623b6c6078993132222b45f988a71d16392c69f83950bee3b44438884c9db70bb41d8885310b221dc76d8d3f0fa617dc2fc884d1787392c1388bc311513b6e176898512fe22b44628ed107293b665568ed79cb22b5a76ac6cd049d3b4e06883129da30bb4745830f1d9f032c0994ecd970e2182765c6611a013b2635787ca9d8f1ecc5434ec58f662b6a749c7b314d934967498d250f662be47598ab49d870d3c3e0834f05da0ec44b7896d17e630bc4538d3f0fa639c46b58e8b061e14140e380cb0b022134428883319e221c4449866f02663b0612783969d7f1cf45514ebd91c22d0a418cebb19e21a0417c88309d77199c332882e9d7338b40bf83289d6f15b42b7882e9d6b07041324beb916e264419487eb01be2faa759cdb301ee169419b83390c62100c00a820c9d6315a45814ce399e2338a757c09d0142088a756c32915753aae09185e6853b0a74153821c9d531edc5234ea78f6e2c52752c7e10bce0eac09183949d47306c4644e2d8652373c71680ea9d43033c18881d10f6e2b6a74fce91049d34965188a251a4a290274ec46d0d093a6e39e8ade9d332b7474bc73b15bd3a563318afa9d270de41b18a609d2315b433788649d1f09643704e8d8ad22192745c2ed075e03441874e8983121122743c017002600fa742c6d109f21b52741c873112a093c1cb80b1026539760e886611a3e1d4c72e4e8183a222ac6b54e7f83a21a1273ec73d1649216e151885a9cf714fc43f4e759cea0e5273cc66b0cda2d1273bc73b169939d644d89969ce70b0c3bb4e71869e392e1768e4a9cdf1edc5864e6d862239ae3d485830d0139a639e8b4c9ccf1ec45854e658ada15bc4164e6381ee046a730c5771065397e2968b689cbb1a045a1850316cd396e71287c09cb303dc2d24e578cde39562ba88cc9ca707e40fa8b449ca31d1c6164e4f86c2393607b83369c970eb40e6830c9c9315dc2ba812d1689391e479884c9c8b0fac5bc4e4387d60ca26afc6690e8e357a720c9910fcd38fe3348b109c7b1d1c5884e3b87de0fb45b44e39869e1f0271bc2f31c5538d60978b5c948b291400b8013002a237a719c7b1151d38c617688cc9c5f22945cf8cad0da138b6435885c9c5723344c84e298cc2343a713c6611199389653f834f152d388e4c98c1b1c431f0470fce1f06920d3c5494e1f94f20d1453d4e1d85e60c9a70dc5390a86130a70cc26318a1385e70b8a7b06a6298270bc34b0692297270acab70dde2ad2709c2b9057a070a708c2631bae1b82707cdd70dbd383604b853f0dce25ec1324e0b808200f42d34e098a86127a66ac66919a938167028ac09c0f0fac5564e0594322ab269ccd391c072c843778b189c03286455c8ced156d37fe5908b271b631ce43674d79831e051a69ccb21143a2c62605c6610dde19f2510c92911fa2876331867c9413282458d86ef162528661f587ea942b2c645488d39157d28460c98102941b02940284a098dda1be45884a0593ae294c0384a0194d6039455949fd81fa0cda4fcc2e5051609fc37049f59a7e1f4437c8a9e93e30ec437c898313db31043e949e980da051a4e3c8cd0d3a166e2cd832a93371b7c4bd8734931f2aec4a981c10669260e0e88bb292fb13ac231497b8dbe0a143734973839e2eaa00fc9d3003d259e4e1896692cb26ec4b249639366258a4aec9db12b9254e4eb8952925b277c4964929939e24a2490c9bf124124764d7891c9237269c48d48fd939623f247cc9ab11f123d64db88f491bf271c46f496b87f6302a04cc9a3013100ee015803a92d300bc6d840a9855a02a2028c02b00a10136015804c809f00ac0274047813a011a022c09d0089012604e8048808f00cc023404580660112024c033009102664cd8098802f005c04c4015802a0262009c0130131007e50a801e92cf281400f496593fa007a4b1c9f5003d257650e801e92a7286400f492d9442007a494ca11003d2486500801e923b27c400f491b93d2007a47eca0d003d23e64f6801e91eb27e400f48df9412007a047c08f003d0236046801e8083010400f403f807e007a01dc03b003d0246048801e807b00f400f405f91be017a005c8df0015228e46f88a2810b24a404248e3925223e2429c95310a520de4a98836906b254c41a483392d620ca460c96b1181220e4b5888290d725ac435484b92d6212a42fc97d10bd23864be88f4912b25f444a488192fa220246ac97b11a9224e4bd889290cb25cc43248cd930635e222dc98308b5231e4c1891c914f260c46348a5931e246a05dc8e10175226e47088cc8a0f24b4283415d925a057242bc92d10ad21e649689208557257415547af92d21eba433c9670f5d21964b187ae90c325943d7450791fa141a22dc8e308b50bf645382fc90bf229417e42ab91360aaa0aec87902b902ee43380ba90af219405d408590c20212429c85f0109017e42b805e90a3214402f483790a6017a005c837001520d641a800a906720cc0054dfd8cc62dfa636c73d18d935b63308d6c971b))) (q (q (ReplayFast.packedGroup 6 0xbb468b899313223054456866103a2295c46686810ad215ac2c18b01161a0c4419f834d068229d47598abc9aa707446a94ea18f622c9242bc8571d4229fa773c5b915013a8642b8a8f103e2a2c54682ed07063a8430585af15063e2c54287b71f1a2a1a753c8ff0aa13a8654582ed0b5e2a0c3db8a87103e1cf43f389931322306c3e0835114ba069c7c38a850ad6389a73ec62b0c4e3a1a60fccc1189a33b242bc857183e3dcc7b74c1f90ae283473e8ea1183e2ca47988af3069e25b45ab85bf14ea3dd458089771e4e2af260fca0d05da3dec60f8af11d4e2bfc7c087b7162a07447738b1d0e76198c5d68d01125e2e7c5ea8ba5070e1fa2773caf108da0bb45288a1714a6275c4ea860b1eda2c2c30a856b0e7a184c7d088af11522df44628bd519e23df473f8f930fd2199c37e8b431c7622541d781271dce0e5a7d0c1d114a2285c4ea82ed06223e740678b431e2629cc7cfcd57034e152c32e4f9d83a20bb47258e8b06222d9c0658f7d1d763e6e5be88609edb17f47b685e30cb6138c0d28bdf16aa1f82753c60b0c1e2c2c2fe8ea70ad219542a58f6d163a1cec33186eb10c23e664ad876e9edb3db42f14c1f869e1f044ba888f0f6e3e3c4b785b9183d3e5e019803714163e560e8821e983f0bb46178bc1126227fc57581d11efa0c447358c1f1199055605181549f270fb4394c7450fd11c9e39387289f2311b46604f8f9d5e07445234f7f834e0d842234f7b941a3dec7bf8aff1f022bc43db8b1503a2294450b89d51a2e264c60a88ad1efa307c5d64f81869a0d04539897715753dfe7bd8c9f8b5a2bc2420cc9f014e02ac420865e9d432c8c67fc5b915dd307e33286671efd25de0d38cfe90af215c5718f731d423dda42bce7d05da0e0c60f860b1f02215c594897715fe1edc58a8f8b16163e362b585a3090a19847668c3e92ef182c3078b0b0bfa3a9c2b489769e9722a479cc66119e125de0e88a5313ae0b3432c8655034e157c5398bdf069a033c3f0831116aa22a458e866319e1215e1a787c112da2f5479c834f0f8225bc6178e7105da2f044ba888f126212842d78e8b0f6e215c0e88f7d1d5e0c445b380cf1cd6212446680470cca199c10f80371efd215e1a787c112de30bc1768bc112ea2e1c4bb860b07062be47c58b050c2618542b588cd148e282c2d185a5090a037c42b8f4a9f170b342fe8f870bce067c0a380c118553d2e39e8f4b0d3d215e2b582ed019604bc42b4f898e761fa27c2c847008d3e065918b25069e31f41a789d1142612841768931185e39c43db8b1303a20c443e080cf1cd6032c4ba896d1062223c424889f008e3cd6111821f05320b2a60fce7d183e3cd46938f309e6b0bb479a8f7b14e6069c68b899313223e1457f8f87161615ac7c088649f0f17f430f86589f0b3dec1768569119a3e067c086731d4d3e0e2a8805f12053e063308b149da70bb41d78ed29eff0bb47258e8b06222d8c4264f7d88de1bec73f4f7b869e34a279ac5bd069a0bb439e8f350fcd307e5918b25069e307c4e98a4f07ca0fac55c85bd14e2069c1b0844707aa2f7c6bf855f0cbd3de61a78c7c9edf3ddc56f8f6f15c216fc56a4f779ee62b7c6948ae09eeb16cc5794f6d89d2138c2b34e7d9cfa3db44148ea11ee70d3c5704ea195be3a847b7cf730e7a1fa44c98c1b1edd3dce3058e0715c229947b8c5af1dad3dbe3e08ae09d430d341768ae10f8225bc6178ea09edb207c5948b251e6225b45ea8f399e72308a7b5c1b5049d3ce630583eb157a16f453a85af1e713da63bb83ab0586110a73ece7d1326306c798881f1cb62b8273ec7e71d361f9c40f8e7c9aaf1d141628d569ecf0ed43ea4f6587663d8e38087d299b330e437c8cd917553d86165827707661f4a7afc221043e09cc1654f5d8dee1f4a6abcd570fd13c3e2028f0e9eb719b40fa869a9eb3117c285847c9eaf212c4284f558f6e2cb27a9c66f10653d460dd8ee69e9f17dc2fc82c71c753bde42a889907620bb477b4f4d876222a44598bd513161f9c69f87d30e8617dc2fc87011c753d2e3358e529e432d0c39d8f209e9334644bf4edd85da25fc462839305460e544c288ad1e8602144298b43113221dc76e856f1d6e04cc0e38ed29883310469f4cb1869a32c27a3cc41061d3d064c288ad19613bde5d98ef71e8128a63a884891452313a774c00501623ba41274f4584361dda163c2c70e021dc27a1c025004e0c4a0aac0a10eed053602c82ed02aa05341898f41872e071c1274f3f862222bc5c38c3e9e7b23ac2484f3b97922c5a774c2ed075a3ba279cce5916013cde29e84ee9e573cac2f14bf597ea34fa79ac993115a033c18881d11d4d3cce58e866316293cc671c8b289e5f174c27b85d89e5b134c2ec4f2b831e17a2794c20b06693c8e1768f229e4f0fac792c1fb1c39216e176830f072a0e4c065817b10b53c8e1d78dca9e4322541274f1f88c214f424d4f1d838e0c4278dc975170e1a7a78cc397048a1b8278bc5a501ee29ca78ac3b30fa609c41c94f1387de0fb45a14f118e0a25ca721c2f31c853c3e2018a2c96b307ec5ac87c09e1b2a6c785c60b1cb128b65168013002e005448e4f0989921742783c5ef18ea34fa782c5ef1df93c0e63a87ea9e031ecc5054eff8f662c1277ecd2b1a7d3bee0bb80b302653be614d82209def05e47704ef582b2) (ReplayFast.packedGroup 6 0x265448888a712b61ecc56d8b0514da34942b485871f19053e1f683ef07620bb44f88f0118b63b74760898512fe22b446288a517aa2ecc1878e4b0fce33b40e38743168622541278397029e02c45b38e83105e17cc7248f089dbb1ecc5234ec187621f4c37686ff1a7e3d944f88c5b1e020fb47608e3b0e861f9c4c98991115a229c2f78ef69d833c8c68c88a89ceb0ec4176884f0fd6264c4c888ad17e634fc3d98b1303a228162c38312909f29344e883e507d60fb455c8adf06c620943d98335162607cc427834d14e2069c22588ab888e0abc14482e4909f07441d88983115e22cc447898b043a34fc3e982771ec217e42fb884e8993135c45584c8932f32c453948ab91563b043058a05132e0d341a08a73157639d43078f9e9ceb22ac760834115760d345398a51142e182c1d88e5915fe186430b8e7512fe3ab65ea8edd0fd139d67b9834d14e6069c5288a1713aa0ec469f87d31eca17b437f86570a9617e45b38506932f28144558ec114a2285c4ea83b105da39d430986150b8e26144bf88ad118a2f545d98e4b07263e4c3f481c71e41171e30a861307620bb469f8f650b8e17cc2fa839516ce226c5a189971f2539d64558ec114a2285c4ea8e751db625fa73ac8ab1d82294450b89d507620bb469f87d30dfe17e476d88a915c20c3c65880c514e6069c73a817b0c3205fc1ca8aff119238cc45c8eac9ceb0ec41768ed11dc239d47c94edb87620bb44628bd5072a3e4c607817b1db528164558ec10c160fac55d8f17069a29cc7d089851cb222b457f860f11563b041a68a731f4225fc462898712b6261457081a707d62aec3f28a51142e275430583b105da396457f86171f4615a46788a050ede1bfc3808b779c763d147694a058ad2285c5288f13161624241f683ef13aa0bb42a586570bfe17ec50282691f4e13ec7d2858d1d2219c45bb4fa787da0fbc42c88ff0b5a15427d2c87305da016c27d858d01963a0c09981bb072d3e8e5288a1713aa3d3a7d0cd3f1eca0fac55d8a51142e27543058f6f0c2e3e7e72c8afe9e2f22ac7608a51142e27541d882ed1e2e22a445988c5131634fc3e98f650dfe1bb47cf8b0b0c263c1a7cfc5ed07d62aec1f68a51142e275c4ea860b0bf23dbc426861711262bfc61585a30bc6179c07e8461024600f41cb81ab049d3c5e7608ae107d62aec1d882ed17660c3c0e380c51e2e25fc7cf860f1f493e7e46282ed061e03147258ae107d62aec1f683ef14a2285c4ea8cb11d16032c53981a71c662bfc30b85691e2633c4741866f105d3c5e72583eb1576294450b89d50c160ec41768d3f0fa63c8c37f8e3b0c2e2bfc6588f169d830ec4176834f0f8225bc4ba896d17e630bc453895b17aa34fc3e98f65061a3e4c37f86ed038e308c79182ed07623d0c3f28155109a3bdc44985c71d813ae61c986c50fd122ae591834f149a274450983b105da22ac75c88a9116623145ea898b07260e543f48d3f054605ec2e38ed09d732c8c45583b1149a284c30582ed196229c42d78afd1d72396455c4eb9869e305c1d885af069e0bb418780cb19621fa46078f9f1a7e261445c8eb89f3f0d3c7bbc2ed0762398e2c3830e91570d3c4558adf07d62ae41a783b105da0c3c0628cb114e2069c7198d178b5e2bf2264cf7709ae0ec41768fa309921fac4c98991115a306c5f988a71e8634fc3e98f6507260e542f686e90dfe1bb4122812302a63e841a78a51163a213437086e5112615042f78b0b0bce187c57f85691f3d13261f283eb09920cfc1a7834d13aa285c5288abb14e60cdc06f80f715fe15a468b8993132224445f9859f091e3dea264c3eb07620bb4731830f018a34a455d84c91f4b32c457f8a73034e38ca7d1c3b105da2c8c1a78fa30fd6264c4c888ad17e60c3c2c38d3e9f470f941f58ab90b5e16f457e8e4f14e13e860a982ed07623d0c5d987c1038e29444268893049e01fc2f78ee09f3f21940dd8f9d849e0a543b44f8d86260bb40e3821b049e1ddc1cb85231df6167a7bdcd3f1eca3dbe2fc85f71c753c1e2f985f51c75132679f8f6f0ae23dec78384c89f032fcc2f78d3e9ef73c1452844c98fce1d0c5d981c71c960bb41d8830f17823c4c74580cb0bde38ec4178d3f09923dd64bf88a50ba13dbe1f68e4b05da2f041d88d171326264460d8bf3114e1f0469f87d314a217e42fb86ed1ded3cfe2d78a169e33226c4c54e6387620bb445488b3118a2f544c589790fd61f9c6768d3f0fa63d943e087370e862c7437486ff13aa285c5288e3b02a63c62719c3611cc5135e42b84d71c653a860d3865889af215c75084d71e61355e33588cc89af182c17687b1164a1ecc58b81d109ae2c042d1848513b629d41a680cf1e7d276e41281a706f2196432e87cb0a2612c429b8566906312bc22e847c89af20943d98b1703a2295c4ec89db14aa286c30582ed0c32185c3078b0d0ad23dbc1a68a75034e196432e85ed0bfe17ec2a5807104d2141c44a84d7075e3b4c45788a916fa23145ea8cf11062354c7c98667024a3b02283cb431e26355a26bc8e116ce1bec7be846f125e24dc67885070cc6199426b4f6f8ad220943d98b1705da3d2c0e889d914aa286c17683111f3a033c5a18f131f3e29d2431c8630c353db671587e89d43215c7508f318f622b8a759c6590cbe14e42b34ea190ae1ec475087b3162e)) (q (ReplayFast.packedGroup 6 0x10c0e88cc70e0a087c1118f61113a227c4498b6702a63dac1cb4e7595763dfc5394e63955e3dfc5334c918aba32426c3c5bf0b6a2bfa4edc3eb00ba0bb44c487b1157a2b8c4ed83ab10420d8c3e587b30d5e2c5c5068af303a211b43308bc91a0224bc1a68cf114ea15a44bb8b0093b71ec441083eb157a2b8c1f289db06c61f2c35785bb15e52fde30987e69787183c57c498987d60f9402e82ed1786275c5298b2915c2206c4c483ab17be18142b187230caa197c305843b034e1e8c539873717ee32c24c4c81b1576275c7bf8a73069a033c3db8989162a17f40e88b0b062215ac7a54bc387d60f941c18bc30b7a361c52b8abd15c629d44138051834e0d84225828907c205c40b6865f024215940284d87869e0eac2de8e8107d61edc40d884115b6272c53683d51b0e069c6bf8e498ac6197a6c3cbdf005600b44d989a7034e0d840904d2595b62ad47bf8a6c97870fac1f28bc30b7a276a5e1c3eb17860f9440d88410f6e2b6c4e58ab5131235fc16f844506c2316e2de8a6c9313206c42087e1185206944c44bc3869e0bb40e887c112de24c461783111cd6389a5c7c2df08912dde2b585d293b72af45718a75104e3dfa4c6c2df0f452626224892b8f2a197a283c1a7088d135e30f8f8a80bb135c0018a8b00ba141c5468c23076226445f987d30df23b1a283c9eb144e0ec4176892b0a0e26144bf88ad183623145ea8393072a3e4c3f48c0f02f61cec5a18873112a1f042648e251c3e0d441898ed314ba031406581a71c6604cc3078a828a0f182c4f589a9144e0ec41768d3f1eca17dc2fc8b67131222b473185071c3d26264648993072a3e4c607817b168524ae3f589931322306c5f98d3f0bde2a143e08e1f06a229742d781b2899306bc136824e80bb0ec41f283eb14f629fc02e836315161ecc19a8a8703e61be43e989851a1230e202eca8d00ba182c1f58a7b15161324283c3510a0d245e2d78a82909f0c4c76783968b8f3e644c344c98c160fac53d83b105da13244c288ad061e033c283c5af14ba396454144c98c160fac53d89eb1352289c7bd8617150639640a7c5bd14b901765468a8b00ba0d447a489eb144e26a47a68a5d07d629ec1d882ed1a7e1f4c7b28f7b0bde17dc2fc86f90e862a1442a87e7110a264c0a781b39506057630f8e58829f15a42c38865062601f60d981d680bb34ac4f589a9144e0ec469f87d31eca30b437f87431c761f045c78f228007135c264814f0a0e01741d882ed00fa000c05180a11dba1be46c3877880fb3d0c62d88b30df2262c3e940038762000c0e886f90fa6261460a8baa8007000c4bf8bd51845000e00183411e020d3430583b105da34fc7b285c70bee17e402f8b67120601f430c861716861d141628f93132626444ca8d09114e256c1c9829f0eee1a7c245855080fb3a4c4958ed88007213c4f88c5b07620bb403e815d13e2316c00188a9122d000e69f85f91eca17dc42a889907621f4c37685ef05da23145ea8edb07263e4c001824e922f3ddc69f407d810201f404186131da1213e39e898d02a905764c2897f115a23145ea8bb31c960e4c1ca8f930fd2071c0bd873b049e2264780808480bb053c3f2850707620bb44ed8985130e25fc60a88ad12b62f547a1805d03a21be476981551efa0b1c3b78e7f029b2d9c293846d1202154202ec2ed0762276c4c288ad1e8625fc5ea88c5130e256c4c48bc3069a0fb43df8f011dba3a4c48b86ff0e021bb4427805d0c263c4c71d889501a20534093815c80bb1efc5e189db130a261c4ad897f118a2f547808edd122e1c0437f82ed076222b47a1834d0fca182c692861700ba2dda692c3eb1d2624ac76b8e0692573a4c6928efe909f182c2f6884f1d89245e17683b1115a3d0c1a687e507da0fbc3b785271e26216448b805d0c1e24ac6c482c704363b4c5b3492b8a9e170202ec3ef07da20e4495885d05da0ec44568f430fca3d3c78989090c3615a44328fa709f601742c68e910ce2032c419405d80ba3e924edc3b10fa61be44ed4bc38fca0fb43df83b105da27c462d8f011dba276c4c2898712fe22b44ad88c517aa32c47458bb3061e392c0e380cb17861dbc37f86ed1c76184c77b4bc387da0fbc2938f1310b238ec41789170a9e3a442e0860f1d05276e1f58edd1e02316c1f2860b070634fc7bd85ed0bde185c76288250cb2067c0d287b3156a2c1457c83630bce27f40a3484f904a3a82283c14f109e29344e88a130c160ec4283834d15be29c441281a70cb2276c2f685a31a7e2bf44bf86190c2e183c756450787620bb4283898512fe22b44628bd517660c3c7258393072a1fa460781c7019605ec151885d010a20cc44c8e9e8a0f0ec41768d3f0fa617dc2fc8bc310aa2d9c4a785070e0e260c45488c517aa0e4c1ca87e9181e05ec1518b428a0f0bb40dd88ad1d220c3c0658d6a837723244c98eb8829f0ec41768e75029e1fac4c98991115a34245f988a71e8634fc3e98f6507260e5437f86f90dda054c76e883710aa2d9c43b889912023c042f78e490376093c03f8745053e1a7c28384a70aa106ee45681c703760c4c2c088649c9302040418ee90265053e73a8f491a7e17bc0a749118cd621920a7c3eb07621f4c37c8edd18b63c0437686ff1eca34fc0a7834d07da0bb42fc8f6f1e9a20dc42a874310ee22643f389931322) (ReplayFast.packedGroup 6 0x2d5c46289850fd2286460783291b9e0e5478a8d3f0fa605fc42c850502a62132057c3b107d60bcc4d089990b0e34fc655898512fe22e45ea88c5065228646078395015e04240bb85951c592cbe016802b1ce90266016802b067e0d0c73a89a680cb2cbc0328409081618b404c4d6590ca3592032c0651a0f20543fd4c8f88a61342597c065165d2ff62168658965f20543fc43bb906e23441dd4773828617ac36e83a880cb0194251c40b102a18bc3fe406593660044007800d00ca0ae4204876109461dcc2b48e9f12cd26fe5c38c8e8ee70044006800f139e3f8433487bb0f66233448e895312de341a251c9b300ca1d7415c8409057a1d844e787731fc21cdc4e58011001a003c00f89b31fb6128c4eb4773965e0044007800d0ad615a47e8406783f60d245fe87c080cb26cc033800f01321d6c2a385450a8214ec3af82670ee60194008800f001a007c4e787371fc226fa7f3c7b70e613f962008fdd878a0e824dfc011001e00344df87b712b926fe33486ed1fba26fc43288cd12b224f47f1c76f094e1a627f0c011001e00341798fe1080223d27eec031005612f2032c81500ca00347ee49a388021ff23b9c0990ebe273c0078211002200343ad801f0a82151c39b89b300ca272c4d189d7101e1dcc7eec7fd1fba10040a34773901e1ff420089b705e6128e3758669005600bc7ec8865119a3b144d58959127a0ddc34c823f0d6a08e44df82c309461dca4d1c0990a8e268c5974fe18022003c00682f305d623d44d78fdf877e0e82597c8150ff9268e04c875f0eb601a40338011001e272c4e78211001a007c2a085470e6e26cc4d18065080226dc59782f31fb63f76008800f001a17ac2b588de9fb71bac334802b005e21946788fd912b225b44d587710f820b0c19f82389fb31ce43348d0e9faf20246524fd5900e1fe27e9c1cb1d6d3f464b3863311bd3f3e31187fc9f9b0824201833a9f97373c5a14fc987e2373c3f44fc78b3a16ac4b34fc58b7226fa7e1c57f11993f0673f81d11f7f162c1884fbd8b4219727ddc34f03a2198c33f892f127233c4459857d06213ee60d3844a9f6f15942624fb583a233a667487c0972b18b45ca4fb38c5e02627d8cfab12cd3ebe332866710590b9e033802b005e08fc12182af05cd3eb64ad87709f5700b40158ee49f53053400f49ed93da0c3a7d3c80f12c93e96200880f0ff93e8e237846916b93e86678897e9f3f126c2d54f9b83a6339a7ccc7170e2a01c27c6c1fb0cd60cac07388329f1701b403587329eff1abc2624f7b891a123c5a24f77927a1a727b7c8651ed726143e94f618e161e727a7c56509853d3622e849e9e93159432f4f45919a22da7a1c93d0d353c867cd8d1e9e2f05941d34f0987460a0c1d44f0585d6198468f81fb125e2ebc5ab869b06560c9c0be8c6c9def1dbc774cbcf0f810a7e14f81b504993b861d183a7056e374a76dc93112ad3b663318f9b1aa53b5e60a88ad0cfe3b463d5830c9d9f06240d44ec788220e82762cf9b0cf93b062f385eb02e214340384b5b83962d6a75cc1f31ab133661db88458e0a1f4a235c66705de23320a6c6f90cc21cf466c846b0d3235b4422893d1a1200a4280893117e625645d587d302aa1dbc0ad8279029911ae33086f908d625644ab8c1517e619f42c287d09bd300e4760446b8e7a33643f3852f08d600e43f48eb90302198437c81550ede216447f8de90cfa2df44c387d11d8713f42a84de98a5e13ec2a84cd98e7a198437c89931322265460a8d0917e6256c5d5867d188e30e466c87d10fa605543b882790a020a640ad8dba88d71cf433086f908d61f9c4c98995182a256c6f4867c88d71cf4235815512b230544a0446b8e7a1be423584a70edd11ae01c873d0cc21be44ac895712aa30545f98bd5175619f462387d10fa61fa413c846b02b63ae4760cb671cc53ae639e86f9054a0a6c61c893b0ee13ab65ab8cf106520c9c33580e101c62d1a74fc81518413a0e0c581009cc714bc5b2c1811685276e19482a50655262e356804b098125e63348b648d23005400b803c80a301741c189db0f9a262c1ed882707620fac1f288410d2225e47408051157525e6348805d0706276c3e6898b07b6209c42083b107d60f9455a805192f2014474149798d22276c4bc805c8d2301741c189db0f9a262c1ed882710820fac1f28e9f0d222aec0288a728d233a7c02e838313b61f344c583db104e0fac1f28691141a16e45578e6314cd1a461a783830f9a1a441ed4e75834e0482731c361034e112c090828902da0f82692c613189d262e4ed83b107d60f9402e8e6312f2262c7408e7493172b6c4138d2492f30ec41f6876d05da16f465889d5142e29445708b15115222cc4bc882717aa262c2b28d3f0fa617b42fb85f90e0a195471d860b189d398e1f583e500ba3a7c7318e7595c2209c73a4e6387d60f9402e8ead0b722b544138e629d5b0d3c4ed83ed07de3ab478289b913f628dc7614ead869e276c348cd2b00ba209c42085651a7e17b432f81a7134e01343484e9f93b6017408385bd13ae294c570804d0d223a4e2dd8af09d0729cc5368e81869e3a02348c8271082159435284c50d2211e43ce87a70e6e0b7c03881a50cbe19742f6860b1a5e34fa4bcc34d07620bb445788a91166223c462898b12f234fc3e985050f8227545288af1162a)))) (q (q (ReplayFast.packedGroup 6 0x110a807c2e10f3d3fb61eb89ba9fb71bac367459b8f5a166a7e8caab15a62794565402180420ce27d8c2630dc93eae1e383c900e12db636b828f16da2d527ccc4130ec2200a394c29b0e513c163e887d50dfe0ed44264ee58a3605c40384e618aea3982760c15f02913a1e60a88ad1da21a0273ec70319a138661d883b707ea23544264e118c7a383e20587fc9c1710243fd4dd794620054009801712c5364e40e82e10f4d36062b288270cbd35fe01480270d09328e02f89510e0d28963e08b911981246e5128015002e004c48d400d801a3b02628c00d1cf91a4600686908e4f00343934c29801a3e625efc00d1d0d2dce0068e1096e3003470c408f801a023a5b7c00d1c1d0236006808c807b003401e4091801a024201fc00d007d2d960068e0a80830034020472d801a1cb25adc00d1afd2d560068c50965f00346eb49f1801a328a4efc00d1851275e0068bde939700345b94071801a01c24e1c00d16dd26ee0068b54936f00345b849af82e205941d249ab86823c124d3c60f0fcd26860b1814692e70a04132481982ce1122173c34505d636043e0429d8a4a2d920e7c46f08d22d6a032c66100ca00c405781ce80632eac4b98030839f394c5a1821d04ee2d9a057c1f9053a1a6a032c1cf006307245ae402d83960bbc188402b86be0cea010cf43066d004607f8336801f1ac43e5400d80420044007800d006226bc015835d06b626dc4a9402b806226bc010802d00560044007800d0f6a254c2de85af134e3b944b3403180620cfc03289a7165e26ea032c065015e275c19f8011001e00347d5891b1f620d3449089ab1b262592057c33f004200b40158011001e00341a7835112ca26ac4d38ee5138500c6008800f001a3f6c0108011001e003405789ab06ce3ec449080310d6a007c17388190f9502be7f689cb0022003c006900f0f6225747e887cb1f62248435780af003e277c4f889a111e93ec60108011001e00342dd85ad1f62269a7e8c011001e003440688211fa2277a807c02106c626ea620cc411765403640287faa017062c08150098c1e33b2803c77f0cb540163118176a0070bb45ee50018c2a1faa7ffc7550ff53ff61dc80cd06293fee30b8c4e9ff3067c2254ff7880e3a7a332c7470fd1119e23386650d011f662fb87d89fa3007c7f68fd09343008420887fb066a1ff415e89a09feb10443fd4ff38c1e1faa7f8c8050ff920667f689cb0022003c0068819101e25740a689de9f573eac0104fef89d21d5c36f4fed8022003c00687b31fb7254c010802b0b7a16bc4d3896712ee26ea7e5c66b0cda20ca7e3c5e31f8b151c36f4fbd90061e0c3fe4fb786c23ece07b8c369e870aec106493b92761dda78ac361034e110a771c2f111993b26106833c991706046374b638bda1f424e9c19f0cad273e39c87709387270c2db8fbd134d26ce17b856f1199008601089ba934318b47d949998bde1f52480c2610751237e44181d691a714bc34c48cf857e108245ac8b50651215e130841307510ef60e68ee282ef20443fc4031806200ac3598fb682331fac607886281330f8c1d140658b62270a010c011001e003401089d702ee00844eb806513be0044006800f013224843d989cb015e3c547d440af8022003c00686af1f5102662dd80af134d01a60fd8f42805f208c7644021813200b4008800f001a00bc01089af077e0c741b689b6804326cc03289df01320044007800d191623e408c89cb077a25741a282eb006200bc3e0897512da2e1c5ea8b5700421a5c0fd832b00d21cf44e986a51f8901a606f8011001e00343f3869f0c1612147e3402185d60d143e0896d17aa2d5c7f5896f17e626844cc8011001e008400686e90fa21f4c2f685f70bde17e41db884d11be215c4e9870b139e01a46e7874d8e9a2162034c9a11332004403487e90fce0fc430588590bc6147c2774857934200845b389010f8225b45ea8b571fd625d44ad88571dee3f6c293855090af26844cc8fca877b0044007800d11f2215c08cc3830232234c46781d1068a0bac3e0896f126230bc188830d02ae0ef413e8d1e91a707441a282eb133200843e0896f126230bc188830d11a62d8c7da48d382ae26844cc802104fa0ef446988550a061a045b1c6670cca2d8a08cc1d1068a0bac3e0896f185e0c4406781189fd70fcc194817f0fd53f0628087d082333f0408c4fe9816204c208cc3451682274c4d381a7104e04627e0c34503a20bac3e0896f185e0c3449887cf1f813f2e3a18fca9ec70edc7b14fe187e6038c1944fdb9342266401087e70fd21dbc0c083f10a9a153c5b44fd1829a272a78ac03100563eda645c011001e00347de89b78b7a246a468c3bd106e234242bc7b71395165640e8c8a813301944db80990b2a3c544d3885713563ef61ba8b2e90af0034007801112ba3c544d389530f72069c40f821310ae0466018802d00560044007800d0b5e16e408c8fbd12cd215e008800f001a247442b89de9f7b24842b28fbd09793c56008800f001a16f44a94595801a003c008809902ef1ec44ae40af86f22cba04cc9b700ca26cc04c89af015e1ed44eb40af936601944ef80af067e0d2c59789a6821317dc3e840af98260fac1798011001e00345ea8b5714320ca4305859501be16944b3409993be0fac17989a1133200841d88099015e0c3c45488ad17aa) (q (ReplayFast.packedGroup 6 0x2a5450c8a93152e0d8c19a82b5055e11142258169138542a65ea8da2a14f1d1c5504f9b8f6a1ec455385ef0f662a7c3e88cb713321ba437c8aa107562a8c37082ad0f3e2a5c3e3844492671ed47cd893315522034316862f0ff628b42048a9692671ed43d88aa70f662a7c0a68aa321523e6c3da87b1154e1ecc54f814d1546208485390ab215a1e743748933145a06548574933829a2a8c85386610a86188454e85ef0b5a1f4454c89851266426a857c0610f6a1ecc54f860b1f361ec4553814d1546208485390ab05161ba43308569031218940c78a9d0bde1f44848897f17aa229432f87eb0ba63b941c783a3152942b63da87b1154e1ecc54f814d15460b6454b50ab8f4a42a635790a4a14f1594852c5ad15313e6e2a387370c161ed42b487b1154e28ac4d687b3153e27bc33090a5155218bc31187f7214e28b454e8aa305721d842f786f9154235244bf88a51c5e174c7cd8a94a14b1ed43d98a9f0cc21cdc3d88aa7029a2a8c3f38821132630546848699090a122c54c86af0aca1f2c25d84c3214a11941ee867d18161ba455087a70eb21b9413f823305c5429e2a3862f0eba28b2852c3790b62297a649c3791925428e03086af0aca00bc32a837906ee0134850cf7f09861174650509f88da42762458d6ca1371abc25d5099857e1ed484bc75b145a102c54b5095952a0bcc54950938a1a13ba848cfa10fa1423e5668ac914fa28cc55589f71355423656481d114f9422e2f585e302ca051a844cacd0df22b22843c0c1028d414e03087fd20a61fe2842c6f915b5420e03080130d214206330867ca0ff03c406e8120a0fb03d42d2507b9d9a348a83cc20906692d56030826116a941de20b9070a0eb18ec839c75f0ff141c63b087faa0df0de4223506b857e1d9a834c63b20cb125c2d150458f62203482c8b01208a41943fc82bf20d2418429d906aa0db1ad425d506b8b6229d432e81a715c541a63d8906788162b8a832c7b10c5a0654830840915c5417e2d68af2a08b1ec482c8b010ad220343d98b170cc21ed455387bf0ff61ff4316862f0c464124586905f208a0bac830875d0ec22c9458f86eb1bfa21845798b7d1a3e2a3c6fc90638b6229d2830c061002a005c009895ca0bf01843d88b010f660cd419e83670f8e0da40268a75142216d400d8af320bb127c82dc4c1098614442405059901a415682a8c20a0af1ba436f8a08a0ab018431485a50ff2168c829c1911739414640687f8a09f15142d1504d8096090a825c04b0481412615e8bdea02703fc2d24bdf80c22f7a7cdc1230751262617f898880a30bfc02840038426000a02ec7e300b91d963798f9a8ec71d8c04b876493131f8c4c44e1987723862028c21300a1000e3f18002839f009c0e74f7b80723dea02ec2ff00b9394e01b8e5289b313648094fb5869e3ed27edc6631fb538362a38e0c99bf19a466f429d81460a72731c0391cc53f361af8fcc9ea309c47a84eb5856a3ad24b9c1bf12e53a0e0608e82a08f018400a8013002e2592805c0c12015411655e87b1157530ce0308c3297bf00545ef5043930a1f5279ec73f1e794106179832aa07f0d5c2038334a07b0fac70e502381fa0082063c0c70621022e394808a9e9b104419a4bf181ee0d6c19c404380862fc467d4f2f8036051a72fc3b113d935860678343061d34661d887d299ef06fc0f54bb9977212f25bdc0f71885296e13186e094af2134529ce651199293e1038334948b0844520c01901b926ae37c89aa947b17841d14a39803a120251ac2eb065528c62038ca893c71d4c3f482a5015521161d98844933f0bac5bd48bd9a161fb2420c3ab106b34cc3f448179efe3d3426140ab8cc21a6a053c1f10385029637e884c8137090c12081bd03dd022e3a28776811317d42f98b66810f00640a34063a06e3d8c5b4406180c228e46b08a5700c6296c40b80ab014e0294044808701162104412882714a6293c2d790230b72290432b8cf7147a25dc3058a45146217bc2b5809b117a3464482409b93c6026c0448087133e022c19f836d0f8228b44b7896d05d62fcc4638bd516ae3fac3ea8f630ba21f9c41a83b91cbd22f605580a7014a048408f80c50b4222f42c640619472358452b806314b6205c05580a7014a0224043808b0bee40f43e8898512fe306c5ea88a51082209452985af2046290432b8cf712ee182c5228a310fd615ac79787c114320f94091833f146a2d3c030503d9ac2295c51c86ff149e209c420503b8bf21f52030c0a7014a0184090811f017a0372031c841101a294c2d780ab014e290403186290cad40ce2e887d1098e40ca81cc1c1075140de3a2903587e21fa267ec7010fa609d43b84a498ea61fa240bccfd14a6205c3d98a48a0671ba436f48179082208440b8a4ea0631be480e501fa03e25ba817c5250a661dba6b0cd61108140b63058656a05713ac2f150298ed21b8267bc0ab014e195c30f8cf6a04f0cf41168336a04b05141d350238b5e018a810c6ef0cfd32be37c8caea03f2fcc80ec5ef0fa1205e40b880d14ae053452d501b828a17a280cc34117b93c761778f1c906b0fc43a287ec85fb20d417e50178242047c05e8104a02b130c7a684c4911302144448202a0271c5423b90118dbe1514231422587f608940b08b4e844b1eec03583fb06ae0c7419a83a1074607040af81eb044a) (ReplayFast.packedGroup 6 0x12c54f82390e7a19840e28b4d1326305443290e78af61a02872c2a721c22a92871c2a7154a090402590e18b722a62787ca5f06962a5c7878a92a1bf0d2c54950dd831a179a0bbc1770c5a434c54b4177a1c6434c87190df15260a9c5528b3121ba0a9c55281770f6e2a7c3e08975170e198439b8699090a4382871c1771faa0a9c552854521c316bc86550df8832105c51650dd9faa05de0bb8407152d42c62d78a9a82ef2a4c0bb87f9102a2a5a2e4c2a70b5e2a920bbc2a7154a05dc5518aa70e6e0afc3f98a97081610045168a950a761d7c2a082f3154217244b790dc8b9319a43768bf3128e25846a486cf0b9217b485850dd8f820d2c52f9097834e19720bbc177057e425a7f4c5d70ba205ec7f450db8eb61fe286cc6b30f4d435e02584bca1a7102c2048a2ca17f1ff4859c645089124ae03090b3217e434c3f089df034a24ac22650d380c22d6c32290d185be113285fd0b3217e01844ef87db034a196c3ca844ca17f018485982a7154a1f845ad82df217e1132859c2a7154a42cc85fc1a7217316f452f50b380c2275c2b187df0cbd41b6313862b145927d603087db131a2d6a499c0610f3e1e7416f856316b6275c3f047c58322030a153c061054e1ed44fa8aa3126641b455087b1154e1ecc54f88210f8a2a6435785650f96195432e816b165e1e743d390b90eae28b40ce8817902e38de030823300991f163da82a70b5a2a6a153c7b520da2a8449989f5154631cc55487b3153e19843d88aa7145626b44f790bf0d5e16942d180df092e12543e28e37216628b40ba80ff031603ec0c88a9307522d9454a81ab054d42ce3da89f515461abc49985a3092e12543e28e37216543362ff85e6a16701843da893313ea2a8c8368aa10eb21b8459786e70b46125c24a870f09da17fc2f3815f219938de49985a50f6a41b455089f5154638dc8688a2d04c2097c1568a95123a03f40608a9305e642cc36d88210f3d434649985a501be1ed48368aa113ea2a8c6398aa90f662a7c33087b1154e28ac4d689ef02ea03fc0c580fb15262d940d58263152a0a9e1f582f3054e17b42f785e715390a9e3e89091130a25fc2b7856d11722f54419832f0fd2303c153885ca1671ed449987b3153e19843d88aa7216617ac86990909c6f24cc2d287b520da2a844fa8aa318e62aa43d88aa70f662a7c39b90b90dba28b485980ff01f61f445498b6512fe098c5ea8b4d15291f1649985a3092a125c2d287b520da2a844fa8aa318e62aa43d98a9f0cc21ec455386e90f8a1b7c3728737217228b407f818b01f62a4c2f58b65153a098c2b58a951c6e2d323e2c7b513ea2a8c35790d10f8a20843e550d19266168c24b85a501be1ed48368aa113ea2a8c6398aa90f622a9c3d98a9f0e6e42e436e8a2d01fe062c0c88a9307522a541f582f3169a264c45c8329067e00bc54b47c580c21ed48368aa10dd21b843d98a9f0f622a9c38287031266168c24a84970b4a27d455186af18e62aa43308a2b135a27bc19f87c50f3a1e7c2b082ad04fe13b40388a2d029604dc07f80fb032221340068a9316ca0e8c0d58a951cca0fac17988cd17d542fe85f86e921a143564c88b4ca1a715ac54e50d18f6a1ecc54f8a9920da2a8449989f515461ec455385a50b463c7c36f90b90eae28b407a85bb14bd42fe3da87b3153e2a64236866112661ec4553867d16fa261c2d187d11e3e42ca85ec3eb05e60cba85dc7c30ca927d685d87b50f622a9c3d98a9f0df224cc8368aa1145626b439b90b9217a2aa43af8a2d0cc205d48688a9321a61ff485f8415152a27d41798caf130a261c84884691a12256c2b780ab0d321dbc2918b46a1a71ed485e880d155143464998419218b20343fe50bd8f6a1ec455387b3029a2a7a499c7b520da2a843d88aa70f662a7c49990bd21731d843ac8aa9216f053455150ab8326065419b4f9b84fe0b8a499d0bd0f6a1ec455387b3153e42dc37c8aa30dd2431485c8aa90c1641b4550893310422a6c855861f13222a745f98f9aa19f018432481a5165e1e8a85bc7b50f622a9c85c8aa9216e182c8368aa10fa225fc5ea87eb07ca42f48558825152d43261048ca8826302dc09850c5832a1ed48368aa10dbe1b8429f82b71459426612286d0a0db431485c87b520da2a8c862880b173642643fe50c58f6a41b455190c9218943364108be6a18b43143da8aa90f622a9c3d98a9f0dde198c54c846d0e8e19f44978b7d173e261c5d184c721661f42865c5a31535432641090c50f66428c54b50c788da35b2862c7b515521d1c86250bd8f6a24cc85e8a9b0c4e28b2862d0b70c161ed43d88aa70f6634bc54f50c387d6430646689910fdd34be6978cb6a16f1ed43d890b7154d42f63da89330c562a6a836c6c10eda42ec3b190b921761cdc3b687b50f622a9c3d98a9f0dde198c36090bd101a1ff485f8cb7130a261c60a8d0912b63e4454c906b0a8a14ec60680ab195e1dc410a846520d942fe15f87b50f622a9c2f685ef21662a742a085e7031a28b285ec6c121761db43b1506da0da29e285dc7b30f6a2a7c3d88aa7029a2aa482887b50f622a9c3d98a9f029a2aa485cc7b520b224cc54d50b78bde24cc54e861f153542d62a18c32a1671ed43d88aa70bda17bc858c5e3153942be8538aa8a15b018427584e3027a05140388b6d011d42ae03087b516aa))) (q (q (ReplayFast.packedGroup 6 0x420a8cfc50908c5467604980950ecd466e17d8cf0a333078c18e519781ea420a71ac1271c69465640987faa32703bc1c05191883218bc401518f831e0ea4618828304cd46361d88d191e320e528c5c0f70b5230843fc84191739462607b918786c20cea806c75d201946161d88dc6a307082419e5181882e106400b517f84120cea8bec62d1fa945ee16a823881f3106407c833ca2f313ac36f51778b7a16e4533516fa2d645ba8bac3fb074545ce4eb87e0a2e30ac43d1516f832a151c15f916d8026005c496516b8a8e065415f8014a2d303f42d55167880a30cc1ab840321060ce28b2c7a50f3a0a2c17151639106214284cd099074145860b481a8a2bf005c009801512cd3aae2f68eaaa2bb1d7c401515b86b241e28acc06d02ce159c32b515795d62bcc6638aeca2ab0a1c1725153941a047a8a8c4111005032631280c8a29f1d6416b87a0a29b0dd40d3811aa2970abc172474d8e9e1d328a4c361186d450e3e085af067e16e457c8aeb22862a1c1a48ab515b6451e5f880f71c9a36cc8a2cc811865450e19f8adb009632540d380f51bca03648a182d505b6420c03884970c4e156425e85170cad450e0258c9501e2069c6f280d9228a25dc55a80df047207cc8a18443077e42f4564514583c6076c03888fd0abe125423984bca287012c64a80f521c630ca8a0c7c10b5e0d141a88af9156a44fe0ae8a6ca27b17bc2eb513b8f321e2c149513987a20f3c038513783e607ec5f88ab4a26b179c2f1813d09c601c2899c36906ce0132898c3cb1ba944be532834b15593b3e32f8ecf0ca944b60ce841901e6065a783c747107a3352044c96f12da2fcc5ea8f9301123c1c3a18bf69e0f0fbc7b28f0710b23c12044c96d17aa3e4c4b78bf31eca1fac607861510b22d0c0448f04a257097c00a51298cd22cf2751c7c11d460e4a893c2070d7d44963cb8658a2470f0c1e08070a2430f341e58070a23f132c5b4511d8e722bf288dc3fb06694466245860f15d1445e12b83a0a22b1d5c3ac80129fdb1b7c37282b90eae3bc2030c0611fd92db60308b6c9dcb01847724fd780c23f5a006c061001931460308c508d230184348472780c21c9a614c06118512dce0308b7296e301845b84b6f80c22dba00ac0610029004e0308012802f018400b472d80c21cb25adc06116b52cbe0308b2e93e301844f849df80c2277a652c0611949275e03089d6939701844e5404d80c20132027c061009d2e760308b9c80e3018403849c380c2270a4ddc061137526de03089b6a22709f41dd5111a21e2c5c3d88b14a21f1edc3d98b28a21b0a9c55287bb1629442e2b6856f168d44262dc85bd15ce29a402581a706ea405a883c06107420e8c12d813d00e1441618683110d02055c2818850a207074c5d5827d061940863319020a2030a340f750ff86ca393287ec81118413bbe03080171ddd35c603086370c7235c287dc7fb20920cf287ccbaf16ae332c87bc7ab065543d632c865d0a26159a7d5c0611f5543ce148828f063943c603089bb0dc1401e3be90069de3018400b8ef0a1db15042f58bcd0bc605946fb4101817a04026edc41307420ae44014c31832a376a49cc34103f619840e88681125e24e45d78b57108622cc055869d064e0cac057821d061a0c44298817d04ea055c42c8c3084cb1b9436f82b904c923d603080150026005c47a50e5856e0992007c3771046003a865c09704c213c2273c53d08c213b2092c01d09ce099a064c06109c601c42ff81370bcd02ee5b3882f0192049405d508781fa0cf27f9c1dd1c2537de0c590868f2319643c8865698ab439462a853f0a7a432c8728c551e1e25b45ea817715520f947f98a9d09d243b262acc551e1e25b45ea817715520f943f487370dbe43b262acf0f12da2f540bb8aa907ca43c462a8a9d1fe61fac6cd8a9a98ab37dc3ed8f0f12da2f540bb8aa907ca31542f150f19bee1f6c37487b7153e4394787896d17aa25bc498817715520f942a185e3153a3fcc54d8497153219845b04df79e1e25b45ea817715520f948768aa71e1e25bc5f98177155243c437487d10bda25b45ea83e50fd6182c87290f31bee2a72879caa71e1e25bc5f990f10dd24072878c17715523c3c4b68bd507ca1fac30587e90e6e43948788aa10dbe13a429e8a9d1fe6432a878c17715523c3c4b68bd507ca1992877c19521b9439687285c98b922a6a876c665154143a609e83a6a1cb4394516819520d94396787896d17aa05dc55483e5057e0adc3328aa10dc243940bb8aa91e1e25b45ea83e50cca2a843858c23154543960bb8aa91e1e25b45ea83e50cca2a844ba8b87054e2a7c3de870d15461cf461f87ed090a366a787c2a7154a3c3c3e0506d83221692787c2a7154a43847878095012e05dc8368421054e43b4552506d854e2a9478790e914be025c04a833f21de387c87290f11532125c83685a2a1e30a9c2dc8aa4a1df0a9c55290e1054e2a9478790eda1d2297c85890eb81ee3202874c5b70b7e2a6c54c90e38c4e4192787c2a7154a3c3c19f82a7154a438c0ca8191030e169408f8a9b0b662a640258e251b66387a871c33f054e2a945168c3321c60ce407b90b0a1c70ac419f82a7154a05dc5548a931c3e2cc41fe8a9521c64384825c6b3209543965528a9b0b66069c54c804b202d438e19f8aa321c64394179833f0d5a) (ReplayFast.packedGroup 6 0x1ac423f8483141a005c03785e90bc618c42a3860b0f861e8c171843107f61ed421591b71ade476c08b91f321f1486e51083dd24220f94232921b24ca11948e2860b0c42005c0098eef1bae11fc8f486b306923bc290dc3dd24220fec90d52658bc6182c310916d247f005c009892911fa307c00f521ba38a18848234a2187ba4844257846508222d446eb80170026420c830847f125223f45e686ef22be28844978baf0b5e3bbc35786b5003e3bc490ac1fb12f133064f4838307ba029c1f28465057e0ff420982b7056210342f485e3028a0e6c09e860b011e33043f087b11c7e206c30f8b74a3a32ccc5704cc1a48611948e8847300e20a4c0e2921519821ad491f4cc18c16187c66052158d5e486a8e8c60b242a187c66087b523a1498e5908b271a722c0c57a892f175e37ea660cae516ea1fac4c98c15198216bc79952158f461f0c30f921d240716bc8fac5b915cd47a690a8d390fd6264c60d87c123d127a690183dd242247d48e689e8a4b317a44f4c017002627a42405253903a1e8a901d2030f620f742f492030bc6494c30582b1057e490c1f2846524b2187c71f8b75a4c21fac4c98c15198216bc58a8b1d16ea2c8a930cb0324bf16bc595525990361e8a929c09308121fd490cc7e10f7235f40b18f2f0901480e04983dd0bd249142f1860b07ca119492c86232406100c90c923d8d6a48f290cc093248a12e415882bb24860f94232861f24a61ae490c81c5047147de59591f71551494e2179252a49702fc904520387ba17a42f186230126491430582b105760f94232924b0d6a38fc91a87eb1326264460a8bf324a2480c153524b883a0f742f49245097212bc1f284650d72492c3de525d98c2226c3d7525b85e615a47ec52598126491425c82b105760afc92184650f461abc9109258a4ab030492a8e82a4b30f943fa921d0c16107457287eb0c3e192c4c98c1b0f820cfc19c92578182040c92ad2090241494e216865ea4a32c5c58f8b751649493e50487d2a49b0534591524b86b208e40e2924b0c3e4862925c5a3242d49262d78b00a48f16e45764d399a722cb2922c47f0906006c4f45243896e1444241522f8a221e8a1efc06d00de0f7a257c4af08ba11fa8e8ce3f245e1ac49218b17165a2c7c59287eb0dd64742921ca0915ca1fac4c98c150cfa2b6a917d1db15ca1fac9178993182a47c20efc1df052548d65728403245547de58c8b21164e2afc1a28a24a39f282491a8b16814f473c00e91f7014e1a3c5b59243002a050c0ca85e510fe138c131847b0dc21a943b452438576490612e81c296d7104c20a8014814f47dc8e7801d07ca119424083dd08fe01b40378fb10972178c0ca801518660974209840d16d61ad4357923f0f72029a91fc60b247b38fc915922f0fd6264c60a867d141248d658f86eb16492dae0ca8015081a104c1fe825d1866182c7d8801907ca2dac3dc80dd038607140f882310c3e041408e8ae5246a48dc91dcaff247316c45395237a25e1f0291ace3f12de25b44988bd50d0238f43f6523387361f82918c39b0bd12dae1f28fb116d6486a917ca8716222ad4916c6651a162792915ca91165a2c845938abf1a7207ec4978baf12f1485e572921715ad47de34591f6a4530afc913c2b70dc148960018aa4a4472a445958aa9069e2a445958b59157d47de00e848107ba01b48fb52199c7e487490f9218a443209c3d1521f8c161a044978bd50fd646ba90ed1e71655486e71f860b0c3e4864340892f17aa1fac572521995f22c6490bc5af23cd48564978b7d17aa25d43f592138f822caa8fbd1f7242306540c685e4a3ef00648fb520f8832105c00a520d95a6482e564814d159948260b08146a40f2f54332520585da3182901ca091a3229f473f8ac882cf047408f816701b94806334869aa3ff15a457e51fd96522c9458f8a8f157a1ce48fdc66900cd47e625785a2a3ef051c2f451f587ba17a287ccaf515222c845968b1916062afc53b848b181607ec072834721f224ba8f9d1f313261faa8f9cc151a1247c48f74ce19326305468491ef23e22bcc5808ce1163d47c671f91eaa3df2c4457c8aeb23db122c66f51eb8d02302c55081d1151147a658e8b1518162ca2215c42f08561e8a8f3cb1d162a2ca43328c4d1815479671e87e8a3c7204432a51e18d5e1a8c23f51df965a2cac5488b191c063ed455451dd83f63c1a8edcb17143629545478abd154e24e61758938a3b3296450f8a9116322aa44d58abea3af2c9c7838b1aa3ab083c0e14e3f8cc238fa8e9cb2d1e0e2c7a8e7c68b239d4746626867ca39f0f748e6c6210bc5472e5928b2d163e307c58b4cc195f22bf46608afa96932d240e151c995362a942d98a98a38f0bac5ac51c587ba178a8e1c68b09013ab619f83450672375a73ccead19e20fc473c51c1968e0c9a7d4cfa911f946fe28d86dea37b01c42718b6ea37706440c583a8a3730aec21051b78316030408251b580da01bc1f051b3904e425a8d8c9bf015546be2d7861f160546b60fc874b0d3546a641381a706da46a42268c6305b20b7c8d586590cba2f9c2b18a0d00e205bc09051ab8c56189c8b651a986da069c4139139079e158c724865d1dca18ac313916d05b2112c8b787a2a2db00548b64e49904e39228d3c5110a2e197a83dc66920f5469616a91a38806112a8d0c7570eb2)) (q (ReplayFast.packedGroup 6 0x2d5c2cd869c87bf1194312862125ee182c1ef8b15163a2ca4605874718bd0f7e2328ca10c4a188497b887f090217a4037806d0c1635e46fb924b259e00640f583df104e0b643d1873720921f9c608833a87bf0f7c97cd0a9067e0c747124c1193260cfc60850a98f822b74854896ca5ef38fc8b68d3916fa261c5968b211632477c5728cc706ae209c16c8d9ca5eb29a42d98a66a5c72b3c58a8b1d16522aec3778a19189a28728f4d1e90f824bac4b7893125c54bce6fb85e8a5e34b84605834915114bbe8d78b2aa43b48749768e170f814bb64b7896d12622f5497292e30fd54bae56883eb15794b8e97083eb25c54ba658c8b21165a34e459f8cb6a5cf12dc32a52e595a22c7c55e874716994b8e9718ac8a5c34b8455a52e398162b2a970cab71c2a287296fcca1238911f67ac847d0a2e178a90ecacf15760fac90e52dd83a22a9a960c47f096e4b0296dc2d90f454b3e0098146a583188c408921f994219528f2cbdf21060cf2706c3dd18f7188c2f14b3b95b632dc56e40a78d16029a174c73d0e8e2c6a053cc7b25822cec90f845d08be383405385170bda119424192430d5e1ad417487630f624b3c1f2840d23c94b3e00b922b8c4215228f2d22b239e38fc8f29211127a4a2a174c01d0826100496782e90bd605941cf839b00e20a4c3da81eca5b31a8c357847c9c1b1a2c70652d7856e0ac414952d595e2485e2d68afe9e071bb456f4e0d98f64b047818b3b88be1b949148b3b073e17ac0ca8e0c9e07029c2fe8c7b2582487c05385170906490c90b845d08be17b41f28465239e3c0c2ff807125aa38fc8f29211164a2cb44c88c22a3972c5458e866323954b562f5839b073e104c96180170a921cdc35c8e3f0f7a078c14982c3239e4b44969caf90b5e2c52968c67d16fa24c44c389570ee22c9465b8b1a9e073c0c967c4130c6e005a966cab5068a2a7a965c25b0dc9485e90b85fd014d485e63d92c108be117492192cb07ca119496685eb073e2d7c2d1921723664b3a49ac93513c94b3e954921ca59b31ec960845f08ba490c96580a70a2e120c23281951e0648a459d8757002d3c0e0ca86211e06005a965c413082a005c31b875b0a91351658c8b271a8a2cb2964c6a70d6611f290fc195243d3a5674a8af8a58f2a248e38ab6a4472afc55482eb24454b1631992c3173a1fe2961c6330b454b0605392bf8d16328295ed22904b61b8437284e90ed14aee0c89082a52f2cac58e8a8d16464a5c55d4c7b8d1631ea95cd27f16054a9694e92a4a56f2b3c69f8aa4a56b0d245ac52b395222aa46588a76a55f17fc0385275a55e49d43e852b18ad22c02957cd3f154635245505235812a48d260cc747069e3062956c2bf0ff110be216842f0cb94aae0e1808ea55316f42d78a68a12f205484b51d985e63f62706c547002d31ee63d80a723b2176c94d8195194200747068016a54f2c5433091caa54b34fc78c8392a53b0ec454b4f259172306c3e08acf151a3c9455d5171857e45c291ac097084548468e79210a43f02540c6887f0bd5472e58a8b29195e2c8a63dc0a70bfa029c28b84831942490c1ee8465253a47640ca92650c1617b41f28f030d5e1ad491a8e3f254a2c9463d92509e07182c1f28f03162e2c7c5968b292396198c3598a8f1e0e47a410b921e9e070ac415f860b0bda0f9430f86430f46473c3e88f0324c1476605383dd1942006c8ec85eaa54b473c1f291e59c7e4792950cb010b5e2ca28f2c7d1130a25fc60a8bd51a7219f48f2529d8036476431185eaa42324c45f987d124a147660b2818d028d029e34580a6822f476459340a7a53a045c05383dd2422406c2f192a10dbe1fdc2a3801708fe0244951861f25254a8e3578768a5430afc59d808ea53b1a2c94e529980264a6294ec117014e4a72926cb1516564934594529f956a0d2c536529d87ba484494d92591c1a178a92cc3dd24b14a6e15f86de822f1a2c08b52998122254c2d9861f22bd4a5e90a92959a161992949c9530b5e259a934cb8324d2178a948c0130a7e406a8c2cacf163a2ca4591918515494a3e595923d0f814a3657a85b316054a2e58f8abd13ca2a3a6b4c3411ad1496e5518a9515262a8492d8a78a31b0bb48c64fd19fa229f2944c621250f16bc8af5225959e2cac9128a8c97fb10bc5fe51f38b4a47cc2d1528592de25b45f98bd50fd22b4c5908b27230a2aa2941cacf154a0bb41ca528195a22cb402e8aa6a4ff2b1402e8a9aa4fb2bd493dc5ad160549e65958b1d15e22bfc332848b24ef342c66f527595961bb4566527396421bb4593527195ae2b546fd8adea4df2b3c58e8aff154a0bb42b48e2b8cd238ac332526d8cca2b72935c097083549a643f845f012142368468a94a4cf264c91fcc151a1219f48f7523d957e0d14554523185da2314630521b8b46420c8f9c0fd09320102660c0c1020527a63a38b1e8feb2b2c5648acf144a2b3208bc3dd13d2045c51087c313d20f7408b8cc1014e11948f985e314421fd430592110c3e188491f9260a3e727a41ee81171036288691887e0822f33044f483dd2422029c1f28a212436045c8e291f324ca182c232923d08fd47ce90d91c507ba48448f992658c42005a8f9c3dd08fe1ad487cc5e9028a1f1c01e8020885725747d4892c822f029c4f48cc1243628841c183dd2422490c1f284650d5e) (ReplayFast.packedGroup 6 0x7443a38a88a7332c645908cdb165947ae3458c7b0f79471611a83df27321a2c63d80a708ca11f49c586b304ae0e841e583c115c2396c4b789311c7e2b6c8f592dd0d0108d634583df273231ec05391c51cf63cac11a83a11b5e25a43109240846b0f7c0538c7b0d164e6470691c51cf617a435b8f2b073a12e43b182350d714e8e10383350462070a11ac0190c42187c00a91e5040a46dc160823502ce24d29d0c3a104ba188400a539f85d21f9a9cec75d10264b6a706c68b1c194e6e58e8b2919b62c529ccc3df18f6029c934860b1cf6406c4a9891d12524e5c9cc83df0c4649a29c5c5e30bce142c09e8070a24f095c9ca83a103e6449c1d583c127363a5e8e887c112ea2e1c74b82e927153a5e5908e9724014e6e58e8b2326ca2ca29ccce5112594e5e01e803f067e0d1419d8962a387178c28591c2980733b439d8c02a72b095c0e14ba18dda2e846e34e878ffa1fec31b8e130ecd346e0e88f730e8e3a1c68d5393844e0b0296ed2dd151d3a5e74b8ae4a723209c32a538f928e1b429c6cae11c4a1f044ba8b872717480456e538984c60ea29c3cc2d12594e1656d93838dde2b7263dd2bf18f54e0600a8205248131ee3da8c7aa6ff2fcc9274cdb99b6302a973c0152482384c15787a2a5270054105924098f71a2c240806f07be490c23f80a725e6406c232935918f61acc8f1929325ce38fc0e281eb037e0e841df92d315ca1a044978bd50bc6182c9bed34f0fcd4b9e1ef80a725e6406c345848126b231ec23f924323c64a4c036937d1b02209c1df81a725ce0e8406d8621063a110491082b90ed54df69ac937ba6962b829bcc9e316d14a4e7d8929298f70f7c97993790d161ee4257924320361ae463d842b1f62076c3b1922b26ed4de60a186250bc94dde92082051f514dd62d78af89a6f34dc6e35241a48200528f1c62323c54dce3aa91bca6e33ec4048936f8dbe4c5c3b453659b8e26146848978966b2cd455d52f38d160f721efc3df0f624bca9b1c05d153d4bce9b883df0d1611fc35a86af090201b41ee924319424d8c053846526ca209432f81a725e64dbc9b6cc5f26da4dac84752f386c64bca9b2d37107be1a2c23f86b50d5e4d8c9b252f3a5e60cda9b8c7b507bd4b864c2897f182a34245ea92e1169a3f429b7cb1915a62cb45938abf0cc21be417993591d623b129b6cc5f15a22c945478aa7157a4bac0fd873d169a0d04686536b80ba2a8c53c8a5f152607ec39e834707d634345a653698e7a1a7a9b3ca79176a2a4a9b2cae51582017454b4d15a62e3f1c68a508fa11e2a52620c1d118814d8e05383df1f9f20347e743df8d160f7a9b0c34f18594d7e2d78ac4a6bb4a745604f038fa23c0c56e535b930a306c3e0891706922ab29acc61f0bc54d5e74d87e6a5cb4a2c68592e4a6ab039472153539a162d325accacb15122d6455b52f58f36112a46dc7470cd2337c66a87e700720a94297818110a6249c46d861b07ea319c54080511531361e97a8d870b6e2b9a9a8c05115494d3e3a38adca69b2f7c841833aa6771bb43b84e019c024cec565534b8b5e2b5a9a4cacd00ba2a8a9a3cacb00ba2a829a2c0c100794d0e91285af25714cfe0c9933ea6834a34595533f8316179299ed3110fcd4cee6768acca5334a64490533780ba4cda99cc3b1266f2d345494fc789d23f1a99ac25526670b441494b5985e60d245ac5331a2564aaa997d12b038500ae01e803f00553f162748fc4a65b0a241f05309812a4c2431a85e6a657473431293090bcd473627491cca5571b8482492ab0ed14ca61c98179026509de3bb82770edd4c9e1cb83950542093a992c48b0d3d4c8e5e089ac9bbb058c6ee532195be4a7498fcdc715b94c762458cca903305b440c531ba2c60752976c2f3157521fe17988cc87bf32841ef80951e5621fc27191c287bf4bb41ef5319817a00f2976cca107ba4bb42f143df99420f7c0538465238a182c31186210c3e21fc2f48b758d7238fc8f2926116ea4c641f58ac91596307c5665319956a2adc60f8ab8a62f1b7c15c86e4a62b0d141a88a60a6272b245a68ab4a6231cf455c8a1915993ea60098fa89a8b2c643308d449f53418400a8fa922d94c3e12a930f011d4bb6650848107ba01b403792eca61f08140e1530d95722a8c1a2830e9a9f004c830801511fa353c00f530b83b2070a984c0930ed234e2983cacd1a7e2a8a982c76104aa1b82981c1410119479698091e4967f2cfc68c530184120cd419e836519814bfe55a814d15714bf60a68adea5bf0b5422552598d6611fa1efcca125be0f7c97e87590eae496297ed09507bd4bee1d8839696b30fac5ac52f7a2561b82978c2590dc94bb62f48d790032099296fc3dd1e554b0679584e31a724aa631285e69a7304dc0a08d3900e1464e19e8335232600f290ec1fb236148667128c2c97232e445e4459b8bc6166c2f4509587ba1b7a69cce8f0119317e5d4909498230cdc19a803d0416420a1efc3df1942471423f84b707ba17a40c7881b0c3e197c90c81a7126b4aa491d459b831e492a1efd2c1014e119496f860b0c4a187c23f84b9096e1acc1ef859b18222c5458e8a8d16522aec49a8c0a9823166c97691e9243a388419f9017034e38145718993182a22e497891428b3738fc58c8ad316562c0c5968d391c062a4455f82f3125e07ec1a48ec5175e))))) (q (q (q (ReplayFast.packedGroup 6 0x57c3e1865e9b3b38fc91f4b918c42189400b447da4e22b7223bc2b5066907b611a845f1e56188400b83df014e12dc7e7861f0bd204f423e860b08ca07b423b86b50d56473c71f927d24ce4e7a23bcfcf0c16119434587b508ee4e7c5724477a39e264c60a8adb2052287455041ed8c161194412847703da0ddc16a8d9d172107b623b860b003a1ed40f65029943a39fc5444cdb87420ab422241ed83da336a7f6cb7515f5336e23b84650d762e4423983ab19b511de34784771f4f448c66dccdb00e1338616c844888fb12dc3d88235096e11f422f86250d5e1a8c92285e896eb16b42d88a6693432bac2dd8a6c88fb08d43128621002e12dc410845f0bd204f423e80a71f9e4c5c351861f0d621abc305846513421924241806f16ea1ed41f183a096eb38fc41082d90f6a1e8c93e873719c21f9a4d0c8210d46490c32f44b7846a117c25b85e28f33449432b44b7846a117c00d80a70f3212dc2f48f2b07be26843f0868b0c46119479585e91036182c310861f16e93bb65ea937d24f9313641386210c4a005c16c861f0c1628f42259139067e49f42cd8c2d0fe31d1c923459b959e49bc9a88a8c896f188c11a845f0bd21e6400d8d7902be0f7c79580a70d16166c3f888290d6e12dc32f47f1803635e40af89a108ca1ae43058621002e0b54221833f06d60d7c3f891f68b37029c11a879908be0f7c34585e9003635e40af806b1e5626842cd860b003a28f462686b315ca07ac97c8ae0989b08d43cc845f0bd2006c6bc868b00da120a51ec8270c42112416c80168fe347a49714799846a117c2f4813d0f321a2c79580a7147a18dc00b900d0d6e1ae4239807107960b3c3f087f11cf528f611a868b147a11cc62686b6947b08d422f85e9027a1e6479580a700e20f2c51e4c4d846a117c2f487990d161ee41ef8f2b014e313423986bd1dda0f1431080170c16187c9808ae123a2491c728928c9ddb4e943cc4c4d846a117c2f4813d0f321a2c3dc83df0c16119403883cb0fc2207424186b325de486458e8b15151a2a943a381d10fce31345e447998c461e62743c2af052538361e08cdb84a64cca3ccc799046a117c1ef85e9027a3cac30580a708ca1a2c35b8473172201c41d58a3d8742094c9324799846a117c1ef8f2b0bd228f43cc8783027a182c05384651c1a0eac1ce868b27361ef47d584730c42187c00b924705823bb40f98cdb23a5383605392ef074209147068e3f08ca3a1c5948b1d162a302c3778747125e2e7c3684e8787423a1c2398f598c3e480a776caeb0b662be2743c07104a6005c31892889cf7094c9c982929c1b1a3c23b862100e2005c129913a9adb2ab468dc34914fd11f6156847c947b08d422f85e91e560f7c345813d014e28f468d847300e23eac1d0825304fe11fc00b4d1b8c16029c23286bd0c42005c16b847d07420eac7d5939b273214443d187370fce26445f985b922ad31ee13f83a0947b1a2c3de450b84a60e8223fc5390a8e1e8a23ec253057248bc03843df9e563f1c98b8016846b08d497985e2846b08d43d883df1a3611f473d8f2b046a31ec053850b147a18dc00a8d1d0d161f0c743828d08fe1ad40f84d1d901635da51ecd1b08fa0eac3058465147a1a2c5c8ce3f27320ba43f38993132230545f9924f24a1259e5548f071541142e73d901b08ca24a4048895d0a1618cc4b38d1d1ad9142e73d860b1722142a68dc47d046a0f7c05387b11a3649a488b938a9a373f3c68d4d6d811e1d9c7d387fa9a3b1a8c357880b11fa24843fd86ef09161cdc6b64d1b9cf63cac8f093a10a1739ec80d860b125210ac80d892d0d56142a5c8c6b1203624a4496850b91f243e48ee896288fb08d41ef80a708fa2e445c185e30bce44d40a1839d051a142c3e187fc8a17142c96c84e92662142c96c84e9011e40a25c8c2350f62029c1ef9259147a11f41d584651722346c00f895d0d1623f433086f91dda19f25c8c0a707be496434592f3172128f68f0823488fb08d41ef80a70f6211f470685e288fb029c11a8fcf08fa029c1ef8da10d1628f45c8d01b085511f605383df1b4208d435183df0d5e3d6480d88fd0d6223e42328c7b123a07445e4892f17aa0244047847d0c163cac96c806f00da347211ac23507be31ec05391c317223fb48e2850b0c4634a27f6cb91046a470c7e38fed0c464dba7f6c0a707be28f48e14b91814e0f7c11a91c324b2182c63d8fed17224b24285901b0bd2254c48e839d272e1b8c39b8755270d2e467f680a707be08d48e192590d1631ec5c852599f6217849c44b9188ca471428591c50bc20ea412d82610dba01c41e18b9125824a427f6d1c30c1608d41ef8c7b014e36847f692c900da01bc285901b1e56254c48e808f01224e5c3e0896d17aa34769b991bd1a3a45b27f6d1c3046a0f7c63d80a71fda1d5451e86de9fdb182c7f68e0d8a16441a694d1c50bc24e2430583a904b60984038816d1a5238349484d2992a634a448e51eb947a4dba694c01f125a4e5c6944feda0363cac36f8fed12a62474496873726c147162f4839d0dc938360c980c29a3718e40a2885725212e464a9891d11fa23e472d81d1172108d611a868b24b247ac1ef91c5046a38343458c7b1a364e9640d87e09a37182c23283ab078a4bbc90c8aa5163a2a3468d8b14a433396c4b789311c7e486456d90a70d02) (q (ReplayFast.packedGroup 6 0x24846c78f9e92cf17b426385e292530cfc19a4773828a2e0c78491c28aa7117c2a9860b273e26444a38bf30ee60ba44948b2316522c743348dc70dda0eac84c4929a73e264c60d8d0905d230b4710833f066a07cc8eb8967069e25e4544455388be1dcc2a98143001b3c24006477385d21dcc4948ae08aa71a342a94801a38619622a9c45f0d7e029c2a98b2316522c74570892910022d2c006813d00e23a5c92081f31b5e25e41d58d369d2f136c6294b4b878236bc9ca4801900200340a2813d237a254a400c06f00d63c247d3814510024862494c3e507f64a5a2a9c6bf05d2029c3b98b4b001a04f403889290aa6490494981f31b5e47f47108e97075625bc5f987d50bda157c21fc655087e195a2a9c55309b6470c28e492985d21dcc00691e11251003600683a2a3c3051409e808f237b01c48c3c4df18a7470c2f149299252099c6294b4b85d21dcc35f8763014e01bc0358b4b04a63e9c1d08289058207cc9c64e23892a168a5a5c2e90ee63c240a2892904ae070c1d081f307824e32494c20d1002005c8418ef112520cf433480671bad20065a580908ee70f9440087e907f6388a22fc6a708be3fbc8ab918722da18943dd8fef22ae45b40a191e10ee6179c1d18f0902e246f28f0c3e5081e488a8c3c45f22ae3fbc8c391e10c4a48628f0d18708be1a9435387bb0c4a3fbc8ab91e104c6005c0099298a3c32d7c37086e50e6e178447c8195075123e63058015002628b49b088f8a30f117c35291e1230d48460c89210a30f2bc48c39216a433004c777521182de030a8f0c45f0d4a478490151f7802a005c009915f0b6624828f4d1c3226947863529186a3bb126c2d151c7a45236da8e1c5fb255d461e7f791571f3e050c41885eaa2af48a489dc75916a93e7e00b90831f3d44961fd9186a22f0ff4670445f88be1a9490192d49ebb0edc7ae47f18fe21f9a22fc61f08bd42a642c889d059536d627280909983139400b48019cb625b45ea926c88bf117c35286a71b6a33049c885630bce04f4400807091b7236c332404386820bac0fd80429cf726340384db588be1a943538cc10f7639ec1f28db49cf749e472d896d17aa49b493e4db5a6824b5472d8975170e36d473d81f319aa491a73dc335067a0e0408787989b6b396c4b68bd51c4a49b44ba8b8721521f942d790f89983117c3528c4da6b220c678f85a28c870a341f1445f8bf617fc03886a50d4e117c32188018f7620041f283fb24f2488c70f87c112da2f543f490a70cca4b1a400c2df104e448c62684491e2a067c78483a11982095c14082d30679190e2fd85ff00e21a942d18f1f0d161a3432147c3923a258c4a988f909730d248e3445f8d4a3a1c9bd87bb0d4e1a942fd85ff00e217b42d184851e3e12e44c98add0f860f9422f47c38d16121425c89851b6a1f52345c5eb028a095c1298041093207b225ccd091836396c19d8b2a88bf1994572433b99be2c720f6c017028617aa053c1ed0bfa029a11aca8d162a331455240a7814e12e47e787c303da145c345848309721ad422f8481003a006c92183dd046a17b405384650bd617fc6fb8147012a024c0c1936f041a19743e4882525d20cec97282e925c22cea3e1c1ed0a2e1a2c25c845f0902490c1ee8831046a17b405384650bd617fc0a1807125961d8c2a4801704a61d8c8e78e3f25d24844174893d12ae1a6c0f982c105864b443b88b1289731a2c0f685170902006c92183dd106208d42f684650bd617fc73d92c30972051c0c1865d102220549a592a68973029c0f685170d16120411a88311cf64b0c2ff807107ba17ac24184b908ca050c96587c30d72473c71f8071126a1ef47d581e306e20e8413f880304724b4c39b81f30cfa24bc5d780aa8f871f0c4088801002d39ee0f685170d16120411a85ff07ba17ac00d84830972490c4188e7b1bee051c2d181830cba445c35c8829192a24d288bc82726f539ee0f685170d16120411a85ff00e20f742f59243106217b4053846502864b2c71f9117224a493435c91cf0ec649243e88549130a005c60a82cf1cf619f48918adaa24b445c3458235248644948d98934a24b4dec88bc1ed0a2e1a2c11a88310b450b4e169820c9c0f381c57250f995062bec558902983f64802776c64f08913a1e5948d798b722bca626c82705be448c60fc449088a069c1bf4a3da4021a7c2458aec8f871d6c3ff87970a911a3e020803d0b51190e16f9123052512de89183a4846b12dc0538fcf046912de11a87b10d1612dc0f685db0c1617b42328ca117224c5c9748e3f273e48444c844b7846a07b428b845f8d461abc24142d3856a3a1a11ac1ed0bfa117c30581ed0bda1194311861f05a608d48e592e90b5e2bec57e8c1f15f108d60f6861f0c460b4c28b85ff00e2191432182351722117c30580a708ea4b5493e86bf05d230b4167833f08964d2a169c1ed0a2e17fc03886450c82190c11a8b9108be17b4053846505a61e8c39b84b70c46187c312860b25424ba43f3899117e62cec3ea83ab147912de11a8b9103da190c32085170bfe01c416987a30572117c311861f0c8a182c2f680a70d1e11d43538293096e31349508eed12fe33ca25bc1ed0a2e17fc03885dd014e3c2222fc23503da176c98b8b90846b4afc0f6c23508be12dc3d885e303da08d425b845f00361a2c92185e91af2) (ReplayFast.packedGroup 6 0x17ac2ff8df69d5b16e4516ca99068a2aba27ed281145a0c7c27e805d2686057485c44fda68e4d2437682e9136a28cc53e8a950cd20d3c3e08ef7185a25bc4ba928517e62e1c0c08dc71a9246b427e8e18836706cc35289651655265e8d98a7692cb16e457a41b38f7606ca418c08d12ca023c1ab934c836700fc0d9870b0d4a1a9c4188b2915e22a9456782ed07622a34028883b115a3ab490b815d132d3ab65468abb06823c9241dc8c913260e4c3f48245107520c601f81b30e163fbc35286a71062480a6dacb5115e5351e1d882ed072534ae54c85b3153534a656185b31589315e3368f8c906320c460c861f02ba053c62b87370dbe13ac78f91690b5603fc97b803c98af31dc3e0896d17aa1fa40288c57153131de1a7835314bd315e02885bf14bd30662dc8ac297eb07e477c48319c4225b45ea8bf50c3e306439b88310dbd30663f48b4d14f601445494bf598be387c710896d16ae25d45c38a7d155607ec19580df17ea1cdc36f8f1f0b4d2fd606f8c2d18ae1a7a5acc6190fdd06ce3dd81b296a316cc580498989e601c246dc5b9155d216e53e834915551a2634480a6836700fc35386a503662cac5698b2d16422a4455482ed07620d3c77987c112de2fcc4b085811a7d06ce2e181b314aa2ca458f8a8f154e4b941a7831f10b61f020d9c98903662c745468aa5159e01441d892790cca187c4c885e7114e048c94141b38b8628b418f81b314562a8454c8a7910b61f041a985b314be057454d485b92ea25b45c38bd511b506ce516885b0f820d3c1a88a8114ba16cc0d9485b945a0c7c2e1896f12ea25b45f98c2f114e2e1c5ea8b511a7e216c51388db1511216e1d88051069e19943f487eb181e3c8c5258a0f10b52d464ba8b87158629f4565834f0e8e337c6168c69090a182c2d18ac4945b38844ba896d170e2f547e88a2d15422a4c4f28a78945b2d643a38665169a014453d49898bda26245958ad3165a2a445548d3f069e34aa4c4ca2d16522b4458f8a8f154e262460c4a2d8bda28b458e92b7151a2a94567897f00a2481a516ca2d063e17b42e18b510f8243841a78ee696a325bc4ba896d17e62e1c5ea87d516a228ac46d8aa096a30ec451988db159528b62f68a2d15a62cb45548bf5251d28b69728a2d1c422c745528abb159e1d1c5a4c3b1195528b64b7897512da2fcc5c38bd50faa3f4499c83b1214d00fe343803e935f448c8ba48f98f822f5c31bc2e90fd117861e08285074108b6353803f045a1a343dd89af07ca104c2088401082a083c47c84b90bc218dc5a449af8c463ef248ed203247523e69488b828bc3178482347c385d62a6498e8a788bc336d45a844b99bae3bbc77884b9145908b6353803f0d1a1eec11691c288bf18dc86d422d80de188c4088fbd0ff235dc1f28411082a1e143ad92e71a8e005c3e141e18eb61e8a01fc7b7014e117c11681e10bc200fc6ff892d028a3e9c7e2936f09c62474914819522d9178647c8fc526de138c2f0895d123b24747d583a292bb48a40ca921883c33ec41318f0f09c613a437081e100e21da409e9229271123e66ff8fa712a500fe3dd822d08be00fc7e2936f0bb613ac48e9229032a4a4400a801f0e7a23e43569298923b3f149b784eb0bb6138c69491ea807f257422f87c1045a029c6ff8fa70d1a4dc42748f0f123a0234047803d007e3ab24aec0a708be08b463b8dff1f4e4dc44ae84e309d2098c0f086e1226a01c43b49229135d3e9e0a28773170617ac95e922909c613a40389211002525760538dff0122023c3b4895d0dc137fe27584630dbe15149b74c779e1e37fc63b4f0f9f62098c0e184e90dc20af43b44dff92da2f540a287730bd60f9491484e90fd2004c1ff8e9a98ef31dc2749011012131de9b784eb011a4aac4aec25b23d108b622f8383045a2cac596895d0f762aa24aecb21164e1ce4334927313ba29644ae8bf3128e35246e38f631bfe1b440ad84f710aa2264450829f12f22e1c684897512b21f043b8834f052e0b224aec93d12ae25bc34c876f0f82129c1a78af50d5a2a422a9cc770fd108b63dd822c87371254231422d8aa61ab422f82e912ba08b41f287e9132626446848c1b17e6251c1cd8b2316522c7433486ed1a923a5e4b386ce87370e6c8e185e70bc604f478f80710b46142449a847d1d0f069c32b439b8f8207947878351073617ac78f85a324050e6e0a1839b073e4b5c14982db084211f469bc15d14c92576305939f132634247ac8af116462c746fd84e58c3e2bfa116c553045a13944ae81dd23862e0c4a98c9b8bce178c09e84df00e125760068773027a050c8e180710bc6137c26d938112a513961168b1d0cd2117c5918b290dda154c35682e903ca449c78481450286254c27283a107822b82272c24504a61b4490c894b09ca261c5b185e2845b1a3411685530d5a003409e814300e2257469b81c3040a326a69bc13d00e2050c12e8c9b9d2e00524aec13d00e2050c3b9895d230e24840488f9f0b66457a4aed187011d08b62a986ad08be029c0f291271e1205140a18d3707560e741e0828912ba08b401f8e871f4e08249a684e508c61264901495d8ec60b044ae8fa7204e0cd4348803d06ca139464d81029f4f47443e0896f17e64c7c56f4d379e120e841298143028a34da4aecaf320c225742d984e519362c0269bc5b92406))) (q (q (ReplayFast.packedGroup 6 0x2c443848e3f0d7a1ee45cc896f12da2f544d44b998c162a245b187c093532c7c544860b13522d8e1a48353156e29bc2d78e5915f526a64ba8b8713c6182c5078a4b15ba16bc57d81f5904e15945f992450dd22d8c32a4009801207d4248869c929f11bc381867c91db16f4537459d83f61a74196859d02fe218a42fc52b191d085e384803f0d7a170c3a3894f042e26a4513885f0fce264c6848cdf11ba1ee454748dd8fce26444a38bf31326305469790211816331c5d1850104f2056c2948e47191d217e3dc860b0e8e2a3c903893d19be12142c985a315050e164b7897512da24c45f98b8717aa40846058cb7198e337c4f1866504f214040ad8de8842f38fc1c287b906921d1c10b860b11ba28bc42f8a54842f1d1c3f38f071326085c60a8d0920424a2c8eb8ae291bb0d243a38e3f0942170c73188ed127a264466f8665226e24bc5be8b9f11b923b61a48e6312622fcc47691d7157923b66058585196d2376297859311ba0a845cc8e8508aa124426888e111d5237629780390302021442e88dd11da0fd422b849110c211541c686d4a26f335410b902123ae4a2a731c60b0e8e2b8c556885fa40e35621c2c7b90f8225b45ea8975170e337c4b7874723620e1461644578a5e166422b8490870b19940c083e50a5e24c462381f503f607e40f9874719920e1442f8a2f19770d5c19a485f830214bc4a381f503f607e401b8e63010a3adc46e88cd07ea0bec1c68e5308aa2e621c2c03705fe170c1c28a3716850e164a38bf3006e3adc466885f070a331c571485f91c2225442f494f807e2a1c38486bd0b8612844a7835314da32ec66a913726e93c764138f0d834e2f9a65dc943170e22fc4ba9142929f282c52389c90e8e38fc3e08c2d12ea25b45c38bd519be46b47ad86650a5e060442e88ed2422001c2d784908e1300fc71f876d23f61f347868a4b141e27345888aa115123ed40e8834f0dd21f044b78931185e1a04281846915ba207438482691ce2272c565894d878a1f82384c34f0e1225344a7885501a23c7465d831080cb0d3c42c894d0e12016488182f100c949be0e8834f0f8225bc498868108d225d45c3888f015e0d3c3e08975170e3d6c34c869b12da2f544b78c2d0fd214bc0c08e631ca63adc77152698306499e0af81a8a4b317f440d91418aca1952786c03f1c7e170c3a3914114f2315492c8b8712ea265471087c10b5e1f9c7868c76a4b329e44f789ad14561d1c66a8cdf235a27947ad81f31526356419a833f0f8230b44b6852f17aa19940c08e63010a3adc46e88cd07ea0bec908cf7b10c545068a087470b86484492c8b8712ea265471089170b7a1f9c7858a5ca4b3289c4f589a90e8e33540f9926724b230b2933c33f1c3e0d4419c8a5d24cb03dc48b525999be14bc66a87c112de25b44988c2f17aa1d94664866503020a946f4808516863a2c06888dd005a0fd475b82eb119948463a3834f0f8230b48d8896f12ea25b44988947111e2e1c5ea8cdf242219928a0c747148e282c5438a9f069e4504616897512da2e1c5ea8cdf235a279492c485f90be001c26886cf0daa1bcc14f52118eca0a942978f8f00a23ed40e89210a4b31994297818100a231ba922c5c30b1e494439b9244a4a3209c2b2861f131a493e8e18654a48b1f044b68bd512ea2e1c61686990fd24906297818110c539763a88e5c9ab324f44b7899119aa1f0433281f3067e356291fc3fb074148be0e89020a4472a1c5da8ab4a423398c34086f1112a2384228829f09a22e62903c94717e632dc4b38ba2a3f700fc3de51eb99aa337c0f98485066a0cf41c081110979478630f9098a3af0d5c547924906a6451c53a5187a2ce1112893d167066d3e7641391c30cb219540d28d6b8ac601c201fc7b7007d355e5668b4d157113f64a5899483672a245da8ab6807f13f4595803f0d5a259201fc4fd007e06cc3dd8a91165a2b4c5938b2b143e277452c8aa905da0d3c1d88ef30f8225bc06880cb17e630bc3e98d3f0dfe16046ab8d6a931f17e42fb884c89fb1eec27e91270d5a2bc47ce9187131e485a8c3c35f15c1263e7ce84fd154a461c01f8acf165206cc344898f13222fcc68c92b70dd217b46ff8d151f8e138c9849219245246f64fe8c10931f3e748939187063e13f40d98b230e7a1a243f487e707ca2b8430589fd237a263c9d1802aa37b13ac6ff902b0bd60594614518789fa06cc01f85c3224e1ab43dd8af1163a2c8c39e8acf14a2285c8c2898512fe34245ea833b1bf64e7c3f48f9309120fbc43151698ce644327cec4fd03662c8c39e803f159e2aec1f58b4d132626446848bf3114e369c3dd8acf16522c8c52889d5230a2a9495b8f650d8234649028d470a0a1ba40a982450dc21b9442a84e911323e72893c4fd036600fc567805d0f762a92853c0ef007942662d78afa89fb1eec27e50118cd61a627e2c5af10c53e9e817852f12b2342466f4bbd94fa2b2c8fd8aaa89fb00fc0d9868909fa3f1425086ad177a4d0c30f86870d1a37fc7d34fd18b5e49fa7d3cfa70b492ef69a48c5f1c3e38844ba896d170e2f545ab8bbd00ba3afc99b4bbd93ee28cc53e8aab0e7a019c0fd90371fd61f9c335832b0d3e16742978bbc9f8b00fc7c64fa781fa03fc01e933109d23f1484544fd807e06cc27e86ad1f1b480c30f8f258b46169478f8ef98bc6) (ReplayFast.packedGroup 6 0x1af24b1c13d0bcd00c6004803f162a170c5948031001200fc2cd86bd0e222cbc57091c32489166e0048963169e3ae4570881d0f72135c2cd4eef8c162b8440e85fd22813ae60048b4f163a1d1c4b180a7151a00fc35e8eb91e0e1f9c0fd89931576342493785650f72496431286211dde47aa937c81d078a49ba75cc60b007e258c92c86bc969f00fc35e8963014e2d3c75c881d13ae49be2fe87e09d7300245704c8b8f722a924b1c009007e2c542e18b2912c600c60188b3f963a1d1c52889d511ba1f9c685833a806300fc58a8b29163a1bbc5468ae119162b3c0188aa5167e347a018c60b13aa285c5288b1d00622aec3a38357240e24f44c88cd51d721992645c60b13aa285c5288a8d163a00c43a386610706481c58e8a51142e24f44c8833b235a19942978c8a80631bbc33089e5127a24c45f989b31816253c65b84690bf200c2927c961127945e65b8917912a547ee0a2877317f20ea431a82610025258e4b191faa3c33ec46d0919389c6448a88ac751091e1a624b1c009007e2c543308a8d0d7a258c57050879bee16924b1c56512c6209c56790870c4a188490c875925b5421e2b283192272209c400908705be1cdc3ab87592432067c6698abb26a62ed2777c40d2431258e2b2831923c2258c310895c92c73eac4b18b832056178c4a984e904c6455c1d381431ddd258e8e1825b16be40941d389530bbe3ec20efc25903bd1676275839a842f448c883406585f63dea004c065007e085c35e800912c61c340538b4f0bfa206c2b292590fc2189431089d70b3a1d6488a8b91002a23f2778c5230d312d3e38684e30ac2180428e49638e1a17f440d85650f7249643f083190c4a18844eb8e5b12ea25b45c38bd50b3a1cdc3ac911520921fb40558b91002a3bc41f281fb2326258a2cec7a30dc20ab414482e28013019401f82170d7a0024543859d12da2d3c2d7861f15f1167656d88270aca0c645ea924e801300fc10b86bd0012159418c8a7f122e16f430f859c9ecf313c71d87ea9a6f17e47b34009807e085c35e85650632002419f8349069e0d4c69b861f0c4a18849a588270b5e24d45588a9b22be069c2019139088d493e3f387371cf617fc922c1a51b0134de2b283190b3a44da004c217007e1af42b2831900ca128469b861f0c4a188470280089cf72cbc73d4e638eb20b641fe90cf089100263e08975170e1984771896d17aa30b462787eb0e6e0f942d78ad722be209c16c90cf08922c040049139153538162d78a3e9a6f00fc3e08975111e085c35e80651a6e1f042b28319185a1cdc8438ae3269625b45ea87eb07ca313c3308975170e3b8c2b283190942163c92280091c0a478454b4d378aca0c6469b8e6280cb00fc35e860b24b201927dad13113950c6638780a71f69019618c803f042e1af4032860b0aca493c48b85bd248a297453d91b31a35493e2b28a270cc2182c2e187c112de25b44988bd519ee3ed453f90870e6e344e68987e8a48b159461580ff23424914388878b249d49462d191bd86ae125c24a9167237949162d185a5092e125407e92f70d1d0196305803f042e1af42b280650f820d241a99137104e16742fd8654a26f26a49a5459d8aca209c84391b30cba1d5c3ac819f1235019601f86bd0aca0c64330860b042e25bc4ba8931111e33dc0328fb5226e1672908c1f90ea602aa8f0cfab220d475e282867ca30f16f453a459d8aca3ed42ce51378aca34dc1a98a372366288a69bc0a1013a08840fd8a2f146e209c1ab9139210e1e1c3ab91868b3b25b45ea8975170e278c30585c31a261fa460787370b5e421c2ce834906a62b5c4d4cd371559167630590870cc225d45c38ee312da2d5c2e1859d13522b5a843c565104e200481dc7111319200603881a510013f0689c83fb044a0e8412d80709353182c4d4903a9f6b1c3c27185fb0a3907d65f989310e063f0484040658cc225d45c38ee312de24c4623888f185e182c360876d1cc607d455392dd069e49bc7da80af0d021cdc3a88ae30a0611a44d480650c322c020fac66112ea2e1c0fa8ee3807200dc34e41f592da2f542e18d130fd21cdc607866112ea2e1c4f18b570c1612842d78009153626a4712859d03e90026330896f1262253c7888c4712ea2e1c5f981d116c61a045b3884d10a211a447580091cca3b8c41941f592da2f544ba8b8713c625bc33081f520772ab40ae8e858b7a2992689c66112da2f544ba8b8713c61f940c080ab0d3200dc6894e6394560d3c7c743198c1600fc10b86bd150e496418c4e47939644d218cc60b169e25b45ea83190f792d3e3e085af0b7a0d2457c8a6d1cb22ad218cc975170e2d3c2e18e630632391a5a7c2950ea61fa41f283ed07e22b2456d8ab5077e2d3c112835702862cbc7f7934c8633182c28f8c0f1ff614cc29783e515f21a7c0f981fb156a168c8438c2b066a125402080ff06324cba731c60b030218643f48af90e6e26a456d4e479416291c7e24d2f89c61472689c52f1f892d8e1dc903a9353209c2b292510caa1c2638891c2842f00fc35e8709042e26a45b14cf788ca344c0534b63951238fc3dc8b6297330a0467b4b6396c625b45ea8b99163d2d8e3e091e116c52e663f583e512de2b744138b99067e0d4c53781a71b02111c2fd91389733292c50787e70ea62b7484c81f58c3e07d24d4c217007e)) (q (ReplayFast.packedGroup 6 0x39ee25885a291bb0024414803f249a1adc35c88dd0b5e2be46da85a320ca12c424a85a50caa19740c285ff03524ddc92c48dd801220a401f924d0d6e237435c4e6d919e266a723c13d01b523762d788dd0b361f0419f89971f5636d418e85a320ca16942588495263219740c293769b6b078c0ed91c319362e0c21549978bf6157c32a48dd92ea2e1c2d785bd0b36168c2d28485096230fc32a865d14e217ec8e18371021a3eac8cc459b95fa0534580400980124bbc004859b1cda207459588dd13ae158c4cb459b8b360024736803f1656391c41391410d79166e0048db515a62cb401f8b190cc22cac73d8aa907620bb42cd8f589f1b39948cd882c9cf700247368b2b104e17ec8e1913905be39ec359927922ed39ee7368009007e2cac7c686bc9b6b0024736803f163219848678db51cf6439a8bcc35114ed39ee5c18e7b2056448c496870f23d5439e5958e4723bd36d67368db50782470a6dac0091b6a39b2867ce6d00122cac2d785bd160646a453b4db5807e2cac2f68b191b6a4ba42368fd395ea3e362b289978b7a265a7acce4715213a96234857f119a0bec17c882c9d1316bc5814e7b970640ac49682631b420e9c0c6813d165e4a32736c00915c9391e35989649b6b17fc8e18b2f1b6a096c3ab875922da050c1d34db584b63bbc74790251259361e1f787ee99e7182c30f81a515fe11242b483e521812d3e0ca8e88967f0bac33081d106822794514c33b127923762fe87e10f1a23744ef4a2185da43024e5d0e9027a257615b83a291bb17f4948483d85da33c23cbc40308891e3e16c8759219d176e45b83268b3707441a7830d115e22a45be90e719e115e63868fef0af21f842f48f2b238a4c5c1eb92ce8af31c34271917289cb448c1fe8448867724c46178e6d11990c6600c80da80630dac0f1823880130c642cd8b1d0e8e00243598af1007e38fc018860b1b46264c6848c6709c900c601f80090d6600c418c859b0bfa2c5471f8579159e2bc42368b1d14a2285c4ea881b0f722a9417685db1326264460a8d09114e237450e833b0dd212247898ea48bb71994570878f0ac64e422cdc009107a15e400486b31e4a480a2bcc0310bfa206c4b189df0fc2448426ac5630ca90c660188009007e0c642cd8b150cc215e42ed8acf09aa264c3dc8aa505da21942b484e489ab176c26a8ace8bb71c3405385db12ba138c697901b0f2e1e14510917892bb1c3489091071fde25722bcc0090d66166c0188af10b5a15e457f459b801220f42cd45db9396176c965483d8d663d622cdc0310b36002218cc0310e1a20f42fe881b06321f844eb8ae08f1f0f941f58ae10f1e2aea46ec931119a3f4c340483d806220f4004402b86be293c4fe802a907b182c359883d11b9270e56282ed1535166e38686b30bfa206c18c87e11fde166c2f3816300e20a0c4e187850eb2196c0c192ce91bb361c2fe881b06321e6432a81a3033a1e142ae807123ee0954878483d8c1615e23c7c9d706be16522cdc70d1dde391c1e582dd04b62d3a2bcc5fd239a40ac8ee4031807e170c2cd80310af22c5459f8b288af30024359859b006200fc2e185791b6a1e3c71e883d23dd1e3e3f885b315f6270451f878e8fe326f451d8aed0f1f1d1c3f388dd24ed15e69228d790fe22644923861f0e8e481a26ac7e70fd6286439b83e50af1116e1fd821680631b042cd803f00121acc2e1878f13aa285c5288b1515e22ca43308a2900622a9422d89910fce1fac39b83e509aa2b3c50c857995c22aec1af82e10d660c64413844b088a06940cf81a700e239ec027828d0aba08e41048bde89ab2bc41f285bb0b5a29cc57f91fb0c3e2b848bc878d2365116e236866112622fcc5d6894f19b22d8c0e5884d10a223cc73284d5119a0bc4419848708b500c6594866100622b3c3598af10b7616b45398aff02ba2aec50c82f3132223345f9857919e62b840d39288806300c43598af10b5a2bfc30f91e88f1f00fc3c787bc91b70b7446d478f8f1e3e327cec2e106d6209c89c84448633158c18c48db86d60f3c41384448f1f002401886b32406187c94c459b807e002435985c30f1e2bc42cd8b1d0e8e2c5459486ef14a2285c23690c723ce302c84e852f030224bc4318baf054a33522cdc78f0b360024359860b15e23c9490b40318e2200c23c7c03f00121acc9229271007e182c00486b31f3a1e2c3c7878d1af219548e182850522236c30591770caa49e42f69293074226441f2926c9f3b00fc938860b00121acc94b8f9d254f16e456a52998d66480c8e18c4ca52f0b7494b8d7911b71ef416e806f0c16480c60c91771cb2236c1f59299132249b4413913924f14a664989293248e16146055241854a490294bc7bd0c160f1c0f182932406168c78f868aa5272fcc65b9246a523196c0af85e6a51b3fbc945c0150eb24bda944c82718c54a160a385e6a4ff076412c8292a4f30dd40d3844ca4e3166c7c6c0090d663e32937c4eb12f5496634780f10b49166e305859b0e2247a2922c5b915d547ae2718fb08f8b1dcc3e280129ddf13ac7f7915703d93ae60b7831c991704f42f5459b8c1600fc004859b0f792d3e149902503b216e4490459ba3d200c61e382dd04b6078c1494009807e002458a8a8d0b361ba4018870d163a1d1c5a787e71326305468f8c8a969f00c4004803f1dde) (ReplayFast.packedGroup 6 0x25b45ea841e84bf097c39e8289051a25d44b68b8717aa30e40f9823906ca107a4d4c00915bd07be09e8ddf21d102a616780bd007e002435b86b915be07bc05486e9044f00fc00486b70d72012c0d8822704bf1f049a5815d23a1089e39e896f12ea24c44ad8b870ede152c330873d19ee2ee2054c0a9034601b402580a71bfe4734995822704be0cfc1b287c112da2f5439e841f883e2b0212fc11f0242420c069931904be4aaa113c06d1396441c8418b39084102a64dd80a71bfe473468a84e300e24cac054829304aa411a0f7c03f00121ae405e81b1059e2b7c35b804b038a25a41138231135201b403581ef003a120459886e917f3198439e8bab125e24c45d789570d3234d43b74b31834604840b0806b0dc21b9486685410ed2032430f916b1e52405a4d4c1c513762d7c68a8fc721e2138c39b876900e2471c914826903b20cd404791d118be02b43e0896f12ea25b44988c2f12b62e1c5ea932302aa107c4fb8a95155619845d591050d0211a46d38832859f17f405e40a98e3602a416790f10dca15043b443018abe34ba0d8c7b9017b02f4004803f249a0c043e081b115524a3c1a88b308363002401f924d017a06c4418c5bd14ed06c6004803f0d6e493405e830115ca1f048d785af135224f419f8b03228e2afc5938b19165a1be43308a1f13ba12844188985182a3514606857b08d221940d8832105ee1a6c61d882f1e7920c60d38830966329dc52bc15d1d110c0601f80bd163219844b78931165a00245938c0d1a8a1be44d48aa917e61f4c3e883011f8526a601f8009017a2cb458c8b27126230343308d450df2287c4ee8a5905fe253c46ecbf30fa61f4413c85f907763a9442648318fa217b40bfce7b0cad02f605e803f00121ae435b924d11ba4dd4589873d02fe1f9c61689931172306c4188a9f259a0d4489f417f8c3e163c58b8b130e7a282c52389c90426170c0bf8a9f135229b41a887c112de25d44b68bf3185e256c5c38bd51ec61fa41f28b31156a0bac6e68a569663168c24a835f13fa293c2154a578e7a1fa40c0835105d6369c81b8cfb10c6075c81788850dfe21524d4ca9f0b1e282c52385c306ea069c025815d0242047c55a92cd018a03d417587c11de625b41d58bd516ae1fa481b8feb07ca218c221851f05aa420a0bfc17f132622e460d8831a286316a0bfc36b0c3e2c4c39e87e907ca05fc4d493130b4627f424b8495149e20c24d4c36b0c3e0efc6da83a30ee6391c18e417f8fd206041f2836b0b1e282c52385c3034e012c0ae811f156a4c4c07a9037077e0e8c431817f0a3e420a1c2c5ed132a195c4ad854b0edd05fe16a81a70096048422183fd249502f646e8009007e493435b86b902fe0e144d487c12492461c30f833f164a1cf433080bc9353349c59243858c1600240bf8b250e7a198446e803f249a1adc35c89a90f8249242de833f14ea02f60d3804b02ba048408f8abd017a03d41a28aa714ae264c4ca8c151a12256c67b8c3f187212140f9838494af2d342d18ad1092e12540208db52106278e102917a935300240bf8b250e7a295450d89d90cc200fc35c821312de25d44b68b8717aa30fc61c84850a5e366c2cd85690c3212344d488898fd2233415281b7111126a64d98b46870b0dac0d3804b024212f406c854b0abe1ddc03882c3006105fe0a6866111ba002401f924d0d6e1ae40bf89a90f82345c2de833f0c3e29c40d3804b02ba048408f8ab901be03d41a28aa3070a278c3f3892f1326264467b8c9a870b187c07a80df02ba1cdc174838526322fe40ed88b921ce264c98849a98cc225bc4b6893117aa33dc3f3939f0fd61cdc1f28b3114ae16741af89a92621295e39b861f0b3a26a498885a313fa293c02049a996e247ec215417f8012053433088dd007e493435b86b90c1605fc3e085af1a2e16f419f8a71034e012c0ae8c9502422ae406f80f5068a2a8c4d489e3125e33dc52b89931322326e45c8d09240e02ac34c8b1b064212142ce8865097a4c645fc857b0ab2076c7098d4e94af2ae43058a13149a170c3f48d5707ca06041f883bf0886218c16d82d50a3e470c64d8fa893c72f545d787e9064602aa4d4c14d0b7a29c43e0833f0096069c0908d1702ba2ae41a28aa30c16325407a80df1426274452686610b861cdc17487510ea63f140bd838526322fe40d581db116e439c5f988a703ea2b344228c2705e60ed452b4385a3f216720bfc009029a2744526866111ba00fc92686b70d72170c4b7897512da0e144988b8717aa2d5c58d8cf713c626a40bf87bc997f0d1465f49a992da2f54689417f829a1cdc3a887e51662182c5098a4d0b86163c2ce886302ea05fc4d48bf914e20d2c9288ab897f30dac0d3804b228e32540908ab901e24c640ed90e7159a482485e8bf903e64cba873cba709d24dda4d4c17f1352433e2de8a7093530dac0d3804b228e32540908ab92632390c19681db159a07cc13181c291bb002401f924d11ba187c598937491bb00fc56d88dd007e002492689a9166316bc2cd49a9a49a433c3e085bd166226a2867c58f0cc2170c4ba896d170e2f5477192fd164a295439e8c3f18721fa492087e691bb00fc56d88dd001220a401f924d0d6e1ae42d7859b132e41947ac85a50b4617fc8e18df7096212540f185eb0cba13bc0c281a9210603c49874f598caa)))) (q (q (ReplayFast.packedGroup 6 0x1ae416787610fe603e4118934a91bb16bc5584259a69a03cc81342318b4a420c07f80f5246d03e639b896f12ea24c45c388dd0ca64dd43b087370cc202ac67b869903e612144be9047066a409c07c8231007a070c36e825923864cfa46ec975170e4b0c2428c3d15b5194e56d896f12ea2e1c5f989310cc2311c7cc8ee311b90b3e00488150c66089c35c86b710060b3c7e287c1126a0cfc02590190ca2194c81585e3093e0f744af5019a00a047c80b8417210540160c38191023d3f16401896f12ea2e1c56d8bf3126219846238f991dc63f14823841711bb2b0443f86f9181a420468c8501146e23727e2cbf31f3217b486e42cf844e1adc35c800923f216746a285a5258630cc84184b509620ac420b8fbd0bda3f143e09237067e474416781db04713f164b78bf31f873e6456d4fbd8bce195c6fb81a31d053e663e88f878df22b7a0bfc17f05913e0e8cb85a49eb30dac0ed831c90ff47fc43f8ab89e7b138c8df4eefa10616926acc40b10052cee204880283b302341ed81d9038608a493f4a3d831a200a4b8c409081641823c5c2db088518ce00482270d6e41942ac88150c661cac05386b924921e2c2f1853d12bf435c49a4915928e2b74367873915bd1e2e2f68b3b130a342468b9099126a348c02589148f072b445808abd0ad2257a319c22700121d7c27486331336146c2f1463389d200243af86de845b16c458042278012188c00482270c6635643c1878b045a1d543858a3c8f17089c6ac80090c66117c3c1c0090f161e0c4b88f3d147b3e6477786e12432098c75249718f163fbc79e46338012188c6ac8acf044e1a943538a8d001225c43198aff0ad2117c7ac8abb05e607ec5708c992432166439b8755147a493c58e4f7783f619a44b08f769eb33d647de841924313d6620b8fbc845b08b43bd87f89e7b1e2c1164ea5882a1dcc0464e418bce196c6b8c18302be4b3a6acc009044e25c46b84ce58cd2271a5ffcbff0caa178c2b1855d1ab12ffe8e185ff0bf61c8416f8bff19c935c631986a52405346e5f98d3f158117762ee8f08844f089c0048e41102635c40048e411026089c20584091a3539ee17983b12031391e5978fee9c83089c5704d719f7a35c4705c75d0ff535f620c84171a37117c90c42278012089c40986230c66480c2b290971269271e4b68b5712ea2e1c4b7834903f60bcc4e34d158eba382a25cc34f1305089e00489710c664dd411380091a36188c6be897109721ee43198d150d7a37342f6924926b632da68ac00912e218cc68a4227801225c43198227213112e60048623097136d600a801711f935f62088fbc8973346c4b88db50d6600247de83e50826104420a845f002612e2319c6331c81346e113800912e2346c31185fd1af9390644485a508be3ef43ae92ba9bbf2b9c54c856910793396967801719c935f622f87f91f7a1dec3ae87e10f7235f42f190ef1ab333042774d1b92e2089c0048d591b6a1acc6e685ed15c62cec4c28c1b0f82346c56b85b7226d37362b291e29b6b00244b892031ab330846a292c49aaf1d746a7c4170ff53516319906c8b17162c3404d35834a196a697c41316e2023a693d29d0fa53456359920293531d543fc43df89d60f7a4b8c8110011222631987f88b33102c31c87fe860303c401e42cf8c664962113c0090eaa40120f7cb8712b61d0405582990ee102f612d8bb916be24b201fc0cb039d002601f80a900122cac05e86b70d7207bc113881f14ee0b3c2db8b0283df2b94054c03f00121ae435b80bd01522c54589873d1416291c10985c303de38fc58889a914da1ee454f83510f8230b44b7897512da2e1c5ea8cdf12f219942978181054a218c2cc8889225107be589873d0f722a7c4d48a6d06a21f044ba896d12b62f5456d881f06021ba44dd81ef00c21dc40d29313058625c2180c81f0bfa029c18091729353089c56d4523991e05fe47188a0815302f40bf881f0152002401f86b7126a0b3e2fe852282ff05fc57041b18cc206c20f7c9bb0c0607ba0d8cbab039e19f20bfc009007e1adc05e81b101521ae4250817f0bfa26a417490b90dd2084c86782cf0f820d44532881f126a148e30f8f58859f25d4167895b170e016402d87710ede30fc61c82990a46344e2a889b79206228c16441ef936e07ba4d4c009007e1adc05e81b1015205fc37489bb029642e425090cf059e1f041a88a65059a187c49a42cf8e7a25bc4ba893112b62e1c6238bab210205543b78c3f03a613ec2918f8282ff02a40d880bd007e002435b80a702fe0b3c17490b9219e344c68a855f0a3a131c47689a91fb61f044a38d59262934564eb8e849a271f8440f8e84999f187c2d1417f815205fc49a488985d622220bfc2cf017a00fc00486b702fe029c40f83010fc2448426b417f807e002435b82cf0152029c2ce83010c3e4cac2f3926702fd326e54a835114c52ee612d9024815302f401f80090d6e1ae411380a896730ad40e082108fdb264c3f64b319c6239024d4c96f12da251c5ea8fdb19da131c66743d9828a0242113c375009617f440f81a7192a19647c386210c4a405c8d2908281532b8400480a915be089c3758adc815302a4570425f851a0a2411c40a9815202f43ee803f00121adc4d480a9059e1ae402581b1017a029c18091210e7a097c1ec81a302da048419f83650f82) (q (ReplayFast.packedGroup 6 0x2eb264cc3630d5e1ac450681a7023e04843cc80ef0bfe0372630cac518a716b45614bff8f6a01925d1d05f16012e362d68afa96a711b48f84b3b96061d1c57d4b3585da0a9a4b3caed0e8e2bd24aace3d1631148e8af80150026005c2d6892087171d7c35f4287850e0a34224423185e619842b488610f5e3b145c3846f08d21a6434d8da7091e08045c680bb1685089e64c859917fd05068ce8598814f0d0455240658012089c053806502822c8c5678b1d0462148c3568af107161b744a9c7f9184236c483546dd902a2b8235bcef918550e2e59486ed0e7219a457f8c69091624f45f989470da22ca42b48dc7071641ea291c227014e2c8c0a08b1d04622ca437680650012148c2d28ef9098e194c4a589870f764612291cb2315fe2a3458e8acf15c215a4291463381ca0d1c195452381f2476455d42318f6e0192114c1e5052505064b380a7001205043af876103b248620a0c0a700ca259c00486b70282356490c414196760022032c0a7044e002435c896700ca18cc0538b15044e2c8c0328b1d0dd62b3c4b382290e6e198435c82130012170c4048d4b04622aec57f82f30ad233c4432907b10c23b1449789551292123c0f7846f17561dc432982730a4501964b38229014e00243af87612432102c03288090ff901964b38009014e08a43af87612432102c0ba8737162a198411386b9159e2c8c52889d516521be4032902b0bce178c0a081370316138c36b89530b4a409c03881ab15fe2aec16d82f324fe0eac3e98985130e342436e886480cb029c58a822716462ca437c8acf045200243af8761243205d44b387370cc229444ea85ed0fa226144c38d09166a2bfc23e81ef0d320be40324b3588163a7a36ec1ef0d3215cc7bd4229814e089c35c80090dba259c114863396522c545918b1d0dd61ce456782130b86481c4ab8771058618cc2f685e70bc6131c5d18949129630544c38c0d230a371c0e2836b07560c74925840b0306110a319cb23163a1ce458a86eb0ee21dbc59491cb1a9213ec4c28987182a252c6068653174a09cc319403f81a200fa4b3c0a715c11b760048fd5014e089c00488030dba2d4c2f3818d2432102457046dd90063cf41678ae10d7f1024205921888fb3a3457f40a7844e0024053847d0ca11a368ff8b1b1d2e2a8a344ca9719f62992343c54109dd19467ea85fd100e178c2a0906b0ff918ce29082490a47148c1644567812a49aa280c417100511f60538009100e17f432c8fd50ebe1d846b885e6845320243fc41778a02475a076c661153d029e113800901da05dc05391fd01f22b8a053c0a7044e05dc07680090f7611f411485671cb625bc5f993208acf11f439b881501f208c4710863312de25d45f98b8724ea43e42f6925b0cb20ec40d38dc711d908a63fc8803102a0f9494e8e5b12de2fcc1148aa11b8e2a8a23ec96701f22b020bbc0a70d5a05dc6bc43db9a4612149614177814e1eec34686870d5a03b411380090ace194434483db102a03e43fe8b3507ca05dc1a2822918f90f6e004822701da029c35686870d1a1eec2b386890ca20f6c8e486bf23a21f044ba8b8708f91afe8ce86bf0a8241ac3b391e505720acc2f3829323851afe84585e30bd603042f68123204e49d41f2923112fd1a266d8906b0ece3a7c15c82b307b60a4c8e185e31e3e4b0a328cd29158236c48358e9e8acf1fe4401881507ca05dc560822912de1f048bb8f7123a108a61768bf3114e49d47558c6081f715142a08463012103e640a8c9681db029c3448227001203b435f80f90d1a35143b080fb0ec24a1c9a581d9902a383a07cc75f09d203e462940ed814e1ab46bc80091a8a1d8405386871be21eec35682270d123ef47cc806f0ace3f1424e897d20321b7407685e71c82050440a81d881db351400480a70d0e1ab43dd8df10ec23ef47cc86891f8a12744be90190dba1a342f68d1b0ffa205432883db0bbe0a4c0cb8229261602340768934a03317ac97893029a37102c0bb841923a21f0468d896e9f8b4b0c78f85eb031630aa7decf9f23ed351600480a70d0e37c43dd88030dbe1b84914817709c613ac1228d4520ce41826a2c00910060f943fc8815208e46446a28d3918be179c2f692a526bd37c63af8df09f33470c06485e29e73068c32b4e978cd220f26d8c54521d91676335847081f716742d29083031603ec07f803d0bd6083c36e81c299cb131c3294bbd892e4b0a4b3cbbd159a1ce456546b789d21a1c36f46538cd236c2319cafd16362ae46728a8a896b28cc1dd40f989d225ea053c00901f2029c3fc82312491029e00482270d6e03e435c84b50462029c32987c1126a0cfc02586330ffa0afc8029019034e106a329c23112da18cc32987f30ff9257e74b87d08fe70afc20588f5002e00548af80131bae23f417985691e7118ce64b87fd057e106482340a78ebe14ec2a2872b014e257a118c2310ff912d607c87f900110b3e274899a84630afc6a285a5173a43b484140f9801220545718633044e03e48e78009044e1ae435b8815059e1f0419f8e3f0462200c39b876705660af425a92c3269512d624284b50d3208e449e81c512622b7c6068ada8463002440a934b0f820cfc0048d45258616941188c33096a12c415884171f7a08e48e881e323850b3e71f896f17e624544b38f0281f3002440a8633044e) (ReplayFast.packedGroup 6 0x2b144068215241a20343e587b5211e16c41bd8a628d0f01a4330887f042a20343438b9ba3fe0534758435d86ce0d7489b46878f6a0a9c1768686842b01a403287cb0f6a0d9c89b87f90e6e085243fcad70cc201a43da856918be1a1e43289851f0e349a034c82110fe0cfc343836321460dbc1bb83791e4a35c462f806916ea2b12034c66116ea2b9c54d806915051a1e43f882100ca1a1c2d28f250aca06166b4865d0caa05ac0c281a88d0f21fc5cd836900ca1a1c40b8b7515ad377e2d88a629ae32be42d88a6c973721fc56b8065173635a42d68ad49ad320842b28be70caa04548504b9b80ca2e6c5ba88179042159432e865502d6470c0d480950126205c3d387a50e221daa5cdc8211f9e2e6c3ae841b030e19742b28b7490ff208443f4d019a8a2a0a343c8211f9e31cc5cd845f082e1064343458398be198494e8d3f1a02261437c886513da160c6574d67976a29f2343c013002e422c343806d0a1a4a12680cc5f15462ae4538930707620d0c7a04ceb9d06169266bce3113212ffe3308fa090ff01943e540db87ca0e5205fc0bf02c2036a400c66120311f2628d85130f4d01a61d88d0080cb01943d880688d1f017458c406980ca1ecc034458b86820d345304567a106004c0b3428398be2a549b58aa884d320940d3837921ea025480b406980ca0a0c03482318b4a168c094c80d20a501a65ff868f18be0a0c2c580650ace1ad40348b25162e2a3c5808aa70ad204a443f8ae282533b6458f406980ca1ad462f806916262a1c55a8af90ad23f645888e5b15b501a603286b5211e317c034880d0ffa1fe41f28737042a1be433086b50f9215a4762886519e223344cb802911922614497893d10023034771826926ce0ec49028d1f0fae289c53d85f9046204a40e747c995362a0c73d8ab080d319845668adf00d2203c67545679746162c3478bff18be0a0c03287c916262bac57c848b0ad241ec5888e5b1f9e20342b387f90ec2106c47ec18721e91f26141806517fe162c47e87c90df235a45628ac308da335c84e47c98f92335e39b905091fb0a0c0328bff0b16203c3fc87370f921be474b858b17fe0a0c032880f0ff21cdc3e486f90ffa10243478c5f0fe615042f185ed11fa2a6c57383b119ae250247ec6610ad216b44328d6715311a3e141806517fe162c68d868f1f9e20343fc88fd0d6a2b8c39b8adb042b2b7c5608ad70ad24a7437c86611a4e36244c28c151a122194606869b05da085453c48fd9746106420b8d7116262b245758a9f15f2122c176856920f62c443af9181241e004c47e4d718e6e1f2437c8d691d2d1f263308acd15fa47fc5778aa31aaa0bb4766468f80ca3c942d280fd01fe168c24b849520a6420c34787c9082e3ca26b4c6f90cc2349c4c2897f182a25046ef4c11982205347b890c715e930465938aef05d2431a141c06505061ad42c58f2517461a469068e41054e0bb48a190ec85072ffc2c580650d7644dc412828318be1a442d18485096219740d382a7182233dc58b8a8f165a2af497590d70cc235a267bd13f24193046589866120491a461418bff18be01942c59137104a1aec4cb880104d20a9c346920d1bfe2c9c8ff8a8b16262ae4330834103f60fac71885da850701942c586bb17fe44dc1b182830b464194615849501fa03fc348840318210a0e032858b0d762ffc89b8cf70bda0a9c4128997100209a4141868c99ef0d8c4128997100201ac85d86590bce15646b88df708060cda346cad113b2286c52a8b25162e2a3c5968b0125ba435c17686610ad238c43d78cf1127a2644459892f242244547698f7d1c7621343f7861910b10a0e03282a70b162ffc89b8363241a0ec41768dff23fe2c4c33088610d1a2df467b82828d1b473c346917392fe1f5a6ffc2ed1bfe2a1c0018b189bff19840a686f915223ac47904283904a1aec4cb880123fe2a2c58986610f5e2194459898519621f5c53886e9034e37fc32e8559050545ae72091438cc2053437c8af51d6211b4762513fa6da2c645488abf1f8a2aa289bd105250248348738ae4a20b4d2459350ed95fa16b45774eab9d562c62873c14d26c5437615d8210a1af2c9439e8b2ca19b2c4c39e8b18a0db209422250678b5a2c02116c22d14e9417e28d8734a04b2a2c5898ab914e22a8c80cc1d1019e2ec27e2c6f91cf531062f6936d15524db45968ad3163231045484bf9962e2cb496e8bf88507209414182d12452112a141c8250d764a8c4fc8fa90dc2067c141844c9f7b4c4c58c4f7185d21ce45904f3d88da2bd2755caf508da498a74bcac51d1b427c561497195fa2bbc2da8a708fe707643f98017002a004c497801f128224822e3c5c70fa121fe40787fd0ff21d7c4b8406995162ae443f80689cb7203c3fe87f90812102c3af8db5802636d268dc80f192d162e2c580650d462c5c33086af15e62b443588f25160215a43da8aa725ba0bb468d458b80ca1abc79286a30b1639065758d598b5a2be264ccc991af1162e03286af1e4a162c3578c6195aa16b456b458b80ca1abc7928c610cc201943578f250d621ed46ac8a811bbe2a64497897f11520bb41d881d11a7e162c1894d599ab235e42d685bb14d135e641086af0d6228341bc81a7023e197480b819125e9356633086b1193216b45418a6915360bb41d88d45869a340268dccf1125e))) (q (q (ReplayFast.packedGroup 6 0x9c43518d2717361a3c6a28af90d564ae26a2c5690b5a49f45988aee8d1f37e4354868e97371a8c5cd86ab0d6a2dd457c4d27904a1fcc5cd83770f952e6e1d882ed05fe01747588bfb25651a8e1768b9b19e223344bf89911a7e2d8c68c8cd90bee1be450989d1149a3d9c593427185fe332c40c82711c1616b469386a30d5e2baa693cb751a03159400789bd809a405240cc8250fe6069c1bc8dcd0d62283480b8121023e03bc84180dd05b2100c40c427187620bb413886b10d5e2dd45348a831a8a2b9a138c3b105da09c48af8a69137a2b9c0078d00937b3224007802f0dd2349c541427185da15a42d68cf1119a25fc4c88d3f16c6346466c85ed0bee1ba41388af5147626f44ff8f6684e320942b28d8104e200ba665cccb15ad349e19f8bdc999715a417682ff15c633c44bf85ad1a4e411c3748ad51912332c59386f91dbd322641086af0aca32223c4c2d70f11382e3d98af89be310248384dcd86f200ba6bec5b114ed350e204880b1c15335e80583369997335c9ab4c9f8b020c3a490c013002e005449049a98f622b42460c70b245120ee3d98ac88f131ac43cf422780d20194812822721362c8c56785c30cc22c5433487b716520ec458e866d0cd60bb457f8569142e29444ea82ff0f122cac912873d00060d7491d810710761ba468c898512fe22b45ea8ffb1f261fa41f78f1310ba20bc46080cb06aa0c3a41dc83b0b8615a452889d506ba2aec64f902b034e0d7c02586571bca32542ac80f32632420c7f992f69077470c16d81e512e6327a3c4c815126a069c32c85ff238630a49828df109464862138c4410f4d089e034909d162a1edc0349025159e0bb457f856916520ec467887af10ca25fc454889b044e1e2441d8b2b0fa61ba4138483b959e0bb42b48cf112fe0ec441d484f85b607944b9483b902a1f4c3748df10d7e1ff23c4c2ff2309089e0348acf05da2bfc2b487af113633c4454897f10ca427458a82270e1626a4595827193262b3c1d882ed142e29444ea82ff0b861f4c95b8b631ff620ec2fb8e3b1e260fbc13d827110e6213a113c069159e0bb457f856910ca264c678897f142e29444ea8b1d044e2cac1d887d316c619947fd86f70dea38ea113d025104e01a456782ed15fe15a44308b8719e222a44bf83b1213a2c546be8abb1ac229cc6a181a7104e35f455d8aff1b9a196c57882270a761e2424586bf0896332c1ba8a8ca13b40940348acf15fe427440f85fd1d4248e2850c94b10c142761768aff0ad22ca41d88cf1125e25fc84d8b230df219f42c287d6a1372bfc41385ad15e23c3449a508f833a1962826c5330a4a1dd26f3c5651bcd26a640889a8a04b01a45704d7d9afa1ff2598c73d16611bf637e81d317553c167b28f0484b3456c12c492b903e24aa811c01920453b960ca8ee49ee315ac89e43c98eda3dc2112c3c90449406619480e901ce470205dceb701751f160a287c484b30dc412c47c38f561f0a7f7c67323e124ae3dc892a80a31f8c02844b5936a12d26bccd790fe53f5605090a899b70ff466d4fa9831649527c3c18b24ad3d0600b8fa89dcb024c8c74ed982de4562766c6db215927d641389f49d83205485f4b6d9046428a4b1c5af22111e3e1318b6c80070bfc00141fd8cda07f2325c64b0f1d180e30189629d2f19a48d64e8d86b6451a499c8271265397e1768e5e89af207c26b4579903a15e2697c7611a5d00c616d80309cb70bb497d4e4b8c5e44b26ffc35f234935a6314918a9a37159484d42318c3e08c267bc6231fa9217e27a885e997b18a48d54125812e0492647c4f5191d32ae3fb916e9883060c7604bfd85223b924b9c375209907f63a081fd0d3525c639f8b4290ff1d2c1009200902f1c2c7f740698f6201a23c1ce3f11991a46187883d11511a1e7a2899e80d31ecc0344583849632f21aec73d07d61fa44c888a717e6264c1d88cab0bf217dc1ae437386e61f2a1aecf631a32213443888930d0d0a0e1bd87ca842b4c5c4b986e483b320f44bf406980ca01a458b866103b2168c2428ae3104a1fcc3da87cb14ea0a9c1b18377019e2af454792dd176106164108565030a1f2a0ecc06900ca2c042b4821503b22e8c4128b170cc22b4485187cb067e0d8c1b783770f062a9c3468a8f1152392a0ecc825162e19843fc81d90f6a346c39b8af318be2fb210ac06915c504a641087cb1ad2205a034c06500d208542d28231025220943f987b50f960cfc1b183771d0631042f34129842a01a42d185a502520a0c56d412982524832141c2151e4a01a4141880d15be05345724283842a169403480650f961ed41539059067e0d7489b8df91d06179c2f68582842b01a4032821505062b2443f89711a361a424b8caf915d6122c589856915922ad4179916b20f6396c588487f962620940ec87cb16320dbc1bb90e685070854412806900ca0a0c844920d158a1fe40ec87371d191fce412842f86f21f2a141c215104a019414183630f950a0e10a882500d2019414187cb06de0de462f897122d63f3c3fc8409085e14ec3f942838cc20854412806900ca1f2c19f836f06ee0de462f81d917360a0c3d78cf71166260c54541d9904a1f2c1bc8377009a3f3c65281d908122ff421784c10ab2005c6504215842a2b6a343c8b905e6309c43283931df63d4410090bc842b01a40328687241a) (ReplayFast.packedGroup 6 0x2cbc1168ae523ae43a2321c1290c42383441086430d5e15943e591332029190e09486210c4a127c3058e0d0b86148c873840d0c8649f23f8c5ad15e9190e3d887b317461ed472087f12382264c3f3864306d22cee3a38fec8c870cd40f98b3a893f190c24f4bdf95ca471456d4b5f8aba19720f6c2d7234a1e7c6e291a90e6504a63d98e0d025207b45af927d15b64d3c9c191ac96bf1ec45d141298d5e04a259dce3f1ab22d4c4978baf18761a6c2458b3a9083335c006449fa1062f8a0f6ce0d07061ecc3da87b1166244d45ef91e904b61c449658b5f22ae1b841ee849f0e6e346c7878283217e2b94823814303da179c1d383e50bda2102141c82105053c3e5989047028607b47cc85e707ca096c38885ed045a0e9c3708ae50756304639b883497bf1ecc8739159002e420c5ef849f09020ce468d83692355190e1b390788c6f1ecc608449d932618da215d135001a1dcc09e9107093a40443218f0f085544d603785fb22693cc6025837b02cd38363d98f3107162b92660d1a1165e1b8a608d1eb15c927a68e789e90716304458c49e9965a27a457990c7162d2fe65fc86e9257a473a4dec82519961fcc4de4b4b8abe19248919191139601c24b4c96900e22d2c706842b19823d026becd7d0b3616c48cdc97d14e92fe60268bf9022e406e2cd85b112f92fe659291db08ca2fe2119c6af0466411c3d287a705723e2c80d4421919e466c21051f78d5e08cc82387590f4947c633486d0a3d70e2c5714cc18ab2124c660922aa3cf16c453251e58aba18843d282df0862470c32d51df923616c48af50f99c7e477c8f28b53125e2ebc63390f8a3cb2be42b491e494532c0c57a8aa9091628a28f2caf9153e2ad41758beca3bf477c54c51e39b7e1cb28efcaaf15da2bac59f8a809af335e43129180a3af0eac6d5cdab0fd5472e56a937d2382264a8e4d00b0751471653f8a9715ba2cfc55651c1982a34245a991ee8a4718843128522a37f2bcc2dd8a74a35b2b5c56a909f15b546ae48d85bb124146a6808850aa34b024c04b82b920920ea41d0823d027a190a8cdc2b10f4935f66be8b02a32f2b245698acd029a2b428c8c2d109c9463e41287f306f2069c80b918b8d7608dc225518186f245ee0d39016a2df06940b94d6184b630a43724be386ce2f8c619833697733aac167cb750b3503ee5d185ed0bf6470c89180fb07fe0ff47a083e5257a0b3c37487370aa645ba07dd1c31772368407d499b85d635824beca71029a29b23c7cb830bc6473489a80fb002a1e3c8e3828d1e1d1276275902b23862ff496540fb885613ac81585fb0906266c4be80fb093945be5818af5213e2c628b5c6a3157d07b60f681430ee64e2404641ed812602540f651598286103c78491c32551451e59386f9163142de5548aa7216e2a7a8a1c2bd0dcd28a65488abf163228541a081d105d628a289fc9cd141e292c5b4513d9392282c5238b68a26f146c398512d868633ea7fdc0f706d23fea884c2d721db08241204ffb9ff639324aec95d074d439e206913a85c71e9c3ce82b305c542fe58b8af308da476a85dc6ef154142b607f9082a13b168c2d28f1f213915f62be830ea12717ac84985e6a1530d9c6c85079881a41e2851d29519bd24fe588893f19bd427674185eaa13710342078f40a0e30a340f85025857e1da280dc3a120230a441f14c8381ee320a7fdcc330671343668687e89e8f3d1c3ea4ff385ee20ca693c857002a2dac6934b978e6a417c5cb4f6780da01ac398492da03624b2697cd1d1016117c6808d2f208d3b7e78482669d4b12348084223908e213402381cd0445391e31c8e0b882a1ff26a2c2eb10c934be31c87fc99e71054693485799e6051442b4d2782864e24049863903da3a92680c413082a411a0f6c4eb03d933ce3b082611a5e13ac3734c8b890a12ea5cdc7eb0fce0f9439b8b70966313a46458e46940b0bac848483b889a0ac4223459b8b362be2351d2ff15790e2e97e8ada844f1ff41c587f88177090c11f82af042102a62e182ff044e182c1388aff13aa2944567856905da1894310862324322cac05486a3017619843348b15163a1edc59483b1046a2c8c39e835d00ba1f9c55d82d506be264c4c88209047622b45f981c5140a4ada11ac82705b21c2c3ac879e8177188c59580a905da2bfc2b48a1714a2275430582ff1c6211f467887af127a26444a48985125e16b4578883b0f6e2c545988b230e7a30e461f86fd222a1fbc0f9848d1e260f941f58abb19520cf411a8a8d01be11bc7ad80ba9663207c3118b2b0c4a188490c82d90aca362c3d3873713be1f74679483b8c462cac3128621243215a43058b2910762cc4591483b876215a471885ad15e2264449e8a1714a2275441382d90aca362c3d387370eb21ba43f78b1d0fae1b442fb85f9048e445471d46a395c209c611382710d46198441d46a38c46188431286a3173634043d986611c81340641282ff0d1e0174665c3771b212e6e3308ede8d471ecc346c66115b50a0e358828284e3089c31186210c4a09c45698ac10f622b146298ad105fe1a3c3d9920a84e31ec417682270c461884312860b05fe332c412827116022cb42b48cf1119a24bc4c885ad15e61a3c59290d70fde4bac1b187b30f96444435a86fd0d191a3e40c86af1a0109c617f86250c42188c3058ccb104a)) (q (ReplayFast.packedGroup 6 0x51c4678bdf12c636c43fc4963a132233c311814717be01949a58be30b5e188c9a580f915622f7c3348095223a019c4b18a8297c71d6c8f287fe97bf051c444862317be30844e58eee97bf22245dec5af17792efe531899b15292ef68af84a315ad233e0a38e47119e257e9628c20919f051c46749538dea1bdc42849158c46257a467c62313464d2a29ec4110ff9051e0a3881515b9051e31c88cf1022222431181470f123bbc3118bbd1e49051e31c86231112233c0a18eef2586125c0a3881119fe4b0c242853d26b217b46a489851a12348a301ca7f06a62992084c6ff0211051e3118915028e30844e592c4828f245492489531112188c3018651172a005c00a81468c07254c31187fd0bfa33dc5df8767002e180c4ef923321252efe31185fd19ee15042f149538c461ff42fe90ee922b20544038ae29113188c1ed8bbf147a222448a8953163a2bfc0548abb159e15a43348aa505e633c44bf8bdf1646329c5704bdf85e63f646e38a8d07562b8416a836b081211125dfc4170ff928f69568c2092a70f6c311934b08121ff2444c3db122a28f459489530eba222492449538c46254c9244a3d8c4628f4328491587b6188c20987fc919f188c46743db977e201c40a881115c62b7c56e86ed0cd2245449e83da922b2fcc48a8f03098e17b49ac4bbf902a2b8431cc815269513be31c8d72828f004c849908b0026051c2774bb983e628c24e5c191031a272c5e64ba3826606bc1cb498f9eca263c7824b4b8e822d2a5c9c973037a08425bacab1068a2a6a5b5cab9068a2a8a5a9c133072d0a061408266969708040554b3b95e211b458a48cf8bd6233c2d14b318f762a6a0f2c1e500e128f63ae8b9294530cfc8bf8e2493d31114225912322720a440b483e08f272b0441e8a968f1f1e4c3c749cb919e17aa4cbc365009644224bdca2b1f1e289a4b4c04b2029255661e8b16927f105c8c14921a62a437c52f48cf8a7a118484944df86ea36b20a3c06d09be02340a3484184fe110a40cc4090ec21ffa3e3c34115751f1681585e30bce138c09b8b2f1a711e3e15686e08f13467451e477385b63782399c2dd04860a3c3d0468f888e4cb4225468ba6fe25ba321cb1d162a1bbc59445dda0160cf2291cacd1c3a2ae227ecd330fcd120e28b8482893f09fc133449d9dbe0ea2215ca710b762bba1bec7f3104a130c665804c859f3054341830510c909c612d87110dc109a60368bbe84672a0c6a98afa846325743e241ed8d9e13f43f44129953e0bac55a40fb95ea01a62dd8a76801b003431180691f4a34bc00fc00d208a1ecc3da82a70c4601a41c18fcf101a1fe42088fa50462007c68085590a8219742f58145236e49a479889fb146e29fc56d8aad13562b7a00fc00d0f661ec4311880d0ff21cdc0348fcf1f4a08c400f875f239e46b200fc415082624845b580171b6a004c830915f003e1be484f400d8f7e0a9c00682710c3e01a2006c7b30f6a1ec407d861f0b4616940068129104a07b48328b6d132e420c1fe823283db187c2d2800d189a3c7c2fd91c322461a2c1d083fb07fa42747cf81a7030b14dc32e412981f6187c2d287b3025238343578184801b050c0c8800c825303ec30f85a3090a16943d987b50f62313478f85fb0bfe470c2f5868b028604a484e81ed050633045ef41ed8bd6050c4f48e6d085504a607d861f0b463c7c2f58143189a470c34585ff0bda12142d287b30f6a1ec472c81a902522084660865d0aba3e7c24f840d07420eac8df8e3f0faa261460a8d0903da2d4c4b3869883db38fc4aa8698825303ec30f85a31e3e17ac0a18c4d23861a2c2f684850b4a1ecc3d8812907ca426c5ce833323e625ec0e18e3f239e07145718ae50fa20ba466e893e82531ec430f85a3090a1ecc3da842b13d103ee3d987b50f6204a441281ed01f6188431282690d1e3d045a589bd0f8e336c89185fb0cbe069c6be42698f661ed43d8826907fa3d048af881916e909a61c187b30f6a1ec4134800f103242fc8d5913b059d09a65d1927d231e406a07dc12903da20941c187b30f6a1ec407d8ccb16da265c11983ff07fa3d042ac86550cba470c0d38bf88467448c006877304d20e840a1813d0ec61cac4b440fb825207b41c187b30f6a1ec407d8a0d217e08cc6bc82cf166247a4388826922ae0ffc8ef42cf9c7e28a459d90f884d344d410b423387061ecc09481ed0f6a1ec407d90bf141a09a4167811681f704a40f687b3054e1ec4007916b05d608cc1f283ff01f638fc755859b0ad2219424e40fb81f61e3a119c1290f621ecc007837703da00340a1813d231e08cc891807105b641b2119d135177107b641283fb06c630dc19a823303da1884312934c83db0d8c1fd8825108207b40d389972246111a119c2b5055e0ea422581a7201507b61b183fb104a1ecc3da800d108235bc3f981a71932462c09041298f661ed43d88e0d104204a431086250c8607b435785650f964054210823306fa04547a485dd238508ce357842123ee08ca0f6c6430252182c70683830f661ed43d881ed0a4642fc57291cb2276455c1f286e9165e36ac1d589ca83db190c09486250c42182c70688210f661ec43588283009e411c16b8be303da10848dc88cf0ac608f43c4828f0e6507b616b86b10f661ed43d891a503da3e2c3c44be3a276455c13083e50dd2) (ReplayFast.packedGroup 6 0x109c8b049d38c56274a749d1771d2629ca6bfcd7f13913d3e0c990169e83439415b8f3d87fe004a117c22f08993cc603882db24f13c9e53b834b157d024655c834b14e1023e39d8b22811b0234048808f00253c965018a3f13822c045818ac515fa022457b4f0f831a110a782d12307fe1122781c5ef161d3bee2f78b0a9df3183c5864b599e262d645a14eef83f62f4276fc81f13ae111a76bcb2909fa2caa758c447089637749964eab84fe0b92736cab9243a2a2a723c35b1c99390640886290ffd00ee025803a9c2b15ac8484041892a01025c4c9e5171234e2708c8a512fd38360ca907c8c7b18f431d80129c0f00d401b8a3513e50aa63f382a90fd530161ba8c049c072254417812f264d37d62b88bec9bc3004c31690729b8b0dbc6dac8250f9536c64c289989b5b1064009468d8d1a21926ccc46d14cd362e55b8f91156935f66f88d79a0ea38440094d738bee1bd43e848d186220c340ab827d11a134e61a48f269a6707ec697cc4f0ea214bc34f4d2787f60cf25b2c96d16ae07ec1a48975170e1a6c3d5832b064e05f4335869f1eb6223c2d980e501ce3dec4168f8517e9246e69d85ed1c91159e2f78d3a8077159435984c2802f0b843598d8a802733dc00a8017002600ec5b2915f0b62246c69387b50acd349e67b8b6522be16c448d8379208d0cee0e881fb0cc2087419d888c9a031abc7a74b65802e004c00a8b6499ef0054009801716ca4a1c90c4cf38aca12f236ec06b04b643c2288c1710c1103c628885170cb50106025837101ea03c436e80408353195432e816b035133762a284c299af13343a486ce99832094665492d87be24b264cca4300ca2962632ced71ed530ae758806509812fe67038ac097c7385455e4bdf9c062cb25e6cb05161a1bbc5834bbd95e611b458b4b938bde2b8a51ec62b0b4928c686b87e6939707ec244873f0d3d22d61048a308ec71f443ea84f902a2444a383cacd187e2b22052c6fb01491aa655f81fb146915263548b1903a23032278c48709122d12228c451092112be72c8339066e18ac3138c3287bb11ac1778707073719c446643339d6a450a18dc37500962e4c120403d807a09660258c94821b2c140a68b08807b1ee4086833304b203d4078831b0d6a0024278814901ee0dd402583dd095e0b5415d82390062076c038803d08e613841cd44afa106108c24b83bf074e096c1318071007a11cc6fa43dd881241a48414333821a0c6c12c86ad01ea03c4359837500961cac199803d116a076c92184af07ba278c84190690ec6189c2a449638c76168a199c4f104b203dc18d86b500121ab4025801d092a0ccc25e8473227201c40f1803125ae0842278c37501b206846f24333a486118c284853509e1043612c80f501e20dd40258333116a125425e919f0219257e5918979163904361ba810d1bca0684467410d86ea0364086895e916b00f40ed89e32106125c25e853920c90cce0d38332892700c4038433384b20c6c35684af01ea0dd40258de501b2257c239931903b6278c8418627066509661ba896301e6124c06c810d04b215642af90830806257a12cc31b12c61ee435a86b30d5a22d484b84070c5a0962249c3750925258e1ba804b12c645ea004c0650011258e18d86b50d5a1acc1ba804b0322066c0c98de501b2257c03789630962272c5ad90971169272e0c9865692c706444af8963263211cc2af84bc92c706444af81930d5a007419944c18ad615a457b43338abe12f465086568637012c199809501ea1eec18d801d20b90c6e1ba833303363794079804b063602ea199c3750666124e0d38de486670dd402580d501b2043436e93190666130424984952106041416a90ec8dbb00740ed87bb190a005436e849720b50cce98c8473227201c416d833292bf44e43c580708667245412084430666084248ac09701260b541208c330885233e89c919900e122d692688898b5e215e2cd8b028dbb00f4082820783b6081c11f40c786a20bc406346b78a76151c32e465185fe0a9a31cc56b161d188e1bb8ae48a031ec459644ef958e346454e43d9959e397c552422780ca46ba0a0cf3d16310196006806507b2188c0a0822715c10f6636e80658282188c032907307b1117e145829108910f660a0806507b24d2c6f88bbc87b3188c6108a3d1dde064461540658282019427483d90c72188c35b43d989d21d7c3118ba723d217ac93783d880cb050403286390c46051c61580ff1ddd051e3b0850080cb2054408814115be20545568623102a201c0a38065269630ac77c84eb01be2b8c56082f308be420c3b08d9907ca30cc15892b514fe22d419f8b33225e090411d80f103b600ea22fc62301ea062c91b912f0bce25bc2f68bf31a7e2d0454b87bb15b50f6e77d8398828f215c6938cf3002e420c0098041179a4a1a0a0c3db0282051c277845f1645176e4b085da89df05041ed809512be051c31184ef01f22b82277c1471576051c57f8569163a1db43288b290dda1ce43348889159e0bcc2774889828e0f6c31189a315c1194631186508b3309148f844ef90ca25244c289148283051c444862324320f6c0a089cb184105060a3888924320f6c7238acf09de2aec1798b1d15fe15a4054866912c22a9449e814115c21afc0cf859918ca1cdc5da8a8c8283051c444921907b6050457041478c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c32c88290416187c2f380650f7616947418c4d0b46195c2a584b31f520cfc1ba9281244a441413f8ad315520ec472f85871a7509fe39e8ef68417082c34981c284631ecc11880650c3e49841188c29027a1c5c8e185e90c3e1c4c30592a10dd21b6c1d483a707ca475a118cc29027a08c47c781710bcd08c6614813d17c21c5c5c1827f011a2ff40b7823084ff2e0c27485eb02ca051403884d9011903061fd8fdd12d60f1466d8445088e3774755827f00e230dc52780c1011a099c62087191f6a0f7a769c335055e232a2bfc7a90fa215fc33e4bff8a36111c222816b051601c25f5c2b122a9007e3d88ed315de007c2d68afc803f416400f4167941a408c3da8166803f3b4c5778adf003e16b489d8afc803f2b7c3da8ab915460bac5f583e506f22c9400f8b090ad620940d384470f660eac5898bff13312fae55c8b27164a007c584856b1da62bbc2d68afd0f6a2a8c17587b3162619844328cf1119a26144978beb13320c1c5d64f21891615c47bb4ed39e422b7c0838ed315723e54153511583f6223445b893d132208747f592111a5e3f527cac2eb094229344e887b30f622c4c59286610ad617bc4668865212222344c287030e0a2d8c428884b008e3e546608a8a9f2b07ec1a08f949da72b7c88a8ed3054d44561bc880f080e0cd43fe87fb1b66151c8244ed395be1ecc89a913b15fa2c9c54583790f622c945898a4d1426274441281a71da648341fd8c7b066a112c1e0914a9da717bc307857103a219841768e3121de1ebc678893d10f222cc4979211222a174c7698f11129e2da60968b68a2770de4257c0f7095d44d66608adea2673d34208880d0ffa1fec317862d20913c8600f8b089a8b0bac7904c4b98960c3235acd451571152635a8b27216e15245484d8b9b162aba1e6c4110a7a1fec2a3919d0ece43ec15c8ec707520f34060814885772a5c1759132841f0aec107513394fe3f6456e512d8c521fe2708ce110ba5447e04a819f0c5643d288ed19b14ed441e31d90daa1f31d7c3b08012808729ac5748a9d1566010c54248e39546238c54f44cd899a447a877c2ed10cd43b61f58cf8a0bb16ec52e4a11866e0cd482e8a10a1d318144eb4d7b9af6004a873c56b160943962b58a84a1bf10ec0cd86d924a5403653085bb155d355e04a80930ed52e565ca8ff11aae36b2544ca89150247b454140c3818602327f8d00d0efa3fc25dfcbbf155543463fd81950ff142fe2058448a13b05941d1509b94ca16ec56a509395a60bb45544bc397862c12346cc5f0d19238e7c88a988a5714ac126889911c6021430a885ea117102c0095083834e209c22650739aae232a803c2d90812112a7cfcbf3118e1f542e983ab02460e9221ec7a1087a1e72795ca890dde2a1a608c51b17fa3e7a077ca791c4a0cfc70f83511822207c547882715162054548805d14fa3cac52e81a718f60eac1e083c31b66452419a80ef03e6401c0a4907326ca2a22839d1c3239a0cd4009904916a9401e1d481c1056a083263dc44318f63dd68a58334982329740d38a7918223cac22584470512452c19a8f2b880e0fec548805d14f9304652e81a71eea3bc49328c109de33cac5ad4c1194ba069c6a58ef1002615747ba85ed14f22a3c608844707ca101c1fd8a9114fa34fc4bf8bd50fd6182c8d94c11951e29740d38d4b1de2004c2ae8f750bda0eac5fe900707ca101c2128a9118224882803c17114ba069c803844a9de329747ba81a7080a03cc7788447089605c4803c28922920f827bac1a71a963dd400980f3200d417600c820ca00f069c6c091529eeb069c2ae865e9e570f548684ef1834e101476f86050ac642ac32d4d4b85b2468a465cc970946232a661c4071a96128c3fd862d0566004a638c1a70cbd06de33688cd036e1a723bdc3990ef6175a1e9c3d312ab207c3f048cb8c5a004a06bc0d701191df6316877c907f111c22682b105c91df631780128ef721e446546d98eae1d64009441d81923caa1bbcf750fa10dbe39f8ef10edd06c61a0841c831b1c2c597870d0dd21cdc3ac86d90eae1dec3be87810efe1d54009818d030e41cc8418cc3165a2c5c1b7908b154e2af458b818707ca113419f841d151e06c41bb8b2883630f9458b8abd154e0cfc20e8a8f06ea29d44aa8cbf01c220fc50d8a55029606c24aacb17116e22ec4988b87210225542df8465090a12ec579441d85d6347c6388b7886df198455e8b2d074e10745688c63151e2ed45c3844d06de22ec69c8b2899871d54386870b0eb21d5c00990732106061c0c687810efa1b6439b86e907ca401c58c8abf0cc2424c19f909b083a2b4c179905d18c6330c548505d95a6107455f8b1907ca2aa473d8a9106ee417468c509b8eb21b643ab8013031a41cc1d35093889a422a803c7590eae401c0094cf985e633e2845c3a70839420e2028ae315ca401e0c381950e6e1ba41f285530bda401a839c187032a41b65fe9006a0bb26144bf8c1b17aa1fa494746e58dc215043725047832a004a80dc35f186d24062068900a0232bbc579814d15d50c1660a890910ca2eb4182858c9fdb3afc4d34fcf8e7a269a7d2c4150826004a7cfc3a30bc205940384f9985d644b25c1d02b170602327c7c263074d3e163a983ed0fd134d64138d349cab19ac72a4f658816102400945cd8dda194c2e687d6884f) (q (ReplayFast.packedGroup 6 0x156c89380f320c2069c6a54c79880610140094b51a2ce391a2adcfc316a2372c7ca8c790ab62fc463f81f30c16474a2add1cf2046156a63ccdcb01ee42322adcb01239e156c5ef833f0ca22c7c374879d00122f343078c791e0d42365808651211316bc32150238a8e3c327e1d1cf067e372c7ca86e9080e36cc19a8fc30eb646527e1d04920c21ffc803864927392d465068dcb1f2a25dc3288af316a2190a7cad38515c5372e7ca8d9b1b963caa7dfd0bb153d3e565478a751b970d341a982a70c85366e53786ef14d9359e4139139088e11140d28cb585be01c2627c77d0ffd27c64f8818b003127c69a2818b029126d640a8cb491a7067c85f4685a3664e743be42dd85ba4362052c84d014a074c3424707989e1d44469406393522b3c0318c188a630d141758fea896b1d445e5422385d60d141dc8dcb1a7502be40987550ff61fe436f853f1ec9018e4d48acf00c61f0419f885b0b5e16f4562913514c5018e4d48acf00c62a540578aab158216bc56285bd1d1a298a057c9a9096a0024563896f00c62a543dc8ad10f762b245f985ef0fa242243598a7d196e2b2c37486610ad625d45c388c7159e216c0fd8bb517a21cdc24286df098e174430585a31f85018e0318a7d015e26d456940af92da2f544ba8b87096a1acc56686ad135200245638fcf0e0e1cf456284851b361f9a031c06313522b3c56085bd14c6414c7e14063896a26a4567834f0f8225b45ab8bd512ea2e1c4ad896f17e60bfc5558c5f03f62de451a817d015e2b341118f9500c62b147df8ad2815f26a4567834f0f8225b45ab8aab05fe317c5bc81fb146a05f44ba8b87111e25bc6178931042627dc3b686a515924234330910323622f44057821d0a623f524dac9a9159e3efc9af48f58fba27c225ac4b51f85232e40a88b5119512d6560914310b60c7c7df8ad313522b3c25a87bb0f6e2a5462f8ad11ace2fcc3e0897512da256c5c38bd516ae3fac031882711e9018e5b1831f136a28cc4fb8acd267a1cf481b8f6302121fa45b38063053a34bc3bb81fb1b7523d68a1885b1f7e2b4c25a89a9159e1f044b68bd511ea3c3481148f58c16189c3158da311ea08d45654d6790b626a463e8ace89af069c4138c04896b450c42d831f1f7e26a45678ac90cc212d462f8d6715a2135c56391498ad62cf26b3cfbf228612d44d487cd0f7912d64d48acf1592198442d82ff0f722b4490687c1104e15944b7897512622fcc0fa8b87096a1ba43ce87a70e6e0b846b344b597561f443e982790bf212d28a1caab1582414c53189a90b7a2b3a829c361095d3efe31485a30b4a414c40a8ac090b72b0418f89a9159e0d141a5885b152a00f453146798cf23efa7cac9a91f293f0e4d4935f159d36d62f78fc298a70d8c6da4c078322040a5dfc617180d26a63d989a893571a4c20e49a993522aac6298a63135616ec5618ac106c61ec401791969353314c531800d158e15ac5648661063e16ec56187b5152a317c67888a91f322efc8468cc126ba26a289ac4af1555314e4d5800d226a2b024d5cac9146627dc8a482a7208a450c531880d20b237e45628a7d18a626ac5668dcd1581450e2d89142a2932b0c2d69143a0b22b1289acac70ad62b243308379226a2b0c2d68ac50f622b44906800f0f6a42345d6892f19e212bc62f51359b9a48344d45105834e0d84225508b8d6635d2628cbf11cb2082462849f185c2159435980170f4e1c3438e872513be27c469a81a50a8e2d3c22482bf0025408e2de8a629f6b07d49bc4f958b5e2b3a629caab18a62b046efc80d06c6232c2038d4f057a0cd2629cddf0f622b443d98ac1241a37346294f77a6ba34ea79cc2f101960c42468c69320ee09d63be87fc84472b443dc8a9505d61ec4567834f04261edc8468ac9136a28cc4fb87c11e7225bc4ba8931185e223c7be83111f32055c06588d10cfe39fc74e86671f5e3e8c13a822291a32b443dc8a9504261edc84687b1159e0d3c17587c112de30bc56489311efa26d451988d09e731edc3dc908d05ce2a5278cc17b03024a0a759cd191e32351a72fc73923e1382e238858c9bc320546384cd78ca617143e843cd80ca0f3262bc7ab18ad0dbe330836e925b019449640bd80ca02f2599c7bf00a11e260c78788945301949b7478f8cd2335a0a2ca29166504e6159878e811b04e4046413f827e023207ec0fd0119034e069808c81ab035404640dd828a0232056c0ad0119006e00d80dc8293006c0a4401980320522081c0190205041600c8104989b29ac4cc8a7498832e4c56c4567a6ba159a5f5c559092e12ea5f0c81520ee232a0b4ca9d00ba2b1a0afc16902be3e3a598c01f14e127f60d28eb2905315ac56c480f8c7a1c4e70580128db7203c6f887f90ffa1d7c8454693a0ee10646f044d9901a107420a84131bc1107640687fd0ff61d843be427f9d362b92118c73d1769082e2268beb088d04ee4fe8a4f011902a68e1841c802b00543d9870b027600541188673015200543d98713046230a438b91c304160194744420b8dd209fc105924884ff1cf44c3897f12b62f543b787e7126a152c3058f3884174d7c3748d190b5e2cc209dcd171645005638b91c318524d6430f80150bce13ac064c13b011902a6054910c802b1ecc38b91c30462019461487130e161ba49ac861f239a032436d85e7002a) (ReplayFast.packedGroup 6 0x3d2432a8115033a068c70d8d0100261174644872d0901044606186af10421f2c411836906e615943d881670f66328422e800d1a02144408881150b4e197434680970d6e4592061c6af104215943e588231efe045432f87ed0f66346c32e85430222044c1b483730f62059c00684e70a221824035816505c607c47c5868d092a18ac061801308424e24199932e8d1b182c260863f012630c48b28ae50e6e1a323f6c06f0a360b8a346cbf90d1a1fb2652c097012618fa411c56510421abc0268d01098a11744118c858f661202641ccc115c931ce2268447107e0ac4037806b0c12196432f8cbd032a156431f4c51960618cc55f4c019802059c1e44c0185d2059c5934bdf8ad625825c2cb090e762c1a59ac3c9164d26ae1d8899a92e325c44ae85e70bd214fc009497182862e1247ec73b1fb5097e63c80130f16082412f4289880e0d840d39105088e0a247ba480d9f9e342c61c474189a61742389c7430c2630b235ac48b15a91a1e5ed869e89b31df438944199906314220ac5f510a1059e3d98166830b18a42d1818521e90aee3a0897082cf1ed434382a7208a10543be87f70ec21d7415c8e3f03b20aec7b587e320b230ac0b38c1510ca0bb417589a917be362c35a44158fc641646159045054e059c3438737101a1ff415f84150832004c3af853b1c7e076432a85ed235a268c64b89a918be0ec46b24419812a23f220ac687057e20343ad8c73190a004c71f81d9030e106420a865918be4d742f68d6482cf1a1c0b3877d0ec238fc15c875d0fee182c82c80650fc61ec415390451856473c15d87d3130a25fc43288a505da0bac4d48bdf07522acc09185ef16ed106e2f78ab285770eac1d883a11351059e3438167101a332c03287b10ffa128c65282bf0026156435b8655212e069402686090a2e12f20b3d0590d0e20343f190c5057e1ed4615816709b2104420a80130ab21d6c0d48df9003e0aec556416782ce0a9c4d482ed0fc6416461587b10f6a01948228e3f03b24d74678897f18821f5a0b3c2a713521ed434390c5057e20344d5841b208a061c9ae86590bda410c17687e320b230ac0b3866110c92a7e15f92ba8d0f1ed4406841302ce1a1c1539059208a1fec3fc860b0efa1984204806513520ec43f18c2b10ca247c4c28ad90bde17443eb84c70dd24a6c0ec4687901a104c3438c5e88271fec3fc84130ef91a1e5ef8b35135110768be90d11a9e004a0b3c80d0d0e1fec343841d16222b6c0328b050f6a20343df8ddf20b2444460087fd02522ad457c85ef02ce1df471f88cd19e2350c159893d12fe2c4c2d892150fae29b454383ab24f11b6e0cf80128d0f2b6c3da8a9f101a0f942008409080e102c62f877d156a004c36d8cf70d6e151460081a70b4638fc536868715f133de56d84090efa4142642c4090816004c3be880d21b52f7e4068411226614f43fd8c2106d218bc3be862d05722f7a600c06521cd2f7e8e490fa8b17162c52f834715252f360cf844708960f3c17241d983b24e12504ccdd0ed504760918b768083125424b804b0082047408f80d5033a076c6428cf6840f012c10385651bce131422e80d5214e0472485c62b2025203e883880e904701b42b185171d9d07663e684590c861ed43e684590c8600345e6856b0bde38fc5048fbf12162f7c41189a903b234fa411c8231a3a2f963be89a292171f8c3e684590c862824485800f17c9242e3e684590c86059c0068bcd0bde28246e6890b1f852f963e684590c86282441186e91b3601342dd8fc30d5e15946448b6d0f3a386c3b546bd8f3a1e8c17086bc864b0c944664be3904e0b842ab45db8dee368c3328de919bd155e2b290d88a5b17d46e8445988b216f46cd44599802182c0d38a09104e1ba43e68d59179a2f8c2b2868517be11644bf896d13321f041d5833f17ca06f222cc56b0bde176c50487cd17aa22943f387eb05522ddc2e8873702f214b400b8557037a11626acc61f0b5e408a600ca09104e3c345f1c5b91f852e362ae81e096a3300445d490b88da37341bc856b0506283473a80c50b1a242c5be87b51fdd202e1758bfb133519ee33d858c8ca320446bb85d58efa1fe222cc0530bea34ec0a885d50ba6116429686c309a6283c75e45db8e061bd458841e1902607822adc79f1bd61daa0b3ca090f9a38fc0b38d9b001a2f3487385ef0f6a3efc067855b025233c4482858d134211940078565009a3dfa2adc16714120d8c01789a082cf1efc50481670ab6003c56d416795b60da45048dcd1f862e3450480f70506059a2adc7cd0c8600348738e3f1e5606f45888a0917c607ec2ad8bdf10161ed409489610bb624f41f28d212445156e3e68be30c8600348738e3f1e5638f45da893d0f6a04a4466439b85ea0e6a2abc55716221c1489f45578dee1bbc89e41bd9ab2156c79586510c860d245f18f951b960cfc8e786e920c2209c5f88e471e8606f45a880f720ce0b7c212831d01b243ac03886bd0aae378c3ce50679bd611fc63f86bca0c3156c81186512111408e57d86ef15f119463288d598ab6372c7ca91cf1e563efc1a7864306822f8c6e68fc3141a25dc5c6cd590dde2e327e1caed0dde2baa2adcf951b96473c547855b154e0d041a78be30c8637345068af312ee419a2adca8f0ab62f8c1a487b50c85156e7ca91cf104e473c19f8dcb1f2a))) (q (q (ReplayFast.packedGroup 6 0x1f524a9c2ff069e03bc1a28aad09ae4c522e6c2e107db209c882415997e619dc414815913aa036c3b6898f112621c45b18b2b1f020ec43ea8d19114e30bc17680030b9a0c4c2c080cb12a623341f6839482b33e040ac45cd804e2fcc68c86f907621f542828f631b8e19dc45382ed106e215403e8877110a226446681d70b9a02e44ce415982b2009c5f98d190df20ec43ea85051ec6371c33b88a7185e0bb45b1898f10aa21c444988850b9a254c187834f03ae00144cec1af2651254e5f98b6307621f5468c88a705da160406588cd026605e44a9415997e60ec406d87d51a3214147b18677114e30bc1768313004a056441b885510a221dc44c8581019623344a983ed143e3f2a1f6c3ed07de3d445a949539a8e48144ce8f5087bb2fcc1d887d50bea34642828677114e0bb465e83dc81b72fcc1d887cd00ca036c4a8cc410fa913262648d469033266458445cd87620bb41ca8e5b054213221eec07d1199036e1ee80651052251c4538bf307620bb42108b0b1646128c58e89cd0b9a036c74f44a3902a37c425147838c52205440c87828843254421084a3902a33d4251875f00251e0e40a8d7888430ec45f9878300ca10824a8c3b117e61e0c0328951084310843ea4951902a37c23c1c81507ba2fcc1d887cd05fe0e0c6e38783067e0d3c1a2835115162ae45388407034e441475884471bfe0b6c72583e10efa004c62781710a76196a3c1c06507ba0ec45f98dc71612284c4e88c2f176619dc5f983b11a321f542fa8d4f12a50f760328677185e2fcc1d882ed0eda34643ea86e90a0a346c3c186c10dee07646a18d5917820c3c791895300be25441ee8d651332281a6b2c2ed0b02032c7a988cc87bb1bdc282858107b9356640882ff067e0d3c07782e10d4e2e343cf875d0026102c7fc4d4f8a0a19dc45383b105da32bc65e88cc9a872fcc1d887d500ca20a477d4d1da00e1df2657c6710dee32ba68dcbf307621f5403287cd1881342e22291b513d134063308af8968b285c4ea8b4499eb1fec3fc84090ef9273667a8b0a8f0701944148677114e30bc5f983b105da340443a81d9160e283c4e68b111a161f5c5d985f30bea074c4288cbd0f0521d640888749a17204458e8d0b06a2069c5374d0b85fe2c741a7834506a203bc55b8a6f080e3012680c67310221db403288290cee231c6178bf3076221d48398421163a2c1c4e68ab70fae0d142b58e8b13362ecc537827b034e328c27c85d1248e182c5f34cf78d4e403a5b4c82913aa285c33b88a71a8e4814124812716d133d64f08afe995f229c72b86c9195d32f62e58e61035e396a657ce35072d27862b8896080fb09ec8b1807c905300344148bf30762059c4cc8b0e8c471ac431187ca8b170bfc2c58a7b068629724cec07f026520a600688291f023bfa414c3b105da053433088cd105215ac584899d001e43924cecc2f12620744735831290eb128c36c8df10ba919de5f98d3f0bde290c33b800d14a119de2f78a43185e0ec417685bd144619dc2b48581147e0c3c0ae8345145d19de17683b10bde16f45118a43185e19dc065830f068a28bc0ae8e048cef0bb44668bf31a3201d40398053114e19dc43a889702663d4472d467785da23344f0899d1f9501f633b807c990b17d469d4c7585b2209c0d3908308962ff48b84c7380de01ac3044c5196ce13e42818fe90b192f3e55f8a770b7216bc57a8e8d1605295e2f68d2c8e430c743dd81ea8d570cfc2268ae4817701943558b03164e044c58c800d165600242f691c30bfa2cb42de85b914ee2bd40ae80bb247a2d0205dc04b03c60dc402080bb003a416a355c065001a497a089c0650d56044c7aa46ab80ca002435580fa8227019452b85ed0e422c9c3dd87b31656470c2ff87c112de2fcc6a48d6302262c846b0825b0bbe13a437090251e111c8603287b316562f3c03291c3104e0b7c39087a70aca25925e7c06515c91aae355800894af01943dd8aa90f662cac1a88a7714ae48f25e4c0fb15220d3c5954bc3957e2e061a48a9094af019452b4b3182862e024c1c3fd262e138c10b4823979e1de2400c7bb16311fb6333868d85f233c231bc88503ad044e0898ad28bb731e478a45a78dea176a146c28d02da01c22a4c8571786183c280c14d161913d62e986f90fa225fc5ea898512121f9c3f582a90e8605e45a188e10a0213d423484d28a0332bc2c680b11d75139e59885b115f9120663a901c884317bc58343738abe11e4262414187623d1a089cd3f155103ee089927d0f6a2aa4006863902262a443d98b19028203ec0e88661179224bc1998369095d0cce67a8abe85c703d451e4117833e3c12089c113104a2b92089c2a715ca1ecc58c82ff02261abc59387b1165a152408b86f916fa0d8c4c3800d161e17bc3eb83ab076231cc4d481a5186e27c48ba4117957e2c9c3d98b1915222cb47e281168227044c6e287f318a62aa453b804d157e2a4417183830f62045c68087b3090a200458c4117965a0bfc3d9811685c7140457289a9157e2a4417187b3163239ec7e286e9164e322465e8b6c85c72afc1a081fb05fe424c4d48c51116e30bc3d98983163107c62f7860f09f904561d0840f081a004a089c7b10186059c31b4111898a130c22e8c8481871abc410856501860444037851905c5044606188230d5e20843e585650222) (ReplayFast.packedGroup 6 0x138c1e7828b1b5227a207dc0691656005458c87cd00a22b4c55483b100123a044b78a910f824a3c19f835114ee069c0ae8b030b662bd412c804b239a03cc7c3825f172d02f60348d2d1655014602880bd04c20ff41d48c111d9a036e9ac80b0817b014405e80db1822085c5c184e30bd22e4406e40db817a01a459583ff22da13a406d86e7073e089c2f540db89d2014400a8b19031a32ac2f591e901ba198407d40bd80a2005458c80691656098c05e8ba70e6e036c8b686d90a8e14ec330815307f62afc0338a91017647320a9c051182210fc1d040db87fe050c1d440bd8dae13a479e8b7080a301448f08fb113060ffc274916c80a302f406d91c301ba01448c9897081f713ac0348b2b00de49bc2f0845b0e6e32ac55f85e30176019c54840bd878202f206dc4eb07be4b2c8e140b985b601c2058d26100d301a464180fa80d31ecc58c8af5001a198431c87f1160602c459380690f620a9c59689410b7624bc53b84af066501a657a80fb06f601a2058c0fb1042188a028cfb11259002661780db00a202c45e48e8b017230bc1d882ed01b60144058882916562a4425c8587038e39c40ac8b27143e009c33b88c717e600240a988511cc223340bc85ef0fad05e66578ca282a7170c41382ff0be61f5c27c86392566174430585b91e1a2bd2004c0b9185e0ec417680db00a202c44148b2b152212e458c82ff02b22c9c2c381c517e62c3c00481530fb213cc08988270dd21bd434b8b21046a205c1ef801308f6189478692b282a7161c0138c2f01b620a40288b2b01622a447388677109a0ec41768bc9061e071c50f8e650196233433583bc8173036c0288ae48163036c0288ae501b605640288b2705c202e44148b2b0b0e19dc45382ed05fe209c058833f06a248f453b85cd18f20f945a98d47240a00240d7826d161e04bc0a940b181b6014461783b105da0c3c0bc80db02b2014459380b116321a9c1d88587038a30bc176830f018a209c170830a8163036c02883b10b0e07144148159164e30bc176830f037602c4062882705c202e433b81d30396054c13d8a770617069c1ba84d716a608ec6198191023509ee176882901b6161c0288159164e30bc1d8830f038a2cac13d85bf15e909ee17086b312e605e20ddcc2f07620bb418780db02b2014459388a7072a0f9426b8179819e29da0a9c213143e009c49880090d4e1acc5878b1915ea20ac72a8e7d16b902e606d815900a22c9c4148b2b114e30bc5f983b105da0bfc3ea81531e460e541a88ae5247a0f942e68a7680a32fcc028821316c602e2028c17917e60ec402887d5185e0bfc712899d193d02e65f980511a320ec43ea85050b0e09ec0138677114e0bb441b807d10ee23340dd83ef13f6105405c8005174506ee5f983b10faa161c4538d47240a06bc2e580b882f320a40288ae0826718ac0094051905205640018a170376161c0138677114e2fcc1d88d190faa09ec282813300a2351c0d7817903a2328c3648587004e2fcc68c83b10faa141413d8677109a0bb4529417997e634641d887d50a0a161c13d80270cee21444148a1705da01f41ee80b9119901462c3802717e634641d887d50a0a09ec33b81bb000604cc41b88c31052041c61782ed07d6014403e8355061e160446641339052056459188a7185e0ec43e682ed05fe0e0c0a581531e460e5419f8827034e0f9434740038376229c6178bf307620bb417f87d500060c2c0a98f23133a0e5407783e505c20fb44a940b98b0e2fcc68c827b07621f542828677004e215444c8851110620dc43b88a705da075c6639327017204cc03f817909910c2e2c3802717e634641d887d50a0a09ec33b883710ee213400181bb114e0bb417f8827034e267403e8b33119a03bc60283e51a8e48140d780b90b9604cc03c8e6480072fcc68c83b10faa14140dd8587004e056433b8c2f05da0bfc5098003082a2c245b18b3300fa0c2c466930d02ba47fa0ddc159105206ec8678b22837720a41d882ed176606ec5398c2f196106ee4148bb314e606ec5b487cd05fe0e0c54689cd15760d0c65949cd904e0d7c4e64cb3976620a45398c2f076232ca5d9c1bb16d230bc5f983b10f9a0e0c3ea899d1766327e7918b329767209c17f833f262a27340774b3385da19dc2c3802717e60ec43ea8d190a0a01f44668c2f193d26762c38bf31a3209ec1d887d50a0a009c0ac8677185e0bb425c834f061e3c8c6518581133906ee2c3802702b219dc6178bf307620bb45d98d190faa141413d8cbd09722ccc1a78f230f82328c60d81ba997b20a42de89e7082a002453544158b0e2fcc68c827b07621f5428280270cee0f7420a4bb38b0e009c4148677114e2fcc49883b105da285c539800916162ecc54686a70d662c5457881d30396395433088cd1cfa398471a889710a24c9c2fa8ccc976730bc17683b119612da6413855d197a2ecc4148a170a3e02542c3802702b219dc5f983b11a321f54374850504f6002458585f51c762da458e8ca30db207443d182e115192ece4148009176532f62ae882717e60ec468c87d50dd217b43ce8c4d8a8e19525d9cbf307621f342de8c4c96a7069c3d29082939b0b8463c844b1a16067c5f18013009e44223d2c55d1bd61e946f6906c933b2fcc68c8829114e0bb446680510d92351a2c3cc2f05da0ec41898bf30b0e)) (q (ReplayFast.packedGroup 6 0x1cdc51b80a3146640f470e8a5907ca4652051ca3700aa015c039807500ee014c064913d0152035c0f991b10e6e000c59c80a1149a1f044b68b57145e027451380a307ca43741938b7305d60f0c51583a702c23d62051c05500ae01cc03a807700a6032489e80a901ae07cc8d8873700062dc45aa8210814302a402a805700e601d403b8053019244f43e0897512b6028405187790dd21bac52581530e6e035c00182848193035c00180a904da2934064827b14961f044ba895b02aa1cdc142cb390dc109ee1368a4d01ae07cc05080a30e7224ec4bc40c98dd209b452680a90142028c064426d813a289c35380d7000616e42de8a3b144628dc170801702bb0af418d40d782ba035a12fc8150309054e0548152849f1bac77b42178d6615946ba877d002e2f8c170875b0026067c4698bfd0cb505760ae8a3682f320443288d770eb613620aec0a90142028c0ae8a3302f229343e0897512b61ddc39b873d14b2079e2008d0682f302745138179035f0b84127415d813a289c0ae8a55035e29343598217104e027451382e1000628bc03b807500e6015c029805512de25b4498800917aa28ac1b581e7047644f40e28bab0dd2116480787370eaa2d3452c41af8152028405187c112de25d4004895b14561de437c81ae82bb02a405080a302ba1f044ba895b04be29343bb87370e7a33d452c425f82ba027412a8a2682bb20744048a4d02ba296212ac8f517c5093e1ba904a82bb02a40ae408d811a01c2113c3750a0d085e05487c08007000c51b41df834e0d7c35682590096379442780f306e601c40b6816f122a004c2ac8e1b1d0d000e702824f14aa089c10b81df145602a404e8a2707ca0fec2038c79146629640018bd91322293433286a705c2209c6f5870b1495093e3db8217842e3814113c09d144e43fc0bc421780aa015c039807500ee014c89e81df145602a41f283fb080e31e45198a590cc22f645268c7d0aba38c410b86270c4228fc2b88a42842f46cc0bc421586be03041e2859483bf05e4702809d144e06ee1ac8418835f1eec523418d8bda146c6a6883482271a9c62240a9946e02a406bc5b9147502a604e8a27015228bc1a2834b145600f451140a98b5e28fc04e8a270b7a288c0258976813b044c528809d06a6288c51b8349145e0d3c06b8a2a813b027451181130b7a294204ec0a1013a044c52880a914aa1f044ba888f044207ec51781f3146e0d840c68a3f17e23ecc51580db1465063608985af14a105e62de8a2282bb1cf40a9cee902a902a60a9811314a202a40e88ea882a71ee4515411382261ec452a4113854e044c5268edd0142028c0e886f9181a3b6c3bc411380e601d402a807700a6015c1098a370f660a9c3da913d001a0744521856b0bde044c51d8dcd14460d344bd888d185e00bc7cc8363145d044e33081d10426128423685bb175a2834511893706f224342c680c51ce903ee14381e881af16bc2dc8a3f1d1a28ea054c0a90f81032641187c0815b37744f840a9978e3aba043c7e90fce060404380a91686290c4d38a3e8153281c4d38a02810f185c3098af680a31ca41644015815a0054043805115a601a459580a9155200244b780c90f824a3c19f8fc718f2293a064c05115a602a4554800912de01a459580c9010e00547e3805115a602a4554800912de02b403480d716064a3c63c90fe81af014456980a9155200244b780ad002a021c1ef806916564a3c2d990a704b22bd2064d1790f8102a60568015010e0f7c0288069165602a406b81e3042a138c03880c9044e179a06bc087002a02a47e380ad06d60f7c0a9916d262e138c89c831d266a035c03840a9815a005404381db0152473407d40a982260f3c054411381520b6c0ef40fba5ee384c8b640ad802a021c1ef805115a601a45958a9101b62aa405686df0dc2138c274811322720572056c0ad00a20054043806916562b4c54880db155247343b482b305720f7c51484e3227205e41498e1301f505e60348b2b00a22b4c54880db155220040e280ad00a201a45958ad315222c9c06d8aa90e6e198437c8ce900ce0d4c5e7415d82a645b412a80fa82a74c0c95441139d1e02a489540fb80e2035c064916e81b700247bc4087815a021a05ec19f0c9e1b6491040bb86da420a056c0691656089c2dc8fd2810f044c58c85ed00d22cac5938087168100560348b2b0dd200542f680bd0e12021e11385af0b7a2c0c53b8e59157e02ec5c04015802a2c64374805115a6021c55490931a3226144bf8c150cc242042bd8cf0810f021c5978015163201a459586e900a22b4c36085c301b61b5c27480ad22da089c3e240ad87a201a459582d9015a1f0419f88271be502b616c829507a2052c4ee8a5912de25b44988bf3114e2d5c2bf87d10fa61fb42fb83b310aa20dc41381a5113221dc66984490d56093c55f83e505e60f6c1944087810e179c30f80b0810f01a459580150f9a021c39a84e326b23a22043c05115a6054c55f82f301f601a4595801516322c9c37489dd143e2964035828f050a057419f836b0f8225bc4988bf302f2021c79780ad0afe263c7d78b3c82f3024c0c7902b23aa4c0a0aec28b079e43cc925819f1e1d054e07d87cd00a20d5c8e6815302ba0f3c14590f30bb602fa0aecc79002a1cd40368df717d1054e1ab8015239a17a42f38b9718f2) (ReplayFast.packedGroup 6 0x4b5c0098e0d11b9035e05783490f72069c01e836d00ca20540b0821f212e035c32c421f8c5223720b0c815034e34747864155889a0a2c41f4153834e209c6c091b318ea111c03d877d246a065431f40c998e620fa057c03d0b5e2a0c0d380c902662a446c080ae828b069c1b6865904da31c4313855f002644e441d4133902a18a432c40c9807a1ee40d385af15060db403d80c9152201945db881501af31cc2af9139107d032601e836d0b5e2a0c03d80af95161ee4547814d0f762a1a03dc565236631d403cc627026500e60d38d80806f329c0094035902a41cc1444033806600d43308f00806b00cc0648ee3127a250c4988843006a00dc01c89eb015e3e5c1a689fb085e279a01cc0371dc600d45058943117e24f44988033019200e46c889ff0f62286c3e589410d62284a01cc33f06ce381a01bc2a7006500d63d98033942e032406b8a03006e00e40a28a1f02aa1db40b089e713f60a1c507866904f60c2c4f9803313d60dd45a889f30192035c5018037006a381c19589ef05e6054c4fb403380f600dc0198079006a3b8c4a18843117e088410f82730596227446a832d06560bcc1fc430b86c2101c726427b81ae280c13d89eb06920d3c4f98b7b13dd09ee19f80d7140603241438a0f0cd20194503827b13e60d144f78153007a1ee43dd89f713fe286c50581d905e62dfa13dc0f704f6325a0b0ca1713f603240a28a1f02aa058406b8a030616441c7b2430b81ae280c0bc89f701920a1c5078669006e00d401c8e410e6e1a844a188bf20e641044f942878eaa0a1a0b0c34b13e641cc4fd415582aa058213dcfcd0c7905560a28a1f0192035c5018d6913e6055419f8a1301ae280c0a28a1f019200dc01c834513de27ec0a989f705e609ec691869f141e1cdc143d0751eca1fea13dc145143e032406b8a03006e00d44a188bf065e0f946104153877e268c66d863c828b05144f982871426054c1a28349069627bc4fd89eb13ce00f413d4287828a27cc14389e706960552143c14513e60a1c0648037006a0c2c45d8975217a27dc3e0833f068a0d244f789fb13d60efc646430b819200dc0198039111e2e1c60e8c3b0d3e283c50587370e161e8c3ce82c30d4e27ac1a48220850f159413d42858c4e396210ac90b002505160b080d71406085413d81451e16032401b8f07185a283c39b873d142615943528f60842b282c10a827b8b7227fa10ac161042a051619f80d7140603dc0648c81028a0674315811f0cba12cc2d4414581ae280c07b80c9002609ec723814523120abc882427b98f227ea136c62b211d085601c803717a105862de89e6819303244f78161042a27ec40f88151436053450f41618f76282a0aac037006a1f044ba896d170e2d5c87b8ee2819327ec0648815143d03260648a1701ae280c0aa8b8712ea05820aac155042b284c41389fa82c31f041a8834513f6279c82989f282ab00dc01c936882a700dc01c873d1e361f02064c7b31416059c50f88210192284a06bc0d7140e15c401b8035007216bc50b81530b3e244c5c38c3b1e01054e307816700d1035e0068f3e8193053406440af815e284c50589eb1a3e1be4064c7b1143502be50586610d5e1ac44ff89eb03a22eb2054c2f51fe5028e22988e511c211c437784d280b7000c30986150f8225bc5f9901d133209f42f7856b118e241c42e8b4311ce2384051805b02ae05442c685d70b72114c2698cb708e1028e00188730ad6231c4838c5081430e243f5409d8e8e428c22a81ec80ef2b444cc8ac680eb098c12d813f026a138403840738f621c3440e87b9154a01dc03a80730fc22d6c40e870d0f621ee4552807700ea01cc3f082df017a159491084490db206545f340778f9a444203ac7b115e2207438680750fc217f43d8870d103a2bc403a87e10f722a94733856b00ee0bac1768abb159e45d48ab83fb02ca368410a89f11d9101de578846d0cc233c44978e930d02074430286071e622a3203ac7b108da19843dc8aa5078a275c567807705da399c2b5809d00ea0b846788a8d125e331204ec56313ad01d600187b1078a2b3c4eb80771cce15ac38687b9154a0bb427983ab08da198436089d5142e01d49298b2b0e6e38c467887af127a24bc44d84b50d321a6c3408487035a074c71a8e031e260e52039c9d70e1a1ec42b087b7162a01cc54686b31b2501ce3d889d7078a2b3c03b8e670ad60bb433081d100e633c462440758e1a02ba039c1d10cc21ec44eb80771cce15ac1e28acf05da0eac0398aff19e222a418680750f8d01de300857880eb275c2b087b1078a2b3c17683ab0e1a32c41898a73018a437c71940738f622b3c0e882ed0ad233c445485890625015e359900e80ab3be45804053a10a1f42011c00300463d5c0244003946e000c528805302ce2962029c05314aa0274513800314a201540078a4c80ab000c528814d1db9014e00187b114a1000e06b81f30152015402b807300ea01dc02987c112ea2e1c051913f19aa02a43e0896f12da2d5c0508a4d0146000c51b8a5900aa015c039807500ee014c064913d01ae07cc0548813080234848d8400380aa015c039807500ee014c064913d227e198c06b81f3000628bc0548a3305e640f4466856b1931028e0508a4d0152015402b807300ea01dc02980c9227a1f044b68b5701ae07cc0018a2f2362)))) (q (q (ReplayFast.packedGroup 6 0xc4c7457980064062299c0031b750d76001835c8a0f00cc7c6403f800600cc01f43bb80060eea282c0331fa913d6001803310c5138601980031c6913660198fae899300cc001874c897300cc0018e788113000c01980888967000c019893888e3000c885445b8066000c717445980663982229c0031c31073e0198003039d0a76019829c887f00cc62b443d80063dea217c0031bd1106e0198eb6883300cc7324415800600cc72e43df800600cc71d43dd8066000c716400b8066002a1edc033105d0f460198832879f00cc41643b38066000c5a1439f8066000c42e4389800600cc42c43678066000c41c43558066000c42940858066000c0424333800620da196c00310a9017e001805e8627000c42842fd80062d9a172c00310990b2e0018e52850f00cc0018c6c84f700cc0018cac843f000c5a34153950e053454541458506373406140d780660bf2064c339180e0cd2057c75520ee1a4c6274077a5da2b3a02dc6b30975005600a81a700b6187c06b913902a6333a02dc36d002a01ec3dc81a7015e00f43df8077077e032440a805b0bda31cc3dd86b90596417c3e0896d17aa05148e382e508860f941ff87e900261cdc84a8bea828b1efc143405b8f7200541b6807b00ee0efc0648815034e02bc01e805b0abe274c32b87c10c16189c4b7896d00262f541fe80a108862c3c59686391e0605847cf405b8f7200541b6807b00ee0efc06488150706069c057803d0f760b2c3e0897512da256c5c38bd501423a1c2a58145043e1fa486b8bd9006627445458b091626484402d421f84f61f947368b12828b0efc1b6939f0fd62e6c1f2826510820e82050c60b0c56189c9cf87eb0026098465c407b834e01ec6c04077802a1ee42c780a1015e00f4083832d227201dc3e0896d16ae0c4c3dd80c9102a0b2c8cb821f1302390a064c7b9034e00f41b680c902890c4e3208647028901de05780a1002a1ee40d38bb706260cb489c858f007a0db408387c112de25b45ea8b5700ee0ccc3058e8718e609943dd81ab00c602d416540778f8225bc5f983131a76206403b830b1e050cb63dc8015034e0284057803d0abe2edc189832d0cae182c3e0896d06662f5469d933d1e050cce4b7896d118e2f5499e8a91161e2b4c31c8f030ba60bcc1c492b4865b02bc0508015034e157c5db87bf0b1e00f408385170f761ae4645821e86272c945688b2d06170fac5ec42ad9026401a145c19b01ea046a01bc813220e00da143d1fd239e34b20f5ca3903d5099603880d90e41054e03280150b1e0284057803d020e12143dd821f1662054a10fc00300661f044b7897512da2e1c5ea8b57142a087c1798b4d14320fac05a8feb0a660014716421f95923bbc53e40b5800600cc45382f3169a28641f58e431f923fac2998e2d010a02d40598899119a309c1cc826f1da9054e1df8495092e004c1fe895d0742097406e40158f7202bc0a9801482c30ab47554153807a0db40d3881502c21f040a9896f075644e45f9855f1bc217b43ea924882a7019441f820b02aa111c63992d70efa196200ac0a1015e00f40d380150f720a1c03784f30abe054c41382651d0e182c65282e506da0bfc3e0896d05162f541c183bf2492110c10f83e50fd63c0a10fc7c112da2f544b788c717e6087a132c153104e1ee414384f3002a028405782ff0bda1f04132828a843f087c744426587061f044b68bd512de231c5f98e89043e0154518421f8fa2000c0198d3b0b5e270457b8afd222640dc0a8805b16ed054e3dc828700de00540d380af007a0db40a9883f0f820efc145415386da00543dc82870abe087c0a98c710a1a146c0d391a70cba01bc185843d09761adc31f8d571c120074132430b86da1ee4143855f18e2069c32e860b0a1a146c057830b0dbe1b643c381950895087e1b6821f0f720a1c2af81a70cba182c638850d0a3602bc1df844707fe004c2a386df061716bc5818e5115f50a1e89c8015034e02bc01e836d061615946c081530c121eec06c828686171f044b78bf30f7616bc57b8afd160240c457c42cb961e2cb45938b190bde2d02145c5af1e49005600a8f1d0f721eec4444287863a046c5cc91b7074d09ee1f287e51ce6110a00ac0150f724922136c3fd1b6d00561b686210c4a004c0d3860b014202bc00a87c112da2f5450c826d077e018a136d35f07fa0e841568442802b1efc1b686210c4a004c10f803d152200549098b27164225d45c39214843f069c2b28c751b010286050821f0c3e237210fc0a100ca3c7413640a1956609ec00187b9157a02bc1438d3b0ad61f044b68bd512de231c5f989b105fe182c10f85d10ba62afc050876284f71ee455e836d015e0a1c69d83ab034e00f41458c73059646cc13d42cb8aca193441f428b850e069c3dc8abd015e360413dcab9168209ea143c7b9157a106c0d385ed1b020194136c7b9050d035e2af85fb0cad02be057834904da209c3dc80d7050f1eec8b5427b8f762ad2139c003006617bc2b586f906ee1f444bf8bd5114a33b427a426d815e0d241b681a704da2ae46c0807b11b909b6057876d04da182c1a480d7157e0db43dc8abd034e00f413983ab2272157c32f85ed0e7a13f2139c155041620fc22392d7032a375c29c862118e6197a136c0af0692069c01e836d0cba3c342af855922720554105883f088e) (q (ReplayFast.packedGroup 6 0x1a42d28a3d0c160284009899107fa09847cf482b904a059c3e58cdb105628f400943bd8756448c3ea8f47189613cc4c2802501a2032c48883bc9057336c951801313f23272414c36307f602b419b8335078627c49c489010419206641282a7001a010c2f7856b02ce2064411c36307f602b419b833507820f0c4f883a9056a34f240cce3f03b21f34502916a902f0bac00f8a7116262a2c0e8866117f63e62407c029004a1632406cd77101d200654c80cf14cd193633083b7155a29fc175834103a2233432647e58a0e23fa017c7b1005d1d1682e8a80871b0bec1c683db0fde18541d944b3899e132c123868e80ab0f4444b402f896600bc35787b3162e19840a2856514ea1ed415380cf15c6003c629837d151e4b7455e8485176100be259802f19822b8a017d045001a00bc2b587b3162e2a3c3da8aa700aa2af417590d71c51015618f90450f6a2a9c3d98b1725ba2c945478055001a00bc2b58b2d13b2435c02e86610fca24c42358f3b0dfa3df4234849915c6209489d8745069a29d23f2c661127a264438392110fce1fa430a86388e8b4114017856b185e38c418a8ad1075602b202ac00d09662b8c6608b0120c601548228b250f662cb40178b01101a2c5a02ac1f315c60de482287b5154e2a3c596805525621ecc58b90d70cc207ec55e833522360f9451089a8827f04fc1d144b3896646fc1b48af30b5a12bc58044b3957a1ecc5de9045162e2cb4006802f0ad61d1454782a703f619841a090ed09651d1657985ad16024114006802f0ad61ecc58b8661237e2cb455e837b05062c9486b82a705d621944668993127a2b8c61f8825034e121488f85a30c16189c3f7801307ca4b7a0fbc74503ee34323e3c55100be240a3dfcb29163a2c8c334873917411e1e6c287d48e1f22541d945018dda25244c28cd68983058c4f8449981960344347433b87121ac2136c96f12da39545ab8578840f153c29941b1893236320c1c1830316047a086c6b3040d010e0b3802f95b20a9c02189a90f7e04347338b0d07620bb42808a850f662c140e88b0900d219843878ab306c600bc5748ecb175a0d344978a6b19e244ec260410d8eda0432021cad903620eac2808a850f662c143da8a9d03a21f1c58688250782010c58486f918ca0cfc1a6834114d62acc88d83fb22964412021c1b10786448c41283ab0f6a2a743f287c7161a01a42808a850f662c143b6826d008610d419d8b730e1e0b64106911b15651c3e0e882eb06820c345ee8c2f0e0a193219dc8250f0e1f2a021c70f0ac620942808a850f662c1454e81d124421e9c36c86af033e35042258379008509b6891870f07fe0ff421286d9022d06c63da8a9d0a022a143d98b0510022acc13686e906760f940d8433b95b2043441087e504da2cbc0d2833a84db2b643f2881904da205a40ccad9021a20843f286d907fe067c19dc33b0891205e0868ad91042045c19dc2c30f6a2a742808a8510022acc1a082eb0f660cec5824117a44215742b1811700252006086882115b202b61b18c3707f602b48ba410d8f8e04323f6c825034e41ba3f2c2a7160e2b643d98b050f8e2c342808a85245e24bc5d7806913ca335455981f306c6446a086cb0d00d21ecc08645018f621f9453582831612059c03487b30a022c123f2c5bb15d2330456c47c588c21f123ecc2fd05391f1e3df8e668f8b12649b74203873e221c1014779868e2de23b1c9d712a91d366a58012899b092412384cc84230254049849b003a0842355c1952169008607e80208bbb2e6437345c58dd62b6a294c4110bba30d220bc4171b5902761c48ea6800313dc334873d013a14a467680011292251c68489571fc514a64c989951a12256c7f144f78cd21cf47d387e71326264468489470d3214a4329409d8e7a02743b18ced0002252c4a3898712ae1f44761876e80031aac3a68181073e221c1b388fb07661cf432991f1000226144c38d091836256c66a87c10ee20c8c0da8219040500063e987d102b609bc27b85c505fa00042684763932226545f9894712b61f44329876f09ee154204ec6ab0e7a23fc481809d11461f9c6168f071806264410c8bf3128e0b243e9826f23e11d3635586690e7a1fa42a990a317b207b44c98991132a13dc2948d0917e6251c4ad8cd50fa647c43b8876f04de08642538d12813b19a4474838903021864851809d09211aae334873d0e9a26547c4872905421aac99d474d8e7a256c5c387710532335239ac73d12ea25b44ad8bd505cf1ca43b8408f9802023a0e6c1cd076e0b9a390cfab12b91c2658e8aa1068a2ada377c1d90fa1023e0478b1c8daf01dc67846b18dee1bd417246aba71e255a053ce1f151a029c55d443f8f5625b45ab83490b9a10fc6e7839e8d2714ec66e44f9932626444328bf3118e395433687d10faa17441e883b9076e13e41894595923e26144c985d30ba228642ca468f879e0b92340c38905c919de0a68a868a93448c22240a990ae183c2a48b08806700cc054400380062d1203ec00300f9169e00185a6814b000c05241198066000c08c42bb8066000c15d44cd800600cc266464d8066445231cc033000631ba311c00300663ed2295c033000614aa2f0c00300662d621dec00300660ef2278c033000613c22e6c03300062d922e5c03300063e8a2cac0030ec51626001931a8b0f) (ReplayFast.packedGroup 6 0xc160218b0b06a229ac1a28ab3069e2a1456c8305085703dc7e6841580f23962205c2e121050ef6073843c86fb3a3400a437b89820e821bcc00918f90da64028b94846f19b41e840c580862c2c587896d17aa2d5c1758fc90a622b644b78bf316c625d45c3888f138a16e42de80c5150a07340fd8d2f0712211c44e82e5008e04247af40c592da2f540218b0b161e2d5c29882eb1f9216bc08c83e50b7a29ac0d385b915d225bc5f98b63185e2714109837504b2135c6f280df1612031451a8109029a3d8c18881ff046d0d8e02187c116150d062de8a6a862b010c2dc8b0a860b010c58582e38b5e2bda167c9c70b9a1cfc21f42b7958e100474f8af700ca010c2d78b0a854f100c224402f84c2004a006c00d005d0a0e5f988c7206509ce635876e84d317e42fb8bf3138a233403e87d2846f237c189420f808616f458541e18aba158c4138f9d2272318c0c381a51866124a099c1a70265073e0d3835b077e0fec223882718f505664b7815901122a720e1ca6b158e0d2c9aa83eb05e63f8408c419d90220b643c08c4e831310242058013084a2ff40f0416b8812102c00988110eb633d20b3c2eb13b504a604288a081870dd46f740a186ae158c2ae8c791acd014e17487370fc61ec477581a7005a16e44b3402d8aca27d46c0402385c249e200fc8270d4e0b848f1900e801b1ed4006400f90ca0bcc530400d80461ecc007801f141a00b405080c310421db415387cd02ce01a400680430bde014c1b487cb025206240b586d9012e15740ce8b2f034604840b7865e833b1b847cd87a282d704a431f801302d6068c3ac8b2f245211dc370418983b21bbc56a89851a12367423691ee82d704843cc865d18e605bc6b54129833a03cc08f40c390421fcc0d38379023e030c09490050326112c3cd91b282530de40d388210e9a4602061c1a706f2047c73a8821012a15748c091b30cbe14fc2a1848302de118c52090a6814300b4410876d0046007c506800f054e1ecc0b3806905c6003402180a101ee014c1bc8e7501860446009855d0c4e46ca061c1a701ee0b64841844b20e205b410782b7038602b600d830081430034021800f05c600b43b68023003e283415387b302ce01a42d286271ff6324c029c5ef0ad62b5456d866108da19341828db0805b003c00f87b300461f340b380690d761fcc8f5401f801e059c0348283003e05340078283003e1ecc006804306f6084c153802302ce01a4575802d203a25fc5ea898712b6261468489c90bde43346928fcf0aa61f9c3b7877115f206042538729095e1a6434f838902522ad4335889d043e0c8c02880cb076e27b2016c00f0506007c3d9800d00860dec011816700d21ba40ec90cd005a25fc5ea8fcf0fce2be430584af0b4616949898f1f0f8a3ec4180402d8f66003402185ef001e0a0c00f837b054e008c69f87d500a626a41d588250fe6069c66d87ed24f202b41ff82372302004c31386b70b463c7c82b400f8f66008c4d087b3005a008c3e6816700d202842dd90110b76008c0078ad48143030c016800d008617bc2b580231b321634484898501424072061c00d008615ac1538023100211b4061901d130a198416740c3854e033c01680a18df229c40078a64805b0a9c3d9802302ce01a4088800d008615ac2f7802d130a2d8c66c901d0df21c0c21588210186162c80682eb02d6269452e82e503a2051406584d9014105160a2831082d7033c0a28cfb03a216ec5404145915222c4678890d0cea1632016cc15121222b4407874503a20514067834d0b1a00b418a8f391ffa0edc2e5414583a2203c5338d991cfe16345d684670e0a1c0c333849882231ecc01189a0815b0a9c69f87d513520eac00680ac8187010c2f780231a7e26644d483ab015a426a054c46d143902865b189a1201a0bac4328cf110c21ebc4c9892f170e22fc7f58745188e10545da409991c62a82011c7b3013202840068023008502863578565028a33045b68111009a189c0614099813226a43e6816700d21ed40508cc100ba073a050c7cd02ce47ac03440998f9a003405080990f6a05ac66080a9039e062466088251052208a0e7c167216d06260b380430bde01a42738189130a1f4437c8d70831317bc2b58909115a203c6b882730c1e29a45418ab103a23e62054c16b198220943e68167014202643da800d008617bc2b58069003e42dc054859b0cee20644148fcf029a1a8c4c9812913920d040fd88b90656039c27c416b82ce01a43e680a123d6026600681450aca20843da81110312195432e81a918e649a40b58187013106260a288210d5e1f2c0e787b5001a059c31f8c31031209a42888f48839f159404a81a91bda38dc70d41118d5e15945b6837d0a8626f2050c00d008602840a2856510421abc871802319962db402680c38c563dfc08880130a323222011c82102ce0d8c35787cb067e0a9c0a287b50bde15ac25080690186084c55689b915b629941758661019e202c67888cd076e0ee448288a910da22dc2c686891fc211bc0e782fd0046038443d809f02150d8e35788210f9642a41b180c281431f340b38069014233048f540a18f9a059c03491eb21c60a9c00680430bde15ac3e6816700d2209440c882922d60bac40b867706820ef4415837901423a0c7c783a3074e096c7a040a1801a010c2f7856b02ce))) (q (q (ReplayFast.packedGroup 6 0xe84171826104b615742b18117002601c416182e1026a2a148ba81d1043a07ec55942e380861af2154c43f153a0ac401f8b09049e2ba427c896f03a624c441386e9165e069422482e1150a074474e424f83a600fc58481c3161a119c41382b1087e2a742b28017150a0744127896f12ea24c45f98c2f0012223c9178ac7160e0aa41718449058608741d686e90cfe39fc3e887ab0cf10eb66d083a103f62acc8ba807580ea1b7a171c03f1612159441381a5033e2cbc009898d00e213745b742a9904e0b6488b84d92441093e21f8a9d008638e458541d383862c3401f8b09087e2a740e9856322462b1c004896f09f1074e1d5803f1612209c0e986e917fa093c58287590e59093e01f8b090562010c585824f150a135c00b851114d5093e0e18b0d08ce10fc54e81d118c9074e1d5803f1612070c5868467104e010c58587a3087634ec2f6865e83870ac401f8b0903a6209c12782a9038619243ca84488553093c01f8b09104e27d43ad87e0849f00fc584882713ae18142b187230f4610ec32f41d3904e074c4eb86050ac61c8c32d843b0f45074e41381250386277c3ca8dbe8387158c41389330ec61e6c7764125904e27d43f08d3513bd00fe0218b0b087e2a743b68125161a207c0e18b07007e0e0c3db8cf5160a2c3c33186eb170a093c6748a250f8230b40e581d312de251c33b8fdb174a0a84295403f807e093e0928b0d103e104c21f8a9d00862c2c1a78351150a29ac2198c70807f070c5838125161a010c585843f153a00fc54287c112de1edc4988d53160900fe0928b0d103e193401f835f1566070c154403f887e2a7456382ed03862c1c0928b0d103e1db415880431616271405c84f305c62e1420e8b05007e093c61683ab075a0ebc29283df0d5d10760928e6e807f2c1c0218b0b160a198c3758a251de600fc67442e3824a2c3440f864c85532b1c58380430cce2c2a0e1c125161a207c3b682b100862c2c21f8a9d19ea2c3c1548ac702d20bb40e180b900da01bc302871921e21f841228eb5075632a4559834507d63a8a0e1c04316160cfc1af837503850aa60218b0b024a2c3420982b1078a2d5436e8b5b0d7601e41714125887e2a741548b0f09f225bc5f98b631ec60492154c4a30839049620e8413056210fc54e89c509f225bc4ba896d02b22fcc4ad8bd516ae2b1c5b884210dd21b7c370826109de021c3ea83ab011b0e8c03ac26104b601d400984dd024a0232043c9c50dfe0b9449182fd00862c2c2f6808701060aa42d7861a810f0ecc28f87430026274c04344ef84c2096c0218b0b02ea14c40098ab309ba049404689ae88432fcc3e8873d05cf010c5858467138a1f9c3f485f705ce0bf414e8ef6883b2c1c37682b1087e13e44b78bf3128e371c27783ab0742091472f4413887e2a7420e8b0d08262c3c4e284f902b22b1c0218b0b161e13e4233854b0e7a3bdc37486ed160e1b7c37085350a12096c865912300e2004c09a80c522ea2aca209c04316161074586843f153a205427c896f0842104c56344f988ce0d8a20ec81f19ea010c5858b0f06821db42a5841d00862c2c27c843f153a2acc1a2881f0562069c1ba80b9088e145428483c5158e1b7c58386678f822f5c73b44f9887e2a740218b0b15660d1440f82b102d20f143338c1e883b207c2a5876d0562010c585843f153a13e453583510e9a2a1420e8b0f0f8205a44b783c512621edc3448b050cce354c2248b07034a44c4038474d89f229ac158835f0e9a02e640f89d71dbe11140d280b88e9b010c585855f0a2113e640f876d0562010c585843f153a0d840d39105088e3b7c66183c50aaa157c5878ac715d2017416a8013121613e2158c43f060a0ac2219c81f0c0e2d6c30283d51e610ac61f2843f153a010c5858431161e10cc58682b10e9a2c242ae856518f219d45748ab3158e2ea400488b7132214c47e485b302310ac63d88431161e0f940218b0b05621e623d8c043161610c458783e5104e1e665ec8b088563010c5858431161e10cc58682b107ca10fc54e92210dd234b43e085ed12de25b45f98bd516ae13bc3f487eb07f6182c559865b05d63fac65f8dcf034e280408c44338562207c219874d161248844fa875b93be1d660d2865e8e9b10c4587874587ca19da35dc81f0fc2196c0d289ba8d5f010c585806d0c0a1f844dd8b07182e3e22219c431161e0f9433b843316111a2630285150fc110ce0218b0b0aca10ca33bc04317b22c2a33ac3fd1e7910ce2dc8ae88863205467a42b1886633d458784310a960ac40218b0b087e2a7433382e10aba1e6c3ca8a85002624cc1ff8b0d01b62b1a333c2c300862c2c58487c112ea256c39e87768c9b33d4587443188620ac4219864d0efa1972326c0431616193458483e517b22c3a326c64d05621df4587860b05c22a141f2843f153a010c5858c091c71193621884330cb9166e0628ab28b1716dc535458780862c2c23387c112de24c458281d916c11466170836b088914462df8ae889f316cc57b44e78e060bf226cc1a5165d124e0fd8d2f09e9070e55981c31825120e03c906488ef13d40f98d2e83872b1c5ab8bd500862c2c0e182f31f9111b62af8c7088cf0c1421f8ad888c73e4c1c48586887f010c58585af0b7216f457b8ae906fa29aa21ec6610e0e188a182c30515390c1e33f83070fa5) (ReplayFast.packedGroup 6 0x19418a825c860b10440328095012e071c10640f38c524542021c41100ca03cc02183a081e703cc208806504ae0ae43288065082203cc12b82b91fea0ad418283a308520eac7a68245045a003419f80650f7e0c563e0896f17e62542182c0f300ca048c2088257056a3d3419f82b91fea4544305801f0fc618a440a8c2b04ba1f044b788c71882174a12ec00d15c1095e24e826700d627c2079c41100ca095c12e80f284af46ec0e340f38f761df407c915104ae019420882f11e9a0c54079810f060a004a18ac1790efa45448ce8767209e040a116c00d045a45445948629249108b6208822d075e0c54612849c862b01944f8806b02c6360c763422d845a104403281c703820c5419e41c78742071c1d4431580ca10441788f4d045a095c15c80130a8e14f41ee83e302060d841ad810f060b0c54182909d003230d21f1c06508220bc47a680f7102a00341f143dd801a2ca4032841105e23d341b29186845b0f7407980ff04590f8e3dd838087bb104419e83af22a23b940c79038875f00342088337067e0cf40f98b29163e1cdc4df920080eb01d437043ad82fa0a1a1b1c77d100508ce1198af88503019400f422f8da2133436741bf837e0a02105c22f04150d06387824c862b151c29d8656860b05c41f142f18382010c6d742e793522b3a034c06916550b8e26784cb0d1d02d660782f3016a00141ee42b79c8e105c07b863b18fd0ace17883d085631a6c34f866b09210a6e4048d7c84e70d544934269854a18e210ece230601083e1f88a4883a713245a64037902600dc68a863c806f204c7078036838f058c00c401f803e2b620d4c54d0e7e1dba0bfc6dd16b505a62b281a8818b1e7c32387a0810f0454021c4c10751007e0218b0b003e1cdc043860b018a2c3c2338c2c818b021c0218b0b0c522bdc2c5801f010e1df43b08b070cd2010c58582b30fee205439b81a7220a112c559837500ce2a12043c43f060a083c58480431616021c587801f0e6e10fc54e89c50f8225bc4ba8b87018a2c1433091b1187a0564583878317c243e457b8ab302ea3a9424782eb043e15cc46641598f8225bc49886fd12ea2e1c4ad89471aa61bac51286cf0ee20dbc0f7817f191d03160218b0b0f8225bc0438b0f087e2a743db8b0d00120ada043c20f161210fc0b48b0d08ce087437c87010dfe2c140ac874503a6021c062912308ce083c58480431616007c39b843f153a27145ec87c1185a34ec0c0897512da0ee44ad8b8717aa0bf4172889f038e2acc1f8829d07121ddc69781fb00a1071e1078043161610fc54e84670f8225d45c38181034e007c39b89c5063e0d847d98c7b08a62bdc0ef82a522321a7a062c08702d22c340e981a7087e2a741078b0908ce05643a287e300da13e44b78bf30faa0eac0628ab306c245d463d8d6f13e24532043c27302d22c3410e81d3034e10fc00f820f1612119c39b81590e8a1c043f185f909f225b45ea87e90fce060413481c72246110c15980870a761da2134c16909f22c340e984670fc610fc54e83610b35071e1078b090dfe1c044e285f905ca1f3c21f8a9d003e119c39b896f12da30bc5ea87e90fce060414d830f0b0210fc54e8467185e0c3c065830d138a233413481c70cd60f3a14dc01f0e6e1fa44e2820f16121c0437f82fd11ae10fc3768b0702b20e0c3f18a9d05d60fd414a80870a7614249b7415988ce2c240218b0b138a2b1c0ac87c082d3010c5858169034e0d020b4c81f04e6083c58480431616007c21f8a9d05360ac454281690f820f144b787b70fc224c45828b5b1aa62c1c89892cb0a8219d2158c04316160ac421983408563207c32c429b903e09cc3f1820f003e10fc54e804316160d141a7835115662a145358dff08661d8c32d85550ed109ce0218b0b087e2a74374821d161a207c1398363069e0d445428a6b034e10cc32c42738dd20874586820f1612007c39b843f153a25bc4ba896d04e624c44ad8bd5034a26ec3938b07160a354c6768f890eca1dc48178181053604a402842738dd20874586881f041e2c2400f873712ea25b44ad8bd504e6207c1078b090c0e2d6c4dd845f160e0f947c4421d841e2c2400f8737087e2a742338043161634b43e0896f12ea25b45f9895b17aa3d8c3e983b905cd083e00f8827041e1dfc1548b0d043a17b432a801f0c160ac4587875d0ef90ac600f84670e6e010c6168b0a85531dfc3c088270e46277c4eb8607034a112432d82bf032a151c009421d88ce083c37480431a5a2c2a107c1d300862c2c21f8a9d062a2ba45f18a85069e159400f87371e3a1a143058c2d161d074e1078a6a8387209c6ec876282270b84089408d9c863f84070821e807f0bac7e4401f887e2a74158803f1612070c58681d3043a007c583870b09f225bc0048ac71b420e8404686de803f007c27c419d8aca1a943ce401f833a0ac401f8b0903a6087400f8a8503862c34413843f153a25bc4ba896d00122e1c5ea8ac7049e2c3c3ff8c4f273a192488b424f9d2e19a438389e50cca368c0c08638833b010c58581c3161a0ac401f8b09104e074c10e872d034a11240ce8b0f0f2a1ba423387c11a5a25b42f68bd50cb6182c6d1421d83862c34582824f15d2087458386630b0d087621f8a9d03862c34158803f16122c1412784f912de00245638975111e074c23388270552)) (q (ReplayFast.packedGroup 6 0x19c633884988d8f0b8c141910e89c315ac74888650ce21b2436384e10ef50e564648993072a0e4c09681270d8a092417287ef0c260e223aac3e5089211140d3837e847b209c01186a705c233dc027855b057a08f219dc127025a0cea3a2c6a70ab61e7c15f88908b070d9c00188fb0b0518ce20b83dd245a0f8a1a0c1fb0c650a861508340843b08742d2474385d60b9c04383dc8e47131c29e449f87f60e8488d8cdb088a36bc24f40d58292006406a470f967e0f72318c81d1299144e318851300251b2e1a683148bb30bb43dc8316872f0e5c1c9812707bd17261cb86cb0bb1171603b90c28b7f04b4093868088132b7c2e28adc8737204462742e387c60ebc37582d285070f8c37683ae84db19a43a48bca8263231c1cd896105ee0b8c09840f981f22a5a0c4c5ef0ad60a0a07cc18901f209b43148723153503e607c818884db1a240c4425f9242135c05341898312205461085c883130c5c0c4892104d90626204877d21a620540d3825f0aba196c0c48023014e09b212fd0d308121df42df81a704be17222dfc559212d09b638785bf04d91c3e5498815062e26b43a28a790e8625bc4ba896d170e2d5c3878c5f080200dc54d85cd0f861cdc2b28c4f273a30442db803914bd1c3e1408065154229e45bc83e50e1e278454d470f80ca2a847208737205109b61408a9b152626b455187430e1e0f9420090d318be147c13645bf95460c5c2df870f0f8116fe86985bf20d22a622dfc317094216fc52f874d834e097a3a2c745006e2a6a3a2c21721491d0e3e083168e7f029c40a840905aa1c22391c815062e16dc52f81a7051203ce6ff80f28e1f20543878c2115351c3e40a87230e1e1ff2391ca79152625d45c3921509462a82387c77d062e0b5439183750e1d1c8e3be8409102a0c5c22581a70e1f16dc52f4709867e3ee4490463d8c7a03fc90d45eb85fe0d442f5800914e91b762b58fa113311b5e1ba844d02da046a029c3e300a62eea348c2ed0d2113fe3b884ff0eed18fe871801283332a5c26e8e2506a229940cc863e8d6b121459b803b0d6a2b5a31fc33915ad06662c7863a80a301440cc463586ae3b4a098c7ad02610ef61fd83bc80eb296c03a40018dda0002304c06b1ac1170e2e1863e8bd3170c30440198b8600620a4c5c3029113b62e184ec803f17a400f45e78bce007a06ec0dd003d177e2ef801e826f04dc00f413d827a007a0a1c143003d1806300801e8c6318d400f46258c4a007a310c621003d187e30f801e8bff17fc00f45fd8bfa007a2fdc5fb003d13a6274801e8a2718c400f44db89b6007a275c4eb003d138e271801e831b144c0c6404186e2010201fc345007d07de1f881f68d7f024c5e643bd86c231ea074c0e907791af64138b528d7701b44fe46b986c235ea281cc870825126601284988147140c0514289902a0a22086c35b0219172e40f8ef0805300a42e54589804e1622357c40321911a4e4098c9680fb009c03e42179026085a347cbfd17fd095640f82548d13204c83946798d5a213a33bc36b119d199e35989968ca301bc8c8464d91ba0f72323d0cf075d190e5ba83628c774d2c12e45eb99360b9a2f2d2490739178e516837a8bab4b34169459b98320b9a2c5d23d00d1161e92383e2884f061c21340ef81de105a2c0c475131514f62f1801e8a53179400f45118bd6007a207c40f066d13e68f4801e89e71acc35690b68673396403c820901ee0d9419c400d801a3baa277c00d0e11137600691d0814f003405344d9801a1b5a03bc00d00ed000e0068002899f00347994041801a0102266c00d1e3113060068ed6897f0034749449d801a257a1ecc00d07b112460068b3a88fb0034321447b801a11f2233c00d0d7d10fe006924c887300349414433801a4612214c00d0fe910860069224883b00347b94381801a0e0220bc00d1519104e00689d487c7003458e437f801a0dfa1eec00d15750ebe0068b22873b0034594437b801a2bc21b1c00d15fd0c5e0068aa4862b003453942d3801a2c52116c00d0d7104c62e885d702f604c20e3c2eb229102be00687bc80cb1d5440887fb001a21d45708875045a3e945608755102221d48968ad70eaa071c057881110ea0f9411682d3225a019400f85710aca2ab41798adb0cc2233445b91e705e235b45bc8a7e85e31acc4b442d3a25a318215ac00d225e2b8212bc00d123908b63aa88110c5a1fe2115c00d25a9071e4088755038e23042ea41c790223ffa057c811015d021e0068043010e1ef2079c77d01f1021e0328411038e021c11582f11e9a0d6c18b8363186a14a40c580130a8a258a043c1c70822019404b8087056a3d34079822d06b60c5c29440f380ca071c2088097010e0ae4079422d801a010c3de41c788220cf4032822d03820ea40e381790f1108b6006822d0086104419b833f067a07cc106901b06c61cdc57091b115b508b6006804308220cdc19e82b507420c5c3de422b893a095c1bd41bf8abe12fa021c179045a3b1c2088043067a36bc15a826700d601bc0df8dd3186a0cdc032878905a60524009902704561a5c1b1869308f508b62088043067a08b40e082b5073a1272116c17908220ea40218337045a24fc1b2878906c6004c2a385450b560c160068934845b05e420883a90756010c19b833d060a1e2487d84390822010c19b833f045a) (ReplayFast.packedGroup 6 0x31e42244117904e187c03c856b08060b6407890b30fc103c63dc831708060b641f68315019e209c1d583c513ae0b9c2b181c112521a42062c7b700aa031435280f108060b641f684be81e30dec03c80cd8b5a0d8a062c82700aa0f8c374810318f2033439b8747018a01a416c839a819b01543748827020631e41f1839d0cd21bd437b860b082603c400982d907da1e9c3cf83150aca028432086490eba0dec18b80c91bfe352c224806905ce105c19f83ab001224f44c8920118ce337c13687ef06c6121c1f783df0c3e0b2c06685770d21040e2ae85470f3903c64138095012618bc3158d57033a1ae412b40c9904e015437483fb0316032414f9175074204f4081807105be094c08b80130a8e03c2081c3fb01920e8414f88270ac60b8c009862109b614f2064c631010e0fec41391230ac603241d481430206402c30f81b50a7a070426d80128207158c4138337067a10d421b81c10206196a089c8270225062e374863100aa11f40c58631010e209c0d686a705c21abc2ad41ada246158c41381ad036a070403c865483830b6415e87a2836b448c88d84371c9106b68918827062a0d8c0da82d9188a1a940d641b5a246158c3188087104e070432d819f087606d20e0d12307f6209c08184351421040e2b187a308fe1daa064d1230ac60f041fd882705c6099c16081c101920cf421b81030326196a171c2d905721e8a160c3c104ce01e40e0865b086e446a0c5c0550dd218c423e83fb104e0c548ba83a105820b7c16c82671b5e127c19e84410316402c009807917890b061fd8827089206940cf801907f6209c2228449033e06940da82e32442158c038825305820cc4324879f0d4a0dec2da85a506c50b8e04b904905720cf41d28149268906d64138117002614ec62641ad8b6a0dea02ac2e30f760152091c5fb0bfe32d40d640f18a8214f202ac25d024603c417187b7073a0a0c413828100d200341ee83e30dd20c5c175833b00aa17ec2ff912300e20b7c0d686a7082e07ec3aa8b8a835b209c6f587a70cea3bb202ac3dd062e03c4140806904ba048c17187b7073a00341f186f705060e0c20981ad07ca06d41e78315133622bc5c3894b0cd2202c2b483630c3e179c02a8e8317b630722ddc1430c4a179a1e7c827034e0e641e780130c4a0a7c32d856322450f3e0d3882705b2392427243998aba188432d41b581e20a0403483dd035a0fcc1f883e5062e097409182e30f6e0e74141882707c6104c37483ab07721ac41c4851f036a069c88b8013053f050c1d141b5904e06d4009823d033e0dfc22341b585020b64222874506fd06b6374812304ba0b8c07887b7073a0a0c19d83dd062e0bac1408069001a0f8c37b8413036a0a7c1d583b90fd23434358899311723a441948399062a3e6407081ad079d0e66413828100d2008c319433b862e209c1ee80a706861a9c17083151bd619d426b429f85d6209c3db839d0dea1bdc1408069036a266c1878315034e0a7c19d856906c6187c32c433b85d63db214fc66f0ce106d614080690706104c45788a912962f545ab87ef064e182c02a866919e101563d4856f0ada14f426386d5053e06d402a42e384ba03c409186e908fa0b8c2fe8630849b187c2d241e5852a0932078c25d024603c41ce856b07ba1ba41e2881f0f6e1ee43f082d3099e0b8c18b85ed16b618140bc82eb05be01a46788905115207940d38315019e19ec7cc41e585d6445c2248f050026045c1f28b9d08fe1cdc098d0c10b46183c1b140f187c6048c37b833b03ca03c420986b110e204c20dfc5bb06f504c61f183dd070615ac2f78069082e104c4f28131127903c619d806904ba0034141882703ca105c1f181d90f9a15ac09183dd0dd2052c334839900e2158c0df80f10d4a343c1bd82eb0b5a0c5c1b185bb077e0c5488b8079236503c62b188270f4e1e7416c8d570026151c2a280f109760dec8d986c38b760c520dfc563104e067c0d3804d097e1a9423c819d0f4e06fc16c854500250e660a5882700de0b7c2f48399034e12fc270c5651aa10e6641384e51e0a156c08b80130f0a11fc32d423d8d4e209c170819f188a3c120f2c28303b21a9c19d81230dd2097441382e117c631142ad9123222e08f40d281e486770a0c0bc812387ba0f8c20986e905ce01dc12e86c7024611f41ce8399050215ac3348cf110ce22a443c833b09c20b843dd8b8d062e119c4d584d706291386140856b1a1e105a19dc7490e961b0c19d8f7087330f8c091839d0dea1bdc03b82e707ba104c03483eb073217bc2708993072a0ed45a68a19181e1ac43a7861507110e661cc82e707ba01a41f583e300ee38aa362d1390ac646ca1ccc6c704ba15a41b1861f0d8a14442f385fb07311b162b483630c3e209c84381a50bfe1962230c34306290e662d181d388c23cda091c25d0d8e209c03b82e707ba0f8c374875905a6133c1cc81d3050217f403487e107560f5c091856906c6187c84385e682471ebc44d8393184e1b1409190c10c16179a0e9c3990ad6074a1ccc3e507d63fc403441d390ca264c3d7889b0de61bc420986e90d920e641c98151025a0eac172875b03a601a23adc8270fc22d6c16f8b8d08ce3b02364c7af117e21845c386e90d8a1b2403487b9006e0c5c1b18d55133e0dec18a85650d091d663e6910e8d9321944c986c51699))))) (q (q (q (ReplayFast.packedGroup 6 0xc54053833f034e2054225868f05aa004c3be908e80d71ba40c880a709ba0e04035828101f20d141758343062a1edc1ce862d034e205404b85ef070a1ffc1f2840105ce0ec43eb897f118a0e4c12290970aaa14d43738730870b18b43af853b226e196a04bc2db052249e2037c04b012e125c18d8de50986386c1618d6f0a9614d43ba852917be255a035c33f09ba029c0358921034e01bc2778c291d5a07b602586ad0ab2379470d8dc880df0644035834509ba1edc5538921034e162c1c08b6b0d823d9c1c281ed1242029c26e86791d5901ae2c583810322029c26e833f075e0c5c1a18315034e01ac3938c29073a13bc047838500de07b603891370aaa195a037c6690dd201bc16d833d0aa607b42f685ef0e45052e307814a870b182c310814b8bde3702035c381075e1ba4036806b02960b0c3db87310f6e0e742c5873d066240747d689868297064418b8343062a029c26e814b103e081e1eb80c282970cfc26e819100da0c5c1a18315034e162c19e814b05d60e041d784130dd2029c109839d040e1ab41bd873d0fd2264c4c88995117234245f9895b1ec61dc43b7854f0a66080434f832f090a122c06f83630c4e16a2103c33f09ba0644036831706860c540d3858b067a052c2098097014e084c1c2836306360dec39e848b0fd2264c4c889951a122fcc4ad869f1ec61dc43b78201040d0e1631381a70e7a1fa41c285528703064405384dd067e0b843538381062e0d0c35e83148703029c26e82e1067e1af4490433d87ca0fac221912305cd0cc608b830189d2188429e42d789c614f20e1c82713ae0f5c1e289df21d2158c91a9171208e070a165c60b1c0106460c885e30b720f72160c11f1e9e196211fc0790cb1082e83f84de815b2904056415d835e1acc170815c83bb1acc1708097063506461ee8921014e012c1ee84dd067e069c12f81dd024206442af80b904162afc40a8709088e0b6c0b6912307c1082e1ee81dd0ab2097c0c880a70096137464a81a7067e1f8c11f82c101ea004c16a820a8583190c2d783dc847f029c02584dd192a0f740ee8559067e069c12f81910abe02e411f801301ea193211fc04b0126081480b916b05960c020eec92104be0644053804b09ba32540d3833f047e162c0ee82c101260b54102901708960c0440f86a3059712542c042c1809632540d382c1032601e480b42c18096069c0908e8702de291211fc92109ba1cfc3be909683bb012c0d3812104160b6c12086a30d5a0dcc261823f098a01c40ee845d01a5090640f8b5b0cbd082e120844b0d5a207c3514191867e029c02584dd034e048464a8191202e0b0416b8bb7098612f4165858b0d5a189c03c86a318660b5440f91a704150b5e05384dd067e157c2ac80131eca0b542c58c330417090411c86ad051a1a8c40f820a8597012c74384c3097a05bc356801b19410b06053804b067e13740d38c950322405c24a84970b420c040098c331eca0b544f1858b0482077425886a3103e197212fc921014e137412f8f1d00761aac0d742bd85fe0d3c07742a786c60d44534405580aa1b1a136c5fd0a79095e1a6825d07a60c5a106c0dd0bcd070672c890b22c21962087c81b0aca45c40e085570f460af408741c1903615948b882d7055e043e2b2881b0f720cf419a8381021e197a0b8c3a105cd05162d883148263396425f40c98d1a141a062c06f00d617a202ac25d0023031441380110cb2004406288270caa069c18a8565037d004600880c5104e01541f186e90bda03242fe8b5b0c0e15ac16f81710382067c0d3864f062a04940988445067e0d7c1ab8417062e033c25f86a505a607440a282ed05ce25ac7ee80190292094c10693451a4d04c60cf866906d21cdc03483e507f610b45ce82e7125615ac1768130838303245ad82df00aa004406288270892062e5af8c7882e3209c3d38deb0c9e062a064c47d0022209c02a86e901920dec066868902e207043d3855b0c9e0a9a0e0c2e104d905c6353826c822f17ec2ff8070819311f406280550dd21a9441385650f4e0b645f18f1d009a06743448a088023031441380550dd2045c00890e908fa03242b286a50f4e10ec32e40c982e209b472c835f0d4e2f8c089804f0ee601c2008c2cb022e031441380550dd21a2406480111cb20d7c17081b597c6013c884855a8193100c212855a80230b2c02a8117104e1ba4064879d0f3e157416c84350022004a064c6e900aa045c0e08673221a0bfc20b868900d2003416583ab104e355c06482d9057a0fb43d38c45036a0c542b2876305ce033c1a6839d05da0c3c00488a904ae264446284cd1b0d03260e08117018a015437480131c9e032416042cb8382045c02a86a70d4a09b65068977097d095e20b82ed196222bc4a58b8707c619a41bd82570ad615bc2b6803704da3a5c034800d0b050b06173831507c619a420b83ab104e157469a865b084e10dc21d8337244237dc2a085290ad645a412bc0cf069a1a420e0c0c5104e11f426a89d6822f0d8c0628305104e069c5f380f18b5a0dea062c05507c6104c37480c508fa0b4c26783690de21bcc03487b9062e045c1b18569035a0eac1e282e705da43bc3d7886510f2226c07881c1002636cc8558315067e033c34841c18c16147c3108397072a0e442e441ad904e1f845ad86450c8227d416f85470317) (q (ReplayFast.packedGroup 6 0xb9c02f876f00aa17bc19e405f812e0e7418b858b008a264400482e7132a256c4a38993053613740358191014e0cfc2a6854f014a17bc04b841300be23ec1ce8191062e0bac035829b014e084c26e833f067a13bc02a8e912676134429982970da5029610983b90bea0a7405240458536137404b839d062e104c0358191014e0cfc81b87e70fd22d3417385f7008a04a42fc82fc808b17dc2098107042601141dc85f51b860a7619e8054808b14cc21782fd0eee21244ac804511e216142564299812e10fa094d0370fce0a743f440a58fa636244bf8bd5206e1fa402883f3025101662c58097073a0dec1d78191062e104c0538213053215342a782db0baa1be43e88553130a261c1f883f3182a256c04283890ee2228416480590922029216dc097075e162c16d854f0a9a0e740c8831705d6104c18387e71b8213044c98991076e0ee468488c70626017c6d38e5511f611643a04307812e0ebc2c582db0a9e15340c88317073a104c30a832f060e24f45c38bf3132a3d8c29690370fb21fa2197c3230402154c41a83b30e020ee417e4307894e1a7a16dc54d012e064418b839d16920b9c14d84dd00d6029c19f833d09de01546a48dc10aa626141f883f31a1237ec27a4299812e064418b839d0b160a6c26e83af00d6029c19f80b396920b9c0d384130426171c02a86f905a60cf40598299132226545f9895b1ed21f5214cd0370fce185430983068167171c5a482e70dda1c0437f82eb08260f9433a87e9106a147c4c98991132a0ee445c8d09118e256c189805f0eee23ec2998299065e07f472a845907a2134c05985d684530b6c1e0825b04510cf60d383310cea0cf41e0878a867b069c08b833d09c6448c0698070867b4c5c00986250a790cc6274860906610c1e2e387010dfe02141d988a105fa0b241dc87870eed0a3e041861a84e3448c09f425f903e49e43f082db16b5090e90083230fd105ce36f827109c601c2056c0791f0501d60a186d900e9025e0538191068a01ac14d84dd067e025c55385b90bc616bc32181a704b23794056816f00da1d8a082c81f0bfa1f8204bc29b09ba06441a281a7014e03e43e68097067e16e42f182591bca16bc32180ad216e13cc04dc1ed0241025e12f8eac80d70a6c05384dd067e01ac0b982e101363ab412184dd014e0a6c0b98191062e0bac19f806b0baa0b848418bfd104e025c26b81a70dd239243c8865f00e206542ae878d0dae30cc11d9101020a187c2b586611d89090e19f80a7053601ac0b984dd05c2026c248420785c2277c40e82068137012c359809b051e090a14dc1911242118418b4173853601ac1838173014e13740d3817b087e024e38d809285370a6c183817304550a6e140806b060e05cc1bd8191062e0bac2ea86e909ba0cf46fe829b07c50cf6251872a860f01ac05384dd067e0c1c02581a7102a025c0bd87830186417c1604307814e012c0b9806b09ba0cfc0bd843f0187069c40f89bb00c2030c3ed82cd05aa01e4160417b834e05ec395429192622fcc183417380d606441a280f9216e01ac05384dd02e6069c0bdc81f012e1cbc28a824082e7029c0c8834509ba0cfc38c817a81a704f47c7817301a613ac00f417b98aa02e2049cb5b103e090435d851500e101ae0c88093068a03e4554806b02f61c2c75f417b80d60644049834501f242ba035c19101260d14053892100d6137419f817b185206842dc85e30d5a0484858417b82f6029c19e85e30d5a0a4219ec5b901250a460c88093068a029c07c8aa907d62a5449084dd067e0a4402582e10e5a0c6c0d083c312290a4604984dd014e248433c804b06e63f9a0bdc0a70322024c1a280f909de2aa449086e909ba0cfc0bd8b6b1f12264c4ca895b0cd2029c5b585b90bc61ab4490804b1a120cfc6cf41218096137c1c28121002602b40b6891482f703e455486e905c21c7455387e913222fcc3e983ab2105024e0358191014e137419f831705d60d0c18a83810b16024c170871d0e5a1c7c385839d03420cf4277831508261ba4148867505ce00241d88d19231a3acc4c88dab130a05ec12582490fd2303c1d986cd08362192148c1a105c21ba422183ab0fa625fc5ea800d0fd1024e3db839d07020ebc2c58191062e0d0c18a806b0dd2029c26e833f034e024c00982d5052226441c8844307ca308a1c8c33f09ba1ba418b87b707020e740c88343062a069c03580930026029c16a829113220ebc2c5839107021edc2c586e9073a2ff419f84dd062e06441a18315034e01ac0498013014e0b541488991075e0f0c8918c290a2a0e54277429197e600243e982e707560ff42214093832213743db839d07020ebc2c586e901260eac3e9897f17aa0a4438a9123072339a4173429187021edc2c586e9073a024c1d587d312fe2f541488bfd03220c5c1a1831509ba069c1d784ef0e6233b428a902c81271374053819100d60c5c1a183150702162c1d787b7073a0e440d386e9067e1e2c0498c2900e213bc89b8515072a26445f9839308650e568168cec8127137419f8191062e0d0c18a81a7014e01ac1c0858b075e1edc1ce839101261ba41ca8991072e01e41c28ed905150e5e1b1873d169a269c14fc29f05cd0e5618b8bf300120b9c1c9d01d053d0e4633a82e700122644734438581ea137a1c0c4dd00d6119c0c883170686) (ReplayFast.packedGroup 6 0x17f413684e309d64484038820d027a3e3a11ac94717be194c263822f8c3e09b20d0cced1f121cec81781810341087e18c80bf1dc1084617782b2840b09cc30e41dd8df633420e1caa91fda2a6a0d7ca9b15522a848048aa283430a845d2419195ba2b5c8048ade82e30da4590415f8f5a0e3c2e9412f8d82015420986cf09661b42053c56b0d820154209886110ca43044a5891f07de1b4411785f104f5025e1ee85c505cd01fe04b837b00fe1b0a04bc07f062a1b0402a8097014e277c15481a50059029e12a841710360f4c3f086310f6e095c18b83ab05ce400c169409780fe095402684170aca1d1c3f186c100aa19a420985fd16b643a44fa860705be1c946ab856b0f6e0b4c04b876b052a0afc15c8293038a2eac4978bd5175e2e7c6788cdf1eb61b3c8f8878f08aa0e347ee82e6812f0b4c2b587470d82015433484130a3e151425e846519422874762844f029224bc5ea8baf173e48444f28f5b23e20f741c6896b05cd01fe40d866900fe275c0118417034e1d1c04b87e10cbe1c743ca855d05a61ee42ed870f062d025e0d385fd0b9615ac1b0836d07ba344418b407f834e1814724406f89d214f2035c55d16e62e9c131815f078614fc78b865a803b00745b98ba700da13b202fc5fb022e44e416f8711017a113202bc23904761acc02740458bde385200dc09709ba0114053806b17c60dec06684dd008a00dc02b80a709ba01141708191012e01ac14d833f0b1601bc039839d0816135c1d5801b0baa05c491085630aba448c02f816d0c3e477202fc37b0cc20c5c1738009127a12d445b83e50b1e0bac2098107025e06844648865035e01fc3a9805e835f15d42c78107035e05d49138012835f087c1cf90bd10d603aa0d0c31705ce002449e84b5116e104c21c8d47025a091402f86e30ea613b41cf844f10d6087c07590bc825f15dc097925c82e3135c20582e10db21d5c54f862b07fe0a2c2d491b3236a0a3410887850475006e26b8827034e0b843538cf7046a1af436c8a9f00f20a2c2d486d70036126a0b6c4eb0dbd01be2c5809703220c5c006806f05ce0484022809700d60a6c05384dd073a069c12f815d8386135a037c09709ba029c035829b00de0e741e2825e80df162c04b800d008a137400884ef062e01ac0c8806f06760b4a037c669052224f44c8824280af029c26e804505c2025c18b806b0536064419f86b302ba06bc02b831b12e61e8459c820521ba204c40e81dd0ac2162c1ce806f22021b8400681710243002486a406f8d6619e403881a10241011604b829b014e137419f804504d601bc03480b38502012c0d388151bca02cc160901702de17a4317855f212d02ce0d38de504b204ca037c09704d61f8c21f80970166023c02a84ef04d60e741d7829b014e01140c884dd067e1ab433c804b062e104c0378363029615a40d383731bca405c038900502da0d7414f406f862e0bac0d38de500de09660b7820a80df01bc09040b3812e09ac1ce829b014e0114025806b09ba0cfc059860b04ea17b414e85ef067a069c12c8fa90bcd0a7604b826b0fc610fa13ac09704d61f8c21f80b304d6011404b806b0536064405384dd0ce60e741d784a1062e104c19f873d16920b9c13a86ad0cf2012c0d38373067a01c47e781ed02420d8a13ac2eb132626446848bf31ec62d8c08487d505ca0c4c18488e911ce0a6422b87a9083207fc35040b3812e09ac1ce83af008a128418b8413053602cc2c7873d0fce26445f98f6316c60424199891904e90a6648488650b3a163214bc56b1caa382a13ac1070b8102ce04b826b0fc60d8c059843f0536025c135839d075e0c5c209806b0322029c26e833f0ad217bc1ae833d05cd02ce022829b014e012c19f84dd034e405c04a809704d60e741d7831700d6064413a86f905a61ab480a873d0a9602ca13ac09704d60e741d7873d1a6109ae14d80a7008a01ac12084dc8417012c1054241903e097c8748c710abe275a029c25b259619d42ef84b6808b011426e881f00a506a6274867480a7025c0d4858b008a064418b82eb00d60a6c05384dd067e09ac4eb83d5078a0b9c1f583af06f60904284855500a60d8c245856920f64dbc1f14053834e43d430580790c3e0b542b5844b2536014a120c1a7048109ae26e80a7053601ac12f804483530114140806b09ba15ac04b837b03220c5c175829b014e1edc12f85d521d21984099843106c61cdc5f6405988023a7c6fd8362808b011402c84dd08020a0404b837b075e064418b82eb00d606a427786690e7237d474f8362835306a4200881504e906a613087610dc1016604b804509ba01642518054814b369c02f866b07a1017e6d3869b0d3208042784059812e0ebc1bd839d062e0b9c004895707620114140819105d6104c68c81a9130a0164759918d00be0a8c14b8d8880bf04bc09683b100be0e7a02cc097062e0b9c1ce8d1912fe23144c283af0012255c1bd81a9127a0ec4022828103220bac209806b014e084c19183e707d212741c4839f113a016472d812f00bf017c33686dc80bf116448883d080b3091437087371b1209ac1644045812e0ebc2c5873d00b217b414d84dd034e162c04b839d06f60ebc18b8299008a0edc7b1870112fe370c5ea854b205a1f9a022c29b09ba162c04b839d062e01ac053833f008a26444ca800912b6))) (q (q (ReplayFast.packedGroup 6 0x5ec82a81a082f7128c04e405380a613a43044105813a0fec7ee40ef81be07cc89240c386a229ba037c51300dd026642d8aaa80df01bc2f38143002501763db805d013a16f42d78a771606414c02e85af160602742de8a770b722bd41be8aa9034e2c6440f8abf00ce026487180ad018643a45ad87db05a248a422440c3813a069c548881f08da19643b1861f0dd215ac3308d44813301742de8a770b722bd40338a910b5e2c0c04e837d15522afc1758b19164e2c843758fba80cf02741ba804b0482030c0bd405d8f6e019c04e80ef0f7202640829053097e438c017805d00c5026604e86af0262069c829920304821f6c04c4131860a04dc25f40ef80ce027440f80ef020a04c40d3836112ee03dc5068c8118f244144559188826f242c31f41318c8e12fc03380ef020a074c18f82e90f7203b409888f90e2630b41c181810c72438c14a8214826303b4323813700bb16f402e8a5e820b027440f830506c21ee40608fd081df06840778131017303bc04e835f103e024c32a86050172419463c40ef813a1abc03c4093813a0d7c2ac855f012503b663b80ee813302741af881f0cb2197c2af8539012731e405c4067813a041403387b904fe006c04987c112de16f42b58099034e05fc0318c5f00ba03b4466417f813a207c01786270d6e05fc32c4093813a019c3dc801b020a09fc40f87c112de25b45ea85bd0ad602640d3837501264cf430582cd0b4619744dd820b1e3e14dc9b74093813a069c1e2802f04be438c049409994da297c1458a6080cf027440f8e3f05d202643dc801b04621f044ba896d12b62e1c5ea8067034e06cc61681af0c1643a432c40679c7e16f452e806714c108c65898ab916362a2c59f8aa2813338fc04e87b900361f044b78931046205ec146824107560f1404c8c5f04e508c63dc801b052209d41184291813a191c2dc817b04822bba118c7c112da16f45ea8a6314de39dc5304105820a1ee4148801b0c9a345c3e08975170e16bc6808231150504160d08104835f1cec6768f890c160f9432e84490a9639ca082c09d103e480c3268305034e0054710896f12da2f540d785fd020a0b2c32c41af8ad606bc2d782eb1d2a2332082c09d078a069c40f85fd020a11b4638872f0ab219d422f402f813a207c33a91311fba2d6c0174291813a480c182804b04820dd4061413795922a5456584290f8215ec09b41d3813a207c2fe822f0c3e086c32a850903a509d60d0809d07060f142de82750ad60a345368a5f0f8204dc537428d813a05ec12f4275813a08bc10d81050a1e074a0d0c09d240609d41824135813a207c1e283fb01823f743f0835f02c20682017c135005d0a2e1758e2684ff027440f85fd0c3e179c7508cea84f717f4180427582f609020d0cdbf137504de37581a0821f043c04e4135813a0f141ff87e1074604d44dd410f8c4a043c2f38763026e26ea0b3d0a10da103ae1ed8869076603ac0b3426987ba0bac5ef423780aa273c1f141c79caa08dc46641c18aca0bc204ec09d100e415431d410f8c020b5a04ec25d013a09a43db87b90e1a071c40d85bd021e2b6c5608a97033218ec532866105da0ce453f81d1038215ac41e8d02838317f430f81c10fc109a61348ae484e730bc2be88cc84d31edc0e3809d0eda38fc134810f13722b7456d8ac10ad61ee454b81990f2638c4497888b115224f42dc8cc90eca3a2c66f82fd0b7a212444f8a65008e1ad453f81d11e6909b63338414821f071c04e863b0b722b54485881b0aca438c009840d04da197c08789df0fba3652136cb5b0fbe142a134c1c7013a206c2fe863b0c3e450409841c784ba1edc04e934b04d2071c3dc801b0e1a206c56d8aad152e15ac33082eb0b72233456a88b70aca16f4532826d17f22de453f86b305ba453c5ad8079228109b6386915721c602b2135c737033a259a0e3c09d0f721edc9a582691c7e006c55681c7152d09a640d85fd0c3e08bc8a08f1f043502763db809c84c7187c72c4259a1fe103420a40b18abe11e4058409d84ba02743dc8198847329f419c8a62813b2b7c31d87c112ea25b45c38bd515ca2b6c04e8c3f090a4d5c30585a901ee3a1206ec18104d1027656d8ae5013a18ec3e0896d17aa25d45c3896f15be2ab413f8b4d158203742b587e90cc20c9461c421b8c3e168a106cacd13a22ae429182f31fd6086a06ec20d0e36037210dc4711199072e009860b00dd056627f82388163138c28e409d84b20564058825d15ca027456d84a113723a6456e8adf0812066454b8ac10cc633a477b87c1185a28940e5852512da13ec23487e50aa1027656d84a11d322b7456f8409158202744c98991132a305460d894712b6332467387c111fa2e943b787710a4209241238551043626da04ec4a1083e3e247c983e507de391c04e833f0c060cdc8ad819181fe18fa058c2590f7202c412e93750942345c56e840903321cec3e08c2d144a3bdc4b7896d0a4a13ec2a8894717aa23fc47e819111e6217a0accae508121ee41c18adf04ba2b7471f8adb05d2066454b81590f8215ac0d0409d9dee2894293846f013906864b7897512da24c44a3846b12b62f543b281a084b34a9c12e40dd8bfa08bc106861f0bce01bc27583cb04b6050c00980dd07420afc97b4257827a01c2121c4f50fcd08ee312801284731f1c3bb420d8c3e) (ReplayFast.packedGroup 6 0x29e02e827b005e0b9c17685fd021e004c04e8067082e074440f8c79017a0c540538cfb0f5215a4457836316fa08bc33f84e30dd21d8a05ec361220a0abc19a40a784f6017401782e705da019c20b81d1014d023e039802d00ba15ac04782e7005e02f45ad87db04b61b9205ec05d02f601a4169831700ce105c1d7813507ba0bac05c408f805a0174039817b00d215ac169831700ce105c1d782ed011e02f45ad809d21d201742b58067082e074440f8105026203041688796820b02743ed90e9103e019c0d38361089a111c0b086e518f103061b080a7862a3d2c67d408f813a01cc04789bb034a018440f8067005a1c6c41f86e900ba0c5c176817b00d215ac1698417075e029c05ec0b907b9029e17681d106c20c5467d88af16fa347a047c02d00ba0c5c176856b013a0b4c033841703a2207c3f083ab1e960c32039c02d00ba0b4c18b8067082e0ebc04e881f00aa0f8c2678d53125e01cc034817f06c630ac103883d079a0b9a039c05d075e019c20b83e31aa624bc5cf8055011e23f45d284c7048a01cc2b4856b045e0d8a039c067082e354c4978d45107a0f7408282e6805b00b4053807300c5029e04e870d018101ce04e80730e1a21d440f80670706029c8748b5b05be02f422684492452049491a842306fe02b45a78f1d2405049604e881f035a062a053c70d013a207c3f087630ac6392432a819f0c9610ec23f801280ff02f4224402d805a0b4c26780a7050201fa053c055062e15ac053807f80fe01a2053c067082e0da46a283dc805b00b42fe809d03a60c1401c9202805b019c0168125014e2a440d98916824b00b458c81b326e9029e0168125029e029c59081b32131029e1758067057a029a0a7c067024a0af40a78171156d053e04e85bd0b5e053c0ae8179157e414c581414f94c20da453b412581f22aa2016c09d103e019c3f1802d0b722a042b285bd14ba069c01c90e90c0e2d6c4fa89df05be1adc3b59171089100b60a7809d103e00b45888b8915920f1462d81a7222e04949ba40ab8cea004c0cf8446805b053c18f801b013a207c11981a7005a0f1488b80ab024a08c484c4125813a069c40f80ad00f2157435b8124815702740d3881f18aa112416f90b116b608fa016c09d029e08cc0d3831f18be02ac565856b07d6161c78e802d0c161cdc71f90c081570c7c62f801b00ce029c18f80aa84670c7c00d809d00ce0dfc476892b04630bac053414f80ce02740a781a7046229ec1b085cb00723b9a118c09d029e069c1188ab506c2172c01c9244846302740a781a7103e08c41e29117046616e432680ad21c62aba119c361093d08c604e814f034e08c455b83610b9600e42c34231813a053c0d3806702ba0cfc00d82bd0b9600e450689771a55057604e815d014e16e42d78c5f05da2b0c4e1836100f5057604e81a715260d842dc85cb00722a620a7c067029e23b40ae806701da16f452f8a6d14c60bb4053415d813a0f1440f85bd14c204148bb85650262445c17181a513bd02e639e8e2881572a845498a7917122a52053c56b03a2198c682409387c6003433480a680cf1edc03380b9013a09543dc809324060d8a049c15d00ce027412a8093017208c405587f102f2317c90182d300220f8c6fe837a815702740398875015620c2118c067013a095404982810fe108562d98af482bb019c04e825501260da457a80b924f502ae04e881d0155030601786310aba1d5c4fa40938126019c05c809d04aa480a055c1a702ba008a049c09d00ce01cc03f40678f6e017404e80670126232c034409380ba02e41b182d3075e1cf40558055213e0dec1f1809d00ce0d7c330881f0126030417382150bfa31c4182421581720d8c30785d9014d02ae05c805d06c615a41d7873d013a019c1af82d30cc2207c3dc80c1062e0b9c718893d132202ac0f98ca907ca31e43f7860f04f5081e02e83dd0f720c5c175801b050215c41d787390cc2104c04e826920f621843d781671d8a22dc49e848f091a2df4459824508de369c2bc876509320c3c1c38fe505cd019e05c81dd00ce0c120eec05d045502e605c81dd013a069c10383750b9639243b141dd8172027412a84be836700dc04e417f82fe01a2061c0c3154101fe04e807f07c506be0cf84050895068633a844881731ee43db809d01720ce43578130817301741698661075e05fc034873d013a02e418b801b07ba09fc175856b119a21843d7893d16fa22cc61f8da70dfa12140d0837b16fe077424386e909320c3c25f83ab04bd06862d190e30c1600bc04b40b980ba0f8c02a82d3013a207c18b83af035e0d7c06082e705da068405c837a835f01740bf806907c6133c047805505a60c5c1d7841300360f741758235116e24f45a58c3f1872369c24281a106f6019c18a8fe1043615ac0b388651d8a202c4a4846904de1e3c329808d0a560a8486041a19f2237f4497822f173e33920bfc09d062e0a043db817b1fee3a7c169805507c6006c1ee83e508ce09a41758dfd116e0dec19480df190101763dc87b700ba02740bf81a11fee0a2418241a180ba03e40bf82bd013a20240bd81a115722a2c58d82eb03f6345c74f912d07ca1cdc5c541a180ba05ec71f817f01f21f8c0d08c2b0c9a0bac678892f0b5e08ca0d0c05d02f602744048e9f0c5244b47eb896320d505fe04e805d1012)) (q (ReplayFast.packedGroup 6 0x46c223816f041105ce16d815d05b605cc54b42db82da0b6c2d78a9b21c20ba60cf88270aca0b5216dc16d05b60de41688379033e209c2b282d505150b6e0cf88270b3615949af82d58c5619720b6c16d05ce097404e8011062e0b6c1bd8255001222dc1d882ed00d217bc2d68363097e0b8c35382d485c7105c5068e4512ee0f7216dc25507620bb403486a50bde097416ac10f07c6015400680930cd2173a0b6c16d05a205b4870817382e617b477e806282db0b5414582d502da3a2216ac09d00220b541198aa915a6424c1d886dd0cd204e459042d5813a00440b6824103a605742b582ed0d4a043c894826882db05cc2f6801102da3ddc04e8a95135a1a942f6810f15421f046968d3b12ea25b41da8b8717aa3e142d3416d9dfa05b209cc6a50aca1c2c36c819d0f42438c09c801282db02740b686a5021e1f044b782db17e6358c5f142cb845e08c62d9823082e705cc870817305a205cc164c3790b3505ce16481730c750b260b98039060905ce04e807f152e027403f815d0022027403f837902db159c0e9407f8aca209c6c08655034a01e439682d909c100be41381132246008a008c02f04ba00bc008809d00fe0d8c078807f06c606840a2415585d60d02091c669007e24f44c889e5096a037201fcbf3128e1f4436785ed0e4500be008809d005e2b9403f8e88805f00bc858802f152e027416490e0805f00bc31d802f007e0572053c5bd047d00fe01792a70f8200bc091896f12da2fcc5ea803f063e029c56e87d5026e35cc3328da313720a540c08452807f25b45ea937d12de2fcc5b18b5712ea2e1c4dc8aad15ba49b4175803f1ae63d744b0842f02da0b92091c09d002200bc31d870b00ea187c2f385ff022e05cc12d86d923761692017c09d00220554017812305960e0c3e0897512da2e1c5ea8a89049e2bb42d98afa8597004409183050343209c78e81a70072188431281170ca2004a0aac70b066219d40aa86d90b7617ec02981168247004404e807f859201fc25f402f82261a9c01791230bfe1cb4091407f8c3e209c0d391b30cb2158c2ae8117224619d45c74011813a004457280690b722bd41648e888023027403f831705ce09740d0837b0022033208cc8270d4e0b840d7810e8023187c2c7809d062e0b9c0d0825507620bb408c83dd1cb20c5406783d91e8e1ba400885ed05b904660048991116e0bb41f581211fd6373c08c41a184aa0ec417682c905aa0d8c1f180110ad219a423d8691130a033c3eb81a1062901fe03f920300fe18ec165828a85ab209c35285650e16043c270819f0c4a0b7c16a42cb813a0b8c16590b085c7209c2b28991060a3c7401c860b0bfe045c3f3872d0e6e263216ac1170cb501fe03f815d00fe2a5c03f87c112de0024560407f813a0b24870809d05920b4404e82c900fe187c16a87c105b725bc4ba896d00122e1c5ea8a7d049e2b2a16ac09d05aa1cb42ff81a50f210b56170809d0d4e209c807855b057e135c25f42c9904e187c8a082c90bfe1cb203fc827013a1c2c16482d504822a543e0896f12da2fcc5ea8b5705b629e469c8a9318aa0b742f681170faa0b7c1d5807e85bb187c180853d1e3e13ac2d580ff251603f216dca950e16209c35382e1201e043c39b819f18aa2d34225835f15250b5604e870b05920b34168c5b904610b363e0896f0597002403142c9904e187c8a084e105be045a129d12300e2094c08a402f85c2044c41391230e8a1cb40d28399005d043e385810e858300fc29884c917ee0e220b6c41903fe30720aac07527121b8436f817302da098427483c302a903763328da301ba335215cc4c9206a0e22062d01b0d5e42b2016c02d018902ce01680b2856700b42f442af805a17aa043c02d010d010e0168042837b00b40de42a9805a435a151c02d22390a8601691ea853f00b4260429d805a404214dc02d17250a4e0168856852300b44f4428d805a45aa145c02d0bc909fe016843e84f700b48e74279805a4baa13ac02d250109ce01689d884d300b458f425f805a2af212ac02d073909060168aa6847f00b453a4235805a2c92119c02d165908c60168af2845f00b45804209805a0f82103c02d162d07760168a8e83a700b456841d18e0a139a0d9c0750746257433a851309d214420d6c02d05da0bac5688abd11a2021a0d0c5ed0071062e38287d304f219fa0bfc7c112da2f544ba8b8712de05fc1da8c8482ff2fcc42286610e0e07d431183df200105ee2b2801719de016a087c8270db21e743cf855d021d05c637f85f31a5905760168ae282ab04fc009414f8f9e3fa209ac8271cc601e2098c3e51b7d04960d2802e821f0b6400941058ad6071a068c0830e520562060c827034e352c20a40bd85da0bac1738fb707b9015e1708017104e0d7c0d780570412120c82440b9805a0bb43a140af877217e40688f46814f17b42f7861f1cb201ca04ec02d015d023e1dc8ef51a7501d609e8b2f00e901ce30f85652282195c2f3882724d1019e2b291410cbe192c03c40618b0a19f202ec83d22e500be1e181a0805b1edc3dc809d103e019c016805d082e0c5c039802f067e006c1a68315034e023c0308154811f02748298105103e1d8c23681dc805f01cc016805d05a60c5c04780a707ba00bc2b4827f06c500be02e827b005e0b9c176817b00d2019c20b80b9075d) (ReplayFast.packedGroup 6 0x1cf45ec8d25185a185431c81fd054a1a6c3d5866b17820b9446a808b018e297206dc04701723edc04e804301b620c20b5c61f0bce04f403782d70602094a06dc7c112ea2e1c4b78c2f1f6e0fec00080da82d33d8c0848b6305f905960c088d7124a0a3c1fa40db8c3e12fc06d88ec82ab0fec01586af018a01e46c740b9808e004416689ad01f22aa454a87c11d7e2f644b7896d185a0fbc5f98bd501722a6c30b846281730b3407c8aa900223afc616860b0172396485c413f83f64ad42e683ad1469022e39e8bd9185a18541fa808b03f203445fa84a90d3d04a639e9037018504662dd83010025039e1c1829516aa18e46ad40db8b4a168c8718137090a12545aa826101fa1cdc70981150d3207141d58ed080872f8402140d386ea069c19e87171852045c1e180d281370dd40d3809a808f004432380111546046415e87c112da2d5c4ba8b8701b60e0c545896f13a2011c5938281102a0a242008ab918420bac0fd92b515fa395451a85cd0b2e039c2c8817d1b9e06dc1e888d907f1011e08380111546046415e87c112da2d5c5ea8975170e223c06d8a8b02522ae40fd81cd041e14c4697839f0a0a212c1108047094233fa094cfb71a2d049630c83ef0fd50466008809d1a2e00443238375034e33fc04dc6ad0136082a063c32d062622140634113865a0c4c17e888501c6031e0eb80c707a1038e0ff8da70656038c15d410f89521dda06dcacd01b62a2a061c2fd0a6604a43bb40b9803600445498aa306162a5204ac5ef1c221f4202bc257135d00be63b86cb062d0046008802f03320972017c02f00221a2400d402f8022006c19f8095062e00bc18a834d082e09741708827013a046408986a7036a209c3968291034a31e43d2844c805f015c04a8363062e004400d802f083a105c04e812501e100be02b809506c603c4008801b067e027402b809506c60c5c12a80390bda15a401782e7076202e41f180550cd2017205cc6a51e3a42ac087402f813a025402b802f0341025604a80572161025602b801106a20af40cc809514ee00441a882bd03320254534882705c2006c19f809d0232044c061874701720abc49e899118d2199453383e505222f8a05cc3fb0a91025641382e10022006c26b8023034e31e43d286a70139016e6d986d880af016c12e83170022006c19f80c1062a0d3402b841680b7004419f8199003603040768057813a12fc2b28be300fe015c34a805a80ff125424b8c7900550046008807f04b9004604a828b002205e404a801100fe03e4032828126ba2b0417680b92131025603f815d00222044314807f012a12fc2b2816905aa061c87e409580222044406807f26ba18a407c8281013a35a462f82c90d4a45045f385ed005a068c62581c5012902e633486dc812b1cb46d2807080ff004407c809500fe04fc1b183dd050215c403283e30172258445b8165062a16d40aa837b042e105a0b2c06507c60a04098837b1e42040c20b413f80fe004409cc305240604c60d388130aca00e478e868517fa18b43be8f6519c1040e0b584d6812b004403f83050d260d840d382ad0ef901fe01b8010808b0ec47b74011808a097402280950022027403f8363005e03c207dc6d90dbd00be18286a50aca0d8c2b8882700d20c5c01c8f1d034e00bc08183ff031e03ec1f18055001a355c334879d17fa04e207dc3ff0d4a1c2c9c480fb0d2e11e423a827082073c7401c86a50aca0d8c2b880690c1e209c08785c307c6015400681030a8619a43968bfd09760594232813113221fbc1f281398d1e0e941b0824507ba0bac0b3413184aa17bc4838bf317be163418187d6823712043f3407f808a01a418b80950022027403f84bf017a046c5ef83e30e16455c08883ff0261046e49e88b7017a3edc01783dd082e2de44f283e507c604c4385915702210116022811b0c7504963528565038200ec02583650a8a0dcc3998071034607b2022c0450236049207fc0ff081d049631585bd20fa2992022c11b15ca011408d92a6808b046c54b811b1d0a0274008811b008a02543e0838312ea25b45c38bd514fe093c09c8adc808b1a942b2826d0076125c009812502ba26e42b58add155a19a417580af10ca1ebc0228993117e0b0435841258e16453a08dc11b1d12046c04e8011012a01fc4b2411b8236480c08d8095002204941ff84bf026318ac0cf882701ea46cc32c81970ac60594159412582360b4408d8095097e209c0d3811105b2445c27283ab1235046e04a8011013a046c145807f85d201fa08dc09d012a004408d83ff013a08f40cf86a5104e1f044b78bf3133240741d586e90892067416f8d571b4204fc0f484750d2d046e03f86a5021e128441383830bde046c3e0896f12ea25b45f98b8717aa4074374826b134e2bec1278a828237209c0898be305c2005c89186e90e5a1cdc098855280ff1a94413807f02360494026807b02da448c21a87c8824b01fc3528565104e130c1b984970566004c16c812482db209c78e81a7222e01e208dc07f104e044c17080170566069435b8124812b05cc12e817305ce0c5c034816d002202541bd80cd033e209c12a8009116e0bb4034862b097e46cc07a82e30cb2158c17086d7056502560cf882705ce095418b8009116e0bb404a82e906c616c418a80391e3a07040168193032a105c72283dd06c2)))) (q (q (q (ReplayFast.packedGroup 6 0x3a946d383d104d215cc8944053800a020411780530139009e01382688103001404e809b05a1011e00281d3008e08bc04e80810466022c00382308117014c1174081800a074c04e8047045e004411a8053003609e45ec405383be08c2023c1a70022001411a842b0036097c3e0896d17aa39a41198815030a001e1ba80b2800b001c8588007000a006c02380ed12ee03dc5068c8118f2393a023c3392171011603f821a80872f840434007800a006c00382bd0086027418281df2405010e00281550035001e0028351057a006c0218053000e232c53b80db1605001e02380050036010c0298007057a0044040857111962b4c8498b190cc21be40224081857a0a4c1538815034e03ca029c2bd08560d447fb8a768087001c0028351069e0af4023801b063e1cf404e8053010224f44ab89910fce3f3c6928615054e2b140ef8f8515ce0e2444e8083094e010a041c27700a21dda040c2bd00120abc0ef8d2880a71cf418f8239001224f44c887e71f0a349430586150b4612140214007800a0d4415e801b0502001c0298a7704b202740ef927c80a7001400d800706a20af402380110002014c04e85af054e034c57d405387f60a047db8a6f00a60a8a003c281000a0d4400d800714ee098c7444007850200141a7804700360c7c0088007010216bc15e801b054e077c8fa40818e7a48341498009127a26443f38f85024a2efc2c980438d3e1a640dc8202800f0af400d861f1cb2086c03f84be800b011c00880b9000a26b407c8aa90f823afc0008bd912de25d44b68c2d17e6231c4ad8b8717aa060402181c302e21c4c0408a93041e369c1d9839f08b2238467e800705fa2ed42fa866b1a76134c0a885d6800f1f044b68bd5041e0e2447f889d076623841cf8975170e369c22c817112b625bc4638001025201442fa87771a7615440a880a50bae001c26940819f6e42e2021c005008e03e45548bd900223afc61681810f82000455089ad01720274021858f0c2e009c54985cd14f2034c182402792da2f541f28383063e039c31c87350dd2009a021cbd9185a06043e0896d17aa25d45c383e500022a8404e8a9b008629e40298a93041e124a029c16b022e17ec608805280870004550809d01a642e2013c33126de004c2718143135d009608c825b022d001604180b9013a19cc02387c112de30bc0618005004a02042d787c112de2fcc7b181710a5a30bc01283130706022c4ba8b8715620bac6d384592252010a012c025004e31644d84081818602e40418047013a19cc1c1808b0e72010c3e0896f17e614b40b88f6305fa011c39b87c112de02e40f380d080872c0c2518afa800b0274339838301161f044b78bf30a5a05c47b1896d121e25d45c3895b118e0c7c0218b0313ba15c417e82e50626235c44988f3000a2a440688ea51eb608441e8912904a202041fb80e30c1a0ecc16281f90555038e2b889dd0b66031c24785b70d3e167c0778a76818f0ecc1628158810315c4040861102563cb2002c7c112de2fcc2968f6302e2027402189dd06260bf42b88975170e30bc339821301a23a9410881c7000a031c53b80db83be0852068c73707920aec308818881171f044b78bf30a5a05c47b1896d17aa25d45c3888f12b6231c61780010e7a2f647e787130fce06044e082fd05ca0cb418988d7076621c44798885206e1cd40fe82a50116116434d81d70f5619ac186831109a6053a061c2810186020c74440c38186011c3e0896f185e020c05c83830e7a2f64068831f05d62f0448b85cd02dd03461c1850312de2fcc5b1896d17aa25bc5f98f6312ea2e1c4ad81690e7a1f9c0c088d702ca0fd4152932501a1030e14080470172020c74482130f8225bc5f98f6312da2f544ba895b185e1cf45ec80db05d6083c1118bc10212030a06dc96d17aa1cf43f3896f17e60e0c28181690b5e0592041c0b9030e038c06d858f0706011c3e0817112de25d44b68bf312b6223c5c38b571ec614b4089817315221aa44ee8abf03f60bf4175832711ae23ac0be83f9050e020c6dc8bf50d3e043c15841738f8225bc5f9852d1ec625b45ea8c2f02e21cf438987e70c2a05cc175820f17821a020b9c7c112da2f544ba8b87111e256c4d88a7b05fa235c04541138f8225bc5f9852d1ec625b45ab8975170e30bc0b88187013a19cc109817313ba2afc1758e55022629dc04d896482270bac089418788023a7a0b9c2130f8225bc5f9852d1ec625b45ea897512b605c41c1873d17b21c4c3f3861502e626c431c85b901a105ce3e0896f17e63d8c4b68bd512ea256c617817281c7187c05c828101b60e0c02387c112ea25b45c38b5701c6061c5488abf0d5207ec17592b501be05f41438686830f163c1c1816f97b21cf461681810f8225bc5f98f6312da2f544ba8b8712b630bc0848b6302de0bac1f88bc109ea34cc09440e3808e1f044b78bf31ec625b45ab8975170e30bc30f80b90502036c04e86730426061c4ee8abf05d6088c0c780d314ee3e640848169065a038c31b418f8502004459a9273164219a401f418784261f044b78bf31ec625b45ea897512b630bc2c783830e7a2f64616810916c605bc0b9c2eb178204a20b7c9b102d2059206dc0b91f6e0274021831f070619cc02387c112de2fcc7b1815501b614b40b888310f8225b45ea8975170e223c4ad896f185e) (ReplayFast.packedGroup 6 0x18ea00dc7c1000a25b45ea873d0fce182c72c80031d090066001815c800f000c54b40058006004456f40038006006c0088005062e0954003828117c2010c14183e305ce19a41d8802f06c615c400c402f8006006c7fb8007800e0c14002804900220ebc034873d0006001c0178417097e000c00d8005062e0954042804505ce17bc1d8829f0c16011a003c005007e0dec06680110006006c002842b000d00fe0d3800500220ebc034873d0092000c00d825503be105c2108fb7077a0d8c1d5912303e2157c0028011075e01a439e8049000609542fd803f0cae0a0c1f1860b1b12086478340498006006c002801104fe0124017841704aa0c5c02182e7001224f45f083e3075e2ee44bc4049800a095418b80030036004413f804305ce0ec41d78be107c61ce440a840705a61be488282c31b11001e7db842080070014001828100220ebc18b804906c615c402b804307ba0bac02883e312c23f6449e841700b20dec003830480af000c140800500920d8c2b88011062e095417383b100a20a0c1f1866900310146251800280930a040088005062e09540c3878305ce0a0c1f183b10cd215ac00cc5ef00b9000e008800500d20ebc18b841304aa1cf400c83630ad2000c17380491f9e052c30785ef13220f8c08d829f118e1ba437f87010772174403e82e5098e0f74479936f05d6147c72a84d28093001400c836301e2001418b8011075e01a400c800306c61cf413f825500920a0c1f1807f07ba015c0288417177e1f9c3f480dd0c3218e468482c512b208da03fc66906c615a4209825505d602bc4b0847b2122357c4c889850bee186430b82b91ec60b9202bc00507ba077c18240498942001418b8011075e01a400c800305ce0d8c2b4873d04fe104c12a8049082e00fc02b83dd05d607ec0fb80af1a1e343433683f300fe25644c28993058e05a45df80c680ff22e46848a3501d21a7a02bd12300ae096c91f403f8bf600fa028c011000a0ebc20b831700d2006400182e706c61cf42098255132626444568d0917e63d6c7528f6316c6042424c831304220c3c2d883ab062a069c1de40498116045c01f912300e204f44ae8118807f1c54058400386c6104c12a82ed00120ec44c881251f262efc2318985115a11ec187866b0cda032c0014019800a01a400883af04fe0c5c03f8049082e00641bd803f00a209542f7856b00d21cf420982eb03f607dc0578d0f1a1a19ac33683f30102184c1d9800302d2032c4c289091a121634252869e810309542f780690e7a104c3f3829f0236264c1db86ff1a120b944e5838880a30f747db84be807f0e0c0088005075e1cf412a861f00a20a0c09183e28033004400283af0092105c03f83830b1e01a439e827f0ce60c5c12a84a1007e17bc04083dd00320a0c1f1811b0aa613dc28086150c72342474b40818ad601a439e841304aa0bac0fd81f7015e343c686866b0cda0fcc041861306ce0ecc477808102d1020e12a85ef0ad601a439e84130fce0a7c08d8993076e1bfc24c831311ce0a6200cc005002201a41d7873d00fa182c48585a50b46438c09b849504c2240407e811502c6006203ec2550bde01a43f3829f13220eac463811d22e900fe1c18011000a0ebc39e82550c3e014414183e30cd213dc01f893d1322485406e4051810601440d4860880a3020c1e08dd4809301fc0028011075e09fc18b825500fa0c5404f828307c612fc33480cf0426163c034873d08260954042804907ba187c175803f015e026c4f688b7127a255c4c883b71fc21f9c27a904d0a5e01442998c1d113a17dc0ff84192121027e18a808b010612fc024c56b019e084c034873d08260954250808507ba0bac05780b30c26185404d8355073e0ecc43e884b02d2027c024898512fe21bc25c80e10215026e10083f11a19021635680c507f62fac23a802a8107187c27c407d842601fc2c7800500d200441d7873d04fe0c5c12a81070856026c05e83dd06f601f430f80d305060f8c33484f7007e22dc49e899110fe3fac121407d84aa02bc034873d082615ac2f780b30c2618540418993132222b445c8d0910ca2fcc72a8da702124074075807d1e71020e39e9037010a0e7c1d988a102d226144c389091a12256c0528083019612ac2c640b384aa17bc2b580af00d21cf420987e7053e046c4c98991076e1bfc4568865062601f479c810480ff00140348011075e1cf418b825508420b9c004812113220f743f387e908560d7c30583e5062a04ec067807f07b217b42f7828309d614f2045c717045102064c28d09056101fe176814080a70fbc80040278bde15ac3e0871312de25b44838bf317aa2d5c4078169206e14c41d94005800a009c053404780fe168a013c011000a08d41208273008e0af40ee87c112da2d5c0298383004e20540218187035a097c09f822e804f014c1c18011000a08d41208047057a1f044b68b5717aa25d45c3809d03ba09cc1548233185a1fa43058181010208bc3078bbf0b9a0374013825e81033edc12f81fb1b7a28d2029c011000a08d41208047057a1f044ba8b8703ba09cc0e9827505da0a2412f92b5242a0fa41348783059e08ba023c005008e014c0218187000e0b2a029c09d008e00440028235048209cc1548233010208bc029801b04be1f045ec8c2d05d625d40c083f10c2e183c5c3839f01a6)) (q (ReplayFast.packedGroup 6 0x104046401b8006027c01f80090b5e0a4c829837d00362f0a020c04112fa0d4c0a9407d80fa002204fc0110006027c01f8009011200f4056c5b9053a2bd204fc0030f7600fc04f80a18b7a0a8a04fc003007a414c9014089851a0d2c151408384be0d2c11f404183ba0d4c11f403f807e020c31d8009056a35b4953803b800600ec3598040810700fc004833f0106180c257934a8107020c1828003010604349014083800600fc0dd8e84807f00fc053803f05a2000c1be828a807f000c0048083011200fc04f80832406028404180891d1200e42f68011034e209c5f3860b00120cfc2b580af0fa20ddc9af898512fe131c5ea88a50fd60f940af84470d1e21940568e3e815f17b4413833f034e1ba40de80a50a1a02b4223840501f502b61d58d5d09f9029600191391ace0acc63c80d90dca2e6418e40a1800602240418009014200fe01f8e168143002419f809d013f020c182409d8006028441381a71a96026c32d85fb022e44e416f80ba8137188411d408f800644e47ce9289246a0afc36d408981060c140018083007a480a041c003104e002419f80830112385c5e18015034e283408f80f502220b64226844b075644e41f2818d1c9102260418009067e414c044801100f312fc010c00320a6013417491bd19e60084016851722720acc0f58eb88043000c17491bd20a6013467988272282324403c8c791e52359c2398020811b2a441a98a768113414c01384be8107000c004833f0f76020c044808501173c9c8bb802f8bde0b844138565002e0ba45f1802f0e6e046c2a9860b07ca1a3c8a040858006069c26b840b010a065421191390ac631d472440898106002419f861f010a12fc001861f010a209c12682e922822f8c08090f3022d021600186c50815020e170882700120cfc040d053035e1abc03fc63f097d01f6531834b1555018e25f874d2405016601b9202808717d4021404597a635fa004c045014e0114145804505a2000c004804503a60a04024825f05e61f042b5896f0f7623343308206808b000c3dd804500120a0402c87c112de2fcc6da405980b212fc02c80090f8225bc5f992030f0604cc2f686ee80bb000c0d3836d102a101c31a89b480b30024140805700b201742f78b411ae101763e0896f17e60a043c185ef0ddd0166022864680af000c00a803d0069011e34587c0808b011c022815c80a720442b286b30076012c84584c508ba1df490f4049856e000a023c0110012019402281d905020a6c6964045801200dc09c4043876a1f5a004c0030f76002200cc003034e0db408f40118f76000a004c00905160024744801115b6004400486610f8225bc4ba896d12622fcc5c38bd518ba062c9af8ad7024a34dc21e401180220024145401180060024008801915f216dc536803f802a480a00cc0091d12006400887c112de24c462e817f008d006600880090cc21f044b7897512da24c45f98b8717aa31740c58707008e00640928d370c4500660228ab0802300249ba80091d121f044b7893118ba018c004814d1a2e000c3e0896f17e607d40bf801903b20d5c021882705b2017c69b896d17aa19844ba8b870e0e25bc0fa893117e6062c1ef843d0fd605d40e54009809200fc5728011009200fc560858f0f8225bc4b6893117aa2d5c62e8009008a2ab2024c0110b1e074c119820704be198417987c112de25b4466856b008900fe008858f007e2c6456489c9156a1f044b7896d17aa2d5c004804587d60bcc5ea8b57008a286201fc01100a627745698abf0cc200fc17987c103b21be44b78b27119a15ac02440459f92303c0224053802219840a687c112de25d44b68b8717aa2d5c383805300ae08341f5828c80af1f044b7893118ba07d40bf801903b201260248051097d014e008804680a3000c30f8827034e0db402f86588093000c30f81d9104e159417480670cba00bc220805e808f000c2cd85bd002a298a022cfeb09e90046008815d0006081c3e0896d17aa08cc02282a923621fa40f983e51975011600183570182029a008c01115b600445728011029a1f044b7893103ea3174022817f04c600640ec864702fe1f044b781f500321ba4953890b0436093436c8497092a4bdc07e404595820046001858f00222c6456489c90f8225d44b68b8717aa3e140228b13219a02245ec87e707ca0fbc23b8cba808b000c1ab80c118b5004600183570f8225bc4988c5d00222b4c01f86f9164e03044184043800602844138357035e00ba01fc6610f8225bc498894f003100be37481d90db21e8a008c7c112de24c462e814d03ea018c0bf82630032004432340278006242c8de821a8023000c0ec8357104e004402f8066803716e414e40198f8225bc498866117e6062c4b687d321020ed423482e50afe0322008c003104e0d5c37481d900be0b72004c05302fe349455a8fbd05e60fac81e80b51caa0232002c2ff0007000c002825c800f41a405640058006001c26e809d0ce6001407c82810022057456f89b9155a1f04175817112de023c4838bf31ec60c4c473829b020a16e40658296800f001c001825c800f000c31d8005000603e40ae81990f8225bc0048ac1010e104431485bd22ba051c0568a64800b000c12e800315ca006c0038019000a16bc00184dd00222ab474d8121004e05ba00dc00315ca000c0cc801b0006) (ReplayFast.packedGroup 6 0x25244c984d902ce4304367892f048e092c12486170bc222044708091191e1a0a00fc0010012003c034801d001a01541f18061002a01dc1ee82d30cc2021430f801f06f6124402790c701aa3b146058489090e15bc4978baf173e33546d386cf03e60f4401888f7022e134469a8988803f187c4138017228217ec047401d8002005400e8363060a000401e80f0803b209c0308003010a187c67585e6802b028c04e83050002028c04e8315004e06fa007c0010825002612a800180220002002c01f01060092000c001000a029a003c06b00390006003801500120004043828103b200140074015802a00041408007000a128c301803b000a191c37c8034802b00041408007000a002403281d9010e003e70b803a8003001c0048383001e076471f8015000200bc0238d2d0f82056c4b7893117e631740c58177017500be0028040802b00fc00781d9000e00141828015203e00ba01fc00f03b2001c00284bf060a01cc2f68d2d0c06009c70b400f800a02840028305001e005201ac00518b500be00287c1067e01e470b400f801200ac00782e90c7d003e00284be800f00140048007050200bc00781d9010e0ad401d400f800e00bc140800500ca17bc1828005001e191c2de82b5168229b2017c009000a01f403080c9080202fc06880bd011a01d42518d830861001e0038015800a3a12007c00900ba41e407f800500fd001e002830500c2001400384bf0b7a29dc01782a2800f001c00a80050142002471f81d9000a003c94f80350fa2261460a8d090cfa11940bd84be806b0024030807d000a17b441380b30c3e006c2dd8cdb034a179c00980bf09b6031a00ace3f03b200241c187c11a5a25bc2fc85f712622fcc4a38c5d0fa602ec0c5826f16322c4471e91f0801f018403e83fb247e41e452780b904cd001e004800700c2001400a800f0bde34b40458088801f00240158005001e01bc0448a5680570ff413080d0802b001437485bd002a25f453b401597c612fa003c06100fa03fc05a80c507f602bc015917520f206c40a4851700dd00065898b1900022c42002c01502ba014c008805901b2001c00285ef00bd001600a92a701b2005401a8059000e17bc3e889850ad616e460a803f130e256c6848d2d15be015c314858f009608740d5800515b61984840836f212211a417b832100161a744778450800b018c0d5856b006a00543e88985182a00fc4bf88a5130e256c6848adf00921f8c0048383156a19840f7908106de42442348005016e3dc404a84c7040a05d404f8add0e7248046cb933a813f43e45d34057806a005404f4007806a016406c8015001217bc06e84a1016235b469d83ab00ae451c3148ddb000d02c601a80dd04f61ba400480b10c52036a06ec03519fe1be492240db8092012c10e8a5b0ebe43e47d28183271102c601a9147006a00541c54059801201640588e4d01fe0a1461940d9802a00d4140809e80bf00546b68d2c8007017c00140d78a32000a06ac1e10005034e0e7800281a33f7c00140cfa07e000a066c2650005001600280d68197043400140c997de000a01ec03d0005031e33b8002818700142c440bd9eb2000a05dc005077500c601880028173236c00140b59f82000a059d289000502c65f88002815f089400140ad9886000a051c3570005026606c8002812300140ea408d863a000a041c3c7000501f61df800280eb078c001406383b6000a030c36b000501761ac800280b30d6c001404986e2000a022c36d000500ee2f78d2c806b00d40bc8008803f045c00f4035802200d400a815c806b00ec01a8015008a012457284a100af00546b687c10bde25bc4b68c1b1a5a24c45ea8c5d15b600546b68d3b118e241c381800504fa00241c18aad077615ac1078d250b2a055c0a886150b1a175c05183b2809300240248053802a18ea024c00306b62fc472680f701fe451200fc01f0005011601a8045002a35b400487c112de24c45f980490faa1bbc1d5802580ea257401283a68093000c2f68049003f01d400f404995b6076471f8060808b0054131863a806b00d401dc015254d00d600a803b0c75007e00f811909c61c8200dc61f0a79005600187bb0012006c01a801500060db41df828117de10047ef8b9902c20c7422180d90336035201fc04513a100560018009006a006c0e78015015900d60018009077e00d42008815044d00d6001803d015a006e00d8035141a000c00483bf2406069c4138019222e03d408840358006002400d81cf0029006e001800906da0efc205400f80060efc0d94009801e3a1400187bb001e006c00480351ada4d2c02492a6806b003c9538009001e00d40ae801b050200fc56f8adb0df240744bf856b0132198467882f3155900fe029801a806b000c0dd863b001f000c3dd801b001e002401a8e17007e1a24031403f8006006c0078009006a385c203804d067e205434486bf0c6a08b422291390abe0c148de84c2806b003c00d8009006a015c2dc808c801f000c3dd801b0502002401f805d010617bc2b5807d253e016404886f90fa20c142de89850f0638fc00740598036085c02c405d800600f402e806300350176081801a807f00fc18280030036002419f8407149e22d431e8c42807f017400dc0030f76006c01f809f85422b92046ca8106922aba00dc011013e00fc004801b0083))) (q (q (ReplayFast.packedGroup 5 0x141b185710d120f741158131042e0c5420b80e503f60d1c0bc800107ba0b9c03b8f452081001601b80038022000412e800100d2000c41380050016003c1b1860f000e0f8c00681450002105c03e8045034e034c22383dd07ca22f44f2400780020d8c2d6837b060a00ac2b2807d104e01146388f1d015600b42a3853f000e2dbc03680cc801f000400182d3000a002c20b8069001e0dec00983e300aa02a425f892f008a03045d789e507b9004e25f807d026a00ac413804523661574055400f80020024007856b05a6105c03e83830cc21594174816d009a00541f18055001a005c1ee89e51a1e24f417a8931128e3c4460586d108ca11a425e8033092e225c0f28012802f028c010401585d2159403e8827005604d403380130cba00b424b81a500e2145c679400b800201f4413802301ae0c5433a84bf21c616c41b1400580020024007800305a6198403482e70bde15ac002841700160d8c30785ad06f6005c182801500ee136404b847b125e1d443a9891f1e22253c2df8b76802b15944138c71002a3c7200bc001001e0024169856b0bde198403483e300aa024c006845b05f60be4497897f1e22302c0218028802b016c0518827002a2cbc3478bfd013231e4046853f0bb9005605180a50a1a1b7a005c001000a105c001856b05ce0b4c330806900160f7403b83eb03f6233467c88b7067e0d1c85e831501be01ec50680188017028c0109053097d0016000800300d200141b1860f0b5a002c1bd80cb060900160008061104e01a400280850016182c25f801717c6450428d808e80170004004800f0ad60b4c330807710ca247c2f782e7012e2ddc39b87510ea6049c096801707660dec0e88b7e800b0b8403088270101000e0008009001e0b4c3308069000600141f18055001a00541ee801b082e279449e8b871262251c4d989952042302c36786d1039211a4122800b01a223ec1f2885f0fdd006e0008005001a01541f1807d104e0b4c03082e10166008c06b8cdb034a19d404d801b06c6427c1bd86b317c6251410f853d0bf6031a00dc00100120b4c33090e30922013c605892f175e2e7c66a86cf03e6131c018811700350056002807d104e028c24f40038002209c169866100d20b9c00a83dd00ee0fac00e841703f6007c1b18569119a343c67c893d001a0cfc1a3869d00060c54245803906f5007e00081fb05a60fac00f83e300aa00344f28b8b127a0cfc1a38931062a02a403d837a803f000416983eb0cc2014418a877911762e1c5da8737097e209c2b280672076045a00ec00100d20b9c00a83dd07d601dc1698661042600741f18055001a007c1b1847b0ad2) (ReplayFast.packedGroup 3 0x91c02186530996030a007c005000600240008007050200341b1857100160f8c39c86690506021c06782e703e6127449e8bf3128e258402182fb05f204ba006c00300120014000800d082e0b4c00583e30e7219a414180070502003c1ee8bb5127a061c4988bf3128e0b9c810804323b207242bb812e801f3fdc003400d8006001c006874d097d003600280030002002410982d300160f8c39c86690506001c140800d07ba061c173807717be15ac49e84d902ce338c7628da712fe091c23780430185003605686af0321002e251800780060004008827e800b000c00083ae8007000412e8001000601941f186690502)) (q (ReplayFast.packedGroup 2 0x24000800300160f8c1418007050200341b18571001e00140098416800b001400083dd0e7219a47ec8bb500ee24f420080d1128e1662009c007102a084c030801300fa336c5f24013800600040048005001e001c140800d06c615c4169800b07c61ce4334828305ce01dc26c886502ce338c4bf89490496) (ReplayFast.packedGroup 0 0x825d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462393 : (runProg 6 (evenMask 217) (s2462393,get4 s2462393 0) p2462393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h42 h44 h51 h52 h58 h59 h61 h64 h112 h115 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462393 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3262 u123 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u51 Z916 51),Z3956,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1564,Z2363⟩,⟨⟨(R u7 Z296 7),Z3489,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z4036,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1744 u106 106),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z521,Z3690,Z521,Z521⟩,⟨Z1274,Z4130,Z1274,Z1274⟩,(R u6 Z1923 6),Z2768⟩,⟨⟨(R u7 Z706 7),Z3874,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1427,(R u42 Z2124 42),Z2889⟩⟩,⟨⟨⟨Z35,(R u112 Z3307 112),Z35,Z35⟩,⟨(R Z976 u52 52),Z3978,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1585,(R u112 Z2410 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3550,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),Z4058,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1799,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z579 u108 108),Z3739,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1324,Z4161,Z1324,Z1324⟩,(R u7 Z1962 7),Z2792⟩,⟨⟨Z777,Z3901,Z777,Z777⟩,(R (R Z1476 u89 89) u125 125),Z2214,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3337,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z3996,Z1002,Z1002⟩,Z1630,(R u112 Z2463 112)⟩,⟨⟨(R u65 Z405 65),Z3583,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,(R Z4077 u32 32),Z1158,Z1158⟩,(R Z1849 u108 108),Z2700⟩,⟨⟨Z619,Z3789,Z619,Z619⟩,Z1377,(R u71 Z2000 71),(R u51 Z2813 51)⟩,⟨⟨(R u65 Z830 65),Z3919,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,(R (R u44 Z2248 44) u48 48),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z4017,Z1045,Z1045⟩,(R u65 Z1679 65),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z477,Z3620,Z477,Z477⟩,⟨Z1207,(R Z4099 u32 32),Z1207,Z1207⟩,Z1884,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3835,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1407,Z2049,Z2847⟩,⟨⟨Z878,Z3939,Z878,Z878⟩,Z1532,Z2317,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3294,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z3962,Z929,Z929⟩,Z1569,(R Z2380 u106 106)⟩,⟨⟨(R u71 Z302 71),Z3505,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),Z4043,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u51 Z1752 51),Z2579⟩,⟨⟨(R u44 Z531 44),Z3710,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1281,Z4136,Z1281,Z1281⟩,(R u70 Z1935 70),Z2777⟩,⟨⟨(R u71 Z721 71),Z3878,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,(R u44 (R u42 Z2132 42) 44),Z2895⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3312,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z984,Z3982,Z984,Z984⟩,Z1617,(R u112 Z2414 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z4062,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1806,Z2687⟩,⟨⟨Z592,Z3756,Z592,Z592⟩,⟨(R Z1345 u59 59),Z4165,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1971 7),Z2797⟩,⟨⟨Z786,Z3905,Z786,Z786⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2221 u108 108) u123 123),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z164,Z3352,Z164,Z164⟩,⟨Z1019,Z4002,Z1019,Z1019⟩,Z1637,(R u112 Z2470 112)⟩,⟨⟨(R u42 Z428 42),Z3593,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R Z1184 u32 32),Z4083,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1857,Z2707⟩,⟨⟨(R Z628 u69 69),Z3805,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1384,Z2005,(R u51 Z2818 51)⟩,⟨⟨Z849,Z3925,Z849,Z849⟩,Z1513,Z2281,Z3096⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3424,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1057,Z4022,Z1057,Z1057⟩,(R u42 Z1701 42),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z493,Z3642,Z493,Z493⟩,⟨Z1214,Z4104,Z1214,Z1214⟩,Z1892,Z2753⟩,⟨⟨(R u70 Z673 70),Z3841,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,(R u57 (R u42 Z2067 42) 57),(R Z2857 u115 115)⟩,⟨⟨Z892,Z3944,Z892,Z892⟩,Z1546,(R (R Z2327 u105 105) u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3298 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z950 u115 115),Z3970,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1573,Z2395⟩,⟨⟨(R u71 Z310 71),Z3515,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),Z4047,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1768,(R u122 Z2584 122)⟩,⟨⟨Z561,Z3719,Z561,Z561⟩,⟨(R Z1293 u58 58),Z4148,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),Z2783⟩,⟨⟨(R u71 Z729 71),Z3882,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1442,(R u44 Z2174 44),Z2899⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3320,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z992,Z3986,Z992,Z992⟩,Z1621,Z2419⟩,⟨⟨(R u1 Z373 1),Z3569,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),Z4067,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1831,Z2691⟩,⟨⟨(R Z601 u5 5),Z3776,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1356,(R u7 Z1977 7),Z2803⟩,⟨⟨(R u1 Z800 1),Z3909,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,(R u44 (R u42 Z2227 42) 44),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨Z190,Z3375,Z190,Z190⟩,⟨(R Z1029 u5 5),Z4009,(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R u1 Z1644 1),(R u112 Z2477 112)⟩,⟨⟨(R u42 Z440 42),Z3602,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1191,Z4088,Z1191,Z1191⟩,(R Z1874 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3817,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,(R Z2033 u48 48),(R u51 Z2823 51)⟩,⟨⟨Z860,Z3931,Z860,Z860⟩,Z1519,(R Z2297 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3441,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1067 6),Z4028,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1716,(R u57 Z2506 57)⟩,⟨⟨Z504,Z3654,Z504,Z504⟩,⟨(R u57 Z1226 57),Z4110,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1902 u69 69),Z2759⟩,⟨⟨(R u70 Z679 70),Z3860,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R u57 Z2076 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z897,Z3948,Z897,Z897⟩,Z1552,(R u42 Z2336 42),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3303,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z3974,Z956,Z956⟩,Z1579,Z2401⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3524,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4051,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1783,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R Z575 u108 108),Z3729,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u122 Z1310 122),Z4152,(R u122 Z1310 122),(R u122 Z1310 122)⟩,(R u70 Z1950 70),Z2787⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3897,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R Z1454 u61 61),Z2181,Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,(R Z3990 u32 32),Z998,Z998⟩,Z1626,Z2424⟩,⟨⟨(R u1 Z386 1),Z3575,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1152 71),Z4073,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1841,(R Z2695 u115 115)⟩,⟨⟨Z612,Z3783,Z612,Z612⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1993 71),(R u51 Z2807 51)⟩,⟨⟨(R u1 Z808 1),(R Z3913 u32 32),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,(R u44 (R u42 Z2237 42) 44),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z4013,Z1037,Z1037⟩,(R u1 Z1658 1),(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z459,Z3609,Z459,Z459⟩,⟨Z1198,(R Z4093 u32 32),Z1198,Z1198⟩,Z1879,Z2730⟩,⟨⟨(R u6 Z651 6),Z3828,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1403,(R u112 Z2042 112),Z2836⟩,⟨⟨Z872,Z3935,Z872,Z872⟩,Z1528,(R Z2302 u61 61),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3456,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1074 6),Z4032,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2551⟩,⟨⟨Z512,Z3668,Z512,Z512⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1915 6),Z2764⟩,⟨⟨(R u7 Z700 7),Z3864,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,(R u44 (R u42 Z2118 42) 44),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u51 Z905 51),Z3952,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1558 u32 32),(R u42 Z2348 42),(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3263 u123 123) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z919,Z3959,Z919,Z919⟩,Z1565,Z2365⟩,⟨⟨(R u7 Z297 7),Z3491,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z4038,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1745 u106 106),(R Z2566 u58 58)⟩,⟨⟨Z522,Z3696,Z522,Z522⟩,⟨Z1275,Z4131,Z1275,Z1275⟩,(R u6 Z1924 6),Z2770⟩,⟨⟨(R u71 Z714 71),Z3875,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,(R u42 Z2126 42),Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3308,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z977 u52 52),Z3979,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1586,(R u112 Z2411 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3551,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),Z4059,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1800,Z2684⟩,⟨⟨Z580,Z3750,Z580,Z580⟩,⟨Z1327,Z4162,Z1327,Z1327⟩,(R u7 Z1965 7),Z2793⟩,⟨⟨(R u112 Z778 112),Z3902,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2217 u105 105) u108 108) u123 123),Z2909⟩⟩,⟨⟨⟨Z161,Z3339,Z161,Z161⟩,⟨Z1003,Z3997,Z1003,Z1003⟩,Z1634,(R u112 Z2464 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3585,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1163,Z4078,Z1163,Z1163⟩,(R Z1850 u108 108),Z2703⟩,⟨⟨Z622,Z3792,Z622,Z622⟩,Z1378,(R u71 Z2002 71),Z2814⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3920,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1510,Z2276,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1048,Z4018,Z1048,Z1048⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2493 57)⟩,⟨⟨Z480,Z3623,Z480,Z480⟩,⟨Z1210,(R Z4100 u32 32),Z1210,Z1210⟩,Z1886,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3837,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1408,(R u112 Z2051 112),(R Z2853 u115 115)⟩,⟨⟨Z882,Z3940,Z882,Z882⟩,Z1533,(R (R Z2323 u105 105) u125 125),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3295,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z3965,Z935,Z935⟩,Z1570,Z2382⟩,⟨⟨(R u71 Z303 71),Z3508,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z4044,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u51 Z1754 51),(R u122 Z2581 122)⟩,⟨⟨Z548,Z3712,Z548,Z548⟩,⟨Z1283,Z4137,Z1283,Z1283⟩,(R u70 Z1938 70),Z2780⟩,⟨⟨(R u71 Z723 71),Z3879,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,(R u42 Z2135 42),Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3317,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z985,Z3983,Z985,Z985⟩,Z1618,(R u112 Z2415 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1132,Z4063,Z1132,Z1132⟩,(R u44 Z1810 44),Z2688⟩,⟨⟨Z593,Z3757,Z593,Z593⟩,⟨(R Z1346 u59 59),Z4166,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1973 7),Z2800⟩,⟨⟨Z792,Z3906,Z792,Z792⟩,Z1481,(R (R Z2222 u105 105) u123 123),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z187,Z3353,Z187,Z187⟩,⟨Z1022,Z4005,Z1022,Z1022⟩,Z1638,(R u112 Z2471 112)⟩,⟨⟨(R u42 Z431 42),Z3595,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R Z1187 u32 32),Z4085,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1860,Z2710⟩,⟨⟨Z633,Z3806,Z633,Z633⟩,Z1385,Z2011,(R u51 Z2819 51)⟩,⟨⟨Z854,Z3926,Z854,Z854⟩,Z1516,Z2283,(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3425,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z4023,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z496,Z3644,Z496,Z496⟩,⟨(R u57 Z1220 57),Z4106,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1895,Z2754⟩,⟨⟨(R u70 Z674 70),Z3854,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,(R u57 (R u42 Z2070 42) 57),(R Z2858 u115 115)⟩,⟨⟨Z894,Z3945,Z894,Z894⟩,Z1547,(R (R Z2328 u105 105) u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3299,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z3971,Z951,Z951⟩,Z1575,Z2396⟩,⟨⟨(R u71 Z311 71),Z3517,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4048,Z1105,Z1105⟩,Z1773,(R u122 Z2585 122)⟩,⟨⟨Z567,Z3721,Z567,Z567⟩,⟨(R Z1294 u58 58),Z4149,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1946 70),Z2784⟩,⟨⟨(R u71 Z730 71),Z3883,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1450 u61 61),(R u44 Z2175 44),Z2900⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z994,Z3987,Z994,Z994⟩,Z1622,Z2420⟩,⟨⟨(R u1 Z379 1),Z3570,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z4068,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1832,Z2692⟩,⟨⟨(R Z602 u5 5),Z3778,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,(R u7 Z1978 7),Z2804⟩,⟨⟨(R u1 Z802 1),Z3910,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R u44 Z2231 44),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3376,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1032,Z4010,Z1032,Z1032⟩,(R u1 Z1647 1),(R u112 Z2481 112)⟩,⟨⟨Z448,Z3603,Z448,Z448⟩,⟨Z1193,Z4089,Z1193,Z1193⟩,(R Z1875 u5 5),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3823,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,Z2038,(R u51 Z2824 51)⟩,⟨⟨Z863,Z3932,Z863,Z863⟩,Z1520,(R Z2299 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3443,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z4029,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1720,Z2541⟩,⟨⟨Z506,Z3661,Z506,Z506⟩,⟨(R u57 Z1229 57),Z4111,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1905,Z2760⟩,⟨⟨Z682,Z3861,Z682,Z682⟩,Z1417,(R u57 Z2080 57),(R Z2882 u52 52)⟩,⟨⟨Z898,Z3949,Z898,Z898⟩,Z1553,Z2337,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u112 Z3304 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,Z3975,Z962,Z962⟩,Z1581,(R Z2404 u48 48)⟩,⟨⟨Z315,Z3540,Z315,Z315⟩,⟨(R u7 Z1118 7),Z4053,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1795 u115 115),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R Z576 u108 108),Z3733,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u122 Z1315 122),Z4158,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u70 Z1951 70),Z2788⟩,⟨⟨Z771,Z3898,Z771,Z771⟩,Z1457,Z2185,Z2904⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3331,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z3991,Z999,Z999⟩,Z1627,Z2425⟩,⟨⟨Z391,Z3577,Z391,Z391⟩,⟨(R u71 Z1153 71),Z4074,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1846 u108 108),(R Z2696 u115 115)⟩,⟨⟨Z613,Z3784,Z613,Z613⟩,(R Z1373 u123 123),(R u71 Z1994 71),Z2808⟩,⟨⟨(R u1 Z811 1),(R Z3914 u32 32),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1502 u32 32),(R u44 (R u42 Z2238 42) 44),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1039,Z4014,Z1039,Z1039⟩,Z1661,(R u112 Z2485 112)⟩,⟨⟨(R Z469 u106 106),Z3610,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1200,(R Z4095 u32 32),Z1200,Z1200⟩,Z1880,Z2736⟩,⟨⟨(R u6 Z653 6),Z3829,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1404,Z2043,Z2840⟩,⟨⟨Z873,Z3936,Z873,Z873⟩,Z1529,Z2304,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3470,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1076 6),Z4033,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1741 u106 106),Z2560⟩,⟨⟨Z513,Z3670,Z513,Z513⟩,⟨(R u57 Z1235 57),Z4127,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1918 6),Z2765⟩,⟨⟨(R u7 Z701 7),Z3866,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R u44 (R u42 Z2119 42) 44),Z2886⟩,⟨⟨(R u51 Z907 51),(R Z3953 u32 32),(R u51 Z907 51),(R u51 Z907 51)⟩,Z1561,(R u112 Z2357 112),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z3960,Z925,Z925⟩,Z1566,(R u112 Z2369 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3495,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z4039,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z526,Z3707,Z526,Z526⟩,⟨Z1277,Z4133,Z1277,Z1277⟩,(R u6 Z1925 6),Z2771⟩,⟨⟨(R u71 Z717 71),Z3876,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1429,(R u44 (R u42 Z2128 42) 44),Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u112 Z3309 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z978,Z3980,Z978,Z978⟩,Z1615,(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3555,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u44 Z1801 44),Z2685⟩,⟨⟨Z586,Z3752,Z586,Z586⟩,⟨Z1333,Z4163,Z1333,Z1333⟩,(R u7 Z1967 7),Z2794⟩,⟨⟨(R u112 Z781 112),Z3903,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1478 u125 125),(R (R (R Z2219 u105 105) u108 108) u123 123),Z2910⟩⟩,⟨⟨⟨Z162,Z3341,Z162,Z162⟩,⟨Z1004,Z3998,Z1004,Z1004⟩,Z1635,(R u112 Z2465 112)⟩,⟨⟨Z421,Z3589,Z421,Z421⟩,⟨Z1170,Z4080,Z1170,Z1170⟩,(R Z1851 u108 108),Z2704⟩,⟨⟨Z625,Z3801,Z625,Z625⟩,Z1379,(R u71 Z2003 71),Z2815⟩,⟨⟨Z845,Z3921,Z845,Z845⟩,Z1511,Z2278,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3408,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1051 u69 69),(R Z4019 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,(R u57 Z2496 57)⟩,⟨⟨Z484,Z3633,Z484,Z484⟩,⟨Z1212,(R Z4101 u32 32),Z1212,Z1212⟩,Z1889,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3839,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1409,(R u112 Z2054 112),(R Z2854 u115 115)⟩,⟨⟨Z884,Z3942,Z884,Z884⟩,Z1534,(R Z2324 u105 105),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 Z3296 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z947 u115 115),Z3966,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1571,Z2393⟩,⟨⟨(R u71 Z308 71),Z3509,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4045,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u51 Z1760 51),(R u122 Z2582 122)⟩,⟨⟨Z554,Z3713,Z554,Z554⟩,⟨(R Z1291 u58 58),Z4138,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1940 70),Z2781⟩,⟨⟨(R u71 Z726 71),Z3880,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R (R u42 Z2142 42) u58 58),Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3318,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,Z3984,Z986,Z986⟩,Z1619,(R u112 Z2416 112)⟩,⟨⟨Z368,Z3566,Z368,Z368⟩,⟨(R u71 Z1139 71),(R Z4064 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1822 u52 52),Z2689⟩,⟨⟨Z596,Z3763,Z596,Z596⟩,⟨(R Z1347 u59 59),Z4167,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1974 7),Z2801⟩,⟨⟨(R u1 Z795 1),Z3907,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R u44 (R u42 Z2225 42) 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z188,Z3372,Z188,Z188⟩,⟨(R Z1025 u5 5),Z4007,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,(R u112 Z2475 112)⟩,⟨⟨Z433,Z3596,Z433,Z433⟩,⟨(R Z1189 u32 32),Z4086,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1866,Z2713⟩,⟨⟨(R u6 Z635 6),Z3810,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1389,Z2017,Z2820⟩,⟨⟨Z856,Z3929,Z856,Z856⟩,Z1517,Z2285,Z3158⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3432,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4025,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u42 Z1707 42),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z501,Z3645,Z501,Z501⟩,⟨(R u57 Z1223 57),Z4108,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1900 u69 69),Z2755⟩,⟨⟨(R u70 Z676 70),Z3858,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R u57 (R u42 Z2072 42) 57),Z2859⟩,⟨⟨Z895,Z3946,Z895,Z895⟩,Z1549,Z2329,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3300 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z3972,Z952,Z952⟩,Z1576,Z2398⟩,⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4049,Z1110,Z1110⟩,Z1774,Z2586⟩,⟨⟨Z570,Z3722,Z570,Z570⟩,⟨(R Z1295 u58 58),Z4150,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2785⟩,⟨⟨(R u71 Z732 71),Z3884,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1451 u61 61),(R u44 Z2177 44),Z2901⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3323,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z995,Z3988,Z995,Z995⟩,Z1624,Z2421⟩,⟨⟨(R u1 Z383 1),Z3572,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1148 71),Z4070,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1835,Z2693⟩,⟨⟨Z609,Z3780,Z609,Z609⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1988 71),Z2805⟩,⟨⟨(R u1 Z804 1),Z3911,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R u44 Z2232 44),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3378,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1034,Z4011,Z1034,Z1034⟩,(R u1 Z1653 1),(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z450,Z3606,Z450,Z450⟩,⟨Z1194,(R Z4090 u32 32),Z1194,Z1194⟩,(R Z1876 u5 5),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3826,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1400 u32 32),(R u112 Z2039 112),Z2834⟩,⟨⟨Z866,Z3933,Z866,Z866⟩,Z1522,(R Z2300 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3445,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1071 6),Z4030,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,Z2547⟩,⟨⟨Z507,Z3663,Z507,Z507⟩,⟨(R u57 Z1231 57),Z4112,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1912 6),Z2761⟩,⟨⟨Z686,Z3862,Z686,Z686⟩,Z1418,(R u57 Z2081 57),(R Z2883 u64 64)⟩,⟨⟨(R u51 Z902 51),Z3950,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1555 u32 32),Z2339,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3305,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z973 u52 52),Z3976,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1582,(R Z2407 u48 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3545,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z4054,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1797 u115 115),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z577 u108 108),Z3735,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1316 u89 89),Z4159,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1952,Z2790⟩,⟨⟨(R u112 Z772 112),Z3899,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1462,Z2188,Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3333,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z3992,Z1000,Z1000⟩,Z1628,Z2427⟩,⟨⟨(R u65 Z396 65),Z3578,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4075,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1847 u108 108),(R Z2697 u115 115)⟩,⟨⟨Z616,Z3786,Z616,Z616⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1997 71),(R u51 Z2811 51)⟩,⟨⟨(R u65 Z821 65),Z3915,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1505 u32 32),(R u44 (R u42 Z2239 42) 44),(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3385,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,Z4015,Z1041,Z1041⟩,(R u65 Z1670 65),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R Z472 u106 106),Z3611,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1202,(R Z4097 u32 32),Z1202,Z1202⟩,Z1881,Z2742⟩,⟨⟨Z656,Z3830,Z656,Z656⟩,Z1405,(R u112 Z2045 112),Z2841⟩,⟨⟨Z875,Z3937,Z875,Z875⟩,Z1530,Z2306,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3472,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1077 6),Z4034,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z516,Z3677,Z516,Z516⟩,⟨Z1237,Z4128,Z1237,Z1237⟩,(R u6 Z1920 6),Z2766⟩,⟨⟨(R u7 Z703 7),Z3868,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1422,(R u44 (R u42 Z2121 42) 44),Z2887⟩,⟨⟨(R u51 Z911 51),(R Z3954 u32 32),(R u51 Z911 51),(R u51 Z911 51)⟩,Z1562,(R u112 Z2358 112),(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u112 Z3293 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z3961,Z926,Z926⟩,Z1567,(R u112 Z2371 112)⟩,⟨⟨(R u71 Z301 71),Z3501,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z4041,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u51 Z1749 51),(R u122 Z2578 122)⟩,⟨⟨Z527,Z3708,Z527,Z527⟩,⟨Z1280,Z4135,Z1280,Z1280⟩,Z1926,Z2776⟩,⟨⟨(R u71 Z720 71),Z3877,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R u44 (R u42 Z2130 42) 44),Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u112 Z3310 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z981,Z3981,Z981,Z981⟩,Z1616,(R u112 Z2413 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3559,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4061,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u44 Z1804 44),Z2686⟩,⟨⟨Z590,Z3754,Z590,Z590⟩,⟨(R Z1344 u59 59),Z4164,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1968 7),Z2796⟩,⟨⟨(R u112 Z784 112),Z3904,(R u112 Z784 112),(R u112 Z784 112)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2220 u105 105) u108 108) u123 123),Z2911⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨Z1013,Z4001,Z1013,Z1013⟩,Z1636,(R u112 Z2469 112)⟩,⟨⟨Z424,Z3591,Z424,Z424⟩,⟨Z1176,Z4081,Z1176,Z1176⟩,Z1852,Z2706⟩,⟨⟨(R Z627 u69 69),Z3803,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,(R u71 Z2004 71),(R u51 Z2817 51)⟩,⟨⟨Z847,Z3922,Z847,Z847⟩,Z1512,Z2280,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3410,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1053 u69 69),Z4020,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,(R u57 Z2497 57)⟩,⟨⟨Z490,Z3635,Z490,Z490⟩,⟨Z1213,Z4103,Z1213,Z1213⟩,Z1890,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3840,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,Z2060,(R Z2855 u115 115)⟩,⟨⟨Z886,Z3943,Z886,Z886⟩,Z1545,(R (R Z2325 u105 105) u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3297,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z949 u115 115),Z3969,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1572,Z2394⟩,⟨⟨(R u71 Z309 71),Z3512,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z4046,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u51 Z1763 51),Z2583⟩,⟨⟨Z559,Z3716,Z559,Z559⟩,⟨(R Z1292 u58 58),Z4139,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1941 70),Z2782⟩,⟨⟨(R u71 Z727 71),Z3881,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,Z2170,Z2898⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3319,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z990,Z3985,Z990,Z990⟩,Z1620,(R u112 Z2418 112)⟩,⟨⟨(R u1 Z370 1),Z3568,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),Z4065,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,Z2690⟩,⟨⟨Z599,Z3775,Z599,Z599⟩,(R Z1348 u59 59),(R u7 Z1976 7),Z2802⟩,⟨⟨(R u1 Z798 1),Z3908,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R u44 (R u42 Z2226 42) 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z189,Z3373,Z189,Z189⟩,⟨(R Z1027 u5 5),Z4008,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,(R u112 Z2476 112)⟩,⟨⟨(R u42 Z437 42),Z3598,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1190,Z4087,Z1190,Z1190⟩,Z1869,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3816,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1390,Z2023,Z2821⟩,⟨⟨Z858,Z3930,Z858,Z858⟩,Z1518,Z2287,Z3178⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3434,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),Z4027,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1710 42),(R u57 Z2505 57)⟩,⟨⟨Z503,Z3651,Z503,Z503⟩,⟨(R u57 Z1225 57),Z4109,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1901 u69 69),Z2758⟩,⟨⟨(R u70 Z677 70),Z3859,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,(R u57 (R u42 Z2074 42) 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z896,Z3947,Z896,Z896⟩,Z1550,(R u42 Z2335 42),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u112 Z3302 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,Z3973,Z953,Z953⟩,Z1578,Z2399⟩,⟨⟨(R u71 Z313 71),Z3521,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),(R Z4050 u32 32),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1777,(R Z2590 u113 113)⟩,⟨⟨Z574,Z3725,Z574,Z574⟩,⟨(R u122 Z1308 122),Z4151,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u70 Z1949 70),Z2786⟩,⟨⟨Z735,Z3886,Z735,Z735⟩,(R Z1453 u61 61),(R u44 Z2179 44),Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3327,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z996,(R Z3989 u32 32),Z996,Z996⟩,Z1625,Z2422⟩,⟨⟨(R u1 Z385 1),Z3574,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1150 71),Z4072,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1837,(R Z2694 u115 115)⟩,⟨⟨Z610,Z3782,Z610,Z610⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1991 71),Z2806⟩,⟨⟨(R u1 Z806 1),Z3912,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,(R u44 Z2233 44),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3380,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1035,Z4012,Z1035,Z1035⟩,(R u1 Z1655 1),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z453,Z3608,Z453,Z453⟩,⟨Z1196,(R Z4092 u32 32),Z1196,Z1196⟩,(R Z1878 u5 5),Z2729⟩,⟨⟨(R u6 Z650 6),Z3827,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1402,Z2040,Z2835⟩,⟨⟨Z868,Z3934,Z868,Z868⟩,Z1523,(R Z2301 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3446,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z4031,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2548⟩,⟨⟨Z510,Z3665,Z510,Z510⟩,⟨(R u57 Z1232 57),Z4123,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1914 6),Z2762⟩,⟨⟨(R u7 Z697 7),Z3863,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1419,(R u57 Z2083 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z903,Z3951,Z903,Z903⟩,(R Z1557 u32 32),(R u42 Z2346 42),Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u112 Z3306 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z975 u52 52),Z3977,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1583,(R u112 Z2409 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3546,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),Z4056,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1798 u115 115),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R Z578 u108 108),Z3737,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1322,Z4160,Z1322,Z1322⟩,Z1958,Z2791⟩,⟨⟨(R u112 Z775 112),Z3900,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1468,(R Z2196 u59 59),Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3335,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z3995,Z1001,Z1001⟩,Z1629,Z2434⟩,⟨⟨(R u65 Z399 65),Z3579,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4076,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1848,(R Z2698 u115 115)⟩,⟨⟨Z618,Z3787,Z618,Z618⟩,Z1375,(R u71 Z1999 71),(R u51 Z2812 51)⟩,⟨⟨(R u65 Z824 65),Z3916,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,(R u44 Z2243 44),Z3052⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4016,Z1043,Z1043⟩,(R u65 Z1673 65),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z474,Z3613,Z474,Z474⟩,⟨Z1204,(R Z4098 u32 32),Z1204,Z1204⟩,Z1883,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3833,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1406,(R u112 Z2048 112),Z2846⟩,⟨⟨Z876,Z3938,Z876,Z876⟩,Z1531,Z2311,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3488,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),(R Z4035 u32 32),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1743 u106 106),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z519,Z3689,Z519,Z519⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,(R u6 Z1921 6),Z2767⟩,⟨⟨(R u7 Z704 7),Z3873,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1425,(R u42 Z2122 42),Z2888⟩,⟨⟨(R u51 Z913 51),Z3955,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1563,(R u112 Z2359 112),(R Z3261 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462393 ok2462393)
