import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249067231) (lf 155653) (lf 155653)) (node (lf 2751782947) (lf 16912449541) (lf 2751782947) (lf 2751782947)) (lf 106115691405495) (lf 53332555817045)) (node (node (lf 9961593105864873607174) (lf 3227925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 16107044881) (lf 12684992683) (lf 12684992683)) (lf 55531042021443) (lf 6510338129)) (node (node (lf 10805764245) (lf 3440961) (lf 10805764245) (lf 10805764245)) (node (lf 92484965266054652776169490) (lf 117660629778496) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129206375243971) (lf 1117024664621449384)) (node (node (lf 12819112095) (lf 3457393) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 5839167571) (lf 140203773485231))) (node (node (node (lf 873787397950718084) (lf 141304224751857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 22542605918217) (lf 12885426183) (lf 22542605918217) (lf 22542605918217)) (lf 9371810785588751548574) (lf 123709890977997)) (node (node (lf 1187977) (lf 3178789) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 123156577386536) (lf 4228243495) (lf 4228243495)) (lf 7822338331541218279556) (lf 1153045214564941984)) (node (node (lf 32437673631771) (lf 3195211) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366442524836) (lf 136352864600136) (lf 103366442524836) (lf 103366442524836)) (lf 14832738507) (lf 62129722712141)) (node (node (lf 12953329821) (lf 3506553) (lf 12953329821) (lf 12953329821)) (lf 11584825526706189451290) (lf 6241820741) (lf 141303419347177))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 16107044871) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 8265136760400524181660)) (node (node (lf 84672462880915) (lf 3309867) (lf 84672462880915) (lf 84672462880915)) (node (lf 35737416622121) (lf 128654940913716) (lf 35737416622121) (lf 35737416622121)) (lf 118211393151171) (lf 59930162274341)) (node (node (lf 1946378261) (lf 3359067) (lf 1946378261) (lf 1946378261)) (node (lf 105015642742935) (lf 131955757547606) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 132507057873125)) (node (node (lf 11476983971) (lf 139269) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 14899929286) (lf 141303956185273))) (node (node (node (lf 1679505) (lf 3211529) (lf 1679505) (lf 1679505)) (node (lf 1053944579064430763) (lf 12885426193) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 123710025162959)) (node (node (lf 117110136348821) (lf 3506487) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833321) (lf 138550679928886) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147913) (lf 196819964149798)) (node (node (lf 12684861589) (lf 3408231) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023593) (lf 17047486560) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192781) (lf 9298240007368015970476)) (node (node (lf 95119098552483) (lf 14227767301) (lf 95119098552483) (lf 95119098552483)) (lf 7084401006900703232156) (lf 1549304248956272712) (lf 1794235)))) (node (node (node (node (lf 548871) (lf 140203773386943) (lf 548871) (lf 548871)) (node (lf 3691372583) (lf 139271) (lf 3691372583) (lf 3691372583)) (lf 106115691372719) (lf 51133398294605)) (node (node (lf 1302663) (lf 3227927) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 16912449553) (lf 12684992677) (lf 12684992677)) (lf 97926090784102505085681668) (lf 12986944728738600452128)) (node (node (lf 12416458903) (lf 3457347) (lf 12416458903) (lf 12416458903)) (node (lf 33538661834789) (lf 128655746220096) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173263995074) (lf 1925227)) (node (node (lf 12819095703) (lf 3359091) (lf 12819095703) (lf 12819095703)) (lf 16711688377) (lf 6107619411) (lf 1144045712696787118))) (node (node (node (lf 303109) (lf 141304224686273) (lf 303109) (lf 303109)) (node (lf 10920688686960707141640) (lf 14227767303) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 35738356260913) (lf 139103053766869)) (node (node (lf 1543675923) (lf 3211559) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 136350717116456) (lf 11879702699) (lf 11879702699)) (lf 8412670172896167501956) (lf 827491)) (node (node (lf 50029859659795) (lf 3178833) (lf 50029859659795) (lf 50029859659795)) (node (lf 846777897163456660) (lf 119860995244116) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 59930565189677)) (node (node (lf 8265006124671624773776) (lf 3375485) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026797) (lf 121510330671253) (lf 9445818464107210014928))) (node (node (node (lf 9740205138888510980100) (lf 3227907) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8560118009301034123400) (lf 16912449543) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691323553) (lf 9298167940976408625308)) (node (node (lf 46732801122323) (lf 3211569) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695672361) (lf 17047126068) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 1603340847750348836)) (node (node (lf 6241394717) (lf 3277149) (lf 6241394717) (lf 6241394717)) (node (lf 855785096552431766) (lf 123159932829786) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040730831) (lf 130307900350669)) (node (node (lf 55528088969251) (lf 11274616837) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187765) (lf 122060220711062) (lf 16712007864))) (node (node (node (lf 1417373) (lf 3244301) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 14227767313) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 140202833862815)) (node (node (lf 47832447049751) (lf 3391803) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855234388183685070992) (lf 116560715481146) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 936859236700815496) (lf 1612349146315407398)) (node (node (lf 1302559) (lf 3539303) (lf 1302559) (lf 1302559)) (node (lf 12416639157) (lf 138553766936676) (lf 12416639157) (lf 12416639157)) (lf 114912858317001) (lf 62129856929839)) (node (node (lf 125905692565667) (lf 14630469637) (lf 125905692565667) (lf 125905692565667)) (lf 9298010295745849426076) (lf 52232909905947) (lf 208915598770236)))) (node (node (node (node (lf 1335429) (lf 141304359002337) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 11274616839) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117023) (lf 68725718605853)) (node (node (lf 1695903) (lf 3440925) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (lf 125907571876035) (lf 141302345490641)) (node (node (lf 828750302433935496) (lf 3162439) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33538661720085) (lf 17047224384) (lf 33538661720085) (lf 33538661720085)) (lf 6241787981) (lf 59930565173291)) (node (node (lf 1318945) (lf 3506547) (lf 1318945) (lf 1318945)) (lf 34638710399027) (lf 6107586579) (lf 1657386792662171696))) (node (node (node (lf 1351813) (lf 141303956119745) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 14630469639) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568176) (lf 123709890928845)) (node (node (lf 1812127763) (lf 3408169) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 5839069255) (lf 876643)) (node (node (lf 10404368998033204142098) (lf 3391829) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772698647) (lf 131955623329876) (lf 31339772698647) (lf 31339772698647)) (lf 5436465227) (lf 62129722662989)) (node (node (lf 3422855203) (lf 3473789) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 120960574849172) (lf 9445818464106941382832))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 11274616849) (lf 58827831894059) (lf 58827831894059)) (lf 106115557105825) (lf 53332690034719)) (node (node (lf 10537312403) (lf 3391797) (lf 10537312403) (lf 10537312403)) (node (lf 91882494582086001678942224) (lf 116560447045686) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436416071) (lf 129757943210180)) (node (node (lf 85837127663781805736280084) (lf 3514795) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813353) (lf 136354072559706) (lf 31339772813353) (lf 31339772813353)) (lf 14966972615) (lf 132507057823917)) (node (node (lf 55528357437477) (lf 12214255621) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 6510272585) (lf 2072811))) (node (node (node (lf 253969) (lf 3162383) (lf 253969) (lf 253969)) (node (lf 4094042157) (lf 14630469649) (lf 4094042157) (lf 4094042157)) (lf 97322144410151951708749891) (lf 140202699579599)) (node (node (lf 14429642899) (lf 3309885) (lf 14429642899) (lf 14429642899)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (lf 1044949476249731208) (lf 136904835899593)) (node (node (lf 2080595991) (lf 3457387) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184567) (lf 138554169589866) (lf 136902151184567) (lf 136902151184567)) (lf 132506252353743) (lf 7449960495)) (node (node (lf 125906229469349) (lf 15301640197) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 12765570287955624935450) (lf 1711436585126035516)))) (node (node (node (node (lf 1597575) (lf 141304358969537) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 12214255623) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551833775) (lf 68725718556749)) (node (node (lf 139273) (lf 3211553) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 109962437656616) (lf 7449485359) (lf 7449485359)) (lf 117111747322053) (lf 123709890896033)) (node (node (lf 101165808402568) (lf 3342663) (lf 101165808402568) (lf 101165808402568)) (node (lf 11363464594523139899412) (lf 123158724870216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 10625756950164884652048) (lf 3408249) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 32439015923739) (lf 5704933397) (lf 141303419363565))) (node (node (node (lf 188423) (lf 9482770506747171569856) (lf 188423) (lf 188423)) (node (lf 128104447402121) (lf 15301640199) (lf 128104447402121) (lf 128104447402121)) (lf 11806208974138999439392) (lf 139103322218653)) (node (node (lf 82814444134824463330082835) (lf 3162411) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040583343) (lf 117659824472116) (lf 16040583343) (lf 16040583343)) (lf 98530627489893313900199942) (lf 7181459491)) (node (node (lf 981871590655615122) (lf 3408215) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947542) (lf 119861129461846) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5302214727) (lf 68726792429645)) (node (node (lf 6644129827) (lf 57349) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 5839052823) (lf 679987))) (node (node (node (lf 630829) (lf 3514795) (lf 630829) (lf 630829)) (node (lf 10994736881380184383522) (lf 12214255633) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 9445602264933595545776) (lf 123710025195735)) (node (node (lf 117110136283283) (lf 3359031) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 125356540198966) (lf 106114751783081) (lf 106114751783081)) (lf 12101424440460528091144) (lf 1062977070777794724)) (node (node (lf 14832345243) (lf 3457381) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136297) (lf 128657893703776) (lf 66524279136297) (lf 66524279136297)) (lf 1712209) (lf 139104127590573)) (node (node (lf 88255274378863047984037892) (lf 12885426181) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472877) (lf 8120967253) (lf 2089179))) (node (node (node (lf 647175) (lf 3326223) (lf 647175) (lf 647175)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 9371954918370892693662)) (node (node (lf 100615985488019) (lf 3309887) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405347) (lf 138550948364346) (lf 3691405347) (lf 3691405347)) (lf 58829979607107) (lf 136905372803241)) (node (node (lf 6375858207) (lf 3309935) (lf 6375858207) (lf 6375858207)) (node (lf 106115288703145) (lf 17047617648) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 8412526037914533249156) (lf 16107044869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 34638576148511) (lf 14832853195) (lf 141304224653533))))) (node (node (node (node (node (lf 548869) (lf 141304358887615) (lf 548869) (lf 548869)) (node (lf 3154452519) (lf 16912523388) (lf 3154452519) (lf 3154452519)) (lf 106115691405487) (lf 53332555817037)) (node (node (lf 1302673) (lf 3277077) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 16107315312) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 6510338081)) (node (node (lf 10134659209) (lf 3506497) (lf 10134659209) (lf 10134659209)) (node (lf 1482805) (lf 119859653066816) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 1080992018976014504)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (lf 16711622837) (lf 6107603027) (lf 1144046262788374734))) (node (node (node (lf 1089541) (lf 141304224751841) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 12886007872) (lf 31339370061863) (lf 31339370061863)) (lf 9371810785588751483038) (lf 139103322218715)) (node (node (lf 1319057) (lf 3195173) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 8412634141899923931268) (lf 9445746397716005126304)) (node (node (lf 50029859676187) (lf 3244363) (lf 50029859676187) (lf 50029859676187)) (node (lf 103366442524820) (lf 138551887888456) (lf 103366442524820) (lf 103366442524820)) (lf 14027432133) (lf 62129722712109)) (node (node (lf 15100813469) (lf 3539321) (lf 15100813469) (lf 15100813469)) (lf 855787295844155546) (lf 6241820693) (lf 132507057856721))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 16107233392) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 9298167940976811344028)) (node (node (lf 1220629) (lf 3457325) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 131953475846196) (lf 62125695688745) (lf 62125695688745)) (lf 927851487757353094) (lf 1603340847750594628)) (node (node (lf 6241361947) (lf 3391835) (lf 6241361947) (lf 6241361947)) (node (lf 104465954168998) (lf 136353804124246) (lf 104465954168998) (lf 104465954168998)) (lf 14027448523) (lf 132507057873101)) (node (node (lf 93469629776035) (lf 1187845) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 14899929238) (lf 17181909224))) (node (node (node (lf 1286277) (lf 3227913) (lf 1286277) (lf 1286277)) (node (lf 1053944579064422562) (lf 12886089792) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1597507) (lf 140202833862871)) (node (node (lf 7822230220957683957892) (lf 3522871) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 17047142454) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035269) (lf 1612349146315407398)) (node (node (lf 14832345237) (lf 3424615) (lf 14832345237) (lf 14832345237)) (node (lf 11511308765289750364200) (lf 128658162139236) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 62128917192777) (lf 9298226494919463764140)) (node (node (lf 99517145063587) (lf 14228168788) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 1794139) (lf 2072701)))) (node (node (node (node (lf 286739) (lf 1153061708313116862) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1187847) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691372703) (lf 68725718605909)) (node (node (lf 1433735) (lf 3162395) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 16912621692) (lf 15906218149) (lf 15906218149)) (lf 97926681079912863791333380) (lf 123710025212113)) (node (node (lf 10805747849) (lf 3178821) (lf 10805747849) (lf 10805747849)) (node (lf 33538661834773) (lf 131954281152576) (lf 33538661834773) (lf 33538661834773)) (lf 5167996997) (lf 61030211084363)) (node (node (lf 14966579351) (lf 3391859) (lf 14966579351) (lf 14966579351)) (lf 16711622825) (lf 5839151171) (lf 1974385))) (node (node (node (lf 565253) (lf 141304224555201) (lf 565253) (lf 565253)) (node (lf 10920724715757726105608) (lf 14228185172) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356228145) (lf 121510733455517)) (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 138549740404776) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 7181475939)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (lf 15906480325) (lf 68726792478797)) (node (node (lf 1335331) (lf 3391869) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 14765695172) (lf 9445818464107210014896))) (node (node (node (lf 13490266249) (lf 3260675) (lf 13490266249) (lf 13490266249)) (node (lf 8560118009301034107016) (lf 16912539772) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744801) (lf 1826911)) (node (node (lf 46732801187861) (lf 3244337) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 102266795671606) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 4093878293) (lf 3318163) (lf 4093878293) (lf 4093878293)) (node (lf 104465886920854) (lf 125358956118106) (lf 104465886920854) (lf 104465886920854)) (lf 13893198023) (lf 130307900350637)) (node (node (lf 55528357404707) (lf 11275378728) (lf 55528357404707) (lf 55528357404707)) (lf 106115557187757) (lf 6510272597) (lf 140754200363192))) (node (node (node (lf 1679517) (lf 3260685) (lf 1679517) (lf 1679517)) (node (lf 4094009387) (lf 14228267092) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 10256777031044682629126) (lf 3440955) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8855301943827497320592) (lf 117660227125306) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560226109437932765320) (lf 136905372803301)) (node (node (lf 2214846491) (lf 3359083) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297269) (lf 17047519332) (lf 136901614297269) (lf 136901614297269)) (lf 123709085573325) (lf 7584211023)) (node (node (lf 125906229436579) (lf 14630821978) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 50033349713947) (lf 208915598639164)))) (node (node (node (node (lf 1597573) (lf 141304359002305) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 11275395112) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 68725987057749)) (node (node (lf 1695919) (lf 3490077) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 100066832859176) (lf 3288719403) (lf 3288719403)) (lf 117111747289283) (lf 123710025113761)) (node (node (lf 87970997764232) (lf 3211591) (lf 87970997764232) (lf 87970997764232)) (node (lf 11363464596172608782372) (lf 116561655005256) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315529805) (lf 13355938164705535475786)) (node (node (lf 53330676293663) (lf 3539315) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399019) (lf 1744981) (lf 13577312605488510795824))) (node (node (node (lf 1613957) (lf 141303419248833) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 14630838362) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568160) (lf 139103322218709)) (node (node (lf 5570224147) (lf 3424553) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 105565196386356) (lf 16040452267) (lf 16040452267)) (lf 5302181955) (lf 811075)) (node (node (lf 120407194837147) (lf 3424597) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 136353669906516) (lf 34638307581975) (lf 34638307581975)) (lf 5436465223) (lf 62129722662957)) (node (node (lf 6644080675) (lf 3506557) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 120960574849172) (lf 9445818463007429755056))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 11275477032) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728417) (lf 53332690001999)) (node (node (lf 12147925139) (lf 3424565) (lf 12147925139) (lf 12147925139)) (node (lf 91882494649641645491191824) (lf 117659958689846) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453641) (lf 129757943210148)) (node (node (lf 10805813403) (lf 3375461) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 138553095848026) (lf 66524279136309) (lf 66524279136309)) (lf 16040714439) (lf 139104396091597)) (node (node (lf 55528894308389) (lf 12214902838) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138605) (lf 8120967255) (lf 2072795))) (node (node (node (lf 385041) (lf 3211535) (lf 385041) (lf 385041)) (node (lf 7315267629) (lf 14630920282) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 140202699579551)) (node (node (lf 12282224791) (lf 3162431) (lf 12282224791) (lf 12282224791)) (node (lf 3557187619) (lf 128655343566906) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 136904835899561)) (node (node (lf 4228112411) (lf 3309933) (lf 4228112411) (lf 4228112411)) (node (lf 12416639145) (lf 17047568490) (lf 12416639145) (lf 12416639145)) (lf 123709085556937) (lf 13503521126143666798638)) (node (node (lf 125906229502117) (lf 15301910628) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211759) (lf 12765561280206010400794) (lf 17249050845)))) (node (node (node (node (lf 1335443) (lf 141304358904033) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 12214919222) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 68725718556701)) (node (node (lf 270353) (lf 3277089) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 116559507521576) (lf 3154468903) (lf 3154468903)) (lf 125907840344261) (lf 141302345474209)) (node (node (lf 101165808386184) (lf 3408201) (lf 101165808386184) (lf 101165808386184)) (node (lf 11363464596172608667668) (lf 125357748158536) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100344827939109294114947140) (lf 1941613)) (node (node (lf 12953329823) (lf 3424633) (lf 12953329823) (lf 12953329823)) (lf 11584834534455804051498) (lf 51132995625029) (lf 132507192107217))) (node (node (node (lf 319495) (lf 9482770506746634698944) (lf 319495) (lf 319495)) (node (lf 101716705222821) (lf 15301927012) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421881) (lf 139103053717709)) (node (node (lf 10134659219) (lf 3195179) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 119858847760436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113812943986883) (lf 1876069)) (node (node (lf 981886983952629915) (lf 3473751) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437233557518980268054) (lf 123159664394326) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449731147) (lf 68726792429613)) (node (node (lf 87650737709102135901454371) (lf 1105925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311925) (lf 47834326425623) (lf 203416228479026))) (node (node (node (lf 9887797121271134814212) (lf 3547567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218878664867) (lf 12215001142) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595545760) (lf 123710025195727)) (node (node (lf 12147990677) (lf 3408183) (lf 12147990677) (lf 12147990677)) (node (lf 132503030849705) (lf 128655075131446) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614661) (lf 7449894951)) (node (node (lf 10805813397) (lf 3506533) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542185) (lf 131956428636256) (lf 35737953542185) (lf 35737953542185)) (lf 62127843434569) (lf 9298240007368016167116)) (node (node (lf 88255274414891845003001860) (lf 12885991488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 139101174472861) (lf 8120868937) (lf 2089147))) (node (node (node (lf 385055) (lf 3490067) (lf 385055) (lf 385055)) (node (lf 90673421238059478307651620) (lf 15302008932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 42336097181763) (lf 9371950412022486253726)) (node (node (lf 118209782145171) (lf 3350935) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405331) (lf 17047175226) (lf 3691405331) (lf 3691405331)) (lf 12175256455500821782594) (lf 132506789159081)) (node (node (lf 86441664369572614550798358) (lf 3375473) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526453) (lf 138555109113976) (lf 12953526453) (lf 12953526453)) (lf 8265082710607389065360) (lf 140203907735759)) (node (node (lf 8412526040113556504708) (lf 16107217008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11732417495893935570974) (lf 14967070875) (lf 141304224522429))))) (node (node (node (node (node (lf 155655) (lf 141304358756543) (lf 155655) (lf 155655)) (node (lf 3691323431) (lf 2080773) (lf 3691323431) (lf 3691323431)) (lf 106115691405471) (lf 68725987057755)) (node (node (lf 1433745) (lf 3162391) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 16643981329) (lf 12685025453) (lf 12685025453)) (lf 55531042054213) (lf 53332689952801)) (node (node (lf 12416376981) (lf 3522881) (lf 12416376981) (lf 12416376981)) (node (lf 33538930286643) (lf 123158187999296) (lf 33538930286643) (lf 33538930286643)) (lf 1053955576194228418) (lf 1117020815994978472)) (node (node (lf 10671579287) (lf 3506545) (lf 10671579287) (lf 10671579287)) (lf 12953526441) (lf 5704933443) (lf 1144046262788374702))) (node (node (node (lf 73733) (lf 141304224751809) (lf 73733) (lf 73733)) (node (lf 89462576903014139050622984) (lf 13422362631) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371806279240076607646) (lf 123709890977949)) (node (node (lf 1450129) (lf 3227941) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 128654135607336) (lf 7449600047) (lf 7449600047)) (lf 8412670170696942895236) (lf 1153045214564843680)) (node (node (lf 50029725442067) (lf 3342667) (lf 50029725442067) (lf 50029725442067)) (node (lf 101167217803412) (lf 17047289928) (lf 101167217803412) (lf 101167217803412)) (lf 14832771277) (lf 68726792478821)) (node (node (lf 123708011454621) (lf 3187075) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 5704818709) (lf 141303419347153))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 16643981319) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389089) (lf 9298167940976811278492)) (node (node (lf 29139004465171) (lf 3457327) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446959) (lf 136351522422836) (lf 62126769446959) (lf 62126769446959)) (lf 963880284776317062) (lf 1603340847750594596)) (node (node (lf 2214830101) (lf 3440987) (lf 2214830101) (lf 2214830101)) (node (lf 104465954168982) (lf 138552827412566) (lf 104465954168982) (lf 104465954168982)) (lf 14027448519) (lf 132507057873069)) (node (node (lf 1351717) (lf 1089553) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 14430027926) (lf 140754200363192))) (node (node (node (lf 1417349) (lf 3178765) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 13422362641) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 123710025162911)) (node (node (lf 1237015) (lf 3178809) (lf 1237015) (lf 1237015)) (node (lf 132504104607913) (lf 105565599039546) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 196819158614054)) (node (node (lf 14832607389) (lf 3457383) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719541) (lf 131956697071716) (lf 106115288719541) (lf 106115288719541)) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 125905424130211) (lf 14362001413) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 51133398278219) (lf 68726792364093)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002361) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 1105937) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 51133398294557)) (node (node (lf 1695879) (lf 3244315) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 2080785) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 141302345490653)) (node (node (lf 12416458901) (lf 3227973) (lf 12416458901) (lf 12416458901)) (node (lf 29140480991253) (lf 136352327729216) (lf 29140480991253) (lf 29140480991253)) (lf 7315497035) (lf 61030211084331)) (node (node (lf 14966841503) (lf 3424627) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433594024) (lf 5839151123) (lf 62129856946225))) (node (node (node (lf 1122437) (lf 141303956250849) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145800) (lf 14362001415) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35737953509409) (lf 139103053766861)) (node (node (lf 3422724115) (lf 3309863) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 17047027752) (lf 12819243183) (lf 12819243183)) (lf 4899528771) (lf 6778806339)) (node (node (lf 50031738707987) (lf 3244369) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772796967) (lf 125358553464916) (lf 31339772796967) (lf 31339772796967)) (lf 15906611405) (lf 68726792478765)) (node (node (lf 2617548835) (lf 3416479) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 14765695124) (lf 8892402629997261095088))) (node (node (node (lf 7379454313395251101828) (lf 3293443) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827026571307) (lf 2080775) (lf 58827026571307) (lf 58827026571307)) (lf 106115557171377) (lf 53332690034775)) (node (node (lf 10182836931262867980292) (lf 3277107) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446953) (lf 105565330604086) (lf 62126769446953) (lf 62126769446953)) (lf 4899528773) (lf 130307766132901)) (node (node (lf 6241361941) (lf 3408225) (lf 6241361941) (lf 6241361941)) (node (lf 1515577) (lf 128657491050586) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 139104396091621)) (node (node (lf 55528894275619) (lf 12080021509) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187741) (lf 5839167561) (lf 140754200363192))) (node (node (node (lf 1679533) (lf 3293453) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 14362001425) (lf 7315234859) (lf 7315234859)) (lf 5570617411) (lf 140202699612375)) (node (node (lf 10256777044238822162438) (lf 3522875) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8855301943827497287824) (lf 119859250413626) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1044945627757707400) (lf 132506789388489)) (node (node (lf 2214846487) (lf 3391851) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719529) (lf 131957099724906) (lf 106115288719529) (lf 106115288719529)) (lf 123709085573321) (lf 7584210991)) (node (node (lf 99517413531813) (lf 15033171973) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 12765570287955625001034) (lf 1711436585126035516)))) (node (node (node (node (lf 1204359) (lf 141304358969585) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 12080021511) (lf 783718705347707014) (lf 783718705347707014)) (lf 105015911309471) (lf 68725987057741)) (node (node (lf 927837191354318982) (lf 3522847) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 102265856147496) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 141302345490593)) (node (node (lf 101165808402580) (lf 3227975) (lf 101165808402580) (lf 101165808402580)) (node (lf 11363464596172608782356) (lf 117661166649416) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755205) (lf 13355938164705535475754)) (node (node (lf 53330676293661) (lf 3252619) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399003) (lf 6241820755) (lf 1657386792661942320))) (node (node (node (lf 1105927) (lf 9482770506747171700960) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 15033171975) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779502624) (lf 123709890928797)) (node (node (lf 3422773267) (lf 3457321) (lf 3422773267) (lf 3422773267)) (node (lf 12819226791) (lf 109963242962996) (lf 12819226791) (lf 12819226791)) (lf 5839052867) (lf 811043)) (node (node (lf 120407194820755) (lf 3490133) (lf 120407194820755) (lf 120407194820755)) (node (lf 93694038668630720082395158) (lf 138552693194836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6376005711) (lf 68727060930637)) (node (node (lf 2886000675) (lf 3539325) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 1761367) (lf 811091))) (node (node (node (lf 368645) (lf 3449251) (lf 368645) (lf 368645)) (node (lf 10994520702001000833058) (lf 12080021521) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197630113) (lf 52232909938767)) (node (node (lf 14295408787) (lf 3473717) (lf 14295408787) (lf 14295408787)) (node (lf 106114751783085) (lf 119858981978166) (lf 106114751783085) (lf 106114751783085)) (lf 44535120437257) (lf 127558718357668)) (node (node (lf 10537361557) (lf 3391845) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 17047437402) (lf 35737953558569) (lf 35737953558569)) (lf 16040845519) (lf 139104396091565)) (node (node (lf 55528894341157) (lf 12482723845) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 8120885321) (lf 2072763))) (node (node (node (lf 647185) (lf 3244303) (lf 647185) (lf 647185)) (node (lf 4094009381) (lf 15033171985) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 8265145767599913156766)) (node (node (lf 14429708439) (lf 3211583) (lf 14429708439) (lf 14429708439)) (node (lf 3557187603) (lf 131953878499386) (lf 3557187603) (lf 3557187603)) (lf 58829979623499) (lf 128108474212521)) (node (node (lf 6375596059) (lf 3342701) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297257) (lf 136355548954736) (lf 136901614297257) (lf 136901614297257)) (lf 132505178579145) (lf 140203907735787)) (node (node (lf 6641602578041397330052) (lf 15704342533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356211743) (lf 12765570287405265141786) (lf 17249050813)))) (node (node (node (node (lf 1597587) (lf 141304358904001) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 12482723847) (lf 26940786663461) (lf 26940786663461)) (lf 7084410014100092207262) (lf 105180088500219139439820828)) (node (node (lf 401425) (lf 3359011) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 117659019165736) (lf 4228243499) (lf 4228243499)) (lf 125908377215173) (lf 1153045214564942032)) (node (node (lf 1269787) (lf 3424585) (lf 1269787) (lf 1269787)) (node (lf 103916265447573) (lf 128656283091016) (lf 103916265447573) (lf 103916265447573)) (lf 14027432139) (lf 62129722712165)) (node (node (lf 15100813471) (lf 3449251) (lf 15100813471) (lf 15100813471)) (lf 11584834534455804051482) (lf 51132995624981) (lf 141303419363561))) (node (node (node (lf 581639) (lf 9482770504547611443392) (lf 581639) (lf 581639)) (node (lf 128104447385737) (lf 15704342535) (lf 128104447385737) (lf 128104447385737)) (lf 106115691421873) (lf 139103053717661)) (node (node (lf 10403094675) (lf 3244331) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 123157382692916) (lf 1450033) (lf 1450033)) (lf 118210990497987) (lf 59930162520101)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (node (lf 105015777091735) (lf 125358687682646) (lf 105015777091735) (lf 105015777091735)) (lf 6375989319) (lf 110016382146554406048989228)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 12617996332616565440534) (lf 2039929))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (node (lf 129204227498147) (lf 12482723857) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595480224) (lf 140202833862875)) (node (node (lf 14295474325) (lf 3424567) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607919) (lf 131953610063926) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147973) (lf 6644359207)) (node (node (lf 12684894365) (lf 3539301) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023605) (lf 136354475212896) (lf 66524816023605) (lf 66524816023605)) (lf 62128917192783) (lf 9298240007368016167084)) (node (node (lf 88255274414894044026257412) (lf 13422362629) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100905971885) (lf 8120967241) (lf 1925339))) (node (node (node (lf 647199) (lf 3178773) (lf 647199) (lf 647199)) (node (lf 11879686315) (lf 15704342545) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 1843297)) (node (node (lf 118209782210711) (lf 3375425) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840803) (lf 109964048269376) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 136904835670185)) (node (node (lf 10805829787) (lf 3408241) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184565) (lf 17047683192) (lf 136902151184565) (lf 136902151184565)) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 8412526040113757855876) (lf 16643981317) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11732417495893935505438) (lf 999920078253801626) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286727) (lf 17114718431) (lf 286727) (lf 286727)) (node (lf 3691307043) (lf 2080901) (lf 3691307043) (lf 3691307043)) (lf 140200686117051) (lf 53332555816989)) (node (node (lf 1695889) (lf 3211543) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 16644186232) (lf 15906250925) (lf 15906250925)) (lf 55531042086981) (lf 6510223393)) (node (node (lf 10805764233) (lf 3547567) (lf 10805764233) (lf 10805764233)) (node (lf 31339638579237) (lf 125357211287616) (lf 31339638579237) (lf 31339638579237)) (lf 1053962173398221003) (lf 1117024664621220008)) (node (node (lf 12819095707) (lf 3539313) (lf 12819095707) (lf 12819095707)) (lf 136902151184553) (lf 5704933395) (lf 1080995317913600174))) (node (node (node (lf 172037) (lf 141304224686305) (lf 172037) (lf 172037)) (node (lf 10920724719606218145828) (lf 13422878792) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1581121) (lf 121510733455565)) (node (node (lf 1712273) (lf 3309861) (lf 1712273) (lf 1712273)) (node (lf 91277957943850287122169894) (lf 131952670539816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8412670172895966150788) (lf 1153045214430625952)) (node (node (lf 50031738724379) (lf 3457357) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366241058964) (lf 117661971955796) (lf 103366241058964) (lf 103366241058964)) (lf 15906513101) (lf 59930565189709)) (node (node (lf 15101075617) (lf 3219847) (lf 15101075617) (lf 15101075617)) (lf 35738222026805) (lf 12544200348022960848916) (lf 141303419314385))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 16644104312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 9298154428528259072156)) (node (node (lf 46731190509587) (lf 3178801) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416605737) (lf 138550545711156) (lf 35737416605737) (lf 35737416605737)) (lf 963883583311200390) (lf 1603336999258325028)) (node (node (lf 4093911069) (lf 3490139) (lf 4093911069) (lf 4093911069)) (node (lf 101167352037526) (lf 17047404630) (lf 101167352037526) (lf 101167352037526)) (lf 14966989007) (lf 139104127639781)) (node (node (lf 29139809902627) (lf 1187973) (lf 29139809902627) (lf 29139809902627)) (lf 95509714830349899919622172) (lf 122060220711062) (lf 17181909176))) (node (node (node (lf 1679493) (lf 3195149) (lf 1679493) (lf 1679493)) (node (lf 3288703019) (lf 13422960712) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 140202833862863)) (node (node (lf 47832446984211) (lf 3359035) (lf 47832446984211) (lf 47832446984211)) (node (lf 7084346957107568115856) (lf 109963645616186) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044949476249747652) (lf 196819963920422)) (node (node (lf 8117414157133615939732) (lf 3506535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107974313) (lf 136354743648356) (lf 101717107974313) (lf 101717107974313)) (lf 101553901283135817486237712) (lf 7584211051)) (node (node (lf 99517413499043) (lf 14362386518) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401632412) (lf 51133398278171) (lf 208915598770268)))) (node (node (node (node (lf 1204357) (lf 141304359002353) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 1187975) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 68725718605901)) (node (node (lf 1433759) (lf 3277083) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 2080913) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111478853827) (lf 123710025212065)) (node (node (lf 12416360585) (lf 3342661) (lf 12416360585) (lf 12416360585)) (node (lf 33538930286629) (lf 138551351017536) (lf 33538930286629) (lf 33538930286629)) (lf 5436448837) (lf 59930565173323)) (node (node (lf 8191210140627843104918) (lf 3473779) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 6107586627) (lf 1657386792662171728))) (node (node (node (lf 1220741) (lf 141303956250817) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218129416) (lf 14362402902) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 96716463925156082222497824) (lf 139103053766813)) (node (node (lf 5570207763) (lf 3375401) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 100067638165556) (lf 16040468655) (lf 16040468655)) (lf 5302198343) (lf 6778806307)) (node (node (lf 10404224882845128286226) (lf 3342673) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638441930791) (lf 128657088397396) (lf 34638441930791) (lf 34638441930791)) (lf 1695823) (lf 68727060930661)) (node (node (lf 2885984291) (lf 3441021) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 14295793812) (lf 9445818464107209818288))) (node (node (node (lf 237585) (lf 3326211) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 2080903) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728441) (lf 53332690034767)) (node (node (lf 10182981046450943836164) (lf 3375413) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 91880723694654925561987088) (lf 109963377180726) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 40136939708425) (lf 128108474179749)) (node (node (lf 6241624093) (lf 3490145) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558581) (lf 131956025983066) (lf 35737953558581) (lf 35737953558581)) (lf 16040714443) (lf 132507057823949)) (node (node (lf 29140078370853) (lf 12080685108) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 8120885333) (lf 2089213))) (node (node (node (lf 918828892453732484) (lf 3326221) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 14362484822) (lf 3288703013) (lf 3288703013)) (lf 6644392003) (lf 122610245099679)) (node (node (lf 12282159251) (lf 3277117) (lf 12282159251) (lf 12282159251)) (node (lf 3691421747) (lf 123157785346106) (lf 3691421747) (lf 3691421747)) (lf 1044949476249747592) (lf 132506789388457)) (node (node (lf 4228128799) (lf 3441003) (lf 4228128799) (lf 4228128799)) (node (lf 12953526455) (lf 136355146301546) (lf 12953526455) (lf 12953526455)) (lf 132505178595529) (lf 7449960527)) (node (node (lf 125905692598437) (lf 15033475168) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244527) (lf 12765570287955625000986) (lf 1711436585126035516)))) (node (node (node (node (lf 1335431) (lf 141304358969569) (lf 1335431) (lf 1335431)) (node (lf 819750800968704134) (lf 12080701492) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551866551) (lf 68725987057693)) (node (node (lf 1187857) (lf 3178785) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 105564391079976) (lf 4228259887) (lf 4228259887)) (lf 125908377182403) (lf 141302345474257)) (node (node (lf 101165137297544) (lf 3293511) (lf 101165137297544) (lf 101165137297544)) (node (lf 11363446580124630417428) (lf 119860189937736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497029) (lf 13355929156955920744490)) (node (node (lf 10625612834976808796176) (lf 3375481) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 33539064487979) (lf 5704933445) (lf 1657386792527724592))) (node (node (node (lf 73735) (lf 9482770506747171700928) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 15033491552) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238511067168) (lf 139103322218701)) (node (node (lf 5570256915) (lf 3522857) (lf 5570256915) (lf 5570256915)) (node (lf 16040452263) (lf 116560312827956) (lf 16040452263) (lf 16040452263)) (lf 5839118407) (lf 7181459523)) (node (node (lf 837756402579759250) (lf 3359063) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947558) (lf 17047388244) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449747535) (lf 68727060930605)) (node (node (lf 3422871587) (lf 3383707) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 5839151175) (lf 811059))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 12080783412) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 52232909938719)) (node (node (lf 117108525670547) (lf 3522869) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849709) (lf 123157516910646) (lf 132503030849709) (lf 132503030849709)) (lf 4899512329) (lf 129757741613220)) (node (node (lf 12684861595) (lf 3424613) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023607) (lf 125359358771296) (lf 66524816023607) (lf 66524816023607)) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 88253503491431971867082756) (lf 12483338298) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472885) (lf 6510256201) (lf 2089195))) (node (node (node (lf 253959) (lf 3260687) (lf 253959) (lf 253959)) (node (lf 7315234853) (lf 15033573472) (lf 7315234853) (lf 7315234853)) (lf 111063963566275) (lf 9371954918371161129118)) (node (node (lf 14429905047) (lf 3277119) (lf 14429905047) (lf 14429905047)) (node (lf 3959873587) (lf 136351925076026) (lf 3959873587) (lf 3959873587)) (lf 58829979639883) (lf 136905372803273)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (node (lf 16711622839) (lf 138554572243056) (lf 16711622839) (lf 16711622839)) (lf 132506252353741) (lf 132507192090831)) (node (node (lf 8412490009117514285188) (lf 15704563818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 34638576148527) (lf 14967087323) (lf 16980353213)))) (node (node (node (node (lf 1597603) (lf 141304358772929) (lf 1597603) (lf 1597603)) (node (lf 31338833174565) (lf 12483354682) (lf 31338833174565) (lf 31338833174565)) (lf 9371810785588751548590) (lf 123709890978005)) (node (node (lf 663569) (lf 3522851) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 119858042454056) (lf 7449468971) (lf 7449468971)) (lf 125908377247941) (lf 1013431976714698912)) (node (node (lf 17044376608787) (lf 3162443) (lf 17044376608787) (lf 17044376608787)) (node (lf 103915996881045) (lf 131954818023496) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 68727060930667)) (node (node (lf 123708011454623) (lf 3473785) (lf 123708011454623) (lf 123708011454623)) (lf 11584834534455803985946) (lf 46734814781461) (lf 132507192074449))) (node (node (node (lf 1122439) (lf 9482761497348356702400) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 15704580202) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421857) (lf 9298167940976811344076)) (node (node (lf 10403111059) (lf 3260715) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688749) (lf 125356405981236) (lf 62125695688749) (lf 62125695688749)) (lf 118211393167559) (lf 55531981545509)) (node (node (lf 2214830107) (lf 3178841) (lf 2214830107) (lf 2214830107)) (node (lf 101717107859607) (lf 128657222615126) (lf 101717107859607) (lf 101717107859607)) (lf 7449731143) (lf 110016824881924623630434348)) (node (node (lf 11476967587) (lf 1106053) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 122609976533143) (lf 25233924152))) (node (node (node (lf 1417361) (lf 3178761) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 12483436602) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 123710025195679)) (node (node (lf 14295670933) (lf 3473719) (lf 14295670933) (lf 14295670933)) (node (lf 106114751766697) (lf 136351656640566) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035271) (lf 196819964149830)) (node (node (lf 14832378013) (lf 3359079) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119913) (lf 138553498501216) (lf 66524279119913) (lf 66524279119913)) (lf 62127843418185) (lf 8855504637150434525356)) (node (node (lf 88255274414894044227608580) (lf 13422862408) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 139100905971869) (lf 1549304248285167688) (lf 1925307))) (node (node (node (lf 647215) (lf 3195157) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 15704662122) (lf 11611234469) (lf 11611234469)) (lf 55530505150531) (lf 6510338141)) (node (node (lf 7896026205551422750854) (lf 3408193) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840787) (lf 116561118134336) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 1117024664621449416)) (node (node (lf 10805829783) (lf 3441009) (lf 10805829783) (lf 10805829783)) (node (lf 12416622761) (lf 17047715964) (lf 12416622761) (lf 12416622761)) (lf 8855446076609906966672) (lf 140203773485263)) (node (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 11732412989545260630046) (lf 1810525) (lf 17249067247))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3344372400193fa334c4f289fd044a0d344e687c901ca270c4dd8029004a008c00089b9084e177c4e880ed18aa2ffc44281ff108623941b1821b123627e416682291162214c4aa8c1313ba013408c895913da1a542e1495992b22fc46564c138de232d24acc67d01ca31cc41d491b81ca270c4dd8023105a1bdc0268119022e056c0c081a88bbf109c1a680e513860d544e48c31199908964fe82250f8e332c4e68029004e0ddc1c589d113920bbc18b88d110a622c466c422593fa177c6718cd3044a17444ee87c90dfa1bdc37889c913f227c46518c9319a90cce4d688b0844b332c4e68029004e0ddc1c4838b13a227644e482ef062e234442988b111fe28140148025102a27e416682250666203466084308bbf27f44f28ce11996273407287c90bbe246c4ee85d713da20c441189d914020eec653860b196d246e63081ff18da0d1c4e845df93fa279467085df13da2fbc50245df93ca03944fe85c319c2332c4e687c90bbe337c66945df93ca03944fe85c30b8a1544255802b004a00044dc89d101da2214421893f0bbe304c46888d510a6215c48d895909b2333c6434c1398222754609834499bf00a401382ef062e234c42a89af19bd329e0148027194d338666589cd01ca00a40138377071227444ec82ef062e234c42a89af19c2338e62f89ec99c3170c66fca05101a19b450089e919bb0eec6104cd98052009466c4937936e24da669ccd313b1332e665838301ca28145f789ed0f9217444ee8c3118c227240ff820517fe274266dc3830f8d3366102822a99af0e0c3e44cd580520094166822e9997332c4ec83830f8e334e40c8a0499a32fdc4a94ccb93ca0e0c3e480e51386109c66589d117fe07fc6308ccd93ba28145f78ccd13da32b62eb89e098c31bc46568c60999f1bac65a4ccb884e0e0c3e480e5138600a40128a0517de27b466689e10bae27746188c6d0de2332c4e44ccd87062fbc06f85c3022a16b4339815f03512fc61c187c701be2fc42d64ccb845632b665689f091ef21dc4bb88f6999307c4663c6ef0da533163588cc389621b7a660c3bb140132fe0f886ef0e821b4a61dc379187532f61e4832090f30de4172845690a30204428887899770ec41ce4cb98b1219342f74cb7990a27a265acca313e132ce177831699630dac3e44caf88e6130a656cc93194532ae3a7806e916f216c45b48b3933a22ca654c3bb194f0c6c652cc9d0fd5328e01580291839328624e86d099031d4c6404c9f881a310264ecba311a5326e35486de993312c464bc6a90dc9325620083449927320c4584c91856a0252647c36b0f8d323664488fe98c300a401286fd18c1322e1be87c6986f30dc3df4c89935a2342643c56313f1321632c85c2990726b44aa4c818eaa01ba63fc6f70f8531f624e86d498f718c463cc4990b5531de46c89b711f931d642a899a911726944454c73900a170a638c85d132e1efa637c99b133a2402636c6fd040a2722635c90118d32154633c99b0f7d30c637e8c3098cb1cbc5f94c6385ca117a18fc31f0dad318611589c898bf205c5024c5d92ca1b9262dc1f10dea1b4a62cc99f12ca1b8262bc49f00dd31561b5834498a70eac3f54c5190ae22d2627c75900dd31361c387c484bf06fc12f4c4b935a26aa624c8310f85311e1be87c4988b2ecc4674c4390a62582620c365068930fe33185c29837306c45a4c3d8cde172261dc2e508c1235e42d88d698730f640374c37933226b44688316926b216449a4c35904a1f1a619c8230f8d24c64d6893098630e043e44c2f8d520c5c616c6c718572f2446a4c298c6616aa613c37903e2090a612cbf7132d308e4cd899d12fd308630287ea983f12bc36f4c1d8d521b1a60dc983133d22ae4ca88aa9833209460bc3710f8930561cd88e790ba239a609c9c313761054209809498230bc4607c029004e0c5a606c3710f8d302e25585c498131bb4603c49d09e1301633286a4922b265448a4c038d621eea600c81f0cc61a925eacbd511a12ffe1b5834697fb20b43e148bf911e25dc45f4bfb85e20ec41894bf985de0d4410283170dca233c5fbc9b712bd2fd624286c697e71aa43624bf181be0e0c3fd832297df205c3e34bed81b216b25f5c3d300dd2fa62c187ba97cf0a4c12a4be5923e26944854be38daa1b4c295875100dd2f8636a86d30a5612825efc6ab0e3a1c525eec1c5064d2f6e35587250e252f664d4896b936e25aa457c22712be26dc4574bd792aa2f564d6899897a70cdc3708bd191be25964c18964979f071436b4bcd81860c5a5e5c6c31793215c4ac4bc7840a0cda5e2c5c11701211e42380c9108a00325e1c6d70da21bcc0fa4bb9801a07545dc462d8c5a01ba439c8731783016c433c84710cd2efe3b386e0977b21040064bbb801a2ee602d8841134a21925dbc9a510812ed619b8997176726dc46c4bb18e5e2ebe1dd87e8975b121458c4bab840e08245d4c00d010221144d38872974f21cc0404ba58fce2e8e42a89ae97430d5c5cfc7bb0f7e26244db8996973b0dcc08c4b9b81ee17125ccc0d90b5d2e5e0f18324972b037c2d74b9386ba2b325c8cacd171f0d845494b8d971a2cec2ee8b14971b174c5c5c5d516312e2656785d515a52e1e5c28acd06ba2aba5c2c35306ae2aca5c0cb8117062c9c2e98b2a970717642e78b3a97032ccc5a185cb16b9) (q (ReplayFast.packedGroup 6 0x314c6c548099afe355453788090d1a205453b85d3150d2e9642989ab19c120266c08a8b1afe355453788590bfe20245318c9914b62e9454387c30dd629ec65387eb135221744af87d71a41329e6c08a8b0776323c52b4ba5951602945d287650eea362453f8d79194e361c603c0a70142301a6bccd8f1af12e9605380a50f621ebc38d8ba51af31efc2ea83611b0532662ff88591aaa29bc6bf8d811516029c0528c99150e35e43d887af1b2e1c6c5d24d7995161d943ba8d8914fe35e46cb8d8f932e266442e885312be26ac36f87e70962363a6bcc0a7014a028465385d51af132665458d910eca1dd46c48a7f1932294c6ccc6f90f85326610287c30dd61b8453d895f0e4a32626c8ca8b014e02943d887af0dd61be437b871b14f6294c53382050d5212c43728d6792be326642e89a90fcd202654580a7014a028c6c88a5b1ace0dec22f846110120e943d887af0e361fb44d489ab10ba214c4af89991b2e2a1c37586f90dee29ec5298a67040a32626cbc7bf0baa0d646c1ca670df6294a6b3cd9114b62a2c05380a50146017c02e8a571b2e202420387af14be0fa438d83b108c21fbc4d78d8310aa2a1c4ab83871ace294a6cbcd9114b62a2c05280a308be11741d287eb1b060e245434d9594fe1dd43d74d83935221746c18a730cba364e2e98a769b230294051840d1b1b0dbc22f4d838b12360c6c64d8f8e4a299c3768a7a9b1b26243dd82f71b171f6c52f4d839b0636263ba86b114fd360e05380a50f62360c6c3c5d514cd361642989ab0fcd360e37686a914f536066aa8859010e020c31486330ce92ede5db88969aff355442c8087010619e430f867a9afb1efc3978ba49af731a43f54d79980e299a6bbc6a91a0535d65fb89a89ae71fac0e98d71936a235c1894d6f936e25ea6b6c0a301420d341a98a571ad7037c08d4d559aaa2a3a6b4cba50f7d31a663489ae9acf029c05287c30f5e1bac38d8d5114f5359645b822e9ac7028c0508d6181ee0ddc08c4d5f8ece1ac436f4c0b81ca302a6aec2ef0625356e2558d249ab3030c6a94d57814602841a683571a72296a6aac05d00c2198c33687cf0c890e3606f838c9aa711e42d74d5183a62fca6a7c5dd14cd2166030805d10b22a3c331866d0c8135362ec8a869a971c6c3614d49840a1b826a3c2050f761b84621cc43131523764ce88dc9a8b26744b14d4383a60c4c6158bf49a831eec4c4885d119e254c18b85a50d8d34fe07b8d3d86de046269dc0a301420d3469cc0f7023134de1d3839c99f733ec19b898b135a236a69ac2ef1a5b21744c487ba9a57028c050834d023121665358a6f1a56028442c80a31a5a0462699c3a50fd534b642c8a6f14d6029c05180a1010e283c02e89c70706044c071801d1a66131c2778d2c9a6729ac53780a70142021c5078061138e34d425385cd1a66299a69ac6f11a5934be10288e1859a08b242cca6f14d621642e58a7690b329ac5378d2b14d6192c3468d2f14ae028c050805d138e2164077837701c6046a42cc0e514d629bc2c080a7014602840418a0f00c2271c52d80ff05de007405d811b069a0e2c5298cfd11c2216449e85bd0b9a12ac53384ef0de2129c2744d2f814602846978d35150e0e0c08d4d358b9e29ba699c4c709d134c605180a10106283c07f8369023534be5378083141e02ec07f8c8f1a5534b62e68a669a57173c5434d29859a1e42690c6f71a42299a693c7cf151534963b286de9a470dd41a34d2180c2017c35d876314fe1aac05380a50f5e1d946614d1f97ae1b12482c6ab0d89216e42d89049a3b254c3624d1b974633fa68cc2f706712e8e5d189569a2f0dac1904d158ac61e3a689c5630f2d344625886e49a1f17fc2d84d0d89061b0a685c58b108534261f683389a0f29dc30987e69a0b209c3fe4d03840a1b92680c6ab0e4e121c3614cff8e4a1fa267ec205067533ee17b87ba99f30e941904cf78d5633d638e86c299e700344548845934e2112439c873010133c6177833899df0e041254ce5814a028c1ae835319ca298a676c3a7086533ae1ae82f1074e0c4a432c86500b52e965d2899a99d3101c22e4bbd890a1b0a421c8431779339e39287e699cb296c671c40d08bd33861dd87ea99bf121466cc6c3174a255a66ac24f04a617bc2f68127025a13e427a8bba99a730ac362491f934a247a1f2c4750a3e129a1f1c3e500d20f8a19fc1bd067e0c9261cc3db1871333629385230da1332e1b68342998314b403786390ec504ce09985fc996f14a42504cad8a52129a653c05f00c2029c3b187b299270bbc1788acb0fb62b8a316c62f0c5915be3bd856f0f61321e1c281a7023131ce1eb832298db198434e48b58456215e45a885718c3267c3df4c5f8f660abc3d44bf1841a091a4ddc20f068d256633088d1897e171a442c88511a1255634a8118923712742d9488590a6177e4cc87be844b0e0c3e2400193fa08940008331869a1f1a000c22513fa00040768cd306b6272437986f913e227e4651895710aa26bc5d88a01101a2812076c34d0f9100064e6822513fa0004669834d0f9203944e189bb00520094011842701da274462a8bff03fe0cc44fc85df13920b3411488b110a6255460989dd009a045c06f85cd13c1177e6188c5f13ba17444f643318df2246a076c33106aa27243798c3113e2277435484b11946) (ReplayFast.packedGroup 6 0xac2444565813e1592024c0250091159e04f8566819b009c0664e6d8de21f22712c27f1c4932f61be8cbc9ccb02947324e0f86f2383a657c045195d32de0198cb6995b00cc65644c7808a131a262c0450989130e02284c2894b00cc252404d807e01322bdc0a70af515fe053857e8afb029c2be40e3805e038a174c0a505d10b9e05282e685db02941764be784ce2f9a10bc043042d03fe02080fe894300cc25042eb814a0baa0fec03103f906a605181a88433010c10c421580860852253c033094d128e01984a2895300cc25441fb806207ea0fbc03103ed07e601881f883eb00c40fa45058a3e1412735cddf1bb50f9601983e49cd31aa435986b5108300340ec8841134a2282733c7b705f2075c3624e6584fa0baa731c5d11625300e0d386a6931726b44c58c029cc306842304e5f8aaa151c3d84e5d8f5615243d94e5b809613ba4b8c98312e13966025811a91a72674469496d935a25b272bc15308b5395624d86d89ca726ac4cc4e518b122c9a3a1c7430e8a01ba727c1a708bd39360d3845a90e321c40404e4b8c2e39261e187ea854b0a9415183369c8f053418a486d80b6252c4364e458baa2c9a633c99d06a6319a721c1630d3d390638d86d69c7f1c7c3f44e3d962617745954e3b8c0a2ca271cc7ab0a4e1ec26f9cdf30f1d38de072833a9c6b1bcc3e44e338d522cb2422c845001938c63028d5490cf0b3c02d8867119138be02d848910d224364ca890c9c5b0a5c14a83369c57030c18a4e29834e2e02703c1c51c0d389e37e8b809c4b06fc0fd4e2380960462710c6050fcd387e02584f09c3b012c12449ab935a26ac3f44e1b840e1ad43704e198ae61a7a47bc76b0eda020447b83fc9c2f1f7c5974e1588f21b1a709c1c50625384638f8b2e9c1f07c465e4e0d874a1162705c4bd0b81382615e8e0783fe0902702c04b190d380e23c855909d138063ed8b369bff1bcc3e24dfd8e5e1fa26b7c72f1be9257e6b7895e8f971bf43e54dfb8dfa1f226fcc589165137de41985790f6137d63c88df38fd237c6625897c9957126c368475d8ea232aa3adc75b00da1d72488c9a51221258e4ce89630dc110860c4818d0b85107e210808f083d37be5ea83129bdb18f431d806e8c7318dc31c806e9bd7113c220834287c301ac03683e09bcf0ddc07b8de7023237a627085c49bcf056c0d481830b8537960c684229bc7158c3b3871f0f1d30963df8c250dc9378620580f30689377e3ec8ddd8fc22bea6edcb551bb31f6c5764dd795e60eac5844be197c200cc36a4dd586aa374e17b83ed066d37462eb8ae89b9f262c3dd4bd38d622f4a6e6c1e50da532460218c909b970b6c3be87b09b9300bc01985ae9b8f175c57e4dc595d2370e57385d715dd2fa617882ef15952f2e2428bcb17d137060e98dc11aa1310e25887bb18861b7a438c9a510e12f2e5e5898e9b8330ac189450588ea1412668c6df19a21b0a6dfc02f006616c26dec2cb0f2d36ee17883129b7320543e14db78e361f9a6dac2cd0f2d36ce2ff8c529acf359c36f4933933a24ca4abc99d12ad36c640c87c69b5f20bc6454dad85de33841a78dae923b267448e4c719b5a2a3a42ec3eb10b9236663888d89b5f26bc46e833891c7241c4714dad8fb201826d5c0f714b536a60f882409b4f1aa43978bbc9b4b03dc2e14da38fb22a3a6d0c5d914d5355e2d48112933712ac2e04061827e029c051805d00c217fc6c98a8b0c8a1a944cd8a8f102e207c3ed8a8714c6297c6ab8d9f98d2314a6b6c49d172934ee6b68d3b14b536762208320994f0fac1a1499b827e029c051805d00c2364c32286a50c8e2a2c2ff8a8f102e207c3ed8a8714c6297c62989af133a266c3df835d194d366e3788c069b2f177453b4d938f9e2a3a6c8c80d151d26064c18980994f329c52b4d8f8dda32826c5c6eb0f6536262588c9a9b031c744824d7f8dda1eca43ac8750101253e4a8894e9aab1c7c3f34c9997b21c525dbcc6919c1262606185ae90bb039419c485986ae35ea42ac72f0d8520262ff8d7a827f216464c8a87066635fc52b8d8b1b022a2c6c48a63077604fc52d8c99150e355453785ff18a60bc44d7885511a6202453b868d10a70ddc3e34809814602842e88a6706ee1f2408d86fd0186294c1ad8314827f3624531885919322a1c6c08a8b1aaa29bc2ff80a3014204fc3468a770ba2299c1998a5707760bbc1a787eb135e21544698313062a030c2d7811b093a0e2c53d81d314a50cce05180a1070635aa09fc5ff0c9621646aa8a6f1b022a2c64c8a871b12298c4048a830f861f1c1a68cdb0716295c52983bb05de0b341998a670ba229dc30f8a730fd626a44d589af10ba214c42a8941131223fc469843108720c4c18a85891416270c04b85ef0bda1eec0b9846f036604fc055800d176e0662199c6f114f6081439781d30fe2089c19989aa9b1335fc64c8a871b0f20646c1c3890f8d348638d86d29933216464c8a631a4234ce05180a101be0dec08d4d2194ae360c64c8a631afe17fc6c08a8b1a42266442989ab1af2297c20380a501461a34699845c9b0735fc6aa808701061f6433a4d7987621faa690cd5514de35fc3df834d19ca1a346c94c99993226ac42989991a42295c698c35d0f7d348664c89ab10a626646aa88590f7e329e1ab8d2b14b603bc06f8d30993336045458d7f0bfe))) (q (ReplayFast.packedGroup 6 0x25f477f8b250dee2de438e87671a521b84588820506e22b8a77fc7c7069a2a345268a051dfe257446b89bf1e03360c5884eff83a60bc43558efd12c21b1436384790b5e16ac06185ff062e233c44f8d2d099a1b7c37287710e1608042f8876f1dd13bf66418c890d8e356418b4efb85e22dac55681d306be1efc4cc8c8319120c5c76080c30d56354c3634ef78bba2c5a775c6b71dcb163c46647599dd6281c5be8b61151e2dfc56487590bba3bdc592475996fa2ab41af87bf133232241788a8f140e3bec24e85af1dca030c6f683170eb22f3a77dcb7d1df317745924ef7893a16ac6f687590da13bd60e286d283eb1b54368828b03e93bce16684309de30dbc777c0f706890eb61d68eed839e0c4a488c91112153bae56487c30dd61f1c5568ebd96f20ddc1c48ae31d7a2c42774c5910b1e04ac5d44ee7859a1e52772c5ad0b56030c3658315074a1ff2771c8eb128a33541cd4ee18bae2c52731ce631656173458c4e638b96398a765cecb1daa2d845a385d11dba2c9276fc6eb0da53b7637887c29db70b341ad84309db30e243e64ed78262033c440888c9dab2df45b085d3168d3b4e24e8b249d973b2c5b54ecf8d622d8a765cecb1d9e2d7c5bd8ed18ba62d12767cb4714463b3c5aa82f10b1234b44cb8b7d155a0d7c3df4ecf9d9e1aac2e987d116dd3b3e1788aa116922d742c4835f0f7e1f444cc8b590d562332765cb471d962d52766c0cf1096220a765cac90b122ab4764c2f11b062c44763c9bf119e0b1e3548d2c84f707441d482c7049e09ea762c12d17753b0e44088689d831f445b94ebf96ae2cf43268b4a94e729cc00c8015002e242275ec3a71d770b344d64eb9891600344874eb7966a2d7c2e58b4492d7227c4b58cd50e293ad65778ae90b962baa13dc72904f53ace7568b369d6314ec5d34eaf911221d2756cb470b962d82755c6a911993aa655d864d15713a9e753836106ba2a42753ca9706be2aca752c7bf1d473a8c1ac835f155d3a8e5488353152526fe1d389be9d432d845a3864d16a93a7e17b83369d3b16bc23985c49d372d743028b509d3319c433980189d2f151c2a884ee9d2b0fb41d584309d272a842e98a9c9d2315842ae88729d1f2bcc58483ed07393a3659f8b410ece1c52745c0e107aa0c8a744cadb0e4a2b62743caa10bba2a62742cb610c0a2d52741c75d00de127c36b4e8180ce018c3228dbe9cff011402085c49cfb15442634e7b96b218145a64e759cea39e65b9872516d539de3b387129ceb2dcc7328b6a9ccf1aa439286c29ccb1aac3614a3b94762db43928b649aef2dac5568d7715c53896018802f0649373e04680890cf1293e24c84e89497123c2744a47831603fa521c76716b128fe050804c94771c7c3978b62946f2d5c3028b4a94672b645078aae945f16bc0b185aa945703ec1a24a2792a2174c4c84a038036280a511cabd1572174c5624a1f87621cbc5078a1b993a1fa250bc06b026d16ee2dd833a94270ddc5574a0f83a62fea506c37715b1280e06c89eb864a0c8c14481f6937f0bc41ad81d3062526de1f68355086126b617b83ed06aa081419b89a798ee10c24d2c1d117e526761778e66804327ec010499193ce26424c7c9e3131d26364ed898c9307274c4c14977940625da4a8c9ef12a1252e4ff894a928f281c4a3494393ee250a4a0c9df128124f64e7893c924f27cc49349219396248248bc9d7122d24264f58908812b271c04a4907938e241a47dc9c511f500fe016803e806b26f401a4995806238924c9c2a91cc90136016804c8093026401b8048812b26fc04a40198032025200bc0170129005600a80948043290c0104991945e00824c7ca2b0041263651180209307286c0104977949600824a8ca370041252e5238020928f293c0104943947e00824a0ca27004124f650b8020924f28ec01049219426008248bca1f004124265198020920f283c01048fb941a0082045c08b004102260448020808b011401040438086008201fc03f004100d601a8020811b023401040418082008202dc8fb00b5003647d800c909b252c42648f39296245a040c9770101213e4bb884e909725dc4254849932a2122452c995114922264ca8888910326544404863932a218a476c9a7124122ee4d388ba9147269c451487f934e21fa474c9a511e522e64d288b890f7267443d48cd935a373a462c9ad1285230e4d688e890df26dc437489f936e25020ddc907037505ee483817a913b241c476415192a2054205cc951017122564a889469127254449e451b9306146a238c98308e10a9e4c182a684f7260c13d47bb93261eea448c9910f7521ee4c687ba90ef263c3dd451b924e146a238c90908e10c064668300854f2314153427b918609ea0ddc89f037521be44e81ba82f722540bd415191260542435c89102a102e643d80b8810321dc040405b90de016a434c86900b5213e435805a801b213c006484d909a0032425c84b00192126424800c99a31aa46684bab80762eaa734c0291cd130963548c249ce71d9c6624e7187161f2a737c38b1c4537861b78de099cb0d3467240eb807203aa169c09d05a50b4604e82d0832f026c0cb419981360662067c027019d0b3e04e82ce83bb00a40ee41d78052075a0efc02903bd076e01481da83b300a40ec420b8076082a25cc03d0971122e015848a8913) (q (ReplayFast.packedGroup 6 0x10e47818431008e0a845718191032a1a1469c8797168e1cc43998bc102f111be5b083ef155a2094588882116f20b341ad83a708de322447f8683087111be5b083ef155a2094588882116f20b341ad83a705e20c546dd80c30d02013448088dd123a1a1c2378b368d0f192c5568f1f0b5e3a8423c849d0b82170c59284ab01ca13641108da51eed0fbe5568825162220845bc82cd06b60e9c5468a0507de2dac0e989bf11aa32244c08c5111fe08bc4db84391e06011c5718191032a34e45a386870ba21e5c02487310e66218c43448fd8bae2c921f7c3ef166e2ab44128b1110422de416683a708df175c5928e6d06ee26b457143ef955a2094588882116f20b341ad83a707de322447f89b708723c0c57181911cda28fc59281190ba203dc5a343ef955a2094588882116f20b341ad83a7151a293450282f1062a36ec06181c71e3e2d542d685ff009a23fc47e8903118623144a7846f032a049c0628f910d120e742c7855d07de0fc45d4446f86b60e9c6dd81c705e20c542c98a4d140a3dc4237404d955a2a3c21c8f030322046c736804c88df0d6c1d38dbb038e0bc418a889f1a5a17bc2f6812d08de3b327b8c593149a28142c8858f1d993c9e2e88b248fe72d845be87f31e0b176459b47f98d6e21223f9cb7f0fe61fe43258b7d155a0d7c3df899717660bc43e98ea11b4a2f1c57147f996fa2ab41af87bf133232245bf8593149a281417887f916d6074c7938317075e1f4c5aa8f051dfa04b435686af1d991fe6556835f0f7e26646448b6105e202c47b887f90bba2c9424e85af01863efe5e783169ee33dc45b04f0b893a3be2769c0a901d51fce5be87f30c962ab41af87bf132e2ecc5bf82f10fa63a846d28ae3040a3c2c19d47f3955a0d7c3df899919122d8417887f31e4e0c547698b6a8fe72ab41af87bf13322dfc5b082f101620e542ee8b251e0a2dac3f98f549e0b32240e9831701863c7c7828b549f7b1f4c5aa4f5f81ba16b20dcc1b91ebd3eee1b887c89f73312c46d4fb78da61b5c37884a0993b32746bc4fb58dee1f227d9cc9d06293ec616487370f213ebe39a878e9f5b174458b4fab8c0a35e2748c09f1d213ea62e88b1e9f4f0ddc3e44fa5922612e27d1c5630f293e862e88b449db70e9c76d4f9f8ba22c027cec5450afd3e6e60e8b689f331d043684f979172095a7cac0f71dde112c08c4f918c0e3e427c9cb6f0d562d9a7c8c1270bdd065e27e85f48103065c040889a9f1f084c1a14e4785e20ebc7234f8d8bb22b427c5c7bf132e2ecc7834f89838e0c5a058c0b115913d3e1d987e904da0e6a75ec73b13492ed61028bb50f7d1d6652b80150032005c49e40b18eb202c45568f4f155a3a146bc89af18ea234c5078b6b0f7e3af45be4f87989635e27c2c85315a938ee3098e3a9f0712742d74f8182be046a7bfc4fd124a016c504800c9e5b0ddc7364f1b8c0a3c066348d7881632ab47a78f1b155a2a345028b610bc60bc43ac83b11e023cb47b98b7d1efe233c46b8bb311ce26d41ce839b1af21fa41368615109e223c058833910a62b8a058c171016204c27bfcb371ee62df479682f107620c547be89af13522374473839d0156033c429887d15c6222c19c817102613df61d882f1062a030c7bdcd791ef317fc2d64f019e362d8478087589eef0cec5714f01955a3dcc7808b7c8ca70a5c116417982f2194c5d34f0190a62b8c1f68f009eeb17445a34f73966e0bc41d88f2716d63dcc4d788d3062a3b4e06185dd1da616ba7b9c3b11e4e2dac59b8d790bfe3dc62ee8f5516493dbe30e884f12913db60a68f6b910a0c527b4c01712413d9e00b894a9e5b0bc41d88e4b135e26a446988e71e593b0e76180ce9ecb174c7778a9c9ec71cbc5f98ba30fd13d861b88e6c9ebf1c4412b4f5d9b0628827adc49d0db13d6607b81169eaf16b45994f55893a16aa1d6cdbb075a3d4e0e38bba9ea3125c2d54f1b8eb22d845568f1b1e9f0d7c1ad8f0116f93c6e3098d79135e234c2ec8a0f1e362df27a6c96510ed350e3548d429e97176455e4f4990e2225e44b81989e8f16142c388449e8b22c41134f438b022d1a7a0cb1107da2b8a68ecd2d1a393cfe04c809d045d3cf614c82a3044d3abe75780ea9ac7296c6b18a6e917f04c445f82569e771aac59f4f398b0a1adc43d4f37874e064c2194f358b0221ea799c2f1075e3cc606583149e5f006400a80429e5b0c540a0839c9e571d2c36b4f298e6215843c74f2783a622146dd4f2583a61b22791c8d31e430c5406185ac8eb31d643e98b7e9e3f18a42d6475995921d645b04ec98d661ad45d447598eb22cdc5aa8ec91e3b17645be4ec9966e160c5568ec91e373af45b54f1988e6172275ec7c30f8e1bac75e4f178bb22ca278ac35f075b0bc41d6459f862e1ed42cf86c6988b31144df4f138b0a161c4214f1181ee0452787c33915253c363e88b589e1703942e14f098b222122783c2051d3d3c166448317018623142d68efd0bfe1ed42f7473f8e7e016c4ba4eff843a3a7a77dcea70f7d3b2e0e98efc8eb31d647658b7f16aa2b2477d864b1d820bc45b58aad03a61aac77f8b7d0f8e17041a684ab1dfa25843e383771aed3bfe5b586ab05e22ab40e9835f0f7e3bf44cc4efb95922dfc5568b6b1df62df477f8ec09e0726dc1bb8ae29dff1f1c1a687c305e2074c3558efd12c2) (ReplayFast.packedGroup 6 0x443c089f70efa008415b876500ca00cc03380310f9e1f643b089090dae27cc26585832139132e3ed89d705ee003c0088013099642e44a5409580ca00cc0338031012a1dec3bf87930f9e277a7e5c5db0bba3f2c4f750bb869a0d4c626ce25139d277e3b086d68f2702543bf89f700220864009800f0ef600842a985550eca274c4f990bd13fe42ec265c8190e3a1ac401680310fb6275c17b90b710f6233481989cb12fe258462683870dbe1bf412089df057a132c3c950bd812a1dfc4fb80130022003c3bd802113e6274c10c85530aaa1d9485d87db13ae0bdc85c50bb8026004400787d9121216242e08990a1731c74358802d006221ec69690b712fe265c4e587910f7e0af41a68240a16f1d9c3588d469e6f0fc479b4147886e051c21850b5842210241a450b3834e289a83bc033006241da858c1d5076e0c4a857c5af131d42b66df898ea157176484e50a98b362332853c35f03a61aac362895312ba34b446b8599062d42963f48976a14715e427850a183a6347e68f87bea13f422c4c8509d9b92263a84dc8a103ad4266031802f005a046c08b909781ea06a2356c6ad0d5e210a175c065005a00c4123824b05560baa84ac1d3185d424e1668205204a1b82848c38b0f8d423e1028226a11b205c5034d859b0a25f2845c02f005a3d62844c1910d3d286e50d8314936f0b344db50879062322a842c11b022e05fc0d4508389da3e742785081840a248283fc72f004141f64be8c4b0fe141ee0659079890e12045dd50778e361cbc36b89f2a0eb34b44d45073901a1f1a838c183035141be39d83bd0fe141b60ea8904a0d71d2c3a4806ea0d30814359833b01ce2122833c38320cb037c191476380d601a43b15063896a12dc5d443df87ba0f7c037506192c21b9282fc3ed20a20ce282ec87b20b726bc3f450598af213ba82bc473098d41564d789570d85414e2c4887aa0a3233446d504f83a62ab2826c2ef0d5235446e0820512a60eec5fb8bb30dc20cec825c33702ee23da824c3ab1d75411e3c78c230f7d41160be869e85370a6c0da8254a08707c4369504187760d6c0e9903aa07f34a481ecc8312f93f663558fd91b013c7e3f487e7077e0ef42888f1ea077255c46990398d8a40de3db8312a06b142c24450339fb21b0a818c1f10e961d24190832502c201ba4a8ca77002e00544a8502f8d5e0bcc43d4bb9839a2ee2816c3c10e761fa2815c6af05e62332814c36b0685409e268878ea04b257c3c8502386720a8419d4c578b5a16bc0b28c5697d73a2c5f55021809613b25dfc6b1177d407e00b8019008140760d3811a98131bb4604849d005a16cc36c86350eb93df66258c891ef9406e17883b11e4131b62b88c6ca0331f7428285fca02f171480ac551195d404e2a98caea02311e42d5500f8aee1a9a806c1a706de046a805c98b0bbd40262c185eea00f0b8c3d74c098af23022802c5cf15392f565ea8314a00706bc1348256a0033fac18c4fd59faa26c27ffc6591b493ff60d981d89ff7255c5f94ff9838a34827fbc29f174d3ce64188c0c908f3ce435c88469feb1cbc3c74ff38b460c52788c1a71e213dee6258f7a9fe326a444f85ec9fdf22744da4fed8d6621ea7f5c12d024e033a788c36f1e213fa608086a09fcf137423984a29fcb187c2d64fe38d421a9c2a3857c9fc3208c4294fdf9062360a6c0c1d31b013f7633286611e5d3f6e2e78a9a9fb32f2443b4fd7834e1a827eac9810f1d3f4e0e9822a9fa32c742ed8b2e989f1d5c6274fcf890a33da7e6cf3f03a629e27e2c747006200cc36b413f827e3f127e5c02f0066278c31985b2827f028c053813f0d4d3f262ed8b309f8f069c69f4fc58146029c3524fc38c6616b27e0c85f00913e5643088c91ef301247bbc22f04560a541694f738b06262a7b8c5cf16613c7e2b2805b125d3c0e1af85de9dff0d7c1ad8b0c98fb18cc7aa49ad937e2d2a026c04d1591087e10f84308c2f185c1da87ea923b0ecc481c7370fd119fe13b87e887df1ad410086e082f311d428f84a28163177455a404d81622ab40bc83b107de2df4026835b162220bc5bc867f16d61cbc3f489af12ae354233fcaad07de2df4026834d1cda28fc33f47f38bae2d8233fcb6106b62c441a88ae3069a39b459285d11f2a2d1a026caad16c201345b581d3141e235446b8bc9136a35e42ff8613166e16ac26cc4791839013655683ef16fa0ec45478b61140e013446b89b51af21fa42ff8e850c261c6c59b85ad0b56125c24f80d501ba251c03781e90da61bac5bc871f04431f745b9404d955a0fbc5be83b116c20bc45fd83150186088459b86131af226bc4da88dd10b6175c5928e6d07120ddc0268b1084430ec4178831501862fec0e28aad07de2df45b0846f164a1fcc32586810cfe17442d78d79168e11e44d78da50b86237448e85c115c60394255833b044213623f9caad07de2df45fd81c507620bc418a80c308de28fc3f187f3162220ec3758f791af21f244d789b506ee237442d804d95c601341f68efe8fe70fbc5be8bfb038a0ec41788315018611bc5928b61105e2de42b18f791af20e2408d89b30d0f06444a7868888df1bc463e43ef96c20d7c2ec8f7282f32ab45468a4d140a2d840588b7f0fe620944108b1116f20e9c1ad82cd07de11bc5b581d3137e2354644898118a223fc1178227136e)))) (q (q (ReplayFast.packedGroup 6 0x184c71749e38baa2502281c51f0a05276e0ab8136939f0b7c12049cb82b611724d2c7cf0faa1092490c35305de37bc3df47f186f236a2175c3bb0fe1018e2438481177100b65f989a5005900c61018f3d0dc100be0e8802d83922eea011c1cd05e60c5a009c93d0689004607e8344801f018c00789cf06d23134007c0130022003c011834d005a27fc6e489e3213e30244a089ef2172276c1ad89cb21461bf4175402d869a018c017802d00260044007835d06be26344e58f591f95008e01889f300260044007908d129642fc03185cf1322422c1b9892103a600b42ec89ef1f8e276c3df89991906008c2d28c1ca11b42fc604908d13dd302603180130022003c2e5899106ee3022846d0a52119427e03180130022003c2e6909ea11b42343e350a586ee018a84ec6f917f9327664e8bfa8f371e6c351507790461f0a7f9c3b703aa0c6a4e2c5ff19c1008e01889f303a6320c6448d51183a0c6c18b82790772008a4dec3a705e23702011c03113e627140118517090226f44324fc581fa0d2a776c19f08bd26f64de802305ea0bcc42144eb8ab213aa720c4ab1849302684580628f8b20643e24a078d661ad442449f786de03dc64a493d856a0852018c031127a27dc4ff49fb86ee0d0a4fbc06310a62034503406592be1e52019c371186900c6503893d13fe00cc01880651fe627ea032c78b006600c403286d680cf0b341dd8df480cb019403389e78fae1d824efc7e9138f312c47f493d806600c472080130022003c776892120ee1efc4cf89811332312c4e389db13be0084166893d0f221d9c4a18fc5214924f64e389db002600440078eed1242277c01082cd20ee00bc01883a5064e24f41dd87bf12ee267c7e2898113ed277e4e389db002600440078eed124241dc019802f00621b5c38d874d12ee1efc4cc8c4b0fd22ebc1d28327139d271e4ef89fb138e00bc0098011001e00c484e89e7144e17542e789411812263a84ec06306de422a4efd09d002600440078eed124241dc4ef893d0f7e267c4b289811332322462580330062430437386df0f6e1ac436b89430e363f143c88977043a42b43f350c1802600440078eed124241dc0198031218212ac019802d00260044007855909a213a44a050c19c82411a83bc34d06be3132776c0130022003c7769077131942be0cf869ea13b004c008800f0ece250c3eb8a0693ef27dc84cc7670f2141de031836d21163f2e0098011001e43145134eed80c60dcc01980311dda1bbc36a4eed8022003c0099099127a109c1ae8eed12ee0eec01090771ca61efa776c0130022003c7768fcb05d61bd44a0509980c600bc018908186ce0c92776c74d2181274e454820a85430a844e94e25836e06b418949d3852a10c204ac2fb0b0e2332031ca0700c6003c008801313a60bdc857406380260044007806313a602544ed83ed122e1f6c50340639dda018c4e7834d1c493bb603189cf005e00c477688e313461efc4ff838306493fce37586d49ddb274c19b8063139e274c01780130022003c018832506fe4202740c60b0fd536fe1668fa2948f0edc776433584de10c2031c00f0026004484e806313ce291c2e589ee80c70254523833501ea018c017802d022641c42e14335866a281a62cc8a503b10cd604a8a4700c606a44f789d305de276c1a7802f005a004c008800f0f9e1f64740897713c60eec30990cd18b233844ff89af136a234c46e885b2132044c189843107160394490821d0669291e50390cd13a60bbc04a89db069e003c008801321a225dc1dd8a471322281c61f80e5067236b446d85ff191236fc7f989e2974b2e9447f50d18f9e281a523ca070f9e281c0098011001e25dc52390cd812a276c86689d2948f02544ed83bb21aa281c40b80130022003c2da90d1071624846e489d305de0d3c017802d21ae10cc0c8811301ca291c6d690d98bfe1a8286bc3bb0026019c018890111fe234c6258313175e074c38d8fb713e543566e489e30026004400785cf1295434e177834f07ea03a419c4f53839e3d4a798c3b91e6133b61a783ed19d9428e019802d0df6428a868c02f005a003c08b811b219f05fc07f50cd801e004c00883ed215d432e1d389770faa245a864c9af19c1431e39c8f250a2a1f9a856d0ad062d240e1e08902a18b0e1485c50c38e3635a2860c03300621bbc36c48ef878e213c47750bf8022003c009909ca17b20946c150bb8c321f9a856c0130022003c2ff85a3215942e6017802d2039025604a8a0693bf00bc018837b0649275e192843b064d1ffe23384fa8997238c19d4095802600440078d871296025462c89ee812b003c0088013012a361c4a586630ffd025604a89d30026004400784cb0f9e25da3ffc7ff13cd132e4eb89ef0fc6277c03180670fb2069c26550ab87122fba4ebc9df13ae31660098011001e42aa4efc011001e004c4ef893d103e204c40c8977129642ec3df899918963164857c7db122d31664f780130022003c2ec8d79131e17fc6df49df805e00c4192832713be10ec40543c5909e23bc1e249df805e00c4192844f064d1ffe019802f0026004400785cf215d02563e787ff0fb202544f78e8113c617644ebcd8313fd02563ec8063100e1ffc3e7809500ce067c265c6a11b92191a04ac9d309960252484c96518c11e4e102835918b21efa265c013001e) (q (ReplayFast.packedGroup 6 0x1fa43f383b10c0a297c3f08a728997132c4b443338666294a633c8190f850cce638805d14f60214041808706661d646338a830dd634ec5318baf07760d6c4d788d30f920ddc52d85ad05de43d269dc82f1db1319e043808501060ccc3ac805d14f6366c533806114ee158c6338ce594c6361c5474c679b6a25f441fcc4b175d017602e89af12ae34ec6338c712235017604380850106017469d83330eb22a3c6728819107e298a69dca8f00ba33944068a8b18ce018453b8a6b1a760e0c3e48d8514a61bf45338cdf8d52337a6c2c05d151e33944068a8b00c229dc535861318ce361402e8a8f19ca206453188151506319c694876714ff1f5c53f4d3b951e0174672880d1516018453b8a6b0c2620645318c67010a020c043875921da0bac1c589af2082294a672c087010a020c67287591b262a2c633805d18e234ec4298d830f8e296c2d68a63069a0bbc06183bb143534ee6c98a8b00ba021c042808319ca1d64633806114ee29ac8768613069a0e241c58a6314a60eec17581d3207626ba672ccdb00b9319e5478c671b2a349a633c05d151e203440a90e11515287e1d58541138e26da4f9c35103a63c946158dba907f203440a8a8b17622a0a02eca8f0f9e017228bc3150186044a02fd0cd14d5017667280611416025c0428083010e2a2c28b878b0e5e20fc894875900ba0d341c2836f14a6296c50f89f280bb339403085170f1620fc545872f151e0294051805d080e115c1d28e531a7501760438085010644a43ac8ce500c2145c3c5883f15161cbc5438a8f014a028c02f805d14be0fa41d884570fd210344d78c6714b544a682d8a86a24f03dc64f4517950e416c28b50d181be16c228bca8b010a020c0438759150643448938a8f19ca207453183bb0e4a2a3c6728a83103a298c543835d00c229dc2e985dd14de299c37d8a5303a6248428b8a5aa1a34344893ca8f19ca20745318a87010a020c0438d2b1332312c82d90d5975e1d62868ca8f014e029438d872521aa1eb2672ca871b26339482dc06114ee176463890c114d533965458d95010a020c043875919ca298c1dd8e531a5533a61dd904120b531865e48c6099cb2a3c043808501061d646728a8b21a20e145298ce90bbd434605280a300be0174868846099d332246258d95151e283c67487e8a24b083c1a151238036038a890c0a30142046a68cc3ed1a31447e1bf80df1cb13656547872f1b2a2a0a88ec72f13e50a5e2198439052e0b4288dc6a9223340443614ce994be0e94674511787021f1a88ac01f094d444e177833aa2231214887c61319b1443635781ad0d8933ce679820aa21710346654d3b950e018453b85d90f7e174c5358d3b14dd438e54390cd80c2438a7f9c82f18fd1cfe37c87c88a2f03dc69589991912320c35480a30142025c04280831386021c0898119219a030c1b987591fe6294c0e990a1183a0c6c28b83b907761cfa884c8610091441e35486e09a57018453b87bf0ba634aa882c7250d5633fc36283a5038a0c82881c60519cd44060de81f6a1ff0d843df50fd8e6621924b1c20512c543ee1258249037a07ea87cc6fd21ef0e2c3e44bcf8e362f3a09fc1490865018609f8061014e028c34f8801151d43d6061831501be295a874c3bb05de0c52030d0e914d6187c03050f3877e43c630d87eaa1d343a454750ef88f2169a876c0a30142017408d81190176038a5f5c2c517d543ae39b82cb0f2143a609f8817150e173c05380a314de31c4331869ea1cf15943cb50e583d60c9a2a0c3ab0fd114d629a85410f1d36ae38d8d289a570d5c6958dab14dd438e2ec8a7684e709cc2184237869608dc1a247f18e4a1b12088c0a501460284042834d022203bc52d821906b20d5c1a98a5314c61fc452b50e18e5e2a0a66cc72f19b1437e4e38432a1bb184c6aa50db9bc6184c4be8c4b1aa9435e2b184850f1e40f43614cdf8c26337a6cac0a7014a1c6c3928d94a1ab1dd453f4ce9814a028c6744dc186a23702868c45f080e0fa2866c0a301420da408c4f8985e63e22180c84b0601431608d8119017603fa860c0df0b5942fe36387b7062d415e277905709e142e6456820a84bf10041b28069215a05540ad83a308ae1f7c154825f064142b61b28322a14b0b943d54cd383a6334c4df50a38e3a1c4a2ddc7b90b75004e0098346a0d70c94190816120d5427e190908d879e0f44037508b864a0c8436986d502c214ac835c28d00dd41363f387eb0e6a0ed443250318a5a05940374f098b1e3c220a9c5fd0fc205f40a98136a03f255c46990370d8d3f762bc869c9a1b1ce4686498394b6005c00a801913053f2e2bc88330d4d1b2601580290d913d6602d89750e793cf635e90369e5f1efc5eb8cf69e0f0bbc1a783369d071d9c5604e7f95222abc5618ab31d762ac2717cf0715d52fae1658872801f003c5f543df801e0f7a6f7c00f1fb937b6007901e989f003c6274dcf801e41aa6e4c00f2061315e0078c569b53003c7974cc1801e3a0a045c00f011532060078dce8113003c0444041801e0102046c00f0119010e0078042989b003c73f4045801e011261cc00f1bd91d76007875c8c73003c31c4743801e1d0a604c00f19812f8e0078c809787003c61c462d801e18b25dcc00f17c527fe0078bc280df003c03749f386a241324f7cc4b119a1f9c72584690c2a) (ReplayFast.packedGroup 6 0x3bba8a4c28b064d3d9e02e80191ecd252e02e894b0ce619c400a494b80ba19cc33880171d32252a8a3c05d03e2410c36a852b20d545162e78b46a2870d5c3df514197ee2ecc681913f8f6e0cea89ec20515ad3e5e1ab8f96a2771a8435285250af93e5e7cb87bea273357c5e88338a11b0174846513780ba4194192800f226b0a240b283e6a2670a341458328a263271c2a0512f81b644b61bd83228f37184c67347998f321e6a7b4c05d00323da2895c05d0c6218d4037491780ba005c00a8019122d44a643f8886a243017424e8f550da21b54517852d051601ba87ac3871b622b22648c18519211e9635087a50d3d43b638f8ac0a1c712fc2e04e1d8df63872870cac51572288c2ea81a7156a012c86250d58b2e1b1a866ca63023142d61d58e80a14715743c750a1840a081c0eb506d877a0b2c2185063834e1a927cbc9a310b6265c5d989991186312c1d582f718a6150448e8e9f073a0e6c28c81430e3e219415081b51f2d416e37d87b285af0b5c3d750418822103c3ac503585c61182692c6a91a493d3623c8cd89e8f067c3504f25809a2ac2791c05d0d2606943a187ae91db08446654685816a04ba27dc1931d2105462428cd0818f184c67389b112e22f7c5ed89a9113e26044d7895713661c943558cd91a021b143c78791090206bc134855d05263a445d388bb11da3d1c4228be709f604b40638f91076a1a140a84e838aa2018273fcab105ee2aba684c34f1a1136a62c08da3a0ea1f9a6d0caf515e22a5452e8acb143a44726c8caf103a62a52519ca33152535761a7835b152535365598ab1075639fa67ec1890839339657a872f15e1324605f813698e3017400a8dec980f074c1994a8f8d521b0a545ce8315852a1e71d8b2b0c162d22541c0f101c6046a53dc5430a3a15fa53bc0f50b8529ae7a68d5e94cf08441a14a638352056c025811694b7017400b8019002a25da529c4c7148f13b42778523094d282e025824a93870adc02f49bd81fa170a02fc05d00bd263671d87e68f0b1ca4836478380ba055403746438f06024c3c2463f8c7e01ac321402f805200ba031c02900c5145e01e906283730d7c850408181360202088c6ab2145029e1ad89bc81470d6c52340a186da42d204bc4672069021e13681b8810b13b42a284f08107017400b801500322632030c05d1921017e00b8da880bb018453b805d14f6029c533805f0de20284543405f80be017453d80a714ce301c67e405f80ba29ec02f8a8b014e299c6c88edc80bf017c0438085010635743ac805d14f6018453b811107761c6c05186d314d60714309809714b6329419940a5935e1faa04bc1110e36028c535806114ee35340538a6700ba3cb453d405f80be3394543405f814e299c02e8a7b012e294c37a805e8147029c533805d194229ea04bc097014e299c02e8a7b00bf301c02f4097812e2a3a050cc711b41025e6d18087010a020c6ae875906be1efc4cb8bb31332322453180a5014602841b78a5b040a0bbc19d833701ca0fac04b8a8b102611741d28516812f017453d80a714ce1bb45418087010a020c6ae875906be018453b87bf132e2ecc5318da306de296c177820506760cdc0bb899f12ca26646448c4b1416025c4e181110e6e3c8c39a88f707de1e4c37386b31c96016c4348bc1123241a447a84b900fe0ff2791c087010a020c6ae875905e2029c533805d14f6018453b83b11af2176418a85ff14d6030c48d4e538ed63e926d1cd5d18e243b26cbc365081a0d0a638cc71014e299c02e8f5514f5365617b898a9b1703ec0094d5d814e299c02e8a7b20b62a1c53fc3831cd9241e1dd8333869e3572053c907150e29fc19980a7102a2a3a693c60518a529fe5478a7f1506349c38f8110814f017453d80a7014a362a6b1c819191534ee40687c29a0f105c1a14a6f81ee0da41a3433380ba29ec38d874d0665297e3b3878e920f01846cb4333951604461998a6f00c229dc0888a6b00ba29ec6ca8a8706fa358a199c11114d6018453b8d4d00c229dc0888a6b066629bc5318d07136a216c4838a53151e017453d87db14be34ec5418d9b8dd636e26b1c5d71cda299a537c11114de0d348764cfda1c629aa537cd95150e021c04280830eb20444535806114ee184c2e58a6f21da33f41c489af05d6298a683c11114d601846834cfd8b6a23744698d95150e021c04280830eb2044405180a11ac60bbc876838b0712294c53183bb062a030c08980e519f93656088805e9a9f0ec450d4d3b875626da199c5cb1ac504460888a870666017453d8cef8de643da483c05d14f61bcc05280a119dd044669d833300ba29ec6a781e5120e03540888d9b00ba29ec69d83331a9e079448380d52241353e0438085010636543ac806114ee0ccc02e8a7b014a02846d18e5304961bd46a74e53869a0e141b98a6314b61efc1dd82ef1332322487a4da3866644841a68d9b870a0dcc5318a5b010e02140418d950eb20bbc1dd8d9b135e31c47914d9b810e021404190d51b2b0ccc02e8a7b1b2707c46c2c0df1ae30dfc1924d3b80ba29ec24b8c710b5534ce1dd8d7099df07c46774d2b87621fa252bc379064109c613a8271044d0cce1998a8714a634ec52b8d851a5634cc5314d8580c229dc0428083010e266462587e70c0a368c5394d3b80c229dc0428083010e0d7c3df89991896))) (q (q (ReplayFast.packedGroup 6 0x49965568b7f16d62bec5b98b1116f20b343b383ab1add07f600b81c50fa63b3c932841f24d21bf40fe8c8b10622dac3638bc913622dfc59b8b730f362d82936c8330f5d49ae2ec8b56a4d32df4903d207166d49960e284091d9e498c3638b6aa4c71f4c5e489b11bbe2dfc73c8541162149765e4899f0f7e2df2336c01b026e17f400b82ad0572201432e866d0f5e497471381fca4bb078c66d8700a4b7007c25284a10d9e147c8c3d187236f06340c385fca30f005c03082b1038509863f082610fb2496c27284dd093a12643ee80910126109421180930b5a49748db865b230e49028dbc5ad24ba17048c3926524c61c028c3c20f06da46dc0f09186a4c73b544198fdca4bb493c07081e700dd05560aa8136a4b702443f080930fb21094211826124b61b3c24f924f24ba19ac32d926124bf1bcc920525d8fba024404984250846006c92e926324be499e37992659e72490292fc70722d2497c1b68347020616b2931c0930122108c37592610ae220cc35181530892153c3d75261971a2c845a185d116b9497e383916906da46de0e191b704814976048809324b9152e2a585c0a4bb3694212525b81221f8404987d90846007c00d8479094601ac28f8523026e17f43ee87d30cd6196c2aa8ed5245a110c92cc82f0f8d34465a38d11164949060268afa93e72da44f98b7699770bc465d49f399ee2dc227fc3b113e509863f080930122007c92086cf04c213fc2a585430a9a3edc3ec842324af17045c092558d3a112c34f5253822e04640ad80e2a4a31ac4370524b8d622cba922cb7b16ee2dc45558ae1247f1d9c3588792a27b44f45504261a4821b3c3f080930122007c3ec8425084648fc7db837100da1f7413081c3068201ac37886f3147e006c922832101c6045a91fc7e10fb248fc912924aa49f4624926c3650641491e00f84a122d2491a925c091003e006c3ee85fd0c8604dc03584a109ba138c2ab524989ba1702923c1c300da098291fc7e12482007c37684a10122006c91f5245887e0462920c7e10126024400f801b094e0f9403581370fb21094211924124871f6460685fd106219ac75952418fc202441f2801b003e129c91fc06b026e48942fe4443888e110c3d7523d86f6419291dcbd71ce948e65be9237a4122cda919d23316fd48d617388390f5d48ce5be8aad16d639e40dc8ac8a45b48b45bf5231870245da916d22d16f148be1c08320a45b2d845928b731cea40f46f1522b951a29345568b6b1592447457152298dce2c742588b3ea44f12c458f4ecf8d523b3a912c66b0cb62e02911c37f064148862ec8b5aa43f2cf45a08cf7167d48762ea8ab4a4372b3c56e8adb1bc62b5a90cc2ef216d2eae5d58336a42f061405f80fea42b1c743559032a42701ac03683e8a423046c71a8a3ea41f074c1ad822aa41b20cc831520b9212441a904c5d916c1481e2ec85cf16c219645a3520587ee0fe45d3520383e20de41945201840647fe3b886e0a373005c8dc500f9066403a8fec5230a521a9a535c6b114d547ee16c91f98812117a8fbc7770ef231c28fac06f231246428f9c5230af947c61ae91ef98d22ec28f6c08f01221e1a8f5c529231147a62bc86a4a3cf32bc2e051e58dde451a8f1c2ff1a5947865ca80df0b5a14a461c83df23bf07b419451dd81ea31c227dc4fb086d3b160938ec4a3b719cc338805e9e9305bc7a451d98e3e019a8ebcd810e3a40fa8eac3b11a56474e7f7839ca3a303dc8e7c36f069147361d88e3ea39708441a54e999d3208441a451c98d1a16aa8e3c2d9048147160798348a387106c7e251c1877610ca8dfc0fd08160d2a8dec57d0d4d46ee15687aea373005400c8946a36f0b7c13051b5881601841b2840918e20d1a8d9c8a510d146c61668df4a35f006400a8017132146b63be877b1bd946ae1b38a66a35301bc8d3c49f0b5546962be869ea347312c71051a185060ba28cfd12b0b5946760f58324a33710641a15199947e04628cbc1f320d61b5a8cac385034e04528c9c2ab05d132561b78c94a323036c191518f94de03dc7778de1231b2564030518b8c1617ca8c4c3d507a601ba8c3c0dd00dd32362188c8d0625461637e83750f91460e1078042a3031bdc6dc517f9b0230ac507517d850209828bdc19d083603cc0c751798c6a1d0a8bbc1e3064138be5698e2f153945d641887c6a2e707ac36b5171872e1c528b7c57118053e5e1f68f96a2db31a4610516b8d62454a8b4c20f0e0d459e34f87a78f4e1a828b2c3cd079601ba8b1c4f510e50e36190838d064d45863b38b40a2bf1aac67f87251931457654e8361160109ce13c8272866b09d419a503181aa16b202ec05d206141ae02e906aa13f017484f508b80ba422a007c05d001d0f7e02e83de9bdf01746f74ded80ba37b2627c05d189d373e02e8dce9b9301746e44c5780ba315a660c05d1981005e02e8016802b017400a401980ba006274cc05d1d31379e02e8de69873017461c475d80ba1d7231cc05d0c711d0e02e8742981301746044be380ba2f8a5e1c05d178518b602e862c977301745dc406f80ba01ba8adc1d517e609e41894d3986e634e231fc68d0c7d456602e862b0c4e01ba8abc32503c601028aac15d20c9454e178835d173d45461a181090695453e1b4913781be44da7dec7cf1f791fc635587f0a29b0a240fd514b86e6) (ReplayFast.packedGroup 6 0x17745b051759822109404985050d9e0fac2fe80bd13ae4b048ba92c50dea479a962d2490e0d4b06377866d95f62b8c17b866ca4ab04dc20487d91822110c36792550de2147c96092d7258a497a96bc3710642110442952c186e21b3c2fe80bd064a499a92ac13708121f6460881fd24aa4afc96052d58b9e263a960d2c51701495609b84090fb2304422192c125aa45d692a86f516fa39168ba8e45162549563838b8109c6495296ac6ed24c220cc34e85230ae2006425052c1982204dc0fe840924924b0496a451f8a3e11d425052c18b864b042e052d598e232bc2e452d396e62de48e68ac8a5072d6c5ac8ad7255e2a828dbd189064d04de3e98c110fb2108c0fe82ad0562110c3678137092e127c04585ad01b2035c1f1828f00dd04de09b8c110fb2108c22191b70dd61bcc3789283257b4af459b52d1963a4b362e68b3ea57b2c942e68b46a5070ad420f865925062ffc920528181ee0d1a931cb2116ba436c5ba51b78fb249a409b5031a28a2cda09bcc110fb2108c04985050bfa02f42d68136a0332dcc38f8b789823024428291b6826f1f6420f84430d9e07f42118093056a14142fe8137003a02fc1a38c1117da3edc5ff925f0f82148c34e4d3785e234da608c5c909ba130a09bc423012614142fe80bd0d9e022c0a9813708e6124424a8157064e17045f686eb234a497a19eca3f06792fb69508b36867b044c19e811a971330444ea44438fc2110a2fdc48f24c1110e3e985fb203207f43ec926308862e2421292bd206219645f688310f8e0e1c0aa84e30e052fb623c90e1091e022c5f69280a1c32d1c59285d516f940c680c8b89084a024c33c85ad259a11e49164c81a062022a5c4d0190812438496290e120324afc23c8ed506e216b4916848f0dfa2e2464052cb9b222ac295fc40925954386870928ba0324aec282854324a94386204901925863b541b892bb0b5a141423a8179011a1bf45c4c0bb0025110e93184431066360c80c87d9257e109415c92bd08860ab432c926310661ebc27186930e0a0ab423c8b7d142e0d34230928b17120d4c87052cf95c60d4c56452bf8886498c3ec901908124afc962c65b23714afe2fd9263088620cc80c8fdd02f24afc2fe527786ca27aa221d2630fb217ec80c81fd258a109404982b9055a4af495b84430f5e20bc80c8425012619e42d69277259b137424785c50176022a93bcecf055a0ad40498479195e1c142e281030482071493b52c5a4c61f6480c81fd08124b1496592c71da94b2e33592c98032005462652c5a58a4b1e4178c0ca58b406495484092587170c2e08c71258303ec2608044a4c71f6423c92629bbf0dd43e34cd39bbe2c445648e7919a62ab295fc0bd1fc940660489018a57b17ec049808f0a0a4aee2fe80bd0b594ae61bf8322a56f138c291857aa56b0f8c14745fb8fc217ea0fcc1f9051d4ace00a8020a563175c59d52af840a2efa5c9cb9315be0d3c5864b93970a2e4a955cf1d16c149765b98b7925262d1c592895317ee39ca921caff06ae2b428bac5cf0bb62c5250bd25d252517ee3e99175251e461c1f281fd0fb2490c0c385fb2522285c2ab92ab0dee190a955c5fb0fb2061c9558642a55b17645774a178032005450b84a6a55717043ec8423084a1bec49e92ab0aae1e7434e92a8a55731c43c48443068d490e3ec917507ca07f42fe818d084a108c9558371255a1bf4009924318e14ab68ba87d907ca17f40c684a50032196c94f52ab8fb206349128019002a263c62692a0a5531f6476a52a1968e173c5be4cf796d62dcc67b8b78a5032df49408ac882ab111c95440bd817a055292bc581216d45d63ec87d324ae4a8494c840922e94aa622286a6a2eb11e493986fd070e45d494f4cf596d22dc467a8b76a54f28ec3f452a596fe2c4473c929325472e8c2a052a1a4ae0ad415c87d9055a023c049928f07ca1bdc3d79291105e20b43e085fd083e0d1c07b8678a53f2dac59b8b2516fe39e466f8b60a4af461c3ec928f08f24a5c9349256a53b2cd42ec8b5ea537170476a529988f24a5e3ec87d324c7498c9495295966a173c5a252939cea2dfa948c4a50952007450b528f89c6148c254528d8fb249a2945c2ad0572462422085230f5d4a260a9869ea50f01ac03683e6a30f137423984a483fb1f840fe4261960e0eec55f41fd84c2406400b82b100c207f436781c2a03306340c3901883fb1f743ec8479230e07f437e86f70fa649f2942c2cd160d4a0e204833d10761f1a93ed265081249ca0fec1fd056a0ac40e187d908f249f2940cb6b16e62de457183531e5d49f693e85aca4ff069c862527d838a3b3c93bcb6b0d8e498c20480df24ed461e13085050fb2023c0fe801f0036128c0358523026e17f48c3927d038a1f4c6ef8b6b16e62dfc3f88725179226c467f8d2b074a419c564527d838a1f4c15682b90dfe1c143d781e316fa49ec32c8839081249da93dcb2524f317545a35275947649d45b452778fa6377c5be8ae316fe2b241d8892083fb1f840fe527596e21c745bb523b96fe48ec92d5273955a2dfc5b98b7915c639d4938c20512a62fdc5df526f953a43fc580525b955a43fc58841fd84c207f436791870fba1412336caad16fa2b241af8aad16fa2ed457141fd84c2496c271801f08f2129c1f291b700d6461c036801b026e17f43ee866d03f9)) (q (ReplayFast.packedGroup 6 0x96c37f84dd0b5a37b48a8927516d62bec5bc8b73168e2b8c17b8767242a16dc668518383da0c828a8c6590b8137b62718237230602ec41b80410d4e083c8a8425b978a1f6437f84dd093216b476a85c10b8a19bc3359305017637b410680dd00de078412d81c2a30708dc66580bb23052f163ec84a5230e2f14984865917d94c2694793090d3e069c41b4bc5a4d22f1298acad10bb22b5a989c70119231f7464853118cbe4c22986c3b107414c162e280bb18992f5e3df8bd718394a4e05e83269cff2fa473f4213868a0d0c020821318e138361bd811899231f4c3ec800f08f232449828659261a1bec7068ecf16d62bec5be8b4716fe4a4c73c8aad15c60bdc4a9820506b240cc987cbf7176616ec3724e0d88f2197c32d8e0ca477069c7e5523398e20d12706cecf23724a4c5e489b116fe2dcc5be8b6b246648ec67f836510660b74706530d8fb23244982865921c14c2e108837306854c163ec8c910bee4b1437d8ecf16fa48cc8609206970b2e145c98aaea5372b9c2ee8aeea19f046c50190cf022d2f565b58b7317aa2dfa648c7d9192214a497d8fe725354a668c4923c99234a643ec8c9110664c14984c4e30d39324664892491da932460bc84a30bfa01ac64885c324c14c1e9248b80a60b05e425184a50a464c0e2fe869f02fa4aea980c5fd1922170a97fc1d3158d4bf616e87aea5f7187c6564f8b95f22dec5558ae1161e0d641f68f8aa5f32cbc2ec8b58a5ef0fb458352f5a04a1fac6738dd6801f1f8400752f38cb6155a978c6eb0dee128a158c2b1055a0a3a977cacf25db177456b52eb95b20d4c55f52e996c217745be485596d62de442a8b7e9e773cec59e52e795b61c7c56e52e58e3e1d9c033400f8fba003a971c04d25c32bbc57385d115d54b7e6a68ac6a5bb2bdc6bc8ac4826f0d645da400f826e17dc0074dc3809a370a96dc62500dd4b6659185dd16bd4b4e32c841f0c91480e3f58b7e83f32b0c6aa8ac0801f003c3ec81f9092e124423989d697ff2ccc5a185cd1641275e2e092bc8bf317345a2441f82c60594193400f83f21b3c09b85290bfe17e430f85a90c521f645ff92d3001e107c4eb925e801f1274367800f067b1bcc0268af315f22bbc57a8ae724063552007c00f06794b4e30f849d25a63b4426192b49da3024476852d39b4a49825ffc7d9026e17e42d481f90c3e1b3c37786eb24822ffc4eb841e97ff187c9208529001e187c314849d17fe4ad62e0926097ff130c048854517fd4a2e5b78b7b16ba2c845ba91cd240737c46f14d3da312480a2fcc1f90d9e04dc2948cb71f6e139426e84e30dea1bb43ec85f90c462f122fcc52907d617e420f8d3d02c61924222866d088f46241904445888a111c3524d3d883e0fac4eb866c8bf314a42fc81630c9201bc945924f01c602ec0d38d3ca51720dc352818108460ad415882ad051e0f8c06981c3011517e62e086430a522e04312806f2516102420585f90aae46e2945c8370d4a0604211922505620ab495a527d903e418a933c2f7216d48961b4832483f31f740fc41878312061c060808899030e9c64051bb87620eac5594f8b95f22b845bd8f8b155540965788c53160d07e60fc85f7026d30468c4832897ff108c41c84a9857246ea0fcc7d9026e12a431485a90c3e14a42ff8479204a07e437b86fd244a0cf41be843ba3120c8a19ec41f1076323a0fcd025067a04dc29484a90fb218a48ac861f0bfe11e4251801f1822098c37c893d17fe0b8c41787c7191610ec0fc4bff8846107c0c48bff244b01345798af115f22f563928bd499a72dac6698b7ea04b12a43ec81370a523f9c2e0861f1da90cf609b85291fce12a431587d90b8218a48ac85a90c3e17fc23c8093011e0ae495b9025091e498419e8c11105e401a19ec41f03520cf43818ddf9076377a19ec6f90679409609b84a90c3e14a47f387d90b8218a425184e51daa1bdc37e9025083e360c20f808f0896111c862502588124992768c0930849320657c8ae1161e2ddc75d8aaa942f3b445af44a98fa604dc29484a909ca32b42ff84790fb232040c68a17003240949124a17942e1bdc37e927c942f2fb432c864902c6057c50b834d0235320623c81370a52461c25487d90bfe40942e087d90bfe320473c8bd4a2eb2cbc2e78b3ea04b1bdc608cc1116fd320659a8b450b9e2dea608d27517ab1f9c4d78957252504de3ee813693c742341934991a4562de2221cafb15921efc1788bd4826f1f8409b41fd859a1d9c38f902482ab278c4c841378fa604dc60884430d9e07f43ec9175092e127424f8c810dd6499c2128093011614142be84c325764a2c33c883102aa1f1a945c5ad01761712933c00f24cd32062219175092e1f6409b8c1103fa4a2c64051cd95ee2dbc5bd8b75239a2b1295fcb7d259e1efa945c49d18224a2c95f90e0a517102424e8c1125864a2a640cc810849003e1b2800f06414a2e9459260a4ab1c341cd51758fb204dc22186cf24aa45d437586f325a64b64920865924ad4b661be83210882322a96bcb7316fe2cdc5928b7921b62d82969cc11084a024c28283eb0bfa047405e89d725a5495e57d8b73166e2de45568ac9168e2b8c1789256a5a72bec5bf8ac92032475617891d4a51b2bec9698b7ea4c72ccc5b7926316f545d622181370fb249549469174a58b2df4960cb2523cf) (ReplayFast.packedGroup 6 0x280e9788daf250e419a0bcc17903821f6423c8a030fba48b28a7c10108ad280e0bc87d901f21bf4920914f067a126407c86fd03821f641be9189140645f42d491590652079c4a3514f81f21bf43ec817924821f640bc883b01f21bf48a7517da1820cf20bcc0f9067a3f940e092fb02f24bc441685230d4e129608687c682f30cf40e092fb0fb211e425281790946148c8be87dd24b9129607c81c125f6138c94b84a489ff2dac57d8b7f16f22ab456484ff15c512963ec81c101f21bf42528e6396d62bec5bf8b79155a2b247318b10894b0cf40e092fb21810cf60e087d901f2129437e833d248203e40e0928f195a46dc94bc831180546de07c81c1094a1bf437b87d90fba4992887c7dd252d0cf607c81c1094a1bdc3ec833d08f230465b58b7f16f22cdc5b086a9221d0cf607c81c1094a1bf437b87d9001e11e4253833d0fba49ca19ec06d06d640a48439101250e0c820e0c7d30381096e57d8b79155a2c4475d8ae2838303e437986eb0d9e1f6412d849f038216a4608861f0dd617fc37887dd067930468db837d182146de30f883b229f323c7c741c181f21f648db914f038145f632c9302a29f3f7c92f41c181f21bcc37587d903823e3e28f8b7e838303e437586f304b646dc367849f07c6003c2d680dd01aa0ddc8be806f00863e3c0e0914ea49315f40488547257547465848adb1d762a928dbd0c104b5147e57d8b79155a2c448248ae284b703e437886cf0fb2003c7db8cb70a3e01ac29187dd04b61bc437991b723a234428dbc6f3236e47469699300a36f1bac32186f124be13149798377068a3d0c077821284b71bc437586cf04b6421c96b425ba50e096a6d0cda1156113fe39784fe943f1cbc50f51699f72314a8a7c2ed051d398e39780a6985b1aa40e98c2d137d34f61668d6e9903398c58a92b1164d2e166408b0e84b70e0c19040f98fa61f6407c852904b61b3c69e86ed0dde32dc2d48b7d0c3e49843158b85236e013494d4b858bfe453c0268b8515f226646259322a29f17fc1938325074a0d343df899918961fac8a78f8a9a7b1f645be87d901f214a42ff825b0d9e003c9248cb70e0e18ac2d491590c3e20d4930933105be34f499983a525b21fac4d78c750f7e0d3495f91d1145645a2999c38508b14cc66b88b851332312c9918b7e970b1efc1a68b8501ee36948388114a49314a436784dd093a1bd481892490b824b4e32c9240a4934b4c924413382662ba26eac2051ba94c8e3f5854ba3764c8c55845058fd61f9c6eb871f15ea314c58540f98fa603e2250cae70baa2baa099c5cf15d503e63ec825b0fba03e409986ed0942438428292c48943096c09986ed0fb212842a55311869a393a688cafb16e62ab4571817d05ee08143588d1110ed4a2e026929b15ed45f61a1810506953d1e0a484388a97096c09986ed0fb24af20aac01502a904ce07c87dd0fb2096c0998f4722fa4c44282854b25824a2a91ac5c321db1544261454ba1da127c36792350e0d141632c92bb0a961412876d0ed16f94cbe06f8fe4a62345f47a384a18a3e128403592c50cb24c0295bc71f0f214a260d3869ea46b462452b517d9e8e4382876ca8d140a2bec5bc933316fd3d1e37a866c9c1b196492447a7834e3832336cb7916fa2dcc556923f15c504ce3ec825b001e04cc336870701ee08da336c49d24d24922099c7d90266438210bcb010b9e2bfa05fc0bf008104d68768ac282671f6412d849d17d903e63ee825b012214147a180f90dda130c61e8f47011e096c07c86ef0fb21f7404885051e861bb42618c3d0d9e04cc3d38789026a17f432f92b7246a20e43d78285071a4b8a09ac08f042e04d404481c322fa0e3433690459e822bea7a3d2610cbe20cc7a347a7811e1bbc04885051e86003c1a5821500361bb4930865f02a61e9c32f92889a2325946884133812214147a184c3187a1284291904524c220cc0995045811e01b40488789246a197c82285fc81f31f7404885051e861f6412d800f01f2127c24e857d098630f4988932f24c14c4641b813324c13d0e0c58f42a55b2bec5bf8b112032150207cc0910a0a03e437a84c30942148c988932f25594c4641b8133255b2e0433785c91e8706142fe40f981f21c1a0becf43166d04ce32f933f0bf903e607c80910a0a023c36784e30936085c988932f106a4cc4099866f170104ce2fe8133026a05f4037808908ba491e13e81c281f3023c36792ad0dea491c04480f9046d4ab69a187070d9e138c24d932f249e4ab29a1c707262320dc26e9311170219bc2e053418d26117299fc17d0d454cf606e919ea6772b241ae8b10a2d345a4021533986ce0c8299bc28507d14cd61a98f6aa6672c447cb8ae2a663127437a849b23124ab659b804d255a2df2997c65f215d4cb61cd932b82e604c2994c8b926494c9e6618b18a64b0e841ce829d04ad4c8e1dd8ae4a6431dd44054e57981e27320abc1571cad08d611a8456a63f2bac5698b0107da38ba98ec4e30d3d4c6e9288b70939705844e5531995ee2aa45ba8b0d20922b7a98bd1b303ad4c4e58583ed15b945468a88ad084b71f4c12d5285a50a2a8a984c2f715bd4c1605d8040a2a30fb457f425b8fba096a6f6c1e1048121565b586a910a932460f081c2978b2bd46bc8ac284b73244007847926261f6412d85ff17a9096e5e287d908f2))))) (q (q (q (ReplayFast.packedGroup 6 0x4dde0ff83428acf2e9c2b381930d114dd6024822ea6e7026c04e84369ed300547b453718a661b7a9b7c5d916094db62e78a6c84270d9425f84bd236a28ac109536b8a321b0a09fc9a310b6266462583bf027e1faa9b4c03d00761b92878c3c321e14d765ca8d4b88f2352c00752ad890e1ce436152939906312c88251718faa2972813c1a723d1295e2bc920c87ef074c3f842238fba1f843e98b7d16fe2dcc1fb8b7920324a4c11186f503e22c943368e3f255a0e9452b466d8ece409a111c7dd16e60fdc5bc87670fa62df43f0929316fe40642f18e6b26062ab4336870723622c441b29197044645647aa42238ece46c45888b3704464d9c90442238ece1ac40be8223189625b446691711c7d0fde3768b250dde2ab43ee87d316fe2df42f18e6b26060fdc9ae8ac926d22c441b29197245a2df4376935ea6d32ab41b087bf1332312c62985ff0bb616ac59b535d86be4d743df536786ca463a9b2c4bd0089465e0369196a6c72bfc9b0c5db15f94d7e95a8b2484471d9c4b0925112fa266495b82230f7d4d765e78998a04f26bc4d88d451302409c6af529396e61ac45bc876716fe4064564928d18964a4a9adc61b0c3221928d8c3ab236137260f88dc90dad4d6607780409ee33dc45a053578b9e2ba2366c6cd0e9241aa9a9c6b30dbd4d4657385db15d14d3e5ca8ae8979f32246258d2b179e2fea99fcab506a62b3a98ecab706a62b42870c2f7026d111630f8444a0d30ec4178839a9d5f175455c4bb58d6a41a2329c2030ca50fde5b98aad16fa293454690e115c616d417b8359040a2ed43df83f907ee26644cf8997131625945d9925106761dbc0598eaea60f2a541ac8acaa6071b2c00752f18efa0b7415d52e38ef61eba96dc77b10154ad62ed8b36a52725844be89990dbe1e3c3df84d106be2c94948c6f515594a2e25e8476a4e712ac6af524996e2357c5bb522da2b216aa8e7c69d08a61a7a8b3c37b23e93d9e00a8f6682ab005c00c8154a29f188496d51418802473a887c40309493f261e087ea9e8707cc4f142d390e2231c1694e878c3e16aa6e1c1c705e608044374bd5966e275e47e8b60888b069c8b340bd8ae21112007c7d3017a003c2ff84790fb21f745ea41c1a60603e658683bb158902f63ec80f90fc207042488473017a275a688cde1246530f6102925098231e7c35245fb953608145684179a4a21b9c2588b1c81f31f64007861f0c5211e407c85fb0fba1f84945817881f303e4007861f017a14a423c86eb0dee1be47f385c10fc2443c6d792e293f745044d449db8d621b9207cc00f017a14a407c85fb106f3f9c2e045fd963a17745ac45fb892e4bc22fbc0450082171a07cc00f0c3e1f842fd80f889ff2ab45b98b1115c62bec9578bd11ba9138e6e18b36892b2b9c54c8acf1baa2bf216bcfc9163d08d63be82d682a73a1c1ac92ee817b17dc007c00f08f24bc400e801f08ea11cc05e87dd0fa608d42fe87e10fb2125427f8153182211cc23a801d0d9e124492f92931e8630f464041538fb21f840a9869f0b82138c291857d251e024c379821513f6344227fc49508ea1f643f0801d02a611e424b848f092648b4924869e892b1bac23c91b7221d08d63ec87e1046a4bc43ee80bd001e11e424a84ff1822124496b44ff892a11e432c8837257a1bf48878831181a421c27f4837892a12449a7449593b6023c049847308f2125c24784950cf216b42e28703212220ec41b838705b2453a24ac9db0126123c249857d092e11e424a8831221d125624a86a693b74a4495a930724e6007c4ed821520524902983c66b0cde006295ad29108f2125c94552918cb6197c00c528b891e48b2939c6fd190149a656b861315a146962eb8b5a93b711e496b86f124e520de1d2933e846b1f4c11a44a585ba117211ac0bd0fba08d43f084a50dd611e43ec92a4894b1be441787d90f8e0df49204235846a02f224ac4a50b5908d641686eb08f2360c88740bda5e2003c934928b017a4a4405e8473256902f600e847502a64c7437f84750fc2007423984950fa61f642fe8153017a02448d240bd93b602f42e08235106e1a8211ac707046a485c8ca423586da08d4665528ba5e249a49a8928b2523123c983528b88ea1f84239928b0bfa4d4c05e85ad25214a2e23a87d90fc217f4239801d0d9e1bbc945929326a73d0c61e9260a527276c9495351a5e2007423a926902a6459a934c7d325e24d449a992690dfd4d4e3ee87d90922125c96b849126a54d46978935124d31f642479268a6a34d449ab534d86b22b4271ed34d1c794d5e3ec92c4a6ab14643f45351a5e21f649a8847926a648ec88753538cb21f648705351892e49a29a7c65925794bde97b8af0a54b4a9457d534d8bb2176c58c534b8bb62b3a5c8cb9126930d5c1ac8a96a68f151c2aa87aea68b173c59b53438b962cc299fcb6b16e6346c5bf53339766444a97ec77d103a4bf2998c06f09322e02981cb6f16f6346c5b35301967e175458e52ff96f22ab490c8ae299331c7c64c8e3ea5f74bfc55552f3877638fa978c7e102f14b661e4923ca5a72c1c3928b08a5771d9c69452b198964a9a68dcd1b1ccd4a5e59685cf167945f65bf8b79155a2c445b990190ece46c2501c5db16450cf62ea8b4082f31f4c07c833d03821f640bc86f9140645f48dbc82f1b0545f63ee8ecf19a5) (q (ReplayFast.packedGroup 6 0x4f2e3ec8eb2a73b00549ce52a3a546369a669c7dd19a5433e06f8383219d4a960de8042a53f172c58a4cd38fb22dfc66987a1001e088c416882f0fb21bac37c929f155a2bec5b58e791622029c5ca8ac899a71f645bf92a50fb2088c3758ecf0df21bdc5b58b731cf2334c5a38b6115f62c9442984b1151a29345028aad15c635dc9e682f712c22594241847d10ee320c625858d0c2e00b2669cafb155a3b3c2e084ab279639e45568cd3159230346e08ae2a79736bc6478b1117a22b8a5d1cba31cc94a7e11186eb0fb21bdc94f52a5a54a187c34e85ab0f46003a952c2230dd64f2c3ec86f7164a2dac59b848525494f36733895317ee35da9e5cfdf04454eae57c8b2315562c3c9d58ae0a7930a0c144845ca78f0d4456244cb85ee132a83ec3ab20fa34a2031c0cb00c54f16475839ca787103c2088f669b53184c6d451d385ee0eac2a083ed23a53cd679a8b42a7830b143b68d6ea77f12242b08796a77b07cc36b53bb95ea2a546948ae4a6d72c2c56e8dd5154d22fe584835715b505ae2188433052605ac45f45158a2a4daa9dcc6a9157d474658583a71585375e6eb91d08a9f154c2a7847701194ede44c8198a76b068c34f4e778d6239da919cad10b9e2b4a11bd23301e608da9d9c9f114f22d945788b071f2e2b629d8c18103120462812d0250fce1fac672872f07562c2a8eed1dd0b8541fe00a801720fe249a21dc37908754ebe16f8456a0c30814358898b20c14eb63be840f10154eae2588bd19baa2f4468153a9a2a24e9e57485fb1d3e2b42717ce2f153a0d6456953a58a5616aa6e0c2f7076237029d1cdd515bd4e863be8c70a73f0d7c507539d802e0064493441d8122024c3bd841d10154e6e5518b071baa2b629cac38508bd4dbe8dd87e8a5e3103c978532f98a62baa8c7c0f1008144ce5828c5315dd088e3ec8222a15325944c0876d220e0a543c840638192018a221cafb074e110a706d36f15fd21561448285048120fe57785d915d1088e3e98222888b15fc274432d9b4a29bc777866b0cde0182111c223088a0cb4380883f1c1a215495f8ed51b4a03dc335866f014246e242ac223088a2dac5bc8b7f0d520cb45b086ff107e3834564872f140a2a3426489991906215463281d513df312c3f4830913dd38365b08b7d0bb247ac59b483f888a2de41118b6b16fe1cbc5be8b111c1a2b24698883f133138361968b61044611145be870106fe17649cb8b3693a744cc8ac432d96fe11145bc822316d62df4380821b0bc64e543df832d15924afc1a98fff168e38344b0872f0d5229345028e53135e255c63281cd060e21ec2db858d0b16325c36f88450eda274a729cd2b1cd53836564867d16f22dac5bf872f0d52281454685e3190621548548c64865b111411186ff16fa4e549ce87bf0e024cbc59b92070b9e2d1c7068961069a2d1c8c78ae316f22dac5bf872f0d52293450284c9273626bc4ab885518ca165c240887b03620cb417d86e1192e2114729539b834e1f9c9cd85ff03da1a7c2b991f4a73b1efc588933b22864cbc5718b3727333ffc8a253958cfa11145bc822316d62dfc39786a9140a2a342f1899919062154632939916fe088c5b5844516f226646418c6510aa19f439786a9149a281454685e306064e742138c4b0fd21f9c13a814f0a2a4e547b7539d86064e745bf822316d611145bc899919063194354872f140a2a34380821b16224cbc59b817d255a312c3f490f3119a0ef443481b1114a075a9cec22316d61aa44cc8c8316fe11145bc8c6510aa19f43978a05151a178c7069399959242a60ea8c4b0fd21f9c1e183090a2a42a47b74e0d8446111437f8b7f16d62de46418c650d5221543978a4d140a2a341819399084e383459b92ad272b312c3f487e704ea186c1e2939510c94e6e67c87e8a733088c2228b6b16fe2de4625872f162215046ee5397a182037c5ca939922b14e462ff90c0a3d72e5486091eb2479471e10691c69c1b3834743535d86a633c286ac15b02ba0c8a222c7d316fa435437d8b25088a479a93cc0af019d111686a86fb164a11145be865924f14356222822316fa1c143f08afb21aa4d74026939b24714d76903861f247543561118aad16fe11145b586a916fa2c449ae925b06c226bc4cc8c831912352c9038b9515920eec0e9831b0186343e6878ce0888b1f4c5be844516c24e5c22290d50fc22bec9c8804d273743040269159172a037c1bd9399a266003a222d0d5088a4e4286acb7d166e482486a8b372722088c5be939910663f7438250d5966e1f8457d8b7f04462dac3548b7d27362b241d882f121aa4e64556539b966e2df49cd9208a3c73c4c8f18842a7374e444198621229e4624171937d2722088c52b8704a7331bec9c753978df63be29cac4810b36233417f82fd10854e463e99390a7273c145be5391a6ba26bc5bf8b1104461f8457d85410fba39e29c7c5db16494d761118b6b0d522df463a925b0f7e1bec99d8b2526ba4ad29c6c6c718560cca9c5c2f11a593c8e16e87791e454e2646d8336a1ab074c1af831311aa233c5e490d51a591d563aa83d90ff9254600c89508b3f320c644859f11994e1e1bc81ed04814e162ed8b1aa7072bac1788ab8a7032bbc1788abca6bb255c9ae537f9dde49829bec385034e11829bdc0d31ae14de69a885db18a62bf22b3c92b0acd) (ReplayFast.packedGroup 6 0xeac9518c310fba45f29f1d3e31d6e19744168c8f0b0220b45888ae305ee089446686f911b6375455653e39d6e197459b52d19d6e19745644eb58dea451a737c1f12116317e1258247055608624e5c3811c69197e9d58b448a3f4ffc73789cb0cba197c28f47cb870e1f2a32fc6a92811147e3e9851e8cb72dac3a38b728a3f197459b86b10a3e1f74968451f8d52197432d865f18be2dfc5b586f11e5a147a62fc6b10d5246e45b58b730e82317a4e5d3ff1cde197457d87d327fe39bc32e8b7f0cbe196c32e8eb513964f8ca04cc49257a1bc45b553e385e205f469689a91a561cbc5bc49cb86063ad44188c49034e0e247f986f9147e431408d811901de31c407182dd0812272a75acb37168e1604178830316fe0ec469689a9119e17349b791b90e362c9462f8b7916221cbc5b58f2d0de24f8c5714c5f905a1bdc2bc8c5e9cdf4ffc75a87d906060134640804b0dfa3a5c33c818b030639ba86bc76721ad501e40688529283005400c801712813b361a78333062a073476654058ece2cba6ffc38b1bfd500e293857ea8030b7c0f78a0aa7ff3adc3ec8b7ca7fb25c443b53fb833a1a8272dc5791cb54fe6432886910862294064831506320d6c0ec521187e234da8f0c73303aa2fca4f7c02913dd413648e904c846f46ac11b4d8b8036362a897c3d5225d462e1bf91e09757160c8c5425f87a2097a074c33901d2039c5d5402d8d9200b278fc09f1e3d269e1a789a6888b00fc222423786fe08da4cec6c913390b4e04e82d2a0ff39b49084f23803241fa34ac6951e45480635892009a9f0bc46a74d0985de3422196c36906594e1e16f93869b871ad46e1530d85e24c328bdc66922f547ee1b691faa75b198c6d24f8986be3e223aac8290ea92e4e40e93ac91db102447647ff86062e4a281c50b0ffd11d623a850280bb0a3402e53f785e2184c83a8d7894170e1450553f58136027421c53f38ed62e9a9f8c771041249429f7c0ab26494fb683a93229d6f1f4c75b53e79d9e2332275c479008e12ac27550d78e3a435a9e6c7b31cba15ea932c3152716233a75bceb71b4a49940a887c3105a1f2462487d907163e3a932d265279a0df41c393e724814f36932838302a21f0c9e687d910754f360a887c3102a4f3493253eba11607c4125824705b208629f0cae11baa2aaa92fcad71baa2a8292bc8310f993ade0a892571d6e0df43e44d0b8b1a342a845c1eb21153eee29486d09d6f495c0a88fbb24ae4f8475b925f27d61f7473f8b47166e2d8480c8b730d6236a29f5d25727cf0544633525fa4be495e0a88fa724ad4f8e36981c50665147e87b851ea4af495c9f18f8f02a243da9f1d3e327cd495e92b93e6a7d31ac483a53e782a2335c75a87d902a243dc02653e5871639b29f1c15127b94f8641881511db14f7e57d93dd902e1f0a92bc82d24ad4f6e83a8bb0a0a30bdc8288dd4a7b30df41c39240a79b0e2c920528d851201ba92fc389105e497a932c1510f914976296925ca4bf05443e6525d8a4a1eca92bc1510f8548b65538af516ca2b0c5858c4526d543d65788a9515622b948eb8af2a1132afc38e8ac082a31f4c0a84e119632173459d4e078b9a2d026c4c823191d334e2ac908893f738449e649a7934e3c1a0a8c7d902a1084e638801524a505465bf82131b12088c0a886f319a6381c2e087dd0956170c0728ac9155a2b8c9468351040a27ea703c213044605443798cd324821f7479c8afb237645f26c4c22302a24c0c1098d891d0e497a6c4c22324ca05463ec822302a2084c6698d890dfa48b49204d89844605446c485c10956170c1098cd30e061f743ad8ecf24ea003c74385ab0b5e17fc8ac80c31b4a0e2c84881031cfe20ec87a82df16fe2bec3f383b1135e234c6a283191c0e1b926c4c22302a2084c6698d890dfa48b43ec9240a45b3a1c00787dd0eb536263ec8d8891531cbc354821b26de26bc4d889a912ae351485488e70d9231949b4922d05e207340ea887b0b1616344248845117a22a410586e50dc22efc258853f04ae299457e887507e241a2916cabd20c7174455a4d8996fe084c6698afb0fba49d45b58ac91a5626bc6a28b7927ae2d1c6c48b249cc717445ad41518fb205425c2cb8515f105461118e630dfa334c83185c10fba12ac93a8b6b16f24f5c59b81511649418e1118e630dfa334c3ee925c9cc748b4111925719a61c0c1098e631062170426f9062a4af4f641098cd30fba495a9ecccd30426398c1118f392459497692e8b6aa7a30ad410c4dc18e5e3702916d24104271f6410993d1260616ac916822327a21bcc669821326062dfc8ac919706fa147a222c045011a11129ebc76716e548b6109822306d64f44981919724594f461098cd30fba1d6c0078b9484271f6410952b3802e4aca109c7dd0446084c37986f119a64f445bc92d7210e13fa6ebcdd715e54f466d293d0a7a7469458f53d18446084c932c6f12579084e3ec8b7f0fb22dac669822315f6084c37e87dd25ae421c9518b788f371214592421399a6088c3ee93d127a61f742e084ab04262d8459b8b731aee35d43cd421399a61f7438185c10b8603f41099264a7ab1f645bf53d38fb22dac3ee8cd304464f4c37e925d966e2c94242925ca7a7334c3ee93cb04464f468439264a5471cbc59b8b2525462c429e7cfd50fcd4f3654d91b115fd))) (q (ReplayFast.packedGroup 6 0x9240f18211098e03c425e85bf0bed0d061c2804b01be034c06d8101299a4c141a084ed097612f463880ff05b22f52a66c01f03c6422c5f88017298212fc5234341a60a12348c4806f05be0d02a65d189275e01ba61dc81d1875532654387ea8683531c124845706820862a63c093011e0b64124806108ad53161c2804b1cb213bc27681a10a46530e8c491df00dd131e10c8093011e131aa60c04101fe52fe0f1820f048d131e263801d01fd52f664187f1039a1e1462586ab19ce33fc28a8309078623344348f091edd52ee2a485550d4952e6a5994b7893a28baa5ac1650b5952ce6778a3f22ab03841c19155023522be1aa8205115e3522a58c58316a952be2ed85d716fa2d84619c383186552b659b85ab26061f22a55c28b00dd2e961dd82cd174a10c26a7caf71a9e2b12a54c4ab03fe1ba2737c04b0dea39ba0b6c16f02da0ce2281c50304aa1c5a903c7d9240d1e6e59b879b16d5522ea458b3293f727ec5984e1f8ada387a959c0192565529e2e78ad0a713262c9c454a583de2ee2a51c72b0e5a21a24a1c019002a005c4a150bb8e6a42eaa50c5d515cd527e4f08a6915d23e5c568549da3762ac29cac19b272927ee4fd8b34a86334a454a495f92be35229add43115a1413648e935b2099526e40e9320a93308141165497941606f410c549595a60d4c55c44fb95ba0d4c5614147828e13eaa49c1f1244523ce47988a6a9230b2c3918790a91f2bcc1f68adaa91b173c51652f7a5ee2b62a45cb21090a2d9a5d6cb2b175a2d5aa44caff22862b42a43caef15ae0fb45825485959a36fc5675483977207bc0374b8f86ae2e3aa40c2f727cd4dd61669374a8ff1504574547d88b2117c8b29189051a05741f4547b8d564e2aa3cce1116554c3e819930f12a551de22e810d08b151d60258112a8e7012c12254718eba363a0e0c1c116f5510e1b9804b28853f3652a8fcd14a151be9cd8af0a54f012c82b514980ba45226b3c72f0d52359a6bacd75192d1ffe3ff8b87158927be4f78a8e9c470e14711511992ae44625ecc71317b24a9aa36cb7715860ec457a4be5812e2f94281546b96e21aac5b4445395822b0c71f8ac6889f113c22990c4a6574cac1d0508f923a271c8364a5f8ac6297a214c429211d51a617081ed049507a60f486d2a8cf0d74a2e47ad85c2092c14587aca8cb0dfc8a351cb8832472a958d2b11331518e5b48ac703722aaaa30cb7716e204445b449b795fa2b3c4db8a98a8bf2dbc5b3872516f551761dd8f6aa8b706542195459a772336455f4de9877637a2a2bc95718c951560d4815b28a7057c2d649179ed2260c75d8916a8a3262450d544f81aa16ba24ad31f0ba212524e9d0c101be0e0c4e98383172a003c3e4544d928217444a8495f92be36fa8eccae515ea2a545798af923b22ac2a25d0d503515126292857ea85f50bc5b453d996f234a45564ef396223bcc55652d1957e0bbc56c51d7a3ae2daa8fbc38317dd3ade2a286a49a47459422d4a6794ce31c46914a6786ea299a112c7cd044a19643f08eb68e8747dc3a18718934f1ac438a451f96f22c445718ac9155a0eec1668205134d07ee14581fa844b1f343de87e10a3e089484392d0a4ff0e2493f53cba1221c0c3e14d2386ea348c0308344a5ff2dcc97f8ac8a5af1b5414586d09bd30bbc1a78fb292c707cc19347cd8fb24f2c3f087cd0fba4b5c7f994491d9e1f4c59b8b6124ea4f646fd8de912c529ee53d8476a8931f34a1092d78f9a46dc3ee87d325ad258e5bc8b7f0c261f9c5568ae3135e4f5c4b1487393ea28f453e8872a88f27c451c8a7910e5511610c8248a84703dc1bb94231ddd510e16d8bd5842209223e6c7cd2886335c37b8bd4a4bf2bbc92f8b04a7c32be49f08b0ea8871f843e6924128831be487b543f86ea38d2a1ec7b30f520abc173543b989a03c42e254398e4a2b02a1bc75d0da14a8e27784ed0a4615fa3e6d2a30f9a1f84a1b536ba6d62bd2a1bc7d31f1d4a8e87c92a2a86b166418a52a38fc21f4c951883b1bfd4a8e57d8b7916fe4a8c5b5543195fe33c455b4ddf8bae2ad23e6d3cb0fa620ec6ef943501ee0ddca1885c509c21f32a1acddf147e50c49e54ddf8fa6377a6f4c0f706ee1f246f49430a8672b9c6df8a94a8630cb407b83771b16494aa17cb71158e2c3c5bb91d71555435e86b8b3694cf104c533542d8bae2c72a15c71d1a5150a61a78355152133c61a78cf0a1af3b3c5b58b6116f22c9486b8b72a84f257c95754258bae2b3a317c62f0c5a313c0f786d2937703dc4dd542380c20d1a021c04100860d1a7d9cfb30fd550861c48e6ca83f2c3c5b88ae115561d9c849541d85f62122a0dc3810e7d32ae3a78caaa82b1d9ca0a541980d207cc5dc541796222dfc5bc8b7315c62ab480c93d7282b4abc4af8d28a8270e0c84fd08d213e0c8c0f980db00dd504636b800f0da5503e5928f2d15c54d4e25a93529f331bac7cc540d85de21eaa05c7350ac218543c78df105d540fe81f8d50858b0b143c8540985de41d29ffcd4511ba0bbc869887b0b16163428b88490dbe1dac43a517d8956139a32ec461055a116a112ceb70cba2bec968917d0fa608929f1c6f32085089675b865d044a4f8c1b58e6d25794f8e4e58f8e844b20b43758224a2fb4b443e98eb70cba2d1c8be87dd1d9d45f69f18eb70cba2c445bf8b6b16f2) (q (ReplayFast.packedGroup 6 0x355e62691ae97af2f5c23c801700320054022803f18e217fc31985a91aae296c08981170b8e069c1a6815501061bb449387bf1af626641d283bb19061d645eecbdd18392f5e23c8019002e005486087592592055437686fb124e3da41af81d317ad4b2600b92c8a9cf3d9c00b8019002a011463894e70b8a05526abc68f1aad539e7b3801700320054022803f18e213bc2bc85c5144d111663e849d008a00fc22286ed09d9111624e85ab0c761112a72c37710a620141a254e38716538684887c90df220ea4cac5230a521a8a4c9c9951326090270cc6311c315336025837f01ea03c4a668044a9bf2cdc3098b7ea9bb468422b50978706455406f94d1022e046c4129096a8970e0c6b08eef0302512a898d1311d29536e27b876f0e25536641887caa9af29c43ec8a8ca9ab193457187d915a9534e9818e86a9a345544e98b95218214a432254cf8e063122a65c0690c895316128839aa4d33a145bf4df996762d143028b3898bf49a4570417d82fa1f646fc8c5f164d3a267448ae0a98339e45bf549796962d4c3928b4c9bf3317c6fc5445961e182c57f4f419e823a7aa03c09305cd1fb61d587eca7d7198c34e53878b5613745cd44af840a12bc3b586e6a6cb08448855343a11a12645ca533196222b2457190e916fd133687b909126621bcc37e880d10461f445bc8b6116d62c94354856316e64f5c38e878f12fe255c6a28e65099a1b7a8c1d18300dd405e80b85c2a6631be4952c8210f854a3e8298b5497eb2cdc5fa85db16f943f639890fca5172cdc2c18c07844a2d525fac95717ea301c9478b7e980f2cdc2eb8b6116d6234c4118c071b064a2c5884bf5966e175c5b08bf516d54a3e59b8b6b1b4e2de2603c82310a6360c8488ae31622301c556528b87760e9c5bf87d515f52fd659b89570d522fd40e9909d1559412e571820506a20bbc5468a4d0fce4f3c4d788dd2096461a918c1e900dd461e57182052225455e0f9806ea0771d346c74fa983a61cbc81d4e998de22dac0e98c649c4f12b42578ba897db119425c4bd597e61e44886826f043a4c5a529ca8716a62d7c3008b348cf3201474c467589c228fa283c6ad0d6e1cf2227d02b05e61cf435c88cc846719f428390f9163e08cc2e68b3084670ddc833885301be36143e48233047a0d0c6f5844f0235141e33a850716da0ddc33e86790036007c9a1906710a6037c19292a51bd61f5c41d46798d760ddc4f580df268519d666d8fa92686190e83380df0ff60f7c24c85b28bef131c5bb450796f2501c5bb86050d761c2493a86ab06060cac2c4864d13f229045408507154e38846d189af1352255c44f86c50d863af42f685ef0392142c2338ec5016a0c02283d0f91f51140666d84c7901a2de222ac7d515e9113e9d8944a87cb062c11b4341870a012ca4b8248808301040258385022e034c1a08e230336113c1f2845501be321c71380411c46012c1c2811701a6321c06f8341089e066c1f28bd508ab171c25e85f6889f0d0402088d101260104711819b070a012c26386fd230a39c4227845524625112263c04100960e1408b80df190e2e021a0c04100960e1408b80df190e0d0474b86fd247219c45c043418082388c0cd804b070a045c0698c87046e0f949b2804b0082388c0cd8c8706810f960f191c7002d0d062e282378cea1f6433c4041846e03c41f284c7008212f42e083410dfa088c11b915707ca03c42638041097a1f3c1eb80f501ee012c2808c710cee0b64415937c8a03024c2a3821909d24e1c246806e87cb294c1f2823701ea03c48ab80f7070a012c283864305b20ad4120938703c601bc020848d0a024a2a321c7df0849141e2078c71088f12fc5f643e594a60d0437e82370dea47ac07a80f10df60e14025875b0a0e010422381e3251e461c1f291c718e22fb459b8b7d0c86155c33092088a0f455c11b80f723d60d0437e82230dea012c00f84bd0a0e13a4246918900de07b49c382b10431455e1c280db1c53068472c4507a51e11dc28e85430a0d294e11b80f501e20e140258a53088e12f42748e290a3a11da88fcb75177e2dba714c3851c5239640d094c29c530e1406d81012995111e02081e3238e31c425f84e90ad2111a529c23701ea03dc07883850096294c08081a11c5231c4a61848d0082078c8e34e298126455c00f848d04324e1c0374a53846e47ac1a086f5230e1bf407a83850096396406d94cb091a4c140f191c718e22fb459b8b7d241219845294bed8ce2170211bc385223e03cc71480db02024cc411b856d0ae631c420494ca846f0d0488f843b26621bf45f6927d081a199c11b53318876389c1a05223897613a2714c43b06821bf41c28e291cb1447e88f843b81be16bc86085290875447e1a086fd070a012c88f8e292189447e1a086fd070a012c0cd818b1cb2036c88f84df170249f45f6511f8312532c37e911f260a123427485731701447e0c494cb03161bf437a801f14a62e0262fc5830b022ce2529c57309d232b434f44c783c60f5c9114341870a012c1a0809101ea03cc0cd93eb223e131c00f8a5297ab2e043e28eb2898f0d041c2819b1cb2012c06d809101ea415c0798c5f03da01bc2b9911f18622e021a0c38500960d0472c94c5034e068461884c718e212fc25d8545298213c400d80ef18be07b499844c7a98a0e1402582d91416) (ReplayFast.packedGroup 6 0x3a5463b8f40a1974594202845ca17f2cdc3058b54a1672ccc3058b50a0b320ac5e1845a9fd314446da4fc195ca43fc54a4f698fb22ce20abc45b08be055c99b4c179032305a7b3c27d05d13cae57582f715a539be1b48eee8e1f16ac2d6849901c201ba078c70f161603c458887d90f9e1f6c3eb8b03161e2b94584871f0f7e2664625850526de17fc86094448e1f30bc38788d9961e1f3c588470f8e1e2c243eb8b108e1f03c446c8c690e1d23663f18e6f160217fca228605160a16b4588885d903630fc3318fe88e1f21740788acd14c228844ec87e70e5a1cac58887db15ca0bdc3df8999118a233477586b90e1e3b142f9485d90ba2b943ed8b1090bb1ee47378b0101e22b341c78b110fb21f3c3eb8b03161e160c57f88d915fa3cac3df8999132e312c5d98f67160a30fc42e8f229ecf181471092f50e36363a795ce6f16022c44403877b0efa4772791c81b0cc6202a46cc8d907d62c443da8e6f160203c43df899f12ca3b1c6adc81b0cc617046ad880a9d8f177458248d996221f3c58788d90fb22c0c3eb8b090f7239bc58080f1159a298451089d91d3e0ce40728c3f040e2c143df8f090c0a26646bd8c4b076a528c71048d981e22362737cc2f1cde2b342c48b110fb61f5c5728d95161139be07885de8087012c0214e038dda44826fbc5c30d4a05fc00a431d863a1ff26abc74d199133f620e8cae98e3039461f40f181e22c42626c5831b4503c65c38acd26921f5c58486b10fb62b9417b87cf161e31c40788c4c98e31f645c3834d160a176457f906501be4304631c5af0a5205943224c4d8fae2c243ec8b03160216246968953189a361410b4c4d838a07c43f88b0681e32b349a48b87069a2b9417b8c3515fe2c443ec86630fae2c0c2e085c31612160c25580f101ea1ac44c58a6b12c22c2c372881b235a07fc4058cfd05b638749b04c41897a533261ad0c1172a14a489b4c2f96221f645814bd786fe39ba531c04b1b4a03dc69c818314c519ce33986710029291e01c803b22262862513c37b07ae116a4e2c38518c522ee45d8845025a4c924d6c6f51941263e2b18605279d260e2c48c4292ef074c3198fc30b56030c23c8c2e92a31e3421c494188360052493cb03135a2a7a48bc8dd10f61aa4a3748fba80a2cc2477c37d18691d6627f8b788ceb0dac191408d987216b2045c36b15c50226046808b0112005226bce97254511163978e208473335ca258a6f01ee08e433a85c682970c5c189814b04f223ba122cc410099084e762932482b7265c5d9820506b2267c4b286e10f6e0cec19b81770d661b9c1f78c510baa039c28b88431f82194a041c1cd1e122332022c27d0489010e2bc86fb09dd00fe17286fb1bed00d61788ec680434f3c7018cd880330bbc00bcd2d1352338200ac019002e005402f802106ee010a010c0212566005400b801900be31348d78983006a020c8dc9181102a36e48488cdb12821bac7b48759040a12c44938c9703a61aa44b08969190622dc36384d7241d00d601092b3002a005c00c805f189a46bc01f8ff324fe5132010c015002e006402f8c4d235e00d44a080210ba2084c4a84021808a00d44a0878b0042006400b8015189a46bc2e8895102b625dc3198fc30b5604348fe91bc82b7011402f838b07061d6402f8d8301060eec42989170fb646e2022c0351282006400b8015189a46bc2e88951088a017a01ac78b00be005c00c8015008a00fc0ad80350f824a8c222c817237100d63c5815b00be3b742228a5b1e4639c47b48019002e005449388fb006a360c42983830106260c3ac80a7223911163e791b882b7017c0ad80831b6246e20adc42700be006400b8015007e31c408c811702b606a4109cbef2371008602f80170032005401f898f259246bc2e589510042084c8fb91b88043005c00a8019007e011402f898f259246bc2e589510b9a25042228021069a0e241bb83830716020c4c187591ed20bbc16689c50de2249c0e982050d52089c2cf88b0938b017c00b8019002a263c96491af007e01142e589510b9a250452391b9102e3b72222c6f720b10d2606e81a3022505562b98a4e80bf005c00a8019189a3d9c6ab8017002a00645eb8021008a00fc63891af02aa289c2e7898f088a1d6402f87bf2166069c4cc899f1ed204640898c83191225941b780c301ba260c1a482ef09d20c5c2b981c503a601bc9ce8f2b255e250a222c019002e005486080df0bfe18cc2d78a5b093a35f4493405f80be260c0418f67235e005c00c80150b9e263c51381551aae2f5c01082ef0f7e26646258445124e27147e18bb114b527160618f6b28ba432a02fc0831ece46bc00b8019002a173c4c781551aae2f5c022803f00be0dcc1b48f690eb21efc4cc8c831896111449381d30e02136427644458032005c00a84451eaa271452d434988f2127449381d3217d017e7b391af002e006400a85cf131e355c01f8c7100be046408b83490322037c1f587590f7e268c42d84332382432a6abc01700320054022803f18e20d346ab808306ba1d642e28117235e037c96a50b38032005c00a803f18e2321c5134d57869a005c00c8015008a00fc63881190b8a42ca5ebcf67002e006400a8bd7131e173c6ab4bd7a9ce3d9c00c8017002a2f5c6268a2697af005c00c8015008a00fc5eb94e9189a0552a74c57909d1)))) (q (q (ReplayFast.packedGroup 6 0x17045a0445593122ddc85e898916ee17dc73191d111b6322422a51d18faa4daa22ac98916ee2e5c5618e6315ba17dc553835105de16bc061831523a211524c4c989172e2b0c7318add0bee2a9c1a882ef16f2361c58583bb062a233c5d987db26d52e665cb8ac31cc62b74553823316ca1c0c3e19387161635cc9a18b788bef42442d585af018617fc2fb8b971586398c56e93871bd22c2a5cbc0df0b5e08cc73190cf1732037c1c18d8520ca2e5c0f6808909264e740374b9980360074a27937b218207c42948b98a19f037c1c18a3f22aa2e548e490cf093e41949468324a393546466d4e63aa4e214c1bb82331cc62d0407b8da517364724517855109862de46d8867920e228fc6b04e6396f20ddc1198e63163d54a606f9224aa4f08cc1bb952516822c7c5bc8e6397de398aa92c0f7202d47268e48da4aa474e1c3eb87df10762bd466d9091009954863f09240aa3f0bbc35483511d9553965a787d916f13f4e10283511fa508ce11993879b0e2de2119d0f904654d0e3ec8817169e18145ad4233846648b63ed8b789ae70d546b9507ba6864192280d07b063508ce5bc87d9169e48b41bb8f2d16ca14045618bef16b608cc5a080f729ca08e2280caa715ea2de49168f2d16ca0ddc3ec8b4f0a022c2c1ad803503a616242c18c9d16822cc42ff93870f9148b65bc951f16b647dc9ee86f12459547e9b588db18962de43ec8b4f0a022c2c6938af4a72f4e5c112450196ee547c2808ac2aa3f2ddc26390f90606214c76e922d0faa2ddaa8ec0dd0b65546e17781d31a3935ce1dd82ef1ae554661c190c1212e1a6c6b54ca5994a0c4a699cd3319c1543e266950e97cf242c48788b910e2210c02d8be70ca216447c85517844a1f243e987d929a639b437593030b5617fc5b98b7f164a2d845bc871f0ac64f5c9e755158c961f840a8551394be1c0aa88c0df21093a1e84e8a5f844a1f4c3ad90f70dfa003c3ec87d31d0e2d8493a93d50b5617fc3f389b113022dcc5bc8a5f1649543e3e187c9070e20ea9eac7d327a9535656b94d515a554365888ac929822eba90acb7916d61e6c90a4fd996e62b245bc8b6b1fb22ab25cbc381172d542e87c93caaa132acc17795089b7f2c746df8aa4aa132a5c85b8b089f530d6c5d883bb1f5226ba048c091033e199489d549d8c162e9269ecac3293a2a4469e8abe8f031c7c4c7477f8efe1e0400a4c0d9032303299bd337166d48665ad8b59157a2a8490c8ad6a2c7193c2f644f789ee458aa83c7cf166d18de31b8bc2aa0b0fb467d55038b263202a80cb170b062c4aa7ecb4b0b062cb2952ca9f0b062a6a320c06d00d219043aa48219042214ca7e882119b64a92a7fc7cf168d53f64108d82a9f32d1c2c48b54a9d71f3c5b552a5a9d61f3c5b594f9254a1be43e787d5254553e63e78ac9254a1be437b87cf164a53f446f896518a2236c64186a9152e2b341028d0303a60d44a7c822aa9fb236c64492a50df21bdc3e78b2529fa2a4c4df87d5159553f63e792a50df22ab4a7dc8df12ca314446d8c830d52081468181d3241e53e62678c1ca9ef2cf45758ab9160200d454e54f596362ad45738a99006a2bf2a79c091011e1e22060c0c1011153c655c8a9d014e2c02a77c41108b953b657d82f1159152c6a588b36922f39fc48b54eb8dd64a928ccc2b705561eaa8b7c1a710661182655c6ed19553d9616e8c95881e117a13ec27d1d4e3a8c1a68f65152a01342068c949ecb09f45508ea71d460d342008f64a00b312c46287eb0bde0e9408e83a29d272a943928aa2992b3bbc749427d9d4e0d347519005103e2ab2077c45722de01a413e83a30fc2378464a80ef027140160d390052332117c22d9199050b0a148b7d193068540160d391f922de401489582e308c2117c02e840b002a15c49a386a4a00b401454d5035a06a18e2802d0052333103455650059dde40128b7c1a723f245bc00a80f3034e3f2c8cc503587b240d28fcc2dd23f10abe1578014a25f069c414837b07ae118489782e317c618e4a744d058c663412a74c3d729cf20ac3fe54cd84a63b12754cea90fb22b227c0c0db1f0152d602384e8a95b036c1b48322a38b199c8e25157a2ae0c8276fc7411dbd51be22d8461055a0ba28e2c6690029271e1b991c4928f271c21c465b8d761c243e189470cb61d046e7874b01ba16b4895944da46220ea4a3c94728931f445bf49478da607146778aad15f648c4588835b193a17fc2d680dd01aa251a825cb6124d22c942b1904a8ef31f243e386f710751dde3bb877900294a060ff820515c60ddc94053718ed64dc43c75405908a11fc5e04cfb85ee33ea9cec0dd296948c61c487c8928f16ac7a8849f1b9e48c44a34e858bfe52b474253499b7e2c42211c0910126108a99bc60116a92f568f0873317a94b56a249056a59337ec58b52b38c56089206bd1a90b5a3d4406b8088a5472c445718aad1baa2bea941cb610992086c51f878b1ac64a0ca258ad6a507086c6a288dd0656497c3ef92829fe318147f88e209dcb1acc7724c918822103c00a404583c2011464850af8cca42ba5ccc4a3173202228d4d12b235149fe36986d103e6127c03751c181c218d42d651bd8fce2dfa8dcc6c913e146be0c590c4a35b101400a5183a762018288ec825188d3a2e1bc8e8b2312460a63bcb1115c61f443ef8b7f15f6) (q (ReplayFast.packedGroup 6 0x2bc454a8afb191620340a38af91b1a36841c193709cc7398c3e34d43905a214a428c12310a1322e57d8d430f9e2be487a8819191630343e58ff31b4143d61128aed15d21f3c57c860b1a862bc49e990f50f8e205457a8ce5204a26c44c08c31270e4eea731c7d71cc54f4e3e78d4315e20e0c87acae5156246046c64e6395ca2bcc3b38af10e3a2a5487a8e6306d62b2a6a1cae91a862b9c2eb93d29a872b9c5748af1289e208457c88151b721f1c37c834d07060ddc54a8ab10a9639fc6a1544f902a360a9a7cd8715f541ce1c5934f20e62bea9a7d49d15de513c5768af90c0a4d3c4d794c4a69f52745778af915ca255c6778af119ca363455890f9151e2b9c23c85d7269d531699187e7204a07c438d86f30da552761c58bef15f5513e3ec8afaa867274c11254318de241daa0fc7cf15f5363657a8af91f522a5487c8d8c9ce3205c7384d8d8d762be457a8bb11362260457d8ae71b1a4f4e5778d91902e4f2a6c6caf91bc64dea2cfc1cd0b3e40aa408c1a71b191cce37d8dca89d729bc6d282111bdd051e5788af504360b349e984eb1562051c57c8ce5286237d44bf83a512ae31d463290ff038a345c57b414795622bd4166821b084e275450e8811101a2bbc57b90ff06c2482c4cf89a303fe080c4c0885b27761e54399814707d60da41a144eb95ea0b3410d8af10d520d6c6c8903f19ca2be4408880d15de2bdc38090ff1332267c641898118a225943638795286608bc27586dea7a72bd49c3c76726f71f5c57953718f8e1f245588afb101a47dca6884e51729047e57a8ab10b2643e466d83831cda08945788aed0d52160c300937115ca2bec4068af919b2121c240811ea6e3358c57d411f95da2bc454a8cdb15ea275452e8a1d084e2bec4068af919ca11147f889af136226a44ab8981113e319475e93bb257617bc0e4876b0eda13f4492805b001a047c428536ba3022bea81cc40d06da11621dbc733076e075481c528d888a2bd2929c54b1af547b61b98a628b3f1ed43dc859ea3b7373c93f51a59a563fbe7f79068a1271ae438a504b903e300a80ec2f71092211443a920529893ee67e1863301ba3d4462791a903d203527a4c5ad1ea203525eacb5f0ac62dda02cc05917a92f663848bd88a0f1aa4a0f40038006141a5dac7b717693d0635493709cc71aa48494ba586b62e92699c32b1e8103eea89822281b31ac4a6d408981b20222071c0fb01110346068808881ab035404440d381a6022200ec01d01c504e600e81388037006c09c40ff803603fa4fdcae911f627ea5ced445160528ae73780f714de10648ed85c2932b18d47af491b8e8e1f5c5bf478381ba18d448d474b80962e7229bcb5515c62cdc588860b05de0d3c69944e399de0ba617487470fba1f5c3668dcf027a1d0438d8f2d09c62cdc5aa8b7f0c162c9456487f316fe1f9c4da885b136226045bc8aad151a293433e8f39162228ac1dd806706b60b345d285370eda3d2421c44e39b9e26543ef854e85d34694a1082e9234a1f5c3a387dd0d9a373c3a487410e36138c8f68b7f15922d545568ae3166e182c17783510fce3ee45e344e38fae1d1c3a091a5084e1f74366871b009a412c5bf42e98e82494c51f8e6307d646943eb86cd0e96373c3a481a107120ba4271845b02c2407492044e39062138a174c38922ca115c17482a907461e0c83f5253a8424692731ce63234a1f5c3668dcf0e921d048f692278fbe49028f6c8310c6a3f8e0d28fe2a0972de4564904b155946963a387d70e821b348d287df2089469628f8b7e9d9308cc7648b7f15922d545568ae316222cdc1a8949c9d933b245bf519380ce2a4a764ca4d140a2a345648b55155a2b8c58894b1166e182c1778de907ea019c1f98da301921dac76450c9936a030c42d907f032210e2824c9af11662382731c6f122411b363eb86cc81af18d406b4e0795a62d145758a9d20922c026c5c49524bd28ae6da8b108d9b1f7c36649958d9628ba366c7470e82272c4ca86cd0f9126561be836b1f1d0ab623082ad08b5258ea6f8b608cb728ac89280888a9f196c56444519fca2cda118c5a912c6456205dcd8b23120f4c1a18c9f08a20aac8c991c5224a08c440589950fae47b44e1854f01760c926c5c34308b20aac19082312341166e3da87e70b361b0a5cbc52d08b611640af828700dd115632694e4855b0ab48d0423388aa2cc41198b1f1c0e11545988233163e2de45cb8add234a11545988225169e160c8fb88170cc62b0c84885c105de2a9c255906126d52e5e5bc837717de1154598823327a517de07b8377147e362ca259252898f508c3308da488ab53942fb845516b64f745bc44558bee2e5c5618e6315ba4e1c585834f08aa08cc58f85d11682405c3e490f70f86041455384c70b5a08145bb85ff251a43222fbd3871616115423c8b9715862de42fb838b0de642445f78b65101a2ddc1dd8d1b2a462db22fbcb79270e11545cb8ac31cc608cc2fb8b5b244e4dae3eb8b6ca51b2c7c46e91130ba2039480b8b408bef205c2fb5227954e2c2c56e92270f9e2dda913c205069e0bbc58f83bb0c0a26243f58b41135e405c46e80e5222517de22a9091154e4e1c7318add172e2b0c1778233163e1f5c5b686b10bee32bc4c48b4123a3198c2e049898962162483045f7954e2c2c56e86670fb62bd45e884ab244e) (ReplayFast.packedGroup 6 0x3672242cfe70fc6340c744868725a63b3c51d938708f2121436091b5120e51042d788d51d26030c6288bf9099e3f4a9c3c68725a60eec7f387e31a063a247678a3b271a074ca208e92a02b40545cd4d039a0649642648a3b28824c8e6d2837701ee2e6c51f8119237f15440c19422865b0cb48ec4d038fc6340c6a1d4970fb25302681c7e31a863a242588ecf147616242e88d9d105a46fc7498d0312c223341778cdb23b146fe2e88d9d213a28ea6a1ca3b0ba2350c6ce46878fc60ae4a2f91b714750ae615c8d9d0d0e17742204e7981aa045a69fc4bd091e40824d0c04b1b4a34fca218e9710f3060c00a46879cf20ae46ce938714761a1c5c987e310f21efc1f282e50df636941a048798d0e1f6c9a782b91b3a1f8c3ec94970c0a26644cf8c4b12ca1fac6bc83a523b2438c51d8b93103a3b3c3f18c91002a202c3b286e10dbe07fc25591bf0b923a240bf8d4910f23a4a343c2b91b3a1f8c3ec94970c0a28ec40e871b0c964eec2ac85471922174c92c867305ba1df43d586fb07ca4c8c3df83a513421a1c22e53bb8572367451d871b25fa19cc9c3c5d324b14dc641982e520b54b368958fdca0b715e482d4e498c22392215cca3b10661f8c0d39387236a4dc4813937b1fae483403682e30bfe15c496682b9138a4df420583a523123a249dd8d7a85731ef451d871b0fc60f943828d7b0f561e241d282b908b94b363f19387236a28ec41993711fae48342b885ff26f60b8c0d38b93002a104483989c5074a4b329b8c1a7147620cc3de871b1cf2471416e840f138a4dc29e9d00722554eee1a991d8a70f28ec38d87e3270e15e480894c0a70f176c220537ba2563f5a9b8d2fd0efa15e438287aaa6d715c49714c5d98ba237a9a7caf30e4a2bc299accad0d394b8e40e92e28f131eac72e8788a6471f8c966c3e51af53f9e3de87e328be29e44f88a3916c628ec9918c89259a0d341c4838b06ee28341c18b0704c23a4c8ec92d1120e0c544c581c7018653043ec8815292e53f42c48f09167a528c3e185af0b5a04f42948fe723a21912991c7e328be4b3446d838907160ddc9cd8b6b260f1f6c08f52cd8fc6517c51d92cd0f8d495e171912a9b5f14942bd4d9da6462d5a2fcc72d0e4a511a1f2d25707ca3a4c6d7945f06b23a242fc834d24ea1c6c9838e6f14de24f40de8d9d14de39bc49e81bd14b603dc99a843d06414cd672e934711a21c12983c3e5260e4962991c72516b14c1e1a685f907ca495c6d7945f1d260d6474485cf236a54a483283d322020d0c20694c0a5c312642d75259967e1c9459e4dafa4ae17e46d79274a4af0f942fc92751d2647641af945f105e0cc28dacb2f0e4a2cb2220cb1d0e4a2c6a1f2c5f9069a49d455583e5158e0d7c92c945e87cb2aac2fc927507ca3a241ac8daf28bd0f962fc834d24ea4b1ca2f83e5106646d42209065253946d67378a1688171024205801494b746d473743e5a98249d41a685f9258e517c38d840d193e37841a18e6f07ca024c3bd8185142d0f964e18a5b10163d9497e869307c917e61a6927524ae2aac587836106aa0d6ca2f8e89158e3ed451f8b2325962cd466d882d289617e292bc34d1d26495c583836128be1f1c93a92cd902a530292bce93069a49d43928b0906c20d541ad945f1d1247647da8a3f163a495c59792cb81be214c8aa882d2109495e392927519b620b4a2592cca3b350e455f50f585c601ba0c2d1c5101502fe05f8185003502fe05f81850271338e40f8ce2a0e7067ca775011a41a4bf48e24e6385c2416a6e8cab1023e2bdc5658e7f266937160d881d686131aa46418c4b119a319418487e89b43069c41989c49acb0eec7404bef823e2bdc1ab8ae50656047c57b8353260e0104558497786e2495a4a3cca505db071423740d78da649fc0f981eb01ad051e6b2895c823f051c1768ae9044a2bb44bb86f1023e182c3008af920ee2bba08fd34f12ee051c37893df023e2b945f7878b20e62a541668977028e3cb456583550de22bbc3418cd715f61f3c57c93230a96251a08fc977028e3cb45658ae517de1e2c8398a9506aa1bc41768ae9044a2bb42c18da115de335c08f8e7f283e2be42a58ca5216e071457982e90da536864bb81470de24f7a5f7c97726d62bd24bbcae705da25dc6e88aee92ef25dc6d0885292ef25dc565949d152a0bb4574822515da160c0a38d7315ea2fbc73f90b726f62bea5f7d1f715f525de6e282eda69e25da155c25d051e070c15582ec92ef25dc5f78da1902e2bea5f7c85317dd35ce3758bfc92ef36846b9941f12ee28fca684da192ee2b946b98a3f17de2a54558835b1b422bd41668e6315f61f6457690110f9e2be2808cae515de152c61089b510b610e40c88d609cc735cc9704da1828e1bac7d38bee9ae72fbc79681469917500c6504bef92ee2fbc0a38a7f219d2fbe57d8d8717de25dc3eb8af515e61d9c3e791d897df051c3758db915f525de1c58e35028f051c57d8977102a42424bbd34f20e6051e6458afb028e2bbc5f7834d102e2bc454a86a91b0e47dc4298ae5156239fc9658acb1ae625dc57c4d738a9635cc9c68d8d8bfe40420a3ca9515f61f645768af1269e2b940a38821102a2be4302885319b62b2c6b98ab0828f4d3c5728a9515f6322c6c687030f8620340a38af9219e36826c6caf5269e2bec731934f15ca))) (q (q (ReplayFast.packedGroup 6 0x32244b28901266212bc21c8871028a225a151cacd15262b8497287df15b504260518f8f0fa213fa051c817054635cc9ee87c70de2028c61f810909bd028e151881710a635cc1198cdb0f8e0e249ee86f10de61e7c05187db100e39fc3ec86b10f9e4eac42e8ab503fa2a4242ec6b10ece4b9454c8983153d201e3ed811f0fae0a8c40b88531ae608cc3e3838927ba1bcc3ec887681471e7c151881710a61f5c6b9823319b61f1c1c493dd0de61bc43ec8b4d154a2b043ed80a282f3184443440a395b608141778b1d09622c244fa8a7d147a047ca4783a71baa2f4446d88df0d661ad464488c312ca028c747839b02f212bc45d812b1fed1e7e3eb8b3f0546205c4298ad319b62ae49ee86f3153a1f1c1c48b011ae608cc1a692e5255e2d144b487d511c64c7a26fc6630b823adc89d41fd83fa39ca160c76d27e50a8e1518817100e4f74160877d0ef61e7c5f880148583364426f82c1102e217484387db0fae1f2c08f87c718fe30341a68e7f0f9e310455c89f11539217626f82c1102e1f643eb87db0f9e1f1c63f8e71023e0d348fb872510ba0bc45ec44df8cc6170c50693dd102e1f1c33185c109be04243524a0d902e0a8c9ee8d910cc61df43bd879f1bed0a8e8fb82a2924f1f3c5704877952e2c0c5668b0116121624933465f8e5e1502238c7d71d9d0a8e85582c10d5228349ee8a130fb6047c1518aaf156a2acc23886f915222f4425584b123a22ae2238ca0d1b210a8e40b93dd05461be4a8542a38582283440b87c7069a4f745098a3b0fb6047c3ec8703104211c415186631e4630fc2e087d707d60394255865f152e2c248308acc8cbf4f9c46d93e1065a029c78744718fb2205c3ed811f0cbe1f1c1a685830b1211c43318f23187e170420e83eb020a32bc2d793a7254a2b4457f94fb1625197e58b8ad5153e2c0ca7d8dd488e32c5498f8b0115a653ec54e42a38d521c0c410865f023e53dc43d8877119a34b4a7a88eb179231444b288db119e12c46218ccf1a1a3f349b4892717f6283c51982a3039a075454b83ed21a634dc0938ec5178211f47588470941b1f3c3eb8e7127ba1bdc40b87c7069a284c51d87db023e0b047679275188234fc69e8ac72156283269fca93154e2a9454e86630b86202c07283eb0b8212ac89c4d3d8fb6074c4f886c50cc6257440588d707d6170c2e0831317f60394255946d16e244e45704c419ce24f7437b88170f8e0d3408f82c10fb242ac42ed2751d9e21745ecca0d158d21765ec858910ba2a7a5eccbd91a5a254c4d486c51aa24bec5d88a9697b32c2c01a8aa68e4b2cfc5a2872529e128ee3ed8e7f1427205c4294a0d95662a2c69e49f1968a2d048bf8b3e90bb2d4c5a7917f16990b0685582c0885f067c00a42c18582205c1958a0d0f8d0b063ed92f7023e47dc42e882116d2098455f8b0715b20d3c96887d9169627c451c8a790cfa4f7437c8aa32736236c46e8c4b1912230c7728901120e028c8348d37035e3b14093812b025a183c42288490fde226445e872b0332095c160842e90bb21743e78b6890bb47dc58382610fb64bdc3ed811f23ee2afc56c87d916961f5c1a78b65211e27c451c8a7916c60cb4767876717b246948e984f909ea533242cc71f20f91a1e7f78d788883320c62586c31b1a1f9a1f2c32d07ca2b642208ff3159a3ed41c58a93070633a4509444187ca2b6419691b7159a51048678a9319d22aba1f2c37710a64b1c3e48fb5102a1be451f92cb15922c441968b6b19d22ab2196c7e329821f8c16d945f065a11048c08a3a85b71f8c34382db10ba266462594c10fb2525c1f291b50c1621621f2c7e30d0e4b4c16d885d1346216c4cc8c4b07ca5304196844114761c6c6208d9d0af2206c72d91d9077633842ff869d0d4e47140c8877d1a7e10e272dd39101be1f8ca608a3b1882367440d832d088215e416d885d133e259462883e51d263b3c38d8d7b074a0c9c6a181c51d1235241028765044e34fe15e87ae98831f8c34382db10ba266462594c10fb2525c30288598fb64bd216dc7e329821f64a4b832d08821a1c9698a3b0df631046ce86050bb2174c8da92591a7e340c16d837f23b22164a218e8890b30eec42c42db85b6023c0258e1d041a463c8664d038ce6438c8ee4c4194760cb422086fb0fc6530438d85791036372c3d491c50ef600543f194c11476206c19684410af22fc60ce86a4937b0dfca88485d87ca1efa02fc4bd097e012c62081170232034c0ce81e317e2017a242c04b297e15e472d84f108e6034c9ac8116885319944de432d8fc653043f1848528be10a442e8d9d065a1f8c242945f0d0e4b4c9d68e8922861f6c4cc9481269d21763f184850bba517a196c32d10b90a8e37282a30dbd21763f1848528be10a62ea9258865b1f8c51d832d0bfe53043ec94970b0618148da8d9d10ba16b2196c7e3090a517c34392d308523a2419694970b0646d46818d7b074a0eec8ec8d4386d24192681c7e3090a517c264868725a60d748ec8da5202a2e52196c7e3090a517c34392d31a0635ec1ae832c9a071a1c96983bb065910a63f18d430d0e4b4c3f1848528be0d5c6bd87b90b0646d434392d3077647641d287e3090a517c8a1899f18a20d5c83280df06fe0c9c74981c5085204da360d0df0fd5121668184c9147612148ec941b19b6433c41691b50bae) (ReplayFast.packedGroup 6 0x2dfc0fe8ac925e62c4479c88311dba1f0ca6986f325fe0424a7c42ed9c6e405a0fec9cb001e29fc5928b7916fe421c5888b73155a07f40868b46801f2dcc5bc851b00662dfc38f8b61166e310c1768aad001e2c9468a897f12ae275c5b58ce71b0217fc8608ac893af310c5bc851b00662dfc5b9871f05da2ab44eb838907062c440338ac893af146c5b98b7900662dfc5b095171c622d52007c51b0066003c457cedd0de25132007c51b166e2dcc5bc803316fe2d845b5875b088a339c5aa85ff218216aca86800f24610bb628d803316fe2d8459b8b7907160bb47368b6b14be11145aa42ed96e61ac45bc871f164a378c4be844119de2daa019cb3700661334556403396e61f4c5b08c4313ae2d1ca7c8f2704362dcc621803309922de43588b11059a315c5b5940f05da22ba4ebc6b116f242f458889d7188e043c5b58c578e3a40fc5648c498c86336a087c6f1093a1f2408785ae988f2c445bc84c7159221748eb49d79622086c5b08b25147e257c57195251b4a35845179070806700cc4eb451b96e6146c6248c57104a322a4ebcae316e62de46428aac904b164ca5889d721f2311c5b5882516e62de438e8aad18862c4460c903f15921f5411c811e988f275c2c994b121f220947968c198faa1d62412c825188e306497f4c8b96c22de486e8b7e98af146c5b08b7316f243749ea4c498b2608945b9851b180e2dac5bc871d16c2164c62194b1131a2dfc62b8aad18922b8c642d2670faa047a62bc593180e1bf486b4c498b262dac5bc871d18922b243ea811f217a08e65568b61266e52c45aa86ab16f21c745468a05149a2c44694897b12d6192c11c8ea098932ab45b58d51190625f485e93d91621301e5b086f111f9146e2c9851b27aa2dfca588c0720ee31243ea86f31fc21d62624cc070b262dcc5bc8c491592315c7f08ae305de485262bcb79180e312437e8fe125fd31263ea94af164a1bf46c484fe8117047c17b808b29d9301e6248823180e421c79c87c715922b8c1c382ef1fb1301e37990871e724bfa423c6b11a923ce4571451b96e62de438f85930a361f9a0beca05149a05f459b884710f5146e3058c0688f711ec28d4c4384664f5c6218b8701f634ea621cc4304661d9c07d93d70f92361c1c583771bad310e11987db27ad310667092f31cf504be447812f0be52fc63588da28f8b0df43e242c985921cdc68940fb94ce1f3c07d4bd9874e323247dcb030c0a2c3a263c38322aa544207dcbd9170e08cc5f880fb0de64f5c3ec80a311f6290c51f8767161239ec2638ac118863102263caa5059a33841dd835b136226d44c0885b087206540c984c698870e0ca59951091f723ec1194c418bae2cba47dcd8727ad03ee5ec82330e0603ec47d83871b624f5a47dcecf17e22e1c3b393d716c62c24051838b148639ec8888cd911f611e43e385d1167e16bc5ca80c3151637a456d89bb01ee369433c80d497e31d9c58e4bd984661bc493a8b871d9e1bf43b38b7316c62a943ec80a3169a290c22289af12ae1b146a881c515822f64606836b064a54a459785cb1bce2cfa5ecc6fd154a1bc45b187d9169a11144d789571aa22b044d889811a8a22cc0518e7b1d9e336423c8adb040a1b942558d6316120d546da82cd045a1564a5a4b8796ee1d9c5b84a67a7ae2de251dc99f12ca35da519c8c318960eac6298a1f8bce0e8233fc3c10cfe40da42ac40b002a4ebc1088854942703dc2148da50142198400a4285881a0dbc0d38811050a116a506c3d7055a0c824ffc5d515f927c619281f318ae0c8a4aac78f0f2e09bc14c8866917719346174897819e002c9f748778caa195c43a485d893a1bc427884ed0a8a322a41bc34d218216b47a88b8713760352403cc3907ba30e40f98807064d205e24b86d6900f30e40f9863d189e16a436b479f8c0a3f2234dd4851525131e55282cd163a36fc689876b0eda1cd439b8872895f2dfc5888b6b16f23ea45564423898e2de2086c2a319b60e0c66b810d21822e5406f869b0d1a18c483f8836821b0a8c66d88231fbe028c3cf8cef147e04347c7838301ee31545378423230504366778cdb10460e0c05184af01ee04323cfc2250546336c411823301462cdc347cb7f16d61e6c5aa86a90afb182c66c451f937613aa263cb7f16222dac5718a1f15590a8e08482a310464f2a151c1091fbe08cc05182a31592131c2be8ae305de2dfc5888b6b164a0eec1a7872f0a3e2eba2bec4291b4a198453344c781462dfc08480a31fbe2b242a5857d15c610a4263457d823e08cc1788b1116d62c9432f834f0e5e147e35489af1436255c5fa80c31aa61b0a151c2a302121c0a151c0a320ee2dfc0518109189241dc3e48fa7046643dc151838f24550a8e1a68233023e41145bf854b05464dbc3978b6a854726d442d8ef2821333bc0848fa720ee3124151410999de28fc084882310621f0408680f70547028c28f410d92aa170a084ccef147e028c3e38d8310a6042464285c30b8a198465784c3003e0a8c2be81a3021a1a3c2d7879f0dae27fc14487fd0a3d1e7e38d8c4f1d9115f642980a302261a9c0b1801d0c66147e7c784af8fbe505a151c57d0a4e01b44ff410981462b240518d83046633bc42980e50f8e04243ea834d0cfa0a8c5bf8b11149a2a345928aad230e0eec28f82cd11b6237c46e83f507e6)) (q (ReplayFast.packedGroup 6 0x3eca155cd79159107d6a8f89608243048406b8b79105a07d41558c8f219d0aae56481f501ae2de45fe86eb16d61aa455681d302422c944108b7f105a360c4298b1115c60eeca8f938d116225847e984cf1aed07d60fa8ac9044a52c406b8b79105a04845568d7316d61e6c0e986a9183a254c4298d3515c507d606b8b79105a336a06bc78b073e1e2c007831d16d61f445bf84af10622c440fa8ac907762ab41ad80d7059a0ba415581c5037a1f7ca768f8f0a9e32343e08ca685571e2c00787df01ae12bc418831d16d61e2c00787d103ea0f8c1558423a67a46a20fac0d7095e20c43c5800f063a2dac3e8882503d61b4c3e0919d0642037c00f8fb70fbe4a1a06bc4af063a2dac0fa8825084652e406b91a90f8207cc4f886d7092e0222412c78b001e0c741748b6a83eb1e2c007831d16d60ba43c5800f063a2dac3e884af155a20c458882cd15920d6c0fa87df16fe20c45888ac9077653b441286d328221f045aa884719c243247d948478bfe182c59b849701aa16b2412c1c50d9e32347d3904483eb1e2c18e8b6b001e1f445bf84af10622c4456483bb155a0d6c16681f50dae1f040e287df023e53b47c78bcf191a22c41f59377044d19ee3ef811e895f214c257451b8dae16ac0e285ff193912be09084230f16003c5568ae3040a433c56483511b062c441668c7688471e2c1cfc121021a4af218ec78b001e512418e811f02421e2c3f186bb073e12bc2118ac90e0632c21cfc6bb0f160484a67431d8d760e3c3f181210f161c0c18e839f159226444bb84ae873f048465890ce863b2cdc112868e84af067c86541218a360c744168823106229345028a8d155a19f42648b6b16fe2c445bc800f0e121f7c166872f0d52047c1d5854123624f044d789b113521dac4ab898111ce319475e86c30f2e07242878565125224ac45c88711782095c1f88121073d0c7618e8ac90f861bdc00787d1191e1f7c8438f8e863b146c3e186f704721f0c37b800f0fa23ce45718b790a362dac5568b7f1b820c7228dc6f10f86208c418882d09ff003c79687df1f1d0c765bf8303001e264417486f11dba32843698831044a071429b42a390421f440074239801e1f4425741fd80da14b4a1e417d8126023c33d41099ae63fcc3788db91622042453f8ac882131bc46dc8b6110420d3c1dd81091f323b7c24e81c529be3292084c3bb16c220845b9808b29be4fa43f5408b811617fc7aa408b87760d3c4a340338bee3202007cb7916e6003c4d7895702122b240be87d300662c9487c8aad1b022dac378907709fd00ce5b9800f135e04245bc8033155a13244d889811a8a310c7398b4701164d241518b60811742f40be403399de05f40848ac9001e26bc4ab8b7316f22dac5fa871d1f9e022c019417d801e26bc6a28b7316f20c745a38e7303fa0424564800f135e255c5b98b79164a05f4a6c8831155a3b746c08b6a82fb2c9411c831d168e07f433e810915922dfc00789b510b626bc46e88d316e62de458883bb21f22ab425782cd06b6503c796843926620bbc869814502fa4eda11cc31d168e07f40848ac916fe2dcc5bc871f001e26bc46989570a362c944128b11077608e48c28ae305de0ccc1a78a1b038a030c7f2846f251e1aac5b5423996fe2de411c8825a9b220c45568e990f85146e18e8b47001e26bc6a28b731ce62de218ec10903fa2dcc1518b7915922dfc7ef90f904732c449728aac83fb2dcc5bc8b7f001e26c44c08b6103fa378c59241fd83fa43e455641fd82122b245b98b79001e26bc6a289571b022dac0fe883b1db907f65bc8f61255e2b8a084c00f1352227c4d88971130226bc4ab8a8d140a29345b98b7918860424556831d16d61c745ef811103fa2dfc41287f11cea07140e481d108ce142c65e811f04a2421c5b089d7256e1e3c2ae82390b262f945f3809684732d845bf86ab0e3a2a345028a4d166e258c063822516aa52c4328896a83fb07f43ea811f18862dcc18e8b6b0fa60424019859311de08e460c431d82122ab400789b1130226bc6a28b7316f2310c28d8b25063a211c6198b61180e44749a44c3398862dcc00789af1a8a26c44c08109155a146c5928c33108f2de45bf871f104a211c4ebc9d716f10c765bc8109155a146c592800f136226045b98c43063a2dfc38f8825210e275e68a8b60904b2de46948b10863b2cdca5c8033189e208c3198fc3063a1f1a28dc6f102122ab400789af1a8a2dcc5bc92af19622b8a084c9cb07022dcc5bc8c4316d6297c38e8b55021237ec59284cd021a2dfc4c78b6082132dcc0078b79135e351408444ff904a00ca084cb471ce630c4592400f93ae042427f8b7f16e62dac355800f1886421c28d8c3107022c940869293168e2584661451b89fe2dfc5888b7902122dcc71f83bd16d61c743f3814f13ae1aac007867d0a362a345028a4d18862ab49ec897f12fa255c4b692930fe214545ed836b039221947b784f90bca2b8c42182fb10f5275e27f800f15922dfc5bc8b7325e63f7c58844ff96e62de40848b6b0e3a146c59b800f09fe2b24045c8230c661f1c3ea834d0116047c7e185ab018611e4732895d11ae0c5418b83a703a62c441c38aac89ff003c0fec823191e421c3ea8b790f8e0e0427f4109801e04247f0800f0212208c3e186f30faa3f7c3ac41098a362cdc0078b7316f2) (ReplayFast.packedGroup 6 0xaac5b08b7d0eba18ac782462f8fb22df43118b7f0fc22bec3178ac907621f643118b7f0c5a2022317c7d90c462bec310914f16fa2dfc110862d0bfe07cc9278d9f162108863ec839f0442188c5bf439f8fb2088c317808a846307cc11886d8844319243ec8221073e1f643f1862d0bfe2df415587bf229e26640f78c4b1b6e5042110c7d916f218b42ff808b16fa1efc4cc8c4b1aaa0882324c7d90ef22df43e68ac9283219223e6c7d90ef21f345be47798fb2022c3bc82248f9b1f3418187d90fe6201c59b87792a41201e3ec87cd24121fce3ec914f0c3e20cc1718751166e1ecc2bc938e8f9b1f6431685ff16220eec3e682251af62df23e6c7d915c618ac3bc8bb9011607144908b7c8ef3456431594a48c5f1bcc111462d8fb218b43ee862f16fa003c959875c8c5f1f643178649a29e456491b462f8fb21de4564879b0f7a088c317864925ad18b63ec877915921e6ca0881ef0c5a45641128b7d04461924368479b81162ab41af8b7c8ef30d343ec87f30f9a07cc0f8862d0116088c3bc879b00ba3eea3e6c7cd06511fce3ec87f316fa272c04547f382c61ef43f981f300de14b429482230da11fce1a683210f9b0174a08479b8ef2423402e9189226a50423bcc34d06451d1e57183591559192698187bd069a1f64181835f26764b3c5568649166e4564315861f03de2ee41554649a6061ef43ec93990b2614a43ec82ab0c920b940b2815f08ae102c75680f7134219ac78c8cb68c471f64311862916c22cdc3e68f1c8c870ebc99242ab84aa2de45bf82ab0e5e190c4cc8c4b0e8e258c8de474796fa2d8477c825523d60954155864313322d845bf8b790e5e2b242648c83151a31948f086a913dd190e5be8b610f7e17742ec8ed5164a2cdc8f58ac9257e0d7c6d280f717362ab425f804b1a72028443c42ab96fe09545be8b6b0c861c6c80c92c5247226b455682ab18ea1efc1af91eb15910aae38d8ca1044649a424e8b7f135e2e543ef82aa8c872d849c98b6b0c862dfc5be8b610e8e2d5471089af18ea177459285ab145e19143bc8b7d0f7e2e5456486d106be4a423bcc52d0b551d1e5b586430ef21d1c31385aa8ef34b141118ca08e8f190c3ee876104464b5a357cc230f2d190e5be8b611e1648da12acb7904aa4ba45928b7f16fa2d842ec8b370c862dac3a384990d5e43042ff8d7d069a41ec89b46af8d5e2c423a3cb11172a1abe564933b23dd190e588849d1eaa2e542ff8ac926762eda18fc467091509565b08b7d1df2095441e8b7d16c2190c5b58f05093a201c2d880e1189e0c7c3fe464384aa2df49558b370fa2190c5e4899f2316496a321cb370d7633dc23c8b948a7b24442444539897214e429e85ec8a9f1abc280c2fd1a5909563ea8afb16222df4564933b0f7e26646448ceb0fa22dcc3ea8b61159249045be933b29da3c7459b8afb16220e9c5bc825516d63cbc6ac8f6a84ab086c35d87d316aa2dcc1d38a05149a4f5c698916b1332267c2c8858f191226044b2949124a2389442041118d5621b443488c11092119c08887170ed209521e3c86d10d223c44319375078d13fe934920286fb03542d742ab85562bea174c28902c201ba082d421020908e66aa8b3e82432d343058b2e821315cc24d84f0820b13fc3ea8a7f023e50c4026408b8116003c3e88239020a022c174812106fa2b24007810916fe1bc436981c51e5a0894a10853686fb041411c808b0de20ba4368849b0da607cc796941322ce3e3a174c23901160ba400741098de222bc3a38ca0811708e40458ac914fe0412045c10501163fcc588408b90422dfc11c81050992022ca0782ef25160422045c82116fe3cb457182ef011508e60908aad06fa2b242808b11047220849138b7f16d6530467442398a020df411c8ac88a0304147f9800f289204141be8ac91fe6003c5bc8aad16d6074c0908b61096a1f745aa44b5896a1112257c1d306b60eec6708ce9194a26bc39d82f505e6234c280901e86fb0df45888b6b0d5204140908aad095e2b8c102835516220e0c66d94330ef2190c3ea94b12a0a047a257c36b06fa041409082a30ef10df6556812116c204145b5837d095d12d6a2b89ae86fb3fcc5bc88ef16fe1cbc1be87c90b6a1aa42648a05149a4a048f593970a9e2cdca589337131a2fdc6968cd9135e1b94883848112ae14fc63284b9038a07244898cbd108a0bfc08f44af82422ab425781ff040a2b8c4298deb20ce3aca257c12116c204145b586a91fe6003c3e88b7f16f21cbc2a7879b0f72227c5fb8709168e2ab45468a4d0dca441c25b84b50eda12bc5aa8ea124d211147f885ef19b226bc28580b512ae13f4016885112491e6e5a38da91a5a2cdc4e994f88a9f1cbc4a989a9151e388423c8b55172a0892257c1051fe60e7e3ee800e820b04845b08b25020a3dd212dc0df13e1041651f8105173635848df8da4820b28fc1cf8b3723922b240828b7f104242f43ea825a85db08141a881d32a3e3d1212dcb11023e0e9c12d4105947e0e7c59b91c915922ab45718b25024201340828b6b24562e640e986a92a3e46dc458896116223f4c6bb83bb099e4e32082c121147e0e7c59b91c924822ab41028ac906a212bc58882ed0bfe3a142d585ad020a405a257d1b70fbe003a176c2ef1bd2338406189af0b5e2374176439f964a04843f9431d8762)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167406487f91199113e3968519000e113c43c859d165127060d98c4b1a561c6c0bf892b0e120cb44288f7d12c7206c181834d06be09f417286ef26d61eac3be801508223bb243cc5190122230c1d882f10d72201c4664851989605fc1d887eb0bfe06cc3ec822119120bc48598f2110360d340d38fd70cff3d948e2417f989634ac0d987d904420bc443c817f0fae2dbc396867f0fb24eb4428467f8442024446183b105e22b7c1f690691976094c4b1417f90f205fc62583b10fd634ac28c878b01223224178835d119a303c723867f1e7a262c7ac487982fe312c1d887eb1a5614643ec809105e227645108b03119a1ae43eb8b088d731ae4396887882ff312c1d887eb0bfe06cc40d87d911860bc44e08b030b12179c580839d0cc630fc1f593eb0d423c8c2b8817f2741270662583b10fd634ac28c81b30cfa1f6411080911186322417889c121660d746758c0f062a391c13b859d1ede21a451488069383312c1d887eb0bfe06cc40d85931382198c61f86a1020216b24e0c1b30cfa1f6411089c118960ec43f58d2b0a3202444618c8905e20d746758c0f1c8e09dc7b788690b1228b440349c196a216245a149918d522cf24a3c77d238a1dec4a3801492ef29144fe8ba892c725b44618a4513fa2d4456f8eeb025604b4762901d0e560362224c81b101632449b5857105c6112489586a292871f64428c85116a124ae0d987d9044202444618c8918960ec4178892b0fae0cb45a68a3d13ea2d8c4a187ef17f6183c30881d510d2201c9f3492b8366088464483b1125607146dd87d71287206c0d3830316de0d7c1a9827d15b610344e2492b8366206c4958411081e00548e2936b0ae21124352492b8366206c4958b932936202c3bd8943128f1b4c40d819f182124ae0d98663238a4bf42bc82210fae4c045b749118dde4292428c8251685084e1b7840d1726202c3bd8d10836721443ec82211912312c1d887e305e234ac3f5871b0bfe294c51b8e9b042606cc5a489110e3e2d3c79087d906060d7c1a9835d04fa2b5447d86ef05ca10348528e5d272a1df4539491183661f6445741b38fb2088462583b10fd63a6c4288a370fc6294c695871b060630840d9834d06be0d4c1ae827d15ae2c142068eef1bf226b45c541b38762312c61089ed146a1fac30885931a56146404888c319120bc45fd831504ee21b443488c11102201c46681b3112e21e64618eeb0e2221e2403c5e71e1206bc986421398960ec43f588511a5614640488c8905e2201c6108611146a27b41098bfb04ee21a44888b5b1eb22074582898b1466094c78449118762312c4038c2113da1fac69585190c220244644821317f609dc434888110da230417883150fc61f64529859311e3230c71f889684270ec46258807184227b451a87eb0c221f641108e9b0fc634ac28c809111860bc41a6835306ba2b5c582840d103a3bbc5ad8df91dca38fc39b858910da233446086b50425201e3f187d918960ec43f582211d362d24403834d06a60d7456a88fb081a3bbc2e98df8900f1f6440348ef9c7e22be3eb8b4c900f312c1d887eb19120bc418a80c30fc6201a43ccec50741214635d8850810732241d882f106ba33ac79e8082904b16244c5422184422094428cc4b1a56211e3eb832c89ff09dc8d9873e844308844128c4b07621f8c5b5808b1a5613fc397909d16f116061108c4b076216045aa86bd9d022cda2c0c22118961f8c05186bc844320943ec8b6b0442322464183b105e2089435485ab1a961602420c49f279920966448c4b104a1f241a68d2b1ff22fea412cc4b07621bac379808b073e1fac0518825268638fc3eb8e7a904b0e7c3f186f30116028c62583b10dd61fac52985931a56146404888c319120bc43e3834d0466303c18a8e471c7e240c404c86d109e23044418896900f17fc2d68a528fe701ec09846bd94a635e22c0c7c90b5a0d347154091989602445428a8d29ae028c7d58a74812332241d882f10b02030c029804f00e601d402880710122511c18c81cd141227044618c4b1a561fac67f82db0d7a23343ee8a710bce3c243e6c8bd264916062c08f7b14d102462c08a691912312c1d882f1012229c469587eb0e3617fc2d6877981860c640e294108123312c695858114d21c6c7c385ff0c0a29d43e6877906ba29841af835314a229644d68091103e2a32048ca65034e3f5c8fd86a70a8e175400a809114d91f363bc835f06a60d745288a5914c21bbc17288331022397420547798b0229a4644901a8b03312c6bc85930c1629c42c08225150916063058a710c2629d464483b105e21de42c0859d14da0c547ff835314b11de617883b10c1629c43098a7519121de4064831506a629647ff936c8ef30bc44668c4b1a5601cc038804f11861de444688bd0262021c986477985e2233450489c1140d1cfe35e8ffc8c93094c6e1462f85ba20cc0d3916f08be0174254462d80da01a4323462394de24f477742318bfe35a2110c7d9044208c43ec808b07161f6439f808a8463022c3ee8a5e84431f641108231287e022a118c62f0462188c3ec8b7d073e2dfc110862d0bfe2d84324877922b207bc36c85a921022b246bd83b11bb91de63ec8f0484631f6431792390fb2188c5bf862f0bfe18b45be86490f7e266462587eb074a0e7c8ac87e104624902324c6230fb2) (q (ReplayFast.packedGroup 6 0x32241d882f10f360c540578aad038e3c549cf8a4d00520fc40488c4b162234ac3f58519029a213c7ac8949089e136c30e86b727f102ae041822116fa0c0c10d814302e602ac99d817882e7050c10d8083015e00a404888c318960ec41788b61184234ac3f582770a32213c27f888f119a179c0b9800b035e4caa055c08307e22de4172814304422df4057809111860bc4181883301560d34967880908160fac13690691976088c0d7826916aa04b439e40ab81060fc45bc80ab16d61bbc1d880af038a32241788315018620cc17287988157020c1d880af038a08841f88b7919120bc418a87790156030c41982e5028602440ea81cd0e7a1e660d383851b4209b41218061031204523bcc3b105e2020c1f88b7911860e741f58da08e7b086c52680291906088c37786fb16aa2dac5928e691dca34345dd414381060fc45bc822116fa230c6448c4b07620bc418187eb0c2e050c7238b61073a4cec96783eb1011179e62583b10fd602bc4619069197606bc2f381728b3b199400a44db815e00a46258d2b07621fac28c82770122219404182f10606113c466804d1e261fca0b9c0af189634ac13b83b10fd61464048802910da230443488a5109e223c46182f103b233fc99280b7026201ec0b988f082ff1d04a08417985e20244057802918960ec43f58d2b0a3213fc46682770cfa322418a859d1ede05e47be8a2882f302bc6258d2b04ee0ec43f58519005202440bf817884db069c8b7811d8ae239743d88e5f00ba1e62057cc8905e20ec418c802707e202444618c4b1a561fac28c814d09b61aec057811d109e3d644478883119a1c441cd83a102e602ac39e8130823b322417883b10632312c3f585a302390796181835f04fa0d4c41b411d99120bc41d883191186312c695826d074202ac08e8f4f02e60fac26d87eb029a1c6c35e80c31b761f8c181877906be33ac1a9827d019e21f444581310bc630840f2883795ae368456641e583ca2bfc529880985ca201e419881083cb1bbc36986d103ca125c9ac80c08ef3020c1108b7c815f322417883b10632312c3f5814d1a560244461859d015e1de41368f4f074205cc2f38ed68ef302bc2ce814d0a32009c76144db99120bc41d8831918961fac0a6802709b6167405780cf18960ec43f58d2b0a32020c0488883109e40b45b544db85e2312c695832d0e1232241d883190106136c5b5473d9d02033a26dcc4b07621fac0a68d2b0a32009c04888c305e240b4815884f10da223c44188c1112e4c9430584da8d7b0fc40418b7887e302444618c8918960ec41788d2b0fd638fc481851907e2164c35e86110e7a0c6401388088e7b1af44618c4b0762020c71f89030fd634ac28c80910c2200a443688c11286179c45383f10bfe322417888cd0e7e086c3cd8f208d7b0fc42c98c4b0762020c3f58d2b0a32240c0488c8906061de435e80290e7a086c1af804d1c8e1fce33e8f6e8e7b1af46258d2b0e5e0ec43f589031c7e230c39e477998960884695871b0e5e0ec43f585ff07e2164c64482f116a22d9c3bc8f5687e308841f8808316f90fc61f880830fe62cda39ec73d02864c344a181af18b222f239ec029189634ac39783b10fd614644818e3f0122230c178884f10da13fc44788a7118223340ec8943016e1cf23f9c6bd0052312c695872f07621fac28c89031c7e02444618c8905e243c4826886d111622e4453894309b60c541af81d900161cf60d7932c89b7312c87883b10fd634ac46182f10b3a0324466813102e6136a35ecc4b0762020c3f58d2b0a32240c71f8091118632241788319004e0534427886d10d2220c46088970b3a03244668a4d140d136e8348cbb0fe6021a1f8cc4b0762020c35e417f98960ec43f586111a56146404888c305e2201c43c40838122230c6448c4b07621f8c17887d902fe136c69587eb0a32214441b8c0f17f60c547238277109e21b444788831182020c5ce873d1c7e250c05583f102623a047f543f180f60fc4478d00320d11cf65a78e811661020e64482f118961f640d9817f09b6214441b8c0f07621fac72380911a5614645fd827700b625d4434867d0b263dbc4788a411616113c041873c91e3312c1d8817f09b61fac64487d910a220dc723809105e2303c695851917f609dc2c9886d1182213c44188f10629250e1d882f1073a4c3414e9002906f0ec43f585ff1a561c6c3f1830306ba3a9c5858b9d0e5e2c1c41b89ad125727fc580487989fe2332428cc4b02fe1f8c1108303071e1f5c8e644db844205fc0ab81b318960ec417884db128621422a2d1c50d41136e5ba881f0fb2198c3eb8b6f0e3e1fbc2ff90b30b824fac2d584db0a8a47ca428c7d716dd1fe62e78b3882af32241d882f1189606cc0ab87f9062a030c3ec87d70fd617fc2d681208ff3207c181834d06be09f43f587f9238a103c16c8e4e8ff3207c2ff8fd682af06cc40f817f18960ec43f18303071e38fc3fc834d06be0d4c5538add081a069c408815708b647ec16f917b07d2471400a81850a9305942a486a28ff31f640bf83b1189638fc5a78a4113f232245fd844f8122312c1d88d2b0fd6184443c94a282ff06cc3ec80911912312c1d882f10f1634ac3f5871b0a3205fc49587090e5a0cb44288963181e2fec18a8e472946016c4ba89c1089e1fe45188e8114511fe617888791652) (ReplayFast.packedGroup 6 0x176c5348a1314b20d4c52a81c72182470431894c286d70264528836b14b20d4c0208a5486d70554536809914a2012c7e34155869a026452885b50b9e17545348a650082012c0d38e0514aa046c1a980dd14b203cc1b58155086a44ac42a856d244510d604c8a51009638140d3811b01ba0dac2d54155a60a083c1ff806f1c3239f40aa43ff85be37b21b5c499091e01bc98282a385be083c6f6429da06a3f2a114c3d7249907763e78a88813302641b540ed86ca08a4109409981da2a140ee8a81151a02643df834d06be0d641b08a5514b2298440e844f042629d4114d1c5034e47e204cca8d01da2a1404e8099133e314414e8a5505460d641b08a5914c2327c6cb80f703fe29b411485cf038a54a453442a3853a29544d1885b133e3144546809d013208b40ff820514b2365c53093f50756080214eca8d01da0a7454241dd951a03b4542825d1512077452a829d82fe08063ed8a5c83bb03b4542825d15122a3418181dd14c211443c580ed150a086c40f820106b20a1452c420181da2a1415187d714f907760768a8504ba2a24038807300a2027404c809b013e0d843df829d133e268c4c08c5110b636d411693f5086e1cbc1008205075607741ff88e91141060e6d28d6103065152076c0ed06d72a2412ec7cf151903b627f8a8d01da29543f1821b04ba29d4a6b86050a1a22cc1b58435150201c4039805100ea013c029809f1cda511c39785f9279d0dae0768a55013a02641a6836b045a081452c45f9886a179e3eb8c4284bb299451f825c8a1b10d4540809d013e1432076c4351502027404f80ed0a1b25fc3ca8c4309b71f5c54640ed81da299426d8a6d09fe174453a44ff81462a3226dc8b309b62964076821b264503b621a8a8109fe29e437880ed038a14344bf89871166216c26d8a591cda0d341b88a610a870eec9fa450d9502027404f8d210f2d03b621a8a8109fe29e4378809d013e03b445888b30d7a25fc52e87950fbe310a076c0ed1e7d13fe04e809f03a61cbc632903d0f2d10d621a91b714c1136e04e809906a2526221ac21b013a026c21384db14aa14341a6835514b23ed45328a3f259629a41128a710a863a044da885b086a0fac73784fe8a870d5452c834d04360e9468b85cd14da188c0de8a6e8a1b14349fa83ab0a6f297428cc7db1519143626d89011166295404e80991e7e08b40e281ff040a29641b583251f6a037c5378a6514d213fe2e68a6c89b7086c181835b07764fd448088b31f9a136c53e83bb06b64fd448088b31dbe071479f44db87760d6c9fa8901116601c40398075009e014c26d871b0bf21bac77a8f3e8547027404f871f0545136e1dd835b08eb277c9fa41c78bb6071a228ca75089f17648f58a68853b0a743df42a38d5e1efa14ecc1b1e7d097653a85d729a229a2110c5cf038f037c534417f80063c0a0bcc0890b59050e0cf86990eee49b20a0c37b22dd044e59b800f16fa481c2ec85db16c2295c59240af85be01ba055c06f225631e2045cb372542003e04590f9015e022c0558141105a003c0898ac90d9a4f8a089c0ab015e0504416800f1062044c04586f305462dfc7d382250a6e138c77a40ab81562de40a08113044a2cdc05788230d1d044e04590f7015e05044188b1110462dfc08980ab16f22c9404586f316d604343978b4729f2050c5648179135e255c63280df038a35c20bcc0ab16f2003c32f81738fbe2bea0a0c1410f8d05364a989a90d8a1fa40e283a5245d050e35484b1015e022c10d8a05149a208c4188b7f16220c245d783bb12c226bc9e08c9712ae4a3c81786c305de0bd423e8cf282830e2c0454113815e044c5b587dd1ae6003a089c0af01161aec3ee8e86815f02ac00787dd01562de45b0808b015e543c37e8b250ac61bcc5b586a9099a2dfc397800f0e12086c5028a4d151a2d549348445096a263c66c844113521db43b5848308fa25f444f8d13018a109ca7140c584de255416788c7123e21c427e81230ca217c2057cb6101162cdc87c88fc8157510404540918716037c83290c113a6318a043c75d0ea24cf2001c3b105e20c0c6258c89118602441108083015e00a45be8a4d01562ab43cd804d273e071c18a8b6b0186050c0018e471e66050406287ef166e0e7498681a71f060a747f28b25147e2d54089900d01ca2b8c7729187040a0fe442488df1c4e22f44b280870dc9000e0a18c8907620bc404180ab0f360c54061822116fa2ab49cf8b6b015e071c78a8303009a0fc45bc8a4d0052071404888c51896000c0a688691e1223340b987ef0bfe182c2d68b3682e71ae47ac414d8bc620cc3cd83150186183c3f7871b0e5614345b9814d166e52c42f6864b0bb6409c592414d9f062c9451f86d7092e069c08985d5168e16b48c780f5233e18d412e877705c61d0c936854308e9000e64483b105e2020c055879b062a030c1108b7d155a4e7c5b58303009a0fc45bc80af038a312c5aa8003029a1fbc30c8450829b1cac0bf8b728007020c644822116fa02ac55683f116aa0ec4178879b062a030c0578f15060601345268091189605343f78451005221b44b98865038e3c4c06488cd00063d4a0a6c0af00523224041822116fa02ac5568f1501222194181804d0cfa0ec4178879b062a071c5268f6f1e26032446686b31ea5050e110830301062df4055804d0cfa))) (q (ReplayFast.packedGroup 6 0x1efc4cf896526d21ac4003c7d71479001621b804f149a1f6451888131492207c51a8605103a290403c8009000e01dc00289b91332267c62588c501062594710879f1c62392c9b487351efe213c3da812e886f05545228099145a1efc1a9835f14321434508425d8dea4482110c1550f7e29120aaca4d02aa28e401d803d0fb2203405188151462292451a8a411aea11120eec5510cf2130a0aac03b006e33bc5088155142a29343ec880d0146205440c8a31149228d45208a210c0a0d6c8248ce082ab293467780a3146a02645168a7f144a28fc84b85d71451027e7ad81ef187102660aa8a310b1200ec01c803d0132291404f85bd1276259437280d78d6228f43eb8a4c813f193404f409982aa28c42c480990b6a523451485d50ba6289451a80d712c22594641899f149a077451c86a904422a3c23c8c291492312c3df834d0fd223341d2830520ca2852110c2210f9e2922110c71b14721cbc16d8a410eea15e440d87a883bb026489040d7813200ec01e8c97224228e204ec0a3001d026604c8a45013e00f401d80d71472325c4b38893013a285404c8a45007207742de864d14620e0c9cb41dd8b1228c40aac7d91499035e04c8a450de2289406b85d11469035e04c8a450dd6290437980a301ad027604c8a45007600f451c8c9712c225a464188b701361bf404e809f946a028c526409d8ba2289204dc09b148228e401d80371422483c6a88a210e5e42f4524409b947200ec01b86f91422483c510882f1eb902662da803b007200f43de82231462162404e8a150baa173c2e98a25145228d404c8a39192e259c4b28893133e16f43258a4d013615e437d920d1df5026e3de87011a6228840d3881f070a062c9bd82df19c502662e78a290baa289404e8a150dda1bd424e8099013502763de82231462162401d8039007a17542e785d3144a28a451a809d1472325c4b389651126267c2de864b038e1c045088579241a43fc510409d8b9e28a42ea8d6d1449026e04d86f50baa289204dca410f7a2844383835f093a174c51a87830dae00f46e78a3d1212357a04cc1c501322e5450a4099942200ec01b835f116901d617c941c80e73aa455e40718df64292032c6d508e62f82029c72f16ad01464069090809f0194542809914a20e2c0328a850132294404e807500e601c4029804f00a2026c53a87c9099a37ec37986f915122994a238a810e5e535c6898df11c41026e03284ff150901960aa87bf1332265c5d984db0a320144029807100e601d40278065288e21cc3558c4b013607fc1108a5902aa297417b833b119a2a34a6b80e50b1229b461f87cf14ea440c544406580ca136c53e406583ba2a0404d81ff013a027c3b38065177d08663b3904683bb088452c81550132294404e81dd14d2114453082190e361d343a7875d151211d489883bb14ba29540f880e113c5086621b809914a21bbc04d8221151a206c8cc825d0431114621b809914a21bbc04d822110662a3422890a5233208640de894688a307745348087086d077621b809914a21bbc04d82210bb629940ee82e5007e0ade15b8340886f29d404c8a510dde176453485dd2242299212ec1bd0da5026e2288543013610dc536825d14ea069c5468663187e17e493e8b9301ea15c400a45378c62403a228c09b086e29b412e8a750442296429b845114c2069c54685f9903e137a228c22108a2296229bc3eb013229446d0845114c110de04d85d514c9097604d85dd14c9080637d85791b96471401f937105ca1dec00a819f20e60174351409b8bf209745308a8d044229640aa809d0136268c42d843707da08020eeca8d14c207740aa8c6b044229640aa809d1d2a14da228c3ed0a6d097612e853685730b9430c425d8132294412e8a890d1e2a0437d85f913320ae4001883308a2295215cc09914a20b9403a807300e2014c02780511332320c0018a5506f2309c1219447038a2fcc38d82b9214a1dd4546468f82aa0264528809d013e1efc4cc899f0006260452a87970e361cbc62d8a788c3b07c4190418b80960e140d38e05218a062c0c4937b05be4e522a1ca61044229640aa85428c330e1470e4543a28631bc9b94435870a3932110c43514c2088452a81550bf2268c42d93f50a860e9c8b88a888bf305543df444f834e0db437a8e0500963964a0080f3021201bc0b08163298e00542b68e97251110d62278a6d086a026452885f90b9e175453a8a6914ca1e0c37a94012351113e22785f914e9113e04c8a1314a110d6028805300e201cc03a804f288e0264528836d0bf229d430c861d15021a3c53685cf0baa29a4532844f151218cc21a468f813229441a28343224a03f41088def2585187604c880914a118662068a8c8bf3026452885d314da143607b914b0b8a36942a8840a889f055404e809f0f7e1cbc357436b86ce3ad2110c09914a2088453685d30b9e29d40e38a688443026452883670a3e29d422785dd06d5055604c8a51069a055453a822114c20d5c52c85d30bba29b41b5ca6314c908860aa8a75069a0264528822114aa0d4c52c85d30bba17645368a6514d203dc4dd8b9b009612f473c422182aa11420f6c81f081a4d940c241c781be071a0aac34d013229440aa8a6106ae0d7452c8a550a3e29b42e7822114d2071e6c281ed233d05561a6809914a20554536836b14ca) (q (ReplayFast.packedGroup 6 0x79c19442b186f6136a13fc37b0cee16fc0cd818d022a116c22b80db21ea20d205fc37b017e19cc207827f034201bc16a8370820f171408384d684ff19cc207867123d601041bd845b08ae207416a857f00de036c08a83290b7e139c13f908b092213fa13fd11503ed02fe8f5837b0b8229dc70585c3097e463c00a908b1726129c2bf84f102060c8a01bc22100820dec3de82b10342066c03780bf0896170413f84bf006d112e0d0806f06f619cc16a840f06e3200422c40bf811e1ef405f82aa84ff0dc426e91970e0102fe0cd810b0442026c020837b0dda0b8c05f827f0cee150c1b8427f897e0dc4246828b268d02fe376809b044247ac3df89990216066c0d0829d00820dec3d0844b0f3a15141b886770a9a123413f87191d9e151c05f8afa8a8f0bdca5888cc891b123419440bf874602fc2e245458dda150e25584368563023c110837b0f7a150c25e84bf09c213fc08c811b01ea036c00a806f05aa079c22b84610562103c3d088348a8708848f585c106f648dc339840f1002116a290d19100dd14663ec8221013601041bd87bd0a31136e26d84fe8a3312ac25e843709fe088c84544ff81a6463c08a411382061712085c1130215136e8458436822747ac3ec8112891b04042e243718b8e0404191410b811e1ef43ec82aa811f1f4c1eb822123d60dec3e7808f1052190419191670ea615d43fe85290216289c25484211349042e0cd810b020213a42e184bf0ced023e04783d7044201041bd87bd18e60c84085810106e212fc4688e970a8e13a4367870086e3023c1bd8c730202066c11087cf0cee170a047c04104421f3c1eb809b06f61f54191832106e212340478a772342063422b448d8cee382c2e080d3095607ac21bca3b0f7d0dc60498ed129b908861b887cf01360dc401c87bd04422e02156c0d306450aa61548f66844300e4020837b034e207c14387bf044226641d29189189615cc82585ff0fd64a52110c7d928de0ab4110845b0c5a0ac42a2437186e21ef401c8b8086e30dc4818433196aa2dfc59b8b7916d6182c6be429d88ea10dc198829d15c510de198843715c20dec04d848d1af60e9491e81a70082136c31684ff241a2b746be8ad907a648ca27fc5790d2e51ba26dc331034e1a8440f8ae2891b0cc421b8ae108ea2b54305837115a111d63ec8ae2866310dc19885ff2182317a198c43715c2026c6bd83a5066110de1eb923d15a2176401d8ad686632b5c91e8f8c813747ac04d835906624c521e9c1a706f60c8419181f303d6034c8b3848d097a15cc23b85210d3d0dc606f923d07a6467a198c09b06b22b8c04d83590076069c020837b0fb2207c143829d24fa1a842b99189247a04ba14ec81f06f6069c8e28663081e2b4c22d91890ae6412c31894a6850f207c0d3867f204d0886230828728dd04be316946e8137010401c8a9b0b9e176454e8aa1034e026c06b8aac80ef069c1bd86a100ee300c3308573002a462432e40d7903e198c350409b808200e454d85d9154200ec0d385cf153a0dec04c8aad0fb2300440f862d0ae64624a3740998af24834317803d8cc2167201dc1a700820dec415829d141900e606f923d25c2462201bcb93002900261718638800f207c0768284800b035c0038005007600dc9b4896112d2320c45b8009147200e401e8a110136483c76c8a20807b00e49b4896911c6001c01e834d06ea291a01ec007000a1f1a01cca15000a336c003400992d2238c0038005007600e40048a15007a323c50c833b05ee047c3ed8a4c807b00141988006801325a447188b7000e001401d80370f861f1c37586f3069a29045088a4711c20dc45104007948a0264516803b007a293400380090fae28f4358822107aa317450c803b00720cec17b812e87ab0dbc2068eee84430264516822114220d641af8a19224e2852110c099145a00143eb8a3d0d621f64518822114320d4c50a87db00821f3c0418a1d144a292451c832d05ee2f2c9b48a2912c22e5464184791ccd088607b8437042500265228a4d013228b4510800906ae0d8450c8a11275a28d48f68220801329140048a4c80f319c496d4007949a29040038099145a01e450887bf06be0d841ac8a151442449c50c4007807a001a03cca4d148201e4512803d07aa001e4cf8965000d0f5604c8a2d149a1efc1a683d51432114607b93ad0b86298c21bc0a10ce50f563df914306a628840208a1480f3293404c8a2d0bba28d49d68a1900f20d5c1ea8a20800f357c00343d5899229340028099145a177451a81a709bd05561b989ba80ef19949fd400580ee001450a8155148a0f5403b881f14990f5651a85d923d628a2110c5dd1449020e1bc861d0dde07c41ea8bb880ef28840aa8a4500ee28641ab808280ef01dc5248a21000a28540aa8a45013228b401d8037044228e421b8451142229344078a4110ae2382228c005142a088451c8077149207c43fa9338886f2884522834d06c2284428f8a2b1aae20f2110c099145a01dc5248a21000a28540aa8a45007600f4612834d06c2284428f918b146a1764514412f8fb62872041c155148a01e601d80390f7e267c4cb8965176644fc9b4407782aa1f8c0028a15013228b403b8221133e259406b936880ef2884522834d06c20d5c5088a190a3e39bc6d28805107100165268155148a0014510835d0013) (ReplayFast.packedGroup 6 0x21966c3800e8d7b003c194c81519b5095e93685710aee095c00a410d821a21a483b8b4906521af443248698d7a2ca437e8868821b1af4086809d14a51af635e809d16911af600790f70df22d3c4338b4b0d520e2c9649091021a17fc4068b530e5e1af468a911912fd1af687b86f90bcd0bae4318370821b4244a20810d16a608f6406800e821b2d3c4338b4b0e5e043455d800f10322c0c17589b1130208f4194d0f9162d08f65a7800f01462d246f188ae821b21cc59483811862445c35e84cd283604343e4800f1032131c5ca80df218208f4294864502ca0ca235ec09d167230c435e4873a1f221a658b809d0bae2d22433c86710d22c0c40c800e90d321a455d887314fe2c5a43ad2d70da213c443a8ccd0ec121d636884f109da1d247ce487390d22aec41e800f014621945a448718fae3102436cf2d287e28fc0c185f690d3219c0078815169e20345a98cef153e4b944574867801e20166cd87d7169a1ac40518b491b062c0c6ff8edd153e2c5c4028f8490cb175c594485786e222ac1054855a4a248a2428cbc329cd1d4e3a987fc909f049c095884d84a2093c27b484b922a0dc2424cac716fe1f6c5c24845831a3a0a0a8c1511d41210e5608a8b284e4ada402c2331886257a401c7f5100620142ab483d8706096a41bc7cf001d20c634d8adc832706540c984f6813f1bd4a5b8c4f013d1fee06f8c390ff6203a417c06d2995208e0f19080901f0dfc8ef445588aa2d02087c10f10b915eea1e93cd280e15ea36cc49f0db1202606f836913e120061b391468feb10644a047f381c24ef403747d38dda3d6a0b3c0dd02cd1ed60c9859c8db31d3c36c43c1839e0f0449047a184ea1e7e0a784da8f3b2dbc560835315b51e6619687e68ef32df49058b6a8eeb03dc8e5894a858b1db416241259232244c8f081cd00b6049423b4743903a1034405473d813634b238cc7e70c2e1c3e396872b05611c065ae8b4316fa19343ec8b508a3712743258b7b224216ac2e08a2f0b5e170c11186f50c8a12f429693050dae2df40f587db158a2bdc28d80f70d991b562fa85f10a2e181c17346cd9d462aa49e38ade8d7b3eb45a446b9978e0a7235bc3b928b5031655c8589157501d61e982b0800b001403a404f800a013c06246af809e25da088c04f000a04421e3c04f078d1ab6002804f10ed12be0278005095d0b06002804f05811a7e002804f17cd1a66002804f203913de027800509ed016602780588d2f013c87e4691809e0014a02468f809e00147a9415b800a013c0ad467f800a013c83c465d809e0014a5e414b809e052a320c04f262d18fe02794a281d3013c074462d800a342a30ec0051d9918660028eb88b8f013c43345bf800a013c9ff459d800a013c5f54567800a478a031c04f000a018a1e2c04f07890b4e00282d28a9b001402785668a8f013c00292048a8b00140278ec48a870014356451d809e3e5a063c04f000a031a28cc005009e25aa28bc0051e1100be002804f005d00b60278005005913fe0028bb489cf013c28b44dd800a3c4a1d6c04f000a0eb226dc04f1edd0206002808089af00147484491800a2132006c00500191236002884a88ef00144224457809e0014771444b800a013c7744437800a21221e9c00510850e56002804f174d0dc6002804f10e90cc6027800510e10c86027884e8603013c436405b809e016a173c04f10d10b560278bc08563013c432429d800a39a213fc005009e23da110c005009e33520fbcb0511762c020dfc04d023d04be002830082272e3c6cf41078f5e12a417340bfa2561c3a04dd30915ed023e58387f1161101de37d84e68077088401b81a70076196428c85c080770dec1108037013200ec04d8041011e0f2403b81070bfe1a341e987df0f7a02fa085c2db1ad1041e01b803b04420dec04c808f079201dc40f81a723d6026c02081070ae642bc34f87bf0c9619844cc80150806115c5aa8b7f296242fc1549004820f00dc01d822106f6026404783c900ee207c8f5809b213e0cc204cc1a701323f2a047c221006e00ec8f5809b011e4624083810b07a601dc40f833080ef00ec0d391eb00820dec097807682171a2c3488076820f026c14e822123d600dc01d81a718022dfc047918900820dec3df810b020e192c944862d0a41042e0858b7e811f00dc01d8221034e47ac14e809b008215cc6008b7f011e1a7c32587bf020e042e85f8d7a820f26644628aad16aa2beca5890bf0bde0bdc1ca8136811f026c11091eb006e00ec0d3857318022dfc03687bd00820dec2ff85291af60e94a37863f07a61c048be8436806f47ac04d808f021600dc1d28a531af64a72081c81d1ec900de1bd8321006e01b4110804106f6040c0fb849b055a12f423b851d09d2044c1914103838a08848f5808f0216294c04d804106f61ef40f581bf037a040c08384ab086e19cc97887d7017d041e91b8673081e4bc43de87010f7e041c26b8999133e115c0238c8318a20af41178aa715563194551410383d608848f5808f0216294c04d80410f7a040c2e08a77097e1f5c00a8b93017d040e110809b0082150c2e040bfa48a49d46b4403784fe08842e282b10442042c01b80bf01ea19dc74b810322590ac613f85c1044109fe110810b006e02fc047809b00820dec3de84ab097a12fc13f82b1034201bc2e18101231e)))) (q (q (ReplayFast.packedGroup 6 0x16a40d4806d018600dc51180230ba62c141ae85ff04560a8c84186f504461efc5ab8b49105e26643548589048e2332151c6fb05c2092a115c7bd006e288c1ae80230ba607141158a17110a0c5c123c7d5270108ae1ae8ca883531ef401b8a230046174c582835d02cb17fc5c08c39176e285a042c0dd02be396201bc0230ba61ef45c08b8d006e2a8401cc04b06fe010411590c0806f1ef45c08b8d043605943de8b8121821ef45c080df0b5e17fc01185d30f7a2e3401b821b17222e0406f8479093a12645ab8039142e0f7c19381c5010a318436340858d563c3201ccb570f7e35ec4cc83a519062f72011c7bd17022e3401180391446430401b80df0b5e17fc5808479093a12640428b45047249bc0d48999038a312c4f1932e8473012c1bf822b9f0226f20d4cb3d15a62c041ab87bf1332320c4c886c6810b2cf406f85af08f20f7c19392b9038a49bc4cc8c830d8e1f4479d403995a60bbc1a98039010a2a7459e822b167a26441028238810b06a404241e1968a2cf45a08b47088a3da20d4cad305de0d4c01c8b3d0546091c5a087bf1332320c23c804b03c216b44c88a8f0d8e08e439781c503fe2d1461c81a9070a273a151c0c303c1091e37d847915a60bbc1a98039167a26443df899919061b1c0e281e10b5a0c442ff823903fe51cc1708c391af62d1211cc3530f7e265c5d9899f12ca0bbc372920b066e444c152853f02ee3b4c444837083532c0423c8ad306a63cbc3df8b3f132e268c5d9885b047251d40728d09035108e6580819119da06a20f0cad316760bbc1a98039048e12640f0823900de03742d6863d02be2d1472c945d070a2c020f0c2ef06a600e459e847916823cbc3df8b3f1332320c547872f03c1091e23c8b3d06a61ef437d822316822ce479787bf167e2664625844503c31f445a2408595a60bbc1a98039167a16bc061822b009616ac51781e109e20214292806f0afe08e6170835305de1efc7b5899919120c5c0e28a0b16020eec0e1422b953a079e0e98c3683c316bc0618ad305de0d4c01c8b3d0992078437d8a9d132208140e9951f05da2fe445888db12c238b41158bc72226352402481770a7e0baa0f0cb3b15a60bbc1a98039167a1ef45a087bf1332312c1118b39088a070ea7f8b44807312747aa85af145e17fc06191210dda2d043df89991896322411c8fbe80471ef45c08b8d0992008c0b28a230072380c3c58a9d29fe2cf40e9835f13ca2cec5a287bf1332267c6418c4b191231440b489911d7a307477e82f305ea392c3488f9482d30eec18d903701861b1c23c8d0e80732d040118a9d00722c041b087bd171a2e040b28a230f7e26646448c4b13ca079c2d78a2f0b5605a42ff8b3d047207840e141e780462a7401c8b0106c21ef45c68b8102ca288c3df89991912320c23c849d243e2cf44df81a882cb43041b4825b01be419491289eb0b5e05940f3849900dd00e63de8b81171a091c01c8a22848f091c59e87bd1682008c5c08a9d06be1efc4cc8c831b022cfc64481d309b20c0c2d780c3062e1f7c9c142478f7a0dbc5a08023153a2e045c6849d1eaa096c2d78a2f0bfe288c061835f0f7e26646258c890472070c36b87d5038a4e0c18b41c3989617fc5a283f11aaa070a11ccc4f1b9e08e45a241e18dae071467587d515d5070e59f81a98fbe2baa0b4d0ff133e31444cc8c8919060d843de8b8d09922e0406180df14463ea40e989bf076e0c5c18d87b707720f1c39881b880472e3426487bd17020dcc02582470df61bd45a08b3d004605a49d880f3138e046408b81ff041e066c06f80d51602288c231835d241630943b5876d109612e2011c8670f7a2e042d78867171a091c37a8b3d16761bec5a089910ad221a459c821b0f7a2e044f284c91706037c5118023084e06a45a28df90e5e111425a8d7d19b226bc4d881d5039a0c1c43d89812152145c2c7859111960f4c167890b277d06a602583730b5630e40d482a306f906a65a08b3913ca132423188730faa4e0c3e88b3f0352320c4b6898b151e2fcc73b8591039a025c006890e83531d9c4b0897d1abe1e3c25585591495008e06f80c3167a2cec5a08b39009627942648b0103520d74698874b1332267c6418c4b191223144b6898112ca47842228023168a16ac61c81c326b2118c4398a8f21523d040f088778ece39dc4d38f290f221a7c04b487396821c740f0c7d1167d070e1b9820f03c2264c0e14867971a15a43de804b06e62e0424c848f00de13b406a820f03c2491c12044ed86e6045c84282a326b1091e2b487bd17022e3427682468ad31ef45c68b8101ba514c433424780960dcc12480150422091c037849909e214942d544ed8f7a2e34025837317024ec407989c70232045c89081ff041e066c06f8b3d01aa2c04511848f06ba3904276424980960dcc2b4806f010a123c123820f26b239e2123c247050609222b4c4990ad213c2434c7d9168d219e1b98e58890b1bec24246bd8bb22d22086c00f021a11063e78b52821b003c3eb86bd169e219c5a5872f001e028c5a4810d153e2d3462186ab10d22c0c694897d189611044c6486990d22aec6b1800e90d31af45a68b4f10ce2d2c397810d153e36045e489b11ca51af60868a9f0d7a2aec4328b0306b61af455d882116a6003c0868a9f10ce2d2c3eb8e6b169a0fde5078c2b07ed) (q (ReplayFast.packedGroup 6 0x1bdc5bb86fd15561f640868b0f059a083c3e082a3168a16243eb8b71188649d40fb92bb12fe25f44bd898712ae35144b6885b177e269c0ff90291a0e34b436283eb023e0e5c10f4311837a0852151c7d7041e1f040a886f7161e1bc45b486a916ee1bf455580a316e249d40fb92bb12fe255c36281c51bce0c92107c1510dee1bf43788c8f0fae07de621942e82a3054440a87c302a2205442981510dd62da437c8aab03ee1f6c587881516462b849f094fb19b62b1a0fbd44f02a305446c38b0e82a32c8c0518b5f02a2064e2eb8b3482a32c8c0518b5f1f421f5c5b886b118862c8c5bb842701462f545af815119de21b4555895f15c105465b886b11886028c5af8b770fb204345008b6924ea1e3c4bf897d130a255c6a2896d129e51845ef8cf517e611e413485ab0bfe054432586730d120a440c94151a4e617020a6c74f1f7501ce039814d1b0e3a820a6c7d9001d01ce1518ea10fae01ca07dc4e50b6501ce07d82a31d422054039845516b501ce039815103ee0a8c107871f059a03ec75088151886076c6fa40738546053475f83b701f60a8c7508815021a01cc3268b5b03ee0c444d78870862307dc1dd8073054604342c4814d1d7e1bcc469832729aa0bbc199887b038a1ac4188820e864f0a8c0a6943f1d7d01ce151814d1d7e1bcc0fb87e31bf20e0419384e3208601cc67089af11a6241ca1f94d4864f0a8c0868b3b01f63a8440a8b41041e1c7c1938e20876f272c039438181f60a8c75088151682053475f86f3038a0c44107871f05463a840a68ebf0de60714188820f01f6205459d87e31bf22d043f38327936226046f190f916290c4627186d2829b086c151810d01f63a8440a81f70d52053411980730e5e2ec41dd89af136226a49e089571a8a26045478c65194614d40e68311167619441b883950a2e0c9ca0688570dc90c9e232847705ea34b2188cd450b12195c2df887b10ae0bd427386e4829b0a8c08680fb1d4220540fb814d038a076c162864d1ec62d6a162cb3b096a2d020edc3ab260d05361c0821b0546043407d8ea1102a07dc0ed864d0b12195c32a89ed16b60534a6a8cf90e5e1aa43f493c1135e26c41b8833112ae21ec4c088a5000a24a45478c65133a11f423f826f21cd053639783030d52086c68b9081029a0e940b08d2d0fd24f044d7837112ae229463283111b89076e18186a90d76086c151810d01f63a8440a81f70fc62cec5a086510c9e078439784b5136226044b882c506e222940ed94d51a2e42040b0831103ae06bc3eb8e8c86231f8c13287db07cd076e151810d1676193c32880fb1d4220545a0872f03ee1aec3f181e1136226041628371114a26bc6a284b50436076c3eb820e83b7458470d81d703b60ef4134915e85db03240658074854703ec3f187d9107651043f0811f0fb250cc026424786621c3a115c54123a626bc2f4887a82a32a840a88a9c81f703ec3e1420f96b22cfc0a8c64d001e1f6408640fb81f6545475040fb82a21f8c3ec810d0c9a1f6c08f80fb0dee1be437587d7162a28fc59e92590e4a337c2638b2681f707dc0a887db023e1f6408686050c9a11541078b150ac6179c111872f1d7e1bcc07d42239faa1fb207dc11f153a1f5c07d8859167d083e08f86f10dfa2cf454e872f0fae03ec8d8415182a21f6c3f08ea082a3192c0a881f7023e2cec3ec810d0b1208ac111820f157a4e041198d2d135221c2115c6b10455088e0fb820f16b62cec0fb822304571f5c5ac4223875638fc38f8767135e46c46a28aa118624c9a107c7d907562cec3eb86f70df21bac5ac8b1915423afc2588bd11a360f945d641e788224e52074c999132e3b945d980e883532c2c1ab8adc810b0374042416596d62dcc7978b788047175459240218046174c01080378f9e2d82010c7bd0046174c01080371446285c0bf8aef0fb62d8208bc63d17c503561af81e6813f1bec2ba84f0810b0e1471440218046174c3de8b811542021401085aa808b3d7c03740218f7a2e040108b8d093201bc06e80230ba62a8404285ac80432e343de8b810046174c55080851eaa012c01b8a231706027c50b85ad0b5611e424780d500421f5c76a402184ca2d5c55087bd16b20b6c3558117008a088c0108b48822f07fc1078ad7151e0bbc1a9930e80432d643558aa113da1bec5ad8a430cba25844be89991abe494495b8d3109560a5416780211192183c30882d4813f1ef43e78ed4810b008c2e987bd170202141c2837315ae045c0b28629169216245c6809f16ae00dc51182ef160a1aa45d041658f7a4aa441741178f7a00dc51180230ba602141c28b05069a0592042c5ff0f7a2e3402580371446008c2e98b81010a045c8ac8c3900de2d2450b84990a4a162427886f50df62d5c5ad86a91afa1cbc3f38da3135e0c1c7fd411783522e343de8b81010a00dc51180230ba60b7c08b822b0dea088c5ab8b49105e1624151824715ad0a8e1ec82df0f7a3b544099038848f1aa41778353173d08ae02592d5012609241a041178046174c0d48b8d0f7a1beca008b5700960a8c14581c5057206f40ff82df084e2e04042803714461aa41158a17105e091c23c848f0b521b1c276811712a62b5c9e881e501ca4cca123cb57204212ac64b896119062fcc3ee8d9c84571f3c3e8882923321e220d4c7bd171a012c5c08085210a) (ReplayFast.packedGroup 6 0xbac02441cb801a2a4a040c081019b1f6c007400d8d520032040c105018e0064181800f0fb20434309811f0bae358c040872f0e6e1cd466b80cd216a409453f8afc819b160c4d789a912ae24cc44f821f0bda17bc7c8812d06420b9c441890d019a0c7c2d34081801e1f64086811f0b0604143098593131a26a444f85ef025604b47c889b3129e26c44c089af1266255c7f885d700320c0c66b821f049a0afc0f081cb1fea1a243cb859d0532020215fc613049a142c2b085a7279e1e5c066829911020dc2126c5310a764f3a10fcc1313b9078600c800f0fb204340828593131a26c44b889af12660c0c2c1861303c2169c066887d110621fc1988321057e0ecc1608df48397041400787d9021a160c7f885310ac2047c3098593131a26a444f85ef025604b47c889af12ae1b240e582b109ae247c2a18cd908ce13f43b485188397003c3ec810d020a164c4c689af12ae1b2449980c700320c0c2c186130766087c43e80cd0b4e119c5f9826f039637d421b8c4312461c2427e421f8d92150c66c86c508ce072c1e941e188ce122c30c890b121e247c198805b09fa1da41268737212506c65678a9924ce2c72097d503003229fc00787d9018e02d408681050466172c56989e5167a264400640c7801e0ca400cc00f0032366c09780b5155e00640078ac31b0e33bc0638ab2825f003c6c38019001e366c00c80b5001e1f640868105025e08cc677942503620d3c1a88a968363184c0d88ce11b8d06c61778583135e22cc469887b1cae1acc35a8dc70c2637a4064847710c2175c54c80491a5d04be00c80b5001e1f640868583020a184c736834d024b1bc411993e50fae310c0928acd25ce464a092c2ef2a1233841dd89af1362329443d8981038a1ac43698dab1549006600c80b5001e11c409287db17d1049600787d9021a160c082861310f626bc3ed811f0762211c3f74019803216d405a800f0fb204340828aaf139a4ee455f800d1586205463f8dde801b160c30984450bae1cbc25a89af1362312c6d18cd9036235144c090a905f61204243800d08ee3d0410f8925072a1d9c32884fd1fe1006605a800f0fb204342c181050fc604bc00c878b0b962b4c55c81e11322502200cc105046600640928b011fe63b8200cc12f016a003c3ec810d0b06041430985cb15a62ae44c88018825f049455c80b515a60bbc00787d9021a160c0828613025e2c0467089af10f61ac410ec7d7167d04be08294211dc104962e58104818f2a443eb82cd108502d605a800f018e303410e8105024a04bc162c7db0a9504be1d287d9021a076c68b81c5024502d605a80c7024b0f6408240b5820a031c10e823307ce003c3ec810d018e01cc2c181050c26087474089a9113e17bc69680b5024a17b44d789570656164c2e58c8113ca2cf48c282c50e5e2a3c9568a9d03a207242338545025d049600787d9021a031c0398583020a087411983e727ee047c20b837702490f9e2e58990824b160c3098e811352227c2f785ed135e35144ab834303fe175c2e5899113ca2cf464b92ad096a11ac0928538843b003c40a885282472c2c25a8b068223007c26140c7801e361c07b83770b26214c06385f7173607746d240c7801e214c40a823306ee1f246c380f707ce43e43eb800f102a1f640868583020a184c6218ecf0f320cb44d789b113524f3c4ab8d45130225c444f85590ac2304c3c892850d8a3364137821d1a522a944d380c7035e19442f782210252048c088421d902a310c54b8b091aa208745ed8ab30dc613cc62a84ab10050f9e0078d8710d90f6679685d7253d0f1e3ef8798820b0f1c1ec83e7020a0f9c1e393e50fb204342c18455157a0f1c1f386f107b22d6c55087d716b248649728c17160911561f38a7f078d0f9e1ec8b5b078e2d5c22a86fd15422d841f38ad7181a2c140ed82cd1ade1f5c52143e787ce164c112810d0b062d5c5438b611ac6118a1f3c593078e1154112810d0b062d5c3548a8707b22d8437e8aa116b61cbc55e83e72a362b5a22ac3d916b62d5c39783c70b2608945b0810d150e1aa42c1845515ae118c3e28819157a546c3e58aa088c70f645ad86a90e5e0f1c26489ed160a1f9c66c8da3135e26c4240848705f20bec00289571a8a26041e9892d1e8222842b28db50f2e0b2c4ce44558b262a1c65883e787b22d6c39783c7157a0f9c4d787ef07624c1a1f3cabd12ae35448c28aa087b32d848c083c7878e0e246d88b60878f164c1e38abd07b22d6c0078e11102a36642fb87db023e497c2c088da878f164c112810d078e2d841948b5a87b32c1455e83e716ae2ec44d7895707b10f9e3c58593044a04342c18b6128f221b467787d724310f6658c8da716ad0f1e3058593078e2d5c5d686a919b10f1e5b0860b1632164c4e58aa119024a0c4d787db22650ef627c84f5049e01d21dbc8d7179a3f0a1cbc56500b624ba0fac6a903ea35221c0c551068e0c9e0c6806083ef44ac2d9419383262d7a082d3e5020905465bf815121f207dc0a88edd103220541938a7f10910c9e0fb8f2d02a10a8e3ed8af883ef1f5c0fb421f92c225f464d8e1b1e82083e23b8fa483ef07dc0a8918121f21f0c3e48c4310320e0ca1741f782a21bc437b87d724ea2da437e8aab16ee07dc5708b71255e25846418d81158e358c28341f7981a05443788b690d52))) (q (q (ReplayFast.packedGroup 6 0x5060a083a523121fa42bb871b24d915a639c82d48a872ef43d0421996aa39ac3eb8b4d0d6208643c58511903e0d9420680bb102108663eb8b4d07ca04345a8817d084e27a456a871f0f7e08643b38999133e35a43c98c4b1302259428887e9123a1e449f8814f0b8d0f967de8b5287b30c8444d417d821a2d441a6817d07b20f9459485351606150c54f835915aa069c06f825b2a5235ac8568289220228fc8c4912b1bd615cc601454382fa0f641f281c7165114ee0d38537253114d60868b5106c2071c54f45318b8e1e421f2c3d902fa0f940868b510b9e176c59c84e3162d0f961ec817d021a2d4458183e50ff10f660be810d16a22d241ec8a9f06c20d6456a85311e2e04345a88b0301be54a493b81bd14de0082298c10d16a22d240be834d0bb2096c59443d9821a2d245a88f17169204345a88ef7007205f211cc239218105f60868b5115760d741af8353153e05f40868ad516062d441ec8b55004203dc0508d0285331bec14c43d99692043477b8b5082fb04345a8835d16060d4c56a834d06be2a7c0be83d88a0f1b1418787e882fb284c0d385310a0e05f440f91fa8a63284c59c81a7021a2d442ea8b17010a386403782df19c62d52283d1c516a90f660868b5106a62b541af8a9f06ba2c0c59483d901ee0284283851f807a3692283c10d0d7a2d4227ec2e522dd0f661ec8b2889e70e3c73544ed87ea0e52273d10d05f20cda271d367007513668f68020888311045aa44d78006177a220c10d16a20d743df899900061102247c7cf16a911d635a843688df04345a883e50f7d0f9e08687bf16a10f960868b51069a0d841ab8a9f0a3e2b52002c4810d7e001469643d9821a1fe45a8439f8fb204345a889e90a3a2b541cf89990f7e0d341ae8abb038e147c3fc8b28873f0eac3ec8c4b11dd00961d5810d16a227a416683611af61efc0128999133e268c2c98c4b1302216c48e83d907ce136a164c5cf165108ee5a587d916d508be22d823b08b9011e0238aaf05922b346c38ae2808f08bc02387c108de037c4e9883d15aa2b641cf90cf0dee312456e832515c22b8c0e280a3096a2b5a1cfc46f107a2b6406f822f008e1be456e86a9218216bc2ff87fb08f2336457042c9845e011c3e082c90de61be46fd8ad915ba027456b848f09ad0b2611780470f820e7c73686eb013a11d456e8acf15ae158c6ae8a93084e2744570883b07761f6456a860519c226c44da898110b620c41648db512a2104439a819505a90e7e5498303045e2b641cf8ae119d23ea47448add102a20b426c404788de011c3e4439f88ea08be6c1909119b61f0c5668a93155e0e7c56786f71dba2b7456c8fa915c21f541cf8acf1dba2b6466d8aaf21222a4c0e98d83159a1f0c37b8add059a1f1c1a687cf045d0e7e1c484c9013a2b5c66d8aaf2122360c3e183e50dd62b34571839f100a181467089b11302138a1f2c4c908de1f0c848870307ca1f5c57144d9809a19ea26bcae108eb2034571446f95a200641c4cae10f9e2b8a117cacd155e2b2c8228e7f17b1011e23a809d07162a4c1c18aaf07122b3426c8ae109ae2b747d48ad9059a2b541dd87c3069a2b5c41d86050fd626bc4d888b31302138c42e804708de071411744e395ba179c34d44d99a762b8a26bcdb915c5123e567878b0e5e2b8c3ec8ad50bce263a245c7d715b511fe73b80d909f221da238c9fd158a0ec43f789af135221ec473858f0b220e74834812b04a61a6222bc87b08ad118e62293a288ab3dcc599443d84120fcc19b44118f1a0b040b7c43102de10e2090cc5905cd00961b087bf059a268c42d802508620eac85f81210fb62ba2090c60b1bb100961b082cd0f7e268c42d83e7133e26041ec8c51004a38ec0908fb11a520b543f28899087205bc0cc43e7877e3d1a090d0bf0ece1f5c09043d98e6a3fa2012c025005208ba1a8c1990871035e0d380d684e31cdc13887e88653069c1b483c90802116c41980ee863f103c2088015087a017497142eb85c6432a15fca2f189d0a6612494430029036e06d8bb883b713d430485ec83970e14730412385ca4df2022c1a70c6614dc3aa8044811f013c0918a97001e20546cd87c7160e0d340e987d7011e257446b8a0f260d048ea20804f93b2027458287e316162c443ec810d11f6072c5838123088a1aa43978cd903a626c44d48a971302227c87c8afd0ac6263c689848308fa378c3b6876b009d072e0e58f2d013a072c57e886d1f3e2c120e5cacd05322c4404e8b0503b6072a14cc34d06a238d454b41db8fb20434585801915fe127457e87d71612310c3c041cb80322bfc56682ef0fb21f8c58288fb060616bc06182c51f6504be0548338820b06740798118818f00542b886612419007600e918e816b2ae459e8a9d1f522c0200cc09d018e08cc00787d70031020606190ee80330064082942d018e006408280b521ba26c44c0921b020a184c00787d9021a160c86e89af126609346a28019025e16d486d92af001a2c6c6778a988033041409785b5003202d400787d9021a358c0408acd13b2003453f8b068103006453f81050c26003c3ec810d0b06076c3f589af1266093400c812f1ac6020461885b5016a072a126c02b004e169a0e5c6130fd626d442d89b113021a0c34081cb15b24a1455183550871072e3978db50395076e0ed800e83c3) (ReplayFast.packedGroup 6 0x11e43548d0d18ca26a447387d9004a42441c589ed157a47840e685451a6e474c1f594871152449459d837d1b4a03dc33c4053813a054400c8b2b019a157c30988db24be0ddc7d380fb00a62c6451f818300e6003c40a84570465014e04e86f71cda08cc029858081f73e9c04e80cd098e037ca948a3f0cea44d407d4613813a00645958b05019a047c6258003157a0e0c263883d0f9228fc5ab86f70cbe08ca2afc09d019a047c4298cdb0d05115e04e8b3b09621f640128589157a03349c08b05023e054400188db11fe24e42de80e508ae33bc5ab84ad8d5241d432f4457813a2c14066811f1542497c76d837707d60d121c3c387013a17da1c3ca3f013a060a115c09d10d902de4108151016e088e00c809d019a047c57f8b2b1536089471d8c53135e23746ea85f7008d02de4108a3f013a534404e80cd023e02dc3e38815009902de3de8377008e0b1c051c7d70c9a033408f87d9004a028c17b80b71886088c54c8b1d13ba2c6458f84cd02a2181438f909110322bf41f683ab0fda26c44d4897111ce39dc4d3884f0739088e05b8c4301461f6401282231b620e1c3e78aa515422a9c3c0815084471f3c05b8c4301461f6401280cd023e054422b83ab04562d644f68aa116b6088c2ff85ab08f233bc68d8b5684471c7c1d583ed05ee088c3f6855f135e26c44d48d451302239c70d8d5f29220e74256854484570544302822a88af310c05187d9004a2c24585871f0c2508ae0a88c43019a047c115845719de49d222bc0cd023e1fb44d889811a2a08ca115caa5154e158c34d40b7819a047c3ec802501460bdc1958593104220546cd8db902a21f1c7678d83065a1be41a68a97154a2a844e48a9915460fb41d5860518a61b041158d1b23a6433c22b89af032a11f405b8a9111a6187234dc71f044519363eb864d0d231f3c0a8464d8436028c19580cd023e19346c390cf0d07497c55e800311b5193610d832b0d06193434888151b06023c8678ab28d230cb405187d9004a310c3818c670c25193634187d9004a1aec6cd82330c9a25849578d871611193611980cd023e000c8d181350e3e1932341c0cd023e1f640128dd50756236c75d91a30466366c1964681811e20dc0a8467ba3462582338c7df0faa49d2326c83d16c518f63ed82c68c33492c54d8aff12be2c4a309cafd160a263c585460995fe2adc1a7935b0d6e03ae05680cf225203aa2f4cb3d0ba22c6a296c52d2749179e6d6808e8b7f418c55c45a99c421fa455e83bb1609160655e8b57154233a4582457585e204ac43d93c48637009c014831a891b047c57b42c7801e2df2147c4f909ea01d20bec997058e268c42d89991912160c28b858f0b22232c246888315f62c441d38297062a0654067415786ba42c20a0c2e1051d04be3b590a2815b02b4097410d86d20f7ca569156804b055c0be8b4b02822aec06f8025169204345a885dd1f062c5a2adce6f0fea03dc33888d082fb04345a88025169205f478b43e7897e0052164c0df257105f635d8fbd0aea525c5a6814115762d4c0be810d16a20f9c6b489990bfe320c732847921a105060a082c887cb0bd421b439f8dc21b9c35984b8828305041f24157873e2ca20a0c1411576156c0ab448f9c16463a1cfc10d16a2009435e42738ac23eba0a0c10d16a200940a0802082e311dc2a3414182820cac0868b51007604345a88b17004a17745a4414195aa05046d2855114b505065cd8ad4804b0504581839f04e6123c5a9817102822c0c54f867d004a376a139c48f021a2d440a08b0302e22d4c0be87bf1332312c1398b4b0cbe376a2adc7db16a909ce1398b170a6b1bd4a324273821a2d442ed827288df156c3b5878e88830cb42a04171969e110455d810d16a209cc0a08b030b9e176c59c8b170af211bc4cc8c4b091e2d4c5aa84f310364fac6d98aec82630fb41d382ef1332265c64488c317663cc46848dd3062a38941ce80c902e204c4466888d0b0a10da220c14105930b24581427382822c0c139839f95760b262208e6a84e72d541398b4f0f9e2d4c1cf8e6a84e72ca429a810d16a21efc6ed899918962ca429a8b550f9e0b245a58b5302822c0c33e89e90756314c13983ed10122b52164c10d16a22d4c594853516aa206c1648141160619f44f486bb0f7e266462584f315da0eac629854104e6525c1f593208a6b0504581810d16a20d7429a44db91460762139c9991346136c625885b04e61fa226dc999027e312c9aa84da85932d542c08b39021a2d443e787db16a62bb416481411606110455d83ab02fa04345a893911af50d0e8d580df244a0da46a182890686096c880439f82822c0c33e839f004a2a7a29ac535157516063318b548a8701b403591a8880715e437687a882af2bb4001899907cd05065aa810d16a2123c5a9814115760f9c4cc81571bb10f9e0be83e6815f20ac5e1905908b2069405743f1880646b210cc3f10bbd050610c8b4f10660f940be810d16a22d540768ad50a862a7c10287bf1332267c4cb8c4b12ca2ecc2c085a9238a1df416e81408b53202ca4d876524a22d322c0c3eb080e3a7c576457f906615c42bb801523122e4c20782dd2681150e10c8b4f10662d541008b1707ca19f40418b4b0d5215d40868b5102fa1efc4cc8c831696343462589e9169a0cb43cc8cff0a861fc22bac7d716a9)) (q (ReplayFast.packedGroup 6 0x46a746838002522a340c00128bd19e600093a28c9b000479a461d80024dfa30cc001278503e600080f88c27000495f46038002498a2fbc001239917ce0008f8a8bd3000496e45e780024c621c6c001071916fe0008ed48b030004930456380023bfa285c001144513960008aa889c300045ae44cd800227f2263c0011619120e0008b6e88cf000456f438b80022dd21c3c00110690e0e000883886fb00045bd437780022c821bac00116850d6e0008b3285930004562429980021c1a122c0010dfd08f60008b6684670004382422b9906446a112c0a108120912111c7d7058d087e0008b8082eb17b42f981750d090776563860515790756000803924c107065578cdd15ad06fe1038e1b184a14fc3b941b38306177a0d8d1ed1c7906460008af7155245a49d1418398961f64012854b18422bbc0d98abc82a316246d14125919a3b945e3859107a6426a027c04f2181047e37d92a6821f00045ff40d180021f640128b430b121c045bd8e9b0bd9033621b88ca816f0cb42d440b580020702051c0d1018102760bb827e8123206c351408f9e4601e4039c77d0029014e02586fb06e61f642bc91c5020a1a9434e84f102be14a414c864680a300044fe8af716de04b4093828e809f2e5429482c91b0a462c8469134809b1f545bf40478f7e0b1a019c2f720bd00be1d281c52499006607b8b9b1b4a15442058344801f1f74012400190ca00041c5800f003237ec57e401980a600bc7cf800f800200bc00780470f7a0b1c019838b009e054400c8b271bf6028a019c0cd023e003c02383ed009a0d3c02888dd1d3e1ef416387d9004a16240198e7f00e61b7443d4073801e014c6a280010066033473f85d119de21ec1c58dfb16361b6c64d40518f7a0b1c0668053009a047c1d387d9004a26bc6108690809f0144000404d806600bc00090f900e62ad2000c0b7012200cc01780cd023e003c3ec8233004a01342c9804700a61f3c0a892df1c0e152c3028003011e16242e888ff2852000409289b6809b02dc3e780b70fb200940078091006603340a892df016a023a017c033013a033408f810f009a013c01782230d21043e26680cd023e013c112800f008e16d40198053013a054452980190a9653248a88ab715fe26bc4da834f1bd2237442d8f370c11013e017800f008e024404e80a3009e133441d9090809f033408f800f008e00bc051809d00660132017c09121f200bc08782331dba013c0c185930fb200943488001801e011c02980332852033408f83ed1cfe02443de854b0c0a30846a685e70d823aec6f489af000202a40ca8aa311a6245c2c7861c821f00cc87c800f008e013c01781832852033408f83ed0fb2009473f809100a60274406815125be152c3028fb30466043c5d280c3154616bc3548f4c830700cc3408ab2805f013c0c1802f15fd060e87c804f0fb2009434880b5801e011c066811f07da02440198053003218145988ab7174a2a6a027c0cd013a00cc08f90f90099003e019809d019a047c0079185009a013c017c0190d21003e0278593005e02742fb800f005d013e017804f099202d4007c00f06ea03dc5cd8da503ba1f1a05ac04f099206c2027c0910066014c04e80cd023e013c05a81510a9606440c18375230a538455a8afd163e277458d87d9004a0bc40018bb10d524f0425a872f0c0a4fb44b0897d136226a466c81cd03aa3d0428b897111ce227c225847f0f99060e0d8802f013a3e9c0c184e1173506c61c3802e832308ac01740b5899a1f3c05b404f9626461459b87cf012203343eb89fa805f00cc029802f230a013c2df407380a600cc2e88ab8809f0244119800f005e33bc8489185065602440198053013a033408f87d9004a20340a880730c0a013c0018d79129a25f44d785e912ae1aa44548ca30e5e336458a8d1308de120c2b186130d1100be7d38853036202dc3ec8025101a014c0a88605013a01cc01980cd0a96047c048823306ee314c4da885b005e4e0c55c8a9d016a0b341ad84391f660644061907e805f014c30280cd023e314c4d4889f136226044d789570b1217447c885ef0bda087c095812d005e0bc443d86b30d6a10dc23b82c1281643ac173402f80a618140198a91156a1bc455f9459096a142c233802e836300cc04e80cd023e2acc0478151101a013205bc033013a02da048d441013a024401980b7819a06fa048c82102a2014c3ec80250c0a20548c08033019a152c6cd8db90f8e1be41a680b710a61f5c19687ef135e237448b8589263d00ce0298383006620847da81510122006458985d1164e510405b4033806606c462484e48363336c0d88019047a05420d8c03321f2336c32680cd047a27ea019ccd706fa0244112864d04660274066811f098e540401981b0898f0df4048864d188608cc029809d098e17dc02385d70c31131e048858086fb1bcc029864d04660244112802506fa310c0a892750032263c5894091813a131c51f8603012119d63ec80248c9b1f5c00744e581be0e0c3e4809d098e03342729065064a44d42d94613832a1ed2301d0910ff643022c0c09d1901157e36a86030be1115e38a884d0e250df611e8cda80a720dc02940fb8f9e0b1a029c053013a054400c8b2b07165104a7082330122027400c8b2b21f22c646778b570e5e033408f8b050cbe26bc4ab8a8f08fa) (ReplayFast.packedGroup 6 0x1efc1a68d03139a19d45608a8b2112016425580971496293ca1d806f041a0ffa04bc0b101d22af456186750ab21e3c3e7897d23462b1a02ccd5f19a225846a28c83118a25b44bf86c50e262f7c06c8f290f2213e404b81af00b102c60ef82c90f7e0db4058881d04d60d3436482e500961bec2b78a0b21f64104144845886db02c437680e9157a0b242ec9121156d02c60748abd01620b220efc26b155e03a455e82c9139a19d44cc899f132e312c4b287d70fb62b043e78ab11cfe2b1c71091031842185c39582790c7e0b5445286b11316145c1298e1b040e21bc3b781df0a8e04da14acabd059217642ee839884d703a41ea850a83f310345c98743002a1d9407e8fc529521722074c0e903f203a46f0881f01d210343c4801505ba204209ac36d05ca23b4217845e81d304d440f80e904d608bc0d386ff030a52ec00a4135881e4714820881f034e04d42b886a3063e048c36480e8826b410420791c5026a069c2fc826b84d603a455c82c9045e4714364881f2622173c16f937b156d09ae55c80e9059208bc8e29041243a04d62b6927c81d304d422380e8826b2abc14a826b1332267c4cb8965176604d43ed8e7e826b19d43eb8ac115222f1c1f58135104a2ae209ac7d715823c8c3b28c3c81d319d455c8aaf139a2b0c135813507d6101c8208e7f0a5e03a2223cac30592111c09a87be888f410426584471569132e2648453834e17e214ac2951572198c6d090410ae2483214ac201156a1754164426b8f7e0b2211fc2050996276a117c6c9103e103c16c931083f30b2414a8284826b1f3c563899f130226646258aaf103e109c33a879d04361e344058765026a1dfc0cf81f9074a43643f541f9833e2b1c40f845b0e4a08bc15e823f0f221c6c39786d3157d04d63c58ac7133e25944c0899912da312c4e68ac1026a114c0fc93f1134e4adc0a7826b0c1e171a3ceca91155e267c4b292af0f271f5c560478da38a0b641c291c5081e207c7274789881a207416480930ef601e40c28020859f1dec3a140cd860626643df8d3104220d7c13e829513321efc1a987cf15c2324c3eb830313321efc36a83530fb62b2c1af827d1a6208444b083b101990a564768de1081a452c00a8021034e207ca5d81ec819b19d438f8e3f0d621d9c5df8df5135e32640ff829510f6093c129910b0b1e164416789d101991e062c190751d010d565c7846706aa139208ac38508c2058408a477981ee2e6c1c08da48a270bc493244bb8f22144c3ca42b5807a438c00a424994de0ad4737421182f61b34753877902f61b347538211069a16d42ea8afd0df6012c021857920ae154c25d8e7d0f5a1e04124912b27691e062da821684233a9c366817b04221de616d8b00842327fc5598ea70d9a05ec1a682110ef2147c58047798096041400a85b50f021e243bc849d042d1e262c48c2e8f0316d42b684f10dea1de42c482170c3e16aa3bccb070d522c2c58887db0f9e2b94587938b0e5e1a7e4d48d2a80b30a4c02c405580ae015200fc01f0a4902ee1b280ba82eb1ee40ba40ef880203ba33bc463266119160e380388bc7178c32246478bc619da313c5e30c8d006e2f1801a8273178c09c45098bc6142209dc5e30275009631380248c5718ac01246298c520092337c66f0049196632c80248c4b189401246218c42009230fc61f004919ae335802484cf19f43c587e30ece1e0433a82aa80b3099c34f405580aa01621d6c31b0759017e1bf805e8d731edc35c40ef86de03ba136c83304d91dd60358fe28ee752241ad476da8c60df23aace2f06e91d2e9d9823c836306c410f46238dde520a0edc58303b50bb601382ec83cb0d740f2452586d2188a0fec52503f90a1640f8284890b0da4242473f8df62682347c0290d1d19fe4159034805700ac33f46418052190239ed29d06f91cc692d82c684272074109434f869e43a2100c81d040103b640d80ec8e4b207c83944eb80ba2e5a0aac15509d51c1e37a94008e0b0de4a6141d583aa087a0d4c1a907151c0e91984668e0309dc39f46ff8cca29da37eca1706f91be6a4a8374842f085c26346f7907e1232379d29506f91bc645f84828dd74cfc1bb46e3a5d608f236dd31d06b517f62fe84828b734d442464533a59e0b1a26ccfd10905118e99d82c681e303c4263427d84fa1392108c6cd1d4e0d34108933a8857124485c42118422466a0bdc17b06ba10ac216cec715f90c9e8a58327036910ae75384d90d99031675386cd02f6031416dcda5007a08440da417b957a3a9c366817b23da02c20bdcabd0ba62ae2062c17b15723a9c36680c515922a2c029921c82f71f6499d40c595722acc1a38ea70d9a00940628ac90fb62ac42a5817b12c2312c9b78e8108a6175438d82db07332adc6c78ab482f72b243ed8ab11582086c1958cc5156a05ec029c6fb2886206c029417b95821ac45618453026a37cc36f92511bea32644d789b50a660a54215842d04a621ec42b83990cae16e40bd4347958e0df41ae8b0e836b03dc1b9834682d706d40b540a3a31e028a000c00108c511c6000847088ab000422a451b8002146a36ac0010f391b3600087fe8d93000436646c180021de235fc0010e011af6000873c8d5f00043ba425580020952155c0010555026e000809a8d370004357469180023e4a02fc00100bd1a26000911e8d0b))))) (q (q (q (ReplayFast.packedGroup 6 0x206c3ed848d07c60fb400188db0932241c0e286791ba6139410386ef0282076436c806f114e04f41804499891a133446788e7073a0e6c093871104a618fc28b86bc891f0764452863e85d303ec1be40018442007c38d800101d20df4131c633234e2142000c221003e150c38d82210002007c13186d703ef0a2417481f684c720cc233853b02461b5c16484e50d920bbc0e281a70b5616bc89580c327920c5c1f588cf17662f1a000c221093e007c419871b00020b1c21e936b0e4a098c00a86cf0efa1eaa21ec83305c60b74895806f238a0694350426390664dac3928619002a251c22e880b0d264bf2000c483003e08840008263059f19d41634263893e459404d883306ee119c38d82c7059e198c8e283750efa262413142cf906640449bd8571051218644a3880a84c72444272422181f61a02000c01f0e360884340823d024a209c3198d050faa15e42d585ad02c2123424c80ab10a20f7c73184c7059200042724221803e07740748c7d06f9007e00f819186da0b1a041c6af1b49007e16387cf058e020c0c8881d0906098c00f823d0e36088437682cf05ca0fd68528e5d0efa32449ca8014859f08f4376837d0cea0d6c2c186b10e360b3c10f82c90fb60f5424686c90d7a1b4c1d888cf1c250b3e11e86ed06f60a86655941923e90886041821586b60a842704083858e19d4270819104c608f43e7837d0c0a120c40e801f0d62133438d80830c961afc328864f0fb6146c246848f09ca04442338205042a480437083310eca1c3438c870f101626a41da83eb18290856270837d0c0a2584625822082232e4c1678015238603f410a81110b91020e163867509c20644131823d0f9e0df4302881d0906133438d80830b120dd43ed848d1b1e0ddc1fa89af1352351444f848f09ca10f41ea8466891f363c37782e510821b4221ec6b1040a480437081ef0e1617c420fc127048f04ac12343f5847a1f6c33a84e10f9e0df43028221814617a2041c2c704c608f43e7837d0906007c358871b07ea020c43d89448107064416387db091a19d4270860509061cb4358801f04c608f426685ed0bde08847c8870b00a204ac0d584f70522020c16485e90d0e26a41f58ef10d79020e04184e5042a365c6a3846687eb13841ba85d11b1e0dda0c8c4830d620b1c33a801f09c2131c3e7837d0c0a06441ba85891a5a26a462982ac83230b1c13183f5003e1c6c0c840a3972a125c5ca90c10a52178c20f815903d6028a0c8c67509c208f43e7837d0c0a131c21e8d8f0fb60644377848f1b9a463c91a943a887b19d411e87cf0fb610f4377848f1b9a038c8e586730b8510f6270837d0c0a131c24683ab09ca20241648563194a07143e98817085f2e6c8768da487eb0b1c217821f04c6007c163850b047a15ec1648483058e19d400f8263047a0fd421e85c786d2422c292443d8592200411e43f58e5a13841ad8583098e1ac42668891119a1e0444a88db074a0efc387949308ce0d6c3008583099a13941aa8205271210f41fa833109ee458a2bdc4e10dda0ddc2eb835a8a1719d41ad84c709061ac41dd878089d31bbc6e644cb93ee119a247c4970da10db6074842e803f098c11e836d06b6007c163880905920e0e17882ac803f0db41ad801f04c608f438d846701360bbc1648d9301be1f541be80e91b1e1f6c1c18b95093e278c36781f30af50db6163836d088f1f6c04d436d89c2164c10f836d14560b221b6c36d085f1f3c1be43ff891e170a1ccc88b02e90db63dc87b7066b4fdc156c7db0919007e131823d0e360cd41b6848d01360bc4164801f06fa03a4664836f06b613842eb821f06ee39bc53786ed211624f200fc09b091a0bc4164836f07ae08a4a4981eb055a007c10f436d8faa0db423382ef0592098c11e837b213e0cd41ad84e106fa03a465582a086db0cd44fb821e866b098c11e8335091a026c178836f04b60b2219ac263047a1c6c96c82c905de119c1b784010faa0df40748d8f0c390b166d2821e856719bc335801483771aac12981cd040e06ea150c5d706ed0a5e2e58374852b1f54246426b8a2e0b9a131c2c70d761f3c34041df90123912092c48307161c7411e40e989061c7c1c540c5866e081c19a8124812f1efc4cc8c4b058a1fa2042c7d700b2021455f87db0f9e2b041648ac7018a152c6348cfe810b016455982c9139a19d4042878b0fae2b043ed8ab1012e1f3c56380c50a9603a455b81dd156a1efc6bd8999132e268c307861118962ecc42d85410e5a0b540ef420d8d620a848ff41ef8d621dbc60f41df9192226433e80591566077c14b819900f60b440b741418dde0b840f487ab041a07bc0a0420d8566098a0efc2c900b22acc6ea8aaf275a3aba0eec78328e103a602c8ac705922acc55886750163182c6cf4097812e0b2402c8ab302f62ac433a8ac703ba367a04bc74d0529021604287db1561021602c8ac30f9e2b1c8dd8793158e0b243848e3f018a31a202cc2c901d22af413581df0162177455a85d9156e3a9402580590f9e127437a887480b303a428582c9157a077c0588ac30bba2ad4681826b1d4a0b6402587bf069a19d455f93b900b21f4456381dd088a12d466c89af038a11e46a291c7048207fc64b84ab09d229eca1d4059859209ac0ef80b101d22af456185dd156a142c2ec8ab727722afc75280850096) (q (ReplayFast.packedGroup 6 0x13341be83eb080e0ddc2ac8571091a13843028e21234a47544d88253049e0944028812d02560e5434d847b05a9024636686c9069a02bc375809103f62b7417286ef15c620740f380730e9a1d3ca3e840f002a09f41368ad680e7207417290a51cba01ca0fdc467015e1bac97684670d9a069c05786eb0f162b8c2ea85f90df107961e583cd235102465718091124d04762ed86da8123119c08e84fb01221b8c05786eb155e1b24366834d0fc6177456b81a7103e08bc9be845b057a101c0fd83b11595047604880af0dd6119c36486cd069a0b948b792ec8123119c557811d15ba0a0c56b81e50a661b340d3822f238a32442b8831f012105e62ee86ea823b0474057878b048904761d280af0dd6119c371811d09f605e45708ae30e5e083c33687d70da905e605786eb08ce1b345e181790c6e4bb20bcc0af0dd6119c36685db0bba2b4456b85ab034e20ac8fe411d8d921b341728467155e0a0c56b81e5034e20cc08e8178850702bc375827d8bba119a107cdfd15c1046608c91af0d4107ee05786eb08ce2b8439787e9136226042ea85dd0f2e1be456b8559007a1a9200ed123003902be0578ae2837b0ae437d82e5056d02be364804b0d9a0d3405782e50df60ae440e81e70ade092c4e18e3900c206f4852947d0e9a07ea057c67508ce02bc56b86c90096132455789d10d9a0d3427d87cf15c2181401085d90ba62b4412e8d030dc60b643978445096a1aa44d789b1038a07341838d45130209046d18f4103fe163c2c88189841e325a057c6c900961b341a681a704fa046c0c48573015e2b8c40f931108b60b7c0b0916507d109f629986cd045e471493e4247905618e43534189869a1b2402586cd034e321c0c490c5048e300429942478d9a15b40bccc910a650536181835f04f903ce5b6821915e50006163800106d9007e2c18fbc8003000400f80f3091e36920a0c1dd1ea210ba079c01f000203cc11080fb06fa120c35884cd06ea0504325814d06b607741bb84b1058e19d43ed8667238a162424687f5052205e4385876f05061b940ff834b01ca16f449c88c50bda17d430882468507258400190c1059105e61bb837519862584001834305910536163859302820dd400f881b0299050600f814110360b1a0a0c37509061c6c00f800104ee03cc11080fb06fa1ac426383310c7a12341d582c70cea162414181410dde332436982c9038a0bc49c588cf0632030c029919f02f10a0e00f80010e3609dc079822101f60df424183310c7a123416383750cea162426383ab0d62139414182c905e2158c9c587bb119e227418981c50da61bb41bb89830eca1c3420f83eb20d10a0e1418d4306b50cc6198863d09190cc607d838f07c60cc4860835a866303ec1c783e305070dd40908235999215e43769419287903ce07982c682f30cc41bb410786d2427a079c01f01e615c4049827700021c6c33a881b0f9e47143bd8681030a1ebc3d484030dde041c036806905064eb440b84c50a12155a079c01f0e3603cc346868b02f244ac1638235238905e600f80f302f2123e33182c682f3007c079868d06ea0b1c0a6c35b003e1c6c3e791c50d021df40bc40f38002007c38d8221058e1fd420f877d002a123c294814d0dae1bbc18880f30695123e24780fb003e0b1c000867500d21fd420f877d002a01bc0ac917a893314042b3406980da01a4313448f8002007c31986811b4a07741bb837d09060dd4247880905920b1c3ed848d00062584662448f8eca0b1c3fa841f9036202a204c6210c4a01ba1c6c4ef0aa6415a13bc00104ee084c1634277803e000438d82770d02069c1b783338cfe403c42843318b9a0d6a004c8330af21bb465587b30012214213bc01f000209dc37786ed147e0ccc204833086670ddc00f883300021c6c01e83750b9a0d6c19980150ae21554803912b18050cce1b7810484ef000438d801f106609dc2058de1002a0cc616e880684ef15c42aa87a8832315e46bf400180020b1a0bcc403024100063ed8000824317341bb400180020d6c233801f0906133438d848d013604840c880fb06fa0b1c33a85830d62224444a817904ee0b94167d36b0c32368213bc35b0cea160c6a384e482f31dbc3b8870b083e2eaa092d1890aee4832090c0010906131c0bc86cd04ee04941c587230e420b1c35d848d05920e9c23383ed06b6133433a85830d6241449c5851319f6233c065820702420cca13bc1790d9a0b2424684c700020d6c24182770d020df416386750b06000c46d872d0d760e9c23383ed099a3c1c33c86b1040e4e2c28988cf0196123c48342779f7a1234263817905920e9c366846707da026c000835b0906133438d8583059e1ac422a86bd0aea144c43d8cfb12c2233c06588eb0412081c199839b038a09dc386838d0e4e0bb415886df09660cc21c6ccc704790b3e000835b0b0612342638467090613940f9c6b120a105e6110848d00020d6c241871b032205e466484e482f3119c26386b120a2160c1674001893206440008221003e1c6c27b809b071a07cc0f5912b1ea205e21c6ccc9071a0f3c1e88cc089ef120c24c871b044200040c880fb06fa131c31e848d0756332423383ed09ca0d5433c820511b62f4c46192548933120c38d801f08ce0884000819101f60df4395872d098e1aec26682c901f21b3417782c70cea) (ReplayFast.packedGroup 6 0x1f443ea80470eb20f7473f8061140a2c4459b8ae316e62bec56486b120161efc2c1813087bb0d5429a805487b7452c209851e879b457410b83611fb50f2e0239030872f158c16d84e4864b0b6c54a420b85b63a9a0dbc4bb072d06b60db820a80ab1f441aa80470faa022c1638b1116e62cdc5bc8b6b15f61c74355805529da2b2423183a702ca347c0318f6a80ab2c4418181ad0b6a132402a408b808e022a0d6c32506ae0554571405596f24f5c5b98b6b0d561c7416387bf1a3e05943608999133e06b4641898112ca0154a1586df1e82075c4798bec86db24a41b643bda6962b421cbc3970f290db634b85650b3a1e5a1aec1f105310d56023935f058d09566a284d11abd011e3e782c70f9e011a0a2c2f1075e051418a421195e62a5491f8aca808f011c12a874d1b1e0844960435385e60f9212ac21104a90d2e266800109061d9c22b43438256484203dc07b0ed2115a19ac2f10a2e151445e864305cd05f62558d2482af2bd4a3d8b6c811b073423f40478f9e1f545b5808d29da118c5648afb16220e9c10880471332322418a80c3058e33ac0e6815704aa1e2c920821b16c228142d6817d0c5108463e782108663071470a4211858e3f0c04687d50186084215fc6cb057d08465648b1108c6110a0c3c35d04210236046833507bd04ee9898af4811b1f3c8608c3901f6023406f8d4306621f543df899717664a8a071c4e70a2d03068608c3907ba350a035c06b104616c424980e30cb603040c3813a866b18ec860432596220d84556408d81be0d34192832305120232198c3dd101d0cbe1ab92ee863f10b426342d9804207541aa84c6859f1244456429f834e14da149c95718ea21ec36283070f7d0a36a608baf16fd033e3e78b72815b02b406742778ca20e5212bc3f309d909063848001099a1c4c1de871480370f241d1801b09e506f6310840923120b8c3a2814308c102268bb808882c7182c6264091a1aa1d72038c00f0905018614680710d9a1b2403081630a660b9440e81e700e61bec167858080e31b24366816305ca024414682c905de1334030807106ee14cc33a87d7103a079c3ed86d504ee01cc24687cf0dde0df4371869100060ec44b081ef037a1fbc23889af135226d41fc887b11ce06ec2c8858f0d3106f633a85ff0c0a035c270418b905210fc76884250ffa36bc2544189a976095a038c6c90d9a058c03081bd00e220742994163851a0b2436486cd069a0a4c14f837d058e19d40c486db0b06046427083350d6208ba057c19b015d046633a804b034e207c72c818b023243140b186270cd215cc93e418b834e396418f80d683130a3416382930d921b341a6825d0312069c40f818b1a060b6464a4189851a0b1c33a829f06fa138430286c90526012c264838b01220b2417784cd0d9a0d34371872f088a26bc4d889571a8a260419785b51a060b6425a86a9151e3d040e281cd1b4611a4120859103fe0622197c67506fa138430286a902a10c7e0b182b68633182c00742b780962a0c711429f8f9e14ca08ec82b023a18dc601857317850a4e29987cf050714cc3ed828d0a660a0c145c7d700010a0e146838b06ee0df4164848d000625f41d885330cea024417784cd1a5611bc4d78283234a4754145829f052637d2145c12d0256234c1d8839506e221fc12186b5035e1e048004283851a0b24246837d000625842998091065e1f5c34442438a2e3fb421b41798fbe000208ec82b26fa1ff416f8638822f06f403840ff8b5647f44284093841e0072030c0910d921b341a68093056e0b9412580610dd60d4c07f8abd10660a0c145811c81ff018436486cd056e024c1a682e5049605e2030c6cd0d920adc0e580930dc61c6c1be811700c2138429986750fae1b545d18e2080c3045c36686c9056e024416482ef069a024c371883305060a2c36d82e522de017441982831b42069c38d900f0f4a1a9c037818d0ae21e8c08a80610486453407f86590b061aa4819428b834e14dc4ca806e822f0d343648093056e1b34172824b08f21a0c08b8833034e45bc141853700ba5474037415182a20dd20e5c2e517c620a40e54117856e024c1a686c90d9a0b9412581170fae14ca125c04b0df643ec145824a822f11e415b80930d06045c3b185330cea14b42f185aa822f045c2d542b78a66024c3e787d70eb5091e0d382470eb50a466418c4b0a0d091e41582830ebe149c123428d851a0242049c09101260a361a98161810a2b2200ec04b1c4602bc08d8015003a0584a634093812614ca057c0f51c45024e3e786cd01261864364834d015e0b943a7881d28f902be1c5834d0d9a1b240498619015e13841be828d0fae1b543b082670e0e0dda146c38b069a1b3436480930c3202bc270940306fa1d2429586d5051a099c1bb428d80961bd427840af834e207c22f84eb05b200548e293fa81271c6c36486cd015e14cc3e780930cce207c141927d0ad6279a141c2df051a4df2049c091010a0d4c1be838b09c2024c13ec377048b099c117c7d70905024e048808506a61b3433a86c90dea448436d804b1c4226c44c0809306820af42e5879706ea156425f84ee841f012c37a856d1cb23a5c72141fb8c1613ca0e5c3db039502be04886c90d9a0b94377874d0eba1d3c3a0813d0daa14cc297871b069a19d4042881d0ef60d4ca3e856f0f62))) (q (q (ReplayFast.packedGroup 6 0x186c0658fb2808b027c5968045031507d626b85b883c315c4648418b956e39140c581cb830e01840ddca130299011604f8ab7008a2cb40c5c009166a278433e87bf1332000c32e8e1715d101160228ab681830f0c7b68d7a813f002406086750fae3b3c04f8b69065a058c0b2c08505e21f6c578409f81821f5c76786750b06021404f80cf065a39149d687db00c239fc2dc80fba0660ec42d28512813f030404f86750c1603ea0a3c08f0952005207dc7d7065a02140228d68813f00242bc80c10cea206c3eb808516e203ec01b86630fb63f743528af902be0bc431381470a522aac025809e8203002433a85830f7e266446682ef0de64eb457040fb801202141a38201029903065b580c1271d033e0048a0281832b248a28075008a00ae3548a050f7e26646418c4b0006167c956902d21e22bec15884dd119a0bbc17a8ae300560f6c82786c680eb00245bf4045830e053452b8043057221146d0403780121bca019c5791fba1a9c34a803c803f4e2c4678a0e803b19642e14009806e007413180c10f9e0b1c00e8033006e1d3400487cf26bd007607d8033006e007c897801c803f03ec00f801d0066011401b401f8fa2033c00e823d06b60b24348801d0716120c00f807509ca36044a9938b0529033e3e880fb1f7a01d4a7580cf0f9e2ab2067c1610202033c1778075029a051ca83410180ea05840a680cf0faa00dc01981a7105604040b28ad106de47e433f923b0d4200f47224165828e176c2e78e7f05e22b9c9c1836f0131040601981a7155e2adc1b785db0cfe48ec55a403782020afc01b412f8392089a080c7cf025e0b1a01bc7cf058e007401b812f0f9e40ec9604037820201d409787cf0faa00dc2ee8f2516d61f5473f87cf00c201d45718aad1d822bec0e986ab1dfa22c446d896103ea2f1c0188fd30ede0fe40f041478b06074c3558d40825f1f3c91b41178b1e164423b844b051e051c2af410182020f2c01940ff858a2e6c07b836f07023bc203ac0c1006603fc03a8101804203ea03ac0c1025e04040b2404d9332320c3c289a3009a06ec3938074820300cc172882903960e1408b81010ef200cc08084211f7a1f543e788291da2191c0c585c108c232bc3fb85aa820300cc414845908be2f0c3fb85ab0b5a148c08087af202617120b2c033018220a40e58117025e38f401980c11052072c08b812f0429045e0508116825f030401980ff834e072c1c2833281831f3c00e82c680f73e0c1bb401d8f9e0072026c6a905de26644cf89a31906322446188c512da233477589650376456c06c859127e211dc2258547028e157c1ce83af051d0076026801d00f6030491b407b95c601ec55683590f7e267c4b28b79255e3b0203dc01d246e462c026c04d003a1f54920404d803a2d84026807b164a0974782407b803a479a026c04d16f22dac564801d00661f445b986ab0e3a06e407f8aac809b2de4564801d15c601843098999133e26043e88165246e2dac5b98c830e3a24140e684790f0a1aac4b688c519120bbc5b08a050fc6164c2ee85af0b560134061862915f60c5477583af00f604bc43b4311807638f215fc3a90065091e6c98e3c823b09241888a6e81ff143401040af81ca07fc8a040a181ee2e6c05780a107cd03865f78aca803b00cc5bc80e10fa21f5415f8fbd16e62cdc2c185cf0bb62d1c59281a709c653b453386b114d6262c2558961173617043708ae30cc208145568385003903865bc803316d6038459b85cf0bb62d1c59284e3159203fc4fb8fc729da012c3e8811d155903fe3e880e1166e176c59280ff155a173c5a3803309c62b2457182ef16d62de408ecb730e3a429a07fc033023a1f4412340e196d62de476087d501fe2ab41eb80e1159253b43cd8d8103a60edc4ae43d795c603fc5568ec10c661f445bc85ab08f249c467b40ff8fa203fa1e5c36f0031007637a801c857f00cc415863318fa16ac3ba849f057d03fe31980331056069c12380fe87530f5c91e436d95ba2b0c1778eaa8453160c72840e19f8618cc01994e90452038429694aa857f313c42842638066098c15f8fb885974ff438a419987da33b4218819905960f621a1c0012132120a157cee508ea233213bc579023d051e3278276821b051c36240338f9e00ca02acb5915ae36545774047890200ac1e982cb075205bc1b64005800a0dc201ad31506ae3832019c2c70066011c91b4033858e1f440198055104e011c59b80350e9a173c2ed8b47055e2c9201ac047166e2c440198b6b0b9e2d1c3ea8afb06862b240868aad185a165c01a43ad991250d44664355890200ac21b85450c1a1ab480442af8af21bb420180f70f6653cc4ac82ae868739bc1b48778826312147224033858e1f441e585b500aa011c3ea90451f7a2c4459b8ae316e62bec1ab858305ee07cc3588d2d0f762ab467d8033119e2274103810d0d76355c56483a719d60d0c289839b1da6093c26d8886821b011c59b8055104e176c59285790df6010c02584bd00be13c42538cad07c21d4a045c35715c5015616387d107ba1f540238055166e3a9c5bc8b1116e62ab457d8a6729da2b24698916b059a0e9c7b58999133e16142c380cb1912260425d83ac80ab0f74045813106aa015408685250eae126c8b943dd8262022c1ee835487bf19646d243dd81ee36944ac83268263) (ReplayFast.packedGroup 6 0x346464b8ae103fe06d2065cc8319120c5406185ad0b5e467c318847908e60b8473284a30e36416a053c00910362d142ea8b230af21bec0258733071a1ec48e282e1259902860048b0f0fae2dc450086a9010a19d455580a10f7216242c78b450cc61f6c2e08af909563b2c4df83a7014e258446787270e52326c47386490a8a1c341d040a18d5202140318efa803f007400b80850142007c03bc1a7070a36840818c91238a15c493e401f8fae0cb440d80cb12c2007c33185c10956326c3b2841f08923244296857121c610f411987b0803f1f5c00f87db00ed007e3ed86750b121f5c354801f02022a54a8d828706de2b2a080c6a905e20ec443d89af0fde17fc91d40cb9906000c6a887db15290286004801d1036032c0508b45034e368433181e10d49032e004801d010a4bec2ef800915561f5c5b884270d52320c6448d510f0a1c9c3df800916e2280433a899700c61ee4189814b075e1924135401d8cfa005c2c98075003a2b243df8999190632d45bc80a58d521efc4cc8c4b205a320c3978d7d061231943f48515039a053c135879e803b002403a801d0f7e2664625803395922c44001817305190076052800f1592281435480a50e120074172883300ea005c08088db01962d1c0198b251426048c0d3829f1b4203545718e7f074a0fac57d935d066e03941039195022a030c037831504ca23544678bc911ce34b4686858f0669040600180d515f503ee39d87e904ea1b1206ac83301a9032e2ea80cb16490356091829f22c9029603a832d002e35a43df85ff04562662050c0090baa032c5914033906600cc8bc9370803b2b240528075002e1efc4cc8c831896322455681d3003a05a4588401d8f7e26646418aad03a631945bc8d510e36307462590c700062bec8168cb5133e25946288427106613cc72480d505aa2d1c46480a11eee08cc592801d099e10a46bb40d59906074c60e8c650d52312c863902d0b12392446682d505ce0d4c43088c908fa3de200ec8330eee1ea43d585710039029603a867d002e164c0528ac8816b145c46540a5865a3b3c3df81b91332272432e8aa4814300cc89586310e8a0b8c050814321961dda050c57927a600ca03bca9d15d60fdc59f401f8b12175454c8b1d15ce1aac00f40638012018a038caf502ae1a7a031c99727160a8a022c7db001228043eb8b7128d61db439387290642220c0428aab0f7e265c00b859315f20bc49c5927901a900ae39a860f1ad1007616e8014802f005c00e823d05920e2c163802b00c200241be835b0cea182c11e86a90e5e1f9c4d7895718ca354418384e501061932015c38b00120df41ad86750c161aa439782c919b21f9c4d7895718ca018c3ed8684803b002400b801d00562cac55b8b2d166a2cc47198b3723e21cbc33a8aff037218142ee8a9b1afa2c4c10f80a100c100ae00e926b002e00747a58045005605ec030814d1c7a028410f402b805619d490440458012007439e402b8c1635f4910401d8012005c00e8ab7166a2cc459b8e0115d2000c066401d801200740158b69157e09840c38d7b0c1608ea015c017003a00ac33a8085030e1efc4cc8c4b008a182c6b28d7d1615011600486750b062c3c3549153054500ae564807516f247c4588401d8012005c00e867500562da43eb81651d9e49d40b1402b8012007440f8085002e00ac1a68061029a1f5c3ed840d034e20448fd845b05be47140c283e90a921e1a015c017003a021401586750c1635f42c187bf13323dc49d6836c80571f5c004946b020100760159385001200ac56480171c8a00740dd828280572b24015801d16d500ae5648061029a02848a2401d80ea173c0158b46802f002400b837d06b60b2411180010d22007433a838302c500761638017802e38f400b801d02f601840388045156d01c600b801d02f601847a58045829a1cfc10f401d8012005c00e8b2b166a2cdc33a87d70c0a042a00ec01724d6002400b8f4b0bb22d7c35492370cea1f5c3ed8583065a1bdc9c080fa802f0114164835b002e0d34030801d06ee17341ba8397007f20cc0d391f90a3d0076004801700c20114164801d0ac6139402982c6803b005c1a68045050e0b1a00bc009008a08f4354835b05920df4266803f06ee1a0c2e6837500e2131c00b82ef08ce0b6c07b801d09ca182c257407180120d6c1bb85cd06ea1aa4164837d106601dc08684e51b42048c1f583a5075a236c05280c3062a23544678bc91a5a399c2c18070814b465478880e50672119a03bc2f105de132c246401780120b241be84c701f2005c18a8fb3119e165469640178b46166400b403f801202942bc8045047a1aa41ad82c906fa02d423c85970b4a16844668d2d12c226a44678ce1062e131c0e984e5007e05f403b40b580120294022823d0d520d6c164837d021a139405a80cb81964dc2086c6a903a6307484a89530b3234b205ac0f90f02003c05a40a5808a08f400482c905ea0bcc2bc84c90d520d6c1be84cd0cfa029423c848107a6217c49f8179009217842da810d098e33a427286fb03150436177846705e2123441984011b42204427282bd03a60432052c00905920bc424687b90d520d6c1be80a504021b0c4ad893503f6169a100c2c902f30bc40bc848c814b00241be85a3061a0c2c80f80a48317387c08f40cb85ca0e14125409f8786)) (q (ReplayFast.packedGroup 6 0x14fc4f28ad315d605c43aa4135820601a404c82e50dde207404383f482070084039c08f013202143eb86750fb6324c09a807305d2120c000848d06b60ec4305819080e702640b3813500e6032c2ec80a480e702643eb80850fb604d497c808f192619d403480730dee3c6c56b800312c2236c3588f1b227a0cec60586e480e7207437782e5070a079c039875d0342040c1a08e3c826b023c04c808519261f6c3eb8675031e04d427082e90906000424686050762064617487ef1352239c4d88971091a119c26686b101b21af423885910b1e151c23b8253074217ac38b4135831e01a4701813504c1063e04c81678cc62e4c37f80c6826b01a404c80850fb60882088cc0b0675023e04c8167011e087c07fc21306de069c08191c4811f059c04c80ff103a103409a8663011e0ae4088416781321f5c3ed80850cea0f540b382e906ea0e0c2418001091a16243588189876241720b3c09902ce103440e829f087a20420b3c09902b30f54010414184d62ada04cc099058d03560ee80d502ce062204cc09924f6026414741098dda15e413b804300960dcc2a981090f5a01bc0d1820e81fb03f420a834481330264146826300d201d45648b1107761efc6bd89990bfe182c6448b37028216b406181b4817b0a1c31886350c450266131806901322d1c0d2802281330a8c146826302b201a413182a301322c9405e92b482cf28fc0cf8833044e0a7c1758166831320cc11380d5034e0a7c51f916502ce443c3a882e3031200520acc405032219940cf883301ea4834350818f0aee056410641918cca067c41985370d42495c86540bd83ca064489582e31066069c8b7910f08ba005401e80bc832307944198c6d0b5a00541f882dd28ed026637688330322026415f9165089a497215fc83314ae069c887803c8573067c419857918090a8e15182c68557175404642a589ae1282151cac904ea01d214ac5db01950a3e1318069034b077481841918af220cc7e5869d034a00f43ae82dd0321033e06780ca851b0b1c03a8ac90f7e266400184f315f50a1e04384e91e910a0e04685d5038509d63df899900062bea131c2c704c648da135c0cb00062ba2132c5d90195098e163806916c2380c77c426184660292125cb9b085e11cc10a42338bba0232115c5ff2185088670184d725350856517943680d3007403481ed8fae088416482e903da26bc69582ac83db007403487d7047a0b2411086910706005c4ab8214826b206c20681350ef607b20b3d12b034e0a7c8b2806f0692485c0b342278802069c14f836f1a45085616486c308f208541744223803a138417480690cea181411e80170fae1a443cc89af12ae1f5c00086c308f20ba41648383042b1f6c24683b128a101a600e82c68013002403440a38012028a08cc0090231014e0048052841b0024313420180120d1a068c00901a1064e004819283f7002415541f9801244d20f7c009170d078600489fa83a7002461a41b9801251120dac0090ced065600492488317002498d417d80121bf20bcc00928f905be0048f9a82d300249f0416580121cf20abc0090c05053e0049274829700242fb4145801217ca0a1c009250d04f60049212822b00245b8410d80120e1a080c009158d032e0048b34816b00245bb40a580122d7a046c009164501e60048b68809b0024555404580122be2019c73b0ad100c60b78350803b0024018801d157e2da43ed84d715e100c65b5801d801200c40428675003a005c2c98033008a2d7c3eb80090f7e26646418b7723c232d44cf898112da2314354927513e62dc48548d1f0bba0232022c01d00661efc4cc8c83196a00c404280170b2601140528b5a808b19d43df89991896181422287db178900ce00480310fae1e2c35480850cea007400b85930f7e26644cf89a3190632244b2885b196a00cc5af8b7100c61e143dc8045161e01341dc8195041a0c4c21c81d3039a02d4168404d801219d43df86a90fae018c4cc8c8316e21e144d1885b133e25944b688c519120a8c1d38ceb041a073408b851701b21c9c17340458012005c2c9801d006219d404287d70f7e26646418cb500662d7c6448c750fb62be4022813d0c0e0ebc0a2812710d6030c2d785ad0a52178a022c009002e164c00e80310cea02143eb87bf1332320c65a80330d52018c2c48b450fb62be440e858f0b221ee45b88b5f133e2594022804d15c210349b280790ce607e2019cc4b065a388432e8b588063002401887bf1332312c0198b7e8063007400b807515922d842df87bf1332000c57d8c83196a265c5d9899f12ca3144065810100622ab40858ae308021f7c6658b7303fe1dc4905410b854a082436040318d52074c018410180121aa43df8999119a320c62580fb1c96029c02d892506022304173890d0006267c4b2896d0b2605cca608b731cea1b147108469091207340f7850281970bbc4fb8ae2814f1ce430a8d688143003c196401f8b76309200ec0170b2619f400e8085003e1efc4cc80a70fb60282053c009003a021400f87bf133e259405386630b8212ac3eb9248814f00243df86a90cea2d142c480628143320c0018cb5014a2bd204bc00905e20a8a00fc01d0fae007c050832d012d0286004801f003a206c3eb8017010a2dc458780a1014e198c61f87db0b82039457c84ab05e20e9c06588db12c2) (ReplayFast.packedGroup 6 0x86c04b80991cfe109c02e87bf005603044cc899f18963224001898112ca240c5c48acb15f61f5c07993f10e3e1d9c298409980b21efc4cc800304360c9204bc67504e9024e8e2937a80e30e140d3809280d301745618069245a0262034c05d1586016404b806100d22d940e58b41016e19d43eb8589029e1f6c03840b780ba2de204bc05900ba00740d38097016e09742fc8b78812f2d047b885d5012d02de02e8385034e0b5c049c6f501260ada04bc25d163d01a62278b1f14260cf202cc059020202dc1c4805d00d205343df8097009a267c4b280b500b74abc3eb811480b301a402e8427016e1b2404b867500b202f44f68b5b15ae2a8489e87bf00560f04177813702fe26644cf899701823b944c08c5112ca2ecc180805b067623e448c817704fe0ff40ad86e700fe38b432984b901bb134c3ca40bd804201a405b86c9084e025c02c86750c0a02f46bd83b1078635a439b802b0b6a1f6c36487bf132e2ecc4cf89651302266473f8acb13aa2a54772830100b6081409b88f912320cec0bb827f07fa1b9c03f8e2d1f4612e205ec09700ba1f6c04c40b782b2025a04ccaf502fe2a9a034c06900c2007404c80a50bb21774065825d0119026604b87db012e0164034806100ba0264577821916b5026603086750c0a016400e85d90bba026412e81410bbd02667808ae6812f01740fd408795e24a345774073881a0e14777406f8bba0292034c3cb00410176034806100ba19d43eb80850fb601bc0398201030e131c2418001091a1ac49d683750b124e2c4d48bae80e701bc02e806901fe0182037c06900c20174042806f010e05ec2b184e109ca01cc1bb85d101060dd2039d1ed00e5021e037806900c201743eb87db010a19d4043814d05d20e0c27084830002123430286b107620f543f7837520a626ba043c06900c20d3440e840d0fb60b9481c845f027a0574311406f80ba02143eb867500d20184767806f02f608042b180b7070613944d7808320a60dd2037c06900c201743eb87db010a19d41a6881d081a021c17484e10002123411e860507621fbc4d789571aa201bc272408780ba01a4030840d103a1f6c042834d029a01be1729039027a05e4172881d07aa084c0f39347046d01761638ac900de01a40a6818710660b9403480611b42048c0d3840b0ae252ec353805d24d901be03782c680e7097410f406f804201a4030806f00e60b241cb806900c20d3401f407380de01a4030834d007e082c030406f80de0b240348061069a36945cd855100e6191c0c68eee80e736945cd8551056601cc2b1832709c901ce07b89f7044a1232037c06902f60066030834d003101a603782e900e603e404c87d70002120c04283830cea1ac403483750b124172034c09900de0ba403984c7010a01a43ed93ad091a119c00183ed11b631c4678406981321f5c03784830d620ba403980f9000202141c1867500d213843c08a1b0c0a0d6c0618e030b5e125c21787db032101be037808700d2025c0e185d5011a077401b409780de025c72280990fb6021c2bc80dd012e01bc04c881b00e602143eb8675017a047c333841c81bb025c037808700e6026404287d70cea01a43ed80bd0212391205ec54b042e02f44cc8fc105e245d435890ff0f022a6a05ecc4b1d02050204bc08700d207740378099010a1f6c152406f8132021403980dd11b2021c40d87db008a0e9c04b87d7022a198c33a80690d6202f406585832716176c467808d06261bb47ee91e9038a00240d1806e817b037404c80870fb601143eb81150cc601a461f93ad0b8203941c484ab047e02f402640dd8132021c40d87db00e6152c33180850cea01a49d68e7f01ba07d43768fdd23d217fc00481a3194a071403740dd8132198c40d87db275a10742a5806903ba170405e84c3195e03c47a885af0bfe030c0898dd0810f021c010408f8cea070c08a85890d62018a043c09900e602143eb8087011e037446c8389022a0134177820521fe267c4cb8965176604444ed40dd810e01cc04c80850fae19d406e92f9262a383417783bb0d621e048b68b2a81bb023c0438073013202143eb867500d2164c70185fd1df626646258c890b52392406e82ef181e18fc4c588810a2e49e41a78f89152d03760e08acc811f01a404780a504ca380c119408f810e16d40398099010a1f5c04792f90d62040c06e406f8eba395403741038fb6026206ed31505de19d42a581830dee1e0446d88ff22a22bfc5958f370c0a18247d9408f80d21bbc04c8073042a127c31180dd0b5a17fc3ed9252810f026403980850fae19d403487db01ee021c08188d9022a011402683a70d620bc487f80631ed6160c06180cb1f06023a081c0990fb606ca043c06923da021a047ce9d085d021e377824b036101ce04c808500d2023c039808706ea119c081838301ab1f5c2418675026a0ddc4c484e50dde0352081c67505d2138430287d70002120c1c186b102a1021e08180730132021c0b8ce45026b069c40e85792476295c808805d0cce471464884a481ab0b946d0838504da3242043c135020601a4039808f0132021406a8e7f010e404414f843d26d6069c06a87d703ba4c0440e86750d62324422e83a5273a01bc9e48281128e107c0c2868b057616b47a481ff018606ac18a88d5119e25945d98d2d0dca21542c485910b1e)))) (q (q (ReplayFast.packedGroup 6 0xac42a29328804f01649d6805d001600741748059010a131c33a802706b635944d8898107161f5c074848302ae4aec8f684e4804f002c00e8059010a009c2b1808309c9009e02c93ad003a01741c582e9001603e402c80850cea138411187d70c0a120c1c18fb304ce030c03d401d80b201a402d80851a6219d400e80cb0b061f5c4cf896500b2021402e81ef032a062c36e8062803b016c0058059010a061c00e86750fb6009c0308045038634c41d382f10b12266404788cd1912246c81b81c50dae12741554061804e01643ed805b00c2016404283bb0016061c00e86751a6200ac6bd8999133e268c3088c4b1912000c4d5896510b6240c18d8aeb00320b9c9a9835328ce030c7c194a0804f01640058085030e00743ed805b00ba01a40228d31074e0bc47b5899f018625947c1808d004e01ba034c06100b2021402d800b030e1f6c02e8d311332312c97987d701e5018602c800b010a061c3ed805d09ae2bd202dc0590016021446c81870f7e266400187db15c90166163805d00162c4456480751a6226646258baf2032000c0b9401992a210440a482d480170174005838b05920ba402c805b0cea1f5c3ed80e909060e0c24686b10ece000c1d8896100320dd42c48e7327161eec43d889105960ddc4d4889d12de093c12987ef1cee01442ff860b0c2232ec1ad834b048212742d98177018602e202cc00b05d20b2402c806100d2017416387db091a0ec41c587d709061d9c40f840d047a1cbc40882bd1be901a6005805b09c20ba433a860500320dd42c487d700e5006600c805980b61f6c02d8675001601c402c806906ea162402e838b05920ba424680030762258403e80e909061ac4289938b1ce6030c4d483770fde182c7c1835a80fb1f5c02d406980ba002c1c582c905d21f6c246800312c201a2039c2c905d20174049405980fe016c33a800b00fa0d6c2c182e909c2181402e838b0592133424685e905e2000c1d88c9d00b24fdc4d789a9013e25f406486b30d621ad447385cb048611dc1ba88bd00e613940e7868f264a09cc09582c080e7002c26686b50d661244453847705d20b24001897d09c201741c5821b00e61c0414e846704de09a43cb90690aba151a03ec07f00f9024e074848307062fc203fc7db00b501f600582e900ba016c33a84e10c0a0b242468059018601c41c58f8304f901c600581ed00b501a633187d70b8249cc241405b80160b1a02cc2f1063900a671087e70c162caa013c6630fae266c0ca400b80ba002c05a8101004e05343df899f12ca013402c8075050a016c1c440278016016401481c300d201d40388027055501c60e1844f055501a6005838500b2069c00b801d00c201d440f8ce323f60b7c049402980b2069c02e800b1426018400e8075103e137c013c38504ba0462005c00b02c1008e16d8fc701ee28fc4ac840b1de1002e034800b00c201640a68027005227dc3ed8b470b1201c40118b6a80e31aa43978293135e1fa4182830f1a3900a6005814d00d2018402c81bb00e200a4066802380462d1a014c14d00c200a402c407180b201a400580610376009c038807d0b12033457d94ed16d61aa4397818880fb03345a3407180ba000c5788ce50d520a42014c003089e1282013c4f30cea002c1af814d00d20184195805915f653b4502800312c20f7c5a385cf0baa2cdc057823b0d521cbc69589af1362255c43d90a918ca16dc2c5858d039a10ac64b400b82c201c404b838f003a1aec0348059084e1efc4cc899f132e312c64488c512ca2ecc48180990056392404e802705620b9c03f891f015a16249a98353055e402c466807d0152002c27f848b15c5002e005802705ce0d4c19088830602229c16a88f5152607642e780e7005232ca054c00b004e0b9c1a9832111060c0445382d511ea0e3c35d8427043607642e783171c0202a42ea802904ba2b3a057c25d164902b63df89991896240c0158e491912009c173899f12ca2b4c1778e1b0a2e402c0574029815a408c1fe4027804e00a465989d080ff01a404b87db00fd02be10e8b46813b109c33e838f0f7e26646258e490056240c4cb8937133e25944c088c506561f6c5a38a050b120b5415882e711ea22e448f809d155a01fc9a983ef06a610dc805825900fa0fec0578655072a0b0c10182a6815f162450285d5016e12dc37380af0b7902de1ca82c3036d01f62c4807d0cae04a40cb409d803a1f6c011c44f004501fe3ef93d680e3016404b87db013202742da838f00d2109c3df802b1332267c4cb8c4b130231444b28bb3120639240388aad230e2814571820505aa0bbc19b88f5122605dc1fe827f00fe38b432986e701ba0e7a038c7bf1332312c7248903132e2ecc644802b0fb6007402e80b700e24d7a05bc1e504ba164c10d86bb034e02dc2fc83eb140a2b8c180832105de229c4418337015a081c0ec8cb2816f069c1c293af084502764fb8096813313cc04bc16100d20164213809701321efc4cc89971912000c5d98b89152a2bac05b8e7f1596081409b815b013a444a05bc05d050a09d204cc097003a1efc4cc800315d6175457385cf04ba050204bc06900b202643df8999133e312c644896d000625944818b89012e392405b82110fae2bea05bc02b056222e402e8afb103e1f5c2068663101603cc3b2871f177e0a6c4d3409980d2) (q (ReplayFast.packedGroup 6 0xc00485350dda007c0108003001e19d43df89971766028c2e38055a4be17649d486f6807b2cec2c48054803f000c007801f0a7601a200fc00306f60024007801f0076096c71e401f80060f5401e81de8013177c035800f0fae007c0338ecf065a19d4625806f00fe002411488cd1e5601f49ab40099036198c20e800880ff312c03e85b88013198c40d87d70cea15e47ee91e9001230240ce814680df000c625832d0cea0da4037807d9ad215040dc407b800601c440d8663172a33f42e04073800615e406f881b2182340c8cf8d5b229212a2038c00301be54a46a18289233d01ae00787d7065a01aa037c00315e24a4c579406b800608c48604067801e19d419687bf1ad226643028c4b160a1104577401f803e003c033806982ce05c2033c003003e003c0108e3d07aa00ea02cc00306f6074a016c3b50fdd007e0018427001e1f5c767832d0cea007c03487bf1ad226644cb86050c1e18446418c4b176632d43f4805907660b9c016853b00cd00b64b68c8307220e4c4668ee50b22179438b8b63005a2a92034c00305ca0de4007801f103a109c3eb8ecf065a19d43df8d691332265c2ff86050c1e18446418c4b176632d43f483a5187611640c083eb081e01641d982e700ce15fc8e2869c80cf320c65a8b5700aa038c56b405980162bc407d83c4803f000c3eb832d0cea0d9407687bf1ad226643028c8318962d5c8828b58801f01d400f800f00b2019c5028afb16222de428e8d9f15c6182c0318b3680cf000c02c801f001e2bec58883ab00ce2b8c82282f7026e2ab465f8b730d621e046c98b3680cf2c4403180b1166d018e404800280b3000c00f800f00b2019c57d8b3700c62b8c82282f7026e2ab42ed8bd71649019e91b8059803e000c57d80591621016e00191c123b6016c00b8298803f007c59b9237228a2cdc9c784e30005018e59b83df228901763d3800280b7127c03687490156000c93f835d0dad00f600183650dda0a8200bc003093a3d5400b8f82805f35b4001401f801e0076001837b04b5005e11587f2801f01d40078b47268a2dac00b87bf1332320c57d8b111b3e265c5d985ff001e000c3548b470baa2c9432280df254616cc1989224802f01d45b5800b002e003c5028b4715f62b8c35482f70f7e26644cb8c83189623345d980fb0b12007c103862d114242840508bf2802f2dac0078b47268a000c0078b470f7e26646418c4b002e00945bc872f18ca00bc3f440178ba62d82007cb6b002e01d400e9045001e2cdc57d8b1115c61aa41d582f70f021efc4cc8997134604fc6418c4b118602545d9885b01f633fc1cd839d02d63a7a00ecb6b007a19f400b800f166e281457d8ae30d52007417b87bf065a1cbc4cc8b79119a160c00186591066069c1bd81bd0d4100f60018017001e0c4200bc07516d600f400b867d001e2cdc5028afb162200746cf8319065900fe6cf9360807b2dac0018365002e19f400787bf1332320c65a8b3715f60074397803f16f1007635487bf1332320c9568d690c161efc4cc8c830d52312c07d89971ad21fa454783b50f3e1204158859b0931005e91b800f80ea003c3df8999133e265c6418c5112ca2ecc65a801725462b8c57d8b6b155a35dc01e842705ee1aa41028ebd178e042c19d8d49119a0fe429f846d01660b4c1b8812f086d005e013800f80ea002c00e801715f6003c3df8999132e268c6418c4b11862ecc42d8cb515c62dac17b86a91dca03ec01e8b79004a41146998b11018a081c1d58c530fe2016a01ecd7d0e5e17fc88d40258a76000a00ec01715f6003c00e800b04361efc4cc89971906312c4618b6b0d5203ec58883ab18a617fc308860f0b5611e4363864105fa153c0d78a1e803b000c1b3842911da3a2c01e80150c6201ac2e0856b0982473c044400f802e187c2d584790f7e2664641800f1ce9005e00e8075004a017400b8afa80bb1efc4cc8c83196a265c5d9899f12ca312c57d8ae316c208ec5568d770d520bdc05386171d7a35245e382d50a7e151a012c02515f6000c02cd3911b3d009600e8afb1622009400bcb6b0f7e26646418cb5132e2ecc4cf89651896005c1d983b515c607ec5b086a905ee1e2c05391030216233417383010a2e25e40df40258006037c860862b004a1c1200ec075003a009e001811d2a51007600187bf1332007400b83a51a8500760018367001e2dac001929316e5005e6bd860516c1002e181800380ba002c02c8675010a009c366801d05d2133426380f90716119c1778003002e0d6c35d8d650c161e044d789b1136a37a465286b30d6a23744c0885b01920f4c23b88a100c61ad403781d90d7201a4033406fa0da43ac034c76b04ad018e39a873705d9000e03180590fb6007402c8085004e0ba400584c700ba0e2c23382ef0cea0dd42c48069047a1b342f3848d0436000c1f688db211e33c486980e704ba0ddc2e8806f135e234c43d829d120d01be02c8085003a0ba400188ff004e119c02e838b001603e426384cd0d9a19d45d78e490e6a0662034c6a927b5018e02c87db0b6a164c02c8085004e007423382ef05d2002c07c84c70d9a19d4246800307da236c47f84331a1205b40728c3f09c2181435b80eb1bd1018619e8b1e804f018402c8675003a009c1ba8589010a017424183830fb64fa40a540618fae016202dc60f0c22) (ReplayFast.packedGroup 6 0xd40048045009a00ec016404d800600d4011800701090116001804500120d3412d4045800600d40118009008a0134003805b005b00b42ed8078809b000c02283110006008c64f80f7004101160018035004600f401d804d000600d4011803d0076054c004403d807a000a01ac003008200d4022802300da38f201ac0030082011401180771c79008e0048023006a02541e68009004600d40398b90810f021c57f409580060024011803501232e44a948d4303f200a201ac009004601ec0018035166e02440aa9144812300d401181b080f32a641ac8ace805b4d3454d4023805a023c03c8009268a2d1c0118746811f000c004834d03a501e60018035166e019e020938e806b02340fd800900ce01e401a808f01220024049c70306ae085a048c003038e2e42047c00305b2002201ac009006a2e440468b910086017e9b183570779010e00180430df6017a046c1c70005022646c8357071100d600480890069022e01a80088113000c0048b910472020e197831e80f7022c588407980ce002403c807b010601c41e6408786c22a6a041c0030492147a03dc003010601ec09880788107000c0aa807880f7000c0e3807980ce0084039c003049239bc6f28da4809f013c00140678006019c016853b2061019e004807300ce1d1a039c02d00120d340338003034e368427e8073031a10948c485770c5e403a039c003024a13f2033c023005b00b401040458876000a016c00300120f2c016803b02a500b6001843b062100ae0158002801f003c3f3402b81be43947a4401985ae1c7c26c40178c2200b2009c65f1659003e0dc860b28fd002600b804503860aac00b8045006e000c0098009001e005c00c802f00561efca948d43133207140a18c8302de11e40fb40458012003c0098017008a023414a80030cc6037c61f8b95218217048cf84730c62463c25181c722920a640f440458006004c0078009002e011400c8675007e0e2417b802b01961efc0a28583133214d446686a900f100ae00181c70289006602d84530505005e03380171c8a01cc033800f0cea005c3df8999189600643059378803f000c0aa82990b8d00660018013001e198c004801700e6019c16b87bf1346216c4cf89811332312c00f801902aa2a6a00fd49f15fd0066039801f001e19d4015801700262bfc4f08ae90a820eac1668d9f123a006421c85ff19a63b9a00fc073002e002400786751662182c00f4067800600240398067002e003c29a807b0f7e266462586750266020c85a821681071f5c0f0407b8006019c29a84c9001201cc00b800f0cea00fc3df8999189601ec047860b0fae141203dc00900e601ec3df899f18a22664625801713aa2b945748acb152a43cc85d8d2f040a09c403ec2d5221101ee57a813b154e438456e4073801e004c00b800900b601b62298e4480cf005c004800f0cea019c3df89991896409430581b915d22cb432f8b3080cf019c00b8013001e1efc4cc8c4b1c8a1f5c06b85ff0f3101ae288800280cf004c007805b800600ec0208006802f000c0358d930012005c3df89991896004c860805b0bfe141202ac5ff0053430400140178026013400980290006005c03680be8053004c014804d8006037c1bd81a70236071c51f40298006002400780130076000c40f8365081a1f5c05d8459074a4ac43df401f95ea367c58540138026007c052800f0466029413280030072051401f817c803f004c02c81648027003c00f8029009a01543df8997176638f400186750146004c6c54055809a00a400f800f005e1efc4cb8bb3010a0152026c04d1c7a000c1bd825b00510136001800f010a00ea014c01f0012003c33a87bf1332312c02680291c7a003c00487bf1332312c33a8059009900f66cb803d193d00a600186750076365c64f803d108e00a201ec00301be0cfc93b401f800600240078675003e1efc4cc8c4b007a091c026d025010e18145ad8b050cbe2d5a01ec01f00b238f200fc0030012003c33a8041007214d437b87bf1332312c812860b010500260048067009a00f400f88d9001e1f5c08a86b1008a19d403e838902d2414446f85830b12259406581c300e601ea03ec071275a00da033c0030012019c29a8d93019d019e01e801f0012003c032808d0baa070c03d829480cb000c1bf881b0af21bec021804b0e6613c42399469238a4b3499a403d807a007c004800f028a05f4013803f0326023201fc55b000500f600480a50466000c052803904c9007e004800f003e000c29d8167006d007e004800f04c2000c01d83d502f9002600f8009001e1f5c0338089007a00fc03e84a1000624ac9c88112807f000c6c98e44807b022401e8067003e0024007866300f6019400786750b72023c305803e811f2a6c568915121c1019600181f10dde01942e040898006003c01e8067001220249d68e44807b000c033801f0012003c3eb86750f7e26644cb8bb3010a38f40518d93092a00f2042c06f0041020e57f8d271655004e00183692a52350c06f81eb03f2004c2d8849726b101fe8f2800280df28ac00140678006007c004800f0fae1bb429a806710360774034806f00fb003c33a822922ea085c38191431332262c79582f726ad01be2bc881b0cea198c9f591e903fa057c1064069800615e43768369046a32aca0c809120d614840fc86a680cf))) (q (q (ReplayFast.packedGroup 6 0x138430287e7136225c406c89a9113e08f435887db091a006c1ba86bf01a2162465c851909f2153c095812d0ee21a6a00dc009004a131c01087db091a006c012804e804f00dc22840258012008401380ff088e00240128027004203fc233802b01aa0dd2013c02b004e087a012c009004200ac0168025026a043a012c025005b00ac10f8009004200ac11e87d709061ac401684e500621f6c00980090cea138430283750b12000404d887b1a3a25140e881c9197201440684031805a00f4010402d811e00ae009800900421f5c24186b1000219d43ed83d50136009c014c16306b5009e01087db00b1008600482c6803f004c82a85408037002400984e5004e00a433c85ff22d1006600484cc80270ba4004c01300121f6c03a401380121f6c00c801f0036004c0048053008a018c5c88d690bfe00ac2d9849f00b9007e00487db010e023400c401b803600243ed8019803240c200dc07b00320024017801b0e3e1f7c980401b80320084030401980120084043801b003e006401a8013005a2e446b484f30c163802016c0190012021c00d80350026022c04483a50fd24d8c4d78c7522860ef200cc0090fb60024043801b006a4ad400480130042021c00d801f09e600d400c8b91005a35ec3df899f18a200c42c189991262093413c80390e6a2b8c01d83bf05ce218c0248d2f155900ee0098b10807300845bc403184f22bfc4f08b3115a22a6c1df873500fa34ba016c0131722021c33e80210c16183c30881b90fca27845988ad11536450c39b82cd13460c8442d889b006100660048021010e006c01a80890fbe006200fc039003d006e016801b008a021c33e8013004201ec01d8b9101221efc30581b9012626644cf89e116622cb471982cd1906312c4c08c5112ca36d436185fb1e8208b426a8f1e807701ec016801b008a004c10d80930fce26bc63a87730bb600ec9b19143159d00ee00d8045005a01ec10d8093010e01e4331804b07fe00ec01080130fce26bc4d889811a8a35a40d4802300121f7c378876724a2382495b40938042004c305860f0c2206e44f08b3115a22cb43b98e3306ae26644cf89971a3e320c625898112ca2ecc07d8f4105aa002c12b84e680f3004c59b860b00f101ee0108671001100b60228087001200b401c8eef082e4d7a03cc07b1ad1011604380210012014c04685ad233e17fc02280790ce202460098b911ad1021e01080090fb607ea010c0090fb6008202fc08700bd000e0518002811f0754001408ba926000a044c5350005021e06d8002810b364c001408386d6000a03fcd970005001e003800280f3350c0014077aa52000a039ce8b0005002e005864080db372400140679ae2000a02fc9e300050176846800280b7383c001405381be000a026c00b06c501161e78002808707ac001404183e2000a01dc1e3000500de1b38002805b0da4001402386fe000a010c0750012008c0168b250042176c59b80358006037c5ca8423093e3d0a010c01b005a008c0108003014638f2019c00306fe01fa016c0030046004c004838f0a6a00bc0168b91003628145568b11166e2b8c10285830c1643fc6bd8d691332267c1df88c512ca1f7c5b9898b24a21c3c3858398805b000c6558106804701d4019935f0006004c011802d006600d4038935e8067008c0098009071e132400d8037172200ec5028b6b0e622c4459b8999133e160c30585cf189623144b2906f1ad243cc39c80331aee0c8448986a9111e14e4466846b02e900ee0018023002600dc016c0df172200243df8999189600b201bc035001200dc818803980060da45378eef01ee03f48c64037800654a46a1828907a202aa01ac023002600243988999189648dc00180df005b16b42ff83c68047000c01181c726be000c01181c7166e173c0218b468047008c71e8013009d008e0018013047248da00dc4f30011004e00487db0006002400992d9166e000c0048023065200ec9c740138006004c011800925b20434188800306f60f24200825f01de11640cd82a90746006c27983230272034a011c00300124b6402083c90046101c71e881f0869008e001800925b2019c70040138026008c51f800300124b641e48e3d1c8a069c419805d221e03d4063402380060024009803b13ee0ca401040138006002496c837b0792010427e8e3c8013008c004802d0026023c01b8b908027000c00985351b2600e401a802d0012176c9b18357159d00e600180130a6a008c51581de806b00b49218008802700b4011800900262e4401a8037810e176c1e6803f26c60d8454c40358006004c004802d0121004e0168009002600d402f8003002600d40e38009005a020a01ac009005a004c044821b004619d4264803703521d2c39780350cfa023400789af136226a44ab8d4518ea26048dc80930cc61dcc1ff858303560384005872f18ca1aa45478f411a5a4ab424082f709322b34450892903ae15946de4035806a000a01bc0030026008c0328035807200b40454013800600d40e381551c8a000c01a81c702aa00dc0018023006a014c0aa81c7005a19d410b8f710266004c4d789b11352255c6a28971196a4a5c00181c702aa04cc01682170756008c0298f710cea08a4195821b0a9e12b439793c105fe1f5c8ba8bbf1cee06b427c82ce802742d40094035805a06c4027802d8006) (ReplayFast.packedGroup 5 0x840058083000e00240008013004201fc0ff801b01d219d4270867b0d11002e004801b0906008433a800d06ea1624014800b002f000c0048467088e42da005c7db0002002400980030052008433a800d06ea162411e801b09061d9c35880e9091a026c35e887b059634744d4896f04a6093c00b8e7709ea002a014c0030002004c00480210cea00341ba85890036120c3b386b101d21f6c03f848d03fe1a244b08c4b12da262c00b82ff05fa0902006c01300060004004801b09061d9c07480210cea00a400080130006002400684e5047a006c24187670d6203a401086750056119c6a489610fb6320c625896d091a1fc400b926703921644120402b807e0082006c0130006002400080210036120c3b380e90cea0034014c377131e009622984e0801b000c00080090026086c2da823d0036120c3b386b101d2008433a84c9004e119c00687db091a026c012835b08aa160c4b086bd059634748198e1b1352093c24380170015009663d8072801b002400c801300061384302800d279e359c66c855d0ac22fb4232853c80371f5c01040058002002400980e900b6097404d802880070004004838a800300240108675000a0dd42c48025098e1f5c241800308ce000427281f30559000601980008007002400d835b0002008400283750006206c01287db00d20482000c009004200141ba8003004a1f5c11e801b021e0194004867506b6131c241800109ca0ab400980190c16162435883ab0fde26bc4d889a912ae351443d827b113e153c7328d0124020bfc1aa401b8012004c0108675000a0dd42c48003004a131c3eb84830d62000403887db0d7a12344d483ab00aa1fba002c01300120094263802100061f6c24683ab0fae120c35880010cea006c1ad87e90b0626a49d686bc80070024270800500060dd42e88377005e087a001c00909c2000c1ad85d70012008433a87d70906000401284c709c2000c015802d08ce0d6c2da80050f160ddc01a86ed0c960ffc0218cab00bd00ae03780208007008400280030ce90016015821f0012004c00c803108ce00843eb8001047a1384012802b06b6337c33a8583090618143f389b112e203644d78d4512ae26a4263878b0b6a00d432887f127e20014733403580260064358816305f60be42c186050fce26c44b880d91366253c4d4889f135e35147f881db09f211dc489854d09721dc410486e88063002400980210fae000411e84e100560d6c66f8377007e0a5a016c0090026006423386050fce26c44b880d91352227c47386b1091a026c35e83ab07da474c1cd8127049e094c12881168057004c00c800900421f5c00086750906)) (q (ReplayFast.packedGroup 4 0x6bc225400780421f6c00980030012008433a800b06ee0014263848d000e0d6c85a89af1a8a006c2418e7300de0dd2003c063000d002e0018013001200840038005098e020c27282cd00161f5c1a1897d18961f6c007400b80120a2a003c01300060024002823d0d520b1c33a800700220034272872f098e1f6c246800b236100460048013000608f41ad86830af90036046800c801f1504246400d8026000c004800706ee0b1c12284e0800f004c001801900120b1c33a802b06ea162400384e5047a1aa43978005098e1f6c246865f0756007c25689af136226a49e082ff05fa255c4c0889f17e63af46da81c50a1e01dc1aa835a80171d9c1174007802600240018019058e19d4003800d06ea1624005867d006e086c264823d0d521cbc1958005098e1f6c046804b091a003c1ad81050756007c25689b1135226d400a93c10902121c17f82fd1302227c24c885b0a5e0d544728057009a011a006c00b006e0ad420d8010801710649854007811e002401382c6800b0024010801b0906002c00380050fb6002400183770ece1ac433a809b001a260c1ba400d80060004004801306ee099c01240058006002423384830ece1ac433a800509ca35244b080170f72007422a40078026000400180090036120c010800706ee099c03584e0800f) (ReplayFast.packedGroup 3 0x40098009000a001c001802100161f6c2f340038012004c0018011001e0ddc006835b090600843b386750c161f9c9e78255135d002e004801300160104008800d06b6008433a85830c161f9c4d789330046019c040806c802300040098009003603a2007c0090016006c007808909c90036004800b001a003c04284e4801f004c00080090006120c074800708ce0014a0a84c6801b00240098001000e001400687df0bcd0036042800b80120b1c3ed80090026000c00c82c70cea08f4397800708ce0014263848d0136197c1d583ed23a612b44d789b113524f044ab8d451302239c5f98f410736)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h63 h64 h76 h115 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u125 Z3240 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u51 Z902 51),Z3935,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1561,Z2330⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3415,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),Z4007,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1701,(R u44 Z2440 44)⟩,⟨⟨(R u76 Z554 76),Z3616,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1237,Z4092,Z1237,Z1237⟩,Z1884,(R Z2695 u115 115)⟩,⟨⟨(R u71 Z720 71),Z3829,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,(R u57 Z2067 57),Z2847⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3301,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z954,Z3953,Z954,Z954⟩,Z1583,Z2357⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3488,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4040,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1741,(R Z2484 u108 108)⟩,⟨⟨Z583,Z3663,Z583,Z583⟩,⟨(R (R Z1317 u89 89) u122 122),Z4110,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2756⟩,⟨⟨(R u76 Z777 76),Z3863,(R u76 Z777 76),(R u76 Z777 76)⟩,(R Z1453 u61 61),(R u44 Z2128 44),Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z3971,Z998,Z998⟩,Z1617,Z2377⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3524,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1168,Z4058,Z1168,Z1168⟩,Z1783,Z2560⟩,⟨⟨(R u6 Z638 6),Z3733,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1365,Z4128,Z1365,Z1365⟩,(R u7 Z1978 7),Z2780⟩,⟨⟨(R u65 Z830 65),Z3899,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3096⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3352,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1054 u69 69),Z3989,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,Z2413⟩,⟨⟨Z466,Z3578,Z466,Z466⟩,⟨Z1202,Z4075,Z1202,Z1202⟩,Z1835,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3786,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1393,(R Z4146 u63 63),Z1393,Z1393⟩,Z2025,Z2803⟩,⟨⟨Z872,Z3917,Z872,Z872⟩,Z1528,(R u44 (R Z2248 u12 12) 44),(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3257,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u51 Z916 51),Z3939,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1565,Z2334⟩,⟨⟨(R u71 Z308 71),Z3425,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4011,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1715,(R Z2459 u64 64)⟩,⟨⟨(R u76 Z559 76),Z3627,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨Z1274,Z4097,Z1274,Z1274⟩,(R Z1903 u69 69),Z2700⟩,⟨⟨(R u71 Z729 71),Z3833,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u76 Z1420 76),(R u57 Z2076 57),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3305,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z974 u52 52),Z3957,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1589,Z2361⟩,⟨⟨(R u1 Z370 1),Z3500,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4045,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1745,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z593,Z3689,Z593,Z593⟩,⟨(R Z1321 u122 122),Z4114,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1949 70),Z2760⟩,⟨⟨Z789,Z3873,Z789,Z789⟩,Z1483,Z2161,Z2906⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3321,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1002,Z3975,Z1002,Z1002⟩,Z1621,Z2381⟩,⟨⟨Z431,Z3546,Z431,Z431⟩,⟨Z1176,(R Z4062 u63 63),Z1176,Z1176⟩,Z1799,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3746,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1373 u123 123),Z4132,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1994 71),Z2785⟩,⟨⟨Z849,Z3905,Z849,Z849⟩,Z1508,(R (R Z2222 u105 105) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3375,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z3993,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),Z2418⟩,⟨⟨Z493,Z3591,Z493,Z493⟩,⟨Z1212,Z4079,Z1212,Z1212⟩,(R Z1847 u108 108),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z686,Z3792,Z686,Z686⟩,⟨(R u76 Z1404 76),Z4151,(R u76 Z1404 76),(R u76 Z1404 76)⟩,Z2038,Z2810⟩,⟨⟨Z878,Z3921,Z878,Z878⟩,Z1532,Z2289,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3293,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z3945,Z929,Z929⟩,Z1570,Z2339⟩,⟨⟨(R u71 Z312 71),Z3454,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4032,Z1110,Z1110⟩,Z1722,Z2469⟩,⟨⟨(R u76 Z574 76),Z3642,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1286,(R Z4101 u63 63),Z1286,Z1286⟩,(R u6 Z1920 6),Z2707⟩,⟨⟨Z739,Z3840,Z739,Z739⟩,Z1429,(R u57 Z2083 57),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3309,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z3961,Z978,Z978⟩,(R Z1609 u64 64),Z2366⟩,⟨⟨(R u1 Z379 1),Z3509,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u51 Z1754 51),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z602 u5 5),Z3708,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1330,Z4119,Z1330,Z1330⟩,(R u7 Z1962 7),Z2765⟩,⟨⟨(R u1 Z800 1),Z3877,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,(R (R Z2168 u105 105) u122 122),Z2910⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3328,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z3981,Z1019,Z1019⟩,Z1627,Z2386⟩,⟨⟨(R u76 Z448 76),Z3564,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1186,Z4066,Z1186,Z1186⟩,(R u44 Z1804 44),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,⟨Z1377,Z4137,Z1377,Z1377⟩,(R u71 Z2002 71),Z2792⟩,⟨⟨Z858,Z3909,Z858,Z858⟩,Z1513,(R u44 Z2228 44),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3382,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1071 6),Z3997,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1661,Z2425⟩,⟨⟨(R u76 Z504 76),Z3603,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u57 Z1223 57),Z4083,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1851 u108 108),Z2687⟩,⟨⟨(R u7 Z697 7),Z3806,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1408,Z4160,Z1408,Z1408⟩,Z2045,(R u51 Z2819 51)⟩,⟨⟨Z886,Z3925,Z886,Z886⟩,Z1537,(R Z2300 u61 61),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3297,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z950 u115 115),Z3949,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1578,Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3470,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z4036,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1730,Z2476⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3651,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨(R Z1294 u58 58),Z4105,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1925 6),(R Z2749 u113 113)⟩,⟨⟨(R Z761 u12 12),Z3859,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1445,(R u44 Z2121 44),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3313,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,Z3965,Z987,Z987⟩,(R Z1613 u64 64),Z2371⟩,⟨⟨Z391,Z3517,Z391,Z391⟩,⟨(R u71 Z1156 71),Z4053,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1768,(R u57 Z2506 57)⟩,⟨⟨(R Z628 u69 69),Z3718,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1345 u59 59),Z4123,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1971 7),Z2770⟩,⟨⟨(R u1 Z811 1),Z3895,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R u44 Z2179 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3337,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1029 u5 5),Z3985,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1635,Z2409⟩,⟨⟨Z457,Z3572,Z457,Z457⟩,⟨Z1194,Z4070,Z1194,Z1194⟩,(R Z1822 u52 52),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3780,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1384,Z4142,Z1384,Z1384⟩,Z2011,Z2797⟩,⟨⟨Z868,Z3913,Z868,Z868⟩,Z1522,(R u44 Z2235 44),(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3390,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,Z2433⟩,⟨⟨Z512,Z3611,Z512,Z512⟩,⟨(R u57 Z1231 57),Z4088,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1869,Z2691⟩,⟨⟨(R u7 Z706 7),Z3824,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1412,(R Z4164 u63 63),Z1412,Z1412⟩,Z2054,Z2836⟩,⟨⟨Z895,Z3931,Z895,Z895⟩,Z1546,(R u125 Z2310 125),Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3246,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u51 Z905 51),Z3936,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1562,Z2331⟩,⟨⟨(R u71 Z301 71),Z3417,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z4008,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,(R u44 Z2442 44)⟩,⟨⟨(R u76 Z555 76),Z3618,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1269,Z4093,Z1269,Z1269⟩,(R Z1900 u69 69),(R Z2696 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u76 Z1417 76),(R u57 Z2070 57),(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z35,Z3302,Z35,Z35⟩,⟨Z956,Z3954,Z956,Z956⟩,Z1584,Z2358⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3489,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1742,Z2485⟩,⟨⟨Z584,Z3665,Z584,Z584⟩,⟨(R (R Z1318 u89 89) u122 122),Z4111,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1944 70),Z2757⟩,⟨⟨(R u76 Z778 76),Z3864,(R u76 Z778 76),(R u76 Z778 76)⟩,(R Z1475 u89 89),(R u44 Z2130 44),Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z3972,Z999,Z999⟩,Z1618,Z2378⟩,⟨⟨Z421,Z3531,Z421,Z421⟩,⟨Z1170,Z4059,Z1170,Z1170⟩,(R Z1795 u115 115),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z642 6),Z3735,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4129,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2782⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3900,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3353,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1056 u69 69),Z3990,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1640,Z2414⟩,⟨⟨Z472,Z3579,Z472,Z472⟩,⟨Z1204,(R Z4076 u63 63),Z1204,Z1204⟩,Z1837,(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u70 Z677 70),Z3787,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1399 u12 12),Z4148,(R Z1399 u12 12),(R Z1399 u12 12)⟩,Z2028,Z2804⟩,⟨⟨Z873,Z3918,Z873,Z873⟩,Z1529,Z2276,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3262 u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,Z3940,Z919,Z919⟩,Z1566,Z2335⟩,⟨⟨(R u71 Z309 71),Z3441,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z4012,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1716,Z2463⟩,⟨⟨(R u76 Z564 76),Z3632,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1275,Z4098,Z1275,Z1275⟩,(R u6 Z1912 6),Z2703⟩,⟨⟨(R u71 Z730 71),Z3835,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u76 Z1421 76),(R u57 Z2078 57),Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3306,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z975 u52 52),Z3958,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1592,Z2362⟩,⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4046,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,(R u57 Z2493 57)⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,⟨Z1322,Z4115,Z1322,Z1322⟩,(R u70 Z1950 70),Z2761⟩,⟨⟨Z792,Z3874,Z792,Z792⟩,Z1485,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2907⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3323,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1003,Z3976,Z1003,Z1003⟩,Z1623,Z2382⟩,⟨⟨Z440,Z3547,Z440,Z440⟩,⟨Z1178,Z4063,Z1178,Z1178⟩,Z1800,Z2579⟩,⟨⟨(R u6 Z650 6),Z3756,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4133,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1997 71),Z2786⟩,⟨⟨Z852,Z3906,Z852,Z852⟩,Z1509,(R u44 Z2224 44),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3376,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1065 6),Z3994,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨(R Z496 u12 12),Z3593,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1213,Z4080,Z1213,Z1213⟩,Z1848,Z2684⟩,⟨⟨(R u7 Z688 7),Z3801,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1405,(R Z4152 u63 63),Z1405,Z1405⟩,Z2039,(R u51 Z2812 51)⟩,⟨⟨Z880,Z3922,Z880,Z880⟩,Z1534,Z2294,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3294,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z3946,Z935,Z935⟩,Z1571,Z2341⟩,⟨⟨(R u71 Z313 71),Z3456,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z4033,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1724,Z2470⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3644,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨(R Z1291 u58 58),Z4102,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1921 6),(R Z2721 u61 61)⟩,⟨⟨Z749,Z3841,Z749,Z749⟩,Z1430,Z2117,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3310,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z3962,Z981,Z981⟩,(R Z1610 u64 64),Z2367⟩,⟨⟨(R u1 Z383 1),Z3510,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1152 71),Z4050,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u51 Z1758 51),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z610,Z3710,Z610,Z610⟩,⟨Z1339,Z4120,Z1339,Z1339⟩,(R u7 Z1965 7),Z2766⟩,⟨⟨(R u1 Z802 1),Z3878,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R (R Z2169 u108 108) u122 122),Z2911⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3331,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z3982,Z1022,Z1022⟩,Z1629,Z2387⟩,⟨⟨(R u76 Z450 76),Z3566,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1187,Z4067,Z1187,Z1187⟩,Z1806,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3775,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,Z4138,Z1379,Z1379⟩,(R u71 Z2003 71),Z2793⟩,⟨⟨Z860,Z3910,Z860,Z860⟩,Z1518,(R u44 Z2229 44),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3384,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1073 6),Z3998,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),Z2427⟩,⟨⟨(R u76 Z506 76),Z3606,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u57 Z1225 57),Z4085,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,Z2688⟩,⟨⟨(R u7 Z700 7),Z3816,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u76 Z1409 76),(R Z4161 u63 63),(R u76 Z1409 76),(R u76 Z1409 76)⟩,Z2048,(R Z2830 u63 63)⟩,⟨⟨Z889,Z3926,Z889,Z889⟩,Z1539,(R Z2301 u61 61),(R u125 Z3187 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3298,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3950,Z951,Z951⟩,Z1579,Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3472,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),Z4037,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1731,Z2477⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3653,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨(R Z1295 u58 58),Z4106,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1926,Z2753⟩,⟨⟨(R u76 Z771 76),Z3860,(R u76 Z771 76),(R u76 Z771 76)⟩,(R Z1450 u61 61),Z2122,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3314,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z988,Z3966,Z988,Z988⟩,Z1614,Z2372⟩,⟨⟨(R u65 Z396 65),Z3519,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,Z4054,Z1158,Z1158⟩,Z1773,Z2541⟩,⟨⟨(R Z630 u69 69),Z3721,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1346 u59 59),Z4124,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1974 7),Z2771⟩,⟨⟨Z814,Z3896,Z814,Z814⟩,Z1494,Z2185,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3339,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1031,Z3986,Z1031,Z1031⟩,Z1636,Z2410⟩,⟨⟨(R u76 Z459 76),Z3574,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1196,Z4072,Z1196,Z1196⟩,Z1826,(R u51 Z2607 51)⟩,⟨⟨(R u70 Z670 70),Z3782,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1386,Z4143,Z1386,Z1386⟩,Z2017,Z2800⟩,⟨⟨Z869,Z3914,Z869,Z869⟩,Z1523,(R u44 Z2237 44),(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3408,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1079,Z4002,Z1079,Z1079⟩,Z1694,Z2434⟩,⟨⟨Z516,Z3613,Z516,Z516⟩,⟨(R u57 Z1232 57),(R Z4089 u63 63),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1874 u5 5),Z2692⟩,⟨⟨Z709,Z3826,Z709,Z709⟩,⟨(R u76 Z1413 76),Z4165,(R u76 Z1413 76),(R u76 Z1413 76)⟩,Z2059,Z2840⟩,⟨⟨Z896,Z3932,Z896,Z896⟩,(R Z1557 u63 63),(R u125 Z2318 125),Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3247,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u51 Z907 51),(R Z3937 u63 63),(R u51 Z907 51),(R u51 Z907 51)⟩,Z1563,Z2332⟩,⟨⟨(R u71 Z302 71),Z3422,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),Z4009,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1707,Z2444⟩,⟨⟨(R u76 Z556 76),Z3619,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1270,Z4094,Z1270,Z1270⟩,(R Z1901 u69 69),(R Z2697 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3831,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u76 Z1418 76),(R u57 Z2072 57),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3303,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z972,Z3955,Z972,Z972⟩,Z1586,Z2359⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3491,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z4043,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1743,(R Z2486 u108 108)⟩,⟨⟨Z587,Z3670,Z587,Z587⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4112 u63 63),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1946 70),Z2758⟩,⟨⟨Z781,Z3866,Z781,Z781⟩,Z1481,(R u44 Z2132 44),Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z3973,Z1000,Z1000⟩,Z1619,Z2379⟩,⟨⟨Z427,Z3540,Z427,Z427⟩,⟨Z1172,Z4060,Z1172,Z1172⟩,(R Z1796 u115 115),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3737,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4130,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2783⟩,⟨⟨Z845,Z3901,Z845,Z845⟩,Z1502,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3372,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z3991,Z1057,Z1057⟩,(R u1 Z1644 1),Z2415⟩,⟨⟨Z474,Z3581,Z474,Z474⟩,⟨Z1207,Z4077,Z1207,Z1207⟩,Z1841,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3789,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1402,Z4149,Z1402,Z1402⟩,Z2033,Z2806⟩,⟨⟨Z875,Z3919,Z875,Z875⟩,Z1530,Z2281,Z3178⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3291,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z3941,Z925,Z925⟩,Z1567,Z2336⟩,⟨⟨(R u71 Z310 71),Z3445,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),(R Z4013 u63 63),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,Z2464⟩,⟨⟨(R u76 Z565 76),Z3635,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1277,Z4099,Z1277,Z1277⟩,(R u6 Z1915 6),Z2704⟩,⟨⟨(R u71 Z732 71),Z3837,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1423,(R u57 Z2080 57),Z2863⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3307,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z976 u52 52),Z3959,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1604,Z2363⟩,⟨⟨(R u1 Z376 1),Z3505,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1144 71),(R Z4047 u63 63),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u51 Z1749 51),(R u57 Z2496 57)⟩,⟨⟨Z599,Z3691,Z599,Z599⟩,⟨Z1324,Z4116,Z1324,Z1324⟩,(R u70 Z1951 70),Z2762⟩,⟨⟨(R u1 Z795 1),Z3875,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2908⟩⟩,⟨⟨⟨Z190,Z3325,Z190,Z190⟩,⟨Z1008,(R Z3977 u63 63),Z1008,Z1008⟩,Z1624,Z2383⟩,⟨⟨(R Z442 u12 12),Z3559,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1181,Z4064,Z1181,Z1181⟩,(R u44 Z1801 44),Z2580⟩,⟨⟨(R u6 Z651 6),Z3759,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1375,Z4135,Z1375,Z1375⟩,(R u71 Z1999 71),Z2790⟩,⟨⟨Z854,Z3907,Z854,Z854⟩,Z1510,(R u44 Z2225 44),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3378,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),Z3995,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1655 1),Z2420⟩,⟨⟨(R Z498 u12 12),Z3596,(R Z498 u12 12),(R Z498 u12 12)⟩,⟨Z1214,Z4081,Z1214,Z1214⟩,(R Z1849 u108 108),Z2685⟩,⟨⟨(R u7 Z691 7),Z3803,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1406,Z4158,Z1406,Z1406⟩,Z2042,(R u51 Z2813 51)⟩,⟨⟨Z882,Z3923,Z882,Z882⟩,Z1535,(R Z2297 u61 61),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3295,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z947 u115 115),Z3947,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1572,Z2343⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3467,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4034,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,Z2471⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3645,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨(R Z1292 u58 58),Z4103,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1923 6),(R Z2722 u61 61)⟩,⟨⟨Z755,Z3854,Z755,Z755⟩,Z1431,(R u44 Z2118 44),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z88,Z3311,Z88,Z88⟩,⟨Z984,Z3963,Z984,Z984⟩,(R Z1611 u64 64),Z2368⟩,⟨⟨(R u1 Z385 1),Z3512,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1153 71),Z4051,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u51 Z1760 51),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z619,Z3713,Z619,Z619⟩,⟨Z1343,Z4121,Z1343,Z1343⟩,(R u7 Z1967 7),Z2767⟩,⟨⟨(R u1 Z804 1),Z3879,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2170,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3333,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1025 u5 5),Z3983,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1633,Z2393⟩,⟨⟨(R u76 Z451 76),Z3568,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1191,Z4068,Z1191,Z1191⟩,Z1812,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3776,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,(R Z4139 u63 63),Z1380,Z1380⟩,(R u71 Z2004 71),Z2794⟩,⟨⟨Z863,Z3911,Z863,Z863⟩,Z1519,(R u44 Z2231 44),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3385,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1074 6),Z3999,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),Z2430⟩,⟨⟨(R u76 Z507 76),Z3608,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R u57 Z1226 57),Z4086,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1860,Z2689⟩,⟨⟨(R u7 Z701 7),Z3817,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1410,Z4162,Z1410,Z1410⟩,Z2049,Z2834⟩,⟨⟨Z892,Z3929,Z892,Z892⟩,Z1540,(R Z2302 u61 61),(R u125 Z3188 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3299,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z3951,Z952,Z952⟩,Z1581,Z2351⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3477,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),Z4038,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1733,(R Z2482 u108 108)⟩,⟨⟨Z580,Z3654,Z580,Z580⟩,⟨Z1307,Z4108,Z1307,Z1307⟩,(R u70 Z1935 70),Z2754⟩,⟨⟨(R u76 Z772 76),Z3861,(R u76 Z772 76),(R u76 Z772 76)⟩,(R Z1451 u61 61),Z2124,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3315,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z993,Z3969,Z993,Z993⟩,Z1615,Z2374⟩,⟨⟨(R u65 Z399 65),Z3521,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,Z4055,Z1163,Z1163⟩,Z1774,Z2548⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,⟨Z1354,Z4125,Z1354,Z1354⟩,(R u7 Z1976 7),Z2776⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R Z2196 u59 59),Z3052⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3341,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1037,Z3987,Z1037,Z1037⟩,Z1637,Z2411⟩,⟨⟨(R u76 Z460 76),Z3575,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1198,Z4073,Z1198,Z1198⟩,Z1828,(R u51 Z2610 51)⟩,⟨⟨(R u70 Z673 70),Z3783,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1388,Z4144,Z1388,Z1388⟩,Z2019,Z2801⟩,⟨⟨Z870,Z3915,Z870,Z870⟩,Z1525,(R u44 Z2240 44),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3412,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1086 70),Z4005,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,Z2435⟩,⟨⟨Z519,Z3614,Z519,Z519⟩,⟨(R u57 Z1234 57),Z4090,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),Z2693⟩,⟨⟨(R u71 Z714 71),Z3827,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1414,(R Z4166 u63 63),Z1414,Z1414⟩,Z2060,Z2841⟩,⟨⟨Z897,Z3933,Z897,Z897⟩,(R Z1558 u63 63),(R Z2324 u105 105),(R Z3210 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u125 Z3251 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u51 Z913 51),(R Z3938 u63 63),(R u51 Z913 51),(R u51 Z913 51)⟩,Z1564,Z2333⟩,⟨⟨(R u71 Z303 71),Z3424,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z4010,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1710,(R u44 Z2453 44)⟩,⟨⟨(R u76 Z558 76),Z3620,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1271,Z4095,Z1271,Z1271⟩,(R Z1902 u69 69),(R Z2698 u115 115)⟩,⟨⟨(R u71 Z726 71),Z3832,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1419,(R u57 Z2074 57),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3304,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z973 u52 52),Z3956,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1587,Z2360⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3495,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1132,Z4044,Z1132,Z1132⟩,Z1744,(R Z2487 u108 108)⟩,⟨⟨Z590,Z3675,Z590,Z590⟩,⟨(R (R Z1320 u89 89) u122 122),Z4113,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1947 70),Z2759⟩,⟨⟨(R u76 Z784 76),Z3868,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1482,(R Z2142 u58 58),Z2902⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨Z1001,Z3974,Z1001,Z1001⟩,Z1620,Z2380⟩,⟨⟨Z428,Z3545,Z428,Z428⟩,⟨Z1174,Z4061,Z1174,Z1174⟩,(R Z1798 u115 115),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z647 6),Z3739,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4131 u63 63),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2784⟩,⟨⟨Z847,Z3902,Z847,Z847⟩,Z1505,(R (R Z2221 u108 108) u123 123),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3373,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1060 6),Z3992,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),Z2416⟩,⟨⟨Z490,Z3589,Z490,Z490⟩,⟨Z1210,Z4078,Z1210,Z1210⟩,(R Z1846 u108 108),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z682,Z3791,Z682,Z682⟩,⟨Z1403,Z4150,Z1403,Z1403⟩,Z2034,(R u51 Z2807 51)⟩,⟨⟨Z876,Z3920,Z876,Z876⟩,Z1531,Z2283,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3292,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z3942,Z926,Z926⟩,Z1569,Z2337⟩,⟨⟨(R u71 Z311 71),Z3446,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,(R Z4014 u63 63),Z1105,Z1105⟩,Z1721,Z2465⟩,⟨⟨(R u76 Z567 76),Z3641,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1280,Z4100,Z1280,Z1280⟩,(R u6 Z1918 6),Z2706⟩,⟨⟨Z735,Z3839,Z735,Z735⟩,Z1428,(R u57 Z2081 57),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3308,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z977 u52 52),Z3960,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1608,Z2365⟩,⟨⟨(R u1 Z377 1),Z3508,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1146 71),Z4048,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u51 Z1752 51),(R u57 Z2497 57)⟩,⟨⟨(R Z601 u5 5),Z3696,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1327,Z4118,Z1327,Z1327⟩,Z1958,Z2764⟩,⟨⟨(R u1 Z798 1),Z3876,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2909⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3327,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,(R Z3978 u63 63),Z1013,Z1013⟩,Z1626,Z2384⟩,⟨⟨(R Z443 u12 12),Z3563,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1184,Z4065,Z1184,Z1184⟩,Z1803,Z2583⟩,⟨⟨(R u6 Z653 6),Z3762,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1376,Z4136,Z1376,Z1376⟩,(R u71 Z2000 71),Z2791⟩,⟨⟨Z856,Z3908,Z856,Z856⟩,Z1512,(R u44 Z2226 44),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3380,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z3996,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1659 1),Z2421⟩,⟨⟨(R u76 Z503 76),Z3602,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u57 Z1220 57),Z4082,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1850 u108 108),Z2686⟩,⟨⟨(R u7 Z694 7),Z3805,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u76 Z1407 76),Z4159,(R u76 Z1407 76),(R u76 Z1407 76)⟩,Z2043,(R u51 Z2818 51)⟩,⟨⟨Z884,Z3924,Z884,Z884⟩,Z1536,(R Z2299 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z949 u115 115),Z3948,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1573,Z2345⟩,⟨⟨Z315,Z3469,Z315,Z315⟩,⟨(R u7 Z1118 7),Z4035,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1727,Z2475⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3649,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨(R Z1293 u58 58),Z4104,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1924 6),(R Z2725 u61 61)⟩,⟨⟨(R Z760 u12 12),Z3858,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1433,(R u44 Z2119 44),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3312,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z3964,Z986,Z986⟩,(R Z1612 u64 64),Z2369⟩,⟨⟨(R u1 Z386 1),Z3515,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1155 71),Z4052,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u51 Z1763 51),(R u57 Z2505 57)⟩,⟨⟨(R Z627 u69 69),Z3716,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1344 u59 59),(R Z4122 u63 63),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1968 7),Z2768⟩,⟨⟨(R u1 Z806 1),Z3881,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,(R u44 Z2172 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3335,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z3984,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2395⟩,⟨⟨Z454,Z3570,Z454,Z454⟩,⟨Z1193,Z4069,Z1193,Z1193⟩,(R u44 Z1814 44),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3778,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1382,Z4140,Z1382,Z1382⟩,Z2005,Z2796⟩,⟨⟨Z866,Z3912,Z866,Z866⟩,Z1520,(R u44 Z2234 44),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3386,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1076 6),Z4000,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1687 u105 105) u113 113),Z2432⟩,⟨⟨(R u76 Z510 76),Z3610,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R u57 Z1229 57),Z4087,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1866,Z2690⟩,⟨⟨(R u7 Z703 7),Z3823,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u76 Z1411 76),Z4163,(R u76 Z1411 76),(R u76 Z1411 76)⟩,Z2051,Z2835⟩,⟨⟨Z894,Z3930,Z894,Z894⟩,Z1545,(R u125 Z2305 125),(R u125 Z3194 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3300,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z953,Z3952,Z953,Z953⟩,Z1582,Z2356⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3486,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),Z4039,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1736,(R Z2483 u108 108)⟩,⟨⟨Z581,Z3661,Z581,Z581⟩,⟨Z1312,Z4109,Z1312,Z1312⟩,(R u70 Z1938 70),Z2755⟩,⟨⟨Z775,Z3862,Z775,Z775⟩,(R Z1452 u61 61),Z2126,Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3316,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z3970,Z995,Z995⟩,Z1616,Z2376⟩,⟨⟨(R u65 Z405 65),Z3522,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1167,Z4056,Z1167,Z1167⟩,Z1777,Z2551⟩,⟨⟨(R u6 Z635 6),Z3725,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1356,Z4127,Z1356,Z1356⟩,(R u7 Z1977 7),Z2777⟩,⟨⟨(R u65 Z824 65),Z3898,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,Z2214,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3351,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z3988,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,Z2412⟩,⟨⟨(R u76 Z463 76),Z3577,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1200,Z4074,Z1200,Z1200⟩,Z1831,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3784,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1390,Z4145,Z1390,Z1390⟩,Z2023,Z2802⟩,⟨⟨Z871,Z3916,Z871,Z871⟩,Z1526,(R u44 (R Z2247 u12 12) 44),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3413,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1089 70),Z4006,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1699,(R u44 Z2436 44)⟩,⟨⟨Z526,Z3615,Z526,Z526⟩,⟨(R u57 Z1235 57),Z4091,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,(R Z2694 u115 115)⟩,⟨⟨(R u71 Z717 71),Z3828,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u76 Z1415 76),(R Z4167 u63 63),(R u76 Z1415 76),(R u76 Z1415 76)⟩,Z2061,Z2846⟩,⟨⟨Z898,Z3934,Z898,Z898⟩,(R Z1560 u63 63),Z2329,(R u125 Z3239 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
