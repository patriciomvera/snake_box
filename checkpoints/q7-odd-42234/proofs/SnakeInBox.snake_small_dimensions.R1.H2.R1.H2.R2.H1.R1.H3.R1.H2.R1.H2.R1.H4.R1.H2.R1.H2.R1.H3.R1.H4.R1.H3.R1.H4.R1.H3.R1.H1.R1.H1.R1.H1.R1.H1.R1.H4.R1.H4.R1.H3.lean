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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 17249050873) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 12483354682) (lf 100617059360931) (lf 100617059360931)) (lf 6644342851) (lf 121510733455565)) (node (node (lf 1302663) (lf 3408169) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 109963242962996) (lf 12685025453) (lf 12685025453)) (lf 114912455614601) (lf 827491)) (node (node (lf 10805747849) (lf 3162451) (lf 10805747849) (lf 10805747849)) (node (lf 11363446580124630417428) (lf 136354475212896) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448519) (lf 68727060930667)) (node (node (lf 14966579351) (lf 3506553) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 6376054807) (lf 13577312605488510795824))) (node (node (node (lf 873787397950718084) (lf 3326211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289447) (lf 16107233392) (lf 128104984289447) (lf 128104984289447)) (lf 55531042054213) (lf 9298154428528259072156)) (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 1603340847750348836)) (node (node (lf 10404368998033204142098) (lf 3490139) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107859607) (lf 101553310987325458780586000) (lf 110016824881924623630434348)) (node (node (lf 6644080675) (lf 3506559) (lf 6644080675) (lf 6644080675)) (lf 12685058205) (lf 8120885321) (lf 132506789224625))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 14228267092) (lf 58827831861283) (lf 58827831861283)) (lf 8412634141899923931268) (lf 123710025195679)) (node (node (lf 46731190509587) (lf 3522875) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215841098488869093392) (lf 117661166649416) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755211) (lf 1612349146315407398)) (node (node (lf 6241394717) (lf 3506533) (lf 6241394717) (lf 6241394717)) (lf 136901614297269) (lf 5839167571) (lf 139104127590605)) (node (node (lf 55528894308389) (lf 12483338298) (lf 55528894308389) (lf 55528894308389)) (lf 12819325087) (lf 12765570287955625000986) (lf 17181909176))) (node (node (node (lf 1679505) (lf 3162395) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 16912621692) (lf 1417261) (lf 1417261)) (lf 118211393151171) (lf 6510321697)) (node (node (lf 47832446984211) (lf 3342661) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 119861129461846) (lf 3959873587) (lf 3959873587)) (lf 15906480325) (lf 1925227)) (node (node (lf 2214846487) (lf 3408241) (lf 2214846487) (lf 2214846487)) (lf 16711622825) (lf 46734814781461) (lf 7449960527)) (node (node (lf 8412526037914533249156) (lf 16107217008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12685090977) (lf 51133398294557) (lf 1711436585126035516)))) (node (node (node (node (lf 286739) (lf 141303956250849) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 14228185172) (lf 819750800901554310) (lf 819750800901554310)) (lf 5570650179) (lf 139103053766813)) (node (node (lf 1695903) (lf 3162411) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 123157382692916) (lf 15906349229) (lf 15906349229)) (lf 1044949476249747652) (lf 876643)) (node (node (lf 101165808402580) (lf 3375445) (lf 101165808402580) (lf 101165808402580)) (node (lf 103366442524820) (lf 136354743648356) (lf 103366442524820) (lf 103366442524820)) (lf 14966972619) (lf 59930565189709)) (node (node (lf 53328528793629) (lf 3375485) (lf 53328528793629) (lf 53328528793629)) (lf 68723570860061) (lf 12617996332616565440534) (lf 132507192107217))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 16912539772) (lf 128105521160357) (lf 128105521160357)) (lf 97926681115943859833552900) (lf 53332690034719)) (node (node (lf 5570207763) (lf 3359031) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 138550679928886) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3211615) (lf 120407060603027) (lf 120407060603027)) (lf 101167352037526) (lf 132505178595533) (lf 132507057873101)) (node (node (lf 6644129827) (lf 1089543) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 8120967241) (lf 9445818464107209818288))) (node (node (node (lf 9740205138888510980100) (lf 3244303) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218878664867) (lf 14630920282) (lf 96218878664867) (lf 96218878664867)) (lf 1630279) (lf 122610245099679)) (node (node (lf 10537312403) (lf 3309885) (lf 10537312403) (lf 10537312403)) (node (lf 11879702697) (lf 128656283091016) (lf 11879702697) (lf 11879702697)) (lf 7315529805) (lf 136904835899593)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (lf 12416639145) (lf 6107619411) (lf 8855504637150434525356)) (node (node (lf 95119098552483) (lf 14228168788) (lf 95119098552483) (lf 95119098552483)) (lf 860289795624386718) (lf 14967087323) (lf 2072811))) (node (node (node (lf 1679533) (lf 3211553) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 109962437656616) (lf 7315234859) (lf 7315234859)) (lf 963883583311200390) (lf 141302345490641)) (node (node (lf 14429642899) (lf 3342663) (lf 14429642899) (lf 14429642899)) (node (lf 3959840787) (lf 131955757547606) (lf 3959840787) (lf 3959840787)) (lf 5436465227) (lf 59930565173291)) (node (node (lf 6375596059) (lf 3359091) (lf 6375596059) (lf 6375596059)) (lf 33539064487979) (lf 12544200348022960848916) (lf 909391)) (node (node (lf 30239321546787) (lf 16912523388) (lf 30239321546787) (lf 30239321546787)) (lf 17248526497) (lf 68725987057749) (lf 16980353213)))) (node (node (node (node (lf 1335429) (lf 1157563659344281824) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 14630838362) (lf 31339370061863) (lf 31339370061863)) (lf 13624713411) (lf 139103322218701)) (node (node (lf 139273) (lf 3522861) (lf 139273) (lf 139273)) (node (lf 3288719399) (lf 136351522422836) (lf 3288719399) (lf 3288719399)) (lf 1044949476249747592) (lf 7181459491)) (node (node (lf 1269787) (lf 3359063) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 138554169589866) (lf 1499191) (lf 1499191)) (lf 16040845519) (lf 68727060930661)) (node (node (lf 15100813471) (lf 3473789) (lf 15100813471) (lf 15100813471)) (lf 11658900734477227884572) (lf 14430027926) (lf 132507191877809))) (node (node (node (lf 1351813) (lf 3178761) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 12080783412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747289283) (lf 6376087639)) (node (node (lf 5570256915) (lf 3506487) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (lf 129207314800843) (lf 129757741613220)) (node (node (lf 981871590655615122) (lf 3375457) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 123709085556937) (lf 130307900350637)) (node (node (lf 11476983971) (lf 1187973) (lf 11476983971) (lf 11476983971)) (lf 4228341815) (lf 52233044189211) (lf 811059))) (node (node (node (lf 368657) (lf 3490067) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 15302008932) (lf 129204227498147) (lf 129204227498147)) (lf 5302198343) (lf 1008928926440472734)) (node (node (lf 117108525670547) (lf 3309887) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 117661971955796) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 136905372803241)) (node (node (lf 10805813397) (lf 3359083) (lf 10805813397) (lf 10805813397)) (lf 1515701) (lf 6107586579) (lf 7584211051)) (node (node (lf 125905692565667) (lf 14630821978) (lf 125905692565667) (lf 125905692565667)) (lf 17248542909) (lf 999920078253801626) (lf 1925307))) (node (node (node (lf 647185) (lf 3457315) (lf 647185) (lf 647185)) (node (lf 4094009381) (lf 123156577386536) (lf 4094009381) (lf 4094009381)) (lf 5436416071) (lf 123709890896033)) (node (node (lf 100615985488019) (lf 3195211) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661834789) (lf 125358956118106) (lf 33538661834789) (lf 33538661834789)) (lf 5302214727) (lf 58830516477995)) (node (node (lf 10805829787) (lf 3506547) (lf 10805829787) (lf 10805829787)) (lf 34638576050203) (lf 14765695124) (lf 131957436268750)) (node (node (lf 3691323431) (lf 1187975) (lf 3691323431) (lf 3691323431)) (lf 1153025970829459616) (lf 68725718556749) (lf 7449862207)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 10920724715757726105608) (lf 15301927012) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55530236715075) (lf 9298167940976811344076)) (node (node (lf 1187977) (lf 3260721) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 116560447045686) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 1603340847750594628)) (node (node (lf 32437673615379) (lf 3490135) (lf 32437673615379) (lf 32437673615379)) (lf 11437260579666835947542) (lf 62128917192783) (lf 68727060930605)) (node (node (lf 1843361) (lf 3383707) (lf 1843361) (lf 1843361)) (lf 16980091067) (lf 5839167561) (lf 141303419347121))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 12483436602) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840344261) (lf 6376054815)) (node (node (lf 10403111059) (lf 3359035) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (lf 1053962173398221003) (lf 196819964149830)) (node (node (lf 4093878299) (lf 3375461) (lf 4093878299) (lf 4093878299)) (lf 1405189058262908968) (lf 8265082710607389065360) (lf 132507057823949)) (node (node (lf 55528088969251) (lf 12080685108) (lf 55528088969251) (lf 55528088969251)) (lf 4228309023) (lf 52232909905995) (lf 25233924152))) (node (node (node (lf 630829) (lf 3227925) (lf 630829) (lf 630829)) (node (lf 837765199746654370) (lf 16107315312) (lf 837765199746654370) (lf 837765199746654370)) (lf 98530627489893313900199942) (lf 53332690051153)) (node (node (lf 14295670933) (lf 3178821) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 128657088397396) (lf 3691421747) (lf 3691421747)) (lf 14027432133) (lf 1117024664621449384)) (node (node (lf 14832345237) (lf 3309933) (lf 14832345237) (lf 14832345237)) (lf 16711622837) (lf 5704933445) (lf 7584210991)) (node (node (lf 125906229469349) (lf 15301910628) (lf 125906229469349) (lf 125906229469349)) (lf 12819243169) (lf 68725987057755) (lf 68726792364093))) (node (node (node (lf 9961593105864873607174) (lf 3309861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 136350717116456) (lf 11879686315) (lf 11879686315)) (lf 4899512329) (lf 1153045214564941984)) (node (node (lf 10805764245) (lf 3457359) (lf 10805764245) (lf 10805764245)) (node (lf 31339638464533) (lf 138553095848026) (lf 31339638464533) (lf 31339638464533)) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 10671579287) (lf 3408249) (lf 10671579287) (lf 10671579287)) (lf 11584825526706189451290) (lf 1761367) (lf 1974385)) (node (node (lf 88858040197222780681601030) (lf 12080701492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1597507) (lf 123709890978005) (lf 210014103650366))))) (node (node (node (node (node (lf 155655) (lf 141304224686305) (lf 155655) (lf 155655)) (node (lf 783718705347707014) (lf 13422362631) (lf 783718705347707014) (lf 783718705347707014)) (lf 5033746499) (lf 139103053766869)) (node (node (lf 1433735) (lf 3424553) (lf 1433735) (lf 1433735)) (node (lf 15906250925) (lf 116560312827956) (lf 15906250925) (lf 15906250925)) (lf 128106595147913) (lf 7181475939)) (node (node (lf 12416458901) (lf 3227987) (lf 12416458901) (lf 12416458901)) (node (lf 11363464594523139899412) (lf 138553498501216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 62129722712141)) (node (node (lf 14966841503) (lf 3539321) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 52232641470535) (lf 1657386792661942320))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 16643981319) (lf 128105521160359) (lf 128105521160359)) (lf 55531042086981) (lf 9298167940976408625308)) (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 128655075131446) (lf 11879702699) (lf 11879702699)) (lf 113813212455107) (lf 130307766132933)) (node (node (lf 87421711769747) (lf 3195229) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 101553901283135817486237712) (lf 110016824881924623227781164)) (node (node (lf 2886000675) (lf 3539327) (lf 2886000675) (lf 2886000675)) (lf 16980091061) (lf 6510256201) (lf 9445818464107210014928))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833058) (lf 14362001425) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670170696942895236) (lf 123710025162959)) (node (node (lf 46732801122323) (lf 3178813) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124826914795126800) (lf 119860189937736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7315497035) (lf 136905372803301)) (node (node (lf 4093878293) (lf 3539301) (lf 4093878293) (lf 4093878293)) (lf 12416639145) (lf 6107603027) (lf 139104127590573)) (node (node (lf 55528894341157) (lf 13422362629) (lf 55528894341157) (lf 55528894341157)) (lf 12819292335) (lf 12765570287955624935450) (lf 16712007864))) (node (node (node (lf 1679493) (lf 3195163) (lf 1679493) (lf 1679493)) (node (lf 3288703019) (lf 98967321215016) (lf 3288703019) (lf 3288703019)) (lf 927851487757353094) (lf 12986944728738600452128)) (node (node (lf 10256632915856606773254) (lf 3162439) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691405347) (lf 123159664394326) (lf 3691405347) (lf 3691405347)) (lf 15906611405) (lf 61030211084363)) (node (node (lf 4228128799) (lf 3441009) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 6241820741) (lf 7449960495)) (node (node (lf 8412526040113556504708) (lf 16643981317) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248526521) (lf 68725718605901) (lf 17249050845)))) (node (node (node (node (lf 548899) (lf 17249018097) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 14362001415) (lf 1384489) (lf 1384489)) (lf 6644392003) (lf 123709890928845)) (node (node (lf 1695919) (lf 3195179) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 936859236700815496) (lf 811075)) (node (node (lf 101165137297544) (lf 3391829) (lf 101165137297544) (lf 101165137297544)) (node (lf 101167217803412) (lf 138553766936676) (lf 101167217803412) (lf 101167217803412)) (lf 16040714443) (lf 59930565189677)) (node (node (lf 1297054836638056464) (lf 3391869) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 68723570810925) (lf 122609976533143) (lf 132507192107185))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 128104447385737) (lf 11274616849) (lf 128104447385737) (lf 128104447385737)) (lf 112713432342723) (lf 6510338135)) (node (node (lf 1812127763) (lf 3408183) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 109963645616186) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 129757943210180)) (node (node (lf 120409073885339) (lf 3277151) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552431766) (lf 123709085573321) (lf 132507057873069)) (node (node (lf 87650737709102135901454371) (lf 139269) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 1794139) (lf 9445818464106941382832))) (node (node (node (lf 13490266249) (lf 3260687) (lf 13490266249) (lf 13490266249)) (node (lf 102816082665643) (lf 15033171985) (lf 102816082665643) (lf 102816082665643)) (lf 43435608825923) (lf 1008928926708973774)) (node (node (lf 12147925139) (lf 3162431) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849705) (lf 131954818023496) (lf 132503030849705) (lf 132503030849705)) (lf 6241755205) (lf 136904835899561)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (lf 136901614297257) (lf 5839151171) (lf 9298240007368015970476)) (node (node (lf 99517145063587) (lf 14362001413) (lf 99517145063587) (lf 99517145063587)) (lf 12819341497) (lf 14832853195) (lf 2072795))) (node (node (node (lf 918828892453732484) (lf 3277089) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 116559507521576) (lf 3288703013) (lf 3288703013)) (lf 1646665) (lf 123710025113761)) (node (node (lf 12282224791) (lf 3424585) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 59930564976683)) (node (node (lf 4228112407) (lf 3391859) (lf 4228112407) (lf 4228112407)) (lf 33539064487963) (lf 121510330671253) (lf 909359)) (node (node (lf 2751782947) (lf 139271) (lf 2751782947) (lf 2751782947)) (lf 17248428193) (lf 53332555767837) (lf 141304224653533)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 15033171975) (lf 31339370061861) (lf 31339370061861)) (lf 13624729795) (lf 139103322218653)) (node (node (lf 270353) (lf 3178801) (lf 270353) (lf 270353)) (node (lf 4228259887) (lf 138550545711156) (lf 4228259887) (lf 4228259887)) (lf 1044949476249731208) (lf 1876069)) (node (node (lf 32437673631771) (lf 3408215) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638441930791) (lf 136355548954736) (lf 34638441930791) (lf 34638441930791)) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 1319069) (lf 3506557) (lf 1319069) (lf 1319069)) (lf 12685107381) (lf 122060220711062) (lf 141303419347177))) (node (node (node (lf 1613957) (lf 3211529) (lf 1613957) (lf 1613957)) (node (lf 8560081976655523119240) (lf 12214255633) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 6376087631)) (node (node (lf 82814444134824463330082835) (lf 3522871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 123157785346106) (lf 16040452263) (lf 16040452263)) (lf 129207314768067) (lf 1062977070777794724)) (node (node (lf 981886983952629915) (lf 3408225) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136309) (lf 132505178579145) (lf 139104127639757)) (node (node (lf 93469629776035) (lf 11274616837) (lf 93469629776035) (lf 93469629776035)) (lf 4228341807) (lf 51133398278219) (lf 679987))) (node (node (node (lf 630801) (lf 3522835) (lf 630801) (lf 630801)) (node (lf 129205167038635) (lf 15704342545) (lf 129205167038635) (lf 129205167038635)) (lf 5839069255) (lf 1004422578034032798)) (node (node (lf 117110136283283) (lf 3350935) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686381) (lf 119860995244116) (lf 16174686381) (lf 16174686381)) (lf 13758980293) (lf 132506789159081)) (node (node (lf 12684894365) (lf 3391851) (lf 12684894365) (lf 12684894365)) (lf 16711622837) (lf 102157552558725185994768402) (lf 7584211051)) (node (node (lf 125906229436579) (lf 15033171973) (lf 125906229436579) (lf 125906229436579)) (lf 12819308721) (lf 1810525) (lf 1794235))) (node (node (node (lf 253959) (lf 3178789) (lf 253959) (lf 253959)) (node (lf 7315234853) (lf 125355600674856) (lf 7315234853) (lf 7315234853)) (lf 44535120453641) (lf 141302345474209)) (node (node (lf 118209782145171) (lf 3244363) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661834773) (lf 128657491050586) (lf 33538661834773) (lf 33538661834773)) (lf 6375989323) (lf 13355938164705535475786)) (node (node (lf 10805829783) (lf 3539315) (lf 10805829783) (lf 10805829783)) (lf 32439015923739) (lf 14295793812) (lf 131957436268718)) (node (node (lf 3154436131) (lf 11274616839) (lf 3154436131) (lf 3154436131)) (lf 1153025970829394080) (lf 68725718556701) (lf 25636487262)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 15704342535) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 55530505150531) (lf 8265136760400524181660)) (node (node (lf 1319057) (lf 3309873) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 1603340847750594596)) (node (node (lf 50031738740763) (lf 3359067) (lf 50031738740763) (lf 50031738740763)) (lf 11437233557518980268054) (lf 62127843418185) (lf 68726792429645)) (node (node (lf 1335331) (lf 3408255) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 8120885333) (lf 132507057660081))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 13422362641) (lf 1400875) (lf 1400875)) (lf 125908377215173) (lf 105784551419033653416149022)) (node (node (lf 84672462880915) (lf 3391803) (lf 84672462880915) (lf 84672462880915)) (node (lf 26941189365801) (lf 136351925076026) (lf 26941189365801) (lf 26941189365801)) (lf 1679437) (lf 196819964149798)) (node (node (lf 6241361947) (lf 3391845) (lf 6241361947) (lf 6241361947)) (lf 12416639157) (lf 8855378520966094717072) (lf 132507057823917)) (node (node (lf 55528894275619) (lf 12214255621) (lf 55528894275619) (lf 55528894275619)) (lf 11732412989545260630046) (lf 52232909905947) (lf 141303956185273))) (node (node (node (lf 9887797121271134814212) (lf 3277077) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 16643981329) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 53332690051105)) (node (node (lf 117110136348821) (lf 3195205) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 131955623329876) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 1080992018976014504)) (node (node (lf 14832607389) (lf 3342701) (lf 14832607389) (lf 14832607389)) (lf 1515689) (lf 5704933397) (lf 7584211023)) (node (node (lf 125906229502117) (lf 15704342533) (lf 125906229502117) (lf 125906229502117)) (lf 17248542897) (lf 53332555816989) (lf 208915598770268))) (node (node (node (lf 1302673) (lf 3227943) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 138549740404776) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 9445746397716005126304)) (node (node (lf 10134659209) (lf 3178833) (lf 10134659209) (lf 10134659209)) (node (lf 33538661720085) (lf 125359358771296) (lf 33538661720085) (lf 33538661720085)) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 12819095707) (lf 3424633) (lf 12819095707) (lf 12819095707)) (lf 11584834533905444192282) (lf 6376054867) (lf 1657386792662171728)) (node (node (lf 96218610196643) (lf 12214255623) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 123709890977997) (lf 210014103650366))))) (node (node (node (node (node (lf 286727) (lf 17249050865) (lf 286727) (lf 286727)) (node (lf 819747502366670982) (lf 13422878792) (lf 819747502366670982) (lf 819747502366670982)) (lf 5570617411) (lf 121510733455517)) (node (node (lf 1695879) (lf 3457321) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 117659824472116) (lf 12684992677) (lf 12684992677)) (lf 128107132035269) (lf 6778806339)) (node (node (lf 828750302433935496) (lf 3277139) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103915996881045) (lf 128658162139236) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 62129722712109)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 52232641470487) (lf 1657386792527724592))) (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (node (lf 128104447402121) (lf 16644104312) (lf 128104447402121) (lf 128104447402121)) (lf 97926090784102505085681668) (lf 1826911)) (node (node (lf 1812111379) (lf 3473717) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 131953610063926) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 130307766132901)) (node (node (lf 102815008792731) (lf 3277149) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168998) (lf 114912858317001) (lf 132507057873125)) (node (node (lf 3422871587) (lf 57349) (lf 3422871587) (lf 3422871587)) (lf 16980091053) (lf 8120967253) (lf 9445818464107210014896))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616866) (lf 14362484822) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670172895966150788) (lf 123710025162911)) (node (node (lf 46732801187861) (lf 3195197) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914660876304) (lf 123158724870216) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 5436448837) (lf 132506789388489)) (node (node (lf 6241361941) (lf 3359079) (lf 6241361941) (lf 6241361941)) (lf 1515703) (lf 5704933443) (lf 9298240007368016167116)) (node (node (lf 88255274378863047984037892) (lf 13422862408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819292319) (lf 12765561280206010400794) (lf 140754200363192))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 100066832859176) (lf 3020251173) (lf 3020251173)) (lf 963880284776317062) (lf 123710025212113)) (node (node (lf 10256777031044682629126) (lf 3211591) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3691405331) (lf 125358687682646) (lf 3691405331) (lf 3691405331)) (lf 8707854109071898132676) (lf 61030211084331)) (node (node (lf 2080595991) (lf 3457393) (lf 2080595991) (lf 2080595991)) (lf 34638710399019) (lf 6241820693) (lf 7449960527)) (node (node (lf 8412526040113757855876) (lf 16644087928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685025441) (lf 68725718605853) (lf 16980484317)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249018081) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 14362402902) (lf 26940786663461) (lf 26940786663461)) (lf 97322144410151951708749891) (lf 139103322218709)) (node (node (lf 927837191354318982) (lf 3244331) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 128654940913716) (lf 1433647) (lf 1433647)) (lf 8560226109437932765320) (lf 811043)) (node (node (lf 101165808402568) (lf 3424597) (lf 101165808402568) (lf 101165808402568)) (node (lf 103366241058964) (lf 131957099724906) (lf 103366241058964) (lf 103366241058964)) (lf 14966972615) (lf 68726792478797)) (node (node (lf 1319071) (lf 3416479) (lf 1319071) (lf 1319071)) (lf 68723570810909) (lf 14899929286) (lf 141303419363561))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 128104984289417) (lf 11275477032) (lf 128104984289417) (lf 128104984289417)) (lf 117111478853827) (lf 6510338127)) (node (node (lf 5570224147) (lf 3424567) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 129757943210148)) (node (node (lf 120407194820755) (lf 3318163) (lf 120407194820755) (lf 120407194820755)) (lf 104465886920854) (lf 132505178595529) (lf 139104127639781)) (node (node (lf 11208532131) (lf 1187845) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 52233044189267) (lf 9445818463007429755056))) (node (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361732267) (lf 15033573472) (lf 129204361732267) (lf 129204361732267)) (lf 4899528771) (lf 1008928926708973726)) (node (node (lf 14295408787) (lf 3211583) (lf 14295408787) (lf 14295408787)) (node (lf 16174686383) (lf 136352864600136) (lf 16174686383) (lf 16174686383)) (lf 7315497029) (lf 128108474212521)) (node (node (lf 12684861595) (lf 3506535) (lf 12684861595) (lf 12684861595)) (lf 16711622839) (lf 5839151123) (lf 9298226494919463764140)) (node (node (lf 125905424130211) (lf 14362386518) (lf 125905424130211) (lf 125905424130211)) (lf 12819341489) (lf 14967070923) (lf 2072763))) (node (node (node (lf 253969) (lf 3359011) (lf 253969) (lf 253969)) (node (lf 4094042157) (lf 117659019165736) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 141302345490593)) (node (node (lf 14429708439) (lf 3457353) (lf 14429708439) (lf 14429708439)) (node (lf 33538930286643) (lf 138552827412566) (lf 33538930286643) (lf 33538930286643)) (lf 6376005711) (lf 61030076801099)) (node (node (lf 6375596055) (lf 3424627) (lf 6375596055) (lf 6375596055)) (lf 34638576115755) (lf 14765695172) (lf 132507192090831)) (node (node (lf 30239724216359) (lf 1187847) (lf 30239724216359) (lf 30239724216359)) (lf 855787295642878112) (lf 68725987057741) (lf 141304224522429)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145828) (lf 15033491552) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 111063963566275) (lf 139103053717709)) (node (node (lf 401425) (lf 3211569) (lf 401425) (lf 401425)) (node (lf 7449485359) (lf 102266795671606) (lf 7449485359) (lf 7449485359)) (lf 1663051) (lf 59930162520101)) (node (node (lf 32437539397651) (lf 3424599) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307680295) (lf 138554572243056) (lf 34638307680295) (lf 34638307680295)) (lf 1712209) (lf 62129722662957)) (node (node (lf 15100813469) (lf 3539325) (lf 15100813469) (lf 15100813469)) (lf 12685107373) (lf 122060220711062) (lf 132507057856721))) (node (node (node (lf 1105927) (lf 3227913) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 12215001142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 6376087583)) (node (node (lf 10134659219) (lf 3211577) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (lf 981897982156300482) (lf 7449894951)) (node (node (lf 1286173) (lf 3490145) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 132506252353741) (lf 139104127639725)) (node (node (lf 1351717) (lf 11275378728) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 51133398278171) (lf 203416228479026))) (node (node (node (lf 368669) (lf 3178773) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 15704662122) (lf 129204361715875) (lf 129204361715875)) (lf 5839052867) (lf 1843297)) (node (node (lf 12147990677) (lf 3547567) (lf 12147990677) (lf 12147990677)) (node (lf 16174686377) (lf 123159530176596) (lf 16174686377) (lf 16174686377)) (lf 14832738507) (lf 136904835670185)) (node (node (lf 14832378013) (lf 3441003) (lf 14832378013) (lf 14832378013)) (lf 12416622761) (lf 1744981) (lf 925807)) (node (node (lf 99517413531813) (lf 15033475168) (lf 99517413531813) (lf 99517413531813)) (lf 12819308705) (lf 53332555817045) (lf 138554170359994))) (node (node (node (lf 385055) (lf 3195173) (lf 385055) (lf 385055)) (node (lf 7315365933) (lf 128654135607336) (lf 7315365933) (lf 7315365933)) (lf 5436416069) (lf 1153045214564942032)) (node (node (lf 118209782210711) (lf 3293515) (lf 118209782210711) (lf 118209782210711)) (node (lf 29140480991253) (lf 131956025983066) (lf 29140480991253) (lf 29140480991253)) (lf 7449731147) (lf 13355938164705535475754)) (node (node (lf 12819112095) (lf 3252619) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 120960574849172) (lf 131957436039342)) (node (node (lf 3691307043) (lf 11275395112) (lf 3691307043) (lf 3691307043)) (lf 1153025970560958624) (lf 105180088500219139439820828) (lf 25636487230)))) (node (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218129416) (lf 15704580202) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55531042021443) (lf 9298167940976811344028)) (node (node (lf 1450129) (lf 3326257) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 1603336999258325028)) (node (node (lf 50031738707987) (lf 3391835) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835849238) (lf 62128917192781) (lf 68726792429613)) (node (node (lf 2617548835) (lf 3441023) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 6510272585) (lf 141303419314385))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 13422960712) (lf 58827831877675) (lf 58827831877675)) (lf 125908377247941) (lf 123710025195735)) (node (node (lf 1220629) (lf 3440955) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 138550948364346) (lf 62125695688745) (lf 62125695688745)) (lf 5436448843) (lf 196819158614054)) (node (node (lf 2214830101) (lf 3424613) (lf 2214830101) (lf 2214830101)) (lf 101717107974313) (lf 8855446076609906966672) (lf 139104396091597)) (node (node (lf 29140078370853) (lf 12214902838) (lf 29140078370853) (lf 29140078370853)) (lf 12819325111) (lf 50033349713947) (lf 17181909224))) (node (node (node (lf 1286289) (lf 3211543) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 16644186232) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118210990497987) (lf 6510338129)) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 136353669906516) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 1117020815994978472)) (node (node (lf 8117414157133615939732) (lf 3285391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622825) (lf 51132995625029) (lf 7584210991)) (node (node (lf 6641602578041397330052) (lf 15704563818) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248542881) (lf 51133398294605) (lf 208915598770236))) (node (node (node (lf 1433745) (lf 3309863) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 100067638165556) (lf 12684992683) (lf 12684992683)) (lf 128106595147973) (lf 1153045214564843680)) (node (node (lf 12416376981) (lf 3211601) (lf 12416376981) (lf 12416376981)) (node (lf 11363464596172608782372) (lf 128657893703776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 100949364644900102929465414) (lf 1941613)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 5839151175) (lf 1657386792662171696)) (node (node (lf 100616656707747) (lf 12214919222) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 139103322218715) (lf 141304224751857))))) (node (node (node (node (node (lf 548871) (lf 17249050849) (lf 548871) (lf 548871)) (node (lf 819750800968704134) (lf 14227767303) (lf 819750800968704134) (lf 819750800968704134)) (lf 6644359235) (lf 139103053766861)) (node (node (lf 1433759) (lf 3522857) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 119858847760436) (lf 15906218149) (lf 15906218149)) (lf 128106595131529) (lf 6778806307)) (node (node (lf 87970997764232) (lf 3342675) (lf 87970997764232) (lf 87970997764232)) (node (lf 103366442524836) (lf 131956697071716) (lf 103366442524836) (lf 103366442524836)) (lf 13893198023) (lf 68726792478821)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 47834326425623) (lf 141303419363565))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 128104984289445) (lf 16912449543) (lf 128104984289445) (lf 128104984289445)) (lf 97926681079912863791333380) (lf 6510338139)) (node (node (lf 3422724115) (lf 3522869) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 3342685) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168982) (lf 123709085573325) (lf 139104396091627)) (node (node (lf 6644097059) (lf 1105925) (lf 6644097059) (lf 6644097059)) (lf 16980091037) (lf 8120868937) (lf 8892402629997261095088))) (node (node (node (lf 9740061023700435124228) (lf 3211535) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994736881380318609451) (lf 14630469649) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8412670172896167501956) (lf 122610245099727)) (node (node (lf 10182981046450943836164) (lf 3277117) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879702701) (lf 125357748158536) (lf 11879702701) (lf 11879702701)) (lf 6241787981) (lf 132506789388457)) (node (node (lf 6241624093) (lf 3408231) (lf 6241624093) (lf 6241624093)) (lf 16711622839) (lf 5704933395) (lf 9298240007368016167084)) (node (node (lf 88255274414894044026257412) (lf 14227767301) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015911309487) (lf 12765570287405265141786) (lf 140754200363192))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (node (lf 4094009387) (lf 102265856147496) (lf 4094009387) (lf 4094009387)) (lf 963883583378350214) (lf 141302345490653)) (node (node (lf 12282159251) (lf 3227975) (lf 12282159251) (lf 12282159251)) (node (lf 3959840803) (lf 128657222615126) (lf 3959840803) (lf 3959840803)) (lf 1695823) (lf 59930565173323)) (node (node (lf 4228112411) (lf 3482023) (lf 4228112411) (lf 4228112411)) (lf 34638710399003) (lf 5704818709) (lf 7449960495)) (node (node (lf 1368103) (lf 16912449541) (lf 1368103) (lf 1368103)) (lf 17248526513) (lf 53332555767885) (lf 16980484285)))) (node (node (node (node (lf 1204357) (lf 17248952545) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 14630469639) (lf 31338833174565) (lf 31338833174565)) (lf 13356277955) (lf 123709890928797)) (node (node (lf 1187857) (lf 3309867) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 131953475846196) (lf 3288719403) (lf 3288719403)) (lf 1044945627757707400) (lf 7181459523)) (node (node (lf 101165808386184) (lf 3490133) (lf 101165808386184) (lf 101165808386184)) (node (lf 846777897163456660) (lf 136355146301546) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714439) (lf 68726792478765)) (node (node (lf 15100813471) (lf 3441021) (lf 15100813471) (lf 15100813471)) (lf 11658617006051033448476) (lf 14899929238) (lf 132507192074449))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 12080021521) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 6510338079)) (node (node (lf 3422773267) (lf 3473719) (lf 3422773267) (lf 3422773267)) (node (lf 16040452267) (lf 117660227125306) (lf 16040452267) (lf 16040452267)) (lf 129206509461699) (lf 127558718357668)) (node (node (lf 837756402579759250) (lf 3342687) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 132506252353743) (lf 130307900350669)) (node (node (lf 11476967587) (lf 1089553) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 52233044189259) (lf 811091))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 15301640209) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 1008928926708908190)) (node (node (lf 99516339626131) (lf 3277119) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686313) (lf 138551887888456) (lf 11879686313) (lf 11879686313)) (lf 7315628109) (lf 136905372803273)) (node (node (lf 14832345243) (lf 3539303) (lf 14832345243) (lf 14832345243)) (lf 12416622761) (lf 6107586627) (lf 1957999)) (node (node (lf 99517413499043) (lf 14630469637) (lf 99517413499043) (lf 99517413499043)) (lf 12819341473) (lf 14967070875) (lf 1925339))) (node (node (node (lf 385041) (lf 3391779) (lf 385041) (lf 385041)) (node (lf 7315267629) (lf 119858042454056) (lf 7315267629) (lf 7315267629)) (lf 4899528773) (lf 141302345474257)) (node (node (lf 14429905047) (lf 3162443) (lf 14429905047) (lf 14429905047)) (node (lf 31339638579237) (lf 123159932829786) (lf 31339638579237) (lf 31339638579237)) (lf 7449747535) (lf 61030076801067)) (node (node (lf 6375858207) (lf 3473779) (lf 6375858207) (lf 6375858207)) (lf 34638576115739) (lf 120960574849172) (lf 132507192090799)) (node (node (lf 3154452519) (lf 1105937) (lf 3154452519) (lf 3154452519)) (lf 1153025970829459632) (lf 68725987057693) (lf 1153060608667254972)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 10920688686960707141640) (lf 15301640199) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1613893) (lf 139103053717661)) (node (node (lf 663569) (lf 3244337) (lf 663569) (lf 663569)) (node (lf 3154468903) (lf 109963377180726) (lf 3154468903) (lf 3154468903)) (lf 58829040083011) (lf 59930162274341)) (node (node (lf 50031738724379) (lf 3473751) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947558) (lf 138555109113976) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62127843434569) (lf 68727060930637)) (node (node (lf 15100813469) (lf 3359103) (lf 15100813469) (lf 15100813469)) (lf 12685107357) (lf 6510272597) (lf 141303419347153))) (node (node (node (lf 73735) (lf 3260681) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 12482723857) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747322053) (lf 6376054863)) (node (node (lf 10403094675) (lf 3277113) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 128655343566906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053955576194228418) (lf 7449665575)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (lf 66524279119913) (lf 132506252353737) (lf 139104396091621)) (node (node (lf 29139809902627) (lf 12080021509) (lf 29139809902627) (lf 29139809902627)) (lf 4228309039) (lf 51133398212635) (lf 2039929))) (node (node (node (lf 630813) (lf 3195157) (lf 630813) (lf 630813)) (node (lf 129205167022243) (lf 16107044881) (lf 129205167022243) (lf 129205167022243)) (lf 5839118407) (lf 6510338141)) (node (node (lf 14295474325) (lf 3424579) (lf 14295474325) (lf 14295474325)) (node (lf 8855234388183685070992) (lf 125358553464916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480331) (lf 1117024664621449416)) (node (node (lf 12684861589) (lf 3457387) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 6241820755) (lf 7584211023)) (node (node (lf 125905692598437) (lf 15301640197) (lf 125905692598437) (lf 125905692598437)) (lf 17248542905) (lf 53332555817037) (lf 2072701))) (node (node (node (lf 647215) (lf 3227941) (lf 647215) (lf 647215)) (node (lf 90673421238059478307651620) (lf 131952670539816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 44535120437257) (lf 1013431976714698912)) (node (node (lf 7896026205551422750854) (lf 3342667) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538930286629) (lf 136354072559706) (lf 33538930286629) (lf 33538930286629)) (lf 6375989319) (lf 13355938164705535279146)) (node (node (lf 14966595743) (lf 3375481) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 120960574849172) (lf 131407344681134)) (node (node (lf 3691372583) (lf 12080021511) (lf 3691372583) (lf 3691372583)) (lf 1153024871049330848) (lf 105181121517887267174711324) (lf 25636356158)))) (node (node (node (node (lf 1597603) (lf 3293443) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 16107044871) (lf 128104447402149) (lf 128104447402149)) (lf 55530505183301) (lf 9298167940976811278492)) (node (node (lf 1712273) (lf 3375413) (lf 1712273) (lf 1712273)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 13134568224772871192612)) (node (node (lf 10404224882845128286226) (lf 3440987) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579116744491030) (lf 62128917192777) (lf 110016382146554406048989228)) (node (node (lf 2885984291) (lf 3473791) (lf 2885984291) (lf 2885984291)) (lf 12685058221) (lf 8120967255) (lf 141303419314353))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 14227767313) (lf 58827831894059) (lf 58827831894059)) (lf 7822338331541218279556) (lf 123710025195727)) (node (node (lf 29139004465171) (lf 3506491) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695672361) (lf 116561655005256) (lf 62125695672361) (lf 62125695672361)) (lf 5167996997) (lf 196819963920422)) (node (node (lf 4093911069) (lf 3457381) (lf 4093911069) (lf 4093911069)) (lf 12416639157) (lf 8855446076609772716176) (lf 139104396091565)) (node (node (lf 55528357437477) (lf 12482723845) (lf 55528357437477) (lf 55528357437477)) (lf 12819325103) (lf 12765570287955625001034) (lf 140754200363192))) (node (node (node (lf 1417361) (lf 3227927) (lf 1417361) (lf 1417361)) (node (lf 1053944579064422562) (lf 16912449553) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393167559) (lf 6510321745)) (node (node (lf 1237015) (lf 3293509) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 138552693194836) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 1117024664621220008)) (node (node (lf 1302559) (lf 3375473) (lf 1302559) (lf 1302559)) (lf 2039993) (lf 51132995624981) (lf 909419)) (node (node (lf 8412490009117514285188) (lf 16107044869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12685090993) (lf 68725718605909) (lf 208915598639164))) (node (node (node (lf 1695889) (lf 3375401) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 102266661453876) (lf 11879686309) (lf 11879686309)) (lf 128107132035271) (lf 1153045214430625952)) (node (node (lf 10805764233) (lf 3342673) (lf 10805764233) (lf 10805764233)) (node (lf 11363464596172608782356) (lf 131956428636256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448523) (lf 62129722712165)) (node (node (lf 12819095703) (lf 3473785) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 6376054855) (lf 13577312605488510795824)) (node (node (lf 100617059377319) (lf 12482723847) (lf 100617059377319) (lf 100617059377319)) (lf 5570601027) (lf 123709890977949) (lf 141304224751841))))))
set_option maxRecDepth 524288 in
private def p2460513 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33dc518809b013201744d8882b01ce0d3406e810e9057037c5208a450a82027c04d809900f627c403089b1146a03dc16c801d016a043c1978361145a3304458882b123216242cc8449147a12443648445091533de04d809919ee33ec52e8359021d33ee2cd8a4499f311a42454cf7948a01ec4f880b501ee308c6794cf58b3228f2679c59b14b933c63a786b899df1d4c3f94ce98d061bfc6744ced86ae1efa675cb630d3533a63a98ce50fe5339e341869a996f027c04e807f00fa32da672c997105e338e49c869a99c31d7c35c4cdf8ea6336a66ec827127a1a6a66dc62b0fe533665978cc2841b08343be4cd78fc22cbe597893c99ab147c3bd4cd38a3e1e12668c75f0d75333e20f8698999b12742e34ccb8bd21f6a664c8030fdd331e0f886bc96832d0418c4cc58d061c24211869899871c1c3ee4cc183e20c6a65fc2e10f6932f63418cbb8dfe1a6240bc987102d2d3e5a7807899731be437a84c3093d32de3bb87a8907320e402d4cb58c4a1fea598cb3112f520562108698902720544094cb38e0e1f6a658c421195f1a64598893c995b08f412085c10b7e045c08e849d09322d12477c98511dd32ae20884d308890c860d68321061532a63ef8989194f20bc4cb8b3a987b14d461e4bbb874e2eea652c4dd09b21aaa651c343064932860cb86130cf1327e271806b0c261d32093c1270ba1327626f843e9937137c2224c998f9618263138af682e705cc0bf83f28c0f182430349518fc22624417895112d21bcc2dc87b4992f0d6c64ac1990219324e1d18308910b190c33a4829843222144148c9192fe1ee2647c199177d323616a83ee991707ec11a4c89835a0c1a643c1fd065123b64b388ec990b190c641c45f0b2531ee63d88a0990310ec2bb4c7f876230b263ec9db0e0e275a63dc82518f325e43dc4c7792721d5441789970ff531d619787c098e731bc3ed4c71865e1f0a637cbab13112ef63aa8bbc98db0d7c3e04c6b92fa2452488c999122131a61ac87c298cf2dec49c4c6580f20eec425895d119d318e0f386be98c3076436386ac918b261c4624c5f8d12317622986b8984313b46104c5b869e2fa262cc34f177d315e1c98306909f24bc411c0791046213a62ac38506ed314e62289d698a318943fb4c4f881e118a443c73900d520b64168886989b1da43f9488392fa220a625cbab1271312661d87de988f24e434e4c45805600a45cf4c4388761aaa620c73d0e7e05440354c3f8e7a1eb261ec7390f59304e39e8c1298772cbc4514c39965e243261bc755186b1a0435c4c338d021af2618c6810eaa1aea617c3bd064d30b631587f6985730544404c298fe62eac4984c2785620232612c6c30f79308e1a087c0984313bc3f948c391860e4260fc3530f812ee65dc87b8983b26344504c1b8c4a30665ff87f2982f18f42c74c15931a24ea609c73f00d530461ae87c2981f1ee43aa8bae981b2e3c3fa4c0b97fe1fda604c6cf0f79301e3af86c0980b10dc2b64c03904e25ea430c98510c130063fa8bff932e20bc5fec9770f712fee413897b0f712ed636a8bb497f31fdc27d87f497ef01e4090884710c7261c4314bf58e222de25f9c43517e3128c20a4bef975a1fda5f6c75b0fe52fae41789970fed2fa616a83f497cf265c417895f0ef92f960ec8be38d9a1ab25f0c97f16b61aea5efc43d00d52f761a0832697b720a44424bd98f6a227c4cc896897af10c42b64bd58e8601aa5e9c35d0f7d2f460d7825a979f218c4c3885c979b26344c54bcb901a1ef25e4cbab113d2f1e4128946978b189c3fb4bc386760c9a5e0c6490b292efe16a83f6977b20bc4cb87f4914f20b44534bbb874a01aa5dcc979131a2284180490f9056243a5dbc8010f81242e4c6890a976b0d5c3e14bb38d020c0434e8bb1927e22925d7c7f5175b25dc5d5c999132d2ea65bd8976974f1e0c5d2c97b12fa258a5d1c5d90fbd2e8622886b8973f1a0434e487b92ea21ea5cec375117320bc45c4b9b85b62e66014802706012e5e1a387c0972b11242c84b938d8a2e4621d8492971f25f44ce4b8d86a6202c3df4b8b8c8a19f2473c97511cd2e2634487b4970f10ec3584b8588921ae25b0cb6111412e0e1d183f697030d041944b7f85b60e1417e4b7d85b20cc40f883010d7a227c5bdc99912892de6340869a96ef1c5c38c805a96eb0e7c0354b738a861ed25b8c28f04852dbe477898511b12db635786ad09c21cec0354b6b8d061bfc37a4b698d061c1c3794b67933225425b2c6830df12d8e49d8b61931a25e25afc3170d762d764578b5b92ce252a5acc1b50d612d5e05e830096ab1a6449fc829127d2d4e0f8831696a3163458c48199032030c40b800c83bb1ac435586cb03b9181e303806a969f211c5a6c05b1697206441d4b498ea21aea5a3c8150186204e409800c968b003402d8813130a20e25a1c317168325dc59fc99911511cd603c85210e6a211259ec8ef0e6b261447d47338e6a1ccc0354b3b87621fd259cc7b916012cde0fa81f7166b003403c8817130e211a599c84700f12cc63ed8b2f904e263a596c34902192cae07785909653034c2b94b2783960c2a592c0d90ae52c8e58c856d08762c865908ae30b522b02590c59f0b422b1258fca970b422a6a58ecae50b3e2bea58ccb1916362b442cf8ad4963716942cd8ae296332b7457585971601) (ReplayFast.packedGroup 6 0x1f8c6cc83b11b3d3686344875f1a2936666cc8a349b3f1f4c51c4d99904a29643f1805d00c2203c3118d470f7225ec4be899d0fea1d7c6cc48b391aa22ca6cec99d0fe9366e34087111029209641588251b2f03bc2c748259b2e364453087e31056174c2c68a35104a25e44c6898b1ace36663e78a54904b1d54224809d013226c44f887b9065e351c19a8333148228b451885a701d228f422e8021039608bc11c81e70d9a1afc52889470e2220926cbc82b0b1d36463f185fd0c06293448ac5a514811f8e415809f0136017403089150c3618843f1867c99e71ae465bc4490b1924566c889150c1a29346798a51149220ac2e986270f9a1f243f28a3914aa32dc52c87530dfe1a0c4f6808f135a33bc4ce899b12fa26344a4891d12a630dc37a8449195a16342a48a449b2b1a043aa8d938f6a1fcc5c7cb8f12d936463f189149b1f30dc5c187f69aef209c61b491599e62944524882b013e026c02e80610ba6298430f867d101e296438887db131e25f44a4891514ba363c6bb491594c220ac04f809b00ba018430f867d19e629442e9880f14b21c443ed898f12fa252448a8d77948a16342248c36922b33cc528805d00c2187c415809f013619f46bb880f14b229842e98a490e221f6c4c7897d122a0cbc04c85490b4228f4086810f01be15ac24584491b0f18c42c44d779056027c04d805d00c2187c33e8a4914c233cc52885d31b0e29146c78d7714b9363e5308a511012296438886311a95361e415809f01360174030861f0cfa29846798a510ba6361c52e880914b2163438884491b1b1f6c4c7897d129230da6c3c82b00ba018430f8cf314a229842e9809f013619f46bbcb3119fb203c52c4cf399e60174030861f0c42298467e882b013e026c33e85d31b0e29746c68a3119fe1ee44bc898d1316357c51c880f1aee29626c6c82b0b1a36342078b249b1b27c403f84631b1710ec5924cff9a8e33fc51a4d8987a20c1a6c3c09f01363616406867c9aff0ebc1924d779ace35da5decbbd131135ee3aa87f499fb20ac04f809b00ba0184679861f0cfa33f44068a5c9a0b35dc51c4cfd99e6018402e8621149229143188cfd1a0935de3e88a5499fb2e4467e86c90d9a1fcc52e8a2d133a25f44bd87b91ac20cdc5184d758d922e4267ecb910d8a33f2679c7e319e5342e2d48a4c99e733cc52e8d77149220ac04f809b00ba018433e861b1a1e342c52c4d698ea635446774d0f813e02746b44d0b813e026c33e8a4d0eaa027c04c86270fe626744be89490b5228f421d848b0892342c35c4cf3949220ac04f809b1aea29643e48a551af61a243a88d7f149a20043e086270fe626744be894919e6343a6c1c99f0f0636064b389649aff1ffc33e4d7b9056017403087bd0fd61ffc526861b0d5610ec4f8807f189e16346bd8a449afb16745224cf38d9633cc35d4d7b8876167451e4d7780fe35dc03e87749aef20ac04f809b00ba018439b8d7514ba35dc526861b0b5228f46bcc6c5188535de401867c9aeb1cdc04f809d0ffa1b0c3d64d7388a630d26b8c6ff19cd35be36287ac9093212403c4d6d92ce252c35c4d6b8e9e1ea26b4c7370f5124d649b89349acf1c043ed4d65813602641ac8d449ac71bf43564d618136026406c8351021d357e1c287de9723027c04c8b909a631b443de482f928a20bc4c487da9a4f0d141fa4d058b4228f2412c82513161f6a415cd05105601fc03d86510bf2194a682cd311ac234143e08a5c9a0b34c46828a351a4e298441586250ba6351c6af4d619a62349c53086250ba60cbc1af8d5f14b92cc63dc87111661357e04e809b17fa20bc4cb87f7075e0fcc1bf8d5d9a761f7a6adc7f31ab32e0c35f4d5796f626226aac7b10d7534c603f807b1a61354e3aa87f31aa31dec6a7c9971a9b26644af4d4b9a6a1f6a6a4c3af06fe0fb26a3c09b01320cbc1998a311a8b03640874d4398de1f7a6a0c7db1a7f31bc3f94d3d96621ee269dcbfb131d34e63dc8d379a3625da69acd1b131134c63338d309a670ef451c4d318b92193a697c82d043934b65e689329a57026c04c8d2981de0d340864d27905601fc03d86030c1a193a692c7510d121ae2691c0bd082e15ca690c1c116f1347e2d48a3c9a3b105c245482b9056018402e85c90c35209e4a48827133a1fca68dc82f132e34663aa87f29a2f1bf434c4d1583e21aea415c667105631b452e4d1385b234460f887b50d762f1e5e3896a9a1f0d3451a4d0d862e34264ce8cf992fa22b25c1c99d12d325f44a4482b905618f45248a410a8633e45c18a311a0a28d416c8d0912ee20bc4b487b51a171a243e48a549a1320ac5c18a311a0a28d419987b89a0f1ed44b4882f113e24e418085670d39341604d80991a0703bc680c345021933fe04d8099065e33ea67ec75514b12e0e3338cf91706189404e809b17fa20bc4cb87f7075e0e8c1f94b83813a026c1978b8299f703bc0864cf99056018402e86230c7a188265fccbf062e25ac4c688aa99eb20bc4b487b499e707c4516482b9482291467980991056026c086882b148a290404f809b013201fc4f8805d13620d6408380dd003a33e4234849119e933e65208a45013e026403f89f100c226c467d84450b3233e451e4cfb8d9233d267bc1c1173d22c6224848a90572914520882b0b2e2932415ca41148a33cc52086250cce)) (q (ReplayFast.packedGroup 6 0x382600d80b906fa1f4412d4dfb816a37ea471c8a90af2238c56d880b1c11238e56b87c5153222a4235820b0eaa384c56e88e3100e2b7c38887c51532012c0cc8e19110e1ee2709c755147e271c400880d15be2b543888cdb133a266c4cf8e1312fa26344b388dd127a25244c5896512ea2de461887dd0efa225c0fb82710581377645486d50da62b6c6ee82211c2315e47034ddd8daa22a447186d515ba1b4c56d87c5153228fc4e3804b0332221c6ee87b891c715e458c48a98f8a2a6452089c91152238c3668e2b0f862a0c56e82d9066638d43dc897912fe26344b3898b1142259471b83ef07e20ae416a82cf15b61d543c185151c2138e60fa868d0d753846366804b032638442494e37948227241bf8399072e0e5417e8adf00d606d421c87dd0dfa1aca71ac6cd1c562a0c3e28a9905b21f0c56e83330f7225e44c688a11c6138ce29886769c63012c085810d017a0fac18081b5047138be3138e2d8ebe1fca707c6ff1be31f4456c493b8c4a1fca471cad7115211ac4e4804b12761f3456f8e0111c62b7249dc04b021a063408581510f8a2a6450483eb07d237fc56e8df10da608dc11c81e7035a08240da82ab12760ccc54180cb06fa1f4c098493b8d021ee46de897908922634247893b082e1a726f8cdff1c1e1f344084ddd8eaa1a04235820b12f225fc70c898d12ce1c4c38a893b12ca252c6188c3703ce07dc224822f036a1a7420b83fb084a122c46e851512ea1e0c44b82c091531f1454c8ad1141229044e480df1bba1b347158a8305b21f0c56e83330f7225dc4cc88a90636079c36680ed009603a411b823505920734046802108be37c25abc0df1c562a0c366804b0f862b7419987b905b225e44bb898d13322284454831b03ce08dc11a83eb036a2d5c0874e2b83b2315a714c7551c4f1c443be87dd05720dfc1f74ddd9bba2b5c6ff8add08d6272402587cd15be238e4718adb05aa1b4c1f78239046e0e4c1ca81ad03c5238e3aa87c51532271c50387111c32238c3dc8ad506660664541839307e1389661b8e23889238863f98e1b8c4a16326eecad70f8a1a045688a091392012c0748e1b15b60b543698239046e06d40f381ad0042082422e82ab0566123c248841719561e5c34e86fb12722b644cc875f128a1aea471c75511c638643fa87f30f720c4c32e8ddc9c372b5c70d8e1f8f9a2b7a70ec45d0b1937f60c9810e9bb7282452089c91bb637f270dcad1141229044e487111bf93866340897912fe26344b3893b12ca252c34d877d0d7606d415c8e1783ce08ba70ac3331505238e3aa8681133a267c709897d12ce236449e894912ca261434c8c370ef6238c1fd84eb08b137f63aa868101da012c0748e150fe618942c6844908be117461b808d004207ec6fe4e158eaa1a044ce899f12fa259c49e894912ca1a6461b877b082e11247014e138eaa1a044ce899f12fa259c49e894912ca1a6461b877b098a0fec2124e11887201aa707c04b1929383658c8e0b8096325a704c80f1631381e340875515ba2b4458c85a1100e2afc56f804b0e2237f461b84490afe1fcc4ce899f12fa259c49e89650d321dec702c4171c0714542454dfd928e25144c689991276257c34d877d036a0ae411747c5868630bc6fe87c515b937ce36887be9bc31b2c3df4ddd98621dec6a6cd4d12891f161a1832503fa07fc0f380ef15a2377455f859d15aa20340cc87c504420fd26eec34301de2b445048a4113921b546f987c515ae202c3408de115b626743aa8ddc9c031b543e24dff8daa1f0a6fec343064a07f40ff8c2f141229044e487b701de2b4458c85a1157e039c0258dbb03320084087808d08b614ac248822107da37ee1c9839701b937e6321858c895f12bc20a4df78a922b4a6fac80f0a6e1eaa6f9c34301ce012c6dd8021011a116c6f8c42f091d37be3be8ded8fba37ae5e689609bd310e43554887865e0ccc541839307d91d1e39d88868e8b1d1403487469bcf0ccc1de8a989bcb26144714de38d361a8434284249bc3202c4068adb15aa377e3aa8cda9bbb25f44a486ba9bb71c4437f8adf1bb31f2456c4dd785c20ec41bb4dd580ce01943a44dd382fe060c2c74dd1877218e43fb4dcf9aa22cea6e6cd6d0fe9372e5b082fc9b93185c30a806a9b8f1844309806a9b8b0f8c1e883249b87120c2c84dc18a3e1d446dfc7010ef536f63dc8ba90d7936ee1e280eb064d36e601986ae9b6f25ac3da4db583e22d7e3448b5e9b6707343564c278086309a6d8c02f006615ca6d7caab0b462aca5b9c2db05b22a525aac42116aa2dca5d8c1c1176234826d6ca2501192f1e22987b5178e1ae2422c98510892d565aa896e97632ec417e4dab882212da633c6b918ce1a626d4c02f006615d26d3c2db05f936965ae83169b3f1bf43ed490d92fa24326c8c97d1279209641287cb0fc535b66b6899e904b364451a8a610fc6174c4128a310f9e1f4c52a8a39070a1d7c65448259b3e20946b28a5c9b47202c60f4d9f9056209452e809f013601740308d850c45364652288251a5629726c6c7111b1923ae4be88ea904b29146c888251056365a6ccca4d0bf22902412ca61104a29642e98d991b3e1ee404f809d013625e44bd898d12fa262c4ce87db0fbe1bf41bf87a90e9e1fd41d783f29b3f366451a882b013e026c02e80611a8e19f43114d99946a) (ReplayFast.packedGroup 6 0x10960158424885300ac2144049812e1482012c0250091011e01280468a47025c2914d318d921f0a655c27b1c3132761a98c5699370d3c7154c4f808a313a606c03319392e3e0198c9a88d301142344465808a1192233c04508cd118e0228462888700cc221404d807e013229fc09f0a7d14e604f85388a7b027c29e453b813e14ea06ec02f01b90b5e04e82d696e3098c5b842078086081a07bc04101ed10fe019843e83cb00c40f2420580860812104c0430411080e0218202888b00cc222444180661102223c033088d078e01881e283bf00c40ef41e1806207825c4c02f1c692dde2698daa932f00cc655498b97122e3c3fd497b8ea636724b5c525091525264058df2927b167455f48a3833219fa3e2c98d12d62e22258c8a3096224f456a8d3115ba0d6c4c58a0914821f141df83c1011a14bc16a83af129225ec600498b8f8a379c5418393033231624bdca4113921d3c3af87a9110e2b624a4c397032e0fda49ec35b11461f145048a41077e0f04046893d129125960c983f692932b7432a8e06927b228c2588df291bf144428187aa915b1e9428287ac91471f1456d875509620ebc4518add115a2b5446f832f1801237e56d8e1f0f8a1d541de8a99075e1fd44cb899d12fa25ec3dc8de716ee2a0c56b839303321c441fb82b90ef922b61ad8adb11462b7470f87c50eaa0ef454c83af041628fc4e387f5132e26744cd897d131a24f44a4897b13161ee446f8b7715ad228e258835d1146380455f48a389620d746f08ad71c1e1a043e28755075e1fd44ce899f12fa259c49e894912ca1a6461b846d88da1dea258c7c507ae0ef454c8a0914820efc1e0808d075e392c56e8c0d15ae38ac5bb8a831c22203c3638ad51ca6203c56a82d90a5a12c44ce897d114622b418c80df1c6138466078ada981b1f147258add141229041df83c1011a30344078ad51c0f394c369852d1632117c6edc04b092112c63fa8c2d0fee1d3c3af8ad10c4a189c56c845f15a612c42894c0d8d02392c56e87c507ae0ef454c83af15b61d546068abf0b522b544038adf0e221fd44cb899d1c9e1dea606c7c515b61d541eb83db075e376c60689491c2230c26edc7c50eaa392c56e83bd15320ebc6ed8a83066630026edce4b0f8a0f5c1ee8c57043e08ac7038ddb0219392e3e283d7077a2a641d7820b147e271c4058801101a2b6c56f8ad50eaa1fd44ce899b133e25f44c68967127a25244c589651c96237e3aa8c310d021c445bc8c3703ee1dec34c87dd04e2147c46f495792ce255a713c6250ced3896025810e96ef0cbc1998e2492a725f4451494b8c622b4a423c98d12a520ee738876500f2211c4c3883b1cda1c3c386805a928b1d7c56c48a98a922b42450c5350cf5221e394872b00d51f161ad88871ce62b543e28adb05aa21060cc83f48f8b251456e87c5153222a455f8a3f138e281c73b8a8306661ee44bc897f12f626344b3897d131622844b2899d0eaa210415c87830efa145c70f833305b21fd41db83b900f2211c4c3883b1cca2dda420c7550f8a2a644a28add1cee2a0c19987b912fe259c4a5896512f22634450898b05b2221c1058a3f138e0fbc1bf839915be389c3ee8e39108139de7398ad5110e0e4c73ac19907e1211642280789ce7251456e88a91ca716a455f4887928a2b744438adb11522afc4078e529ce317bc737c38d0fbd39b63ee87db071a0e2c2f6805a9cd70a8414f83169cd30ee4733c62f0fed221e1ad88869ccb0e343ef8e63828a0bfa443c94515ba22a455f8e63110e1c046f848878ef225143eb88110eaa2b743e28a99110e0ae43be899792c6257c4be8999129225ec4cb87b90fea0ccc1898a831c5630c456b4e6395be201c72948418e321f7c17e82ff038a051443c884116ed398602d8841925a210272fc5a115a1221e3e88ad90e022a6472e837f07d21f744438d3a9cbb06641f64e5b82b219da72cc6fd0d61395e38087dc9cab2afc729c5a915a939462ec8ad29c531e9426e87aa9c4b38ac541494586ba39444a287c69aa3147c6a88cda928b0d7472887cd15be389456888a9157e1b2c3688ad715b6114c61b8947128a26344cc898b12be38a2728ce2515a222a455f880d0b3a2b52727c97d127a252434c846d186d38967128e4786ba1f026f6cded0ef53896723835d11522afc4058801101a2b6c56f8ad50a3e3892726ccef18de359a712ce251c972b5c724c6cb0f853896388877b12c6257c4be89991292265c7124e4786ba29044e4874f1c8e1d5456d86d105aa1e941f787ab072e0e5426e806a9c8f202c722c75515b522a61ad88a89c87065c1f94e418d022b5a46fc3fb11bd205e40b800c91bf1df43bd82c1098a226c212892d11bd38fe35f8e3d81be383622485929bf717646b34b4b8582016c5a5889491bb25d446e48e385260a4418b48db930e236a454c8e3115215e4700804b13922c646fd8e0c9c77066458c4e17836a385a6fdc199021e37ec1f84e378daa2c6271ac0b70296037270cc1af03c5384e025810c96af17643ed48e396ae238c45485791c1a1b343e14b5791c622a42bc8e0d15ae1f1454c88a908d6082c4058e1315b5238e3e28a9916ae238a708c1e71c13012c11b4ddd98de1f72471c8e305920b3c1f38a09115215e43e28e0901ee05e416a8adb15ae37743e187c51412384410481b106f9))) (q (q (ReplayFast.packedGroup 6 0x399475d8ead133a300c75e8ebf9d562c0275ec59f0d123a92756cead120230747508ebd0f921a245794ebd866e2e6c3fb83b3076a1fcc3d7859f1426292c3e48afd0d1e1a4437687650b8e212408e881a9d773aec758ceb114e13aee16d8ead12061524577859f15ed3ab64bc899b1d563a8675687f29d0f39947438b0b15162b9457882db0a923a844ce88710f923ae63448b049d6f0af43c14ea18fe61f2474ac75f16093a1e74a8e871d423ad65818b171d5f167c5764ea19cca3a845758a6d1396290c5058a85066e3aac0e082db12f225dc60a8c1d17561f2417e87f70fe62b9c1c18381076a0ecc34187651d4f1a6c599870916993a864f48e6505b63a847538eaf139e283c5238a6f15ee070419b8eab12f225dc3e48c15183a2eac579869b05fa1fdc3f987650e121c2c1c18eb3876a0ecc5a74eaf9d5e3ac62cf8a789d5f0b6c2a4890313361fcc67a89771d563ab63af8ea49d570cdc3dc4ea79d4e3a82754c7c914e93a9e341859f1d4b1f245874ea185b629c45778b010a920cdc3dc87c912f22bf434189029d0f15547328e8715da29b44e58a0b15c22a140e082db0f922b9c3418e2d133a254c67c88710aa2153c5cb8ea115353a1e2aa8e87139e283c5378a8715f2070416d87c915e61a0c716899d12a633e4438854b0a9a2e5c54e8ea187620cc418b8da7060207a41c180c7103a216a743c5491d422a4c16d8b971d0e2aa2750c5491d4a1a045cb8a7d1d420b847414ea58a920b6c5cb8ea1133a3a8e34088709d431fdc3f9875f1d353a7e08e8b449d3b216441e4e9b87621f245514e999492006400a801712353a2e7458ad69d2f0b6c4814e9598da2c62749cadf1606165c5764e9191aa2d9c65686f49d1f2acc5568597155d39ee73d811e9d1b2a0c544859715093a2e57d859715c93a2642f88489d0f1a04742ca211d07240c4cd4e81831620844354e7f8d02344273ec681120539e63428e789cf7218c5994e798d0e2cd273bc99d180639ce3dc8e6d9cda0cd419b8a7c9cdb298c1998a649ccb3994577863115c53996313862b15c1326664c8b009c9f0b8418b4e4b9602176457b4e358a0614342484e318a3a14645a74e2b81b60e841844e1f95461c1c5504e1994e216a45344e118e8e01ac21e86b09c1f2a9c5108aba9c0f011402085909c0314342344cd18d1233426dcca21154a33bc5514db78ea21bca655c6810e0e1a62514c6830d3128165028b0d0e0e2c1a512c0311b7128861d887f68c9b00c4017830a8c971934044864a943b02140408650943310dc2454a15885a122a508c75115f9283604c804c941315cc2b884df0c3e05540878487009928163808711160927d64f28a5d00d526164c289f50fb528064fe861f0ad927f62b981590ad927e6079832693eb1f741c28a890bb22a1a4f8c96d0b3e25d24c6c01b131927be6af87db0e222a2a4f4ca89150a167c54849cd870a1c444d389c598761f724dac067025d161e2c3831a93630d3453e49a783822dfa4ccc34d15412636069898786160c2414281de930b1f6c55985d9156125f60df8b78804327840104975939a25d24b9c9c912e525c64de897092df27a44b7496d93aa25b24b3c9e512cd25764ee895c926f271449b492d937224b2491c9d9124524864da8920923b270448e491b93a2246a48cc9b11231241e4d78906807f00b401f4035935200d2469c02311a502360188caa809b00b4026402581220092023c091008d009601b8024808f00dc02340198032023200bc0170119005600a808c804328840104975941a00824b9ca09004125c64fe802092df28a4010496d942a00824b3ca250041257650e8020926f2814010492d93f20082491ca19004124864fa8020923b2804010491b9422008248cc9f10041241e4f780208107020c010408181020082022c0450041010e0218020807f00fc0104035806a0082469c9a700410216042802080830104010405b91a6016a006c8d300192276469889c80f324b403c481f925a207a47ac92d11e920fe4ae883e90432574410481d92ba207244cc95d113120de4ae883690a325d4428481b92ea206a43bc97510ed217e4ba885e90b325d442c483592ea20d2482c987124523c64c388f09117261c4454875930e21d242bc98710ad21b64c2886c919726144654889930a2222438c97d10e110364be840c920726346db484d931a2132480c98d123922ee4c688ba9097266442548d59332246a13bc8d504ed02ce46a80b2918323544604843926e210a47cc9371241235e49b891889fb259c27e41ab92ce06aa3dac9730f6922464b887b490e325b43da486f92de1ed22a9c9050aa521b6480855290a7241c2a948519206154a27ec8f909f9103646b840c84ef224413b41ab90e206aa426c86f0355212e43681aa8167214c059484390a202ca03cc84d00f120fe425807880b7210c02d483d907a016a410c83f00b50036410800c903f207c006481d903a003240dc81b001937ce3418b5498cf1a046334b3780762cda591c7b7164536f63408dbc9bcf1d4462f4c078d12301a6f0c3611c0136ae3658bd29b3b0d847094ca1868a36ea290c8071941039601c80e48587025416142c5812a0b120c5c0930315031e01380c68583025416041c78052071a0e2c0290389038e01c80e283f300ec0fc4459807a1162213c02b084d) (ReplayFast.packedGroup 6 0x3a9e34187671d4d3d160c586629e87070463d8da69e8307043504f3f933a254c787c2ff1db702f42b8486d85761f2c56f8a7b1e7e21b4312862b15da1ef42c787c101be3d047878b0b0d862c543aa8b3b1db53c3e3e08f3f05b607041a38aa907620c6478788aa9e830b6c4ce8cf9068e3b0c554486d90da29ea79fc3311d513cf63aa8b148bef016c49385f69e770a6c5fb4ecd9e620dda1ffc6030ae10aee1ff82bb15062a2463685a515210aee1ff82bb160631b45808a7115de0cdc52589d314263b3431986351def1f2477b4f398d1a2cd279ac6350c663ba434888171e6a2cca766cad515de150c16d8ecc9e6f0cdc5ff4f3587661d9c3fa4f338ea62cea798c8c113453cae3618f1f8eaa2bfa743c2b90f050aee1ff8e871e3e0aec79586270bd7169456945e78bd6179c5a64f2f866e3b7e16d8ede9e5716947954f2d860215863d785610d393cae78f833715be1ee44bb8bab0fe61f244a242bb8576383e6368b1685770aec70786271e5331b457b4f278eaa2cea200c401084d383e3fb83af06c631b47718e0e8577266c480899d05b631b456e89e31446296c57b85430baa189c43885c10b7e045c08e811b1d4a102c4cd8901134632b4348849909361b9c40b881310722ccc1c081bd057609da792c5450a8e204a791c5a315853c862a18d929e3f29ac6368f1d8b4a29e25c8c0ef02110ffe7438b9107fe2c0c5388afb1512070416d8f1d16020cdc3dc89790f922bf43418cf29e3b1f0478e87c915f93c7619782db14e207043418cf31156266c1a38a9f14420ec418c8f078c4a037c2c74ccd8ebe1fd21ffcb911d0e0ffc5458a93150e33343e48a8c999b189c53186831e0e2a4466687b91cda03bc2c884490ebe209c6704ccd8d0628bc4fb89b712f225dc5d587f714421fcc1d783b5076629f43b28849199a0b9c0dc8241109a079c78dc345064933364808f190f660ba41b78ccd10353c6677489031e17154440d4f078c4e1f04716832f133a33e4782c34714fa3a6e1d88d0f83e2393a1ffcb9107fe343c74d8f0b1e0e070419b82db0f7225e460e82fd12ee2eac3fb83671e0a3c4c57c4f1789ea2d3a78ac1c10d023484626869d166613345a64f13983a0c0405e89010ae233cc2e987af0b813c160e08337183a0c0405e89010ae233cc2e987af0b823c12788c1c11e1f1a046794f0d8e42016c4ad4e9b9d363c2e5858f098f922c1274dce9b1e0f189c57c8f058f922bca74dced31d362c5c754cb9715513a6e752868103820b6c3e0832f19e6266c3fb83471d35343e1ff8ea914f50ffe5c88e8707fe29cc53786271a1e29e478287c09ad31bfc28f8d689e0b0cbc34182db0ebe1fcc4ce8cf912d21ae4224859101be3b0c1a68a649a1f1a0c6874f039cda299476ec7b9175a2882687c6270ebe343a1ffcb9107fe3a1a436cedd0f810ffe16d886d07fe18943138af115ee1a0c0e0858d0f8211241978cf3128e33824ccc51f0ea61dea1ffc3ff133638b21ffc86d133207043418c150d361c2434e82db12061554769875f0fe626744b48cd10d7200ec0f583ff1e032bdc5cb8a9c87ff0ffc015855110262364237842493332c243e08ed3133121b616d85550af20cdc77f862715e2273c523868303821ee44bc8c15183a240c34d869d05fa0c0405487090e160ffc1c1886d10713bfe19b8ea09dfb07046794efb8b522b1a77cc7b912f233ce60a8c1d0d3a348c1804b9198da2e446798a131606274c5258a7115de2c0454487c9066e18cc31a8ef79de22bf2679cb910c4a31b4743862714de2a1c57c8af7066e1f24579875f0d121ee44bf8b5b19e53bd62d48ac29de31ee44bc81ab12fd3ba63478ee78a9e240a0d5cb5b05b61a2448185510a9e3ad435d87631092206c12081b703553ad60f781eb16692e466368b91160629c45808a890f920cdc57e8ea18ebe30625c8cc6d1d0e2e445498a7b162e0cdc3dc897717561fcc3aa875f162a2c443928d790b522b3a5c8cb9115221f24546875f0d12343e3f9899d12d2300c35c87b908922cac7364b919d42343c4ce896918063bd46d88ee908762e442b68dc90e861aaa687c7f31d6a1d3c39b8d0f0f461e941698a251dcd3a86750899d180625a47788ef594f23b4c7528aa70ebe1a2435c8ef388922caa778cee90f721b14736833714ee1f24077875514ea16445c2c68917093a863f98eb50ebe1b1475085a91d793bbe0da86ac9ddb1cdc3d14eeb994a14e2773cdc9194a3b9a774c7b9066e3862773cbbb0fdd3b962b687ef087a2eea771c3451dc303bc1934edf870206f417e4edd9da63b6e1a68aa89db315442a7811b16693b5e1a38a969dab2c3428f8ac89d7723bc41c4eb58fe61d7c75a4ead8a92364a49ec93d15aa1664562493d8b2e24f2743ce871d5a3aec5818aed0b3a3b2c5674ed394420ec419881f11d9d3aee75d8a89150a16747658a809d9f34247274ebb9cca0b6c75d8aef15c61524766c7c91b262bf275dce651d9a29b475d899d12d21f247678ae69da30ec45a94ecf99a207c45cb8a9a9d9b16747668ecb15853b3616d85491b263af4765c6c91d930d7c3e34ec786622d4a762c121018e21644324ec387620c626c9c6890ebe364a760c99b0fe53af63e48ac89d6b1d543e48b0c9d5b3ad44f48e651d5a2bac536833717fe3aee3f987c91d631d7c5734ead9d62)) (q (ReplayFast.packedGroup 6 0x3f743fb899d1336254c67c8bcd11760c646af837702ca17b47d24fdd940e28fc4e385ab05b618ac7ec8ad11fb72f347b84fd98c5a18bc16d83851abe1f742f68b9d169a398459989591fb21fd44ce899b12a622ec7d283769fb30b6c1c2876705361d741ba871f117a254c4d34b9d85b62e7274ece9d018d3f5e51f89c70b562b7419b87b91fab0b6c1c2897912ee2f3460e88bb1756357c73883770fee17b43178fa49f4f0ec47d38a651f963f4e5cb8a789fa318943158d9714d93f2e1d88a65075e3f161a28fbd8b3e3b845364fa79f1e0aec7de832f0f820aec7c78fbd066e0cbc1d983b1076a0ebc16d838515ba278c4f28a5d1446296c5538fc11f8a263c4c88989132636444a98d8111722eac49a87f31f9e174c30086051f923e9c0358aeb00ae16745668c4d1046238447f8fb103820c0c09e86630a461c446f14fb195ba2c247d8843b017a0c0c0da8f4b1f8d3e9e2e9833707622a9c56e83b3076a3f2c7d34fcf954e3b84575859d159a3e6458481c11f9b3b6c1814fa79f82296c5118a5d13ca278c300860500d609847d34fcb8976016419b8add07622a9c7e087f312a6296c5118a5d13ca0ecc1da83af0b560b6c302806b1f922bac2ce8acd189a20fc7d6886b0606062c0e0866309923f2a7d6c83f1f5a216c00480c69f970cdc1978b091f6202f418182131f96198c3c2818716260b4c1fa4fcb94b6288c52e89e513c614547188b130e8e1b1416987ac9f9317246cb4fc78ebe2c3a7e2cadd07622a9c7e08a5b1446278c1d983b5075e0b6c1c28d5f1ce21f742e985ed1dc22bac2ce8acd1f322c240e08cc30e3a2d3441088391666216c4448c4d133a266c4a988bb0606031c00480a51f153f0e0de83029f8318943158fbf9b2e2baa7decc6d0d693eee1c289531b4e06dc16d82ff1dbe2e641d983b51abe39c43ee85ed1f4a208441c885b1112211406380a910e23ee41bc88c11346313224bc3b3076a0b6c1c2862d0fe22124599881b169a3d4424b870d0d1e1bca7dcc6e904893ede54c8d9715a13ed63dc8a5a8d6b0e1416d86b5131e254c17f80bd134e300c1d887b91f613ece21d86b29f632b745538b090ae610ec5068acd0b3a0d145758faf81de042a7d6c83f1666216c7a880c70152029443886ef06f11ad616d83851abe174c7d486b512a6300c17f80bd0f723eae2b88adc9f530e1452d8a3f1e86293c2d48f9914751ad635a8fab1f52167c4f14fab8b3e288a7d4c99d0c5615e46af85ed0ba60e143ee8e7107660ed458c859f0b3a2b347cc8b090e3a3e9a7ccc43b0ad92c8e6d38edf036e2d1235acd5f0ba60e1435a8aeb1e862c8c57246b587620ebc7cc86b51dc627ea7cccee313752f6621a856c8d6b267445e8d5f0bda0e143ee8e7107660ed42d582db1f32195c3f9883b0d6a0de41348b4d1cc22ccc44789590eb6091438f81a917b2269a35ac7f307660ed416d83851f4a229444f8bdb19ea3e9c0de826f0d6a08527d3cb4d189a2cca7d2c2db1dbe0bfc41080a510ce04827ccc99d117a357c2f683850fba39c41d983b505b6195c3f9883b1f320de41348e611042223c12285538012002c2a94f9987660ed4058812110ce313441f4f8f85763e3c7cc8c6d1f393e8e16d898f1312254c43888b906ee0dd40d486ef048a01540de81211f43030c1814f9385b60e147cf8bf9133a266c4a98bcd11763d2476f8d5f06ee17c47c9886110713e7e16d8385107e21144338f9f1abe1f742f885f310722e7676f8269173a227a7cfc2db131e26244a988b91f260dda7ceca7105b60e145808337167225e44bb8bcd11762eac3ee83750fea1b947cdc7cf15f93e6616d83850bd2357c4c488b917560ddc1ba87f50fee0a6c6368f1c9f2f1bbc1224f95818a0c0a78ec62d0c5e189478e8f618bd2357c4c789530aaa16ac1c28b190b4a288c52d8b3310c63e4c1988f609f270b6c7a482ff018604827c7c2bb18da3e3a7c8cb5b10dd3e3e7c78f1d14e13e3e1d983b50b563dac50989d314962c0419b87b91f1b0cdc16d838512f225dc5e68c1d1176357c3ee8f2f1b4e3d2417f84cf036e030c2af8839107a206c67a886111121a3c0908f8b848a0de27b5c3b1075e1694553886d868a3daa15dc2bb10da3e263e58a929f0f1a0c5464f85951a1d4c5474f838eaa2a3a7c0cb9714f93dfe2d28a889efb23c45994f7b8d0e1a1440b486d857621b43e58b029ef31d7c57e4f6d9d1205b418c4e0f94222bfa436c86d1eda383a7bbc5450a8e205a767c6c3162a1d540f88ecf0fe93dd60d882589ee7227c60e8bab185a1fdc57686250b1e3dc40778aa89c1f16947074f719156266c18c8f070fed3dbe44082149edb1f2c15d4ce399ea338a7b5c5551dc22c627b4c091012a08727b3c75516253d9618c8aa6852b0a5414f82149ec70a6c5a74e89863239ac74480e49ec3365c5534d2b946a34ac5224f5f8d062b9a7aec77d0ef60af471847bf8d861efa7adc5450d1e21c27acc54110e13d2616d8383018a0bfa436c2bb10da1f2c7a44f5582ee0fca7a6c019002a010a7a4cf4d0c5618947a48f549eaf0bfc09b83769eab2bb453d8b17066e1ee44bb8bab1676365c5544f538dea130c37c4f4d962e29ec19b87b912ee2eac7a64f5190c6222c12283791e9f02940904f4d9e921fca7a5c7310d613d263af87cf16213d1e389851d0ef5) (ReplayFast.packedGroup 6 0x1fdc15d8d19207541261008324a077167c81d4ff39fe6411e64c8b16a08b070458550438a3e1dec3c1826f058141063aa8af4a07b20145524ff38c56189481e8a7b15da0cdc6cb8ff3155140f6313903d207f1f2c537503d866e1ee431282db12ee2cfc3e58e651b2e3b4454e503b8762201481c4e6385b6398a753c1c11d4d40e65528d9715d140d681a87f2a06f0ec46cb8a9e9e770b6c17f837706ea030c0b48f3aa05b3c1481684c7169940d64028f1ea067346456d50319a3229da731c3831cc540be3aa8a1ea05b1fc4782877b099e2d32815c88b048940a6209850708c5409e2d28a98a04b09141bd501d8f7225dc59f8d0e9f0306dc1804f678eaa29da780c97f16b61afa436c3af10d931fe58b88051ecd0aee7808a630576407463f8a89150e189c7c0501d952240744ce8c0320471ee44f4832f1cda40846cb80ef0b220f0c1e2850d1f1d40765448a870c4e408a15dcf0114c6407415d8c7f933a33e463f4fc5870e1f7413483749d6f1d7475b4f05876a0ecc5994c7f8f820cbc78242bb9e020aec80e8a8918fe195c7c0ca211f013ce638e897c9d870b847614c7f95122e5c53e83b114422cec63f86251e722a145e68c751f894076780901d133a300c54887b913d20cbc73690211b2e0f0c1e286471f1d40767808a9115124074811ca210fee29f41d7834520433b844f4501d94c618943158a851b2e29f47368ff385c23fb61d88b4383e22d0c3dc4e79931e262446a85c10b7e04741b784f51cf221c279cc7df0fb60e1c1c48f389fd318946cb4fc59b2e29f41708f709f1f28c400a8019002e24b279cca890c5a18bc51789f7136e1dac5998b4d0e1a1f3c5464f299c9e29f2780cf8f05763ca41978f0114e229bc80983af076229947f68a71065e3ef2780cf291f1e0aec19883371e723c047e24fd3979a357a780d0131e013ce6794833706623ce47e2cff3153d3ce6794832f0f823ca41978331066e0aec7c78fe907660ed41d782db15ee392c4f18a2314b62a9c6af898f131223545d587f31dc22bac2a488710b7e170427a840b023a3ce2728c5e91ca112f61d983b505b62b7457b8e4b1446296c2a186271abe263c4c4899310e223545d589350b7e17043f984f50dda102c08b8823107e23dc43584a1031612f43314f299f1e0aec7948a7114de404c1d783b114ca3f4c7e28a709e533e3c15d8f29203a31b480fcaef160234ec1c282db1abe1ee44bc897711762eac1bb85b10fed40761d88a9f172e40665808c7b160234ec1c28da7036e0b6c17f8edf16023d0c57783b3076a292c4e98a1306c626146af84cf0bca2d347308b33111e25643198c79201e2c8c774871f0eb63062807c8bb1f4d3ca67c782bb201e404c4e78a471faa1ee4794500f98da0ec480782db070a1f5c80a85d91abe263c4a98c0305fe269c05e87b920322c2280dc43b0ae540665539017868a15c42b984df0876187c5068155021d405657b83b1153a0ebc2cf8ee315c1403e16d8385201e404c4e78a0f148e2b4c2f48d5f131222e45d583750fea1fdc5fc829b0c5e3e7a809c5d90c4e357c808cc6f0fed18262f48d5f13122eac2d286090fed403e6369004a01b128447b805b13d60032805c34d1a6140168028ad315ba40262ec90079a76357a802c3b3076a0b6c1c285e91abe16944c7898915ee278c5118a5b12a623545d586270a86369c17f87f30b7e21c40db80c309ea102c59a500382ca02ac0905001870a0b6c17f80bd1fff357c2e985709ffb07c435f4ff78526086a7fac1671f493e9e05280a906f2240c14c8fb89f1f3e3c2d582bb1f4e29c47fa8ff717ef292c4e98a1305b60e145ce898f1312254c45c8bab05fe0ddc3fa87f717f204dc052876b02d22fda5cec2db070a357c3ee84cf173a249409d814506ee3fee17f895311793fe609d83769feb3fd47fbc33718da2c027fac3b1153e249c7f9cb97160124962fa88211249249e69d83851496274c16d8d5f0fba249c7f2c1451fbf31ec17f4927899e17d4493805b18f63b7a7d3cf8f0b560aec7d38fdf1fca0cbc7f68ff1865e28b4736859f14da365c77086490c8e0f0c00c80151fdf005c4904fed8f8229e27f2c9b314560b6c1c28f571fca1fdc4ce899b12a62f3445d8da705fe357c1bb837504ca067c05285ed107a39844108877111e219c0e28121198601d41224fe59eae27cc51582db070a18bc3168fe1131e26244a988b917560bfc1bb83750fea029479d4f6385b625e44bb8c1d11762eac6d383750fea09cc7b14fdf85b60e147ef8fe5065e0cc419b8fe90fee26744cd895311760ddc1ba8bcd05b60e146af8e710fba174c2f682690f822a9c4f18a5b107a21646d68aeb0b3a2b347cc8b0903820c0c05280c69b5b29746cb8ee10c92191c1e18dac9fd7005c4b34fe98f823f067e08aa69fcb3f7c2d582db070a3d5c7f28f3f85b60e146af85d31fc23cfc3fb4fd98c5e0e143ee8b9d1abe17b47ab82db1fb22084001803913f6219c18c812111563f9e45d83769eaf0b6c1c28f569f5316ac16d83851f523f964c7898912a622e45d582ff06ee1fdc052862f1d893f8e42c80c69f530b6c1c28d5f0fba174c2f68b9d1f523f843fb899d1336254c45d8b9905fe0ddc41080a510b6031a7f0c6571abd3f7e6368fd69eaf39c44c7898912a622e47ab4fdd947e271c2d582db070a)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c16d8ea31da62aa46988b0b1b1e1a0422489030a822cac5764ea392d20ebc1d88aa91d9e3a8c5764ecf9a6203bc585832b03ce30c2751c54110e21a0478e4dad8a3e1d543bd4c7f90162c5463f8dad1e4e2aa263fc80b185b346458a4b3991ca11622f3cb33107e179c4358f448ddb147c3c145f78bee31fc57c8627097a155415d880b162a0d7c376899d1342254c67c893516722834567851f0b3a2bb482987c315520ec41988ecf208a279c52f82db1dbe0c0461680bd0632042c55480ef0b3a2bb259cc6ed133e36044ce89691b22266c25e85f718fe0aec57c835f10162c5431382db167234c458581c10d021d547888cf296732be41d783b115523b846988aed16722c2a376c4bd0bee31fc15d8af910161bb458a4c7f897a200415d4c2d81be0b6c1808da7017a028c1c18107018e061c42d86630bae208259cc5491d45249e280853c8ddb189c68c45f7897a0b6c15d86ed0f962ce44ce899b133e26846c8895319f225a46c0893510160d7c2fb8ec7155117de58a88bb13ce297c2d5855505b636b46168f3d1e6e249c7888a0d159e147c63f877b0bee0e0c7fc4f1193ce289c2aa846b1a622c2c3408d8f1e8e30c4481869d07f608440f584250f06236428c8de51026153422c4c2d9b5a2c544f38a5f0b56155416d8edf185a3cf45068acf0a3e31fc3bd8e630bed31fe28f859d0cc62bb40c38cfa985b34c47888b0a9673279c52f8a2705b61fdc61687f517f218943178aed1b2e2aa41988f711ee622ec76f880b06be2c543e1875d0ea63b3c5998b0b1116070467983010d0e3dec12280a506f51bb625e82bb075e0ed41d883b30dda26744cf89a11b22254c6c0893518fe1f2c554880b162a1d546d68927065e0b6c59c8383060602f40a2813d0ae6198c20b851f159e34c475fcb9f1615249e19782130382249c3c14b39865e3cdc4f38a5f144e0b6c59c8ebe9e6f0afc3c1877d0a3e1c545678f1d9a622c2a75fc9e714be289c1978e311e8a1e0c33188690572084c0c38b4d07da3d1c1bf8b0b060634c405e8a0d021d2ce62d585550ba62ce42b880bd1cf30b6c1c08fc298ff0aec25e86ed134224d44cf8d81133622ec4ce895307621f2c554880b0d6a2c5463f8dad8c4a18ac4364c7f94be289c16d83b3076a0ebc2d585550eaa31fc6d6838305fe369c09e81c10cc6249e585851f124d36b676f82db173238c47a28f5d0f06198c43482b9030e2d341f6870306fe0bfc6d381b71ea131fe76f82db1732398c59cc5f71eb9249e6988ace8ddb0ec437686250c562004554886d9b2e2bb225bc507096d1bb63f9880b10023cf235ac3470c13200455444bd98fe249c53c8b010c120cc455386b515ba1bb457b84bd20251bb658085e91abe26245d588b9070a0b6c43687f70fea0ddc1ba8bf90c4a18bc14d8f608d6b249c53c8c7f05761f5c3048331154e0cbc52d8a2313c62c0440882db1f821ad457b8e4b2026357c1d783b50766262477088d517562bac3f985490b3a33d42df8e79159a1bb45848b0f08761b1439286aa8d6b249c63f8a790c120cc4553832f0d6a266c5e68d5f0ba636b45758b010bda0e143ee8e71133a254c2aa8a5b13c60b6c2ce8acd1f322c240e086810e3a0c0c481883d01523f8a35ac5ab124e29e463f82bb0fae18241988b011f821554553832f14b6288c4088779070a0b6c3fb87f3075e0ed41d986b51abe263c4c4899312a622e449a8fcf0c0218147e489f515d609842ce8acd1f6207041818c4d108a3eb447d8057027a148c33146b5924e29e463f860906622c047e087f7075e2a9c197838505b6174c2f685ef1b5a2bac2ce8acd0d6a263c4a98fce8d6b3e645848a5b1446278c3ee871d169a31347824609960229e41c282db16721ad456e86090bd2357c4c488b917560ddc1ba87f51e3a1fda59ccb0114f20e143eb82db1e6e2bdc72590131abe0ec44c78aa712a60bfc4d380bd202e2c22493cc7f1d7e284c4e98a4b14e20cdc7b185ab124e2b5459c8f9d076a0ecc7c64f63a032407a493c555066e16ac4934f1d85363c7275fcebf066e39b41978c7f1ed629bc7b190129ed70cdc7f84f63875e3ef275fcbff18fe3afc4f989b314563f2c3fb8bf90c5e1ee47ab838512f22f346af87dd0bda3d8a75fcc7f0b4a3afc35a90131fae2b4a35ad0051ed61ad275fcc7f1d7e189c79b90150f72273c5238fd49e6f155435a8f570aaa1ad47d44ebf8aaa1fdc35a9009202931fe63f899d18063cdc75f8a709e6f40d48238c7f133a300c82790350c4e3cdc81f503598fe0aec81a904d14f22bdc7698aa7162e0b6c4028b17133a25a4589875520aa364c75250558f5e152435c8ef315d5414e1a280ef1dc20f74086503b8bb640ea828cb0f0d062c225cacb950d71413e7558a7aa09b31fc4ce8c03206a3cdc3dc8f03065e167c5368d9701de3b842c883c50a1a193a79bcf3718fd40d663f899d18061f2c53d8ef79d562c5a2fbc4cf0bed31fe63f8b0314e23bdc81a503d8a361c0c3bd4ef78f962bbc31a863316020cdc52589d314263bda81ad035057540ee08b85c09fe7170426085c698ff0aec7f987f318fe3fcc510903b15520d145108aa90fee0ebc2cf8ee115d93a9e3b28ea6a0773fcc3f9875520753d167188f44a0770aec7f9903b0fee0ebc510903d0f963b8c325504b831620fc435503b9fe6) (ReplayFast.packedGroup 6 0x113c1d88a9f0766357c3ee85df0be217cc38c87010e223acc57d875b0fe6266c4cf88bb1b0229246988a0d158a145c49e878315c6084c0778303017a042a524ce61111e0e1416d8bce889f0e1444f88a7175626543f98d5f0fba1d6c2f885f30e323aca05fc2bb097a001c40083b1153e0d1c1d98aff16060e145388a4b14260b6c22786250fe230ec6af898f132226246c8895312d2360445c90371cca2b8c7ce85ab0c6e3c1405f8f1115f607043888a491e813c4644589d314260b6c6988ac508a61ae435f868b0d1a1a241078817048a0c0c0528378817f3e741da83851496274c50982db139a0bfc5bf8afb036e34c45628f1108a61ae435f80bf1e3b1a2c75a4f1187660ed47828eb3207a3d4261dc7f10c4a0e1416d85d3206e15c473280bd09fa1f746f7898f12a60bfc109830289fb1c047cd444f897a0aec003880107622a7c1a383b315fe2c0c1c28a4b13a6284c16d8d191336267c5e688bb1abe1f7438b87190e021c4457e8afb1a62283456287c31e561f3c57790530bca2b8c7598839089e145c504888909fa1a342db8f8a8bef2ccc3a9902a800f001c2fb84bd057630ec788880b14ed3c468098d7b14de0e144cd8bcd0fba35b63808d238f9e29d261dc4bd000e17dc1c282bb076229944058a771fa230ec69a8d5e987729dc1d983b513e626cc51585ed0bde40c44cd899f179a36043ee87191d6638c4730875b092f226c1608782800f17dc25e82bb000e125c4059013070a0b6c61d86250c5e18b43158d230bd2357c4c78989179a33e45d587f51e2235b45218f7306623dc2788c0390076282c18f8d9713f535b616d898911720dd414d8377131e254c7c68079107e2ccc44788671f46151c7bb8121036e3e52691cc3b0c5618948098ad31f6e0cc47ab8fdc98770e143fb899b179a357c3ee85e91ca22b6c38087cf15b1264e35686b10d9210fa4accc3b1abd13be36787c2892f0ec440584ef0c4a18ac1af89591f6e3dcc78e83b10c4a18ac81c82db070a357c4c78953131222e44c889571b021fc44c98d23092e1c6415f865d0f01125e16d8d5f131222e41c283b5018a18b478288630c4e030c0908379131e254c7c6899112ae125c0d4855b10e1348e1818213038219742d187831e21264e16d83851f1a189c5bf82ff1dbe3d240db80c3092d25662f48fb68bcf30ec17f44ef86be348c4c48bab0fe640bc6918993126a25644c48bab0fe60ecc1da84ef00aa01642f38e450b461da4411904b11fe198c3aa85228bcf17a472244ef9a46264c49a895913122eac3f982db070a263c4a98f8d1ada40cc2778057018a0c0c0db81c10b46179c79b8f048bcf243446d8f77080321c4200856889df1fcc16d838512a63e341d983b50b46179c0e083030186156c4388f7b10d23c140c584ef0cc5179e79b85e71e2135b62f78d6c92b328fc2f489589e6f1d6c788cb071a622b2a6b6c5ed0bd23acc3ad8ada9a470ecc1da83851abe39c43ee85ed0bd217644e38a3f140e2b6c38c87111c623acc56b875b0fe626744cf89691f7636046988783157e084422886be979f2dfc7fa8f369493348c1814a098ed211446b68c4c800f12f42fb83850fae0b6c15d80070c4a189c5e78e6514920d7c3e18d9714122a7405e83b106620bfc60e8f70979f18ac317862710160e1416d8f111f523f0c1988fe11eae263c4c4895319f222e417f831906ee02940728bcf20053f0e315862d0c5e189c312838505b63dcc78e86571abe263c4c4895311722eac1bb83750fea1d743a98079107e223c4338e790242015409b8245036e0c0a73cc009014a39e41224fb184261e0a7d4c62b0c4e189416d89df14ae2ba481c8d9706623f6c7ec4f118c5618941d887f106be40e478e8f111abe263c4c88d911b023ea43808fad1b2e1f3c5514fad8f9e2b9a7d4c62b0c4a1dec28f8fa91b2e2a5c6988d2115413ea65608d311a422b927cec2bf0e321df27c6c02700520c0a79fc7170ef53c764fd8d9714153c461d883af0c563c4432c85ef0bda18947b987f10c5a3c147598f3f1e393dce5198f6b9b2e290a7b1cd9715493d8604a87829e7f0afc38c88a51b021e02751cc6b0b11256604b80930cc510a6561859d15c1001e25e82bb101615542fb83851d4626744cd899f12a623ac4b48bcd1b02357c73887dd0ba617b44ac87190e223cfc01e89a513d6001c01b8a17107a3e6446e8a030852147c23d4f3f870a357c2e982db1ec23cfc2b880bd0606084c3aa865f0f053d861c287dd0e32357c2e98e7107660ed41c282db0ae202f417f83030052084c7188f458eaa1e0a718c0971c61256616d89df14ae15c405e8e7905fe0c0c730820f03822564668871e9d47202c3f9902f06be1fcc40587551d453cde1bc81b704893c762e985ed0ae23c4405e8e7916993c464dd8ee113953a8e3fb83af14422a947518ee115d13a8e7518ed38b3a2b2a751ca5713be1fdc1d983b50aaa0b6c2358d31160e31340e086811e0a211446d8ea3131e36444388d210d3a152c767c71b08493a8e1c28d5f1ce21f742f6871d107117de25e82bb0bee200453d46b58d02152448145f7897a0aec2fb88010d6a2b7a6c7caa918ff0d343e146b590162c5463f899d12d2363c312862b15da3a8c4058b150b1a11243aa8c370d7e2c2c0f886b51a61363e4cd899d1b1e3a8e2d18ace9b1f)) (q (ReplayFast.packedGroup 6 0x2b745878af7177b16342a184490d1221bc5ad8ce0970b18c43e58af690870aec19b87b912fe25dc5d58bbd05763f7415d862505b60cdc3dc897912fe36044bb8bab183a2e647978fd91e922d6c5c285431e6a240c31a863313021f242c7858d01be112442186891436294c3aa8f1d0d7d210e2a182db018604744214f35920618cc4808a4314161f2457387531e6a1fd408e902d1d6612642e24b85970a3fd27fcc09b013e19f25c2c7c90f962bcc3a98b850b193fd63e58ae09fb30cdc3dc897f12f2307460a82db1fb2070418080bd1fb61f246b88ad89fb718342b84fd99fb20b6c60e8b9915ae285c5278fdb1e1206ae319863503553f6616d8c1d17323f6431986351e6e1f2456c8a3f140e06aa7eec6310b363f727f8c7530fe93f8e4228fe1906200927eec3370f7225e460e82db1fb23f3c7edc60d0f962bc476dc1c11db60c027eccf371f9f1f2c5694cf796262c5419b8c7905b6305467b8fcf15b53f5e41988951fab00947e8c21d04320a441614fcf8f922c343e58af51f77150c3e24cf78c1a3cdc2b68b07082e33da756c59b15b527860f482bb13c23ab469b8ef69d5b0b6c15d8d39033234644ce8d911d5a2bac7d08add1f7617f431e86789d5b34e416d8eac9f97171c2df811d022e17745a24277870206f415f823d0e0a09da7cac2db07063e525a3c2db1dbe3d241808b4710713f0e21187131e8134e619b8d389f771f2457b8f21161d3e863068f370ada3a94584841719793ab675287cb1d5a2bda4f0cb13162a0cdc60589e114b20ebc1d88aa503320d141f883a51776371c298867e93630cdc63c41e9857626c450682db100e289c52f8b17162a3bdc19b897912ee307445d8b3f17563b7c7d081991f722bb46818aa907620c647278b3b03d22fe40b6829f0ea601e4744888f015640927dcc5a1159d3e8677b8c6392ee2eac61649b18576318c4d84f378c1a3e62631c807162e2c5477b897f12ee2eac5decd7b1b0218941d88aa910da0ec4554834503321fc41d783370c4a18c457c859b15be17e44f78677161614547a1878306fe0ae41f649ef8bf23e624d8c9b1133a300c4038ef693631fcc4038f3c85770aec631880b18c63cdc0038a2f13ee26dc5448a63151e27bc312862f0c5a18ac54289b11502147c7dd8fa1108a2ef47dc4fa18eba0af47d04fbb8c562a1431283b11b2e29f27dccfa91f6e20e42f687170fb53ede2f78cfb87121f7a4d8c58d0b1e112422f845d0eaa33ec3fa899d12d230dc35f8a8b03e226c46984cfb875e0ec453e834701ea03cc7c79049125927be15d8f37000e2a3c6318a8914c627bc2358a0d1f6e1fdc4ce8cf912d23e0c2ce8a8519f61afc35d84490f62164406f80ef063e29f267dc35f03ce07c453e80ef19f60f741954fb7800e298c5448f3718c62a3c4f783af076229f41a3859d1dc22a127d4c3871e531c643ee49ef950227bc3fb899d133e364467c89691b021d547db8a7d03e208347948fa89f6f27bc3fb899d0eaa267c6c089691b220d1c7d4820d98621c441068b789e530cbc1a38f2893df28bc4fb89b7076a0ec453e83470eaa1fcc4cd899f179a36047ce89ef0bde3d743888fa99a622a2a4f7cd3113dd318e79b87d7000e2a2415d8a911022318c7db86250c562a147888a9114c63ea44bb8b3f17561fd47dc8a7d1cda343a7dcc74f0ebe2a342c6858f08ba117c07980f5125a3e3c10082cd0786095415b4fb798c61fdc4ce8c031f53408c5484c6395120ebc1d88a7d1f5218ac5428fb712fe2d6c6314fa995222a242d483b114fa0ebc5318fb712ee2eac7d487f29f6f2a447db87b89f530ec453e83af1f523ede19790209f530ec453e83b3076a0ebc3bc8a91145e27dc3dc897f17b60d143b488451062224c0128fa90436086413582c29f5329f40f3832b01de27a27d1c70f0fb93cde00382bb1526200479b4fa19b061fd279bc0071e6e2a4a7cdc5a51505318e31283af07621fc453e834501de1654195844918c53dce34681eb0d753d5e20884d308813cde0038a912046001c15d8805151e2a244bb8bab1e6e34626f1c8db169a06fc6f14f378c4e1f2c5434f118b522a0273cc3dd1dc134b669686629877105c5cf4bf7926a198a5accb5906012f3e05e857489fb028c07244bd8c063e6205fc0d70ae1001e15d84bd1016001c15d84bd10022c0c5388aff017e13f46bd8ad5070a266c5e68d5f0fba177c3808f9b15dd27360d48fb889fb0e1452589d314260b6c5e78625139a0cbc1988a9f1e22365c3e18e6515c618e427e898f131236444a988b917560ddc1ba87f50eba1d4c7958b3315f6222c0e087111cf23dec34d44fd870a13f43ee49cd979e15541c282db139a2fdc57d85ab1cca30ec6af8989179a2eac7b887f5153e3cac63f4c3b85b6174c2d8857106ee02f47fd4bcf8aaa0e1452589d314260b6c3fb899d13362f3445d8d5f0fba3f141bb83750e2e04ec4928839023a16d443881a90d16204a05fc2bb097a001c4008aff160629c41d88a9f068e02fc56a8bcf0c4a3cdc4c78f11206e254c5718a1313a6292c56a8f05070a0b6c2a0887118762bec698893c9e2318947884f378c4a0ec454f83851496274c5098d5f0fba17c42f987191d663c466cb863715c52f3e00384bd057620045818d35179d30ee0e08fa11ef52f3e16d838514e22b5450989d31496) (ReplayFast.packedGroup 6 0xb6c1c28f8d16fe0bfc3dc81b714b620e4410888910b6091403a8fa50bbe3f0a7d3c3af07623e9c197833715d63b845534fa787660e1416d901917320bfc76f80bd1a3226744cd8c03179a22ec3dc8d5f0fba296c2e98e630e2e1c0452485df1f552c8e5e68ffe880f174c6af421385762e1476e838505b62c8c19b833113c6288c52d82130fee26744cd8bcd1176357c3ee8fa906ea0ddc38b870102762d3441c8b0f10ba403c63585490236047443880e303521624203881284272c8c19b8a5b1446278c109889f114e2eac4ca87f319de357c7d4875b161e40b4807421387662c8c19b8a5b1446278c1c282db1f4e2b742a08d19133a266c4cf8c6b179a22ec6c08d5f0fba3ea481585f30be21c043ad88211cc2219c44785650bbe0c0c16d81b7042609143c1837909d6400c2c4502b9abe3ea42f985f11d653e9e591833714b6288c4f1838505b615548158af71a32266c4cf8bcd117636046af87dd1f52178c2f286fd0e2240b441c882116121d6c444885b205e0c0c06380091f4d40be0da82130d621e0c21d8517159940b62f185e51d6540ae19b8d71017a0c0c0da81c1161227bc815899b179a1f7437e86df0d5940ae67790238f9e2c3a591c38505b6406417f8b2320461fdc4ce899b18062f343dc8d5f0aca2b72811d0231a3226744cd8c03179a1ee46af85df15b940964c488d50b7d408e1d98edf05b62e641c28d19133a266c6018bcd11761ee46af87dd14b62b742f985f10e022922810c59b140d407e4608994a0330e1444f88a7175626544c187f70fe633bc6af87dd1f521ee43ad8b0f0e2e278c5118a5b1d661794807c7cf15ed2c8e1c282db17320bfc05e8d71201e1fdc4ce899b18062f3445d87b91abe0ddc5118a5b15ee398c2f1811d0b6a2c8c3458870a01f0b6c1c282ff16fe06dc76f8b990aaa34644ce899b18062f343dc8d5f0fba296c57b8e630bc620e4410888910b6403c0634fc3823a045c0634edd96260cdc7e18ae918f60cdc1c282db05fe02f40cc8b911dba2a925c8c345172140561c282db202a0bfc05e8f039e0615c27e1cead1f86405619b8c7a9f870cdc1c28f43160e0b6c17f80bd0b422b2c21d85771e07174c8034ef78d0621c2765c47d081e11026b8c5f90ae1213e427863a977b19e433f85030a752e160d586f105751cd60e08d708de320346364521901a3b2a0d5c1ab14f229ec15d88070a4229a437886251f86169c53546f194f2283478186f119ee29b2378ca790b4229a2290c1ab14f60aec53b89f314560b6c32a846b0a4218943788a6d0f9629bc3198635170a29cc5de8a6b0a861f2453a87530d061bfc4818cf512c2266c49c877b1ff6331439a4bbd900e3f0a5c2cf370f9229ac5de8a748de329ec318903e8a4329dc16d82bb0a421bc453548438c8a190c7a646f18f921f2c53a8f2114dd14863068f370ada1f24539841714ea09de65e8c4b19dd07a62cd8a6a8357210c50681e9057606ac13b8b171dee0cdc4bb8b3f1f722bb467b8e9b155109de50682bb0de218942908acd170a3f0c13b8adc9fb30d943fa4f35927e21ba13bcaeb1f42296c51189e305b61f243e58b0f15ee1d4c31986350a863cd44ce899b133e268c4a98f5b10e222ec6c082771e921a4481e8eb3169a20f440d8b33023a08fc1bd4f358ea62bac59d8f349f8718346ecc1990cf12d1e6c0877a8a43283419b87b912ee2eac7ec8521168e1d4c3fa8b3b1bb22b9467b8aa09db72b1c2d38ad69bb30cdc3dc8979108e3d0c1b28b6a968f0cdc3dc897f17b614847fa8979183a3b6c5a385a7066e1ee44bc8c1d1db63762784c1c104312d1e16d8c1d173230545018ac7157e07047e183010ac22d1c4814edb866e0b6c3068edb1e11148619b87b912ee2eac80287531676148480c90149ec3025c7b050198b4e2b4467b8a98a02f169c5695015958233dc54b45218aaa278431285210136027c412867aa00b189480287c920132b242d38ad8a00b1834802809b013e19ea802c7c913ba14827fdc3b31dcb1d743fa45219dca14845eac74117a93fe62108cbc9fb316847ec4ff59ed207045274fdd83320d141f84fd98c621f2c5614fcb8b362afa75ec5a1158533a63e487cb15e51bc615d8ebd159a1bc46744fa186623cd667b8aa68de31f245878cef134609dc3e48b0f0ea633bc4cf8d81207a1f2c57b82db13363ba448088bb133a296c51189e31f423f6456e854310e21a4479a8fcb10723acc3788813023a0dea7ecca5d13ca18347ed8ee50dfa1d043a1877b13ea14540a8867e9f4329744f287cb15ee1f245878a5b1446278c28b849b0ef61bf47728add0a863f2c34888709dcb18347724ce99612070467482bb1d7a3a9279ac2db0706045c1bc86f10b8d3af65068ebd0f920cdc3dc8977175633bc5738cf71b713af619b87b912ee2eac67785a11d7920ae4158ff893c300bc01989c90c1a15da415c09b013e20ac33f41ab96262c540d589e09e3b169c56d4b478d0a1a1c5a341ab866e1ee44bc897f14ae277c50f87c90f962c340d58af493c32c4c19b87b912ee2eac5068a21154a27845748cf78332340a4f0cacb0b422c4a421c1e905b60aec4f0862519ee210c58b8b851e3a2c240e087cb15ee3cd456e85430f922c3c34186ff19c53cd63068ea51f4219d43a986ff182a14544b0877a9e3b2bac79b87c90f96))) (q (q (ReplayFast.packedGroup 6 0x3b3619b8edc98830ec41d7837f0c4a3a9c401860d13c23f6c415867918821fba5c2c33701c60b6c15d8b8514be28fc401860d0f96291c76e833705b60dfc1b387ef0e6e293c0e08f1318f12e1619b83b1075e038c15d8b851e863b3456f8a4113922a6456b88030e6e1f2478a83a51776371c29a867f0cea0f841f283250f520acc28887769e2b200c3f78dc705a60fcc33887a91ddf1d3c60c4ecd866e0ec41d780e305b60aec1b18ecd1dba2aa44078199068a0fd414083ad0c1e035c33f86791dc235c4084852f01d6194a76ec60d0ae202f47ef4ecd87620ebc753860d1db93a9e554880f1fb92fee16987a8972714dc5c94b85866e0ebc16d837f1d4e3b345fd8b849dbb200c4f0882b0fde02fc6094ecd866e31ec5cc4ea7935227b45138a07100618343f78c130ae2348e0a883f30f3619fa5c2c3370f7226743f9891f06ce0e041c1833705b625e460e8b850ed23c1475988571fe615442a780c71f02205a5c2c979182a0ebc1d8837f1d4e26743f98d230ebe0ecc1da838107060dfc78a8b849d4f2b7c54c8d6d90063f72691c38107660ed41c18979182a26743f9837f0352348c75385a11ad9348e4bc8c1519d23c542d08d22970b0ec45c2846b19d228345548cf715d92e165c281a91adb348c40187ef0f961cdc5784d2395f22c2c4f78ace970b3f3c56f41a98c1a17e457c40e385762e141098a7701c606a46bd838513362f346af87dd0bbe1c046918a6e8b63166c53641a993e626cc5158655035216c44cd8d7a968f067c1328244835326cc515838505b61fdc4ce899b12a62f3445d8d5f0fba3ea41ba837702761c5c3888925104239842da885b10f221c40d481c5089f3f0c18140e38762299440c8a7901c61fc431283b114ca0e146cb8a6d0c6229bc0f4819914ee17e433b8515089e37b2274cb471321113e6b68a7681c729dc0718d3513e628ac4d9844f076229941c282db1abe1f747d4902b0bbe17c42f987110eb629bc73087f310f226742748dbf94da2d8631e8d9689d315042b28871060606860d081c481c729dc69a8a7914ee2d8419783b114ca0ebc1c282db1abe1f747d486fd0e2e1c4453987550fe626747708a6d01c6254c6df40e38fe6267c6c0899b1202267463583b307620ed44f989b3145617945a6885d112a0b0481685490f0613ac27485890b8e04740714dbf94d626cc515865514de24944f781450dbe3bbc1814b619a7627cc4d98a2b070a357c3ee8fa918321c5c3ad8eb30f722d84731421385761bc41094c179b222de22d8c38505b62f3445d8d5f0fba3ea42d883770e2e04ec4924b9d901a19d25c8c8191539292640c8a9893eb3eb45704819901a2e5a2fbc3f1054a0a6e14082d684272e1415d82130536292431288190bee0cc455389f50c623efa4fac29b14922bdc4fa898917561fd43a9902293eb2bdc1c287dd0e02408a2fbc8190536292452d8a2313c60e1416d89f50c6618d42d8898f1312254c45c8bab16fe3b7c1ba8ffb0fea06dc2fb45b18c6a18cc1c282db1abe3ea42d885e30bca0ddc5a688c11666268c7fd49f58536292452d8a2313c60e1416d8af71722263c4c4895313ea0bfc56e80bd1ae12e4614d8a4914b6288c4f1838505b619546af87dd173a1c5c2f989f5113e0bfc05e8199182e05a431c816d06ee2bac45e8b9119f23d9260bc38505b63e4c7d28ecd1ff527d61c282db11722eac1bb8ffb17f205a47cf48198536292431283b1154e305c76e898f1b2e254c57586310536292476e8989117226446c0898f03320ec455387f114b6288c4f18625070a0b6c57b8d9715d618dc7b18dbf0a8233d440c877b0e2e1c647598fb11f2920662a08a2314b63c1457b890d07660ed44f182db0caa145433b85ff0bf627d41308f6d098a3d442b48f5b0d2220627b6c3b3076a211447d859900913d4643182db00ae13142b480c31ea204840d483789b7f2b742fc8dbe9ec7174c6dfc6770a2a36fa781c7110ef536fe3e78dbf161d3b7652d8a2313c60e1476e4c178536292452d8a2313c60e1460b88a7132a3b766af87dd1f521c048118af70c6640b260bca4907622a9c1c282db16fe0bfc0db80bd182e262476e8631170e2baa76ec8b905b60bfc05e8edf07622a9c1d983b514b6288c4f18af71ae22b747a480c303322e4457586370a823c1467a8f510d1e205a60bcedf07622a9c52d8a2313c618941c28d5f0fba398c38b8eb30c6e3efa524c38505b60cdc3dc897912fe25dc5e68c1d117636045d58d5f0fba3ea417e8ffb0e2e1c040db8d7b1cc60b6c1c28f8d0fe23d8441c8a49111216c47c5429b96260cdc52b89df143e0e1416d8655182e3b7444f88a711722eac4ca837506ee1fd46af829b02d216c47c98b9c9dbb2c4c60b8337070a295c50f862505b60bfc05e8edd15b6166c5748f63066e2ffc1c2859b066e0b6c17f80c30fea2fe47818d5f131e33e47b64f03866e0b6c1c2856505fd3b7619b8f02982f0cdc63d83b1154a0cdc1c282db05fe02f460b8adb03322e442cd8ae8982f0cdc16d838505fe02f41d886251ae22bd43189038970f06645c84213970a0e1416d82bb1dba084c7d387f7133a266c4a98c03179a22ec6af87dd1f520dd41bb86fd0e2e1c443808fab066e0cc452e8aeb16122a9c7d0819901de01345c88c17017a2bdc18185df036a2e1c56e4fab8276) (ReplayFast.packedGroup 6 0x41660cc89f0a0af0edc73587f4a0ab26bc011874f0fea1fcc1db8d9b1869414e0098011001e174c2f48da99b5225ca827c5a51b6141362c5867ca08b00b4018904499d7070467587b8a08f05fc0824db19b6225ca822c2d5047140fe41f892b0b3618ea81cc6850d0e204a5d9c1c1176540de3aa8dee924f249c0104faf805e00b47d749c5938a0bfa81ac80d183d249e10689d880c700cc0168063091e249c249503383e22482818c20d004140be211841d168940ae67a8988a0330ea43f78287060d40560e18ce6a01f1cc4397806aa00b0d64800c0d906113ffe22a845716690eae1d483ab00d53fce4c787dc9fbb1c943d14fcf881e11a27dfcd910d313ec63bd8fab974a1ee27d3c2970346090a7d2c1d90d593e8660a89609e6b1a0c79a87349bc701246f188fc9f3f36444a9869b1f271ec417e4f8d897e10927c5cf350d313e060ec87310e5e0c1c185815700d53db65268017002a25b27b2c68705ba21c27b1c7f51b1b079c6bf4d4d8716236e38e87dc88db1a1c16e8902841b1c443408755041a1fcc23686b918ce36344a389690056132c60a8bcd12c62de43ee8f610ef6051c138805b1842196447f8475009111b63aa820d0fe61a04388846d09ee35344b189611b222f3434c87db07f6236c472857f08b1236e26588db0ac610927a1c3410649366e01e8f429a9b1d5410687f309ee11b401e87f51a9a05bc34087111ec21dec422882311f623a46cd8699127e26443ed8f51898e19640244d9b89ee0fec26284590c560122106c7550d021c444ce899b133e36444b48bcd1b022de434c8c45186208343ed87dd1ec21df413884cb0522051c5a5446d8eaa1a043888d9b0fe626744cf8d911b0211b434c4d9b8eaa366c3aa87111ea211c43bd4f51807a1d54340871112c625844af8d91179a2eac5bc8699188a1f6c3ee87f504e2107c0a38d4d1e872d347874d9b8d021c447b0896312c236445e686991b361f6c20b8a3f1e2b174c2b64d4d8eaa1c4414e8293186235343be4f1386a2315a787c4f71dbf05bc5994edd86320a7418d4bdf8ae215cc0ad8bde96eb38ac5ba4d3b8d9a3106025848e96931a245a44b938d4a1a9c2724381802e0064020404d81c60aec1b183810fae3104407838507620ebc415804d1cea34ea026cb9301c60aec1b183810fae3104407882b07620ebc0268aa09727038c15d836307021f5c620880f10560ec41d78b931a7701345534b9381c60aec1b183810fae310440783b1075e2e4c69d8a0d0b4e3b7454b4d3b866e34ea5c9c33701c60aec1b183810fae310440783b1075e2e4c50690151dbd3bc60cc810e9dbf2a6476ec34503320fd4087828102ae0eb25c9c0e305760d8c3eb880f10560e1416d85371dba263c4a98b7f05fe06d405e8b9315320d140cc83f50cfe0a040ad83ac97271b145c9843b005a15dc359860f0e8d3a9e3198c4c9adb190c6274c4198820ec41d780e3057635b44078ea69adb0ec41d780e305763b7c2d3880f1ad93b7e19b83811a7734ec76ec2bb01c6203c29b8d5f0ba6228a73ac3371e85310607182bb101e0e041d883af188239d475387b912f23aa65e68c1d20013a9e7ee8aa69ceb0cbc73a4e7d85b60e147874d6d9fba2a5a620cfdd15312216297888497231f3c5bb85d0970b16442868c4e9493143c627438181c60aec1c08a4910120ec47544a49970a292443689e117212f3e20b856c972320244158bbb0a6a19fc1f087c094930ec45248b8590120ec416d8b9713f626ec51987cb0f922e4455185430d121d7c6c98cf510e218cc44f891f12aa3c1463a8edf1e922d342ee84991ea60dc42e24a49901220ac4f08a491fb618343f78c130f7a05443ca867e939318cc3f9486d8c1a18442fe87e313922eea2b0c417179d0e061d883af01c60aec436838113ca297458b88030ac22eec3088c408ac335b4553438187620ebc1b183810ac22984554880f009b06641a283f505020eb40ad81570cfe043c29b804c8ac30cdc1bf8f4307621584401882b13b20e945c281991b8e348e29a867e8ac31fa42b04b85977600b401789bd03320d14087456185b60cdc2b04a258a8627422b0c7b910061cdc415837f12f225dc60e8bab05fa06d43588033177614d433a867f0c4a0f946b587f287030cdc1d883af07023d0c75388030ac23f74550456185b60cdc1d7856093a31f1463c456190061cdc3f7882b0aaa289436287b912f2307417e81b50d6200cc6068f15081e169c2cd86250b1a2b021c0c3b1075e3a9c1c0833705b607043dc8979182a307418085611cf90e06401882b07620e0431289d115421f2c57886311b2e2b924e8c33718f2200c39b87ef075e0b6c4e885431206200c1d78a250d8a1a248024a2590061cdc3f78a251b8e0b4c1f986710f5927462fe880313a2371c0cc82d307e50e0619b87b910060d9c1c08383075e0b6c4bc8977183a24045d58b990fe62e142e985fd1d9a2bc439b8d229d9b150c2e04d2393a23c525c2c7ef0f961f2439b8af1160a285c52785430eca3fcc759486d875e038c15d886d13ca297458b8add100618342b88b851776310629a88a2970b200c3f78d23182521b607182bb170a21b456f89c7140e28fc19b83b50f921f2c56c8ad30c663bc2436c33705b6310476687b907622aa4312833705b625e460e82ff017a35c457c863110d9)) (q (ReplayFast.packedGroup 6 0x381e0078f4c9c07003c7084083801e020a50ec00f1439020600780808083003c0204085801e0212021c00f0085372e0078e06808b003c0224dc9801e37223a3c00f0e8d371e0078dc6910f003c4434c9f801e327a609c00f18252eee0078bba8c0f003c3034b6d801e2db20eec00f03b901ae007806a8e67003c3994bd38b4224da4b3c6310fe505360a6812e891b097c145402f805e20044b38807091925b613d825891a70b3c117448d801e02040208045010a1f2c327859513e100be1a88dcb11a60e8c017800f008a020c01f8919060e0c2413f815905ae371c6e4806b044e07644b68973171e136c24685a3126d00be0078dcb11a60e8c04187ef0f92406416b8307044e2f4c0ec8967005e248a6e5c00f008601047018329001e372c04080831235380e0078dcb0102020c19d891a920f0e8c1ea89069b970e8c1a883ee93ab05441f9491b8f9a0f22469c351001e24643e5891b100a0e8c04080430082020c4ea82d505a6372c3f787cd1b8e37243e4891d11a625b44b9832d12ba189c2a1897105c2364a6e5c73703be0c1a4eac80507461f3446983ee920f054418448d386520f22262c33305b2372c3dc403589da3b7a017c02112ba1d4c37e8035120e234c34986830e8a275467787f502de00bc3dc8fb112f225fc6108c15108e360434d86990de62dac3be819f098a0ff414c882300f22ccc42488f7111e205c24f8b7105d23c62017c00f12ba1d4c3fa83af00860104197832b12e20ec401749d5801e011401f899d133e36446c086990ef6105c23a8e02852b0c24186835703bd06e628f8dce805b2de44be802c82cb07bc14a86ba805b06e45a2402383760b74180401386860caa008c9e5064d003e0098011001e05944b390330046166c4ba802d0b4a33dc4ea4165a066059401180130022003c2cb8975069a39624acc95916fd414e3188ceea09b1e2433d50458ffe1ef27d7c6350fed3d0631b8c4c9e530fc41f6879f10211a1620c86850d393bc622f848c9cbb18c43fb4e039c0624da72ccfaf004536c6345868d103536a61a28c8d81de30ba4f2c2b1040527861a6832493b30d1c5db49bd8566080a4dcc3451cb9249e2e987da918f064433b46b3867a0c2a34bc2e50a8e240a277c5df0fbd028e2f48d5e80c721dc0e2403389ee1ae2018c7f717f2213a017c7cd1239008e051800f0022004c4638011001e004c6d8802313ca004c007801109de24dc018802f13b100c6019802d00621b243598bcb00c513be2d1816582ca2752031c4930f7a1e5c031402f86be004c008800f09de40c2011c0a3005e00c401189b907260c32011c9bd0146004c008800f0d2e248449389d90f9a008c4b747658eca21124d7cc210091008e19987b912ee2cfc5d5897f16b625e45e682d9135e00cc00980110046003c01881f1062e33441db895d0d621bf439287db0fba00841c6838b0eaa3ec43f986bf098e366a493c0130022003c49388c682db0ee418c816d0fed277638d8f41125b132c3ed4927924e24b24d4c0a5023d24b619987b912f22f343ed80130022003c38387d112b9249e19981c105b21ee44bc8c1d1b520c0234bc9270d2e26a449649c187163ca24d4c35b1de124b682989d48d2f249c0518363137a00b40098011001e00c449682d5135227544078697126e1b4c1198df5056608224d4c92d0026004400785a9126e1b4c822492d866600cc0098011001e00c40108b3113b21ee44bc8bcd1cb21f6a425c6fd1a791a5e01680310d2e2764363892d04661bf439281e70fb627746ab8cd08d2f082c19982d9135e008c3dc897912fe25dc60a8bcd183a23b45ad8bab167e1f7c3ed8d4d071a1bf438d8707107220f45a6883520aa1ea428a86811206212c18081bb0d2e26a4023847a935326bc4d4802308a2113440980ad06323b7482e484b8d02222459f82d91352008c05482fb0d3a106440981f510960c5c14c8246925b00cc01886c70d65249e051800f0022004c463c7cd12dd0e461c88821118d06ae4028c8c81472704051892700260044007896712de41a449690330b4a27540cc8807005e00b42cd8975021e041c1ad81ab006600b40098011001e278449b8537209a122a822c35b208940ce008800f002636c2493c00f0022004c051896f0c9b2004636416586be3bc2051c9c1137a249c05189b902ca419c4f24165937a028c4dc864d02c92ff62f887da82cb2ff41d882e1005e004c008800f00622cfc18b830b069e40ca051c3b105c226bc4d48023070a41d405182ff113e254c5d58b3f1172263c3fa8a2117f20c6473583771f8a357c3ee816d108a133c09d883881470e141d882e1135e26a46d48d5f1952263c4c48cf9175622e418c8a2117f20ddc05181650b023a226d4c0130022003c2e985651b513cee79d89249de300bc0168ef0a0eb00bc016904f865e3bc2493c9c10026004400789d520ea24b4003904f13ca0d74636880b1c92249a83ac02f00620d44185507386160f2c186507187fa127a837c8b30635413e0098011001e413a836c821118e0e3a833c02f0062419a835cb5b19212f860f8833517c21ee2834c02f00620e8c18649e18b4e16a44f089d48c9b0cbc199864d1371419e1a9830aa0cb1dec23886b8a0c71d443448d10a0c30aa416b4e67876a399a82fc75b0c5a1fca82ec3b91665416e0ff83c30655) (ReplayFast.packedGroup 6 0x124426c844499c3012c11c4cb185660272613c0f50b1d027602e809c809b0bac02642138416084a003c2eb000d1dce38590148ee301740a5806a8c3b1dc404587728c331864033861c94c3025c6f148cb871a232a026c20b009929763408cb094b300f47ff40e385d6038a52ac03b1d69294619b8cea8127024c8254a4d8d0641d2522c68919c100d604b8034948300f47874a3d8686416a4e6c3fd1f1925b613489cc922b0aac7ba4825835e25b22b7c48f0a02124a04fc05d184d027600b8e06811f263c3ef405d811e29741af808f14ba15bc528805d1ae9023e0478a4d20f6291448a8579104a017451e856f1f32294203fc3b11c9d01ee079801080c30d64698405f9b02266202eca410ade294402f80611a16017468f807b0d461d2c40087bc80bb342c2b78a51013e027402e86c310161eb202ecd0b14b201fc52a805d0c9a298202ec70100b901fe520846b00fe313c0478a4d0b3a3c5c522482b852620aa520c08f149a29046be407b8ade294437e872d00f53a66077833f0651347e2b78a510dfa1cdc03d4a41811e29342bc88250ada423203dca6100bb01740478a4d00f629042b78a511a3e29741a985a31aeb34c451e405d9a3e297403d835f00b9347e03d90a081330e144e2407b8132297403d856f14a228e63658c10923318b4626409980f60d6c2b78a51147201ec04c81cd1232033483f4099811e293403d856f14a2027404c835b04721b3468f4d6583b2358606c8d5186aa0c2a51cc56f14a210d48518579104a15b2518c3850fb928b60ec809b869e0c1a03ec27104da085203dc09b14ba28b403d8d61146101ee0478a4d00fa01ec03f83370f7225e45e687dd0fb60e142ec8a390fa63a62695c6bf19830b64837894e813728b42b78a51013629644f6c6c310163b2204dc07f00fa01ec6b28f8f0ade29446ba8a3d011e293404d80990a3e0d7c08680df0eaa1dec6a88963148a34ac67c89ed06623302847c681211d42ee0d781dea17320c4012821aa143428452050b781b215d2648c93f192142d60fe8324a14f006c06e507f813602640874d9986aa03647124d0b811e342a6a4c681179e1a62699c2d9063533fe343819d0d3528d63b587f5053a351a4f6cd3305b23b8c51a456fa16a25dc59f8979183a305403f807d00f6429c7c7907f14ba023c526809b013216942cf8d99148229146818cff146a0b644f6835b145a070418080bd187615ba4f6c09d01360264086810f01be27b46a48318a16b41fc52e808f149a16943dc859f148233fc52250a7a14e358452048db870e236a853d07f14ba428604790a0a0ff31b4400880b20fd42965c187f8a12b202c60450879a861fd278bc08f00f601fc2c687cf0c9d351e34086ba9a3b1c1c3418cc30d360dfc0da83069a0b06b40ef4cfd8e2a20e24d6c239046e06b40f1482b8eba1e0a3f1c6d51821023e4158cfd011e29044d68a3d0fc63e6452890a7212927b605e82ff01b228c24d6c82b0fc6023c520809f01360264406880f14ba29642d08677148a189467b8a351a8e1ee44bb8bab1a0924262f285e316991f8e0478a410bf21f8a047d0b5214e298404f809b013201f403d807f105620344078a5d14b241ec6cc85a7148a19dc8528a3d19ee189474c8a350bbe150c0478d1d1a362422047c9ed011e01f403d89ad00fe0cbc1a887b91f1e25e44bb82d9179a24045d58b3f02da1f7c4e085bf0fe6421c1c68f169a3b027c04d8099021e043405e858b1a3a15a285ad0a714c2027c04d80990be242d43ed8989175620ac406880f14ba296483d8d99148a19dc67b8625146a34166778a211a0942d68538a610e2e2964407882aa16717cc3ef405d8136026402e810f021a02d406e50b18eba42be1db87f4a15b074c18650ab8ed61fd2854c711213513b627684fb0ef5429e403882aa14b027c04d86770c7a428e83d8a44a14316945264223865a088c1934d998fc620942cf859b1b31427e383869aa13b1c6c3ed4d0b9a162972657c711195d426e2ef87daa13318ac41350978bd2359a84ac20d14c1424e6e085e912c22f346b350918a3e10843bd8fa10d31423e2f48cb0a11b168c520508b86622ec2699c2d905b634cc51a50898a923a0c72e5087876e1d743fc5085821e043405a80f6a0f715e404f809b00f601fc2cd859f0b4229045268a3d20f629444f786530fc619da841c0d90ae1420634e87b106013f3e2488fcf092541fe530820d14b141f603c887d03f141ee2cf8a4d1056203c52c820d100e29825e8c3bd0676019483c814b02a20df41f687d105462f44183507986760c2283bc2d50f491cce1d38732a0eb1bfc37945878f66161a834ca951b422ada008c01106513b96185830702ae3b92833c30720bb0e6c1ce806aa0ab0c2c18386ad0d5e055c2708ee5851201aa149c2931dc940ce3ed87df0e2e0e2441c501991f22682807c4e302b601aa785c54f1e1505262e887d302e205240974e7b8b8e16fc0b3813b1cf51aa63f785750d520c327c9cd9112a63e4c34e4f818a6e19d2667c71b199d232e1c2838b0776232c41c4971946a005c00a801912e13d3640282d50f593c6629b880f0cfd3b7e01580290d411c7e02d895b0e3d2dd63dc8b631979003e0078b748757003c1d54843801e210a1c0c00f07012f560078bd49cb3003c8074e11801e3e025efc00f17bd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ac54681c114e9478e59091d8a3c32c3c5848cab162d0f4e1eb83d30f51477e1a89000a3bb1c1c52851db999a2c428eccb0f16122c5c6668c4b1955475e74a87f4a3ab07c489151d3a39e47128e8c357223d471656791c51629473e75c8a0520ea34644ce8d9112d21a645828ae51bce2b1a83aca05161a2c1c57491bf20e9230e16c88c2a39b2c3453b8b07154a1d7c0f890eca3972bb43158b02a39308348d7d1af15c9471e574862b15fd47165768b111606470e6ef8de6a383448c58651bf88a62b2a8decb1515da2c445858b030dfe1a646258cde9d731a0475c51bba2462c428dccaeb0c562c028dbc2cf051546d65868b070d0646ce3fb8c4b0d3146c61068afaa35f18ac57d51ad8c8e46ae31f8b18a35317a457d51a78b2e2bfa8d2cb15162209dc58551a395ae2b6413b8adaa343169457f519f95ca2ba465e8ae6a33b1684540519b952e2a945518dc1153d3c465448f111521466616c9062a32f136421f519584da24928c9c7db0ef6131c4925031a062248a8c8c179017203da8c7c06700d20eb28c6c10f1c92283286bc80f21ad462e8358d46a31307641a7830ea30f1c043a886890d721bd442389468ec707bc3b186ba9a47203c691518589b2137c33f4d7d8d1235f28c1c2c923030f0c1fa517f868a0fba8bec06b226244e28bdc4df226145e629b867ca2ef313c2c651758d8e43ea8b9c2e919e945c60ea830ea2df03b478b516d964a2a6274fc1171d3d45ae1c28a31203e0dda8b4c0ef068a0caa8b3c3851cad4596333856ca2c70b2411751618c8614ea8afc2a70f514576167825ca2b70f1404f833b07863c5c194515990ee20f28abc019002a005c4ba5155867a35d28a9c06b22a310f42b6514f80ce05448a6c53b0ced452e13f82d6a29343bc2b8514783a60c2a8a2c30b0612261c5c99130a2872834086514183b63b94358513f86b606640844c299852198a89ec2a505ad1d963b38764a2770d14617513981aa0c22789c7b90b36169419785a715ca2bec5638f1314e60cd455091379d3203bc7708ca1190a027a789c32f0096325c0cc80ed1c4a035478982c9059e3c5c035845f0c8614ac24584df0ced3c4e0258c9701d2066471280d5226e33dc55080df045e079c78983ed0726432c55a513783aa072c03589230a621174215848a9e27012c64b80ed19ee027c158845f0a560f24248821f1e2544d63dc859b0b4a0ccc5728afb16c22a82899c79f0f260a2a898c3a1073e01aa897c1e703e23a64550512d8b522b1c2b68571086e44ae06b806aa2531b541a587c2a24f0cf4772512583fa010a357c1cd0d5d448e3af882719a144863078886a23f072c183511d901a1f0288dc1d30d6140b64ce899b108e21c41b486f4939314bc451490992f225dc5e68bab1ff62424816875b139140b61da8fa9205a2114819490992ee2eac7fd8979179a3ea43fb8bf90c6a211459989092065446612a8016a22f07f436f51158cee1e7433c5113872e0e54035511189322d3a887c3bd06494436197830b1cd9442e06685708e672c042ea8af680bb0174399500f80ba403a772c05d1dc9419e02e9066a0ab017482a400f80ba003a1d5c05d0755210e02e8842870301741c04bd580ba2f5272cc05d1cb1384602e8e1097bf01745ef4e0380ba380a00bc05d002d005602e80148033017400c4dc980ba37223a3c05d0e8d371e02e8dc6910f01744434c9f80ba327a609c05d18252eee02e8bba8c0f01743034b6d80ba2db2035c05d00d5442613a906ca20f15142a38b36a20b070c5bc827505f918663338618a2070174302860100d5440618581cb008143fe0a99000822720f40898848a13f1a0c84f41e3850a078a87ec3491dc13fae02e80191fd529763838a5ca1f701740ec8fa50d5e138477250f983e22a7a87bc6790cfa136c29d4c099012302282ec05d20b943d602e800f200143ce1448287061d43c606a904d86a20c223c3c78720993fbe02e80191fdd230e19881f10d02070434e893912862dec59f882d114e351c35e83170636059410a82fd060213e40b5826d0286211446150ef80ba182c307806aa1db1fe45c18d46923b017400b801500322472875c05d08763e6435586af13fa138c143806aa1b70d744a48a8f0f82392440090da9bbf2d6c4cf8dde92930d744a441158a0e104c25a40c1969a205c060811501653dd60bc8f748f2f19e43cb8676a1d31c0454650e7875e3142872c2771519438e22f858ca1c3436c54750df8da6382286eca91150a27a42d081991502012c84250db95160834549505b8306416a86cc80f20ed435e0cc867c935317142df81691351435636987aca1a70b4c1fb50d1830619ea867c05d0f4a1e8c16985351b8e2eec3f750cd93362cea678c68119e1432e1d882e1063d43260c88678a18f0aec53f50c580ba19ac0cb88870f51430e0ff8ca2a18302bc08f500d826e403285fc42118cd42f61d890a3920642864cd87faa11b34fc659507f8a1a027a83dc6390fee05ac2c450758ebe319a837c75f1519416e31f8f8ea09710842298c66a02b29fc1708a7c9fff40ac3ed4f8d956a07045334f75817204ba78bc05d002a0e02787c6810d3139467288ad50bbe2bba75ac0e901ba043a703c4ff09a214f26f1c0ed0b1d35f67c88d249aeb07fc1924d1f80ba005c00c801512dd342e2348ceb891e) (ReplayFast.packedGroup 6 0xf3418391e8a4bf060c1e48625249e0ebc20b91ad0032005404f8f1722b6110c4b9895d12460ca4341814b1b9632ec90bc6d3242d447640287a899771fdc4ce8d91233e166c5848b0f19762c4a0a5c3d7223902de05b814aa493315446087b4a41f0b842a09062973b021c1d787cb241e49241e18b9ca23b0f5433f4b9d882e2e74312923b06ba447492eceb90fee26744cd8d91179a495450291ee973b493c91e8997082e174492586d50b1a48ec91b8b9d24b73ae48de820d238d49565858b1119762c52929ca050fb9492690782b5054e493c40587a8a41f1f2c91e82b1054e493c1d7841724921b5c36c848723b2483c0da822f065e0f5c1ea87b90cfe25dc5d592271c361fda914c20d1625483e75c83af23b2483c31292292456468c31e9230a4931f2c15a82a7010e493c1d7841723b249241e1923324a618943fb899d1b22300c92c922d24aa1b4c804525995be495e2d28b02a4ab32ac9265253a47a265c20b85d124961b4c2c69216a4a32b7c2cd8aeca497110c223801d136949261e1924b2491493e24284d9088d492e92282b51d721f2c15383af082e476492586d3069e111c18384d9036a48cc915924da4622b5a925ceb9075e105c36e848507a60c1c0da922b246d49269228087132e174492386d3069e110c184801d0295491e15382b5247a1b74242858d24662c62922c2a7056a44c41e884d90f51490e2cd8adea4833c4c56b523d88fa103c22141e58fa6079212ec1cf0515079612e850b002e0ab404f81e50d4e06ca896c7f7175a48b268dcacf17231684576450b830605ec5c841e58f9e0ab415880871a36097400d841716ee079428581b3036a44b436a86251d720ebc3fb899d1b221a741e19236a25b346c04382b1055a07940d9801b04ba2ddc285847d082e15c40da86251d720ebc89687f7133a36444b4869d156a2c145728a450afa21c406c82db151547760cc9084a25b0ebc3e591d9036a189475c863d0b221fdc4ce8d910d3a2bec89680ef039248da285d1dd0ba1079612e8b77010e346c00f801b082e11040338069025e1744285923d075e06d431287cb1d7215c40f286d10396436c3fb899d133636445e6869d156a2c1c58291671615079606c81e4a47b06d431287cb1d720ebc36e81cb23b20f0c3fb899d1b221a7455a8aa1161648f45455239940a48e4585523f940a1a843ee8ab5070a2a2a91ec3850989346e3e98d1aa4773ae491b87f7133a364434c8a0524732c4437f8b14a46f29cc5828aa1246b3334917cb831b41346e12e8d1b0d4e142c3e78b76a45b0aec7398abaa44f1fdc3fa8755238d47361098a909a370974913801f082e11144cb912b00ce142c034801b025e17443e78625002e06d41d787cb1d720f0c91786d50d9e079460f880d0ca24734916869d1a3624e2917c1b5245e48a675c922b245148ce40787a8a45f3ae431281b50c7a48bc8d191d9245648c62d28afaa45f3ae431281b50da60794915922d960a29cc8979122a45718945f5869ca4532b5c572859b23b12fae5f58938a44f007c221843f0d4e134c285c50b2257060c0bd85d08a17005c04f82ad0365097620b87d304ba142c243847d087610dc3e7808901160f241d7912aa3bb052c2b8515d800e2af45338ab523ba2ada895c08b0f9615c48f1915d0c8e18fc89592170d9e488a8aec57123c61f2c2c6912b22ba1b3c912c81924474874910c2bb24332ad41068ab8a2bb486436c512b83fa0d0c8ae81c9225548663699217101e3e0290bc7cb23b20aec557859f1565478e90180db039e01aa0a5c14b025d142e04487d301160f2412e91e30d4e10f4901850b0c8e18fc3e7921b23871b0c36591c28a171f3c044808b0792006c90b850b24321b2c40c91c385762aac5578ab71566470c55c521f950a2a245478ddf23d9486636f911724320d0c19480fb0ae1142e361921b0a5e203c33d814907b2142c3d4521d85762af290dcb21159a2bac2ce8b00a4331b7c88b834322bb06cc8ae822ea42f022404592168a0f141c2c652179b2e0f228f1c0890fa6007c00d83af082e110403384d309b204bc2e887cf0f961894323863f0a22478c8e983d3242b202c3e051e9857629fc7c691e8a4232c2c9088b14a4270b6c62a5211997a2c428f6ca85151a379c540425d803e47b4353825d094a141c27f85091326483e2c68b19241b19d41ee8676a417042c086815101b9482634486baa40f2b6c2a08ae8a40b1a2456c51f5962e2c545888a7b15521d448f5c68917c143e687c8a7084bb47b435387d30116022400f83c923d6264c1a380690f9e09740d9832300ce1b243658a0d003647d418380dd021547f68918ad8a3d71f4c8f591ad23f9480e898920186760c1a8ffcaaf0a822ab28fbc01f087e445c8fb51fd8112007c00d87cf0ba218740978067087e11f42428512a3f7007c00d85d1025e019c21f91f988fa16328fbc1b300d209728f5c7d323da007c362843f0112006c8f551f5879e04328f9c677163147b63e9808b0112007c00d83af082e11144cb844300ce04bc1e491ed0d9e47c63e787cb172e174475c880d0c4a191c8de8a050fee26744cd8d91179a47be34c87db235346a456b51ed8fa602244cb801b003e11148f5c067025e46b42e851e9a3d23ae46c889690d3a479a8f4c99d0fed479e5828ae5158e114c52251e58d3a)) (q (ReplayFast.packedGroup 6 0x442e21d843522560ebc1e1910b0c4a4a1490d87f70c7e267400a915712d200844ae8de7126d442e1e1843b225649bc8a249218a16315421a912b03ca248482dd10b0791248628586c718aa10f421d843522561a9c0f283af078645dc312800f0fee26746019285075e49a43dc921b0c7e416c00a83371241003e19d800f060d45de2858c550876365c8a2d2832435315628586a7228a315436186cb0d9245dc92291b30c7a44b2922c353060e0f4460f520f8fee26744cd8969179a4a3c8f8920d96222aa46d08a7aa3e31f7c2f48ad9232f395c56d5177a2560f240458c4f16ee174405b916ba0e61634896d16b225a2a128b5cb7301c62adc8ff8a9514ce418c55c512d951e29fc53e8a8d1506483c5314e7785b645aa70ace73239931568a2850b075e31543129177232e44b431e8e770d9a49a43fb899d18061ee458f8b9d1c2944b689686cd1e221fdc4ce899f180636048d591db95ba2c3c93e8b16a35749643dc83332335465e31286c7225a18f473bd1b51cee1fda8bbc1e50a16451462a912b0792022c35391772356121421c9197226219440a58306a3571a9c36f834f060e44c42198083019641ca8cbc6a708fa10bc6e58591016a41ca8bbd12b228a0f2404582b50a161a9c1d786c5248a0c1c19783d324c618f49384c55a2560f240458b770d4e0ebc2e880b720e6315490691970d9a45da8cbd1f90dbd31565bb85d102221b143638c4f0b1a49a4739897912fe25dc45d8b5b17561fd48378b7320d231548ed5069a0d2299a8a2c3c32256142c35381e5232e1b0c36586c9252a46ac8a2926d23e2470a936c347060e0f445cb5145878618f43238d1f22b645128d5c3470d921a9c2e880b7061649b440c91c2a32f0f0c895850b03ca0ebc94992852356465c94b86cd24d22c6431f8019002a455c2cd8972a52f2c648f8c63f20b6038c48e51cd9576473453c51978a164a4c0f2912b250a0f0c36286c7040644ac1e1921b0c7e00648cb91f0a35746ac8ad5293878644ac28583af25264a5c906d20d0d9a49a472fcb9d1cbe2afa906c6df1632121490652978d8a486c407867509b214bc00c843e9f9716847e55293a25607941e191f924db49b4949529589a6104421f526d8b1e49b42c652939e2e313c2ca5291a4060cec269830b016e1742947caff15fa2a7c5f58a70a51b44c4186528b95762a4416d8376a5132af40718a92a50f2abc0718a84a4ff2b7c5768599159d49f65668b0121262c4a938c625181649a65878acd15d63334229923f970629128e9cab70e022ae2895c08916ee44aa8dacadd15762c3c5758a9105b61504741c6891d0633328d9d21d228b43940718aad156e2aac55c9093156543965478a8115122a348498a8297372e6c4df450b8fa6142a50ec75f0ff5173e216921a8a171f2c2e7850b03ca0ebc8d98a1d079249a48a290e5101a1f041ae814b090a1b6a872c4170c4a48e48da9083234a1fdc4cd8bcd133a36444da923f24a60bdc8728a8aa28b142c50e83c9011619448a2857124fa0f2404586510ae2189415382b124720ebc20b86db189e0d742c887c101f60f44802822f21b606d43fb899d133636445e686a1156a28c458551458a1628741e486d7085a442e8858082943b142c20b83c324fe189450e863f2289287693f850b250a18941d78417244e0d1c2b891d3085a1b549388a1c9f1b3e3453f5285878649da93fd27f2507142c9338b7709fe483293fc3c30a160ebc20b926f244e0d1c93f5281933a36444b4869923cd49fe933857116ee10447ab80850daa49c605a8010a44f3ae48ec9227133a364492a8a050d322c72935cab7156a2abc5598ab90c5609da8d9d271101e31b428591b307920ad49349271054e18f440787a9090a19ac31286dd054e0ebc20b91d9136a0cbc1fb9245163e0ccc86e51b3a4e2142c0f283af082e0f0c93586250c7e006400a8d1f124625743418707236549ae2e79271101e142c7c08f5724d6174293dc33b130d49c62e7850b03ca49c41e4808b056a0a9c934926307a61ea440586250a160f240458651075e105c8ec857124f649f623e842d0b2202d4041527b9d720a9c158808b075e105c62786dd0b2203ec11781b50fee26746c8869d158e16a457d52718b9e142c0f283af082e0f0c938927724e63ae48ec8b210da649e6841915d13d149de3239275803200546e55271a4e249ce4058b96a4e3142c1d792710ae2105c05b85d116ee10447ab808501a6485a938c3c324df163c2c68f1724db03cc2308044a4d702dc6b8450b8112142a934c5cf0116021c5bb92678ba202dc2b852658ebe2c42931c48509b214e22e7c7d30b9d07860f0828aa3d3005401051e18b462b8a4b7d03112dd451600c801512ba248c13b802097d707c45a44b9d8b36169c56049b597d61fdc4ce8c030f7247822e7c7cb173a493c91e899703ca105c8f4817b0b9e492c4da8513228a1b3c30e51458b9e05ec05b91450c39497e2d28ab2936b006400a89b5088945162c683c9075e1b4c4f291f10a261e3433a9217067645128f8cf170eee0f4c19451e9973a265c0f283af082e17440c183c924be0d1c8f486cf0daa00448f88f16a3d32e744cb85d103060f240f2925f0c4a493c1d784170886111c00c80690c8e18fc28891e924b949865858b110d0646f28f4c347075e202c36887a903be) (ReplayFast.packedGroup 6 0x25dc60a8bab259e4a643fb52cba1fa486a964c3b1154d4b1655585a915654ae655e83b115514a6695b83b12571478e8f184df171e4acc76592990b1a3ae48ae9279a262477a8f1c00f23c6203c96284850ce9478e20b92c923c64b2c36991f91d7249e48ec52cb9eae4b2c22052cf957a2c4455492cd8ebe2cea965c5d100ce3dd42c7921aa5734ae455a52b7a56e2a8295cccab156d4ade5518e1f1451478e96492b9256e1b4c21b85711d72478c8aec9e90576457455d51e39786478c0698040a593110c963d1f916314b167ab84410886136496052c3956a2adc7c686830d394b062e8867702e2499a95bcf570882174403392b6a57f420c58c52bd89be4aee2e88f750b1d476655d8aa70762476295cd1f90882019c7ab84df0ba24ade7ba82230db94ad60e08a92a56717e45c7510d99561a7458781b5221a1ee2958cad9255f169457e400f8fa6003a955c75525554ab65658ae918be2c32955c75f16194aa61a98308a54f18fc28952978b1a4a5c2c852a58d861b3c22052a3855a0a9c14552a18b362c2294fca97253b16a454f529b95420ccc54552998d8e1b4c22052978c8e3c5a7afcf5f15c94a4e5878acd16262bac58b8d67250b355c6f3528382fe3c5a490cb0f14f22c4c4908aa6a4fb2a8c3808aa4801f1f3c007527185762acc936caab0b3a2aba931c91d239a491e2cd928696872aec6af8a9082970cd45a1400f829617240074daf857636ba922c5ff00d548ae56791ed8b522c0a8e9d01d23a61f6a839d2850786191c00b448d8c7a05d62e58622801f05d4353814b09be003c207842f086a123483986cb1802163448e92870b322aac0718a80a0e71f2c35384df0ba60ebc600858d24d241cc8f6927f203b357c5478d6715191236007814b0f9605d421a842f081e1a9c26f85d3075e1b1c361848d1802163480e522995ba2bac2cc8acca03b49a4736907323da343c80e8d5f133a485e53e906f167530068988351060d12361d78c010bfe01ac2e9801f0b1a0ebc934907324fe1f7c1bf82d3078612328f6caad15561664557507393122eac66690089803188c60085cb82b2056c186400f82ea1a9c0a584df0ba6172c2fc843b0ad6180c8f69217001e3abc83984630b1a470a007c43b0d4e003c6f5c6cb05762adc55e8ab315722aac6f58d66a42f17e421d92171d5e118c8eb4eaf81123aba90bcd97243547b60a585cb0ad605d42fc86a7075e1b1c361907318030aec55b8abb14ce29fc3af83371801475e2c6921aa37b2c3c58b8b01159a2c4c8a28deb9bd637028c4d1ed151d45ae5888acf15da379c58a4d01a26246222e5c1750d4e052c26f8c0d1326121c23e84850d9a1b142e585fd16a1172e26f85cb22d60564311858d07aa44b41ebd131060d0f561ea83d70cf9172e26f85cb02b2188c90180dd016a066468045cb8c3a0f0c1e285ca923b2ab40718a828b97172c8398513123a038c7c7515f85c2418a895c33f061505d63e7817482f705fc0bd80bb0101407655e8aa9162e407453d4d0f99f2300c3dc8abb14f2343c553417582ea17240a543d3a2620c3a0f0c2b522bd05d60a581750c0615ac2fc84df0ba60ebc20b83d303c21b548de8353079744c418441e187a644ac0a584df1d9605d42c68603220617e42e983af082e110400f91d704be1b44169880b0f82307c1e581e0a37b0aec55b8ab5157a1c1c82d43d38296137c76581750b1a180c2fc83af082e489c0ba91bd090a052c26f8ecb0b1a105c30185f9225615ac1d786d31d7247648ae89e92262485c1e480890eee0f4c184521789be0ebc20b9217226241e28dec14b09be3b2c0ba858d0bf2486a895c14b09be3b2c0ba858d0c06440c2fc85d3075e105c04582b524c644ac216921b237a475e91c905b238946f64058bfaa257052c0ba85f90116498c26f8ecb0b1a440c30185d3082e1104243912b078631b404383dd07ae4212895c2b5010e0f0c75c8c7717f60f4c1ee90849d5f022c1e44c77a47231dc58e8699127e26443ed8d859d5e2c0a5e9d23917a531de5848b17195e2c4a0bac7cb02e93156169911c82eb052c26f8447090e2e3c92785d3075e105c0ba818318aa00648d6863f0c8e1b3c914926098ab18942e983af18aa1b3c75c912b162a31dc92a4c558c4a0ebc62a8b0b1622469434186d314f6448c4da820f2455315615382b50116060c31285d3075e315432886670f5248e480887da98ab18941d7863d0c4605640aa89b5065e043a0bac4170296137c4cb923d249e2e3c22385d30b1a31548eb86cf1d7218748958513237a00640ba8d84a3af16342e9910b075e475c914d23920b5475e86b8b18a2ef2b648b3c59b15cd31560a584df088e105c2e98eb918aa1b3c36a912b24aa24e45bd83c3241944ae91c83af20b73ae482d4c55a47a163462a910b95be2bb42cd8b1698ab052c75c84170ba60ebc62a923920b71f6c4c789891b222eac34c91d698ab052c26f84470da6491a5e9cc15179a1f6c92a414b8f9e052a4bacb0924522c5a0a5c7d3029524865f5850b970633320f2cbd312e9052e3e5912b0a161a9c0f28c55086a10ec21e89210d86416c1e4808b01062ddc29d846324ce442c328880d02961f02885c571016a164282dc3c3001e20648e1927724dd24862858c55086a44ac0f289212216416a8a2cabb161e2c5c58991671521))) (q (q (ReplayFast.packedGroup 6 0x3c43e7800f22d60cb428391fb25930aec9628abaa3f71f3c1c08e150d8a1b1c8b5800f01e2420c196c32d0c4a18f48cb82bb15763bfe55b8a671dfe29fa8cbc33b1dc10cb621f8067252a47ec2e88f750b2a0cb4231808b040545ae1c08e150d8a003c90d880f068a066433f87a107e924ae3128678919f1d7c3448a4519a21fcc01e829d09ee05bc41f892b119e18ec1dd8c5d14d2013454040fd864a03f41965125809a2a42788c01703cb00540f24e1581e21f3c1c0800f224a4b248b58f11087a141c40891971c2a46f498187b9065e15c406b806b059e0fd407c85910b1e4c262868462a6074aac4bf89771b022eac96787f523360ec455b8aab26062aca70ace1525120aec4bf8ab715562acc02f8ab8a32f10f435391970dbd141e31e92670a0e2dda8f8c0d91ae13c468b592c90d4e4a5421f80670dbe4c7c40891db255647c48c78f1106b60fbc16492bb0c4a191c60c833312e147c61a79309060e18941bf930b13362f3492c900923e2395c57f531f8c7a4aea02fc70100bd4c7672b8aa4a6134a5495d51898e021df28b5d2c90d4e45ac21e9309255647dc58f921b232e4c74312930b18322674199896923114c769338b7709fe4bc28cbd131013545ae964843f09b24c2458c91f720120d6c0cc90850cee08b431283ed26160dfc4ce899b12d22f348b58b9d232d4c2e6dc931d156d4c2636f92c98d4e1b34955892125924b5c98591f90c4a306419783071cd94b5e31e91f8a5931b3421d84390d4e3004896492195764b24490522d83324b5a892c7cf0702003c892922d0dbe03bc111522d8d4e11f4366843923f248b4312832f2406473497ad2ab1831449607887cf001e4bd498f9309224a15c2993ccd1156d4c961978c18a613119430e9295087e13641119309254e486a984c34326123c5c8248012a6472ae40718a8ea32b1c0472b8d670ea61df43bd8147098e4652990cab701c62a3298fd2f50dbd02e605c8040a1d343a454752f587021a9c21d86cd0872480c93148c785762aca078c7cf070202245bb812701e21b142318bc1118d497e5d49068918f486c320880f219105c655e8ab30bd22ab2078c7cf01122ddc0938381001e03c421e843b0a76118c5e088c72435049e0c0812681e302245bb80f10d9a118c21f84d9118e05c28fbcabb259249a20b8cb190c921654093c1790ba103c636f80f101122ddc04386a7090a10e410388c710224c2c0938649163104b697a87f2824f1744093812d02e201ac04083f304f206ca078c0870d4e497c36691f7010203c4111525f8dbe1a9c2428439118e480c92f531d99de2ae298dc6490b194c5e0719316a6330e1498bcb3b14f94c5606b91489fdb0b8419a8fec802701040218012a6272acc3158aaea623445c021530f867a0c1a986c28107593cc67988b3aa61710ec36684392262497e48e82bb24be4732984c01501ce28f2463c641118d4c1e1ba8167024109be3c1826f0ef54c161bc837705320912110c22107d94c0e6e08ab8a603121433b52ff96922bf24eac15713a94bf657185e915a10e063e58380a5f70b8455340b5816a010265dccbb25f20ec455a8ab704ee2ae297ccaa1154609dc55243818f9e0e0297bcab516762a8297ac755154a288455c52f3839208ba818c0151a3e005c81852eb83f606ca8d2caa5151e0ccc17f5193839206ca8aec35b021538862cf8b0298ef1c44518409da18602725a8cb2f14610e068ae800f082e4bac1c085d309be4acc7658eb9255631dc5e9899b1c410e065a885552472105c2d583810caa1b5c75c92f30c4a469495587f3133a266c4cf8d91179a2f4c6c086990fba275c5278ab5160e051c1c39192a5e71214978526b83aa0c1a913c63d0b190e065a884170dae11f421b8571244e16342c886490c8e4b8c05a838103f6035c03581c9049206ca913d22724d60ec489292b925432a841068aa4a24b088c65180b52249467e625929896a33ae491e9239082e2d4497986250c7a468c95587f3133a36448cf869925414bce92792f1833219da5a8cb5123b20d0c9168b18a3b318948d191a523b21694977cafb041a2bfa976ca990b4a2a7a975c6d922bb1f3c8ae52e983223c62973c2bb15762ad45338f8d14fe0cdc5b152e5870a0de2971c591016a372a970c1f123154b7e3158c1896c71ee45b18b9ea5bb02dc186501596e6405296dc1f1154d4b6619383250082080478b52d786a204328aec7cb22b9478e1d88a98a2bb457496b91e28b0f2dec59f85870d794b5e95992d583323c62965cf17064d478e8f1915d0c7a19049598625001e105c22192cb0dba43768ec89b5065e2c7c199908321b94b4e55d8b09161e2c5c55387071442312c51449b5936a1ee495c8979182a4a62965c63f0c821b7495fc22321863c5a04ec01507020274196522d8c8e19242c889f91e2e41246e5515da3c6189400784170b924b2c243847d090a1b4c8ae91d925a248b43dc908316320cbc92c8591221a03e4794837f257e2ad455091a91d2a32a295fd2bf127224fc5d58b7b13221fdc8348cc307622a8a95fd2b719560cd453a510d8f720cbc75c8625021e0c241f483e50f521d3c3f9899d1b2233e48869240a2bb3ae42e48b2b257e4572965c5c90c4a105c22084430dba486c32384632596476496887b9065e15c4841859101f2463c79452d192f2) (ReplayFast.packedGroup 6 0x267c1978c031b02496477091ab07ae4392729c435085e189431f863d0c821f3c36f932f133a25a404e8b9da3ee40245ce89b595b62afc6f38ad0890f1f4c9538eff136a105c3e78e530da64b9c216842b090a121c207800f22622c6432485911e522cac973862525a63c4496880f9221926d677f92a70fa61f3c729800f082e26d472a50dd866a2a6272ac7cf0c4a1b7490d931f0c92006486192d319b34cf472a49b5882e1f3c312840f003e1b7416a921b0c8e192400c90c325a626d419785710b22420c07d80f926860dfc0f18cd9045e0ccc0f3912315453bfe96a92a70c7e190400c87d30f9e394c312800f082e0b3477f924f0dba4afc8b592d29dff18fc32080190c7a1f3c31284170dba430c86e4e538c4a003c353842f086a10cc36391251ca62aec5878a790576448c90192da9ca7394c90182bb1dfd44960cc880f263e190400c82cd0c7a18949a283f522620cbc8928c190ebe4022892cabb236a449453c4f298c4a4d1479493430da60d449735345901e18fc1f982cd00314d0e36e82d507da0cbc1a189b525a54d06341875321214cfe54181c114d54cf62d285a715894cee2d38a9699b32a2c5498cd915194ce628185110f514cde2cb8ada9b07360c3f9533595ca2c1c8f38ddf15f54cce5648ae715fa2c349558ddf18b9495675c92ab0fe626744cd8d91179a494c92a53318ebe29d28b5c80f22d54cbe95587f2a65b2cfc699532b80d610dc58c5329961e2c5c66c8b08a63f191c31f921aa62333bc3a98be6a5fb093c0d952c3a55634fa95ad2b514f54aee407867487030e0456d52b3908e1bd2953c7d302e14a961c991dea52b17a456c4cd999b232aa948ca35169d499e56b91cf8b362b928e4cadf233f169c5674b1f8b422ba24c6cb1f154d05c63e580f102e2110e4058c6c82e3110c078817107a6003c20b898d1eae110403384df233e463c36d835d0ae21f3c83a92bb0c92191c8188463059216448e2c0f907d941d68e290752392473a8cfc44109be420a4c6c44307a603c436a922302e210dc07886d507a60d4c898898d233e15ac881830f039e25ba8cfd08302e136e69859321133a36449618a291a73038c545444381e205c46b883d32566110c952880909b219fc4c9c1030f81110e07883d308861b6c4068e46888703c41e992b3090a264a0b8c3d301e2110c36786d502e2488c07883d3249e2e3c4c9c80d114505c607883d308861b543678445171e003c4c98417097601a469c87cf24723ae478892ab233e494c3ed81712352051c1c3869912722eac5bd8b3b1b721fd494789bb146627ec3168eb2a46f2a841d89236a33f263c4c48d9112d22eac95b8b3b20d134e61a98997082e2f747a1812703ce34149488ee1060e18941bf87cf24c2470469a9252932740d40784465a33e4c2a1e9c7cb01e21a9c232843d132615ac1e98d38a4bf355c6b35247a02a2af458a8a7b15262aa495c81f10eaa2cec1988d0ca41f0ec46868b3a9bd71d5435f4d398bf21b0c2e986c90f9e37aa1e9c35307a5264e232843d01e21b2436586c30d4e003c4c987cf0ae202f469c925f241e303493380d7019a01ac95d8dcb0c4a191c3248017058e0924145837f2556491a933c63d2581497e36486f1238534e63648819068e34e2923d0150fe626744a982bb14ce29fc54a833105fd483e81485cd0b19343e1a983d6981b14ec044850324cd264e841846581e21b24353800f1326303494a806709b21f3c6878464a3c31b2c361912c9a733b848e144658d921b2c36184651a7244b2232c6c30d921b2c2328d39a57618f48d944658d86187436491c308ca4a9c1a68327024e039c96c4d0f80ce1b2494a8c0d0d961b0c3538353060e34e41bf90351e22343c95d86252616483c4ce899f12d2360483483b12335343e5068d0e9a730d4c7708d009a1f0d4c60f83e9210a049c0864d01a06a24f2600cac917d629a249ec93d15824784568448da5fa2bb21c0cb150bd22bfa078c7cb01e2137c1c086a7091a1b143638c0d0ad617e46008abb251a0aea600c5f9251a0aec962448d81e2137c1c0848d180230342b585f90dbe34043e791bc98032c4c3aa8abb0d4e1b348e6913124062a9c1d88b3b133a343c1978306891b03c42e983810d4e003c2468c0d0dbe440c2fc881124360b3c600837f24561b7c16787df131e26444c48cf9180636045d587b9065e0fd469c92c5248e189409652478b1e037c07f822f03ce432c3e7919a9a7345a44fc931098030d6c1f7448d89be1a9c23e843b0d9a3004246858d0c4a18f415d8a67157234e453f448d891a47e2600cc010a0d38561968aac8a0f491c48e41e983d229b2078c7cb01e110fe55585a1155d0cb62cd8aae81e30e043e780f11c2a1b14363832d087e141c9814f11a41a2e0c96745079e22141c84182bb24be39ca788d1f7210639cc4bf897716b62eac8348f91199a0ec458f443f865a0e0470a86c70d8a1f3c788843f26072aec5878a79154e1d7c8fdcda11fdb2e0c59d443fa52a10fc033931f1ca6189495d4e539f22448c87c85a51ca53e4655b8a751fda2a8a788c3811c2a1b1490d87cf07023854363832d1e222aec5878a7915ba2a9c57582e11b421a242a08f909e230e0470a86c5087e1364078800f101e19d4312863f1e220b348b5d2330e9e30641978840865b0e0470a86c70d8a)) (q (ReplayFast.packedGroup 6 0x27ec5198a9718be1fcc3b18451076a208c49785a90c7546be351800e9e7729d49668a6487a72c4453d8a93243a3c4419b865506220f4c3dc4dbfa35a36fc53f8a81057616845b08a8487a725fc4bb8b5b17560f4a6dfd1ad1e761ee419b8a691c3216846df4f3ba35a0c442d5897912fe25dc5e68c1d11762d6c5d591af0576357c5188655099e3cec51583d314e93cee1c282db009a3cbc19b8ccd0fea1fdc5fc8b991cc6294c50d8f3aa35f25fc5ad8aab14ce2adc19b875f148a306462f84490c4a163455751ad9ce625fc4bb8b5b175641a48d68a8d14fa368453151ad9f221d7c6668b3b009a29926d2d015161e29e45488aa715760cc46d081f1076236928d5c3851951468e95587f49b8318945898b0f19de26744cf89691b023702896c8470de5442e34487511ace35047ff898f132226242a2854712d236045d58cd109da1fd41dc8b36a0eb2afc2f48ac4a0b714a43d44c7398e61fd2827c45d082937065668b13162e2c3c6f38dc115d618f45804feba20615b27d1cbcd1cad395633a83e90ced394e1a8917c9a1f00547f54cbba2062f4c66c41e5802e00640f24bd38bf649124c9c3bf1ca5233e2088b208c470e2c7d142c3908a224c16145cb801e10462fc856c87ab29c457e8da1153d0f4e4678ccc82eb066488a412797f601aa078c52f07a902765228b0e801f1f2c09380f1013a137c0ba8447001e47e436a8cbb082e1f4c3e785d31d722f4c4cd932f1326206481a912c801f03c40ba809d09be111c92789971d96049c2e9800f082e1f3c3e991f91d720f4c4ba86d90c3a48e45e992510a261f6c82d8979131e1ee46c8832f209e4a621e9c0f1013a137c0ba8447024e47e458c817501e2049c92790d682eb1f2c0ba809d09be03c465d87d307a610bc20786a7024e16343e784110c46206468786cb225910462ff85cb1ca905d6078809d02ea17f458c87d307a6049c8d141758fa60f4c217840f082203c4093809d09be174c00787cf02ea1b7c30e858d16324a4c88592ab0bfe385403582cf03320d6c1fa83ed0cde0dfc2898ca9131a413e8618ca1259505d63e780f10fa60f4c21786a7024e027400786c70ba6468c506801f003a137c0ba85ff00d646ac1bf913120ea03744c78c032452413c3dc51ab85a6203c1f9828b0ce2097c1578bfaa347103c2c6417589be05d4964516b94da2b9c54d81f1241141d63ef910a9e532b5428f8abe9e3b19c41f94eff94d607c454c4db983320fca6bad2090d7e114c564417196062bb42ce8ace81e302742fc8603024e137c20b80f11aea3b2c2c687cf0fa6468c0b840f181e202742fc812709be1b0c36786d11d9616343e98da324e103c604e812709be03c46ba8ecb0b1936be56485a915f935d621a92a68b9f0114020859281e302742fc87d30b9e03c265dc6c30d9e111a606ca6b153207c48fe4bc194ee2a940f891c093c3266c99745c99b5e2472243c3f30f760fb2232cf1d1595053670c8335253d05268468a8c825f2a4458b8abb070a4ca2093c5c9013b003c20b92a7003a007c208840f013a1f3c3e584650ba21f4c221814d0292121c09386d523f2488c4c9812f010e3ca2093c4172496049c5e086db044646ac4c9d25b235d121e2078411003a1a9c2178e551976049c5e0893c852b2acc8498aac82931f4c2e881490cee163424284d90a76493c044808b0d4e1b2c65d820313c244b20a6c44308221f4c00e8149081e105c21a842d0b1a10c42439074825f04bc05b814d00ca0a52243cc0d0ced11963e989930c4a4a9c3e7809d081e003c20b916b0116021c2438db90ca23bfc6ba86d50b2203bc91d84651e2135d620b86db1aea46ae892846524b9449691c912516293bfe353842f0866343c72ac6cb236536e631284170c7a395477f86d50c4a20345cb90351b713bfe91c84171dfd395624386a7086618f44068d0f172e4782243d16b010e022c312840f082e10d421684870ca215c42c886db1caa0d7416491c49b7348e46dc4487a2d6022c21684310a762034243867ea2d718948d591ad23aa45ac794c417236a498400f8f2904063d0c91051d58c8e192400c51b5803e1b2c101842f1e523d0c8e151ada356103c20b8435085a41d43249296a35718fc32080189aeb0d2c6ba51a3885a41d28b5c6d51279453654f85e9153144965888acf15be2c2c9a08b02a21b4a5457e50e58b462bfa794c417265e26744cd8d9112d22f349068f2924723ae48f74f29885e24f277fceb925024cba72ac37f24a9394e16683f293271f4c4c9809d0da2202c31287c1172e0d4c3e782bb156e299c8ea8a949327088404e4487932615c2110c80918d90276953800f013a121c1108e550442103c8eb4221803a10440a493010dae10443e9801d081e10cc2e88149044202248a64221829a02dc2c686df0442464489f4221868608846514487a54e02742438e531cab10b49634e5388221f4c2078e550ba2394c05b85712495395620887d30ba2103c00e86a70d8e4b2465d8e53824e2f0490d4cbb829a4b72243d2a7003a104404e8149222902763e587d3254e003c20b84871ca6027436b842d235a2c6432480190f9e476486186d8813b394c3e78625082e18fc31e86411caa10b48d184170f9e3ae436c809d1975395636b8e538f9e1894353842f086a10cc72991db24364aac9978c19133a) (ReplayFast.packedGroup 6 0xcdc52881c10f721bf44bf8bdb16b605942d28afd22ce0da62d5857911fa1d3c1b448fd901e14dc31e8bfb17a619d21b4c7b912ee2eac4bf8b5b18321ae43fa84f702de169442740b389ae0c4475c875f0fa6101c60a8bcd108e02cc1b49266880f251c4bc899b19a21ee466681e7065e35fa059c75f1d7230545e6884701660da638391e5213e32cc66186f5267e3e341b4855d0f8902ce54580b3156a203c29b863d080e19d2467c625119714dc86b45958892386a059c75f13ae29cc5458ad715f646a489a833712fe25dc60c8b5b175618bc3b180b31999135e3e991ac8183070484f40b38fb61f7c659870d149e232c54540a18f961f4c3e791af01822c3c55d80b301421b3453c892101c62a4419d91410aae3fac58b8b0f16261c0456e8ccb09ae07a458045578ebe263c4c4896917563d8c90444d7961e2c4c380875f0d122bac4d7854107a7266c8168fa283d30cec89b411988ba0112050c7cb01822c5c3e78b0f01662c4c38087d3235e16ac36f91bd1b82076435880a1067a4c3c359912722820e8480784d70ba23dd405b83c5044502865668b0f0ebe1a2455d8a2313c647dc5538b3b1b9e26744cd85170a3625a4423809d241238e437a86f3089211340f3823b092a127c2ca81b3082a23dc02080a1001902ce3e980c115761f3c8d786c70d8a07a41e9833b228202cc88190b6816746bc3e787cb01821f4c55d86c70d8a07a41e98a7906762b34587875f0d122c5c52d8a2313c62b742ab8b010bd2233c4ce899b134625a45e68f730ec6027490487df19963edc226845103ce0dfc1c3870d107a0ca41848b4d1072206c06f80bd16663c9417481190165233e3af86890fe61fd431683af1aea251c5e68847238a1f7a2abc0c1235e1f3c3e98abb0d8e1b140f483d3159a2d848ec43d394f22a4415d804d16c249a20f4d16d1b4903063e587d30f9e46bc1e980c10d9a155c1a781d922821ac4183874b201e1374467856d03d1233e2b688ce83732aa40dc8b02919f4aac92e8f9119b22cec72a899d0c7a25a45ce455781821b341e987cb0fa61f3c8d78baf03d2233c7e4856c83d333645b08e5e818346bc3e587d307a61f3c9228557067645047f587cb0fa60f4c3e79245235e155c36f846b0182196447e81e9130745dc56c863d255d196619d9259226e49420f4c3d3235e1f3c3e987cb248a155c36f846b01821ee432c833b0e0223f431293112246079c108832503d20f1483948fd8f9e1f4c3e58557130623f46cb92709307365c0f448fd8fa61f3c4c18d9711f9260e556859b16c22aba32ccadb1d5a16945b08afe81830cec955897f12ee2d6c5d591a3265e0ebc5e1832501be079c993892f12fe36047b083b302de2d6c4bc8bcd13062d2435d86bf1436276c5888ad90f5e1ec4345868d14823ea432c8717018124be6688b0c87a71f3c3e991af0d8e1b141e9892f0676450465d52bfa2b60c9a65dccbb0ada33646df863d1cbd450603491409b7f203c65d86790cea065c29a806a9aeb0c940f386250f9e334435f8d750892163457343d38f961f4c3e785ab1b7e297c1e952a78ebe2ada94fcb0d15fa3b543bd529995722cec552529792ae267a94aca751a2a2a8a949c5f30be220e28decacd161e2c4c3aa8abb14b6288c8a291bd131e262432a8969175602746f3932f0fea3fec22883b5109d26be575846b16262c3c38086890eaa296c51189e3265e1fd47fd8cdf1e8246e431c89ef10462b7447f85412502251c4b08f73013a1dec52c89af05d217c47ff5281979a211c8e28e569c23076470886b0a30f039c02048fd93de3ab43aa87b911fa45dc4ce899f0e0225a46c0877d04223342756cead15d123f68d1932f230e23f2938cb251631461e1da83b30b5619544f791770e02498c938857f0af6461c1b68d7ca4e3290c505884e91fb2ba48e3859b13de2b6a32cc979179a3ea44bf8d811ec225dc5d587dd0fb61dec2768389098e19644d788fb11fa21144d28b4c9dcb166c55646a58d4a1cbc77252618d161ae22abc5ab25563c448f592610f722c94938899b179a4a043ee87db25262a8c54c86890aae40b2949c2e1066a29d453585570f894a0693e833514ee1c0453a5271a5564cbc8d18b3b07660ed455189fb14662a9493e8a9924c6169481f526389da13dc4b1896914894986955897912fe25dc5e688471b022eac99791a316762a8c4fd89bb14662a9493e86891cae13b48e251eb94ce2adc8f58a94a4bb2aac2d38aac975f16ac5d7925b255625e44bb8bcd17564b3c98c8b3b263a2a8a92dc7b924aa16a42d3924b0ada17e45448333153d49565408333152d492e541833315312ebe95589ff146e2af45558ab9156e29fc54a85a10e020ccc3dc8fb118322ebc28f851707720edc42752458dbe4a248d68311248a0aec4f78b6124c5491699093230e024aac4df8a3714ce29fc34483370f723ec460c897912fe2ebc5e68b5b02de395c6b38763098e232a91dc08101060cec965522985c2052a8feca6b23df169c53451e1870a0b6c1ba51db950216845424ff783de3fda8eccaeb0b3247c456e51d590be03928e2c38707120d947a98eb2a36b23c4782516da60624be49787b91f220cd45348e190b4e47c45354f91952e169c8b64f3b94ce0cd454a492f8b5625fc4bb8b5b175641a479d8f911b421d7c3448a45199a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c96091d68f3b18943698b250ada17e4859921a89af36bc0bac5f902e9111e75c8979182a260c2d587d309ae111c4bc8c150e0e3b7c5e68cc312ee2eac423875f080e333437a8365146d111e4bc8bcd156e236c16a844689af25e45e68c1509ae0d3c68e44d792f22f3455b88db1b7d111e4bb8bab12fe2d6c4bc8bcd14a6286c4ed8ab7151a24b451a844712f22f346af85d305b60e1449689db14a622ec60e85550caa135c492879d1cc604ec1978377075e21026dfc977175625fc5ad8979179a294c50d89db156e24b451a8411224e18b43178fb7169d135e31292ba888f449c316862f1ee90c7605080b30da63b6c3e780a10c4a02cc36984d70f261e548e48cd90cea2f4c2fd84470fa60c7226bc0a10f9e189405986d3001e135c6df8cd8a24f2bf44e98a4b080d135e3e991c9063b336475c86250b56195489790bb12f225fc18e8c15179a2d6c893869b1dbe28c43ee82f7156e2ab44ff8a3709ad44be1688069101e44c46a851278e0e402218ec97717562a345418a2f063a333285dce5f2167365c92d509d901e3162839ca81207f169c5414fef839209441454d5186b606641fb4b51819635424d7c15900d5268e738929081671f2c4d787930166028458486dd0b562c5c3e98abb0f9e36343128b51134646e415d91f91fdd330619881f1198126be3e589aea05b159c18049af801e02cc0508b090dba16ac58b87cf1b1a18945a887d315763fbc4d782ba9fdf2c3c8f891b90ada174c6598bcd12413636587875f14b6278c46887f3170602725a8cadd01422c2458b8b0f0e0e29e43e98abb1b1a2a445a88d209b1b278c5118a5b161e00b4553833b1c46251c4cd8cd11b1a3332016c7070d0236844a38c15179a1a5c6558b65196610742f9802c9f931da422b86b89f47079c7c8c33b06492cbe79c871d165e332a12ec25104b912ce259904e9eeb39c45a74f63802a3fba275c4eb0d713aee6268eb30fed33ee2f98cfa9aff166c5214d758676117c22e915b13f24b6268bc1ef0ed6351a65dc4cf0d3124b65e68c150e3624b47874c45807a00ec35e431d8d0225dc5d5897f16b628d43f8816f1a8e1ae401d831c81671f3c05943698b362b5a18ec4f7207d083e1c690b28167028436e8eb90166083c582831d06d231143dc832f164a35d48004c4592f230544c18b24973b17b484e4983882e345c007436994ea3ae43e5836891fb09ec85d436991fa25dc5d58ad906d22c4247ec7b9130623f48bb43698fee0ebc4bc85a515fa203c1b4832f03323c641f885fb22610da65298a1b0fe61dac8b3863d06d10c7610780a1160a02cc75c86dd0f960c72493c5a515b10c76493897912ee2eac18e49278c4a29d43dc83351546365c5ce9176863b2c443128a75124e47c457e862b15ce0c7447ec33518890c7631291f115fa18ac573897f16b623f453a831d188b365c551431d92ee2cfc4bf8b5b03e21af471e831c91fb1fc447e8b9d973a2b9a493c62515b2249c19a8aa30b36365c573492795b225fc5ad8a350c4a286c529859b15ce4abc1b4c80f0a6e2f341b486fd124e19d25b2c4230e361a6232cc4f320e1083e05980a10dba16ac3af8cbb041e26cc51586590fe626744b48a4511a21f2c53d48d18fe6266c4238bcd133a3644846909f1956330c5b484cb04e2051c2788ebb20e119663e58625145626cc53d84070f720cbc7118947148a11242bf858d14d9101e4bc897f12ee30545e68b5b1756427c6558cb31986291451a8ccd04e2132c0a38d9a841f3ae42358d7f0f960cd41978eb9041e2344519840714bd083e3af87f3224626741078d9112d2427c34e920d082e2c9432c48d1866a1d7c75c846b0b562d944a3899b148a33347b18939127e2d9c4684b65866a18942d58c15179a31145b28aa91b2e19648f891ca96cb32ac79c8cb31986132c32b8563028e2492468c4f70afe234414c8b651ea6100c22c849f11e22392468c4f7007a05bc03c884911a2239c1dd8dc108b221bc201836d0df13d8e3128cd1148a083c2bf909f15da365c9064407880e388e60a8bcd1a3935fe3e58d7e9b4b1f3451b4d7f8f7225dc5d58ccd12fe2d6c5228979182a31145e6875f231607c460c8da502de13dc42381f103de00ec03c884911a2239c1dd8dc11afe240a6e0c4f70b06101422c4da59466297c19d8d1c9aff0ba41b68a5508062d9265dc0a114e602cc65d91df164a35d689884e1001d32ee56b8cbb19a244bc8e74cc5833245e265dc94f16b622cc4bf8f1289af291427b8cd10f7225e44bb8c15183a2eac3b98cc5199a05bc14e8d9b00f22ccc7a480c511a2008c1dd8f7705b2240a059c7cb01650596007856c816702840598a2714be2c2c5888a7b24ca2a4c19b87b91832462c4bf897703de07c45ad8bab02ca2912059c0a10dba02cc26b8b05151a29d419b87b912f230744d387d3156d2ebe4708424973b18943158afd135f203c4d1c5f91f0123f660c85950d71135e26b83110aaa3ae423585ab0ebe23f438389a3128e266c4908a450fe615fc5368a511509268e60a8bcd108e479484f8c451966330c5b484cb04e2051c4e688d911c223bc02d807120e124863af89471336388c52248fd8ebe293c50b8a7315160cdc3dc8c1912fe25dc5ad8bab148a1d8c0b2cccd09ee05bc0268c6481673ae40598a5314362c145468a7515b2) (ReplayFast.packedGroup 6 0x132e2658cbaa38b1a0454551b583aa4c3a8d6c1d71e9546868f58ab90ea22ada8cac34f1c2136de3448db6a2f72a642cd8a9aa2cf0d3c1e55163859e0fb21cdc4e10ad9093e1cd824ea1170b841c2908aa21b0cdc4d350f3802e0064491507da21a2c4282fc1970cf53f7e1ad83f49e270d54187822b021d3b0607480409c432d6c6c087591a8e0a443be4dfd8a82318a69bc2ab03620822631ce971d812c761428281045d27e654189a38b362a124b7c5a515b5139e55985a51559125e06a8dfc813b1f2c04e44079b2e3a6477086470c92027a050d0f32205027604e80a112ea101c2738b1d080e02842738afb013a25d436b86d913462a2c24b87b92536012c68180ef1b2e06342c88a3d0c8e006400a89f8892f2c2c5838755142e293c4eb820b12f225fc4bb8bcd1b022eac4e08e710fe6417c3fa86250c5e0ebc24b90b105262a848c4834312de2c148fc84b2892f01e471884969347101c05084e715f602744ba85a5090a2b5a273c407013a02844ba84e713460834710913293472bfc2cf8ae889cf028404e86d90dae25d420384e7134608345498c630f720ccc5548d9701de191c3248a3d1a3d318e050809d0db21b5c4ba840709ce268c69b846b0c4a365c1068a2714be2c0c5498aa90d021d54316862f06660b648c587b903ee25e44bf884916b6239c61b8dc11205268e57f8a8f162a012c4d191b50f720ccc5528d9701de340c0bb86470b2228f400a845d13f3005c02249a3943e277c52b86250c5a18bc6cb8aa506661ee44bc897f12ee2f344968b5b175635344d14697890a2b6a273d167090b2c94841917b23bd101e04e80a112ea1b5c36c85ab0caa101c4eb8a4f160e2c2c3aa84e715ca12143f9899b0d2e267a242c4070142027436c86d712ea139c2424697979a36041b48555232a1f3c582448583321894572859b15ae17e424244e7960e1d5427387f31832267467c8c030d2e2d8494d4697a3424902273cb070eaa1a5c273496f93f242d44b744e7951615e450b8a4f0caa16ac1ad819900962d84087810d15424a6c05e80ed05b21ee47ef897706fe2eac59f87f5216205b41d7884f07da139c1648f168d2f468456b8697133a33e46018f128d2f0d3c31e8b070eaa1fd41d787d325ee16344fc845f08ba42d491d44d78ba6267c33b8d810a2a1dea223c5150ced101e04e80a112ea1b5c36c8681080e2c543aa869718c61ee422384d724a1111e58a87550d02111a34bc09d01421b5c31286970bf20664242c677090a104234bc09d080e2c543aa8681014225d436b86d90d2e1ee4928844796c22aa41998a93088e26744cf8d9112d236044c18c37186211240f391ac9c3707ec8b14697813a44d42038b150eaa297c51389e70d02028436c820b12f225fc4bb8b5b175630dc618844909ee386c89985410c72115434b87f512060a740d2907c8d2f1a5c59b51ad869e0664025810f0916035428a85310f0601ac15c8d1a888f2cec3e98abc880f1a0404e80a112ea1b5c2038447235a135a046c08d045d111e1068681088e1ee48d691a1226615fc2bd86b9128e47c45e68903151e0bb48dec7cf24a5468696b8410888f1a042234407841a02740508975080e46d43dc8ead065e2d845528333151e46b48d087f2a36b25dc5d587cf265d101e04e820d014225d420387b91d5a0cbc5b08aa506662a3c8d691b52343266c71191a0a36b1f4c94c51ad8f9e4aaa203c09d041a277c52b840723431f3c586425784ae06ca8b9c97522db49348b3d13524b208348d05137a4ce44d42cd913282a305440a98308a26b2b6c1068adea2672ba41068aeca25f125427251278152031a862c5f925a942ee40287ef07ee064c60950b39e4a45cc409424f849e073c8994f75875e428a7aac1831ea93db616c868103820cc46d08d1d128d3cb616d8cf49db70b343b790c49d971cfc1d287ee9b7f00647b64d8da2260efc1f94d1d982a307479689029a370d3c0ea822e813b1f2c04e412f875e0ec40978aa691a3169c56348418686004e85a89f90025209e55782db15091e7655982db151104be5dd8343035502ce34e84cd0e41027605085ab013a1f3c0598b091b1a2c5a059c7cf013a028405986d30b56209c0978e95158e2c143f9899d12d2291422485a9244e2bea097c0a101661b4c04e87cf1d7204bc93291c92456135e3ce87f2825f16ac05986d3013a1f3c46880a1104e1f4c75c8841133a266c6c8896918062f344c1812f09ae32ac2378a4489af36bc31e84d6825f1ee41978cd92012347409748418fe61fdc3af92a7076236bc5b08aa2904f346c4208e95104e479a420c8d10b422b9c4e58a43108123464e18a3b159221063af87f311a248fa3cec99d1b220c723a6cee12435111e4bc8c15063b260c208417583764c12097ce5f0c7a42ea04ec0a101661b4c2d581751446296c5848acd162e1a043e78b0f0e0e1d7c18e8a910fa62aec0978a31083e10644c78991131225a44ab8bab013a1bcc3fa84f7236a127a18ec75f162e1f4c55d834f1c46251c4cd8cd10fea2cec0f383af064a2a9a0bac625014202cc369831d088e2b1c2d4817515f5111e18e862501661b4c2238acf0b5205d45814447863a1f3c05080b3088e1e74881856d001e13843a6479d81423ae431280b30da601a43ce800f1d96260c7ab86fd0f2a24fc4c887db0ba6)) (q (ReplayFast.packedGroup 6 0xb3440686cf1bea1f1c4a4876f068e422a6ced0231d1e0bac6ce82baa4cf31bc510525b802a006492d4d9d927a012c36a8e350ca206040bb8d9c926f005400c8017126d496e00b8972a47f1d4456c502398fe408c3e58c7f247e2c5a922c2cf03ae338291fc7cf18fe2b7455d82db15d61504438899d19ea26245118a5b13c62c3c1c287dd041e33347a0870f0e1a3aca91bc95710dd48ae21c806aa0471a248114ddb8a6e376a61fc533187d489e3aa8c628e2b1c540e18b7890771d9c41d43d38e020f4a819cfa920654576025915c80f7006c03d521f8c9249da878c655000d3b7e1d090f097a31de4955439d873a2f42530cedf14c13d767b08f5ca3871b248e151a98676489a161c095058540c600c9030a29f05648a7518d9a624632109c2eb04253b6e34691a88cdb19b476d47638d121d8a867c80f219d026616d8098a3ef181405f4407867e101a68dc2cf1a35315639f8c54a3d70b6c97251838686460a765c8051d95430e1e190c28cb312fc32c51e98676324a838c4bf20e1403e144900ea0570b6c2f4902b1abd33861ad8ce0a37f1cb435651a98eb207cc35d51a78eae2cca89ac62b1c594496052930498ff1f2c63f4e178dfe4242695c7ad115a14e263fc02d179631fc0168e17065e0d1c1a9835d0f7a163c2c6880b01be1124863932305761d5454a8a6703e234aa885cec903b242fe11c823505920822849c241197131fe0168c6918fd355e1a98d56a0ab07649874ec983a641526abccb71a622afa63fc02d18fe3b246ab4eb187623a0a6abce931aae1f3c758501d8eaa0ec43fa899b11762f344ce8385195217cc2f890929d63405485f8eb1203a2b545418adb15b2251466d838520fb31bc72b501d8a824aac885899b179a1f1483e901ca217336c59d8a9ea17f2acc55791ff156e18ac6c94eb1891a2a6c5428eb12355424e4e08a311072218444490929d9320340168ec8a12733e41708dd710e20dd4801896d03ee432a847c20d240d41d69778b029fdb0d4c1ae92229e2344d456b4d5786be202c6ab4e8b8f5a0aa43bb4e17805a1f0a660c4e31981355e01687c69983136c3d6431d95161bfc546402d8f9600b20dcd2ab211d00b604e81b90d9646bc01691f7063a33042b685d30f9e365c78892ab1d16038c8e98d5720d13306016831d013a06e436591f71c2e16343e784490b1e037c99192ab1d164c840718d2514ce330454a4e8b94fe298c53e8a8d245e4c5a70bc02d013a06e436586c923ee20643e791b2863b02740dc86c9235e00b418e84110f9e470a18ed1f7005a02740dc86c90d962474943831d247e34e636580e2863b166454041b9813a34e401691f71d16027469c831d0b1a11242c7802d23ee1b6c3e787451d7248e400784110ada15cc2e99103017a365c1b080fb202a436c1678e17157a2c545678f3d0371385e90c87db070a263c4a989690606385c35e431d813a34e401691f7063a3a2e36a92230822003c3e78744863b34e48fb8e8b162a2c2c5678aed0d02114c61b89471bbe305418e8b029d1734e401691f724321f3c3a28eb92472003c20893352666487c518898f12d208345748acb2556317a6e6c59d15fd34e67f6809d1a721b548fb8e8b0b1a1f3c224923920ea3ae490c9093154234041d88dcca127083456d8acb255642fa745c09d1a721b548fb87cf1d153fb67f68819013941d65858adf159e3cf485f4e8ba4fe486491c92ab20ea2c145838ac71d162b9283ad133041a44d456591bf217d3fb68fb809d1a721b543e7805f80be0e04892820d23513fae4c487e09e8749145634d39a3ee00b499192892432083469c405fa47244943ed8f4313222c1c5638afb00be2c127ecc2b1041134063aa8b06805b00b468091af0ada0274680802d235e440c1a991409e5346bc8a08fea9a0300b48fb87cf0e8a003c5924295802e47a2016c09d005a1b2c3e782951a023c4214ac7cf013a00b436586c923ee340481a92ab211e0a544e18a3b157e2aac5649075152e1c04170910a852b4aac8478fd9052a1c049558f2921262a7c7f6928e9e532a647948dcea11f2c3453b8aa5245e4a62680cd971a013f668f58ad89a03027401686c91a013a2e3448de7128e2d6c5e68847133e395c7ec86f4996f2b542ce8ad0805b47dc04e8e8b005a2c545858adf0eaa423c36a8acf0f9e48e465b508f805a2c2c8fb8b151d161d5455e8a7b0b1e163406f8449186a253c4598d9724562aa2016ce8b013a47dc90c802d160e2b5c84786d5158e1f3c5829093206a2bea847d1f70db61f3c2c792370b1a03d46ba402da3ee027401686d50f9e48e481a8f43841a44d4565908f15fd00b68fb87cf1e86083458689df143e295c56d8a77005a2a927a1d1f70f9e3d0c04e4e8b9d1640d404e44e989d21f6a745ce8b1d2543ce00a90f29d1747dc7454f43868208347a18b0c9d173a2c8999135041a469a922c59915c949060d68042a47f1664555523b8b2e2b02915c1f12195489e8ad92d8a3ef027440591f6a3f316345764f439c46251c4cd8cd1199a079c1d78f42a3ef31b404e51eb8b462bf265bccb7217d422e5568ad915322b5c5358a830e0e422a8f1d1e31559479e3af8ac8a3cb1b3c49e51d984fe0a141f951d786622a428e7c1d705153d667ac8aea884b109428e8784a393076c3584cbb83b21aca526c7511499) (ReplayFast.packedGroup 6 0x173a191c35b0096036406580d501f2322c05a8323091e116c22e8f1701ee49de16492769917007c0e58ec91916005c9c0845f19d50c8e05a842b226201ac1678322a71344c48b1806a86474e1c11b83ed064608229c3c08b010e0b2411b809f07d94e161ad804b1c4a1244247819309b24e0e898917100d511a6104808b010e11a29c0c04101ee4dfe0e581fd046911a6234801d01ed4df660a909f03761dcc5e686831966330c26582f1071a240c41e8f0b12494dee28285110cf94de6053814316894dde21d89fca6eb056c2b850ff81b60d6487f810ea6e7155402f40999576026454841639562189c559416182c6058418c53718b522b2a9a6d34d15b94dbe141828907e54db60ed86ac852b006414a536b82424c129b4c88f04854d9e386870f1079257600c8015002e25729b2c0490ef52ff638b8bfca6c71684555536180920b0444e88fe9fbf06347ef535f908e1bda949cfa9252640ca9a9c75926a54d760f8821aa6b733840d68208a6b32a6c1998a84a6af2a941998a8ea6ab04841bc425b84f6096a9a9c1f71a8d4d4638282bf0ef94d3e2cd8a0aa69b2b342108b08a6972db40eb806a82a70fbc1fa911322620a240a983aca6932bf457d8a890e6a29c29a3c2d30f49161e7c585871271040e1f9810307dd4d160258232a6871d1c6bc527f8692012c93f4ff5945e3fd4515534180963f3a99eca7b0e2229da99acc3516151abe36686aea6672c446db8b14a653075c1184e1386b6384a993cb15151e0e1455c531f8572462298ec84723512dbe4e68b6f20e10f8e1f183e921094c660ed8f4aa62f1ecc1bb530f85a2075411c530d83a21ab2981c0d9061d43ee1aa90faa6030fc498683f4a5cf2c2c5498a5114f54b961ca82c707d94b765878b090e0e2c5a96dcd9117e94b660aa8570a5af1d446f652d3819a15ca050d08301b20d640508359164a003c3e152d1926e16746df52cf9f421dea727cab91c9e2a9270bc6831c2d4b3626d853c9a87350c3f952cb8ea62daa91fd23f15b54b263a986ff0d06477637992970fe9382636a83611c1131fe88983f08a431d3c843405f80be148431e87d318fd46ce297867ca3531a2437a4fed83e23432703ce430e8d37760cb867e98030dfc3e3cddd0fed148602f87b70fa61f1c81a852097032ad455c820d157919263809310880f0b1c6c6407b86be4772030c541178d017e03087d318fe18943e7805f212a01ec3e58f1120ea48e47f68dff080e4b222e6ce07082901ee845805f88861f3c03d87cb00bd01ee3e987cf18fe18943e5807b1472300203dc7cb0f9e01843e98c7f0c92191c1a392cb00f646cc8d48b810b161f0c2e691af08294b2e1a38e48a59330342f4919ba5861f6a606ca7b155207c48dd4c01a65e26744cf89691b024a3c906919b180230325a7c9db1436294c5a752c793ae285c5278b4ea583138c3a552af841208da950c0ef069a4794770527f859649de0ff8236a4e31c1c546526981ea3c5a930c7470d55496e248848f09b214f2905c55b05fd370e2d18aca97bb168c563440781de0d343e18dc3080d2e065ee8b80880f101c077834d00f6482a5eec09f17b930066008bc0a43f191c3248017243d142e2858a44863b0c74547522795422a8c37f8aa49803168c60051ff8b462a5a643c0ef190d479604f832880870104021832880c31edc3e980609a1b34343fa45e78bce1f7a899c3af21d91efe40587bea1170d7c698506785ca206a82ec7391bd1408e03380650e953eb603281db16d93e9682e90670612076c06a806a9f131ac400786ac9e87402c49e4e9388aa4982747c44909113a361fb82a707e13a168998ae493ab4a845544521950a2a0c4ea85990a422a024eacc7f0c7e190454589d5151e08347c44d578d963e92030c061163133a61708e84971b1b3487d448d860e076c729406199d23a343e58b8d1d2631fc3e58625091a355c030893c9aaf355c3e5859720e9355e3e58d571e211236574848d0eaa35043808fac971b47945c64d9d86ae3922674c5ab05d6408c31287c715ba2bac4f18a5b1576150416d8d9d0c8218fc687809d1d1e1a043448b09161e33a458b83851d762c4c3aa901d01c61fcc55382c9068626744cd81ff0462254c5e681b523fe2d0a75dc80f059a1c943b787a49d1f027416d8aeb1eb225544c787cb0c8218fc68785410c4a2c5c747922716253a3e1c285411d2e1664566899b128e288c52d89e3101e0b3429b8df50f5a1d3c3b786fd0ff62c3c3f086f50be217cc11e8fc91d65367658c87c7a046367475d87c70d121f3c55b47c78c7e19043e582eb0f8e496c8458f431d1e038a7a1c6811e85496e40682eb13aa423a8ffc56506053aee8118d9d0c7e19043128ebb23fe0bac4ea8ab90eaa1fcc40c899d16e621c275dc7cb05b6408c6ce863f0c82189417587c71d762bb42a089031336275479e87fb10324ae275dc2eb0c8218fc31287c7101a422c75d8bcb211e496c57286cb250d496e2a08599244e2b2a847cde101c53aee16d908f19ea240c4c4899b1abe083c5188d4d0be21c4450f89df14ae3aea845c2eb13ab20345e5819906be42543688a0d210a043c08680e71e2e037416683c313a91f1e92d8adf0f8e3c4448e8e8f8d962f2a3e3c7c715ae1b0c5e547c7859a203434987c7179606641af86d107ea28341e190848f8f))) (q (q (ReplayFast.packedGroup 6 0x34c45db9030832b005c00c8015007e3c5c4b9924f22ae165c6df8c9506be0082083c0d7032a041a0f2c5311431008600b80150032372c6879059002e005400c8b630042011401f8f1722ae07944f8859b12e6248c7c787b9248206644bc897f1ec604340838c15183a2d6c1a280bd01ae25c484082d909160c0429881b5038201ac8798f4b17d62572491c019002e005484180d90ba618342b98d1f08762cc44915081882e10ec49181c12101490600c8017002a00fc78b8c9713e14166197801700320054022803f1e2e04342c8905896c7343c00b8019002a2d8c4b9859b24d52d8e9208d0f0032005c00a8b631b9627c25b1c01700320054022803f16c649d46e581e4a4eb14dc245526b9b96455a5b1cb63002e006400a803f1e2e15ac0cc810696c7105c00c8017002a420c7c7924f03ca1b1436989231ec60cdc0e08b62a49f005c93a52419a1e005c00c8015008a3c5c920859103c94906687801700320054022803f1e2e124429b859113e1360e31887551b0548f63e88b10a457114c6ef8c36a3cb15cc26f8570a3a3136426f867a9c67182c719517386fe13ba8a6d14b07d9442e4008ff2a1ff126c3b086f29bc320346f050bfa35e104284cd09918b93fce87f80a1164a420c26f861e9f3f3e7c7f9500580ca187a73cc62715f139465718aed0bb22b826fbd14d155136666fb8d9915a1387e70f8aa89c8f2bc457c870715e537de6cc8df69c6f0d34704cd971dc203bc595850d1ba647926f4c1f108a21d5c35f4d1b8fb61f7c26181392211342e54f8627153933f655c8c3715692e164008e46932f49ac035496b970a163a399c71319f9194673c8d288c3b076c03545cf8e6e35e22e6c44d08a22cd21fdc3fb08b1144e6c88d4889731ccc56e44699a322bfa1f5ce5115f22c0c2ea8ade87c71a44481421f87c61f8c565821f0b322b6a10fc34d200a2e5c6b087c3043e37121f1c34d07c6006c00f9337200a2e5c06c830b248237121f1c693069a261c06c933687af401406c87ed07560c8e21b857681d34914915409b80d62f546f4404186b6012c9ad8236805f01041ad804b0216325c9c48e1301b2032c0c6809b064603a41eb802f1c6e3f3c247925b09b24c3c035402f8082012c1ad810b0196026c709818d064603a41eb80d9192e38dc0208e1300960d6c08580cb192e4e2406c802f01360c8c0c680e907ae011400c8a3d1f9e42fc88581d500d614cc99543d78b2611742e7432381360104641808b0082384c0c6835b00960c8c36a91291bc20f8c1f591d1255d0c8e020804b06b6042c06c8c971631026e017804100960d6c08580d9192e026c71a86cd0da61b548b94119841a2bd204dc0411c260634025835b0216032c64b865101d2046402580411c26063464b809a81d3072c70d801681371644328402f8082384c0c6804b06b6042c0659389192e0e8c234802f06460f5c074806b03aa026a1ebc45d08b61942191c3230082012c1ad810b01960364234802f1c26063422d80190592117464b83d7013e382458c43d78082384c025835b0216032c06c8469005e063422d8019059211741d18c970206200458c432380960d6c020810b019603649c48469005e325c2c980e900d607541678e3719c103a6215848f09161b4c2e6404192d603a41eb8469008211742c683230daa02744b5938907ae03a4234804108ba0e8c07680ef009612e478b864f0592201c6a844b98116140c104848b1a3610ac03543d79a160f5c4b580ed01d24e24077835b009612e416482b1045e346c0e5806b008210ac255904e89731f441e443d79a160c8c36a896b0d9a121407680e90da60d6c0258745097201041eb81cb249e48f44cb8e1b1e2e3c444ba861d0a26190c71d44b9a71225ac077848506461b5404e86cd0096007c22e84b9091610ac898806b03aa346c9518208a7130d6c06a91018326389225cd24f082a134427f84b89a1725ac07680e906b6012c68583d708ba122c88084d1082947ce5898b49161d44061ad91011c4a064c9c1510186b6035407c938887af01040e58e1b1e2e117c245852507ad342e4b580ed01de03a41ad804b1a1603e40c991011e2e4e0c21580410396386a880c08b2202007c21582091a3601aa685c96b090a0c8c366923d0daa03b4369835b0096389406a9389085602d40e58e1b1e2e3c444ba8d0b1c77169483a4d0b8c86342a4b5c04b06b60c8c8f991671c76035407c896b0daa1b4c366938a92d70e8c2349201016a0754113806b07da10ac8ad845b12d54e0622d848a9c77459c19186d506b638ec71251f3a3e6459e06c85732106137c8b351f386461b541ad804b23e638ec84251f386461b5436686d306b6012c0bf818d1c4a03549c48069270211fc8f98b191b8e4e2e7888975270b166c74251f3830247ca9c0c17f27121b549c080b50856122c2988b18a70305fc9c481810daa1b3400f8d0b163136662a1854115c1342e298848b171e19da234c1cb0746026a191c35b00960c8c04480ed01d606348858d9908d2007c685532b9e2241d4645c5971d0911a6191835b031a389402580d5011203b47e780eb217e075403585311b322ed458c432386b6012c1918e25270a06640c98bb508d23c5c22f845b0a024e04249801b01ce42fc0ea932a88d34e141ad804b0592338411b81cb03fe11a4074845d0b16) (ReplayFast.packedGroup 6 0x18a646c88e111122114409805b16e218a41eac551207500b602f87c3235e15b42e987cb217e1b0c6988e491e520f543e9802d2386189490f83c322d2079c43591d3237521ae36192c287ab017c8d7856d0ba61b0c3e5886b15fe2c0c57e925f07a921ae36192ab00be46bc2b6910304c215cc05e85d30f962f045868a5313b62c4453a8ed515462a3419881f105b2179c68684e9071a0ee41db8717169e2084316886b031630a25e0c5d30d862f045ad899f265e18949dfc7d300592f0695587cb241a291422493bf17824f06380919aa77f1894315858d22d53ca602f8f290f854cce0ed8306a53f1b6c007c05f0f961d1460886d5001e1f2c208907524724ccc84c8e850ada174c3ed898f132226244b48d81175648e4955929f277b38b42ca8a44a1333ae49559099261d4cce3e5907524723ae458587cb0aaa16ac99993bd23954cce58a92651622346413b899d1336267c4b488471b0213ac99953bd8f962c549328b110aaa16ac31292630b1a112461b8c67128e25a4423896326674ccc3bd851f16dd2c9e54f862b15350d5e1ab8b26a777298c8318a8ca7730ec480953b795f62bf437f8afe9ff32a3c7fc8a8aa3332bfc57e8a8914e2466454f53b595ea4ece3138bc0a223126c888489185b622429d8c611177536ee6dd8014a2af455c56953af9586150c55f53ad95e2150c56b53ab94de150c535461b80d2019430d8ecaa753448c57347fd8ffa31b29d3c7cd1569450e785883ca27702240438776a0fb299c16d8a62817702ec0404f879f0e2a2a50ec3b11439417615982a50f493fe65408ff9150523d62798243111e23d403c86350cb1337666e89629f7b066440783f693931b1482e427984f2272415d8a66939309e45388e6d065e0ef47de45b1979a24043ef85c106fe04441be43e78f4e0f9c3d1428194ea1c1c539427994c60cbc7368281100e29ec4078a7701c6299c4e48ee114da0664073837f0fa61f445378a7520fa414a073c3ed2286019413c837d0fa6328489d80e702610a060cc8a630b6227241fa83f113920a048a1d13d064927261de80e314cd16c60cc9181139216c487782d307ee0fd480783c5002a14bc99c867c8b6306644e490d30b6229aa869d0d31b8d16c60cc91812286005429789c90ba6298c53d85b107e20ebc1de8a671abe26245d587f7274b189486b45b194f606648c09143002a14bc4e485d306fe403c2d883af079a14849195143878a16c677085b0939306648c089c9002a03ac0cc8f192285434e1d290d2a3030b348c053a3833220141a883a307ee3b7c1698c131b8e4e7a664c60d19914e863a98dcea04b0dec81285c4a73f0e8c9cec8070fdd4e6e3158a84a7332e0c68a5019a03216fa9cbc6ab086601aa676c6cb19d9033e06780809b5720046d5539587e20fdc15382d6a727353c3f9539184761bea812c8f9117d1dbe3b6876f00291d5e81287da89d71d5c275877a8837205c20d8b4c997f0b8465f538f830600529c6c343185d4e2e26f8572a6eb035c9ba538986be1f0a9adc681083a108c01589690a8630c43aa8c3710e231143f981a51336267c48088471b023b342df8f61015e13c440d888d11e6128437f931116d632b45b853378f9a2aca995c5a3261f2b2c567820d158d4b367c189669f9f4b347e752e18eaa259a968c6271a8103460688080a55f1f44997527588d6082c5068f2b06a6307c93a8651153d49d64b4846b041628340f88d150d7e1ebc1a98bb7183e2434885805f07d62b5493a80bd08de15a293acc1f06a646341f48308a4d71dac1d987f4a3272a7c5108ab2a0bf203c82f41158f9e045437d4ee78d163b9a594c43b0d5d010e0e48043232511062208b290101454e8779152a4b71ab435581db087a01aa927c0db0c1e15c2920c4dd0e91455e3138ad4a1eb189c56250f395f6189c5784c39987215a2868c181210942061e08014844f089c1fb505980d6186c1678d50a08b201c0c890d107e140c63a98b12932f0d3c7159131132d3f865058a4313962bb45578ae912122b827c7d11307820fca7b1c63115f13d2e0f88dbc9e2f201c5dd83f09e0f350c58b4e9b84f20b5a702caa525c229da6facaaf05c22a6a6e5cdcb144116165d58b3f144216147614dcb9e0e3b0a010c04b004136fe36290ea9a1f03647ed4c958a863ffa5f5c57309be056c30f4be9a1062c9426f90f496bb36845ae8232804706ec004802305fa050c74e4bc7807200ec69989fa85431fcc15087f696c70d441d183f094330d6c5f449f18d9a310a4b9c51f0bb213a24aec549178d02164b38a9a81070d4c5db4081810a020c0408014926f38d492d48fd91fa0c1a491c71116ad123e56386ff15910e4638687da852b0c0417e814304ea0e42119c3351d350656626876909ee1afa03dc7b105ba0b7c40d8a5510921dac35d404592ee2cfc0f8833512fe2d6c35d87b106360c5c0b5868b0d7e3dcc5ed85a101c229644098fe11fed010e13c8232807f35742e98d22804314dc369849080330b543698df4802f13a47028cae802b006400b8015004200fc1a68042807f011414a8015002e00640108dcb22ae00fc84a807b25a101164ae8045126e006400b80151b96455c2ce8dbf101a0082022c779032a008400b8019002a011401f892312ba1eec247925b208a10ec818495d98da0082491c7790042)) (q (ReplayFast.packedGroup 6 0xcac1008087040606b44b592508403456c1958cb11a3e0804152898702061ea42999130a2b70f0c1e2801498af456c8cb452d9722315c2968e991906079c31291ba8a5b48e493992dd231a14b262bcb9101de315a296caed247214b4197927325ba2c4437e87a30f52027472386312246079c19583cd2002494262bcaed247214b4197927325ba1bf48c687a918ae079c19283cd2002490a8c6c511198a361262bd2390a5a2c4437e87a3013a391c318912297232b3c506923924e64b745c88cf723d92e4691c9273159e2e4496e4c4da4e22a2a155c80f22620fc41f7819704b70b4c035417987260e7419d83bd185e0c9405c837d055606c412d8c56817302e40bc801a817302e40bc8130806731343b48032a2cb0ccc8a1c2d902d943fe3b48ba09a5f06644078a1897db34bc4a148698c6e2fb20c5c3af232d05860c581610de22aca243c5d3179d062e1af8bb7157a485490c416193da0584556835f0b4634c4555416195720d7c4df8a3721fe34c45338aab141a49b43aa851f0c9a121c55e8a7f22522ac431385d912e61fcc6148d430e2e1c644ce8187027e2d3467c8d2910d22a5480a818b06620582894c7cf005943fe1af89491c9248643268abc9a4f028402f47af83761ebc2364c9f8332349a39fce991b2e07fc421472785aa14dc36980190f5a1c9c39b873f1826327c82f81970a223d541f982b5002943964969290a03f0b7c06183008f5f1ebc3d98d1ca027396492d4f5d81ae2f54355843d086a3d740354feda1de15b27f1ca31203e47827edcfdb0c1a035c5ec8bd522a63d7698680cc9e8715c45ec80cc9bf31c043a989728a0314ec2808df89e2736dc2d787da9e131d4c94044eb8d0213aa763c02726f13a8e3db804c825f1ff40974123a53e0272069c68921fd0206069808081e7048c04040dd81e60202064c0c90101033606680808197032c040401d803a0372098c01d0261006e00d813081ef006c07b4dad94de177c5354d0b9a9e3352644c60f017d320606b860f19012cb60258b2c930b39e46164771844a2a220a9ca3902a5058e54380e31561054e72c815302c60d1c4fe86a30f85058e0a9900b02c51a963e88ab082c728340a98e591032064c6948f4282a7422c0a9872d0d4a396439787250dfa058c3b889850eaa008a4c2c80d18e6174c5de416382a61cb4352872502c61dc65498aa914f63cf475141638e4a054c3e786a50dfa0aec0b187f7133a266c4cf8cf9179a36043b88a89153e29c416c8ec68ee32d5c57a8dad1585058e3e787d102c51726281867882a71c948458985075e1a943988e590e5e1cb437e802303260d7c3b885c902a60fc415c837f206e4a222e4c80d0b911dc61af911307da0b5c151837d0ee246324c2cdcd0e5a1f3c3528e59026a1cbc39286fd1e121f449238985132226246c08bab025a342c0b787f119120ec494c8f9d137e27fc7ae8ab29e1320343078bbd832e2ef26acc96708a63562751c2d906623fb26e6c6c921d53226538862714dd1a961a986a50f8511061fb844107e130061d783f0896710bc25942bd9ff60af45f3412982520202067cec9019e0c225f1c3af180115763d787db0aba1a625a8c06517aa075c5f146db89c60fc41f78155050601aa220c2a722950d5e011859f1625008e10f8adb00462b2c37890e4845b190c6cb421f98da11041168357043e4e243dd86f126462bfc3e8802d2769110651c822c86af03642b980230ce6110406c83591ac240041ab81d5010210c49ba806a8883006c00e92d316a2420c0ec84df088119ce50684878ce6307a10fc6db043e2c94547421f8db632245748b97090e03bc1a687c3062230bc10f8ab90d96001a644c2eb069a1f0c5cb8579101a471c11686cb235e4c8a36dc0230db62ba45cb8acb101a37324b5c0d922551b6e077896a8d2f3a8c4ce4487a2ca365a116cb0700460d7c3268b1527121b6c34b806501ae064c2b8810f0ba61814877815b045a2bd457f8f13090e189c54783af0fee404c4cd9219179a32cc76a469780461b6c1af869701b24e0c9c590828d2f087c58a80230de22bfc34b8c891da71f3c57a4c898de22bfc54793b919111a5e58a929f24724aac57a82258bb24b4210fcaa510322bfc5cb80230db60d7c7698ae901de1944112832880470d7c0118af500be34c4050821f154a20648948bb70fa6488a10fc02315ea017c1af8d31160e0284547821f0d2e3bf616c868106623bf210fc02315ea017c0508a8f05b20d7c6988b0708d6295c50f821f0d2f1f8c53b421f9336251c455888103e20cc47848d17032a05b47f1402398da0d7c0118d31160d008e4008b15101a2bfc2ec8697043e2a9416c8a57143e277c34087e314ee0cc40e089db07160e347948c15179a30744818d1d13ba008c8a14f2983e222044558947133608540b68d17032a0b0a784c1f106623c2234bc35f151e00bc10f8aa50b5634c45db9035160e2c5457f86810c4e4ed434b8c898fa2486234bcce90a861a5a10fc35f20162c1c7948a8f172e1f8c40c8aff043e2ba40778e991dc200441e88c889e53402c89482eb06be2edc58a8f2915d218c440c9221235f0ef419281e70fa24702794c35f176e03bc61792249dab1f445864ce381ae15da624c5490d062f0616c81c119c519ce1ac9083221619cc6a249db98920bf2435c3a107d9) (ReplayFast.packedGroup 6 0x2f341c282db1a9e291c51887df0dfa174c2b88d7f817a0c0c0da8f889a9f2f3451886fd1fa6174c2ec8a4b1b6235fc52b8095012e0cdc1998a2b14661d546a79243148536c66bf8337066628ac51986c705aa203c64f88ad22b535fe4328a3f183a39f2432cbcd1abe15542ef8a4710ca017c52d48658bbe291c2f48a4b183a0e1416d88650a82157c52182ff16c20ccc519486585b60e142ef8a470bd2292c60e886501860bfc1998a3316c235fa432c2db12062f34518806f00da013c45d8db110ca2234090896d23d536c616d890313d626ac6d841a18d2a06829e5c5e51ab94f26166880f03323ef41fa900f03c14f1e03480650c414f165a684c3099a26a42b453c39d32279477053b58f9e003a9d6c38326094e2e04e8492a28f451c7604ba5974a1e1285bc30d216d1aa63f786a901b62f529bfc45909e213dc2df52a985ce33d28cdc0cd0ae540368ad89b89a3f1c3468f4f7b850a055c0354ebf841a2be2053d0352116017c3268f1120ea0fac879919b0dc2029c011805f05d608345278af114e6285c4eb93ad0eaa350c3f9837f133a266c4cf92a9121a25a45e689011b0202f47b98bfd0b8216fc7ce85691a360ff474f41bf8b821c443ed89891756263c48687f30fee0a843ad8167166623c40df84bf083a12820dfccaf0ad202947bd40a793ce29ec5858b1515f23cf44c285430d0226744cd899f1b2224344b4887126b624046c08ebf266a3dcc2b485c10b7e3d1c0df840309e2029c806519ba116017c32690f307d641d4788923923362c2c58a8b1115f2261413b935b133943ce83a90f326fe083473c537f95ea189c57f4c6f98de426a9bccd6715cd4b6e29884390925252e4a58ad0a5a7248c96d898ea5a303645ef4f6f83e20cc40e08efd1edd4b2e98a9152a5871f440b052a183223e3a94fc80d0575353e6a78782a533022c0438652a523174c7cc5283928e31721ebc3d7183d4a065e88022994f2e044ea87b9194e25da67ec97f12ee2d6c5d58b3b19f949c654f8e0f167549b62d08acaa4bf490c5744b1da2b600548b181ff1639490e0778c271b2e28f43218014a44b0e8c90fc441060d2f7e18581db17be0c22892c0c70012449290ad2e1170630c28e0c4a10b7d0ea63ad863318310c366e483a91b92076c8e0830ca3a710d435851c19b92076c30b8bd50ad61ac28d7cb1525962c428d3c5e510791d663ac91a6a1ab0ad49414e6f8fc216cc3794e1f994a14ea4dac9b515b1353e6a789669077263c4ce8e691075121e60a8bcd0d32121c3ed4ddb933644d2681c04b26fe14dc6ed8493081e032c8c3810a984f1914613429f8d7a0a7c35c4c7d867e4002383cd97069a03bc5958a0d021a14340bb92a08a5b0aec3e9816089eb1f5c8e984f51b121c1c2d4852c989b03340854b9188ba10b46204a05809631f2383ce6f235e1f5c27a8d89140a1c1c3dc85a504022e443698485009631341998e1f18fb365c681927f1c6a05dc00a470788d613d46c48eb918fa48544bc897f12ee2f345ad8bab188a24643838b05149e1c3c7168cd1199a2914317829d1b36208c7db88e918ca370418ac31512051c1e27a8d890fae24645e68e6f235e31f42d28b91090a313473891c11cce39a43838da91c3d39be27a859f1b112efe40782d5177d347e3878e2d199a366c5224bbf8a6e4352371c5e51cdd13d6502880f0fae066427a8b91177e33147be8dd921ae01a416985d30a5e347c50c8d5122b60dfc8988e1f0dc6357268fc7b7140a1bf43eb82010dba35743d291ed06fe0ad41f94bbf8dfa281440781990c4a13d45c887b70fae2efc1008c190e9e347c33f8e4797f643ba68fc80f0a6a14dc29786dd141a1e9416982cd00d600540c08106977f1f5c37e8a05101e066431282d514324ce46a883af22b6060c3fb8e1f002a26740f08c030a6a1ee489886e38666313227ad2250c4a0664502880f0fae490c723921f09ea26244bb84ef0f720dfc1978bbf040113d62a185df242a28143eb8bab11aa1fcc3fb82a11d9a16fc3a7816709ea006468f82010dc5490e31e859b235d4896502880f198a487e2d3852c9efb43bc6ec47918322203c3c885351f1d1b8e02785e51aba04e42e185c1081213d437184a114363df2383cab70e0e2ad290ac71b0e1a2c125f8c99721860d0c5e190b501ea037400a846108622fc28f6c7a5115a1dda8e9d2dd06be1f5c96e92151409463616990eea08f0d4489880d5208e0fc21f1c2e307c5416e26d85389b1347b457d4d1f9a3e2c1438e8b4e9a3f1c3c38392c6850344c41e6905a8403347c1008281231a4b7419a8e1f065e48e437e91d3232e3a644f281ad1b123a648cb89e5035a315c077921f079a0c1a90fc8ad2672320c36e51d38402474c8d751ed8e0e2bf28e9c32f0402347c8c692dd05020cd470f85a10b36167c2968b9112d6400406c837f073e44c46828437064a15dc1d785d321de3de484351c3886e15ca8e0c7070e3a294c87251af95ce1c1c572518d9a3e368c91c4d1f840248e41408c4d066e4b744058c7497232b643838ad68a5b2b243838ac684030cbc91c8a7b04022a4c19b921525b9080653d92390402387c19a8da325b90806197923924e64b74100880f0a5a0f4480092588a5b465c6c24201a4720cbc93992dd0dfa2e442968c57040203ac68f918103323612100d15b18ae)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x14481404d814a00a45e68a31070a1f7c267827310ca000c0398821116e216c1108c1d05b60ec40268c7706720bfc481855f224d01ce1108063162622ec60e83850fae0b6c1758363026a17bc09d8e6316020ddc197880f03320ebc9804003814a06d411088bb183a2f341c282db05d61f7c05180030bde179409d8e6302220ddc1978279075e0b5442b8a5315de02747708ce11641000e5e68a31070a1f7c26780a504e600a443288bb05b6208441e8e6110ce21dc4478145000e082c63b890300061e1c0028009033e0dd41bc83b5024100160528bcd146209cc1c287df099e21940148e61111e20f443b882110ce22ec16d81c519864c14058812100ea059c7e94003800601cc0028a13038a2e8c661936a828b02940148bcd14620e143ef84cf04e6219441088671072028c45d82db05d619544078199022231dc3d5890304f228641d791e12426067c05885b5124a04840398f2481472f3451883850fbe133c052802900c6219460e82db05d6287c109878715ea028c57f81450aaa083c3d58c7705f2240c8d28b61240d05160318aff15ea287c1b182eb26462f3451883850fbe133c05282730dfa00a443288bb183a0b6c56d8925028a04ec8d291eb24be067c1ab8b071afe35c21abc273005222ec5e68cc30d2a4c14481888f0a9a152c40f40a380c6084c50f878715ea2f3451883850fbe133c05282730052219416d80a31ce220f463b890306ae1a4c8de435790ee09cc0e2800900160d5c42847ab85b621940528029179a0e143ef8a31099e31dc48182730caa307417f855f124a1e1c7548a06822302945e68a3104e60e143ef84cf0052018c43288bb183a0b6c8868ea3066e484c17f8e630e3e22d42af81108f0f02945e68a3104e60e143ef84cf005221946a791a6870306640548fbc822316d449240a98a5e22b43d588df201e1e1a052cc1d05b60e14181802700c6219445d8bcd14621f7c267814507021a4c054811110421c7c433885b12061ba41ba837902ce02944d58120916b2f34518822111760b6c481804d0dd24782088cc1d05b60e141818bcd0fbe1594088485785d60cdc13c83331d39044660e82db070a0c0c45d8bcd146209a41bc80a502223f140b383af07021f7c0a286fd034202f46d387d705d6215c19b833304f2031c42a8861024216ac5d188b51d3b34bc54f48b5916a0fac5bfc2d514a7203c64f48b58d8e1ab435581cd086a461c05d4857983a0b6c1c2830311762f34518826906f202947e287df028a369c11083b1018e215c45a804d067102a660e82db070a0c0c5e687df028a28c443288bb0abe02a452982691f8a0de40b385b51d89294e054855f028a133c0138e9c8703307416d838506062f343ef8145004e0e042af80a9018e2f341c287df1462133c43288bb05b6215442d8861104209a47e28379076a16d4090438185b6240c5e68a3109ea1b8460e838506061f7c0a284cf004e018c43288bb0702285c38f82691f8a0de4052868d0d16207440f886710b6223c7c489ab89de031a1c0cbcd070a1f7c0a28a31099e009c43288bb05b6353423688211cc2219c42d888f224a4c142ef8a528343018c1c28c1d1b4e08845898333154a0b6c1818bcd0fae1f7c2e9836305d64c8c05e832f0ae20e040cc8b8715d23894936406390ca22ec60e8bcd070a0b6c51887df1cae27042678b7f0aaa018c2f281a10606009c4d541a180c622ec5e683850ef2395c4e087df1462133c43285e5005239844478fcd0b6a21e416d8903042606828acc65512492dfe5bf8063979a1de4518871113820e1472b87df117645641099307027647ac7e6819f00c62232983c029179a28c438883850fbe133c4e08e5710ca22ec16d88211cc231dc4338879111e240c0e28fcd0162067c9834a53979a083c1c287df146222ec16d855f0186240c090816714a545665e683850fbe28c426789c11cae219445d8c1d05b60c0c013814510423984433885b111e44942af80c31206294c7c4c3b3076a25b49aa4a53a3c2484c529896c96ff2f341c287790fbe28c426789c11cae219445d8c1d05b613bc2f289c7140e2084730883d10b6223c1098b7f1a9f2f341c287df0bca28c4267886511760b6c6a78f889fa72d1c8f04fcd870a0b6c1bb91eb05322d1a7c4cc7712053b4e2cd8ae09a7321945e6838514621f7c2f29367099e219445d838505b634e46a789029a731a443878d389cfb1a045724b359446278c59a4db18d8e41da69cc8bb1dd21ba469c4d4f8b6a3c2c0cf91ea9a733a7c1bc4c7784e645640d049ab9cc22084447885b224908864d5880d04421f041ae80e2844308844d5c44313552dfe892830293572f341c289ab0d2631dc9298aff17463b4a529c075024126ae5e683850fbe174c51886fd1356307416d8a5315f6001c36586ad036a3f32529ca531472001a529cbcd070a2e8c8de8af09357017c5e686f10fae0fac6af486590ca296c221886514b62f3452b89ab1466295c4328a5b183a2f3451886fd0e22293c5298b7f036a34e43564a53866228e451549eb841a392452749ab870a20645258ba31cae291c3e78a5290cb30741c282db10ca02f4029804f00de01c4028806d1a9e4b1c18181bb13d626ac45d8bcd14621f7c66184f50d2a240c3e78a470b6a3c2c591c88d260921964328b23147d353e4328a3f183a) (ReplayFast.packedGroup 6 0x212459988dd11e2068402b8143027215a42e285a707fa128465984268343013443185431202242c9e2409586ce1fda048d3bb151d01c63af850b08064772037d39b151101b667a8c4680a71b4c83b40519ec62bb2027c8f7094101360288a5f009a28ac0278a5b06ba014c4a48a5680a7013c52d804d13d628aa028c04d1456013c5c28a5a809f02540f381a100a2014c036806f00e2013c3dc897f16b602446688b4e812306843dc8977167e02540f3809114661f4403f8a3691bf1cdc5dd8cc8916f0acc0204707a6523df204ac095116e28ec2d38a3f1362290c4d58a4b009a28ac1ad8199012228cc0d0870714ae0b547de80971776444c8988a5f146e28bc80a80031ee1025e3058d22812b26ac52581a1012a025c46f83af009a34bc51549b1916e168451d49ab916e16a451d48b78342025404b88b711bf210c52b48b7809a28ac432c2d510c922d63a78b3a9107012c1ad81991c1642140c0817f1efa0b3c7ef4727977e1c9c39e8bba90cb0d6c86f470783421c1a421c755174e1ee22afc19906861b34705804b1c4a491407592db00d6055c0ac9387002a14ac71a92f08123157c5218091009a28ac441859b0b42292c51f8a3b19021b3492291528abf157c4418a4a8abf01349218a2a81230144029806d00de01c402792c7009a28ac1a188831496024445a8a571086290c2cd85a1147e28ec4328a5f0c1a157a421c04d14560c9c19290b501ea07fc421926e916b01345bf8a2a81230144029806d00de01c402792c71106292c0488a2f03420ebc1de915b146e1a046078a5718f214bc74b90d70c8618fc5218549148d220e0268a2b0b3e290c43fc0ef21fa16446cb850d22b521960d08095012e1ee43888ba490a30cf45c64091809a28ac0488a430b3e166c52581d5147d1eae0ec869483430684525832f009a28ac3d58a2f066628cc2cf85a90b4a290c51d8a3f01de321c595804b08ba31323d5c1a10f55207e2e984e31ad6421a3c3c741273d1ade38092d686c3203c16a897912ee2f345d587f5075e316c15583ef03220dfc3b787dd09ea0c8e3638c3c83ab03646b081d522910686197804d1456068452183231476169c51f924314660ccc51783612106493c305938286470134515832314660ccc0178a2e86470684521804d1456012c67b41a1865e013451585790b36168451f8a3b005e012c0cc8e0b145e043c19980d7146603ac0d083230abe43bc58e852b2701157e0268a2b0096382c0cc810f01ae06842b64323816a07f4191806b1c6638040f24323859e4bca0d0c437085a01ac05a8177859e07f4979404d82ee296c0268337066a28bc51981a11486166c2d0859f0abe28fc51d8a4b064631f2195d0d31e3106860bb8a5b009a0cd45198337145e024640f8787170e292a026c095012205dc52d88510342297c3dc897f17b6086c0f88a3303ce0d140268a431d32323451782f9146d01360bb8a5b10a21ee44bb8bab06561fdc31286310c560132195c095012205dc52d88510f7225fc5ed821b10ca1adc0f88a3303ce25dc48883af0fe245a452183450b360cac51f80df0b1216842a4859f1476291c8628a4a90cb05dc52d88511832189443292df0c6201365258a47101e01346628fca90cb0254048817714b61ee44bf8bdb043607c45198a431fd23062428c17714b6295c383c7551f563d820d0c05100e2014c037804f00da068451787c9169e05dc52d87cd146e2d74519875f0f96291c19d8695036a3da443f8bab16f633440f38325075e1fec31286311ed51a561d192008343082c17581a112fe2f6c7b48ff510ca06d4519869510061c1a34ac20b0d2a1c1e52590f11b491a5639b817714b61a54521859b0b4228fc6bc8a3a8d2b1cdc07786950d62365c6b68b2a8d2b1cdc29b86c5190a3bb48df8e8a83433ed40bbc1770c9a297a0bbc6f10342220c3838177145e110c52b87d7041608345278d310d291c1e0bb8a2f012a02441978341043607c451946959476283434a41a18886295c04a8097034105de2218a57012a025c0bb81a192c63d120bbc20b0342283451d888310ca28cc3838a3f00be21446cb86f11a522cac28681770c9d1c1e2218a57116a293c4418865146606841a687c314761c1c52188b70b3a292a45bc095012e42fc6c18a468e0f220c4328a330342082c38341a18886295c45a8a4f0d9206840da88b712c6220c432900b146522de52b8095012e358c3c241a18886295c45a8a4f0d92025404b88b71102220c0d08963146e1e0c3e89280916f31c47b448b5812a025c0e0871117ea3e843c24865812a0244198935c90a31664521481f8f0e292c2af8361148607a451d43618b4e0d82191d1310c160c8a3d5ca4b0f0f16942428a3e8d2b292c2d18ff3147d157e2cd836181b228fa1abc29305810ce6932933485f3000c4d84273810215c2110c1910ce21dbc919414586a23ef209dc2cf00d5048603590ef180904461b080d92002420c0508bea814b1d1c39d93148147183c5b64073875e34ba026c5f91bb10016322801480070884031800314460294014886511762f341c28a310fbe09cc2678073009a47840cf80050416070438f86e9014a00a45e68a31070a1f7c267827310ca20e416d82eb1a72240c15d8f2522b100165e68a31070a1f7c26780a504e600a4432883d0442288c16d8c771a9e)) (q (ReplayFast.packedGroup 6 0x1bf46a546af8fa21bec533849520322882240c3af056a0ab43fb899b179a24046b387db0b7e29d437e84950df50cae0cc83510cf21c7c45186430a6200548988e8c82a700bc1a8803d14d6166c53685a514e203cc53b80d114f6054c2fd8bd3226208349998a7282a700bc532803d14d6169453880d114f60d442cd8a6d01e629dc2e98a6f278e054c19589890fb64cf453983070612394c0e984df09aa413c065432b805e299401e8a6b0b4a29c40688a7b06a2166c53680f314ee29bc0a985d317560cac79d848112c22f346b386ae890300bc0688a7b06a203cc53b819909021fd41d783ed05724624357c7d114e91206017835101e63d9a195cbab1e4e29920a9c5d306fe44c41c9900f09de1354533898905c20ec46548bab11723fc41ba874f272229d207ac37f072613bc9338a6681e714dc86b93c9000b190c00240d1833200bc1a888070656489201ec0d923be470c898403b81a203cc0ae403985a6371a01bc15301ea00ec01e80390d02285c01b86bf0eaa309450f403982a631144a38c15006e00e450c8039188a253c459815309020cbc1a58bc68903054c07a87c0807327dc07a8c1f02a500de4a788b3105a054c07a803b006e00e424089f719da27cc3578219036a308c4fd831b05c232740b046af81ea31d40a94481929e22cc0a980f50f820cbc1a38bc682a7288c01d803902a627ec2408a1f122e20a44a78333066a22cc4fb89f3219600bc4ff8a03254a169c503448182a627ec2408a130d5e0ccc19a89f713e600bc4c146af807600f46de8a170b4a16a45038dbf140512060a989fb090203d401d80390d5e22bc4bf90cb13fe1ee41978333066a27dc4f98393191d1abe07a803b006e00f45ed8b5b180e30cc35f8a1b142e1d3c39287a90f460ae436389f3066a086a240c15313f603d401d8037007a145429a853714061abc5ed88ed16b6120423d8c071866169c20b8a1b142e281c3928b2521de1ac44fb91ad036a0ccc10c89f28d5f27ec01d8039115e25fc86589ff0f720ccc19a8199222627dc62c89f2890300dc01e88ed08f6169c20b856d140d0a961a48c8682a7054c505803b0d920a942408a130b4a281c6cb8b2b0876189422e8b25233627dc357800713fe1f448918a1a8903054c50586c9054a12047f480f50076448c60c8a1b0e9e1d5450f85370d8a3f72152c153054a282a364c1531416285c36482a5940616a45098d97184e190c15246c982a6282c364832f1656117c8ad8ee089030cbc0a98a0b01de03d464282a5031e1914086867d0902164a152c153141603d400a915b22d20a9464f471f8c8a4322364c03d007636f207ac153141600ec01c86c914461ef44fb89b1134a285c3aa891711ae253c5ad832f1166267c3fa87f3075e189438f89f3193627fc86589fb1786455485a80f524dd1c7e19a871e934b1ef44fb86c9144626944d88807041a289a4d8c7bd13ee1b245118a1f101e269650985a5090a281a4c1c5a9140520261a791748f7b1b2451187bd06660cdc4fd880913e5253636690ea922f00ec01e8dea9013054c43f8a0a8f7b00ec01e88d7143e201451387bd12f225fc0018b5b101227fa46bc6c9144620a601d803d0eaa3c043dc47bd8d921ee451146c98d92202c50f46c98d92285c1068801144d1b263648a39007600f4405880d253e287c50981610eaa1afc5ad899f0fe6189c3de4809980e1f4450d47bd8fa6283a364c6c9101a284a38fd19713f51b263648d27141d1b263138c69007600f43618a1f0eaa356a208cfb303ae37220a9c6c9141e1524208803b006e00e44d2803d1052288c3de8a270c6216244898917179a24044768b5b18661af435f8a170d121d3c50d81530d56105c3aa8a1f0e3e284c40487a30a2a14dc23d8a028e3f01342ec8b570fbe16fc2e08275098604e438f47bd9052288c20887bd0ffa287c3648a0f0a9215e401c803d0ffe399434bc69725c120a63648a0f0a9215e401c803d269e281c2d08a031362104401d803d186643ac50b46c98d92288c414859f142520a641487cb144d20a63648a23204220a43af87cf143520a64148a1f0d92288c01e85a1140627bc29b8a17186a2d6c4cf93a50fe520a63648a230af208349a78a17140e27bc4f546c98d9210445e546c994261674501909506be1f2c50f8d31144e083450b4411807600f44148a230d92285c3408c33128e30545178a1f0d9e280c2cc8a0711ae283c4c18411146d235e01e803b0d92285c619894d11ae00e45154a2f807a00ec3648a171866253446b803914651b264148a230d92280c5178a378b3a284a517c82914461b2450186c3143e00ec01c803d0eaa1afc4a688d70b32281c85f8a2e9467083451387cb145f283c515c5491b0d28662218a1f142e27cc69087110c9a289a414c03b007200f43db809d141e15244148a17186626c64a688d71b0d20a62cd8a070b42280c50c89f70d8a1b3421d8829136128663db809d141e152401d8039007a16842cd859f1406281c5098a19142e30cc4a688d70b1218940ea88cb0db128662cd8a070b42362c50149b193621b344f5c5a1140526c650f87b713e61b7c19b843b0b3e284c64086b1007a396450d906b1a4920a60da8829164a27da414c9f3007600dc19b882893570b8c83341a1809a18cc31a87b912f22f3484d84ef04ea177c2a189011216) (ReplayFast.packedGroup 6 0x4042248491054703ec2c84101809a00dc3dc897912ee2eac59f810105c22cec51083b1015605b427d80091d11040655a8f4b14cd02ae026803711760b8459d8a2107623b0c82b816d09f63a2403c80ad0156223c4818dd706f6099c7cb40ff8f6e014404a80f5005e0d440c9818d054602743e986af08ba117c00a82cd01fe040406587b912fe25dc5ad8bab079614cc9c584e10f9e1e9c45a9068879744c403581cf060d03fe1a883cb031a014422f8015059a1edc04e87d3032603d41a8853307d218942c780ff2716134c95e43e986120fa47778e288d5f02743578533092203fc2c846af86a244c418484b381f21642246c59301f20c22151c051037203d41a882a3073e1f4c3e7858f0616387476081d32556329a1cfc0f50c4a1f4c16bcbff02590a8e3db848506a2040407c809d0b1e24dc22e80cb1d9245b20dcc7cb0746014424283510372201430d83091ca61cf429987ef09be0a8c5b181e11ba6246a151c18d020203e4245858f08be193a0dcc1b90746014401783510f6e324c183810101f20a8c22f8c831c6a140c24586a70db10a8e0dc8351192603e40c680510c9e163a0dcc02f00a20e8c04a80f506a21f343e48309060e0a8c0dc80871bc6452c0c183ec8373193c70e858d019611240e987b903722f4467e42a381163abc8a641bf81960c220d3c2a31d35014602887b7007a2c62028c0f5005e06640d380d1096601a4298848d101e0144978862525320b5c1cf83510f7225dc0df8bab07260fb42c2c3af0fed0146246880f01a212cc25d81a7012a03d417585d30c161ee40df83630f7225dc5d5897912022f342c28051185916160268d991aba1f6c2c289c712962b4c88481390b81161602680371aba166c4e58ae115d24424858813903423b32246c0d1096614c403481a7033203d401783511146182c24693950f720e4c0df448d81a212cc29888a30c16174c0d380f506a21614246837f1aba49422c2c0d1096614c40cc867d0c4a228c30580f50fa216142cd8ea115b116167508ae6896744c48ef81a7033203d42598f19278e394a259c3510f7225e45e681bf1f4a12cc5688ae115d22bb48548ae48967166c78841bf92ee2eac7f0859b23c6397456941a7833206fc25991f10caa025407a87b912ee2eac59f8585034e37446fa816c8b0b06640df91f10966232c3e583511f4a44da0d3c7b912ee25e470a804d006e2cfc5d588bb0b560d441708ec320ae0ec403f8b3b01be2fe40188109107e01e42c280d510ce223c67a806b034e09847cb866f86ea0dec09c90028c930ebc3f88e8707d906fe31291f1012a03d43dc8977175628843e98e14812b03d43248aa9037e1abc6ae837f23be0254337863d22f519be04a81bf0c922aa407a86af1aba0dfc8ef88cb0e3d025654e866f009a192455480f50d5e35741bf91df1532150c3dc8977175625e44808bcd13760bac31285bf0b82025468d466f953a06fc3248aa906a203d43578d5d06fe477c0cc802f0d924f1c33790d7154a2cc4550848122f519be29b866f27291b2601b804d0d5e06fc0cc8649155203d41a887b913763c649788aa50a622cc455089091f4a2a52357c1bf0c922aa43578a9d0bbe0e7c54c46af837e06642e98f1923e245ec31e86c8837f19240df85d3210637da0dfc649155203d46ae837f037d19261d191df153216940688a9e837f2a7c8ef902681eb121407a833525da066435781bf23be38cc89841bf8d5e03d419a8649101e06fc54e871fa2f61b260cc84b32262034424089d4896714c42fd8676837f06fc07a83351532192440780d11552177c31986310c6a2a6c4ea8037009a1abc07a83350c92203c55280d1155219544dd802f08d612041bf913107261f7c25d8f3b131e26444c489691b022eac45c926b0eaa208c03c8b331ee63e7447f888f169a01243bd81170f061c041088d55260912060cc8351060e0c240ed81d30196394c215845d0a62105426a8676837f03d419a8a990c92203c0688aa922f6120454e8543037d120635780f5066a19244078aa501a22aa41a887b713aa02743aa8ec90fe6266c5e684b30ba64bc429884808967350c3ed837f24fa0c2425980ca837f2a944dd81be8d5f03d419a8649101e2a940688aa9137618941cf8a9922f618f454e8543037f177c0df8aa10d5e0dfc38f46af86a20c1c18481db03a6394c065843908ba105424a84ab24fa1d5a0dfc04d006e177c2a187110eae1f6c4c48bab11aa33bc0df464981ea0cd41a88199073e1abc3248aa4873f03648ef839f22911abe07a87790d5e189419a835101a22aa40cc802f0d920dfc89885310cfe174c38fc7551a851b261418441272a0fc4951818312e2140c31f93c70cfd1abe0cc802f06a219f466285312262487a324cf1901e645ea141c3f705064e52246c199101e3c6486b83f101e63abc0c1865282a74f1c9ca40f5805e0d4401e8a6b0b3616945368a710332034453d81531e3229dc07a863d0cee08342988a73090344c424640f5805e00f453585a514e206640a98f1901a20d4407a86770a6244c4240848d14e5120653b820d14f503d60178a6f14ca00f453585a514e2034453d862501ea00bc01e8a6b0b4a29c40688a7b0332054c78c8a770b3629b453793ab1b5a18943228643002a12041a883ed05720aa415186af0c9229d2357ca650d5e))) (q (q (ReplayFast.packedGroup 6 0x15e405790eb0d9a29e40f88b2b154d02be716899b12022bdc4f18add09723b342a185bf1b26127405781a526fe0034474464b91ee0e2402d43d58c4a2c044f187cb0f9a2bdc3258abb0af21164472848307aa093a4d5ce6d14f2475c553404f92022f341f58d670fb61f7c2e085bf0e321c5c09c840309e2016c02749a58d964c3a424c91f131e26742e085bf144221224c1c3dd040925c618782049297083453949378572444c1f74037806e26aa026c04d166924960268c76922f01347404909809a347a018c037009a00c23acc037009a1d6241dc037009a20ea314c037009a18a247ac04d006e4442476c0371e51235e01b804d18c9230e026803721c922d601b804d11e91cce02687328837013401b841a8b9b00dc02685cc808b00dc0268044915f00dc0268ec680f7013401b807a909f00dc026902e9093013468d4845809a00dc9be4295809a0a5241fc04d252520f60268b4a907301347864829809a4072411c03721652086026906c858700dc161481d809a00dc427481b809a00dc7844817806e013474f4813806e40e23b2c037009a1d923dec04d006e2422089c04d006e044a3cfc04d006e230a3c9c04d220d1e3601b804d1cf51c7e01b804d1d211b6601b8f0a8d9301348194035806e00d2357c04d148119a60268a588ccf01346cd4649806e3dda30cc0371e49161601b804d1e09142602680371d6513ee0268924812700dc04944d1806e38c2259c037009a3a22006c0370019123601b881c890700dc40b4481806e013476c447d806e206a1eec03710250f2e01b804d16650cae01b804d10910c3e026803710890b5e01b804d10450b1e01b804d107d01e601b804d00f10a8e026882084f70134730405b809a016a12dc04d1079093e0268b4c840b013441c41df809a29520dcc037009a32b20d7c04d166d068615d816082a7013401b86810eaa4b844ce899f1b2225a44388f651b021c5474982df1e8e2d1208ac74724b5040637d84d5022903fe584909f161d03ee97d8aba81eb1b4c24440d195762c24553868119d1025654c8aad22ae2882028c0510172066404a863d09f6163204ac35100a202e407980d101ea00bc04a839302a603ec2e9866709021f443db820481f702e4028835101e602540cc80f501fe14c433b87b912ee2eac07d40ff81720344028835101e602541c983630332121407a802f1f4a3c443dc897f12ee36045ad8bab01f64bc428a92af01fe1fd479e8c0f006e277c53b8af5160e345c0d040ff8c921fc47028b0681f7189495740f3833203cc78c409580a202e40688579012a03d401780fb226203fc3dc8977167e06bc2408b81020238f4761415381a20664242802f06a2054c19541af8cca19a419540ff81ea121405c80d101f644c41a887b901fe189497893c70e3d03ee05c819901ea14c407d86770c4a0b5a07fc977175604b207dc0f5012a014424280b901a2066429880fb00d21edc2bc802f06a2174c26f8d5d06fe4e5430c84810db23a3c08040fb962a2af406ac3b1181d02e624280f5037203fc05c837f07d6357492c40b986a20c1c06a806900a200bc1a880b903be10e40df845d082a134424582a3061102e60288485037203fc2bc809501ea00bc1a8801f03a606bc05c904d01f6112422f81010c9e0f040be837c81f718943dc89771756164407c80fb079633aa125c18d01da042205cc1af03a6035403380ff00a215e404a80f5005e163c6f1858d0172112422f8101002a0efc1be4205a3ea48e469e40d581aa01442c8824b00a203fc10280ed0c9e38d407d904c849703542c6805081ab014407f82050372025407a802f06a21edc224845d08be0354125819300d6163c07c8ec1039e0c3a125c7b70af20d442698ec90202163c0768015077e0fc41f682cd102103561a8864f0b1606340c1810907e20fb406a825b10210816163819300d6063407f81b900a203d401783510f6e1ee44bb8bab040a204412586250c9e1fdc22f83af049e09fc1f7424b891a11f48a086d8840b063407f80510af2025407a802f06a21b14169820507de092c3278015091a0efc22481008497117c246824f050e4ce2102c2d301ea01443dc8977175625fc5ad80ff031a064c04a802f06a21e4c1ee878d040a1234312864f0a12093c13d86fb1442092c834424f89660c3a125c37d01721642102c78d0d8a15e4224845f02020054127824b040a0ada163c1b900a20d443db858508ba117c24184d3021a043c07680d5002a01ac16381cf07da0fdc9518793102116160dc805101ea1ee44bb8bab0b1a0d4431283cb879616141f8879f07d90f2e3db8811073f30043fb40ff86a203fc1e5913100a213ec98d86c9002a1f4c2bc809501ea00bc2c6839f059a0fb41d787cf0b221abc06f87b905c62d0238fd13900d51b26323858c8d5f1ee44bb8b3f175625fc5ad8979015641a227dc0510af2025407a802f06a21edc224845d013a134c76487d302010f2e07f81b90f6e01442bc809501ea00bc1a88069079620441cf939507261634224845d0202134c04e8ec889a7032c1f4cec102110f2e3e985330f6e02740288579012a03d40178351079604241f48489089211748a3810087d314cc3db809d01ea0d4420b84e108721f3c75c83090f720c2c1f3897912ee06d43a78c1517561a7497b43cb8a661edc04e85791392) (ReplayFast.packedGroup 6 0x174c05e90eb0d8a2ba43dc8979179a30745a28b58807b1edc58c8b2108d605dc0e789e9007a36fc3bc8a6d15c6106c3e690f1155d106e57281c1066e272c5718aed0f7225e44bf8c15179a2f6c73e8f39173e33cc16e82df1ce2106c7eb41cfa1060cfc96880d9200244ac4c3857302b6073c21b806a807b1edc58c8b21165a00f44f44b2d965a2b943db8ae902ee2c6453683370f7225e460a873515ce30740e08c3b05d615cc05e83010fa2209a596c7b7068a2ba40bb8a6d16322c8421d8f9925a215cc4fe85d313d202f419b87b912f22f3460e8b45165a1ac43e681b5104e0c02596cbcd0ba62bb40318d6716592d363e88ae6968b2f5472c937915d92cb65738a158fa22aba212ca1f08b105de5a687b7163215cc5a68b21168a1b345728ae30da62ba473e8b2d15c2082c3db8b19139611ac58d80d913d205dc5768e510e22248c9698b31195e263c4c881c303760bbc4388d811c421b642a78551112e0f7416088d9084905de02583490ada372450a8177233528565748ae1139611ac1fc8b610f9a209c3e48ae7142a305442387c51e1e2de46db85510376273400688e0942b1d444a389611a4a1dec224851514292d8e3a88db723523d1c3be862913992d8657486ff0f922b9a5a6cb21169a1edc0258349163210dc216806b169e05dc0664b4f8692042c0bb9186968b2d343db8b1916422d145a54b4d8f6e2c8458c80d725b22cda5a5c04b0692149400a81ff04fe01ac21b849309b615b25a2cb211683012c1a480eb031a0432596c7b71642012c1a48b1923ee027493b8525168200540758b2c8a4b012c1a4852500d615bc216827f03fa461c626427f846a09fc11b4525886e14942494b418f6e2c8404e804b0692063493b8014966f0d247124b358da6340a599cad3163b16945774a5794ae1bc457742bd8eba0af2520d2330a5e14d49508014885310a457887cd15f2290453780c112722dec6d08cd1153a297e0f38347221d296e2f685ef12e1295e52b844315e9295e2148af114ae3afa52cc75b0795295e40087cd02c2307c32a8a41057529563268af908522bc408c90951e4523b668e88ec949f1f340b14a4b906a0caa520c94914822e1457c4a4195ea10a451fc20d15e1285e59d8a3a885310a4636880d15de422c51f442998da202c9c486cb08521f440b0835901c62a1a214cc6d101a2bbc405880121162be42148ac315e6285c5204a47849e00d2521c7d115e529065798aef15ea4a043808cd4947f2b0c2d18ad294770cac43d81f8946f465421e8996937b24544de86fa94672eec9ce4a2f977646da515d22f1439289e11f823d11e9288e12083dc943f239c1954a1b8112021c231801f041128660c1907e942f258c4af896917564ef2509c0dd002107760ee835986b24b42507c2911079282e6858e2e88231b3420847ed8d9a3e64208d37717aa10421aac0d91b921fb41aa4a0780d24012359c1cb0d650d561aa91709407205c2e049ff8482205a47dc8f10795227606c833f17bd187630e92028cbf036c8e4806a8983035c0ae400189e21a243aa84c10cbe33bc0008955108e25a44b090648cbf26744cf89691b024192278c6890eaa498c3f9899d133625a442386b909e236da260c755113a197c677800112ae211c4c889610fb63d443bd400187aa280c0b7832b10f60b5c47b83cb0eaa36dc8d48001131e26444b48c031b0233443dc877d0626068c10881f880031f743ed814704ce13042d7824f0002127a32fc99b133e2f344238d810fb636dc3bd84c10cbe012244ec3d50eaa23ec47f89ff113a1fcc60c91232622266c1088bcd108e0b043ee82672351280e1ea86890eaa1fd4639850b181e47744ce899b133e13042788969179a211c6c08cd10fba46a43be877b0cbe099c108847126c127fe3448de5061e05bc31c850b00e211621eac6890eaa27fc4cf8ff105260a641ea918893ff1d546c08b5b0efa0a4466849fb8eaa25fc4bb8d81175627de149877c8d1f4a0434741bd837a0e2c26249f384e227be0a384fa93d72c3c5468333154526c627a87da8ff341d484c8e848d1f40c458745db86520c9c0f391328b6f03ec67a449b8fb63edc0d2c70f0e1a0812057c68f0f9a2aec32a8c9915ee278c45d8901108e02bc37a8f530df22b34382849d093606943f982e7134224d43fc85db0b6e14241bd47f98a3e198c3fc811b022e245a3fcc37906f604fc284468f8caa3264347869119de266c48080af034a2b32057c655193202ba25cd03b11e9069657b8b010a3e12e458b87f9034a40f4381849926be25823fcd39304dd12e63808e4b09d10f569598960834b278c3e68abb102e054c24d81a50bb640ec3d9855119de30a4241899b027e16147f341a5840a14241ee87f905d2266c45d837a82a7171c2e186d90bb6096a057c779160238b44ce89691a4a11244cf8d811336211c48091230ea62bdc23580af161225d437f8a4d16d63d1c2759311093a068c13183d50b1a1de405789750f9a2aec5808e2d1336211c3a98b0916d62bdc48089e315d615240dc903b0ba612e40a99083152102be716899d12d2349489180af15d6069453c86cd21d62c042cb8adc834b38b44ce89690ea62bac7498af70a92267c6c08f7326a22c64716899b12021de437089e31f32174c2e085bf0932205c55d87cd27822c5a057c46b0892)) (q (ReplayFast.packedGroup 6 0x261c6e283210bb513e69398b1510320d342758b0b221e36a40f38aed2396485427c91ba8a5b29ec2758b0b155207c43788c6d1606202c58a8c31128e2d6c4cf898501423bf454944eb89d6422c378817089d727b427544f98f9e2be2275d08b159e13ac216c6f1085a2c0a275c6f1211628e45068b0309d631b47f9835f0ca2491a275c7d10fa639e46068a5f237512f64a38961186a38e42758483167112be3e88abc88d306b4101429b85360fc2216c5a315bd09b6035913102b20c22037c06f0c4a39941a993bf0f8506ce4b1898f231240f46b38e5704da27ba037ce6500de10b40d9852d06ba25248e387010fa605840018a3113363ccc2ab8b26885b1f3c732441b91160f2a1ffc70112aa263c78941c9818603144c141b395fa18ac573417786a24c0a085c51b107902e623084ae80db0334760810a807b1edc5908b19007a167c05c89e9002e0cdc0368aff02ee2bec0d987b912ee2eac25e92e115dd06ce3db8b19164200f42cf817715f601b457f8017017227a419b8d850f7225e44bb8bcd17563e642e98d6715fa1f3c0e44177807a167c0368aff002e1edc05c89e9066e2c640e08c9102ee06cc6c2871116620c5c35085d30ac106ce01e859f0f6e02e44f48017066e1ee44bc817716320c5c05e83ff0d6a2bba0bbc7b7007a167c0368aff002e082c05c869313d20cdc648934903821ec434d8711036500363d882dd05be1a740068bae80db1edc58c817700da0bec6c286fd0ba602e44f48017066e34f217dc617182501b60bb85d30f6e02e401e859f16322c84036879d1af21f3400b87b7017227a401e859f15f607043bc833713a62c842358d851aba34f43dc838d07161c6c4bf827b049e2f6c44d88331fa901b60bb8779002e1edc05c89e9007a167c4e98b2108d62c6c58c82fb08362bf40368d85085a35e457d442d8d06030449c894319ea229c2a6842c80db180c57785490ae6105c21d8afb03821a0c036441b8f92005c3db80b913d200f42cf8b191642106c6c2442d83820cdc18082fd02860e2c063885510b6204c44c88370546009438d8fd118561a6a20dc3371af22bec63d89a70fa22aca17dc7b7017227a400b803d0b3e2c6459080bd01ae106a0bbc1770f6e2c6406b80bd002e02e44f4803d0b3e2c8417d8a9f05b2106e18b934315f50c5e19b841a85f71edc05c89e9002e0cdc01e859f04161ee44bb8bab12fe2d6c15d8ab305f60ebc07e81e719a207f217dcccd03fb1f4457e41778f6e00f42cf8b19164215dc21d8afb0d02005c3db80b913d200f42cf8b19164215dc21d8afb0382105c19b8176839f1b4c29984928393399423441b38f92361205fc35b2201005e01e859f0f6e2c6453881cf002e15b2021c0bf00d5005e3db8b19002e2c8421b806b01ae00f42cf8a71039e15c200bcb210f6e2c6401e859f14e2073c7cc804b017227a458d82fb1b0a15c42b68417085a03340e480170f9e1f441288ab31cca06cc00181fd1336464a00bc26115f629c43db8afd09ea1a0c18b8043013a005c577431783ce07f454f8f0f05b20ccc2c3401795fa1a0c53889d30da62bfc5088845128e258469292092312112414882c1002e22542f185e5049d0bee3e5803d0b3e2bbc2a487b7039e2c6459080b91d962bfc3e48afd20a626743e68f990f3a3bdc57d4219882e09da0e7c35b0ba61edc590804b017227a401e859f1632073c10c91031b9201ac5778d85086e136c2a484930d9a1b4c57d8aff0d022cc438887db1ffe263c1778c1684332c843db8b19039e00f42cf82cf04320bec366809d15f6281c01e859f15de15243408aff0f6e02e44f48e650eaa318c99b42fb80963f3c04585250081086601e859f16421edc369924515f6012c10c8287036a21940d681e7059e2c6405c89e90d020bec6c28a07062e105c216856b0d3a2d3c0858939153e3f6442b80df26590c5e57d8c41089230cc4a38c1516f21f3c6c442fb8f92201482e91ec84331b4c1688238839f035c0aa8e24817300f42cf8b21017200bc53840b98f6e2c64590820b039e02e4590417799221a7201ec7b716322c8401e8177017227a20bbca9b05b20ccc0bb821914da2b944408ae51cfa07c418b421984322a6c16c833302ee2b9427c82fb15d21ee44bc8c15082e012c47185711cfa3c3c34e83170e2206d40f38aed1b920d6c46944f9817a238a17dc6d3082e2a6c16c833302ee2b9473e87b912f2305434e81b511c615c417d85d3062e079c9a282d11b923574576431786661ee44bb8b3f12fe2d6c16c86bd23160c5c6998e6b09f205ac27e885f0655238e54d8ae305b20ccc0bb8b45086e2cb4471806b16b3035c2b8815506b63892596c2d9066605dc572841715d22dd43dc8ae712f23054787871116592d1620b8ae506661edc369809d15d22b845ba87b915ce25e45e68923165b1f245764a4b84b61b64481421995360b64199817715ca15cc05e8881009615b44fe8219092615bc26d806b0a7a238e168833305b21ee44bc8c1d060206d4670488194da106e0e08bb8843315cc05e8a9b05b20ccc0bb8ae508d6106c3698a6d1cfa07c40e08efd1ede2df444088ab128e238c10c8b531a663454012816b09f2292a20dcae315360b64199817715ca1edc57487b912f225dc5e68bab013a2b844918aed013a1f24732932e82ef10ec7cc857313fa) (ReplayFast.packedGroup 6 0x149608c8a5715ee2bbc2928a6f066a2a7449385eb130f295c57b80d912d649ec0d68e990079249e52b8af715de046419785a525a22b4a292caef14ae2bdc77a802f023110a634080331185046652b8af7150e0cdc1998a6f0852046454e892716b22d042928af512ca1b3451f496596b22d045a545258da61492493caef14ae3bd457b411994ae2bdc1998a9d066e29bc9218ae11d7a295c57b8333153a0cdc53784290232000c55883bd1a5e2bd45e68c150abe249c578871105ef1a6c17b87dc8233266c4b2924315c2295c57b85a11586157c465811915e1259631287f30fee0ebc69790408853295c57b8333153a0cdc5378ad3085203bc51e8965130b00146cb496594ae2c7457b493d85aa3ef2214c42915a507a60f480508c13326c95288c90c122b4a263ca5715ee1ee44bc8bcd139e1d543ed8fb1098e27ba493c681129a2bc23ddc00318f11b46346847c8d9f295c3dc8af68c13295c57b85a700a22b0a214ca571da62bda082c35b019204121ebc3c307e50a7e3408c33053e28ea1acc4190d310d5663693890f762edc40583550d9627521aac35514fa31b440580e302c21f4463693890f760d5453e880b176e27546988a970de22a7c5528aa9154600b46fc842886ab4e24304835906aa19cc36783d713a90d5630483591542036463693890da22a9434090830ae6174c1aa8417195e2aa2304c35f0f822a64027860891e73d742b848e39b6e034c24e8b6291c310f485b48d39f762b72464c199067e0e4c1de83f1101e039a031c97900c61ef454347918f2219f244cc2d31f1d225e16c8edc8fff01e444d47b793fa2f52292c52524fe00522eec4990bba16fa30dc35b12c9181e19d85350a5e456c155409da5561d3c3fe8fc7013a066402188971289027644c87b725561ff47e388050e9e3de43ff92ab0ffa2264464874f0f6e027430388d306a209b48ef861a8c0f4aac3fe8fc71ef2226430a860691a70aec3e692a691931edc955874f07462eec1cc906f09b61844953911d1ef20b5487848998ebe4aac464804311322512464d2ab0ffa3f1c7bc88050e9e232499882d506b642ec5dd873d0fff014c3ff48c9a5561ff47e388050416232439e87ef07460e648378007254d23267658805177601ac3f786fd0e6e3a5475c8a511dbe2a3244cd2ab0ffa3f1c3a78199112f22042d391e6910314dc78c883798aa371a409c2d51aa1010e0cc860d012e3b2c021479987da1e641f847ff8b52479a3dbd2ab1826184c7bc87fd1f8e0bec303c75f124d0276402809d268e181a3cec80f0d8e0b547039076872317b41c846c196b625a44cf83ff265d194634486250c6a18cc1ff858d12d221c422486c10a9e15440d7458788fa23ca275c99b255d13463e88ac8831f063c075810c891b0054297864321ad109e00e8ec088431084514434b9ff22a32027c6f1009d0d06246885a834325a41ff404f834249cc02742a18c4e2eac46a87f7054224642e0816711ad068602784eb03420d0480585a324750d063eb8c8a8343013c27587d70aaa06841a080a71bfe367499540a78682029c5068651184506861a5804f1b5206821a5c04f09d61f5c1a58dff14724caa027c4eb0aaa161c27585e90f3a266c5e687db0c4e150c48085bf09861f7c13a85c102721edc34984270ffe1e744ce8969121a266c27586270a8616ac3db84d10fae15542f485690b46009c51c8a97159629a43aa804f1ff91ffe4f687b6884f00ac1fe805b11c2109a3cec4eb0c4e13443ce44278b46109a3dbc4d109d64dcc52b91ff09d6189c2a185e90f6e26744cd8bcd12021f6c3ef85bf0b82130c09c827517ba168c4e1827b0d0223244388ce905b20e3a3dbc4eb0c4e1e763f984430eaa370a35ad2811a7e26c2268c4eb0fc64254268459f8fa226c2268c55500be295c31387d70bd2422c05389d521c20b64011894b066208343aa81f11a82275c6a187f31a1a1c6438b838d13420edc1dc891709a22fda2c3c05f14a913ae275908b25de4254275c44325de0d7c2aa87c300be1b0c52b8aff0b0e13ac4c78ac50aaa46c49c486cb14e249d449e45878ef21f5c83a85430ef215549c486cb127a0aec0b08da90fa24662275c5df0fb61c4457d8d6715fa1bf46ab87190fbe2ff42aa8a7106a62b144e9893d0f863cac93a899d1d4e1fd4961842d871214220b8c17102210fae3e6811082e31ffc6364111885a05c4604842d0fc613ac175811100be2c0c73c8adf14ae150c90e83eb1b2648f21f5c3eb09d710b40b886cf18d22a4a1f5c42d02e21b3c16c8d8e82e310b40888adf09d62c2c58a85871606017c4c290f302e2295c1f5899d014e4ad46c8935b173d05c62168bb5152605c455482d90b0e2c0c0888adf09d62c2c02f89850d02295c4ce854310e1161e2168de102222b7c216805f14ae150c2758b0b14f6029c549881915520b6479e8e7e885b2b3c088842c83db1d740f68d0c8a5b204c34e43218092016c47f411189d60c8410587e318222b3c368852d15521bc4581811115264ed416c84eb16161a0479e8b1513ce295c4c2899d133e36444b488711b021c549a98e390db21bb444b82c08ac3365c5958625089235da296c32102e31f8c3788e3702e113e628683290306027a1a6d0ef0aed0c862968819160649cc5cb834d09d62c2c79e84f92446028406c90011cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x19ec2e4c2b50306144400a44518a4a058c37e8a571a7a2bda0b1ca5715ee05e4543816315862efc537833701821d3c60d88ca87cb203c4508a3282c7295c57b816315f2010c80b432385aa0c8a0b1c16315e6149452b8af70f721a2429280c10e9e295c57b865512fe25dc5ad8bab18be482435c845118321fd40b7829d1039058e40780c10e9e295c57b8179150e1f243b78af9032214943dc8c1912f218940018791156103060bc8a870b922be406086a515e503062e48af9018206ca08cc5370d8a1e8a060c11902c62bd41f280c10f3a29bc2e48af902f22a1c4bc897f12ee000c4c3cb5b17561b3e3b18689006636846668e2d035305bc46b40c18b922be432a8af101822b0c3678af30d0606a2367c179150e172457c86a5836625e400186a48183058c57a85c915f205e4543801914de1b3c4bc8c15000603045218ab08d9f05e45438a571d562bda1f2c5c915f2058c57a8179150e0f9429a91130cd72ac4001897903650f961bf816315ea203c1f286fd201e19ac5788ddd0e8d19ae0b18af5023219ac6978a6e8cd7172457c852502f22a1c0e08f9e87cb0dfc0b18af50b922be4292880f14ae2bdc3d483e51aba174c33f45c98232058c57a8361101e1b3c4c385c90cd61e6c1f949878d9e058c57a880f106e261c3f746cf82c62bd44078bbb0c2214d439e87a907ca19fa1b0c80f06c22eec30885350e7a19ec1f287a886c3203c1b085c918261e6c72145c98a6a203c8678a330f423c721b0c80f106e1fbc82f8c1282c7172457c87cd06c2172457c880702c605e45438a5715ee0cdc53783db11450d86558877902f22a1c07186cf06c22a743678af30232295c57b8ca303ce1ee45d48cd086c32ac45798a5706c22bda367c5c90bd71f2457c45c98b9205e44e781b300c61a92263ca5715ee14944e787f30fea131c4fb85ea898f14942f884c68bd7093c01a8fb08b932bcc3808a5700022bda0b1c16315f206cc0b18af902f2273c0318ab112fe360428a87550ef61c0452141b38a4a1b3a0b1c7790a2a06cc52b8af702c605e45438a9d0666201c08c819906b60fc41cc8ab10f922bcc1b0c7b9175a3cca0b1c179150e295c57b8a9d0666201c08c816307320d846dc413b900e2eec78b83ef032e04ea0d9c8070ef2046452b8af702f22a1c1a28199193e0fc478b83990a4e14c45588ac301c60b2400a8c2713e5046652b8af702f22a1c0d9811906660cdc57c8a9d14de201c8ad819907b6172445143db900e18343098dc70c220e9482c41b3875e05e4543865514ae2bdc2f58af903660f6c57a852f0a6e456c1ec8ac3153a2ac45b980031156266c8b290570b4200c20d9c9e9075e295c57b81b3134127a652b8af7075e203c4d0cc0f15e906ce52b8af70bd62be40d983af24661bf469e87b90ba625dc5d587f70c4a066433d45eb8366201c2f583db15ea48cc41b89879bba304a1edc3af07b517ae1d783db15ea010c2f548438c2213743f745eb95a6295c57b85370b4e2b0a1edca57181e2bda1ecc3bf21010a9e38b8970836706cc28a82a714ae2bdc0bc8a8706c20b5429787a10f3629bc00a90cf07822be417c8ab086c30ae452b8af710862bd20d9ca5715ee06cc57a83af181d06ce0d9862505aa29bc1d78179150e295c57b8bef1d5506ce1ec83db0cf906a652b8af70a4a1ee44bc8c1515e2333c5e689cf15e613d44d88cc30366427a0bcc17915ea203c0d4852514ae2bdc2f58a9d0c0e1ee44bc8977179a2eac4c382d506c248cc4d089e9213a0ebc0cb8ccd110e2bca4c3c5eb130e2a722f5c1a90a4a295c57b8bff0bd527a616a834f07dd17ae2f5874f16762ac41c98a5715ee06a40bc8af50fea0ebc40785250f7225fc5ad836114de27a40c8835107e10d861a7836093d31dbc4f445eb82f22bd40d4852514ae2bdc3dc8979179a17ac4d0814493d3368457949a186fe44c43ee85350dfa48ca2f5ca5715ee17ac56189e9134227ce2d08ae093d305e457a82d50bd6283416682d3101e14bc29a801500d6064482349a182f22bd41668815800a435a304c71b049d17ae52b8af7062201420d9c81513e505e60d48a5715ee149432a89cf0f720834607875512f225dc6018af118322f345d5816f0bd62a7419d817915620ecc304883f15a626844288a37158606cc57946098a4a295c57b87b912ee2eac4bf8b5b0c6e28422f5ca5715ee06a429287b912ee2eac1068af11e4e182455841a995f206a434a8a9d0f922bcc52b8af707461f345588a3f060d06a657c8807074617ac3f781a913d117ae52a87c90fca0a1c9d1874909c217ac2b68ad294ab1f245798a5503b61e1c0338e5294ab1f3455883a314ae2bdc34a8307153a28fe1a78b5d14dd1e1e0358dc70f0d28462928a5715ee303c3aa83af076a1fcc1928a07903a079c0ca41798fa205e24c3c98713d32b4c52b8af70b4a17ac577498786762684968898688b7116c5f949a18676281a292ca5715ee0cbc08c852513422b4c4f48a6f066a2a74503c19901b24b444b58d4520f20a146828a0d226243bc6e289ed8a62228a4f4c1190a4a26840ea8ad284e7265c3058607101e348c33a89e9079e42d45eb827293d3265c16a83ef22b60e6c99c49a78332025c93c49a18a4a17ac08c4927941a33da41fcffb061e20fa2f5ca5715ee166c2d38ae103d22b0a1b0c74f06c1) (ReplayFast.packedGroup 6 0xd1c3788ac4868f42541af8d310f822edc40690748143195428283470b6242546ff8d3113b2044405080630046172c4a540a1868e003c0b08dff01420aea2e5c1110eaa336c112899d13361c4438c871712d224044eb8e931ee6175a2d8c50513b2003c0b085cb18da202c07185b08baf18ac00781610a92176450145cb929228e498745058c56003c0b083550c9a31b4088880b07621fdc4cd8bcd000614142d8ca810ce63594987450598da202c9c4864d0222195400786d5211648848ef80a106fe2e8c031448f8b3a2a12243c81702a5106e38f89388487123c56541dd8d022b1a0a9c1530bae170a0d8c6f5144e1bca0b2c62d141101be4ce883b19b5003e221800f0de21f34088806f048606c43e89281265e26744b4802322d64a3c3e681110fa2106c2e985d900c600b43e681110fa2003c378806f265e266c5e681dd0e8a059220dc6f10f9a04443e8800f00de1ad42ce8e4d21162b22121c243170a0442121c6f1001e1f443eb835d147225246ff87f8844f18c410341dd809e1f4402f8ad903ba2b4a101c2270881055620d8242801f110c3e681550222013c78881550fa21d140889281001e06c41aa82031796172c031848712963ae41068d150d822c12243c1550fa248e40888eb9161a121c583420382aa080c10343319c72238a007c155170a1bc44a487d1001e018c101c7d12502044427a8202840f1f4c03141dd95b637ec56a41558de21f340888a39009e06c40aa8eff009e1f4456c805f22ae448a0aac155003e10d45ec89fd0de207743e6820683bb01a41cd81dc840f1f4430f802d86be00b20aacdcd02aa28e433941d188c616320aac50502aa074497e87d31b9a06c451c82070116021c231858d0de2193a0aac1550a0a1f4c03187cd022206c43e8835500d6454c21e91e507361ac42b680bd0d5606d40e685d30d864a0401185b105b219443808a7515fa0cc4313830117924cba328c2251a822bf44e986508b6343a42d841559b9a28e406b8a0d0ae205541af810e8b6341bc3b845059d82163c2c8850d1b9a118a0b2c165271113f65478b0d15d22c1c6248a7689c72004406811112e62b52205c40b08f9119e42e84fc87d7144428286768737138c1cd421f89c6135437d4203844a41d20d8c7d307d6018c40c8347221e27a43df87d1040606c41a3910f03ce0ef44e78da9043e01bc99793a9133a266c2a489690b62176497f4203868e273c4f48d31103230bc8878e490fae080c0458da9230e119c21a8bd9082a135450049e9888620643eb806321e641d42ec87d10d69121e2438920939f1f443e68111009e2b6402f8819068e443c8ab81e72245260e67f88e2818f031c18148a182c22aea3c5c49d0932260a3c4c2d1051519a644488ef048641c437b44518cd20b7c228477599a212ce0fc81a3001632e2055cbf905c202ac00484b28023461c008466b848a19ba2f5c45f002906ce16f847c81831aec35f868b08b1018e0608af90f9a018c57980c10bd5018e52b8af700c619ac01e8789150e2ac416d8a5715ee06cc578868100c62bbc3c5897f12ee2d6c5d587751df207040dd875f19a249ac7338919142d1dd63c48a8714ae1dd457b478b94ae2bdc3c48a870f721dd619983370eea2a72335c8a115a5104650f8dc08367295c57b806316661e2c55880c115f21e2403189f308220aea060c789150e19ac0318789150e2bbc4e781b312f225fc4bb8bcd16b62eac738891901822bc46a688c31cd227a24fbc29d11ad03064508ad3018227ce0318aef14ae2bdc2d48f991585030606081b28f3b387476040c180c62bbc2e980c10c5a18bc4508ad30f3a2bd452b8af70f122a1c4e7897912fe25dc5e68b5b175639c43ed87df0dfa0e2c4618af11af23bd2060c8a115a61e7457a8789150e03044f4ca9d00c6295c57b85259b5200f2060c52513d20ee406049e994ae018c5778af70b522b0c0d9806315de273c4bc897f12ee2f345ad8bab1ce21f6c3ef89190dfa0e2c6bc88c315e1228652b8af700c62c723cec8a104161f443ce49a18a3a3cfa3ceca5715ee1e24543852500c61ee44bf8b5b1b0225e45e68aef139e2bcc5a487510f3a46244e08e71141d228652b8af70f122a1c29280630f7225fc6c08979108e2f341b18aef139e29bc45081eb03de1f4457987510f3a1c049a891a91ce209ec9b448a194ae2bdc29287b912fe2d6c5a48a4290eb0edc855478994ae2bdc031878900791e762f6870d1a791e463b28b3a8f131e241888a5715ee01443c5ca5715ee2b0c03185a915dd1e2654e87891b2e143462b478996562a723bac87f14dd195e32b87da8b931b3487d44c78d7e0aa63468a3a82c721d40e240c194ae302c57b406394ae2bdc060874f00c618942e48163100e2be42928c1882c7058c06080630a220aa494c87748553066452b8af700c61894060874f000a0aa499283f488a3153448143db8e2e13b20bcc06900ce454a031c3db15f211440bc816315ea1c04579852515ea295c57b89cf0fa22ac403187b887b706640b18179149e0f6c403867888a3058c57a80c10e9e05e454386550a4a295c57b8d3d0f7225e44bf8977179a36045d589c10fba0e3426341638182203c0b187890d4a2be422885d30cea189406081630d4a2be4292874f14ae306457b46a58f121e2c407873d18262eec309819707e6)) (q (ReplayFast.packedGroup 6 0x6ac15782290391088e34987bf0f120d5435b88050dfa088c3f78dc905a64ce47aa862084471a4c3df878906aa1adc00787cd11421aa440285cb0c9a175c37e837f177627cc22183e70c42021c0c0913b03060c9c83b82230b6228741d8899d133610341b943278b96194412b8a2b23da16c41ef832687cf4ce4294851105aa095c1f344878f9a2282225c6f90b7e09042a784868833046c08b8970881b240445d903b022e4c5a1b9c847120222ec3858683081a1ecc17482e70f161be41b985c6881b1c24385825b049e1a0c1ba83770dd608fc120811b102e1b641e584190896103253cc5b5214529be4808a6f093a16fa537c90112063b34173881694b7296c5744a5f913a397a52dcae70e022bb23c4c5cb0a0a1bfc14d47618b961c0428242d18d121d845d0425f8d8e0b4498687a504be075c3c4425f855e097a52bcc812685295648083e30f8a0b943c580a0949f3e648ce4a439a4a319c4a38969182a240442389630d361bcc5b580d31e8e1df424e89cd033e0d5a40cca8906a616942d48818947f34bc3fc4a0b8b522a224c5c35b07ee055c08448e38b9602744c547d581de2cac27c8d9689931df4264878285633a6415891968f9730dc5c192e08c5317e42b64357851e18a2162c3570589194e00f8a1681431ecc05040e7877a039a000c701000116ae2d586528c3f16ac30f464f8b561f52310c5ab0c9d12d62d58620803716ac00d41318b5604c2099c5ab096904a62d5813280c704a403146018c02018a302c60500c504ae09580628c07180c03144a98952018a320c64100c518fe31f80628c7b18f403145ff8bfe018a2fec5fd00c517ee2fd80628bf317e403146478c8e018a252c4a500c512b625680628d6f1f2c03143d58e021d4428f877b12c2211c1ea895f17561fcc317891911c646a435b826714b613a240fc4db103d18a61318628815f1f2c057442d8ea2282a0f6c3b703d9039e1a280e687a30e1c2164273869e09ca1c0c80f07010a061e882808a7f019c5de45018a0214fa51cc3451b7528be973848e814f029c2eb4a278d8e4d2a2eec5430bb907260348a2e804f009c0e44a17867e4f0a508c33f166928163698a04909f201c86940e98d9a03a2015c02b109d249692c848e805300a44924a0f86764afa36dd00f0db51cfe152873e8e4f201c3934a098d9a4912501c34f270528061df92e4880f01a420349f38c2a30124f5d17b0b6127a6398936c93c7361424749d9a6b20d7a273c4e71141273e928848e9387495422149aba5360a6a4d2d24b06a926366d785ca92eb49744504973a012172a4a5d2c51141252670c865091c716a42eb427984f21942469c42f1a7517462e8806286531b4c36690e083ff00140ff832890332a0c6bc8a808693166c541432981de0d241944811a55614142e5829b1c5a4a5c5b547a7859a1e9a406c32506760d0c15d480b9442000c4cd400f801e3f1a400c00f11a51ff600789ea8ff3003c4d547e3801e46e2057c00f015d16de00785b681f7003c07d404d801e0132068c00f01a103fe00780fe8fa7003c82847cf801e3c1a3e1c00f23e5026600780988f83003c9a647bf801e4b723b8c00f1eb11d36007874c8de3003c4ba46df801e4a2a36ec00f22891b5e0078b428dab003c8e646cb801e47d2361c00f24351b0600791168d6b003c7e046a9801e3262339c00f1d4919460078a788c9b003c58045d7801e278a2e5c00f161d16c60078aa68a0b003c58944e3801e2042247c00f162d110e0078acc86bf003c5754355801e2b721a9c00f15210d1e00786de861b003c36b429b801e2c2212bc00f0db9077660a8d488397052c54a417183964baa088c00f1631029e4e3859b139502862df85c502d2430204ac6d32681020e007898c80bf003c4b48c030f7247ca027ceb90f7225e442386f514ea2c145288a8c805b079c12b4023861a1aa2007c02d001e40d41a980a108d6307c3e180d922164794506822b226205da007c02d1b4600b4041834700461bc401680a1001e1934088804f138e2b546368171147229ac02f80a700c6455c3aa809509c626744cd871712d23dcc1af41718c9a044402786f1196e02820b0c29b07e9048e66e8cd4805b110c0b087cf02c202842359389005a048a0b0c1dd02e2018c050800f02c214141aa864d02224ee4247450582e2077405089d924e616740078e8514724a1a0eece3702e21954031800f02c20d5432681112772436c86341718de2003c0b0864d271231b440582bb0d9641d2050c00f02c202842828abf009e04440b887fd0f962b2c03193af21ea16c454087550576318c6d581dc8b6302842828abf009e020c0884505a116028400781610a0a25246d18c090575141632683478222013c78840a1814212141a3435d8f9e018a1a3c7e3212a0d1c84590e106ba003c94f816086bb003c8478160868f003c0b087d7170a05c415d40a193861bc456280a11b460d4c0418acb0f8604449878755147229a41a387f3133a266c4cf89691b023dcc4d0835d00c60d7e2ec8901179a003c0b08fa91f6e096c5d186d90b820dac773881686bb0d4c89443478c4a189c9df806281431bc454083471002202c05087c3001e05844d280068143003c0b08a81068e20040888003133622ac0508ac1065e372c76b4347801e058454086f10f820d7400340a18142) (ReplayFast.packedGroup 6 0x9a63eb80af0d221de407d88a1019e0d542d885cb0bae1bf434986b70a860ec4007819904d216fc25d84cf099a28cc427832f04ea1ba41f1c871133a171213ac3b10a86175c798837b023a046c59d899d1336243467c8f5b12020f8c2b48319090617742c0846684d31bf4130827504d2371c1ba83e51176189485045c58dca2cea2dfc5430b7e178408b834d117a247c1bd86eb0b891a4645085b10ec2123c06786b70a0a03ec2e5880113363cca1a6c5431eb621c434886e90dce205c8124285917a26741bb83750236045c372823f040a1fec319830e819f227405786fd019e1d8424781798c1a454451940cf913a02bc0bc86fd113a033c05787070d620a147bd834c8e0f203c2d889a710261ac41a986510ff20b640da81990ada15cc87780bd23b20c041d7889f167e2d4a067c89d015e1bf4383843d101e16c42e5800f019e08543288da1129e2d6c459899f0d5a1e84448856b251a0d4c3fc82d916a60ebc6dc4891901e06641f98679075e32d23d0c80f05a61e848778ddd1c0508564078812819f10f440786a7019e0b546d88a2723da0ad472140cf8d4e06d421e8435101e16c42e5865103e236844a7882d019e1e948f682b51b71033e15c82d3042a01ac19780cf0ff11c1e2e580af113a22442d888df0d121c1a46fc43d11be123c898835322262284001899b101e172c2fc8a1d0c4a3762383c43d11be123c898835322262284001899b128e22ac40785b10dfa2884312863106be1c1c06f85930892313c663850f1b621942383c80f0b62432c76181e7065e1fe436382d50e0d227605787bf00861e22448c0af0dfa22443df860d0ada10dc5194891815e295c3b08f37091d16f64e48fad22f9155e1aa83270c99126e59593091b2d08a619f8ec9142d08461088782813710bc04d8105832604120a9c6c71b6502be2de80af06e2081c4508153053616f4057822906e2172c344800f06aa193424d848f0ec217a440483530dae40ac1c289910a8e15146a1908712ae18bc31683b307a1126e24d835487a30b5c02688f721250dc62e5837106a908a605783550b9616f432683d1114208a410344b38ca216c491a85ca87a319442e5800f13ca172c2de80af06aa0f4424dc6a91e421ada1e8c651001e02bc1aa85bd02a60a6c32685cb0dfa123c15d87610e1a0cec1e886ab0b46110c21c842f2262033c30e43d18d12175c362844302ca155c2f4849b0fbe0f446668e83133a18644b48f72815f16f40a9829b0b961bf4057848f0ec21c3c38684b31142003c44886c70ca20aec8fd889d0b6127968fd85b09123123c32686ab087a224432882bb24b638ac19788f5067616c247ac3b11b6922462eb8809144e0d4c09a8003049e266c66689190b0912ce057848f0ec2054c2de85cb001e224410341f38d12334471c8fc903e612ca0aac29902a92246344848f0c9a38bc4ce899b12d21f1477385490aa20d7c44886511a2a23ce6d485b0912338bc4cd8bcd133a25a4344829b0bae1bf440486c706a639c40d283dd0336112c7608b94889710d435540af8f9a1adc22588a102a60a6c2e586fd0c9a1d7c717899b0ae215b4479908301ae10f435382bb00d6289c0e48505047602ba225c8a102a60a6c2e585bd0c06185c4ce899b12d2112a30bce2f0c99112e3af86890c9a180c3138dc904c2185c30a85d3120615241af844b0a0a289c3288da10d723bcc2d8444b908e24042eb8703015e1bac225479d8f9a123a3a6c59d08851c8e3ce858e8b7f016c4ad87228b7b054c14d86fd0b7a16fc45080fb05b60d4c2ed848f0ec2318437cc34506aa19342d181110886465c74c86c51d9227922edc0fb11420b6c1a9834507461a5451681d3037e194c08845bf8f9a16fc2d882d906a6054c14d83511f4a16f41aa864d091e1d844e483268b7f16f46d481108b7b054c14d85bd114203ec16d834525a20d4a2dec15305361bf4952835305b216c41a283bd0f9a123c3b08d790e9914e619d8e2b22a218720a9c6930f7e054c24344b99b2e04421bccf6d0b610dc632682298c4e3c820a9c6930f7e1aa40a942238c4e1ada0a9c5cb0e161a4c3df815304461a0c32685d7001e08a435b43278b46110a114c5430baa21c4851891f07660ed425c85be84470b6c1a9836301f6088c3128d970fc5088e007864d067e176c07781df8b2e0d7a0a9c6930f7e1e241aa87cd11421adc35485cb0e161c24341864d0bae1bf4007822304520dfc1d18bbb06a60b6c19385b107ce0ebc1d983b502a6224443888f912aa40ec47a86f906e2171a0a9c70b0e121a0c2eb854f0aa227cc2218153128e43fc6a381e703be328c32841539202211c0a985bd0b6a112a0a9c90111760de4375824102a50f9e3fd90a31336153c45d837713fe0dd2193ca1d0762266c851840d11763ba42a8820514460dd2114c00f0f9a228435488050b961fbc6e4861505a608a40448087227647b45fd85390da619445158a390b6108a640287ef1b920b4c3e688a10d6e1aa4341822901160c9c8ef8d97068a0d4c1af83ef05b615247ba43278f9a228435485b1123628ac1f7835b0ca108a640287ef1b920b4c30a87cd11421adc35486830d260054114832706be15241f385b10a5303ec85e43e7a2b645fa193c3270ca228ac1b9cd970b610c9e0298cb110c908a616988051a5614e412b87a903c2))) (q (q (ReplayFast.packedGroup 6 0x2a7c23589bb0aaa1f242b687fd244e180c7f8862721da26744cd899f04ee364448088471b0238844c1442b865e16c43fc804b021e384c036845d13aa26ac13f9357085601ac8b183af086e1f242b587fd244e144c4bd4437803a1112215c4370856429c760445d84fe1fe4025832f0d9a03a49c3840f1c2615bc8b7440f8b6202d401e427f8b6202d454f82378ff22d64064406d8ff20cbc05a86d310ca012c16a8239035a01b2101c8650da60b5445b406d953e012c2d8803d0b4a2a645c8806c83f7000c54a40c98b4a269205ac0c90a561b9410187f90096325c0cc832f03f602d40768015059208da05ac1fb0dca1fe41978203019214c409d804b0332043c64b827f13aa1b344698235039a02d213fc7f900960cbc0cc89d90b620324298810f08fe09fc03580d70b3626920fdc7f90096325c064852b065e066437282030a6204ec0fd801501da08244ea8b2913d507ee025808703f642144ea845d1d81032637282030ff2012c64b8199065e03242078087059207ec84283f51d82201c4ea845d88ba234a207c04b192e06642078181000a4212207c04b0332043c978867d02b2201c10489d51652429a064c04b0332043c11b82cf0b16275436692db092208d4249806b039a103c064458b900e371c33f4237846e0fd4366880713a9080e19787f9009606640878c9702fe42142c586e90922122c37386cd0c8600144ea809f0592201c8c282028dd31fe419785310a560054164809f040708dc11786cd1ef6275440382028dcf012c9788491091605642b586cd003a2e3a2c5c7f900960cbc0cc8c9702fe421422e845f0b163b0400a809f0592386c11b81cd08fe2754403867c8dcb1fe451f88cb0042286443246ad900a0b547a6873d18262eec30d4105809610bc08280e88d2317e47cc427985d60cdc13c40cf8b96141424787e31c9902be37e80af02b61e243b0848f019e05e41aa4671a2b6228428287510d1219c463187ab06a5033e0ad8761091e121c2e5815b0d1e033c057835f0ec2123c34886890dfa1adc356939f06a51ab63188dfc8d23172c344815b019e0d7c2a085050e061c143b0848f015e175c2e985fd0c6229bc4f045dd8a861ada067c0cf0bba3b8a338c6d51f46448a2eec0cf0b962cac22483af0a150f9e52b8bd909350b2e36382cb0f490186030835e87c316fc22143c3a552208a192c06900ca12d2142c2071141056e06780af02b60d5419290ef05a6294c0ad8355015e0c9430687bf14ae110c067860f0c1618741a985cb091e1c3487782d304c217e440785d70dfa0ebc1de915b114222b40078003070a0b6c3638947050a1a241f386510d723dcc3b188710c6a15442e64325878602bc4078dd882b70f0c057880f02b619e40cc80ae82b702bc0cc80af064a371c16980cf02b60f0c40783f32366456a1ebc80f0f5a22b43388690864b1efc0ad80af101e033c37e832508860dec1f085dd0f5a47b433883d68bbb0b5449343e18d8e249a1bdc59906bd0d862fd85ff00d50c961e188cb015d056e1e180cf1b2e0f0c05783250a5e4aec37e80af064a0d7c0ad836106f64ec43df43618a5e203c45687a305a6143c03584df09120d32192c5cb0d1217740578355134e0d541b088a1015e0d7c1a983250c1a1ab2192c35306aa0d8445086fd015e033c1e1835f064a28cc3564325864a463a1b0c3c3015e203c1ca8f7c864b456c4078361177621b43bb853507ca0abc1f083248d5b003c05787bf091e295c0019283088517761af83c3015e203c0cc917906990f0e05780cf0dfa0f0c2ee87be8d23456c1f945dd83320d142e2c84f1a4628ca2dfc59906a900e640785370d8a27243d6803914650f0e05780cf0b8a1b1c3628a0d0bba0f0c2df45dd888602bc40780cf0dfa00141af859906aa177400a852f0a222fec87788a28bbb0d140c745c5819e1bf4057880f0646456c65080150b7f0b3452943238a5e14443d142b3901e0c8a157c2cd05661ea2134c2cd055e1ea2067c269019e081a2c0c3d907e112de32090c887c714bc31f867a834b203c3fc86c705aa22b41ec8d2e819f09a43ce85cb019e09a41aa870f07c612dc2eb81a510c2172c2d883630a86177c32885d71b4229544a344b7801e1d84057880f07c6194406783550b9613d43eb854304d216c437e81350d1212dc0358535033216043628d1108860b642cc835306be0e4c4c988148b0314d440787ad0f460b3489d80150a22435a25bc13500d20b4c25a8199096d133e29b8d6e896f203c6c68f8f23da290400a878f267219ea233c6c7101e0b540c88c3d1f1d0f8e3b084f50d8e09a4057880f05aa30f4889821486f71b141a6c599088509a62e58269091e1c3438780fb1142033c1aa85b10bae0ec41bd85df069a26741428389167628845fc81a50ece18d4187437b86f622842d883b10b9603ec741437b84d21efc05786911142033c1aa85b10b961bf42a0835f06f6003c1f186fd0d561b1c8fd865087c718f400780fb114216c42e583e30d8e1a9c32888f5065e1fe41838413a26214d486b43e38c7a1ab40cc880f23a201ac16991d90f4a0ad48f6437b815e033c1aa854106be18f4348880f032e17fc33c4275882612da134c0fb1142033c1aa85b10b9609a414d87d30d6e0ec42a18871133a1ed4460870b0e12175c1f1837b06ea04e408d87910409) (ReplayFast.packedGroup 6 0xecc1af87e30a82238a249c72d0ffa01b45ea81930d1e0e9c28286fd065e0fb415c8be7046d0ece0768e12846f3ccc243410b80961b3424940cf859e0a246a8408381061bf403687f9065e042c32a82370a0a0d4c16c83b308861b3487589a5019e1cb45ea87fd0d1e064c27087eb02221246025808b08be010471284911c6a0ae45c4851509fe1e042e8880112c113860c983a70116022448d83f0819f1b340258a090caa1bf424784e30bd2332c4c48bab0a261d2c06784dd09c23bc2289ce59032614843fb8a21075e22841cb83f0876708dc041850502161bf41d985130a43189c1ae45138a3e354a1d9c10b010608dc282806d0ffa1a3c1d983d5091d113e1d882848767141437e83b31a161fd21d9c3b1090d08de085845d076608dc08543b381064d5c036833317aa39642898a928217020c03687f9065e042c199935715120ecc549844f19123964289c0010ff9113e19787f900da042c1998a890332269422787fd1cb2135c26dc04b0d9a14ac7128e351cb5113e4d2806d02160ccc19787f915120ecc549819901064d5c3709023089e136c3fc8a0909af169c4e143b38e820eca085c08300da1fe419785050c9a06640858bd51cb2123c3fe868f0152269422784d709b701ac96085270ced135e04580890dfa01a4167828904fe0fb463983c908ff177c10340a99cb21a3c5ea848f0332141437e915307360b3c05486a304fe15b42e98c728153066403482cf265209fc05481e70c4a448a207c631081d113e312863f081f177c726410b8c9a0d4c04187f9065e019c032810b05720ecc3a5840f091d10ae318854908a61a5a207c5050dfa1f444508385206d0ece0458089123604ea085c7f90216201c095c3a70c35042e197806d00ce0d4c0cc827f026a0b6404185050bae1bf43fc820b091e042c36684430eaa1fd44ce899b133e33e44b48bcd1b0227043be877b0a3620f40fb86bf063e112422980df06be190c2c9410b865e01b40338353033209fc09a85d701161fe4105812b06be0104221875508a61fd44ce899b133e25a45e68d810d7e27043be877b03ee042a095c643015306643aa87f509ae31ca041c6fd0ff20cbc16a86c70e6e1d1c39c8725010602a41c0864c81531fe416a806d065e0ccc1c08a8881071ff43fc86c705aa022c036808300821172041c32f06a6123c0c9808304fe02a4323800f199a1a24639899b23ba174c00184950ba204ac450427f875e0ec41f69113114102a632a87e306be1fdc3e3899b06fe0e145e6859711421f6c1aa812b0ba61302041c00f044901b621585b100da2aa43fc80a901062a9436382d514fa0cbc54f88570332203c7de82b3075e444c13f406d8ff2020c55282d500da270c2d88a7d065e103c54f885703320f947de40838b6201b44e1929d010635ec1d98aa90b6229f44cd8003152a00043e887fc876716c40cc806d13861de405488070b42169c4ec8a990c1a15b46ec867f087a4582041c06d0ff20cbc1d783b308fe0664403813b07ea18441648082876701b44e185b1253a2aa41d78779076616c40cc80a900da270c53e87f9065e169c54c92cb00d2458c8898a950006266c09643b38b62066455483af00da270c3bc80a90d2629f43fc820b065e18940b785a10b4e276454c92cb04c201a40eb916306fe444c144827d202a2a548e983b300021ff48d683eb0ba617e42b58d5f0c6604244c7898900f20b1c7608953117221e4447885b03360714227930487d719dc29d84ff07d61bea245c395072e454a0fdc4710d7d02a623f8199015201b43fc81fb100e354416782c91b8e020a0fdc1fb13a911fe2d8806d253a270a1bbc62f0c5a1fc43c1826f05261ffc162430d8b4e26920fdc0a900da270c2d887f9065e0b547de929c815301b44e185b1135629f43fc837f01520c3455282d50d0210ac54f88570332203c1d783e5155207ec2e9881f0fbe421c88989890ed6405454a8bab117233d43fb85a106ee05a42dd803083f7203c0cc8a7d03f6189488a41fb875e1fdc041899b077e07ea1f2c80f17760e9c1cc8c13276214d475781e1271e0f9222ec5a913850c36054806d0ef20c32222c625261502a605489d500da270c2d88bbb088a4ec494e444580da270c2d885a70b522a6454f84378ada06644039184815301b44e185b10ff202a43568bbb0a6a4a72054c7f905aa16c453e832f155210ac54f88570332203c05483af07b209fe54a827f0006266c49587f6885701b44e1840f8b5216c213fc37f0ba6213c8078aa90a421e9205ac10d21a219e2041c083000a19e2036c27f0b6201b405a8a9f0ff2103c4d586cd21d60322207ca9f0b621a4c4ea8bbb0b4a27cc54c427f8b6202d454f80c90856105c20785b10ff202d454f806d26ae09fc0c9875501d226ac34089d5009611ac4dd85550f9215b44f987fd244e180c29e88b1148510ae03685b1016a2a7c9ab827f03261d5407489d5085626aa207c5b10ff2103c05a8a9f04fe012c22f84370916140c2c980f90ae6032221bc06d0b6202d454f935704fe064c3aa80e913aa26ac20b842b8f921ff491392f9197a197496740e98ff2012c50486cd01d201ac24984db1f32032213fc5b1016a00f4036845d13aa09fc3fc804b065e384c087842b084e15b46e4826122c60ebc21b4427a14e109a21bc9ab0b6201b49ab8755016a)) (q (ReplayFast.packedGroup 6 0x3894213815900ce28ca067c8070bfa1fba054c7f900da0ccc4d2832f0b4e270c4d181991c4a382c21380b109b64382041c06d0666032454481990ff21f5c04189a5065e169c4e18e0b1c4a166c4ec842721c20ca404fc4db0161020e4d2806d06663dfc4d286e509ad017603687f9065e020c02e82d5045e027c4e1833301522a2440780cf02560c32054c09f0ff20174041832f05aa08bc22e409f8ff20174091809f0c9a123c1a9832f05aa1bf403680a90e52221c0c9827f0a421f1c1c280f78fa22282054c7f900ba048c04f864d0152123c04183530bae26ac37e806d0ffa28a449c893f1b222eac4c8883b0cae1fca04fc0a90ff20174036835305b20cbc04189ab101e033c09589a505aa3ef4807880f019e34bc0cc86fd1a461e5c33f806b030614bc3ca898b013e08c40f180f70c7a150c3408f8a8257066404b8c8900d502a619787f90106017416a822f082e1f04054880f03323ef40678097201e338c035412385aa304c402812a8153017420b8083065e1fe416a822f0f8202a4247864d0dfa01b40918729110e064c06b827f0aee174c30287db0c4e4042117c04b0da626b414382388247105c04184430f8211bc02e80a9091e020c3e987fd06a626ac37e8169128e2912054c2fb0ad9017604189ab0dfa01b43fc80a906a61414117844306ae1ff43a2868f0fa6067c02e864d0a3e4e8466a812312c625844af81bb038636444238bab0d321bd452688b519dd017637e875d2162266c4cf88471b0233543be864d05720a3c4038b6b1aa201742e542f78b322692117c7f90152020c11782f7033f06640cf8744845f11ac054850506a6175c04189ab0dfa01b43fc832f0c9a1bc41ab87fd0d1e37543e98397045e150c313827719de4c444ce899b133e20444b48901108e36047108263066108be02586fd074e0d543018c050ada01ac20b82cf050e28a4117893903ce2dec61843a788d6175c2a085470a8a13c425e8c15108e3c3c34d8a4d0376161c838439785b2240c67a886f1f1625844cd893912ae1df46778b3b0d361dcc37a8a4d052606ec45a4357810602a417bc7c90de10b262a186271b2905a660a8bcd05ed02a6041806d06664384054808300da0ccc3fc93570f921ff47c28f8702d22a240cc819f900e033c3a484dd0b1505a6235806d066626dc04189ab0dfa031c1b181571fe233bc1898627186216944a389a5182a180c5e78cbc82af26744cd899f1b2224044238d81197a1a6c2d28a4d16d61df43bd8f4707fa09ac4e6828f033e146446c83570cd1031e4db901514fe0ec479993a1259226744cd899f0a3214746c888711202211c6c08cbd0b4a10245b5877d16de27341208356815301b419980a908ba2a22054c0a90ff2066440380cf1b8e201c2c5853f09ba01aa054c06d06664384041c7f9018e2694041894d1385020e06389a500da02a4199808302ae1d1a041c46b00da02a419981690ffa020c9ab8a0b03320b243a187410a76162a164c001152505a606389a500da02a419987f91cb22d644e181578b52322454440c78ff2055c4e186cd018d055e2d380a881d31d1c0c983970f31031e03680a906661fe42aa8083065e031c4ec80b10332064c0748a88818f166c05440b18096384c1d9810f002a109c0ab93868153020c349806d0ff20cbc1a982d901520b5439b87470e721c94247819304fe1ff409a85d70dfa082c16483d91142000c1c28a311cee3f8c4cd87c7131e05a411e8241047e1fd45fc8953061e0f2c377885510e621c40e286490162031a164c19305aa1bf41f6837f0fba26245d5800f0fe902a603680830dfa1fe41978505074e123c054864d09c60efc0c68193002a396416487fd0d1e0894227898917563ccc142444f891e1f7436e837f07b20fba1dfc3a70152138c247835301061bf419783bf13362f3400187dd11420dfc2c043bf874e02a4271864d091e1414036835305b2020c37e832f1cd2124c1f883bf076222841cb8e590d1e089422743bf877e1932249c6fd075e0f647f887f70fea2fe445085cb0c4e1d7416383cb070a28c473b8fe31cb2219c445898f168e04d44a98f4f06050efe7f887f70a42172a054c3a7091e14141a980830dfa1fe4197819901520054164828913360efc1f683af1af50efe19786fd06a60e9c247806d0332020c05480150ff20b24144899b0a0a124c1d386fd091e403c19783530332020c05480150ff20b24144899b0a0a0e5c8898e5909ba144c3fe4289979a000c3ee88a106fe0efc1f640a980da0e9c24785050dfa02a41bf87dd13122eac144872f2226124e79388a085130e9c37e848f01520dfc3ee898917560a2480781990a0a1ff43a58cef09ba389a054c7f900da020c1a98505074e123c24981990dfa0cbc8b184e11cb201ac3fe92c109ba144c4cd8bcd0dba081c84d80a906a9144e7138cee89c30cbc03681990ff2020c28283a7091e021c37e81251336138400283b3229e092a270c35f0eaa2cec4b38284824b0d4c0cc8bcd00061f6c45085d3024a081c260909b1349124e1ec88a10006266c79343a781061fe41978bd50e820e9c24984e1100e184c6a882c9002a41140bf8e0b0a751386396808309260ebc5ea81930d1e0e9c28286fd0c9a1fd44cf8d8109c213fe66a844289c30ebc036835305b21fe4197804b0d9a25349c389a5002a) (ReplayFast.packedGroup 6 0x6742ef835517b219dc09e86250bae0a8c433825b000624040cc82d904161df415c883d051201d41db8291000a0c7c1af80df0a920384844913f023e03342e3819b0815067600b85d700b623dc32a848f00da0d4c16c87f904161f4427d87fd015e3d6c8c4849f107a0a3c37b417f84160e3409e817e808f174c0cc8017091e0d4c03687f921621fcc3fa8b3b0c4a0ee4450844703ae19542eb820b033a011a0ebc5e3040d06761c6813d1bd9011e41e8667049e1e0c41983cb12c6011c31988eb08f6158c27d4189802e1bc20c3d0b10fe600d43fa417f8fba37bc4c48bab21621fd416283b90ffd050600480170886050400b850502fe146c28b848f00da0d4c16c85d7030e1fcc72687cf133a266c1c5838d12d2240412d805b1c723b9c47b86d92381061e00b850502fe146c28b806d06a6123c2eb8635030e07ec4a38b5b179a267c4e086e32162291c3fa4187862607dc639908707961c641c6824e82ff145c00b806d06a6123c8d588a10caa1f443fe80af1ace3934639898f076e0ee44b48de71039050600b806d06a6123c28291ab114213a409ec7d1015d024e167839504a6473a02ac89512520b0403a80770c75002600b850500da0d4c16c805d0ff20cbc326874d06be002402a86250c5e18b4049813d07960edc858899d19f225a40fb8e3f063d04f600b8353091e193404985050886147c2eb813d0bde17b4127838b0e3237b209ec05d002e0d4c247864d0ff201b43a6832f0012015404985050886147c2eb820b09d21c5c38c824f071a39c48438991131236045d5837681271d5428240558a0a110c326851f091e175c02a80930ba617a42f68355027a093c69a89c0827b1414221864d0a3e123c09e899b133e000c6c088a10eaa1dec7818783015e0a6c15c8bd90ada15c421e80d7019a01ac8898fee827b42c47348a590fe5024e02a8663185224cc498875d0eb62f345d589c10fb639a415340559ce217bc696400989c6193424784430a0a0b641058187012601541c68e710312050409e898f132226244a98cf91b020c0c0bf8505175642c4221851f0c5a01e444d82c519a62eac858862d065621dc42f8711038a00240ce80e506ee0c7a049c64d091e14142eb81d70cb618bc31680930eba0edc63987170e32245a0ebc4e30c9a110c28281870cc205fe3aa87cf0fe60dfc4cf83f71b020ae437640c7889636cc06683e88153201c6a887ef059e371a00bc08306fe1fe4036833300ba0cbc00b80a921c2031c4d285a50b4e166c54489c313b206644038e0b1c4a1fbc0ac8426818f01b41998017015243847c180c681531fe4036833302fe075c03580a916b2035c4e185a922922a22054c06d066609443fc80170151094612887c90ff909460bf81d700d61fe40368333002e4d5c7c1805d0002094454980c71386269405f85a502b228cc54441d78ff201b4199801726ae3e0c0eb87fd0002094454980c71386269402586cd0b4a4b6c54441d78f921fe40368333002e075c054c9a50b4a169c54489c30d9a02a20ebc06d06661fe40bf894d087a270c2b685a921de2a220bfc7f900da0ccc00b8f8301060dfc02e832f059e28240eb89c3051609443fe8fef04a6169c4d280c723a603342d4817f03322a220bfc3f707da0ab41e4817f227e138a128c06d0666005c9ab8f8300022a4c2d380c7134903261289208802f1fe4036833301060dfc19782d51f7a2a2406487f901060dfc19782d51f7a005a128c3130fe9020e03683330106094413e80171f0509f613e82510e9e1fe4036833300ba43647c1427d80da0ccc3fc82870da6270c2d48a890b42020c4ec82510ff201b4199828720de1b4c16a827f0e9e0174197819924663ef404b937500d609f437d8f57205215b4332858c850f094403683331f0509fe12887f900da0ccc13f86c71f0509fe128806d06663e0c041805d0ff209443a782d50f4a203c00b425181061fe40368333018e09fc1288a890b52270c4a690e084a309fc04180c70ff201b41998a93065e066417d825113863e648704251865e1fe403683330106031c549819905f609fc9ab846b0b422764128800519120a1a17dd0ef059e0bea128c19900ba19dc28a8ded0e2243a44d592cb17b215c403480cd04a20faa17dc5d321de32a48438a7f075e0e541f64287833201b41998083018e2a4c19782870ba643bc6548a0114fd0a1e041806d0666031c54985a113b211ac0cc827f26ae0cbc1438069259626ac38887dd059737b44c48515175624ec33b4287851a022c4db806b0a7609845008677202a29fc312863d0762288465487c70bca178c4cd8205117622246eb837512da29e213fc083018e1fe403683331526017419782d5002e1b9451f880f03323ef44e183af012e444c2d090870fea27642e9899b26ea15b433c8bcd075a00143ee827d056a0b2c27a8f570df5005e3fc82d500da0ccc1058a89002e16a44e186d310ca2e4467081ad1d8203348ae40c78ff201b4199805d018e010c4028a890b52270c0f1c20300a5031e036833300ba031c4e185a915120664403860d025715b48c28a32818f1fe4235806d06664d5c4db805d0fda1f244f989ab238a1ff418e812b0c1a180c5448e2f018e0d8c0ab412b94661f340638a8881071fe4036833300ba0cbc4d280831526169c4e185a50b362a244ec81991c16))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc50e83af0572327c2d841a58c9a088c32686e1013a020c1aa80af0bae1fcc4cd8901108e46a435b85430baa06e424340838dc202bc30a81a50c9a020c2828751035e257c5d586a919dd06be282864d180a13fa041c615035e1f2404185cb02b61f3445085d70c2a20140338c130fde0dfc35b85b1001e0862041c6b70c4e1854402806718261fbc1d1837f0f920884041809d1831088630a81af980a06941a28e090d85069630a843680df1f4466885ca80370e4c1be801b040d01b605785cb001e38b43449209148a00cc37991a90c5e0a5c201842480bb495c24740538bf60d8489882d30e5608841fb4047a23e020200ec5df1929005e3fc806d00ba005c1a98047003a014c03787e30d86078c402848f10160a12070c35d0b9501be029801d002e0d7c023805d0ff22efc221806f0bf20bda037c017008e0cbc3fc893d0332014c69783e5091e0d4c03791131142000c4a3805d177e110c407801d06be03846d889ab1ae60d7400740e1802e011c19787f9127a06640298d2f07ca123c1a9806f22262284001899b075e203c3a7892b0ff501be40785fb231e0f8c1ec40538ff2011c00b805d065e014c247880503c601bc0cc8253127901be00e86c280a7005c02988a100de1a24064c7d10b9501be00b805311420174023801d00de06940888dbf0d8501be00b835300da0b6400e835f0a9221c44ce898f00a622843fc805d008e0b542eb832f1356032402586d3177e010411c89ad0c9a0a340da826100de39c45ce8919048d03261af84430d8616640cc893d06aa025c8894053802e00741af806d06a618c4405401d80a61fe402382d500da005c02e832f01921f242478251127a34bc1bf801d135608c491985350a5e444c1ae84430d020d4c4508003128e43fc45583af0af20b642eb824b04fa22f445f88c11b2221c447c8995199e150c1aa81af00ea1dac07041af8a9e15e413f81af02be18d400a82ad0df612547ab8f150b8506be0d7832b23aa432a13fc11b022e16d41e587e10e3a093a13ec3531142000c4a390ff1156175c36f91e1023608ec07086fb0ed604cc19583f910be06bc07290ca8497154408e9248846334bc49e82d50ede1db486a86450782092c2c990d7231e3dec50d878f04610076697880f03320b543638db1018e3aec1c0876f21aa00141258593131600742314251802e0324128806c848f09ec12d824f111e0f2c1238e69133a266c43886d903ea2132063c6c7018d094632687c9091e066c1a940c9802e014c0368353001e032445081c9008e005c02e87f9091e09440cc80a904a70f946974251808e005c247880511421fe416a805d065e09441fb83ef031a07ea128c0170c9a011c24787fd001e056c03685d706fe1adc10cc3b10d12189c50e899b1176211c2068dd7023606c20fdc805079e3abc1e487ef20b60782064c01701921e720fbd37b1481032600b800f008e056c3fe835300ba01b4064829b03ae069432641d7844a081a064c68902d2251c4cd80c880a71fe4023801706a60174036832f01e6080c029864d100a123c0cd815b001e089414281c9800643320cdc7d111424ee41ae41258da628246df806b032602c2046c18d0765011e00b808d0de2005c0cd868f015e1ff4046848f0a0a1fe4023804b00da0d4c16c832f14121b344a689a503ae393467785e90bbe266c3268bcd03324b6c0e486dd210a01ac889812483af1b341a985d703ae0d7c207854110520a120ebc46b06a60b642eb81d70c9a0664712819d02b205fa0ebc689212e17a4317862d131e31cc7ff879312d20edc2088c06839306641b0819d892202c20cdc017011a123c3fc804700ba066c0ce86cd188626942ef835c833b005c04686f08337023400b806d091e14141a98755235603da0c4c90d080102363e4808d134a066c4d58047002e0d4c03687fd015e1f4c34781890a0a150c1d3408d80ba02340cd89ab0ff2011c0a080170a0a1f2435487fd043215b2046c19b0ff2011c025832f033a3724167808d0ff201740ce8dc9033626ac0e481b50d02005c3fc805d008e0504326819d0c06189c0cd89ab0a0a1f240578ce51a3106764d2819b1356005c3fc805d008e0504282806d06a60b6435b82c90c99066e00b87f900ba011c0a0835300da1b3487582d90f920dc435b41899356005c282835300da1ff405787d30d1e0e5a046cd37011905fe0258eb51c25050640380a92762228c2988bba808f002400b8505008e201c3268487002e110c28f875502fe01b2023c0170012110c036835305b205041bf8bbb074a0e6445083b1008e06649d8818906aa46142b641898a0a110c0c4852703360d7c22985411afa19ca0cdc19921ee189431e85430f92238a0c4c1990b15011e25d85050eaa175c326851f1e4e26744cd899f12d222ec6c08dd704de011c35b4141802e14143aa84430012017403687f90152193428f8141114205fe6e787c9015d05063e68008823f38e4070868b08f9038671c86bb0d7207dc2e640478236045c08e824f04b61d6471c847d0d16113435c4009802e14143aa81410ba600240cc8017091e110c28283530312011c1c589c10e320b2a023c017091e0d4c023899b133e000c6c088a101c204f43bd40e1802e123c1a980471336000c450899f1b02211c4ce8cf90ba6066403687f9065e145428b851b02fe) (ReplayFast.packedGroup 6 0x2b140888b41054a2cac391845f0c41037604d801701ba005c04d80b5010e2a7c57e8a8905b20fa204dc0a90e5a021c0948a090d9a012c6d986ab013610bc760803c8487021c66c4129810e336405ac087016a04a49918525010e2bfc3e493b2825302d40438aff015225349b840b5810e02d412187c902520aec06e82b184f2149453f41299c1e2a24094827917fd090e05a80170f92037404382431ce502d605480870f92253405a92ab025226744b4834b025226744b485a905622b221a5cafd05630a9c01e41298fe63fa409440b58f92021c00b87cd17fe02d2148c553147509f61d58a98848725fc5ad928e84572a5c7938aaa82af0cac36c881c8153021c054815715fe08ac1d18c7d12dd08ae0ab80a9010e08ac2929322845702a4043817682af055c1d180a918fa1a540438cd9005e00f40ffc2b108d23a620abc0a9010e055c29281ff1569055e054808702ae07fe15d817790fe00f20abc1ff0f9202a404392ab1d7205dc55b89bf0dfe16a40ab87f30c4a365c98941ff8f9202a40438afb1c1e158401e4177810e1494054408d81de2cac0468a3d0bd5050629284e6815302a40438afb0282014477d40a9810e05040288cd90f92050402883a30f9a021c0bb81b5015207fc4ce8d910b5226341218ce681532bf49db80a91896339a111c0ab167507fe111930a833f147c1bb4141802e1f243dc897717561adc04387cd0169038e4f98996816b4c2c31380a9a4e22aca048c1410f92067a043c08701760244054829101630d1470440a98122021c05d90c30abe261472f4091810e02ec35b88070f9a1f240548199069640548d080e3123a29f42a180908153021c05d8807084a06641ad80b5015219fc33c81ff0a061b3405840a9a7621f9405441ff86b6066421280bb100e19fc33c853f0a062f5429d8e1f230a1ac41158eb5192d02d61ad8199100e397c5a8804b016902ee403860d1e6e15b429f843d04f9021e3e480bb100e021c0ff829103320d1467b80ef141a32148ad8c9f0bee45a2148c80703320d1491287cd0a0d07fe9218400827707fc1a18807025619d4308813b21c6456a095c3430a5614c40954161900e0e8c8da90c31b8e00149cf92410ce9021e05d88070c1a1adc0678199068a38246ec867f0a06456c2d5808702c104ae8ad813a819f18344038199033e04aa05dc7c9100e3ae495580bb019e0a4400b83990f7225fc4bb8d8116b62eac0cc929518320fe431293b10cf10e665838aa5161a29dc56d8f6d151d0a46067880705210d2e1a89224819f02ec75c80cf002e109c3dc8979182a067c218814106fe0e641a5901506e2102a213cadb0b4e067c0a08aca819f0e8c21840bba5561f3405d91a101c6343c00b9015264229f447a8a628177033c3068807017627cc5dd8430873718349cf839b132d033e3e48807019e100435b87cd1a1e109c574888324d90fe63a98cef1fe218941d7867d07e61454743429186a2094e0cc9224819f201c1fc8e5f13d606640288e7312f225dc5d582530bfa033c222867884a70ff414882530b360b647af8902819f0e640cc88070bfa033c4f688a30e9214ac1ec936e87f3183435b87cd086e0fe44ce8c031ce611061d191de886f201c5528ae90332168433f8acb0a62014451986fd09f9102e5ff840a8863067c05444018802397a213c01717fe0fe2208c411084b0e8c5164411900e0e8c34a833b03b611040cb878687f34c2c3188ae707f22aba206c19923062612205cad923c63fc2200c19f02810ff62a188a887f31d4c1fc40bb8ada02ec451427d97aa28ca0bcc17904fa3f6a1fccf3301090fae513865087d3289456a43e5a46e1bd21e7c48301cb21741e580e5112d0f1e77386d112050efe29b809487672fb434d43ab94d6481491f8be0874b2cf4291439582da00c21c0cad5128a08e21bcc0cb06150c563c9831486e33074905890286df18fc3bb43578e9e04648f340b59b8e02d2198c63d1b2d0ca687e83c713090bee298843905f50c869218a66863f05bc4fb431d8c7a1632189cab913be2a9472782e102da1e4c48142c189920b02186c3cb061e093c39984231e1d0bee25684e484ff160c13f42f7a6762a62165c64100290b061908782855b07641a342a79de63492148cad915b6414c56841b385ba06ca147c5d7015e172c3a881b0851b0b6c36c8817111a4eb412d42898b521162143c44919e109fe236845084fb1a8c3db417b981e05ea130d2cd1509094e5428a8d20a62a3a0bdce5d15d104a64b387f30c4e2b8a06ec62725e902ee26c85008047008c47083aa8027019c35985750862037400980bb02f604a2128c00f1ae5092e0cc8096848f4b548c68c9e8473189c60c42319d72175c326829b0b9602bc3a88a4284431b84057804d0432090498e894684333dcc02641b98f660dbc2e041af86aa150c37080af0bae21bc43890a312ae247c1da86f5036217840dc41a58b6214a4450409d8c4a3e02041c8030d12020c5dd88130ca2010c1aa81990ebe02743f7867f0e6e1e6c297829b274640341bc8352813b010c1aa81990bfa213c2a1834506a216c46898352810706643088d2280c31b8404e808300d214140d281990b16201c30889ed08860d54344851509ba210c9cf839906a6228416d806103320d5437080af0d1219e4312863d1002150c4b0899b2146)) (q (ReplayFast.packedGroup 6 0x2ad2097c7cd202a1f2400b809121e22adc7c686831df104ae05487cd0f92024405dca71153e2bf45ae8ab280fb1adc05d80870ef202a400b80910fae04ac37085a525da271c5418ad714d6390416c82bb0f72294499f81f10f3e0c5c4bf84c5099a2f6c03e8143107104ae2d2838081bb150c0e086831a0d02ee56a8543151202a454f82d915f6024453881c113a6005c3eb868119ea2f0406e8939113e0d8c34e8423052902a604880a9017611043e6812306aa1aa432688a10df21adc2a185d50f92172c0ad85d70d2a06d43e9829b001e106c5bc40bb815202ec058812b0b9e1b0a095c1230c9a1adc31383530f9a228416d87c90253172c0078689035d048e058803c81f31a247b9878b0de5038e878894a817702c405d40dd918e034e87884e6819f12e459580ef068a13e477140bb807a1f241a9829b0fa602a432686b7090e189c3e4815b0122194416d85cb001e348449c8bab16f62d9c67a87fb1a2e034c2a8854f076a0882054c09101521a540ff80870c9a02a43e485cb0a0a02bc35b862719de267c6c08999088602ec34a81d323d20cec1af8549022238ac040861d0f9a116c33840bb810e0a6c326850501521a540da87c90d1e02bc2e587d319ca337c3fa818b06bd02a604380a9012302ec04880cf01f202ec04887370d8e3d3416a80e301b903e605d80910e6e1b1c7a6880505aa22b41a1915b07de32945dd40e3900a048c0f1409181c602ec048812901f21c9c72f41298176010c07cc0e3012200f2071c7c90fa603e4094809106be0d542a080bb0f92172c3af80830fc6038a094c0f906aa1f243e9829b068602441af854101761f242e5815b05aa20143af904b0106110c3f186d3187e2eec0d583f7075e0ef48ad90a3114222b416d8c13120e0d4a07cc7cd11421f243e9844106a60b6c05d87c9001e020c048835f0d6e18c42a487cd11420b5440290a30d8604bc3698c3e81770244043835f01760d542a087c90b961a3c07c8091010e0d7c34487cd0d6e18c40d240f9810e03e43d583530f921a3c2e580bb01220d7c34486b70c621f3445082db035d02ee07c8091010e0d7c3e4894d0b96110c04385051bce377c05d864c81f3021c3e481290aaa03e4188829b0d0202441af820b0d6e1524318812b0f9a228409d8d0f06a504ee2e580af0a0a1d5416d8e971afa0f94851894708ae090411f83b5027504ae31885cb015e14143aa829b0d02175c32686172456448c4088a4304ee13c4988899b133e068c14b826308aa24044238d8116c504a60488111010e02441af8355053614143aa87c9015e412c22185cb01f21a04403812b0f9a228409485fd114504ee51d87c2825302441af8631035e0b6c017835281f3021c3e485cb053602441af80870a0a1d4434086b70a9218c4071c7cd034903764028737115a3baa067c8050d8e1f2439b80cf1b61024604880dd02520b54402812306b6038c07c87d501f2374c35b87cd100a3abc31081fb0b1a0fdc62787e90ad903e640283ef07ea2eec3f4856d0ae2136407c87a914921642094c091100a048c07180dd19b20244402812301c603742ab40e3811a078a06ec0910332048c1ad85c4819f0b5440286a523da3d3415a853517763c7451940838106172a05fc191078a0fd2048c091084a024404380bf0f92172c06780e30281033e04387c90fa6024434780af053602fc326850506aa42440178442817f02441d1839b145a024404387c90fa60a6c35b868f0b9602bc282857906aa1f342a188a1017e11ac0b080fb034a3e2c1f28d7d0c6618d41fd823f143d02fe1aa84431be61cfc07d4091810e14141058353017e024434987c90f9a1adc05785cb0d1e228416d80bb06aa150c34488710f6a06bc1f28955114e18cc31a8241047e08f414783cb02c63e52048c7c9010e02fc2e580af05360d4c067835501221f3445082db01ba04ec2214091810e033c1aa80bf0b9602bc14d83530b620b6406e8091088503766f986b6819f033c05fc129010e1f2434785cb015e193428280bf01ba0d540468da9088622842ed842d0d12059466a896312c2257c7ad8871108e2eac2a38ffb1cce0f4206ec08702521f242e580af0c9a14144a680dc817f04a404387c90d1e172c057864d06a614142d882d904620d542d184430d9a0d6c0308a0900d6064c05f8159033908c604385b102521f2434785cb015e1934282894d088633544af8bab046d04a6043850505361f2434785cb0c9a04a41aa8e1708860234043850505361f2434785cb0c9a04a41aa8e1708861f4c05783530b620b6416483a7072d04a604387c90b9604a40468141810e0a6c326850508861aa46b441298aaa021c14d87c90fa6172c34780af0af20d4c28285b1072e04a423586b7015e172c278864d0bae08c431385510a9e116489188e503ea120a094c0870c9a141406ec443085a1ada054c7cd0da9026e1a8849680c710d40314087810e02a404d80dd0f5647a434a81d30196194c01e40dd8136110404380b580a2336204dc6b7010e026c57f80b512dd026e05a808701360aec0a080b5002e03742d28e450471037600b80b5010e026c54f89d3151229c416c81ed0f720ea44bf897716b62eac59f816d0656239c121846b21f23c7c02280c0813702d4043809b01ba4aac09486270fe626744b48111054e4ac2094cad50b4e) (ReplayFast.packedGroup 6 0x5c09d80e3150504ee0108039002e3dfc071c279011f28140884039804200e45418ad70046044456f8ad5138e1ee44bc897f12ee2f340018b5b17562cfc6a68e7109ce246446191651b522a6201cc021246200847bf80230d0216944e98b0302221ee401c897912fe25dc5388bcd16b62eac59f8a051a9a083c01992ed2286230a010c02106aa023c197801701c6110c2cc835f01ff203c0cc91811309038e07f808f00420d541a9829b01c61944407832f0d020704465819901e618941af87710a82267467a8939113e1a742b3830306fe0e7a07fc02106a6023c01182db1142203c17682ef0a6e123c45185d30fa202bc66b80fe811f008414d808f0f82008c1aa84430b320d7c3408353091e203c07a813b0ca234bc40983af06fe0dc4455813d017a0bfc452889f127e33d4655854301c104f689f8b8701be0c642d840f585b60b6447988a0811f023c29b802105361a041aa8353027a105c2ac8567120633d44a3889f060207043288019050e03d209ec08f00420a6c1aa835302761944071c0e3177d04ee34081c1173e2ecc49c855b19e9023e010829b06a60b7c16e846b0d020d542eb808f083a0f74418813b004a0b642d882db1142203c1de8d2f193e194415c81c10765023e011835305b622843d9868106aa123c047813d0d322504487847f0ad104f61a9813b85b604f4450408f8046123c2b282f505e63e4c04740e385aa0d6c11740c5871a17cc06285e681770e2c0e18f9e8043008456b80bb01c504be3dd897481c72a0c72f80e30257005c072d24304f102ee0108a8301762b5c071c02315be271c32a87b912f2000c4228df1155903762368a35179a35344968003120218c43718e5d040a230c3c683dd080641ea05dc0bb1505020e1c68fe51ab9008601088d10042020c0118b0b0b362b9405d87b912f22f340018ab5101e232c0cc863d000a13bc1bf89928043020c0108e5f012a03743dc801704f2203c20640dd9cbe25e44bf897700062d6c5d58b3f0b4e25d45e6820f1a9a305462986810066230c8b28da9152d0256011919e8043020c04a80dd01761ee44bc897f12ee30545e687af16b62eac59f8c531a9a083c01c8681125a28d4019827b040a230c43e861922ca07e44818dbd0892008483e8da914c90376011868113ce15e405d87b912f225fc4bb87af16b62eac59f803301ba240c2a185470c9218f46cb8aa922ca039206ec02305b60b6455e80d39b522aa204ac0830176025405440bb84f2232c0108865143234ba04ac5370f7225e460a8c530072166c536880f033200649bd80948153008c4e740918a6e3e0433f866d0009020e04180878b4e2a02041c02313462a4c05d801714fa1ee44bc8c0301060d742ef8543004626dc54988cf1091020e0118bcd182a2a4c8e28a8b09ea26c42b1869880fb33d449c889f205a1a7a021cf2d1fd500e60e08eab12f230545e68c1d0f5e353410789dd203e0814015852c8047010c03e88070072008c0488083010e1f242e586510a0a1f3420880fb0d6e034c1aa408380720e8c03e80430e6e4e7c6e3806185a6051201cc07d008605e435b87cd0f92024401c80870a0a19441a985cb11420d5416d854300c2020c03e93b10d6e021c40387cd11420b6c3e48199068a0fc48ad822d06be18c409440618d6e00e404383550a860d4c3e688a105b61f242e580910ca214140308083a0c616c2030c07d010e1f242e58199068a020c0308a32810701f440380910fce0a0a01cc07d0f92020c021807d0e6e00e43e6897500fa010c06e8737007202448fe804300fa1cdc01c87c912e602a42d38b5d152d0376048804300fa1cdc01c8a0d19ee397a021c0430746477c06e80e30f92024428286b70b9619443e683551142150c095915f0b6104ae03e804301c6201c048833b04a5038e03e87c90106037603e80432746021a054cb5d1531010e03e8091015218343e487cd01ba19441a9829b0ce622840e082db0086141435b87351e6a24e44a18bab16ce229c2b8868f149a02f45b585b906060d943fd40dd8152021c021c04300f902a63e480a9010e0a6c1aa83530fa6021c28285cb0bba0244328873512723cb424340a98f9202a4041807c81531adc03e8807012202a453585a714d214dc0cc92d52762184c6e3883718260b4c9bd877703c20fca054c0a901ba2c145ae93a681bb1f3403e80a903320c4480a80dd15b22adc2a183b112e6232c44086250e9e3ae485140dd8622405400b809101ba0c4409540dd81ba2d7455640a980fa02440cc80a914ca29ac1a2884f25aa47ba054c07d033202a45508ad7068a213c96a88d081531f3403e819901522a8c1a2884f25aa25ca054c07d03320244054832f002e09e442792d5141a33dc8ed40a980fa066440380a901c62a641a29181109e4b5433c80051cbd038e06e85a70b36405416d8aab104e02ee1a280f28153066453e8a83068a169c42792d5150101f6054844100f902a63e486b701c602a43e680fb114202ec32640e380fa02a405a407d8f9201f432680a90b62172c04886510f9a1adc45086271455034e2d8854320c502ee313812880fb02a4048808700fa1f243e680d30b9e02ec071812b951a29f45318b5d14fd034e043807d0e6e1f343e480a901224bb440c92b109ce034c5ae8a7080fb02a4048807d0f9a04ac863812f21e2))) (q (q (ReplayFast.packedGroup 6 0x3b8c80a41798f7225e40018555108a07f455941418bde189c2a785c30cc612842d483a4827b013c54487b912f230546298bcd012204f47db85ef0b3e29fa09eca890d021ee44bc8c15179a05144bb8bab12fe2d6c214862f1cce306453f87d120dd034e3d9813c804b16a4012409180461de402780071526050401e815f02f2081c01187b912f225fc5ad8977175628d43408033160638bc0488e6901a505e601187b912f2305460e815f0f6644144bf8b5b12ee2eac51a868100662cfc45d8b03157a399c163807910ce223c0bc8aa9257201fc7618ccd178a07d4335417980461ee44bb8bab0d0225fc5ad8033146a2c0c73382c712f2057c2bc820b108e1de42aa831102c21b8404885531de60a7a048c54f012105860118033065621ec16b88f716224994717877482bf008c3dc89790d023a5c4818abd05b22aa41a1910f03ce462c3e892648143263c3f080578ba64b52027c023000e015c02790e10046155432a87b912f23054629884500062e041068ed480e7153c146404f8142013c02b80070f7225e460a8c5306ba1a043dc8979182a2f340a28977175625fc5ad803302be1b8c461863500e61fda0afc135016629fa0a2c71d0fba09c434d41358f7225dc5d5897f16b625e406e8389279503765e688db0d0200cc49688c30a123eba059c80f1026092c88940a180ae13d40038d3d0f72174c0ee89788123008c60e8c150d02279c16b832b12b606cc48191050db206ec0598b7880af008c549804f000e008c10586810f7225dc5d5897f16b628d406e813500ae2c5479e8c370b2a306202bc02301222b3c1ae87790dc21a043dc8977175625fc5ad8033146a2cfc4bc8c1d182a015c5bc869d0d0a13340b0802313ce0b5c195895b0366057a02bc0230ef21b844808c150d02279c0dd8161058e0cac0a288670db2015c20f84cb12063a5c05084c30d310586011916524862aa20a2c023038606ec60a868113ce0b5c195895b0db21c84481835903650246407809122422efa09ac02304161a043dc8977175625fc5ad8a3501ba25e44f38aed026a2c5479e8c37181e30640b7827e826b008c57687b912ee2eac09a85f9028a3ee20afd1050e41051600c92e90edd04d60118aed00e6397206ec0230f7225dc5d5897f16b625e44f3926516220ce460c87f5089218940b786af11e247e4019832b10f6211c4b381f308a1013e0118141009e05843dc897901ba000c3e88b8081bb001c3dc8979179a353460a8c5312ee2eac4bf8b5b0caa155440780dd0d0200cc496815f0ede051412b81650dfa221c69e8b790fba04d427d81bb05e2292a0afcbcd1a9a057c0c88645118619e437185f882cb203c3b787a30f4a14bc00440dd8f7225e460a8c5312ee24445d5897f16b6000c340803302ca299c53680dd040d05963dc897912fe25dc5d5868116b600cc0018a1512f230540e08b9f082e314c4bb8911175625fc5ad862901bb1a042a4890305be03720b0c04f02c21f4453f416180461ee44bb8a63167e4384027823314fa05840038c270ede05144934163a68e01aa0a2c80f0289058601190e1000e2a143dc8977233a298c59f823314fa2eac40788cb21ce091a0a3c5490a9615342fc84831f021614628404f828219540038555009e13d475c87b914a225e44d9884514e9013e27a8a8d14c641bc3dc918b1832013c4bc897703de07ac60a8bcd108e2eac787897d0fba2da43fa83651169051604891210a6e391c048414391964b5412390ef22b61cac16993388283008c3408a7b15261ee4517897912fe25dc60a8c1d16b62eac51a80330286050458a82131e7a303c5f081a91831050601186e114f64ad45cf84cd15261de4257802313ce050479788388287008c3408033146a499460c87f51a2a05bc75188d682830e0c73a413da24e0c5a09dc02316161de45889211235e29346778ff1053213cc32c816f11f5039638b85e31a7901663ec89a880ab0ebc7214039828e1c4402a87b10d061a1c0b6803910c6222c46289050bea0164122838f076219bc761407d96621c443dc8979179a1f740a383a90f7a248c2f188210f7225fc5ed8d8112f2305413882bf0d421e1410e847714c101560a3869b099609c427d4009859a0052003c023000e0024378403987961d646108f028013008c00380091e2100862a183c68013001c00480231c75002601180071e220154468802300aa00840038e5f0072039400440558046001c010865508d601f43dc803912f225fc4bb89d716162c1c5e68d8116b62eac001820f13822ff46808c0f049e1fcc0b788cd00ee0eec3578035258e166c35f87831d4e07c402a407780ee0a4c160407d8046001c010801704f202349c2403980461ee44bc8c1518a600e4001859b17023a146d489d50f7225e45e6820f1a9a25dc59f8bab12fe2d6c8b284288073008c3dc8979182a314c4bb8bab12fe2d6c60e8f3d162a462c3fa93350fe61a0438a8a3502de13dc18683151e92235a010c02321c2001e01c8355004219341938039004201f400b800706a501f601c835500421934193802300720d4c0108355022203d4247864d0bd20a6c3bc8681000e16c409d86510da60b5467081b5033602bc4d8807d131e156c4a9830082771a0459781c111d9001e088808f1b52001c4504039804200e466c40e39b522aca01cc0210072) (ReplayFast.packedGroup 6 0x3de403987f5075e0d8c16a86c719b2038c1ad8041040603a404587a70a660492056c0ad1512068c3dd8ab2815b016c0568f9a818f142466640ad89ce1eec2d281aa80b7031c039835300b60aec45087d102b6003c450864d03ae077202dc64d0bae07740e1836300b60d7c3f187d10b96056c00791350d12266c5e686230366222409e405b83860d8c32685d703ba15542bc8da90b621f4416c85cb02b6003c344822502aa26744cd8cf910e22f344238e710722188c0d986f50de6016c44484091f4e214c056831a82ab089434482d9123239a46668299076e0b1c0d9898f1322254c43889570aa61bd40aa826507160bf20d9ce71072206ca0e1c64d03ba2284001899b03860d7c89a85cb0e4a27c436141c391420774001899b0386172c0078e2d03921ad20e1c6c70e4a112c2908296828f0d7455b40c7818e0aec0a341938f7225fc4c38976828f01cc0a387d11b7e1ee44bb8bab12fe2d6c4c686cf1291051e53387b912fe25dc5ad8bab0d9e2adc3928d791295044e0a381a2818f031c03986c70346044c21d81478b52066a063c03d00e6051c21e835b144e035c0c98571018e174c4254147828e01ca0e0c6050c0201aa0d9c6230409051e363811393fa4982083cccd1c5a0c7c66840f78dfa1f1a05dd0ef0332092c889806b020e4644260409d877a0664125834518fd01ce02780990caa0d4c14d81dd0bae001c2aa807306be03dc05785cb017621144b0899b013a1414347905319de21a43be863905260c3c44982c50416081c36a409d800e155402783530bae026432a829b03ba172c422899b013a003c4b3409d8132203c0038555009e0d4c2eb8655053607742e588451336251c2fc85cb04a238b404e844281ef013c03982210132203c370804f06be0d4c14d81dd000e1a0407b81131142081c3188549028e178c3ed8757131e12fc7df4147809e0d7c003809905360d4c370880f01ee044c45082070a92077405d86810bae051c32881c11a422f047cf8939071a2eac5bd891119ea096c72e8f41146a06cc46b845520f5051e027835f000e026414d83530dc2203c07b811301662282089c1dd01761a042eb82db00060e14518894713363e7c4c789891f9228d40dd8d9110e222e40a386990a961534221841f08fa2234089930481ef013c14d86e106be077438e871b06ba1f442a486310d020d4c0ee85d711420a8c16d8c630bca42243b4850880e701cc003804f01320a6c2aa83530bae19540ee85cb108a2482039c04f04420a840038099009e0d4c069829b01ee1b840ee85d70d020b6c00183851462251c4cd8f9f131e26240198a35038606ec6c8887111720a7c26580728543001c04c804f03ba0a6c388850501a61c6c38e86e106a61a0415087d105470d4c0ee85d711421b5c16d8959131e26240dd8871117201ca150c29b03ba1c6c38e85d70bca024407b86810006251c4cd8033146a14247d783ca853f0b6c7ff86d909022c8a14cc765215e0c3a14bc1dd0006266c3fb880b075e21042d84295a71a430c9344099809e0a6c04c80068047008c192405d80460172148c0230c9d0a3e011861e851b008c25a42898046296a143c0231701080601182008507008c79e427f80461f3a13bc023261d09c601189e284c7008c993425380464cd2122c0231d09090e01189d4847f008c870423d80463c4211bc02320e908c601191ca845f008c932422d80462492110c0230de10876011920c83fb008c95c41fb80464a220fcc0230d9507ce01189e683d7008c58841e38046138a0f0c02315510776011848e835f008c54941ab80462b7a0d4c0231629068e0118b028337008c567418b80462bb20bcc023075905d60118b0a82bf008c53d413780462af204cc0230c9a0d4c2478099015e172c0078225026e0a1209ece2d2246266c7d392b2826f1a0416d8003070a07245d8894713363e7c0198cd1146a399c0dd8a3a813319342aa86e10fa2008c3408353091e175c45082db00060e144a3899b006628d4733832b00f20f2c42c888f027a1f7404c8f9f131e26245a38871117247ac09b9126827b0e1416d871d012239c42f789890bce276c45c813702e9024638e8608809f008c048804f161604f474a8eb9160a13d43dc8c191a7a25e42d7912c827b008c0278b0b15161ee44bc80030fa22ad2069c5f9101e18f46ec40918046013c58587b9151625e400182071569013e011804f01221ee44bb8bab12fe2d6c51a8681006636044bc90e120ea034c79e8b1518321fd499a862f061e0b5c44988e9027a0d8c46b82d917c2240c8218dc0827b008c02780910f7225fc5ad897717561a040198a3520ea001c2aa90e101a63cf460c862f058e18ac11c86bb0fea48745c0820b02be0ec414840d380461ee44bb8bab12fe2d6c4bc8c1518a62cfc5e69075000635347388b810852459429289d481230244069813c82cf1c6c2f68d3c81a71ee44bc8681182a2f340a28c5312ee2eac4bf8b5b1202013c0038555125a00cc51a81791ce210a412d805b054618bc734885910f6239c47b87f71c5a059c01e85790316034c0cd855303f236f420282888337153c2ec84a10b85062e003804f0f7225e460a8c530d022f340a2800312ee2eac4bf8b5b02f239c4214862f1cd200f4481819b031506761ae84f483171fdc1d782070315066e2ec82a08317)) (q (ReplayFast.packedGroup 6 0x203c0c980f30146444c1ef8cc08147203c465819913260012044c3630962023a043c087114207741a98003122622ac16d80a300620104039880f0322022422180a506be18c42a484530b3216241aa80df012e04cc16a898b144d02960c8880f03ba000c45582db0c8a029486b80ed020219e429a82d513160a32052c6450322203c61380970cf216c43078ed107d502260c8880f114207741a9800311560b6c044807314ae054c96a88cb077e008c0c081830ca23b442d8834502120fc40ac8178810f028c02080a514fe034c541859b150a021c0a9c191101e14dc5c540d38322203c0398a57150216843dc8a8512ee19146138b3f012e19e453e860f0466289c53140a5814601040188073014a034c3dd81ab012a034c3dd8191101e14dc5c580a881a70644407855514ae1eec0cd85a10316191404b86790c1e43bc1698a2701a60dfc0b9858e81a7066c2d0818b141a06dc0af40a58322203c0528975155a14dc5c5832c814b04dc0c8880f00e6295c21f87b90c8a25e433c8bcd0ba643bc0e587de8147028c4508073008200c41a981ad0886077400188ab070a0b6c06983550bbe16641af81010d8e0292080c651141a3b4467b85b081a701cc020803106a606b422181dd0006244c45582db02020d7c318854908a6162406980df0c1e06643a381330d8e054c89f844b019904ce3288a0d021a0d1476885b082030104407807300620d4c0d6844303ba000c4cd8947070a0b6c09985d3036a1b1c32881010b9602bc00786890ec60b4452289510fc211343fd898f076a21c42a882188203183c3a390ef101e1dbc5fd852f0cca00541268100826707741c282db0ae215b45ec8885017a10f4231813305fe070c452889f12a6172c057800f12ae263c3448e6f1e5906b60ee838505b61b1452b83550bbe029602d85cb015e003c094868912a1028e0208073014a06b410180a3035d06de16d81f319ee078411988ab183a22ec7738da705fe375c0db811d06823f0a0dad0ef05a6183c3a3844b0f5a22b433281d08147066c3dc85a1031625e405185a70159028e3dc8977167e25fc5ad81370c1e43bc3a380a306fe06d43638a0d02be08cc67b81e0836b0b4c407805b07ae097c10e40a38c1e1d1c3dc8977175625e445d8c1d05b6369c0da80a30d8e057c75187f50fee0dd43a7822f0c4a08ec080c1010b19080e0d680a50ba601040398265136e29fc5408d3d0f72080c37e8977151a2cfc407876f0b4e16846d88a83150a298c877823317f629f43328d9684cb06b405280410ba6401c2e9897521de35740e5c2d306fe203c0cc8d511f7a0fcc5338345075e40540e541ad808201cc01881ad035e04dc52b81ab0a860b6c362805b13a207aa0d6c041014a174c0d6807314fe26dc36285d300b62a34101c7b91a7a35744bf897707122d6c5d5926b121106b603986c500b61ee44bc81b3179a367c5df40a5835a02948ed8203024908262d0819a84071eec21f40d3901e228c29785ab1bb102960d68031008201cc40780a514fe2a043dc8977175640fc2b8856d17b22214627843d0266070c1f39216814b06b4018804100e6029409b819b01a604be2d381aa81a7203c2b8856d17b22214627843d0266070c0f58bd90936034c0f08b5d02bd029602081ad006204bc40780730ada2f64442843d002a04cc05241c38e4a1dbc37d911925c5029640780a503324b2c0698f430cfe4c34124878f0df6070a0d6d2d50081064e29b880f1e3219d40cb80050e8e0b34267415b901e0acc88988128063081c01840a1901e232c0cc92d50c7e19041b084070029023e535819315b100c6047804100e606b41a9835511420284221837b0c7a15e41a988a103ba19541b98003133622ac16d83b1039205b47358030814307741c282db01c2073c2e5815b0d121dc405041ad811e06b472f81ad011e010410180a8839f203c36285370e4a016c26781910c820b4c0e7420380e6080c4fc80031c29080e40785371336232c96a86250bfe0d843f987470e9e2fea0e7c3610cf506b6047804100e60384839807300820384047815500820d7431e81ad03871ee40d9c97912fe25dc0018b5b1756299c3678ab6835b010403981ad0e8e17fc0cb8796835b0b5403986c70082203c83b91ed056a34ba070c80f0c7a3e0407085ff0e8d055604a81aa81c3203c31e8f81099e0b4c1b040d3814a054c7a1408f808201cc52b80d3040e023c45081dd06a6110c1af800308a6251c52280e0811f01cc02080d314ae023c092c19b0b42062a047c04101a601cc52b820723b6295c3dc835d12f225fc0018b5b15562abc9538c5f156d016e39281648083016c02082bb011e0d4c45083550c9a077408880f51b5204944cd8bcd0fa2056c66541258b6207742f48651123239a43e885cb02b6003c259868919960edc7ff898f0a8a151c4b48218811f010415d805b0ef204940aa8a890f7225fc4bb8bdb16b62eac59f8a71034604442d380e3153e43e443a9165037a0654047415580b6010415d85a5024b1de45418aad0f7225fc4bb8bdb17562cfc56a891914d606ac08885a91b522a6477f887522ca06f4047c30f058642e2020c05b008201cc16a83550c9a1b1c08885a308860d6c4328ce10096023c0d682090116049421c81ce815b06ac0018aac8083016c0888bff015a016c25885a50fa2) (ReplayFast.packedGroup 6 0x405401887b9010625e44bf8977179a30740018d8117562cfc4e08b9b152a42c409691650eaa20741ed809c810b0cc4012407b86b6066404f400b80622a3c00582790f7225dc5d5897f16b602141b18a770d9e3b52005c031004a025c00b8a8f00f604ac5748b070d02277c0058549015a486405d890305da02ca05dc63109d502ce0188bcd0fa2494a056c5490c621a0416d8c63211221c43b48585131e28c43718090801700c40128a8f012e066400b807b02562ba42d08acb166e02f4199820700622c1c34080070aaa2a3c143826305b6000c4a3899b1f9228d4050832b11ba02b400581bb0606229449f869b1d9e1a72056c20b14760d7449740a18c720ed43fb40978062013c0508ae91d5a168404b40a180620094027835b03322a3c05092cb0f7601a403282cf0f722ae488983ed12ee0ebc5d591a31cb2024a050c03106b60664232809f8d9a027c0bf4097929a2b2a03dc55f1596490c58f404388c21632012c02500f6078402181af04f2057c01887b912fe2d6c16c8977167e07c418d80df0506306435f86251c1a08c203dc043006200940d78279050607ec60c8da904610096021807b0ff200c415d80251512274c78f8aff153e29c487c8c190f72303c16c81bd008a05bc4bf8977076e020c5ad8bab0d7e065433380e5103900963fc8031004a3e0c04b8a8e804b1fe40128755012f4b7c3fc87b90eaa303c4bf8977183236045ad8bab0c5a18bc3aa85a90cba20ac1bb832b11ae07c4044c8e7018100963fc8031154a29dc3dc82d903e2052c4bf8977037a0ee41db8bdb16b62eac0ca832b058620d4012821a810b2ae417c8a7680f7010c15d82b10062010c15d8311010a2a244e98f1f15fe038c5388c190f72303c571863912f225fc4bb863711ae2f346c08bdb16b62eac75b81ef1fee270474986bf08e601ec0418076810b1494018804326461d5460792df075e3b8c94340438246005c105803100860a0c0d181a9181e02143dc40438246010c00b809701122a2204bc123008600c40f1801706b6082c04b89d31e3e2bfc54f8c0f0f720b641db83af12f225fc4bb8083179a36045d589c1013a12ec49b84c8813b093c41e81870f05025e0918043002e0226027820b006216942d484b1129a2b2c3dc8755181e02164bf8977183236045d5865d06ed010e0188017010a010c0fe8c0f0351021600b803114fa2a3c06a8a7e808700c40218f1f1566072454f40438062005c02785a50b52010c4a687bb1555010e97684e71c8a0722018c08501660d7c018832f002e022404e80ad008628341f0880f03324604125818f021e005406b852f26f61d1c09340438062005c1978089013a0214059835f06a6077452b92d506aa174c2a0809711420e1405085cb015e1a2402140a18d8a4b5452b819900b6073c0758023021227244d740978112027452b80b3010a025c050409d81120664056880f010a02cc1af835303ba00c400b832f000e0a6c04e88a10006251c4cd80bb0886283412b8251031e043c0b280d7110d02ee4078247119602ec1d78625001e1fea059c0b3010a2a1404480d30692295c8ce40d38112203c04280b3150a001c06986250c6217e46ec40d381662a2c0038031011206bc0428a85002e168454092d50176174c83781488177203c0a140b3811200c413c80ad901e0b5401880171a5e204c0cc915b0a5e4dec33f900f2465022604286c3011202140568031002e0cbc05982bb11420ef40748d79022102ce4a681108113021405686c306be0a6c34080070c9a0d4c0ee8031002e022415d88a10fa208042e581691bb502b6042803c81131b4c4b24087979a3edc7338428810b00c400b832f1c1101ce0d585a5034501be0568a8280831d1c0b1403f810a259c59d8aae806300fc0438031008201cc037835f01120d541a680978d8a14dc1af8549101e0d4c96a88cb012e0f040be87d10b9602bc007913b0d121e8c80780b2812f232c96a86c50a6e0d7c2a48631101e016c2d585cb015e003c191850d0d121d1c8078489029e105c04b899b0ff60ebc059c6db06fa0d1411d85b105b20f9204bc1dd06aa177c4858bcd100215a417987e0811f31bc3f9408980de021c020807314ae02cc05d809680df010401f8353010e00c4039808901ea01bc40080c880df251c6d4815b0b6219440f8806e811301cc0208087011e022202ac7d1151900fe043804100aa00fc0698e5f00e6119c05dca0d0322203c04e824b113202ea069c055007e397c02a803f010e01040398097901e027405981990496283488980bb13261cec16981f7002900fe0438031008200fc1e0808f0c8a064440780ed21ae19e40c28535029e0a32047c6450322203c04b8679231a3e3a01fc055010e0104039803f03360224097403f810e01044078199091a0b344c98d8d06fe00fa044c48b011243bc169880f03323ef44c983f3002a001407840898916203c4428571002a0f64166810280ab0104043807314ae015405280a880ab0104039808700620154020815300e6119c407836301121ee44bc8bcd21361bf408c87d12275022652b880f15a2023c31887251dde046202ac0a50d8a016c52b846b101e0d8c04485df00aa1ee44bc897f12ee2f345ad8bab21361bf41ab896715ce1b3c5364055901e0acc5df82d50032444c37e87470e9e015463940a58d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f442e58de7091625a44dc8963263d017e01885050eaa08841a981dd0daa2284105894d0006072422189471336114c62e80a11ff621a4263404f8062001c282806f0ca2009402785790eaa19541a981dd01ea36a42d881f103da34341dc87d10ec2172c02f84f122460ffc40e406f804a013c1b1800700620884282875506a6175c0ee894d0652110c2d882d9040e1f443b085cb0d1213c40378d671a8231cc7ff898f0c6a0edc2a88969023e0caa037c6890eaa174c2f285e30ae202f44e2838b040a222409e85ad10e20ffa02ac7310125013e00380310a0a1d54025c35303ba1b5445081c9248616c2012c031000e009436a80458062001c28287550c9a07743e8876103ad010e4c789690181009600380990c9a00941af859d0886165c4a68354804b001c326802506aa0c9c00381dd0bae0d4c01885050c9a0264012835501ea02342d880c50bd2082c3aa804312c2266c4d090b1013a1c641c5903704d6276a021c46b018a17a43aa8693179a270404f8bfd040a096c46e8043008a26744b48e390c32240c0c4868b004d011685889190795010e02586cd06b6082c03a8e69077220f44ce899f1a1a33e46c081e706321e0c11a80df0a2a0734082810a804b001c01885050eaa19341a981dd004a228400181c913361ad43f94025800e077401885050c9a02644a6844307aa0322006c3b51f5d002e5ab87db0bbe2b52003c00d06c600c400581a9035e001c13c87b912ee2cfc5d5897f16b6057c0f9828318321894012818b10d20114083804e804b36a40f081f11c7e34ca006c031001607ec003c0430062002c141800d0316001c00b82271831001e005800d0316001c03b8024809f1f440f5400d801600c40038043035200949218017181e0ebc006819b025e122c06b400d929a01ea003c00b035e0094027812b031608240058031035200940d7804f0256062c021828300aa05d40f98007128e266c129857f0fe5001e2358681000e155460a890305de1a6c3898207001a11543e54043801604dc0378043031600c40d4802500ee005c0fe8c0e80ef157c104406f8016010c0c581750d0206bc16d803103520a0c02a8d951d2e15fc4a38c3680ab05d42be857b1aed010e0128031001606a4921801701aa0782005c00b0086000454687d1004a010c018823f00163e0c4db805514fe01bc542807714c627e404182610c6215244ce899b0b4225a45e6890115023a4c7b99291010b1b242e0811d07b9020e0188097047d01de54280170b42157c540406f804a015400b8059a48633dc0778a0d190a456c771404380aa005c03782790016009402180590002157c03b85a109a101de0008b4c80b3002c02a827900b201bc021820d0eaa005c1de80250caa00c4003824513ae259c31885490b4226744cd899f04ee31ac5e68d811c16012c4e086e301be1624224845703ca0b0488982b91371010e02a8017077a010c012406f80b2015419b82790016005c18880250eaa01bc0418085128e25844cd87f325c23a9c31a8aaf0abe49ac560830f112602b42388076815b09bc1628782810b09e4001855f087d020e3aa83110642000c4a3899b0fe649ac75386250c6a1634224807680df0cdc00b8311006204ac0414059840e015419b82790016005c1888025006200043aa8059010627d403786390c6e15fc042894713361afc35c87f5053a0aa2042c279002e000c2af936280df1d543f9859b133601bc001894d26c5020e3aa9219048a000c4a3899b0fe649ac05088690afe01de35f82a90d710166042801680ab016400580830002015202cc07701060d8c02786930016009432a80bb0f7225e45e686e301ca27044bb8bab12fe2d6c5ed8d81120230740008755181e4b841d487f302de272c127820504f6096c46683cb10c223bc43c90b113f63b6c14e80b30db21aec0e287b10d160bf418084a100b101de01280830176034c1b1800b0caa01dc3dc8979179a1b8c4e0897717563074072875507521fcc31a80ad05b221d45cc8970815b1ee44bb8bab12fe2d6c5ed8d811376299412788cd016501de027820b0f7225e45e686e3138225dc5d5897f1b0203941b1865500021d5460783a90fe6189431a80ad13762a8c46b89fb105601dc0cc86fd0a2a169c33b809321de12c2056c7b912f22f344e08977175625fc6c08c1d0159035e0cc835b22c64b2a056c2d9173202b2069cda9010502ee1038082813f27045fe820f049d010e42090c3052a001402140978bf2293a041c0830016000454687b9136e29fc3de835c8107002c0128097013e1ee44bc8c1d00062e6c5338aaf01062a543aa8044810719541888082813f025c02787b912f2000c55785a11556166c4a6806e81071ee44bc897f12ee2f3460e80031b022d6c5d589c117362abc4348755181e306431c88d705260a7435d86bf0f62114c04182c0812f002c01280970f7225e44bf8977179a30740018d8117b62d6c5d58b3f13822e6c533809f0dc6039412780bb202a2a540f8814b1a6605ac75381ed079502ee072824f119a195418880b38eaa303c60c8635077620ac0f780771fee11cc35f409f8f720d740d940978016082c04b809f202a1ee4072808312f225fc4bb8bcd183a000c6c08bab13822e6c54a80ad8eaa42c404e409f804a1ee44bc800304160c8204bc20b0af2002c0128655010a) (ReplayFast.packedGroup 6 0x1fc01483130762090a014c6550f7225e460a8c53125a04d4014807909e901fe54c91e305c20e5203dc017002601da03cc0030c7a203c0cc835100a619e203bc00300a225d203ac003002e004c05a404d82da207200bc04d002e000c0ba87b912ee2eac037828323161fd40f383af1f21013600180170caa15e40268ab513ae1ee44bf897716b62eac935806f160e34043de8c0f0fe60ebc1da8a071f2101be001833b01fd013e0018607101e0cec05f86fd09ea1dbc3d4404d8f7225e460a8c53002e1954496804d009d01560018c271aea0c72027c003067603fc143404d826a01160ce80288087169c13b40298f7225e460a8681179a05144bb8d3d0fba3c3c1c489ef083a08142ae83c2802f004c0398013249a1ee44bc8c1518a625dc4bf8b5b0026139c5e688db175600a4043813506ba3de2009c013002e04dc0af802103c207f491440258bf2420a00bc02500261ee44bc8c1518a625dc59f8bab002e15e4022804b008501164bb8bab12f230542fc856d082e01144bf8b5b06ba41a2012c0210027005c01281750d0204dc0f986550af21ee44bc897f12ee2d6c5d58b3f24d600cc00981e105c2288403f816d120607d40ab40138f7225dc5d58979108e30540018273002606a41ae813a808f269c00140258f7225e460a8c5312ee2cfc5d58047002e010c01285790097003409a8aa125ee0ec40554047802e010c01287b912f23054629804a8027000c19e8c272186265c00280150c16004c2c6852708c23954023404b8f7a000c09a8273160d010e00189a7050d009600b85f90ae215b401280430f7225e44bb8c15175617e42b68417008b0d7427a8eb9256e1a6474a8b3a808718f4613831d016e17441ae8b77094a09d2012c0170bf215b431e8287101e221418e8f81189d005e2bc8017005a009402187b912f230546298977167e2eac4bf8b5b008a29cc1198aa0808b2f3446d808714e208cc54f404380061ee44bc8c1518a625dc5d5897f16b62a545338ab3156a3ce47348919118617bc6ae837f23bd00b609b81a303c207f43dc897912ee2eac59f87f51cce02aa012c017004a00b43dc89771756010c57d8aa107622f12021c7b912f23054629813480631804602402d8006036484186050c02280a012c007050e26fc54a8ab3156a1de434087b902ce25e44bf89771302300c60a8bcd12022d6c5d58935028a00cc73488c30bde35744d88cb3027e04e41ae86270282212200bc01702ea068c34087b912fe25dc5ad8bab146a009401040298f7225dc5d5918b0fea079c1d7880c804b04dc3dc89771756399c4bf8b5b12f2211c188820b02c2000c3dc897717560d745e283af17e1005e00b8021800607fc4b54017800600843dc897912ee2eac4bf8b5b004a252c00b837f18f900960128003182a314c5e6833d132e12ec1ae84f51d7200a43ee8b0507120e1c01980c68053000c5e68c151c462bf40a28086804b000c19e8ab51c46051a010c02f0005005e3dc8d5d12f225fc4bb85d90bca2d6c5d589d301ba2bea003c2eb000700c400380030042005c28281dd033200a4221802506be00b436a80e706fe1f443b085cb250a1f72016c0070052110c012835f000600b42df40258062000c0108017000e490c01240298006001c01880290042005c2af86d51b520152014c00700620882012cda90da9000e003864d00620884001835503be001c326800306aa0c9c00380310042005c012808d0da900960108da9002d000e01880070a0a1d54326835303ba011445086d50006084c4a689611336110c3f9819f0fe9008601880070a0a0d4c0ee804f06aa00841af8025114200a420780c88053001c1a980310a0a013c1aa8021004a0a12013c5fb0e5e0bea012c35f0bae077416d8003070a266c0508ffb10d220fc4c789530ee20bfc345868d01860132010c007009e0d54018850506a6012c0108651004a110c10388f303ba177c2a187550bae0b640f881ed018a3444686868b0d1a0ee401386330796013404f80c3131e24344b4856908de1afa013c1dd0bbe1d542eb87f304fe023c4ce838b0e2e25a41028de9061d009601880070a0a0084328804b06c615e402783550eaa0884349835303ba11ac10385df004a1f443b085cb011e31cc27883ff0c6a235c4b48762804b150c3aa85d703ba0b640f881ed018a3444686868b0d1a0ee4012863305ae0f2c4748043013d00960ee85df0a861d542eb87f304fe023c4ce838b0e2e009c12d88dd03110086105804b0af2001c027835500621414110802506a6490c03d80f50b62110c10381dd018a1d542eb85430bbe0084319863500de26744cd895319f225a44388bcd1dce38e45fe909b079e00a480f406f8eaa42c403c832b0796226c04f898f132224344b48d81023e02b406184750ad100860ee85df0a8603143aa85d70fe609fc047899d13360e2c38b895310e2096c014901f0041012e00380310a0a1d54025802480bf0d743b0404f800e0094027835f00be00b402ac031000e1414328835f0eaa0d4c2eb81dd040e4b842a4899d133625a45e6884713821b8c3e887610b961f1416f80f8805b001c1af805f006208842828353129a110c1af875500de16c416c802d0b961a244ae8206805b114c3aa820700aa4b8421590ef133a037c5ec8969227e033435f81cd005901be3aa81dd077a)) (q (ReplayFast.packedGroup 6 0x6e41f886db10e2027475c409f8006269c01185d3101e0cbc0cc86fd0402026426a809d07e20f143b788fd0df50276001837f079a350c3a786fb122a3e4204cc003134e008c136404f94a63ef40278be2812f000c0468077008a01dc004832f00c3000c303880f0332460404b867b0bf60d848988060812f18fc1654095800601dc046802f134e397a046c00300ee203c004832f012a02340288199141a0434076848d059a0fdc1fa837f22620ebc40f8d22812b01dc004832f011a024e00181991a5e24f40498183079244c429a93c91a45024e00184131279023602c80768107000c06c830b03b607042b8407780ee00f2040c00322b628e45079049230d01de0018009016201dc028814c80ef000c8b380b480eb000c2d389a7035501ae232870112e5019e00193191fd9004e2f2801280c712ac37d405ba106000a020c069024100ee5f280028067000c026805080270e243f04009801200cc00982830352303c11c8c1903fa068c31880590315004e0018009026e004c404815f007606ac039804103c22d740f585a7033601fc05440418012004c01d807300de0134092403b8006269c0018009002620240af8033026e068c313803b03c208cc6848a2080770024019801300ee09c2019c00900660a0c0d480751832303c1d781fd00760cc4054403b9dc608c2019c003001204dc009880902be00cc0d5822d007607845ae81eb039e025201dc013001204dc019822d009a0cc472f4033800620240af804b03c22d741ae81ea805b000c19d8e2b0066187200bc003226228b2005d22d0005002600b800b001200b401d87b912ee02345d583b102f500ee01680830012002c00b801300761ee405387bd1d5900ee001833b1c561874034812114bd00ce21e80690e5e0484019402d810600240058017002600ec0168e5f00a2000a016c6550d220d7495587b912fe25dc5ad8bab005a4ab459d822b18be2a8a01dc00301060024009803b032e0e8482a87b912ee2eac01fc35d0006019419d91a3075e21ac89e8f908077000c009801700160024041803b0c3a12ec01f87b912f225fc4bb8bcd1b022d6c053835d17564aac95689b5265e468c7d48cfb0a12166c14484ec807f14c401385fb17fe4cbc31292f08077000c3488a5e8067000c92d82ad0d6100a621e80328013002c031803d0012397c00180130016018c01e800900a2013472f40098006004c3dc89771756002401f874f0082065c1d080db0c1e42b42ba8435005200ec02d82908083000c407874700ce10f4898804100d600a4169825d0521019e001874722361ac40ed90ef00d615d429a808109ca12ac14840098006203c19d86071c561d1c30e843d0c16446c2ba84e50102128c358915b060a0fc41f781910011018e009800b0106019c72f8003101e17e41ae80630e8e024c88d81d3087a380c89882d30516092404b852f096e005204bc80f17f60dbc33a409380c6024c3a380970053000c21e84350d4e00a204bc0030bf21ac42ba865f010214d42548b9280c7000c2fc81970742036c0ae8575215a018a049c1150005019e001805100061ee44bb8bab0026020c407860700ce1d1c30e85fb2576189431f86410fe6456c00a874f059a0abc13482b680cf000c407833b00ce065c2ff82ab07c6456a041c00b00790136001833b0d8a16f2025c0030676012a019c6010ad9002e2bc80170f7225dc5d58033001a002c0268083011b26ec3de8aa4809b005c3dc8977175600cc0058059009a0ebc77183b1025a189c54f404d8fea2f1478f400b806601d43dc80170026002c037804c80ff1b140a9805a809b000c3dc8977175600342bc835101e6020c17b400b800625e45e680b50006202419d800b070213bc1bf804c8017000c00586fd1012000c19d919718ae07fc3b68281060d00ce3dc89770af2005c03f8655006602341988aa500020d74551408d8f7225dc00b857900fe195401980750026038419882f6810f000c19d80650742054482a9394810725dc59f8bab12f20ec4111407f800601d406780b480f7362c00140778006202419d8e2b0c3a1d1c034843d2236284c14884ab017226f48ad8f9080eb00940094057946e000a025ce2b0c3a180429c40178026005c55787b91dca2abc4bb8bab007a012c970843f14ae2ae2025c691087d005e00987b912f22f3400b8aad009613bc1bf807700060cec82a804d83fe0c1a025c01709ce25d402a807680530204946402580060d449684017890a000a009c017002602a400b81750d02004c0c581370f7225e44bb8901175600f401281250a9218c472e896712060a0c02b81b8802f000c0098029002e2ad4550803d0762303c5838045934e014472f402d80662a6a014c013002e2b941b48013002e00940018ae50b422b1c01e8631067638ac60c874f1d2a3404443880f0c0e2fec87792d4804b000c01280130079005e00b87b912f230546298135125a25dc5d58681179a05144bf8b5b010e011200bc013050e2abc01e80471dc9004e0148017002615e409b8175005a06ac0f086810caa0b843dc897912ee240c2a180328053005c2bc80750caa00a455a89d715421ee44bc897717562cfc025803387620b845d58b3f1442415c5fc804c805301d432a8017002615e4340820d0f7225e44bf8977182a2d6c5d58b3f18a628d4019807b026a) (ReplayFast.packedGroup 6 0x172c00780af114200ac32680610b6203ec758403980020d74007800300121944450804b0b6203ec1d881f11a1a0cbc0414033840e0004011800300121944450835d0b9602bc007802b0c9a0cc44f2402b8002027c029868906aa17a46658c73132226244ab8bab0dea2464120836d0b0a19247ff4023804a000a00cc053013e17cc00f827b111e006409e401f80a6027c2f885f3049d006631c86370795000e00080030092203c00c801f00460d7c31887d10b96003c0008651006600440cc809507e216c41d790a51b41008e000804706aa0a6c0248019003e194401184430fa2172c05784211272004407f8b7b1b4216c2011c0330145007e019821480330004029809f0092000c14d86811142011c1aa85df0a860064328805106be18c42cc84430056007c07d85b7034a1dc449c87690ed6247c79c8b6508323b3200fc537101e228c011801e8057000404f805305360d542a185df0d02172c0578129001e1c7c17482e71272262479c8cab002600aa00fc01f19421dba00fc01b003e1ca4046401f901e006c0cc91810132087c12c8825122a007c0408039007e01dc07e4051800200643288003008e0d542a188a100920a6c34080590b6203ec1d881f1120632fc455832f2196037c0798a0d001500660008003008e0d54024805106be18c42cc801900e6110a028c02100b2024a00cc00100a6027c2a1829b0d0203ec438891f0bbe22840d28ecd0e9e1da43b58117023600641e5844301222d52023c0470093014c0008003053619342ec862700a21f44024405ba7321fca024c00100061934313804906aa150c06880b102210126001805d00b6012426f828e80a3000402985cb001e4232001c207000201b41aa8051101e0a6c34088a1014e16c407d83b1015219440f8807906be15044818d11197e251c007832f0d7a000c22992d5088501e600081f105360ec41aa80790b9602bc0078da116be251c1978c15084203cc22140a98042029c0498050814f0144030c01b00c101b6023805180a2044400080530536193402883550bd215e41ae85cb1362263c4c8898912d2255c5d58a5d00d90146028805b0c02018a04fc0010bad014e00081dc8007014c001409d8cbe000a04dc2290005025e82a8002812b2324001408d84da000a045c61d00050216428800280fb27a400140778502000a039ca11000501ae809800280d332ec0014007800e2082032ce110005018e898800280bb2c940014051a3be000a027ce530005012676f8002808b38ac00140439936000a01fc307000500f600381c680730c2c00140338726000a017c1db000500861a7800280370cfc001401186a2000a004c8090005000600180010726002451692a5002206ac010805d119207e43e880008023000c0008393001228b4010801b1192014401792a51cbe00cc035827d0bbe169c0088d3c8067000c1c98a2d141a0d441a3800c8037000c010801a805f081c000401b80020e4c0048a2d003500260018001254a00240d5803d006500260018021005e000495280331192014401c84650012177c2d3801116622b1a004c007138e29ac56b800900f900e6001802f000200cc464865500424a9401c803d800600040178021119201440214039938e2b5c0048adb15321ee4598871112f225fc4bb8c15179a22ec6c08bab167e1f7400390b1007100ce0018021005e000400dd2a503c602d4001835107260ef41ce80e707de06340d3837d0036081c1848131019500be0018001254a12c40178043004300840198a0d00060004952839319b2397c0cc880f0016264c076848c8067000c000802100a236a4464803c8043000c00092a506a20e4c017893d19b1005e001861d032e00fa008ca69066a2a5a004d0dd14d500060018033004200040288a0d00120114046804f065e005c1a380771cbe0036001819913d23b2404d84d31cb24e5a000c001009e01cc02c80a88003000c0108033011a025c0328095009e016472f8531087211ac32a84bb00d200241978e15000245dc1ae872f0d62446c00880850b3629b44e5800d13362f34277837f201a06fc0d3906100c500363aa926b1d4e003441f832b05ae263c4c888e711fe25a46c080c100920842042c3fd0eaa12ec4e38a6b15a2259c318899d133625a45e689011d263dcc7d48817010a171c2e9912e8023022c25388250df6143c20a8010812f0254027805900423ab2032c0030c3a0194729409580060234019802100120cbc0f180870c3a00f40018ee11d3203bc62b8a1703fe08a41d786c1060e10e4641837f0d62189407b408d800601dc0278021047a023412281e9008502362cd823c809f000c004832f17d100ce019808d00ea0554019808d00ea397c004804f0066023403a832f000a005e0108465000225ca002c00303b2066400b872f0d62136426f84330cee0de4002825502e102360018033004208f40178042806700cc02740758b92000a027c00302ee013c6b280b4809f000c010802f046e16a413b404582be0cd40f0403383aa000a010c0330042066c03a8033022600860018021134e07a40544021845a000c0178051004209c2019c00300ee0234022800300ee02344d38e5f012e023403b80950006269c96a80230ba600cc0cc880f22f21894004832f07fa013c04f87db0eae38544c78989092a2eac46a87f7075e))) (q (q (ReplayFast.packedGroup 5 0x1d5445080fb1e4e32a4688899d13360e2434589691202093c35f88e526fd005e21d8066802b002c02980030002004c0078755044200543b0801706aa177c84d8c73131e0ebc4b48f1b03ce1f0a00bc01b008a0104045401580060004029800b0026003c3aa8221005a02141aa86510bbe01641af863112ce023c6a1899d13361c6438b896912023dcc0034013800600040058053001e1d54110869106aa004c1af8541002a0d742e58689002e16c400e88a1008619446d0894716b625a45e6899f12c62ff43ed90b11f3a006200ec05300161a243aa83d31e4d005e10380010006014c04f800b0442003c348801506ba172c04284f10ca21a241aa801306be150432a846b0eaa22841e982bd2346005c05082d7103612ec47f896126c9005600180530002017a009c00100aa16c400985cb00ea002c00087550ca247ec142401380a6002c000801300aa16c431e87550fa2228479383b1133e31cc6c085d30ef6145497840138016000c029800100aa16c43aa86fd0ec21f44013803b00c619440f88013065e00fc017804e801f000c005805300021d54110864d001e189c2ec82250fe61bf438c8717133a266c4b48901007619446a18f73000e01ec1aa40078016027c3aa85431d9a04e40038367102e0dac34590a2801f0004326800f06ba002c001805300021d543b085cb00560a12009c0010b62228407d920e801f000400785b100060004029822108762534018856d2036194404e89fd0ba607c437e8e59105e1f0a007c00b000600040f182210eaa021c045800f0222000400180530c9a0d542f48ee306ba0ebc3b08c72801f000400180290441002e00180010a09002600e835480070004011835500120d7c1a6800300161ce439d804e8017014c0008033002602bc00782250c9a000c4078119099e44ec16680150a22232a004c001013e014c0198013015e003c112864d0b961a2400180090ca2008c1aa85df0a86002c1b18693014a110c04a85b103e234446d082e305ca251c4a7890b179a211c41687e10dea1bcc1338499093a22bc01b83dd0ad22234439847916e200f410b40138fa2002e000802306aa2284019800300160d7c3188013025203ec026834c80270004005835f00460d541a680390005002e0008053013e00cc01183550a86228400585cb015e003c34482250c9a01bc07d85b7034a21c44c4863512aa004c0d8400b8002000c00486510066008c1aa88a1008e01bc03f85b1141a07c4029880f0022066400580df01da432c24688ab059a2f348b983f6808f0004001802306aa193419380398d8a272403e804e8067081c000803306be00e41aa854106ba) (ReplayFast.packedGroup 4 0x24921835e802b000c0008013000e110c1108015068e005c1aa837b00060d1c04d40178036011403540158002014c00d805700d2025c0328355017a0dfc20b85430bbe30e427740138002000c029800b013e001c221875506ba1d842e5868907aa004c32880150b62016c6d0894716b625a45e6899f12c6468c8588f9d207a1dec6b38e57006a007c4f7401580020d740038443002a0d7c0048284802b0004029800b000e110c1ae85cb07aa0cc43264013800600040058053013e001c221835d0b960f54326876109e21a243aa822100862284004835f066216c49d08f270762146c4cd807123ba2f3424f8e571f52192a004c0030002014c005809f0ec2172c278868908a6379c285881b128d001e00180010016014c3aa8221002600542d880070b961a24004800f8ca236840d0805a8013000c00080530ec2010c4a680fb0011001e001800100a6002c00a85b10026003c3aa8221002e0d542ef80750ca200641af863112ce023c02d8d4313361c6438b868d1202001a00cc00b0006000402980150b62088403a865103e2004c007801706aa177c23587550af2006484d808f18e6263c3198635076e25a4044832a8033014c0008003001e15e411080750ca2004c00b83550bbe150c00a846b0fa200040058053013e1c5c38c85b103e2)) (q (ReplayFast.packedGroup 2 0x4772002c0030016000400485b10026001c22187550442001432881f1001a35641af400d800600041108007088600141a38a0d004a0d542d1864d00220032002c0010042015c1aa85a30b321934002835e8013014c0058001000608840038013002a1d543b082250c9a002404a82908013000422180431142) (ReplayFast.packedGroup 1 0x60004005805304421d5400980090b6200143b085cb0d12001c021800e800f000400580530d1216c43aa88a101f60ec47418c730b66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460513 : (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) p2460513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h63 h64 h76 h96 h115 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1587 96)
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
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u96 Z3303 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z3952,Z935,Z935⟩,(R u1 Z1650 1),Z2360⟩,⟨⟨(R u71 Z308 71),Z3509,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),Z4051,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1832,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u76 Z564 76),Z3697,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R Z1293 u58 58),Z4144,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1991 71),Z2755⟩,⟨⟨(R u71 Z730 71),Z3863,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R u44 Z2177 44),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3327,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z984,Z3972,Z984,Z984⟩,Z1707,Z2380⟩,⟨⟨Z368,Z3564,Z368,Z368⟩,⟨(R u7 Z1130 7),Z4070,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3739,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1356,Z2033,Z2777⟩,⟨⟨(R u1 Z802 1),Z3885,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1519 96),(R u44 Z2231 44),Z2904⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1022,Z3994,Z1022,Z1022⟩,Z1742,Z2412⟩,⟨⟨Z428,Z3596,Z428,Z428⟩,⟨(R Z1184 u32 32),Z4103,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1914 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3782,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1405,(R u57 Z2067 57),Z2796⟩,⟨⟨Z860,Z3912,Z860,Z860⟩,(R u96 Z1563 96),(R Z2299 u61 61),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3441,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4012,Z1057,Z1057⟩,Z1783,(R u44 Z2448 44)⟩,⟨⟨Z490,Z3641,Z490,Z490⟩,⟨(R u57 Z1229 57),Z4123,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨(R u7 Z691 7),Z3827,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u76 Z1421 76),Z2126,(R u51 Z2818 51)⟩,⟨⟨Z895,Z3932,Z895,Z895⟩,(R u96 Z1625 96),Z2336,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3307,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z950 u115 115),Z3958,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u1 Z1658 1),Z2365⟩,⟨⟨(R u71 Z312 71),Z3517,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),Z4055,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1846 u108 108),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3707,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4150,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1999 71),Z2759⟩,⟨⟨Z743,Z3873,Z743,Z743⟩,Z1491,(R Z2196 u59 59),Z2888⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3335,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z992,Z3976,Z992,Z992⟩,Z1718,Z2386⟩,⟨⟨(R u1 Z377 1),Z3572,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1146 71),Z4075,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,Z2586⟩,⟨⟨Z613,Z3752,Z613,Z613⟩,(R (R Z1372 u89 89) u123 123),Z2040,Z2782⟩,⟨⟨(R u1 Z811 1),Z3897,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R u44 Z2240 44),Z2909⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3385,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1031,Z3998,Z1031,Z1031⟩,Z1746,Z2421⟩,⟨⟨(R u76 Z448 76),Z3603,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u96 Z1194 96),Z4108,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1921 6),Z2687⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u76 Z1409 76),(R u57 Z2076 57),Z2802⟩,⟨⟨Z872,Z3918,Z872,Z872⟩,(R Z1586 u127 127),(R u125 Z2305 125),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3470,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),Z4036,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1798 u115 115),Z2469⟩,⟨⟨(R u76 Z504 76),Z3651,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u57 Z1235 57),Z4128,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1962 7),Z2707⟩,⟨⟨(R u7 Z701 7),Z3833,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1433,(R Z2142 u58 58),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z900,Z3936,Z900,Z900⟩,(R u96 Z1629 96),Z2341,(R u125 Z3194 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3311 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z3962,Z956,Z956⟩,(R u65 Z1673 65),Z2369⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3534,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1116 7),Z4060,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1850 u108 108),(R u57 Z2506 57)⟩,⟨⟨Z580,Z3716,Z580,Z580⟩,⟨Z1322,Z4160,Z1322,Z1322⟩,(R u71 Z2004 71),Z2764⟩,⟨⟨(R u96 Z775 96),Z3877,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1505 u32 32),(R (R (R Z2220 u105 105) u108 108) u123 123),Z2895⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3351,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z999,Z3984,Z999,Z999⟩,Z1724,(R u63 Z2394 63)⟩,⟨⟨(R u1 Z386 1),Z3578,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1153 71),Z4081,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1892,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3758,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,Z2048,Z2786⟩,⟨⟨(R u65 Z830 65),Z3902,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1547 63),Z2280,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3408,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z4002,Z1037,Z1037⟩,(R u51 Z1752 51),(R Z2433 u127 127)⟩,⟨⟨Z454,Z3611,Z454,Z454⟩,⟨Z1202,Z4113,Z1202,Z1202⟩,(R u70 Z1935 70),Z2691⟩,⟨⟨(R u70 Z670 70),Z3801,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 (R u76 Z1413 76) 96),(R u57 Z2083 57),(R u51 Z2807 51)⟩,⟨⟨Z878,Z3922,Z878,Z878⟩,(R u96 Z1617 96),(R Z2324 u105 105),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3483,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1074 6),Z4040,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u44 Z1804 44),Z2476⟩,⟨⟨Z512,Z3663,Z512,Z512⟩,⟨Z1274,Z4133,Z1274,Z1274⟩,(R u7 Z1971 7),Z2719⟩,⟨⟨(R u71 Z714 71),Z3840,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1442,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u51 Z907 51),Z3942,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u96 Z1636 96),Z2346,(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z975 u52 52),Z3966,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1696,Z2376⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3548,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1124 7),Z4066,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z592,Z3722,Z592,Z592⟩,(R Z1345 u59 59),Z2019,Z2768⟩,⟨⟨(R u96 (R u76 Z784 76) 96),Z3881,(R u96 (R u76 Z784 76) 96),(R u96 (R u76 Z784 76) 96)⟩,(R u96 Z1511 96),(R u44 Z2225 44),Z2900⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z3988,Z1003,Z1003⟩,Z1731,(R u63 Z2401 63)⟩,⟨⟨(R u65 Z405 65),Z3589,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,Z4086,Z1163,Z1163⟩,(R Z1902 u69 69),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3775,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1400 u12 12) u32 32),Z2059,Z2791⟩,⟨⟨Z849,Z3908,Z849,Z849⟩,(R u63 Z1553 63),Z2287,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3415,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1051 u69 69),Z4008,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1768,Z2437⟩,⟨⟨(R u76 Z463 76),Z3632,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1220 57),Z4118,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1944 70),(R Z2695 u115 115)⟩,⟨⟨(R u70 Z677 70),Z3816,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u76 Z1417 76),(R u44 Z2119 44),(R u51 Z2813 51)⟩,⟨⟨Z886,Z3926,Z886,Z886⟩,(R u96 Z1621 96),Z2332,Z3178⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3495,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4045,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u44 Z1814 44),(R Z2484 u108 108)⟩,⟨⟨(R u76 Z554 76),Z3684,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1283,Z4138,Z1283,Z1283⟩,(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3859,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1453 u61 61),Z2170,Z2859⟩,⟨⟨Z919,Z3948,Z919,Z919⟩,Z1640,Z2356,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3304,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z947 u115 115),Z3955,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u1 Z1653 1),Z2361⟩,⟨⟨(R u71 Z309 71),Z3510,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1099 70),Z4052,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1835,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z565 76),Z3701,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1294 u58 58),Z4145,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),Z2756⟩,⟨⟨(R u71 Z732 71),Z3864,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2181,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z986,Z3973,Z986,Z986⟩,Z1710,Z2381⟩,⟨⟨(R u1 Z370 1),Z3566,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4072,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1879,Z2579⟩,⟨⟨Z607,Z3743,Z607,Z607⟩,Z1365,Z2034,Z2779⟩,⟨⟨(R u1 Z804 1),Z3886,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1520 96),(R u44 Z2234 44),Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1025 u5 5),Z3995,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1743,Z2413⟩,⟨⟨Z431,Z3598,Z431,Z431⟩,⟨(R Z1187 u32 32),Z4104,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1915 6),Z2684⟩,⟨⟨(R u6 Z650 6),Z3783,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1406 96),(R u57 Z2070 57),Z2797⟩,⟨⟨Z863,Z3915,Z863,Z863⟩,(R u96 Z1565 96),(R Z2300 u61 61),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3443,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1060 6),Z4032,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1795 u115 115),(R Z2459 u64 64)⟩,⟨⟨(R Z495 u12 12),Z3642,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u57 Z1231 57),Z4124,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1951 70),Z2703⟩,⟨⟨(R u7 Z694 7),Z3828,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R u44 Z2128 44),(R u51 Z2819 51)⟩,⟨⟨Z896,Z3933,Z896,Z896⟩,(R u96 Z1626 96),Z2337,(R u125 Z3187 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u96 Z3308 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z3959,Z951,Z951⟩,(R u1 Z1659 1),Z2366⟩,⟨⟨(R u71 Z313 71),Z3519,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,Z4056,Z1105,Z1105⟩,(R Z1847 u108 108),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3708,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4151,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2000 71),Z2760⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3874,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,Z1499,Z2214,Z2889⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3337,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z993,Z3981,Z993,Z993⟩,Z1720,(R u63 Z2388 63)⟩,⟨⟨(R u1 Z379 1),Z3574,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4078,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z616,Z3754,Z616,Z616⟩,(R Z1373 u123 123),Z2042,Z2783⟩,⟨⟨Z814,Z3899,Z814,Z814⟩,Z1526,Z2276,Z2910⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3386,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1032,Z3999,Z1032,Z1032⟩,Z1747,(R Z2429 u127 127)⟩,⟨⟨(R u76 Z450 76),Z3606,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1196,Z4109,Z1196,Z1196⟩,(R u6 Z1923 6),Z2688⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1410,(R u57 Z2078 57),Z2803⟩,⟨⟨Z873,Z3919,Z873,Z873⟩,(R u96 Z1614 96),(R u125 Z2310 125),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3472,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z4037,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1799,Z2470⟩,⟨⟨(R u76 Z506 76),Z3654,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,(R u7 Z1965 7),Z2710⟩,⟨⟨(R u7 Z703 7),Z3835,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1434,Z2161,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨(R u51 Z902 51),Z3939,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u96 Z1633 96),Z2342,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,Z3963,Z962,Z962⟩,(R u65 Z1679 65),Z2371⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3545,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1118 7),Z4061,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1851 u108 108),Z2541⟩,⟨⟨Z583,Z3718,Z583,Z583⟩,⟨Z1327,Z4162,Z1327,Z1327⟩,Z2005,Z2765⟩,⟨⟨(R u96 (R u76 Z777 76) 96),Z3878,(R u96 (R u76 Z777 76) 96),(R u96 (R u76 Z777 76) 96)⟩,(R u96 Z1508 96),(R (R Z2221 u108 108) u123 123),Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3352,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1000,Z3985,Z1000,Z1000⟩,Z1725,(R u63 Z2396 63)⟩,⟨⟨Z391,Z3579,Z391,Z391⟩,⟨(R u71 Z1155 71),Z4082,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1895,(R Z2593 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3759,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1379,Z2049,Z2787⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3905,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 Z1549 63),Z2281,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3410,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1039,Z4005,Z1039,Z1039⟩,(R u51 Z1754 51),(R Z2434 u127 127)⟩,⟨⟨Z457,Z3613,Z457,Z457⟩,⟨(R u96 Z1204 96),Z4114,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1938 70),Z2692⟩,⟨⟨(R u70 Z673 70),Z3803,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1414 96),Z2086,(R u63 Z2808 63)⟩,⟨⟨Z880,Z3923,Z880,Z880⟩,(R u96 Z1618 96),Z2329,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3488,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1076 6),Z4041,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1806,Z2477⟩,⟨⟨Z516,Z3665,Z516,Z516⟩,⟨Z1275,Z4135,Z1275,Z1275⟩,(R u7 Z1973 7),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3841,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1445,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R u51 Z911 51),Z3945,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u96 Z1637 96),Z2348,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z976 u52 52),Z3969,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1699,Z2377⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3550,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1126 7),Z4067,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z596,Z3733,Z596,Z596⟩,(R Z1346 u59 59),Z2023,Z2770⟩,⟨⟨Z792,Z3882,Z792,Z792⟩,Z1512,(R u44 Z2226 44),Z2901⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z3991,Z1004,Z1004⟩,Z1733,Z2404⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3591,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1164,Z4087,Z1164,Z1164⟩,Z1905,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3776,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1402 96),Z2060,Z2792⟩,⟨⟨Z854,Z3909,Z854,Z854⟩,(R Z1555 u32 32),Z2289,Z3096⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3417,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),Z4009,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,Z2439⟩,⟨⟨Z466,Z3633,Z466,Z466⟩,⟨(R u57 Z1223 57),Z4119,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),(R Z2696 u115 115)⟩,⟨⟨(R u70 Z679 70),Z3817,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 (R u76 Z1418 76) 96),(R u44 Z2121 44),(R u63 Z2814 63)⟩,⟨⟨Z889,Z3929,Z889,Z889⟩,(R u96 Z1622 96),Z2333,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3501,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4046,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1822 u52 52),Z2485⟩,⟨⟨(R u76 Z555 76),Z3689,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1286,Z4140,Z1286,Z1286⟩,(R u7 Z1978 7),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z726 71),Z3860,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1454 u61 61),(R u44 Z2171 44),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z925,Z3949,Z925,Z925⟩,(R u1 Z1644 1),Z2357,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u96 Z3305 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z948 u115 115),Z3956,(R Z948 u115 115),(R Z948 u115 115)⟩,(R u1 Z1655 1),Z2362⟩,⟨⟨(R u71 Z310 71),Z3512,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z4053,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1837,(R u57 Z2496 57)⟩,⟨⟨(R u76 Z574 76),Z3703,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1312,Z4148,Z1312,Z1312⟩,(R u71 Z1994 71),Z2757⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,Z1488,Z2183,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3331,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z987,Z3974,Z987,Z987⟩,Z1715,Z2382⟩,⟨⟨(R u1 Z373 1),Z3568,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4073,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2580⟩,⟨⟨Z609,Z3746,Z609,Z609⟩,(R (R Z1370 u89 89) u123 123),Z2038,Z2780⟩,⟨⟨(R u1 Z806 1),Z3895,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1522 96),(R u44 Z2235 44),Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1027 u5 5),Z3996,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1744,Z2415⟩,⟨⟨Z440,Z3599,Z440,Z440⟩,⟨(R Z1189 u32 32),Z4105,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1918 6),Z2685⟩,⟨⟨(R u6 Z651 6),Z3784,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 (R u76 Z1407 76) 96),(R u57 Z2072 57),Z2800⟩,⟨⟨Z868,Z3916,Z868,Z868⟩,(R u96 Z1566 96),(R Z2301 u61 61),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4033,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1796 u115 115),Z2463⟩,⟨⟨(R Z496 u12 12),Z3644,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u57 Z1232 57),Z4125,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1952,Z2704⟩,⟨⟨(R u7 Z697 7),Z3829,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1430,(R u44 Z2130 44),(R u63 Z2820 63)⟩,⟨⟨Z897,Z3934,Z897,Z897⟩,(R u96 Z1627 96),Z2339,(R u125 Z3192 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z3309 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z3960,Z952,Z952⟩,Z1661,Z2367⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3521,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1110,Z4058,Z1110,Z1110⟩,Z1848,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3710,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4158,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2002 71),Z2761⟩,⟨⟨(R u96 (R u76 Z771 76) 96),Z3875,(R u96 (R u76 Z771 76) 96),(R u96 (R u76 Z771 76) 96)⟩,Z1500,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3339,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z996,Z3982,Z996,Z996⟩,Z1721,(R u63 Z2390 63)⟩,⟨⟨(R u1 Z383 1),Z3575,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1150 71),Z4079,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z619,Z3756,Z619,Z619⟩,(R (R Z1374 u89 89) u123 123),Z2043,Z2784⟩,⟨⟨(R u65 Z821 65),Z3900,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,Z2277,Z2911⟩⟩,⟨⟨⟨Z190,Z3388,Z190,Z190⟩,⟨Z1034,Z4000,Z1034,Z1034⟩,(R u51 Z1749 51),(R Z2431 u127 127)⟩,⟨⟨(R u76 Z451 76),Z3608,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u96 Z1198 96),Z4110,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1924 6),Z2689⟩,⟨⟨(R u70 Z667 70),Z3791,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u76 Z1411 76),(R u57 Z2080 57),Z2804⟩,⟨⟨Z875,Z3920,Z875,Z875⟩,(R u96 Z1615 96),(R u125 Z2316 125),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3477,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1071 6),Z4038,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1800,Z2471⟩,⟨⟨(R u76 Z507 76),Z3656,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1270,Z4130,Z1270,Z1270⟩,(R u7 Z1967 7),Z2712⟩,⟨⟨(R u7 Z704 7),Z3837,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1439,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2835⟩,⟨⟨Z903,Z3940,Z903,Z903⟩,(R u96 Z1634 96),Z2343,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z973 u52 52),Z3964,(R Z973 u52 52),(R Z973 u52 52)⟩,(R (R Z1687 u105 105) u113 113),Z2372⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3546,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1120 7),Z4063,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1852,Z2548⟩,⟨⟨Z586,Z3719,Z586,Z586⟩,⟨Z1333,Z4163,Z1333,Z1333⟩,Z2011,Z2766⟩,⟨⟨(R u76 Z778 76),Z3879,(R u76 Z778 76),(R u76 Z778 76)⟩,(R u96 Z1509 96),(R (R Z2222 u105 105) u123 123),Z2897⟩⟩,⟨⟨⟨Z88,Z3353,Z88,Z88⟩,⟨Z1001,Z3986,Z1001,Z1001⟩,Z1727,(R u63 Z2398 63)⟩,⟨⟨(R u65 Z396 65),Z3582,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),Z4083,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1900 u69 69),(R u51 Z2607 51)⟩,⟨⟨Z633,Z3762,Z633,Z633⟩,Z1384,Z2051,Z2788⟩,⟨⟨Z845,Z3906,Z845,Z845⟩,(R u63 Z1550 63),Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3412,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z4006,Z1043,Z1043⟩,(R u51 Z1760 51),Z2435⟩,⟨⟨(R u76 Z459 76),Z3620,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u96 Z1207 96),Z4115,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1940 70),Z2693⟩,⟨⟨(R u70 Z674 70),Z3805,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u76 Z1415 76),Z2117,(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z882,Z3924,Z882,Z882⟩,(R u96 Z1619 96),Z2330,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3489,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1077 6),Z4043,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u44 Z1810 44),(R Z2482 u108 108)⟩,⟨⟨Z519,Z3668,Z519,Z519⟩,⟨Z1277,Z4136,Z1277,Z1277⟩,(R u7 Z1974 7),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3854,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),(R (R Z2168 u105 105) u122 122),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u51 Z913 51),Z3946,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u96 Z1638 96),Z2351,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z977 u52 52),Z3970,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1701,Z2378⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3551,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),Z4068,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z599,Z3735,Z599,Z599⟩,(R Z1347 u59 59),Z2025,Z2771⟩,⟨⟨(R u1 Z795 1),Z3883,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,(R u44 Z2228 44),Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1013,Z3992,Z1013,Z1013⟩,Z1736,Z2409⟩,⟨⟨Z421,Z3593,Z421,Z421⟩,⟨Z1170,Z4088,Z1170,Z1170⟩,(R u6 Z1909 6),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3778,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1403,Z2061,Z2793⟩,⟨⟨Z856,Z3910,Z856,Z856⟩,(R u96 Z1561 96),Z2294,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3424,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),Z4010,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1774,(R u44 Z2440 44)⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,⟨(R u57 Z1225 57),Z4120,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),(R Z2697 u115 115)⟩,⟨⟨Z682,Z3823,Z682,Z682⟩,(R u96 Z1419 96),Z2122,(R u63 Z2815 63)⟩,⟨⟨Z892,Z3930,Z892,Z892⟩,(R u96 Z1623 96),Z2334,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3505,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4048,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1828,(R Z2486 u108 108)⟩,⟨⟨(R u76 Z556 76),Z3690,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R Z1291 u58 58),Z4142,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1979,Z2753⟩,⟨⟨(R u71 Z727 71),Z3861,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1475 u89 89),(R u44 Z2172 44),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z926,Z3950,Z926,Z926⟩,(R u1 Z1647 1),Z2358,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u96 Z3306 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z949 u115 115),Z3957,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u1 Z1656 1),Z2363⟩,⟨⟨(R u71 Z311 71),Z3515,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),Z4054,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1841,(R u57 Z2497 57)⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3706,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4149,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2758⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,Z1490,Z2185,Z2887⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3333,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z990,Z3975,Z990,Z990⟩,Z1716,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z376 1),Z3570,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1144 71),Z4074,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,Z2583⟩,⟨⟨Z610,Z3749,Z610,Z610⟩,(R (R Z1371 u89 89) u123 123),Z2039,Z2781⟩,⟨⟨(R u1 Z808 1),Z3896,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1523 96),(R u44 Z2237 44),Z2908⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3384,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1028 u5 5),Z3997,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1745,Z2419⟩,⟨⟨(R Z443 u12 12),Z3602,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u96 Z1191 96),Z4106,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1920 6),Z2686⟩,⟨⟨(R u6 Z653 6),Z3786,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1408 96),(R u57 Z2074 57),Z2801⟩,⟨⟨Z870,Z3917,Z870,Z870⟩,Z1571,(R Z2302 u61 61),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1065 6),Z4034,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1797 u115 115),Z2464⟩,⟨⟨(R u76 Z503 76),Z3645,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u57 Z1234 57),Z4127,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1958,Z2706⟩,⟨⟨(R u7 Z700 7),Z3830,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1431,(R u44 Z2132 44),(R u63 Z2821 63)⟩,⟨⟨Z898,Z3935,Z898,Z898⟩,(R u96 Z1628 96),Z2340,(R u125 Z3193 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3310 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,Z3961,Z953,Z953⟩,(R u65 Z1670 65),Z2368⟩,⟨⟨Z315,Z3524,Z315,Z315⟩,⟨(R u7 Z1113 7),Z4059,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1849 u108 108),(R u57 Z2505 57)⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3713,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨(R Z1321 u122 122),Z4159,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2003 71),Z2762⟩,⟨⟨(R u76 Z772 76),Z3876,(R u76 Z772 76),(R u76 Z772 76)⟩,(R Z1502 u32 32),(R (R (R Z2219 u105 105) u108 108) u123 123),Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3341,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,Z3983,Z998,Z998⟩,Z1722,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z385 1),Z3577,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1152 71),Z4080,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1890,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3757,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,Z2045,Z2785⟩,⟨⟨(R u65 Z824 65),Z3901,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2278,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z4001,Z1035,Z1035⟩,Z1751,(R Z2432 u127 127)⟩,⟨⟨Z453,Z3610,Z453,Z453⟩,⟨(R u96 Z1200 96),Z4111,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1925 6),Z2690⟩,⟨⟨(R u70 Z668 70),Z3792,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1412 96),(R u57 Z2081 57),Z2806⟩,⟨⟨Z876,Z3921,Z876,Z876⟩,(R u96 Z1616 96),(R u125 Z2318 125),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3479,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1073 6),Z4039,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u44 Z1801 44),Z2475⟩,⟨⟨(R u76 Z510 76),Z3661,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1271,Z4132,Z1271,Z1271⟩,(R u7 Z1968 7),Z2713⟩,⟨⟨(R u7 Z706 7),Z3839,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1440,(R (R Z2165 u105 105) u108 108),Z2836⟩,⟨⟨(R u51 Z905 51),Z3941,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u96 Z1635 96),Z2345,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z974 u52 52),Z3965,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1693,Z2374⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3547,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1122 7),Z4065,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1858,Z2560⟩,⟨⟨Z590,Z3721,Z590,Z590⟩,⟨(R Z1344 u59 59),Z4165,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2017,Z2767⟩,⟨⟨(R u96 Z781 96),Z3880,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1510 96),(R u44 Z2224 44),Z2899⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3355,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z3987,Z1002,Z1002⟩,Z1730,(R u63 Z2399 63)⟩,⟨⟨(R u65 Z399 65),Z3585,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1158,Z4085,Z1158,Z1158⟩,(R Z1901 u69 69),(R u51 Z2613 51)⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1390,Z2054,Z2790⟩,⟨⟨Z847,Z3907,Z847,Z847⟩,(R u63 Z1552 63),Z2285,Z3052⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3413,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1048,Z4007,Z1048,Z1048⟩,(R u51 Z1763 51),(R u44 Z2436 44)⟩,⟨⟨(R u76 Z460 76),Z3625,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1212,Z4116,Z1212,Z1212⟩,(R u70 Z1941 70),(R Z2694 u115 115)⟩,⟨⟨(R u70 Z676 70),Z3806,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R u44 Z2118 44),(R u51 Z2812 51)⟩,⟨⟨Z884,Z3925,Z884,Z884⟩,(R u96 Z1620 96),Z2331,Z3158⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3491,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1079,Z4044,Z1079,Z1079⟩,Z1812,(R Z2483 u108 108)⟩,⟨⟨Z526,Z3670,Z526,Z526⟩,⟨Z1280,Z4137,Z1280,Z1280⟩,(R u7 Z1976 7),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3858,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),(R (R Z2169 u108 108) u122 122),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u51 Z916 51),Z3947,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u96 Z1639 96),Z2354,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3325,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z981,Z3971,Z981,Z981⟩,Z1705,Z2379⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3563,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1129 7),Z4069,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),(R Z2566 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3737,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1348 u59 59),Z2028,Z2776⟩,⟨⟨(R u1 Z798 1),Z3884,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1518 96),(R u44 Z2229 44),Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1019,Z3993,Z1019,Z1019⟩,Z1741,Z2410⟩,⟨⟨Z427,Z3595,Z427,Z427⟩,⟨Z1176,Z4102,Z1176,Z1176⟩,(R u6 Z1912 6),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3780,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u76 Z1404 76),Z2063,Z2794⟩,⟨⟨Z858,Z3911,Z858,Z858⟩,(R u96 Z1562 96),(R Z2297 u61 61),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3425,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1056 u69 69),Z4011,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1777,(R u44 Z2446 44)⟩,⟨⟨Z474,Z3639,Z474,Z474⟩,⟨(R u57 Z1226 57),Z4121,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),(R Z2698 u115 115)⟩,⟨⟨Z686,Z3826,Z686,Z686⟩,(R u96 (R u76 Z1420 76) 96),Z2124,(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨Z894,Z3931,Z894,Z894⟩,(R u96 Z1624 96),Z2335,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3508,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),Z4049,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1831,(R Z2487 u108 108)⟩,⟨⟨(R u76 Z558 76),Z3696,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R Z1292 u58 58),Z4143,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1988 71),Z2754⟩,⟨⟨(R u71 Z729 71),Z3862,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R u44 Z2175 44),(R Z2882 u52 52)⟩,⟨⟨Z929,Z3951,Z929,Z929⟩,(R u1 Z1649 1),Z2359,Z3302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460513 ok2460513)
