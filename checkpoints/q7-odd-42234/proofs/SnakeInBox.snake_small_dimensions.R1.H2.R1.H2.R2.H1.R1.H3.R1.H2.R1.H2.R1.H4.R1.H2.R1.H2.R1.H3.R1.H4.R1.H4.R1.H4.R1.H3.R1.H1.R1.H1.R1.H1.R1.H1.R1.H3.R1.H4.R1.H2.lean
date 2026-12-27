import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2470574 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (lf 1053944579064422562) (lf 123709085573321) (lf 7584178277)) (node (node (lf 1695919) (lf 1105937) (lf 1695919) (lf 1695919)) (lf 94905178124558541550600218) (lf 136903761928345) (lf 1153054011731607728)) (node (node (lf 120407194837147) (lf 1376408) (lf 120407194837147) (lf 120407194837147)) (lf 1613893) (lf 53332690034719) (lf 141304224751857)) (node (node (lf 11476967587) (lf 139651399532616) (lf 11476967587) (lf 11476967587)) (lf 8560262142083443769480) (lf 13134550210374361710628) (lf 3547567))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (lf 7449468967) (lf 6107619411) (lf 13429734147099646853164)) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (lf 68723570860061) (lf 122610245001371) (lf 139654621610198)) (node (node (lf 4093911069) (lf 12483625018) (lf 4093911069) (lf 4093911069)) (lf 125908377215173) (lf 123710025195679) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 131955757547606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 129206509461699) (lf 15638257831) (lf 3244363))) (node (node (node (lf 1188959098322862084) (lf 1245189) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7583703085) (lf 120960776315076) (lf 69826438291503)) (node (node (lf 117110136348821) (lf 1245201) (lf 117110136348821) (lf 117110136348821)) (lf 516155) (lf 53332555767837) (lf 2072701)) (node (node (lf 6375596059) (lf 14362771542) (lf 6375596059) (lf 6375596059)) (lf 56630687948871) (lf 12986944728738600452128) (lf 3211535)) (node (node (lf 128104984289447) (lf 16644833376) (lf 128104984289447) (lf 128104984289447)) (lf 14027432139) (lf 136904835915977) (lf 3359067))) (node (node (node (lf 918828892453732484) (lf 15301640197) (lf 918828892453732484) (lf 918828892453732484)) (lf 12617949348) (lf 119311441764553) (lf 8855513644349823500462)) (node (node (lf 119307280507017) (lf 15033171985) (lf 119307280507017) (lf 119307280507017)) (lf 139650795946142) (lf 139103322218709) (lf 17249067231)) (node (node (lf 123705863954589) (lf 126456320278586) (lf 123705863954589) (lf 123705863954589)) (lf 99135754491495030974873608) (lf 8302034753247350751392) (lf 3227941)) (node (node (lf 10994520702001000833058) (lf 138554169589866) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 16040730831) (lf 9150634525732254580904) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (lf 368677) (lf 132505178579145) (lf 8389484645)) (node (node (lf 270353) (lf 1376391) (lf 270353) (lf 270353)) (lf 103916399583387) (lf 9150593986187708924056) (lf 1007699)) (node (node (lf 102815008776339) (lf 14228324436) (lf 102815008776339) (lf 102815008776339)) (lf 46734412161093) (lf 69825498701903) (lf 1157564759124410608)) (node (node (lf 1315075282931302404) (lf 125358553464916) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 58829174300739) (lf 127558718357668) (lf 3342661))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (lf 11879702695) (lf 6107586579) (lf 62129856929895)) (node (node (lf 10403111059) (lf 15435874311) (lf 10403111059) (lf 10403111059)) (lf 103916399665309) (lf 120960977551514) (lf 141303956185305)) (node (node (lf 10537361557) (lf 14631108698) (lf 10537361557) (lf 10537361557)) (lf 8412670170696942895236) (lf 140202699612375) (lf 3547567)) (node (node (lf 56628003266595) (lf 123159932829786) (lf 56628003266595) (lf 56628003266595)) (lf 1053955576194228418) (lf 62129454243941) (lf 3260753))) (node (node (node (lf 7379454313395251101828) (lf 1474565) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030849705) (lf 990910679573102740) (lf 132507192090799)) (node (node (lf 7822230220957885309060) (lf 1474577) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8523341871) (lf 68725718556701) (lf 17181941948)) (node (node (lf 12819112095) (lf 15436513382) (lf 12819112095) (lf 12819112095)) (lf 118210990497987) (lf 123710025212113) (lf 3326223)) (node (node (lf 792726454291169416) (lf 128658162139236) (lf 792726454291169416) (lf 792726454291169416)) (lf 14832771277) (lf 132506789388489) (lf 3342685))) (node (node (node (lf 647175) (lf 15704342533) (lf 647175) (lf 647175)) (lf 103366241058964) (lf 123709622509721) (lf 13577312605488242360368)) (node (node (lf 972865490711134356) (lf 15435874321) (lf 972865490711134356) (lf 972865490711134356)) (lf 1597507) (lf 139103053717709) (lf 141304358756543)) (node (node (lf 1008894837821505680) (lf 138550948364346) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 128106595147973) (lf 9445746396616225063072) (lf 3309867)) (node (node (lf 129204361732267) (lf 139654083887216) (lf 129204361732267) (lf 129204361732267)) (lf 14966972615) (lf 7449960523) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 8855378520966094717072) (lf 8389484589)) (node (node (lf 1319057) (lf 13422362631) (lf 1319057) (lf 1319057)) (lf 855787295844155546) (lf 104576584825608357357961290) (lf 679987)) (node (node (lf 837756402579759250) (lf 15302066276) (lf 837756402579759250) (lf 837756402579759250)) (lf 112713432342723) (lf 69825364451407) (lf 1157563659344281824)) (node (node (lf 99517413499043) (lf 16644735060) (lf 99517413499043) (lf 99517413499043)) (lf 12175328513094859710530) (lf 61029808365639) (lf 3342663))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (lf 12819226795) (lf 1531274456545771540) (lf 62129856897071)) (node (node (lf 99516071190675) (lf 16107044871) (lf 99516071190675) (lf 99516071190675)) (lf 139100905971885) (lf 53332555817037) (lf 8389615707)) (node (node (lf 12684894365) (lf 15704850538) (lf 12684894365) (lf 12684894365)) (lf 43435608825923) (lf 8265145767599913156766) (lf 3227913)) (node (node (lf 127004935774371) (lf 131956025983066) (lf 127004935774371) (lf 127004935774371)) (lf 5167996997) (lf 1621357445551784008) (lf 3424597))) (node (node (node (lf 630813) (lf 14227767301) (lf 630813) (lf 630813)) (lf 1080961229026295952) (lf 1540282755446358038) (lf 140203907735727)) (node (node (lf 10256777031044682629126) (lf 13422362641) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 69823216705567) (lf 139103322218715) (lf 69826438225983)) (node (node (lf 14966579355) (lf 16912908412) (lf 14966579355) (lf 14966579355)) (lf 7896134315035445444742) (lf 141302345490649) (lf 3227927)) (node (node (lf 1044931881915957384) (lf 139653278580836) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5436465227) (lf 128108474212521) (lf 3408225))) (node (node (node (lf 1302673) (lf 2031621) (lf 1302673) (lf 1302673)) (lf 3422871575) (lf 136904298930389) (lf 141303419363537)) (node (node (lf 1269787) (lf 16107044881) (lf 1269787) (lf 1269787)) (lf 5033746499) (lf 9298167940976811344028) (lf 140203773386943)) (node (node (lf 2617548835) (lf 119860189937736) (lf 2617548835) (lf 2617548835)) (lf 128107132035269) (lf 6778806307) (lf 3424567)) (node (lf 102816082649251) (lf 1712209) (lf 7181262891) (lf 3391851)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 846773498580123812) (lf 5839167571) (lf 8389533773)) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 4094124077) (lf 104576584825607806998102042) (lf 2040023)) (node (node (lf 1286173) (lf 2031768) (lf 1286173) (lf 1286173)) (lf 125907840311491) (lf 105784551419033653416149022) (lf 3219847)) (node (node (lf 125905692598437) (lf 123159664394326) (lf 125905692598437) (lf 125905692598437)) (lf 120410282221763) (lf 13208337187768711561254) (lf 3457353))) (node (node (node (lf 1237127) (lf 1105925) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 121510599237829) (lf 61030076833839)) (node (node (lf 117110136283283) (lf 16912449543) (lf 117110136283283) (lf 117110136283283)) (lf 1135011022429913244) (lf 68725718605909) (lf 8523833403)) (node (node (lf 14832607389) (lf 17047027838) (lf 14832607389) (lf 14832607389)) (lf 56630151028807) (lf 53332689952801) (lf 3260685)) (node (node (lf 1035920284480454790) (lf 125359358771296) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 663629) (lf 128108608659625) (lf 3408215))) (node (node (node (lf 1679505) (lf 14630469637) (lf 1679505) (lf 1679505)) (lf 417811) (lf 14967054551) (lf 140203773485263)) (node (node (lf 963853893275631750) (lf 14362001425) (lf 963853893275631750) (lf 963853893275631750)) (lf 140200551866527) (lf 121510733455517) (lf 14093884496544365527102)) (node (node (lf 8191210140627843104918) (lf 117660227125306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8486466157489704943750) (lf 141302345474265) (lf 3277083)) (node (node (lf 58827831877675) (lf 138553901154406) (lf 58827831877675) (lf 58827831877675)) (lf 7449731143) (lf 136904835670185) (lf 3514795))) (node (node (node (lf 1433735) (lf 17046683653) (lf 1433735) (lf 1433735)) (lf 33539064422427) (lf 136903762026649) (lf 141303419117745)) (node (node (lf 50031738707987) (lf 16912449553) (lf 50031738707987) (lf 50031738707987)) (lf 13356277955) (lf 1826911) (lf 141304359002337)) (node (node (lf 3422904355) (lf 128656283091016) (lf 3422904355) (lf 3422904355)) (lf 8560262142083443769540) (lf 7181459523) (lf 3506491)) (node (lf 837765199746654370) (lf 62128917192781) (lf 15973834922) (lf 3178861))))) (node (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (lf 1417261) (lf 132505178595529) (lf 8389533803)) (node (node (lf 927837191354318982) (lf 1187975) (lf 927837191354318982) (lf 927837191354318982)) (lf 94905178124557991190806554) (lf 9150593986187843240136) (lf 9445818464106941382832)) (node (node (lf 102814874558611) (lf 1474712) (lf 102814874558611) (lf 102814874558611)) (lf 55530236715075) (lf 53332690001999) (lf 141304224751841)) (node (node (lf 11476983971) (lf 117661971955796) (lf 11476983971) (lf 11476983971)) (lf 8560262142083443753096) (lf 128108474179749) (lf 3424579))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (lf 7449600047) (lf 5839151171) (lf 13429788193594112835628)) (node (node (lf 3422773267) (lf 15033491552) (lf 3422773267) (lf 3422773267)) (lf 8389107757) (lf 122060556427466) (lf 17249018089)) (node (node (lf 4093878293) (lf 13423149128) (lf 4093878293) (lf 4093878293)) (lf 125908377247941) (lf 140202833862863) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 16644751446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 129207314800843) (lf 131407143297191) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 1245317) (lf 110512261243017) (lf 110512261243017)) (lf 11216124826914795126800) (lf 120960776315028) (lf 132507192090855)) (node (node (lf 6641530511650192507012) (lf 1245329) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228341807) (lf 68725987057741) (lf 1711436586065559612)) (node (node (lf 4228112407) (lf 14631207002) (lf 4228112407) (lf 4228112407)) (lf 98530627489893313900199942) (lf 1585320401457250336) (lf 3244303)) (node (node (lf 97318121808009) (lf 138553498501216) (lf 97318121808009) (lf 97318121808009)) (lf 13758980293) (lf 136904835915945) (lf 3391835))) (node (node (node (lf 253969) (lf 15301910628) (lf 253969) (lf 253969)) (lf 12617949332) (lf 136903762043093) (lf 9372026984762097385646)) (node (node (lf 119307817394325) (lf 15033573472) (lf 119307817394325) (lf 119307817394325)) (lf 1144019321196232862) (lf 123709890928797) (lf 17249067199)) (node (node (lf 123705863954585) (lf 128655343566906) (lf 123705863954585) (lf 123705863954585)) (lf 12101532526851584983048) (lf 9445746397716005191840) (lf 3309861)) (node (node (lf 10994736874783114616866) (lf 139653681234026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13893198023) (lf 9150666052579047833768) (lf 3506533)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (lf 499757) (lf 132506252353741) (lf 7181475917)) (node (node (lf 401425) (lf 1474567) (lf 401425) (lf 401425)) (lf 105015911211163) (lf 1794139) (lf 1007667)) (node (node (lf 120407194820755) (lf 14362542166) (lf 120407194820755) (lf 120407194820755)) (lf 55531042054213) (lf 69825498701855) (lf 1157564759124410592)) (node (node (lf 95119098552483) (lf 126458065109076) (lf 95119098552483) (lf 95119098552483)) (lf 58829979639883) (lf 15369535652) (lf 3162439))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (lf 12819243183) (lf 1744981) (lf 69826572574827)) (node (node (lf 84672462880915) (lf 15436144742) (lf 84672462880915) (lf 84672462880915)) (lf 139100906021045) (lf 122060489179290) (lf 140754200363224)) (node (node (lf 12684861595) (lf 15033761888) (lf 12684861595) (lf 12684861595)) (lf 8412670172895966150788) (lf 122610245099679) (lf 3383707)) (node (node (lf 6912532515) (lf 125358956118106) (lf 6912532515) (lf 6912532515)) (lf 1053962173398212802) (lf 57731273498697) (lf 3342673))) (node (node (node (lf 237585) (lf 1474693) (lf 237585) (lf 237585)) (lf 132503030833321) (lf 1761367) (lf 132507192058063)) (node (node (lf 1237015) (lf 1474705) (lf 1237015) (lf 1237015)) (lf 8523341855) (lf 105181121531399715726917660) (lf 140754468700348)) (node (node (lf 14966595743) (lf 15704948842) (lf 14966595743) (lf 14966595743)) (lf 127007083520195) (lf 141302345490653) (lf 3195157)) (node (node (lf 1044931881915957412) (lf 131956697071716) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14832738501) (lf 132506789388457) (lf 3318163))) (node (node (node (lf 385055) (lf 15704563818) (lf 385055) (lf 385055)) (lf 417815) (lf 119311441666201) (lf 141303419363561)) (node (node (lf 972861642219094152) (lf 15436226662) (lf 972861642219094152) (lf 972861642219094152)) (lf 4765294659) (lf 139103053717661) (lf 17114718431)) (node (node (lf 1008894837821472912) (lf 139650460008506) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 110514274869385) (lf 6913040483) (lf 3457327)) (node (node (lf 102815948431523) (lf 16913465468) (lf 102815948431523) (lf 102815948431523)) (lf 16040714439) (lf 7449960491) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 8855446076609906966672) (lf 8389533797)) (node (node (lf 1450129) (lf 13422878792) (lf 1450129) (lf 1450129)) (lf 103366643761306) (lf 104576584825608357357961242) (lf 1666398938913718322)) (node (node (lf 981871590655615122) (lf 15436284006) (lf 981871590655615122) (lf 981871590655615122)) (lf 117111478853827) (lf 69825364451359) (lf 3162371)) (node (node (lf 125905692565667) (lf 138552693194836) (lf 125905692565667) (lf 125905692565667)) (lf 113813212455107) (lf 56631493189671) (lf 3375433))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (lf 16040452267) (lf 1531270608053633044) (lf 69826572574799)) (node (node (lf 117108257235091) (lf 16107233392) (lf 117108257235091) (lf 117108257235091)) (lf 139100905971869) (lf 68725987057755) (lf 8389615675)) (node (node (lf 14832378013) (lf 16107503728) (lf 14832378013) (lf 14832378013)) (lf 47833655337027) (lf 9371954918370892693662) (lf 3178765)) (node (node (lf 127005338443943) (lf 16644784218) (lf 127005338443943) (lf 127005338443943)) (lf 630859) (lf 132506789404901) (lf 3473749))) (node (node (node (lf 9887797121271134814212) (lf 14228168788) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1080961228892078224) (lf 1540278906820018198) (lf 140203773485287)) (node (node (lf 87421443301523) (lf 13422960712) (lf 87421443301523) (lf 87421443301523)) (lf 8523341871) (lf 123709890977949) (lf 1720444884832075870)) (node (node (lf 12819095703) (lf 17047126142) (lf 12819095703) (lf 12819095703)) (lf 8486430125394151096454) (lf 141302345490641) (lf 3162395)) (node (node (lf 1044931881915941000) (lf 128658296356966) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 5436465223) (lf 136905372803273) (lf 3440993))) (node (node (node (lf 1433745) (lf 2031749) (lf 1433745) (lf 1433745)) (lf 4228177943) (lf 123709622493337) (lf 141303419314385)) (node (node (lf 32437673631771) (lf 16107315312) (lf 32437673631771) (lf 32437673631771)) (lf 6644359235) (lf 9298167940976811278492) (lf 1153061708313116862)) (node (node (lf 2885984291) (lf 123158724870216) (lf 2885984291) (lf 2885984291)) (lf 128107668906181) (lf 7181492323) (lf 3359035)) (node (lf 129204361715875) (lf 53331750412361) (lf 109412288176132714901618730) (lf 3441003)))) (node (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 6107603027) (lf 8389533741)) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (lf 4094124061) (lf 122610379350219) (lf 2089191)) (node (node (lf 1946378261) (lf 16912679036) (lf 1946378261) (lf 1946378261)) (lf 125908377182403) (lf 123710025195735) (lf 3227907)) (node (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 129206375243971) (lf 13208364209916567142438) (lf 3490121))) (node (node (node (lf 1368199) (lf 1187845) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 121510599237781) (lf 69826438324303)) (node (node (lf 99516339658901) (lf 16912539772) (lf 99516339658901) (lf 99516339658901)) (lf 1135011022429847708) (lf 51133398294557) (lf 8255266907)) (node (node (lf 1302559) (lf 12483723322) (lf 1302559) (lf 1302559)) (lf 56630687899719) (lf 53332555735073) (lf 3293453)) (node (node (lf 1035923583082487942) (lf 126458870415456) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6241755205) (lf 136905372803303) (lf 3424599))) (node (node (node (lf 1417373) (lf 14630821978) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 14967038103) (lf 140203773485231)) (node (node (lf 963857191877664902) (lf 14362484822) (lf 963857191877664902) (lf 963857191877664902)) (lf 105015844126878) (lf 139103053766861) (lf 1720444884026638398)) (node (node (lf 1318945) (lf 119859250413626) (lf 1318945) (lf 1318945)) (lf 1646665) (lf 141302345474257) (lf 3424547)) (node (node (lf 58827026554915) (lf 139653412798566) (lf 58827026554915) (lf 58827026554915)) (lf 7449862223) (lf 9150666052579048063176) (lf 3375461))) (node (node (node (lf 1695879) (lf 17046741118) (lf 1695879) (lf 1695879)) (lf 32439015923739) (lf 136904298930377) (lf 1153054011731804368)) (node (node (lf 10404224882845128286226) (lf 16912621692) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 13624713411) (lf 53332690034775) (lf 141304358969585)) (node (node (lf 6644129827) (lf 131954818023496) (lf 6644129827) (lf 6644129827)) (lf 7969930299079227113608) (lf 1876069) (lf 3522875)) (node (lf 1053937981860438178) (lf 62128917192777) (lf 130857655943338) (lf 3342701))))) (node (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (lf 368683) (lf 132506252353743) (lf 7584178253)) (node (node (lf 1187857) (lf 1245191) (lf 1187857) (lf 1187857)) (lf 105016045559979) (lf 9150562459341049888920) (lf 1153054011328954544)) (node (node (lf 120407060603027) (lf 12483493946) (lf 120407060603027) (lf 120407060603027)) (lf 46734412128323) (lf 69825498701911) (lf 141304224686305)) (node (node (lf 93469629776035) (lf 119860995244116) (lf 93469629776035) (lf 93469629776035)) (lf 1663051) (lf 15571132612) (lf 3178821))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (lf 91277957943850287122169894) (lf 5839151123) (lf 13429788193593710182444)) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (lf 8389107741) (lf 122060556427418) (lf 17249018073)) (node (node (lf 6241361941) (lf 14228455508) (lf 6241361941) (lf 6241361941)) (lf 7822338331541218279556) (lf 140202833862815) (lf 3482023)) (node (node (lf 8412526040113757855876) (lf 138552827412566) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 129207314768067) (lf 1071984270166769830) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 1376261) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318524526761) (lf 118761551593620) (lf 140203907735787)) (node (node (lf 7822122132367603810436) (lf 1376273) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8523341883) (lf 68725987057693) (lf 141304224522429)) (node (node (lf 10805829787) (lf 15033860192) (lf 10805829787) (lf 10805829787)) (lf 98531217785703672605851654) (lf 1585320401323032608) (lf 3260687)) (node (node (lf 128104984289445) (lf 139653010145376) (lf 128104984289445) (lf 128104984289445)) (lf 14832738507) (lf 128108608430249) (lf 3440987))) (node (node (node (lf 385041) (lf 15435874309) (lf 385041) (lf 385041)) (lf 12148048020) (lf 119311441764505) (lf 9372022478413690945710)) (node (node (lf 720660063086346376) (lf 15301640209) (lf 720660063086346376) (lf 720660063086346376)) (lf 499745) (lf 139103322218701) (lf 141304358887647)) (node (node (lf 123705863938201) (lf 131953878499386) (lf 123705863938201) (lf 123705863938201)) (lf 12101532530700077023240) (lf 9445746397716005126304) (lf 3162411)) (node (node (lf 10994736881380318609451) (lf 16644964464) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14966972619) (lf 9150666052578913616040) (lf 3359079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686315) (lf 132506252353737) (lf 7181475885)) (node (node (lf 663569) (lf 1474695) (lf 663569) (lf 663569)) (lf 104466222637226) (lf 51133398212635) (lf 811091)) (node (node (lf 120409073901723) (lf 14630977626) (lf 120409073901723) (lf 120409073901723)) (lf 55531042086981) (lf 52232909938767) (lf 1157564759124345056)) (node (node (lf 99517145063587) (lf 128657088397396) (lf 99517145063587) (lf 99517145063587)) (lf 58829979607107) (lf 127558718357668) (lf 3211591))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (lf 16040468655) (lf 1531274456545771588) (lf 69826572574823)) (node (node (lf 1220629) (lf 15704342535) (lf 1220629) (lf 1220629)) (lf 139100906021037) (lf 1810525) (lf 8523849851)) (node (node (lf 14832345243) (lf 15302197348) (lf 14832345243) (lf 14832345243)) (lf 8412670172896167501956) (lf 140202699612367) (lf 3178761)) (node (node (lf 6912598055) (lf 126458467762266) (lf 6912598055) (lf 6912598055)) (lf 1679437) (lf 62129454243913) (lf 3375445))) (node (node (node (lf 368657) (lf 12482723845) (lf 368657) (lf 368657)) (lf 797232803100295312) (lf 47834326425623) (lf 132507192058031)) (node (node (lf 5838659603) (lf 12482723857) (lf 5838659603) (lf 5838659603)) (lf 8523341883) (lf 123709890978005) (lf 16980345020)) (node (node (lf 10671579287) (lf 16107602032) (lf 10671579287) (lf 10671579287)) (lf 118211393167559) (lf 123710025212065) (lf 3227925)) (node (node (lf 8560081976655523119240) (lf 16644866148) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 990906280989769924) (lf 136904835899593) (lf 3342687))) (node (node (node (lf 647199) (lf 16107044869) (lf 647199) (lf 647199)) (lf 516119) (lf 136903762043033) (lf 132507192074449)) (node (node (lf 972865490711134344) (lf 15704342545) (lf 972865490711134344) (lf 972865490711134344)) (lf 5033730115) (lf 9298167940976811344076) (lf 17114718399)) (node (node (lf 1008894837687255184) (lf 116561655005256) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 114912455614601) (lf 7181475939) (lf 3178801)) (node (node (lf 129204227498147) (lf 17047683198) (lf 129204227498147) (lf 129204227498147)) (lf 16040845519) (lf 7181459531) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 8855446076609906933904) (lf 7584129101)) (node (node (lf 1712273) (lf 14227767303) (lf 1712273) (lf 1712273)) (lf 104466155389082) (lf 104576584825608357357895706) (lf 2089209)) (node (node (lf 981886983952629915) (lf 15704719466) (lf 981886983952629915) (lf 981886983952629915)) (lf 125907571876035) (lf 69825364418639) (lf 3187075)) (node (node (lf 125906229436579) (lf 139652204838996) (lf 125906229436579) (lf 125906229436579)) (lf 120410416455883) (lf 13208364209916567371846) (lf 3408201))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (lf 12819226791) (lf 12544200348022960848916) (lf 69826572574767)) (node (node (lf 99516339626131) (lf 2031623) (lf 99516339626131) (lf 99516339626131)) (lf 851282596235411612) (lf 53332555816989) (lf 8523833451)) (node (node (lf 12684861589) (lf 2031784) (lf 12684861589) (lf 12684861589)) (lf 56629748359235) (lf 1843297) (lf 3195149)) (node (node (lf 127005338427555) (lf 138553095848026) (lf 127005338427555) (lf 127005338427555)) (lf 5436448837) (lf 136904835916005) (lf 3490133))) (node (node (node (lf 1286289) (lf 14362001413) (lf 1286289) (lf 1286289)) (lf 483379) (lf 1540282755446259734) (lf 131407411994831)) (node (node (lf 118207768879251) (lf 14227767313) (lf 118207768879251) (lf 118207768879251)) (lf 8523341855) (lf 121510733455565) (lf 1720444884832075838)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (lf 8486466154191170060422) (lf 141302345490593) (lf 3195163)) (node (node (lf 1400875) (lf 131956831289446) (lf 1400875) (lf 1400875)) (lf 5302214727) (lf 136905372803241) (lf 3473761))) (node (node (node (lf 1695889) (lf 16912449541) (lf 1695889) (lf 1695889)) (lf 1396149972701069334) (lf 136903762026697) (lf 141303419314353)) (node (node (lf 50031738724379) (lf 2031633) (lf 50031738724379) (lf 50031738724379)) (lf 6644392003) (lf 9298154428528259072156) (lf 141304359002361)) (node (node (lf 2886000675) (lf 125357748158536) (lf 2886000675) (lf 2886000675)) (lf 128106595131529) (lf 6913024067) (lf 3391803)) (node (lf 129205167055019) (lf 62128917192783) (lf 131407411765419) (lf 3457387)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 3154468903) (lf 5704933443) (lf 8389435469)) (node (node (lf 3422724115) (lf 14630469639) (lf 3422724115) (lf 3422724115)) (lf 8389107771) (lf 122610379350171) (lf 2089175)) (node (node (lf 4093878299) (lf 17046896766) (lf 4093878299) (lf 4093878299)) (lf 117111747322053) (lf 123710025195727) (lf 3260675)) (node (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (lf 129207314784459) (lf 13208364209366475784230) (lf 3162443))) (node (node (node (lf 1630343) (lf 1089553) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 119311307415701) (lf 69826438324271)) (node (node (lf 117108525703317) (lf 17046683655) (lf 117108525703317) (lf 117108525703317)) (lf 1135011022027194524) (lf 53332555767885) (lf 8255266875)) (node (node (lf 2214846491) (lf 13423247432) (lf 2214846491) (lf 2214846491)) (lf 47834057990211) (lf 1585320401457348688) (lf 3326221)) (node (node (lf 1035923583015338118) (lf 128657893703776) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 630853) (lf 132506789404873) (lf 3473751))) (node (node (node (lf 1679517) (lf 15033171973) (lf 1679517) (lf 1679517)) (lf 3959840787) (lf 999917878962077846) (lf 9372026984762366017742)) (node (node (lf 963857191810515078) (lf 14630469649) (lf 963857191810515078) (lf 963857191810515078)) (lf 139650796044462) (lf 139103053766813) (lf 14093884496544365527102)) (node (node (lf 6509830175) (lf 123157785346106) (lf 6509830175) (lf 6509830175)) (lf 44535120453701) (lf 141302345375905) (lf 3522851)) (node (node (lf 58827831894059) (lf 131957099724906) (lf 58827831894059) (lf 58827831894059)) (lf 14027448523) (lf 9150666052579048063144) (lf 3391845))) (node (node (node (lf 1433759) (lf 139271) (lf 1433759) (lf 1433759)) (lf 94905178124558541550665770) (lf 123709622395033) (lf 1153054011731804336)) (node (node (lf 10404368998033204142098) (lf 17046683665) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13624729795) (lf 53332690034767) (lf 141304358969569)) (node (node (lf 87650737709102135901454371) (lf 16644636744) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8560226109437932765320) (lf 6778806341) (lf 3350935)) (node (lf 1053944579064430763) (lf 101553901283135817486237712) (lf 15772237994) (lf 3285391))))) (node (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (lf 401453) (lf 123709085556937) (lf 7584178221)) (node (node (lf 139273) (lf 1245319) (lf 139273) (lf 139273)) (lf 105016045559963) (lf 9150593986187843141784) (lf 1007715)) (node (node (lf 120409073885339) (lf 13423018056) (lf 120409073885339) (lf 120409073885339)) (lf 55531042021443) (lf 53332690001951) (lf 141303956250849)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 58829979623499) (lf 15571132580) (lf 3195205))) (node (node (node (lf 1122437) (lf 3539325) (lf 1122437) (lf 1122437)) (lf 11879702699) (lf 6107586627) (lf 1957999)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (lf 103916399665325) (lf 999920078253801626) (lf 16712016089)) (node (node (lf 10805813403) (lf 14362673238) (lf 10805813403) (lf 10805813403)) (lf 8412634141899923931268) (lf 122610245099727) (lf 3514795)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 981897982156300482) (lf 1908841) (lf 3211601))) (node (node (node (lf 7379382255801213173892) (lf 1376389) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849709) (lf 120960574849172) (lf 132507192090831)) (node (node (lf 7822230220957683957892) (lf 1376401) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1040447) (lf 68725718556749) (lf 17181941980)) (node (node (lf 10805829783) (lf 15302295652) (lf 10805829783) (lf 10805829783)) (lf 113812943986883) (lf 123710025212121) (lf 3293455)) (node (node (lf 128104984289417) (lf 126459138850916) (lf 128104984289417) (lf 128104984289417)) (lf 14027432133) (lf 136905372803301) (lf 3490139))) (node (node (node (lf 647185) (lf 15436128358) (lf 647185) (lf 647185)) (lf 103366241058964) (lf 136904298930391) (lf 1974385)) (node (node (lf 7969714099905612644488) (lf 15302008932) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1441185969645944864) (lf 139103322218653) (lf 141304358887615)) (node (node (lf 725166411895472272) (lf 16644522042) (lf 725166411895472272) (lf 725166411895472272)) (lf 12101532530700077006856) (lf 9445746397715736690848) (lf 3244331)) (node (node (lf 102816082665643) (lf 138554572243056) (lf 102816082665643) (lf 102816082665643)) (lf 16040714443) (lf 1925227) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 8265082710607389065360) (lf 8389484621)) (node (node (lf 1187977) (lf 12482723847) (lf 1187977) (lf 1187977)) (lf 104466222637210) (lf 50033349713947) (lf 811059)) (node (node (lf 120409073868947) (lf 15033630816) (lf 120409073868947) (lf 120409073868947)) (lf 97926681079912863791333380) (lf 69825364451415) (lf 1157564758855909600)) (node (node (lf 125905424130211) (lf 131955623329876) (lf 125905424130211) (lf 125905424130211)) (lf 12175256455500821782594) (lf 1892455) (lf 3227975))) (node (node (node (lf 73735) (lf 3441023) (lf 73735) (lf 73735)) (lf 11745452199) (lf 12544200348022960848916) (lf 62129856897103)) (node (node (lf 1243008891726479364) (lf 15704580202) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 139100906021021) (lf 53332555817045) (lf 8389615723)) (node (node (lf 10805813397) (lf 15436415078) (lf 10805813397) (lf 10805813397)) (lf 1630279) (lf 140202699612319) (lf 3211529)) (node (node (lf 96218610196643) (lf 128657491050586) (lf 96218610196643) (lf 96218610196643)) (lf 5436448843) (lf 62129454227529) (lf 3391829))) (node (node (node (lf 630801) (lf 13422862408) (lf 630801) (lf 630801)) (lf 1080961229026328720) (lf 1540282755446358086) (lf 140203907735759)) (node (node (lf 5838725143) (lf 12483436602) (lf 5838725143) (lf 5838725143)) (lf 69823216705583) (lf 123709890977997) (lf 2089087)) (node (node (lf 12819095707) (lf 2031796) (lf 12819095707) (lf 12819095707)) (lf 127007486189767) (lf 123710025179345) (lf 3277077)) (node (node (lf 1044928033423917192) (lf 138553766936676) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1695823) (lf 136904835899561) (lf 3375457))) (node (node (node (lf 9961593105864873607174) (lf 16107217008) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 319511) (lf 123709622493385) (lf 132507192074417)) (node (node (lf 972865490711117960) (lf 15704662122) (lf 972865490711117960) (lf 972865490711117960)) (lf 6644342851) (lf 8265136760400524181660) (lf 17114587327)) (node (node (lf 1335331) (lf 117661166649416) (lf 1335331) (lf 1335331)) (lf 119311039013061) (lf 6778806339) (lf 3309873)) (node (node (lf 129205167038635) (lf 139654889193596) (lf 129205167038635) (lf 129205167038635)) (lf 8781650092566125297862) (lf 7181459499) (lf 3211625)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 8855446076609772716176) (lf 7584129069)) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (lf 1548349) (lf 104576584816600607743361050) (lf 2040039)) (node (node (lf 981886983818403986) (lf 16107372656) (lf 981886983818403986) (lf 981886983818403986)) (lf 117111747289283) (lf 69825364418591) (lf 3195139)) (node (node (lf 99517413531813) (lf 119861129461846) (lf 99517413531813) (lf 99517413531813)) (lf 129206509478091) (lf 13208364209916567371814) (lf 3424585))) (node (node (node (lf 1122439) (lf 57349) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 1531274456545656852) (lf 69826438324327)) (node (node (lf 117108525670547) (lf 2031751) (lf 117108525670547) (lf 117108525670547)) (lf 1135011022429913260) (lf 51133398294605) (lf 8523833435)) (node (node (lf 14832345237) (lf 16912810108) (lf 14832345237) (lf 14832345237)) (lf 47834058006599) (lf 53332690051105) (lf 3244301)) (node (node (lf 783718705347707014) (lf 139652607492186) (lf 783718705347707014) (lf 783718705347707014)) (lf 6241787981) (lf 128108608659657) (lf 3359063))) (node (node (node (lf 1417361) (lf 14362386518) (lf 1417361) (lf 1417361)) (lf 417827) (lf 12617996332616565440534) (lf 131407411994799)) (node (node (lf 118208171548823) (lf 14228267092) (lf 118208171548823) (lf 118208171548823)) (lf 140200551866543) (lf 139103053766869) (lf 1720444884831944766)) (node (node (lf 14966841503) (lf 116560715481146) (lf 14966841503) (lf 14966841503)) (lf 8486466157489772093574) (lf 123709890961617) (lf 3244315)) (node (node (lf 32438747504683) (lf 16644882534) (lf 32438747504683) (lf 32438747504683)) (lf 6375989323) (lf 132506789159081) (lf 3490145))) (node (node (node (lf 1302663) (lf 16912523388) (lf 1302663) (lf 1302663)) (lf 1531963) (lf 119311307448473) (lf 132506789224625)) (node (node (lf 50031738740763) (lf 2031761) (lf 50031738740763) (lf 50031738740763)) (lf 97322144410151951708749891) (lf 9298167940976408625308) (lf 141304359002353)) (node (node (lf 3422871587) (lf 126457259802696) (lf 3422871587) (lf 3422871587)) (lf 119311039013001) (lf 6913024035) (lf 3440955)) (node (lf 129205167022243) (lf 53331750395977) (lf 15973834954) (lf 3539307)))) (node (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (lf 7449468971) (lf 5704933395) (lf 8389435437)) (node (node (lf 5570207763) (lf 14630838362) (lf 5570207763) (lf 5570207763)) (lf 68723570860077) (lf 121510733373595) (lf 1892567)) (node (node (lf 2214830101) (lf 1474728) (lf 2214830101) (lf 2214830101)) (lf 125907840344261) (lf 140202833862875) (lf 3326211)) (node (node (lf 6641602578041397330052) (lf 128657222615126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 120410416439491) (lf 16040927463) (lf 3195211))) (node (node (node (lf 1122313) (lf 1187973) (lf 1122313) (lf 1122313)) (lf 7583703087) (lf 121510330671253) (lf 69826438291535)) (node (node (lf 117110136316053) (lf 17046757502) (lf 117110136316053) (lf 117110136316053)) (lf 1564735) (lf 68725987057749) (lf 8255135803)) (node (node (lf 2080595991) (lf 14228553812) (lf 2080595991) (lf 2080595991)) (lf 56630687883331) (lf 1585320401457348640) (lf 3162383)) (node (node (lf 128104447402149) (lf 131956428636256) (lf 128104447402149) (lf 128104447402149)) (lf 761933) (lf 132506789404841) (lf 3490135))) (node (node (node (lf 1679533) (lf 15033475168) (lf 1679533) (lf 1679533)) (lf 103915996881045) (lf 123709622509781) (lf 9372026984762366017710)) (node (node (lf 119307817394327) (lf 14630920282) (lf 119307817394327) (lf 119307817394327)) (lf 139650796044446) (lf 123709890928845) (lf 17249067247)) (node (node (lf 6509830173) (lf 125356808634426) (lf 6509830173) (lf 6509830173)) (lf 12101532530700077023300) (lf 9445746397716005191888) (lf 3178789)) (node (node (lf 58827831861283) (lf 16644915306) (lf 58827831861283) (lf 58827831861283)) (lf 14966989007) (lf 8855486620552901755048) (lf 3424613))) (node (node (node (lf 1695903) (lf 1187847) (lf 1695903) (lf 1695903)) (lf 94905178124558541550665754) (lf 136904298930329) (lf 1085498367650955440)) (node (node (lf 102815008792731) (lf 17046839422) (lf 102815008792731) (lf 102815008792731)) (lf 111063963566275) (lf 69825498701915) (lf 141304358904033)) (node (node (lf 11208532131) (lf 138551887888456) (lf 11208532131) (lf 11208532131)) (lf 8560262138234951729288) (lf 7047258149) (lf 3522881)) (node (lf 1053944578930204834) (lf 101553901350691461298487312) (lf 130857655943338) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p2470574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24404780711106288c07780da9447032c46d80ad0832288a580c58511cd2bfe322868095fb10642164afb87f62be627d853c95ef189c2ca4af58c561b4a579c4d709452bc623c88c295df0a5c3664aed883210c2575c3a909552ba637b86c88eff1bdc36347298e521dfa573c33b15cb18dc2ca4ae38a0a1b4a570c33b0b312b7e31b859695bb108c3894adb895a1b3256cc7010d8d2b5e37a86c695ab135c363471790321c5a569c15f0e6b1cd40374ad1953e0d7a567c5f307660e3a399c73300a51c5604a80930d091c4e38a8712959b0cec2274acb86fa234a0ecc1d903be124c24880f501f20e341c38a0c8db30b1436c479d902e1e7215cc2fb07860caa15bc2b900b60ada564c56b0ada275c32189de958f1ab4361881b0e5620a45024ac588161a12561c3c70b092b061e58324957f0f2c1954abd933616a44ce4a1b89ba286a55dc6b7154d2ae63428ab7845a19ea55ac18f0b0d2ace0d781ce956320143cc4a8d89f614fa434ca8d10d129a610b8060908b0b1c36a47258e4a21c4420883b003a1a5443c86b90d5a1adc4248845109a21d442c82ab04c6098405d819700c2136c366472590e229a4424869510f21a643928854955f295440d4a6990e2212434c8a6910a92ab62828aa7858e1b5a548c5051516299e522844e947720543dd47e19442113a3d9c82b0f6d1c964208aaf058e2a4442e847f0d2e28ec432885114e21eb43d9872b0e4a20a43f08aa714cd2a465458aad10521cac51d8a90955f1aac34a8879058e2ab2534ca690d2a21e2534c841058e2ab434b8a3b10ca214453887ad0e5620a45344aad88f211fc428885d14e228a45454a3b9076007405f8a3b1557098c554c21704c92a9e2d385bb0b8e21945288860954b0ac43644aa3867616523e6c4d70d991ed60cd87b48e931f34390c06f0e421d22550c3fb0a852a463d68a90953f1f944158792953b18fc3694a9b85561b3254cc8290e561f6c2c04a5d94ba28d254bc0610646162a528c02500462942391c7230f612a56316856b0b292a4e2b5859894d31b5c534850510b92a465388850951f15ac31685a90b2d2a3630488609517141436b4a898da62a1e52a87ce950b08d40414a29945220a23eec81f0fb92a0e31b859c95030c742204753902e1d4a53fc15705c129f636b83db0da91d5640c875487b3113c1ec86d294f70aac1474a7984be162a538c025004229c253bc19b0ba2161a53ac7050d8d29ce191806094e310642194a6f853a1b0a536c6f90d8d29ae29383a30955207640f881c947f00940108a3e94d31c1c533c6d50c5a21b2532c2ab0d91298e0cd858694c30e942554a5f899a12923dac5cb0b0d1c9e39387b494bb10cc52dc7e1100a1eca52cc7950f5f207c3d74a578642163252ac82b1051294e25986c294a315ac2c047738e561dca527c32107052936393879a949713843634a498682113c1ed8594948f1b74522c7bb102a20ba3c7c8130f1d290e2b98692948310842868341089d28fe20d8432885f10bc4284a3d90561f9251dc443088a098c09c8a398796018251ac30b0b0128ae1e286c6943b07dc2ff4a178ada17ca3a0c741137a1abc4e186b5138a285c50e86c6943f079c1484a178e8226f435789c30d7626a426d88e310be137403082ad0d6a287c4e24a15819e033450047eb900a1faa509c0ad08611d063a08a1513891d0651589c30e82285c0fa81f703de238c451885f0d6e284c4d483a507460e7400d808300c2043c26e8a32942b28ac4e18a151456270c3668a2b1386285c3a081ef11c6217c1e28061025a28d2515c741142e07d40fb81ef11c6228c42f86ad0d6227144d483a507460e7400d808300c228ac08782d9146f04e41474a358d921b8c1474a33851e055c2524a2b8e82285c0fa81f711c6228c42f86ad0d6227144d483a51456006c518c10f094928be39287e0945b0c2c2164a2388a210c4510ca290f6d1d0650b81f503de238c451885f14421d044e286ad0d6e270c4d4810d020e020c03085f709b60fb425147419442238c4518a2313861ac44d4810d0e8217da512c6df0d91288e5128a1e9443289451184ab1441288e5128a1703ea07bc51189a90d6e1ac44e289c30bee1b943644a2391c6228c42f84a91456271435689c3144613740304a25942e07d447188a3051228944e28a1513861ac44d484ab145714bc296808294531cac3d64a278b1616142e7819e944b285c14481ef11c6217c35686b7138626a415780611447136c2544a1b89b6018250bc8a311c6286c4e28a170e8217e250bca1b138a285c16c82949437285c2fe829314271ab44e182af1425285e47188a3143604ac50b810d0bf21d044e28a130bf9285e50b8a1a944326a435b86b1138a270c50fc6c9143b1bd44e04a1b851a17e40a788e3114608e40418a1987ce17f250bc9a90d62270c50ac2ab1289284e471885f0d5a1adc4e189a9055a0e7403047418cb6196404147358e821c6602987190e69284631485968e271c4c0064a0f874a17f2506c00d00a61c4c40b87328f4b1cfc40b87a494170ab43664a098746281e29684a2940b0b3436a4a03868e0e7c17f4a01835606b44ffc00d00de1c5c40c874093fb1d0403747238e4620824fdc2fb0bed27e605c844493ef063413249f5864216124f9c0bf088916260cd858893e327344eb85a913c9) (ReplayFast.packedGroup 6 0x98409a80c494b70a744b14a4f90121a4a477c03b1509220e12486510d0521fe20d8a2c907f085415a4829845619f23f4c22b0d011f9645b80828f771a5434e89a28e7f15ac2b689d28e57205c39f471585f60ea2042c6931616113a02cc42d14b6160202ac08511e61a5c47587bb11ce16a42b58715162a015c02a84d711ae106426888e300e620fc03a8059095a1a5447f86630a0a18b45b7872b06f62bd419589fb11dd1eee38a8085162a015c02a84d711ae106426888e30d2e23ac2258095011e220c03a84ad0fca234c19d869511fe2dec2828b568f2f16a4185835f14b210b238ac695095a2c5434b805500ae134447184d711ae021438a88f3083201cc41f807500b223fc33185050f2e1aa43dd8acb13f6288c19247bb8d2e23ac04288f30c5a015c02a84d111c62c543d8c50516411e5e3cb88ca8f3718b45904797962a1a5c475805500ae135c46b88ff010a1344471850511e618b4256872b0da61ae45a5472b88320244047882f102a1ec43dd843108a202b406580e511851c5647988eb11de18a434a88ff0d6a1414369882910561f3c5bd8b06810b1a5402b805509ae235c58f88e70e022c5426888e30d2e23ac25688ff0e2a14142e98a2111a5015602a8af1163202144798057162a1a5c02a84cd11c61e5c2e388eb089620ec469833b11f602540498091011e141433f86270f6e20bc2c28815087e1eec22a80cb0e551e5e47d844b11ce1e5c475856b1076234c19d879b0fd2165241dc5d316451fa63f48815105e2c643dbc6ad15c51e5e47585a70b561e5a3cdc627012a024c33f8627012a024c35186808f3312b453747979646234a1bdc095011e0cbc19d837a810b12b458a869711d623ec02a8057099a238c5808b2d0f6e21fc042883b0c26239c5278b6711a61e6c3cb8799067616b43ec8815100a1fb43e987bd0b2a166c58b868d0aea140c50a84528f6f2cec3db4b0195e201523dbc6131601015647d8547012a024402a805911ae13dc3db8b4c965b18b458c47b7962a1a5c2258095011e220c03a85590dfa1c1c47987b711a62cb43f2c5cd07060e0418a83588f6f1a5c47588ff11e618b43568b15083212b419d85ad0c26239c3db882b0f5a10b418086a30b091ede3db87e51052114c2cd82730da92b2e04a808f105e20a440a882b0f761f3c2278b17065e2b2a5c1c1f70bf92e06321867e969b2d342b34b7f902a1ec25bec3a50bed2dee47988ff0a0a2c5a3efc8150fbd2dce5b98830962b2c5446d4b79902a1e5a57bc32f15ed2dde33585f696eb048429f4b738fd616525a3c19b0b152c2635a86d495ef2bdc2fb40578a8e0254048805500b22d1c02b84ef09ea2c2447b405780ae23da5b8c33b16df113c2ca8b6b8fd61ef2591c095011e220c03a838107060c4c1ac405780ae2c6634a88fe80af2dac27088e300ae2d1c2568b1911e62c8c38a4b1991be13fc35b8aa7105220ac3e786ab162e2c644694b1b8b522a5458986d680af2dac27088e311be1bd447f84ff0d6e1c044798057168e12b434c88db16de2c6c46983fb0a7a1f5e3eb87d910662ab258dc095011e2c6a5b7c8e7065e1a5c47585a90c5a2a545b6cb130da52dae02b88e7168e151c04a809100aa016447d84f30ace2cd438388f68e57039c4614057962a151c04a8b470122015402c805709e6159c3958b3f11fd2da640a87bb089d293e2e68a4e8e57236c46f850f0d9e108402b88fb0d6212b45b4882d103e1f0c24980f10e552da646f88fb0d622a9a02bc05711ed293e04a808f149d2d96197844e96ab0e142fb4803906219a4402880296131c0c2b3405796aa015c4778b1f11e62d1c46f8547012a0244047805500b21a5434b869911fe23ac46d862b0ae6143c5b2856711c613bc57a882f102a1e5c3f48b6716120e0c46985ad15452d9e180832116c6234a5b2c69511fe237c34c88db0a1e1a5c4758b5500ae23bc58f88f300aa0164351870315ea161447184ef105e0c04190881511a61e5c5b1c5ad16c30cec5afc3fb06bd015e0398057107e01d402c85f90bee0e9c00c82fb03f2161451382ab16bb1a8c3644b5580e601d45aa88f70d2a2d6e34b866296b30cec58b8b57966e113a5aacb1f11ed2d4e2e489f4963f02540498701163d2d46316833b169f299c3694b4791ee2d1c5a6c47f11852d2e53288ce8e871d0c0374b498b6616125a3c05500b213bc57888f6968b2a1c29f4b438a8a2d063ec87d695d7005c0878aea86f70dec4694b3f8dfa23da2a3c547167b23dc46588c30122023c23c8b309677231c2e78b2c96731bac2fb4a6f8d6629ba59bc7b30f9d2bfe57f88ee966b184c4794b338cc617da395c8ff0d5a01cc03882e1154e20a4395881b0d860a5c14e828f119d2cc605f80ee965f2abc3614b2d8c26239a595c53f0d8620743e84b298c522c9e2b98594964b02e41334b238baa231a590c2c70db52c7e2e3868495eb1ad457a4b1d8b6a198a58dc381163317644634b1787f614f22a3c547162b1a6447b4771902a1dc2589c82f162320543f44b0d90661c9c216454780ea01c458685470a652c3e3958829154d2c3634a88f696171ee440f88089613173c4634b0791a6288e24088c29443106419d830b089e288421645478a8e023c511809101da230a582c2970d851f863f08aec96071edc39587cf0a7d288e46b84f9095a)) (q (ReplayFast.packedGroup 6 0xfda516c41b095e28b25f7c4290e352fb631180530ff52fae47488a90e692fa631b818887ef0fdc29e4be786021612561cac3081d2f963c5878497c727741fd897883b31ddc3e281d904f92f8620c8b5097bf29143694bdd96a225fa5edc57316e12f662e3858697af16d42e6897697ab15cc31b8bd38f8220b436942d187e2189c33d42cf85a20b3c39a4bd18e3a1d3a5e7c82f04aa1d6a5e6c0f914192f2e1fd8364979302340448542978f26e44cd84fb1355237e46f8013001e00443be4bc5861e00343c44bc384aa1f025e0c60113cd2efe2b5857115812ef635c86bf136d2e3e3e0882c95bf28ac17f83cb0d8d2b0601a83d5068a00343c84a95897a2a0e186842c949f15ac3e048bf928613ec4a0474b93fa1d2c05748bb8842114245bc6b90d6e256a459c6b9154d22be45788b31352143c4cc48b389fe14144cb48af938a269c27d89b6915707a42fd48a7938212cc4d943e987be0fa41c048a386de0dcc33f489f8f8e1824403489b938a12cc4db4897846608dc0c248938c12277a446c1f70bf1222635986af12c5221e0aa80da882b0f7c20a48818d621abc4d7487b8ae62b7a43bc151022121ce4f1860913a1218e43189dd0c12272a437c3ed0cc600ae03e8532805300ac014826490d701ec03b853290cf1acc356896a8093023c02448638c06184c4e4485f8c26273242dc445026e110242bc6b10d66256a429c20d0bf1213e3be84b3101d20f600a883c908f184c4a3484380ba04420cfc181033d20f605c883984ca098c10b81a090570c6c40cc3a505fd067e107819e902f16a454a401b90de006a40ac8571031204e4298816902321dc40a480f90be204a406c8731021202e43d880e900f21ac4064805909e202a3fec84b100d1f6642188048f97219c3fe47c790c61f623e1c8470f951df642d87c6806f20f43e14027804e00da00ec01d0ef9207e0158b8e8107089c5604049804e0122022c0270089011e01380468083021c01780408027004c04140118022020a007c00f0105006e459801a9033226c00d4817912e006a40ac8bb0035204e451801a902322dc00d480f917e006a406c8af0035202e449801a900f223400d4805910e006a3fec8ab00351f66453801a8f97222400d47c7913e006a3e1c881003501e603c801a80ef01dc00d403d807a006a01dc03b003500de01b801a8efb20e400d407b80f6006a01cc0390035014e3be8052801b1df4006406f8f9601ba39cc7fd0e711c7e3fe871e8e3b1ff438e47a98ffa1ea238dc8130e351d8640987608ea3204c3a8474d90261d32398c8130e611e7e40c879e8e9720643a54765902e1d923adc8150eb50bde40a82f682fb20540be47c1903e293a3dfc81f0f851dd640f87748e8f20ac3a3478190561f0239ec7810e791dee3c0877a8f071f643e3476b8fb21efa112c80504491a4e40886928ebb203c349475b90161a4a3a3c8070d251d16406869285ef1e0c17b42258ed608920bec75b02f91cf63ae817c80df1d1c03747398e8a01ba029c73d00a51cde39b80528e3f1ce4029400d8e3e003238ec71d00191c6e38d800c83b31af40ec4a1580622852500c033140120ee23a883a8db31ae436c4a058ae62a0a068c03101a1090e045824283131ae45024023804606221a1c03506850d1601a8344861f00941874041803e01021ffc08d07fd0ff604683fc815f00840574b8f841e2e3a560c093177900b60168ac0957f00b455f4415812a10521acc03d06b10d4601e835086ab00f41aa4357807a0d5a1a9c03d06a50ca60168328809300dc0244417812a105a207c095081d104e04a84128823025420840c38052030a062c0290189031e01480c6849b024c126425181260942129c09304a5059e048816682d702440b54045806e01120b6c09102d9011e01b804681b700e406d40d9807203620ddc03b037506de01d81b681bb00e406e4325805a0c92064c0290191093e049824e834b00ac0d24169812205a20dcc03b037106f601d81bc865700b41954327805a0c9a196c02d0659068e01581a2834300ac0d0419f8056067a5c8c02917211c561e18714857300b415c4bbd841a093a5ddc13909ee2ee602f82bc976f0e8c2514a43874617f2404c81f1012290a5dac3a30bed2ece33e83e10d092ec61d186550bed2ebe1d183ee8feb20143fa4b239646263a5d6c04301dd2eae0cc85868fe3207c3f84ba98bee0f0c2c24ba782a20a3a5d2c1ef05191cae395806e964f0cec59342d585aa142c36b473b80a61f2c39d4ba38a1e10842274ba1896626125cfc23d03a52e76583898897371b0c40e87b8973315ac4c447178e2e00325cbc1f505191e1e3d388190f0d2e562ec8b9389021aaa5c8c0a70252031a5c7c18103452e3602180e497170cbc1c04b8983060a325c3c043090203b25c2c04307052dee107828c96eb18244c64b67835615dc2cb4b578c6e1b4a3d2c7a500dd2d360fb828c96970c542c24b3b834e0742596cb2d131d2c6658c8594965b184c4c94b238c062632585c98f1616264a58fc42113092c663468452962b0c7c2c2472d80de1cac396478b902e1e2a585c61313112c1e309898e85bf0954166827e85bb0b7c03e82dc960320843e984c516ea1b0a578c2d50a2e1b5a571c68b0d1e2dcc36a44eb89d613a403044e789ca139c0304acb80ba017c15a4a8584ca) (ReplayFast.packedGroup 6 0xf626bfc19504cd35f65538d7b905e2dfc6bccbe70859015e02b870311ed35de1d284a297b716b45ed40578d8e134402b4c7198e227f26bac10f052535ce0de81c89ae302cc2434c7d98fa0ff23d3c7a707f935be3f588310f6d2dc620c8b709adb043c2544d6b96261b526b4c6c711f52bfe04a80930c122bfa6b3c5ad16e135963ee87b89ac710845c78d189ac31a2436940a581da03bc05280dc86f701cc038807511ae1064227837b06020ae421684af0946237a6afc0bf088535761c08caf07052cd659a88fa9ab70c642fb83eb05fd3566155828c98e727ec6394d57826e00b400b80c49aab09846a9c2a7055201826a8c293094217f26a7c28f052a04e4108806098f328f43d98c789a9b1e0c4194d4b8a56042c2524bef884e2fba6a4c6c709ce351e15686c882430fdc29e853f07e6048439a4d459a1a095c38d4d4380a61fec3104cbd997a12923ecc8c30022004c00787d89a830fe425e8d2c9a7f057c260853e818704d40614c5b86e600b2120c2410e6928e61758c5a805300a451c4cb3805232ca64cc029193129a60148a6894e700a4539403b805200ea54bc029152d01e6014807890d700a44354077805201da01cc029007101ee014807a807b00a401e44eb805213aa273c02909cd2a160148a84943700a450d4a278052289a030c02900c134f635b850f0da534ee23b80e69a730f0c1d34d37842a093a69ac12b022134ce2b9875a94eb138453a4d31841e07e2697c12d02250b2e28b82cb0db534b6282853c9a57059c2b24d298c86169232bc65719ad349e19d8d25884213ec2274d1f8842347a691c637161134860d381ce9a3f143c2284d1d82ba1cd268dc2cb0e69346635b850f0dad345e25f8afc9a2b10642294d13894634461f685f69a1f1abc3614d0d84b2107c3e04d0b8556099a684c4ad0abd212e3578808805300a44254d0789721ac43614d05883612e42184d0387f619a2680c2d7051933fe37a86c899fb11942224c6d98da010267dc23905c133e60fa82d7052933de3818c8299eb1be46414cf38c562c22678c14701b933be183871a9863140c6184ced8e061b1a675c5d3198533a631d872a99cf135c2234ce589fe1adc36b8493057e338e078828e99c30bb41c74cdf8c06006a66ec0cf08a1336e29784a299b3106c21843b7876a0edc57e43378a2a0cda110c22104121cd266bc1f50bf115f63d787c10afa10b266ac0cb02b60392669cbf30ebe008a668c56f0ae21c4a667c07f06a533362b286a90ac1332e19d8b28999303bc075814702d12d6620c8b58998f180400d4cc581020b6a661c613003533061868307141932fe3a3881a997b0f942544cbb829605a265cc0bf04c532de2298b6b0b312a7e54f8364996b174c1c14cb385620acc0304a398d921b1c15882b3147129a636486c70b0e04e45344cb1881a0e02657c2f906b132a6197833b195132b6160896a99570a3c14a8211057932a61bf8980994f0a3c1088294994b05142b04ca3843a05d40f04ca18296059a64fc6b30e82257264ec8e30022003c4074a738886111409c8a7299371744021837e942315cc5084461863a118264cc011002600e252bc5c914ad2a762888a9c86c70d8c4484c978a1e266a64ac41b09252d3e3828c82866f18cc19b8b4e99231ae43bb882f1921324e30189de992309f42f586d4991f1dec4134c8d8e4e1d72645c419124932261b482f9064d1d2626684428a331d2428c4c8785fa0f8c1a84c858da62bd431689d2990304bc2b445479902024404a85470ad1320e26886c69903024404a856698ff00d4018845298fb014c3d54c7b867631e62ca868d089d31de26282a10d8531d617d8c7387860c9a638c6170e3131be30989d083c7078c13e4c6d8e621cda62acc5506bd31ae20d842c98d30ccc62d4c6782be049429f446188c21102632c4d7088517be0bd85ee98c7184c4dc4c61878612a262fc613125931762c3858b0b9a0c925b9c63f06722dcc54e4c5b8846113a62cc6131221315e51d845698ab1ecc3c94c538c2625d2628c61f0e65313e07580ed025e05a2626c419089d312e27f88b2989315ac3ad4c419882128a623c19f0bf9310e25a8c42988b18044ef4c4381ea124a620c151095130fe09480a701852bbe0788aee979700d40178bcb11212bbe577827e9873189c61c4bf797ee27f261ecc3904f930ee0208364987307542fc4c37853e081413e4ba18782103a465c8cb001e004c00887fc96d312fc5d0487d905e0cec5b4413f826603ba006c3910f46014c43e800c814304fc05080fc986b00443e144c3802220321fbc4c307ed30ce31b89d698630fcc2a14c2f88c611e448545ef8bde078a616c39d081d30ae1908440985310940508450984f0c6c2204c258eb203f2611c7530e6530863f5874487b314541ec4c1f8a2a299c54e4c1d8c26245a182c72b060a27f260dc25d0e2530664a6862d12910c1639983050e2d305e2828c06982b107420f87169827060c0fc4c118832269a607c27f181b03c42524c0b852e03c413f4305883a0c142164579883a15e43ad4c0983da17e2603c41908a1301620c875a8077004c007803a98070ecc2f94c018b66161a5ffc3e50e292ff65fd827e950712dc5414bfb8ef620d25fcc5b50b8e26ec31689be97ef130425e871897eb18b40c44bf3883a107c3894bf1897a))) (q (q (ReplayFast.packedGroup 6 0x12e424b4e3f8cea0862650c4a50946041c1ce8060974b0ab45d245698ad232842af4e3d8d7a1aec4ad4e3b8d921b1c150c4e919650a7e141828104b60974150829f14192db631b8b6d10f538e60c6826094971c0c5254e378c12266a0f9c1f3002138d627586cc9c6719cc2b14e318526053c0894e2f8d9a38b61578e2b855a0182714c3870e69389e30989a49c4b18044d04e238c12267a710c7051a91045e23b8441063a110c32e88fb06261ff405e80f11276045c08888770d8e01fc251871503da1b342fc82970c4e253c37a89531c3f062470ec82d1c371dd416f4e1983d60a3270bc6470c92003a70ac6471869294e245885714a523ee05988fa9a9f270425789b280ab01546a74d5580aa35526a4c0551a9100a602a8028996701546594a6980aa29a2539c05514e52a5e02a8a9680230154008400f80aa003a009c055002513ae02a84ea89cf01542734a1b80aa286a022c0550089011e02a804680c301540304d2f85260a340a78d2e9403107420f8a009c27015426c84d500c138460988cb89c1702fc70540f38e6e03cc3a14de980aa37a2261c0550026130a3f2c0550a5a14bc3f24e0f858e27a2706c5630ace0f242084d5380aa354a705ccb904ca382610b8e0782720aea633c53d18ce31f2702c055055e0ab4143806114360e742534c3580aa004c61a4e0383360992700c12d1b412e9e0ab8ba69bff0ce41f9836498ab3154229446f8886111c237832689bf015426f84e300c137f639b8c778d1631da6fdcb13119d235e31688d7151d37e66fb89ef0d6226da6fbc6ad0d6e26d26fac9e70d5a27a26f9c5fd0bee08cc0fc4def9bde1b2415586c71bd622dc4b5869512cd37be3638deb0d7e37bc4d94df18dda17da6f7c6c71bd61a545de4ded846207e26f5c05509b637a665986c89bcf04dc1314d618fd620c43f6876b0c5a14146b08acc9bcb14145a84b6b96d611526f1c019074207ea6f0c055073a01842698ddf820212926d0c14d1b41377609781669bb7055c6e84dd9820e0a4a6ebc1ef0bf136c66d8894c9bab18dc4a54dd38bae356a6d8cdb1128d37460a784a497a32f440574dcf8c02251a6e6c6031295372e12386809b93069c4674dc790422dfc57e4dc582a602aa6e1c4bf0a0a288420c86ad105e20b44198b7f147620745a08afd15da113c3618d2d061a048c1a0861f18f9370633d8ba187ba2e826dfc2cd04aa09d26dec0d300ed36ee106824c9b73028c07d4db78362073a6dac7c1105a1b726d9c0970e2536c630989508287145c36b814308ad36be55788b29b5b174c23d83789b5718244a54da984aa24ea6d3c15305b5369602d84f69b472594309895e9b4302a40884b5f86162d7a6cfc5ab0b5225ea64cc61312992da602a800f19310db65b48987097226a21b5c36b06da0f326cec1f10519366e1ee83c10825366615c84ab094604b41e584f69b2f056c5c34d9598422ca20b5c16902d604bc02180ea9b2708c42fc4d91883216a419d830b07f631545664d8f80aa0044009800f102136361bf8381078e0caa6c5c30106fd362630989a09ab7010c0e84d45846e00ee02a803a8cbf2f044e7465d80aa04a403044f18cba020432f44ed89da01742784c778d1e351261bc6b3186d2f5635a8bd497b718a45ed43938726356a5f5c86517d5310e3598c76977f1afc6214ac185e22b0217ac2f5177d2b962b98ae4999716b46654a9d8d6e2a7216fc6b905bd17be10285ee982708bc609435387c60d4a698c1811a61361e4e98d858c0627526c1c61313a9360602a8011001e004c3e54d69908e2532671c61312652f065e089e091ef02cc05548ef80aa23ba01dc0110075231e4c989ef182e269203ac6870da501ce15f86d480e312fc5f38afc80ab01cc0388075119623dc02a88c6967f0b1c5844b3d8a0a0cec1af8c790f252b4e0ae8ad296772a1c6964b3589fe12cc29e4aff8f5e2bf255dc60f0e6923fe0cf828c91cf11545228a8a8b2318c45fb40938d5a2ab2047c0cb182d015e2c887b680ab015447385cf0126023c02b48e3817e099202bc19b03a5015647b805500ae238c6b4405791ee015c47f86f50df62cd2511c18103411cb6396804091f711dc22148f3815a09a2475c0bf04cd238e02b88ff0c262bfc47948db8bb20e0a46bcb130db5234e59786d4919f15ac2cb483b834a061202bc057118d0256353844080af025404988cf11e6015c31388f70baa19fa1bdc4ff15750d4e17e835280af23dc46788f3058e015402b86d50d5a2b6447d4057919e23cc4178a3b16fe175402a86cf0af6015c471807100ea1a6434b88db0a6623ac282856b11ae16ac469883b14460dea46bc69711d62c44049808f1676165a467c2c700ae238c049808f119e23dc34c869711b623ac28285a90db620bc51d8b1118f62a3c46981a70bb20742467c62d11d61a5c47b48c3905e2ab202bc057167a235a2a3c4210a1e2b32184c2a509921b0a048c4c7061210b202bc8f70a8e23fc1638091118611fc047805711f6151c47f8055012a158427c80ed01961ab436b882f105a28ec4678c0711b5233e3df881d0122015404a88c308fe158427c854711fe015c47d86ad00e601c403a851b05c2237c25c8d0714de325414b8ce3119d151e59f8546848308fc12045479186151c23f88f696ab2d54248457d8afa0c3a1ecc7b314aa) (ReplayFast.packedGroup 6 0x2b9c16e4f3193c218dc4ec4f299dfe1a04354870a95cf0694744814f15ce14b437886e90a3e3bfc7948f2f84563cae340865e9dff0dc41e3840e95cf210c744814f1e3a128c1e182fb1dfd210e42182b91e563a9436386e915ce3c041704f2b9e56197a796ccc310213cae5738edd05723c0476f85d30baa0ca4196801300be128c1f686a3049a1a02788c89f10212b9e42182b9047208ac25482870d9a3b7c32f86810d463b72421c2b91e0206947888ae710860b8a78fc96312be18044b2484385723c0450388431e3e129a573c2b91e020b8c15c8a0710862b9c794c013001e3c9e44f8d8e9e4b18243e348438026003c421832a9e230ae42518f111e3e0b72791cd350d993c8679086b90d6a258a790c96b0d7a278a78fc6e90d8d3c4615c84a31e22197a78ec0a71df93c6e3bd86929e3322244b486bd13c13c4611582391dbe1a04781c6e905b93b7e1b883c70659070602e805f057506960e08ddb00223c0c11a8d93034908d62c18234834b3c0c0e081a51bb6004474482870d9a041c115823104723b7c7888f179e2a175432f4f15926e3c4e6d5892c9e231a5c00c86a31e2238e42ef831d00c2064410c4f118ba61a041e383269dbf3c0c74482871dbd3c0e0e08ddb002208c44778f030b060612781cd9300fa069400c80151d12044477e805d1dff3be419341a58382006477f81a50b0620ec11a8011021a055c2538715073a07dc19285f90b6e17243314235846a3a860f8818490770b5c16c8010834b3bfc0e0801906560ae4194805f1706128c0ab801111de07c40d285d90ba62f0454d883a978324b44318bc0834b055c00881f111de2e0c7728a9b030a06942eb8ea09dc7279462289cc9d6f3adc7714eff9dfe3c0c2e885cd12693c3e43386b912d13c3636b86d51d8a18b47634f0b9966247a6c9c2391b253c0e0e08eff06e2006419582b91e02017400882390bee3c0c16e4f0993de3c1678289d09dc73b8c4f74f0793de3c1630989e89e07005408884a7002208ac11c86e90d021b1c32f4eff80320c9402e83c31dfe3c060ab814f094d3bfe00a811109513bf609481109df7173c48f4ae1934e276c57089809df30dcc2214ef7929225044a58ccb127907060e08ef5810201fc16d4ef38c0627aa778c0eb01da04bc0634eef8ae6165a776c98f08322682770c9590832255a755ceab13112b9e29684a6838302040e08cbd05162b9c2c185cb0b663ae2573ccbd050e1b340e08019057e0c042d38ee10ba616ec19383c31706281c25184f90a4e2b9c0c38ed31dc63bb439f87df162216047744ae78946149c27c8b83197a0a1c3668ae69ddb20bc36b4eeb962236ac7744ae78b761cfc2e982bf0b4e09847698ee30dae20bc5888ee91b5625fc4d289e115ce2762774c9c91336271c4ba8ee786762b92770ccbd050e1b3477083e51dcb2e0c76e4ee38d5a1ad44f04ee1997a0a1c25183a31dbf1b3476ec9df139a18244f54ed78e7e3b5c619cc3313bd3b6e4e48637138d3b6637f855e9daf1b5441787df1dab16044e64ed390e627ba768c60913993b3e126870b0d013b362e78eb89d97218c760c97f1d82279a764c9ef134a14144e14ead9d5a266a763c9bb0a0a2672762c9e9134214144df41c183823aea761c33b133d2f6e5ed89a69d8327bc4d289e1138627646b08cca96db27a44ea8b6d13b93afe4ea833b12f52f6e4c089e913c62f6c4ed4ebd8d6a2db239fc73f139215cc4e34ebb810201fc1704eb983760612759ceb3134d3ade35686af13c53ad64f58c9399262792759c9c51a2e2652758c9a30a0a2702757c70f0d8d3ab628289b89d5712fc4dc4ea9922a3a9e3008910838314b4753869503813a9e75283951c5d3a9625382870d99070675285831d4e32f4190832305160a1c083869b0bc6061403081c104313a9e75285830a5a020434d8ea70ba206ec0c2828b09493a9e2c18019064a0f0c5c184a7050e09844a88dcd9b9a2532752cea5050e32f2752c69b0bba176c7528cbd063a0a2c0838061031608640e081849d4b0ae4751cb830cbf218c32f4ea1929a373c4a54e9f939a3a764f28e9b8c2627aa1b7c36f078e0c9274cc07b09853a5e083813505253a560838699094a14ac749c00f0985330e66187c69d230184747c39d0bed37666a98dd8829b08d417040a9829a02a406e4e8d93b212e44d64e8b867610641af8a4d0eb939960088e649b2b15cc6ca4e89997a1c542544e878d0219ec113820d0b960932639cc730bed3a1657e842d0836265a6dbc18d1b6d3a0e08684a49d0307b42fe4e7f84ba1d1a73ec19b0b72161a73dc4651abd39e62328cfd017e110c1e584eb196631b60cb82688e5f057c63640418e5e010267ec0bf19f92f3607a8bcc9cef1bdc71d4e759c6e267a739c7330ea603ea738c99316eb2dd44c44e6f9342389c4cd4cc78f8e331c4034e6d8c0627ba735c9d11cd3184c4f74e678aa2153c3404e65801e004c4054e6393c618044e84e618ec21cda72fc6031261397630489c69cb70e946f94e5999be201a72bc013001e004440a4c0d94de09fc2568c0c9cab184c4ec424f83a2073c109824e9ca7018419184409ca318244bc4e259c4a266a727c47309be110a726c19504c9392e0ce858a9bc314846f04e498c92391e124867e8a832a242a04e4588320212674c63d19d1390e05d82629c83)) (q (ReplayFast.packedGroup 6 0x3d9c2dc8f631d6908d616e81a50796020411a8079021e02ac22d8aea9ecf06943768f5d07960b8c66182dd064e171426b8e13199f3d8c32f4cc38b96175c1934a439486330a171c2e31eba06943768e13099a0b741e58f670642178c34f8ccf1ed20b84780c1571e013da6040807d046a14cc57580789ecf069416e86ed1c26135c17185dd0cbe333e0f7859f0bf10b8e0d286ed09ae3da42d98321099a3d74171870b1ed61a847b38ccf05c13dae0408eff0fd13da60d283cb064e16f41b88c891eba1bb426b84cd05c61c2c3f486a11ecf0b840a9815708b93d96087880c9ebb069437684d7087e133416e83cb05ae0b647b28583064231847ae85b90b96105c34e83551d6a2ebc4654f5d85ba069417186ed05b23d941908049099a13640b4843f1eb93d960d286ed099a0b7426c82d902d20b5c26b843f05c60f2c644832706ea0dc47b2865f01de1f645d7c52d0cb22eba7b2c5d71ebb03bc4804e058c8a17e2376c1a505c60b741e58abf005a0da42db85c90dda381426980611eba3d8e6c981ef0bf217f47b0c3a30cc53d7e03d86629c0b38146c986f11ebe0e8c2fe828b09553d7e6c986a108ba054c5b44e059d6a286c1568d478e1e1b22675c70f00512ede6a38a1a8ddb069455f802d0b9217441ba858305c60b741e5869d176e1bb42698ceb00c11bb616b82510dda3d7c50d8e0503de08627afc2d905ae13dc08384ab07463a4a5dbcbb71ebb134475a4c5b83d620325dbc2d907962edc50d82ad0dc61b225dbc4f7120204cc05246f1893617dc1f6866285c710e462d42dd85c60b722efc7b712b10b8e17181a50bbe1bb624d86f10bed177e0d282e30bbe1bb45db4f5b8422099a2efc017074a177a7acc51d0a9615243f480129eaf134c03042e385ba1bbc1714f1780f23a4a171c1a51e2e0b8a640cb7f19013d5640d8a550daa27b27a8c1370272099a171cbb7034a384c26b843f05c6160c7a84ef79dee25327a9c9e112fe26944ec8ccb13cd3d4678082db046208ac10c8265056d2ede1718583034a00b42e88bb69e7f061403c4bb78796317449a4b1d9e160862421c3ed00250b8e17181a5163a126c421815705b52c7658e82dc948707b45218010963b06941718b1d176e0c4c376c43f0dd9369e0088cc28ddb384c3768c091be2364c24f82db1b4e02ac03b4cc39b1e003c6614f2f81ce2402795ca6f12bd2c761e58b1c8fd308e43f44b1d98ea2c741934c6398c6270a171c2e305b93a6622e8da109550b8e0d282e309ae133474c852d1dfe14b437886e902ae3cbc6c7889f80260044007889e9d33069474c8f17802e0bec2ef4e999e0206941e583271d320b6a780c07f029e1c542554e99834a0b8c1b884d7047208ac3718f2a85c7069415c8abf002e0b8c25586ef05b93a563f187271903264457e89a2976f2afc15c8b1d802e177e25582e3825a053c08841a5834a177c1718bb70b06364c58e831b1bb60c841918e991e023d2403d8ded0b8e16d420886630bf207bc03086a31d2a1a9c2998c8108853c0674c8d9314623284252807b03de0a1c2fc82190cde167c3314e998dde3284675c1ef0dda17e258ec5df176e364c17181a519d6055c7a48b1d0b9a0c544064b1d99d6055c2ef8bb71b263a640d28f430bee0fb40098b1d1bd933ae2ef8bb71b26160c17181a51aee28c42518dd119d53a6637782e305b2177c5db8d930b0606946bb8a31094633ae03d839d18ba130a630cd5304cd2ede1718bb70d9a0ab4157828718c201825dbcbb71bb60b8c7808f171e92177c0d28f3f06261f1c4088ceb1d313cfe63a84a9051617f278bcd930bbd211e49b884712653c066ed82e30bbe06946bb8a31094a128c03c87c700f60a1c63a86cd1b1e184c00d85d309852ede17185df034a0ae47808d6d09462edc2fb86f107da004c194807b101a3be62e985c10cc52ede11c89fb00f10b8e6ed85df1b262edc1714ded801e20325dbcddb0bbe06943778d93094a2edc088805b1bda17e437682e2963b171c58e4bb7976e003a72ccf431cb20c92752c4a3094a31d478e8ef89cb3017c6f94843847217da2efc1a50bbe160c78b88431e7e396436386cd055a0abc03083c31d4a1ba41704e59834a177c4218e5906363a24087880d1e8f173c3e14e59834a177c2c188431e7e3c5c7a385c70b9a3d0c72c82e09e9f2c4c6914e599ada281c0098e591b1d3d1e0d285df0b06210c79f8f469e9b28c47a5cf0309453d1e7a38f1705c13cfe040823104561c546b684a900f20a1c08383191e7d3d2600783e51ad93d1e16b87e505ae3c5c5188f03140e130a573cae713dd3d1666289ee81c303840e44f4387860bec1924f41991a2bf2421c84305b93cfe10c80609e7b278c4c089e9134e276c19d84190ae618a45b74f3b93da277c4be89a313ae3ce6691833b16262b92421c6ef10853c9e72c88109e2f01fc38a8f00998b278c573c60313d1210e25284a3029e331438a45df90862b9c0d28e89021e3c0c25184f9050e1b34083828b1bb60afc1808f2705c208ac03c8313062e018410c8edd0d2e3ce42ef81971e2d3ce60c38eb70b4e1754769873f0dae2a644964f378e161a042ed4f2785ae281c0098f269e071c5417d807a95cf210c6ed8ae71d121b1c78e8c6506e631d478184a29e6b170c7654dd59baa2522799ce5d13a50d4617c835095cf) (ReplayFast.packedGroup 6 0x3da47cdc5d112693e5e02d810503f301e40fc4f73933212fc4c14b399672128a7b4cf431cb23e440084ea58a5a3c5a730c3711d6907f638a808100b604140fe81851e05329638a88770a5a1bca1b8c11705bb172c49a41519cc2008a08bcf730cde054416e8c4118ea0dcc1b886c7022e1c3c2908ca50949045e7b9866f05ba310415c8c7506e6319403f8715073a1b34659852f094a045c61f42dd9ee619bc16e8f691f2e1b343638ea50aa21d24565839d1f313e5e7b48f730cde0cac19482b900ba0dcc1ba84a309522b2c6d086c70aaa3dc27b4cf730cde05447b485db06e60dd47cb86cd063a3e66659894e9f2f19bc19582b900ba12a45658da102d23dc607389189ed30b747b9866f17623dc47528eaf8d3e1a6c29942dd9ee619bc16e8eaf0a3e147428d871509522b2c7b48f970d413da67b485510d8d3e5e195832900ba017c2e28111002a1b3441c82b49d5f3dcc33782dd02a23abc37086c69f2b12fc4dd4f93822207cc1f684a69edf3e441ce83690bf207a47b74f918bee08cc2fe4f8f8312257a7c6c82d11653e2e7c4862d116625927c4c8b312c13e160f48f8500f13e1e32d88aa9f0b06bc0c24f838cb60da403c4f81831606127bfc969031227ba7bec07d0cc60a1a7bdc65b1ef307a42fc4f75821601da7b9c1511d3d3dc65d88abf06560ae402f85fd188207cc6f94f29832e0982733c7090aca05140b3487787ce1c520ffc5210a3a00420a8c15103fe19bc3bf8e671986175c02e83c31dee12a462086cd09f203c443b82971c2e17ec0ea89ed12ce2fee16688b30d722fec1404e6782a23dac0ff866f0d8e1b343358f73063a3c2a70ac91f038209821b4c1f30bf107fe0ff815106d20f2c55f843f1c260b8c1938cc306e216f470a807d1cce3ca42fa891f1072064475c4f299d0201dc08584ab02aa02aa733c70b10a61a0270ac70b1c2a192470b864700221f0a70ac681041a091c2fd83a310790da60ff815106d2330c2eb805d00be0f0c1948ef709522b2c6208877002a385c2fd81f9088602041248e671e510a1e080810b050e01821b4c1ff02a23dac2de836906e6385462082b908863dc429586a09ee312940948da108ba1a8270ac1511ee2192470b8e149ee305447b583731ee60c742218acb07463dc27b9c2b90bed3dc62fc81f31ede07a441e4f6f80c207e405b80789597128c56584a89ed731d42f08a438c8617da0ffc15103fe0f2c644832706e22ebc3228abf1c26330c521852f093622ac41e4a4382a20f2c644832706e22ebc0d28645157e384c6048cc3087e1bcc5bb85f9093e07a441e80770156034c480483d801e30d20ffc1ff0bae0dc41b981510c8a17dc2fc839d0572110c41e86e10d02089c6dd483d894a3a9432e80a7050f302403b41ff82a2191463941b9933e26f45e08a8a82a33b7433782dd107a0dcc7b4832b00be0ae4254805d10ee00540ff85bd1486175c0d281b90d420544293862b0d8e19ac1434f699d123194565c1511e3920f676e866f05ba290c63a8327065212a402e86cd10ee2b2c0538c65107a16fc22c86a09ecf2c4c36e4e239336388c4d24cf181de20f467880ea9eb30dcc1b8855e85bb128c16e82b89e030b144af4ef798ea0c9c1e584a297830b144b14a439dba1dfc337c4d7157d18ae007811085c7133455f42dd89463a9403f8714850f19d411d42359e561b0c3048a5a834b06941e582dd05c608d400b82fb10863c043378583062a0c6c2e385b50b9e1a54521828705c115362a6862d0c56274a2a6c9d50c6e2772143c049095a116c14b82871aa60ab42558bbb1d6e1a9c34c854d01ba03b448d86c310422d765888ef69487286c030813718c21b9e6e689368cdf0b7411a8843034a19bc26b865f05ba0b8c11a81a50cde13344218f010d2a0b843518f6a8cdf0b7411a884305c606941e5832d0ba61764337865f0cef0ab45ae466f94362f0211ac2e305ba06941e583df046a19bc2c185b518ba384c34a8f628cdf08d40d283cb05c60f7c16e8c8906560c9c26b8e1306e217047b182d705b22ebc521423585c63c0434a82e105ba0b8c0d283cb0cde160c62e8695087e133411a8f688cdf06941e582e307be3dd419543df8b8e174c19342e385ba06941e582e305f60be44218f011ece160c18a83df1436134415686c908b6004c33784170e1e3dbc37383ee8cdf0b8c16e88431e023d9c2c181a507be286c156845b15d20b821efc2e305ba210c1ef8eb488b708c4115821887bf3d9c2c182dd05c6210c78082f905f606941e583df09a601847ac84ab05160a1c10c86770cdd0f7e7b381a507960b7417182fb05f2210c780831b1ee20b5c22d801307be1014255812d09ed3d9e16e82e3108606947b38f731eeb135c32f484385f617f46c989fb051612ac0ab88429ee7069476f8f6705c60be417d82dd1e023dcc50d82ad1eea3dde50d82ad09a2351a7bac2d7002614b41f786e70d913dce7b3865e9edf0b5c29680129ecf0b8c17d82dd034a3d9c7098f6d034a3d9c26b82dd05c60bec17c84cd1c260c4c7808f6f1ee31c2c7b582e09edf0b5c22d80130cee0f7c34d84ab0bc20a2c1438219032e253a7b6c1ef0bf93d9e0d283cb1ebb0cb42eb89348cdf38fc10c87e90cde1bb61f7801288b70b5c16c80130a5a193c1f742e385ba06941e586ed09ae384c7ae82e31986)))) (q (q (q (ReplayFast.packedGroup 6 0x1724192805d03fa0f1c02f85cb0dd63dbc2d38939167b0b1c79d46eb9ada3a445bb8f910c8e2cf461a41fd83fa172419283c70b0603846b684a30dd614b43708ea50d023a1c0088fb38452061276cc51f1db13e963228e908987038454d81a50cde35b42618eb51e172e0c03d8baf8bee3e4433144c381c206943378d6d15363c0c19283c70d3a0d5475a8baf1f222e0c03b84c29e07160c18f8d5318c20a341478c5b0cb919be1e182b91aa6160c146828f18c2043c32e81ef03d63c0a070cf0b1c2a19bc7d580e09e1703847858e151f4a174c1ef8c751f6500ae040802a9f4b03847858e151f4a31d41938fb387961a9c7d8cacb08853e960708e151f493e8e7d189369f5f24dc7d6c9311f3718244964f0b9e16038470a83290bb2247a785c0e11c2a0ca42ec85d306560ae47854f559eaa206a785c05f03823e6c1304e1581c2173c70a8fad09ae1b341918f0a9f5b385407085cd005a3eae35186c69f5324842a681891e7b20bc4978b3996f22c444958b3915ca248c19d89269ccf3cf44ca4e1581c2160c70a8e67087e099477d4e679cce3bec0704fa795963a2438a807f1e39399e70a80e10b6a171c7d38e67166631047d44b339f22344c5994e6781c23e9c2c185c70b6a173470a83231cce1c5403f8fa99d123c7435384429ccf0e8c20886a70d321a8c2218d5f04c2030473382bb0ad21294108886f0bf13e9e34a80e09f4b176449b85d91f47317c499405988320162631cc63137d3e6e0d081810bfa197a36fc95512d225744b0895712ca1b7c4ac4f9595a2262a70ac0e10b0631742e78e149ee73dcc4d24ca593ce12fc4df4ad19f2a276208bc94f09a233aa070c11701c22b4426b8f9b00592b4608b8ca5022e0b74568487d938225f44f689a31a6a21f45454daf9b5e29ba568cad101c2275c4f689e50c5a27ac4b384ad155d3e864b38aaf94de2abc0c44be390ce3e5a568c0e1022e2b445f1843f0b063e7e132894e9f2f3e5c3614f9993b226944f389c316c225fa7cbc29d12752f8e1e5858309ee3d444a74ad181c20c0434e84cd1322268c4f58967095a296e6e38a6e83f31b0c52d860314de2592070c0e115a2045c0fc86cd1f2e3e644f689df1e860b744b3829713ca12a425180f109f2387457a4ad1822e329408b80e103f21b347cb8ad10b962f8c7ccc3231f312b4636386cd1f2e178c5688b769f2f0c7c7cc41f9822e0b740fc4f9393762fa44ae4f8b88e6357a7c1c9d713be25f44c889a30c6e15cc5b84f7d8dae2f0431b8e609edf146c2514f5983122592479c29711e53d5652a818912413c5e4b4895d097e255a730c2c512c107e60fc8eb4982330444f64d359d6227b2608c967059a3cea54bcc11132915467c586d283f3398408b8d351a2603840fc85cb0b06154477f8a969cc3045c69a8d13064603840fc85831cb23bfc2e585b300fa06ec72c8c410b92169c3858ec30c4e17d478b84a509f214ac7304f178216061403b4a979e2e1c2c76145519a263c5c2fc8369152e12942a884431ede37b22a8c5510a9e3b0a54bcf97152e07a43154f178c92385c61a4ec39d0e17e2730c9ed0bbe20bc51d8b1112fa275c63d89a28bbf06244b485df12b9396629084a5050e0514335866d0ac934d608b81f90b9617242c18e15064907e608b81f9194b16e449a4b3d8a42129c0a2856483f303840fc81170b060c042d38ca50bc62f8c1918d13167a34d472c85331cc2116400784431f2202dc7b780610bea08b410c4e59967a1294730800f020a3962730c1f31e2d34d666d84111d861c2469a84730abd2cf67308f551679344e1d18d12994b3e6c08b41f383e63292688c3a31a213cfe2828958967b25f44e089d713da27944d183fb0c5a2cf2733cf7d1e39396603081e9048a086269ac709094a15940938e6697c73d0c1928e590bee17f47c8805d002a3e4c03f866283f3045c2c181c1056e07e42db83250b3e17e41088061018209920fcc1c101c2045c2c18be3064a0adc0e086a11eaa07e405c826483f334d465e81f897c70384384811706423cfc5f14f5580fe3df429584a49e7f03847ac8ec38a361a8275cc86f0945398666d85211efa129266dc3a30a3a128a0fccca503e608440fc4ca58bf2351479f866297c7259c4f589c113ae27b44c889e50d660b1431684bf1eaa2c1259cc9d312f22f8c761835e81c3038436386e101c21b342518ad187863e62103c2070cd1296608080608dbf0fec19d8d1714b20d7a070c0e10a5e045c0fe8b390d3601f403f85830602169c66d84a507860514085828700ee189c2fa869d0dbe061475c81a70ba210442b2897d1382275c4d189e507f60cec568859a967314bc03f8715094507f6297807f19b612941e187150c8a0a1a070c117034a398419180e10a3e12940fe8a091f061c46007810506e33dec03041fd8a3e128c75a851f0dfe329432286f281c3045c73083210b0606940fe83710d361a7459c85e314121c447c1800f0cb63dec7b785f90de6304c22180830942121c07080aa9f073e0c26141fd9d6a045c73083210b9601247448f1d0886160c0fe85290a5a121c77f86e10dd602a43408f9f152e091c3154f9f824e03920fec3210b9601242d98e891e3a110c2c184a30e2a1a7404080a90376121c0fe816901c93e7612a80849ed3262c4c18acd12d9398608b8e611412) (ReplayFast.packedGroup 6 0x6d417d81c905ba3b726cec9c119bf12fc6d74cc79efa1b4a652c6cd062e38aa337c66f190b2a6c4a7466f836a0bec2548107039219bc28f8c410a5a004c77f8edd0632018475a8651048e1b84340466f836a0bec0e4866f1d69316e20c8acc94e7079c0df82188cdf06d417d84a91882072433781b505f6072476e466f820e169c2c18315063616cc18c80610cde004c0f382470432354c4a743298da6277c4be89d7134620bc2b98b11154507266208d131f22004a0dac32901c206d453981c9094612947a685e507861c541448697055a085c1ef80811d9a197a0e4c3291f560722401c8030da530d64cd8975139627447748d6113712ee64e989e312f2267c4de89dd0a9a2cfe6b08aa283930ca434a80e1065229cc0da8bff09522cfc14481c90cbe13e42d385830b6a173c2e681850d32069c5b6ceb716da3d146428c35126107260da80e103920ca45398bff0952041c5dc83de967f2ffc6b68b3e94e706d419480e1039206943668a731e9a38642f24a7397fe35b46208a730a5a2cfc6ce8010967f201c4088cdf0b8e3c92539cbff188213e45398b3f051a07c400885270a3a1a5c32f8eb70602169c2e785cd1e8a153479e86d2967f2ffc6b68f2694e7171c2ea8f1483e736ac4a341b58652038459f8a731462128c2528ca1021a0a2410b869507860f7c1d180e118b606d40f94c5b87860f7c1d1807918b617e2539c3291f5606940708ca51bca2cfc0d280e1194a29cc6638a73034a03840e484a1057231d41b98443026a32aa539c1a501c20ca40e485cd16f63d0c250829503de1a9c655813514e52cfe07081c9034a2d343668b3f14621ff262dc6631df216d463a4b3f9c9a06940708b4d0652316c59f8f471e59316e72681a501c22d347508c5b198d3a8672681a501c20ca42da8c5b166539360d280e1169a379619485c701c2174c63a8d6d039201ec03c8c411195331e6b68f2c994b2e0c25081fc98b712841474bb1826a02aa5bdc4a9051217f259fc52f021e33e47a44a85925a224c49b489f88322f523e1c54d0da519be27c866e8e133bfc750466f8a4e3e0c4f645e5894612941e1810700c117862a688448b3f16f42df8f6a898728c440641b58dd606d4008445983d6061211dc97913ba37944de41bf837e08ea21ecb831e590dbe652898e865307244a741fd83ee0a520e4c0e1034a07f40e483cb087e384c129cd5316f631820e4c1c90d4e07f422180b906de03840e48253153606941948ef70d2a1a6443581c901c207f454d82531abe0694221832918ea2e0c32f85d5125a24543048936865302e4060825306510dbe0fe81c908e21d2405c80c1034a3e2c070825315360ca463a8327078e0dbc79687070ad10dbe54d8b830ad21c1c32f4329863a174c19441c981c22a6c0fe81c906e610f41b78c75064e3bdc6b6805f078e1784261866f1e22310454d84590d36167c299808113ee3b3c2f2466f98822ec434d84590a6517860fe81c906e6038421e836f1dee31d46208d6d153614742f0866f0b7e3dac76e466f8e1217922f0c1fd01c207241b9843d06de31d46b684c38bc227dc406436f8b060c8c63041c983fa110c06084c3034a038454d81c904a602e41b78ef718ea3104772807b1d5d0dbe18e8d5300c20a3414781eb03de079c086881100f6227a0e4c1fd088602e440680e103fa069454d8d5f0886030405c82530cde0f0c251831d008e1784620836f03922e0c50385271da6169c59e466f9aa6018414681eb03de3c421b7c36f0646354c030828d03de07ac79344c383fa110c05c80c11abe038454d81a504a6130c33785bd18ea0c9c77b8c41078e203428e8f3b0cea15a2337c1a501c207f454d84c30886094c05c866f18ea179477b8c410a3a1c26406818d03621baa337c44304a602e4060831d1aa6018414681ef03d6331a261c44304a602e46af84c30cde31d42f080471dee310428e880d0393063400881af04920722337c4430172030418e8d5300c2316c14644c384a602e4060836f8bb60c74194cd5300c20a340f58f2c84a7160c1918d5483fb03840d281fd07962afc0168d530b9a0a3c0878f0283fb0694070866f153635b40fe837306de0ca4192805f08b22a142da85b30b72120c24282530f86130c34d87091e4e2cfc2b2851d1e752cfe0718e4c898735b45d884c2950b03840d2866f03fa0dcc22c8a850d4e120a22cc45909452a160fe83730652160c07081a50cde35b459f847f15092cfe0d280e10cde07f41b985a71d4a2cfc7b78b3d13d92cfe28f84a283fb03840d2866f1ada2a6c0fe83291d46174c59f4fb3897e263279dc011036a07c42cf823a9d4707f407081a50cde35b44068a9b1dc93a8600886eb112e08a43404b3f9d463cb23e1c10d0a42129a0fec0e1034a19bc6b6858303fa171c2da85cf0b9a3174024805d04c21f0c2518c410d3232ec0528a848f8735b454d86951ede3c2c2548289167e069c0c287c2967f169c7a2854d126230d459f4d859622284261ac82f16223d4c43d8d8483fb160c07081a50cde2a6c0fe8c011d6a167c2fb46eb9d420042261cf91186907f62c180e1034a19bc6b68a9b0b4e130c2e485cb064a017c1e381fd0dd63a9479d84a30a4e3ecc332889700f13ece3858e871d9e1a047d980789e7727b469a8f829d4b35b45c1880c8dd703840d2866f0986)) (q (ReplayFast.packedGroup 6 0xbec18984ab022201fc5d78eca882f06d41aa832909ae06943e1435583d606d4266832909ae384c14883cb095a06942d385830b9e173418d841701c209a42788eb7194e043c24f810d0d320d5476085c107de01e40f386eb051a069c14b892f16da1b0c76288211b0a24c22e0c4f106aa0fbc73280111b02327472b854d003620144038573167d0ca60f581b50b8e175426b8faf03d606d41e58328887315ac55141eb836a135c1e581a5167207ac2ed831301c2170432f41eb83d606d459c84d708722bd476e4b6b9d5e26e257ac64513f510e60f581a5036a10e41e58b390d3a133421f84d901c20c9c661805506ea2bd259cc1b509ae0f2c0d2831b01c22ce475a85c19c2617047b64b39836a0c6c19084cd034a07ac21c869d01c210fc26c83cb0b9601540248af5815204340b48f2e83d706d426b81a503d62bd42ed831301c21f0e3e1865e95eb07ac0da84d71c26069418d80e10e133ad4134c66f1ed907ae0da84d71c26136421c8291079609a40f58c890e120bec74c8a859eda3b72376c1e70dd91c260da83cb03d6135c70981a501c2330c02a849f1eda2a120f5c269036a133426b8e1308720a441e581a50b06172c18d80e10b8212ac087810d15ea07ac0c281bb0e1602043844af5807a00e422e45c1893e0152134c1b509ae17042668e13087e12b457a8edd05f627ec5078f6d0c4e084410782691a6a36aa57ac1b509ae17040d280e11dba1f0e70981ef0f8517060da84d7095a06942d38321063603842e087c31d6e27ac14682970d86208458889d713da268c4be8ee713bd1f0e70985fd0cdf127c65345c18636384c1e581eb1eca0152192c5c70ba60cb2148c3250d320a42192c2910d2a0c922dacb2706762daa2a5c979137a274c5ac898c87bf3db432f432587be0a440da849d079612b40d283010b4e0c9450d84d109ae19bc01580190a960cb42ec85c10de2329c02cc20104a2247c6598219030e1cfc496892500b2249a2a5c1b5064a134401584d707be0a4427c83010b4e16d42e785cd0de2399c7d481b5064a135c1ef82910b6a13e42e685a709a200ac3788e670b9e12740d2830114f624bc4a68b39105e1f0c57a868717710c961ef8291036a13e41e583250a9600ac640832b065a17043788bd699030c941ef865f0a9606d4709866f06260a4464085c3064a0f7c27c84ad13f6283c31381ef1272177c4198b410a92351c4bf8b1713cd351e6d78da29a3b389c4d04c818a9606d4709866f06260c941ef85a710de320439f8ec11772182461a89c68cdf06d424e81a50cdd32060da849b13f617ec0f780e08a970c941ef81b509360b8c70c8f910cbd0c961ef8291036a126c27c83cb0b6a17342a5886f0bee32045eb8324990306d424e81a50636384c337cca701c1152e14885cd0b6a0f7c0da849b09f20f2c266851d064a2ebc2e78e3287bf06d414885c70796174c19684d70baa3ebc0da82910b8e0f2c2e9832d0653384c21f85d507be283c108820f065115264e18daf12b90a4614885290a950a462a48c811dc615240da829109a2351c33784f9095a0c542a5869b138226444d189d713ca2d644be454b836a0a442688ceb0a9306d46a383cb1eba32042a581a5036a12741488a1b0cde15247268a1f1e42086c10184d11a8e13e425685a7062a16cc43888b511ea27044ef899113da275c4be8cc70ae62dcc4198b4117e234fc68e853e943f0ab450f45498a9606d41488a1b1a8e3204337849d079606942a4454b836a0a442688a1b0cde14b429786f71dfe004c3288dca8a933d742d383150b663044156828e865309a448f4291836a0f2c6a3829109ee04e409b8c811dba160c134894e85230a446408eb4852306d41e584d300c215242a5866f1c32320425682470d02189c19482910a3e3adc27c89eb1da61b4c416881d04690a466a381b507960ca419685d70cde38642a5854909a6018412386810466320424e81a505220a9c78a4329836a0f2c26980610cde3864123854b0a921a042e583150c9a189c640851f1d6e146c27c85a7065224e26a3c1b509ae19bc18d8edd190319bc00c81b509360f2c18089fb141e34447c886271c323934009852f1d9e32046f9805b042213dc7728d4699d733ac4a74ee596ee1b22640c52f09f212b40f78a1b13da27ac35686d3190220ba767c66f036a126c7c88d11002614bc26b8a0f1c26083c10881ef087e27ec31384f9095a09a46d5c9eb10ce2f8c40d8a550da627b2337c1b5093a0f2c0d2805501c106d60da82fb0cde3eac6d584a29d9b25a44bf89d9134a270c4c9833b0a0a09547224eaf8c1226f2752c4791abd3a8e06288389c9b149c29580129c33147429080129b5719bc34a8e19036a0bec6208dab039219bc72680810d3214ca726c4f905f63104009852717ae0c6c1898e4c9ca339444ba4ea19f6626f25ebcbd70bb2173c79a4bd78d2e3d1475b87c3105e20cc5a0865f0b4e24ac1808315167227545eb898b15a22c5a726c6971d9538660da82fb039219bc6d58e191c9a173c32f4e4d8d2a146c27c865f1c673adc2d383150b6a399c553882f16223d4c715ce5f1265386618d865e9b5719bc56c8daa9bcb098448f4dab8cde06d417d81c90baa171c7d7466f836a0bec33784a28ac338cc2b0466f836a0bec00b866f1b5612a46208f229b5706d417d81c91d6a) (ReplayFast.packedGroup 6 0x377e6ef8eca984b1a4420f8cd302e205cc46786d10c820a0c13e8739023a3092628c72b18a13b2e1958ecb0021396e00c8e5a9d9719241b44af7874a2bdc17f4e5980be133452f8d771cb23c74237418b831607b410c4e17894a336c085800f1c2e3de274cc0b104c93a5653789609ccf0e745c14e4d873a04dc0304e33902612fc4074dc5891237140074e279bb20e742fe4e1f874a0cac1ef80e09c33379c0304dd99bb201826e4cc091f02189c6e44dd1818e37445ebc40b17ad37466e881c51aa93856153824b1c2937466448d531c2a01841b98107052608c46e882e09c2b07bc0cb82189c1b22345be880c9beb043c2448a6b052a14ac0fa800e9b570b245b64da587fa14f26d0c32b0025130e5c18f6480e727ac3568c8900e623d445a88710c4e19044fe87190232018427b8c09098536167098ca09a8f167c0304409873a102418e84d50799346e2528d77167e111c1438efc99d710241e64cc399661b32167cc43059d32266a98c81851e0a340838c109877031c5eb4c398d5a142428589fd0e32131415286c2982307bc0304bd7873a133c1e64bb7806a00cc2cc4b97943632825bbc39d0799288e1078a2296db0c2468d4b47828a049c0b3445f88be110259fc0b9088d2ce659c8217032a32cc1ce8df29673067458eca1b0d992a1629084a48feb1fd44184a7380b224d45a3894e93e711dc4f94a5b8aea1652398c7311875167e060859e946f04142524a038eee20bc13e8c390da927ee2668f8a8f372a9c6fa86ad0f3627623e1c2c713d91bb670984a48dcf25b425f89728d433d24518467788b20a5211ac235140d19be4bf833b134909a610b8f6304d21b32330cbb70d8d170654d819d143516de1d282ff0bee0fac5d745a1970607dc0c283a30bf208dc331459f9c26111a278c4a50946041c1cc80608913043c5188ca7051e12ac709837302720f1427b4459820e06d220bca0300f50f7e3248cd686eb364c5cb4373899e3d5a195c3a30c8e17da192c441088e02fc24342918c821caa128c2171c2508d61cf807a84030e7c00941f980be36920f5c28f052608c40fd41b5842e0af20d2c19d1aa9045e4eb8ae513bd031e02c869700b21a6c06340e18026043425540c780b206d406384d70796038419685bd022d03860da80c709a201642d98cea818f01640638edd0b3e3a7a063c1b5034a031c709831b01c219bc0da80c700b20c6c0708e130b66160c14884ab1eda043c2d084591e4d031e02c85b30b6e0a440da83cb095a0c047a184ab025a031c34f87c2818f105c030405984021a540fc8201052207ac0da83cb018e0cb419586990bb20c9415c84ab09ba286c00c8017095a0c042d38235022201fc03e8baf00b108d60da820103f219dc50d420183d6031c15c81b507960cac14881f90956286c26e8019002e0cb41ba8201046a044403e8f5d0bba3b8c507820d041e35ca11ac2ad1eda2ba4771420183d6031c15c81b507960cac14881f90956137400b8235022201fc1008baf1dc508060f580c7057206d41e5832b052207e4255801709ba08d4088807d19120cb41b98e99143612b41008a0f04223b92100c32b00320c042d3873f04023a544a78029196638fc0c38ed4846b07ac06382b9036a0f2c195829103f212ac50d8edf191206941568f6d021a08d42ee84f107de004c1228a72846b07ac06382b9036a0f2c195829103f212ac0868a1b055a3b7c64481a50d9219ac376828c83f307e434a825103d606d41e580c7065a07e42ec83250656005c15c8291095a366425584d3022201fc5d78f211da624dc2a68f55046909460f581b50796031c0fc832505720a446cc84d307be01820fcc1eb018e06d41e5832b002e0cb41b98edf05720a446cc84ab09a609440fc8111028a159c37f8e9e890719443794251836a0f2c0f580c706560a446cc84d3057212ac00b832d06e63b7c0fc811100fe05142b38edd16ee2eba0fcc1b5079607ac06382b9052236642698a8500c1031e0638695036a07e40f585c11c2a0a4406384dd05f612ac1e583250b9e005c088807d04a2006403f8a1b0b062ebc1008b1c83f3031c34a81b507960a440f585c11c2a0bec06383250b9e005c25684ab025a044403f8baf1e4224e449b81f90a9a3d520e3c6a70d463832063c489036a1b9c50d85c11c2a031c4fd8a0f04222892063c4890b82385418a81a5036a0a440f586e709ba134417d84ab1b42005c08881450d3a0b742f1848300fa01fc50d80190b06080433086f30d8a098410c80c7038e3dc2244c6a1036a0f2c2c185c11c2a0bec18a86e7002e137414884ab022205146d080f109a20be40f58e99091228dc0638a5b0b961c3c364829713ae27b44f289670c5a387a57ac2cd1959296e02480e4946f32cc13046e78b8207ac0da84ad0dce1a7418087c393d626444b38a5b13451b9e2e08e1505f60a440da81eb062a0be425685a70dce27ec313870993d63e844f646e7895630441e5812d09ee368422e8469123117062e086950b0606d41e58d55129d1706194858303d60a440da83cb0b82173c2e68f43095604b40308f6d1aaa19dc37345c1865206d47bb81b5079606942e08061020e28da2e0c1a5036a0ca438444179eda3ad2194c5c705b907ae0f5869506510d560cb8264865307ac14881b506aa1a64266832909ae136420b80e1002e))) (q (q (ReplayFast.packedGroup 6 0x38b42edc4db0d8d091604182450bf217f41f3866280e729cc03985db13ca2bdc6228b3d169e1c3a5b6cf3f1f252d3e26880c7169e1b325abc47d017605945d64b4f89a232cc2038b76967b37ac36347c99c261102265c0530f92132a57bc07314e63a7a565c9d51caa271a54cc9e717ea25a251bc12f0262098a501c1ab0e251d7e23b8d5e8d431a843994739932a269c54b8f408d432fcc73f87128c4706840c08e2680e701cc4f6446584620a3a22fc0ad15d90cd60f3828c822f004c64e409f8c9222aa039ca730b4e24d42eb8073013e1cfc4eb897d13be18dc08b84d7066a13e408f882f16222a8c4d180590882119448c433580e6045c26b809f13be275c49a85d714e6169c25284a301e231d43668297066a259c70e8622866b135c252844708822a6c61f84651679045e2d38a73126a175c04f897d139a26444ef86b513ae22d4438873f08be259c311882f105a1f7c5888a35022e21ec0b8860d066a008c669875f18361f02311cbe912cd117e2d38a73126a175c039809f190a26444ef897d139a275c45a8871095a286c10187c306161ad46918ed7105e2dfc588842d10f605c466942cf99462b3a08fc6b516ad027e03989350bae29cc04f89cd12fa0b3c22f8967023e253c06386231985047e26b811f1321117e06386a108be0e745bb8d6d0cda383222fc6a11c5d0b3e49a85d712fa29cc4e6809f00e60b3c4c8845f12ce047c25186d1873a330c4a7411f861623d443885e70d82199c2568a1b09a2080c4e088b3105e20cc5bf8b41086e2fc429f811f17d9117e22f8b968d43286c24d8f6c8cbb35b44094623873a0f3433986c6813f01cc04f8b4f1d61121e3ad8a02813f29cc4e689d700e613e449a809f1aee1294251839d07461b1c33582871d963a4c40681051ef2018204fc5d712fa13e41678991061623d445a88710b4e122c2568a1b09a2080c4e085090a16117c4b3809f059a1ae42b586d5105e20b43ef8b7f16221dd42c08c250859027e27c8a1b08be259c35c82cf1322175c4be84d11382142c284820309b612b418588f5116a179c36086670c4e1b443208c090e721c843ac874f0ff6121c3bb8b7f086e10b4311809f00a202ba243c94f08be259c2458cb3154a065c71f81d503d20954141827d01e20a6c53584ab01fa3a4c1d2809700ed117e1258e1f055a28da167c0c709ae129425186cd1aee1b1c223839d0cd6197414382ad1e390a7e4b7850512e501ce5398edd059e259c2d3893500e627ac4eb8a73139a15ac14f845f116620bc5888059129e111c59f80c115962bdc1ce8061101a07b46e4445f92ce12b46d742cf859e169c49a85d713d61ab44eb8a73139a15ac14f8487105e20b4588881d00b22bdc350845f11ef0c944a7445f8b4e275c53989cd0ad6121c4178b1100b22bdc47b8df508be203247bc93514e60a7c4f586ad090e20b440e85a713ae27342b5882f1622016457b86a111ee191c3248e9302ae3a0a47bc93514e60a7c4f586ad090e20b440e85a713ae27342b5882f1622016457b86a1059e175c446880d021e352c6b68a6b1bda0e7420782491e6d1a862568e130d86092c14b8a36890f0b3c4f586ad053e01cc49a85d70da61b5c31382bf1c1a043c2448df5194e00ac70986a100b2055447b848708810b3e49a85d712fa275c539829f059e268c19d85a700e627ac35689cd0ad62dcc47a8871153220bc563ca3b16222a4c6348a1508a92a664f586ad0f861b5a479c68d142a16623b1c8b312750b3e2668f6f18ea0b3a22fc1fd021a3b2a167c4cd08bd021e046808711b20cec1b2429f80e629cc49a89d7139a253c4f58991059e259c7c689910ad6259c2eb897d103a22cc4178a3b18b6268c6ce851b0ec60a7a167c9eb0d5a175c4be82cf0f7220b436986d70c4e0afc7068c5b1bea268a167ce150b4e175c4be86ad0ad62dcc18587dd0f5e207451a861d030e082454c882f1476316c4d182cf138212fc36188f3086d0b3e28d82ce95331ab447a88b510e21b4c36b864116d90a462058c3a80e729cc4e689eb1126253c03984f9126a175c53982911c2635dc2518ef7073a351a148c93509f201cc1488a731cb2031c69a879999fa2462261c1ad119d0a4670a8d8480e7253c24585a7126a29cc43888b511ea275c4e685d712fa27ac4c8807312ce0a444e084f90f320a7e72d84c285230c2c2b5861d097e187c54c82911042206c3ef8b7f16221dcc14f4a99861615ac417882d0fbe2dfc5888775053f28d414f842c8987031c1b984c28f3301cc4b3899113d624d40cb8799138212fc1308297042217e43138ac68f33080c4b389350bae25f453989cd13220c2c35689d70ad623d445a887109f2169c24587631042206c3ef8b7f16221dcc30e8a35053e10b43ad84c904b6054214fc6ad19a610740b88173119e1b441ed829f028230923b1c20312ce175c4be899106161ab447a88710b4e1e646bb8e170612203430e873b02de30243b1862700462a640c4407380e6253a167c373194101ce49a85d712fa29cc4e68991061627ac35689d70ad613e42d38dd11382187425f861f00e620bc41687df16fe207451a84370d86061c47942918d5a14242858c43059e1ccc14886d4946f07bc6ba818b1019130e5eb80611bbe28dc406407389f2387c6e889c10a12142c039839d098612aa767c2a71e51) (ReplayFast.packedGroup 6 0x392c2c581951be60e8c1ce81bf00c201f403c8a37016a041405286df81b602aa0dfc663037d16465888a3b130e260c2828c7a86cb0c2c4c041439cb217741b281431326269434a89cf02ca279c47c88750a6a17742d3848b13de18b41ff897f0bb224da1ffc419061610e43f386170c2a29ca0a1c5dd0286262434a899b083205944e585dd0b4e2744316892d0bb225d419d8f8f105e28ec588845304de166a0a1c5dd0d2a177459685d90ad60d9429a81650b4e219c6d18613134227a445888f1131e3bb44bd8ebf0616307c35082550f721f9c4168e8b0872050c30e83ff0c821e921b7c39d099e128a1b2c1650bba169c1b289cf132616442ec836e8b23270c4d284190ad6279c47c88b910ea25fc185833b07f636447cc87970a06141c3ca87930fba28f451a8439041216421b7c93706cb05942ee85a719c617641b2895712aa257c18586de86cb0dbc4ba89cb131226e4755899b067610641fd8f2b104220945bf8b7914762d04218836508a61514056803f0196056c072891086df1acc6c48b070c2625ec1b7830b1b8e1ba2671c92d165b0594671486d9caa1b3c68e8b2d0c2621b447889bf1d8a39720b2c5dd0baa0594497472395fa1c8c74a44878d72121a0b2c5dd0d2a0594645c5d5127105960b285dd0baa24da0b2c5dd02ca1a642ea85c70ba6012448f89010bbf02fc23c8cf082cb17742e385d5125a177464586990d2a3c3c0b285d50ba6248c2ea89250ad61c1c34a85a70616249c20c8da912061d6c745847f10420fc46848be282cb17742ea89210bba17542ef8c8b0ba61a642d38923124e0b342b587070d2a3c3c6b5862702ca240252ec76b0eb9059623f8a5d0576134c0b2856294bb396c2b589250616098c13080ad030e297272aceab1c7f3ab46d74c8b8bba174c72a8e591c7e1a5478785d50b4e1b9c166892b053a3a0c6458e7e8dcf1b9c14f8dae9d070a741628a911cff215446c889902e6260a548c33b152138fe4ac895712aa257478b8e3e9cbb370c4594e5b9916249a72cc6990bb939562ee85c70baa24b22efc5dd0baa395449b41b9837218dc2ef4e558bba175449885dd0b8e17547cd4e3f8a0a288270bc4cd08e23836063844094e71ebc57e8a73086535ae6b58aa29c031cfc55187eb10621b544394dff9db62742622c98d0c6e26525fbcb1117ed30ee4e98e5d13b12fde5518922964f3abc4e142ad855a1bca539c12509951b462518e010955081e1fd89d70c5215cc47a88b510e2268c593833b08321fb45888b6f149a2d0440085070a060d943348605040e1cbc11f8bf70a89177653989cd0082279462285dd09461b446ff45dd9bfe01044a78c3b0bb937fe4e680411d3937f660289a29beb392c50d4df187ce0ea253cca790d9937b626b8674822301fc00b839f022212aa6efc6cd094a374610b812b00c137266618d1b873a128a61ec9470ad62522577caef094930ee59e8c2d94361b1479443eb87d60f9c17f807a855b13341564c1b86e637842514bb59aee07e472d471186d21c4403c4a038cb22ed2449c34117590aee2fc821105751e660a4815301d91ba6361829d1b451a867768bc2850f0e74143404185ba0102335c6f715a918ae16c848900ed167e3228c1b0b3e3b0a21bc145024e18aa1cac39500c10a2e322828a855b1294223814f1e390a2e6c981bf8bf234c42c5404180e601041568073008206fc3f283df1db906fe039804113d627341458489037e19ac7068892851701cc02082d705b23a4c4f589cd0656224a020c04100e61bdc3bf8a1b154a253a0dfc6f30c8a224a020c07300821bfc28f89eb139a0a2c44940419382259c4f5829d0d66275c4e6856b00e601044c884bf0d86206c34e8c3b134505ce2b586b3097e1b0c41087df0c3a206c3b98b7f061628d421684370c3e1a4420e827f04fa046c0b986a0808327ac4e68609138227ac4b389cd13ae23d445a887100e6169c4ef8645037e1a744d1828b09f20b0412a86730f2a1ee43f389350bae25f419d8acd18d22a4c22a84250356285438b80411bfd19ce14e86b30eea30f2145c64512ce27ac14e86b30de60afc2fc85f71b26306c0ea83a50516095413e84ad0ef6209c36141bf80e627344ef81bf0fce27044b389eb053a1acc4eb856b11ea22d443885a70ce6268c70281d50582095449a827d0bae1ddc3bd897d0eb6209c19d861d084610946218a930c3e280c3994673818e1e644a741bf818e19cc322896713d6207453784ad03922ddc68d8c2d0a5e1ba43f28ecb126a19cc0638b770bae0c9415b81be985b07240638645185a129268dc5291a36253a6cec33f1bf9021e474808711a1352e50d8a9a9a8f31d425142ad8efe286c1568ae8993b25d44e3898918b6266a642c96112b225547708acc987f262c4c1843912d90b6e03f80810c9e0b6c3794c3b883209543a34c25911a01e233acc25094906fe03c81bf00c202dc22341bf8cea30ec0f481be987707a471f4c2d850e309678e84468b3f167c296840e9837017402f8fa48b3f19143798df1065630b20e4c3a50391016e02d859e8ddf26947b98a6f12b10a2e377828b09492fd637b8b3c8073035401c4bf194de2572145c28705160b6a5f6ca0f101501ce53989cd00e6253a1f0cd9b08260f842fb4be983de35d25ebc22f030606f25d6c33f14292d3e23b844095ef)) (q (ReplayFast.packedGroup 6 0x271c4af829d0382272c35988e510c2051424583e30dfa274440f8f010daa2abc417882d0c32186c26487750e3e1cec3ac876915971dc412a82df0eb609f405085ef035a36fa243c1c11b4607046c1856b0382051460e86fd0c262b2c4f482c1053a09542438862983b07040a28143183a308623f86aa85c7156c1718382973b128c25282b9015211ec0218b870aba0e0a1f1c1430d550bf615c837905fa0f8c1ac488583822e72233c32f07e20de2171c38105f20b8a0e0c1450286070438386ab08fe2412168cc2105a107060a281430e0e1aac23f8911028a050c38386ab08fe242448987070d5611fc2338cd30d2a070425284ad16f21acc4208885118232d44854cd38e0e1aac23f8902980b12ac0fc83c51c0e379c27b4acb8c263bb2368c5ad12e9051634a8acb028a1a6436889691326273c4f78b2d1efe26942b58f0f04aa301441746d18d321b42565c14515951b460a28da310da3c120a2c699028a1b444ae89c51386327c4dd89b90ad60a744c389990832129407882551e360b7a65ac4190ad629bc5578daf104218fc320851716fe1d6c3a1842d04b609746774c8f9f2a3352368c6d113b2276c7ca8e611d2a219c40d8a5515161a644ce46d18d321b420e0c3db04c609940e08dd0991b085c03046d18da225a44c989cf13de2694764856b1e1e10645fecbcf11651b460a286d11e2e3dcc5b6c4a501e21aa2368c1450cce362425280f10da22db442688cd191a25625b6c29d14de323c16f46d196f225aa354c867097e2654160825501260a745fe42d18ad60c2c2d5843905a23a2a2a4c6e713010f6e053812901890516256848b0d5205144e188a111c226e44c3895d138a327c2a48bf10ad60a741628aaf07b6208440d86410ee6095413f875b0282106428c46a9895a1a6466a41458d3205120d1c69102e7284c13141458cce12b40a28d8919a633c45bc41458cce2db42568d8919a61aa40fc84ad028636640a2891f02e6010c65a837f080619e41ac81d30032068a0a2c1f91c0e050c1318261026e13dc1e283c90da212ac78e807f00fa051469880ed0bfa199433f81c304992db62568d8916da334a6e3c9410bba25425b6c4ad16d9362667189568d5312b433386a896db33545bc8173090233c2354c69919aa1aa45b6884d119a25644ab896b12d2257c62a895c96db33545bc8f0f1b12270c4dc8b6d130d362666a8b7902e62e546784b7993de274454b886716f133c648d8daf0a0a242a0b9cce319aa09540b989ef13a22a5c4c088670dcf15ac1858be082e7335467182551e1e0b340b989cf0ad63b320b9c6e71c7e15ac18585ab17c20a7420c885511b222640b94ce3932626542ee89828d531aa466a4cd3909a2334669895899ab25844ec89db1d8e36ba354c6a9138626e44c3895d193e2db64cc8bf10ad610645b646a98d522134466895912ae334e4b58969191b257c62acdc301251aa649b88670d52274454b8b7994de15ac5b6c255197d1aa649385dd8a0a36ba2cac3c90d09050e2ee8143037e2b5426b86a91c1906fe0df85948f2f0cec1fd879691271bd46f58ad68b2b050c2ee859506ab173c48f86a3167908ee2a68f21047615cc1aa882f154e06245b645958bba050c67b85dd0d3216542ee85a7112617642ea8949041336a4104896513d227544c789cb0d7215ac62a4a5196fe2de451d8b41086629441b3485d8c5a30fc42e89411a1224f242ec85d11c225cc1ff8998987f25b44c189871ac230fa62ac9a11d8a3afc7224be1991a10b2449c91f0b2b050c2ee85a719ee165444985d91cb20a7c4b0898b13b6271c4dd8977133a1ae476382cd06160fec20c8a8b105e20cc5bf8b7914762d0421983671226294660b8543015a00fc66a489399c624ba2cac5dd028605944b289d51396338c2b585d91cb236244bd429f9b8e2cf438182098412257c4ba89d11d5a26244cd86b917c108262b58209134e260454b8995138a0c2c19d83fb16be31543c98a3d04de2b82104c62d02e225644aa8cf112b905c6316856b0d72062441787df16f228ec5888087176e30fc2ca859714a205c414f896f1126301a0b8c7df146a08240b8825519a61d6a6e3c16512ca272c4bd856b1b1305944f486b9131e1a844d087b918b63b146b9c703167935ae35c8419152134262828d9096ef2ddc6614cf19ac210e2671c5dd0286059472c893312422fde49c892d1cb61ae431681890ad62f3a0b2c7011679050e2ee814302ca173c49741658286059456541438286177477d8bf6993330845514bf782862fdc4a84c3581e2386a5fbc143128e050c0b28c98977321d447c89e7139e25fc4d283ff165b279c31689ee903f272c31689d083d3207c0f480831ae51f266b4891a86ab2fdc493414386aa01640a185dd0d4e392c3e44355837e177459685d9028605942d38355018e2a7c34c873f186a2ee43048ec086ab031c2ee85d90d32059402d8ce306aa3cb40c68e390d4e11047098f851d023d8415d4355967e02e41aa8e1299c720640888356965b05947d14b078a9a18a44f14a9f899a11c42204a73832a162a0a1c143037f1a542ee41438bba050c2e78937037e17740a185cf02ca38aa3d2ca9f0b2910462e686a30d4e392c1b984a30abe0f741e0841084772ee44cf868d047506fe2ee814302ca1a642ee85cf0b9a012402c86a70b6e) (q (ReplayFast.packedGroup 6 0x47a104c24305cd07a66d4875a828b051467b86990d2a08ec1bb8143041207a45da84bd05fa25844c589bb133a39847638977138e1ae43ca83fb08323c342d7830b105e294441942fd86ee051411d8695041207a424581430d822ed417e84bd0da205c42d6829e82e325d46cf81708f2b0ddc11d820903d212f40a18bb504891b464ab895d12b22554684895e897b25944ea86b90da10bf64a68949128e367c42e41e984760ddc34a8145028607a459e8aef097a0bf450d86c504c60984058820f0322283c2fc80791ebd12f60a18145047607a4577820906ee245c482824592260886484890b0c5a06244198b41105e243c51d8419162218b42828c171792113c3928341175907a634a814504760ddc0a1890303d2247a104c69504760ddc0a28143134e26544ed8879117a23f44e289e904122bbc4e8856b0b5209143cb8981098212f419d8d9116be140c28387950f261f7451e8a3515c2088421c42458286051411d820915de2cf41bb8695048a0bf450d86c504c60984058820f03222fb2577cb390b0d091634a891c84131a540a2823b06ee050c48f891d03d2324434a837713d2050c0a2823b123e24740f4898113b616b410441e983d216142c3831f0332286c6ef41e98902010c5ca82fd09b6286c362824503160f840f48383057217f211dc69904751b464df89651dda26844bd82c5152108ee34a8bab028a37443818f2106ee050c5778c3f0a9a08ec4b08865115223a44c589bb133a27547308ec713a6062420c8255105e20b44198a3b0eea2d0460b844f1a8234fc06780cd094a03c413f8283053207740ef873717d60cf438d423b828605145778bab0da2311c3688143028a1a541bb8dd10e062bbc61f8bab1b36066c5cf823a9b37128c7a1858c988f2c5466146d1828605141bb86951e4237443818c4715de30fc2a68db317561b4417ec4810946366c17e4db392ca27747ac85731a431a844164c3f93d2398c531893895df05146e887030d2a36a44a98c3f028a1a541bb895315ea36a45d58f210a9a0624416877515dd311e34c890512161a540a28dd10e062474484841904aa311c4894cd580be330a61fc96112ba25647708cd4975705146e8870306ee1a540a184ad14361b145d58db30d3237a478f8deb1c1a15340c4882f162230fc5bf826304c202b40cb8aed124d1b4614f85a90da130fe4c58989187e2494547819700863482706c54d12ca27544c78eed13ba3b140c48bd51c0f20bc5bf81a29bd709840cb89389b672eac0a28a1b028636cc6f4c19d0b0d36ce1bb8ea9122d2eb648989110b522eb44674797932a1e5c4f44bab828a286c0a18db31756247a6e8c1450d8e05140a184db14d237423cbc9d1134e276c4e28a970f2e260261fc98b132a31144c48d9f187d37460a284db1bd236ce4a38377129a18044a54377828a050c38086c70d92286c0b284d11b66085410b891f0d0a1aac1bb81d29b67136c50d86c9042a36263428bb3081d176e2ed8a689b071d4c07e41458d3205125cfc9230b5a24ca56ecb9f05cd10962128adc9a6706542c34cf18b2609d22c8c62d0b5a1642623c90f188e2452425c637109620b45844cd592c6311e2828bd483731c542c24145828a050c0dc86ef0372254240fcc91188d06e60a2881f028606e4607ca63124106e60a181450372207c34a8cd510ce298c49c892f04aa0b34607862d1265303e14e8c0e99df361c4338f450a9a0624417825514c624c266ac1430e0e2abe6108a631201207e40f8695028a335449d8949128236a44338143127e10644a68849111623244a9862d03122abc48f882f0c32186c25684c90eb6161c6bb87330aea15dc0c78db30ff9303e0c48aaf105a12b43ba8c0e99ab373440fc81f0371311e2c285871e86311a669cae31931207e0a18cd28e471c1c61045dd983a12aa0dcc143028a06e42ee86ef94c624da2eec951037305140a181b913163e544ce8723060225242c4892e83731bbc34a88670bba05140a18cef103e25744ac896b0a0a06e45228c84903f050c0a285dd0dde1a54677881f180a266420c825519a933be2c285871e8606740ca8df28ddf177434a814502861bba66ac9c510ce06e44de884b10591bbe43386ef12ba2564770896b12aa32d61638a908ddf247c40f86ef192316142c38f430332063c6f94c1d9e861612602cc0514c6249a602c4bf14de20845bf807092631d6c2b98930976b161c2c28f43161f3e4469885fc8bbb05140a1869510ce17744428b0f12ba3c5c4b58b6d92b214147708d7c961f050c0a286950bba22145318b0f01e224ac25f829d14de208440d8b7f0ee6161418082df1d652c3e60284a4910b298c49245dd8d2a2c3c48f88850e1a2e542ee4b0f90ce257478b895912d62f8c2828a99961e206a442c695028a050c48f85dd0902010c5ca881f0dde2ed4195858706b206641c086710cf217e46098dd28ddf36a414e8867110a3e5c37784bf1d4210644e282c10ae61d6c64848859042206c52a81b9152e34cc4f1481f930e260c67184ad16d9177649f82d1921e242c48e84bf0bb907060c7891e828b1a640e08993134a10644ec89cf0ad625a40a281430d2a27bc78782d1179e2a62168c9a5139e2764383848712fe095420c856b05a1121e38383e388f61aaa0e0c699028a2214243899b038211fc48841c18832) (ReplayFast.packedGroup 6 0x2ddc4ef41e995de277c49a891913ae066c69981cf008625f42d68206839f074c0e78229037906a6050894f12ce05d44f581e90d7a277c6f781a909f224d46168dc8835302844c889cd1346253c4b3817513d62fd44f289c113ae36444be81e90d7a277c6f789f1123224d40d4852d0a5e1f943728221048a02c41b481c91019091636682b3196632ec1ce8b8d015212a2110c49b1f0e286a0d4c99113ae279445a88f510e2088405681a9095a37220d4c41908621eb43d78a3d0f661f44603844f149234fc2cb853d019a0cfc1fc81a883d302844a7899102ea27ac5fa89cd13ca27044d181e909f206fc27c841912ce0954160875d0d261c9c3948935123218044ef8221015a10c421984ad0a6e0c2c366897d052e097c0218adc84432cf413186c5044107a6050894f1322259c0ba89eb17ea27c44e689e51382275c45a88f510e207a44d1422184c6346c65941e9883209543ae874508460214393876b16821fac1a08a95180e34fc06780cd0353185c0d44175814226444b389c10d6612fc537882104aa37f20b8c961179e3e22050c14509f2122c0b8868d02ea22a44dd898b10ca23a44ce8961129207a44ea822113b6323c459882f105a20cc51d87751682305c2278d411a7e0bcc06680a1138e1da449740a18ae2334438d87330eae0a6405082de8443252427c852d0a5e360410d8893137623a44548ad113b23a54410882516fe28ec5a08aed180e34fc2cb853d01320fd43a541e982ca1a54647417582e21a34343814509f215ac2b9817512b224ec4ab895f12c607a44b2869512d618b45a886d312aa17345778f171af505d60b885730ad61a3c3468687028a13e41228695076e05d4110835515de278c663882f0ed224c2110c99b1396274478089b9152225d4110892c82eb051443784f902ea10942b5829f0e1a15cc3478ae10b2227144de89c3116619cc416459185a22f742e68b9312350ede0a2893f0b22247c61e894b06aa2ed40a5890285a315dc2ba856b0d1a1a1c14e84bf0d8620844128b7f14762d0468b8a7115da316c63f8c070a7a02641db8bc4848b051427c8695048a05941688174884b311c4d242d18ad60a7c2e38a631256171c6028936853f273c4e88cdf1371091649f85910bb630f20b8c14509f205c44c5899d12c2106412289db04bb1ae45fe4245931626ec4b0814509f226744a4825d112627620b8c1711276051427c81e912ca1a544b5862d058e1b6c4178a3b190a24140a5892083d325644ab895d119a21340a284f90cce05944b48f170d2a25ac4338aa71b86257c2e38b6c82e310940f48695028a0b440b88941134e26844938769157a09140a5829e82e305c44958171028a109434a86a908320b4457084f910a20d545778f2112722a9c548882f1476248c60b80cb12021204699886d01622d2c435486d84c603a41598cba90a305c40a2842503d21a5427c8bf70ec505c60a2842503d21a5435482d102e21da60a2802b06aa066c69981bd039634dc1304171828a10940f486950d520b4427c876304420a7c2d68171130108860a5822112391d8e4f486b91a422a9a354c41909f2254c6d486b9171e1d8a168c1e90d2a051427c870d05a21aa40a5848112721aac2e6886d126d1cee3d7881d0f822c140d1425d897e10643598a6f104220945bf8a3b0eb62d045388d1715da31fc51c825d04b634fc5e841e9828a13e434a873b02ca254c4a086b90ec610640f4473b89f20b4435485d3029624dc570873b04aa311c20c86b30eb61d1c41787ad0dae3acc5f389d08e77311c20c86b30af62ff44e284bf16f11aa657086a9134a270c4f78d6b12fd1aa63598c4704aa3382168c2d1123516464a9894512a212fc6e34425828a24fc34a817502ca10944c48355110910964ca898f09f215ec459882f0b2225b4122814b124905d64ca814509f222cc4178175131e2c2c2c8896d0b9a22120bac17513121ed44924175932626540a284f9130622cc4168775103a20bc428898711aa122c30f8ce318860efc39d87330ed21d4c14e8771132a0b1435c889510a2261c35482551596028413e842502ea36fa40fcab9103d17be39d87690bdd207e6ab8da70b8e207c5e0899f1b3625e26d3cf01133625d46cdc6d71ac7291462d4d5793a2278c2e3881e9a73175435541e983d220ba670c4190eba1f043b5882d18b6338255cc7070ba6103455c4ce19166260261fc249187d2f76346868713de2f744f343e9801e004c670414b8902010c2ec83e90a6605540a58b869a13003c00980111009338600888129923092c33e45db8e02171c2ed4c678b9e1aaa623c6c11ee636bc4d34c3f8baa19f2211c423067e0212612c75901412b2e1668aca979300845e44c1f8d6e358a00fc089003d10e62d58438973f106c5cf4b078cce2c1a382c705154b2a9427386c697932f246334121979204821ffc5af07fd2fb63568daa83b31aec0ec4bad821e37122acc341183d0b8e2ac82e28e5f004c6d3401f803e1cba129c05f04a52eae21f8fa6973f1ac47204af9895e2be25afc65b18492c1e2c78b0695eb10346d64ae184ee2bd2528c4d7088121760408de28fbb0ec46704797887e355a3cac6cf1e1d1b4617d8d3883531c6439989fd03521c4a2cbc507097b057429f41a98c6206a42cb43778592190436d42fd8c7206b4777423b8a0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x354a142c10f194212242558285073a38622dbc3a5166616dc7c886f11b31170615585c104c1176e03b82e08b8316240d08f63174916260cb8d4a876f1a541db454b9aa6018408381ea876f17041108589076e171c03982691d6e34cc2ff85850bb6152c2f745ff9aa63554131819d07b607aa2e0c221076e171c03985371a6617042f7858d033624922f7c3c306320f2c32e45c1876e01cc11085370b8e34cc2e085db0b1a066c49c45db87860c641e58d6d101517061db8073044214dc2e38d330b1209a475b854a8b272ab42c8c73b1059152e20c858507860c641e58d6d1022203c7198d7b15590ede2c48073044209a41db81e312010ede3868eb7076e3b047a28b230a9a10642a589bb137e26f44b98573058e0cec2d68cd28a9710642a687b70a9612fc41689d513ba15cc39d454b8a0a12fc301854a8b1301cc11082690b12171c195835507be161c0ca819d0b2232246a9806110860b845d38077016a2eb22c8c31f073a0c641e58d6d1022204c407880b100a1f2c3568419196916261108073072614dc6a98c891aaa098c0ce83db1bb201840fa8137016a0b840ba84a887270e747c88baf16661bc41c984ab021e3c2a29bcd531aaa098c0ce80bb00c10ede2e68b9284d31704122c58b018e161a110c221128108a62d68d02844325241148073048a09a41db85890c4e18b45fc8637137e26f4195858707be17dc2fc8117041e04340ba8e9104422e9c0aa8bb0876f1a541db44c795621cc43a143b7927e08a412283b712a612fc20c85050d5a30642e38d7c876f01cc114824512a209a631385db076e131c4f482690a99131e1db85db0c4e2c1c134c2690bee17e47a181ef03ee289a134c3b70b9a161c2c2831f04d238b458e4245848a20bc26385370b131a544e2453780e61d0442244f7994e07ea263c695048a20bc3d88952890f0fec120866885e727bc7648b20848b24fc11482f3048a254c333891f083228ec4a28505159a24f42e6844f065e305c0658903008612045c38c9b070205ac18f807f0825109619f8a5a882b2d046964245927e08a4039891f16fe0edc4a8824512890bce179891e86ab171c2c242f396fe24fc1148945129a176c4a882459a2e0c042e78584845308a41aa88c9111621244a48941127e25144a38c3d129a254c2d48419183214145b782f30fa634fc12242f3867e0d0442488c914762c441798c1687f3359451a435586aa01cc1dbc6f50cc10d561148db085e7285454742d185b20b4214fc29f021e33e2168c10d03fa01f4297862b05970e94070429f8cb607d45af83a50bfd09162b584190b522dbc1a087d3105e35041bb82cb18e108a603982290e021982114c6670d2a23244248949128224fc4a2894712a231544a940379306262c4c48c4512da0b1c2d58e00803b363c0078d8107d2004c00881171cae1f1c00e803718a9088603e810d094a12ac1e28bbb03f213dc1498137175a05d41d4801903f505d61d281f700ed051623d85cd0d5502860a2851f0142258449d895712d605d46b98795044213e44ac89650c5a1b4c4178a3b18b625542e68c0e844305d42e38c0e82eb051428f895709f233dc4b0895f0ad625ac466884d12b2223c4b487951b4605c44aa8c5b144216ac3dc8a3b098e2dcc40e882f0c3e2fb436b41718ba6121a050c1450a3e147427c817502e235cc05089db13b236bc25682291b0e07245d7839d18ba066c49740a1814208a40a284f90442147c459882d0eea207434782070a3a14845708245053e236442a89a51cae29bc14e8309186e086c26385ef04f90a7e27c851f116620bc51d85730d1a081c28e8c5b053e0bcc3778ae109f222cc416882f14761dc416842f38b9a173c49142d18eea2074347868d09f229bc14e8673095a09fc33181c9175e161c078839d033a06540308079016a02ac06584570b2636fa14fc97913c2173467740a1828a13e4110824501420a660f18926848b078c49242298e0e171c5574221828a147c0f4c93903c7173c531417183c605c467b89d882e3262c4e381450a3e276c35c899d0832148428e8d8111d2219445484f91b5e12b426384c90c26182430f873313aa274c76581c900f2025c668817083c733dc0a2851d0a42078c4d2899b1cae34743048707133e192461f892683c7051428f820703c613e4245841903d21a3c2b589cf13a22394430829d1b5e0b1445984c7099220bc4168775186e1ccc3a987651595081e35986b913dd07a60f18419028a147c27c81e90ec6097473541e983c6051428f84f901421c1c48e8c8b1841078e67b81450a4214741f48e7116161c1c3248c3f124905d60a2851f0a3a148427c88491192252449f88cb12a6086c35c82c502ea1a3c2b585730aee33dc40f8951129a306414e8daf0db2186c26384c9105a1ccc3ba876503c505d60a2851f12a6250427c893f0143106412e40718f5e01c2039c0a112ce05d44a789a313da01cc69a89d71322106435c82c510fa22cc41686b9132210644eb8255126a246402181bf149e27320dfc19b1a66073a0bac0a1129e275c4d181750ad615cc4e689df037e2ce457780590b1506fe4eb856b139a27044b3899113d612fc1688a6f09f220840df8b7f1a2e0c040d4c589126905d6050894f132205d44f58bf5035227044f281e90b4e050c02c89350ba225f420a8df5040e) (ReplayFast.packedGroup 6 0x30843ec839f082333ec61f439f838e00740d287070b8e308402385210a3a1f641248ac50822041c3838c3f04660a520d2c1c70b8e0074383839f034a020420282e10b420aa41b98bb30bbb083410a828c893f0aa41b9824b17650aa62b28b470949069600e81c7073e127c2d085dd0fb20aa426781a506e50aa63838a31055209840ca819d0bc118ae51881f103ce178627880788553354c154840b1a5517762d085c71c421c1c3ec86ab0bba041c2c38585036a067c7a1828d0946155c3f445a18b8e1c8a24fc01d0b8e1c1c61080470fb20924562841109a6041c25244118492171c0308c3f033235140e6439f8b8e04342ee41c7803a071c050432d94761682104c22d044e17e20e3c01d038e148428e84f90a6a122c10484ad093a1344196872f161618ac7828165052e1192196c01d041213441b981c709363db42f0420984120cb4104801d038e148428e85350916188c3978b0b03ea18ac6b4839f1aa635421cfc05f1c4d0cb632f832d003908260e384f9003a0cb424f820908221e6c1cf882f03c628ec49989270c0616864c689d318b625e224fc01d038e14841c98b331e8612843394411952e2f6a196c70315ee1b2a0fecc59122d071e00e86230cd2071c32f81fd099e0dcc0f78f6300aa127c2fe41fd9462336c650832d00220dd410b85a0838f19a400e862303fa071c00b810f091228c425582e1099e02041d441c7803a188c33481fd0bc2128c7a181c708220e7c4a94411832a10442c341c7803a188c33481fd0bc203740e386a88bc3082400e84cf06e606946e6439f9d6e1af42f041c7894a128c7a68107073e16142e781c708221a9c0248167172203aa104c9a513b227bc4f3897f041227820fec689072600742448c8119121b643fe81fd020e06d462e46d9874a0fae6bb8f6d06e50cb679683a51aee133c19685f710320fac1ab46bd96ba20ba354c807100a006c3e588151016082619d85ad041119ce33986899b260b82339c1fd1912329c5134669803a188c03f810d094a12ac267837300aa3d0c0a481c70b0a333a32ec10d150918ae4ec89cf1b3e2ee44ec42cb8596043424481fd00ed0b2e03e807f0595188e38186608bdf06f4127414b9a8a052a2e0c5d5123d119623282928b271a1433d822d049916265848b1310f50ede48a860912210a66691894a84d30e041bf83c7082508862e781be807700ec1274209858e07967a78ae4819304d4064417d8b0a1b3418c8e2c803b1a6400e41658d821ab4597879a829708b40e8406f94460a32035c6ad097e141436b8a2915d9007634a801d00d6267c03789a51c6e007403789a51ee6269c035899f0d6a267411082c71a4620b440e86c3052e249c068c19b04c101be00e806b133e01cc110816504d23892035c01d134e0884039814b1ee6269414c899d1336260c2f389991132236442a82770c2615ac356861d0c3e01bc417882d16fe207468686c306120a5c39b873304c609843b280ad030e01ac21a875b060e31da035c7510ee20b1c348841d0e3606ac13a817d03ca01ac068406f858e1ab436a8a7d05aa2a9c3208c3913fa01bc41387190ede1ca40af82a504110a6600e82990441052e0b282690b8209a40b285ee803b08841db801d029605947388695076e08840a58165003a30ec110814b02ca00741db85890b232c9c4dc45898b123adc20c873f0b2221cc25f85928b233adc20c887513de3b2447c88b913c22ab45ea860d0c1620bc416883314762d042278d3f1b39162675b84190e7e26e44e889cf1bfe12fc2c887b682970edc00e80730442052c2c4865e8b6f096438d4589855633fa0a5c01d076e197c0a5807304420aac54d8a1b05e70644130414b803a0edc0a5865e8343083c130414b80e60884155801d076e052c49282611446356415f8a9b095a24ac41c80ad0342141449c41a195da1eb452a89390a9a1b6a0a5c07305561624130401d80e608842db80e10d2a0072070c1f707be17e43238011021a0a4c7338d5281a71b4c35682f2803b08842db8165076e01cc0a5801d03420f7c315807f021e034c31180b5015a3554130805f073a0a5c7488d6d0c4e12b432e8924803b052c03982210b6e0f7c0b283b70cce00741d28da1188201fc25680e109f22e9c6a983cb10320cbc41c80ad124a0a1620c87e0829701cc11085b707be059470a814b021e18ac03f80d3050a188c1308d55015a04d414b839d1d222dec31384ad0cba261c4ca89930d5a2cbc556465d95da1eb45bf8a5510420bcc48e86ad0d8518ae195800e850b043c03f80d30c46097c6ba8ba70509188e08780ab110e2eb2069c0b101a602aa0a5c073044216dc1ef8165076e199c00e83a51b42052c03f8c410d12106454b80e1095a261c4c98ba7155a0a5c597414b874a08842db816500e6368403f8c4101c212b427c8ba7052e354c74783cb0c4e206419783570296113c3dc8a3b103a20bc17986c3193e1edc48e401d901601e403d8077003916de34a85b68bff176412741a19446068410b8d748bb70aac6a58be9174a01e42ed45b7876e01cc2db85a100e608841db85b7031a064431145ef83ee0aac6ac8e3904c23d8c31145b780e608842e085ef04c2354c1ce85b71e5a043c2558d11175d17be03985ef0342288c10b8f63051917be03981970b6e3cb471382851a2214cc5d78ba7073a)) (q (ReplayFast.packedGroup 6 0x27ac4ef82291c26253c3048de9139908a634a869b003e3ad402082e309460cb42c28edc803f1a6c34a8ad50dee1a744be89d713ca16b44ef862913820fec2b988f5116a268c19d8ccb0c0e18143d287ed16222d044008229047e007c2a18c310a0e1cb21c9c24b032e074a0d7cde914c606ba196cc751e9a064c2f242e385c619ac28f852f0a5a1a6c34a80411d263b742c28323081e1944370867a83e300440f8883b05190b8e34a82e31d69064e0c9858685c71b8456a42cb8b5e2732154c4a3010201f438a867485331be456a42918d2a19ac76e422b9ae21102101c24b0cfd07fe123840f0cfd073663082a7041e0a4a0e3c12f014905a665782688267003c0098026825f05a409781330885052e0a5803a825b02cc22241118956128c0968110836b28dc0b441af849a19fa0d2c7f50be505663568b2f0da5053627b829481b31a5c03740c9962a0182037c69500dd02862ec8d5a810f1c1c2ea8c2080df1a6401bc01d006e028202ac1fd123500de00e803708f6015438385d30d55015600e8055010e01bc7d1870309a20aac365406f80aa032403780370b9a0362037c06f003903260438055003a032414882ab1aa624dc43184cf073a35b473381c91e59032602a80370b9a032406cc5870b0a06540ce831f0a9503261c98c88810f015400e803708f6176435581e30e06021c32f806f9b2601ba043c055003a00dc23d81e30bb21aac381865f003a3224267839d19b62eba02ac01d0c4625446e680551b26007402a806f85c23d8c1b9865c80ab0154037801d006e021c3e4406f80de01f40408055006e0074064884708f617640218c211aba157405240c98c460072037c01d006e01bc04380550cbe007401b806f010e015406c872f0a3a0e8c244843d0746007428e83ea80df015401b801d0c4603240dd865f01b21cbc28e8489029a2d340fb806f0309053628e86d91e59032600e85d900863084171824f173a07fc0de408788f61c0c26886cb055e38b4203856880ab015400e8623006e1734043405580aa00dc2e6814d00fa036c0ac810f01560324232415980fa02045a58079035e063c375414d806e007402a86230b9a05343ec851d09122ad420b831500f505363118521021a056206cc5210595015600e803700aa17343118087810e23fc2c340878b0e01be0cf867680ab173400e847b00863084381805500fa02942aa848901ba3bc202ac24f037a063c5c48d3703a500de00e80a1038e00747108707034a053402a81b5006e19241198239045a1cfc75b828d1aa6102c26780d909f201bc2d3829880df1c1c3424037803a071c38381a5029a06d402a821b1c4201bc15f822b046219f42d383df1d6e07342058d531bb2080c22d8187126e24e439f892d124600dc51a87db0fc628bc52a87b30e4e293441186d7124e29f420c8517061231fc538808701221cd20e6c1c7003a388402a81b5034a053438387e900df00741488d53081601bc27c81cd0b4e335c39f8eb705330a64439892d124e2a9c304832d105d0a664d2899313b227bc4bf8f3116e1073600e82911aa6102c0e6429185320a320e6c01d0e0e19ea0dac14d123d01be38380d91b960dca02ac14d034a071c00e8e210e0e0fa41cf8055039a19b40da82e101b2133c6a9806f1aa906d6063866d00fe06d41ab8665029203841488819199a354c03b8be906e5073600e81c7034a053402a83e9073e169c0e6840b080a0aa4170800f0026004472b8d091b02399464482c71e72201a154cd53021a0a4c14cca2304c10736383829905520b840e642a98e0e01fc0e68149199a159c26784d306e611fc5758d5503223a8a0e6c1cd0d010a6607082911aa632243408e1f05c209345f4807680ab00740e3814d07d20e7c3838055053219b417081490d4e159a14cc14d034a071c00e8e2107d20e7c49b895300aa0b8415f85a70cba0dcc6eb8eeb129220bc14c4055803a071c71081a5029a0fa402a81b5126e20f43238f1280ab071c0a68055039a0074154840511950aa600e87070d010366154847f0abd01560a681c7003a38841f48489073e043406c801d021a11fc0b18561099e01521f4c51d0a4220f21cfc14d038e007471087070d560e7c170807f021a129425583730aae19ec34286650bea0854149439f839a19f40da8bb3107908de35688d2839b177412641b580fe0b2c332414d838e007471087070baa3084023814d09f2147429081b504921aac0e8854f046e1a0a0dacd8f1cae34241f48d811cca0b1c3568d9a829b00740e387070baa30840238e21036a01f412481cd03a2074c0a681af032e122403c837309e107360e381b500fa00743838411038e06d400e87070baa30840238e21049217540e68c3e84a7015425241cd80fa02041198d45052a0a3422c81cc836b00740e387070baa30840da87d9080a127a0dac1c7003a01fc0da86650baa1c1c32e8c9106e506d600e81c7021a1c1c2ea84a51836092c34281618aae1aaa0acc48901b303640ac81611955069600e81c70e0e171c0d2851d0a420e7c2d087d9036a1784334810707b6094c030840b156e2b12334c28f052a354c1138ac4836b14842e387070d56153c0da8cfb04561a0a2d0c01d0b42071a2f0ccfb105106d671085e1020e161c0da88fe8bc332ac2698c1d09510e7e0e3801d034a148428e87070b8e) (ReplayFast.packedGroup 6 0x94e34e82fd1d2606bc129896704aa06dc78c801f1322268c20c89df0d36275c2b9875b10421ddc4f580410a3e0b040dc432d8082147c19643718c1e184439b436f848a084c340432d86e6128c1b784a484a7010428f82d9021a094c26784a4859f1d9c3d082ce85a30b4477942fd8082147c0d7869b0d3a007c17e832d111226444ef89a313ae259c20c857304aa1d1c3ad881b0eee180c4f286510de60afc0dc432d85fa010428f81af05ae1bcc3288c9285fb27ac168ccf5008106de6418040835f010437f86f91d69010634a80408307180c49b41338ed6114a020c69d008204ca0bfc631098504460c181b6808301040d78111003e05fc1cf86590746281c25581f9020e3a420bfc661172e1b8c5d2407382fe06f2020c01f0d36264403989c113460dc43dc89d705a2277c3f387d113d612fc47a88b510e23b742bd82fd10422dfc57e83010c0601044f242fd8ae61abc25f86c30612180c19682a30c1e0bf40d686390e3216743f7833b0b610dc64f589df003e264425f87af15fa180c1808edd13ca1a6c020c0410b090dbe0838394865b343c2cb82a3157508d610781fa80e71a6c00f8073035e0444196894f123224d41558263016209840cb818d143608d2196c32d1d250b461a082d0865b043416c825309b61292190c0350062345444c42d18a063132165c0ad1a150aa64f282cb12f90a464be830b139906be34a81af0f7506e614e8c0c835f044400f844b035e1a6c039829f1d6a010476e8587037216140fc894f079606542a54287808606fa0dcc0810372128a11fc58703320182115c50719b906be225869b003e01cc088894f055606ba0f8c605090d06be0d781f11435044634a87e502220a7c2948133803e1a6c03941118d2a14a400f869b00e608fc34d822b008204cc4ef89eb129e3b44297852d162a37a4088854a847f08ac4a78bf50d3614a410d84f9047e21c445a89df1382268c4eb897d13d612fc62d86af0f7228ec40e87d30d86165c1518120847f007c4c8413385ae04cc3bf422b8456007c34d806e84571a6c294801f00e627944ef86e10cc23bca100cadb085904ce50d849d143d027e4dd898712e6316c4cc401f813e384c10082910c8a13646048b7d065a19ac11f801f050e01dc15d85f91a622c9200fc23f003e080414886450d2a0c8404f8e13045630245be832d081219ac16882a906f204cc01e843f08760dfa143c2910d2a007c1008321065a027c3228e131d2608ae20183a30455027e148809f04021914143832d1412007c1b7875f0fb10dbe1488a09065a027c1008645050e232a196c01f04020a44204832d09b20dc2196c01f06de080404f84a5052235dc322829f00fa3c742048443065a04141e3436f85220a7c03e8675013f0a4410083bb06de384c24d809e87771a543f2436f877614bc148801f04020c4c1b788fb078d0eee34a820105220eec709849b013e1f921ddc695077624621e3cecb00f10eee5a7801e86f3354c131436f8d2a246219ac24b04310cb6030824711450c862de80408523080400f8b530522080634a801f04020c8411f831d03fe3a7a156ca590dd9080600f8695040208fa154ca0305a2003a14cc35906f108064f9891883ff135c66141f185ae0cd20d7c62b1a01030e06186cc8223354c0f8410b87760ed429e401f8222007c0858645035e1a542668a5f06de28246bb82870e223a4a088c01f0216191434d81af078e050c088832b158617e42c3867f044e34c2088c695003e06bc0858645078e1a6c0a18111065a253a088c695003e06bc0858645078e1a6c0a182011c2613540ff8111129d07fe0ff8e9284031a5400f81af021628246bb869d04023a4a085c2ad099a1a6c0d783c70286007c34a82a902161a5415682991d3d0ab634a83c70d3606bc0a1801f05520ab40858e130b0e06744a7410b9aee128c252839d0202042c030819310190ab634a89e5139a0fa434a81af003e35dc34e8ef711ed0aa600f8a03003e0aa434a869b1d261a741ab882b055a1a6c0d783c70286007c34a8e930cb62ea438884a487d3135c74d42a98d361a544e689e5078e06bc0a1801f05523a6a1e3c1af003e1a546c2829f14060b8c1cfc2d11d250d7e4aa895f08722562196c07f050e384c26a8c09081e19fc10682150426283c59280768223302404083a3022201ec2fd80b9064b34c47ad42879aee0a1a100cef704010a1e251828709490b8e26b8a0a855b3dec70942a989ae37b46bb8ef70646377c2c342298aea108a0d7c695003e14b428f81af0c8a1a6c02087e5055214a44a78325039208a4370859e845331d419385fb078e08a2154ce1309aa126c207822b8bf6083433f42019d96080403c4229844e19fa100c22b088d06be34a85290a3e1a6c27c801f10e223d44be87e51382275c4d189e50cb60cec2d683fb035e0d7c180894f064a384c24d88aa835f16b419d8793147a1ecc63c8acd18d2115431788f2803f0b8c00f84cd0946297c14c869513be27ac30189e50dfe06bc10084050e2a0ab432884370ac611cc48c420194be043426684a30dfe06bc20584050752080416b8482835f1bfc52f84cd1db215942398b46803f1a7434d8695003e3ad40208229047e06bc7098de91db906be171869509460c941548c750e2a21dc1ee81ae847f1a544a742298d2a1a6c00f8eb50082))) (q (q (ReplayFast.packedGroup 6 0x153e3168d3c8a8f0dec4d3453181b213b401689450aaa153c06c84ed005a151c34c8b950d2e1a544a9894306f620bc51d85311291155e58b89a08aab0364276802d12050b5e16c82d70021153e06c84ed005a24fa2a5c96d172a24222a3c0d909da00b434c88bf128914c649e8c5b128114be26c806e8a5b11c428f8443184e02de05b80768a5335dc5188076865b28ec5bf8365013e0cb47b443df83ee0a4a0bac32b07be375c2fb85f900223a440ba8a31172e04dc5d6414b849e01f40a54327864e27e403b451f89be394a179c5870b0a0674191806080f70304271844280f31084179407780ee01ec03c80108a0f1934325801089ef143c4da44e184aa256200dc47d0086006a239c0bf08e61382209cd19148a347a179c50f14ce3462138ce130ebd00661a4801884471b4c11186d6834317444fa41879f1602fc55584de822b1b1c2c283cb14d1031646088c511ea2e54468400f801e163c71a805f1972104c79480450d921a8c6ae400f84c638d405c80c505e6003a062ccb906260d1c22084eb1e52011436486a306fd025e03f81150dbd00b601684f7057e299404b858f0a061c0437a8703025e1a640c3890a805b025c2c780c5002e299438086f50e0604bc15580d104e2011434c81a108ca0a3c36686a30d4a0b842c2807f02d200b20d0c2ab0342031204bc699025e025c4854271818a0aac138409794ca1c0c37a8503018a1c0409782ab09ee0afc04b891c8a07031400b801514ca1bd406c8487146235b459f85db17fd13de06282ab14f606860538262812f22bc04b827704e2243c1b281a1121909c605c826283431adc68c882f105a20cc51d87bf1682113c4848d3f095e2be42cb849309220f4c07d82f10eae245c3c78afb068903160628a9a830f244c457891d1222243448b88d70ad61adc60f862d04e2061a062c12f0556121c69780c5034213aa062cde7018a098a243c4d701b104be15586c90556098c05d8cb901b202c409782610302083c37a848700fa07ec007806100fe1c041cd8b5b0bed121e089846505c20a3a007c07b00f201dc007412f855604ba0dbc04311b504be7188d58822f1be453681b70d9100ee35d8808804f1be46a4401b881a175c1c040138b7e34a2008ce93001f004400780130036045c465802703722042013c6c1107a04bc0098011001e009c01d85cf1e59061e68f850f17bd00f621086b70a1e2d4200dc01b1a1214d409780110026003c01e8027030e09a400d85031a11061e00d8d090bb220f200dc6991cae00440078013025e006c34b8d810b5a061c73285050c5a35845518687090d061e008800f002604bc00d86971b020fec34c85351cae007c46f84fb1a4e28ec3e9853d095a213c56b8810825f1a640088013001e00f401381871a1211ec2e9836709ee11d434a837f05c20c74283877d025e14a428f8f4a8a53004c008800f004e2da421f8d3b0fb1147e25284431e3a322446545078026004400784f7030e34242e98027007a11d423d81170d2a39941c083f11cae0dec4198b41166a34b440884ad15b113de72b81871a1213dc281c4810fb113de0088013001e204c01e8027030e342423d81170ba60e0434b83f100de1a5446f8e65095e2cec1bd43f98ba61a5c03941878fb2061c0098011001e009c23c869907f21c1c0e343f9830e11e469c883c830f061c2ea883c839f106c586837a830f061c34a8e64830f004c008800f09ee1f1c409883d01b2237c34b8d810ad616ac0138699039e395c0c383f90a8d13de2e388cb14c620f223dc47b0ba632c2270c4e10885035635b850f0c5a200a039c47900862e540e3807f00fa357433c8dd300e6074a00cc46b0086035c06a8019007913ce4ca84bf13dd13c630989b489870f2c1338f51087e13ba24fc0ad017e10c44ca449b903a1ebc358841b1a0e10b41058123077a1c7c029874f0f121fec24d80af001202742be449b8f5e106c21683bd0d621efc1858621015e027404d87c10bda2e7a1ebc6b10012026c5cf8c9507ae0e42244c6ad0c5a16b42418505090f1a345a844839ade2a8a22dc3cb09e51166238874888933b4c00f8408887b13fc6d7443b95fe1ee221bc89b13dd108e4cc89a50966265a20bc5051516291462644078a1e31321b2c40706ca260a208c2c7195910264d589b50c1226ba203c365163d1006040824c87d725944af881712c104b623c812c87d3349c4db43c79a9e26421ddc989135612bc4dc436d86da26d44e184af13250e7e1978d8a872b32e405f86c519660c74224437982aa0d9a1b7c993134a26d42578a8c86cf14c400f8532865b0d94196843086cb106c20c8996803300640c68d331566004406e834d1b190cb61b684af13690bf62e689f481df030423c8e1101dd0a7e29a89a7115e2d62115c41b136d06e63818aa4836f139465941af8b1606740ca8df3078a01820a1ca970456269a01fc03f06cd01064ca836513a1007e34a81af1406010428f82fd0d361a7400f81b7053e253c4b3825513d61acc0a18991134610644eb82c1126a298c4e6856b0d261d6c3bd882103710bf6020851f0dfe1be44f289eb053e1a6c0a18935129e298c42f429f835e0a7c1cf42d190a619f2129c401170906be020851f04a606bc16889e50c9e1bcc77a81af05a22794129864f00821014196836f036e3b72168c2d113bd) (ReplayFast.packedGroup 6 0xe422fdc9570972106c3338821103620945bf8a3b0f022d04682842d06020c2c18689550bda124c248809b023617ec4ae83df0a7a03ec1e883fd0f521d622fdc69915ea2d944ac45ed8d32256434a850f12d517863d7849b1a09170600f8f208b7700744b2455d86ba10b21d7c08d075d0086010855c82cb1b3c0b240d38d9e034a2cbc6131b8515a628288e687f3021c1fc417f803e2cca089c5a902fd00de00f80368173194c2fb4077817201da081c10300ed04260848076816702cc03b40b1816201da087c10f00ed029e0538076802f005c0894015802a044a25ecdf913de2cb429686d487bf12bc25e41318b9e27d2093c131024e0f7a296c2c713dd138e271852c89e706540c243959d1a262a1b9c0ef122d0c9e27989c4840f0dcc2cb4105820a01da097c20710ce25a2077c69513d21a5c077806f1362263c097897b13aa383c1ca81478a1e358c68c412d817a136422140ef929a11e405f8445025e037407780bf08f2238c65c89f7032e01dc18b857d00c103be23c8015002e04b474c8d5f03360f2c19340dd817e012407780dd0d32177c1918cb9191a099206ec56908f22cc40a3812d19fa03720dfcc57105d04be49985d900861a5c09781bf129904be2e089b11266010c097869713aa272c2b585bb129a1a644d0869513d2383c60f850f04aa05946d18863052e0dd471c81bd837a17fa2e0c933172a04bc3608697003e01bc2f0870c8b7724cc5ca812f0d821a5c2dd870d0b8226c403785e193f625322e0c12f095a120425c898f1abe25322ddc01f0dfa26c425989be8b2b01f40a7455d8926124408d82ed141904be09783958d322682097c9e7129a112c240869713aa0324097855d1396259437a87030ad627a476286b9116620b41ca86a08abb2e5449943af8d621eb45bf8781104212442498d07075e03ec1518c228a6702fc664425f803e00ac12f8ed2826b04d42ea80d90a0711c4231c7070d55097e34b8dd50c6e036448a825188f202fc6af826304a2099210bc5070b4904d632f802b81b200ac52886a515a9030e09a821704be0ad2015c02b15aa2eac3528c648057140c4a5802b0a061572015c5950e06140c26b85bb08c611e42998ce70186135c00a802a8a6716ec23c84d70a663a9a2ddc50309ae11042998dce8a9311e448e414d8a92007c75b8f21005a0532299c3231c5d05364a586b512a500ae00f810f146232f401585331bb605322cacad501b115262ca88810a9227822cac59502da00b44a5459582da00b435d89428abb00744a6454b8f7e2d522a4c6bb136909a632c865b002108ae134899483870e2c714401d838600743808e3a803b08ac00e85d5124908ae34a801d0ba608ac2ea892284571524115801d0baa24a22a4c1c30e0a00742ea8939038600b411588b708561c0400e85bb0a960c2c2a486c7095a06d42ae454b803a17542f0892c8a9300742ea822b0a921a644934549884224a2298c9a7084226da1e4c2110bf108b62108942845700742dd8701039f2b5403741c38b8200720dac4af039d02ae055807682db38f44b186bf135d05861158994812f1a5c4a4401d8d321a5c34a87010d8e1b2409c84ad0bc2007402f8a2b0b2a139426d84e907920d9433d822d02c200b42c986ab0386025c0da816d00fe038c3328b0f04c9070e4b5822113a226544ed8bbd04aa152204bc695005a104431387010d8e13a434c84db06ca13944578697095a178445b86dd105e20b45bf8a3b0f7e025c432898b133a271c4b089ad189a1144066887f09220bd412e4097805a1c0436384db116e139445784110c4e1b7441784e906ca178404b84e11892266a04bca3b16fe00b436384e909b60d9427288af14561b2409c84ad08a22b3422780cb065e2b7c04b80ad15da152a04bc22d04ca2c3c0c681c30cca01dc072809682c31c0409c85930a620ad200ec7010d8e1b2409c8061042a1a140b0801c8bcb325c4d5401d8e02362400e84ef08ea1aaa00ec6970e022b5400e45e18b8e1c0408a45dd89ce2a6a0d4c5a70351176e0ad82e68b631c0c610413f89f62d6205dc0bb027d16be6a684928b430c6403040c98b9a37a406482b31c85130e26186cc835f1fec312402994ca1b1c3648029027206ba05ac0b500ed149629185248193173406445258a4a0042099c1330eb9167e32386490021165e6f08c408b0328642fc457d817a04e4221456988f202fc075435980de0a7e14f8269895e26da110c95304422e5448e42218d321c0c3808221132a1a5c23a89db001e1b145408cb284431c0c34c842b044222bc34b801c84431c0c4e2842b005a25ac34b806f136e12bc48e842b00de2ef434c89db134e10642ec8043090208844e882550ad61ce40428301195105ae24080430bb23bc45c3801702d601fc1ac82688ac715ac183830d004a2c4420d86b7151e18b440b875b176e1b4c0bb882d0f7e325424880a307aa1c6c3d085628ac31e842b045638c020e422b0c6010c2a0e420a8c1770b5215ac25b84bb0c2e33042c0817702a115764c3895d1376095437345578c2626aa278c4f1136115564bd8c5312fd14c634c80d909da00b448180d906ca13b429886f5115e1c0401684ad129a25144a1894112a60dec417883314762d042288b170a7e032c6cb893c8a8f265c2a3855512dd053e149828d029e0b822aaca870aad)) (q (ReplayFast.packedGroup 6 0x1784122436798820d9c25143df8a020f7a2f2c199033a247a2f0c18f0332018408286ec8a6f2a6437444f1926624dc0c18c5e875f179428784f0830724041d785cd0306247c34b806f0b0e161418f83150a6e0f9c587849f9a620204368446795fa0c0429e846718990ebe48f80c91201050e4ca89a710f21ee43e88143180e2be469f853f019603341d7815b093e03a22e9c0bf1972111418e8d5284e301bc13880bf155232e22ddc443088202f4652435986b226521f4c9db00de0fa21acc35913b5154600e89ef0cce26544d388fd10f2276c03789b71a4e02743dc4525938a2a844f444c393d2254c0dc8e6887cf17e42fe83e7074d120e44b8662889312e42878158830703bc224860312a2112407781e30305112607789e11296078c72f429f853e26542248a4b1e8911264f189e91cda278c4f4844900561a5c4ed85731272088434c8981134e14c44578d66853f278c292848315ce130c34b89db138a27a44c08699053d1536016808e8a4b33144f781b912a5130e110893886a302041a8443b88763132241c02b1e89112634b837309061a5422444838d2e1532224cb0713b5102632185f887cb102423284a509520f940084409821a28ca1dbc54f16262a3a1afc3b709d60ac41af43b788120edc53c4409888e0ede1918cc286bf13ac0ce826709d6067421f858a84bf2a6c27584d7033a130c2c5414d92e21afc5e140218d823b7401083b7029a3944431869907f23eb2010c6c104be3b4c241835f1dba0edc010860911da0534728848110c6174c4348b7500de102416386990d5639d43838d190b2e2daa12fc6c10d2a3b720a6c6c11dba053434c8e74829b0d6c241835f0d821124204801f1da60b1c0a6882f1622097c1db843900410536360801f1da60d7c037814d01261b5c5b584f9153e13346a344499f5a11245b58863010e0eda224c6c109060cec0a684491a4a28ec4178aa70d2a3b4a224c50509f61122241cf3306bf1b0434b8edc83e7141c47785a4824319f45d986648043239443088630cce1b040108fad010e34e45b581210df62dd40378eab1da610241af837a813b12e42f04021938e1cfc4e4860f0c221abc47288a50d8211fc236847909022dac7558e7516ea01bc728855108320cec20484830a4a0a143dc87bd013a1ebc3df87eb1a2e124401085e902ee1672090c8630242021c49641218d3239d443186970d2a37fc3608ed3138e272430886af10c222945b58ead0f6e20bc4198b1116823eb41fc82c71ca20cec2b48a05019e06b40f9812102b107ce1db84ad1d5611e46af81f28aa314145e3801f1da514961b28be10eba0c2c3b58483978e3272231c5250de50ee629e853f07722b4a1fbc32f1a490fae2c382f3033a0654271412f852e0b9a047c697011d024627f8b450aa1023e482808f0cce0242047c08f00de256c4ab884d119a259400e85ed12d204bc25c869512d62a9c1afc5e1105902460488920827f12bc09f408f9242023c4b082fd12aa0fac34c895906be007437d8707025e25ac208895d15222414210862112b50fae04785cf0d5611e4482408f8d2a023a1afc091120905a627d8b031a4d023e047816906be257423887071a7224821afc699011e05a41af89551242174c29a807312090d7e34c895912d61414047801d025e25844af856b109a23342d5833b16e62b1c4b58961011e00744b4895f0b561a644ac856b09061904097850516e62134466888f0fa620bc58083f705aa3142047c9051b46023a0b4c9050d3225644b0895f12ae01bc4ad869512d605a44aa84810a1e22dc553835f011f25a4047892086bf25ac4af884d119a368c2cb85d308c625720b4c50f0ad616ac5108b71097218b42dd89688123024434a808e8123024434a896a812325a4311895d0c42256c36784ff0aa217fc417882d08f22dfc40e87bf0122255a047c96b0c462574310895b12c200742a8882f147605a434c89591a4e255417e80c9011d05a64b0896b0c42256c311895d003a15444178b1112ca18b44af83eb151e0cbc0d386990c4625841af8043090217641bf81690102093a311c961027a021c4b2869512d618b431189690e0616c44228699172a173c4178b1106bd188e360808712d2368c0f1893a8c4317ec49d40c388f204b43e684d714a231947d880c3056a031c10a858703a6010c63a45ff92d21c346338da28bf709440374551916e13fc2a8408f92ae14d434c869512b205ac047896a8b8310342eb8882827b04f4097416d8b8205b2097c969025e007c42b413d827a25ac37c8def127504f645b84d119da259a091c6450d8e139c1e486c88123213420d84af08621ac43618123085a0ef4466820b0e661e743a9849105da17fc301896512ce10ac20d84af08622134466801d12d21a5c2fd8955012204f434c8c84827b1ac4257841b0f7228ec40e87bf0fa62c0436184930a7e082c04d813d1ce517ee29a841b003a25a41ad895d09661ac4333884d119a1a5c4b085fb0f5a1ebc5bf87810fa2208458084910a7a1b0c1d983d1041631f22fdc01d0ba617ec31043fd861e1e1c1fe462192be25a420d895d096635e22fdc01d12d2106c4ae84b3085a3414215835b0d62199c42688cd152a0c1c2fd86090612187c39987530f3a17fc3df87d1105a2f2434a8a9d12d517fe20d86b1092612441eb80fb00da) (ReplayFast.packedGroup 6 0x128403080b7015500ce34c869707ce17e4018859f02c2064c103402f8b3e01240174031899a00da017c1630e0e11fc61080ed0cda05542b3400584aa259a001c9ed12ce275c4e6856b04b9000645a80010d2e22a2000c8b500021a6444c4001800222f434a88b4800322d401a803300de227421080310a1e115c3de87eb140a28ec41787b90f7e207435b8069000a000c0008837005e228403a88b1003a22e4259849109260164361861f0c3a0474006405980de22742108031006a143c22b8a3b105e1ef43f5802f114201d4458801d117200cc50287b90f7e207441b80d4805f00d4037889d084200c42878457147620bc22581b7006a00cc037889d084200c428784570f7a1fac50288ad005e0164313862d11621c1c06288a50b560f8c44840c58e0e0d5433d84050da217da017c06f113a108402c8033005e00c441b8035116a031445c80ff08ae1ee43de881d0f7e2ac43f58a930b32166c45285730c4e16141808695117a18b445880d511421c1c33d83f1081a0d8444840d580961ac425986c30922124c10583b3023a350a062c8b5018a0074458806f113a10842258031006a1c0c37a88bd115e06fc2a740c580de22742108059006600c401a8115114a15ac65b406f916a007c45e80590b1e00cc017803500de03142388a9f099a0c0406a88b10c5a04242cd87ed149a052c45c8613114a30ac1b1414b8e06073a084c5a90b5a2294615889081ab140c03740c5803e22f44508505018a1ef451d87eb105e01d4458801d012622e203ac033006a18b403a859c818b007c45e88a10a0a00c401a845480b3163c0198031006a169c45a80d5114a2a4c3f6876b018a2254084889d003e016445e8a9f1142141422a4109916a00d401985a701aa229454987ed0ed600c4210845701ff143c34a804081ab22d42d38033006a171c2e688b101aa22845e58793147a1ecc2cc868d18fd035645a85c71162173c2d38033006200d434a89390c5a166c3f6876b018a225470b889d0842143c22b40c588960c82059c2570b6d024608280aa811b0b64147828d011628942fb408b83ee07bc08480ff07360182044cdf70d9e22bc36b882f14763134485406789ee2692032c7a30721018e6e085f6809f168c0a5404d83c6155a025c09111f223d446288c10096238404388f10c2623940f188c880970e4c46c88f506b22304045806f11ba031447e850f11aa024447c84b900c6019402680670096013c5f588c50112023457c81690fa623445bf8a3b0bb212040218d17073e3132045c8f501161a5447e408b816623d423c80910456022c478870704a22322045c09111f2018c032804d00ce012c027835917d623d430980d5011508ae05988f508f223143558d390b4e022c47840b386b223d446e85fb119102461ac88f5118a024411588dd0056135c46085fb0f9a11e40618e2d18ca16ec73380b28457024447a801d11e2018c032804d00ce012c027835917d6031447e808b0b5203562d688e505fa2342062c69511e9022e1c988d900c6019402680670096013c1ac8beb0116023406a409191ea2324016835900de237446a801d11e20e4c46c806300ca0134033804b009e2fac04483e111c212bc09f8091045603121f0c8f506b201bc46e88d5072623640318065009a019c025804f17d61a5438188fd018a0b1c0a343938d3223d21acc69711e90c9e2838e470021040e0818060856f1ad436b429f817e238c0cb8e4e84571bd447e42218c8617e433e82d1044e09320f4c7030d9106de44e8d3d113105867ba8a84828707bc1494131820e0f92020c9390082078c4a9404193a2010449c81310baa130a098c0411272247404385b11e1103662c285870646063c0cc84e300c1010634b80d9028627a402089c51272276c34c89a702c227442e781310b0e16144c0818f03320c0418d83230b5a01845b080b71562110c3ea81e909d610da0b0c69913b603640a1829f13d2010449c857b0ad616a40b08221130206dc1c98a5118ea128c2548fb110de041c50e8ca5021d06de4d3833b13d227141fd88bd11fa26dc29888af0456349c5b7815d0f7a18c431784c682c3050c78340d98d321a5c49c891d138a010406c89b7132a050c14f89e9134e22bc0b083591302010c11089ef18de01c42c287b9063e34941f08b8a82c3050c4f489c51272173c2ec85c313a226046c889da8287247415b804101b205844db801d064e26544f78667138a21e447e89530d3222bc0db809d14de050a0dbc825168220845bf804112720adc06c89b7132a00744f789c5134e3acc57c830107e206dc2a88980856f010400e891d12a6094605f8cb91abe09440c5c4450afa116a096c01d04a204b405982b700c2092c0c540418a920102115c9c5136e22bc6938b370a49010602084811239010648e86210fa628ec5bf893912a626044ca89c508da269c06c83e904563a1473e80408c4326044e2891d08da269c06c89b704562bec1b985518d2e154221bc9c5136e10dc57d45ff8ad6266a1d8c8b510e227fa1a2c2f907dd0bbe1778491189a0ec417a83d5061e2f941a24393803e07a44e8839313d217fc06c439381b21a5c2668393003e24e42ea869900e624721c9c01f1272384c4a980478baa094402383928bff135c73441e9803e254c00f81e913d917b61fa84fd0a790bb617683908bc3)))) (q (q (q (ReplayFast.packedGroup 6 0x376037803081b3015400e870306e605140dc87030d2a010435b80870d3200ac01a83650c5a1b544178d491b521d6c2b58946810f015401a869702e2021c0dc8948810f1a5c48980ef13b2184c4e3894903c6060a02ac69700aa244c02a8035010e242434a8041058e00ac4868147120d021e02a86991215015634c802b006a0d9434a804101b2021c07781bb0c5a01544cb86b7058e1b5441780dd1cde266c381856b0eb6352427040dd8d32015406c81e31281015606c808701de1a5402081bb0c5a00ac01a80dd130a25b416385ad06762b8c02a81e3127d037606c808701de1a5402081bb0c5a1a64015803506ca03744b88d3d105a04a40f1893c825315544ba856b029a153449e40dd81b21a540dd80dd0676021c0778695008218b434c802b006a0d9429a81bf03821b0409486b70a1e291c203412990b204a44d541c19bf202cc5a841bf8d2a010401581e3028e250a0ddc0d9010e03bc34c802b006a0d9434a80410d2e26744d68977058e1adc19b84131a32032c067882f106a2dfc39481bb138e078c4a441bb931626b4432847f06162bf42198395096e12ec05681e9025a03a414b85da81b300d4015869500821a6434b80d8836f0b1c68c819f813a20b20c3c0530061036649782c701b10376163804081b3249c4948923028e249202acc1f028e2e6201ac055006a03640c3890081b301544818087123d015606c8a4b1b62292c06c80dd1d4a015206eca4b01b20154238829f01ba174c705419386ea053a06cc1930b9e03620c9c91f05fa037448041859ece233a059c3af1cdd000600080b28097012c1d8417f8096350a04ec04b013905a6000804b07710586025800103850546000804b02a10556025849a8297012c1b841358002012c0f8413180022f12096c00100960902094c04b07fd045602584ca8213012c000851881ff00040258bcc81e700040258ce881ab012c00080f281a7012c2cb40c780962802062c00117dd030e0008c768183000460a40bd80022fca05bc00100960c1204ac0010e3901ee000871680eb012c00081d880e7000438d406f80021c4a034c001009627f202cc00100961d0a029c04b00021caa024c00100961c82023c04b0e3d01160258052806f012c39b403380961c62018c04b0e6500be0258a1480571a6434b803700562a7c018802f1d1211c422c814b1c2e00cc09a8fae806704a4613851f0326029a017c02b005e1a5c34c803119b600dc23884590d2a00cc03d81c902fe01dc1ce80610322120c6044033806600ac0178697029636c2019c02b0d2e1a6401b8e1701b20fac48f402f8d321a5c01b8471153e00c40178e17184e0c8c5ec80d907d6067c019402f8d321a5c01b802f006b1754281402f8d321a5c01b8a9f006a05c40178c72806b1a6434b8037153e00c466d8caf008a11ec63a8c410b3e17da015c697006a012413889010d321a5c01b803508ea00ac023804903fe1a542ec86ab0e1a01642978e1306563b3c7948197057608441328671141e10fc14c40598d321a5c01b803508ea176402486ab0d2a00ac02381ff0e1a0104138891b0d5a0bf422084430626030403b806103da038471c8c091f02023c20882970c4e069c12a8189105e20b43b88b110eea09d413f80f1094a13e44858911122615ac2ce844d04b9012634c8697006e00d423a8047123e016402480c31205016634b8699006e00d417e891f0bb236c4039890280931a6434b803700de01a2023c4d5150100ae34c8697006e00d417e8021006a00ac34b895104e2246a01ac049006a011c34c8697006e384c03a824500b23a24191831b00c2070408240758d321a5c01b8e130d321a5c01b8245032a01640638e89063604141794059812a161201ac0470d321a5c01b82450092384c0e48d1306ce0e74030803501820654048810506f21bb201ac6990d2e00dc02380491c26344c1b3839d0392091401a891e8093011c2f28244808f1a6434b8037016e035407f864706ae016402383671eda17f47408b0f17ae084410680750092247c2ef82670f2e206403b40758baa072a023c0b701aa03fc2cf862700ea1a5402086990d2e17d4023810d052a0a4c15f8157052e1294256823713b2269476489cf12fe034c02dcb130871011e06a80ff0bea31d41d280b70c8e016402f840f0c92189c03a86990d2e00dc34a8041011e0624416881d00b6110422284ad008e247c0968be31235011e34c8697006e01dc0c88185008e06ea02dc6a50d4e1a141258213042a379202cc0b701aa03fc2cf86270d321a5c01b86950082384c620839d18ea17d402c8061055a016c05e8e9709f2023c4598941127a2524062882e81ff03542fb80d5016e03fc74886990d2e00dc5d08c7510b61a94353867a81ff17dc2fc8ba1041a1a04351867e81ab01d407f80d50b2103fe34c80751c45035603a869500821a6434b8505004227644e7897f1e62278433785ab0b6a3af413981e4818b2c4421c8910816f01d432f80750d2e318c34c8e6f0aaa00dc06280b708f20152062c6950082141434b84ad0f3620cc5a08b1706e502de34c8697006e1a542208c7318ea3ae203ac6990d2e00dc00e802b09ae2b543528a5118ea05fa007c00f08ea0ac465984eb1501003e23a800e80df0abc243813080d30b8c0304059888e110c23a8c74806b17840cc818f06f2) (ReplayFast.packedGroup 6 0x1e0c03a8bbf013e12420b1ce3b129d00ee4c8841b00750586361830904160ef40bf415581c214a20a8c5f91b761a020a6caa7105e20b45bf8a3f0139019e12b806701f5052641687bf105e2dfc25d84310236124a079c0f3006104461178110828b0bec2c2413587ba080a099c1330fce09bc5494131841e13aa094c043017614ca08ec34f08060e02077ccd708c503a66fd86d481cf04dc159826281b305dc0bc82248193058c6de80e681871efc3dc40b3808a1e22044c089072102863ce8030813f0b0c0b0409782be057409a409589d20c746754093938213e427f8af3136502263cf8068810f02fc70140718b263624200840e80d701140d740659aa6119202bc0050e8d0156308860f006100d64e089a31a6a13ec00f89b28057126424a80c5096a00da012c01111de08c4279401d82be05746c18030801f1a5c34c8695008200ac01a800f1bf2019402a801d13b2270c4da852d155a1084548882f106625fc5bf8a3b16821204012836d1326231c1b78aed0196056c05680e8804b003c00e805712a1007601a801d004a015c4a240258d2a1a640158035115e003c6fc8041003a2a9c41687bf103a20bc51d80651352108434b805506da13b404f8bf10d86124c2488481128a0a5c07883851c860a3c232829304c60984170820f030202c43cc806106220dac17f401d80aa019434a80410d321a5c049882f1476009402b806b003a2524693893d07f2247a035c0570056250a02bc05508f2003c01a8250804b1a540208065012620b440e882f16fe00d4007802b1bf21a64457836d1b5e1b0c14b82a3054a00944a1898508be098a012c0350d2a003c0158df9105a20741b686c3052e023c34c83650f7e20bc5bf88af0926124407883b3051e1194170813b00ae03ec3ab87590e9a011c0578025085d015e01a802b001e0db434c8365105e28ec41680650d2a37e4020869704b203343e08c1700ae262a02ac065006a1a54007802b1bf21a644578041123601c41b2836d121a24244878841058e024c0358089105a01540aa4071806a1a5434c800f123601940158df9115e010434b890d1226243c4208421058e024c2598a91105a241c40e87bf05fa124c24881fd12220e142b5861f0c12307c6d786c3122a187412c82a50bee00c42cf8753027603ea032c69912161a64007802b006a25040328c2f197202fc0c58ea480cb1a6400789a50d2a00ac6fc8035084622bc0208aa7105a20744a087bf105e2dfc4cb869706ca260c53786c309261244047829701e20e1414784650526098c1308ebb05c202b4107818102a60524196843503d62e1c1808baf06aa288a02bc4210d2a1a640158035115e010403287b9105a015c22b406588421a54015800f1bf21a6401a88af008220743df86c309260a5c0788ce5051e20bc15f87711476025202ac7bf103a0db430186c30926124430d8619023a0bc41ea804d808a0192016c39b0bed007601a8695001e254434b8949128a01046d88c19129a1edc244882d127a0bf42e68071127d003e0078255011e00b434c8941006a251401589430d161a540208697003a306445786d3105e28ec48180970d222b3449e848110662d045bf891f0bb2013449f84af08cd01360078255011e00b434a8699005600d4457809712821a4434580410d2e007460c894d0da620bc51d8acd127a247c2ec89431206010c24082fd038e251c03e83b7034e093a007c02b0d2a010400786b7116e00b44a1400f803a1a5434c802b006a22bc0208697154e20bc00783650eb601344818041115e2a9c4178a3b06ca250422880cb10662d0407780551ed2027c04384af15f624f2043c9ad159a25c202ac16b123d013600e86950d3200ac01a88af0d2e01540438999132e260c02684af0192151a043c01d0d2a010401a802b06e61a641b288af0d2e2a9c4198b41105a1efc4178a3b010e21944dd89ad1316305c25781b5019a2bec1774087803a00b402a8695008200d4015841106e61a641b288af154e20cc5a0882f14762dfc2bb85750ad6021c0f180c912562a44491408793720eec4c48861135604fc60b8d4115fa033409840558d2e244c480856b03c62442007c6950d3200ac01a88af00821a5c5538055010e244c4178a3b003a1a64043891716221a5401a802b115e0104007862d120e16b463d890a810f3a941508cb8801f007401a8699001d015634c89410d2a1a640158035115e0104553882f00aa1d6c51d8086812b33c422b40878d2a1a640158035115e1a5c61e894905fa2b3449e4067812a1d6202ac22d128101362ff899c806b00d402a804d00ce24fc0b884f103c62c2a033c035009a06e449f404d8056019c4a181b90056015401a89b5128605c44d8804d09e1019e34a8041058e1a5402086b7010e015401a802b0d321a5c06c80a102e213c40f1806701660dcc25c86130a6e059432f8297122238e41ba80430379019e4e7856b10ea010403389a50d6e0d944f384bd11ae2c6c60f882f105a0cfc1a082590fbe1efc06181510ac21242050c0a101b201540b88db0814303640438055006a05c42e6869500821adc34b894d030618b436a882d103a02846d489511a0e373414b858712060dd40c780430bdd028634a8041129a18b435b86d5105a060c2e6869900560d9434b803b1296161418f831507ce2f5c04180a11205)) (q (ReplayFast.packedGroup 6 0xbb2122c41b197e341a099c6910265048e262812284830a7c094423f891613ba00ac48b0029005e2458016846b122c1d5409f8952027a118c4a3013d08be252809e845b3dd404f410f821e027a082c105013d08ae26a809e844f136404f422589ba027a080c101013d088e24e809e820f041c04f410d821a027a10ac4d7013d084e1cc809e8423136c04f42078a56027a101c521013d07fe28e809e83fb146c04f41f989a6027a0fbc4d1013d07d6267809e83e3133404f41eb8746027a0f4c527013d07961d2809e83c70e7404f41d78b52158a099c68b0265073625c83d6838b12cc21e4149883605220dac5cb047d06a61da83fc831f11f4129405f80be073208ec5bd0239062e274846082ff37bc0ab4179894e027a0bac4ab013d003e0078c3282c7003c0b1403b801e00ea01ac00f0069024e007809280af003c02b4005801e0012025c00f0095000e007800282cf003c0d44161801e1c220aac00f0551054e0078290829b003c6fe4139801e1f0a09bc00f1591049e00789c08233003c387410b801e277a077c00f13c90386007870a81a7003c4be40b5801e268a04dc00f1321024600785e28103003c4e6405d801e27c2026c00f138227ac4c884bf003e01040ab805d09f213fc04f804d0c4e167c384810d095612941ce85f503f237644a7404d801e055c00f89c113d62644026805d008213fc04f850b0a1213e425f88710102208440d8b7f0ee6034c4b38709058a0a740ec80b501e212ac2528091073a07e40b780610232026c034821f000a09f204dc755018203f404d8430816b003c4b3800504fd02462558a61094a0e740fc8061016a03bc04840d381c22234294810b01a607e40c7828e81a714a408581f9031e034a070c15501c207e408584ab073a32246a980d282172df408740d394d6119453081530021020600789c1003e010427f809f09f227ac4c884bf14de05d4047405d803e0104553800f132212fc4168833103a2d0436182e50a7d013600789c113d6264425f801f008221c40ab85e70cce268c01a8419024636bc047804d013e0204151805d075a0e740188a4313ae1564029882f105a034c5bf881d02c2345a029c2d50446014a040c4bf15321b0a02ec00f097e21c44a782a319120afc36b8417105e20cc5bf8b411a2e042c29e835d07a6060a026c01f0082199c0a6401f801e179c333801f013e075c02e808102ae1a6c34e812706da038c43889c113d627344eb89a3006a26440268a2102461874180813715f90136007801f06da055c04f866710e227044f589cd13ae268c01a89910c3a048c510897d0bae04dc742830702721f4c3e88a3b0f7e290430f804d039d04e600788710a7a0fc448c809d00861ee41fb837c826f1eb43d787b30fa2290429e861f030504ce2488497028236e2093c1d9003e027c02e80810d361a7406f80e3001e055c4f589a3114e246400789c1025232e44be82971736349a091c2a502be2caa077c039035d038e007893481b7062c07d408195d21bdc363808102fe191409c83c90569020637b86450d9205e4659405d801e19140eb86ff01b60174077869b01be118c04085c11269037e00789d681b71bfc091405d801e017434d89d680bb003c37f869d03ae163c02e82d70246020420689351232022e2eb804308fa3572040c69d001e007c04f8157000a268c4be89cd08420cec2d5856b0f8204ca02ec00f0c8a1bfc34e81d700fe148c20282db0102157c2b280db0116059c2428ddd00ba111c2378c750689022e32286ff0a460b6c06f80e3111a17dc04583a10155036e03f847d01b6059c5a38ddd024e02ac1d0834707dd020600784050a461bfc16d8e210c8a375c26f81b5026e0204340867b02a207147cf41b58c8a007c0da84f483b3003c4a741d783ae1bfc32285f71c0a007c74384050da207646c9801105b20a2a0ecc00f03ae191470285f7003e03bc16e8587093e16120ebc00f1232003c43886450bee0e14702857b003e179c33381d916a60f1c4c881e303ca075c0ab89eb039e1f143c18b7f104a058474241e58c8a17dc0ec85c9003e07920f1c5c9003e078c0f2c3c107ba05141d341e388d619fc113820d049a010c1c08383069a1b420ecc6450bee2e840eb869d001e25f41c2801f013e268c01a84210d36275c56680c3039d075e70286450dee3a1a0e7c00f003e027c4d18421006a055c4f588a70921072e0078edc8393003c6494157801e072404f86b113d5022e04585f881df1bfc077415382ae054c2558e4d0155072600f81c70d5a01020e3c00f13d5070e35b849881f3003c438896713be03e407a80dc838333f41e58cb911c639e46a98e08837f2dfc36684ad15f906be007891882270aac12f4089845212bc2b581af0f821d745f080cf04de1f9c3c1830d022628440448490810b0cec2108084837b03fc01541bb803e027a015c02b096212520bdc2550d7e0b7c13e817b00e603fc0eb80588373060411a41b5878a17da0d7c42114ba11420c7c1390579062e3a98030811f023c4b34041808227b206ec38d070e037204bc339012e15120c1c0330f4d05fe32286f715d238b40bcca2b0bed022e04585f682e3065c2ee4103849219f42a9867e811707d40f7808b00220e5c42e810282d71874019412988ee04a43af41658ba20a1a04fc00f136501d635f875d0eb6) (ReplayFast.packedGroup 6 0x38b2033c0b5006a227a02dc08703b1014e0038081005706bc0ec808701c5005e0d7802b01361a2c00380810216001412b825903b2021c05f8113038e0724308860f16a6034c00b804101c2016c67e805280b70c8c6308583033a01c2029c1270e4a02d401a8aad024620bc01b8a3b18d201ca00bc0d3038e049c39281bb0d3a02d401a8123006e03740398017039d01260ec816501c500ae347868b000e049c0858725005601240208053038e016c25683bf095e130436686c70d3e046406f800f0cce01ac09c8205052e348c41687750fe217cc1c2809f01e20a0404782ab03b1016e02981c700920104015810b0272016c3d68a551a461a7c06f405b83b2068c155800480a701240158007024e12fc020808103b21a7c0078139046e038c14b80d0809300140038127009207640dd8725021612bc040827704ae09640298d05015a380c07140538c221a2c3d68b7f0f022084184805501ba1d4c0994049800e02040e381d9000a0aac06880e280571a4409380b5006a00ac0208049147609ac2284049837612bc348868b02161f143e98493092234fc1ef838d000a028c392827700cd00ae01581d9000e02d4345812711861b3c0e38035016a1a443458127000a2a6c02484ad0fae34b2024ca3b089e0f4c5bf8a9b14ca12b408c842d0aba199c51c81a8808b29541ec8052805700d405a868b024e042c39286030c22183c0918045008e00dc3d5874f097e1a2c091872504b200040578aed050a1ebc199833d0fa2369200bc0c318d10056348868b09fe16bc369400783b2001c047857b03962a6c25682ab021601d40158049027210ac130826301ce016c03e83db00f601841088017002a02c203ec29308ca06e203dc25904ae098c13080410d6a049c392820f0322053c058821b05d201ec70382d514fa01a202dc07d03721652024c075027200ac0508419016a01d4020805b001e037c003808f02161ad42bd81cb0c1a182c09380490a121b74417882d0ee22c443f880c1030a09d450285ab01960cbc06980e3035e0764235804301da2a6c05d8cbb08b9030602081270a12107420f800f01be042c35a8725035602f403980310ece13046518a1707a2057c2a04049883202d420e841f0ada025435a860d024e1c94024850b0dba20b43f880c1035601cc16740c18d6a049c28586dd105e1dc409d818504ea16ac06580d301c606bc2358043189d012604a8725018e3d3c20c841d0d6a182c2b68a0510f616ac2bf83430f1a1e443cf80c100920e3c0ed8a170e7a1fda050c0750082016c06f810b0d6a15b43ad882f0272348a04ac12709fe106c5ea405b8056042c03a80410d6a1834305856d024e1c9434f80b5006a10643ad87d3105e2bc469f80f30da5001e015810b00ea183430580070082049c284850b09fe016c08586b50ada1c94162809501be003c691882f105a1d6c2bc87750fe2107c05081dd03be012a050c27d159e0a6c05040958d3e00d2003c10b0af6072c03a802b00b6001a036c20703d20042003c0410d6a1834305856d00da077c12e8007059a049c392841b116620b44198775168209f414182970d9a12b400e853e80db0b34036863b0c7a17ac12e8725083e107405e80730062035414d8bfa80db1ad409387251b6a1b7405e883300622d0469f405b84ee0012015c57b0396026c03a824f0056016c2bd806d035e024e05f81d880db010410a86cd052e042c22384430126023c162806c81272ffc1e18c7510ee08bc66188a3025620fa036c215013e024c0788e1d056d016e10a80948067042c06f800f00b608ea015c57b0396026c03a802b006601b410d80110136023c0d781d915360aac47584eb041e1652036c08f035e026c75d81d915360aac47581311ab100ce019857b0396026c015808f024e01d4020810b0c1a182c2b680f5018a042c35a84ff0da620b43df838b00da023c3928491092a03e4214815f01b503e6085838b09fe1ad43698541105a0fcc3df87f101a6124424a85f3084203c40ea80b5031638b414940f5806603d404d40f782be05740c340f58af6072c015808f024e01d402084ff02161ad43068725018a2a240b440c5895a025654d81d88067042c03a80410c7a18ec2bd81cb013600ac04786b50c1a04e4093804109fe1c9436b88331682076454d84ad02d100ae09380750082094403a8041058a09dc09384ff0af6072c08586b50c1a182c2b687250eea1efc07a802b0be2094c07c84ad091a1b3414b8280805701d402082c5024e13fc392810b0c16183407a86db105e1fc43df87750af6072c35a824f0ada17cc07f81dd03be12b425a81bd00561b3401982e901ee09ec13c806903b203141e78cb301a608d404a40f58f7e1dd427f86b50c7618f42f585e901ea12d4019806901ee070c348828281f3124c07c8db484a71a44247828281ff17cc24881df084e06f207ac6b50c7618f42f4849501ee03d40c340c58c16183401b80330ada09f413f85f103ba077c07b80ff018a01a4181833105ed09464168c4a80eb15ec08581cb049e1eec03a81d881f3023c12d80f880eb06ec21086f70c1a182c2b6844b006a049c3928e770d8e1b2404d84ad052e0aac04782510fa20f7c002807484a31aec3df8251071a1242128c7bf0f82325412d80fe849f042c0778601010109361da815d0a7614e403484910f3e))) (q (q (ReplayFast.packedGroup 6 0xfe1fd8a4d16822bec2a184ad02b6111c0728301007d02560d78089011e1ae40d7808901c611cc73c80bf006a2a9c4168775011e025404bcc6d1c69025614b8cb305be13a40788447062e09940c680aa81130aac65c408783c617f2042c07b111a043a03ec01f000101ee0f285f680eb0b4c32081ad01d101ce1a0808880e330d404f406f9f2200441018230804b07ac7b68024804f1954013406d8bee078c030401d803a0b7a025c0cf019a012a02ac56b0c5a2f4a013c1eb0bed0096003801783d607fc118400f83c608c2005c4ad19b207da004c1250229001e0fa81f900c100060ec8027002e001c03581cb000207d40fc8d5300c206741304001800e005c013806b039606ec0e381390216010435a800901361c940008419016a07f434f822f0462037c0078d23105e20b4588881d0612015405e816f16ce043c2d381448003001c00b802700d6071c0e481cb0016000405682671afe0674038807c8017042c0038017004e01ac0e386110392072c0dd8139008209dc004809b0e4a0a5c6a9840b004a01b45a48a73079a002c06f800f0426212c11b810f04ae132414a822f00aa29fc3b2821b03c101b60dd81390082042c1e18319013e043c0ca84f31a6630040d385a701be003c2c440259aa6102c0dd804103aa0a2400583c3013d002e08586b516920f3406f800f070a15cc0d28d228003001c00b802700d6071c0e481cb037604e408580410d6a002404d872500da13240a5802503aa002c5a480df001e15cc4258d23000220b417487f100e617cc1c2809e8017042c03581c70376009409c806f00e611941478ebb14fe002a039c10f032a0982037c1bb00821c9417482fb05f200043da809f1096044408680df0b66085a012c1bb02720104392828d0b2a0a4c75d8025021e0ba4000884b01be16cc5a482f903e501b60038017004e01ac0e381c9039606ec036806f051a16541498ebb004a01c6083810f00c2084c2058319079901be0368007002e009c03581c70392072c0ea806f18022d240c0807d020e1684087406f804e06ec0e381390216010435a800901361c94037406d800e005c013806b038e07240dd81cb0272042c02086b50012026c392806d033a086460081d500df037c00785731096348c11b825704b220bc41682a516fe1fc402a84350be61e7403783890fb901ae0fb8a9a804f005c004809b000e042c20d806b038e01c412780ef004e010409c8cf3105e2dfc0ec8a9b095a139c272819d14263182038c01700d6071c710800680db0834123814e80d7072401080538076076200bc1d9000e005c0e58705049d005e00b803b8f6a038a00ec0f1045d005e04782c1000a05b4004809b000e042c0e480ef038e045c0208cf3105e20b43ba80e31cfa037c2b9803b029a07dc0fe86cd181608ba004c1d90012038c04381ae80171c540bc4009800e072c53a824e800f001c04080090016034c0d080e28017014c00b801d0082042c06f857303761aec34e835b00d90026085805301be01ac077801d008206ec00b81270012034c04d83fb0b5a12bc20d86290d761c9401d8d950fa21ffc04b400986b600740208007002e06ec08586bb00a6037c2b9806b01de181c30280730896049c04d803b0fce1aec2b9841b0eb61fcc3ae87830e8e1eb425786290e4a2f8421880710a0213f403a800900160e3417584970be6167408d821d016d01d61808081061e1e143c583431652059c0ec407188361aec2488c95071a01c2039c127013612bc20d80df0e4a02d401a814d17c208a43e2874700da32543d6835b086201c6187811b016501b601a80d3010a02d2035c10b00a6037c2b9801d008206ec35d8017000e0204093806700d6071c259806d016a00d421087470eba206c3b5878314de343c6938493011e0a5c06980f100fa295a036c01d0d3a0102035c6f702c5019e003808106520764085801d008206ec0298017000e0204093809b095e106c06f85730d76038c0cd858d06022f82029c1d9000e020473e80e2803b038c00e800700a3020473e81d8803b014c04d86cf002e001c040812702161c9406f800f01c601d400e806700a2071c07081c90c22183c25f85cb00da086c124868500d60fc414b81591a1e142441280f7168501b6093809b0d9e003c08580df00ce020403a8051038e01cc2e584bf01c2048412581fb00e20a5c03640738102172c55a40718d9e053a036c139046d01ae2e581210cfa08e4119828c80a315cc35a86cf00e204642e58ab500a213e4036811f049220b43f8806b00e6089410886c500c206640f3833480e71b3404f8e2d070a0f042f9867f03aa08e414a406b844605f408740518b962ad40288107021e05142c281b5079608c2028c5cb045e05d41128211028a0ea46f8813500c10076003801700a6038c03a800f01be026c085808f059a15cc35a86cf0102049c392807b03121b04417882d106a15e43ad87750fe234343948095003a0a5c105829b0d9a1b240ec8225042204640cd80610cce0cd403581d51805007616686b505be09f402881dd040a077c3028073003a035428483f50a81014620f827d04fe077410281df017a01cc3b687f90eae090c31282e700a2057407e40958d8212b41df84c10d8e1b3408c82970cce09f4102806a80f7071c25f816080eb042c06f8095013501c636386c90422) (ReplayFast.packedGroup 6 0x9e2d980950c8610246008585182634c434f83510b49004e0ec807b0bee078c2fc801300c2019c0f680a704cd004e03d810106d20412008c6430b7e009c2fb85f900f6321c05080130366304c008824b05a208b45c0855b045d01de0ec869f0c8617dc2fc807b190e0284009807703660c9460940959bd20762048c1d9081a16f423e8043003636dc08e834b064e02c4064408d94ee0762045c03b0c260202005c00b002e0042044c40d0115021e004800080c7089c1158060804b190c32b85f700c62e8401240758c12042a006c00d00e901160068044809b0034122400980120132041c00d0245015e006805680f300240b04073801a15a2038c00d108901be006814c80db0034548406780120aea02ec00d061101560068c94809f00342ac404b801a2a2a024c00d0da900fe006827e807b0024070403b8012071a016c00d04f900a630f816a803f080c0ff81030021005632185f90b7a103433f82091b75003e553800d82ae00260ec80090d3a02d400481bb007e026c0068127035e003c000801f01de1a6c06f813f0092034a007c0e3010202d40068127001206ec01f809b083600d40d7800f01be15ac000801f01de017400a808f000a1afc0398f9c802b00240dd803f05560234366826304c209a4073823f031a00b4058400f8d360022006c11700130764004803b00190026007800d002a002401f81d900521afc09380410136020427f84af1896106c12e882d0f7e04dc5aa4029801e002401f81270082026c04784af08360dec155882f16fe05ca007c1d90272010400680150052023c35c80e3007a08440f186cd052e003c36b80711059003e27c800e807b32cc66182251e520182014c08505562a6c14982250422304200ac00d001200fc033400d80120464000802900da037c027803f013603bc00481270e4a00042f38041010201bc02586b7095e106c3698055105e20b400a80a316fe2c440eb87bf151e205c21a84910c2a185c0bb803d02360bc4006404b80120464025406f8012049c08c804109fe012a007c211001d012e02581d880db0024000811900da00a601481d880db07642c7804f010200fc07780090002179c08c80410d8e05fc02584ad00da1a7c04d841b024e13fc41687bf092232544178b7f145a20cc5a08a3b10621c9405a814900de0f7c04a8ba30a7e10b42f68c29025a0bd41268ac10eb60b2406c406d8012010408c804b1a7a01ae34f80b4809f076400080090082189c01f809b024e0464363817f009612b420d84ff009e152c416404f8096312c532808e80971b24363821119650026004870503b100962df815080170434101822e8013002c00481d914ee038a005c081007e026c0778041004a093c0ec80e30d3e037c054800b0c5a15ac35b841b000a2e3c422403d8d6e14441ea849080170aac00540258082093c004803f004a02b404d80b5011e106401e8189105e020401f800503b206bc071875b08fa010c2b580df0b8a012c2fc85fd05720dfc2c0804e8097020c0e881d3032e304a01ec0b5010203bc012824f0012189c31686330c6a037c01e882f0ee200fc04d8419011e02b400281af01c61d6c02185c50bf215c42b78083009607440d38dbe807b093c313808f058a002468c81f703b200f40d78b5701c500f666a806c804b076403c824e801705c4130400983b2002c077804101be18b401e808f031220b43ba882f16fe0b14004803f00022ed404880ad004a02d404d80a90336106c2c583011e8608042fe81d5011e0a5c002827c807b000403c81d8804b03bc06f862d01a616b404d8725083200f419d8025015a023c19b82c503122b8c4178c9914762c442ba8453005f00bc2cd400b8d3e0004004803f0272026c05a804100162ed42dc80e28017009468c882f16fe002c0ec400982720764040806b01be15ac07780410c5a002401f809b000201e405686d5105e02a420d80050eb501e61558a9b09ce07bc0c9406b8d3e002609c803f0136034c05a84190102054c07780410e4a14d4360806b01be18b40a384390fce185c30a87af15fa0024219406b807e026c06980b50832054c077804100d602b419b8087011e02d404d8089083234644178b7f0866026457e84ad010201bc03c83330d9a0a5c68c882d0eea023c3928005183e033c0bd4087800201040ec81f7007e026c0a980b500d6023c05680ab052e32cc15982b1004e078c043806d1f22075431380110312080c41681790eea03c4140406b83b20aac0358d19037e20ba054c1f70152078c66140ad8d7204f2037c41b1505009601281f7015601bc0f18e2c815707dc36640a983fa07dc118400b9536139c005819d05950216042810d0b3d02862df81b10b49025e2238c75013d00fe01f81d8812b14f427d84ff134d02261628412807f06bc1af80bf01c639e41208089015a13ac2238c75016a023c01f82c1012e010404a84130152027a04bc03f035e038c73c824101a602d42398127017e02b42758447060200d41af81bb1cee22ec07787bd14762ac43e98b630142037a01fc1af01c602fc05684eb088e025c6598317019609940c680ab01e20a5c73c8473006a0224120835f024e02d40698005011e09b404a8041037639dc35f80ef02aa09fc01f8778812f06bc07180bf012d02b61588c6c8143034c0dd8afb095a111c0008c750171)) (q (ReplayFast.packedGroup 5 0x3634f80028017021c002c02b000900260318026800b06bc03e80e3015a000c058803d000a00940004005807602c40938003011e0a74002882d103a00845298076800b010404782c5024e000c025806a800701f402980e300761c940068081000a02d4020800b0a1e026c25c80750012037c51080d3081a000c13b856b0bae004c2248d3d052e0a8c152882f105a1874023806f0f7e39243ac805501e2028c14780fb02760b82009c627035e00ec00280b50082002c28780df0102003404d84b91442034c2eb80750012000c044801b008611f409c807f031e0be4446800f014a01ec055883502b608f40548729025d0036002800b01be020407180410cce00fc01d8725016a143c21081270c3a12cc0278083001a0b243208377046e01b441982a303061052006c03b0842013c259850f0c3a00ec392861f02d200c402287ce8017000c0058001000e0022005c0410006001405a81af010202640498061024e017c0698085006500160d780e300761c94002800301be010433380ad013604e404b800b0a2614440068013013a042c4168d22801b026c040856b01a616ac006805900d21d84392803b0c3e00a402e82a5104201343ef8257004628d2009c0ad08d210342eb801b00860e0c00c8349057202ec075400b8e4a00ec04d8667033e003a002c0e30142021a001c0e3035e00ec39280670136010404782c5053a037c040856b001602d420c800500ae000c037881b0a2e14543bb882f00ba00b40388029043e01a2005c03b00ce026c01a8535011e000414e80df010215ac020844b08d2001402681fd00e6034c2d5800d003a002c256807914de18fc40d81090ee6050416f400b83fa11a400b8095045e0d4c0f2845d0072035c005859f0025007601d808f053a003c6d7882d095a1dd400e4073881a175c00d804307060be415c8abf0461019e01a803f815a06ba01ac00101be002407181af00761c940478041024e0714162829d010202c4069861d014202d401a804b067601b4041882d00e61a4430f80670eea00fa050c0b7017101d603a803a812f001c00040638b6602cc003803d0441001e00380a1010a050c003405f80be018c04b40af839a02ba05dcb83015502e673d81d8816f07040ec40b38f6a0762058c12903b102b614f81d8815702c40ec40198032076202fc05f03b102a613181d8814f35540ec40a1854e076204fc19b03b1002e0c681d8800f001c005409983b207c47c5400b80160762032c0150041002e042800a80c3076405f84770ebe1114113822b062601846308191021e017a005c09f0016078c032409583fa08c203dc4030c8e19fa033c0471849) (q (ReplayFast.packedGroup 3 0x2406985ad000e026c02081390c5a0124417882d16fe2c4440e87bf16ce017401880370f3a02f43a6800b097202bc21a400b800200ec0038009000a072404f858b1e8617dc5d783ed0012001c7a18005013e08c400180df008218b425683cb014e01e2004c0e3011a0012003c0e3000a016c0d740058116000e077800180061a6c01d8007000616cc002809b0082003405a8419000212e42878d7b001d0006000800b00060024003400b8002002c003800301660052003c07d00761c9400380050136199c020800d036e02d2003c1af00160034009800101c6001c00186430b7e007c00840138076002c001809100c9) (ReplayFast.packedGroup 2 0x1c6000c01d80010c260142000c0e30006000401d8725000a072406f800901a616b4003809b013e162c1808f43001606ec25c85f70c4e1a7405a833b18d610ec3d6850d147a1ecc58c8425005d002e00187250076001404f858b0602186430d860301be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470574 : (runProg 6 (evenMask 217) (s2470574,get4 s2470574 0) p2470574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h54 h58 h59 h64 h91 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470574 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1056 u69 69),Z2042,(R u54 Z2754 54)⟩,⟨⟨(R u71 Z313 71),Z3941,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1452,Z2269,(R Z2909 u118 118)⟩,⟨⟨Z610,(R (R Z4015 u12 12) u20 20),Z610,Z610⟩,Z1693,Z2386,Z3301⟩,⟨⟨(R u65 Z824 65),Z4112,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1850,(R Z2565 u58 58),Z3620⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3876,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1129 7),(R u57 Z2076 57),(R u54 Z2776 54)⟩,⟨⟨(R u1 Z379 1),Z3963,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1491,Z2317,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R u6 Z647 6),(R Z4034 u20 20),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1733,Z2412,Z3328⟩,⟨⟨Z894,Z4128,Z894,Z894⟩,Z1890,(R u123 Z2629 123),Z3665⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z3903 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u32 Z1178 32),(R (R Z2164 u105 105) u122 122),Z2824⟩,⟨⟨Z466,(R Z3979 u12 12),Z466,Z466⟩,(R u32 (R u27 Z1535 27) 32),Z2342,Z3158⟩,⟨⟨(R u7 Z701 7),(R Z4053 u26 26),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1763,(R Z2459 u64 64),Z3384⟩,⟨⟨Z984,(R Z4144 u60 60),Z984,Z984⟩,(R u70 Z1935 70),Z2681,Z3733⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3925,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2251,Z2855⟩,⟨⟨Z562,Z3999,Z562,Z562⟩,(R (R Z1585 u91 91) u96 96),Z2367,(R u123 Z3243 123)⟩,⟨⟨Z769,Z4084,Z769,Z769⟩,Z1822,Z2483,Z3491⟩,⟨⟨(R Z1025 u5 5),Z4160,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u71 Z1994 71),Z2697,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u54 (R u6 Z1076 6) 54),Z2049,(R u54 Z2758 54)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3946 u20 20),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1462,Z2275,(R u57 Z2924 57)⟩,⟨⟨Z618,(R Z4021 u12 12),Z618,Z618⟩,Z1704,Z2390,(R Z3312 u96 96)⟩,⟨⟨(R (R Z866 u20 20) u26 26),Z4116,(R (R Z866 u20 20) u26 26),(R (R Z866 u20 20) u26 26)⟩,Z1864,(R (R Z2591 u113 113) u122 122),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3880,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1142 71),(R u57 Z2083 57),Z2807⟩,⟨⟨(R u65 Z405 65),Z3967,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1513,(R (R Z2327 u105 105) u125 125),Z3095⟩,⟨⟨(R u70 Z664 70),(R Z4039 u20 20),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1743,Z2420,Z3339⟩,⟨⟨Z911,Z4132,Z911,Z911⟩,(R Z1901 u69 69),Z2648,Z3692⟩⟩,⟨⟨⟨Z190,(R Z3907 u26 26),Z190,Z190⟩,Z1196,(R Z2169 u122 122),Z2836⟩,⟨⟨Z473,(R Z3983 u26 26),Z473,Z473⟩,(R u32 Z1543 32),Z2348,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),(R Z4057 u26 26),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1774,Z2463,Z3390⟩,⟨⟨(R Z998 u92 92),Z4148,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u70 Z1946 70),Z2685,Z3749⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3929,(R u7 Z294 7),(R u7 Z294 7)⟩,(R (R Z1321 u92 92) u122 122),Z2256,(R Z2884 u64 64)⟩,⟨⟨(R Z576 u92 92),Z4003,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1640,Z2372,Z3247⟩,⟨⟨(R Z789 u96 96),Z4088,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1828,Z2487,Z3524⟩,⟨⟨Z1034,Z4164,Z1034,Z1034⟩,(R u71 Z2002 71),(R u54 Z2703 54),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),Z2060,(R u54 Z2762 54)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3955,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1478 u125 125),Z2297,(R u57 Z2928 57)⟩,⟨⟨(R Z627 u69 69),(R Z4025 u12 12),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1720,Z2396,(R Z3316 u96 96)⟩,⟨⟨Z876,(R Z4120 u60 60),Z876,Z876⟩,(R Z1875 u5 5),Z2606,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3884,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1150 71),(R (R Z2140 u44 44) u58 58),Z2813⟩,⟨⟨Z450,Z3971,Z450,Z450⟩,Z1525,Z2331,(R u57 Z3111 57)⟩,⟨⟨(R u70 Z673 70),(R Z4043 u20 20),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1747,Z2430,Z3353⟩,⟨⟨Z928,Z4136,Z928,Z928⟩,(R u6 Z1912 6),(R (R Z2673 u20 20) u60 60),Z3710⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3917,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1214 u96 96),(R (R Z2193 u44 44) u59 59),Z2841⟩,⟨⟨(R Z496 u12 12),Z3991,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1550,Z2358,Z3231⟩,⟨⟨(R u71 Z727 71),(R Z4061 u26 26),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1794,Z2467,Z3425⟩,⟨⟨(R Z1002 u92 92),Z4152,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u7 Z1962 7),Z2689,Z3759⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3933 u60 60),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u27 Z1336 27),Z2261,Z2893⟩,⟨⟨Z580,Z4007,Z580,Z580⟩,(R u1 Z1653 1),Z2378,Z3257⟩,⟨⟨(R u1 Z795 1),Z4104,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1837,(R u57 Z2497 57),Z3575⟩,⟨Z1041,Z2011,(R u54 Z2710 54),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1105 u118 118),(R u57 Z2067 57),(R u54 Z2767 54)⟩,⟨⟨(R u1 Z370 1),Z3959,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1483 32),Z2302,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z633,(R (R Z4029 u12 12) u60 60),Z633,Z633⟩,Z1725,Z2404,Z3320⟩,⟨⟨Z884,Z4124,Z884,Z884⟩,Z1883,(R Z2618 u59 59),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1156 71),Z2154,Z2819⟩,⟨⟨Z457,Z3975,Z457,Z457⟩,(R Z1530 u96 96),Z2335,(R u57 Z3118 57)⟩,⟨⟨(R u70 Z679 70),(R Z4047 u20 20),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1752,Z2444,Z3376⟩,⟨⟨(R Z948 u91 91),Z4140,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u54 (R u6 Z1921 6) 54),Z2677,Z3718⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3921,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 (R u27 Z1232 27) 57),(R u123 Z2202 123),Z2846⟩,⟨⟨(R Z524 u91 91),Z3995,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1576,Z2362,(R Z3235 u64 64)⟩,⟨⟨Z735,Z4080,Z735,Z735⟩,Z1798,Z2473,Z3446⟩,⟨⟨Z1013,Z4156,Z1013,Z1013⟩,(R u7 Z1977 7),Z2693,Z3763⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3937,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1436,Z2265,Z2905⟩,⟨⟨Z599,Z4011,Z599,Z599⟩,(R u65 Z1670 65),Z2382,Z3293⟩,⟨⟨(R u1 Z809 1),Z4108,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1846,(R u57 Z2505 57),Z3595⟩,⟨(R Z1051 u69 69),Z2025,(R (R (R Z2748 u113 113) u118 118) u125 125),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1057,Z2043,(R u54 Z2755 54)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3942,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1454,Z2270,Z2910⟩,⟨⟨Z612,(R (R Z4016 u12 12) u26 26),Z612,Z612⟩,Z1696,Z2387,Z3302⟩,⟨⟨(R u65 Z830 65),Z4113,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1851,Z2583,Z3625⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3877,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1130 7),(R u57 Z2078 57),(R u54 Z2777 54)⟩,⟨⟨(R u1 Z385 1),Z3964,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1496 32),(R (R Z2323 u105 105) u125 125),(R u123 Z3083 123)⟩,⟨⟨(R u6 Z650 6),(R Z4036 u20 20),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1736,Z2416,Z3333⟩,⟨⟨Z896,(R Z4129 u60 60),Z896,Z896⟩,Z1892,Z2639,Z3670⟩⟩,⟨⟨⟨Z187,(R Z3904 u12 12),Z187,Z187⟩,(R Z1186 u20 20),(R (R Z2166 u105 105) u122 122),Z2833⟩,⟨⟨Z468,(R Z3980 u12 12),Z468,Z468⟩,(R u32 Z1536 32),Z2343,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z4054 u26 26),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1768,(R (R Z2460 u44 44) u64 64),Z3385⟩,⟨⟨Z989,Z4145,Z989,Z989⟩,(R u70 Z1938 70),Z2682,Z3735⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3926,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2252,Z2857⟩,⟨⟨Z566,Z4000,Z566,Z566⟩,(R Z1586 u91 91),Z2368,(R u123 Z3244 123)⟩,⟨⟨Z772,Z4085,Z772,Z772⟩,(R Z1823 u44 44),Z2484,Z3495⟩,⟨⟨(R Z1027 u5 5),Z4161,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u71 Z1997 71),Z2698,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u54 (R u6 Z1077 6) 54),Z2051,(R u54 Z2759 54)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3947 u26 26),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1468,Z2276,(R u57 Z2925 57)⟩,⟨⟨Z619,(R Z4022 u12 12),Z619,Z619⟩,Z1707,Z2392,(R Z3313 u96 96)⟩,⟨⟨Z872,Z4117,Z872,Z872⟩,Z1866,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3881,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1144 71),Z2117,Z2808⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3968,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1514,(R (R Z2328 u105 105) u125 125),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u70 Z667 70),(R Z4040 u20 20),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1744,Z2421,Z3341⟩,⟨⟨(R u27 Z913 27),Z4133,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1904 u69 69),Z2650,Z3696⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3908 u26 26),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1202,Z2170,Z2838⟩,⟨⟨Z474,(R Z3984 u26 26),Z474,Z474⟩,(R u32 Z1544 32),Z2353,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),(R Z4058 u26 26),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1775,Z2464,Z3413⟩,⟨⟨(R Z999 u92 92),Z4149,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u70 Z1949 70),Z2686,Z3756⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3930,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u28 (R u27 Z1325 27) 28),Z2258,Z2890⟩,⟨⟨(R Z577 u92 92),Z4004,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u1 Z1644 1),Z2374,(R u123 Z3254 123)⟩,⟨⟨(R Z790 u96 96),Z4089,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1829,(R u57 Z2490 57),Z3540⟩,⟨⟨Z1035,(R Z4165 u60 60),Z1035,Z1035⟩,(R u71 Z2003 71),(R u54 Z2704 54),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1095 70),Z2061,(R u54 Z2764 54)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3956,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1479 u89 89) u125 125),Z2299,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z628 u69 69),(R Z4026 u12 12),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1721,Z2398,Z3317⟩,⟨⟨Z878,Z4121,Z878,Z878⟩,Z1879,Z2610,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3885,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),(R (R Z2141 u44 44) u58 58),Z2814⟩,⟨⟨Z451,Z3972,Z451,Z451⟩,Z1526,Z2332,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z674 70),(R Z4044 u20 20),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1748,Z2433,Z3372⟩,⟨⟨Z931,(R Z4137 u60 60),Z931,Z931⟩,(R u54 (R u6 Z1915 6) 54),Z2674,Z3712⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3918,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1215 u96 96),(R (R Z2194 u44 44) u59 59),Z2843⟩,⟨⟨Z501,Z3992,Z501,Z501⟩,(R u27 Z1552 27),Z2359,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),(R Z4062 u26 26),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1795,Z2469,Z3441⟩,⟨⟨(R Z1003 u92 92),Z4153,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u7 Z1965 7),Z2690,Z3760⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3934 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u27 Z1339 27),Z2262,Z2902⟩,⟨⟨Z583,Z4008,Z583,Z583⟩,(R u1 Z1656 1),Z2379,(R Z3261 u125 125)⟩,⟨⟨(R u1 Z798 1),Z4105,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1839,(R u57 Z2499 57),Z3589⟩,⟨Z1043,Z2016,Z2726,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1110,(R u57 Z2070 57),(R u54 Z2768 54)⟩,⟨⟨(R u1 Z373 1),Z3960,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1484 32),Z2304,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u6 Z638 6),(R Z4030 u12 12),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1727,Z2409,Z3321⟩,⟨⟨Z886,Z4125,Z886,Z886⟩,Z1884,(R Z2619 u59 59),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1158,Z2156,Z2820⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,(R Z1531 u96 96),Z2336,(R u57 Z3122 57)⟩,⟨⟨Z686,(R Z4049 u26 26),Z686,Z686⟩,Z1754,Z2450,Z3378⟩,⟨⟨(R Z949 u91 91),Z4141,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u6 Z1923 6),Z2678,Z3719⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3922,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),(R u123 Z2215 123),Z2847⟩,⟨⟨(R Z525 u91 91),Z3996,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1581 u91 91) u96 96),Z2363,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z739,Z4081,Z739,Z739⟩,Z1799,Z2475,Z3481⟩,⟨⟨Z1017,Z4157,Z1017,Z1017⟩,(R u7 Z1978 7),Z2694,Z3775⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3938,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1445,Z2266,(R Z2906 u118 118)⟩,⟨⟨(R Z601 u5 5),Z4012,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u65 Z1673 65),Z2383,Z3295⟩,⟨⟨(R u1 Z811 1),Z4109,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1847,Z2541,Z3596⟩,⟨(R Z1053 u69 69),Z2028,(R (R Z2750 u118 118) u125 125),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u54 (R u6 Z1067 6) 54),Z2045,(R u54 Z2756 54)⟩,⟨⟨Z315,(R Z3943 u12 12),Z315,Z315⟩,Z1456,Z2273,(R Z2911 u118 118)⟩,⟨⟨Z613,(R Z4018 u12 12),Z613,Z613⟩,Z1698,Z2388,Z3304⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4114,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1852,(R (R (R Z2588 u113 113) u118 118) u122 122),Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3878,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1132,(R u57 Z2080 57),(R u54 Z2779 54)⟩,⟨⟨(R u65 Z396 65),Z3965,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1497 32),(R (R Z2325 u105 105) u125 125),(R u123 Z3084 123)⟩,⟨⟨(R u6 Z651 6),(R Z4037 u20 20),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1741,Z2418,Z3335⟩,⟨⟨Z897,Z4130,Z897,Z897⟩,Z1895,(R Z2643 u113 113),Z3689⟩⟩,⟨⟨⟨Z188,(R Z3905 u20 20),Z188,Z188⟩,Z1190,(R (R Z2167 u105 105) u122 122),Z2834⟩,⟨⟨Z469,(R Z3981 u20 20),Z469,Z469⟩,(R u32 Z1538 32),Z2345,Z3200⟩,⟨⟨(R u71 Z714 71),(R Z4055 u26 26),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1769,(R (R Z2461 u44 44) u64 64),Z3386⟩,⟨⟨Z990,Z4146,Z990,Z990⟩,(R u70 Z1940 70),Z2683,Z3737⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3927,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2253,Z2858⟩,⟨⟨(R Z574 u92 92),Z4001,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 (R u28 Z1599 28) 32),Z2369,Z3245⟩,⟨⟨Z778,Z4086,Z778,Z778⟩,(R Z1824 u44 44),Z2485,Z3517⟩,⟨⟨(R Z1028 u5 5),(R Z4162 u60 60),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u71 Z1999 71),Z2699,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3839,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1086 70),Z2054,(R u54 Z2760 54)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3948 u26 26),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1476 u89 89) u125 125),Z2285,(R u57 Z2926 57)⟩,⟨⟨Z622,(R Z4023 u12 12),Z622,Z622⟩,Z1710,Z2393,(R Z3314 u96 96)⟩,⟨⟨Z873,Z4118,Z873,Z873⟩,Z1869,(R (R Z2593 u118 118) u122 122),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3882,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1146 71),(R (R Z2138 u44 44) u58 58),Z2811⟩,⟨⟨Z421,Z3969,Z421,Z421⟩,Z1516,Z2329,(R u57 Z3106 57)⟩,⟨⟨(R u70 Z668 70),(R Z4041 u20 20),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1745,Z2422,Z3351⟩,⟨⟨(R u27 Z916 27),Z4134,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1905,Z2653,Z3707⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3911,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1210 u96 96),Z2185,Z2839⟩,⟨⟨(R u27 Z490 27),Z3987,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1547 27),Z2356,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),(R Z4059 u26 26),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1777,Z2465,Z3415⟩,⟨⟨Z1000,(R Z4150 u60 60),Z1000,Z1000⟩,(R Z1952 u118 118),Z2687,Z3757⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3931,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u28 (R u27 Z1328 27) 28),Z2259,Z2891⟩,⟨⟨(R Z578 u92 92),Z4005,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u1 Z1647 1),Z2376,(R u123 Z3255 123)⟩,⟨⟨(R Z791 u96 96),Z4102,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1832,(R u57 Z2493 57),Z3545⟩,⟨⟨Z1037,(R Z4166 u60 60),Z1037,Z1037⟩,(R u71 Z2004 71),(R u54 Z2706 54),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),Z2062,(R u54 Z2765 54)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3957,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1480 u89 89) u125 125),Z2300,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R Z630 u69 69),(R Z4027 u12 12),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1722,Z2399,Z3318⟩,⟨⟨Z880,Z4122,Z880,Z880⟩,Z1880,(R Z2615 u59 59),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3886,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),(R Z2142 u58 58),Z2815⟩,⟨⟨Z453,(R Z3973 u60 60),Z453,Z453⟩,(R Z1528 u96 96),Z2333,(R u57 Z3116 57)⟩,⟨⟨(R u70 Z676 70),(R (R Z4045 u20 20) u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1749,Z2435,Z3373⟩,⟨⟨Z937,Z4138,Z937,Z937⟩,(R u6 Z1918 6),Z2675,Z3713⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3919,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2195 u44 44) u59 59),Z2844⟩,⟨⟨Z504,Z3993,Z504,Z504⟩,(R u27 Z1553 27),Z2360,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4078,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1796,Z2471,Z3443⟩,⟨⟨Z1004,Z4154,Z1004,Z1004⟩,(R u7 Z1971 7),Z2691,Z3761⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3935,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u27 Z1348 27) u59 59),Z2263,Z2903⟩,⟨⟨Z590,(R Z4009 u60 60),Z590,Z590⟩,(R u1 Z1659 1),Z2380,Z3291⟩,⟨⟨(R u1 Z804 1),Z4106,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1841,(R u57 Z2502 57),Z3591⟩,⟨Z1045,Z2019,Z2742,Z3806⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,(R u7 Z1122 7),(R u57 Z2072 57),(R u54 Z2770 54)⟩,⟨⟨(R u1 Z376 1),Z3961,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1485 32),Z2306,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u6 Z641 6),(R Z4031 u12 12),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1730,Z2410,Z3323⟩,⟨⟨Z889,Z4126,Z889,Z889⟩,Z1886,(R Z2620 u59 59),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1163,Z2158,Z2821⟩,⟨⟨Z460,Z3977,Z460,Z460⟩,(R Z1533 u96 96),Z2340,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z688 7),(R Z4051 u26 26),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1757,(R (R Z2456 u44 44) u64 64),Z3380⟩,⟨⟨(R Z950 u91 91),Z4142,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u54 (R u6 Z1924 6) 54),Z2679,Z3721⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3923,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1235 57),(R Z2218 u105 105),Z2853⟩,⟨⟨(R Z526 u91 91),Z3997,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1582 u91 91) u96 96),Z2365,(R Z3237 u59 59)⟩,⟨⟨(R u32 Z749 32),Z4082,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1800,Z2481,Z3486⟩,⟨⟨Z1019,Z4158,Z1019,Z1019⟩,(R u71 Z1988 71),Z2695,Z3776⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3939,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1450,Z2267,(R Z2907 u118 118)⟩,⟨⟨(R Z602 u5 5),Z4013,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u65 Z1679 65),Z2384,Z3296⟩,⟨⟨Z814,(R Z4110 u60 60),Z814,Z814⟩,Z1848,(R u54 Z2547 54),Z3613⟩,⟨(R Z1054 u69 69),Z2034,(R (R (R Z2751 u113 113) u118 118) u125 125),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u54 (R u6 Z1073 6) 54),Z2048,(R u54 Z2757 54)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3944 u12 12),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1457,Z2274,(R u57 Z2923 57)⟩,⟨⟨Z616,(R Z4020 u12 12),Z616,Z616⟩,Z1701,Z2389,Z3307⟩,⟨⟨Z845,Z4115,Z845,Z845⟩,Z1860,(R (R (R Z2589 u113 113) u118 118) u122 122),Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3879,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1139 71),(R u57 Z2081 57),Z2806⟩,⟨⟨(R u65 Z399 65),Z3966,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1512,(R Z2326 u125 125),(R u123 Z3086 123)⟩,⟨⟨(R u70 Z661 70),(R Z4038 u20 20),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1742,Z2419,Z3337⟩,⟨⟨Z898,Z4131,Z898,Z898⟩,(R Z1900 u69 69),Z2647,Z3690⟩⟩,⟨⟨⟨Z189,(R Z3906 u20 20),Z189,Z189⟩,Z1193,(R (R Z2168 u105 105) u122 122),Z2835⟩,⟨⟨Z472,(R Z3982 u20 20),Z472,Z472⟩,(R u32 (R u27 Z1541 27) 32),Z2346,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),(R Z4056 u26 26),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1773,Z2462,Z3388⟩,⟨⟨Z996,Z4147,Z996,Z996⟩,(R u70 Z1944 70),Z2684,Z3739⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3928,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1320 u89 89) u122 122),Z2255,Z2859⟩,⟨⟨Z575,Z4002,Z575,Z575⟩,(R (R u32 Z1611 32) u64 64),Z2371,Z3246⟩,⟨⟨(R Z786 u96 96),(R Z4087 u60 60),(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1825 u44 44),Z2486,Z3521⟩,⟨⟨Z1032,Z4163,Z1032,Z1032⟩,(R u71 Z2000 71),Z2700,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),Z2059,(R u54 Z2761 54)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3951,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1477 u89 89) u125 125),Z2294,(R u57 Z2927 57)⟩,⟨⟨Z625,(R Z4024 u12 12),Z625,Z625⟩,Z1716,Z2394,(R Z3315 u96 96)⟩,⟨⟨Z875,Z4119,Z875,Z875⟩,(R Z1874 u5 5),Z2594,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1148 71),(R Z2139 u44 44),Z2812⟩,⟨⟨(R (R Z442 u12 12) u26 26),Z3970,(R (R Z442 u12 12) u26 26),(R (R Z442 u12 12) u26 26)⟩,Z1517,Z2330,(R u57 Z3110 57)⟩,⟨⟨(R u70 Z670 70),(R Z4042 u20 20),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1746,Z2424,Z3352⟩,⟨⟨Z925,Z4135,Z925,Z925⟩,(R u6 Z1909 6),Z2659,Z3708⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3916,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1213 u96 96),(R (R Z2191 u44 44) u59 59),Z2840⟩,⟨⟨(R u27 Z493 27),Z3988,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1549,Z2357,Z3211⟩,⟨⟨(R u71 Z726 71),(R (R Z4060 u26 26) u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1778,Z2466,Z3417⟩,⟨⟨(R Z1001 u92 92),Z4151,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1958,Z2688,Z3758⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3932,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u28 (R u27 Z1330 27) 28),Z2260,Z2892⟩,⟨⟨(R Z579 u92 92),Z4006,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u1 Z1650 1),Z2377,(R u123 Z3256 123)⟩,⟨⟨Z792,Z4103,Z792,Z792⟩,Z1836,(R u57 Z2496 57),Z3550⟩,⟨⟨Z1039,Z4167,Z1039,Z1039⟩,Z2005,(R u54 Z2707 54),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),Z2063,(R u54 Z2766 54)⟩,⟨⟨Z368,Z3958,Z368,Z368⟩,Z1481,Z2301,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z631 u69 69),(R Z4028 u12 12),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1724,Z2401,Z3319⟩,⟨⟨Z882,Z4123,Z882,Z882⟩,Z1881,(R Z2616 u59 59),Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3895,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),(R (R Z2143 u44 44) u58 58),Z2817⟩,⟨⟨Z454,(R Z3974 u60 60),Z454,Z454⟩,(R Z1529 u96 96),Z2334,(R u57 Z3117 57)⟩,⟨⟨(R u70 Z677 70),(R Z4046 u20 20),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1751,Z2439,Z3375⟩,⟨⟨(R Z945 u91 91),Z4139,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u6 Z1920 6),Z2676,Z3716⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3920,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 (R u27 Z1231 27) 57),(R Z2196 u59 59),Z2845⟩,⟨⟨Z507,Z3994,Z507,Z507⟩,Z1575,Z2361,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4079,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1797,Z2472,Z3445⟩,⟨⟨Z1006,(R Z4155 u60 60),Z1006,Z1006⟩,(R u7 Z1973 7),Z2692,Z3762⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3936,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1428,Z2264,Z2904⟩,⟨⟨Z596,(R Z4010 u60 60),Z596,Z596⟩,Z1661,Z2381,Z3292⟩,⟨⟨(R u1 Z806 1),Z4107,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1843,(R u57 Z2503 57),Z3593⟩,⟨Z1048,Z2022,(R (R (R Z2747 u113 113) u118 118) u125 125),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3875,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1126 7),(R u57 Z2074 57),(R u54 Z2771 54)⟩,⟨⟨(R u1 Z377 1),Z3962,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1490,Z2311,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u6 Z644 6),(R (R Z4032 u20 20) u26 26),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1731,Z2411,Z3327⟩,⟨⟨Z892,Z4127,Z892,Z892⟩,Z1889,(R u123 Z2625 123),Z3663⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,(R u32 Z1172 32),Z2161,Z2823⟩,⟨⟨Z463,Z3978,Z463,Z463⟩,Z1534,Z2341,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z697 7),(R Z4052 u26 26),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1760,(R (R Z2458 u44 44) u64 64),Z3382⟩,⟨⟨Z981,Z4143,Z981,Z981⟩,(R u54 (R u6 Z1925 6) 54),Z2680,Z3722⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3924,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1312,Z2250,Z2854⟩,⟨⟨Z560,Z3998,Z560,Z560⟩,(R (R Z1583 u91 91) u96 96),Z2366,(R u123 Z3242 123)⟩,⟨⟨(R u32 Z755 32),Z4083,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1820 u44 44),Z2482,Z3488⟩,⟨⟨Z1022,(R Z4159 u60 60),Z1022,Z1022⟩,(R u71 Z1993 71),Z2696,Z3778⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3940,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1451,Z2268,(R Z2908 u118 118)⟩,⟨⟨Z609,Z4014,Z609,Z609⟩,(R (R Z1687 u105 105) u113 113),Z2385,Z3298⟩,⟨⟨(R u65 Z821 65),Z4111,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1849,(R u54 Z2554 54),Z3619⟩,⟨(R Z1055 u69 69),Z2035,(R (R Z2752 u113 113) u125 125),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470574 ok2470574)
