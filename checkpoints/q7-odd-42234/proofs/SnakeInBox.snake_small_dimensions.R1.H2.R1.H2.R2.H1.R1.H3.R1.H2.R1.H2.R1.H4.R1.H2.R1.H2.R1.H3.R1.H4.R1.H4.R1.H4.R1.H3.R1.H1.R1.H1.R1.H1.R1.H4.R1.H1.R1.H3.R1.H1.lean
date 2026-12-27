import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3522857) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 127557309087940) (lf 13208364209916567142438)) (node (node (lf 954862087519248530) (lf 3162467) (lf 954862087519248530) (lf 954862087519248530)) (lf 92484965266054652776169490) (lf 14027448525) (lf 7181475885)) (node (node (lf 14832378013) (lf 98967321215016) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 122610379350171) (lf 1007699)) (node (node (lf 99517413531813) (lf 128657088397396) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 140202833862863) (lf 1157564759124410608))) (node (node (node (lf 1679533) (lf 3408183) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 129207314784459) (lf 66528037642343)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 14698586323) (lf 69826572574767)) (node (node (lf 12819112095) (lf 1474612) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 53332555816989) (lf 140754200363192)) (node (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (lf 13356277955) (lf 141302345490641) (lf 3482023))) (node (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (lf 11879702699) (lf 14832738507) (lf 15638257833)) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (lf 11437260579116744491030) (lf 121510330671253) (lf 132507192058031)) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 121510733455517) (lf 141304224522429)) (node (node (lf 1035927981531660455) (lf 136355146301546) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 15369543875) (lf 7181459491) (lf 3260687))) (node (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 14027448519) (lf 7181262891)) (node (node (lf 981886983818403986) (lf 3539327) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339772715033) (lf 8120868889) (lf 1974385)) (node (node (lf 12013887651) (lf 138550948364346) (lf 12013887651) (lf 12013887651)) (lf 1135011022429847708) (lf 1826911) (lf 140203773386943)) (node (lf 128105521160357) (lf 1695943) (lf 128108474425541) (lf 3277089)))) (node (node (node (node (lf 1335443) (lf 3260715) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 127557309071496) (lf 131407277777063)) (node (node (lf 30238650343447) (lf 3375461) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 15101206733) (lf 7584129101)) (node (node (lf 8117414157133615939732) (lf 116559507521576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116994424628740248) (lf 122610245066955) (lf 679987)) (node (node (lf 810742502202319010) (lf 139652204838996) (lf 810742502202319010) (lf 810742502202319010)) (lf 1144019321196298398) (lf 14967070879) (lf 1157563659344281824))) (node (node (node (lf 647215) (lf 3178809) (lf 647215) (lf 647215)) (lf 12685025453) (lf 129207314768067) (lf 62129454227497)) (node (node (lf 88520954929301) (lf 3457393) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 1728707) (lf 69826438324303)) (node (node (lf 14966579355) (lf 125356405981236) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 68725987057749) (lf 8389615707)) (node (node (lf 100616656707747) (lf 126459138850916) (lf 100616656707747) (lf 100616656707747)) (lf 13624729795) (lf 1153045214564941984) (lf 3211529))) (node (node (node (lf 10403094675) (lf 3227973) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 990906280989769924) (lf 16712016101)) (node (node (lf 10404368998033204142098) (lf 3375485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091735) (lf 117112082825364) (lf 131407411994831)) (node (node (lf 2886000675) (lf 136351656640566) (lf 2886000675) (lf 2886000675)) (lf 11658617006051033448476) (lf 139103322218709) (lf 16980345020)) (node (node (lf 31339370061863) (lf 138554572243056) (lf 31339370061863) (lf 31339370061863)) (lf 14295867589) (lf 15369789635) (lf 3178773))) (node (node (node (lf 86321931657363) (lf 3424597) (lf 86321931657363) (lf 86321931657363)) (lf 131953275027628) (lf 14966972619) (lf 131407411962059)) (node (node (lf 4093878299) (lf 102264782405656) (lf 4093878299) (lf 4093878299)) (lf 66524279119913) (lf 1794139) (lf 7584161873)) (node (node (lf 29139809902627) (lf 1835104) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148511) (lf 69825498701903) (lf 1153061708313116862)) (node (lf 8560118009301034123428) (lf 127007486173379) (lf 127558718603460) (lf 3522851)))) (node (node (node (node (lf 17716936713) (lf 3309873) (lf 17716936713) (lf 17716936713)) (lf 1053937981860438178) (lf 58829979607107) (lf 1071984270166999206)) (node (node (lf 100615985504407) (lf 3539301) (lf 100615985504407) (lf 100615985504407)) (lf 12550824099) (lf 1728595) (lf 8389435437)) (node (node (lf 2080595991) (lf 126455112319016) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 999920078253867162) (lf 1728691)) (node (node (lf 1026919682631073957) (lf 128657491050586) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 4765294659) (lf 17114587295) (lf 3219847))) (node (node (node (lf 1695919) (lf 3440955) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 1053962173398212802) (lf 136904835916005)) (node (node (lf 101715094462601) (lf 3424627) (lf 101715094462601) (lf 101715094462601)) (lf 846776247694688404) (lf 1744981) (lf 110620845065368920025317422)) (node (node (lf 8191210140627843104918) (lf 136351522422836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 68725718556701) (lf 8523833403)) (node (node (lf 127005875314855) (lf 138553766936676) (lf 127005875314855) (lf 127005875314855)) (lf 8338874188302428700867) (lf 6913040483) (lf 3195149))) (node (node (node (lf 12013723795) (lf 3227975) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 7449747535) (lf 136905372803241)) (node (node (lf 120409073885339) (lf 3506557) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530070) (lf 14966907031) (lf 140203773452495)) (node (node (lf 87650737709102135901454371) (lf 116560715481146) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 139103053717709) (lf 1720444884832075870)) (node (node (lf 89464347826474012186542088) (lf 139654889193596) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1026937276964839618) (lf 15504007331) (lf 3227927))) (node (node (node (lf 117108525670547) (lf 3391835) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 16040845519) (lf 130857656139946)) (node (node (lf 6241361941) (lf 123155503644696) (lf 6241361941) (lf 6241361941)) (lf 101717107974313) (lf 50033349713947) (lf 141303419314385)) (node (node (lf 55528894341157) (lf 1966192) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 12913153249393756454942) (lf 141304359002337)) (node (lf 8560118009301034107016) (lf 15637995717) (lf 127558718357668) (lf 3211559)))) (node (node (node (node (lf 630813) (lf 3424565) (lf 630813) (lf 630813)) (lf 4094042157) (lf 120410416455883) (lf 1908841)) (node (node (lf 10671546515) (lf 3457383) (lf 10671546515) (lf 10671546515)) (lf 29140480991253) (lf 6107586627) (lf 69826572574827)) (node (node (lf 6375596055) (lf 138549740404776) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550665754) (lf 1810525) (lf 141303956185273)) (node (node (lf 56628003282983) (lf 139652607492186) (lf 56628003282983) (lf 56628003282983)) (lf 5570617411) (lf 6510321745) (lf 3326211))) (node (node (node (lf 1812111379) (lf 3277117) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 630853) (lf 16175145191)) (node (node (lf 828750302635278484) (lf 3408249) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437260579666835947558) (lf 6241820693) (lf 132507192090831)) (node (node (lf 88521290514584) (lf 1490998) (lf 88521290514584) (lf 88521290514584)) (lf 1548349) (lf 139103322218715) (lf 2072701)) (node (node (lf 127005875364007) (lf 136354877866086) (lf 127005875364007) (lf 127005875364007)) (lf 1459212463857246274) (lf 7181492323) (lf 3326221))) (node (node (node (lf 1220629) (lf 3457359) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 7449731143) (lf 1925227)) (node (node (lf 120409073868947) (lf 3408255) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 14899789974) (lf 8855513644349823500462)) (node (node (lf 15235063971) (lf 126456320278586) (lf 15235063971) (lf 15235063971)) (lf 139100905971869) (lf 9298167940976811344028) (lf 14093884496544365527102)) (node (lf 128104447402149) (lf 179227241070663) (lf 1876069) (lf 3277083))) (node (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (lf 3959873587) (lf 62128917192783) (lf 7584178277)) (node (node (lf 12684861595) (lf 131951596797976) (lf 12684861595) (lf 12684861595)) (lf 136901614297257) (lf 104576584816600607743361050) (lf 1085498367650955440)) (node (node (lf 125905424130211) (lf 119860995244116) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309471) (lf 123710025195679) (lf 141304224751857)) (node (lf 10994736874783114616866) (lf 15637995657) (lf 61029808365607) (lf 3375401))))) (node (node (node (node (node (lf 548883) (lf 3162411) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 114362498449544) (lf 13208364209366475784230)) (node (node (lf 954862087519273109) (lf 3195235) (lf 954862087519273109) (lf 954862087519273109)) (lf 12282405043) (lf 15101206735) (lf 8389484621)) (node (node (lf 12684861589) (lf 100066832859176) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 121510733439179) (lf 1007667)) (node (node (lf 125905692598437) (lf 131955623329876) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833759) (lf 140202833862815) (lf 1157564759124410592))) (node (node (node (lf 13691617436) (lf 3424567) (lf 13691617436) (lf 13691617436)) (lf 11611234469) (lf 120410416439491) (lf 62129454243881)) (node (node (lf 2214797333) (lf 3162479) (lf 2214797333) (lf 2214797333)) (lf 103916265447589) (lf 14295916739) (lf 69826438324327)) (node (node (lf 14966595743) (lf 116560312827956) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 68725718605909) (lf 140754200363192)) (node (node (lf 10846928735012546469922) (lf 136354475212896) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 13624713411) (lf 141302345474257) (lf 3547567))) (node (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 14027432133) (lf 136905372803301)) (node (node (lf 50031738724379) (lf 3539321) (lf 50031738724379) (lf 50031738724379)) (lf 101717107957927) (lf 120960574963908) (lf 140203907735759)) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 139103053766861) (lf 17181941980)) (node (node (lf 1035927981531652258) (lf 138554169589866) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 117111747289283) (lf 106993846205060452603936802) (lf 3293455))) (node (node (node (lf 46732801155093) (lf 3227987) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849705) (lf 14966989007) (lf 61030076801099)) (node (node (lf 1286173) (lf 92369177608216) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 8120967193) (lf 7584211049)) (node (node (lf 15235113123) (lf 139650460008506) (lf 15235113123) (lf 15235113123)) (lf 1135011022027194524) (lf 53332690034767) (lf 140754603065566)) (node (lf 101716705222793) (lf 15503843527) (lf 128108474425509) (lf 3359011)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 1663051) (lf 131407143526567)) (node (node (lf 1252017190694215698) (lf 3391845) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12550856883) (lf 16174948557) (lf 8389533773)) (node (node (lf 1302559) (lf 119858042454056) (lf 1302559) (lf 1302559)) (lf 1116994424628641944) (lf 122610245001371) (lf 1666398938913718322)) (node (node (lf 1026915284316102818) (lf 123159932829786) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1144019321196232862) (lf 140202699612367) (lf 3162371))) (node (node (node (lf 148439304618014) (lf 3211577) (lf 148439304618014) (lf 148439304618014)) (lf 12684992677) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 84122774184073) (lf 3482023) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163571364) (lf 1728659) (lf 69826438324271)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 68725987057741) (lf 8389615675)) (node (node (lf 127004935774371) (lf 128658162139236) (lf 127004935774371) (lf 127004935774371)) (lf 15235342531) (lf 1153045214564843680) (lf 3227913))) (node (node (node (lf 12013707411) (lf 3342661) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 5436465227) (lf 136904835899561)) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (lf 105015642841239) (lf 990909030104334484) (lf 131407411994799)) (node (node (lf 3422871587) (lf 138550679928886) (lf 3422871587) (lf 3422871587)) (lf 11658900734477227884572) (lf 123709890928797) (lf 140754468700348)) (node (node (lf 31339370061861) (lf 139654083887216) (lf 31339370061861) (lf 31339370061861)) (lf 15369609413) (lf 15369789603) (lf 3227925))) (node (node (node (lf 99516071190675) (lf 3227993) (lf 99516071190675) (lf 99516071190675)) (lf 131953275027624) (lf 16040714443) (lf 131407411962027)) (node (node (lf 6241361947) (lf 1245208) (lf 6241361947) (lf 6241361947)) (lf 66524279119897) (lf 52233044189259) (lf 7583965233)) (node (node (lf 55528894275619) (lf 1867876) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705591) (lf 69825498701855) (lf 140203706269886)) (node (lf 8560081976655523119240) (lf 15503777987) (lf 127558718603428) (lf 3178789)))) (node (node (node (node (lf 11342651529) (lf 3309875) (lf 11342651529) (lf 11342651529)) (lf 3020251173) (lf 12175256455500821782594) (lf 1044962122311188646)) (node (node (lf 10671562903) (lf 3359079) (lf 10671562903) (lf 10671562903)) (lf 12550824083) (lf 6107603027) (lf 13429734147099646853164)) (node (node (lf 4228112411) (lf 128654135607336) (lf 4228112411) (lf 4228112411)) (lf 33539064487963) (lf 999920078253801626) (lf 15168323762)) (node (node (lf 1368103) (lf 131956025983066) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 9371954918371161129118) (lf 3227907))) (node (node (node (lf 13825851550) (lf 3522875) (lf 13825851550) (lf 13825851550)) (lf 4228259887) (lf 5436448843) (lf 15638257893)) (node (node (lf 101715631349909) (lf 3539315) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163456660) (lf 5704933397) (lf 110621361578709332567638062)) (node (node (lf 1297054836638056472) (lf 138550545711156) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 855787295844155546) (lf 105180088500219139439820828) (lf 8255266907)) (node (node (lf 100617059360931) (lf 139653278580836) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 7181475939) (lf 3244301))) (node (node (node (lf 12013756563) (lf 3342663) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 5302214727) (lf 16175145129)) (node (node (lf 102815008776339) (lf 3539325) (lf 102815008776339) (lf 102815008776339)) (lf 828762948696850582) (lf 14899888326) (lf 140203773452463)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 139103053717661) (lf 1720444884832075838)) (node (lf 89464347826477860678582280) (lf 1630279) (lf 15772442819) (lf 3162395))) (node (node (node (lf 117110136283283) (lf 3440987) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 8781650092566125297862) (lf 130857655943338)) (node (node (lf 85837127663781805736280084) (lf 125354526933016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974297) (lf 104576584825608357357961290) (lf 141303419314353)) (node (node (lf 10773348923201055662114) (lf 2031736) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216672799) (lf 15101321435) (lf 141304358969585)) (node (lf 1400875) (lf 13356277897) (lf 1892455) (lf 3227943)))) (node (node (node (node (lf 147339658756124) (lf 3473717) (lf 147339658756124) (lf 147339658756124)) (lf 401453) (lf 129206509478091) (lf 62129454243941)) (node (node (lf 12282159251) (lf 3539303) (lf 12282159251) (lf 12282159251)) (lf 11363464596172608782372) (lf 6107586579) (lf 69826572574823)) (node (node (lf 6375858207) (lf 139649252048936) (lf 6375858207) (lf 6375858207)) (lf 94905178115550791936065562) (lf 53332555817045) (lf 17181909224)) (node (node (lf 56628540153895) (lf 125359358771296) (lf 56628540153895) (lf 56628540153895)) (lf 6644359235) (lf 12986944728738600452128) (lf 3350935))) (node (node (node (lf 5570207763) (lf 3211583) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 761933) (lf 132506789404841)) (node (node (lf 828746454143238280) (lf 3424633) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437260579666835947542) (lf 5704818709) (lf 132507192090799)) (node (node (lf 123156108132508) (lf 116560447045686) (lf 123156108132508) (lf 123156108132508)) (lf 33539064504365) (lf 123709890977949) (lf 8389615677)) (node (node (lf 819750800968704162) (lf 138553901154406) (lf 819750800968704162) (lf 819750800968704162)) (lf 1459221259950268482) (lf 6913024067) (lf 3162383))) (node (node (node (lf 29138736029715) (lf 3490127) (lf 29138736029715) (lf 29138736029715)) (lf 1369121227842879528) (lf 7449862223) (lf 7449960491)) (node (node (lf 837756402579759250) (lf 3441023) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813353) (lf 122059885166742) (lf 9372026984762365821102)) (node (node (lf 11476983971) (lf 128655343566906) (lf 11476983971) (lf 11476983971)) (lf 851282596235411612) (lf 9298167940976811278492) (lf 141304358887647)) (node (lf 101716168335497) (lf 13893165251) (lf 7047258211) (lf 3490077))) (node (node (node (lf 117110136348821) (lf 3342687) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 62128917192781) (lf 8389533803)) (node (node (lf 14832345243) (lf 136349643374616) (lf 14832345243) (lf 14832345243)) (lf 136901614297241) (lf 104576584825607806998102042) (lf 1153054011731607728)) (node (node (lf 99517413499043) (lf 123159530176596) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866551) (lf 15101321423) (lf 141304224751841)) (node (lf 10994736881380318609451) (lf 15638077637) (lf 13208364209916567371846) (lf 3408169))))) (node (node (node (node (node (lf 548899) (lf 3195179) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 127556637982856) (lf 128108608643239)) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 16174948559) (lf 8389484589)) (node (node (lf 14832345237) (lf 102265856147496) (lf 14832345237) (lf 14832345237)) (lf 833265998702641304) (lf 121510733439131) (lf 811091)) (node (node (lf 125906229469349) (lf 136353669906516) (lf 125906229469349) (lf 125906229469349)) (lf 860289795624386718) (lf 14967070927) (lf 1157564759124345056))) (node (node (node (lf 385055) (lf 3473719) (lf 385055) (lf 385055)) (lf 12684992683) (lf 129206509461699) (lf 66527500754985)) (node (node (lf 1677893641) (lf 3285391) (lf 1677893641) (lf 1677893641)) (lf 103916265447573) (lf 14295916691) (lf 61030076833871)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 68725718605901) (lf 8523849851)) (node (node (lf 10847144912193109418018) (lf 138553498501216) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 14161584323) (lf 1153045214564942032) (lf 3383707))) (node (node (node (lf 82814444134824463330082835) (lf 3391811) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 14832771277) (lf 16175145189)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (lf 101717107957911) (lf 990909030104334484) (lf 140203907735727)) (node (node (lf 2885984291) (lf 128655075131446) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 139103053766813) (lf 17181941948)) (node (node (lf 1384489) (lf 139653681234026) (lf 1384489) (lf 1384489)) (lf 125907840311491) (lf 15504023779) (lf 3326223))) (node (node (node (lf 46732801187861) (lf 3277139) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833321) (lf 16040730831) (lf 61030076801067)) (node (node (lf 2214830107) (lf 98966247473176) (lf 2214830107) (lf 2214830107)) (lf 66524279136281) (lf 189122443116568) (lf 7584211025)) (node (node (lf 8338730055520019054755) (lf 1736788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564735) (lf 69825498701915) (lf 140754603065534)) (node (lf 128104984289417) (lf 1892551) (lf 125909316706469) (lf 3391779)))) (node (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 50032947060803) (lf 131407143297191)) (node (node (lf 100615582834835) (lf 3424613) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 16175079633) (lf 8389533741)) (node (node (lf 4228128799) (lf 123156577386536) (lf 4228128799) (lf 4228128799)) (lf 1116994424494424216) (lf 120410684874907) (lf 1859795)) (node (node (lf 1026919682362613922) (lf 125358956118106) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1144019320927797406) (lf 140202699612319) (lf 3187075))) (node (node (node (lf 1433759) (lf 3359035) (lf 1433759) (lf 1433759)) (lf 846773498580123812) (lf 1053955576194228418) (lf 66528037642281)) (node (node (lf 101715094462613) (lf 3359091) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 14698569923) (lf 69826438291535)) (node (node (lf 14966579351) (lf 128654940913716) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 68725987057693) (lf 8523833451)) (node (node (lf 100617059377319) (lf 131956697071716) (lf 100617059377319) (lf 100617059377319)) (lf 14161633475) (lf 1153045214430625952) (lf 3293449))) (node (node (node (lf 14161191059) (lf 3162439) (lf 14161191059) (lf 14161191059)) (lf 16040452267) (lf 5436465223) (lf 15638241449)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (lf 105015642742935) (lf 120960574849172) (lf 140203773485263)) (node (node (lf 6644097059) (lf 139650191573046) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 139103322218701) (lf 2089087)) (node (node (lf 89462576903014139050622984) (lf 138555109113976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15369674949) (lf 15772475619) (lf 3277077))) (node (node (node (lf 117108257235091) (lf 3293529) (lf 117108257235091) (lf 117108257235091)) (lf 131953275011240) (lf 14966972615) (lf 129207851638955)) (node (node (lf 2214830101) (lf 116558433779736) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 52233044189211) (lf 13577312605488242360368)) (node (node (lf 29140078370853) (lf 1884262) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 69825364451407) (lf 141304359002361)) (node (lf 8560118005452542083208) (lf 15503843527) (lf 1044961022799544484) (lf 3227941)))) (node (node (node (node (lf 11275534473) (lf 3375413) (lf 11275534473) (lf 11275534473)) (lf 4094009387) (lf 12175328513094859710530) (lf 1071984270166769830)) (node (node (lf 12282175639) (lf 3408231) (lf 12282175639) (lf 12282175639)) (lf 6863008549520194945170) (lf 5704933443) (lf 1957999)) (node (node (lf 6375596059) (lf 131952670539816) (lf 6375596059) (lf 6375596059)) (lf 34638576115755) (lf 990912328639266970) (lf 2039929)) (node (node (lf 30239321546787) (lf 136354072559706) (lf 30239321546787) (lf 30239321546787)) (lf 5570601027) (lf 1843297) (lf 3260675))) (node (node (node (lf 1204243) (lf 3178813) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 630859) (lf 128108608659625)) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (lf 1499191) (lf 51132995624981) (lf 132507192090855)) (node (node (lf 123705863954585) (lf 139650057355316) (lf 123705863954585) (lf 123705863954585)) (lf 846779546229620890) (lf 123709890978005) (lf 8255266875)) (node (node (lf 127005338427555) (lf 128658296356966) (lf 127005338427555) (lf 127005338427555)) (lf 55531042021443) (lf 6778806339) (lf 3260685))) (node (node (node (lf 14161240211) (lf 3195211) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715651750) (lf 7449731147) (lf 16712016041)) (node (node (lf 120407194820755) (lf 3359103) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 14899888278) (lf 9372026984762366017742)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 9298167940976811344076) (lf 1720444884831944766)) (node (lf 89464347826477860678565896) (lf 179225630400578) (lf 15772442787) (lf 3195163))) (node (node (node (lf 99516339658901) (lf 3277149) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 1712209) (lf 129207784521898)) (node (node (lf 10805813403) (lf 126454038577176) (lf 10805813403) (lf 10805813403)) (lf 136901614297269) (lf 104576584825608357357961242) (lf 1153054011731804368)) (node (node (lf 95119098552483) (lf 2064508) (lf 95119098552483) (lf 95119098552483)) (lf 11732412989545260630046) (lf 123710025195727) (lf 141304358969569)) (node (lf 58827831894059) (lf 15638077639) (lf 61029942616163) (lf 3309863)))) (node (node (node (node (lf 1417373) (lf 3522869) (lf 1417373) (lf 1417373)) (lf 368677) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 12282224791) (lf 3391851) (lf 12282224791) (lf 12282224791)) (lf 11363464596172608782356) (lf 12470404363979179180050) (lf 62129856897071)) (node (node (lf 10805829787) (lf 100067638165556) (lf 10805829787) (lf 10805829787)) (lf 94905178124557991190806554) (lf 53332555817037) (lf 17181909176)) (node (node (lf 56628003266595) (lf 126458870415456) (lf 56628003266595) (lf 56628003266595)) (lf 6644392003) (lf 123710025212113) (lf 3416479))) (node (node (node (lf 1812127763) (lf 3277119) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 14027432139) (lf 16712016103)) (node (node (lf 828750302635278472) (lf 3449251) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437233557518980268054) (lf 12544200348022960848916) (lf 140203907735783)) (node (node (lf 123156108132504) (lf 119858981978166) (lf 123156108132504) (lf 123156108132504)) (lf 33539064504349) (lf 121510733455565) (lf 8389369917)) (node (node (lf 1035923583082487970) (lf 139653412798566) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 13758931139) (lf 6913024035) (lf 3211535))) (node (node (node (lf 29139004465171) (lf 3178833) (lf 29139004465171) (lf 29139004465171)) (lf 1369155862660497452) (lf 100949364644900102929465414) (lf 7181459531)) (node (node (lf 981871590655615122) (lf 3473791) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 8120967253) (lf 9372026984762097385646)) (node (node (lf 12013854883) (lf 131953878499386) (lf 12013854883) (lf 12013854883)) (lf 1135011022429913260) (lf 9298154428528259072156) (lf 141304358887615)) (node (lf 128105521160359) (lf 1630403) (lf 6778806309) (lf 3178785))) (node (node (node (lf 810733705035423890) (lf 3490145) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959840803) (lf 1513262256791076940) (lf 8389484645)) (node (node (lf 10805813397) (lf 138548666662936) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 122610379350227) (lf 9445818464106941382832)) (node (node (lf 125905692565667) (lf 125358553464916) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 17114603743) (lf 141304224686305)) (node (lf 102816082665643) (lf 14027366537) (lf 13208364209916567371814) (lf 3424553))))) (node (node (node (node (node (lf 141841429446674) (lf 3244331) (lf 141841429446674) (lf 141841429446674)) (lf 102816082649251) (lf 127557309087880) (lf 131407277777095)) (node (node (lf 30238247673875) (lf 3342691) (lf 30238247673875) (lf 30238247673875)) (lf 12148170915) (lf 132506252353743) (lf 8389533797)) (node (node (lf 14832607389) (lf 1376296) (lf 14832607389) (lf 14832607389)) (lf 1116994424628740264) (lf 121510733373595) (lf 811059)) (node (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196298414) (lf 17114587355) (lf 1157564758855909600))) (node (node (node (lf 647199) (lf 3522871) (lf 647199) (lf 647199)) (lf 11879686309) (lf 129207314800843) (lf 66528037642341)) (node (node (lf 3825410069) (lf 3309935) (lf 3825410069) (lf 3825410069)) (lf 101716973625493) (lf 1794259) (lf 61030076833839)) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 68725718605853) (lf 8389615723)) (node (node (lf 96218610196643) (lf 139653010145376) (lf 96218610196643) (lf 96218610196643)) (lf 15235326147) (lf 1013431976714698912) (lf 3178761))) (node (node (node (lf 10134659219) (lf 3195205) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 14832738501) (lf 132506789388457)) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091751) (lf 120960574963860) (lf 140203773485287)) (node (node (lf 6644080675) (lf 131953610063926) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 123709890928845) (lf 140754468700348)) (node (node (lf 31338833174565) (lf 136355548954736) (lf 31338833174565) (lf 31338833174565)) (lf 125908377182403) (lf 15772459235) (lf 3490067))) (node (node (node (lf 10182981046451145187346) (lf 3391829) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 97318457409704) (lf 13893198023) (lf 109412288176132714901618730)) (node (node (lf 1946378261) (lf 100065759117336) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 1549304248956256280) (lf 7584210993)) (node (node (lf 1351717) (lf 1785946) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 53332690034719) (lf 140754602934462)) (node (lf 6789194545579406164104) (lf 13893165251) (lf 128108474179749) (lf 3457315)))) (node (node (node (node (lf 13020446866) (lf 3211569) (lf 13020446866) (lf 13020446866)) (lf 837765199746654370) (lf 50033081278531) (lf 1071984270166999238)) (node (node (lf 10268893331) (lf 3457381) (lf 10268893331) (lf 10268893331)) (lf 12282388627) (lf 1080987069898670284) (lf 8389435469)) (node (node (lf 6375612447) (lf 125355600674856) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 999920078253867210) (lf 1859763)) (node (node (lf 1026919682631049378) (lf 126458467762266) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1597507) (lf 17114587343) (lf 3195139))) (node (node (node (lf 1695903) (lf 3391803) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 1053962173398221003) (lf 132506789404901)) (node (node (lf 101715631349911) (lf 3391859) (lf 101715631349911) (lf 101715631349911)) (lf 828761849185206420) (lf 14698569875) (lf 69826438291503)) (node (node (lf 14966841503) (lf 131953475846196) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 68725718556749) (lf 8523833435)) (node (node (lf 127005338443943) (lf 136354743648356) (lf 127005338443943) (lf 127005338443943)) (lf 15235375299) (lf 1859683) (lf 3178765))) (node (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 6376005711) (lf 16712081641)) (node (node (lf 120407060603027) (lf 3441021) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552530086) (lf 14967005335) (lf 140203773485231)) (node (node (lf 6644129827) (lf 1523770) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 139103322218653) (lf 69826438225983)) (node (node (lf 89464347826477860678582308) (lf 139654620758136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125908377247941) (lf 15504007363) (lf 3211543))) (node (node (node (lf 99516339626131) (lf 3359067) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 16040714439) (lf 130857656139978)) (node (node (lf 4093878293) (lf 119856968712216) (lf 4093878293) (lf 4093878293)) (lf 11511308765289750265880) (lf 51133398278171) (lf 141303419363561)) (node (node (lf 55528894308389) (lf 1917034) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 69825364451359) (lf 141304359002353)) (node (lf 8560118009301034123400) (lf 14027382981) (lf 125909249589412) (lf 3309861)))) (node (node (node (node (lf 368669) (lf 3391797) (lf 368669) (lf 368669)) (lf 368683) (lf 113813212455107) (lf 1071983720075411622)) (node (node (lf 100615985488019) (lf 3424615) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 5704933395) (lf 62129856929895)) (node (node (lf 4228112407) (lf 136350717116456) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665770) (lf 999919527894007962) (lf 206716307046456)) (node (node (lf 56627600613411) (lf 138553095848026) (lf 56627600613411) (lf 56627600613411)) (lf 5033746499) (lf 6510338141) (lf 3293443))) (node (node (node (lf 1543675923) (lf 3195197) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 663629) (lf 136905372803303)) (node (node (lf 720660063086346376) (lf 3375481) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638307680295) (lf 46734814781461) (lf 140203907735787)) (node (node (lf 123705863938201) (lf 102266795671606) (lf 123705863938201) (lf 123705863938201)) (lf 855786745484361882) (lf 123709890977997) (lf 8255135803)) (node (node (lf 127005875298467) (lf 131956831289446) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 6778806307) (lf 3293453))) (node (node (node (lf 7748434236364146507923) (lf 3342667) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 6375989319) (lf 9150666052579048063144)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (lf 855784546461073558) (lf 14094483606) (lf 9372026984762366017710)) (node (node (lf 12013838499) (lf 125356808634426) (lf 12013838499) (lf 12013838499)) (lf 139100905971885) (lf 8265136760400524181660) (lf 1720444884026638398)) (node (lf 92919941079177) (lf 179227241013314) (lf 8634112179769926238370) (lf 3244315))) (node (node (node (lf 117108525703317) (lf 3211615) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 53331750412365) (lf 1071985919098699946)) (node (node (lf 10537361557) (lf 128653061865496) (lf 10537361557) (lf 10537361557)) (lf 101717107875993) (lf 104576584825608357357895706) (lf 1153054011731804336)) (node (node (lf 99517145063587) (lf 2080894) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 140202833862875) (lf 141304358904033)) (node (lf 58827831861283) (lf 14027382921) (lf 61029942616103) (lf 3326247)))) (node (node (node (node (lf 1679517) (lf 3359031) (lf 1679517) (lf 1679517)) (lf 499757) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 819742003801809042) (lf 3309933) (lf 819742003801809042) (lf 819742003801809042)) (lf 11363446580124630417428) (lf 1745107) (lf 69826572574799)) (node (node (lf 10805829783) (lf 102266661453876) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 68725987057755) (lf 16712007864)) (node (node (lf 56628540137507) (lf 128657893703776) (lf 56628540137507) (lf 56628540137507)) (lf 97322144410151951708749891) (lf 141302345490653) (lf 3449251))) (node (node (node (lf 5570224147) (lf 3309887) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 13758980293) (lf 136904835915945)) (node (node (lf 828750302635262088) (lf 3473785) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835849238) (lf 121510330785941) (lf 132507192058063)) (node (node (lf 123156108116120) (lf 123157516910646) (lf 123156108116120) (lf 123156108116120)) (lf 68723570860085) (lf 139103053766869) (lf 1711436586065559612)) (node (node (lf 1035927981128999074) (lf 131957099724906) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14295802051) (lf 7181459523) (lf 3244303))) (node (node (node (lf 46732801122323) (lf 3211601) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 14027448523) (lf 7181459499)) (node (node (lf 981886983952629915) (lf 3506559) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136309) (lf 6510256153) (lf 9372022478413690945710)) (node (node (lf 15235080355) (lf 136351925076026) (lf 15235080355) (lf 15235080355)) (lf 1135011022429913244) (lf 9298167940976408625308) (lf 141304358756543)) (node (lf 101716168319113) (lf 15503777987) (lf 13134550210374361710628) (lf 3211553))) (node (node (node (lf 954848893111279762) (lf 3514795) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959840787) (lf 1513271052884099148) (lf 7181475917)) (node (node (lf 12684894365) (lf 139648178307096) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 122610379350219) (lf 1153054011328954544)) (node (node (lf 125906229436579) (lf 126458065109076) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 15101321375) (lf 141303956250849)) (node (lf 129204361732267) (lf 15637979273) (lf 13208337187768711561254) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1e00580d917092f16215866e97871c442148517065a28525e0c70f0cdd2efe2e285ea977b1cac19f873e97771b743374bb9850a0cc25dbcb370e7d2ed632787849767025417d80bc97631a5c2dc85fa94cf17545334baf86ca1d92512c05914492eb659a829a975701cc1584ba9812a2a025d3c30700f20c2a5d2c16f0bbd19ae3358336971b1cb45c64a8987aa2a240154ba387ca18f42034ba180c60a7a5cfc19b0bf92e760cd870b0bfa1e763ce88ae97370ae45ccc8db104722f44114b9791b6225e45e8896972b18f438d44bb902a222414f84bb0bbd2e4e04a80bc9723002400585d6971f17143894b8d8d321d425c5c3390e912e260db8616970f06dc3094b85885a145a5c1c76f0e892e063b7874296ff175c3894b7d8d4617ea5bdc6a30bf92de63be874a96ef282c15d4b7586720aaa5b9c76d0e8528de29f87428f1f231c3c747918f220ed451b4a1f943e00aa5b8c2710575104e333843508252dbe030829c8f5f1904307478d8f5e006a3c5c78d0f152b46031829c914f129c56846b180561ac43e18879114d0d7e1d1843f07a10d761af801d06b92db6250851096d7014404f4b69836a184a5b3c4a7093e15725b2c6c1036a18425b1c54d0e852d86536842a96970fb45a54b5f801a0fac30786130d8206ea5aec44707a11bf636086fc945b1514516481d8e5a1d423d1c81d0f461c5a5adc17916b3172c2f54b578e1a17aa5aac1a703d92d4e0d482d296a31c441684b4f8af62d361f084d896971afc3074b49878e17a25a3c17f0bd52d161158022968702ec26483f309ad2d0600980ba967f0c0438e4b3d8b9a183a59dc2d90e392ce616c871e966f2a744644b3586721d1241ec02b06ea1f04452883c955706145554837918e20da599c3570e892cc62e38712965f06143238b2d8b8e17aa228c44f08a11f162a487428f471e8c461479b80561e6c3e24b2b867e0c62594c70f0ce12c9e06c851695f3129c57c4b258d5a1d42591c271053d2c8617a871e963f0d443a44b1d81b20cda400c7a310011ff645e87fc96372a744444b19825e093c1c54b1785f22c5632a871e91ab27d439f47a591aa1e9444485de9627008c1e785ee93eb27d440c4b118d362c3e2d885fa961b16c42ff4b0b8b621a6c30d85fc96130a2c1bd8330960f163c582c6d10ec52c0e2e28b0187ca183a57fc24f00652bf631b871a95f70bd438e445188a21d4241ac8350695205e466881695f315cc26a4af78ca61bfa57ac3e509ad222e466888a9543279c34d8aa095e7193c38d4af187ca1362301c6a30c0522ee1e484c28f3f1e7c45d4aef8bee1c5a3e9c8c50fa52bb632a8aa495d704bc1c64ae98eaa116c3a94ae7805603243de87d5918e1f52572ca9f0ea92b8e34f875095c30d441984adf830a2b7632685ea95b722fc52685fc95b31df43a14ad7879e008a3ffc28305ea0b423d0c7a10ffd2b563b8874295a71c2c40a88d711592b462c284270a2d2b3e2b98510959b0f0c2614acb8f4a23543a84ac98d7a1d92563c3eb09b52b1639f8ac39172232e46688ca95831dcc38d4abf903e20523cec79d11292af62b287549577158426a4ab9891a16aa55bc49f0afa135255ac58909b52ace1a88744956306142f54aaf894214d42884aad8f462072555c6470bd52aa645c88cd102e0a7a553c28305e20b4a433c8cd10cd2a9617f871e95470f342f84aa18ea62a7e45b8a9d91ae235254dc893116d2a662c384da952f147c39f47f3916a1fca54ac317105b1e944164a9387ca2a02548c645079a1022547c6310e352a362bf85aa95170f943094a898f7e214645a8850950f16e43854a858b8a2772541c3d30bf52a0624f84d694a3294440b4a7f85060bd41694a7d8c6e29ee3bf871a94f30f9431e86130e1a135a53bc7d9101322944044a7584e60cfc14d4a7384e20b6c0cd829f0bfe2054449c8d7112529c6223802294df041c2ad84410ce929b6220874294d7127c26a4a6988de298a533c20d0ced29960d5863f0c25298e129803294c316cc333474786421d1a52fc7110646144252ec1fd0665296e1bf8a5986fa00ca52bc5cb0e252956361876f0ec5294e4458a51919a22e2527c825149b22ac44c4a4b9462145a524c37f0b221daa523c10706612916198812f0a21290e06c8510911f1e844474a4183360ae251fc3d309a528f62c68a3b8b1600ca51cc5cd0e2528de3c78006946b195438d4a338bde17a43258188946312bc517c4ad001d28b62a1802294570d541a9802294530a44513c293001d28961d984c8944710840114a218d9e1b340194a1f8f7a287600d8a1b8f221ec250cc6970bf9285e33c899e8f171e2c0034a158ba610a433a4a138ba628462ea800e941f001c00d878b118a1eba506c2b9141722dc40fc8d7103d21763dd88c510b928261a98748940f109c2c5850e940b1c3c4f24a0386d61d4a500c3e509a50f6e1ed89ff88460ec24fec19f034227ee003802b0f1e231c3de49f98f7a00aa4fbc687134127d63cf88ce93e70e9c1d1866e93e30bdc05e49ef895227b6255800e93d706ac30949e9812a135a4f3c6210e2d27960d8861293c70f1c2f749e18c4e1c5a4efc073099127761e685e893b701e426449d992fe18844c149d792720b7c49049d593aa26bc4dc861b138d27564ea89a90c4226b24eac61d0c4e26da4e9c0f70045) (ReplayFast.packedGroup 6 0x4ca670c90705d22482480c90105c60ba448e490192020b7c4814cdf996e3376398872f12a5336e3988cb699b309e415c4cd783fe19ca66ac9a30a3e2652669c58f19a316440194ccf88c611b42034ccd801e0eac26b4ccb920e18a44b8447b88f611e450f4cc99992240c17688e699930b9417188e2998f251433e8940998b09341288164998706d430b4cc1935e19f44e04cbf841a19c265ec4690cdd32ee395872712b52dee2dc8b7a996f32dc4a74cb986d624e265bccaf127132d66578947171a2512659c12901b532c64e2867d13652c4658889bf0cfa26b2657c36b0ea932b62ea8cab850e1c4a654c72b0e4a258a653c4a30ba61c4a612c3bf08052f162e7860e96bf18a431689ae96a30a1c389815905552d0e15682b3050e062a588c67b0d0e26aa46bc687135d23364cd84e311e5231e0068161085619da462c8b50ab6130a45ec3c7001d22d62648105098522ce14484a50e2522c604d82d0915b1ca4395895291570884338488180120a2444048a5977a1a1c494486b8b8e21ac33885ef10db055443648878c5a1c5a442c16f14e9186e30d8910910713fc337488180e621fe15782ad0456062a43cc63d0e3d21c638f849f012a2d445a1486f88520ec2436c223031121ae4f985c7079e2f12432c5cf16bd210630d8b1084d30904134401b9082006a003c841000d1fde42087f6805721e4015479790f21e5a431c87910d91eb643c87ac8f6b22943da4799914a1e623cac8a50f291f6e45a87da8f2722d43c9485b916a21aa3f6c8b50fd91f4645a87d08f9722d43e547ab916a1eaa2e1c8c70b8521564638854900b231c40247e7918a1f9a401c8c51005204e45e881290b32334612439f919a0e7a3e1c8cd0f8521164668870905f233441747e991ae1fa23dcc8d70f71210e46b886e8f83210c3e04833908620ca3e3c87f0f8d03ce43f80f2808b21fc022445d915611720a8c8ab02a11c2e459870a902722c438547e9915a1c2a2e1c8830b851f9e44085c28fcb221c2e147e3910a170a24ec86509391f6e431849c88bb216422e47c790b611721cfc845073d0a06409828082a31f9c0a847c38fca05423e0c7e902a11ee63f1815081e71f6c07940458f8e0112015c7c300551ed63e0802a80371ee400d47b38f66006a3ccc7b50035001e3cc80068f2f1e5c00347958f2a001a3c9c793000d2fce2578bf2978f12bc5e34c298b6230a2301c5b90c0530ce1468c3295c30a145704b658ba22d925b4c5d116d1280e3988a0294cb17445324ca58e4a1d4a651c6490e3d304621f8c1084d308841344ca1820e157c64fc02106c53276213850e993716142874c9987da185a543c6c9192d22be46688af150d325e213866e992b17145a54c93884e1734364866e9923004c2034c8f884e11ca646c4a709a5322e1f284009913311c4c14c8788e211bc26d4819917a2062642c1830bd52276466889c8f7b186438f47b18e4a31e4354802b0f7a231c3d886850d06006a641c3c107613206094833098ff081419747bb8f7600aa63ec4470bdd31ee2be876698f314b463bc3470e7d31d611f823d057131ce2b5875480c301841a3829c98e303c414e47b7803621e43db4c6f8a3e25e261dcc3b12f931b61d4866e98d7192c38f4b038cf6261a3c7c78f000d286e581897e84b7096c00d8a1b101d0e661cc83d498d32ca41974849916a212259ec3e51679319e105832e908f231c4234c6582ba056c1974c638b923142630c223065d317e33e898098bb190438f4c5b833e16f42fe4c59879617c242ec6a30ea111fe23f885d0055315e106832e98ab0f7426b4c53850a0cba628c3c10bd12fa61498be8989f0f742694c4d8b0e1daa625c4a70e25312633c8980988f19ec4c04c45930630f44c34c43890a1be2620c3cb0bd130fe2e68670909b23144264c3d8d0e25f261dc687130530e60d882ce986f09e41b58318986b280c49c4c33836e0b5a1c4c12b025e29aa1c3c389005a0e1a5c3c5d1170d2fd6381870717ea1d4a618ca51053530be2a98551004507862a6854f0045077e0f081df081130b600f802106b52d4617d809516a202f41fc8c2d0e392d4607e813b024604845a884d4985b135c26c871105a20b4c3af8b18985704bc1c54c298c3a1c5c54d85fe984f0abc155810300fd3096457870a984704ac26a4c218ee62bca57ec77315f9307e362837d0ec9307632185f09837091437d4c1984e609c449b4c17893e131a60ac3830b221d9a1d6c5110a260eb42164c138b6216cc4da479d8e161e742fd47bb918a1eea608c3a30859303e3c48762914723144514c0d84e60a6a605c76d0ec5302615385ec980f140c3894c05841a19d2434c8bd10d1300e214866e911b22f44464bf597ea2372600c3050e3d2ffe3368516976b1c745da871e97fb1bbc3374bfb8b721a8c5cf4bf990460aea413c843104d2fde2e385e897eb29342fd4bf38016013c5c24bf18e5a1d4a5f7c66d066d2fb602980da97d70a2c3894be9809e0cc25f3c16f053d2f9654f875097c70a543894899917e22ac44c85fb07a62f325f0c61b16222e5c3aa4bdf972e1d425eec2830e252f6e1b282ce97b30a145984bd782ae17ba5eac8dd0dda22a645588a897a70a143894bd185121c4a5e7c64513b92f3624f84d28f7f1efc0154bcb8b8a18bc2f4487d90fe21f25e4c49f1401)) (q (ReplayFast.packedGroup 6 0x360633281f89a73019415047d58ad215ac2b08d390a522ef4467881909d20cfc26e84df094e23ec4fc87d51b3a0b6c6c04d9d84e635c414e805f019135e61878151195236744b4836b1b4635e44814da39b460b9c6d04da38a522ef4467881904e60cfc14e80631b4333ec65c4d9f99f6239a6cecd9d1a7224326cec36d06d60dbc2748d7b127e268c1748d9b0e2e138431284a711e2362c4ce4d9b85d209cc19f88b9116e232c40b882f177a35546068d71053a10ec0b4805f096a1e343d987930fd21f4c40185bf019236660fc831a9b2f129c44c415182a224826cac92f0d3624aa472c4df11c9364e31c8b008f2336443f485df04fa1e426c8c5b70b6a1e3a0a8c15112d121ee3cd887b0ae105460a889749abb125424b878e8bdb0ecc2f64d178336345c3a94c3f82b6083a55dc82111b20aec3aa8085157505466ae8151187e1cc44bb4d8f80ca017c3c687b30f161eac0cb801103a130fe61f89769b1b0a34147800e9b17025457a4d8985d225ca6c3c4a71b06136c6c2c5850065360e1f68032846b08d411e81ce987f30fc6bd4ced857631d4676808a9b0322644a44d7b89ba25ca61fc907187e35de16d82e71af530fe6bb830f0d2a1d143a1854506b608a41128d810d2a25c434c869b12de30fc4b64d818c9e1bda6bfc4df11d534164b58d4b0c8634126bec96f0d3225c26bbcd771a8e35f26bbcd771afb30d46bcc4df19f535de4838d790ad215ac46d88191ae22364417816d02d209cc2748d7d06da1efc4fc874506720a7402f8d6b1aee1e4a6bec8db103235c446c882f104609cc274874506720a7418c805f00c603243eb87d101160aec6bdccfb127135e6483875111b6206413987450672303414e816f00c635326bbc4950b7e204a6bac00f1ae7175410186709ae309cc19e8065053935be14e80e7063135b627188fc9ad71f5440281f9063600e40644d6990da19c26b3c5c70bdd35962e2862f0bd5358e33c89c68f4705bc31587a31819358640c829d1abf01642634d5d82a225d451b896495cf08e45734d0f8072343a6adc469182105460a889209ab31ad4307415182a225a26abc6310bd105460a889768897137c47f415182a2241c6a9844a9aab0ba4693c2731a4d354e26e8964896f0a7c38284b70bbd354638b86190c561894316897d12fe260c2e283e516021b0430985e90bd60f040a9800f037612ac536c28f0e25112e4ba8cef0896350c5364d498d36280a536ca6d12e5337e26b84d507d60f9c2c9802d037929b6187896509be33ec66f444b91be21f446c884511b609cc1878d49130a2654249851b0aca204c26f84f509e616bc06180c7018a102c00389af0cba270453687450e8619d40838225049a155c107844702aa17ba003c39d0b6616dc3c780070fbe215c099859b0866112c20a4d499a8635226a7c495092e1e2a6a4cd4912ca137c6a6c71b19f6352c68d89389a9725ac318896c9a932cec0b78d4791b6351640c8b35181934e626e8916975b137c471415192d20544490431189361e4a0a8c97702a233bc4838d3912d6350c0b782e904e618ac38b88b9102e0a6c45b8a9d093e1d541888bad132e205c14f8059108a131c2b385190e0a13d25d6c16f05d2205c5d64d3f82de16c42b34d3992d6350c69c8d3e9a8715944b34d3f99de34fc4b98d41972a25b269fc9730b6217cc0b78273093e1c6c38e82d90ace23643278d209a7b17346974d3b8cf2245269cc6190e3625ca695c71d12e5348e0b78566944b1c5c45c85679116205c2ef8a25053d05466778d111a5615842b389a7134a24344c589a3124e348c174856d0ade267c5e481511339249624f8899812a13522b3cd2b0ac234442b38565121624944cb899505d2348c4c88bc9131e189435185b911321c5a2b3cd2b0ac2344467789cf123627444cc89351a460ba42b18567138a2f244de81518c4a1c5c45c8151117d34de2df8d33893221620a8ca4d04e616e442c849b093234b42fe86a70f7e1e4c0fb816902a134b60cc819713f534ae6888d2b13a224d469689cf12360ba44de86250e2e22e440b8273093e0f342648059166a0a72696c5c50c6634ba5f2cbe50e2d34ae6888cef1a5624cc48c89cd05d234b44dd86250e2e22dc54e87510d361a8c4e489c31a63171c5e74d2d99de17143198d3111b61e7c38b862d13922f245498b4b1a5934ae695849f079a130c61785f104561d12695cd2b1a66236c3cf89730c3234d667087169a6717cc67786451a4134ae695896d0b8a34ba698c5c50ea21a545804d2f97922a4c58084711a5b04b42c94d2b8c6625b2694c09505a1349e19d816d0535348e6918c2f0e85349624d8499018a27ea691c5c70e8a08ac11285ef0ce219d41e3846b16c133e660b805919f20a72690cd070ea129b62e3866f0e861d145368d1f820e155a68ec1530bd5346e657836b05b634660cd8d179732336268ac6430bd5344e1b58a409a23192438d4d0f8192019c3e587d69a1b0dac15d4d0b8b721a8c42c88d90ea1342632485e89a0f25b4682c69b12e1340e2e286310c1d340631985e899ff0dbc1b68a1e99fb1c3c1684ce984f233a267dc71d05f623aa67cc3390e9533de17d871c99eb031c5074cf384e62162678c679139133be3988737133133b63e887be99d732bc674c85911b1339e28c874299cb16c442c4ce38fbe) (q (ReplayFast.packedGroup 6 0x1a6c4c1447f86da0dbc139833f0a522ef446788c911a220644218a9d10fa30346b88d27053a22140b4806308fe1594249875109e6204c22a8663073a1f7420a801b10ad1f76219859b02661eec3ee487585f6328a23fc0630a522ef4464882d08fe35323fbc33f0fee25e44c2851f0aca1e8c5de897d119e23243cf8a9d0e2e1d4430c86250d2a286a3fbc36d06de09cc19f8529177a137446788c9132a20644218a9d0aca124c606829d0ea213cc409816900be11541ce89fa80bb01744bb4111822200f406447f1853a01645de8519098d19962d8861f0bbd16fe08987da8b2f00e401d831b10b208dc228405d80ba25a2299c273067e2ef421d85bf096603ac0788319053a206441844b38a661e6443a405d896613a40a8830f19520174332859705b233843f2c71d122d053648082eb029a238a2cbc273067e17e42cb875511b6236440c88cb105e303414e8bbd06320c5c1098145007214ac3d987b70f321fb440587d902e6032433e802503f1165e2fc8273067e15ac2b48597119e232440c882d153a0a7418c83170ea600e45734665861e32a433282d905d234aa332c965094213a4139833f0bf219943efc273067e2ef428c85970eaa358446d45f984e60cfc2fc4665919e232440c882d153a0a7418c8755007215ac06487d70f96170c03345978b2e2ef22fccc79119e232440c882d1add018663c89f500c1170e2b4856b04e60cfc2e188cf119220644168a9d053a0c6418b875300b62b9a2e1c5690ad609cc19f8bbd0a5616fc50e87b713f2227c2e1875311b6236440c882f0fb60c622e1c273067e1aac11c86a1062e1a4c4188819110916fe1398a9480bb241c259830f02a232a402e82d90e3a05441878ca90966017417382e905b20dac1b28985129223ec0a685bf11922a743a885c3094216644a445db9abe0a822e1c695124a025454082d10e1e0a341478883001e27041f586a3137116fe4c2836b129223ec2508365177a14642cc416d82da0a822ccc09505a22a04146828f09860e84007414d8ac2249202ec05d06da0dbc2748273067e053440c8c0d1a4e0a740b480591b42018405189650942131c28c8bbd11922344416887d08fe11ee2cd847b0b3105362748831119e236c0a68bbd103620542cb87a10ea213a410d869f0b332bcc4b8447f86da0dbc139833f0ad21662228c65f03f1086e1b6836f0f6a27e43ec8bbd0a560cfc63c836d06de09cc50e87b102da085c348821b06360324021800100061fa42e185f50bf2073a1ebc93b1b2e23b20a6c8cf0bb5017619f8273029a233c40c829d00b230340b48167110a349c468887d11922a74416879f06da0dac1b784e90cca1c5c1eb86250c5a0064296805d01da039c18d85bf0b36114423f45bf8f3e1c5c30c84e30ac215a401587bf10161e4c0fc85bf102612443ef87e5124a2f2447a47e592822efc4a147df927622644764665930a26bc2508477879a13221ebc33f119e2064606816904e60a7469388d110fa232454e882d06da0dbc1eb852b0b2e1f6c50e878d0ea20c6c4fc88030d5207e21ebc4e306da0dbc1eb8a1d0fbe27e4099856908a2166a1ebc4e306da0dbc139833f07ae1d4433284770d52166c6b58ce28ccb1ed44fc87cd1ad6019c01d80391026199418d43d786da0dbc139833f0ad20f5c4fc459993f228741ebc6831ad505361b6836f04e60cfc5de8c790a3214ac0a688190f3e3034693829d110a05a450e87b70f32016442787cd0b2e16643f184e300ce000c01d881307ae27e23f1c9850f8f128426343d78e2e18941eb87e30f6219743a887c711bd05360a688db177a31e41b6836f0a5614642718597130a1d44253849d0d2a26bc46b8cc10d22271c50e89f9164a26e43d6c5cd1b25176e46d8831177a14ac63c836d06de09cc19f8c0d1a4e1f6c0b48a1d0f6e0c6c4fc880b0ad207e43d88750893b0f3426141cd878e130a0a6c8db10622ef4295833f18f20db41b784e904e612742cb87510f62053418d8217143a1edc4fc880b113e1a7c0fc8693029e2b4c442414d8ea20db41b5836f04e60cfc3ed881b102a1e843f485db02da1a4410d814d0192000400187f1164a1f8c3f287ad0fee06940e647f180561efc3f187ab0bf207320a6c7d70fb21eac3f987b5164a07340a681a48bb728743db87990fe2203c4fc889f0fb22c9434f80c904ba1a4c000816f0bb606940e747db84e6349c14e879900721f64064449d91b620c45de852b067e31e41b6836f04e6165c3a887b10fb60c6c10b87b70f32202c0fc8001000a12723edc36d06d60dbc02180c90fae1f643d587f30fb61ed43cc8005164a05b4693821b034a206c3d081cd80220732259c97702a20c3c6548d79096625a26cfc273119e232440c8813105a0c6418b814f0cca07e400b816d0192017c1504d9d84e60cfc3ea8ae911b6236440c88cb105e35c46938bbd063214bc6ce87d30f191f56139833f0f6a1eec3ec87d5177a14bc298878d152b349c10b8a9510291f5613988cf119220644168d9d06311c863608032896713a4139833f0a522ef446788c9103220b454e8319062e1d4c3aa82390ac215ac2b487d509be12cc3da84a70fb2134c6ce83e505b22444390869b0c9e2452259c8cf09d20cfc25982db1b3e20266cb8938896708e440c8273181a349c14e8d9d02d212cc3ec88131012) (ReplayFast.packedGroup 6 0x16c43448841053e177c1c88d8e886725c421985610e6223ac6cb8c350d361e72219c73104e610cc3aa4ae78c9217c2438c4df12c91e764b684a7140110ce3988cb912ca10cc2b085690e9e198c25384d509a6026c1e983dd07ca003c4b68141051a188c6ae87130b5e1e72219c751171a1a5434d896f12da173431e86110c1e06dc1ef8a6d001d0cee19d843312e9159e1738ae71a4e2872219c14d0ace10cc46d88230e6209cc187896711d615944388cb912720b6c15d8d1b010a2a4c4b6487185f621c249ec69b1aa110ce0a685670e620c3c4b388eb0aca1d5465b836505f610ca2b3c05d029a1de40508d4312e200542b3869b1716361a2b3c8d905ce1cc4139893d0c3218f4324856712d924f64b888db112e2364173873104e624f469e896d1b6a159e4b5816f0b62216424885669b6b0f342f484051ac316bc5414d3d950a25ac33c8d3d12dd2e2e3bc89710d2a1a6434d8b8b12dd24f64b886230c5224f26a6c461091d350e6a18d4d1971350e3988d430ea935363bc873112ce25c42b28b8d0ea225bc34a869b171725b443c82c38b9a1c6430882c3036e1c4c653886b894a003a19dc97510d612840a6873104e614fc5c5875311b620642638059067635325c5c53f00ba05343bc84a10e6209cc1878695171636d446d881912720b6c6b04db5894214fc3aa85610a1e2db426384c3087e0e8c4c7807700da274c06d802f001e35cc6084b8b92e22e2c34d8db385f635426d5ccb30a29361e1828d5190f225b25c5cd5112e121ae0a6805d1b0e236c40c886b12ea1284139853f098e016419dc33b17160a8219dc2d902de328c4b5416d84e60cec0b6486b80ba05346c388db103221ac4ba4d518a7e128434c8d509b0f0d94398830f1b0e36ac2b0874f1b631cc44758925186936ae6d589750ea21de465b897105f6227e34d889f12d9361e398830f014236ac2b08d8712e936be60b898f16d936b6233842c9b5736ac29f89749b571d442508975196e1de44b88b8d1aa31a6c4b7896d0b9a1c4c147828d001e10a428a898f182d2836506850e829b01740a687390f052b4e02c8a94829b05344b4488390da17aa0a6c14d11062b4c6a84d7b87d6003a6a8cd7b13092b4e46d879f1aa22b4a536c4af14d9354617484dd1aa1220e44189729adf14846b74da98cf227025f3c05917cd220e44189069b4f11b42c94883829a236c3cf84e305d21c5c30c862b0c4a369c4b6849f0c4a18ac30c82e9104609cc4418cb91b4a0aea6d3c49f056a25b4441ca85110536960428a92829b05344b44da3851a36862ea87129b0f128429f8511131e131a6bcc28d14ad35be06184f4829b25cc02e814d0f0534fe094805695df263c28a414d829a241a506c1290a2921ae1398d6e829b28340a68aef09c60ba439887510d2a32bc13988eb127235e424f8095150211b46c5896d0c4a1a8c38b896f117221ac69f896a9af31cc46578939061e128429f84c3098e0efc03b806d0b0a003c659828d0a2a1c4c2ea8c109a570a3c1468d138852003a671c1b90c2d2bbe398814d0eaa28342718d2a941706cc167498f81ee012403e493d92d62a144b6414d92e6138c2b08a0d029a246447e82e9124a2f244a589bb06d618940cd8717141633620a6c5650ac209cc49e890b029a238c6b789251792205455689031222207c461836b14062bbc15c493d8ac21cc4174893d0e2e18946958ce31792263a671c2730a7e35bc5b68815018220b4671493d8ac209cc45c88b7102e207c6b788ef124a2f2449e8d13131d35be250853f1ac3131c02c8d4d97160a72695c8eb1a1b249465c4c7184e631c2671cb8b0631337e49c892511d52836506896899ab18cc58047e58d2a1f92638c33d18e131be4fc8b6f900a07e2573c273067a2dba569c4dd121128366bd8964913f129c04a82d105aa30cc14781b9001e361c1f58ab490530c6c3f2c1f30ce11f861a08217062d198e1b7836d13f1165e13c8d0c80bb0174490447f8c8a17aa206c6250336283438b41518ac2365a099c4a71b15017602e897681471034279405d80ba0c3c0a88ca901460b64099890d1216147c3fb8bbd06ca0dbc1b5836d1192240c4218a9d08fe24243f282d905d610cc471447f8aca1d4424984df09e6115426e87bb10520bba099c0a300ba054416d82e905ce04cc2cb830f19521fdc23f89948267028c17382e905b604cc2cbc93f134633dc478413381460b6438e813288ff24f467b88ee8267028c16c82db05d20b9c0a8805d02660d944a488fb0867127c04a82d505a20a341478cdf001d04ce1878ca90e3a04ca1cec52918dd04ce1b6836f04e626144ca8cd5092615945de88cf119223444098843153a21f427984f50ea21154331839d01861e6c3da88570fc2105409984330b35028e48380a312d111ee41785968147017418781511952028c3fb89668147028c55688d3177a147c4b340a388fe0db41b78273067e349c14e89670a3e15945de88d110fa227c03080a308f5227e4428d4c88ff0dac23f8273067e259c28f8bbd119e20643cf829d110a016444f89af152b0f3450dc49f099125e608080be913f1c5c2718625093e11dc441c8f31282362c4d4447f84e60cfc23f87f712f214a45de88c9105a2a7418b87530eaa2ba411c856b0fa91fde28f8565177a2cdc3aa447f8fee11fc4b247dd92fe)))) (q (q (ReplayFast.packedGroup 6 0x23845b747d5867e1cc4139882d153a0c645b78ae9022a1f523e7c67b138103964b88973067e1cc413982e9110e22e445b88cb102e20bc54e8bbd0d1a0a6c5b78c710d1619ec0b487cf062e03943a947cf98e209cc19f87310f1a086c40184ed1b311e46139833f09720a72054c08b0e6236244b880a912e6221c45b8a9d0eaa1d4434f8d27110e22e44658bbd18e21a2c67f45bf8a6214bc67f433d8a4a149c67f40a9867e1cc41398815155a20b454e88d311861d543a88b8d177a1a3444386950d3e270434588d70b8e33fc07588288117241c19e893d1a8225d44b8877b0ac21cc41188b3b0116206c40a888f10862a745b789671ade15b42b7896b13f205bc314867910aa02a44b284930d121e4400180c7082a339c27c40a98ef6152444f8a6b0b7e02a42d445bf8ef6152444f8a6b0b52011c07e807c81171dec4b3856d0ade16fc547896504e625ac0b78d0f053e1f3c4fc866300c6017c0458b6f19f6236c5fc8938951f09cc4b58be7113d16fe3bd8cf912ca2a3c398896d0d3616fc67d8cb91272346461a45bf84e616fa67cc2730ef633e25eac73113f2198c5ea4d45894214d42634d41867a24f44ba877b0e620c3c6b7896b02de350467d8cb71272236c16d8d449a8325c46b7896b02de1dec39882e71a8e1dec3a8869b1a8135be3bd8d1099f3152467c433d867a241a6aac57f0af600ca6a8c90f0cf2244a687cd271ae2343a5b7c73106da2cd63508752913f152460b433d927a25d46c4889f12e636243988971110e22e445b8817153a35543aa8751171a1a5434d869f12de25b45b7833d12d508c629c8742808b124c139805f018e01120e8c1d503a208c412e45bf966a16fa680c5c51a0133562e28cd4913f25c46a88d6f0ac21cc46c786950d321a6c6c388b7103e23ac4b7896d0b9a0f9430b84d90326025444f4d8f8ea6236c3cf8d87910e25ca6b7c56106ca1d3c65c897311d60ba43168717117e293444c80950e220b5c26c819307a60f94300896c9aa325c4173856112e618b438b88bf149a35446aec4e112c935462a48bc9093e2f344b6849d07a621044b54acb8a6a2b2a19ec7a3067a1a2467f4d438c6e1c7a5eac6a104b22f5269ec68d1a721a2c3c64d398a5a0d0c39f4a0b851a282a68dc5c713b92f565ea87529a1f1a2450e4cdf8b7a065c2fe4b6f8b9a18cc4418670927b24f44904a858c662a12568c2d919452b2e250849c93eb030418d493d800e25da46fc3cd10e122f633c89c490e3127c2614037806e022a3fbc3cd09921c342f747f1894214fc26347b589c6269a003c00712d111460a784508b87206414e421b8f6e202c19f8273043503b63988815155a2a744698751177a1a7c297853101d905362e384a1098e130c389806d051a22f2030c687133501764fc869916dd001e4838007067e0534398827300ba01842e187f712ca14a45de88c9105a2a7418c875515d21d4c08a823984e62324416831704720c64467881900561ed44fc880b0fb2367c24b8d5d019205a469c47df8c9217aa2fcc9f51779170e19f873904e61e144b28cb90a522ef446788190fe216fe1738ad088f327d414e421b94ea16fc23c4061800e0cfc39c814d0e6209cc02e84b10f0a086c2b085650ad621c424f80610b8617e43ef88cf11922064416829d1a1e0c622e1c2db19bd0186398827305ce01842b285c290e332e44b384a1124a2f3453588eb1b5e026c17385190a822ef403e88cf099220641d0888514ea003c4b581670b96345210dc33f0e6209cc10d88710fee1d5446d88d91032232c4b38bbd094214643ef84c705b20164150816f0e3e190c4b5487199721fc647587b185f610ce327871e84371cc4173821b0fee1d5446c88cb12ce12843ef421b84e60b9c19f821b12ce147c5de88cf10320a744428059152a25aa10dc2e7067e1cc413984a104361ec421987508f631cc413982e700c21c7c31b8d0512da1a44356868f19fd086e250833f0e6209cc38c821b053a29d4442805902ce25ac2638519177a17ac46485c50b8e1e7654e82c392da21744b7421b8e622054565869509d232e41b6836f0e62206c40a8aad0f4220b454e88d30f62086c4b78b25058625b22b3c68b0acd05b6000803902da07e232ec68711e503b63468cfe81cb1a840fc87b71015005e00b827301da03941508479863605a40fc443391b6236440c88cb0fe10cee318871e800f241c0a6805d0676001c4ba439185f61c7a0e4c63d1601001e3bc81c912e21cc4139896512ce1594249851b0722236c46c88df1026211443e84df0b5e35bc27984f50816031c062865d000e25bc4b58649110619d21c8c5650e620c3c3a88cb709be1a6c6d988ea839321c4219897111b6208c139896511d607242b084a71b2e135465c8939010a0b6c15d41c991ba22a446d889710321ff444688d90e6209cc3ce839105b224f416c81c910f21c7c23c896d0c9225ac58585b117c2065c42c84951aba2e2e42783d48723236c40c8d27112e208c3fe888d0e6209cc1c889391a360aec15c896d010a064c53c489f99b224e23cec8eb0e6209cc1b2836f06da32e417d879d113e072423c89f90e3e192431e896b12da2c2c2d881971aba21620e4c71f0c32192431e86ed12d625b40e48b0a913f227c475479d997209cc693839191d60bec38f86190c9218f44b5896d02de) (ReplayFast.packedGroup 6 0xcda118c77b0461343610883349a0b19441824cfb8376185a354c6a90f7533e61b982bb02321d52673c249042102261b98089057531ce32685f090731284265434b86961e6441c4c6f8f3220e41a44bf98e5634f25f3c7e9116d2b6e0cd82e315b6221a5eac6970b722e725a2c73106de31ca59dc7710ec52a462bb8766951f0dc463a875294e3082c3384a51825e04a419945b58b6a16dc3c54a0f8d2216d42db8a0e943302fc05d811f027523862028d4d0811237643180b6876f0edc1da8a0e91a71fa4464488f88d21452431c1230275217e180882980f20ab240dc64f081120261ab8359004520163a2874306ae0d6453847fd8e8a1d0c2f5810716891f9e413870a8fb708ac07c83628fab05bc48d47c58662089419b47bd823a169a3d1c70705351e4609181388dd70dec19746e98b9a3562373c5b704ea2162371c2f5059d13b650e84ec8cc7163c368876a8b7f049404f45678b9e14ce2e8800e89db115c273c11b13f111ee009840488bb16e450c444d8bce11221cdc62b0e2d09661e488708267191455141158ada2c92076c11504b225cc17480ed06da0dbc1b28cb911d604cc2918bbd119e1e7c38b862512da02546c58c3313dd04ce174873112ce366c38b8625026625b212cc11509c225ca0a3c6b50c210456076833f06ca039449e8d89197225cc4b287a312d6051c4758645022a0f3412c8519177a233c2f8881902ce29d212cc3cd093a133438880b501560b420a3c33f0f4625ac0a3896481db039449e80ed04731dfc579414f8ada1d42076c0e5127a053c4b980ed12ea0ba419c87a312d61df413982e906721cc41878ad90a72041c4b3835b092608941158d6512da189438b88b9047221644b785af1ace19d4338846b07462d8211cc81710b20a6c2dc81671aca25b2076c0ed12e9086e27088f28427124c27a41cb808e01f20a7c96501ca24f40a68974828f02840a3414d8efa1f120a3c015022b123454840f38efa08c2076c77d0e89039600b89068153294414e40a5828a084c0fc40a38c4e243a045c4e111c501762b98d96804f051c0b94017811624f405480a312e2005c01382d900ba0cfc3988273014a233c464882d153a0c5c18c8b6f0ea62ba408a8699047227e424988051026053c34681f8814b009c16d82e70ac213b4475880912cd01763988595014a23643a9868700b9029619f873104e6232c4178bbd0d1a13b418c868b01d612ca02ecd050e3d009e052833f0e6209cc013805d014a03b440a80e481db2ef429187d481cb02943c88bbc804f1cc401380290ada3672052c33f0e6209cc2ca80a501ca017646788c9103220b454e8a751a4e0c5c18c8b6f0ea605a408a805c81cb1cc42768532814b1cc42b68ae9166e14ca00bc0a312e20294343833f01da233c40c88c9105a23441b687310d161a3433d80e5029a15b43318cff100a019400b80c301e505360a682e70ac223ac65c816d9b2e259a072c5610a32148c07240ed8d0e03b20a6c36d0e621a1c07688cf119220644168d711a4e1a2c33d8cff0ada086a076c561177a1464291867b01cb25ac65c896f12ce171c25387131a56143a052c9710146039434382e70e9e15844758965014a232454e8db0814b25942ca8bbd0d1a1464345867b014a149c4b3896b197205344b740e581461d3c4b88561067e09cc4b280e5119e232440c8a9d053a01646a289670ada198c2b38db081cb25942b08595177a1a3428c868b014a038c60b8a6b008e343403e40a5896615b467f40a3867e1cc4139859512e2028c3aa88db11b2237440c88cb105e22a45de868d062e0c6434586870cf603ac3cc87b7143a1e3407287d91016217c052852301da05b40fc8d4f004a204c06480030fce188c23e8bd482db20640b4814f054212d440940ed804e00a40b680c8814b03ac3c688970e6209cc2ca80a50966188c34d8cdf01d9039640c8273067e29d40b4816701d61cc42ca87b7143a202c42f81f9004a00a435082590fb613bc40985af01ca186423e86ec81cb17ac4b540a392e2039439888c9153a1d4434d80a30d0e0292072c0a305b20db419f873104e62ef4346868b0d0e19ec0728527067a1edc3c6869f10161d443de80a511b6236444b882f19be07e418d80ed818e13bc3c580e78b76204a072c33f0d0e19ec345868d177a028c1b6836f01ca14c42df80ed0f321edc3ec880b0e621a7c3a888dd1152236441788db112e0b6413987bd014a337c0fc831b0192017c15081c70396180422686ec81cb0b6439882730b2a12cc07880eb0f7a029434d875111b6236440c8897105e0a8466f831b01ca31ba052c2d9014903960b482e70e2a1cc413985950d3e1d4446c882f063607e4405886309cd02966a5871e81470db41b7833f0e6209cc05288cf119220644168843153a29d414e8d270ea22e340b4869f13f220140fc831b01ce00e450e8d6b0f1e149469280a2814b1cc419f867b0d162ef4346836b06da09cc0728cff0f321ecc3db869f0f9a1fcc405875111b6236446e87fd103220bc53a829d043605a423d85230f26019c24c840f10260e6c2dd845d034a1ba437580a503a503961b6836f0e6209cc63880eb103620543d0882d153a0c6c3a8869f0dce1b8c63781690292073a054c08b01ca02a2276c56f0ada0cfc3988273177a1a3427685250a4e0c6450e883313f2)) (q (ReplayFast.packedGroup 6 0x129c28b8a990a1e20d607d8ea09003011c04f42bd86fa0cbc126876a843304bc640411785b6066c30f85b102de177c44488911126207c4008aad1c6217fc15c82bd1b92073c14d829f08b2045c10c80ef0f7620d277fc25103753bf62a3854b00451d5e34d875716153bee29e85149df33be44e8872913313be6392872f132d083e33a866f049a083a77bc4df11d13bc63378ef10ce53bd623886cf19a13bce35b866f0ce61d94778c5d51ddf092c1074eed8a8620243a24eeb98821ff2774c5e90be210242e5801303113b9e23383a908553b9621080230a76032c2884a8b8c822a2a771c09b05ad3b860bc8cc49dbf0a440074edd8da61daa750c1251d413b6e0b3822c9db303f409c4ed7825e049c2884ed581a20cd2769c2050ce13b461f084d29d9f15ec766c3e117993ad675a892e9d971a8c4964eb59d6a24a2764c5b317cd3b1e33c89289d8b19ec4964ec38d861d8a760c2610df53afe04c800e9d7b04ac02b41e383c6005275dc8d914050b061b5827905813a7635d8e9c9d7308841334eb790b223643ac4eb58d0e24ca358c22b065d115654e88430eaa1d44279823f08aa1ac2759c91f04f22472758c44108593abe4b88ead8d0e25aa755c95702de2412754c12b07093a9e28b850f01f6036a752c01d0abd3a8e4ae868712ad3a8602780da9d3f1d9c73e87629d3b1a1c4974e9b92fe3a665ea899c873b0e744bd852313153a5e1f983f708913a5622f843d091d3a4e1af85170a1e03ec223855e9d23024c26a4e8f835a0b3a5a0c13b027a03f45a04e8d82060d8a745c2f9066e056c0de4e89849619c2741c3811d053a1e2c78e858d9a1d8a741c6cf0ec93a0612986d89cff1014203844307a139f60958a689cf709440194e79813a135270dc4df11cd380e67889b097ab137c47a40ed852e03b2458c62317a9005e0e2801681cb1d340724007852e001a20bc5d3082d1b5e24f8e1a8dab0a3c45845598daa00c436b45558aaa007c2ac40ed838a03b200bc74d002d2b6e3128ada81cb0a5c07247e18e561f82003c74d000d342e3968d0a996b1cc465a4417882e380a463c70f118d336e1878cda986b1cc461a4d398e5634e22ccc49f0b3134de3998d36997b11c465e4b7d8b722df2666c70d199904563978114998717446614caf8e6232ba61bc731186d30162ea8c049cef1b1c6e546eb85161baa228c21708a130fe1248c3e9b9f05546e745bf809e16fa73ac9b50cf626da739c40508c21022738c687136d39be343897099e333c44e14d639ac62702736c1890bdd39ae1b58cd89cd30c046514e67801205fc6134e658672139a731c2910e25398624f87129cbf016c14f4e5d85160dec1674e5b8506025417982d29cb3002403e4e578506309c70980091bfd2b8e2b48ae29cab018c16e829c9ca7192c7244e518ad22c92727c0791c9b0bf41574e4b982e011c5354e4986061c7a723c15d037539161d48bc09c8705540c54a839506100a720c079182d38fe03c82b09533129c54c4e3d83520b3a71dc00902a6309a71cc271057938de3578ca5047638c271ac00b00f91d5e5cb87569c672edc3a94e318b6217f2717c19102c91b8e14186e29c5b0a2c6254e2b8ca22a92714c5270a4a2872713c5310e7d389625687129c471a841b88ca4948712bc5214e2182fe0ac270fc6af1949387646d87509c371c44255807f05613866214850e93cb18d44f24e17874a1c4a567c4af159d385626787129c270abc0238c2683bb0b5c0ee82d09c23036419a4e0f808e135a706c59309a9382e1d383d09c131b7c37c4e0781b21452702c079098d380e1e2866f08de0ec2700c2831271314e1a88c529bff0b4c6cc82d09bfb0a146fdc2ab1bf30d341a780229bef08cc59a4df58c7e2a926f9c73f0d160d0c3c64df185fe0c0400a4def8b9617ba188c499062137b614288289bd70f945498d93178a322e04785328dfb123431c83e5191637b437e8deb06be37bc6f880330afe169c08f84d89be31afc2bd84729bdf1b0430a82430df137ae31c83e51bd61bf424f8a93179204b42bd803316ca003c02384c68dfb37b431c83e5091a322c6f5844716ba152c5498bc9004604b42cf857b0066098437e4ded8c720f942468deb080e171466a8b4b0c261b04019857f09b2024c04c80150356003a6f5c4a9178a134c3608d549bd31d0c0f08de786a61d123d1c88d10321e8c2ef4de5891a16926f1c1af0c2137864a2867b128d377e2e485cb001d37765e48a93025a027a6edc28711430a24007469380362284349488f8942223c5b64dd9820601f26ebc2af009a309a6eac10701f60cca6e9c43f0855374607c80da9b9f088c1074c3181f60372273c2df04e230c438b444f889e139a6e6c2ad05620bfc0c54dcb8b9a185a6e4c199046a17f26e3c09d05a137163288a7a8bf317e453a4dc38b9a1b2c5384dc18ef61c6a6dfc56f0ea936f604e82d69b771a8c5f84db9890e1bd26dbc76f0ecd36d62dd8db38b7a1e4a6d8c50f1b3f11c4337410f8d9a162c3b5410d821a043c3aa4d9d859a136a6cdc76b0dde1d9a6ccc24f0379363e13b88588287052c0a1829a84f709ec24b88589b0f129c2884d6b86a20ac26acc727115d353629187290e7d351e35b878895e71de45794d4184160cda69ec7ed02e534ae22b85fa9a4f082c33b4d1984a60e32687c20b06fa) (q (ReplayFast.packedGroup 6 0x404c6088e89006604bc815ce89006604ac26c5029927a3fdc4af502799521cc44b0501f92be254427088e89d13094c744501386ca404c8138561025e298c0198aff0cde092c0b2871104de0a1c146851501f21d242c3901f20521d5446d879f1fee245c4af8017126140a648d89cf126a0ba448d89bd139e10344a650278a26032c0198aff04960594388850ea04b00341e8835f202a007c00480db2047129c28a502193a2407680e89b2a03f32a47f7cfef13a1407634389caa03715842ef8889153a1d547ddcfbb1311406632b86fb202f15cc3c15013a026405609781270a25404e004803315fe036c12585150e220592808d00d098d403e4ab867d12b53a8e49e8ea2a01b03dc06d4b2b84e62caa805c67b12dd2c0e4c08b031305020605d80bd01fa0202804c5b90bf9401e4e689c9138624644a589bb200b1a5c801c5b915b53c1e783890ca00316147ffc4a71ffb0fc42694d6d9ada26927ebcfd712f93fee6098ff98bbe19f4496816f12253fde48087169fdf1c9439689c29637304c7f68ff519c23fbc4d889c3163626ea7f7cc130e2e22e445b888b153a177c7f88fee9feb27044d78ff38cfa273258dc5df163636ea7f8c9ab0d4626a27decfbd13113fbe39387529fdb32c44e84feb8f061bea17fc2ff05553fa64d889bb1232252c499811784e2045a7f3c9cb136e2dbc4df4fe5838205927f1c72d16dd3f8633c89b49827304c4d585b913511c9e392872713891f3e3e789c69fbf17443894fdd8aea3f1c7edc7870e853f660d481649faf14a44cd4fd592fa26047e9c67913053f46253850e9d8b3b144974fcf8522312a7e6c9651f9713844754fc9980a3f1e5888e029f8b270c33c89b09d8f24bc763892c9f8726bc4e3868713993f0601184210cdd3b566fc8ed49f7f04ac0928336953718747188a9b0e2d3ef626e89a69f7713742b989a69c3312b470c4fb983321a9c2fe4d6b850a35aa7dbc4a1111e304428a4fb5840619d27d9c6c70ed53ec66ed87129f5f1c3c1574fad830a18d42f54fab9f4a01e42638447185e20240c082b29f53024c0194fa78cf2251a7d2c07914353e8e4a3868712953e862e286350c2133d60618cf49ea70f947a94f9f99a62f226f5c6391bd53e7604780569f3702341864f9982520a2c19b8219044a08427c0c95b0cf625727bfc60d1e97163c7a5875f0eb633442c8858f1f2e06e47c0870f051a3dfa7c0c1b905ae3e042688cc29f2f0a3c01981b91dc53d2e306858f0b223d2c7b4c765070200ca7a5c60d0b1e1b4c668460d8c1a3d2c7cb460d9eea18341c083831b0518367ba828f0ed618347714f4b9ed21dac76e8f83186635ec7a5800e9ed30e041c1875d1ed2360c00785cf1f0a0b3430b4f978ece1d8c1c18f8314d213627cac09509b231ec3b1838314d13e4e2e485e89f2306b416b4f8f87023e361c180329f17132445a807c9f1306b416a4a058c820f7c5024f878b3e130a59dc5811675317e4c38c5f12f93e1601983e71e950f8e36883e29f0702747a74f819b7a3b8c7a785671eff3de40074dbd870636f245ec8bd13953df673d861293cb17144f24f7b93661a1c4e84f7987d6185a7bbca930136159a612cbc908c630927b9cf731395298e238812f14c53dce7b989c49eeb026c25584da9ee719e44d94f718d961b2401947218d7e1c827b7c7ed0f653db633d891293db164404e8383005a30cc3068f4b13da136a7b5c429041d3da60db85d100661b4464c4f6781fe04e27b2c1b91b06136a7b1c62d12213d8633c89a89ebf00542034f5d8d0e26ea7adc6cd0ed53d6614182f11d1d3d5e01183cf0985309e6138f5580fe00740c54f538c8218527a8cefd098d3d3e36886d300653d360c385ee9e97334c25484da9e930dec3b54ee58af23b92355c6bb04c61be2354c6ab0d513d1e60f87650d8600ca7a2c1b105a53d0e5a78afe8de71bcc1164a238a22143c0688a229e830bec17c801498ff0d4c63f4f3f8ee231ea172c8eb05ca24e23c8c5ad0f221692714c7350e66254a5efc7450e8615444044b6f8d462f7c5bd433d82fe17ba0a7c737117222dc4658a9d16de38a419e869f029d0cf61b7868d0e6e0cf43dd8df29c5322dc54e8b6f1172232c34687370eaa2ba42b787bb13f238a46f94f3d802a100a104c20900653cee388817b06ae0ac25f3c5b917cd3ce6369876496273ce41ab835916253ce638882b1097e1d2279bc5a70de216a279ac335024e0372799ca2b0e912c4e3868b129e631c343384f2f8ede2e04796c74506a630ba5d3c2ab174e0ac2795c77d1bd13ca606e8023024e0d4c793c201065d3c961958eee9e471ae435d8032952f1ae401948ad89d222b454b4f2180da131a78fcf1f121e18944d44f1f8c3a18ac4884f1d936218ac48c4f1b843e31ba618c335065e049c618417182e2087c14d4f198c721afc1f1c3e30c292e4e17b8b929e2f150429e80229e2b1c4425184a5055e3c4e0bb800e9e2301e407f810110521c442634be797ce279a0c7c22b031d3c3e24f828b156e15f404d809d0ed6134c2378033057a093419b80f901b93c3617b8d289e171ddc63d4f098eca39ec16b4f07927e066c4ce4f058b9617140df4f038afa31ec3b18253070a3aa409084d907ea16aa780c4ab013d39f641482af1b9308ac640c10706c12ab616986131cfa1842449c46b1123) (ReplayFast.packedGroup 6 0x1f1a853c9a708962622852c53b0045428e097858515fe00cc12986169fd7161c7ff47619ffe1d1c27e87610bc20fc42c38feaa14315cc2af8ddb2139427e4c089891b7625fa84ec105020e0ac284dc2f11d9542661298762a10b0594007504f92a226240728922a08b0bcc765503b8256049c007828f00ad40b619f8920a037015c00747618ec21d1c7ff812f09fe161465ed08500651d8680d87470ec232f429f853509420fc426b903b205a0e1a81dc64f20371d1c65e853f1f8e3ffc0978747197a14d41fd853f0ec20e2c3c18c1b84a6306a030c06113491d863a38cbd0a7e3ffc1fd87608f8f1f1c28b4e03805e049c6088516997b1d1c223835f07e22d74705800b095a1f1c65e85171c0612b47f5c38718960b2c26b4e03895a0034005875f0b163e3c3a28be390122f8a65ec74716ba0fec1af83b3197a41140978d851976413c0e34b119fc226a20e3c56106ca186458889b1138627444e68e030b6618e432989bb12322dbc81d81c720352c4612282530ae63fac588504f8c9e3f1a822c74716ba12b47fe4cbd80161f1c25685170ec304bc3af87610b16413c01947c781f6049c06d47478f8e41142f08e89197a1d1c84c812f0782426a846cdf9056141168229031197a42648468747077e426e840800ea11b411481884a1197a1f1c3a38377211a0fc479084c710022a0284cccbd0f8e1d1c84bce19212b290c0075045a08a32f2849c47100654246327863d0db9423e33786730e1a0cac28a508d84a627cc0074cbd8f8e32f42f08e89211a04bc6c2508d8f8e32f42f08e890e8e3864845ce0f001e32762578c9d0065383e093800f095e144265ec7470f8e32f481890531c1e1d1c3e38cbd20623612829c4a120a61442707c7470f8e32f4250825313e6003c1f88e0e8b87170c46d5089a02a1c5c45c88b7102e2a743aa87030e62421e14e891ea02b258c4de89cb126a279c13980a8997b0d7c80a9085006628c42878cbd08e2382c0108ef0a10b094c66b8ef0a0e70ca4389506ba08e3f465cb8dba8f8f1d1c3e385e71fa241cc83584a71b0a420e521905f0a1d41ce018824b048a28c46088e070a2a003c19080d1078a41ca840c03308d2381e2578e069c1f383c60b4bab85122eaa83fc9c3129626ec5fd891899131cfc2948c88a0fb41944e8507b8566403428a506fa0de258283cc9590d36257283bc95f139e03944985075934226744cf893f208e2432839c22d004541c64b089d120df03944994fd19fa21d1c51883870f8e0fc41e0905709ad3f462c38fd0a0db25bc33d8970a0d700bc6089014a0d30e846464f819d8a03947c05067927a258a832c9c50cf6272a831c96f1b7625b2820c03107093f463e385e10e8e28c438985110a1e014c82f47c79fa21f1c3a38fb701b20ca482050618d461d62820c4a12081417e1d1800e9d970a0c1574eab9d56247a495cecb125541764a682df12690f9e26a8bcd0066026c1f3800ea0b701cc007505987e20efc54090578136003a82ac4a1005a414e80684c6a0a3270c35189baa09f091437d8fc6a09b0bf415647c79fa23edc093900d0f8d412e2538515209303640074cfb8c7e33ea823c19b08b93f467e8904586be1d1c518851501b20ca4820d041001d410e4eb8972a0830e9c389503b8e4e3fb43aa88db0f3e1c5c7fa4fd18e8e3f4481d503f927a40f64ad89570cf2257281dc35f202a00cc5188c9aa06b37443a44fd186be1d1c51885151fa20fc481a503981f23a8281bd0370e621cb44ad503792c61cd44e2503589ae4066750901181f21d227e8c35f0e8e28c42878fd11f8d4036024900c997732ec4b08735138540063e789cc9fa3091412983fb0df618e4329864f0ebe406277bc93d1db7254477b89549b57261c26e89a49637110c37d4ae5803e00841b04747a0021d1c81880331b562c6c8088ae49637172c2f38fd095cb36ac8008747206200cc1be8fb706421d242508c110a1e15840688291061e0ddc122824b06ca0ecc5728fdf1636186476d86511f8d3b6e3938fe919621d547f788db111a3fea58dc3c9004605ec1164ae59b561d1c7db83210e9212848008c110a1e1584068903100660ddc1be824504960d9430c90351fea2b947028b1b19e20f24011817504592c6e30c83b30792194c0118edb16352b963938ae4a06b36ac3a384a120670a447ef4ae59fda2b948174daba0021d1c8188dab006540c6097812716d940b616487850e39409627188fe9fe73fcc4e04dab9b5640462ea8e889b5700b43a384a1001240447db4747a00236ac3a385cb0bce296c7e8803301ae04bc2898c11041a19c431986450db93f46148824f1c5f081c0b247479b560a44800800d06ca0ecc30c83d106be00842218c0507fe0fc47e8812f14c600cc57f820706fa0ddc66187470caa193c6788b1f205a38ba678cfed1fde2c446784747825e00cc122837d040e2bfc1489025163e40b40b281910ca61d1a817c2e50e2d1d1e25385730a2a1e1c3a3502d8e1a1d241908514a04b3014609856106ca18643938ff5204a194c7ea8f730eaa236c3cf871709ba0b640f3857302ce406c4cd502594c64062809c9c71b5226ba7f7c90f135226ac4a08dbb172e2fea7f0cfe1136d1c9e3938fee9b57003400490130e1a17841e8835f003e36ac2875013a0020fc430c90250bce18cc32686490c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a72883c5d521ad3a7602c8033001e3a74146880109ad3a7686d8c19001e42d4662816705ca40bc45c8817053e24cc74e8928a19b2d7486651058d9e335a881c1a702c944064a3892f05be0a7287fc03321fb1b3c87dd0b5001d43e674983f1179943de0ba8164a1eb04ec05b50f3805a1b746ba50d58a1e109c263905321aa43c601686dca1df25745de892ea1db1b3c0ff8670a1d7439c04b865721d30fc42e68c9309a616240198f710ce2185c0ff8c3ea1cf025c7e350e58da606bc30b4cc7998e3fd23e7c7cf1f6e430c263502988d63042440c2250561025e4408097164e40a438684a10e860d7c5fe502991020fc404b8b270e861d24377902907921fc4404810306b635cc86b4097894e025a871c09900ad437e19f831aa1af135c868c047001d42d62ea82090ce1025e7f5888107661864868844716ba130478b8a3b0ca60fec31c90df012e1a5485a86691142294a85acfb5001e035428b8561025a3aac14480569f6b17547da4097a1be1e0c6ba8d730df6003c1108227045219c438790b50562025c49e897521ae257a86fc7831e461bec11082610ce6109c01950d18ca643426bac0cb01aa35d27cdc2d7059e3e6c00750d187e24344506835f098e162428880f71d421362868c8811e46220431c90e307e2071c86683c9098e436421390df0baa19b48688033037e008c1308254a1c722041f890e19b1a436a755c93d12be25844b18ce119522f92529c93d12be255c4828eab12b2338438b8a530cc9437e338820921ba07fc01950dd9d66008a6bacd750045436e26b87130136284286cc50f2186145286bc9011fee22e4445881721ae255c4828eab0cca256286bc96b120e221449050d58a22274c0248d74a1a3007c1e884c71d6701c40074c1998323aca440c4a71101432e1b5893a91032204678cb2719e20fc486550cf9f76273a865cb2720523edc3f890c382524032814cb27219939f602487f091033ffc2b98880998f40dc86148819ffe15847f59037038e18641ff86390ca6433c86590d11fda3fd466390290e2e381403c82d91cfa2204869c287001d43462b090cb206e2d741e8835f1fda007c28a8ff5198e32cc750871700920b6405d50cf8ac23fb450590cf1fe9282e2c285890daa00cc505800ea19f40dc16c90c38e2e22dc54e87511fe2430c4b750cd87a20d7c28a801f1d42135a865cfed206e3fd46638cc90e2d430e351867d1375268e4d188fb09be2612663c8b7153a34346638754a16f0dac4a4500f92c20dac4a54cc7998e0dac807509187f61692686c9611376270c4a586a3140533c628787cf06bd323e0b78932964f14fc5ae4a3b8a6a2d723e7c50f20a600bc60847619382260426e899e8e8f25ac33e896e838f2c9c1e081c688e711cc34d8699136911ce4db86a3137d071e3b08b2708e612b470183a70746071c3a384470c9e195431e8619001a12b451d8c8f1f8e2fac1a9838d1fde1f3c3894c8f86ca28b401180d1020e34346784b27838e432c85b8747088e071c327876107e20f442508f1707f618f41028c8f21561754861867304a642442388b27001d323e1be837f191e00ca85bc1c7216e432e2f085e70fbd42de3a38447038e193c83983d08f9f0a1485b41c78f9e0f040e34fef849609141164a3b895a28ec7f750939302138447b4d0d86ee0a2c68641c78ec21f3c23981c6a0e714fc7e34473874e0e8c25686751d1227cc1958517025e424a0e3c74707f6071c3e783a1074612b43b08e0320e628b41a98473219328b41a990c78a7242c2239c37d0066162c239875d0e8942c63c38744a0e7071c7e34a3b86fa28ea0e3c7cf077e071a7f7d0730a2d22264a082df1251071e3e783a707461d843a381c7145a222460dc2050ce922260e387610e8e28b429c86530c720fec3e783a107460ecc1a98c1b0c3242c41b2824b048a0ddc116816712e6304c7de88891fdd431626e890c838f1d1c22386390ec21f3c1d183a107f6306c32983a7095a0ecc30c81c71d26145c29d832b00462854190832b1fda304c1b28e2d21623fbc122822d02ce22262ef8889152f2a7483141c78ec21f3c1d183a107f6306c1d383b3025e071c7448a9713e5071e09787270b0a071c0194c1b86fa0dfc019858b0d8611ca3e7c7cf079a1d1c3e78feb1836194c3b083f10a7e3f1c78b90b104a6335c861c4ff1799306e3e784a10ec2306c860c5e1217542fe1c68e03825e380a60dc7470ec21f3c29f8c1b0942195c7e390bd8b9a42ee5148712a17317843894ffb91163fea60dc74707f60fc47f587cf0a7e14d43b08783183642c285bc291031942d638785d5203542ce0198f23084e19ca858d0b1071a04ac09784d8a1630de46c28c8ca15f161c8468a690ec5323e2c586cd191d42362c38c8ca0570a1484647cf8e8e1d84223861916ba17842f383f10c6619343228feb205614ec01190ab094e1f3a855ce89040a19c433a9065884e1b723e7c53906ca2f4c71687cf200d40ae85584a720ca3a24854902b084e19d4856c32b0a2d427e0958032a0cb38b41b2906520d7273c4e089171372271c8358948a0cb3fdc45f88b7149a2a7483a84dd213d1f3e3e78ff7116e2a748319064a157111c142909d0abe20163c388049bcf379c51650a989fe19bc23886dc8f8f12b43e3440d85c61032450c713195a22823e3c00b0852) (ReplayFast.packedGroup 6 0x177a88ec96b1fd219f488e4fdd812e129c0e3912522463fac7ee8fc70ae63f6a897c4730ea13f761488fdd225144b64c4912b89c223fa894c50f0a2210fc0688022a24f33845f25125812e129c2f08e632247129c04b90831ab6412a6c4c097038e36246498dc322460a44106803301ae0cda891cd890b9a129c04b9121801e447e14987129b1318e46c4511d938226ac4968913128a05bc2734d89894e025c6c48fb701b240cc00750d388da11c430b4fdd84020cbc1a98fc69b1318cc2538097022e0f441af80210c82381c506850f0322161c0078fdd0522362270ec67912d536262e88e2f036a00ca647c20102c91e8e0b78d890d461cb43d18e1c98c3323c48c469993921a644e84761841a0cda08bc097038e0a1408b8761088e130478b8df918c240aa7e4c3cf20552a464b58a0b8cf225ba3b0c097022e12840e384c700f601cc1e482851bf2008c505832e822f025c0e38117088e2d746fc8bb901b22a4208bc097038e045c7038b1f21a61d843278fc8a1ab14a44c04761a1a6025c58f81c7022e381c86a800f180a25ac3b0911b8cfa25d27e4cfc9001d38be7178032a1ab025c0e381171f013f0635b8fc0a0cf0a14625505f980a003a593c66f21d61b72548c5e7050a0f2c6fc902b065e2ee44e98a0b8402003a08bc285087e0d7c6fc85e7065e2ee481580d913a6080482f4097838e0ecc04b8feb1522446c39c8b270e861d2438c87790ef6419c61683d109421f3c32a863d21aa282c490893d12ae24144ac8117126d419e88d8a91164e025c3a48359101210fc40287430e321954253871321b2419c7d7511b812e193c54891199d5e25d288bc1b9059d44568688dfea22732b4007510b894243647db8c11214300bc8065085815a1c725ddd0eb1b622eea765c28305ea3b2c389906782b221fa030c06113412a463248096923f0ac4155830100fd20163888515141a2fb22e1c7751521025e04b85c3123e19343228feb20ce201483b50678a7214fc402904f127a4212402c5391009247e04b8633012e19144b98feb0b86025c2f3861907e20f3432690a1191a15842b9893d20ce24144ac895d123e1a6c174910aa22332a488750a1894e111c8508ffca21f41fc39f436985120da283fd02d129d170e04b8feb0b861d0c83f8748a21b34344a750f9916e2a7485bcc35129d42463988d20a0ff0fc432290390f0d343607289208b87025c32285c2972f41fc5cb8d0ca1130a0c6948e56a0f70b3c05682d6a0d713744ce4c9b8d4625b22e1d09119363fac04b910f0b853e0625390f89e430b641594cb5996a3c844ad4cbb9f0241c22e1c64d0f02422475587812112129c319864d079a401465d85e70c323ffc2b08585221a32dc60882d911b6236483d88971196170a4afc95f216e41aa802c9cb139e27144de891b200a2532887cc9b1fd6025c0e384a70c3218cc7fe8a0b05b244362b0907d08e6442c80051098cf623da883c95d01ca24ba874c95b01ca24b286fc04f001d2ad62538ab4a123326c84850db824a1352848c02f1822437a790cb8d12b9326e04b8645012e18cc64d491d81ca2472755c93d129d2476501891c9b63109c6d84c9b894e3aac2138c9a9d573fac04b83cb0c323c8432690e92122436c2f385e11ffe15848839067127a41e475551079bb60aac158830b00ea01ac011803303fe401a879c209200d43a67f587812111367e2138d9ea10f0a0c17882aa9e433fac04b83f107f60f3432690e9210e0a0c79050e98f0215cc2d250df894e283281cc5732071436e1ae809721a71784866cddb189540e6253851120721362848c4a7005e43cc2c48510a11315cc8485087a09e24f483b908589ba255283ad0150af243cc28850218ae6323280ac4270aea143a803c6711cf64212790c4a721b533c618b81130191330e18d8319046e07e2644c0cb00451ef639590de86d3434c183436786320c6c1b3836903ee27ea067c0cf001d170e65d8619067219348038c8920e9025e253809684bf00cc661800e812f097c59380970b860fec3a18feb0f0e15e43de8510815302a438b45c384be2c9c04b81c70c3233c48669021220e1d2482983390ac215d46a2805921b2040c210802310120ffc114822b044a43a432b9109216a19c4868870f03ba3064790895f139e24c466d90430b853c865098f2105ca421c8449015197241e2884c6951cf6079c16c8973210f405438b8be511721c0c3988817210d441e866825f164e0d7c87cc5730a1d433612f8b27012e0fc4866874320a6161c3c350e9a1d233c287bc30b10fd33c6678825ea1cf31244be4fa7928228ee7d3894484bf129c12f8a3b21ce15e428883fb0f79439e12f857321cd3e8e7d18940a1d719bc1268674a1cf097c51d850f20a60d7a82cc95714062502810ca3b0aee143c28883fb06be169c08e905284bf43e42c4809721ce43ac87c8feb04be3f0a74ece9d0d36251c657895c9d3b2564657894284bf161401983f1219a0f242b083ff0c32097c2638f1709fe14040ff8fb519ae19d400790590d2a1c3c02b808f2041097e2c28033220e3a7400e910904be07fc338825121ee012c26b90d700fa02b40ba81e6a1ef441c86d856103fe19c434a825121ee003c036902185ca4084885d02717c9442603981810066003c143910383fe440c0074e9da20e008c03b807b00e2)) (q (ReplayFast.packedGroup 6 0x3ffe2e4800e8fb718643228a97012e1f6c06b85ef10da2c441488336952f2a5c80047db9ffe186404b864521120624148886d065e1f6c19b509589423c5c261508990da1564113822b02fa400454b832f0e220a4c14581bf04aa00cc1edc3db001d3ffe04b85ee952f0d9454b4b1190da2c440c44ffb8256041402b4a718d7629c2633ce8918cd3fe629b90a48d631ac40c446b9884e1ae43374ff1850a128400480d9148601cc705853d1fdb061c8154fe99eea377a7f3c7c51e2d3eee3dd880d04b93c8625080970f7314d4261416982d209d40cb87b89d83108c0194ea580423a9254bcd35152e22da705c517088237e4663cbb9066a092c1084cc19bbe1c4a58dc22b06c52c46115833294bb18c47e34a27895a00cc06b851689fb32e44bb4097812e3ffa1fdc909033624ea1ded02b050a088c58d41c79836141c1de4117844a19d204bc097022e140427f8561088e071c30c83fb0ae6161c2c28589212a192432a863d1c1600cc5938a27189640fc1418977206e13f4239896b1622179c46d88971c6219e4489819b1289289e7e38a53145913f648a89b7128e066c7f342e7922a27244d6895d125e23e40b782e70bf10fee3278097944e045c27e809707f614e484a83c11faa404c26e8a179336285c4d0488d849a092430b43fb944e0fec0e381170a0213f4516904b14a6425430c90b90c72194c446897292570a0c625488da06e15847dd8c13076624ac4b582c311b622343cf85df0e2e059c16c8d85211224e2529c35314b90fee08b84fd145a162c2c6876f07f600cc3628ec089fb289c04b8ff9022e111c84a85730abe041c0808105003a289c04b83a1001a002c28084fd0ac2071c1d986190b0e162439390b91fda0ffc31c8653031633045298f21198d33061878bb90662135c145809f1fd202fc16c8cc11fee2f9445c8ffb1fe142e61e08096a12b0efc04b4a27812e0e9c08b84ff21d6412a04bc117038e025c22384fd144e43041e84a278a023c5c1dec3bd144e1f121dec29104020cda08bc117001612b41d183a7077a41a63a48515141a1c4c1918dd0a097161481ac5890065405e23886daa00f15e401943bd822e0e8c1de83a70a163fe61e08fc69fe743544cf43bd8c9e045c1de90689967446c4b543bd822e0e8c256800b077a32cc28a8a0d20693fae4b58fd792de3c9e33c89709967161c08b83a3074e142c1e08fc7022e0ef41d183a70a160f042568515001632cc00e8a0d1ba243642b0800d0766186431c86531fda062c7fa8cc71e4224aa1dec117074612b428a83bd074e1d241918c4a99371cb464d8be4877b161c1de4b1b9bf20cba2f3c96f171a25c21dec3bd022e0e8c1d3850b1f8e0f0408b43bda02e0ef21e2c1ad04a90ef608b83a3074e142c256851501a228341d081c7077a18ec1e282850bce37e41a684431e4e2c6a723c9391b0b0b8c4834b1b8066099c49645e7874e0cbc58d82410bcd2c6e0068b1b04210f161de8117095a0e8c506851501a20e9c1e2863b038e361419187129b0b00340c683a707423614011844317d6391c793c6c10df6090c30b4e47801a36c601981bb21a536161d38b1b04c2179c1164b1b806624b4110832f0516391c86943bd822e0e8c2568515141a03440e38b1b050a0ef40118df9065e07f4110892d00652c6e08b83a3095a145450683a70a160f141d986190ca63fca52fc67d1fad24b623184710df5179e0fe824d1636008a1e2c0d1095a179c1e280230b0a00cc0fe8261045a0c8c85c450b895a28346d890eb0065045e08b84a7012e142c6c2892d0a1e1444841912914be30441928fdf06a608ac32780311f8e17843258f26925b36142858117094e025c0e38d5b1c0e14545068323064a24b41a987430eda1de4389800f1fbe057c2ac85850066095432a826c9fcb1dcc60f492d812e129c6c2850b1ab61454191892d21723f1a793cbeb1fc9361628584a7012e071c6c2908322520a447934d859ab6283482582911b09142e25380970a163fac521850f0a22288c52f80d70456109c00785d521e53fae0e380971ff2412c0e380971ff2129c5f791209b13289c598450b812e071c62b850b21290cb619686748a17071c04b8c570a16412a496c64f022f045c2538097038e24b47fc90071fd63622803c1c7012e045c4968ff92096045c0e38097125a3fe4285c50b144e0cc27fccc050a161d827f5d04b17df1c3c2858bee98af0a4462b4d899b1210fc5d2cd890a161d845138337040a082c0118103001e2e948404fdd964e142c76fca290661362628a83250ce91d861488760974b04b402b4a118b1a0a4c06c8d0f210124b608b84a7012e071c521850f0a22288c2138205125a081406b8a4314be08ac5089006925b3b7c19747a384ce1bea08bcfdd0ca63fe404b84a7223a356c28a80d11b123fac89281170c321d242b083b306720d4c01183c9219e24ac49889c1122e26bc3d189b89257304c69a88b9111624ac39689ab125a2e94489492b9a6a22e44458c13224e25ac49585df02de244435189129b0b0cbc1038d849ff33f743299125022e362430c83b31fe725ac7fc8ff2a23b3f746c48feb012e448c1489125094e0c3c08b81c707661864287851122520fec329902901ae0344100832f06720d4c11486fb0f06169c09c8d9722393fe669a88b91116304c4b58ff918c2) (q (ReplayFast.packedGroup 6 0x1a4445f8a4d119605bc41f85df143a1e343d983b5109e0afc6a78d8f0f250e662d888b7153a22fc5268e370e9e0e62530c421089120fe1a38e268733046c2fd845710f50c561118e4282a305444b742bf800a065c1ea85fe8233066c15f81191b2905460e38151135219f44dd8cbb12fe03cc8354151959e071c30c8ed7120e1cb4609831505c60bb449c88eb02a22dbc0c98e5a862b1a8c396871715362f9445c88bf116e293454e8b7d1b761a8c396811b08ae22740cd819900561efc41f885106ea0e6418a88588733115c1cc431584fe0c54696839714c13b5e0e3896a8007000c1ea4acf92de2b3c4b64e9d823a358607a8138959f18645674cb38a7e025c2614acf9a6a22fc5268b7d07a61a8c3969081224d1eae29a8de483ab1edc3d988110f5609740ea84e300212a9e659896e92bf026c495c3dd001d24764db8b7b137d071e0e389768e0f01cc41c420f925635820e3c0970e0e24742e385ef0c8a14340e3895f02f2060c1078a2d0e921d0c3c38421004603e45168acf001d257e04b8707123a171c2f78645038e3e6c886892b8456171c0bf88090842083a48ec973123a071c383809712be0a0c49582f1030a0abc84388090a8617bc38685c90b964364868841903ba2a9c76b8afe9ac3061c5168748925724744af892b11b61e7c30c90c89257071c32290370586257c48e847312da18648648561117e2934495495f8c9a257a65dc53f012e24024afc645038e443248ec645038e186448e864d12bd24763268645038e186423990f9123a24e2480c4a109851f963a4842110111c1e38389768a5f14c4297878c8e0f25cc32689010e0e071c32286190fca43225cbc08d001d2a2614185ef055e17242e591148fcb409c3f288b7153a22fc526861908e644bc2b08a89125626ea544c8b7153a44bc2b08473117e293430c89710cf626d4495c92b1ac23fa23f2c5c712551c1e48081c7204e191404b86190c9a1c1c3f289390c3224766c287168fcb409c48e88b7153a1f944dd89c91a92252a3f2c8b7153a2a2474e874f0fca251c34d89428fcb1a5413c88b7103e22e4417879f0b8e14342f786710cde1f940c3817f03e6108419c831d1462003c01180c1051201bc02b82ad010a0b642cb4a89916e2a7445f8a4d14061d4c3a88903128e250c1b6868d19be250c4a385c70d1614342f7818702fe083c0078421006a008c07187b309da1e4c2dd85fa8e0f25844ac895d120a24dc858869b15b61c5c38388bf116e293454e881f151124762398b97123a32ec38b8de105c63db448a49db8942276a6cac4dd10f532ee23988b7153a43ca48ec95912ba24144ad9003126d24060e38645197619348388619204e193404b9067220e30644808ff7117e22dc5268a9d103e2a240728d9512392a264ac8905126e1a6c56d819b1c4633e43a885bb0c02115c54450678b8e419a88dc1790bdd419e2538713051a0a3c8334cbb838e19143268cbaa1e7280c6f047b989421ee23f2c83111b60c5c3f28752a1ab0cfc1398316a1931c5c16c8283094e2f742e485cb0bc644547d750b1920a0b8c49b50818ac2323282fcd21200b1c944ba4ffb88e61d4a5b6cf1716d939962168e069c2342045214ce78b163b0a226c44d0661142619484230a2d11362808d9a838f025c284844d0b8e17bc3ed8c9b19ce14340e38a2d0e920d5401184211c0e417a0e3c5c7045642ac0e3874899cf171c32386ef1ad1326e6f38742889b193464d85cb089a172400780d90e1e191428490c91fb62c7c3a48a4306a615d42bc90051c22339a64dc44d139e142404b86190bde059c3ed89351936060c5168e2d0e9239944a64c9b889a19147169004889b25cc326844d0c8a142430c8c9b1fb628b41a990b0993714e458f8ffb0ac2326a7fdca431bbd113622689729fbb28b411590b0952f0de4708444d8a12025c2f786451fba05e40c18a2d0e863f6c3a48355004611340078573148511362568a97083a16842264fdd8a12025c2f787db0c8a156430c886d1fba05f40a98a2d1fb61d241aa8ce104da008c38b8489116e112454e84191b3e0d948314fdd8bde1f6c0c4822b1f37431c3a44ce7866e339c7cd4c9b99c2326c4b74e1186ee00ca6cfc291066e095406b8032974b0a4c70847db963e061c516450d895a382a284c7db0b8e19142868d9f0a123a2409780328a13367c59384290a1213fc2108ba51fb914363ed85c70c8a3fec25684af20be109c2868a31041a1d843388e890db93fee04b86450fb6359c2e38e0b1ff6417c86a8421084e08340be86711446008c36e8e891ba93fee14980d92112290c28b90ab1d12108421380231ff600ca86ac09720cf003c705c429076219bc2378b268fb71f6c322907c8fb71c9c32287db20ce382c80087270ac244bc46d879f0bc60a14239861917ca0b64157864d0b92172c86882d91bfe40bc869c06b1bbd382e80085e30b961c3414290d305b237f40108e0b1bbd434e38684730c321c5c45b8a9d1bbe1d4c1b29088a0cf419c3ed4e0b850a03647058a42a19f0f741d847db8c9a1f6a860d0d1099142e602e88eaa14b12b454bc5110a1e034420e80228fb7191423987270c322a5c3ed870d0e1e172c6ef80d921120cdc3e28561042244bc12488db0f3e40045f28ff705b20b3a844c0d914861f1419885171e2e3fe408384410abd) (ReplayFast.packedGroup 6 0x3dac35b8da9020a041c5a182f31bce19c472183690561379e38785d5031642726d4cea51ed63f041b0870f0baa062c1588d6180d6003a3d1c285213a3a9435b855f0916307c3d148ed8ca61e9c7529067050a017484e8fc10e1a17542e988ec98931d7c79285169537161c478c00f011e1352476c285001e01ac06c8f9c8f4f01740f3c7770d6e15dc3b141c7840a1b543d3405d92ee071c4b5805d12e503ce2638901131e3eda02ec05d01e6025c0f38a9b189221c41fac3f511e223b2624c7b9227e19e48494a9b81e6079c02e913b0a7e14e48a18c4909c223c626e88f087eb138c270897a83cf44ec02e81e711ea0fd404b887109c225fa1fac53903a9079e079913b03ce01741fa8fda8fcb129c28884d5009e37421fac097094e03d4790857320ea14446b083f50b4d1b561028ba483cf186407987e5227614fc29c87871bce431c34d8097094e03d402e8545010628b40f385610b0a140427f8fb5164e1c3c00780570136410c5f28731203d079e0f383f91919079e0e380f30cae017404b84a701ea186489d853f0a721e1c863869b153636a451685430e8a08a40f382d90daa1c5a54dc4a703262a6c17281a919e7415c26a4a838492056c0e146d5894e22fc526884115060f4c247846309a502363988cf280bb03cc7eb897301e601743c3808d0e8644ea02ecfdd0daa02343f2913b0c32025c7908a2b12da017445f8a4d10820f4c81c4fdd81e625c27c0c4211455017638b805d20852a0e30c85b10d36025c54146d5a2761d24046c7e52276071c07986570c3214fc51685391b523f741a982250452285404682d905ee1c5c45b8a9d1a0e3e02046c01303ce341c4b6819300262a6c82181a9001e023405e86d502422d02863c9a109ba260a7eec0f3218e44ea7c0cc3512aa13744a84da981e644ec29c8fdc8fcb03cc3f289c7227636a472687870a72025c3a4853910123c862448a608fcb44ec0e380f30cae1f9489d80f30f0e3932776c4a70506226472d8d290b0a162457f4e4d9dda1d0a3f2cf210a723e041af8e4d227e282c29c87e51f0144fe89f89829c9b3f5c2538573220614e42888f810842202472689d3209907560ea899ca28726848a0c4e311f1086e10d897c96e30b7c5b8513f89c223e289ec20d02c944ee07981c7223144e62ea81649ebb26dc7ae89a8a26f03f407f82aca207313c6ed5065a0da25d2726c181094e03d46ed8e4d001217547da8d732206419289ac03b00cd44ce1e98b0ca0cf062c0ac815520cd03ce0798976a263064c54d4c8f8522323a897c20b1749449e1488334a24b09c439685b102de0b6c5fd84b71129448e1258330a23b09cc3f450fb83fa0cba87cc1f30ccd43ce35d8cd6896f222c40b84b710b143665c8911e90bb1cb442e50cf945a13fc28090c4a19328ac3a550c586a6081460d870f066938f61468e3ca17338c411d8752996732cc28b40f38ca603ca856c5d50d7242b27b5c00d0ba63daa858c00f215b00cc35d90b4a11305d4101822c9c9b003c6ed806b1c99074e14481d2a10310846025071820a008a835c365066d3af614990891d7a00ca833ced5084219d280ac0231bf204141594ed5850a3b540115005869a0994102818104593e6e29f88709807174c6014f6da15a19ca79bc4a701b20a4c84488a7066e32fe2c4820b0065166e2ea8cbe821b04342cd4ed785264222713c073222503ce07989729b57064c1674cb3980a4122079c1c701e625aa07ac5d30852433a079c0f3094232cc07a45699e2e128403d84c681eb03d44b641d589c623d207ac0f31e42025c07a86e10c32241c80285691a6a338489388b9117e1abc46587a112d224844ba816f18f21a3c34881d48ad3276c11acd2d12d103d607a896c82a3108424583c90a7a112207ad005120e186407a82350e2d03d630c88bf149a066445c88cb012e0544079856101ea25d44b486910d1e15a42b589f9143a31e449089db1a5b138c47546ef9bf20a144388d2d1e2d03d62508535155e379479b90151c321bbc07a811d012e04e485a84c5023301b400740f392da03cc08c4d2d840a34b43394d959b1e2592696c50706692dbe210848b0a8611221ebc4210916112215fc8090e9104660e3896b120e259408c8d8e83a70124158411996de15cc0a8811912ca401430c871712ea22dc54e875506ca2c9430c848d07ae074c15f8cb7124232966fc8285101b0cc419780d119751e9e50a800e823303cc08c474fa18a242211ac2e305da1e9a079c96501e6363a08cc11912d908ce11a8ca5046608ec0e743d7812e1d3a08cc119120d074e57c809d1e4634b208cc5610c3204640e9871705c60bb440684dd07ad074e08c8ed703a60b8c1768d9507af15841eb4d958ac21374406c93f1b2e23c23d3c5611272365c47541d38dc236ac3488619117e29340cc87a10ac2363c4bd85690ad61eec3d3880d04ba138c00888ed03a6365c1fd4d8f89ba25a2437c5d310dd34b62538c8d159e13521fac3f51919046630c811916de1c5a08cced702a204644ba419983321abc718439989c223f208cc965116e2a7430c88bf149a38dc392859509d20e643a98ae90d2a21ec08c8b6f85c60bb485c8938823322dc40f84e902322dba65dc20500452dbe08585611272323457c8acf87c20f7404d90fa8e9f108429b8448857f16c445c888b0d1e)))) (q (q (ReplayFast.packedGroup 6 0x2ffe865895090732be441ac50f106a145a281ca2d0a063ed2418c8310631071e0e389728fcb05f42f741c7894e01c45ff81c71ba220e45eb87e49ba3017441c8bff1c22071a5d0c96512422e844754c0788d610b20f2c1852135071e02e883917fe301c0f281c716df144480c84d4838f01740e38c4d0a86151426a8ea10a2e37446d48b6e9ba33134652809b05963b0452b800e83cb129c5ff81e51c861444287846b1ba1390e5ff81e510720174708c5430a8a224c5b74dd189aa3a8400f84d307ba10b20f2c83900ba07940e387e58fca1d226d4c02f2081079641c85450a862ffc02e81e500622dba652c3810ed5079602e81e50066071e0e38c4c83cb20e42a2805d005e108c0f283851899108e017800b0846036c28b41e580e22ffc32b883900ba1d8c3a0802f012e15145168d8d0e262e442eb80db02c6056428b822d1d2a119c0f2840297ff129c41c807117fe195c2e380970bde083c4368675084232943a48511045603e40114ca5907201c45ff865700ba171c65280970bde083c43686710d9e28b40be8d7497ff20e402e8bff180f14e456a4bff894e301c41c8da90a22143c33487130e92014c5ff8dd09aeb13546ba8de7813200ca53bca77019136a641c853f1b2935d607a800e980f129c02e8839180e38447268da90ed6281c7c74c0780ba20e460388b7103e35d48218c191bcd301e60386190e2e0fd46cb90431c2339347fe80f509aa31346568ea9001e013c2888a2d0e8206047f74de789aa31340428365057624e26bac05d1aea1daa6d4ca2d0e82361e0c090869aeb3ff407a84d501360b2c00785d51895301e250853f0a22414c70c8b430a1d20e64ba8071107241b25ebc02f005a1b6241cc05d10721b3c60385c7194a2f5a69acff91dca143a41cc05d180e025c41c4bf3809e2fcc28b84410a21224e237889297af025c2e384a701ea1354389803301322f5c0074cbd87c2423241cc8390ed531266248766994b1b3464b4c4984a6129c0e38a69112600ca603cc0712e9308e090812b0179301e0388eae97ff129c86d851097fb3ea426a4b858db21daa5b7c4d5211a3a841ee8b84968710846ba4a9b8ede28da530c37f001e292e2578ed680e319140384a23823a00ca508c4410a2d23b64a883fb19b224ea437c72b21a920e62e38e890ce2373c2f7407180e225ca3e3c73522391e9e36280328f470d943b4473b85d22212381c37b1e8d079e2c381e68de714047f346f19da200ca377c83910fe0abc0bd8f168ad33fcc4e141e7894e079a159cec1085901c603882b300b913161c087648567423425385871d3e13520f3cd9b215e071e2c38c2280e301743b78071154d05462cd800e80e3017435b82b300ba1dbc0e3856906ba079c04b86530dde162c2c690ad031a1bc4285803302a2128400786f3004601c426246f383fe1bca378c58d0b161e9c78b46ef83ce05442b484a1012e017435b86ef1c3214446ba900d10711bbe02e8d9b03ce3c5c02e876f038e15a41ae86530d6e35cc0c686f303fe12843e3800f0dde308c01946ef8942025c21385170d730124264456983ce128402e86ef1e2e288c508850b140e1634858450b8ba610a4285444d94ea24820f3c65303cd0f5e38680d917fe2e920f3c1c700ba079c1eb8a2d17010f5e02e81c7089a15a40f3809707ae008c7b586b70d7115a602e86b70ad21754338866f02c2301a2b4c61900ba071c22681e70d6e1bc407d8105189a14647b58d351172232c00784af19c21adc1b28eef0ce21c3c02b8085025642cc1c08975221e1cec2b446f1838e079c2268ff911d911360e381e7012e0174226876f16de28b4864444d838e079c02e844d0de2034402e8703215a0dfc3b0470380ba161c381444d80ba1adc7fc8ca1089a339c52d8764889b017435b87a3003e10848408fc10ce61c343878c4908991e8e02e802301a21e8c6cd870306fe42b23d1c75f09fe20343878bfc8e0701746cd8a5b084e292a0f3c05d0d6e1bbc0f3876f19ce1d8c3b2858d197a13fc5c041e780ba1bbc35b8d73031a0d740f38ce70ec61d942c68fef0065079e02e81e71d4a1bbc1ae86b71ae6063437981ff147a38648458d9a8ddf017435b82050ce219cc2138a5b17de366a2b4c8b7103e22e4465873f0e061cac15d8936838f071c0a886ef0ad2008a377c05d038e025c0a886b70dde21c43d1876319ce21ba3d1c05d0d6e35cc04b87a3021e366c437c58d0f4f13fc88280328f47128402e875f0f8e277c00742b38b0e1d8a0e9c4ad10dd071e0e9801d00ba1adc0e38f6b003e0acc35cc6b9215a16346ba8d868d73033c51886b883a71e9c0e983f48d73161c28841d380ba1adc04b82b307ae008c6b987a30d7219c433790ed044a088c214800f095e074c019858d0a211e8e02e870d0ba62a6a0e3c2b300ba1adc14281c7003e00740688ca51daa343c1bf908f041a384468946f1812e1adc011842114c2423c3788764838f0acc04b805d0d6e0f5c0118df91ae6071a159c05d05661dbc7264369811e003a159c7a71d4a017435b865306d21e8c4768105020e379c35c86710cde390c27f82b306163e3c6cd48ed9d4a01742af88ed08423bca3d1c6531d4a017483387a311da007c07d8107202a2c2418548ed9d4a017435b8fc10abe1c342ea84210ce6312462643698ca61e9c02e88ed1d4a) (q (ReplayFast.packedGroup 6 0x1842948bbb0ba61754007901d176e0f5c6508a42976f036445385610b122edc0198339225d42061158190976f1ce43928bb720bd2eee5098417094e2eec73184a72241365e1bc803297771ce45dd4b53812a2d4a509ca1312e932fe1458d9705f634a42c28a969427420464d870f1426036485588a7066a32fc1eb50ab8e8228ac2108e06a103129c389850d85220a4c007850b219e2f0a20bc4170f0a129c59882930522171c38d800f012e143220bc4170b8e28ac85587488a0f141c60d4b9b97361d4a23cc4790e7d105e8408a31082d0bfe0c282fe9c7b0dec71e50a5948642940074e0b81b21c341eb8e0b0a2d442e328871ea20f0ce45db50bf82a242a668780328dab0d4485f86d5001d382e2108df8977712b42148bbb1c1643ac8548e92a17f28b458f4a618b1a2982659c1870bd52e461e58c1c882f171c21090eb164e2eec854841719651f6e1428df91bfa0ab40c38075004515161428e4d06a22e448819107163e150c2a28a2d0fb6247c6fe84af01b22e9438c8ae103fa42fc2f8510786a20a1417a87db0555440e2e387db21eb17bc04b85eaa15728b41028c1b2156141e2838332a1e31f141084ee99dd217a42f8822b04461f942e48ba5001d43b614582cea1b70be463550d58c862fda865c58d21930dfc3b350c784e2204a5c8c76d193529b65c88a6c9a1f0dfc859415182a20a4c06c8d0ea167035c3b0802d0b1a289c53050b18caa3922513c429144d0546367820b02a2174c7b6c4290ced043e2c5810f084e1b345338a311ed942be14982190f8a3a3402b4e8b85160b4474582d6a1471d4434a859a9c4b174c712509b805a035c288851708823284752855f066a041475e909b085a0034108509b8852083400750938e561cc44e84ceb8e6209e467541c3830a3ff40f881ed0486070a847c9071f2a24e283ac38120e93e2617b8f889fbb19447ee508b8ef61d0a83ac7730d8a1d92833c5c71d11414e3218ac099230f2c0114735891a32421b3c73506cd37ce3468df29f53004c87a4f2980123ca2544c0091f5117862f08a88a08f16540034f99825e3e627dcc3eb1f713e5631190469dc70bf47ca4ed78dc23b5a147c28f1dc540e63be9027966607843a144558e5e11521b3c27906cd2f8e5158be29be71cac6f94ebd81b23af2794cf2901c103b63a680ec9f530a3c7d44a898b8a2a22663c285198d0f9e24f83e69f3300b47cc4e378c3a38da00bc297002d06762de819c87b728c41ed41998c3e06621dec02107794026260910a9f73173c8514e0f825e383a717c2911c5d30961f08c249f5716e47dc4abd8e5e2af27cac49f1f5522462c388909e1f0dec7874efb8e22440a776c2f31dd9054636781509daf17cc76b40f5895a03d20b4c5bd02d11ef613987bc96571cac5954b898ba22e22770c57d1f29374e2e58ee096df128477d4a778ae629da3f2c5cb0fc91f7e14b90428d4f1d34813469d8746374a0cec69d033a17f2162c6a70342402212ac0391985078e0e3825520722dbc11881e31ed6129c26a871f106a37c474a835f0811078e0e3825520722dbc253823109aa134c38f871b106a0f7474a82c506be10247a080b1060a16fc0f181df0a2228b43a09089045a003c336805118950b162e387df18960144162815705293dae2e3820f0bd52dbe7b58255094e2dba820cc591011257e26a895f09a53dae12a8543094e13547b584d2a0732bcc12a502d8eda1c6a12ac4a704aa071c26a84d307c20f7441a902d17e630446ef85e8a05b171c38985eb00a2055c007444b8896269a80cc4df11f140560c290869ffb05fc5ac4ff9888e17a27f9c6a31ab223645f84fe7982217a27eec3030e453f6e8758dcf0ce917b60b385ec9faf36a43b54e438212048409e425584aa25d2539c61f14e531263ba871a84ab09544b54a77894e135426987751d3d095612a8e6e889b0c0438f4255889a1dfc12a42dd85ba23aa226c44d12e90b9e34382e6905b23cc26f899a889b3abc22681c715811136226911890370c0424bcd7f12c911364b6896912ea206c24b882d12ca14a4226482d894e0bd418085110b7e135240dc1c70e3d03de02480f700fd125e4b68969038e1c7c28c844d038e1c7c25384d31d4a32046f8910307ba2d7440d84450abe041484e8dcd02b21c4a226c4e9129e259416c893d05f225ac2d88977204e25d465c8c19222240b446788c91032204c54e882d092e36ec5a28753062e0c64490844d0d5e02946b88a7684ab1c6c0e3c2551c86071c3b68c49181509560e3864904a93ea604d8dfe9ccf192c04b82f51cce3ea212ac1c71c8608c40e3865504aa3aaa779c93d12b109567798e4304aa129c26a883509a60ea4233842d003e150c75085109f831dec57d4255838e390c12a87791c993ea632582f515122f72721c1c70c92390c88c4f9da20e272a7b5c3e107ba10b441a4f47849e070a792c9ad0d3626ca790c02f21e132ae2e58caa9de719540e34ee5a0b226ca76bc4730d2e2712544c5e315112fb607d8bec9bdf05fc6f74e67951212bc256817f001d35d61438e668cd3434443f4255894e071c26983dd07c2440c26a8ffd1c2232b438988351aea06fc86886690cda0e1c12a826d044f089c11482b09dab19ec4d54ec182a6003a721c64f038d384617a8cad05063b2c3898dff0ba643426e8c00b013d) (ReplayFast.packedGroup 6 0xaee040857303c6151425384d509a632e46228eb507c20f747e38085094e24dc40d800f21a23e8c79b829301b2023c75e82dd04e20d9453982bb0672208440b882d0cb932e6253857309a632fc3ab83dd12be362420b465d8cba23f2658c5451f8d2c761498b1c99371c947194c6384ce0884114832e9723091c12086709417171c60d482d84e2395232ec65d11f1206e1458e25126e003c06c8a4b0a2e109c54b47278d76035c5258761001d1aee016802f144d15163bd8c9a8103129c040858703c6423426a83e107ba3a7c3b6877303de00cc1be81511496003c65f8fc683cf079c38d41ef805e29241bf90b317ad06462e48bdc82af0644662408384c606b40f7408182ae0204327871f103625a2040c08303c615840ab808115e6151475585698ca239222a2d0a712ea1a9c4b48cb711b2232c50591108103020c0ab882d01023bda0acc981133e137c47b408382ae193c2538a890e3e020c2a282851be20c0438986bb176e0f841ee8b910e4e105c86c89750bae15842c4803302b2318c19c85691961318e142891f01a229ca5c8c4a7050a1c4c49b800f01b2382c2c484d10066015c1528a728d770c0414284a70b8e32ac2e48417001e16142c480d9006629cc6fc82a31721151604181570c9e1c7c5448545060a1aec5538a890c9e129c3ab85850b1232e465f8c63001d32fe2e58e629973129c14980d9011e00cc02b806914e6328458d8e0718223072539d12306691d5e26a84d3011e0f746ef8e63001d1aee0ab864f0e3e020c2a283051512129c3ab8937197215842c285890d76003c14980d9011e1c4c26b80570b5e0f4c02c8cbf137a246c49a894d136605bc5394cbf92ea25a45058cbe8d77174c214904b0d76349a65fc7251e6e00cc1b2820b0eaa441c5d24cb9894e3a4c26a80f506d1020e0ab864f0e3e2a24253828b1c5a0bd47a08cb901062edc86c83e107ba003c54b8163065e32fc65084d10a1e3a4c216843d0811020e14584a70b92172c0414cb98516129c49b8e250107257c00780832095315637f86f5048e099a5a8c00f011e135a544c7791935297e04e8032941714a44b2479d801e027c62a45698ad21e7446445698e7e297c2b4493785223682416c2f9221515160ab86511c92333220bc4a709a6135420b83e10a891d5e86a8b31078228a2136ca13001d055e4bb8d9f15121d5c0ab801504da078c2c485850ac2129c755897112da253c3988cb912d61a1c5f0897507a6135c221809f10022dac004887f0e3239323abc9771b3e055c00a8a8904da078c2c285611996236c41188971dd225c44b68ca30c920b6438d87851ed63b6c65c896f11da110c1e988bd0c06188c47184df1e0d110e20384050886123a0abc9771b3e2a2413681e30ac2055c75583010e3e25c466588db112e25b44b58a0b094e32b441643fb97fe25f41fd8756905b129c4b58b511081055e13681e30ac22a2466588db112e367c3248e691a223e743c28157127a43a477989051f2a24da0abc5850b8e2cb46258b2702ae062427f882c9b3f42c46664cdb8b2e253a666c49712d11fae3f581729997336c4a74b5187a6135c047800f012e074a544c26d094e2c5c0408eab05060bd472b8b5118962a2476581591ea90206253809505f61c7c04083f909ad2d4617a8e670e3d0206776809505f62a24040482d84561d222acc211066515162df83d78a2e3ac428843038f0a3442136c3d704da1e146888fc684db0f5c253830321b20f5c18184a70a8a09b42ac85610b12027c26b83d31ee641a446d8897105a25fc4be8841130520b64168e99108240644d04559894e135420b85bf013e145c288802f1d6109b62a2830307ae1564253828b17d62c5c136904b06ee32fc2688f732096158400a84a717d62d445db8719193532fe6668be382be0b5a5dbc405074e39fa5a8c3770e3e43b430c819312da3f8c4b7426d894e2fac1458c8d0756003c0af816307c22a5c6cf832f045209b251dc28b06ee3a3a45ecfd116f9151618183d71faa0f5c18184a7216232fc4b58545117a158465f896b1476332c80e454589a60f740078bb70a8a0d445a84bb78602151645e8a3b12da2484483896f19964492181c30312c9112e0c185f086072edc2e585c90e1e15141eb800f01b22f8c2c2858900660c0c0418ee90b92129c2e5800f01b22f8c2c2858900661c3c04780571946192468880b51c36381c6088e950811020e06c84a7197e026c1bb80570662040c041430387ae2edc2e485cb001e03645f185850b1200cc2b085450c9631ac38d82d905f20c0c2258e1b945a1d040fe8ba48897381c60885f102ce112c83488db2156386c13889209c37386c49f5069a0d225b2855c819174141a642e896e97c7129c26984d517e6119c28b4bb7976e129c5f5854517c63ba61828ca297c715142538beb0e260a441498be30b0a41a42a1848f001e19241e08ee8a0d3129c389829305223214007501d92da241c4b7819b1fc532168348749083a28aa5f1c4a7001e134c1d083a90bd2143c2a18be30e8a1c646514bbb990a28b25dbc64b094e1c4c149829117d631ac0078303082e162404f84d714270e842f44417894e134c26a83a90b7e145a1ebc4a707ae0a1465687131c4a1b540078f3701b2382c4538589152e00cc68c820b174a37e4210867287af259420b8a130e72))) (q (ReplayFast.packedGroup 6 0x2844007429383ce128451c893702a20a4c2c5800f147a289a543c5c50e2618c481981ef852607ba530c6bd1f8d29760d7861494b30a14815834d04460cd2529c3a9178928b62e7871293ff17146ab482d9f363f1a0f7cb49001d079e25081e70eda1dcc0f7858712be35e46d18fc683df20b40f387730eda12842c381ef13fe105c3ab8fc693ff12840a889370066162e250858b0d9a109c64b85170ba6412207ec13b01fa0404263482d8942161c0e3882d0e3e29ac5e68093011e02b441a83a91da200cc0078a1b087e10b436790b4905b161c0e381e70ee61db420b8d1b22310a56005800d052a329a303c06d0991170e3b98fc68b1b1b3452d41e783ce28dc4ba8d111d5d15663658de28a2733041d48cc48847309c43f43ad8a2e143c07d842283a7020402b81d30b1a0dfc8658fb30b861db41d682910a0f129c7ef43ad81ae0dfc2c6802d005e298439384ad050a14441d68ea50ab1074e02b81d30ee63f94673803283a7015c2c381d28a0b1db47e344198b8a3f1a1f4c30110f1074e0e980570102141c20c83e90c62144c28280328a8744dc09d4513810218c40e984190ace074c20c808100ae141c019805701021b44518800f13fe302c74944198102015c2838009095e036452180330a2e1b44213841918162e92283c37d1db90fa604083e90ba2015c01986d1197233043b581530a0e2d5c416450787d200cc04080570a0b1b44605851287d3015c0408567001e0fa45348edd00650fa636883e90c1d074e02b80810eea15dc2e18b0514b1015e040850503a6173c2e885cd00ae035c097850080af015c04081d30a0a16142b3803306ee3e5a02bc6070a0e2a24040863703a617342e885cf0e1e1c34282856701b2142401886c114e628b402b861515fe150a02bc4d100ae0a9438f4a2d993e3284732488d8b8a1c341f28bb709ae1c7c05880148c0f020453e85078a0e18f40404509871a1c9a283c08107ca02040e985cd0ba2173c38785050a0e00c4238800f01b21c9c284838c8a0f141c57f8bc30c29141e28380330c2a003c2a1c2491639141e80b824d163a003a280c02d001e0a4c39341d38a0a02040e9863704da14045b290348a03020428281d30b1218dc1368a690a02003c01985431639140631b826d00162ad2136c46d08e2183a0e9cfcf094e074c28385050b1202042828d89001e00cc6bd8fb9111a14045298333145a09b451545019b121404642426d883a14520e9c4a7010240cc0408bd30a0e14141368a5d1b8600cc06b8a87001e10a433780970c0e074a52ec26d14ba020255acd7b198909b61368cfa950f04b409790ae8e4f43c419b426d8102141c2828579198a29a480387270a863f1c58e826c8e4f1b2c1058677163a344a2a2c247048618422a1c249049a1842289c5131f8d141e2c285058102141428385430b9a1c342a28a110acd150e04085070b9a171439345078a0a020428385430a8b18dc3bf86bf1b71150e04085050a0e15145438a5d0a8602042828507150e151465c81530bd63f1a2a1c0810a0e2a1c55a854301012ad60408507146200c465c8cc10a2e036400783e90c1e119455a8beb03752ad620381db0e3d141e04085070c6e29ec2824507894e141a2a1c5050a8a2972283c5430a0a1514040850714ba141c0408a311b42284400783a10bd21c9e65885048a0f129c28346bb87de169a283c5431462020470586bb2241141604085051512141c38685d10b9a159c06c8a431422145c752803108321c9a508c0d91422290a283c0810a0a18dc5a580810a0a18dc55a82911512141c53484a719190eb665083ad193f007c64f4ab58102141431b8a31156a1afc660860f0a2e0fa48244ab58a0a2a2428380810c6e29a409580d7191a145c149800f07522ad25d2cea50e4f157c10881071749141639385050e1a02042e885cf001e036428b8467006200bc2838f750719142630a82c70e3d141639380810a121414693851314ba02042898cb902a62d5c7e34513884e144a693c5090a870a447ef80808a271b2453345058a0e142404082910e261c9c018802f071a2f1c28983210a0a1d22289c5430a252f1e23584671711150e1488543145a28ac517c201066914262838727146236243898509001d1c9e0408a2f0e1a17343938d2701b228465088bc699f71e1438d4c8d97a6426a534ccc515fe29a43084a2f8a0e02047e78a2e9787094c36d4a2f9b1228bc6c48c8d0e262fac19485171786003c1d48cfb04a6093c30b4bc39786003a6c4c4af223d323600784ad0e260ca428b8bc3075236824ffc3e913fd1c9e2b380808a0f020464684a71c5a141c5258e930ace1c9c6498d888e4f020425385071496159c6468e931c5a1c9c6c4ce631d4a003c6bd83b10882157c6ea888d0421141e0408e2d094e141c1f684d28a0f150c28385cd1b11141e2a184a70a0e2f1c70d4e2d894e290c2b38e1b8e260a446bd84d28e4f1c9c705cdc300653686309860f04a21b6a6c4cbc70acd349e0408a430acd33ee36d8cfa8a0f150c5158a2d040a141a662c6131cf6183a646c0810b8a129c65f8713052635ec6464cc188d6119c3074cb98c2211bc3094a3b879628aa416c51701b20ca4660481b8efe3f7215dc2f91475078e2338400810302042b981e3094e1354269854504720aec14283e122321c4c5988bf31bbd) (q (ReplayFast.packedGroup 6 0x14a488741e7929e1f1c49041e387ee1be20a8c5b30f8d01c63208a5c80db01b403885770eee1eaa06ac12b0ed501c60f18f1700da035435b8d731806161c2508071001e026426a407181aa079c036807102a2078c35b8f17006612142138c2683c7128406a8a0702a2161c03686b7168600ca0a8c58703ce01b403880d50d6e128401681511e2e300c13090ad0df2134c26a83ef2181054625085870a2203540a8905481ab03542c381e700da01c425084751e2e14f40f183cd077e130416381ed05062f7411383db0d7a40a436185d7106a3e3c5f143db80da1284652876b0df2380c242803283db161c20b858701aa11d478b853d03c60efc26082c700da12840f690290d8a1b0c28b8835144602dc1f98890860f3c7c38b41ed8b0e035423a8f170a7a078c1df84c1058e3f5c2c380d508ea3c5c29e81e3077e130416381e700da01c425081ed1c061daa0f6c4a1077e289c2608f170a8204ec01980b704c207b2163d02b14b205ec82441e388ea3c5c06a81e700da01c45b2830701aa161c0f3806d00e212841ed81e30d8a162a0f1c28300da32943b583830066078c536807307c60fc416386ee83c712840f18ea687b703544ed83da860f03544ed84750a7a3c5c0f3806d00e20a146fc8ca1110200cc36182851bf222040198485060e102223ac4a112021f3c0f384a101aa161c2878901182201b42429029079201c4142908322523d246fc817b147a2e9a184c013016d035606a83cd06110f163618c4281ab0f1406a858700da12841ed84750ed6162e3618e79006511d61e283db01aa161c25083830de10fc60d883e287b7161c20b43c592023c5c0f3806d00e21284184817d0bd20ebe3038ffe875b0acc28b435d84221baa183ca3d0029078e24281e281ab079c0368587094200c401686c5120215041838ca506ba002c5f983d7201a105c09d80d486bb0c1c480853d005a00c42c381e700da01c42508ea7085a0ebc2f4830980da2a6c553430780da1b141be8c4c84af0fbc37c40718c7201c20f6c3fd0df105d635e86390c2905761c081b3051a0b5a06dc2f70026020a06acfa9060e02e2055c263078901b60558577155e01b40248d4480db01b425080ab0aee14d470c911300da02ac2bb8aaf094214d45038e1902ba0354019800f206204747d985a707fa02ac2bb8a37094201b429a8a071a1e2abc08e835d0b4e11d40f38acb1f8627540928d35098e368c02c898f1832275c05e8717060e22e445f8817115235cc34a908904ae1bb464b910081ab1ee4055c06d094202ac1e480db0b0e07b4144807307b605d418483ad01aa438a1d6c033193a1b341d68f16861302ac1e480db00da161c1ed8a4a83db02ac06d83bf00da1284889415d805a43f206dc58701b601b40f384a102ba3b4426a8099142200ca0bac15115b505762c380db094214fc73e851081eb18ac48a40db80da161c06d84a10b16344a06dc1e701560f342c380f513aa0f241df806d0942036c1f88d0f001e071c2ea8da313be00747e181ed00fa134c6078e61098e0f4c1f9869502ba14640ba88a51fed07b625083f10b0e3a420bac175061207b24efcc8916d90fc605583bf21fe01b206dc587094214fc28880db024a128426a40db8942161c29f851101560f2480880231412036a07ac3bf00da12845a48fb30b9a1b1c503903114d20fc412f40ab894202ac4ef80ab00da128407a91128157161c4808a89094202ac7688de709a902ae25080ab1f15229645c88bf119629347ae85fb0b6226b44ab88a5136102ae2c38901151201b45a4853f0a7a12846738d13091e02aa689c02f084e3a9a673c06d15b7162c8544a8980da14fc525c1e714231b3c60740ab838e1284264840901561352416c3811f2101b60368acb15110f6e29f82be80db01b41ed83cd1f8d01b61ed806d0d7340243f843db8b0e20b40368d01038e17a42e584a10b92003c35c851705663a5420042b388ce0ea41eb40d997ae049c3b5406d8b0e01b406c8ff105660a1478b834d194222041ed80328567161c06c806d079a3fc414284a10a1e144406b8a1100420d3444083db056528466f790a491030df487d40d99f8e01b429f8b1e80db161c0f38881079a240429f80d900da400206cc4a1149501b62c38881079a12842648a1107b6036403685171d2a119c20084030c9a0052508c881079a128426480590b0e240456d8a111bc23b1416f82711bbe32c62f485ef0c32059c554caa90e2d0f6e1e684a11bbe398c1ed4adb950a14fc78b83cd0942270c4e489bb0b721a5c658891915b6252c525c28b06f635e43898a4b1ffd32c60c18c7299430dfc06b87c4910341cc4404c97939224bc19f895c991b0f7c1d84c85925e189c4944bc1985a1d22440cfc70e9228ac1a983c921290eb66b984a10062109c1d6800f0ce62f040398dcf11012d0e70c8b4294cf061c6b3458b8d9a109c533858a9687143c5a18510941314fc5044c278ce6088437c4ba585e60b425b2c1870be12d660118749045617aa5abcf61136d05f60be8b5896931b1c3b181e70a7e1e2258ec5c519823f9a55ac9c90c4e26c2544cfc7146f1dc451b4a3d84ca1be2149cfb70985079e0f384a10b0e29ac5e683ed07d60a4c51386c714723ecc028800f071242d2513c835085a0f5c00f8ea08527079c2c38bcd07d60fb425090330526) (ReplayFast.packedGroup 6 0x1c7c3288784953713242238c1695330f9473f8bb7074a2f143098a0104a235524a9c01305fa024c0478953001d2a26268812d198929de1368cc5025a135a284c283050e2dac6bd85088a870c041418bb31a5204842a14a6d87ca2e8c0e484651b4129762e28d0314973bfc3094a3d802a10224f2caf51b26024c390428f93ca0fac0d886350b8a32e423a828f001e0a346198dd314bd16ae22382b1213a13042ab41398b4a16ac080813894272b1438b4117820e174c08b48a1820e174c2f78117888e0e8c08b802290ff15845e44497803a156a04cc497093e026241ac5cd17a5026604c86370e8e1ba42e686b518da2282211c87f008e108a24bc8350c6e113424b48a18b9a228241aca7d12d11b0619a832f024e346227ec4fd129d026604c817f1ac902662e2863701321b045098d028d831b0404c47f192ea148c4b240998c6e02646a146c18b8a18dc2f486c115620e843098b21037502666ed85c51aca2d2c0bf82a7001e02641f28cc4813312ac04c8d3f09a91a9e2be85a48a1b1f14746833088971c9439f843501d23c6a03ec44b0ac229ac042850d2222146460b805914da2afc03e450d94ee233a225c725093e112c02c84c70a3220d2284c12d09a5112e3538cb711b620644ba807d9832248414e833f129d012e51a876d0ef6195438f8e4905f228f402583cd00f90e1e539850880fb1954438844b185d012e32a871f05f22a947248a350eda292c24f807d10e213247cd8f8b0aa230bc4c780090016011c02590d714d61c4c1e98ee70ac2175c862850c80fb19547248aa50e3e0be451a8a4b00fa2a041f0876d14d61dec1e983870b2604a41c483c9077e1fc4406ca2b1dbd1fc6535856115020f4c28643878ac20f243b6849f0fe229742c4898f1ab60e1c286c9771996236c44b880d0e621432406c95d12ae21044ac450d89fa25b44b58be112e10e1e2868a2b101a0ace539838c80fb195438f82f9154a392403e87f10a7e36bc096880080fb19547248aa50e3e0be416c8a3514962a2403e8553182e392c6ec85530e9101f61e48a89179a3b9c76685bf077e1db4011807d1c960264028803315321d04539838680fb16fc042876d093e003c03e84c70e823ed4517897708e629b441188db056641a254ccecd010a1db424f80091c96026402880330f8a1c4c4bb85d719ba335c34a8a6d1046236c69082b3986a0aca544c0850eda1dec24f8561025a200404f8593098e00c43a0838d17d225dc66588db14ef208c536ccdb127128be1488a2e94bb1fc429f8aee949719443bc871a947b37745498bc9008e02643f88593199e11c40ed8f52946f061c0114a278b96257a4cbc71109523b04155439d873a265c4d2851b130d288e3bd8de89257025414582f306a22c7c3a28e5b055a0aac2cf806b02a624aa42fc85f00f21d0440483c909992846660842c941331640114a078e1e1c441d8492b925613624f6c58f09a50176036805c93bf12242018b5d0b4d254e00681771ffa2d5401983e11cfd231e17582771cbd22ae23284710b5522960bf886b894621aa05fc07b06023c4405f48938ef6409a2a6c54d101120e60b08b28906b32dc59b91108f571c440e645c39d3e134a098c75b0eba04c22bbc4d309ae163c2c88051001e00cc36788c6856714fc2a489530aca25520e3c06d0b0a0f946d0410f89860f24799406d80da29dc4b982b300da15dc0878e85038d0f8e45586f6838f043c036857718f6161c019812b15f1043e15981c7084e043c0368577094e20e20e3c2b3038e01b42bb84c514be0f8a262c6cf1949071e0368777056613144b8893900da15dc3b890bf038e129c1f18835085202144ba894f12da09e431085c300661b3c626836515fe091420689070f562ddc4f347ab85b2275c17281e9011e3c4a2e1c4a700da15dc0498125013240bc288800f117214644658bbd0d0e2484655896a87c72be403642b380da15dc1f182b30b86224c3b145c387c6170c036857718f6229401946c586f61d9a159c5c30566035c65e803285db241c17688ea8b8701b42bb83e30b0f426463d42b3894e01b42bb82b2898b129c036857714010f8e4b7806d0eee25c403687710cf625d2163c6c5098901b61f1858700da02042e18fb303a60b1c3d58ea9094e13523d5cc930f55170e2c383e300da02040e985c30c62171458e84a70e26143c28b8bed00da0f8c04089df0b8618c458e85c50b0e143c28b8ea501963fe401145c387c6277c03680810b0e170c5308762923f427448f45c393be170c1f149df80da0f8c04085870eda302c3b386c7114a01b41f180810b0e1db458282c70065276e4f68dbc87af035c1eb49178b8a18bc30749018d863f1a452c4a70256049c1d68a98912303240a2831a8a5f1a342978df28f9f1dac6a387668f8f056c0dd47ab9f1a3eca378c2050ce51bbe064831a8da701ac0f246078ba221fa2c5c1850be115660c29041210d14a61118210882f0a0c20b447583623e8220bc09117490fc62e28fac81eb028c4e380f51359028e5af80a3122d0b1e2c3806d07c6020476e841707c6161c253806d010200b436981d31dba093c163803107e10ace28b82b309a50f8e4b98d8f07c5105e2e68e8887e3289c26a43e380da25920e1c01303850f6e2f5818300450b1e00585cf0c2e12b41d48ea684c3173431f855883db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1c7418c15006531ee3b68d1098db166c4f7497980ea25e262ccb050886134c26c802f1e0131563248ba307ca33542328442989b1d0c68f87449887172c0c44a4f949e2902618c07505e60ab22d5c5ab0e9101be037800e98131604604488391060cba51bca370555309e2e38d149813160c0194bf38d3a11ac3384bed841a171c2f48bb70d3a30120f7c5c7126e07bc5984609801a002476086090bd52c661ee89e88c030a0c17d8d291cb62c643004b8f93de2e3a0ecc02f03b12fa64f784d497870a1419a47e784f21f9c66c4bb78e1a2dde338846b0ce92d763648c9895af1c346fc82a51535277e22384c893470ddc6a0498d805e00c41c54299853212f2477c335065e049c1c648d7960e296c58387671e723342459c25f098e0734759481d841a449a2d1c6af06da1d4a284c5bb1a65129625284a3001e1c341e6911a87bf0f7c255c3bf08010fd62e783eb07a3134c2bd828989ae2a24269409f808e127c04f425f9dfa3d5a0ebc5eb0bd2061c56b40d580f6152c263409f8b8a2e3c4598508808f011c38684a90956003c1fa83e50136011c14484ab0952003c25387110e1a0f4430c8641013e035426c8b4f0ac215fc019825f1cf61b2c129869505ae33240eb40d587ca011c38684a90956003c1e8864101aa06dc0a9830b1325035602384cf07ca026c144870d095212ac00783d10c7244fc04f8641094e1c4430b80d51ee22a4206ac015001e026c017802d013a047c09581250db6277c3b0842b06163f6c709409f87ca011c38684a90956003c1e88639013615f4578809f1cee185c7a7812b1e7e3f1a04fc1b70c12035404f4289895612a4007870d05120fd63198b46851312ac254800f0e1a0a241e8ce7f0c2606ac00a42898c72190400a89c705122bc425488d7139a0f44201848910121d142d1874887a30f445ae89df0e92047c7b34289895612a4386857b0afe00cc6628be304be18e44d786cb1ac5011e04d83e509ae134c2b0812d17c615cc2bd857d008e00cc2b3809f0a122f1467186190c721a543658bc3222e0b6480981d78e2e22dc54e81d709c2260440e898883af23fc477872f17c9026e1fa89a2808f011c32083e509ae026c269812d00160a240048be3061619a2023c3e509a6135c096800b008e2fa4027809b05122f8c2b08bc51cfe16bc2e6801516ee075c4c64b7780160f9426984d7025a2f8c73f8015178a17342d7804717d2013c04d82890ac2384c0ed898d9ea611c47a780331786093419b903d176e2fcc8178f7316ee26345f68fa697e726144e7899512922fb62498cea97d32f8c31c8721178a39fc30a801503b6075c7d74be38b8a18cc5e2c26d198914262848bc493271c446eb498d932626325f0c61119721b6a5e2c711050e35ec26b49938c4e264a5dbc8b7153a32d47b947ad8d6a1eb2065c0cb0a29051e0d8863b028d2eae4c2852313292e961f290e51f3d051e2e681469727163c2c883e500e200ca5bbc97d0c4e260a5b2cef10ed52d7e1798d2896971a54309819317352d264b68b438c4a241a5a0c6bd1b251da63bb857d0ed12b2e0098aca966f054c0dd4b2989922ace22381070ab5254e1ee895285c72fec52782e2954b1cc439b8977148701b44b3491f8026226404a8b9302462d023fec751047e1d523bcc6370c7e0392383c0330b023a1236ac64919460f346888df10812168c24e84cd0e1a30222abc5c71dd5150e22387fc897f36a43b284710ecd0bfe61784bf1e7501ae17f877900d50766018838c80d70bfc48f8ab30a861db4035828506a2290c07b804d008e29cc0ec838d043213520ecc35100d62acc3bd85430daa2cdc17f8a43009a011c00480f716520a142f982f514fe384415581d915490bfe0358351050a0bfc00a87070daa150c0048ab30ef612ac3898b311652033402482ad1ad62c7c38c85e50aae11142044b2986a2331c00e8b28966f150c559877b00d60a142558713166e1c1c2e28e9a966f0a142a184ab0e261b540048ab30ef601ac1a88779148603dc0378b29198e173474d4b298042155c58f4a438daa150c0048ab30ef60a141a88dcd004200742ab82be8ef3247c2a184ab0daa2acc3b6877b050a0d440398bab00960e247658315071a0cd4018804f1c191c1e2a18351094a01cc5d58187185e131a36ac54300160024559876d00ae1de45218e070e0e1b546ad491f8a860024142835115c201241de8dcc8a872c7c559876d00d60a141a887791862150c61785530446080415582b1001e0bd425f8b290e2608641d58bcc8a87247c0aa8223001e2cdc0828543055a172438c8e170bd12cde007807f00460ab46e684470e323e4a3bcc53f00ad150e00e81051b9901ae1a88745050a0d4418082ad00ea37b40e9806b132e0aac0aa82230eda150c594802d0422003c2e98023005e1de420f866f0dba317419d831496530a1406e8a73071a2ee24cbc28506a22ca22a1c77b050a0d4418082ad00d6113418085431cb602541fc899709ad2ca679a8c52963b0f9431e8bc9160b333c2214601889a150c04a83f909b1161e2be858686970a7c14d80ef043e0d2a171c2e3033639aa22bcb250d5a115c300454d8ee22b542a68744915f1ccc4574af98ee237a2577c43509f12b6e1a89014959712343298406958b008462a4abf8a921272328c6510e392abe3c28b948ca3) (ReplayFast.packedGroup 6 0x22ae129909e8eeb374c3ba857d0e3a31240178483169e22ac0578138989315f462487750ece296c7c78f029baf1d943b1837d18112cee59d8cb51ed1374e3ba8ce6978f17341458beb1b8621ac602820d178e2a5c0198fbf18652d562e7905692a7334c7668bfc817b0bf425640bb87ba0f840098953017602f46b0813502ee2d5401944ab87ba12aa6dcc57f1cf108f62ff823d0bf5363e17988289b1309c40b7819910b2124436d447b87ba0efc23d42b7856e21626bdc68510ba36ec2768b7c98ef149c63b4d73a092406a695c777183e30243b142458af62f220f1cb8920ae0b342e78616810706c478c80cd0c7230e47a2812b00661c84122808303c601c2592c9eb09ad023e4f584d709a6024c0478bc493d71c344f589ee824b2c940928c5c964b437c092800a95ef099457b46ad964a1ab46954d65955a0b3a02ec63500b9358e16f827119f1355e1d184c29a8f173431e84a700fd35161f2902094f7190c53d4d43879a123c4ee85f10042310a6a0cab103ca3ff469fc5c920b534d62be8ab71d3e2f32328c2f90ca1348e17a8bb480fb2bcc2b48e2b05ba01f264ecd8d166112de0b584b70dcd1bd632286f48e6f327439b4ba38e62253a54cc9ef1cb622640d68d548b432bb400a8b95174618f41f28b21080a316454c85a117992c4e0c181e0914b22945894cab8afe024c5784ca98d1e38dc50f4c9d80da40da380c2f7123d0a7e13b805f053d12de38087050e1212da383c7710e0e3a0c6048766993325043138946992f0eec25e4c4f825a3dc2618c76d0ec92f5e435871296bf01b45eb457780da15da396c72d193922ce43588b28e2b1c5407640d982520362334cddb0cd1274e25489d291bb21ac46e45a38e62168a171c62505c52d4e2548c4e851b0a345a9450181a61402402c9ef21ad0596143816481bb03744024a05850630c21fac4a907e9257e4f7895e934701b478745038516268a0e6c28316bd038625181cc81bb140c51840cd940a3632007c0cd001d034e069800e80d301a4007405580aa003a028c051001d0136026800e809301240074035806a003a005c00b01b9002600480e098bb002406e4c4b8fe2259a369c283180e2d7c04a8e5b07060e047c28cd31eca32ac0de86d3001d301e3888c0705a227bc0ae8cd3169a3e3a603cc07012a127c7e64c07994625ca5e8c97f1783138447a4bbb82f219340f44b9993ce1c5c3128914969715f43c449f1802627c253cca291661294e3258d1a945b1d4484890788bdb17b425e4a198c92346a508c967092625924e9ccd309a5265e669890ba19200ca383ce8307061c1a46ec54b11650b86475890705c224e20b2c17f02c9235648685651215088e8498ca912c101ce0828c2f0a7e01cc111899690f31c3c169815f1bfd02160428e38900b128c2a88c2f1f6a080c5db842a8ff701e4822471998363c5a36dc2710b620b6c30f8d228333187c0cd87fb1042225446c81cf19f2066422b8fba8d732e64520413b893e025417d828b13d204ec1fc871e82770b4405e80bb184601dc09d45678c7a2bd403f808f811e159a318c8d50535185631e8b95160231243b68c968c0f18f41f28b4b160114ce1f2888d170e27bc03f4507809633ea257c4a11e2e130c2638fb70792274a256c07914311076390861485bb0b7449c407f99322c02029caa7009f071c029804f0a722bcc35c80810c6201fc00a8c5483b701b44bb41c795e63faa03fc5c51775015e46e84d4809f013c029d0b115e61ae4040863d094e280444681c6809f1ae4040804f1bea01fc02784af17a21ae4040863d1119013e3a1877b00fe12bc02b85150a1e014c02781db0e250d6617c8c5c83b72bcc35c80810b0a18f443c83e5111a29e40ed844280af01b435c805700fe12bc0058bc1085a11a42338511009e136a03fc07f06b21d2407c902286b301fc35c808100da015c4028359001e12b4516435980fe1ae4040806d00ae2014283407f95e601b435c808100fe14cc20e800f0ba21d2402b90cd185901fe0368af321161ae404080570c7e18c481f87430e321ae404086310c7e1d2415f8359083a01fc6ed8607189514ce36d8a530a66284236dc46b0db6301c01685670a2534ce081822b05520d6a35ccd330d723e6a699cf9b0a7e25bc57989711a663872399c73300da349a699c3cf1e65349e4b7872d12ed1cce399896e9a3f1db468947338e66259a68ac33514e60842689cf2d0e852f5e145837b0d8a1d942388bd70db23c2412686eb066e0d5402780dc9163248413888b09a1f08345db4d058066024c26c48b1920e22c44b74d038d6e339e2be876299b703944ac4cd98e36341438e4cd18b1e3b0a667cd7f12d1331e4f782091e612c567c783ed17111e76254800d00162c541ee82f909a6135c096879c85bb0b744904cc18c9637040258d9e997b159442e4a35946a1db44bb4a8b83562a2a46bc76d11ad29962e283e51a0629944f78c9883db25d4654896503da25a2626c745185a313265cc90b092624225ffcbff13111b7e017802d0dbd32d63b2812f0ec5329607d8dd5066205841084ca192c609cc49a47379c52256c39b8990993b0dac83045438a861d0a64cc63d07ca28042388288992f2e5431e83e50f0a1d6c38f84d91f063d3c0498304992719146204247848e00ca525ca4b0c1d32260f08b1e982b)) (q (ReplayFast.packedGroup 6 0x9cc63c873f0876146401a85d903f2059c10e8c1d184e1edc3f78007038a05cc256814513ea3eda0fcc111006a190c19f88171672303201ac96b11960cfc18788ad12ce232c3a3872b067e1cfc28c81ed102e09cc25085db11961cac19f873f0a32142c0f684a10d22196421d8c79061e22b4417827302d617743db879910161f6466180c10a22158429689391b4600d4064802506de07e4437452d86d633ac43780430a59044673781108a5b0294160c02501910446465872b067e1cfc28c81ed102e09cc088899b134219ec003899f0c96171c2f5816702f20a844358d5e822318dc08887390e9a001c3258cfa8223232c395833f0e9a1cfc296830f115a20bc4d489ad1e4a19ec3468bf9000e1f4c4018b17067e0c3c4a09059186e0dac46d811110de208c160819f034207e231bc7390e9a1de467d41ed9c3a02043a6881711960cfc39c8273052e0c3c0f6896515a21a1c4b886370efe1c8c16c829d110a018c483881b11d52b4604085f3102e0cfc4b58d4b0b8a17ac0b38ad118193876465873918962ef21cec39d1779383602c82a102ce43d42f885c72011206e40d8e6e804f17740134de38a4e284a6ccc9ef1b1535f61418e5b1b3234a26bdcf170de61f142df8a6a9a2f0efc71a84c89973060414182af194e416a5f9c18315452f568248334975b1c4471089ee960b21ac7d28871099222d400a905b00460f7470e427d8b6e09f43f440cb9462041c08180cb0852406a580c00d0baa342a522c6831af5235651890490a2a3e04522448189be1972118c07f2231056677c81d3044501fe32482310902328c18288d50b8e056403f83e5170e27ba4c8c6491c59120624088d581624192240c6490b8e2d1c3248b211c1a1202441c48907961022240c5c70c9217ac2f4818702fe220c1e58023078207642408df9001e2ee2240c2310162171c32485eb0bd2061c0bf8883002a1204338846f08ca101a441c0810d3a2c9a240c94f01023be44bb8c3f1dde1b8c170826d89fa241c49c896d1a0e345a118ce69046202c4136444387e602da136d0650b8e1924688878516020f9465586c91ef908c6058906502b3171c324808117e502c632489771c5608c46b78de31c5a056443a80b1124209b448888d5120632e419d891284db25c4136896e82b3328c3248e2d1afa35bc00a830518aa25a40ac8983130224244bf8e2f112e110a0accd6f12d22eb43248d6f1c5a1ccc6be8ca3002a31544b483051322225c0ac89711d32110e14585b90c4617ec1e98b0509b23fa420384430592120451588829323236c5ea87510aca2644717c8db197a259a716c5c717e72cb443685e917e619d26f1ce2b129e35bc49e42319c5608c46f14e2b8c9201ac7158f6b009d38ae0358e690c9238a471585af0b8a224c59089771afa253c00a90b712da236c44b897118b20f4c2fd862311aa240c65c8cea9c5719242f5864918a2376c0bf89ef0e2538a62e38b2d1fb617a434e83cb078200c46e78d0a9b2f0a2c50d8409131e121428685031b2d318e63186f89c3b11142014e1b8db6225270cc119098d2fbe5f5828b194e21ac1068d0b176e2fba70bc12718b938361f28a5c9a1719c433a846b08552fbe64f869694db08e44a787751a1a25da525c61302b6292a534c32f0d8223bc12786108d2f2a5c197433b84e2342a136c04f12ce21d44b48977016215940e2906911b6225c847896c816319242e2833b07ca29b46d080b104da2d3205ac649079a1c7c05a8a1a8c1f416c15644198c1e0fb426a876b025629a20e4cbef0d2e106434b869503912fbe34b8d7d1c1a1a548168cd51ee51a5e6be89711ba21a5c5f78e0d20591a5e73a89710d2e25ba0dac70d13de183c0da86109c1f173c2e8905a9c1b18f44b8896f0d2e25b26fac76d15f512b64b3851f12e902fe18080bf0959374676b89bc97df26ec4e486971385223e1458e2509422fac6d190972092140c28a888f0066383c5f74d158952134c26b857f1ba131ce037901a948b291453985110a2a11a40194a4581ae29120d3c031034e38ba573c711098517fe4c7850c8bc717fc4b98ae70bfe25cc2e485cb0e1a132408c82dd0092130c28c88b51242171c38781670bc61c7c1828183185e25d41b185f91a2a253a2ffc5c512da172c2e4870d0bfe18643128907079a1274264811911d637d42f845ff927237b42e2896d0b961724387870d0b5e0f3426184c9116a0464868804911d617fc0cd890718e637d60c18efd09c625a26f6cd3f1be917fe49c892104e223ac16e80591bb20f4c2ff88951136205c413829d05720ce41b284e3066225a455b84fc9a8737b4157425580ce000412a4461879a1924204840508c2350a703c72f0d3e15b45f24e0385b2127c7028c1701c2275c1468118960318f4580870d0acd37d6386847693c717244f147e59bea0d5e61783570fc937d64528df3098534fe2e58d3e9be70f3c15f47e5985e061c3f282b11bdb1c3c4f18dda8fcb30bc0c384c10fc916ae1428b1f185e14fc0c385ab05621f962f787e51a7d2f8e1f28be29b0700847364be3940217143198a7695eb2bd40498be309a506d60da8d829bd31d8c3b2837d19a5242e604890a9bcf22ac5784de3927a074c4a74ddf8b92415a6eec49f2175376671a8e59100931b66368bd29ba70a3454c4c498a4e1eca5bfc05516fd) (q (ReplayFast.packedGroup 6 0x87441782730f32076c3ec885900860dbc01d802500022242021c8cb0e560cfc39f8027105e21bc595814509de009601388cb043a1cac19f873f08761edc40587b30fda1e643ec882f04e605cc33e8cc3008603240128113014900e6638872b04e6009c465833f0e7e10ec0ed8859043a165440b829d096a00ec2594017804e232c10e872b067e1cfc21d8017105e205c139873b0e2a0ba4595829d18e21a4c03384b5007100ee01388cb043a1cac19f873f087614b4624403989de12ca013c81704e60cfc1508c0d002e20bc465872b0e7e10ec078805b0bb200ec01387990d261f643e6805d05d6216432f83170636044c01c82370191017600b88cb0e560cfc39f843b102e09cc150805b0bb203c401386930076047c088882f139e02844a4885906d60172050c273022200ec00b88cb0e560cfc39f843b102e0a8402d85d901e2009c3498637014223ec0318a851309028605082b5023e04444e788cb0e560cfc39f843b102e09cc15080f1004e2874415801700b61764349803b181a0bbc033c111105e1cac139885901da017632f886e804f205c139833f0542232c395873f0972205c139833f05421cac41782170636030401d805b00ba016460682d9052e019c16f82eb10b233842d7893912ca191c01385eb0bd205e41e38d8d20362e5c47540678222261402e805b02221a1469889c08077205c139833f0542232c395873f01e2146402c8c0d022220bc25a803b028e085c3f0831b022613bc06487d70f96019c17587e31329051e01d84b5092203c428c843b00b21e643e6806705d6131c4c240a7a0ae406a02dc81704e60cfc15088cb0e561cfc0788c0d00b612d401d8147014e019a0a3c8cb0e560cfc39f843b023e20bc13987c90f9a1f4c3cc8691042e1f844d9831b06de13bc064405b902e09cc19f82a111961cac39f80f1087630340888859028e0bac02d8a0f135d051e395827310b2232c3a38659102e0cfc150873f01e210ec02e8c0d002e047c088882f052e07b44d789b30d26222410b87e119c2051c18d89a9007216f42dd87950f2e1f643e6880b06da08de6a6806683db232c395833f0e7e03c421d882f04e61a4437387990f6e1f643e6880b04aa330c29182c080bb005c4b840278e1a1c44435817903da3f6200bc82f102e232c395833f04e61cfc33d868d087614bc258805d0a4e005c60682a10f321edc3e6880b014e095200bc05d105e232c19f811f0dc219ec395868d0e7e10ec29387b7101608dc27787ef04e62164013801712ed017629784b111961cac19f811f0e7e10ec3468817052e017422881c505d224f463885950965114602e845111961a1c395833f0e7e1a3433d882f0bb5017618782971196044408f86e10d0e1cac19f873f0a3214bc258881704e626544d7907700ba38343f1452f919604442e0811f0dc2261429788030fa61cac41f89cf0b020cfc39f882f102e09cc00b8583054212d402f82c110b20db418c45c18b02232c08f86e10d0e1cac346833f0cf61cfc41784510b82262400b85db8b0603ac3de8237028a34f4403458391961a1c395833f0e7e10ec346867b105e09cc3cc87b703b61f643f7880b10b205cc11b80430b05170622888cb0d0e1cac19f873f08761a3433d882f102e09cc41f852f0f6e1f4c40187ef046e0b0414e82e902e600042c1c14519e10b06465872b107e0cfc39f882f04e612d402f88590192044c160445191961cac19f811f0e721b8439f851908761a3433d882f102e09cc14b8c0d05420b6417580f119c21e643db87b30fb21f344058255096a017c42c82c106ca0db483e899920ba142c6c68c391b6a26f21b6c36d06de114437742c190de2cac16084508b03232c395833f0222047c370873f08761a3433d882f102e09cc2748d4d0a4e2eac4c487990f6e1ecc3e6880b002e14b460682a105d60952296c8cb0e560cfc39f8527087620bc13985dd0a59047e465872b067e1ce4036873f023e312a052c0a510dd047e08f897111960cfc08f881700da121c2c0827314ea0a7402c81670d0e160a11bc72b067e09cc18c87bd046e02922c1c7f712d51606395833f0e7e146439c829719c20bac4b88c4b11d61a1c701896a8a5b076c42c4487822225ca08fc11f11961cac19f873f08760e743bb806d105e09cc4b388590b5e121c296896f0ce207cc2c087a3062d1606139833f0e5620bc1ce87771196047c243873f087601b44b388590a5a25bc2ed8739189614642c08583216a1a7443584c28a5b1cac2e086850a59121e35b86bd12de35644b6411f91961cac19f873f0a320e743bb806d105e1ce41398c4b12ce13bc18c857d156e0d9435385a90ed2121c08f87a68e47171c35b86708c6f35644dc452d905e34dc32f852c8bbb13bc18881450f790e7603688cb0e560cfc39c839d131612b439f45db8ce607cc5d783168a5b33d418d439d91960cfc18788ad12d1076e10e8f6f004d00d60ed803511960cfc1ce89991a9a26221cec1db11961ce43ba839c83b700d40ed41f98b8e39820f6c1f302b62f6c18b4111806a232c395833f0e7225dc0ed873f0eea12b44b44035806a205c4b8867b0d0e25bc4b585c702220b6463580e482230a5c53a81670bd6192c6864035806a044453d896a822300d43bf88171b8a241c6bb8884806b25a408881ed105e232c395833f0e72) (ReplayFast.packedGroup 6 0x333219dc565153a210c3aa87fd1ca213d4089883c8333066401a873906761e1467b433b92d21ce4258807f0901066658b803592d200d425a85690c9e1b844bb84b10102259c2b2873902b206642ec8ccf089a0cec71682c28677159424988d91196211449c896d12420cec1dd4199806a12d466785690c9e1b844bb84b10102259c39c8159089a25b44b585b1092624840cc8d4d119e204c1388938833316c41a28939120e09c416d816f10b206622b4c4b10e7208c225ac0350ad2171431e83e519aa12d452e45698c7a1ce41f28aaf0dd21d1a01ac4b1006a074c4b384931126223c39c815911ca15a446d896d127225ac2d890c68ad323944b48977096200d40e989670aca1ce482f85691afd2396258808f199900d6449888f12d225dc39c84b102b2253c01a88d911ca15944b380811a8e014a472ccb712ed224e858896915da2392447ce53199d1dee0368990828f25d43bd8dc10caa223c59f8146911f25d44478fc11b8219540a3488f8ef61c746e0865511260c123dec96f12e224e44b6890704f21ef2430c0d3066117760d485dc8fdb0a2c3278b210ca2005424f87ed1b2e38944478da30982415c6b945b58b6a177a1dcc3b90bbd11f623e801b10c1229e8248503114e00ca4c5c5b11c362e7a097c12f15fd170613885c1148125e66a28080923f07946ff490b885619ca47dc78f1715223633887c784921f1a2d0c5a10e3e37c462a4615911a185246ec3e50ee61dd45e68f9f163a1d6c038801482a7054c0de48c580da0df41058dd50ce611042ad48bb805a0dfc39344a98b9212a45e948918b920e8c2f44287850e3882444c0f9024922166778cdd12c521be5e483e50b122f12432c551185e14fc5158f29145d217e1e683af179d1cd62a88c2f0a7e080c58042e985d21cd242ac70d098d211e34a8b0e8e3321ac26340bd80260bf438c897901791cd6315816f1551036e04a86530e6a036c4f8813507c200ca3e4c3650f9120ae0b7827105b60a6c40b869103311fb61458ca7093e1eb48708da307c2257c82b8593005a0de43f6469f8d3e27e240dc49f1189201e1b88b3490070bd465146b190da1ac23fbc5c717dd1fbe6608af3016a01fa381c37b20ea1c0c09687ed82523a2a3f1cd0f13dd1f865038a288d7f364c5e48a930c721afc54447d985ea061c6fd47d78efe2bea3e9cd8d20ae37fa3e6c285041a2f5a3e4c6950d3630c44bb47bd949e3e523d3cb3f014a217a3d1ca510b2502d60258af31ade118405a80148f333d0423043e38c9a0f8c46f479790d6132a17fc2ff10d51e562c78ecc892f008424b47798b8e075a3b4c2831b1d1d8e0258c008e77040c3a4472b9fde43ea05ac0b508c11c6603c82fd1e2a381238ac5cf1919076e38881da8c5315243a4461b8e2a18a430d4715922a187c4db46f780f20bf40c28d4283bf0f3422281df15451bd61b480b68de701ec69f8f4d00450cf6386833d10d51bbe0c2864d15451b9e69985ee8db704b45b5465f97ba33f43b582d705e2182c0de43d785160f5c01946379bf229ca1d6c4a120960eb45e640cb8196035c01684a120960eb4016904b1799032e06584a10852174c38c8a0c87af0de43934293815a1322065c0d701962db451483890f89032e1498a29094204bc09686f301962832149c4a1145200bc1eb812f0de6035c14940cb81ae0cc43e284210ec2032c0114611997e29e4280460989420f1c53c8fb68bbb083489c45db8d0a1a0c3c6452189f613dc18885210f65170636d88208b771a446c4444b90e6233c46d84f509e632bc2254599935a2bcc4d8458b980a110458045839dfa305a2c0c5cf0ba23afa297c01f1a1514b6316845b8c4a26da18ecddb0a59085609284d6817335841b480b8807f27941f288651916135a01ec82f04f2280c657836b0b2e2a3c67c845b19da00ac01f803d1016216461b831d042a3602296cd61055902966ed871100f2029225cc3e519aa0bbc25ac6090c2512ce1f2864113d62802047c64107ca023a252c7630eca3a2466944878af62262146c2f70519114624686f4887703541e6825f0992061c69f85ee886b0f3469f84c88833193468d43e39546060c61743bb8e52147c39f84f309ea087c21a80e90d250ebe386839b8b960eba1c9c393108e215420a867d07750db6016802f0d2e23ba130c63f0b9a1b1c13086110356173436389ef19a61062177c9ef07ca2bd2160c70d1a3a27ba150c7771a56307c361890a853b129424e42559ea201dc12f42378c9a35020bcc1db02f1085e1788dd3051a27bc48f420f8c8e35020f6ce451b19076e727817710d5065e326858a82f301e472781811ea105ce6c683bf15cd048e24f89251766048c07e4147944629b20a2c3bf0985047e174839a82232cb47149103041d03b633886f707c6090413340eb844a0782064c09d1ee102961df84c8814317341f5861709a6313c26b40678b9a398202ec41b0ce5016e81289a68087171c659403ba0b6131a01cccdf032e2c3422c83d4804f008c77e88ba804b17a42f583cf02f2060c46e8022802f047c4bb88cb0e56005c0e28027107e009200bc48711961cac19f873f102e0a5c8238ce1000e005c01c4027890e232c395833f02221cfc28c882f102e09cc0e2802501d631c418c82d905d61f7c1b288eb0b322592012c8cb0e560cfc39f843b004e)))) (q (q (ReplayFast.packedGroup 6 0x3cf2299c35903a614cc5f589370ba6257c82b90e107c221d4016837901a63a2a43ac739028e00cc2c9876d1d0514ce57987e313de08342cd8a970b16140c5b986dc86b318f41ac853289bf00d40a3899d136a137c47a8875006a25d45798b56906309cc062881310612656579876d16bd11ee69f892c861330bc0a240fd88f628a408c83690612406c08e80fc88d7319c33a867111de11ac34b497985060b4c71d8dfe925b37cc26544139dea1d9a0a4c1a302920014209491f838a18941868dab16f500f617982831012281451b400195d209e401e800119d9179669f85e51f91239e2e585c521a62e5c179891e91cb07347c780950b1e2d3211ec23d0d662c3a46ac079209923263a488bb98d2081461744698d6e1dbc2348764916309dc3c9483d847620f244dcb5306d1224e1b88e1e911f174c33748898dd63d241058cd290cb154c432487381f2317241cc6c7107228e2434c1291175210e4ed8032906b0a0c2e6883513de06dc1068b5d0d2d20ae10281e0903306046444797832636f2131c263113104e624681388bdb37e41e785ef02fe0aa43cb414590d605142f648058c9a2fca3f6c11920b60c323f4c86b028a00ea3dcc2f315c203dc6b547b185161a5c2cbc889066d022665d8d0a810f165c044808713f91eae1388a8e8f47046c11d887a8f3b18947d585b90d5a2fec6dd885d023620f23ccc68b143d1dce4358acd00751c6e2d886ad19511c0e0c285e315bd1c06604878883870bf432681c28a070a2c12682510a060cbc44482d68dd3222419742c78ede0b1c6698db714aa3e3a362c291227919464a4893b09c2239a325c9ef09b518fe4b28975006a026a289c2cd15590ec631985c507ca27bc04e90570782144c1d8461f8cea19c4790846b1cf517b643584c3098e0f2486e403b90d600ea285c53f0a1628a446a45259e72302221ac5250bd9101600a864919460f342028305093e0f7421a8fb088c31ce40a38af30fca1182285c53f0a1518563d687468c1b24b452a446986fe0df401986c314aa11a4339831f0e8918266688c1f132d05d61f281748bdb1ca44398aee8bc7434c7d7418983be062455145bb8c8a0f3424685bb0812060c00a45bb8c8a0f342468efd053a28f22b4ca2b0e922c4c59643fd8e02098e14689ee83df17fc26385690991063e019859309aa20042df84c709922acc53940f38f3a28a432a871b0f0a194452989370b763d1c0ec838900663c8c131820b0bc619540c781eb0df20fdc1fe8805099102160128297006a1ce44b4896504c230843278977093e07bc04290b10f3a01f42f68519095a03cc43884c71b5e24dc402904b07de1aaa042c297006a2594130864f004a25b40f783d712d624e424f8c21120e187c04245ed852e00d44b2864f03de0f5c49c8271093e1ce46108bb505b225dc39283050f3a01f45148747126e16ec1b281d907122aec01988cb04161cfc19c85e397aa29cc3d190df09a916ee24f85ff098e13246bd8569888e156c07d8a4687af0f342f189dc83df00d44b2849f18421ce45da82970ca20bec7a0893d129e1fb4145864f052e1ce43a383cd143622d47398cbf1546263c1eb8b1b14e503ce24f851901e612b2042c02512da25dc003894f0e4a241c13086e1006a259404281ef12d620ac1a2856883df190c0f74085920e25b40cd82db12ee25bc80e8bfb0ac2226c26a8827010915a616d85b11b1109867578025006a259414b8261096b436c3cc8ca284c324e42dd826112ee00942b484b48b770b6416d8c6b120d15a601a83cd12c912d601a8965093e24e4138806d12ce1ca439c8969095a0a5c26184c90bc6125c02c8a3308f232fc83f42618e7200943a68303223100963ba8977047208c401287392232436c072894f052e09843fb906c804b1dd44bb896d04621c9449c8025120e0b6c25a86e114f625ac2d885ba896b24e4012890705b625b40cd82710eea25dc1188725052e1ce488c8d0701ca2e6c4a7836504c241b42e3848110d62f5c53c87ab078e152c77e85ef040a2c443388f21001512061068c57193e2c02012c2310e7237144b891192016192c2e3802484c314d43dc84a10c12038465f9048846300d44b24191841641aa0acc0330af604e203fc5d30ce1018e3bf8cd8806b12c401a806312f2259a031c739006a1dd41308a7b096208c403f89712162192427485230f3a018c888867b032225ba031c0350eea1ce4258815904c2192453d807f0462148c85889210926328c16c88cf119221a440c848104e21fa44758ba10b5e018c2f64481806a1dd41308a7b096201fc58b89388323064453c423195da08c2130c03504723aba0dfc1bf038209442cd419197da27ba01ac969090200d426f88eb1cd23aba01ac4b5006a414c13084b5032200d40368967092625a46bf806d12ce1ca44b88e530ef622c46f0426184c225b225aceaf0903308401a4261806a120413084b50e8d13d631f8b9507ca27ac269875b172512d65328481806a064424080150c7a2e541f2877318b1120601a84b107d218f4560808f0c2911363b98ac88323064401a8f4b006a18340c843bb962a0fb44f781e383c6136a0c8c03518423abc43a83bb006a25a40c884df21b625c43bd9108832300d42588aed05ea35d460381910fa50eee829803483331dcc38186c4806b12c40cc80350f62) (ReplayFast.packedGroup 6 0x18e24f89370196017403180231536045c0c68199945219ac85d418d80c6008c65383c3083e04ee1ee87e0822f012465385d3083e0cb2031c49f126e017410280630986305c0c6870f14520e8c60d406380ba127c0c78353040a008402080630f8a1c3c5148c1b142a045c1d4855b09ae134c68a82930b3e1c72031c05d093e063c1a9834d040a008449b8323194e2cc409d90bd00c5063e102832f06661c3c5148c1b142a0ea410a40cb8196063c514870f0b360814435866f13e6107c45a8022831f166c0658205028a01740c783310b3621ac0658205020e008c22384c9019601742cd8205185e063c4358ca71c4e14320c7c0cb0b3621ac6538205001e012401189df0b362f5c653804910a9032e02e859b019604ec3878f6d145104ee6539049066d032e02e859b019604ec0c6cca700920cda09dc13b0b3621ac3878a291aae19da09dc0cb00ba06342cd8c690ce237e4515870f0ba6012428640cb8276032c0c6c4410ce5032e02e813b1baa032a09dc59b0e31032e2cd886b019642ec4f984c88197017401183bd0e1e17342e38c7f10aa018e0cc855a80bb010403183290656049c65380cb209201245eb80f310aa017468f855103b2242a02ec0630656032c1948ca700922f5c020812701e621540079049027607643ba805d0ab504ee020806306560ca465380cb10d64124024812701e619cc215869d0882132a065c0630652329c19589370baa12842978e1680c7018c24f893680c7032c031804110d604ec65385d3064e0e24079867707460ea42128871116a13245e684d71bb2296c2c9859f210904ee514886b217604ec3368335031a344c5158741087e21c20c6ca2910d642ec09d866d066a032c031818d193e0df46698ee709a504ee09d837f06fa1e54019413b827606348628c2f0e920c7c339418d8082076443590bb0b9a29e451480cb00c606640c68389031d0636514886b008204640c6901b092e04ac1b182b2833325d401282391d6904ee020838901e5032e24f8285194e010449b8bd317b2389c80d812b019603cc3398205063e3732079ca211a31032e3368bc31bf2110421f84ca80c7010403680cb071a018c1258bc31bf210845b74063894224dc2858975019601b4020838d1a3204ec28a842914f242ec0c685cd01e600940318eb481e7128449b850b00da0104079413b80da128449b850b008214d478b8c032176173466b84ff14d60da4079c0f3060a2ed2020c28b008204ec25080cb0332329c6d188a6833307bc17d82f50276013c145804109421c4c257801d1a2e06642e58477209217fc1bb83ac83df328c0ccc05302770a2c09d837b03320be415d8e3d05a207bc3938125003a03e41ae41ef83de04ec1bd828b03320be416880411c7a21ac3ba8ca721be43445848b29098d07be09d8d1f0081066609d80411a3e01040cc886b03de04ec1bd87750516125c135810706c61b8c3ff8125066e09240de8a390e4d09ae1bd828b0dd62c2407d812505ae09240de8a39042106660f7813b03320dec3ba80410516219424b83a704d612041b18b0901b203ec62e4363820e0d8a240c13b06f60a2c37183030ffd0e9e62b85d5041a29ba0f7c13b06f60a2c5b983a703de166c1068a211f7e1ffc24041ef808204ec14583a7194e2dcc1bd877510d6063451c8b311c2207ba1d3c041051616645eb861b20ae0e9c438461b82760104145886b16e60dec3ba87ff05a20bec0f74599827606641bd828b04d6166416b815d18ca3a2c07c80d918b9166609d8b7306f6010414583031cba1b8c17d85ff182d0c0e0ad859718c909ae020828b0ba239820c6c86b1c3104ee181804102762f1c0a3828b0b322f5c2e7886b20ae29ac26b8f991b4d04ee1818975028e166430d804105162f5c435806b15e62c5c0c68309003a09ac2eb813b1a2d09ae1a98205045a1cac135461b860625d4020806b01691666020828b0b32127c52b459980820c0c4ba804b0b3117865798fe08b331664181897500d62bcc2f090811fd617b62ea86c48bc3010414588650e911666020828b02be3982299c97515e6186c2cc89a90c46243a26fc49f0516329c49b90568607010414584df06061ce4299878519ee1d1c653849f21c224dc57d83e112be07bc1bc85928a670c0c3a380410bc20f24299873909be01045da864f05f63d046cb45e1808214cc39c8bef0e1a0a2c26f864f176a2c5c1c88f4103de0de41bb8f230066121420386f91dce1bc4133453389be1ce469143218642406a181c73909be0c0c39c84df0082190c1e68ca31e821024245881a89bf137c3bf8041093e2a1a26fc0410e72009426f8a7b0a661fdc76245338082436c14582f5164217842998efd116605fc2f682aa8a670a2c01087d889bf009429989290fae2c5c02087471c221c3443587cd0b362edc26f86dc8eff01045e387468a6714cc3bf8e6e8a672bec490802514fa39ba020c041089b08c44ba419986f611340cc4503806a311a26fc3770a0501060358b1703a601044c884df11ae265226fc04100d61fba020c739028e2bcc58b81d312ce0d6429987330392304c4ca8977142e159443a81411faa146c26f84930ea2236c46c88971026211410984f3008225ac30d8b0f08a60e5c47d487586b214cc4ca8739028e2c5c0e989ef12be2fac7cc85d707ba164c1d389e908c6)) (q (ReplayFast.packedGroup 6 0x127c0cc8b948077012c49c8041120e00ec49082db00a625c401a849f12da09843118975016a25ac2e087c9131500d6012806d0076259401a805d12e9010602980250e9a28d401d897509ea0984490402580760094020894f127a013c02980250caa141a027c041004a00ec4a7893d2162013c03581ef0c7d013e025803b00a60094020894f127225dc49e90b105ba195439884fd1832181c1f289eb0b5e173455d88591422013c557406b80a6010401d8971009625dc4a7873109fa3064060808112ce15944b689650d3616c42498eb6809700ec0128041129e2c5c49e804b096201ac040803512ea00ec02e406b809612c41ac404b810a2c5c01d804b00d601044ba805301820094751806d12ce147c04b82e712d5025e012839102460fe45d4406b80a600ec01284b4809700ec05a804b00d61db460a8a9100a625c2042c053007601044c18b17209e0214816876d0c92305487340858076014c4ba8b030ef630ea03eccf5028d01ae020894f004a00ec49e405380a62bf4020894f0076009449e8af312ea00d44b28b1712ee0104579807d12e9014e579897500760214490403b80a60c04219805300761e9c05f403b80a602641808ca3167e00ec60980c1004a01044a7808112ce025c01a849312ea1db44bb856519d601aa04bc0530602328c01d8fd480a7014c576880300a6025c57984050899025e00a80530076419423080b080a7014c04c89a900762a9c04c803b0bc1014e04c803b18261ccc0608041129e014c4b380a1096200d428d849312ea2bcc0e4809705ea0a0c58b89790a66108c0a08e3b0dc60d940958df5071625dc1178565145a3adc46c827f17ea211410984f3018a0e5c22989fa812f2bb4029809712cd014e01d8052814300ec050818915f62c8430c864f0a0a00ec0e484e90132304c39980c1004a01044bb8565145a236c44b85fd0bf6064c1e98a7f0dc6263409585931799062601d898112fa11345798fd281432bb404bc4e9013200ec04b890f122634ec5798c210319025e020803b012e13f44b5896f18423c9a04bc2e10082253c49c827909d200ec04c8a41104a293404b818d18421ef204bcc130e722bcc0e48533173d00ee01d8965014235fc060403b95da028404c8041129e127c50c818912720b8408b809715e630844bb822309fa06347128cad0076389c78b84c9044e071c46d8823037625b20e3c64f0082253c65b8c350ac21a5412b8bcc837709e45208906831b010427e822312ee253c49c827905c203044b3856512da32dc35c89068313286457680991c21025e0508097022f376c77d83dd0db62a0204bc49f195a1fa40128ca71c4e13240c4818d092e01b404b8116831b01046408dcc831301044a780a115da0b8404c8bdf0a7e1db4442826d12ed04c60988a2081430c0405081890e3a1db405fc07906021c7c01280bf008202941ff8829055e3724266418981420c042198ca312e22cfc3b68975006a30f2050ce69216201044a789770e620094180809901822cfc30080a10f0a24e427e89710f4e09e404089670aca32dc46c882f108a063428d849309e633ac20585af164e19bc33a84711df606220c6c3fb12fd06260f9831516ea0c5a0a3c5210a3a13da08bc02519f5026601283e90c7a02642d040c1804a25a204ccaf3013225d2050c02515e62ed2035c601127101763b6802500823132012c147006a259411c80251d5e051a012c1470daa2a14012892080930554294404180ba01240c4818d093e01740e480c1009202840208939022e25d4299806b037625b4490898b120d06ee024896a831b01744b8818d0a0625d20c6c97100ba012487380c10082028402e873300d6074c4b3849300921ce429989710392304c49c896d1d8e09c45ce8d50818303040258975022f012408b40c18182012402e8fd5009201740c4caf3154d03060608049809202840c48cc115da25d401a808512450626651818900920104182806b089906260248e53089a2bcc058cc7b0161012602485c9078e3422024c49f197e012424f90d108ed01260248a29093e01740208a6b2036416c75981191a22328c1e68649016a3e1c0c484af100a10120c4c49d092e06242ad4049893e06340248476831b127c65f40a1831a171405089ff078e37720c6c0a100ba1d1c4ba818d008218f424f85670ec506662b388dc831b01ac02e897501422a143a3411780ba1d1a050c11712ca00d40504117822e259401a897515e601744b789710cf202c44b5411792ca00d44ba8cc112ca030601a897500ba071a050c8d712e9017602e80a10462051a050c0a112ea00d402e8964814301740e98967031a25dc3978041127203044f7806b15e6045c6cf819911b606ec38990bb04de08546e180a0842b074c035896712ee1cbc508896d102616c40f7c7ef12d506ee4b3872f0b5e24841388a11102506664f78d210ea217346e18695217606ec7bc418d8eda37a42c68412822f15840c6811712ed063602e81d30196259a050c1bb0141045e605876d0b1a1d9a060c05d03a608344b3858b0e861db44bb80c1019715944b440c180ba074c4b3820d0b161d0c3b689770e5e30142058937176e166c24885d515e6428c46c884509f603043b08e8914c622ac57886dc80c711c423285a680bb032c02e849f126e018c08b800f0331045e24f83bf1169) (q (ReplayFast.packedGroup 6 0xbac11188ea846306c47a282d50e1e36341f58f7914c6136a117c51712cd089604a828d13de22644f48d55035a3e24110824b04a61c3c6c683a90ced088e67083fd03b9088604a82f705a508562e485cb20ad084e3988754842302547c4406986d201a2105c71703ab18740ea4025804a247a0f9c0250fd907be012865083bb009482140f5804a03d20e9c02521ed011e0128046813f009404f41c9804a1f3a051c0250145071e0128c0e8377009480f4199804a2e9a0c6c02520ed0626012830a82bf0094186415d804a1e0209ec0250f0d049601289c0824700944a44109804a271a083c0250f05036601289cc81a700943c440c1804a261205fc025126102d601289ae8163009432b40ab804a275204dc3e113d9024601283fd01350226012897280db232c036896720fe22b44aa839d124d014e66989ef1b3a1daa01cc02500a600e44b9405397061dbc3a1805308d21adc036810706b608a4112860d0ce2174c5b0867280a71dbc23486b716661d143a188090eca11047784039811201b432c86e1010200e4029896b12ea12b40488297015625b430e80b10d6e3d244448cd3067201ac6708a128163009430e85b100da259c3a689390fbe09c45098717068e0d1434788b9117e22dc3c687b310b2293440f88a30622067c62d8b0d08b231d435940ab8b9a1afc6a980528123014c04880390d6e24842cd89ef09ba138c4b288eb0fd223144a94053812225a201cc6e10112024401c87ad12d900e60368969095a253c4ba896b0102259c30e8053127202c4248849b093228440558717142622fc19c907f06860d04700868f149a329c3c68e27109a1e2c15682f10072241a058c61d0b62253c4b4806d12ce1d3432c84dd12ca02ac38b8a13117222fc45b834306821a3c4228859149a09f43c6827f0626228c3c584f9072e103c11e40ab8be60b6449c89691a5a02545d4892507fa0f74669815d0fa5014e4b5861d0b62253c4b4808100da0ad413c805310b222e426e902f0e2e02ac4b24053810225ac30e82b512d212b44ba84911422138c47580ab14260ce483f8cad014a381405e8053092e062a055c025056a410c05e8d84812f0094172897281130224048c7771a0502262e386b70cde1c8c04886b70b8e12943b7866f0e4601b404b876b20ce02ac1bd837f0b360cac18f8327006604f44f78e61084a119c20d84db0aaa0224400810881571adc04b876b20ce171c3918dcf08fd025e35b85c70cde01b42c7869d0c8a2fda048c64500da024421e845f112210aa048c6f9048208841338013080e10241f0869c80c70a2c83d85fe80ab018c1bd828b00da0154016809105ae057412481b9065e0cdc5bf80f90015024602a803100c60dec03687b1049a3d2404a857d01221d1c6b64091804a018c7fa4055851601b41bd8055012e02440b1871300c6133c7a4890114bd025e39380ab0dd1015602a8cd305160dec16b81b100c63d243a380859362025c4dd405585160dec16b806300aa1c4c0af81bd0c0a173c30585011e9200cc2318c631f8d0156012828b06f60b4416c82d70326018c0368055037a056c058833702523d2434a8ff518260c1c78f88bf149a17f43a389ba80ab0a2c1bd806300da30cc3938055016a084419780f9010902d61bd8c330516018c036801d010b002c4348a611e91018e1bd828b00c60b5c05a8c650dd62c241248049010a06f42e287130bde0e9402a408580c60a2c1bd82d7016a319437582490422008400e8221017e012458481b103ba03642f5808500661c3464340bf85160dec16b80bf03ba0f6c38685c90c2200cc3618f4908c61be205ac28b06f6018c16b80b502b609241928726816b02d4145837b066e03e403182d700da030441681b103520364042800b006611c4237805509b5030605a806305160dec19b82d700da034c05880c10062198c0de40d3851603644ed8a4881830094145837b05ae39ec7848b4b1e9102d6145837b00c60b5c05a8cd31b360b0426a40b580c602d4145837b05a20b5c0ae8251048627bc06086450df217c41f784d681830a8c35840bf837a1af448b8f4908da3e6401940b585160dec16b882d0352334c5f4406386f60a2c03680630b2e0cba031c06306f60a2c03680ab006209347a480b50662415c25484cf09a2172464f842f190502d6036828b06f6018c055824d1e92437c2e48e14815f17241d285ee81571c9c108801d0249018e1bd828b00da0244103806281233efc0584063813a0a2c036837b0606397404882f3016a30247a481550b9600cc4d180ab1ece37e463e806281572c2407b8286812302d46048f4904020a2c036837b0606397405f8091015e02ac01940bf804a0554145806d06f60c0c72e830d0b962b7205ac28b0b9602547308ccc81630cbc43983368157018c1b18ca518ba2c22050c3f30be102665148860812f009434a89cd05a20b5c16c9130810302044b3872912e901a6034901a810b00943b287010ed5020603689750e4a25da035c20b06ee02aa02ec02111fe274415f85490f69014e01288d5174d013e012897712da25c449c897312ea44643928aa105b20b944eb87031b09012e24f8beb0516012c80d80d300660ddc16882d71f22092434b802515ae0c32025c28b02be010654b82d680770d442d5403580b21d24260839b1961009601280350076) (ReplayFast.packedGroup 6 0x17542e9860e884b0bec33a44238842166c1ac44218602223a20fc0171d75106620c83a8883b124c2848c9681cf0c4407387928837201c3a8844f0ea5105e8758c0500660be4194835c88070c145058c050805104e0148570881f1a8434f44078b9a1b2420343ed8cde3b4c17d802284d735545fe41ab8af60fb413584d3035627ba205c0130c9a1022203c3050cdd100e10e82f908030c14193835c87df21c47d283e517920054201844508c6123a1e3c87f17190ef618582f509390eee6e889ca87530f8c83243819866192a1bfc64d16b627bc26b821518a2415a1afcf8f1e7d0cae44c8db91ece16a2124c57f0b4d052e1f78bca828305040a589ef04910c6617987da862f008400e839a843b0c34191802283eb0c7c58f40c5875236b2061c21d0e5a030c2b6867f0f761faa061c319062e0314061865b03ea1e343ac856d0f7507ce6c681f322290c6e1e5880880d33e941e38ddb093e3e9470284470746427407d817f00d10c0e15682b1030a0622166c10908150a960dc8ccc84a306c45f04249947e180a103c647030a2aac2f285f083ef0d6480d41c7893e0f344388def116a0d5c5828021074502e603c8e610bca286a02bc05709aa06f43868b4680af12a4521875f19a6163c1bf8057040e059202bc9ef16a235841de901b001e008c74b8056803f3ff43ed80b9037a007c43141bd93de226c26a41b98b8a18cc25c41559e0a2f4c32282c0828f278c82d413f91be3332024cbc314e60122016c02d00920db2098c639007d049e1958303006504960db89ef03720b3461584d4816b16cc0fb816b033e1f02017c845113a02d427884ef005d02d6422882f063619840fb8146810b04a406f407d898e0bd4042807d098502161ae90c306f901f66ad8c1121420d6a029ce0f0d7d00be33384f303ee126403e400980a604944908009049e00bc2a68127016a285c8a080b5010a08e2093c3811eb200b4018828314861b3c85a8cc70e26174c82b87d305ae092462986730712007c22080df0e920a9480d402f9f8e3054262857d01a50026092805312420024757802e8013334c00481270db211bc098854d179a3332098c46f012a1362093ccd30ed63e3c09380951699049e669876b1f1e09447668ccc810b19e44cf84e311ed0026669828314863054004849f194e368c71390572036197c26d81271f1e0dec3ae846701be00745b240098e0e30541418a43010a1b34510875d1b7a105c04e82d105e2054c0de87b9001a17540ad86750712007c09f80090261021666982830ed63d247c780850e1a2edc4f7866f1b9e080c20d8023213a0afa042c2831b461c4c2e98cf2805f334c029812512420a0c7e38085005e1b347a481c70776101c7e3870d176e27bc337820302aa30fc1af846708be396c4c982f101621002203cda30e26174c82b8b4e8777127c6d18290824b00e43a382c712e902166698f8f00661dac04e808482133e3c3688f4b077502d609281090cf202d20f1c771080d014e490828300a6102c5838f8e80a7103c3ae81e307023e3c1f68b1500a6185a0f1c75d0ebe3e3c38683ed03c5103e490828308173d2c331876b1dba210a203c5250ecd10161f28b871b3106761ea884f10a61e3c0ce879a87ff1e541308a5b1456232203fca430f2a09847c783090ed6334c88281ff00fe0e221fdc85f0b7604ca1fcc9ef0fc6296c62b40e189a629e407083a914163bf21f4c5e90bde193443643e7875e17a21edc08f150a03d47fb42bb8926234c6a640838c720a0c1ed82d3059e0aec2e285cf010619a21edc5d1036e35921e1c4370dd906be0d7841c85d700e43a3424f9cb6093c0e642119242088c0ee8ce105d623ac06d8210844304dc19185a68423248417588eb19c20774118822112da25c4310892105d623ac67081dd04460f0c0188211044a0d947c7896f117a25da1e1c8eb075b3554131423187a608c21d3caa522390e961788cb883bf19340ef403f9b1600fa165c8a505950aee16482ba851b172414643a389d2156a1cec4e90b250e6e274855c801313a4004439789d23172005c4e900150e4e2748554872313a4217438989d210aa1bfc4e90861037e27480de86fb14544b3435d8a1e259a1adc51112cd0d668248966819f033c4b343458a7a259a199c54112cd0346068896681af035c4b3432d8a7e259a195c58912cd0ca62bc8966864f15d44b343258ae6259a191c53b12cd0c7e29c8966861b14dc4b3430b8a6a259a182c42712cd0c0e2c28966860310a44b342fb8842259a17cca3112cd0bde253896685eb12844b342e78e72020463c42e58e72020439f40bb85fa02ea16fc2df0f550b863888576853b1cdc1614117814a045a0efc1df05390b764378d2e807f023c01f42db8946345a034c9ef00d10b5632383da85970d5c49642bb8596144a159c43907250abe1798d7c85471114562429380422962148cd5507cd0a366ed88e684ff0a442ee41a7805a069a13ec49f12a509b61468a9884d717345ae40d99ada0362133c2fd0e0509862a8825884af0a4443242518ee22cea06ec0dd10d505962e581648497174454541239932048a121d13f021102fe64280be84832ad406c423d9e3a036211cc8cd016903064ec80c084630a344f789e884430b640ee8ce112420bac4758095051a27bc118412f9e1a04bc11042239242))))) (q (q (q (ReplayFast.packedGroup 6 0x14624f8da300fe3bd473c8a20805f02244b58051007601dc1118053005e25b430e8717117e0b1c5268feb093e368c05f807f07ba1b3c4e9402f80a200ec03b82230132014c4b6861d0e2e22fc526802f052a02fa017c05112da00ec03b822300a6248404c8c190c3a1c5c45c881702e222fc526894f154a16c442c8a430a1220bc461893912d225bc05a82c51fd61dbc3a283390196158c352867f005d032e24d8d2506cd02fe24f8a4304c21e5405f8389061210c488284d51d7e00ca05fc795148609841c4849f0baa1c4c0b082e10cee0f4c423405180a6014424f80ca80a302fc01d809900a60a542e6849f1cc220e40288a92817f00ec03b809900a6127c06580df017e2a444d640df80a61dbc56486bd160e32d457f8174817f306424f8223124202fc382896909c625c43138a2502de19e447b808f122502fe4908c190e6e088c06f84e3017e278445c88590b6625ba05fc0bf11f222dc1ed40df933e268476489e081970b347a581091b1a1dac1f58f8309b502fe4ae8151137d026624f805304c21e545158a5b017e344c1ff89370eb6288426983dd013102fe1308a2b0f2a3cbc521843307220b2c51483bf0275014e4bb849f011202fc01d80770446014c065896b129e25a449e80fd11b61e7c38b84e30c3a037a07ec9690e5e32dc1fe8d2c813b2a4c5e483e51b163ddc04e8b890f5e0e7482b80151849014e05f8ba301fa00ec03b8223017e014c46d879f0e2e25ac4a7896909c6187449e80df91d6023c4b64053824e15841968871077e131c0298755196e0d94870817301be368c2688f9103e503f619684c7017e00ec1ad900d1d22263a06fca391b1a0376180842e817f127c4bb8089007601dc11182611456037405f88db0f3e1c5c271861901fa0b742e881170b9a037a07ec03b00ee088c38b8619060e03f410588f281fb043c12b80fc81bf0b745498bc90b9e1744387812d06d216fc1c340bf817e03742b2826114561cbc55e875106ca1a5406f88bb021d037e1308a2b0076037c1458beb065e058c184801d022e175c58c82da822f2d5454940df84c20b0c2f386bf152637ac2e785bf1019037603b8968817f0cb408740b183da1c4a018c0310739029617d8f328137263c71a880c810b0bec1be807d8846035c79140778a922b540a6849f157e021403e80950a92127c26189e9074236346dc84870066227c08c81b305a60b6483d8377113204bc01d80770e6e0634058897680fb127c55f889f010a127c6dc8ed9007601f42a484c301363b3c0b983bf006603742b0808912ee084439780b10396415c00e80bf0156029206ec6bb09a502fe1f2824b0ba2055c5c440b1893e2a4c26a80ab0ac2029638b8a9f1459026e24f80a4810b152456a854915b2021403b809b011101de2a48c1710e20efc08c807704c2008c24f810f0baa080c33a867116ee0e241928bc906b63c84806409b810a152460b8871077e046403b8261093e02c404d80528163008c5148a2b04021114197832503b210b41ae40a58a92043a042c549010a1df424687910b5a03fc5bc4085811200ec2a4889f11be021427e80b111b602944bb40b190461e7c81780bf024602ac6d28b70814b42dc66585611792341a04dc03b11be09840ee8f730e5e3ccc27e809b11b61e7c4b889e112d5026e2f3887f1ff502163a4810306a63964184407d85ea152444f8325131e0d6a039c15b0c3d017648e89ca8077114c01d405385ea01f201dc03b00a601e402e8a430e9230bc2a882ff09920efc04d827d0712441202ec053014a00ec03c82b10ed22f7c3a48549065a30bc2a9855105fe04f40bd84c907560efc1b4901b010a037c26c811d0885014e3a4803b01ba1d241ab8c2f00a600ec3a4873520b6174c08b8e6080a7045c0e9403b80a600ec21b8bde80a7022402980790ed2029431488d51c7e1f9418a81670e920cb461782ff02f613241d983bf00ba0da4549896912ee3c7c6098abd0f4a25aa02ec36518a613f2029c0530c521f9402e832d185e0bfc26483bf1bb60ac40e9817b20ae2a0426a901b07c204a41ce405d80a6305a02dc37d1ab60d6a029c441011218a43f2807b04c2008c02d8d870e92130400a807300a60c1c45b8a9d05060cb424f87390e260b2422c805c80e70fbc05888e080b718a43f28749065a13042148089088201cc02d805308b2236c3cf871703aa08e2039c07b04c2008c142825700e61cac0cc905b0ca60f742558485006608645e644298fca0224220897707de02ac239843912d10fbe24f83e507de383c320842888b311644b44445840228bc1b6839687570a1463f820505260db40ec800b07121112164c28305fe154c196825700e6416c15583ab179a135c7cc82c900162ee20e9c2b102f60ac40c081d288b3159414e445384c2202206ec735065a154c06e804b8506329c71390e120ae0f84025901b010a1352227c773004511366538e270561111e2e184d485971e544408a5b19a63e7c5c2403b86ae22942a682cb08f600ec15f8749079e1b9a220c26108811116791867288830224220828305b220243b482ad055601ec011818105d9110604b8ee3087f391c04444398e5e15945f244378ede3faa219c023185e1cec26344318b22334c3ca91051dea42d4184442f877e1c52215c30506b910a653b84d283d3194c0f444278e1e) (ReplayFast.packedGroup 6 0x126020802b000601cc2ca80070506045c4b8803d05da44b4239804912d900f601e82af079637ba024c6210e6e2e645508be5117222fc45b896f0236158444e8a4d153a16e43568b7b1762064c11d83d30f3621ec269885313de0f540b2841121f10106015800300e6001c3268049006a171c05a8b2d06fe04cc7ed83dd07c230b41c4403584221cdc03b8971006a26244e289bd19422f9c270849311fe0c941314035842225b44b8862108e61cdc5f2802d8ac2098c7e6402b800601cc27e802b005a00d460c80411f3a01444a689bd081a246a028c1dd174624845508cda808300d40ee800300e600ac01685c7000e19345ad8133165a155c2f48339185a1d04699816707822d6407f8041037644fc0f78bd113ce188445b84e7153a352449a404180261bd201ac073000600ac01684fd000e044402886190c9a10fc38b88b9116e2a7440f897712e22e8c85b8a2d15421f742b7894302522562016c5c719aa18cc1f28d010d922cb41fa811d07960e247ed402b800613f4039802b006a00b44bb81dd0e6e25c4550896c806b13f44bb843f0e6e11cc3a988db0f3e2e644b6402d80e600ac001873709fa001c1338097005a00d44c489cb129a27144de8963092609e45f3403588e61d4c46d879f0e2e03042708243154223d2016c18504ce1934003831f05ee0c941ad8efb01ee4104181402b8c660f942e2861305820f42001c0730006171c04c80cf017e3c8401580f31d122fac3f186dc8057043c03f802b0e92315c0f0854f13de063a015c5c714560d541e58d83072e1d82001c073014204f4001802d19c1000e09e8073014204641458117000e000c0158989139627144de89e70c4222fc526812308b900ae145872f005625b44f38621154222fc1b28a4d0082064c01a82d680832dec4b7402b88e60a2c4df8915136e18945cc88bf116e293454e805d17e2064c1b280410049000e09e8073014204641458117000e000c4c4892b2255000e1a88297056a0c3c00384730e5e000c4b6862115422f941b28561039a2b8407b8bad050e2f746ef84d480071cbc23989bf130624544db84930c4a2e645f288b9117e15842b6856f115e29340a08fab16fa00ac3cd828110a6000a09ec0a1000e3f3409dc28b1e1a0ddc1d6411985ee0c945138bea822f18cc1f28b87171d0286039811702320774050843e823325dc08c8117000e11cc4b889651a4e25bc49c896d12422a842dc89e70c4209c41b988b9117e22dc5f3827b149a2a7424a86ad033a17ea099c749162617aa08bc0730c6634041fa83cb145228ac08b411980e60d441428117014204644e5894d138a26f448d83bb20050466239896f12e224e44b69003120d02861428351000e19341338185060603dc5708bc314e607645758269150600cc0f5812b0142136208bc63307ca171406f8a4b14d101263268558805b0a2c16c835115b60ab415582ed00ea01240bf802d063a002c0fa410f8b8e19346208568821312241e5810e817f171c769867103c20fa451d8748813301cc2e380cf0c66340459683cb078228ac2b48a2910da11aa039c0891fd6001c04c82d912ca25dc4b58211017e032427088eb044a025472d82af10f201ca05fc211000e259416c8939012e391c047896d1a0e014405f85b10e5e124c4a78ce9216d02fe1428351021102664b88feb0232001c38b88bf116e293454e896512ee25ac05f82b5019225b4683884116160f4c04c894f2122158426c80951f95026638b88b7153a0c3c04c872f1c0e1d4c3a8811b107902fe4b58977000e25947f581190e2e22dc54e88bf149a22e44b889390276280c4a780990e5e381c24988070ea61d4408d89f90f7e02fc4b685b1056e2c2a05fc85112ee0264397800712ca205c2f980df017e0f64483892102de04cc08b413b92ee3fac34a8d0700e21734446812e82670a7c6c8411d85ee0c9426940c9823a03243658d54825f0f946e540c9823a0324578411d8b9a0472094c4e10001048e0c9912b00830a2c04a8b4f008104761f28b8919c627bc6aa8a008233186405580f507ca17340d589eb051103362e68641036203346b2409b8786026a08bc49310ce222c42c8053076a0e7c2ef84eb0531043e17d84488213206415540fd85ee2802038c3e500e2355425940df87ca12cc12586410afe35541fa8b2500e228a486f9057049a346419b40cf850a0d4458f882b08d5032e4f7874903c2153c0bd86d6817f17341428351017e2f4c63689ef041a1b02028c31f00a20bec15f40bf86a220d205ac2f700a20c0464e40a5819e0d6a04dc47d0dd901fe2e38403063e01fc20b82fb1455026618f80a500a101fe18f874880ef171431a8475051e094c1284051864a0c7c01dc2f706b900d6167809502bd00be52d86d11bad001e044802f00ee00ec111800712420f34542807f12da25c44f380351ace059c04c80511271026645c881715a62c8a01ac03b00ee088c017800700fe25c4542896d13ce22fc52688b70c4225bc1d485b91762423c1e9803503ce12446bc88df15022ea482b855305b501fe5c08b83185e08ac0994035893e00bc0038d13007601dc111807f185e154c2a887411e5e248454a87950596296c1378035013501fe24e802e800f00ec03b802f124225dc03f894f07c6001a03fc07712d200bc689813d10be34b2029c2751161)) (q (ReplayFast.packedGroup 6 0xddc03184c8800b25ac0178687005e00140468031152217345d24031805e0014001867913861b1c2e686711efe1f1c097402f816a00143a3803912e1001600180051ef6001406e808d006200bc01f8a910b9a0124020861905b9010603f899b0e2e22e445b88cb002e2a74346895705ce2b8c03f899b0e2e22dc54e8041145221fc3fe875521460d941ac83310672284c2958a1f021603aa024c0050d0e00be0468005019200fc0178003000a1b8483780310192023417a8041217900c600280dd011a00fc01880490d0e19ec01789aa809301fc05187171172232c63b868d0d0e01fc38b88c110fa22dc54e868b1336287428f85650872103c372810c8063000c01f80050dc202344d88241134a278421c88b70d2a1a6454e89c30092000c03f85cd134a1594370906f214621ac5e48a93013a04b40188db08193000c7e2403f811a00140678687007e19040648ed4819f000c01f8641011a00144d889e1116e2a741e389c30193173424f824507ca0a2201fc0051d5a000c4d8800501461c5c45c80dd0cf2270c63088170dc203940018689069609c4064894a800b033c046803f000a00bc7f540eb880e382a002c005010100fe002803f019d01c60388746819f25c400180050102041c06787470b9a1ad431c80ec819f0014040808d00060bd409880d880e3173435a86710c72123437c8b911d7100fe046863b0d7e2f241f28a930b0206bc0934005800a18544b84005800600144e4863b011a01c406c849f007d01c600189c90c7612341ef824b019e01c2002c005000626b430a89b0800b001400189d10cfa27143d689ca800b037404684b1016a1d1c00287ad01e900162f9807f0d221a3c38b88b9119631dc3d988490f6e20443fa88b7103e2a7445f87a11116241c00282df00fe1a4438b88b9119631dc34787b7102209743d988490fea287433e88b7103e2a7445f87a1111605bc00281cf09ce358c0ca873d13f20c442b68454800b05bc119825d039e069400285b707710376001893312521a1c49780030c2a24ca067ca931d7e1c82003c07f0926001a046c96b011a026e73780b4805301fc0148df70135032e03f871a811b02246ca808d0111019603f83470a62019423c40c380fe1abc85c405180fe31dc1a3832505ee284c03e8050811b02344b240a980fe0d1c50980f1015102360468039017f1d1c05a408d811a25aa057c2f7064a12342d38e9d06b5023604680af0c3a25b2057c08d12423f2c05a8211015e26f42d8807f0e2e22e444588cb002e12dc3478691107e258c3c68d4f10b209c413b894d076e04ec3ea85de815f01fc108808d0e2e22e445f88b7119612dc5268a9d103e1a4441f80af12da16c43478e370d5a1edc65487f51ac6068c61483d31596241a05ac00312e902be03f862b02de047c45c888b1196205c25b8691107e1a3c14f878d076e16d2046c0990119028619282f709a90266655863902621c840da408d811202343d6800318bd02363d6874700060e62040c32501f901fe001808080ef022c48440738bd2310c2f8405d849e054c72d404d85ee049c02640518a320d6a026c42b06b6035c01940498c822cf2020c2f501b900be32085cd05b900364a3892f136e09c4672400380060222003c5091b662162001c0070082000c3b88a43005e15f479f8ce71d0e111c07989ef02422d8c00685a907123ed40f0402f805e000c3b880490afa3cfc6738587097e3a041c281211571012657c8002805f000c3b881e3005e36a42be8de719cd00be3b8802f03c5010600187711e7e3b841af85870706120c0ac402b83ca0614057804c804b15840b6401185ee004412781268023396c04a81932266136a001c0890006001e0038d94800702240018011005640e4020877d00921384028802512d625b44a78921042223ac2d8861d04e60894483816f00ba124c1d384ba80bb0c7c17b832506561d2a028c00300ee0042024c00712c900ae3be8048802325dc02080030efa001c008802b12ca1384475848d0c8a114404a86ff0dbe2d3c123402b8c5e1df402840118082000c370800700ba304c015802512ca25bc4b5896d129e124c30e9039124208440f3808d0ff2205444a867f0d0235c45be8a1d09c21ea440788eb002208c4483816f03a100ae015800280931d0c024831e8083022400180410056012403f8976809340e43be8f2b0b8e1d143a18073185a01240f0407f800601fc015872f008240e40ee877d000e25944b5893912da248424985b104e22164410848d1e5613f452089070ca62bdc35581e11aaa379203fc003008201de35a85cd0ce201ce3be874301d61d12020c9770006017401580250e6e13f40038041127625144a184930b7236ec46d881320723062020c0030082017401580250e6e13f43be800712ca25bc4a7896d092640e43a2827905c616e445781e712420ce438587e711b22054418829b028620cc0d080c280bb1bf400140518b8a150c5e5404984562ddc33a88a10711010681c81dc807b035c194835a80570c7c56c40259e56000e0448073000600ac02080250b8e00f48868976807b014401e8bdd13de032c18d8dee804b01cc01580510082000c0248f9d12ee338439b847321d225b43108b9915422f9445f83650ac229345d8892107a6039426c84d3120a0254388802480a318cc1fa8d8d022d) (q (ReplayFast.packedGroup 6 0x220c83880b6806f25dc490818f02e600dc05840658c4a238a01bc96d02e6063c0408065006e022c5a1871681170c3c45f88b7149a2a74483815d12de171c0628f231ad101961fd8645091a036c56583e100661aac4b680b512ca124c4b789390b7209c403280f501e6236c413819d0bb500de044818f02e60fec0458519010200dc4de8063126a258c6508989067e17e40b481670b7203144e24037816a063c0458519010200dc49040458e2e04cc45f88b70686293454e85a3148900de0b983fb0b2a253c1398017067e2ef42fc812911b2233c4688167018a0a742b78d5d0ada25b400b88d90b461efc42d87d1067e09cc01b84e5008a05a42de80e6818b1914596408b9242063c045817301630fec7e6408b92ee05cc0c783fb0102253c13980b520fe022c2d7816912c9022e0c7808102e6253c13983fb20fe005c45c88d90e2e022c2b080eb12da25942fa81688117191424685a7026e06f40be8c93004502060c78081011225dc490896d016a05cc0c781a1011602c44b280c50e2e13843128645091a0bdc19288eb120e0884565801308160f841ee88831822008c117818301ae0d6401985cb034d03160c781730342022c0588965023222dc54e90691172232c08f881f117e293449c896f20c609c40af86830d0a356427681950f1902c6045818f02e601f42e3832505ee0d6c11785190646087418083ed040a28a434a846b066e0ce41b28c9b0169022e4bb8089016a248417b818f064a068405880c50346022c38b40c58162063c0d0859502e6069438b8171002e236414e80c5002e2364410827309fa06bc4a180fd02ae054c43d40c585ee0c9406d80af023a13541868323018a3a84117417185ee0c944a881ab09c217242e588f111d102c617b818f064a06840d287170162022e4a7896d02e2189448189091132022a058c1a1034a1c5c0b985c7031e0bdc19281ab016225b40d7c171127102c62e3837f1b723c8c05841ab891a25442708c9311d2088416a41a59172005c4a741a3917222fc45b8017149a2a744ac890502ba256a0d0c18f033f0fec0b9419d82be054c35487bb0ada03aa0c7c18f02e60a940b98a85031f02240c78d94832b353c0cf86028327137404e418f811225dc4b48173031e1c5c30c84e3079a0f9c475418f916e2a74698818e83230a2c24f8beb197e172410a81f303ed063e24f83cd0c8a2a541f388b5039613542b09068831b0ccc01140a389c6028a0bac56f042504b67438de914b63bd40964173800a02220b8c0171042107c2fb8e6a80ff01fc20e416f80fe106a0b5c07f100d039e03f80e68007000c18b4069800601a20b4c07f0575059600183a282c7000c1cd416180060e4a06cc00301b101560018054809f000c027400180fe00020afc07f05bd057603f879c82b701fc225415980fe2a820abc07f151d054e03f8d6282a301fc356414d80fe18c20a4c0030cb9050e0019118828301fc284413d80fe115a099c07f142504be00187f0825b000c0e4412980fe11e2093c0030481048e0018c4480c3000c030411f80fe20fa08bc00320bd044e03f8be48223000c807410f80062b92086c0030479041e03f8ae281ff01fc67c40fd80fe2ba207ac07f102503ce03f870a81e301fc42c40ed80062d9a075c07f0ea1037603f875281a7000c0ae40cf80fe13e2064c07f0ea902fe001894a814f000c06940a3800623f204ec003130d026e00189c8810b000c4dd406b80062692031c00313a1014e001855e80a3000c1b0403f800626c2017c003123100360018960800b25ac001800500a200fc0018975000a00bc02980510e8e27dc03f86591242290c30e87171172232c63b85b10d22005c45b881f117e293428f868f0d0e43bc39f87b30f6e0ce44058063001a251c384831102d6067c62d82b90f8608fc0fd40638516222434a8a210f2e38c2029c00300a200e4553405180064464002896d005e02344bb8921000625d402984b1093e0142029c61d0e2e22e446582e712d101464b4807f0006187438b88b90b62222c348868f0036215c3db880b0f661f2c45b881f153a22fc52680cb1ac61e3400b80c30d5a211440b856b17ca1d5442e896f129e24e434a8365022607ec851828b00a60144042890700fa01ac19887c506c60132029c07f0006005c4a7893905162164031805300fa0e3c28680a6810b01fc24c851f082a13da028c70905d2014489a406380fe147c19d405182de05a433288c7072a1e2a024c00300fe26ec35687bf0fe61e6c42b89c320a232f40a48b7a80830d14042402f805e026a006c07f0d0e0032017c02f0eee34d4046403f937639c400182eb137500be05a8eaf016a00bc046803f12ee01fc30e8717116e2a7445c804105ea0c2c49080170cfa253c4b7803d00fa0d6c1be8561064e0c043aa803314520642020c07f0c3a1c5c45b8a9d117e29342d886ad1172232c348881f006224844a7867d18ee25bc654810b0ade358c79190a3127201ac148403f800a25b2018c07f0c3a1c5c45b8a9d117e293401883431bc500c603f86910c3a16c4356868f195233fc6df402f92ee02d449080bf1d5e001418388b91e3e22dc40f8a9d117e29343d0808d12da241c03f8003093e1a3c06186e111961a4400b888b02de19941d9894f00a2032c50e810b1ac6203c791893904ba166c0e782910326) (ReplayFast.packedGroup 6 0x1654018804300b61894000800312ca241c27081c311d5010e0018053064a028427e80310002171c59780a511b6208c3cf805f0e2e186431284e10086123408488e30442008a052c32505ee165485b8ccb01fa1a5435784210ce219bc43d82fb060a042c019820903fe087405280228143014c01880a112fe03cc5e040a180a61654000801700b6189400180a1042a2b7c483405b8e2e22fc45b8a4d153a0a744b785b916f636ec0a887a280a700c47de803112da014c053862500b61d3a053c03100a61c5c45b881f00b625a426e805e80b7000c00081c31999014e4b6803100020bdc00b80a70c3218944838003030a40540f282670be2043c08180f700a6016a053c001002e00c438b88b7153a0a742b0816d1999028e30c8062802f0bdc2e38016813b000c24f843a811b065c001408788b62452031c0031bda277202fc97f17fe23b2024c1c7000500c60098000802f2f74001401380060f3454a80490de500463f48002801b14c41a182e4800325ac4bb896d002200344a7861d0e2e22e445f88b7149a2a7440f86910002004c0188938801b004400b8085001a018c01f805f013a02fc2d8861d0b2a09e438b88b9116e03c4249803186d609e454e881f195e055c07e80ff10f5004605a896b12ee25b4008894f0e8e050c01882f71b7204740508f23159d00de3a38f230df5004600b8037002e021c78f830712da25ac4bb8003117e29344a7803100223332043c091002f005c05a4035800606040bb8efd089d000609e8031022a2504772827906d639ac0008141010d005e4a7801712ee25b4018896a802f005c001849f061638140578eae802f005c01a805f810a0034031803f00d602fc088861d0e2e22e445b8a9d103e03745a284e3000100d64a78003002e25b44b58977046a24e430e8e4104f2146401a8343026501261a28258806b1c5c45c8691116e207c54e88bf149a004c06580ff127d005e01a808500c600fc03585b10c3a1c5c45f88b7149a2a7406180170052028a00bc063001a1c5c45b8a9d168a22fc52688b9113a0ad40e28017009100d601282350053000c02e87fa804b1d1c00bc00305e20a0c24f8ca70e26368c713842720ae0e9480d80f900a1001614b80038112084400280030c6617141f2861305822f8a001c0890052077400285d9004a24845218003016a25b44b889390c42279c138868b117202a4433868d0f66212400b8965025e017a00bc0b512da000c4b8802903ba279c45c80251242005c33d896f129e001424f80350afa038201ac003005b029c0964029811200940018921016a08444b8896d13ce22e400b894f00aa0dec46580051486305408c80a712ca15f46a684e11eb6131419c88eb07f209aa012c08912ee00a40128595124202d4016813f03ba000c4b689391a0e2594310841f027202da016c02903ba02d44908005004a000c4b689711272188408d83bc805325dc05a821112420414012813f005a039c4b680031172232c34688b7153a22fc45480e5056a16544b28fcd023e03d401480f2805b04fc0828025000600b438b89e7018200d45e0402d827e041401288b9002e00b44ac813b17a100b645b8a9d0d3600b40754035811a000c09d8225006904161088005020e052c0824107842200140018418804b022405a8d950226000c4bb8223004a24844b880e7117222dc4658a9d0d1a045c4b482e70ad6041c7118938804b00946668223000a0094089810591be2a540828e351cb207ca089c00304461064002402587fa088c4bb814b00061d3c296822312d2053421c8025022505360018d06829724942b0800500060f341d789dd0c32341c089413f800625c2084c30d021104f61b78174823709c438b80a9116e2a7440f868d02d6054c08d41398e2e381c45c88b711962a7440f80f502d6054c4fc41358c5a335409a86950ac2044a09bc63305de33541f28b690da2334c682413587ca18cc5c383b1070104a63198404820f041c3cc411b9c0e1e62079c2f7064a2262014c83b005102de0ac86210d36044c08d89e71172232c34688b7153a22fc52688a90d16047c079837110f602dc0cd813c81e703d40794119851607e207ac68d0d16047c50e40f3823620ec43b841306e900a6310869b02b2044c2b7802906e9039e44389e7122102de310869b1c4602da06dc41917a1035e01e84010065031620c824280bf01fc02f8006816f287412d816f0dd9000e0448211000501b60d48bba8027232c69c8b450195000e04480b5002601b43bb857d000602c62468139151a04847854003802601b43bb860920fe15f44908a4302e63b8460c819f0c8a379455c8519000604dc0a68167141101b60b9801300da01ce2e28b4080db01cc06c807300da3332049c51f12f501b60398013148605cc03680150117191454a83cd11be0414204848b02c901b60398173002600e403681730c8e0f5a036ca4300aa01b445c8717027e186454a89dd0f2a041438785c90b9608547c7816505a2077c0f940739b2a217c0b94037813a1374035401382e6004c317818f006e15fc04c807281030de46e34073891a0f942598f5e806f05cc3178c950b8a1c840198cc50a8a05cc317814b0df1004e044818f02e60fec322848d006e004c040406589c20192009c57f12ca138447581350126169c26c80030116004c1f980728117)))) (q (q (ReplayFast.packedGroup 6 0x11c00140a59786000a04fc09f000502661138002812b0a4c00140938cd2000a048d0050005023e8158002811b066400140839bf2000a040cdfd000501fe558800280f72ee4001407980f6000a03ac075000501de155800280e30ac4001406d850a000a034c34d0005018e1a7800280bf0aa40014059854e000a02bc1870005014e0bf800280a30614001401f85e2000a00dc0030016290c000801d050a02e400d803900aa010c72381330672000c0008285003a010c005803900aa055452180b902c212a43048645003e015c056828706d1007605a82eb0017002c05a400d800601e47d2849f04aa0f3c7f6400b92ee000c006801d0016099c04c8b4880332424312897e801b000c0058267000200347238051003a016c04c89650e2e001600288b91196353410f84930a46219c45b8a9d108a1e7c000830f127225b4029815b1126045400c856f13f220dc1a44051803a0004005832505ee1d5a015c90d0c4a267200ec05f00150036001828d19260c62005c0b5003a00ac0068051001625dc0388e471e3e0c1c09788b9116e1e7c54e896b1c8e04cc42288670d1e014e002821f00020c3c4b2896d127231bc2498893022a056c07780e90ade12f406782b313f1002e0018051001a007403c800300020a1460b8efd0a96151c3a3834d040a0cbc477836d066a0764879800b0711014600e80010077000c17982851cb634a404a80811e850036001801d00021d1c03e800d061a08746fc820517850036001828500fa003401d401d805601446ca8001000601e460b8fa507921d1c6fc81652056007407d881d031501460008d95000601e417a8e0509920ccc1a283bf004640ac0bd8359052500ae0018001050a00ac00180bd1b29013e0018285200a01f4006821d00770be41be80d705f618da018c325007500ae0bc8058801b000c03e800c802f000c0bb827e801b083440e85d5084a37e2000c00300020b64006804f05da025c14180b5002e06140f2901502060144114806d00562cc44b78053006219ec89f40318c8e00c2029c1470005001e0038ccc809f013c00082d9002e391c00686d30005013e0018267002f02d47578017016900a656182e4802f0bac006c00105b2005c1768e470052000c141800c8053000400b8e4705da0b640298028802f000c000804f012e005c80a81e50206014411482d9030a193404681f107e60dfa027c003009e0fc400bc0b5002e3aba027c06309fa005c0274063842e000a02ec6211ec5011624f825e804b13840914017802e00940008e47011e025a01bcc730005005e0018283004a000416c801705da0036694824f1cb6263461581b713de0254563800c804b009400080451c8e025c05a8037012e391c02cc0031596194c05d4037800605e40ed86f700f239047d28ddb0b060e8426982650afe167c2ce8036808b36540018001012e02f4723402580020b64012804505da014e001828300ba093c0e68095208a0aac6aa838b0242308c26a84d900ea043c1fb80ed04910116001802504da3f34012800105b2000c24f82831b72035401a82ab00a209940f481a9035a0a42012c0250053000417680291b29009605a80910006083c0124001800202d200dc5230125003600181cd1cb606dc57f8d612075000600180010036003409b809e801b000c0228001003618cc2e2800d07ca33546d0847116a6376c7fe8b8e808b000400d86330b8a0f9466a86130d9601140298b37177d014e1f88002808b000400d86330b8a0f943098a85001a0114094913f00ee049409a8976808b000c17880cc803700347574017800606c41788082801b000c00680010f5a1d1c02385c50c720f9430982c1026100360008a850c29000605a80011f9601a44b240018006014c1338063002e17640348001148615f40228efb12e2039c45c88671196253c34689650a461a2c6a6800d20da25b449c833900362cc413c8bad1096016403f40698006014c00b8063079a01a40018efd14ce41b2034c33d0939018e03180d900c6333403480528093106402440a181461c5a034c0030002290c37781c6801300140044063816a014c02fcd9500b7000c1e68079067a11da029ceaf002f005c05a404591ca000a018c0030506061411b8ab103ca40541788e13021e040c67e80231f1e09941e24017806200040038031002e19140318ccc8087000c0c2864705fa178c2f540318006005c000864504ce00c41fd848d0eee290c2be86a715720a8c08081628063005c0018001148601a46ca401785d60002003c57d0eee02c2000c0b512ee000c0038017000200c44ac89b7029e039c13380da8063001c00b894f12e2053c4f3400792ee25b400384fd002e00040188003129e24e44b28279092610347f98907165e25ba018c00709fa00044a7893904f21034483864700c5001e4b680170002001c0188003129e25bc4b2812f008a189448382671f9500c60018001041e001c00b896f120e1a8c312843907f625a2003c0030dc2005c00085d90cb22cbc018894f12ca241c09784930c4a04cc38b8341068622e445b879f0d262a7421a8115027a168c0638313000e1efa018cd310001005e018801709fa013a00bc03120da005c0004031800600040188053008626f44b1898900b6253427e8279081a246c27081c311fd016e4c480f32255010e4b680a100a6) (q (ReplayFast.packedGroup 5 0x122009c0170026259200ac015002f12c400d40158012000c000801712ca037400980150312007c045849f0152011200fc02100ae0202009c0130011005e4b280090006030c00a800103220fec0454009801202d2005c00301b100260018009008e002c3a3400f800201b4033400b800201b403380098e8e007c004800304861a1c00840098016003c000800300da398400b80090ba6175455b81890125007e175800f8e8e000c0078149004a003c005801f093e000c0a4800100da138c03080a9004e00b40348205031223bc19780d71d11007e001800f0292009400780d305ee000c0a4800109c601841858325182e16a401e8ed8801f003c00d401d80062f42008c0030435003e000800b00da127c00e800f015200b40df801f0a32305c00885d50bda0834538805f11dd00b624f80031b46012a007c001003a002c007801f0a3e25a200fc00b00060624176800100da04cc19c80d718ce23bc18a808c801f000400e849f000601b46d184df194e07cc80d800f0095007624f806d008201f40418a73014a0134102818c8017002c00dc0031f99002e756874700160004001806d0012127c73085d30196005c2c18ab70b7e025200bc0390059002e4b887470016000c000800d012d002e005896d00021d1c04880010e8e003424f8717116e2a7445f8a4d000601b44bb88eb12d624e408a8691002e32a4071852702660ce427189690b0600d403b800100da016406d40178ade0dcc064400d893e01b400f801717d6137c2e980d705a2032c190400b8e8e25c417a8001000601b40278091008201f40418023066201e41998e42800702d400d81b90016010c001800580ba021a001c001003a006c006800b007600c4021812f1c8e04cc19c806d000a15f415e8757037a070438680bf00a6000c647807519210016000800b003a006c01d8031001a010c723871712ca00144bb403180da290c19280d300620c3410e80830182015c395808f11de02b4063820109b217bc1d080ae80630bdc192806d00620d6c01e85a90b4a034421e845f0106030401180330166015c0fe80990459007600e8d948087033400d401d80b6006e757800b8002002c150801b00d60004036801d0172064a00dc00b00020a84005801d00e6000400e806d0172010c00d801909ba00aa001cdef0005037610380028097012c00140b98172000a06dc44d0005035e213800281ab0c0c00140cf965e000a066c2670005032e7138002818f434c00140c3841e000a060c7db000502fe5d68002817b34fc00140bb9a82000a05bc779000501be03780028163416c00140af9ac2000a054c0d50005029e0eb8002808f) (ReplayFast.packedGroup 3 0x4400b80198012006400180650039005e0068017001218645ad800d00a2002430c801b0be20f04246800100da01c4067806f21a228245a782650e56382200dc0090c32000403480631411005e0088d94802b01e400a4013801a002430c8003000201b42e380b700c601e406a80bb179e0012008c00d01460022006c013001a0024008861d0039004e004803f0c3a0212006c00901560bac3a380091e3e02ac0008091093e003449b849f00121864000806d028a004c041802301f622d4539807b077e0e3409580368027127c1e4848b099212ac05840098012000c04f8012802b02f40534013803600240098015013a))) (q (ReplayFast.packedGroup 2 0x1c0018046800f1d1c00780058012001404286210c4a026c003802e800b004c00c80130012000c0008011000a00e402a8cc91486003430c806d002a0fec06a802b01420ce428f80288027001c00d800d00260ea2003c011001a000400180dd000d0046008801700370024002800d0006007431080c4802f) (q (ReplayFast.packedGroup 1 0x186400280070002026c093862d0b8a01fc0174001800e000400182a10015000e0018005013e001c00280090002043406f800b000f0014001809f000a) (ReplayFast.packedGroup 0 0x890012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h54 h58 h59 h64 h96 h100 h107 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3515,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,(R (R u100 Z1846 100) u108 108),(R Z2619 u59 59)⟩,⟨⟨(R Z472 u66 66),Z3765,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1237,(R u100 Z2038 100),(R u54 Z2760 54)⟩,⟨⟨(R u70 Z674 70),Z4032,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,Z2306,(R u57 Z2924 57)⟩,⟨⟨Z882,Z4118,Z882,Z882⟩,Z1578,Z2416,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3574,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1886,Z2652⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,(R Z1294 u58 58),(R u121 Z2096 121),Z2815⟩,⟨⟨(R u71 Z720 71),(R (R Z4050 u32 32) u96 96),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,Z2333,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z916,Z4143,Z916,Z916⟩,(R u65 Z1670 65),Z2469,Z3335⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3613,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1139 71),(R u70 Z1940 70),(R u100 Z2683 100)⟩,⟨⟨Z580,Z3863,Z580,Z580⟩,(R Z1348 u59 59),Z2161,Z2839⟩,⟨⟨Z792,Z4070,Z792,Z792⟩,Z1490,Z2362,Z3200⟩,⟨⟨(R Z949 u67 67),Z4159,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u100 Z1722 100),(R u57 Z2506 57),Z3386⟩⟩,⟨⟨⟨Z433,Z3696,Z433,Z433⟩,Z1193,(R u71 Z1991 71),(R u54 Z2710 54)⟩,⟨⟨(R Z631 u69 69),Z3886,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1383,(R u44 Z2239 44),Z2859⟩,⟨⟨(R u65 Z835 65),Z4088,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1531 u96 96),Z2382,Z3257⟩,⟨Z992,(R u107 (R u100 Z1777 100) 107),Z2570,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3522,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,(R (R u100 Z1851 100) u108 108),Z2627⟩,⟨⟨Z480,Z3775,Z480,Z480⟩,(R u121 Z1252 121),(R u100 Z2048 100),(R u54 Z2765 54)⟩,⟨⟨Z682,Z4037,Z682,Z682⟩,(R Z1424 u96 96),Z2313,(R u57 Z2928 57)⟩,⟨⟨(R Z892 u66 66),Z4122,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1583 u96 96),(R u107 Z2421 107),(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3581,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1097 70),Z1895,Z2660⟩,⟨⟨Z554,Z3829,Z554,Z554⟩,Z1312,(R u121 (R u107 Z2104 107) 121),Z2820⟩,⟨⟨(R u71 Z727 71),Z4056,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,Z2341,(R u57 Z3111 57)⟩,⟨⟨Z926,Z4147,Z926,Z926⟩,(R u65 Z1679 65),(R Z2484 u108 108),Z3352⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3635,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R Z1952 u118 118),(R u100 Z2687 100)⟩,⟨⟨(R Z602 u5 5),Z3873,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1354,(R (R Z2167 u108 108) u122 122),Z2844⟩,⟨⟨(R u1 Z804 1),Z4074,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1502 u32 32),Z2367,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z956,Z4163,Z956,Z956⟩,(R u100 Z1730 100),(R u121 Z2522 121),Z3412⟩⟩,⟨⟨⟨Z448,Z3710,Z448,Z448⟩,(R (R Z1213 u72 72) u96 96),(R u71 Z1999 71),Z2738⟩,⟨⟨(R u6 Z641 6),Z4018,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1390,Z2276,(R u54 Z2871 54)⟩,⟨⟨Z847,(R (R Z4094 u32 32) u96 96),Z847,Z847⟩,Z1546,Z2390,(R Z3262 u123 123)⟩,⟨Z999,Z1784,(R (R Z2588 u118 118) u122 122),Z3486⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3550,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R Z1053 u69 69),Z1869,(R Z2642 u123 123)⟩,⟨⟨Z506,Z3783,Z506,Z506⟩,(R u121 Z1260 121),Z2064,(R u54 Z2771 54)⟩,⟨⟨(R u7 Z697 7),Z4042,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,(R Z2325 u125 125),(R u121 Z2944 121)⟩,⟨⟨(R Z897 u66 66),Z4135,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u1 Z1644 1),(R u107 Z2427 107),Z3320⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3593,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),(R Z1904 u69 69),Z2675⟩,⟨⟨Z561,Z3837,Z561,Z561⟩,(R Z1320 u122 122),Z2117,Z2829⟩,⟨⟨Z735,Z4060,Z735,Z735⟩,(R Z1477 u125 125),Z2348,(R u57 Z3118 57)⟩,⟨⟨Z933,Z4151,Z933,Z933⟩,Z1687,(R u57 Z2490 57),Z3373⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3645,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1155 71),(R u7 Z1968 7),Z2691⟩,⟨⟨Z616,Z3878,Z616,Z616⟩,(R Z1371 u123 123),(R u107 Z2214 107),Z2849⟩,⟨⟨Z814,Z4079,Z814,Z814⟩,Z1514,Z2372,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z975,Z4167,Z975,Z975⟩,(R Z1744 u66 66),(R u121 Z2529 121),Z3425⟩⟩,⟨⟨⟨Z454,Z3735,Z454,Z454⟩,(R u57 Z1220 57),(R u71 Z2004 71),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4024,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1403,Z2294,Z2902⟩,⟨⟨Z863,(R (R Z4098 u32 32) u96 96),Z863,Z863⟩,Z1552,(R Z2404 u43 43),Z3293⟩,⟨Z1003,(R u100 Z1828 100),(R (R Z2593 u118 118) u122 122),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3566,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1071 6),Z1880,Z2647⟩,⟨⟨(R u107 Z513 107),Z3789,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1277,(R u57 Z2081 57),Z2808⟩,⟨⟨(R u7 Z704 7),Z4046,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1451,Z2329,Z3096⟩,⟨⟨Z905,Z4139,Z905,Z905⟩,(R u1 Z1655 1),(R u44 Z2446 44),Z3327⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3602,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),(R u54 (R u6 Z1924 6) 54),(R u100 Z2679 100)⟩,⟨⟨(R Z576 u108 108),Z3859,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1344 u59 59),(R u44 Z2130 44),Z2835⟩,⟨⟨(R (R Z786 u72 72) u96 96),(R (R Z4064 u32 32) u96 96),(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1481,Z2358,Z3158⟩,⟨⟨Z942,Z4155,Z942,Z942⟩,(R (R Z1715 u2 2) u36 36),(R u57 Z2499 57),Z3380⟩⟩,⟨⟨⟨Z421,Z3684,Z421,Z421⟩,Z1170,(R u7 Z1977 7),Z2700⟩,⟨⟨Z625,Z3882,Z625,Z625⟩,Z1375,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2855⟩,⟨⟨(R u65 Z828 65),Z4084,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1526,Z2378,(R Z3237 u59 59)⟩,⟨Z981,(R (R (R Z1771 u3 3) u36 36) u43 43),Z2541,Z3446⟩⟩,⟨⟨⟨Z463,Z3756,Z463,Z463⟩,(R u57 Z1229 57),Z2019,(R u54 Z2754 54)⟩,⟨⟨(R u70 Z667 70),Z4028,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1410,Z2301,(R Z2908 u118 118)⟩,⟨⟨Z875,Z4114,Z875,Z875⟩,Z1572,Z2412,Z3301⟩,⟨(R Z1027 u5 5),(R u100 Z1835 100),Z2607,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,(R (R u100 Z1847 100) u108 108),(R Z2620 u59 59)⟩,⟨⟨(R Z473 u66 66),Z3767,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1246 121),(R u100 Z2042 100),(R u54 Z2761 54)⟩,⟨⟨(R u70 Z676 70),Z4033,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,Z2307,(R u57 Z2925 57)⟩,⟨⟨Z884,Z4119,Z884,Z884⟩,Z1579,Z2418,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3575,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1089 70),Z1889,Z2654⟩,⟨⟨(R u44 Z540 44),Z3818,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1306,(R u121 Z2098 121),Z2817⟩,⟨⟨(R u71 Z721 71),Z4052,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,Z2335,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R Z919 u3 3),Z4144,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u65 Z1673 65),Z2475,Z3339⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3620,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2684⟩,⟨⟨Z590,Z3864,Z590,Z590⟩,Z1350,(R (R Z2164 u108 108) u122 122),Z2840⟩,⟨⟨(R u1 Z795 1),Z4071,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2363,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R Z950 u67 67),Z4160,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1724,Z2511,Z3388⟩⟩,⟨⟨⟨Z437,Z3701,Z437,Z437⟩,Z1196,(R u71 Z1993 71),Z2712⟩,⟨⟨Z633,Z4015,Z633,Z633⟩,Z1384,(R u44 Z2242 44),(R u54 Z2860 54)⟩,⟨⟨(R u65 Z837 65),Z4089,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1533 u96 96),Z2384,(R (R Z3258 u123 123) u125 125)⟩,⟨Z994,(R u100 Z1778 100),Z2571,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,Z1852,Z2633⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3776,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u121 Z1255 121),(R u100 Z2049 100),(R u54 Z2767 54)⟩,⟨⟨Z686,Z4039,Z686,Z686⟩,(R Z1426 u96 96),Z2317,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z894 u66 66),Z4132,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1584 u96 96),Z2422,Z3317⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3582,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1100 70),(R Z1900 u69 69),Z2662⟩,⟨⟨Z555,Z3830,Z555,Z555⟩,(R Z1317 u122 122),(R u121 (R u107 Z2106 107) 121),Z2821⟩,⟨⟨(R u71 Z729 71),Z4057,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2343,(R u57 Z3112 57)⟩,⟨⟨Z928,Z4148,Z928,Z928⟩,(R u65 Z1682 65),(R Z2486 u108 108),Z3353⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3641,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1150 71),(R u7 Z1962 7),Z2688⟩,⟨⟨Z610,Z3874,Z610,Z610⟩,Z1360,(R Z2168 u122 122),Z2845⟩,⟨⟨(R u1 Z806 1),Z4075,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1505 u32 32),Z2368,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z962,Z4164,Z962,Z962⟩,(R u100 Z1731 100),(R u121 Z2523 121),Z3415⟩⟩,⟨⟨⟨Z450,Z3727,Z450,Z450⟩,(R (R Z1214 u72 72) u96 96),(R u71 Z2000 71),Z2739⟩,⟨⟨(R u6 Z642 6),(R (R Z4019 u32 32) u96 96),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1391,Z2278,(R u54 Z2875 54)⟩,⟨⟨Z854,(R (R Z4095 u32 32) u96 96),Z854,Z854⟩,Z1547,Z2392,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1000,(R u107 Z1786 107),(R (R Z2589 u118 118) u122 122),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3560,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1063 6),(R Z1874 u5 5),(R Z2644 u123 123)⟩,⟨⟨(R u107 Z507 107),Z3784,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1261 121),(R u57 Z2070 57),(R u54 Z2776 54)⟩,⟨⟨(R u7 Z700 7),Z4043,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1434,(R Z2326 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z898,Z4136,Z898,Z898⟩,(R u1 Z1647 1),Z2432,Z3321⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3596,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1118 7),(R u6 Z1909 6),(R u100 Z2676 100)⟩,⟨⟨Z565,Z3841,Z565,Z565⟩,(R Z1321 u122 122),(R u44 Z2121 44),Z2830⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4061,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1478 u125 125),Z2351,(R u57 Z3122 57)⟩,⟨⟨Z935,Z4152,Z935,Z935⟩,Z1693,(R u57 Z2493 57),Z3375⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3651,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1156 71),(R u7 Z1971 7),(R u100 Z2692 100)⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,(R Z1372 u123 123),(R (R (R u107 Z2217 107) u108 108) u123 123),Z2850⟩,⟨⟨(R u65 Z821 65),Z4081,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,Z2374,(R (R Z3233 u59 59) u64 64)⟩,⟨Z976,Z1746,(R u121 Z2531 121),Z3441⟩⟩,⟨⟨⟨Z457,Z3737,Z457,Z457⟩,(R u57 Z1223 57),Z2005,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z656,Z4025,Z656,Z656⟩,Z1404,Z2297,Z2903⟩,⟨⟨(R Z868 u2 2),(R (R Z4099 u32 32) u96 96),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1553,(R u107 Z2409 107),Z3295⟩,⟨Z1004,(R u100 Z1829 100),Z2594,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3568,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u54 (R u6 Z1073 6) 54),Z1881,Z2648⟩,⟨⟨(R u107 Z516 107),Z3792,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1291 u58 58),(R u57 Z2083 57),Z2811⟩,⟨⟨(R u7 Z706 7),Z4047,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1453,Z2330,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z907,Z4140,Z907,Z907⟩,(R u1 Z1656 1),(R Z2459 u64 64),Z3328⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3608,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1127 7),(R u54 (R u6 Z1925 6) 54),Z2680⟩,⟨⟨(R Z577 u108 108),Z3860,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1345 u59 59),(R u44 Z2132 44),Z2836⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4066,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1486,Z2359,(R u54 Z3167 54)⟩,⟨⟨(R Z945 u67 67),Z4156,(R Z945 u67 67),(R Z945 u67 67)⟩,(R (R Z1716 u2 2) u36 36),(R u57 Z2502 57),Z3382⟩⟩,⟨⟨⟨Z424,Z3686,Z424,Z424⟩,(R (R Z1184 u8 8) u32 32),(R u7 Z1978 7),(R u54 Z2704 54)⟩,⟨⟨(R Z627 u69 69),Z3883,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1377,(R (R u107 Z2222 107) u123 123),Z2856⟩,⟨⟨(R u65 Z830 65),Z4085,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1528 u96 96),Z2379,Z3245⟩,⟨Z985,(R u100 Z1773 100),(R u54 Z2542 54),Z3456⟩⟩,⟨⟨⟨Z466,Z3757,Z466,Z466⟩,(R u57 Z1232 57),Z2025,(R u54 Z2755 54)⟩,⟨⟨(R u70 Z668 70),Z4029,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1411,Z2302,(R Z2909 u118 118)⟩,⟨⟨Z876,Z4115,Z876,Z876⟩,Z1573,(R u107 Z2413 107),Z3302⟩,⟨(R Z1028 u5 5),(R u100 Z1837 100),(R Z2615 u59 59),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3519,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,(R (R u100 Z1849 100) u108 108),Z2624⟩,⟨⟨Z474,Z3773,Z474,Z474⟩,(R u121 Z1249 121),(R u100 Z2043 100),(R u54 Z2762 54)⟩,⟨⟨(R u70 Z677 70),Z4034,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1422 u96 96),Z2309,(R u57 Z2926 57)⟩,⟨⟨Z886,Z4120,Z886,Z886⟩,(R Z1581 u96 96),(R u107 Z2419 107),(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3577,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1890,Z2656⟩,⟨⟨(R u44 Z542 44),Z3823,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1307,(R u121 Z2100 121),Z2818⟩,⟨⟨(R u71 Z723 71),Z4054,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2337,(R u57 Z3106 57)⟩,⟨⟨(R Z924 u3 3),Z4145,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u65 Z1675 65),(R Z2482 u108 108),Z3341⟩⟩,⟨⟨⟨Z391,Z3623,Z391,Z391⟩,(R u71 Z1144 71),(R u70 Z1946 70),(R u100 Z2685 100)⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,Z1351,(R Z2165 u108 108),Z2841⟩,⟨⟨(R u1 Z798 1),Z4072,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2365,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z951,Z4161,Z951,Z951⟩,Z1725,(R u121 Z2516 121),Z3390⟩⟩,⟨⟨⟨Z440,Z3703,Z440,Z440⟩,Z1202,(R u71 Z1994 71),Z2713⟩,⟨⟨(R u6 Z635 6),Z4016,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1385,(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u54 Z2862 54)⟩,⟨⟨Z840,(R (R Z4091 u32 32) u96 96),Z840,Z840⟩,Z1534,Z2385,(R (R Z3259 u123 123) u125 125)⟩,⟨Z996,(R u107 (R u100 Z1780 100) 107),Z2577,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,Z1857,Z2639⟩,⟨⟨Z503,Z3778,Z503,Z503⟩,(R u121 Z1257 121),(R u100 Z2054 100),(R u54 Z2768 54)⟩,⟨⟨(R u7 Z694 7),Z4040,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1427 u96 96),Z2320,(R u121 Z2942 121)⟩,⟨⟨(R Z895 u66 66),Z4133,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1585 u96 96),Z2424,Z3318⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3589,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1105 u118 118),(R Z1901 u69 69),Z2665⟩,⟨⟨Z556,Z3833,Z556,Z556⟩,(R Z1318 u122 122),(R u121 Z2107 121),Z2823⟩,⟨⟨(R u71 Z730 71),Z4058,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,Z2345,(R u57 Z3116 57)⟩,⟨⟨Z929,Z4149,Z929,Z929⟩,(R u65 Z1684 65),(R Z2487 u108 108),Z3357⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3642,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1152 71),(R u7 Z1965 7),(R u100 Z2689 100)⟩,⟨⟨Z612,Z3875,Z612,Z612⟩,Z1365,(R (R Z2169 u108 108) u122 122),Z2846⟩,⟨⟨(R u1 Z808 1),Z4076,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,Z2369,Z3211⟩,⟨⟨Z972,Z4165,Z972,Z972⟩,(R u100 Z1733 100),(R u121 Z2525 121),Z3417⟩⟩,⟨⟨⟨Z451,Z3730,Z451,Z451⟩,(R (R Z1215 u72 72) u96 96),(R u71 Z2002 71),Z2745⟩,⟨⟨(R u6 Z644 6),Z4021,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,Z2280,(R Z2884 u64 64)⟩,⟨⟨Z856,(R (R Z4096 u32 32) u96 96),Z856,Z856⟩,Z1549,Z2396,Z3291⟩,⟨Z1001,(R u107 Z1789 107),(R Z2591 u122 122),Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3563,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1065 6),(R Z1875 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R u107 Z510 107),Z3786,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1263,(R u57 Z2072 57),Z2806⟩,⟨⟨(R u7 Z701 7),Z4044,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1439,(R Z2327 u125 125),Z3052⟩,⟨⟨Z900,Z4137,Z900,Z900⟩,(R u1 Z1649 1),Z2435,Z3323⟩⟩,⟨⟨⟨Z368,Z3598,Z368,Z368⟩,(R u7 Z1120 7),(R u54 (R u6 Z1915 6) 54),Z2677⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,Z1322,Z2124,Z2833⟩,⟨⟨Z772,Z4062,Z772,Z772⟩,(R Z1479 u125 125),Z2356,(R u57 Z3123 57)⟩,⟨⟨Z937,Z4153,Z937,Z937⟩,Z1701,(R u57 Z2496 57),Z3376⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3663,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1158,(R u7 Z1974 7),(R u100 Z2693 100)⟩,⟨⟨Z619,Z3880,Z619,Z619⟩,(R Z1373 u123 123),(R (R (R u107 Z2219 107) u108 108) u123 123),Z2853⟩,⟨⟨(R u65 Z824 65),Z4082,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,Z2376,(R (R Z3234 u59 59) u64 64)⟩,⟨Z977,(R (R (R Z1768 u3 3) u36 36) u43 43),(R u121 Z2532 121),Z3443⟩⟩,⟨⟨⟨Z459,Z3746,Z459,Z459⟩,(R u57 Z1225 57),Z2011,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4026,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1405,Z2299,(R Z2906 u118 118)⟩,⟨⟨Z872,(R (R Z4100 u32 32) u96 96),Z872,Z872⟩,(R Z1555 u32 32),Z2410,Z3296⟩,⟨Z1019,(R u100 Z1831 100),Z2595,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3570,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u54 (R u6 Z1076 6) 54),Z1883,Z2649⟩,⟨⟨(R u107 Z519 107),Z3803,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1292 u58 58),(R Z2086 u43 43),Z2813⟩,⟨⟨(R u71 Z714 71),Z4048,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1454,Z2331,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z911,Z4141,Z911,Z911⟩,(R u1 Z1659 1),Z2463,Z3331⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3610,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),(R u70 Z1935 70),(R u100 Z2681 100)⟩,⟨⟨(R Z578 u108 108),Z3861,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1346 u59 59),(R Z2142 u58 58),Z2837⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4068,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1487,Z2360,(R u54 Z3178 54)⟩,⟨⟨(R Z947 u67 67),Z4157,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u100 Z1720 100),(R u57 Z2503 57),Z3384⟩⟩,⟨⟨⟨Z427,Z3689,Z427,Z427⟩,(R (R Z1187 u8 8) u32 32),Z1979,(R u54 Z2706 54)⟩,⟨⟨(R Z628 u69 69),Z3884,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,(R u44 Z2235 44),Z2857⟩,⟨⟨(R u65 Z832 65),Z4086,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1529 u96 96),Z2380,Z3246⟩,⟨Z986,(R u107 (R u100 Z1774 100) 107),(R u54 Z2548 54),Z3469⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3762,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1234 57),(R (R Z2033 u8 8) u36 36),(R u54 Z2758 54)⟩,⟨⟨(R u70 Z670 70),Z4030,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,Z2303,Z2910⟩,⟨⟨Z878,Z4116,Z878,Z878⟩,Z1575,(R u107 Z2414 107),Z3304⟩,⟨Z1032,(R u100 Z1838 100),(R Z2616 u59 59),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3521,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1041,(R (R u100 Z1850 100) u108 108),Z2626⟩,⟨⟨Z477,Z3774,Z477,Z477⟩,(R u121 Z1251 121),Z2045,(R u54 Z2764 54)⟩,⟨⟨(R u70 Z679 70),(R (R Z4035 u32 32) u96 96),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1423 u96 96),Z2311,(R u57 Z2927 57)⟩,⟨⟨Z889,Z4121,Z889,Z889⟩,(R Z1582 u96 96),(R u107 Z2420 107),(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3579,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1095 70),Z1892,Z2658⟩,⟨⟨(R u44 Z543 44),Z3824,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1309,(R u121 (R u107 Z2102 107) 121),Z2819⟩,⟨⟨(R u71 Z726 71),Z4055,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2339,(R u57 Z3110 57)⟩,⟨⟨Z925,Z4146,Z925,Z925⟩,(R u65 Z1676 65),(R Z2483 u108 108),Z3351⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3633,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u70 Z1949 70),Z2686⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,Z1353,(R (R Z2166 u108 108) u122 122),Z2843⟩,⟨⟨(R u1 Z802 1),Z4073,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2366,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z953,Z4162,Z953,Z953⟩,Z1727,(R u121 Z2519 121),Z3408⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3708,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1210 u72 72) u96 96),(R u71 Z1997 71),Z2726⟩,⟨⟨(R u6 Z638 6),Z4017,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R u44 (R Z2249 u36 36) 44),(R u54 Z2863 54)⟩,⟨⟨Z845,(R (R Z4093 u32 32) u96 96),Z845,Z845⟩,Z1545,Z2386,(R (R Z3260 u123 123) u125 125)⟩,⟨Z998,(R u107 Z1783 107),Z2583,Z3483⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3546,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1051 u69 69),Z1863,(R Z2641 u123 123)⟩,⟨⟨(R u107 Z504 107),Z3780,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1258 121),(R Z2061 u72 72),(R u54 Z2770 54)⟩,⟨⟨(R u7 Z695 7),Z4041,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R Z2323 u125 125),(R u121 Z2943 121)⟩,⟨⟨(R Z896 u66 66),Z4134,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1640,(R u107 Z2425 107),Z3319⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3591,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R Z1902 u69 69),Z2674⟩,⟨⟨Z559,Z3835,Z559,Z559⟩,(R Z1319 u122 122),(R u121 Z2109 121),Z2824⟩,⟨⟨(R u71 Z732 71),Z4059,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),Z2346,(R u57 Z3117 57)⟩,⟨⟨Z931,Z4150,Z931,Z931⟩,(R u65 Z1685 65),Z2488,Z3372⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3644,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),(R u7 Z1967 7),(R u100 Z2690 100)⟩,⟨⟨Z613,Z3876,Z613,Z613⟩,(R Z1370 u123 123),(R u107 Z2209 107),Z2847⟩,⟨⟨(R u1 Z811 1),(R (R Z4077 u32 32) u96 96),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,Z2371,Z3231⟩,⟨⟨Z973,Z4166,Z973,Z973⟩,Z1736,(R u121 Z2528 121),Z3424⟩⟩,⟨⟨⟨Z453,Z3733,Z453,Z453⟩,Z1216,(R u71 Z2003 71),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4023,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1400 u32 32),Z2283,Z2890⟩,⟨⟨Z860,(R (R Z4097 u32 32) u96 96),Z860,Z860⟩,Z1550,Z2398,Z3292⟩,⟨Z1002,(R u100 Z1826 100),(R (R Z2592 u118 118) u122 122),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3564,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u54 (R u6 Z1067 6) 54),Z1879,(R Z2646 u123 123)⟩,⟨⟨Z512,Z3787,Z512,Z512⟩,Z1269,(R u57 Z2074 57),Z2807⟩,⟨⟨(R u7 Z703 7),Z4045,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1450,(R Z2328 u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z902,Z4138,Z902,Z902⟩,(R u1 Z1653 1),(R u44 Z2436 44),Z3325⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3599,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),(R u54 (R u6 Z1921 6) 54),Z2678⟩,⟨⟨(R Z575 u108 108),Z3858,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1333,Z2126,Z2834⟩,⟨⟨Z778,Z4063,Z778,Z778⟩,(R Z1480 u125 125),Z2357,(R u57 Z3124 57)⟩,⟨⟨Z939,Z4154,Z939,Z939⟩,Z1710,(R u57 Z2497 57),Z3378⟩⟩,⟨⟨⟨Z417,Z3670,Z417,Z417⟩,Z1163,(R u7 Z1976 7),Z2695⟩,⟨⟨Z622,Z3881,Z622,Z622⟩,(R Z1374 u123 123),(R (R (R u107 Z2220 107) u108 108) u123 123),Z2854⟩,⟨⟨(R u65 Z826 65),Z4083,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1525,Z2377,(R (R Z3236 u59 59) u64 64)⟩,⟨Z980,(R (R (R Z1770 u3 3) u36 36) u43 43),Z2537,Z3445⟩⟩,⟨⟨⟨Z460,Z3752,Z460,Z460⟩,(R u57 Z1226 57),Z2013,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z664 70),Z4027,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1409,Z2300,(R Z2907 u118 118)⟩,⟨⟨Z873,(R (R Z4101 u32 32) u96 96),Z873,Z873⟩,Z1571,Z2411,Z3298⟩,⟨Z1022,(R u100 Z1832 100),Z2601,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3572,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u54 (R u6 Z1077 6) 54),Z1884,Z2651⟩,⟨⟨(R Z521 u67 67),Z3816,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1293 u58 58),(R u121 (R u107 Z2093 107) 121),Z2814⟩,⟨⟨(R u71 Z717 71),Z4049,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,Z2332,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z913,Z4142,Z913,Z913⟩,Z1661,Z2464,Z3333⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3611,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),(R u70 Z1938 70),Z2682⟩,⟨⟨(R Z579 u108 108),Z3862,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1347 u59 59),Z2150,Z2838⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4069,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1488,Z2361,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z948 u67 67),Z4158,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u100 Z1721 100),(R u57 Z2505 57),Z3385⟩⟩,⟨⟨⟨Z431,Z3690,Z431,Z431⟩,Z1190,(R u71 Z1988 71),(R u54 Z2707 54)⟩,⟨⟨(R Z630 u69 69),Z3885,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1379,(R u44 Z2236 44),Z2858⟩,⟨⟨(R u65 Z834 65),Z4087,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1530 u96 96),Z2381,Z3247⟩,⟨Z991,(R u100 Z1775 100),(R Z2565 u58 58),Z3470⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3763,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1235 57),(R (R Z2034 u8 8) u36 36),(R u54 Z2759 54)⟩,⟨⟨(R u70 Z673 70),Z4031,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,Z2304,(R Z2911 u118 118)⟩,⟨⟨Z880,Z4117,Z880,Z880⟩,Z1576,(R u107 Z2415 107),Z3307⟩,⟨Z1034,(R u100 Z1841 100),(R Z2618 u59 59),Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
