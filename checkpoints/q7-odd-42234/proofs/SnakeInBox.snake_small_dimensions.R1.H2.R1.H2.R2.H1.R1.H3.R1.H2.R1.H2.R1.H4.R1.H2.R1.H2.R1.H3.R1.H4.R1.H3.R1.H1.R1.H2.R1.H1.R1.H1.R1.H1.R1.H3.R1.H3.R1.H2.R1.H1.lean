import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (lf 88858040197222780681601030) (lf 4765294659) (lf 130307497435301)) (node (node (lf 5570207763) (lf 3457393) (lf 5570207763) (lf 5570207763)) (lf 7315234859) (lf 129207314768067) (lf 139104127639781)) (node (node (lf 119307280507029) (lf 17046683665) (lf 119307280507029) (lf 119307280507029)) (lf 31339638464533) (lf 118761551593620) (lf 7986667575)) (node (node (lf 6375596055) (lf 15705047146) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 121510733455517) (lf 3260687))) (node (node (node (lf 565253) (lf 3375445) (lf 565253) (lf 565253)) (lf 22542605918217) (lf 55531042086981) (lf 130857454854310)) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8707709976289488486564) (lf 14832738501) (lf 7449960527)) (node (node (lf 32437673631771) (lf 102265856147496) (lf 32437673631771) (lf 32437673631771)) (lf 11437512784544570728486) (lf 122060220711062) (lf 69827243532351)) (node (node (lf 106113677910173) (lf 16644751446) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665309) (lf 8523604055) (lf 3277083))) (node (node (node (lf 684626317392527492) (lf 3195229) (lf 684626317392527492) (lf 684626317392527492)) (lf 128105521160359) (lf 56630687883331) (lf 128108608659625)) (node (node (lf 1237015) (lf 15301910628) (lf 1237015) (lf 1237015)) (lf 11745452199) (lf 16040714443) (lf 1144045712696983758)) (node (node (lf 981871590655615122) (lf 125356405981236) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 136354006221012) (lf 16980582593)) (node (node (lf 11476983971) (lf 16913317990) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 1004422578034032798) (lf 3195179))) (node (node (node (lf 1433735) (lf 3539301) (lf 1433735) (lf 1433735)) (lf 58827831861283) (lf 1477237858288304136) (lf 131407546245323)) (node (node (lf 118209782145171) (lf 15301927012) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766697) (lf 1744981) (lf 1007735)) (node (node (lf 12684861595) (lf 139650191573046) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 122610245001371) (lf 3514795)) (node (lf 99517413531813) (lf 7084410014100092207262) (lf 6913024067) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 6644392003) (lf 129757741613220)) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (lf 4094009381) (lf 1679437) (lf 139104127639725)) (node (node (lf 88520954912905) (lf 102264782405656) (lf 88520954912905) (lf 88520954912905)) (lf 11363716799950966136852) (lf 103367511432038939215151174) (lf 136904768684216)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (lf 12550758555) (lf 139103053717661) (lf 3178773))) (node (node (node (lf 1613957) (lf 3490133) (lf 1613957) (lf 1613957)) (lf 31338833158153) (lf 125908377182403) (lf 1908841)) (node (node (lf 117108257235091) (lf 3506559) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 1695823) (lf 8523735119)) (node (node (lf 50031738707987) (lf 119858042454056) (lf 50031738707987) (lf 50031738707987)) (lf 12416639143) (lf 48934106603545) (lf 14093884496544902529086)) (node (node (lf 864779649745649808) (lf 126458467762266) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557138605) (lf 69825364451415) (lf 3244321))) (node (node (node (lf 9887797121271134814212) (lf 3408225) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128104447385737) (lf 127007486173379) (lf 128108541542568)) (node (node (lf 47832447000599) (lf 2031749) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 8781650092566125297862) (lf 1144045712428351662)) (node (node (lf 2214830107) (lf 16912908340) (lf 2214830107) (lf 2214830107)) (lf 101717107875993) (lf 1794139) (lf 3162371)) (node (node (lf 29139809902627) (lf 139653681234026) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 6376104025) (lf 3457327))) (node (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (lf 129204361732267) (lf 58829979607107) (lf 130857723322570)) (node (node (lf 7896026202252887867526) (lf 2031751) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499317) (lf 51132995510293) (lf 1007699)) (node (node (lf 12684861589) (lf 119859250413626) (lf 12684861589) (lf 12684861589)) (lf 9150418326558640242840) (lf 120960977551514) (lf 3211529)) (node (lf 6641602578041397330052) (lf 9371810785588483047582) (lf 106993846205060452603936802) (lf 3522871)))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (lf 127005338427555) (lf 111063963566275) (lf 108203214782563847118798886)) (node (node (lf 1237139) (lf 3539315) (lf 1237139) (lf 1237139)) (lf 11611234469) (lf 6241755205) (lf 1135037413930598572)) (node (node (lf 119309428007049) (lf 119856968712216) (lf 119309428007049) (lf 119309428007049)) (lf 12416622741) (lf 122610110881991) (lf 8255266907)) (node (node (lf 12819095703) (lf 128657088397396) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 1135028616763637916) (lf 3227927))) (node (node (node (lf 581639) (lf 3473751) (lf 581639) (lf 581639)) (lf 89464347826474012186542088) (lf 1026937276495052932) (lf 860263)) (node (node (lf 99516339658901) (lf 12214902838) (lf 99516339658901) (lf 99516339658901)) (lf 4228243495) (lf 6375989319) (lf 69826438291503)) (node (node (lf 120407194837147) (lf 16644374568) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 729173) (lf 17114718431)) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 122610245099727) (lf 3211559))) (node (node (node (lf 1417373) (lf 3514795) (lf 1417373) (lf 1417373)) (lf 8560118005452542083208) (lf 1035941177349128326) (lf 59930565173323)) (node (node (lf 84022336846697872777953286) (lf 17046741118) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 26941189365801) (lf 6107603027) (lf 1657385143260479536)) (node (node (lf 2214830101) (lf 116560447045686) (lf 2214830101) (lf 2214830101)) (lf 106115288703129) (lf 50033349713947) (lf 3227907)) (node (lf 55528894308389) (lf 106115691372703) (lf 193520355475488) (lf 3309873))) (node (node (node (lf 401425) (lf 3391851) (lf 401425) (lf 401425)) (lf 129205167055019) (lf 120410416455883) (lf 130857655943338)) (node (node (lf 18143619768329) (lf 17046757502) (lf 18143619768329) (lf 18143619768329)) (lf 1532087) (lf 102762974708232082422267924) (lf 7852564533)) (node (node (lf 1302559) (lf 16644522042) (lf 1302559) (lf 1302559)) (lf 11585104751533025091610) (lf 6241869901) (lf 3195149)) (node (lf 1368103) (lf 12953575585) (lf 107598678076773038304280644) (lf 3391803)))) (node (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 55530505150531) (lf 131407277777063)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (lf 15906250925) (lf 14832738507) (lf 1135037413527748780)) (node (node (lf 7969822186296669536392) (lf 16644243480) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 122060287959238) (lf 16980484285)) (node (node (lf 1318945) (lf 119861129461846) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 6376087631) (lf 3490073))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (lf 92919941079177) (lf 6912794691) (lf 7047258153)) (node (node (lf 6641530511650192507012) (lf 14227767301) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702699) (lf 14027448519) (lf 140203773485263)) (node (node (lf 120407194820755) (lf 102266661453876) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 136903762043093) (lf 140203706269886)) (node (node (lf 6644129827) (lf 16913301604) (lf 6644129827) (lf 6644129827)) (lf 9298023808194401632412) (lf 140202699612319) (lf 3408169))) (node (node (node (lf 9961593105864873607174) (lf 3391845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438747504683) (lf 1477229060987322376) (lf 109411845445267746617638954)) (node (node (lf 118207768879251) (lf 1572871) (lf 118207768879251) (lf 118207768879251)) (lf 11215841098488869093392) (lf 5839151171) (lf 974965)) (node (node (lf 6241361941) (lf 126456051843126) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 104576584825607806998102042) (lf 3350935)) (node (lf 99517145063587) (lf 140200551866543) (lf 7181475939) (lf 3473717))) (node (node (node (lf 1712273) (lf 3285391) (lf 1712273) (lf 1712273)) (lf 1053944578930204834) (lf 129207314784459) (lf 7315742765)) (node (node (lf 84628054252200188107194376) (lf 2031633) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1532051) (lf 119311307415701) (lf 8523800663)) (node (node (lf 2080595991) (lf 14362869846) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 6241820701) (lf 3326221)) (node (lf 56628003282983) (lf 12953526433) (lf 107598678076773038304034852) (lf 3195197))))) (node (node (node (node (node (lf 548883) (lf 3195205) (lf 548883) (lf 548883)) (lf 88859811084653856798556166) (lf 5033730115) (lf 129757943210180)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (lf 3288703013) (lf 981897982156300482) (lf 130307900350669)) (node (node (lf 119307817394327) (lf 92369177608216) (lf 119307817394327) (lf 119307817394327)) (lf 33538661720085) (lf 120960574849172) (lf 16712016089)) (node (node (lf 10805829787) (lf 2031808) (lf 10805829787) (lf 10805829787)) (lf 12819325099) (lf 139103053766861) (lf 3293455))) (node (node (node (lf 1122437) (lf 3391829) (lf 1122437) (lf 1122437)) (lf 31339370061863) (lf 97926681115943859833552900) (lf 127558852591782)) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1433647) (lf 15906480325) (lf 7449960495)) (node (node (lf 50031738724379) (lf 12886278184) (lf 50031738724379) (lf 50031738724379)) (lf 11437512784544570728470) (lf 1777753) (lf 69826975096895)) (node (node (lf 106113677910169) (lf 16913186902) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021045) (lf 6376054815) (lf 3440925))) (node (node (node (lf 756683911430455428) (lf 3342685) (lf 756683911430455428) (lf 756683911430455428)) (lf 128104447402121) (lf 56630687948871) (lf 136904835915945)) (node (node (lf 17044108140563) (lf 15436128358) (lf 17044108140563) (lf 17044108140563)) (lf 12819226795) (lf 14966972615) (lf 1144045712696983726)) (node (node (lf 981886983818403986) (lf 126455917625396) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719529) (lf 119311374647448) (lf 17047716088)) (node (node (lf 1368227) (lf 139653412798566) (lf 1368227) (lf 1368227)) (lf 69823216705567) (lf 1144036915530088606) (lf 3309867))) (node (node (node (lf 1695879) (lf 3359079) (lf 1695879) (lf 1695879)) (lf 10994520702001000833058) (lf 1663051) (lf 131407546245291)) (node (node (lf 118209782210711) (lf 15436144742) (lf 118209782210711) (lf 118209782210711)) (lf 797232803100295312) (lf 51132995625029) (lf 974947)) (node (node (lf 14832345243) (lf 12886425658) (lf 14832345243) (lf 14832345243)) (lf 7084382990303170461848) (lf 122060556427466) (lf 3547567)) (node (lf 125905692598437) (lf 9371810785588751548590) (lf 6913024035) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 13356277955) (lf 1062977070777794724)) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (lf 7315234853) (lf 5167996997) (lf 139104127590605)) (node (node (lf 119307817394325) (lf 12886147096) (lf 119307817394325) (lf 119307817394325)) (lf 11363716797751741415444) (lf 103367511432038939215151126) (lf 8523833451)) (node (node (lf 10671579287) (lf 119860995244116) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 1135028616763703500) (lf 3195157))) (node (node (node (lf 73735) (lf 3359063) (lf 73735) (lf 73735)) (lf 57728185999397) (lf 125908377247941) (lf 7047274597)) (node (node (lf 99516339626131) (lf 3539327) (lf 99516339626131) (lf 99516339626131)) (lf 7449485359) (lf 5302214727) (lf 8523735087)) (node (node (lf 10404224882845128286226) (lf 125355600674856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819292327) (lf 729175) (lf 14093884496544902398014)) (node (node (lf 864779649745617040) (lf 128657491050586) (lf 864779649745617040) (lf 864779649745617040)) (lf 106115557138589) (lf 69825364451359) (lf 3277089))) (node (node (node (lf 1286289) (lf 3440993) (lf 1286289) (lf 1286289)) (lf 6789194545579406164104) (lf 127008023044291) (lf 136355080093864)) (node (node (lf 47830836371475) (lf 2064389) (lf 47830836371475) (lf 47830836371475)) (lf 16040583343) (lf 14027440272) (lf 7449976937)) (node (node (lf 1946378261) (lf 139650057355316) (lf 1946378261) (lf 1946378261)) (lf 136901614297257) (lf 51133398278219) (lf 3187075)) (node (node (lf 55528894275619) (lf 2064632) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 6376103969) (lf 3178801))) (node (node (node (lf 927837191354318982) (lf 3506535) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204227498147) (lf 12175256455500821782594) (lf 130857723322538)) (node (node (lf 7896026205551422750854) (lf 2064391) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1532085) (lf 102762974726248130400632900) (lf 811091)) (node (node (lf 14832345237) (lf 125356808634426) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 122060489179290) (lf 3227913)) (node (lf 8412490009117514285188) (lf 9371806279240076607646) (lf 1876069) (lf 3211577)))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 1613893) (lf 108203214755541699262988326)) (node (node (lf 1269907) (lf 3228021) (lf 1269907) (lf 1269907)) (lf 12684992683) (lf 7315497029) (lf 1067481769849749676)) (node (node (lf 6789122479188201341064) (lf 125354526933016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685058213) (lf 122610110881943) (lf 8255266875)) (node (node (lf 14966579351) (lf 16644735060) (lf 14966579351) (lf 14966579351)) (lf 1423171021246398492) (lf 1135028616360984732) (lf 3277079))) (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (lf 89464347826477860678565896) (lf 8412670172895966150788) (lf 7047274537)) (node (node (lf 117108525703317) (lf 12483338298) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 7449731143) (lf 140203773485287)) (node (node (lf 102814874558611) (lf 16912810024) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 5973385241) (lf 17114718399)) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 140202699612375) (lf 3227943))) (node (node (node (lf 1679517) (lf 3195235) (lf 1679517) (lf 1679517)) (lf 8560118009301034123400) (lf 1035945575865442438) (lf 59930564976683)) (node (node (lf 84023517438318590189256710) (lf 11275395112) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3288719405) (lf 5704933443) (lf 202317522370608)) (node (node (lf 4093911069) (lf 117659958689846) (lf 4093911069) (lf 4093911069)) (lf 136902151184565) (lf 104576584825608357357961290) (lf 3260675)) (node (lf 55528894341157) (lf 140200686117039) (lf 193520355442720) (lf 3375413))) (node (node (node (lf 1187977) (lf 3441003) (lf 1187977) (lf 1187977)) (lf 129205167022243) (lf 129206509478091) (lf 1941613)) (node (node (lf 48930482233365) (lf 1572881) (lf 48930482233365) (lf 48930482233365)) (lf 1499299) (lf 102762974726248130400518164) (lf 7852433461)) (node (node (lf 2214846491) (lf 16912957498) (lf 2214846491) (lf 2214846491)) (lf 11585104750433446215706) (lf 6241869853) (lf 3244301)) (node (lf 30239321546787) (lf 12953559225) (lf 107598678076773038304280612) (lf 3440955)))) (node (node (node (node (lf 73733) (lf 3293515) (lf 73733) (lf 73733)) (lf 8486322024707295297670) (lf 5704884293) (lf 128108608413863)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (lf 12684992677) (lf 15906480331) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 16912678936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 122060287959190) (lf 16980353213)) (node (node (lf 2214846489) (lf 125358687682646) (lf 2214846489) (lf 2214846489)) (lf 106115557187741) (lf 8523604059) (lf 3162395))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (lf 128104447402149) (lf 5839118407) (lf 7047258153)) (node (node (lf 7822122132367603810436) (lf 14228168788) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702695) (lf 14966989007) (lf 140203773485231)) (node (node (lf 120409073901723) (lf 12886376500) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 119311441764505) (lf 17114833145)) (node (node (lf 11208532131) (lf 139653278580836) (lf 11208532131) (lf 11208532131)) (lf 9298023808193998979228) (lf 140202699579599) (lf 3457321))) (node (node (node (lf 1302673) (lf 3424613) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 1477237857080344584) (lf 109412288176133265261412394)) (node (node (lf 100615985504407) (lf 1572999) (lf 100615985504407) (lf 100615985504407)) (lf 97318524526761) (lf 5839151123) (lf 1007733)) (node (node (lf 85837127663781805736280084) (lf 128655075131446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288604825) (lf 122610379350219) (lf 3416479)) (node (lf 125905424130211) (lf 140200551866527) (lf 6778806339) (lf 3506485))) (node (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (lf 1053944579064422562) (lf 120410416439491) (lf 7315693645)) (node (node (lf 88520954929301) (lf 2031761) (lf 88520954929301) (lf 88520954929301)) (lf 837769598329962642) (lf 121510330671253) (lf 8523800631)) (node (node (lf 4228112411) (lf 14631305306) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 12839352759550854397980) (lf 3162383)) (node (lf 56628540153895) (lf 12953460897) (lf 130307766132933) (lf 3277117))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227973) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 6644342851) (lf 129757943210148)) (node (node (lf 5570224147) (lf 3506545) (lf 5570224147) (lf 5570224147)) (lf 4094042157) (lf 1053955576194228418) (lf 130307900350637)) (node (node (lf 119307280507017) (lf 98966247473176) (lf 119307280507017) (lf 119307280507017)) (lf 11363464596172608667668) (lf 1761367) (lf 16712016057)) (node (node (lf 10805829783) (lf 2064576) (lf 10805829783) (lf 10805829783)) (lf 12819325083) (lf 139103053766813) (lf 3326223))) (node (node (node (lf 1220741) (lf 3424597) (lf 1220741) (lf 1220741)) (lf 31339370061861) (lf 117111747289283) (lf 1071984270166769830)) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (lf 3288719403) (lf 15906611405) (lf 8523735143)) (node (node (lf 32437673615379) (lf 116559507521576) (lf 32437673615379) (lf 32437673615379)) (lf 11437512781245968597014) (lf 5973401685) (lf 69826438225983)) (node (node (lf 106113677893785) (lf 139652339056726) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 8523604047) (lf 3178785))) (node (node (node (lf 368669) (lf 3318163) (lf 368669) (lf 368669)) (lf 97318121808009) (lf 98531217821735768159698950) (lf 136904835899561)) (node (node (lf 30238247673875) (lf 15704563818) (lf 30238247673875) (lf 30238247673875)) (lf 16040452267) (lf 16040714439) (lf 1076488969238724782)) (node (node (lf 981886983952621714) (lf 128654940913716) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719513) (lf 136354006220952) (lf 17047716032)) (node (node (lf 1400995) (lf 16644915306) (lf 1400995) (lf 1400995)) (lf 69823216672815) (lf 1144036915530023070) (lf 3457325))) (node (node (node (lf 1433759) (lf 3408231) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 58829979623499) (lf 130307900137643)) (node (node (lf 6715326495144419672198) (lf 15704580202) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 864788446912544912) (lf 46734814781461) (lf 974931)) (node (node (lf 10805813397) (lf 116560715481146) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594024) (lf 122060556427418) (lf 3383707)) (node (lf 125906229469349) (lf 9371810785588751548574) (lf 7181459523) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 13624713411) (lf 1892455)) (node (node (lf 1220755) (lf 3473779) (lf 1220755) (lf 1220755)) (lf 90673421238059478307651620) (lf 6241755211) (lf 139104127590573)) (node (node (lf 119307280490633) (lf 116558433779736) (lf 119307280490633) (lf 119307280490633)) (lf 11363716799950764670996) (lf 103367511405016791359471638) (lf 8523833435)) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 995415378645057692) (lf 3277077))) (node (node (node (lf 188423) (lf 3408215) (lf 188423) (lf 188423)) (lf 31339370061833) (lf 954875284410613892) (lf 7047274597)) (node (node (lf 117108525670547) (lf 11275378728) (lf 117108525670547) (lf 117108525670547)) (lf 3154468903) (lf 6375989323) (lf 69826438324327)) (node (node (lf 10404368998033204142098) (lf 126455112319016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819292311) (lf 5973401625) (lf 14093884496544365527102)) (node (node (lf 864779649611399312) (lf 16644784218) (lf 864779649611399312) (lf 864779649611399312)) (lf 139101174472885) (lf 69825364418639) (lf 3178789))) (node (node (node (lf 1417361) (lf 3473761) (lf 1417361) (lf 1417361)) (lf 8560118009301034123428) (lf 127008023109831) (lf 136355080077480)) (node (node (lf 47832446984211) (lf 2064517) (lf 47832446984211) (lf 47832446984211)) (lf 8781505959783715651750) (lf 14027423888) (lf 7315726385)) (node (node (lf 4093878299) (lf 102266795671606) (lf 4093878299) (lf 4093878299)) (lf 136901614297241) (lf 51133398278171) (lf 3195139)) (node (node (lf 29140078370853) (lf 17047683198) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 193520355475544) (lf 3211569))) (node (node (node (lf 139273) (lf 3539303) (lf 139273) (lf 139273)) (lf 129205167038635) (lf 12175328513094859710530) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 2064519) (lf 1253401) (lf 1253401)) (lf 1482915) (lf 102762089264516544363790356) (lf 13651140118578578866258)) (node (node (lf 14832607389) (lf 126456320278586) (lf 14832607389) (lf 14832607389)) (lf 34638576050203) (lf 1810525) (lf 3293449)) (node (lf 8412526037914533249156) (lf 12953575613) (lf 57731139264581) (lf 3309881)))) (node (node (node (node (lf 1597587) (lf 3490121) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 5704818755) (lf 108203214782563847118569510)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 15906218155) (lf 7315628109) (lf 1135037413930401964)) (node (node (lf 7969714099905612644488) (lf 126454038577176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685058197) (lf 119311441649815) (lf 8255135803)) (node (node (lf 14966841503) (lf 16913170516) (lf 14966841503) (lf 14966841503)) (lf 1423171020843745308) (lf 1826911) (lf 3408153))) (node (node (node (lf 1237127) (lf 3539287) (lf 1237127) (lf 1237127)) (lf 97318121824421) (lf 1026937276964839556) (lf 7047274537)) (node (node (lf 117110136316053) (lf 1572869) (lf 117110136316053) (lf 117110136316053)) (lf 7449600047) (lf 7449862223) (lf 131407411994831)) (node (node (lf 120407060603027) (lf 139649252048936) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 5973385241) (lf 17114587327)) (node (node (lf 2886000675) (lf 128658162139236) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 122610245099679) (lf 3309863))) (node (node (node (lf 1679533) (lf 3228003) (lf 1679533) (lf 1679533)) (lf 8560118009301034107016) (lf 5973270597) (lf 109412288176133265261609034)) (node (node (lf 84023517546408279781031942) (lf 12214919222) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3288719401) (lf 5704933395) (lf 202317522337840)) (node (node (lf 6241394717) (lf 119858981978166) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 104576584825608357357961242) (lf 3293443)) (node (lf 88253503491431971867082756) (lf 140200686117023) (lf 193520221224992) (lf 3391797))) (node (node (node (lf 1319057) (lf 3457387) (lf 1319057) (lf 1319057)) (lf 837765199746654370) (lf 120410282221763) (lf 7315742821)) (node (node (lf 84628054252200188107210772) (lf 1573009) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499283) (lf 121510599237829) (lf 1675403389523623988)) (node (node (lf 2214846487) (lf 139650460008506) (lf 2214846487) (lf 2214846487)) (lf 11585104751532957843482) (lf 51133398294605) (lf 3260685)) (node (lf 56627600613411) (lf 12953559217) (lf 107598382910851810972958756) (lf 3522875)))) (node (node (node (node (lf 172037) (lf 3342667) (lf 172037) (lf 172037)) (lf 1384489) (lf 6778626117) (lf 131407143297191)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 15906218149) (lf 14027432133) (lf 7449960551)) (node (node (lf 7969822190145161560200) (lf 139648178307096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 118761685827734) (lf 139104060407996)) (node (node (lf 2214830105) (lf 126458199326806) (lf 2214830105) (lf 2214830105)) (lf 139101174472891) (lf 6376087583) (lf 3195163))) (node (node (node (lf 2751668233) (lf 3490139) (lf 2751668233) (lf 2751668233)) (lf 97318121824393) (lf 6912860231) (lf 860201)) (node (node (lf 7822230218758660702340) (lf 14362386518) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819243183) (lf 13893198023) (lf 140203773452495)) (node (node (lf 120409073868947) (lf 116560312827956) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 136903762043033) (lf 17114833089)) (node (node (lf 11476967587) (lf 128658296356966) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 140202699579551) (lf 3506473))) (node (node (node (lf 1695889) (lf 3457381) (lf 1695889) (lf 1695889)) (lf 58827831877675) (lf 12101532535097922191368) (lf 109412288167125515646877738)) (node (node (lf 118208171548823) (lf 14228185172) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 6107586627) (lf 958563)) (node (node (lf 10805813403) (lf 16644489270) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 122610379350171) (lf 3449251)) (node (lf 125905692565667) (lf 140200551833775) (lf 6778806307) (lf 3522869))) (node (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 129206509461699) (lf 7315693613)) (node (node (lf 84122774184073) (lf 2064401) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 120960776315076) (lf 7986798679)) (node (node (lf 6375596059) (lf 15302393956) (lf 6375596059) (lf 6375596059)) (lf 12685107371) (lf 121510733455565) (lf 3211535)) (node (lf 56628540137507) (lf 7121298999747529801888) (lf 130307766132901) (lf 3309885))))) (node (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (lf 96218610196643) (lf 6644359235) (lf 127558718357668)) (node (node (lf 10109185061857406386195) (lf 3359091) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 7315267629) (lf 1053962173398221003) (lf 139104127639757)) (node (node (lf 119309428007063) (lf 100065759117336) (lf 119309428007063) (lf 119309428007063)) (lf 11363716799950966136868) (lf 47834326425623) (lf 16711884985)) (node (node (lf 12819112095) (lf 17047224446) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 139103053717709) (lf 3424531))) (node (node (node (lf 1351813) (lf 3473749) (lf 1351813) (lf 1351813)) (lf 26940786647049) (lf 125907840311491) (lf 130857387475110)) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (lf 3288719399) (lf 8707854109071898132676) (lf 7449927727)) (node (node (lf 50031738740763) (lf 117659019165736) (lf 50031738740763) (lf 50031738740763)) (lf 11437512784544503480342) (lf 5973401685) (lf 14093884496544902529118)) (node (node (lf 725166411895472272) (lf 125358956118106) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021021) (lf 8523603999) (lf 3211553))) (node (node (node (lf 630829) (lf 3375457) (lf 630829) (lf 630829)) (lf 128104984289445) (lf 118211393151171) (lf 136355080093924)) (node (node (lf 30238650343447) (lf 2031621) (lf 30238650343447) (lf 30238650343447)) (lf 12819226791) (lf 16040845519) (lf 1144045712696787118)) (node (node (lf 1286173) (lf 16644472884) (lf 1286173) (lf 1286173)) (lf 136902151184567) (lf 136354006204568) (lf 17047683264)) (node (node (lf 1351717) (lf 16913350762) (lf 1351717) (lf 1351717)) (lf 69823216672799) (lf 1144036915261587614) (lf 3522861))) (node (node (node (lf 1695903) (lf 3424615) (lf 1695903) (lf 1695903)) (lf 102816082665643) (lf 58829979639883) (lf 131407411765419)) (node (node (lf 7895918115861830975622) (lf 2031623) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 864788446912512144) (lf 48933972254741) (lf 1007715)) (node (node (lf 14832378013) (lf 117660227125306) (lf 14832378013) (lf 14832378013)) (lf 9150449853405433594008) (lf 999920078253801626) (lf 3178761)) (node (lf 125906229502117) (lf 9371810785588751483038) (lf 7181459491) (lf 3506487)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 13624729795) (lf 108203214782563847118798918)) (node (node (lf 10403111059) (lf 3506547) (lf 10403111059) (lf 10403111059)) (lf 11879686315) (lf 7315497035) (lf 1135037413930598604)) (node (node (lf 119309428007061) (lf 117657945423896) (lf 119309428007061) (lf 119309428007061)) (lf 12416622757) (lf 103367511432038939215052822) (lf 8523833403)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 1135028616763703452) (lf 3162391))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (lf 89464347826477860678582308) (lf 1026932878448541828) (lf 57731273498665)) (node (node (lf 117110136283283) (lf 12080021509) (lf 117110136283283) (lf 117110136283283)) (lf 7449468971) (lf 7449731147) (lf 69826438291535)) (node (node (lf 102815008792731) (lf 128654135607336) (lf 102815008792731) (lf 102815008792731)) (lf 12282290327) (lf 5973401625) (lf 14093884494345342271550)) (node (node (lf 1335331) (lf 16913219674) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 69825364418591) (lf 3162407))) (node (node (node (lf 1679505) (lf 3490145) (lf 1679505) (lf 1679505)) (lf 8560081976655523119240) (lf 963883583311200390) (lf 1925227)) (node (node (lf 47832447049751) (lf 17046683653) (lf 47832447049751) (lf 47832447049751)) (lf 1450033) (lf 5839167571) (lf 202317522370664)) (node (node (lf 6241361947) (lf 12886392886) (lf 6241361947) (lf 6241361947)) (lf 106115288703145) (lf 51133398212635) (lf 3219847)) (node (node (lf 55528357437477) (lf 17047715966) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372719) (lf 1585318752055656480) (lf 3244337))) (node (node (node (lf 270353) (lf 3359083) (lf 270353) (lf 270353)) (lf 129204361715875) (lf 113813212455107) (lf 129758144315562)) (node (node (lf 18143619768341) (lf 17046683655) (lf 18143619768341) (lf 18143619768341)) (lf 1482899) (lf 102762974726248130400632852) (lf 7852564565)) (node (node (lf 8117414157133615939732) (lf 128655343566906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11585104751533025091626) (lf 6241869909) (lf 3178765)) (node (lf 8412526040113556504708) (lf 12953575601) (lf 59930162520133) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 46734412128323) (lf 131407277777095)) (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 13758980293) (lf 9298226494919463764140)) (node (node (lf 7969822190145161576596) (lf 128653061865496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148056213) (lf 122609976533143) (lf 16980484317)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 6376087639) (lf 3424537))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (lf 101716168335525) (lf 1630279) (lf 860261)) (node (node (lf 117110136348821) (lf 1572997) (lf 117110136348821) (lf 117110136348821)) (lf 91277957943850287122169894) (lf 12322920488879339946054) (lf 131407411994799)) (node (node (lf 120409073885339) (lf 100067638165556) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 729113) (lf 140203773386943)) (node (node (lf 6644097059) (lf 16644866148) (lf 6644097059) (lf 6644097059)) (lf 7084401006900703232156) (lf 140202699612367) (lf 3375401))) (node (node (node (lf 918828892453732484) (lf 3375461) (lf 918828892453732484) (lf 918828892453732484)) (lf 1400875) (lf 1477237858288320580) (lf 109412288176133265261609002)) (node (node (lf 87421443301523) (lf 12483354682) (lf 87421443301523) (lf 87421443301523)) (lf 3288703017) (lf 6107619411) (lf 202317388120112)) (node (node (lf 4093878293) (lf 125356540198966) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 104576584825608357357895706) (lf 3326211)) (node (lf 95119098552483) (lf 105015911309471) (lf 6913040483) (lf 3424565))) (node (node (node (lf 1450129) (lf 3309933) (lf 1450129) (lf 1450129)) (lf 1053937981860438178) (lf 129206375243971) (lf 7315742797)) (node (node (lf 84628054252196339615170568) (lf 14362001425) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1532067) (lf 121510599237781) (lf 8523800679)) (node (node (lf 4228128799) (lf 14228652116) (lf 4228128799) (lf 4228128799)) (lf 12819341499) (lf 6241820749) (lf 3293453)) (node (lf 30239724216359) (lf 12953526449) (lf 107598678058756990325784612) (lf 3178813)))) (node (node (node (node (lf 303109) (lf 3490127) (lf 303109) (lf 303109)) (lf 26940786663461) (lf 6778691653) (lf 130857454854342)) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (lf 15906349229) (lf 15906513101) (lf 8523735147)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (lf 34638441930775) (lf 999917878962077846) (lf 2089087)) (node (node (lf 10625473221738958618640) (lf 128657222615126) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665325) (lf 6376054863) (lf 3244315))) (node (node (node (lf 79790579942186610048679940) (lf 3539291) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289447) (lf 6912925767) (lf 136904835916005)) (node (node (lf 7822230220957683957892) (lf 15301640197) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040468655) (lf 14966972619) (lf 140203773452463)) (node (node (lf 837756402579759250) (lf 117659824472116) (lf 837756402579759250) (lf 837756402579759250)) (lf 1405154423445192728) (lf 136903762026649) (lf 17114800321)) (node (node (lf 1351843) (lf 16644882534) (lf 1351843) (lf 1351843)) (lf 69823216705591) (lf 1144036915530088654) (lf 3522857))) (node (node (node (lf 1302663) (lf 3506533) (lf 1302663) (lf 1302663)) (lf 58827831894059) (lf 1477237858288320520) (lf 109412288176132714901618730)) (node (node (lf 118209782161559) (lf 14362402902) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783081) (lf 6107586579) (lf 958547)) (node (node (lf 10537361557) (lf 16912924726) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 121510733373595) (lf 3482023)) (node (lf 125906229436579) (lf 140200551833759) (lf 7181492323) (lf 3359031))) (node (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (lf 3288703019) (lf 129207314800843) (lf 13429720636300764741676)) (node (node (lf 101715094462613) (lf 2064529) (lf 101715094462613) (lf 101715094462613)) (lf 33538930286613) (lf 120960776315028) (lf 7986798647)) (node (node (lf 4228112407) (lf 15436611686) (lf 4228112407) (lf 4228112407)) (lf 12685107355) (lf 139103053766869) (lf 3244303)) (node (lf 56628540203047) (lf 1597507) (lf 128108474179749) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2db6474806a96d706442904b69802a005c17d4b678bae17644de477b91321dea5b2c40d09092bee3768afb0a112d8e01280290a052d8602c80d10f0221e43c9485d89d621742fb4b478dfa2d1a5afcb450a112d76315841f1493115c52484ea96b718ac2f84825912e209244fc89f1142211c5a0485b912e216a5acc437152d1e5e44b879696af2d5c4534811912e20423f4c8010fd12d5e434860e96ab1c2c3944b53812604fa5a8c68116012d3e17a813e969b005422580e50a412d2e1ad83fc969307441854b478a12183c5a2c86910612d0e31586f7150e2c143954b418a56173259fcb050e4d2c4658888fe967b1a6c3344b3b8c7e188259cc69f164a2bba59bc88311012cd621f8456949707943208606905320a45258308965f19d45974b338d4a10fc598ca970e4d2cbe2ec85f2965b1904301477f8efe0162595ca7f0b9d2ca642585d4909f21444274b19802a04f45724b01890227e41c4856a8b830df4337405d9056211a025c8ff00962c0402e805b0afe17024f9c00513e61e92025c04b163223fa593c727164b1b3c591c89f1643228443d4b1f8d9219a258ec709068e1d1258dc34d02352c66580805d00b615fc2e24b158d3a2b9e2ef860e94a70304529404f812a2c52025c04b009e16cc5738590962f037c5554b1588261402580cb1116012bbe3858aee962719cc2f84b1191f61d0447a4b0f813a0c2a586c1fb0c212c2e29885cc8eb707ec37686110eb62222584c321160f22943f1c8970fc52c164528867912e219a51fc6ef03a20c1c51f8a2c9607037c08d4b01809e012c2c94aff82a2173a57ec83310a21f9a57dc82d113a222257cc6fd099e10fc20f8509140a13aa57bc7010192142a578caf106112bd620f84ea95e7133c2754af190561f4a577c69f0e4d2bb62bf856295d72a2c2f94ae9871a1c72573c73b11f52b96242856a95c71ab43074ae18b421c9a56fc03d01ed2b7634f86ce95b710fc3094ad98d5a184256bc41d0be12b562b684130a052b4e339871c95a315e4567c4d309aa27d2566c5d90cea17c2565c69b0c3d1d3644d874c93fb27f402c4ac9951e115a4f8c43f0d9e21ec45086fd13e12b1e32f8657091e11aa562c09b06111dbe3b7804895870274277474b883e17c23a4c74b0e912b0621f8508957f097413085550aa6048c094846908ca27d240bc899102d2af6206849708652aee04880e494ab083c129449f8762295224ec49f093a180a55cc637136d2ade250842c956b12842194ab38c7a18dc4954ab1933618ac4ce4aaf867a00f407c4aad8c5a18ec4964a9d8b3626b2500c58514011f5654e87d4955714ec28e4aa985c20952409c88310252a9e0f88626954b10dc3134aa3877e2a0a550c53d0e112a7e301871709f92a7644e87b89537007c00e830a953316845418a9794661422417c897105d20ae450882a952b0d643844a938332046a51aca35118d1fe644d87f8952310fc307478585be0ff23acc0590eb21e12547c86311422032411c823113a2122522c6f70042006c3188a4494f329e4408475d8fae0dc43ae87f2951b102c22847bf8dee1abc39347638ec61efa545ca3d10ad2a2631e82328fdf008400f87ee950f1a942fcc5d70c1d17d62fa86dd0bf12a1610786209507168437c872a95031c9c53fca3d108d29f600f801d003603e418288590f2929ee163806a94f31d7442547f78fee0e4a42cc89d0fa91e6e44e88588f3321443cc44f391321e6a25ac72b096a1ca2276c4ed0dbe13ca3bec059025a1df43cec89b0f3928de51b846094ef12042b44a758d521c9a539c3190c1129c6010801d099e13c23ddc7d904621d7e3af87ba94df16c4536c47f0ad529ae346805694d318fc30f4a67947a1f4a532c5390e11298e31f870894c30c843ef87d28eb71d6c4324a5f8b2a146a52ec5b50a41296e34d862094b312042b54a5786161f763b187dc94ab0ebc02b47618ec220a2529c4370a392946278885d90ba220c4134a4f861629364148a4b90a21f6a524c80f148f22744114a458d4a11843948a43947a2032520c3570e1128fe50687d8947b228444f4a3b8b66148251cc43d0c1d1fbe2eb85f68f6722543d947658eca1fba51bc8150f7928d645a8741119520563b08814946720bc44b88a494630cdc0fd830b0c261f4c517c8a110c528b6377841f0bed28ae2eb85f2945314e428d4a278c0e1814251842c943b131450e4a258d7e13140354a2384e619c2510c5d90cea195a50fc2090c86188a437c8a110dd2876165806a94370dfc2b24a1984ce0e2a50bc4370826104250ac0cf019a28523f2c7e510d3220c4344a1583fa07fc4f2c9e50009284e18381c70c1128461ed85bd0e71283e09e8564941b1d7c42e4a0b81920c8a504c1fb06412816502882a940f148c28c89d2940b1d944104a038c12180c32281e89403160c02b49ff874e27ba4fec77d0ee301243a7c74f0ee127ee34e86108e931d2400249f9890219ba4fbc09f13eb0014024874911321dba4f9c8990e911f7e45087de93e3218c30749ef8d121a1c02b49ed8b6e158a4f5c6fb077e1ca24f4c6fd0c1d279e23d841093cb01643a6889b0ef9278e3be805893c3103433449df81be14724eec20f0c45276e38b850293b302d428049d783ca181a4eac9b70c5626fa4e9c9930a4a26824e8c0250116057c09f805b00ad) (ReplayFast.packedGroup 6 0x2f562dd85bd00212ef6064850e974f06240d34b918422189a5c1c95d12e223744e64b7f80d212fc57cc671111209d256cc4c3097e1042543c039006a147225dc4bb00f123c62ef86f715b123a6474896291db0efc4a748e991ba253a472c8dd15de256a471c69d0ca923860c7813e91bf17642f8404b8016012c45d48dd8df60efc39548db807a117a46bc5bf098e171403281930d92185c28e48d5898e1b242e1c0650b8d16fe2e180670b7d234e031805f0b8d2346374850b118b2bf419248c38a6e2462460c19301d501ce18d82ed03d5008e0398022917b02cc27f48bb885212042818669111215a434189d09167244406489549163005c0e284830ce1220e33484bf110522b6447859109f9223e280816b09f9012e025857d111d0b8e1718299051e19aa450c40d084a224244ec64d0c41226e4d0852d1231226617d8035006e0cca44bc56911222256029813e912700e401b86268a0f141c19248918cd2222434c4883910619ac3048887837a221a447c55b0b02222402b488d890211e42ad842f09f9222e2408410911319a414a8670910f0a440f4488393c210ac241866890f3149c57c48558c562a1a00cc8bd0031214e45d888690a322dc4414845916221e2420c8cd10a920f646488529073234442847ff918a2112266c8c310810ae6460883c80ef22b441c406b91661ffa013c027099900ce15c80768047008c01940418046010201fc06d005600fa008c01100d5003e007806a801b0034035401991be0062443c8dd0031220e46d801890f3235400c485591da0062429c8e9003121464788018908b239400c484191c6006241ec8e1003120e646980188fff235c00c406180c2006202fc05f003100e601c8018806f00dc00c406380c6006201ac035003101263ff8048800b1ffc0024059908a01623aac8450ea9206e422881a8edb21143b6477590f21dd23abc8790ead1d4e43c87528deb225437a4781912a1e023a8c8950ea11e4644a87908ed722543b545e9913617a241bc89b1081206644d88188f83226c3e0478b91361e2a3d7c8990f5d1e3e44c878e8f47225c3d14087912e021a419c89d1111207e44e88388fe322743f8478791421e1a400c8a1106d0a36400828c8feb20043fa44b790a212da3e4c85110791f1e4288832856f220c15b477991061de237ac8930de91bb644886ec8f8b223c37647a391161bb23c3c8870dd91e0e44686ec8bd3214c2f4478190aa17a225bc81f096d0ade3e482b6851b1f1c14647798f8a0a320adc7a302b5021e3c3808680b31e0c02c47758f020162024c77900911dce3b980488eaf1dd402440058eae00123aac75500091d4e3a980048ea31d440024abf8e262afa5aec6ef16b928c637f8a308d231bf43484a3f8c7628fa42ec6ef10b928560168a14969b00445a64af98dde2be255dc6fb17792ade37d8b82956b1c045bf4a878dee2a1a551c70f15452a363158b90944b00e451240d3805a034a0cfc06f033d028e00e80a293d71c3c4f542d980e20b620eac01f03a9035601680d481a300b40684203805e080a100c02f040108160178204888b00c422244238042108a01fc01b007d028600e80a0899b0a445d3407780ee2f52265c039151900a60148ab688a700a455a4451806a2aea03cc0790995113e01c844e886300e422942e780721142021c029086100ce0198042817301e42664025804a02e205ec025017902ee01280ba817f009405f42e380ee0b8a0d5c07705cd01d603a81aa835b01d40d64041806601020d3c075034d287601c8a1c81cb00d407240e7806a039a074c03501d1085e01b821681d700d4075442d805210b2172c07705c906a603a81a8843700dc10d4219806e0862219c029086510be014842e886b00a421a41ef804e07ba0f5c02703d507b601381ec83d3009c0f44ba9804a2ea25b2c49716c92af60148abc97af19143844bd5851e0b925e9c16d0b2601541dd4bd188fe158a5e7c47f0cdd2f36226862697972c8c3944bc988fe1ad43344875910621d25e3c1e304a91f5e44b87d6952f135c54b4871913a21c25e2c2350c412f0e3418669092e180a5e0c09701e91dee3bd805895cf10fc573440188be11842008422977f0ad41598320977b0f1c5ddc5a70e552ee60ac83088eef01244228776976f16a45dac4d70a112206440888310992ece38080c906720c9457e850e9763175c4c6474d8e9a00125d7c5950a411d3e16c80490e9e1f32402c89510092eb615482a70641200e44d8802975719d44c84ba98116057c05f4ba7837a07ba5d2c69b174710dc30f4ba196461b425cfc56d0b9d2e765198af697371bfc0fe85e30c212e663568726971f16cc39c46918d22183a590cb8f1325218e3678b2110c52e5e23e8410972b135c4c546918dd61432347c68f00aa1a425c9c2d900b21dec3e54809913220225c8c5d70dee1a943084b8f8e822652575caeb15dd2e361df8370971727ac4a74b8997121bec38089a49713254c37c8960970f270c37c899c970b014c028869287cb06440ca8a2887c70f9403283e297070f1c2d7872a97032c944f54b7f819214bc2864b7d96ae1ca25bdc5890b0e015a5bcc05300aa0eda5bbc52515e5289e51380290c0d222644486ec96eb076c3024a7b806e29ea5b9c0250052140257ac53109a22bd25b8c6f30de226325b7c53909fd)) (q (ReplayFast.packedGroup 6 0xc2f440f980de01b42ea80f90f2e212a06ac09d067a169446388e70faa035407ac8250fae2b0c65d830a81ab16942d383c111ce1dfc3c8809d0a660cf42d0831d0f2a0e440ce8c6d02b61f6c06a879901e91e562ca85a70782231c47385a11342212c04e8533067a32d43ca8ade991709f41c781cd140210242b28ca9023e322a56fc09d0a660cf40768cd901822b7a66cc5470a3532d65238859197231e418581c919692ca64988b29132614c447c870f0e4e1a6c39583c107860ef418e836b1396232447d88e71232260c1a28aef0d521a944e2877b137e1e9466c8825105e32e45fb821318e22682109c0df06660bcc17a82151132084c2258a5c99b31fcc42585cf033e051c1c8814913de0dcc66bc2570cd52ca64c985950e1e08ac5948729045323e41144b298b2a08ac1b58cdb199201bc594422b8a4633644e942298b42165466e87d7102224644d080df0a4210dc66b8391013e31b4186822b0452117a66bccdd0b42268448c859501be148421b88e7118e209465c88110b4a169c2a4870f19ae21243f886ab0c7a278c22b879d083604b43b8838f06e1337634d85a10b2a1c3c3f98cdd07220dbc1b889cb1232268412b811f01be15942b585210e2e160c20784bd0cd6121266ec84b19af16942d388e70d56335a66dc36b0a62332466e8cda9993219c4c18cc9123133762d089191342008c66e8cdf868a260a66ec0df028e212c17a80bf022606642ea4cdb8b4226842ca8cdb11ce212c1e085a50b4e335e3bd8cd699b7148c66cc51b01be246266bc7a5186d33563558c048fab0f0c1e089e2843305d40cf417981be0ccc17982f504322262041c179010604b20a7c14f06e108ce0e68c79050e1f541194b6d8b6a16c41e78b6c99a7003c41e4a7d92ba29f448c4bc18a762f02042c50f0a1202140684cd180fa136c2854ccf839a0c32666c7a71997067c2e94bc181be2aac19982f305ea13f4205803694fb16542d08c3d13411e4e29c853f121d0a061e083bf078616942d085cb0eea278c53e87a10f261dc41408373025a03545e04cc9868a32da663c7db0f3203da662c1c913e9330e21484fc840b08141174cc18f4204b265fc09f061932f629e8c3a997707246544cb989aa02642774cb791920ef42ca85a10e4a268406f83330a420bcc17a889903e210dc22589bf0c6a185265accb30b4a1732659c77b13c61dbc20b874c99630a041b94caf8bba176c3a64cad8b4231c2655cc53158632a626984d50e9905f60be819d0b9604b426a840881ab020c06a4ca78fb2204c299803d083e1182652ca690896289a651c70f0c7e27043528ca183f6327e5848728993b070413a4bf787862fda64dc7d310b228f4541872b1346165429e851b14be037c4af4a5f8fc2228c191872b0182297a64cc42d0c11325e26789a4992b1e1c42b85f2992704b41b84c9185e60bd441c4213991e084c29085b118d52fd63b8874d071e2fd2647c213089a31aa646c77f0f22034404c841f09e1322e12d83728bdb13c43c385dd0bae17b410282d7045d322620f863b09d61bac51642ab85560acc11744218ef6278c3b78c53084213b220bc4d3082e13aa157c8e711f20abc3e987df0eca0c8c5df8bf581060dc2157cc6d0612026447388f9177e0abc3f04bbf86462efc5fa80d2855f1fc41b882af06dd321e2098608990b107c2fa4c83916e27bc63e4c818d4a25fa63fc6a5188931f634f898098f7107c2764c79871e07341834c7789a617943d14c7593de31ce135866a98e3133c2854c6f8192240a636c391013e0c22635c011001a00da634caa70461319e3ce87c104ca0dcc03f812c98cb1a143044c63807a1182630c44b0a89317e33d86ce98bb1a045b2484383a217d23bec049108615ea157c2af0ef9316e25f8b6498b31a7c4f54beb83a22faa62bc40b0a4131562b784d10a662b0c52388490b99314e2bc85770ee1293e18584e58dd613942fb48ab8d4a27aa328c1c9039a2b3a10cc51d0a36112c22385c500ca0862204c33d05a302745278ac2851b1024451881f11562afc2f3846508ce19443a687490ede278c1c781cd05a20a32628c4090bba313e3a687a7189b067c2e84c4b89a613543a44c498aee1732623c63b145931164be863f12fd310e29b85cc958714cc5614c418b2a03045144c3f89be1d4259cc6751671115622a85cc809f1e6c42c85f7009e0c2a61ec53b1877037c28d4c398bca13744194c37833e175261ac53b09f930ce2b885cc9863181c301829d03d130be0c485c4985b17342b88400985707ec4784c2989be137409389e4984f14945fecbfd1151309641184ea98471a7c4e24c218d4a2a045854c1f89e20c2c20981c70c0d30762848c1b80ba2d0260cc4cf1665305e5198726982b23741df833703f62c22609c43f168d30461df8322981f177c3568c0d9066302e4518726981313142274c0788521042602c2d50da9300e1e183c113f9300609489f497ff01bc2e94bfd909e17325fdc4e906192fe6387871513612fde1e08b6097eb1e443bf4bf385e608625f8c8dd17df20cc4514bed833e1d5c3d54beb948e2164419830b060e176c2ee809f01320e3c3a4876f17d315dc21084ea97cf262c2cb898897cb15bc2e64be3903211b25f0c8e917bf1c3c386896897bb1c3c4744bd997b22f6e2cd85a113312f664d285971361) (q (ReplayFast.packedGroup 6 0x219c1b5878b134217244df86330d4a336421f86d50446185266cc63311f2231c2a484e10a5622943eb8c791152213c4538b3715fe2e0a2e4c78b134223e446389310a9213843a387f50b922d0436a86cf05ae12543be8cd78a5632c65a081550ba52e0e36785cd15bf12543be45c9868a1e2c47d857f16c61a6c34f8adf138a0f442e485c705e62dfa57fc8a9109e22943eb83910eba2bfc1844adf91f615fc5b1869b0d3e03c44e24a89809623e446389310a921384454884f114a20443eb80ed067a108463c88c30b9a18f463184910ef920fe34089c48feb18f4498478b8afe14ec27f80a909fa2d8c06f851d08160bcc01c47658cee1b3a2e4c57f0ac60b8c23c866115bd0356091855480970354270870f06d61d943958727077a1a6c49889cb118e232447d88e711f22e0c4c18aef0d4a27144df804b12320d1407889ad02f22684194c4d70fea14ac001c70f0e560f0c1e087270d521dd43d5819f09ae1f5440c878b15de237419485c9008e0e3c0e6830d0146000c0948cd108da20b440f85588feb051c2b98391024627bc2aa866b107e095c3fa83728653135c1e183c10eea1eac3ea870f19961dc442588490ae220bc40f85550a1604a45fb40f18afe084c17182f505e632c4449404b86d61c3c5c187270e56260c35289bf15de271446489310d360ef402582e3135a03c417a82f30652224a078c33d01da268444d84d719b2335c0e682d718f21f643e985c90ebe20ac28580f1151133660ce85c90841335e4d084d701da226c387872b11ce23e439386a90faa231c3b885710b9a212c4248811103e154c245889d8c7a318a171c57f0ac60bd417984811125012e02585bf05ea0bcc171889280970bd417988930902012c338888904ea085444e4aa583e22a9222ec03d08b932ee3bc856899632dfc24085c71107063c2b4432988961484197862685c72dfc22585c50c3e189c032818906520b8c1fe864d0e32220a0bcc53b02f1322e0cf8bbf8eea1eaa5dccc63165312442e64a7d842a189a3ccc41318c51de60af808b00491d9606a870f0b2a166c49889cb135a232447d857f0ac6159404d872913061a7c4e284790902127c38e825b13de10bc365c15f0a0517a62cd89ad0b4226842ca8a7d12320cdc29d805b10b2297a04dc5950b3626b42bf8565023e16844d088f911ce169438783bf0e4a1f5453e895d130603b419e863d0bd2026c291851b0d9613fa2f4c38f05ae31e43ec87d3166e1d9465886d0813718f42bf88f911f6232446387790fb21f6c59b87990bd2026c0ce8aae8bd31dc436784890bd12b7e24f871c8ef30cf4076857f0aca23e447d88c9118e10843b88489093e00f431e871d0ce61b3c43f88110ef12b160e889b88f0f00c4015845e8ef3117c23084370826148428186cb81c2057c012405b8afe2d8c27e84ff0aca158c04a815f011604fc20684970612019c02d838d090a27bc38e45ed987a25e22f4c49f15a5081664680010bd1035606a8a9d13260814140c56f13590816387872b0e4e26b447388f901eb2bbc35487d5103214c42688be51096212441287a3103e13ac2a98405091611b206ac0d5050224c407a82051325096e340871c840b0cf4387872b07820f0c39388dd0a9214cc2bc809d1396231c47388f915de1aa435289c513c61dfc3ce8c530f660e3c0e682d718f21f643e987db0ebe1d943b0825b06e61de409686cb0002081212dc8e7118e1a6c12b825b0cd632a434085ed136d03d607a89928ebb0e445dc40f58e1e1c9c34d872b07820f0c46e85490af2272c46388e711f2257448c853115de1aa435289c513c61dd44df879d18a61eac07a838f039a067c4d084cf0b920c3404c812d17ee142c41687f110660dcc65782570f0d17263ed884f0ba50a061408930855f314c4f14281855e264c47c833d0b4a169c2ca856d0a921c3c46388e70aca047c14087290d56278c629838f0eba31e2140c8e7118e15dc2bc833d0b92169438787250faa314c1c78c790fb21f4c3ed82d7166e1d943cc82810da50abe4c9854902fa23e42d085a50b4e1c3c46388e712ba0efc19b89eb055e0e3c62986ab13c505f62d085950ada0dac46488fb1232268406f85630aca14845d4840f097a008c173898301f3037c1a2811307e2084a07ac8fb11920dac1de8cdf04250356387836b01aa2e0c4988ac513260cf42d285a70a66027407c89cb118e239c4ae83bf13d61aac0be80f513c52b164c988f90b4216942d385490e1e239c4ae83bf066e27ac15783910d5610263bd87a5033e14c42ea884b104a1f8c65c8bbe81ab152459480d51262264c19e870f0e560f0c3938533013a03e446388e70d521f543ce8ac5071e073463c84090fa61354654876504b60dcc022812c958b239c463833d0a66027407c85cd109620943eb8cab03920c2a06ac0d512611e56340860881ab03544c9442187222b1206ac33d0b4a169c3878533013a03e406a87291396231c47386ab02fa20943eb8cb918f231b418581c9196505f63878595067a14cc04e80f9118e232447d88e70fe6169c2d289e319161a6c352869f138a05f40a3839113de335c1b7417d938a239c19e8533013a03e44f1879d10961fcc46385490baa056c185817d0fb60dd43b0825708421e1e3358681136d056e3e0879d03a207241328ca919560dd4410812d0f0e) (ReplayFast.packedGroup 6 0x1b542e882cf044a06641fe838d061a0254011811c84531524270856d117613fc04a8228912f1c9444b4aff9682268a078c33d066a0ef41b587410afe23b4485863d0a7e13fc04a80f1051a0c341c68a898e3a1d7633986ce851b089436a4229871e333a078c8f5116e1a6c34f80f081e7012c0be88a9109e229c59b88a30fe2229440887d7077e08a44c2895f013618f407985950b42268c1468c3d123503ce4c288fd07820f0c1de854909c21c3c07988970eba2a241c88309153b05442e84a8998f22a6c62686cf0daa17443d382cf03321dc41fe8677071a0c2418381c918cd1d7663c8a9b0eba22ee56f86ce912f246c1df895f11fe233447e88eb07820f0c1de836b0d521a943bd89c10f4a084c4d1852b110732c466540f3930a23f463c8a9b077a138421088830daa1b3c1678adf0b9a17440cc80f307fa0e34184488391fa23ac35487d50ee214dc31e8bb884531d042bf88ed0452242c29f834d09fe13f438480950b930c24185838d03a21c742fd897c845315fc31e836b01da088436786730e3a0e34184809509fe140c2918798844322dc2bf869b0d3e08820bec3bf077a1c3c1b585c902fa16542d0872504521d044af891b0bdb32f44d142298e1e242c2f68b8a82fb1c9c114869b0a7e2dcc44188ff130a257c1af817d0afa16045778057138e222417a82f309022262441c53f16e61c9c34d874111d223d41a68aef01e31a944c080f112fd17261df870f06d603b411485950b420a344c289790afe08aa146c0ed0e82257c4d1853914521464070822b0b020094280840b05e62102115cb6f0ef21592114c7270d3608a42be8b110b0215fc466895f00ae2bbc4e3888905ea0bcc240884084531c9c34d8b6302fa26144748aef04431a944c0897f05c60bd4179885116fe12042b4818f0ef22dbc2e3417d8d361d044af8aef138e0bd417988411176120444b80f99106158a04dc3470e82257a025c04b114a219c1b5809b1262272c4c980f9066a0cdc19e895d1306246411085950b422a7465b817d134208ac11485c91511088648c89831326239c46388a510ce0a344df86a515fe274c54489ad09a215bc1104aff9232260c454884f15fe2f944d64aff937e1a944528867105e2a244d084cf158123ee30488c9910e19ba146c9931152213c14689ad0bd315bc585428d9232260c1b585c913a60a322e4c8fb119217a45b68212851b24644c988a9109e229441789a118e2030401185411526174a07cc09b0096264c47c88e7118e272c49888a9109e228c40f88a50fae20943878c6d01f22a744d684d10ade315441985530aaa118c0948127051a31444e289b70d0219bc4438609082614c427540f98136264c298804b013624c44e58993114a1f5c636898301f2172448c85a11342165447c88e7118e219c1b5889d12ba05f466482290bd22a2244ec5a50b4e1f5c6368c790fc620941df832103e607dc4f18c53197232ca2f4c0df05ea0bcc290844b107903e6498870f132615244c188a50fae31b443380f9137e3054352895d0bd2246454489a113a62272544c345126226fc31980df1512177c2eb89c5136e1a0417a82f3107a27e4443864b0c092a2647d860f0c2210dc0f8852116da0cca44ec70f114a1f5c6368c7911f2239c46388a9109e228c3f8882f099e14246388beb181e110c2e689b7138a15b42bb8c5304b61dbc3ea838d09e6020c1b845e991f2239c46388a9109e22943eb8825013a14cc184830b071a074410c89b709c62b0c607856d04b62712271c4e30b9903e64988993114a1f5c63685c90a6224644c98931130622943eb8c6d18f223e447d88c9118e22a4427882f0fc60dac0118b0b0ada314c2e987a7033e05c41e18175064625741a28c711342084c07c83cf175215942d882f505e6004441e45c991f2239c46388a7166e22943eb8825013a14cc18581c703a226dc10c84130c0e182431486730d022b744e2421989da13c42bb86508137012c45288110fae1c3c1b582190b2a166c49889cb135a026c2bf85e90aca03b419e877900b6140c29184131139086602585c90431116e16b86d4844322a442788a3103e1c3c41980d50aaa178c2f08129024e313a10cca891232232449888a7166e229440887e30fae0dac3a3863d0432268429d8aff00462aac4ae83bf06420c8c060851b0a3a10dc26185c50312045404a830b038e074410f8221136e1b5c22d8673190d2aae29d834501be2aac0bc4aff8a7623244988335066e257406f817900462aae1f8811a843326b4295821881ab15cc06a478f938a17644db42198e1e228c26b883311f2239c46388a9109e1fc4452882f0a1614242038219066e30cc658843b0ba605d40cf87a50f4e1e3c3bd80d1078200045fa4219914a20bc26b850b1152213c3eb8c7915fe17342b887710f4e08642e94a89926222943eb833d18f203b421089ad11f2231c31e88c3100b0cf427088a9109e229440887d7007a30cc63185cd0ee6104c2b688050a0610043c5c095169117264e5854909c2012c45288110fc61f5c2bf8931118e239c47c8a89123217244ae83bf066e0c8c19080c103ee18f43c589a10a762aac27f84fd086e0254209845b04420c2a3c5c63d114a1f5c19b8c791152213c4538b37019e14ac57f8b8319961aa45df45c9809624c454489191152213c4538b37114a)))) (q (q (ReplayFast.packedGroup 6 0x21643f3853118f231b44278c53186d0006387836b11ba1cac39388e915de0ef41e183c10d521a944bb88b711ea23cc46c890b12fe1dec3bf834d0a62084c3d2879112f2133c441884b104a20bc3d18c71010a03442038001191a1e0202dc70f067a016c45288a7115220943eb8b37109e31e42108a9b12ee23cc46c809d0616072465581590b4e16944f186ab05aa18f436a4159813a0cf43eb8a9b11b223cc41285330616086420981d112fa071c184838d09c62b0c2b6860704b63114607898080b70cf42a4870f02b21cac5418729096a169c355869f0d4a066c3eb881118f2108454d805a844318fc652405b92ee23cc46c85330ef61dbc31e805a83371c3c3f98977116a23cc46c85330eb2278c01e863d1016056c3ec881302fb318c22f84150889056e04e833d18da31e40ad830a82f30bd4179885082b30f0c1e08977116a23cc46c85330c7a01342d287250faa03c6078863d0a66027419e884b10fe1b5416b8c530baa067465a8771101e016a026c63d007a14cc19e870f0e4e1aa43ea804d01e31f5c408819b00b7106c631404d8c7a212c43f8b0b18a60b5c11986d68007013402d8985009a016c4d7859b119a012c270836b01e2246c29f835f0006229445487d70fc620bc427802302f2268c555870912be0efc19b8ca3158a05620bcc4d70a56142c2e980c11525056648d88cb11fa31e41858221012a0c8c08e811912be066406f85d30a56268a001c04b009a016c4d780f112360d7c2cd88cb119a23f447584e10e1e0dac46e872b12be0ef40bc89a309ae14ac00180d51962200442340f18b36232c47e833d01e222943eb842118f205f2078c33d0b36232c47e88eb09c21c3c395872707860f0434d86a90d4a18f43ac87d51382201c29b803d02b2066c3ec875f1026117c078840083370cf42108c790ee1056601e85371866212c4088c6308be107421b8a691371016e025805b033613843a088a50fae22a442788a7166e1f8c387897b116a23cc485859b0a7e0564476894f066e0c8c1908c1518f207c44bf80230c7a08840e8821f188a296c36a422181820c2c183809500fa0e4408a80a303321e342e885710ead056629f859b10ce1f5c3a0834d0e1218a414680230daa1b3c1108673012a0b8c0ac830c85c718a40e8821f188a185421f843713be25e2146c53f069a1c2447a8c7f03a2008c110809501660c346418159871a1c742b68b410ba205644bc4221823a04640cc80df0ba614ac4bc419b80961d0402d84e10e1e0dac4bd88b5116e23d447988d91216166c395872711d22bbc1de869b069a26040bc832912f1016e025874100b625ec2cd88f3067a22943eb8c7908422a6c0bec5370c7a20120a7c5d31866066c4fe405b8e82016c387872b01e7166c4bd405b867a1d04270870f12f622d447988d90b361c9c34d86a90d4a1f544bf88030a6e00f431e805b0fb21f6c3af8813109e117c61680f1886e0744634405b8c7a00f429b86a512fe1a6c2cd88f3116a0cf42108c790ee230cc425881118c6117c20e843718fe187a026c04b01e2013402d88a51146229c45487d70fc6204459b884f130a03cc48d853f06be053c4af8337064603043848023194604643c589b8829f14fc3f888cb11fa1524270870f0c7a08a4110845b004605f43678adf0722053a110c2290a7e1c24466869b0d3e1a944e389c10c7e008c17a82f302fa224c2b688a109f905f65a085d1134605660cc8b0281e7152419e842118f203cc46588fd09c218f40ac85391346168445d8c4282b305642b68537007a310c22f85950b4210dc28c89a282b313f4209853718c503ce46588fd11d61a6c35586a90d3e1a944e389c101e6257c19183210182032406381f11346278c310853914521dc46518489111a2242079c8cd05ea0bcc31e8893090214dc01e8c63142e117a02dc8cb11fa23ac387872b15061ca425a85950b4e268c29c805b123630f44af833714be326c3f88c79130a0d7c31e87090d561a7c65189e313721f040e8804f06161774657826500fe0dd202dc70f1506268c29c872b0b2a14645148729067a10dc06086a51382112c0488537007a18f422f8841101a0bcc3ef832312bd0136078804b0e1e1d042bf804d0e52229445388a910b61f5c3f18b37109e18f402d890b0a7e13fc27e809501e6253c19b832106160c2410f838d15a61b42079c4130a7e0d3438485c9051a0c341c6871d0ce617ec421897c80b718f447988b50a9213841b5833d084231e402d853912f2168445d8b4080b70cf4076857f09fe13f402d80950ef20c2c184856903a20e3425f897d18ba1c72026c57f00961d04387836b0d3603cc0ac804d114a1f5c47a890b129e14fc19b84ff012a02cc1848c8315d101362bf8b630e562a0c2ca87930ac6159427f84fd092e10343bc80b30152274409f804d00ce017c63a8b6482b31a6c2bf8b6306d6088434f86a50a7e0d344c0897f09fe1c24171863f016602a444688e10ad103ce34d857f00961d04387836b01da0cf431e82210d4a253c4bf8537007a03cc45287e310220c84552845e81e71cac5418595045625e2078c04b077a0efc0be88a5114e22a43eb8b37109e03cc19a833d01e2257c48d863d112e0564114c5950b4217b20acc28d04520e441868159153908a619e891b0a7e232c47e8229067a246c29f8985066a) (ReplayFast.packedGroup 6 0x72c1854cb186860cca3c0c09d0f012cc635b8b3094a316a457747818de2107c5288780995b16d428d4cab85ce1482652c4d71949329e0f88250994b16a42854ca38e1a16a43954c9b89ae165c2854c8d8df232b2441c6431105321e2b18c83898e19a263fc6b90b6e1ce263dc6f7040931d626a88328f671ecc3e74c698a522bda633c7070225317608a89fb0a35315629d850098a31e6c5164c4f85960fa2626c1cd198930de2d6843b0a1130b634f8b54982b04745fdc18501d52fde321870897eb14d463d4ae9813a1bcc5744beb887e2eca3c0c1d10c761e025dfc2170c4d060637d83c7064606043954bbb8df60f1c0638322916f15fc281475787261d5c3fd400b880611aa004c0cf0a15001e0058009000e22dc41e4bb98d3a177c3ad4b838e1e0f0c5dd4b73975a1b525b6c37d04e91eae2d687aa96c7083416f82cc96af165c5a04b4984160f3c19942b385660a2c4fe4b3184e219aa2f7ca47106617bc2754b2f832a063c1c547ad8182066408941d598961eb40ea4b1b90221182581c0dd03512bc62ed85dd0e912ba60e88ca706152b7e128825505760b923c0c41f0de628b418586eb0f012b4e228806705cd2b162ed85dd13e92b06663830a93a310fc2ef89d0955f1bcc2678529013a2bc457b4aab8e02282a552c11d023206140d44a9d899e27a402e8b0a9527107c0e8885c916f002c0048007116e2102502c525099e2bdc5028ac294d706a40c189fb0ac922de3a088b6949b1ad457c4a17897e15a24fdc189035127a637e8ac093a31a744f448ff8d0a1a0c02b469780a6014434b48f5951e117a1d9c3b3076a015a376c7e90dd912d62678529096920a609b8568855b133c294809d105213c20dac2ad036a098a466c1e50c0922ee3cd887c8ca319442f8489d8bba20ca44bc309149a13ba448c18b01c90ac619182b10649220e107834b04a1202e04b8308900b177c4fd4803801e004401a48018a3a130c26547f3898a132a3edc06d08c11efe26885548f571aa421d8b308f331d843e24793881610ba3c5c6390f151e3620784bd089d1e2e0e88b2e8f032934278475f8e4e2bbc35289bc8ca328343c1407180e21b522f6c70f0782179635587288bc71a2c53545cb90fa1b3a2e4c5df1065138e1c88cbe896b027427844938a5610fc30786eb0a11102616b86d6840b08144a4840908b71d0449d4409840a251a0fac5e303ea1842200c4fd06531034171c497085d0a363bc8502840b00044e7820504671d044c342298a62265a112c57f09f908660258456842720443cc4205800227320d7c4930d9d05f626884ea82b717943a840f18a7613fa068c57f09fd026e24b8568809b1abc21e8b570f7d012e415880c8003012c00089330e82248a001c119023605940d440018096000c0008995009a1d1202dc34d1541013602689af0b3615bc0e4856f0b3623f4475805a809b232c47e88eb009a229441287970fae204404d85310c7a034448d822912be0cdc44e40d18a620cf404e842118c62abc185841b0b961944561409b9152213c4538b3711461fc4452882f0fc6232c47e809b12360d7c07880230a6218f45858c490daa174c2bc82d703321dc466683c302ea31c44d1853d0236037c068895e81e3246c46588fd11d61c3c34d86a90d561a7c4e380f1004614c45858c490ba615e40cc8c8b02ea05cc638837106ea268c1c782570a7a1ddc338811b0f86120406c8265035e21020acc4cf0a1103c635289c10d561aa448d88ff119a23f4475836b077a0f0c1df877b12be1e9410981591345026e4538b37114a1f5c41288cb11fa23ac19e809d0a66108418581c703a208644dc84130c12181c33986290c7e2704042c6a50d9d01362a488cb11fa23ac387804d0b4e16942d08085123608a44af83bf066e27ac64d86ab18f231b44f18c53081102162d085a50b4e232c47e88eb0e1e14cc04287290d561a7c35289e30eb2202c31e809b101e21643f8815a813700f40be40858a6616942d388cb11fa23ac1e087250faa18f4078404d91fe232c46688fd11d61c3c1b5872b11ba1c9c57783bd07860f044af809b0d521a944f1877513821eac298804d1236084c4d184cf1106212c412882f0f4631c42848bf7080e0812000c741000225dc4bd859b0ade02140e4c8a901eb213c58540858ade166c46c88f300b71c3c39580f50e4d000602d8001114a1f8c4bb890b010a16542d08979197a14f428d88ed129e0304068c33706450216454884f114e2cdc452882f10221f5c0688085066a0cdc4a781c90a6218f458586d50d9e15b411682250ce61c74230838d17f5072648588d911e61aa435580230a622c2c2e985790332322c0ba8c7112f2037c29e811a810b23cc45a88a9109e229c59b88a30fe2229441787e30fae1c3c63c8c6d010a14c431e8b0b0ba61b3c2b68c530ce6333438e8173071a0dc2042c90b11b223cc45a86a90d56021401185310ba606640ba8c71064625e44a7819b81be14f458d40d192160dac1de83c3078223b41a6819b11e622d4298863d16161b542bc82d701a1066e48588d911e623d445b86a90d4a1dd44bf87ab042625e40acc525110503466298ccc810b278c3ba8c530f563132000c0010b2a169c2d285a10e1e25dc45a88f311b2242c4bc8cbd0a7a23b45c5894f0a361aac19b80c10ef6278c52f83230f4a)) (q (ReplayFast.packedGroup 6 0x15a6dccb6f19d605a425180569b6f15942b1813708f2015a6dac5390a3130962b7841f184a35aa59fc6ad167e23c2604c6211812188a6d9c741134509be137800e87370e6c1cc80569b631c746d7c3a71b5b0e9402b4dab88ca27f26d4c7f11719369e20f845699fb0e1c6c04b11962233f2674cb1119d1001e58880068bc72c442f148ff962223fa647cb11191d003e588800e801b2c440064011962200425eacb1117a92dee5888b7a893f2c4424f4a0196222802512cb11144901065888040943b2c4450e40579622015a4f7cb1113dd27fe58889fe9b4b2c442c0857d00ad368e26b859713d1368605a8d9f82ce13fa090c77302421dfa669cb110022334a6cecb1116f61a526cdc4a3094a140a5bec6dd0db21b6c352863116f90e7e588839e877305b41dc4d99853e0a7418d4d9781620d440394d95962227bc33547f79622015c50084750ac51d8e2b58a3b0ac612ce0b18d6283f30224072417f866e07ec37f862f0bae1bc40e885f710ae218451787df0ec61f74695861306420c940fc822f060e0c2c259817f050a055c3bd87f69b27188c30f850d8592085a10cc2190a19364629589e89b1f1bdc3978b051a5534b637b86a51a5a2a326c6c57d0ad1362e4e7870d135d36264d6870d1399361e3378669058a09d26c2cb11001e0034008806a9b07149454e4d81858609d2684c869114e21ac3e386a50df214ac2d08d0913d135fe2d08b32968b10fc29786fd13a22d142874d7d897a103c2414d7b8c8618826bcc01501cd35de35f87389ac7062c6b14d75832a06342b24d7394fe2a0a6b8c3bf064d035e06b805e9adf08241284d6d893212126b5c5250b2e17326b4c96b03a224826b3c56b0ac6058c09f4d6580a2164a6b1c08f027d358631b841f0a62115a401cb11001a200a5adc5d716b527de26981cb13ed357e55e856b0ac635760b184a10b25356e29284cf0c5610fc20f821913d13566588800f002200344204d57857a094a6aac2c918d72c446354d0d8dde34325dcc6331771345610e8d1495d30cf4574400185fa0002607c6f7181d2b8e19c8aaa8f171bc43c546c38dee2b8a360cb1102be015a2c7c6c100d21b0a2c5c58b00a6163a553c6fb154d013e378804e9a1b18dc6864bb98dfe2ee22f7c6ef0bdd345638f820495d318ec57444938dfa124a680c2fd04090b4637982d080031c7c0004c898dde3222607c70b181d239638788e499171a7468a446f88de3402156c6f3055928163798a04955f0ce4557406f80de322a468c70111a12f761b58bdc97171c3c5c54d458df2351267dc5d919f52c3e3798b0e986f1be461b489d8de22272272c6ef09c92b0e3798ac281ab1c5406a4c498a62312261cc71118712dfe2638b7e977b1c045de4ae38bbe2b8a4e8c63113a11d2e2ec874a99f31ab467c4ca38df2328a652c6f9194932ce3788cb299731bcc65c4c6d8de631b246ec70f11b92e363878b8c9aa71acc3134b4986862d2264ec2c11939348e25e8d2296db07145b64cc5837a3312448c08f11213546588800f001a00442664d4f96220034008800f11253536498820f137d29ee5888a7a98d7003c6354d4b83d218226a4c3bf06412a5629e8a949a8f06ec3114d458b422bba6a1c50f14662a0a6a0c01300491eee379803d0f762c3a157c6a7055d34fe00a813e95bb18f456e4d3d813a0ce41844d3b8852140a69cc50715ed296e0f88a5a9a6f103c57c4d35837a07aa699c81f0aa534c62ee81b10be534be00a80249a5b2c143974d2b8bae1842646c525191934a637882049a4f19f43b74d2584aa094c0dd81ee9a47103c1734a0b8df616842968a0b15fa2ef2450c42911411a4621f86909a431b243354d1f8e5605fc2854bf397e60cca68ec4130c05346e24085629a3309d43384d178c82277268ac6310bbe33b2689c4cf1825344638382528e971bbc31b874a9a1f04f42b44d0d883e1b3c45d85f09a17070c10b4d098dd21c9a683c1f10c45341608e811b011203aa681c0b509fd340634184270cd213142084cff8c821a6267ec3b113dd33ee33a86548a0f1c0428342e393c20b8a67cc6f716a933de0b5802919eb005405d43a184e619ba1cfc39f0742015a422c2f705f22112154c2a90bc933ce3218a4099e304dc0b747c98f9222a2677c2cb07d6019c3634ced8a5e304a3a5c6750e9533ae29c84fc99d312940b68056987f137461f4ce78dba1b6c33b84650ca93396106862099c7064c0724ce185de0bb444982e905d62be424d840d081e189c10b8a4b0d310086010801f0be92a9e1df89eb06421a6c5534a17942e159266fc5770555337649f8631087e2d1c34e8944941328243808321064607ec0648914941326741d9c6ff1411001e00383b29007001c40145e3800e178a47fc00711fd2f060038bc0991f001c6474c6b800e31aa030c00700c1234e00388d280bf001c02f4035800e00d244cc0071131018e0038062806f001c01b4a87800e2a1a01cc0070071224e003889296f7001c5bd449f800e127a500c0071401280e0038a0280af001c02b49ef800e27ba4ffc00713fd336e0b6816307153366251842e999f1c342d487269997001c6654ccd892e120a5b6c29316d9332e29c8a869993058409f4cc784f60a82662c29104e932fe0b381a6996f214465ac74110790aae2d085cc83f307e415586109967) (q (ReplayFast.packedGroup 6 0x1546c34895859619a21e9c3d3112a1c741bd8e02912b11c444a83d31a1e10a4701813d1081343e23888950bfe0f4c71c8e53139618fc7598d0f1d0a21040088e970b6238a275ac8051d3b2c1467c4e97941e3a542b14e3980d20b0c15e8b651a1e15a4030837b026e109c75a4b4f801a12fc68743d3969e38e41e9889508e218a474e89cb0c7e191474b85951cea0ef472889cf1d931cac763c8a510ce3b164e3895f138230ac4994ec3932a1bcc4a44ec18a42146429e88909d7f399c4e64e9d969e0f4c729889508e2272c31f8e971d3a38a275ec0b909913aee3638d4e9d7325cc00089489d67125c206842c9d471a944b643d3969e11c41e98e531d2e16dc6ac4b4f9ca63a8c1f183e700d22d94759871d0ad205845a74eb786e225c275ac2a100ad3ace7298ea31d660f9a5a3c9c9134a270c21f84cf0bbe1a745a34eb39cde0f8a751c7351d453ac64bc89d112fd394e0338b651ca53abe7548ead92e626544a48eab8de60812754c9cf0dee2702751c4711d2f15942b180931d29225644a83851c053a565b2840d00c522566ba88951d1b1c747018d6982c22d4a44ac8951aea11c47468e971d460fac74a8d751d46272c1f580690b8e14e45b78595057a0b1c7318e75077a104c3148d691ca21924265835d0a3a07e407e824b038e273c39588a510b617d44dc4d698a7216547318e750c52190c75489cf1cd2256c6b48d290db21b8c37d85f112ad3aa668184ff03f202bc753cdd90a393a8e74585951aea0ef420986291d3a272c7518ea58c8638a2751ce631cea3a844e7872b114a229c42d8b371d460ba46948d699ad224e2751c5f5136a2b744954ea1939e1be44d14e9f93721bc44a44e9d879e3a6e2d88d589d3316c4008800d150d3a5e74687449d2b01a45b285629d27189c7144e918816113a747c9c70d5a2702746c7351d170ca42b14e898ad204f4743ca8711a52efe3218bbe912b225455e83850ad13a164f68d58900b07ec4024e838e162712740c7e30646257244acabd1ca6225455e8568951726e44e385d9151539fe664871c9cfb1bbc4db4e7b9cf61c3c385896e9cf725d438989c89cef39dc4e64e79937e1bdc4e64e4d8116393273bc6f9134139d64b98713138d039e04780e71c9a0472739c8a510b6399673289b89cd708144b94e558dee263c49689b312862ba448a4895808610d400a889488e30bdc2384e519cb2258437f89c288e311c472a8d75001e0b0c16580170cd639ac5b282f31c06158c72881610b2a1c747388b91139614fc29c8b45938e27044d1891b12be03245a24e718a22113a737c3cf0e8939ae0098e6a9cdb1bc42fb4e6b89fe39347014e639cc626e2734c95b0bea25ac4ab89b50d3e2e024adc8570f3628f443e872b0df6256c56e891e9ccf1bec4ae4e5585ee3952732c5f11cc719d44e34e61840a25c272fc70f12e5397639587290d4a38b272dc2cb058619aa71ace35139d396637b86fb12b1395e4dc86ef1329395600b842d00a6125c728ce511ca706540c685669ca3004c09f85689c9f25cc694c9b91a522522726c15f027d392e21f8d090d8538664a1893f1296342470c4e498a56268256dce23134a2b6c4e14e47939e271c59f89c088e311c417b80670026285c09f815f02c21c7427f8703139538664a1893f13a22512238c0171c3211c42164e458232046c0b280be9c87177c3084e3b9c762682720c7411c5138fe4c88b3f131d386617b806700d2386417983ea9c7b127c38e4e3792ce133c4b24e199c3217fc17b8067002e004c71b813f00a6326271dc6fd137d38e61f6871c9c6f16dc2b34e239c462e1c4d24e358e16271a719c9b911d623f44e0893312be05fc4a44e31939e16844d14e2f8b42266a716c5a1133938ae21f899e9c53273c4d189c71382389e68489d0970f1bdc5c34a8b939e268c4e389b9132a19d437785f1151635125b3cb67136a177c4d94e25932e14944d24e238dfa2e1a710c5a11341387e17082a09c3b2a2c2f84e1b8e3a0e743a34e19802e010a70bce170a4a14b44864e17931214cc4874e159c2a1c0437f899c9c2b254c37e89589c272b8c4d04e1185d61de2669c00d19a5383e0c5808f01d535c637d8d709c1b16045b74e0b8cea176432847c5887e133c22b88150f89382608e8bd70045381e0f2834f0635381643888649ba3003c6e849f7945a32e427689f709d534e641687e11a71380e50b8b650ad1380657984eb09a226626b7c1d91add37fe35987389bfb0bb417780389bf7187c3138641042d37e63208df783b6289a6fac2ef05da37626f9c53b1bda02d427f84a116f6001c6f8c1e1063537be28c851b089a03744014ded816a31526f5c6410c4130060918c009bd316f42dd8c6a9bcf0bd41798cb69bcb24cc46dc8db1235378e2b78ac29bc3037c1a283329bbf140444780249bbb082c19941018a06040427e4ddb81b60cca6ecc44b0071375e6aa86229bab19043114dc9889a0f441e78dc89ba7112c3134dd1801a004441c4dcf81c214826e4c00f1b91373635b86b51005372e2408d869b93112c226800d0071323e10a8c8f0a41371e0b580ba9b8b094c128829705c9336666c85029b87008c08d4dc18046150408c45d195021742127c1c3037e093a6dfc2ef05da20e23abca05161e2abc2bc857703a61d5a6dec4cf0df22bea6ddc3ab0752) (ReplayFast.packedGroup 6 0xcac219832901f110ce21986469d1b022401a44338866272c1958e8c9e0f19a4162866e9e0b1a944b688dd12b13b9e03286c91dcd2af603286c888a704e402f4433979210cc194842f07d219a46c680530d6e063c15e44339792114c2198abd00aa19bc07c826f1b0d3c0e7458e031d9213fa780c4c116c93bfe7458e0309fe16e47264efd936e1bc44a34e219c42273277dc51d01122a1a77cc26f0cd53bde135866e9dcf04c409c8ee700ad2b864c389791cbe2b8277ac5631d9215a2773cc7300bd3b964d189e913813b8e1df89509daf380c0688ec9831e393275ac2f505e62a1a742c3bf12b92fee4b983bf12bd2f4608e82ef17f60462566c9731382271c4af86ad13d50fa6194842f0942158a1e4c1d112910cae2bf8452857b003409f409b8c52026c250832b07923a142068acd1c722f442ff84290c7e19141788eb51d92014415e83e90e82164a1eac6a50d3e26f215ec2bd07a93b2672883bd1402015c71a81370ad6273c2ca8ec897a30cac7428acd1c72102c20680170792026c5e884f50afe3ad476b80110e6638a41788bbf098e3b8a76bc3cb0e893ad67728ee29d0b026c250832b1d0a17fc64c857f1d070be417b88408e6736d475a851c83db0bac0f643c98656026c250856d077a3b9c206840b159a38e476b85ff0852272c50083a51dea004405c87330e8e0f241f78ebf05420e1c2b585951dd63a0c4e647339dca1ccc2644ef585860af41504eef8ad63a4e0b18592959b10343378e5b13c20e1c2b581951d250dee4c98e7d06f626dc56689c49ddb17c43cd887d0da13b961ec85b700213b8e1c2856a9db309b43374eb58b62200a71cc1951c71343e17c82f7150d07b617b81ec97d7268c4a4895f15c6246a5e7c5b30a310f7673c89cd138a24c44df8eb512b90f561c1837705410cae04d84a1077a0cac2ff83dd1cb60f5477187351dce18fc3228c99004613ec2bf8da5179e0fac7288191030e0f94238811512423b641024921929a24844ba893912da259c48481fb0b4214ac5f54bcf9cb639bc5e78d0e9dc7005c1718b7f032a0042767ca01139529b62ad86690e6f131c364473589ea00a21f0ced500510f7e72f89ce87ab0f741958e5b0bfe026c250873705c629b464c85810afe36941ef83e1130a0f545e7873487c311c41f043df87be39946ac47378ab61cdc3344e4186360bbc05d4a6d81360f741718ee48e6b0bec5a98a6d001911c617682ef00bd0b8e00a848105c50f7619585ff013612841ee8ecf081610a439a8eed08e218fc0ca85c700d239041f344718c8a39ec0ca85950bd615b41de85b100223bbc50084711dc614f417483cf1de23aac39588a9109e2c2c779cc4312193aae4ba89971d56252a778c9870dee3112777c6450c7e164c0b5816d1d5e0ba418d835307c53bb639a832b1d9e005c1ee8195013617fc2508eed139628042e3806907ce09ec24f83ef05413bb61958ecf07ba065404d85ff0b62004416182bd1396280438d82a09dd7264c4e681c90e553ba60ca85b114f6004416586269d9f0f7404d832b1d9e13ec27a857f0e6a3b9c31f8e29032a16c4173851d065a11441f1835f07e23822773c09b1dcb3b5476747358e6a0f72771c3e307d6127c1f782c305413b2e4ca84cf13450f7604d8ecb07b93b864b28997000224f276cc9a31382273c5bec43f16f90f76195809b1d9e13d42bf83dd1daa18fc76c8ed105ce14647144ed98c7e0ef41748e290a3210dc76c89c116fa273a76cc6451cd618fc7544ed180ce3b421eec09b1d9e160471c83dd1db22d4c2b58b6500d20f8639f83e09dbf271c4d189d1138122566dd8e0687bb0f7444a4ecf8052026a729c9931ca63982766c2ed1081394e3798946912b3994729432b81360cac76681950ab6225474289e11d27131c0084e6f85e639ba5e7c26b179e003a737c2f500bd0cae04d84a10f262f442bf8ecf1d9a065473785c700d2131c1f5832b1d2539be76b8ecd032a026c7678bd11b4a15fc27a84fb09421e4c2d88a7b0a3a200c1658e6f07c61e4c2178627002a005c32482fb06ba3b760f08edb9b760c6a76cced501353b5e04d8bd11dab15fc4e54ed3841e189a768c06907d53b3e39a8ecd81363a14765c015081a0b8a742c09b094210ba732c2f305ea018a729ce3916ca0034171c2e30ad538e6033818d16ca15aa6bac2f31a1f0bd44204bd181362d3e250843488e31474196874107c50f4e00382fa86f7217c3b0899315e626821bcc79b1cc90b8e0b1818d027d026e23883d305c6026c72d837906f610a46ba8bd1169e21025e8c3850ac90de612d83a5074e0de402b84970cdd0dee1bd819505c60f4c72d8eb317a10dee17183d308e2346c507884081370b8c687871d074a0e9c1bd809b00ad343e1718d0f1c720f4c6ba832917a32f442638d589a1f35d417183d308e2346c507856500c2018c1bd871d1ab12f4633683870ad10b8e1e9847105c6396c68784291aea10ac5e88e5305c6343c21484711aea0f4c72d8bd116fe00344204bd19cb615945e8813f02c21c744204d0f87a6396c2388e85032a2dfc0088d0e9ca738f47294e8587a611c468d8d0e97a32f440064d0f9d66343c2164e538e6a0f9a171ce3907a635d47458e53001a131c1714e5388e20f4c6ba83290ad204fc0288d8685c70b8c3344e3987a60b2c17188949a1f))))) (q (q (q (ReplayFast.packedGroup 6 0x189a6fdce79132627345858a7f0ebd0dee1cf8e7f13a63a0c2b684130c520dec1cf89cb140239fc41e840b0b2a15b42ff8dfb0b6e16e40088e4b0d7e189c38d82c11ed1392e4e9899313422a744df4dfb8e8e3a0c1cf89cb0b863c0c04d84a1107a005c2058e7f1c9609ec73b85ff1402127c15082e10c96394c1748dfa9c9728042ae85950c5228641788f031bf62d1c4e289a11c9626fa50cc3a51431281650289189d0720f41cf855b0b2a12842b689f919063c1c7c080110b7239fc7418ef91d6210d273ece7d13253ac673b86411ca60ba44e68e7712e2257438783bf1dd53a0e1368ece9cff3b541cfce83002a1034398839f0ac533267be894891c314fc68147318e3a15a407c837f19910e7e741840d190e39fc00a839f0e623ac478e88e100a610d43818efe9d6316cc209862908523ac2398c39f1d0610346438e7f0e623dec314863f0c8a3e0e7c182e91e953e0e31f86451d5d2a2e31484131efe2a2a7c0c5b10b6a00427bfc63f1c511cc621487309ef33a7c7a4c973139e268c37c82049e8f16d4399c5390e653c0e26386c68e631c0c781439f9d0610342b4813701f2321c73f809b082618a47bc89fb073e16dc2d980110e623d1c3218f489e8f3d1c205864900461afc31387030e0a085468282eb12763df64ca893313722ba448d4f47882618a4758c63f1e911cc62058429084a015c1bf8f7505b61cc47a34ea59d6226021cfcf791d0610342b481370b2a321c73f809b1d4a0e7c7bd86290c7e191417889cf1ca23b1c7b24ea5881a03e47524f778816005c1788f769ef339fc39f8e83081a15a409b80f9190e39fc7bc8f7d1d493db67318f6c9efb3dc47bdce63139e3db64e389951eda26e2752c5950022131c2d88ea505e2102c00b8bbf139e38d43148ec71ee53de6741840d0ad204dc07c8595190e39fc205801701360e7c1788011098e16c47bbcbbf1c513dce711875e9ebb3dcc46f8944873f102c20986290852109402b8f750c860b6c2c78f47073e3d727bac2670c920dfc0f682a1057e0aec3134f7391be210c4974f718bfe109c7b1c39b1ec6015a7b5c9731d52081273fce83081a00547b589cb0ad203e473f4f319e621c9a7b7c6751edb176434f8d0c9ed73a0c206856913960dfc38e4dad8e3a10946d64f6985760a827b3c3991ec53d9657789809ec7099c7914f61899e27a27a3c2671e8e0a82643c0f9190e3c1c0084b479c4a2d1a7afc9bd1392267c1ea8d0915213d7674f8e899c6a2d9c4e783d51ce63aa43934e479c6a391a52bc861066e295a741c32b1eba286c7ae883d06560bdc74183a7074a015c39d8703092e3a227aec71d1d053d6e364863f06513a0e741832a9eb30e243374f5785f22102690c2f906fa018469043818ad20e043374f55899e303a41ec32b05ee0cac17c883c97432bbc34f8ba09ea7130c26386269e9b0bdc7a14a9b83f62a6a7a4cf41166a2a3c76f4f4784760b321e4c3c912653d0e030806300be3aea0adc15b0efd3cf634f89ce9e3f071c2fa43a18742018c77cc6691e0e1b22195c92106563d247a14ee78df6257a76dc20512c531ce5fd8e688b8701a42e14a6b9dea13fa490cf47065617ac322802312423cf42bf871d08561d043818705000e13fc7a88169011a015c5358cb7004a046c1798c730182261c34d8963171622943f1894f1ae231140fd89229c5720444338e2b0d8623c44088f0b03f610fc4934b47968e265a490c32b0c8a18fc2ff8f471e7a10ac49084fb1db635d472889cf161325cc4e089331292257c5fd81fb0d4a27ac19b8b0896fb39444e789731382268c5fd8b7d04093b6e3a283531db5248679e842b0656191431f8f471d9a3d4c4908f4d1ea213fa490cd751ca23b9c291853f0a72248410286db0dbe273c4e08d7f13453b9e6ba84ff190e3b9c2b285951ca20b9c7aa8f1f0a3a3bec0608ef90d36270449989cf12be2fec0fd8e5f0e4e2c1c1934f55990e3b9c2b285950046171c0c481931eaa0d7c08d4f559ca2248410286db0dbe27044d189cf0a562cca7a9cf470e893d4677a8e0316ca3d3e0338e4c9e9b18fc29c8e28963f3c1c6438b1e9e973cdc4e74f479e8e1cec1954f49865210bc2508ef50e0613fa7a3c32b1e8b1cfc4c24ecd85de3b327a1cf3d00853d06295853113113cf60148eb30bfe326402983e18ad203e45a9432b87c20caa6b9ce49134235cc1554bcf979e2e3c26282e6966b270459a89a286570cac4e5871d1e7a10ac79fc49f13053cf6759856901f235a279dc70f1e7332043934f379d8a2c145664f3598562c144f54f319e622602799cc6b10060cca798c6ad12fd3a1626182e691cb2394577896e87bb25c474283dc9e5f25bc00089449e5b023c01a4f2b902a2212793c1931e4d3ca64098c629e4f062c2b34c97992e265a782cf050e4d05760ae8b52990f11fc6434f2584d23c8e16e82a0990711fc6414f218b42259a773cee71c993c7e0338ee70b6a1592715c9bd1c56115a78ec5650ad216dc5b24f1b93963c6639e898286cf01041b3824a9e2f267457b8914850f1b5414386ce9e2b26844c9852912312b2672489bf134210fc54dcac90c2922be54d88ae9e173c2c4a94f1385d20bd41a188989e2308fc1fe4f0f86ca044a786c9e912b13c2e59a89589e13263c6c8898886d304541b444339a9e2e44449432b9396) (ReplayFast.packedGroup 6 0x12042088669140b131477c49219b4a140a3b1c5650ac604dc23a8056840f081c6354219910e08640f443f799b6164a1cfc3bd07150de66918520865700444018caa85bb13f428180b50a890ac623d8010852701546b2421985360e2a0d5c9bf0d86271204dc39f094200640d5837b0afe3d1400c81ab0c860e7c250837b0b0218fc19482dd0ad608642178015027e060c0328067002e1e4c6da857f1b4a15b404d82b113c227e434d8293051e3a0c1958ecf17110cae7188ae08563190c31f86c71d422efc156c2e91c9d086600c81ab073e12841bd863f06520b742b5842f002e15fc6d287930c86104c3148f5905e23dd417581ed06fe0e247318bbf1d3e0a8434d82cf138e26e42ec8eec83570e7c25089cb0afe10d410c82dd013600644e5873d073e1c6c2bf8a011bfe1ce478086bd1aee17fc32080290356005c663827b802204ec2b54219873e272c2bf84a1086a0e7c4e5857f00320864195840b0b0a0b74206856b1ac6005409f8a5d0ada38847584219873e272c2bf84a1086a0e7c4e58a01074a15fc2c2801905ba12842b684130c5217fc32082f101723acc21687470ad600542058f7105d604ec00880bf0952132434d838905420b3c1fb82191c1e37044c989a11c422574502894684333afc28c8521169a148c06080ed11ce264c49889cd12ba251c19b86d510fe221441287e31d02213c27682b1078e175404f806e803300641cf84a1086a08643b1873b073e1d8c00c837912420b7420582190b0a10342b58d630a4212843a08645002a04fc03281ab002e019c50085ff0ada026c2098ef904f60a841c680071c46386475583d507a62fcc5738335069a0ab437985a113110ab61028ee112ce0ab44844763873e128416e801906f224842068eee84330de4490840b081a0ffc00c82dd073e15b404d84130c522a3c3b18e3b13a61ce434d8a4905d2231c47c89bf132626844ae8ac9087e133c54e82190b3e2852524c9d3137e264c4d08947087e133c3798a48951f0e7c00c856d151e38847254a8f873e0de4490840d1396161416e856b1ac6315a53ec8ed130d24960118f0e908b249c4ce899f12a607ec721437980320b741cf84a106f22114759873b1ddd21164e58f1906f317fc00c82dd073e1284209862906f2191464c8eb308160bc42b5816300ae3b6474987411d823d044bf8979130e394471585a1114a3d921bcc5ff00320b741cf84a1139628042c287471ec63acc21680b91db2102c2c7856b099204ec0084077924a07ec4a8401985ba0e7c250809b082618a42bf8e7f06f21ce434d80190f2636d44d189c113721bf42958ba7151e2cd200cc2dd06f2026c73f87390d360e7c27a84130c5219142148bcf06560bdc17882f9108a385400c84cd00ee14ac21f8a9a86f339fc16e839f094229f43c98db50afe16041bc832b002a10342b5813f00ce3be471443799cfe0b741cf84a114fa1e4c6da857f0136104c31482eb1d3e2bcc5b38e35139e0de44518e311ee52bce6d28b7104da27e253ec39f0afe369427a82dd013610a41958af3107a04f471482f714f92e9e2eb8a9096e33694579ced904da157c23f82f71a420e2a53ec039006a147a41ec56b05ee0be474a437b8c7e10d216ec2dd107a16d42d885b306f60e7c2ae855b0b2a12842b6809b0c5210d421685eb0c7e19140088ef9004629f450085850e8228644fd8e7b15e60ba40cd8ef11d561d7c454884f1bf63bcc3798c4312092bce4c38e7b1ca23d94454884f161624944c7895103f638fa53ec6450c7e18a47c18e35139e18a41788e5112b73b1c3af42dd873e15fc6d284fb0b0213d41bd883d0b6615742ad85950942026c209862915e61e4c2178f470a3a005400b8f071c6a398c5b886431ca61c143a28cdd05ba3a7c1748dbb0636071c53e85f5139e2fec4ad4a7d937625ac4ab83bf1cd10b763a282dd1ca6398c71a8595139e2e9c6dd82fb14fa1a6c63986e306f2172a639ce35040a3cbc393896b0bb239ca5d3ce630b2a0ff41508ba7038e037c6394cdd87360e2a5b8c6290c921c143a28b711dba3a7a5b8c5951d112bce2d8837b0c7e10a4265832b1e8e2a2e17b82f900c120f61bd883d0e762a2a573cf4112f22b9c36e86df18363c243798cdd12852b9e7a0862912f22dc457986fd15ce21ac4278b4095e7263c585882315e52dc64de8a9d13212a2e41e8f4506f520f61cf84a1151615fc41e8434968f3b6c57fcb71127a1bbc4a0483d873e2a2c500883d002e170c2bf837b0b2a12842b686290bfe18fc3228e2314da2d1c1ea8aff1cf609ec39388a5115220bc427874103560a840038e191bf61b7c3798f089bf72c2c7704aff873e2a2c2bf837b0c7e165431485c314da2d1c7a086451c46104c178874112fe38ac4528f7315de1b9c7af4a8b873e128454584350b860e7c2508a8b0f260dec41e80171bf6190c57f8f03177e3ddc767c2e91ef12bfe1cf8da5107a0dec04d89f919060a4c14785c703123a0c3a24ae195c222a44278afe9d071c141fe4dfb873e369446a8e29073e156c4f0866d04da0caa545c37b073e156c31f88d50cd22a2c214883d86560bdc17c88d286f73a0c1bd85b301360e7c2ae89cb140220f47c08a191cfe1654250856d086a39ec2058017002a17fc6fd8e531d9e0bec53e82bf1e7e0a82767c0071e461d1a729c2c50582)) (q (ReplayFast.packedGroup 6 0x175c3878b8b114a216c433802f15ca184437787ef0dde216c20f8a2d0be20a2c0d881d50f452f3e0928357057a32f478785830b0a280429e8007179d3dc668689969eb3133c54c4f318b42356a791c3dd09293c0635289791d9b34245d34b7d96fa366215ec2bd13812df604680ba958b02645624907866e0cf448342bd824a3d140928b7d1e4604947668645057a3aba763c9cf0dee3ab25bec1251d9a191457382bd1c522df47638d749d9b04947988f23024a3d144dc89cf1346381621f8d0910a936a608f8da88ca3107c3284cbd8aca158c6918ec0957b1a944e7413f8ad62224049813f10e7019c55e43e9894a1a6215ec125197a0fa45738f71024a1c1465e8da507d22b9c09281e718ca39d42be8f2305da248432282e90c52381405782bd1db618242188673180e118c4e38e150bbe238c34e8873108b219c78088449c0b079c6cc860887d332f4092864906ae0fa47b88cbd0c9204941ab83e91d9a398c73a82ef12423d642be82ed057a3b6c218841108c6271c76f8e0511c50af602f806300c20af27bbc4f706350fa619483e90136158c212869909f63662766c1251e462484766888b1db610c27bac3d50d3a27227b8c70309f932f60928f45024a3cc432286291ee2273c79b8f71138e177c4e786a51d5204947988645126626547ba8629197a246c01e853511ea10dc7bb4f79970225427bbc7030a3123d647a860e9eeb3dc47144f5f9c463d7c4cf86eb1afd3dc60928f310c8a2b9c31482e91ca2331c4d18933139e257c352843f03f6342430a4cc79e1e331c238853d1bfa11442904e738c1229240f381df1b0e11fc73982ef00c139ce3648e729ed3219c41789890b42124a798cf311eb304947a3c7031e1d3cc672b862913722654157c9a30a4a133c37e85d711fa23ac465841f087e356c59a8b5d0b3e168c407880d0f3628bc51685f1174e0a2c15742b9801a0ae2797c53d1e1d2f4605a83590a7e2f42791c5391e1d3c760dd803695331bdc21f8a989e1f3c3c28d4c5198a2203a789c01501c93b8e77189649e1f146469184b29e03219c5484eff866e251a092c125139512ce2b184b30ad5049678c81249de7078c1504ef18e7a272a437cd1b08a7114c2b246d18da221bc43d4eef8d1a07743044eed94021c5c0f386089dd725dc49d8b0f12153b86260848494e7140c49085e314e61c72732cb531cca014c2424edd933e2aac48b4edb80ce005423d813f0ad5124612d85650536058402b4031892200c276ac4c50982104403146c580ce01943624ecf9a360a4c64c4ec799321a146328eb1852227e264cc4811a3632645704ea183c63192471c5df11c53a4e0c3819102353a261a781d906353a0617083fc9cff0be402f4e738cd6331430442b9801e004415c4e69936626347b0899a95cb263c5d38988857b0af40088ae49c9f0bdc0304c878902321a490c051124139061aa8e410231392e1aa811d1c83092418d4e3f81b200d2715cef50a05049609286469c33133c6db4dcb89fe372c27e4dfb8ef213fa6e5c7791c05370616081c1043536de3878cc1181534d6582885499831c3c41940338d1200cc16d8d950cde13043644cb5875a0c6c17683ad0e3a27bc17580ab1dea120465a4c93869e0eb42bf8a010b0a2f3e0f08e40814736646d240818102028a5ccc4630acd293e3cd8859149e20ca568c34f03c2092a4fbcd630a4123de0e589f715a220ca3d0c70b17311ac6500855b1db10c0e38785d70e522294451885b104a219c3f885f709da13ac695808109a61ac40d887530606027c3d08c9280db01b447b843f08bd2c4e1058c6a93ef107c3cd8a4713ed1dd627684eb013e2b3a358c4d503aa06c40d98d2b0e4a1ac41ba836f0eea05346604ae1802e372a0ebc1d704d60a82547c03f08c1205e35784430c1d184e1e583cd19a51256003871c806312542f8402f806200bc30947f7940236da1eec479094d00663148413162600621cfc2911a69002e256800a824b04944e6420188f238f20d5c1ab040104964e58ae71cf20e7c09286810c120f740ed81e31b0e280423c846b9c7a1d1a1eec9710d021d1c1ee8205128e221c379866f132611e42bf8e3c87bb0eb4100c1e71402096a0d5c29b0d02077c00384791b0d04961cf89cb15ce18a42a48e7b07aa049418e89bf12e227142ef89830c9608741ee88a51146229c4338871166e06ac47887650daa0a1c21c843d054e0b643e587af102e080423582610cbd0f764e289bf0bbe0f5473d8e790ebe1ca42ca83bd179e0f7433987170d9e158c570887c87bb18240f18a010fee014c71e412587aa0e7c73d8ae71cf218a44df897107ba27144ae83bf043a177c4f588a51146229c43387f1166e06ac3088b9b0eca10e421e8125151e19cc5c04a8f83ca1822092c1ff12e223e447388c7128e1b5414382d90f961f343bd87490ee204941c88eb6873f272c54785e3074e04dc34086730c520f5473c89bf138a1c2c2ef86cf10fa21ec4388a3d0cae1ca412b839e9acb21d44534d219e6216844bc4cc78902292468d8c998ad6058c47f4c738bfa1a0c47f8dbb18af02c418d4bf38bc2183a5e7c2f31e2605e25b8c2ef0999248605b892095e704d42b24ae78bf60062570c46310e21952564cda50ac92a7621f89a295370e1423d856a951f272c04d86090c96078c5008e1a9493) (q (ReplayFast.packedGroup 6 0x28b42f881b10cf61dd40ea428b899a1d044bf84cd04f21d044fa82b3057a238c4b682e90e8225ac3528f411c462e2c452881110ce18c47b4828b12fa175c20f8b0d1e1525ae4b289671e6225aa4b6ce2312fe25365588aff1e821a9471c898d1c5e133c599896b0dce36da471c6810c063e0c302432d92f2168470c42b393ea388c13c84cd057a26944cb89c3119e23bc4808e25065a1b444dd86ef0bae18ac56685790aee10fc6ad841f1b4e167c2d1880f101a1e6c5178a2d0be22b6c1598ba68da31a040d58604865b27d426682791c460af4755832d0d023e1a196c9f5099a09e44e186311c4a2b34766856d192109e613c8f2f0659163e4d9898f147626f2196c4cd0e8225fc26689f50e82261c4bc8d091d4909e651f84cd0e8227d42c78e7b129a15942b18cbd08c60de46b180e300a2058438e867305e60cb41978e6504f20ac416682cf130e0f544bf898111c618c4368494d93ea39ec15e8e231c2e25344b78d21198225b44b38e371afd34861a08d20998313343a08979099a1d044b789f512ee253471182bd19821b74102834b1a43150c3844cc19c46133c73d8d211276228c3798cc092df27d411984cc929b27d44b7894d12e925be266874112f227d42668e7b1c461d0453e89871cba229441789771c2e133c786896f1e02245436e8f8a9e1b16847864f01899e20bc3d1896f1e4224524b7c0c91919253670b89671c6e24244a6896f0b422e746a249599e2e2562767c6751301373e24d8692947f373c266871714020af451f8e7583ce181251fcdcf099a1d044fa8b6705d2390c1ea8e7512ca28fc4b54e759c860f5473d8e751716229442d8ec792fa1d2c4c04e7587aa263c4c8898d0c56395633a8f789c872d9c4dd89c313923dd433a8f709b9f373c266871714021d044fa82bd0c0a078c663c98716bb258c663897716ba081271cc62b1e012ac64ce8ab11e02266a566cacd132d373e4fa84cd0e8232ae4be898707aa32aa663c6f712fd32ae5b38977172728ec4c04b5d8de624ea58ac1e30c092b3e5a38e55130d2b364dd89a51386325c5ae4a3f92de28ee33a8d0c93eb1cec266492f936a28fc49744cd899a3e343838f0e899b3e3456782bd0e1214f402084cd13ea28ec58a89c10c620ba45668f4a962b3e3456789f5099a0ba47678cbd0052331a566c2ed03ca095412882df043528ee3a289f5899a3e3456782bd0e1214f471c82e91ebe3b3c2288dfd147513367c68acf057a1c2429e8ec3130a1cfc26689cf07aa39d44b989c111d623f44ca894912363aa47b589c70c6234544fa8acd07aa21a443388a710fe1d7c5c185ed0daa0a1c2d28b92959b1c2429e8041162a390c21b81f11b9e14841288253065a12cc07181db05be0ac444c49f59382271c2ef897311fa23ac4658e7512be2b3419c8b81114a228c33b86790fae219c63b8c7518da2e6c4fa44cd9f1a2b3c15e89850e7e1c2429e80411d9e289c0df8cab1e3a22641f784cd04a63b1a655c093012229bc6554f8f84c22b1a7b4c6a50c623da27c6c985057a3e3c1a387090e7e148c71189c1132a268c4e78e31099e3e327c8c3ef04a53e2e7c589169f1f38544c289c1132a268c26785250e7e273c7188f8d9cbe2cca7c5c5a1181d3e26174895e9f0f180c3028eb303c6076c6c34f8583be289a7c1ceb31efb3c1c662866e9c730bb415e87391efa0bbc5a9805300a2058c34a8e390ac53df62b2856b0526126434a82ef1c733a5430147398d8a1ce40c68e390aca15ac14984990d2a180a7afcecf08e11e0619e8780994f071c6534d758672242a567cf45159d0abe31582ae959f2b3c72b898506a60d741a38e511cd52b3e4e08ea91cae3d7c4b988cb11d623f44ca89b9139e2af44a485d70c56397c7c18f7d123602746ba895f067227ac45288a3114e1f5c3d18a4f166e32cc21081d318be2b3a6bac995139e26e47b68d0d0ce63e1468d8d749f0b0a4c5708d749f07273c4d18e311c313df615e8aa09ebf395c7af89951372273c4d18e31157a175c72f84cf18193d7e7bd8f5f05da0a4c1f48ae105de21027afc2e91979022e045815f01753d1e485809d17e930662eb841f0f3124ae31a892a857b049415e87ad0afe1c0c27f856509fa057c04d89ef1ea11eb609282bd0e761eb25aec43f16b925164a0867512891eb615e81250f5a3d1c422c7410c8a388c4228f5f131e250c3798c189ebf3aac4b18f41040a3c8449f86f313113c8636f870f1afd21167a087410c8a2b9c31482e91eb2261c4bf83d51cf6388c7af85df108a22947b28b8b1e413d663408e728f5b04947a387ad057a04943148ae51d9b3d04766896b137626344cd89570e1e0efc7ac4ecd9ca21d0478089868f5b04947a38125057a1eb43e2c74112f91eb609287ad057a1f14572c74112fd1f165728f411c46049415e86290bae1d0478089a5192e265c21f841f16ba1f142b68e7b1923346c6484e2d8bae343260cc20512d91e663cc84ea979f252c49a8c971525217620f885c95cb1bc4377893c8f5b0af4092862905d219241ab8bcf1e822b944b6898f138626cc4ac899d0e1e1bbc71683bf083e133c54188a511522094408882f109e13c42308f17191a174c04a803b0f592b9610e828b9ca20bf43a08f41051625ac4dd8e2f131a266c3878c18851739444c386a505163b344b3428b8d4a) (ReplayFast.packedGroup 6 0x27044dc8e311ab51d5e2678c69105a21643ab420180da1cfc036874113822c8403687410402388c71a89cf099e0f542d08727142b22944178d90840301b439f806d0e82265403687410402270246ac13711fd08060368741040238c417b82f91082120446a88ff026e15a42b68d8291ab120458088d50cd11a461ea872e8b9f120458f8a491e0e29b46af446f80a6014434a406d80da0bac10043a18d0611e47838ef9163e29b4237856b027a0e822cfc60901361812036c06d12f10abe2af838a84e718c436a406d92fe0804157806d130a1cec34d85eb0d3a1a944b78ae50cd219ac759826d04e6280a036c97700da22944c285250dfa1cec4c385a10e4e1b9c3188d1280db20bc4bb84cf0b9e01b44a585a11b2101b6318806c88831bf42208bf280db25dc41286f30a4a29c42e78867105e204437e8201087e28fc548869100da18542cf85a10bc2285417889608b9f080439d89770c62149447e88cb10ce20bc40886fd099e3b9459a843f0d22167c2e78615142a0bc44af45cf8dfa1104202860e855f25f44bf82af1ac6261a0cec579033a173a6cec79b148e3672157c73b15fe27044ca82af1371320e17c8c829be70bdc6eec0650b7239fc6b5c48104f5320e35d82711c9e27b6240867093a716dc63f847f0d7227b42b5829307d20e1c336432d85260fa2100c201065a27344d089bf1326133c4b8870f13a638845994bf18e1e2fc2196c32d04023bc254cc1e505da24e612a82510576086a3d6ca0103c2095412882ed05b6086a196c98304030cb41008d6b12721d044b982e90e821cfc4d18995139e2fec3d64939805e165449c893f127a133c292873f12961c3c599432d92fe258c100832d05d224ea422c8a5105e3232196c979040225dc6f9832d099e320c53e8ddd108a1b4473d8a99130d38664918805129d377601789770b2a356c4be432d899e29f4196894a990737cc6414dbd85d225226d1cd1d1375320e53e89a3139e1eb6267832d8e1e2a62100c32d137e1eb46d185d70bbe26dc4e28dbd1de2170c4e5868119063be453682009b470cb44b889931342133c37989bf1c76368c6dec32d130535fe1a48ddc95cb26ec34089c8929b18c4548432d8f5a0cb44a68ae5138225364a687411346369c2ca8f4112cf1bac3738b33139d25366d386eb0dce16544bb894d12ce25d42928b32929b369c2e185df0bae1b8c36e82fd11aa08144a6899b133e268c3228681027e3314335494d9b4e0bf436e86e3040a1b9c37585df0bae1d147a0894d0c8a238c6bf89c8929b25344dd4da78e7e37ca196c32d12fe35ae3a089c0865b1eb41968db31ad61d044b94d6b9b4e1cfc3a086f30b2a3d046b54da78e7e388c2ca8965132e1c3c3528da70e4d35ae4e7870f087e36f2429c00d0022214a196c32d1c461bf470c432d8f5a165417e832d12ce25cc71b89650a4a35ac4ba8e25108a238c73d8b329c4b25344ba4d6b8e7625ca196c7ad1ad637cc37989870d4a0cb270cc73b134537e634e8a3a9be71cec4c24d6b8b2a35ac4cb8f3b1b4f3da44524d6b8e762652429c00f10a534f63798d3c8f5b00bc4df8d6b0bbe27142eb87ad1ad135ae017899312e2369c6b54db98de6027c2bc84ee9b4f268426786f3137e38ec6d1c9cb0e7a273471086a51b6d36763798adb1b2e1dc4629809f09dd365e33e81d3145535ae01789829ad3272c47189b69ac71bdc71c4cc18e3e3302612c525184929ce7768a729a430be47a64c118afe304268ac5b51d312cfe3858b3e97d30eac5f44cf78d123b625b8c62d16e133a62258ee8900b18cc40244b58de612d266fc3551be525b6113896c999b14942e6475786721d5a3bac6f30ee9297e37d8a5e949f1bc452743d39b5e0f4a584ce59161133067118e5c984b133c6124b338df22cca54cc52b15312e0638f8f728f770cf43dd47ab8df21eaa026c6f7009907563878b80803f007c0ea4c9189823d6a073c18b01cd304676b8224967f1bdc59f4be980a2365a5d3c52519bd2e1e17e8d1480d71be403548178df2205a5b8c6fd174d2c3637f8b0c95b71bbc5f44ad189f63d42402c6ff10091e0629a8780959b005c6fc4a918dfa2a42558c0171b2529162b78d6a89c71bcc27147a18dee1e8251fc5271ec127d61708ad092df18347ba42e385c6346a4b6c29f1b7125ae2688de291ef12946ce47db8a56368a266c6fb1821002e245800a86ff130c738430389f633da159c37f1ad105760c1815c85171c7c5c34279881a3332113c29f19d104fe340860480d716843d0402f899a27d413c828b05660bb41748cbd0e2e04fc01782ef00d500be26689f504f21d0415e82b30da20a2c17682e9197a280438b813f1ca225bc53e8977197a15b4787852316e225f43528b8b1152213c4538b37114a219c408885b04fa152437785d70c561fbc42a802f00e2107c5168b0b087a118436a85a7044e0c0a159c4cd0e82258c266874112fe0acc26682790e820af44fa896f11c625f44bb85d70d4a34343398179027f346c2408ae10b0a04fa3c3c6a50bae343433d867d083e18ac37b870f0e52291445288a310b6204451687db0f0e23da159c4cd04f21d0415e89f505163c3c4b788e312fa2bfc2918e51197a08142b68a01043a09f44bf870f0d4a175c3158b8b114a229c42d882510ce1e8c59b87ef151a00bc0388977083e)))) (q (q (ReplayFast.packedGroup 6 0xbd41798a2b198e2b9c63d8061079e1204445851717fd31ee6c28dd118f63542663ca2b00da0bcc00f874105d20d1c157802f0e1230c42898eb307de0f3c5ffc33305822fce1648670945701b400f8741068e0abc0178bd70a262d241f74379938224cc4af81fb0fdd0abe178837917e60abc515859512b738d47288a6d12b6273a589c53d0a3128ae5f9806d05e232f414982af06f23dec486c83905ee0bac0f4860515ce280a41cc4a50d290e8601c80350a410abe5f982af00da265448685b10b6a0bdc58942af80da0bc45f982f707420be441c85b50b62007c515806d05e22fcc17b83a105f220e42da85b1003e0e6c1bc8bff195609c4030838b090215741574cab80221c0c7434bff8b620bac17b8c3107de3acc1388ef9055e336c47f483980da20e465e4bf38e82007a1bcc2eb06f128ae1e58d5886f301b400f874106ba2c841788e5106f216545158e351ef6273c3af8bd70c8a0bdc452853d0fae010449c81c716bb25244af891b166b0ce45874a2b80da007c2da85b10e822c8417b8a2b1627356413882f9108212044fc86710ce61a6c4e08aff9c5a26e2515c06d05ee007c1ae874105e22f5c322853d074201041cd893903c6015c09b83ef079609c41c543ef8b6a3a6a1bcc01f0e820bc44868f7b00da0d7465e874117ae191417b853d00820de41e583ef0436094a1bcc06d05ee0a4c17c8a2b01ca0de4290856b007204dc2058593094a180a515c06700ca04ec02f827b04ee126466e490d803e1d0417b890d00da357c1788cbd065a29247ab490d80da0bdc00f874105e20be465e83a11073164c09b856b06f2120401a47ef9d52391a3d6c90b124625f4574893a817b3b042b540718a6214dc486405b8a32146c6918b34803f261c00f805b0f5a02f401785951626229445388a910b62cdc427897f0d4a01dc4b188ed12fa34b431580710dde1fbc62f85d704e62c2c5168287054e15e410f874e8f5b261c4bf80bd00b6007c0178595162622945ae88670f5a1d145738f590ec91eb63a286d10ecb38644c040779dc6263403b8d2c89770d84550401f8e8a016c05e802f0b2a20e43b28cab017a00bc2ca805b1072007c3b2804109762bfc17683570e061eb449c81c7130e25f44bb897f0dde18ac5158857147a2c4e5ee89629457175c51585f70ce6104c791476596261d925c9c64506ae2a6200fc83900b602f40178595003e1d9610e8e51130e25dc47288a9109e229c59b83d512fe242c2998a35033a2ffc4c086310eca09cc59f8287054e1d3a00fc0bd162600bc10e805b1ca2165457f8a41130e25dc4bf862905fa1a944be86ef0bae258c46c894f17ba23b45f88d0d114a34b433e885b03fa007c5164b138c8a238a41cc0bd005e12ec02d859500da14f41b08aa117ae18a441c8e7b1c860f54589898d132239544b24b1387aa2d9c3484839843a394457f82fd05da2c4c4e189971376175c3778b931096216c40880191ac210dc28e888b01b220e25c9c5311616174c2b68199172627bc38c80b11c952e4e04d8f22962718a44b1897712fe23644a78c8112fa2f74476841f1b1e07542eb86ef114a07f433e8bf110b6007c2fb4aff930e2bfc4b1897712fe25f449d88ed0f0f14c43c3405b8e8a016c05e82e9198d0f9e324870884170bd4722405b8696016c03680bd005e16d42d883e70a7a144c020820b0c8a32aa105cacf0416355c1994acf98d637121f3c34b00b62f5c655405b817a01b45c983e705d2192402d8ace87cf01b405e802f0b6a16c41a58bf30a262c4c19982f305ea0f9c16182cb13da01825f9c34b00da02f45c9802f0b2a1c241748aff12fa261c4b1897f0e1e1bdc31486a50bae1c9c452885b10ce0064307843711163ad25c9c02f0b620ba434088e31df22b9c179855b0c12280c14d825a817b02f43a24a6d8c6218f449647bb84ee0e2a2c7c56b1ada1592264cb670b1d02e62b184c90b0602e2358c5b10b6a003c68a460b9d3a1b0a05ec9770d6202f45b3860b07aa1a465c9897c8c172d9c4e189bb1bf227221e9c1e30c150e9e4bf87a1130102f64bb806d05f20bdc17882eb0d620e9c1e9853d017a2fcc2da807514da3e0468985951ca21cc4381856d140215743028a19038e0ef4348894b1386258449a891d0c621eea5f9ccbd0b061c0c6188e95085a15ac2058ec08f7707ec3dd469183921a421e9c06d0d620e9c17582f105ee0be45f985950b620f4c17c82f7150e0bc417587310bc604dc2b48b65186218a44c3894f12fe248c4c081fb167d0f4e1d3806d05f20bdc54382eb05e22fcc7c085950d6215b42c18a0107a61574133838b077a39440e48691130d1cc6398871d08ea36ba5f9ca870a32146c5f9840b081e037461885630ad616145d481a90e0a38221d3c06d05f20bc417586451ab614f405e8d911b6632f42da80751c4a178c1d38cf09c4b180c38e84271b5d36ce2c28a010bc62c526c8c0410c8a0be417b803700c2358e3838dc49ab7191417c82f705e22f5c5438361017a2fcc2da807501ca147420586031a27178c38c871719e12fce28c851b081e2cd6448856a963f0afc1294a71894610d2358c9850d6229b617c82f710a1235617b82f9150e1ac624086b113de1c5c41446b1990e1ac458042af963e23542b44201855e3b62036c2011b6601b2100c06d0e7e01b43a08201132a) (q (ReplayFast.packedGroup 6 0x346c19689f8874300bc0f6856b09020be402f82678742099a163c0b9005e0b2c16387f7027600bc2b5840f1a410b1e09d82c685972e3c53d8a1d0c410b1e017856b09020ac617c803883db02e401782f703d90abe16586c685431c2c32a8d6516a907b617c81ed05e20e142b2856b0b0a0abc7a1840f05420b2c1638626855f0e0c3a08b011b2a017c62741ed807207b41c285850ad62c0420787f6807300dc01c862283db158c2b2813b171e103c01c40bd97a60e2a05cc02f05f202f405c8067089a1464290853d05e2039205cc2f7017102fe6b089b4817300bc05c8741017a0be405f81ed1abe2c6465e41ed85f200bc41e832d1a360bdc1d040bf85f218fc17b82b11bb2159405f87f6817b00bc05c874105f202f40f682af198e3dea1fbc44913cd0abe03482930c7e31ac15788390c0a180c0dd84a104ee0fda157c6b505ee29a4224889283db07b401780b90e8202f413dc29310723dec31f86030fee102c69041ed817a00bc05c874105f2132405f832d15cd02fe31f827b11fe04dc66d86650ad502f605c80bd18fe0abc017863f18f6158a05ec0b9141e00bc2b18565027602f475d8f4d0e821d8c20787f70f5a18fc0f6868f1ecd02f62b2813b01721d045078433005d02e601780bd017e33c405c82f9065a357c6888bc9179d344601780bf01720be405e8d5f19e20cb441e8bcf85ee2c661498f431bb2104424c859319b6394c13b483d85f213245988011001e0e8205cc02f017e33c405e80b90b0608041788b1905ee34841588dd9107a2f3c3fb4cf1941e32f62b282b185e20bdc6ec8ec0817f02fc05e802f197a331c7bd80b9805e331c03480670b0610d417b82f91a423b5422482b10171331e5e48201065932f605f8cbd00d2019c1588562997b02fc0178c7f1a4132ae4cb894b126a24743c089ba98ff283c68d82f700c509ee17c84c916620044007803904f52b9e598801104cd1fde311861f05921b1a05fc0bf0e891eb6321820d0c4510ce68d826684f7375c2194267889e10cc35b8d58817f1fdc100802f1a420bdc2c28583163202f457382eb017e0bc4011843504ce2f3c207827b0ad6019470781a90e0604543d64bcf94020804208855f14320a863638bbe84cf1fdc100802f1402348405e8ae703da160c6d78cc704f632ac13382bb0e2e0a8257fc69f1321286e4dd85d9179d1fde3fb8ae7017a008c507802f05e2159450d82eb0e0604dc7078705017e04643d6c7ad12ed08062c18daf140216144f7826d04012abe4bb8979130e24ec4a7890b0b422aba50dc5630aca31fc69047f78fee286c344871c95cf00bc32180bd15fe161417b82f915ce2c0465e8cc79402103c2af861f14321b1a65ec02f0c8609ec1068cab8c421a6c641c9770d2325f44c085d90d2128ee2ec8a3a960327bc5804aff8c86283c57f85630aca31fe207813b171f188c6aa861e95ff190c2278a1f15cd02f6017863f15fe0bc417b82f907423764311861f017a2ac410684c109021b1a57fc745005e18fc57f8c6b00d22e3c6394c7b898212f430f4c7385e2342a635c621098a188a5c7cacd1b66283c2b28563026e11fc74a86c495ff00bc31f8aff171e00bc31f858314020bc4289842d1d222ac25c7ca0f0aca04dc2f186050c0638947488f1d0c452bfe017863f159a36cc5078ae70ec61a347124ae7889e00dc3114aad8bbe195a515c475094d28464bc894f1216133c634492b955a24ac4d949d3934626544dc89491266246c267878092b70a740f7490d8192242a3c3c01718611ce613688ff0cdd1b1628986030936015a2fec0550936280a2e7c3d50e51144e303829d0c05132619583ef85f20bdc02f432b80ca019c6b5406d86c22f5a017c2070e7e0fbc03682070b6600bc39d832b13a626e45b38995138237e44e3432b80da081c2d9802f0e76144c1f7832b07b2320c5c78e630d361322289c067142237cc36244c989922bfc4ca43ef80da081c2d9802f0e760bdc1788cbd05260fbc28985fd0b9e377419545fd80da081c2d9802f0e7632f4149890c8b9f31fc1c28a6e8a271cec641890c87df01b410385b3005e0bc417b873b0c8a12ec02d804107de144c034821b1ac5144e2d9832b07b22e3c6aa82bf1a210fbe17b80671bba1ce2103c3ef003e081c157c7411ef5081e15783ef00da00bc2da85b10b2a007c3a089cf0a2639444ad88e506ba2f5c32288a50a7a1f5c0208b93132a2d740e38251040e24e2289c01f0e8201b4157802f0b6a16c428982e91d5d144e1a38bd70c8a14f4289804116923ccc6358f9087df007c3a083ef055e17f417682ef0b9d17f61f7801f0e8228ac1578949132a395c4e089cf12e626e45fd878687df01b4515801f0e820abc01785b50b6231ec663835305da0bbc1f78ae71ce623fc2fe83ab063605ac77a848100c232aa1f7c06d003e0abc0178741145631ec6638c7305de0bb41a985b10e1214441f780610902222c77c84270c0236ec18d83031de931ce1a98aa115ce31cc7394cc79ca23ab263dc01f0e820abc017806d06ba2f5c322853d00822e4c63d82df04a607c472889c1139e25244af891b157a397c5fd8339193d31ee2da85b107d63e04007800d113128ae00f8741055e28ac17a82f30b9f210424085cf065a0f845ffc05300a21a62515c01f068e1d0403682af005e16d42d882e91d86) (ReplayFast.packedGroup 6 0x133c6388d2b18d21e8c066819f0bce27ca25bc9930a62279c4e68ebf0b2a271457788a9109e229c59b88a30fe222943eb869f12ba273447c88c71616174c36782870ada15e43398c530e3a386c3d3838d075a25c44a38b8d1a7a05cc0cf41558b2a27144e584e10afe304468986290a46279c4e68595138a2bbc454884f114e2cdc4518871114a1f8c34f88f9118e152431889bf0b9a174c0aa877d0da634842e189a10a8a3c0c0768d2b096e067c16982a50f4e1dc424686589a5705c41e380cf0b8e0c9c26181f10c4934864f385b10a221fda25bc8e70b2a279c4d0854501da01bc254843b0b8e12dc23180f89a27148c6894c118afe279c11280d11822380c70d815f0bc5344e27089e7139a2bbc454884f114e2cdc34f88f9118e152468985cc9a2b0eb452582eb1c0e36cc62d8ef482eb05dc0ba83229a271b3c2e981550efb19dc33c877c9a2326dc4e289e7139a3afc2ca8ab9167133c633a86ce99d3148c44d8d03128d33964cb841f1375331e2ec86751c3a2bba65ec9e70e8d19464ca86290c7e395c7318acf0ca226e263fc641119931ce20984ec980b0a4c1f48ae08f3f35844d946a78d4e30120e0c1c1042d04b63a487510ede1e7c12e838f025a0dca633c29104ed31961758946983b04dc2f14c0583fe34aa5e9c6a318092f3e1078dea978f08246354bc5883627f25d4c99316c3107c4db4b55886e35822d1cd6112f900262d1800895f71c4c2ec8afa95e719ac6ca871715e52d2e31f8b8e805b00b45b04b1f8e06370a58cc64308592c4e340813f13a61822580c78b12f92b9e3a5899a822b1d8c08a458f8b1e15aa571c08d196d196e10d824c8b1f12f4207858e8cb3196432d4acf938e17644dc4a9b96f21c72545c1e718c90a36146856494f305a450d4a7785c22f1a512c1dd0c09288e0ae81129437178c02b871d05361812508c0b5063504e609c858e8cb31b9c32c4a0f98f62d94301846f0d89279e6d38f1a93b3369c78c49d38bf6026a4dac3f70021269617b8cb6856310a417b82b09283068c5a548d5841a1892469c6370d9d214e207861e907b15fc4c247ff841e37123ddc53f00d91d8e0d481651b3d1cc65648da51bf51af65678d55163d0b6e13482db059916e60548500814714fc68180b506b2028c29f835913b2026c38445b7865219c22d9c68f013510ce45d86ce885b1adc67243a1889e2e3a1bdca27186207a402a842c857331ec2078b8e84f700bc1bd809a84cf112c5898b4c847b26044be8c7d0bb20a820f6ca1112ed03ae33986031cc502fe35b8670817b15ac2b181631db502e6017804b017216e41ed873f1bfe1cec17b813b07b616e403282eb0aca0e8414987ba817302f417880b8817b1cfc02540b985f2012c05c85b301d600bc05e8643004618fc39d87030e0a0bac05f40bd85ee0be402580b90b6e00bc05e8039171e0bac0088a25081618841068c30817b012c39d804b017216cc07585b7005e08f435f83d900c2187c2078621058a0bac1068023017a07b44e940bd817a15a20f6c137175207b44fd8c66847b004401c40b985f202e417b802f0c7e0be4017804b047a099c0088d4f10a60ae434d86b314761ffa133c04b005e018c1fb873b1abd08f61ec8d7681730bdc05c41ed826e2ea40d48114817f39144e940b9809600bc01c80b9059635dc00840b98d7a112430f404b817202fc0f682f7005e012c3a085b5047a18fc17c89b511a508f605c804b017e0bc40ca81ed05ee0bac0c481930b6a00bc13382f911a6120407c823d0816181c3018c3111fe089c1ae8cdb07fa198c5e2423d8e82188c558841106ba109c5eb839b0b26150c1fe816b047a044a133c0b9017e16d4025874100ce165413d8437089e103c07c856d04cd09ee05f81ed05ee39fc240883d0821099e59089b91346358453c8b4083db00bc025874104ce02fc0178d2100961d0403387f7081e09ec07c40bf817e00bc4a0843303da003a219c02f0172012c05f87410e6225046ac89410c8610cc7a9473180be2e3c2e3844b0a22343a05fc04b0e8200bc13380be8abb325c65540bf85ee00bc05c805f05f2224a02fc4c3098e187a025c2f7005e1d1417c87630172165417582f10aba01942da813b032a017c5c487310d8e02fc5df86290c8618fc21b840f1e8203e42b685831b5e2cbc12b804b132e286c4e44731840229da05fc74505e202e43b1855d0b6a2e2401782f900be01942ca86c70fee188421b840f042e3d0407c8db30ada160c6d78b2f04ae012c4d28c971839012e7a087310dd21c2c4cf80bf00961422398cf6512fa2294451881110e202fc34f8a20817f02fc4c845618c6e26ea2aec02f05f202e4449855d0b8e1c0c46a455d805e02e417c88931e863aec2e38dd919d2394c2ae8a19071628044f38dae8abb00bc17c855d0ac21cc4208837b89460dea4f3c4750ad126d624080f9065a19a404d86171115250635b82710ce2120454548938b8e37645c7483d969e03e215dc2bf05761882162c2c1058a18823b1c0b9005e01a47a984c3098e187c3218c72899325044cd895715c6244a219c2f1042d0e1e1c3899487432f4c2b243878a4a268a133c63f1ef507b623f86b5144502e617b80b904ce07b2163c4490821099e17c8a9b00c507b617b81ed005e0b1c31f8f7b005e18fc0f680b9074204ec09e838704ce))) (q (ReplayFast.packedGroup 6 0x27b26c8c50109422dba0beca2d02fa26ba28bc51703262e3a6c2c05f171e064c28e4d5f8b362c2a06cc2e905da11446ec80d8960714e41ac87b3016a357c08c811d0e822c0a286ca690a1a188a6bbcd170896190417a82f3007135b61a58bd69ad710a428182270c1125862d089e712c135965b785011ac710ac2c84a8785de0bb41758a87085225a466144cb8a7233ac27f8801099607e42da85189abf14fc3d980a31bda340c25085909a8701442c84cf7919e244a678c9cf0b3626ba65ecd7d0cd132ee37c8d42992f22943f184cc941710dc5054b958b422a0c5198158968716a40ac4ac593ce325a4e1c9c3197a26224ccca7d12c522ce4598998945b107c4dc49fb816e13fa4e1ccbd172926f653e83209357128402b44cb9002132c03381f892ab362c4e78abd0e4d0f4e2cd895481b3064c28c40338a721cec01984bb148203641e989ab0b0e15fc29c89bd00be17140c9851d089610bc280808d1bbd26f629c8db51452112c048842f1bbd26ae1e98033097614e4384834b148233ac5b78455081610bc029896f811a009248ec8ef114a1f8c4a786fb06420efc4b148ef9eca1df637d894e88ab147428c819311dd0f4e01984bb0e7614e4384834b01b20104520874107a610ac214845516de1df4514851d098624740f181db00ae02b4543491d885204fc3028c5b0bc61a3456280ad0b8a2a1c127806505c91df674681f903b62f1c1048065027e1b1c6f540d98a7200cc384834b097603641e9880108aa2dbc2dcc9b103f111565bd871716290f4e0198ceb16f61c5c1e940d9806612ec29c8a410e120d2c06c43a79716258a06cc539011228b440040338e821cec29c86450e0a190c0198cdf01b2037c61e8b171002130c447822513f617140cd83e504860cca06cc7410a7203645bd8ceb16de02cc05480570946109454382f71535036639d8e510c521d0429c85b90a3a146406c80dd0b2a1df422a83d5074e229c59b890992fa3b3c36744559376270c4a586f108a91df602889ef0efa026c112477d80a227bc2e284bf19ee1df222ac5d7139225bc33a86cf10fe221442d8867109e237c307841308aa182e2b68cea8b73015439d8e510c521d0429c84371a461e4c2dc8ceb044a1c5c3058ed916ce24244dd89c3139225bc307867510c524267288b6707aa25f4484891d0e161c344d5491d81e61c9a484c8a5114e219c59b860f19e226f2305c0550f2633ac38b85391a4610dc39d86290e82261c3be89631302182c4bf477d96d23bdc54340338c8619143a0873b0a7232ec6758089044a15b438b82eb05d200cc514851d0b2a235c21b8d230cd239ec3be8d5f130d1df648e89151226242453e8b42806732ec6758b7b0c8614e4044870503c20ba402082ed05d6089444786450c521d0439d845100ca064c10d8db5049610dc0198b670efa247448a8909122e182e53e860a8efb39ec728856d130e0f546af877d17162294433860f0b3626a26afcd2711d132ee3218645100228b417486431002191451680e1197636d43c980530b0e00945b74cbb8a7219141948ac50c86200451680e308261c1431487410e76165446b85c500d232ec27f856d0b0e1c5c21789e11abe26ec4e1891d1296272462186f10cea212c42d8b5a9abf26044bf897d12761bdc3788cc69a4f22a44278c4286131bc41844cbb81c20104012805300a210bc172801703de0cbc1254ac581a215fc65d48018a7220045144a2d8a7223bc4d8c067032624062658db491df07e407284ff002a161c21740898a02377c044801514523a1428e48cf81921c042968c9a8b7314fc2dc403b80762732114c67b1a4d00ee1148ce51376158442d89970de22044412890111de233c4d88461138600ec6428a2d0cf619f43758db9158a13c201dc03b0de2209442d890111de233c0e381d10396074c49a888312c2357c2f886eb1b7213c456d8ac49abf1f5c412890111de233c339867b139e1dd42b68c530e3a1da41c68d3d007d26c64cb86f1104a216c48088ef119e18342eb8b5b1b2e00bc516867b1362072c2b78774934b0be44d2443d886e29a221cc439087a2792140c2811325356e4d7856f132935662f388329aaf103c6a8cc7b09092fce64e8bf29a9f064c6884d2b8942163257dce7d132626dc4d08e2112e227142678afa9a2b094c12882e103dd344e5428d1707a22872688c9e70b8d334e1ad80b101f631c265ec4d1099e2662638cdbb1d02015a634c20d05be094a608c06900ca0b7c1298a7b07f92b866dd8df100ad27ce02e850a91271eec01187b3816e0d6429f8da10239007e00f863f0c0e3bb40ef82ef05d236fc558840f07ee0a0e2b180f9112506c60d882a70506080c3d982d891631a0447188b1098a185c3648d231e0d22c6334866b081e348c75986410c1237f44434803838631ac31086b70cc203e400740358a3214742dd85bd012200d440186bb116125a647f860903ce077c6c3849900ad1df62bf859b12d112de7588ae082ab279c75f8cbd1a2225744e58155132614c425b89e71d7e2574314899313ce27342ca89c515de22a442788a50c6218f458589bf1262174c2b68579159a27cc3be8d15128d27ce4f385b50b62224c66982cb058a0aec00a8093041a0b342b48c5b0d8a014c770477d8de627344e2870b18ee20bc3f188e7118e16542e189a11e06) (q (ReplayFast.packedGroup 6 0x36641f4803914e208fc16f8247046a0914310862318d6044c08e869b0d660ba40068f270a4614545c4817c847f0bbc11f423b8c3e08ec31342c3858602fc006423f869e0ff4744823e858736041618243879a003211fc84105d60ba41f084111b023764338869b143a1acc0c88b89022e148c0becd8b1cae273c6ad8bd90e4e2654452882502f904260298051075602c4703869881170d3c1d6808b021227bc34481a501620c6c74482e905d60bbc420873d0e2e05bc11f83fd19fa06341f58145090202fa11fc2df048e091434b818b022504261a7808b0e820eb401c873d0212366418d8e071d120ba46e78a7105de27d4208823f1bb209242a08c151c81042639e808b0e8200e405880a705da0ba408485e314e208fe11f8f411d7e0bac16381d8847f37640ecc61f1daa1fda084c039011602c42f18a71014e0bb4420873d069e1d040ec81091bb2104424d8c7119a6042c28e4109811600e431480b10bc629c439e8741014e0bb442082e91d7e39f4084806700d226d45ec89c5139a26dc5d48cc682130c5c01c83ad0e82022c1a7873d0162178c17681d9047e090c00682df07fa04241254243875a022c01c87410e7a02c42f182ed03b208fc1758f4105d23afc03286c7058e189a11fc20d047e250400641d9814e0ba41a782eb19de3b440ec85411e822bcc31382431d2629ea579cebf058f10dc57d41d99bb2189c4fb8a7a834327344d08c17135903663108c6b0d8d022e3a080390a8e022c055c2ef01b20bb4753408b85d21cf43a0808b1186393a045c0ab0e2e1cf43a083ad00720d3c0d0831b0116159465a81548343190414e81d904761c5c0d085631b9e1204332866115e632da0d0c5c302aa3d4c177800d1082120407c40ab8e7a0b1c05582ed05d20bbc4fa8dd90fee019c02f8b4c815727bc38b81a101561a04343803905da32dc6ec861f0cc210d42084a4d97be1c9a4fbc19516d5068621689ef075a0d3c18d8e8905d60bbc65b8dd90d2e188c0d082351ca90b1e38b873d0e820eb401c8f15058e27bc21689f71d120ba417582ef196e1a5c0d0816f02622e724fbc0390e820b1c39e8f150e2e0d3c17582e9062e32d45ce4697801a0ae452642c7858e1cf43a08039069e1a5c52582eb05d20bbc4fb8e910fed27de78a806718f6017c6b38b9c8d2f2e145be8692858f1cf4251849b0d0e1a5c16389f48d2f00e424d873d0e2e1a5a4fac2ed05de3d0a34bc2e90e823c541a7804118d2003417580f917390c0e6bd89ca80c7190c4e54061914a2a8a01cc34f05da0bbc03080391b36018c181842909461a5c57080b5062e3992181c06300c2366c525868e80c701846cd82ef05da00e41a7874100c6292c5c289f50d262b8414e80b5060527d624d84a519250c0e554869280c70d3c21484a3170a1a4c570829d016a3992030c2e905d60d3c17e86430c820184251879300c627d45c28ae115a202d418184f90e7a11546748b9c93eb37e46aa40638c82128c217868f19fe22846aa8619016a01044fa40618c860bbc17689f700aa126c2528503016a0c5c0208c931ce61044238806300c20032739c6410d1e0d3c30d861704960b7c6704c9385de0bb465b84111bb20b724fbc6410c860bbc17482eb05da0d3c6dd8e730d1e2e143498cb715c20b8405a804113ea186c208873d1cf6121c0aa8c9305ba27dc2b24e7b80ce3b440d383fc9ce7190c6aa80b713de272a727c2eb173b273448c89ad12ba25c44d085a909ae2e7446e4d9b9aaa0c5c17680b713de02d4057834f007239946cd8e4e9ce3198430f4e658946393e02b8aa980822aa26cdc42d00aa126c67084110c3a01041284d559c9e10b46aa8d9b1cbb0d3c6cc88950d313556727834f1b321a044f78b1116f60c6c74482eb05de32dc6628503081616dc31186b5046a35540d08e5582de06341fe4e4f869e36647278e551cba1cf44f78b1116f60ba418d816f05d6091c1fe818d07d5393e320834f1b321adc1068e4f1b321a1c5bd86270f26140a72ac6411caa003435a8e5d16223a2417582ef196e11f457c4e5d8c820d3c6cc8e4f87d2393c34c4e55869e36640d089ef15c20fa4727c4a30a05391e098856898331bbc60c4a6f8b5226ba0b1ca6f08fe16c42b181630d6a2f2444489ef07d1390e487892713121e044cd4e3b937218e44994e39802e01542518d869c233bd470885689c5f06ec10b4e2d994628cc6524db78e1e2a5e4f389868b7b327433845bb8b7a16ec00641799ada148c38f8645041e345c5e78c6b086e1a6c17882f505e605e46db8dd9081e25e437c8e2d12f6333c2d48a969c5b0a0c38b87449c5736947154db785d224ec0bc82f312c61914302860303c6102c214840d1b0e345c4bb802f130225fc379897b0d5a177c37b84d10b3636da15ac727056a1caa712c42f0a0138762df8ebc9bf7128c27e49fb93f627ba6fcc0b713dd37ce31586108d8313f427f84a30d811cbe3778c248e5b1cbc370872c9bdb208c5854ddd8dde37466e88b0a9baf1bbc2b78c431ba3208c57a4bab97562632594cb2909d5172638885c891f71a0447d4dc385320b92100c20116bf27bc38e42d18ade134416846158dfa2d7c30a4c178df232942d48c168023135c38685a91665003e0e8804e801b003c008800d108332dc4204dbf80a209b46ca4da189fa156c2084d9f9b9a) (ReplayFast.packedGroup 6 0x1acc6cc869482130bac63f8a4b09460d5c1748bf70e7e00dc44a810919de042c6384b5981e62c8405389a30dbe149c6f289e7139e012c4b98df907a624a436c8e3105d2257c2868b5911b937961e98b2101e6029c4d185271bf224a436f86d9135e356c2cb8b57109620bc284843705d214326c1cb9312652b7e2cb8d82814f03cc0538984872b279c3a2422186ae079463f825505322b7a053cb2101e637e454a891b0a6a1b6436d873f139e37fc4e080a71ab633c4621884b108e204451e87270d3629a4110843703ca379405ec63d1265029e0798df90e7e37fc4e080a7072a24ca053c3530e7e012c54a80411252079463f8a4b18d2029c51382211d663c0c05e86c6872b37e439f80f31bfe270449482e9043a0e526ffc60d005e273c59086d90db607b66ad81ec9bf318fc1e9c02f01e62c844e086d90db6261439f8d5b139e07b66788c2081e703cc17481ed0e8224a454a80411bf20f4c68e839515bf079456f43d383da2a543a0873b00820bac471802f17260f4a6fcc35701e607b44948df9072a00ba6fcc1ed01e624a417588e30e760d5c1ca83d3964229b44c383d30ade25ea494c0171f090f4e38f899907a503ce31f802f0e821cec079898687a72c8436e86d90db60f542e788a51152219c427897f161624a458683d2925b109c304492996421b6436d892d1252166c6104dd18f92154a079c0f31ba1376e307897e9ba32c8436c86db12f625fc673c56f184107b617481ec950718444bf41ed8e8207b46d189790dbe1b6459085250b421b6c38f82eb13322a0c452882f0a1210dc1ac86ef166625fc62282ed1aaa14320f6cda30e3e0bac36d8ce70e8226642d08a83114a20bc0f64dcf8d3629a2673c74112f10dc645187f1103e21c406a85531b02339c23383709b8f3df463d82789b471d046cdc73b130d35560f28c7f0bc61c6462b439585de376428643718ee21f543bb87fd0db60e541b881271aa9360636e86db0cf2097432b4d558db61dbc3bb8c030ef61ff412f839506dd354e303840b144d34763468e749a3307c43c34b21964225da67ecd4519d32c8c56e4ce18182305a669c4c71a2132d65918aee99270bac1778d87081a2102612c66f1efa221c6d7803b04b5305617682ef10812f3631f88e3027e1a041758daf0c061c74759803b11912dae32184ba95f7166c2a987c914992bce36e86d915222c146674ae58c7e1b1253cc6d90dba0a8250ec2f910810d261a48dda9367005c60448d58bd6193c46a89b305fa180c21589cf131615fc0688a7904b526ce4d986030c0a10ac21481e303b6015c42080ad09fe16244e749b38bd6193c46a498b8c0618147be888712ab09e4260866a91ab2b944e748bf856230c23c3cc6b0c463024748878688331d3420c8770913f0d744e546ed8dda0c82440c66b098219ba3a5c6b517991d0e33586710936120a0b6c0b302da13fa353c44d00be36d22c5c5b10b6a144435e88d50019150660d87da8a2f175c268870d0dee1e8a238c9b30dde145a1f4c6ff0d4d0b7e3a082eb12910176175893a80770bac16f893b01720b7c4bd80b90ada162c16f871708e200ec39d898701e61bcc2688ded00e20fa427586451a3900ee238805d0172162c39d82df0ada0d8429e8bd717ee00ec0798986807702e42a0803b10962c2a2a0c97b0de61c340e485170dee3ce228bcdd1136511c616f897680bb0b7c175893b0172162c39d8bd90ada11c4178805d0a2e26244cb889f1a89145e32180b90b161cec5c48bd90e2e0b7c2b689790de62d04425884710b6209451e874b16ee2bbc6d1405d8172162c39d82df0ada01745ec851680bb2f6402e898e8a2f25e46c1897e8a2b1a94667447185be25dc05c82df12f602e42b6858b0e762f641ec82df12f2207c52380b90ada0b7c2c5873b13861bcc5ec871705d62ddc209898713021c342a984631db20bdc501841f12f90fa64be83e91bae25ea1f4cdd112210f6e6f68ac287b32124585439787b60f64006405d931626244e18f4116ae01744f443039102173216fc0b90e82162a166c0ad10810b1e4aa89c0858700bc4e5429d9b8a019435e4211801a084413786b70599091e28e85170a310836302860303ce10ac02b41eb853a07aa0bec05f171d047635985bd1aa502ee03486b51a3100de01b864305da029c08e82eb0175047624d8d7d1ce102ee01b82ed069e190c38480390176128c17788410822112c2a140bb806e0bb4053808b00720d3c72e80951ab6190c3848523163219cc1778af9062e02ec34d80510d32292c209804104aa0b3c4ca84ed104e2cdc36940a78c861cfc58c808b0072012c17788410d2e120407c84a51b8e397201bc08b0072042447f80371b76089c1cb849b014e190c25d83e11cae26544d189b9184a26ba053c08b1395018e01088be806f0474053803705da210201bc11d062e00dc08e808b069e018c30b861d04a2043452089ca80c7022c1818037081e005c10682eb15f100de08e80a70072022c08488ff14e2018c35a862704122e5c01b4063811605f4031861e82fb00e4045810911fe29c433086b7001a1044238411d869e0c6c08e81a302fa08ec11fc6b50d6e00320bec11d03460d3c045810915c2126c6cc817d00d21ad4670417d9d1200341618b190e8637fc68882ef1bb104761a7808b02122b8424d831b11fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc38189791dea242c6a28463114a228c408886710e23a944e88cfb12fa181c5398b05011a06fc0bc82fa83b315fc4f382eb0e8226044c38a5705f225e46a288a510ce25a411288b70a7e1c0c3bc80251d4a15a402982f71aae07624b4c57f0e8226044f3898714ae25e42d0881b05d624ec2098e03026e25a44d2897c94af15fc3a0898105d624ec019853919d62dbc4918aad012a02cc4b482f112fa253c37881d114ae1e2a556c57f1b9526963788637198d24464f38e350e8224424b4c42b0bc636c2488c9810e16261a46bc92317722602464c2d5178a318a45dc8bb0be521be485893b067a248a35dc9771586242a35cc6b90d760032072c2370d0217f431f80e5005e21bc39d870311621fce3408d2311f61fcc33448b18a3214740c988d70b8a12fc334486f81ca17f4175873b0e0622c417487ad8a3214741778ce281cb17f431f86810a721cec0728ceb0112223c175896881cb18fc21488010122332c17981c501ca19bc3358065192117f63408237027e17f43d685390e120c3c0df8ae3134a03444c547ad8d02180c09f88e31d660bac46445fd8d02180c09f8429084e103447182eb184908de0198645097608dc43780410bfa250c340813f0c06109c2068c248bfb00cc3a089770c8a12ec0198741046e00bc020894313021eb449d8aad0bfa2442556c96b12f51eb60198741046e00bc4bd87410f59250e1748b9290df21bc48ac2f305ea2102437c741129e191425d8741046e245450f886f006600bc4a181c7144d287e6ba893a9287242c49d82d112f5245632284bb00822e4a437c0330e8225da2fec033005e13442b787110bfa21446cd48458b361e823d6c56f1b36166c6f645fd922a26a46f18942893b263c5568990846f00cc11b82f9093a2b34420449d846e1cec17580330c8a00ec25d80170896187c17886230f5a21145e68681084e12742fe84a6908b2d643638067169908de3a08645097600cc11b862314d21eb468b8a1f0082238c1108b590a422da4128c091108108de01986450976112c51381c703ca08dc2268b3b00820a7419a834b11c63bac3e98a3d0d3626044f3886e846f00cc322844b144e2b34420820f0c3a08dc3a08bd7108a1cec17c894f04a2261c4b188a318fa27aa5accde91e052c164bf85eb188a248c01e863d18c6117c20984370c0e351c618486f930e253c37d8aef074e166c025897a84a314f44858977148e0944017897f12f625ac49d82eb12c636dc39d856f130e21462cd858b8dee3082128ca470a7a242c4bb80a70c1a09442c5897b12d615bc49d8af512fa3114494877d85d20bbc6ec8d928b17094449180a713ce012c4c38963160a0bb4179877d04090946523853d0082242c2c5825112f5162e3218977014e25ac2b7893b15ea08844be42518c861e6c29e804112ee094411083571ade0ba41778ec70b1637644288ec114b109464f389870096190c4bb853d0082242c49d809d04a221bc6d9817911c60bec69080930ac921be32189770f36291c29e8041121625f47638bf502c610b4383856d001a162c43742518c8608240df870704a12c164f3804b12c608744bb860d148e14f44858523014e2c1449d820515d20274372897d188a13c42098c30960b0ba41778dd90e06364a4eec4671b55206e4c386f912f11e0621d84568ddb0efc37645ab935213444c744ad934e13444c644558a32147422a819303f214021ecce43127d0dc6485893b0f0225da180c5690aca12fc5b4848484c7190c4ee400b895a098c3e1881b00b216ac0054281860213c2053cb210de6029c4a382e9014e272c1408e7d06e21a2c30480a71cfa272c1b8805316b22c84379894707b20eb414089d316090dc605389cb16421bcc4a383d9075a0a0473e837104b62c4c57d858c86e32c8405386f3128e0bac4b882ef12ba272c1ec8e7d0dba1b644e28bc30ce6178c632873d1732273434f83bf06e20a844d6846302aa04c46b34c65814e2f0c38b89ca86e31a7c1b84bc3814e272c1ec873d16b20f6459086f3014e251c4e58e7d139a1a7c1b889ad1c7a026c7764b59814e272c59086f3128e0f641408b591cf92e6605389c513960f6439e89cd0d3e257436e86d912e20dc41df89ad054205545cc4b59827e271449486050ce6178c17788410c0e102c1748b59178624c262bc69f03a92d661d6845b00822d625e1c95d043a18f46c989bf0d3a218c4024b59869e0ba454c808b0c092c162f186091a561c7257dc0510d021e541768c9288b70d5462b43d9814e260a140c0a713963c6422d80a71cfa2c84379894713961b7c36d89cd15f61a7c4e2868103563df44d6828108c6166c2a9881f07b12bee0538b21139a116c3798947139639f436f86d90db62c144e2868103563df44d6828108c62bea582c64f014e2c844e6845b12e21bcc4a38e7d03ce272c36e86d9160a0eb41b882e9135a25740aa8a01077e158c38e84630ce60a82582c0a70e8d2bf619d8ca086e3029c590897111ce231c47c86f30dbe1b6436d85490ade166c1b88a4c88b7029c59086f318c9029e0538e570e82029c59086ef12f9029e0538ec316421bcc22d484597862f321e9c0c906762bdc57e84cc821b21146a24109960a2c32079c4371b9d029e0798df9014e0f4c5ac835703ca2fdc63f8a4b144e128c205861f0a8604241108745021a) (ReplayFast.packedGroup 6 0x36944f3868111fe01a44e582e70996259e4e78e3113822af44a6c9a312ce34244a644cb8a72383426582f31df526ee09a8840929712042148e2a91ab23544a54997933e02e447f81370d0a265a4cfc6811395265e6d2856912cb12044b0c2f71439254e444811c92a3190404588cc8417037c1a6820a926b02cc2c084fe925f008c5818bd08c5f164424c84a50cd22814458400f8bae0cdc317800e90c70ed403948538a7e007c2bf80d101662d7a17cc1d11929099e29e835f0e12298c3a0856105720be417b8d0f1bb2099c28e87331b42394c04d8d9f0d1d1df62fe801e8ac314f44ef833185ea15820becdc907a2188c0be8331191d0eae1d583fc8ac30bcc6ec42bd832a0b2a14cc53d00da00bc15c80e702c62c64006416180661212012c01f13ce273c017870913a6007c4f3874517ae0584314802505e20af47bf85950d6202241e78de103e21fba012c02f13a613f4280888f13ce39441ea802f1b4a18a400f89110ac20a64434829b052e229c3af87290b2a0ef415e82f91d061df4012429993ce39441ea89d30c5200bc00f89110ac221a4453875f0e5216541de82bd05f20e64012860905323a0c3bec0fb145238a22b0c01f1d890586017870913a613f46d289e70c5205840f383d505d20bac3048e51057a19cc2ca8b2511c9058600f8160847702d455240e781ce08ec0ae42358f4208d4361423b803e398c11d89b8890b14e4384839586ba1d1211dc01f13ce273c7548911072a08ec7184395938218ac7478b250ebd08ee00f89c10c56279c4e78e8f0b2a36d421b886310a908d62ca84371b69039e0ae801f13ce190c1ec848500820e541ab8d6f0d1e1d14634823504aa0bbc0f08da513ce210407385610a06102c2b18f03047515866d280b709f2015c1fb8079145508d64f382e107ea369406c8235063627d40738e10872b05741ec8485008214e4321839506ba1574107864302ba12141ec8041072a0d7400f89e70ac209540e389cf0a72279c5c4801f1d3e398c4e389b9159e38c431b8aea8ac30574242853913ce2e2400f8e63059e273c4e389b91c6218dc5d0455d936634520ecc6430696076225eca1f129d126e4b08952827304e42b58e951bbd12165fb835d072b007c1ca43d98a7e0c061b08bf6857314f406e8cac83df190c1a582f3008207664418a55052e07ba0b0c9e7139d04e600a80670271057600f89e71ef5039e4f384750571012e176877c803f039c00f85830b0a28040ec802f13ce012c31f868d0c0628940ae805f0fee102c014415d93ce05742058edb0fed05766a88841012615aa073c741152e07643a08160811f07247b2401f83b200bc4f3801f05e6023c01182f50c86083c420826318d6103c141408f803e0ba400f81d9005e0bcc4f3804b05ea023c3a080e70ac6017c14140e789360ae2047c01f03b200bc17982f51082023c180834d13ce012c13d83f70e0639146a7856502ba039a180c34d005e14f45b580df04170ba4011820a803f023c0ec802f13ce012c00f8b6b060218fc54a8b69144e06fc1bd430193ce0764025808f003e1d040178b6b06022acc1ec8ec71756214c4b243d99332215c51e8987090a1bec61643018e82260200fc1d913ce012c4888b890e82266400f8301097a38dc1ec88a510b61584267855d133d15865d5898d0c6e214a2aec4cf15cd12f60ec801f1222279c02583010e8226044be89991712029c2ec8bef07b112164ab8f6f12a10c065c489c9158a121200fc08f03b200bc00f874106c2279c0258d55125e0bec049856909360c02242c0a70ac2121200fc74113ce2e240ec802f0096029c00f81610c7e258c10289291b260bbc6fe840f08920a0a0b0c97702c2260200fc9e7171207640538911139224d4562863d003e12164dd8ce51c15007e4f3804b17123aac017863f003e24a47598d930ac6130c74843d9985a26020b0c69f0d21023e0ec802f02c2023c4f3801513e9023e0b0808f012615a21b8c371124508f61a58bf6811f1d044f381d90096265c0b08015005e118c24d8ee1090a12fc25e8565011e14841ec86430c4a083c4cc8b8913a20e3438e8673047a261a1eccb470aba1b9437c83d893a307644f38aae8937126c54d499782c2076401789e700960bd417780930ad215941808c5b00a62b92429c99712a22bfc0ea416183b200bc429816113a2005c31f81bf144d274631f884101f2158c0be805f08963442497c63f002e37da0b0c853125e2e1438e81610ad126960298b85092924be42981d913ce012c1f0485393ce07640178853057211d44d2871d00961d044fa8b7890a7269438e838d13ce1d040ec802f0096190c31f885313a225f45a3886f128a1b8c4bb8675125d27464d281d9005e279c4e84853934a0764017863f0c8618a44f3874110a6274624a847513e926960ec802f13ce19cc24d82b90c52190c31f8693170a1c145be874110a707644f3804b014e25f45a386e5195625dc20f8f5d0f3621f44918add13010ae615c88531aa10ede225861e857313043638ee100ca0ae218cc16905360c641db496982c2286a0ecc1d90e8215fc4f38981130e31f44b48ad11c0603445b7870312f2351445288a710ce2cdc75289a512fa19d446949a58afe10a42158c091436070c09a8cb692d307643a089e7130e31f44c0857f1222089467588b70a46)) (q (ReplayFast.packedGroup 6 0x258257ac4ff09fa02cc4f78dac95e706ec3c34aad816a2ab249bc5391b6a14740c9893695d7003c4324a6f8d362cea241c66b0cde13042414a5594de268a3d9c69b0f6632f430f47cd8f9a1b523ffca1d14aa0afc3ff4ae789d6104c56f42338466273a56ac09515a906ee30381bb18612b961af831895c720844158ca48f671a7c57189c68b2f165c3d98ae38e8231f23d9c5970e761eca08ac53f02291ece1198597938e261439f8f3c829f14dc2cb8cd7029d08ee1ac853f0f6608ea55ecabd13812b7e31f860295a72c6c4254ad184f62454225888a958b30540258481089609ec20841ef9aee07ba46ac34b041e1d1463488d501b12b0e385869f19f52abe29c863f01112ab6530850094eb29d418d4a978b422a5a552c43f0a5e2ef254dc1fb0d6129d66b58c1494e702dc531c50314c310a460a4a578b122dec2f181e7182a29462148608949301543458d4a822b023408a4a398df608123f2c7e5076524de0fc8f131c49241e0b4838a852b0a541c54905920e241419d89369457102c6184a2783e22cea50fce9f0e3e3d2250ec6431509206e38f893b103600023e6cb23070d1f063e087cc8c17104c3054a058df22eda4fac5b50b6200324f8cb07154527462d78d1e93930f3c1e8800c90f3356c43c40139392062c00949c99e5a062c0a045f58ede08a40e985f4937b1904092499f912a25c2357c6af147107be17481ee92c702b448a84b70c09256617981d892a70f64497494b8a7e34ba48ec5fd0f0d235648a8d1b0902017c07c8d10919306ec0f448c18c7e238a2d6c5ad14e9082e29e820a913b0224214889981c2200244ac9730e82258a28bc5150a2e2292429cf7d0b3d0c6629f8708844b14fc49a801f10a615fc11280d114d627bc18c809b027e0ca2449c0a3005d1a560e58695113911ae2bf846a8f6b112c20841cf8c6e19f40e78c848d4711dc6c346a181320c2a34ac6e90dd6293a32ec7b5040510663788caf0be617c40e58418841b23fc106465989461a520adc6590cba1a8c350815a9083064c6e647138a6a2322096c7130259200e25e891c8e6318ac6ce46519222194217cc6f105f10a0e28282828e0314945ca4697802e1a5a377c5a119751ace31889f08d631bec64f468593ce2922341c5d71be517ee18e89bc8b8f1bec5f845158dee1452299c6b312a5132e37c8a5089271be45a143e98dde2bd2004c70100110676299819c875718ac6cb439596a225821c3c6f9199d0a6631583e882871acc33440af815e2102099c133108103860708840814b029442040a98152210209ec13d1081024e0498840811b0234420407b80f6210200ac0150285050600a8140828b00540a240138026050207ac34f075500d634080ad006a0a64074c03501d2191407a80ad0d0212ec4a489af132a246c4b58821147a3d14163cea919e20b1a115c85914bd00d6074864501ea02b4341822b097614e40448d6d085220040b08ad3006908ae07487bb015a1a04115873f06f50dfe318849286f7273c4e089af1236268c297801081d303a411542fb8e4e3cec75140e98d0223fc07482fb06fe0dec07a80ad068e29b41788387138226bc55e8f6b15e6268a1c3c539111e17ec384437f814e0bec34080e901ea0bc47b5437b8d0203a44e742fb81d202b4340867314da39446c589cf138226bc55e82f58b362c9a177c97b09a225da161cbd50a310a664d18d5b1382265456f89ae81d31a047a24091812203a2141c9e912b103d63408f4501e905f648589230676253a09ac5a912f103d61758681015a362c47f868301ea02dc0be889505d2224c09a40f585d21a0405689cf12e627044ca895f0d4a27ac6ad88a919e203d2103c6a5161904d672889cf138224cc48d8bfb12be2af457e4131939e25cc4af89a312660f4c48d40ad8d0a279c4cb80ad133e04c409a82068263267c056899713ce1a1447f81310c7e04d417782c3045600dc1a98a6305da2104174848119320a0c2a180231182171c0c4816b022508ae4f3817d8d021d1209ac94b182904c660a84811932112c7c080bb9ca602fa056c681139608ac05d8685132e252c48a8da513ce23fc31f82c310060bec09a80ad159213fc706837f0b8d02ee34089cb014e08ac4f38681132e1a1431f82c3017604c417a8f49130a05f41a382f31132376464c85b5169504c605389cf1dce39aa05dc681132e279c11580bb0d0a18fc16188ff1632003409882110a862b342da8c990ad6159451388411cde19840b381c7012235ec0cb81f1077a273c4ca894912be246c5ae83390df62982108c39517ed02ee34089cb017608ac34089970d0a18fc14c82c30596003416282bb017e0844240837a858711fc35a85bd18d50a6605389e705723d2205dc22b13ce1a044cb83df0d0a1a0c67f89cf1396265414c8361159a1c241c38e3113462c6437c80bb001a0b0c5fd8b6906fe1cac2b68c2686ff23fc0988e470aca19841bf8a68817711fc05d42c39a2e10dc1078d7713462e541de834884571a0447f822b058624d429f89ca8457279c340899707be1a1447f86b11b4a252c115852314d613fc27e87311a4602b44e985951186132c42088d51c460bcc78288a50fc62fec5f546b18d020b0a115c6810d0a36944e489cb13a214e4358822a93a327044f3894d939e279c3528e311299272634289971296) (q (ReplayFast.packedGroup 6 0x29c24a842b014e295c28180b70c12079c0ef8057015e129c60384b900f1068e300850283230bac1748bfa8313122c21141858d3619ac09dc597184504e6034834313921e12087c10f027604e42bf801f0aca055617881548273279c07f8744821f2584195848101f236941368ed9053e2cba07fc961002e064409d82eb045e043c17885650b1e15fc07f81a3030a04e429089cb13ce1c0c0738d931c5103fe1e682eb0276043c2b2857d19ba2b24147822f0afe019c2b58b650732258400b819707fa03fc1d1813881ff041c07f8500821f08bc1e682eb12c2005c09d818906ca03e458d84750a0613f414a839b19ba01441478d2f021e0ff21b2c22f05e206241e6813b00ca15fc6d2857d0732337414783fd06ca227c68543a38e0e272a1b2c18907fa279c2da859500ca0d944e58e8301b10d964e5835f168908be1e689610276120407c8d8d1b4a09b466e419187de06444cb819593f2321c1368da4832310a400b8195032204ec175822f052a2b22117c513137a08ba14ac01700ca369413b80f90a062cbc23a8daf02d20e6c1dd41958276019417b81951b4a2b2407c8afd0a060fbc23a848100ae09dc0b48b2e832b2bf417b813b032a0bac2898645045f0864304829f0529065609d8195079a20f42b24191827606545648afd0a2604940ca813b159208bc57e8513137a14041eb83cd05d606440c38365124a15121b2ca5d08962582117c13b07ae0f340ca856515920bac27b84fb0a2608bc4de802306ca3a4a117c13b0aca1604697896083bb0dac1d183a5045e07740f489bd07031c6438d8daf0702180c58d8427027907764b883a3128e08bc0ed893105e20772117c7190b3d08062d2806e83bb08744b882fd13ce08bc3508bef04022fc40ee87468d431a3417b81e8845f167c58985e30e2e055453142018fa60bf410e8a8112e2071c183830b02ae080417b8971038e2fc410e82fd03d209f434681ab045e264a100c971118e0b5c1c987fd0eee0bdc17e821d110e21ec4f389cd03d21a344b089f9138a19dc56e41dd8e3a28040ee821d110e2a044f38ebf12ba16144e68a3d145e30041de838b12c2157c10089c51a8a20144d089bf089628ac04d8410845f257417e821d150225c43db87d3060e0c2c350815707261fec463896107fe18f43a981f3045d300638e858513ce273451e87df185a0ecc4e289bf1792184c1004bf1873a260a5f7c9e7014e272c2bf8e1a97db029c0d589ca97d7279c7104bb18ab2155c5e885730ee52a064988eff12b9299e533830493d31a945408c42935308cc5ec8f39114a20bc4e189791152213c7a08f09148a27a44d44b7d9762263a4f2cb7d133924f63a4876e918b0bac49e443f887e07ec064833b118a2ad2007c00f129123ce47989e491b323cc5f645f591e617d20a7c8d911e6053a0adc8f311b2056a4eec8f311b22772389c8f311b21c4a20cc8f311b21062005c8d911e6002a114c8f304512fa647988d9189910e646c88f3087104b647988d902591cc647987308eaf23cc3ab402d91e600b23a7c8f30e9d1dd647988d90ee92f5646c88f318012bc646c8af0824323cc46c812082ff23cc46c817e97a3236461f4bcd91b232a25e2c8d918952f0e4798c52977b236465747d591b223cc3ea4b7191e62364601406f91b201ba3aac8d90ea9001646c80048ea723643a9474d91b21d3255fc8d911e630a23a8c8d90ea11d2646c874893c7236447989e28eff2364479877e8ef723cc46c877a8eb32364479875880b3236447980588eef23cc3bb404991e601223b9c8f30ee51dc647987708edf23cc3b74aa591b223cc55f4a97952e25e2489c867105e2a945b88912946307445184bb9831e334a5dbc97113aa26fc4db8931139a257435281fb077e363a5d9cbb31ca607025d9c671097e17143a18065002e085a5d0c1a301ba045a5ccc0130a392b8e71f811691d70eb45af825b17d1020e1b78375029a020a473cdd10e4d0c7e652831f1945236647388d90e8223aa4fec56f1311256e65c80cd15c5126e4f5849b0e4d11b640e846c874f04d405c83a6804f009c4ad866a8b7714b45d9402b8b7637ba00dc8f3003600ac4fe4a63826e15924aaca5714c5130e26189c8923b34dc48a48fd80461d0411d419b8a7e30f40cd81890ec523e609f8d1d0d02180c7be84971d662dec24a46d191f21a04301813f05d61b446e348f98d0204fc4aa88870cd627e435b891d122a38ba479c8f911fa1d0447948418896189c28c88410a3928ae5158ab0972b0aa416c465b83ae3c9432d428d8b2a3a2c1464b85890203e434b4b7d8bae266a4f2c8e7118e27925bcc2cd0a050af602f82bc923f10a448a46fd8dfa25fa482c35d17ad240e17e8905123e0ce44814b518672325c46e4b4b93ce2d1e4e68b4393ce08ca58dce9718b615a2582c1f3064926ee07c8d110ac5261e52b80b50a05170e05b85e2870311e434385830701124600b8482835715fc38e40d18b3e12dc0d589e7037e02340688744835714e429f8041112a167c7be847908fe12dc4f387450e0e1c0c2bf81ab0922286c38e85c3122a06fc5b680510cd607a434d829d03e2261c25e89990e1e1ac44a748b793760b3470188b6826b04d43934aff9b1602e41ef4135826a25ea54dc923129e25fc6408a9a92ab04fc34088870c0625543374afd8852) (ReplayFast.packedGroup 6 0x21c28085230e761c1c38b823317b20c6c3d9897d059a3df476742cd86061b3a14bc0691a1631aa065c2eb014e15fc00f856305760bb45bf4063817a0bac08a8463014e00cc1dd82cd00c615fc0738b7f0ac5018e05e80a70e820b3425482eb051e1cec4cc82331482148c0198895022a021c36f86db17b20a5c5f0897d0d361ad445288a310b61fc440f8871182a25ec4c083ff12f2035433a8a211c5a018c06542cd817a1cec11980a7008229041ab80330e820bac1478115010e118c15d8bd9052e2f844be829d114a187442d8c150822104c21284f909ea001c24a831b0ce63c7a15dc57f13750a5e11985230dbe1b645ec8be1114a20bc4bc8ba30a110a3e174828e852b24ec378897c851f02f408a81a18e8224ec37887c4823b269c67b8956822b029c08e84291bce10ac05e81a10a7e045445e8a1a822b029c3dd80230a7e2b94214858916f613ec38b8a2504a2364c08a8c5d00ce3a420d0c0a7023a10a46f3846303be02f40d0858916f613d42f187090c0a1d040f18362834302f43a080a7023a10a46f3846303be02f40d0803306c629920d0c46303be029c08e84291bce02f415882b3181207c40e1828f0d020682147c0a70856286c02882b303be361c0d0c73b04662f64401411d88c602f415980a7010e1b6436d86030a2619cc3408b7b0b2e33ac39d823317b22c9a088cb37106102f64c181111dfa272c23180a7017a12e46f3896112ba25c408e842b093e06842bf858916f613ec27a85e30c0a289439e81e3052e0944011851b057a0a3c02f8c2e851f0da41fe41a1810e096c38e89c50ce61cf462b89cc823b029c30185130c0e178c5bd81bf16f102f60888efd1396029c05e85bd023a04444e58efd051e029a08ec111017a272c77e8beb1342029c46384630dba1b6c2de86030a2619cc2f18681028e02cc4e282f1113625c4715873d135a273423484670276132c0d08295114502f677e89471396029c4ae811d017a10ac21484fb1812286c0e182cc817b2fac05386030a26178c5bd80b30e7a02f208ec95d1dfa251c4e582bb023a070c60442bb814e10a4147c9db0c0504760538961012625c414785030856127c147811d0e3a178c0d2816e851f1b6c2b6873d139a04ce1df8d72823b2fac4d086df0db2246444d833901922bdc41a87e9064a07c460441119396118c05382eb182a076c088830f062e04cc4d0804b03c22dec24a808b023904ce4e581db02220bb423181df130604cc24a808b03d504ce4e580a713060ba40ed850502220c5c1878c150b122b845588437081604ca08ec1df014e140c24a840b1b32015c4d2811d0e8d076e60a8463014e161c212850309fa104405a8c608267268405386df0db22fac16e8e490a1215b460d41119396001c0998111063505e659b875c8223272c36f898306a20d3c08841339306029c05b8057062202d44e586df1552044648c82e912ba0bac4b889310096226c4d08beb0e7a0f4c4e640c3814e298430140bd9342273436f89191136032457b8b51105e25c44528e1b1a8a20fa043c629017a16040bc828f0ea6178c3468681010e18c44df80c30c0218f44988209002e029c2c483bb178e18846f381330d8e0aec127824d0082044445e41338e7a1afc17283670a7600aa061c58102f218a430381db010f05e405e8f1902f2273404381790e8d021e2c080bd0ea61a0409d80a70e3205e44e285e30b1219cc147894708c61b7436c86db0b1e2bbc45288a311521f8c438884f0cae095c043897101860bc41c5895d077a0fc43098961045e301c48c84471c25030e053815f1a7604ca043c1790b0202f43a98681138a1b6c33986dd0cae029c2f180c30b12118c1b58d81010e123423289ad0b9a148c53540c3938a16241ff8469116e26b2043c581017a1d4c2f1814702f2231c3b98681138a098412f836b014e162434684630dbe0cac3a88e2b0a0626b404a80b313ba2f5404380c31231076e0ed87f48ea705e405380bd0ea62dec2c086290c0a078c3fa4753814e02f438e85810c52180c215849f02f2260a195c25d04c20caa147c581017a118c0efc1df014d05e62c080bd08c6029c0bc81df94ae0a3c0ef4749814e1a0457e86028567029c2bf801f01f215a4159825a82f302f42c087490e82029c3dd80330c52242c4bc8a970a6e18c44bf8da3014e1eec48586df0db21b6c0bc84bd129e032457b8835105e1fa4452832514b61c9a3a4c0bd0e82167a350ca9f0b7b10a46f3459f8c7a248a2c0c5810179163e2ca859b15da26b22c0cab90c6e1f1225cc44b180d108e060832687471eec020836512850836053869b0b2e188410682eb00a216f205ec0bd0c62270205ec0bd0c6e26e205ec9cb0c520e8c05e83cd88c6272c4a483cd07df24144c243cd814e1eec48d85230a720f344af8f4507af268c06483390dbe1b6436d89cf1c622bdc41a882f0fd22294192872703e229ba1e6c0a70f7614e44d180410a461b6c1a58a1d041e345c441869b098a0bc448f829d03c6272439f8e2b1962273c67089ae877708244d943a3814e02f41b2c1e519e60d5c52584f914e90cae215842900ae01ec0a3893c851f029c52b828e852b1fc440f88710cae032e23286df1b022a942a780ca851f178c53980a6845f02cc0b741e783261142065c6db0ede2dc41ba825f04c21dec065874883bf)))) (q (q (ReplayFast.packedGroup 6 0x5e634d86ad02f1084601c89ad005626fc108856d02e7021c36e89cd0db6166c02686df0db21a944f487270ba2229445188a710ce207c59b86110aaa09cc0b98149054e01ba108c9cd02863bf44e58039135a00ac4df80870e3a096c339820d938a0f540e1cb251089050e4e58f19028505e633489c4819702d45bd871b0195050e3a389cd02f2050c4db89cb005626fc05381c319be076e70289a08387272c1d6802b137e273435286d90db600e44d6859b0e4e229c59b808712322a2436c86db0ada27a20bcc2e9139624c44ae8179005626fc0fd8143136e1a945468869114e272c23180a70db21b6c0c8c58f0e4d055602a8d428287118c0ef89ca807300e44e541338dbe1b7460940c3815a214a01cc0391dfa0bac05380391dfa15fc061871d075a260a061c0391dfa25c44f389cd005626fc04386730d4a0ba40ea895c8073118c053857f0ac616542b489e7139a00ac09280870db21b6c01c85030856030c33986810ebe04ec59240c3814e15fc4b48bec807315fc2b48ef502be07742f181aa8057118c053802b0072030c4e58efd0c8204cc4d6857f13a603e42b4856311f6140c0aa8e4c8267030c4e58f19005600e40618efd0a9204cc4e6813b014e06444e2846508ce190449889cb118e021c23186d90db6163c57788a3114e1fc459b8add050e19cc0a1871d1c3615cc2a7838d12e22dc475b4191818600e477e802b0ada029c4e5864116f609f42a481331262050c0bccf191399050e4e288c7010e118c05386df0db21b6c09d858f0ba21c9c45188a7103e2cdc2aa8cd502e605244ee4133818600ac01c8efd0c82272c23180a70db61a0447d866f028619a4783842b0852273430b81791e7e096c2b6858916f61ce46f388b112e204cc4ae41798e6a2db438e40c3807200ac30680c302473114378893a818700e4015863f0e823a7a031cd41011900e601580390e0600e40158463014e018c6fa8c15180e10444e584f5084a1254326808b1305018e03185450071018e01c80a70a7e272c01c80a70a7e00ac23181df00c619340618111875a022c38e40c3805600e4053853f08c6077c031864d016a1d1c1758c1503b6140c2058007092a14cc065869280c7118c0ef80a7016a044201cc02b08c6029c01c806303be030c05a8d030223161c5bd80070c9a032e1aa8df081870ba401c80c31342029c6fa846300c6077c22a40c38072141444d82eb0a0a00e42318063017a0ba44c1873d173902f6053857f14d5018e4e580398056118c053863f0c8600e403180ab85d224ba031c0a700c60ba460a844b0822109449b4063930a0ba439f82eb13461b7c48d8e310a5e04c201cc02b0c86008c05380630e8208ec31f80ab05d2118c06582eb0e7626644a786d902fa1b6c1198bd911d222943f18323116628d444a85fb03e222a442788a3103e00e4247867305fa138436f8c15017a185c2088425000e12542b68b7b09f6155413e831b02461dcc7be86f50cea3b7205ec0a70c4e102c4bc84fd0ada2d5a01cc23317b2008c053874104760bac23186db007223a44538b37017a1a6c444866916f627ea05ec0870d9d02ae05382e91bea1152031c705005500e64a785971216021c36c89790a5e03244bd86cf0222326a015c0bd00c600ac01c80ab0e1100e605e8063005602ac053853f0a72148c231803909ea3d1417480c31376017c2b140c38466268c48d895f135e03240c88e2c81570d4c4c24039817a018c7a2802b05d602f4053853908c600ac05580c30a7e0104031874518d200e40bc8bd905d2268c29182330dbe1b6460a8411086e142441788a511ca2cf408a4179814e039c490866f05d60f846628b6d1eed030e0558063005602f40538539134614fc29184630dbe1b6436d82e9052e0bac17688951b2610dc7a282330e8a030c71589bb075213dc18d8d99073e061424d88a5105e38c428440c38dbe2f6409840ab805602f423180a706ca030c339802301560bac60a84290a2638ac5a1808708c61c7c5ec820d164a0452055cb030a7202aa015c0631d3e02f40438463014e00ac4d789e702f208cc29c8a6509721a9c1818a6b048e0cd448a8da5086e144c20981c316761a6c44a80a704221d144998ae51236257c29b845d148627aa0e1ce9f0606225405384b90db207c40e1861d04a2222451485970b2a045445287e31a92257a0bcc0631d3e0cac1e681788657018c74f83cd0f0d00ae0318e9f065600ac3c3802b00c60cac74f8179814e06ec2148179122a342a0bcc06900ca0e82015c463017a018c19585491d3e029c29c84b9122a00ac0e18d0b011a0b146b280bf00a211bc46486048057029c23180631d3e12e405e89150d4e152459d802b00ca1afc2e2874514522b94228402b80c63a7c05e8b3b0d36118c181832b0a92021c36c802b046603642cd8a4d131605e4453432b80c60f3474f4303814e14e425c8d0e8057029c29c8a65097200ac39f891506c5045636c86db0e4e08ca031c0bd022a018c0d042dd806629943a08362851f1c5c45e89ee80c702f4053806306b20c62031c063009602f40318c15051e0bb46c9840b05d622543a080a7010e0b7428180b7062a1c745af873b0ce6165c1198b2517150b7605e80a705ba0c4427b870885bb029c2c380070ada118c05e80cb022a018c60a828f05da364c20582eb0e82) (q (ReplayFast.packedGroup 6 0x46a1e6c6a913c50ee62988a9287532d5455341598df228f4415872d174a0562043cceb010e2dba1d0c36106310e064bd8741135d0dfe1e285e4860b103c182436986a61d0432281e509760104174825515320b8452588cd006e19621b3ccd5164617b2105c63f05d6258466184290c5e05ac62a8aae833714f46b680230336082a110c1e50c8a0d5c11082e912710d9631f8a851a2e083c17884c50666238c157436390ce20bc1bf4305888e3be2181c63d0cea10cc3c54279882225820efc30304f21d044e689ad0b36077a181c6810afe2f2413c8e3d00f210ac1ee42798d021d1c31f8adf060631ec36885fd04f20eec0d5838101a1077e2a48013014e1b7c36d81df12320d8c4b889cb0d020d944ae83bf11ba229445187d70fe2207c2a9856d04b60e341b782570cd619bc2608279130e180c3048503128e19040e3809515020c121b2c2e906c90d8e4e5871f0026029c36f86d90db60d8c2b68b7b0aa636fc40f869b1815077e38f89cb00261b7c36d81df06c615b42a9881f1092310a1b1c6811c35077e4e580ed03be0d94461836286cb1a0400980a70dbe1b6436d82f31bce10a430186090c8207a44438051053619ac5af869b0ada239a1b1c9710e3e152407689cb03be251c3408013014e1b7c36c86db12ba2e7419c83bf11ba22944518b690fc61fc440f8d490aa607c42b6874b04b60e341b782570cde120c13c805300c6140a0efc681014e077c52b849508ee3052195c49f1c3d094612f825d13b908d62ca856717b1083636e86d910d22a0a043c5b9100101b646e8c410999012629b8c63101a28f4163402b8092201a009c01300563a7c1068f888073219c59b8a8d050e0944139402b841a004c015895e806b21fc43d8867147a08d2015c06d002600e4015808708c6029c195803513ce1b7c36e8233123627044d18e8f1c6233b201ac0a7006a24543348c07098a10c2195c539122a10a4141c2e901110836053803906560a0c29c80131d3e08341f7893286ab26c4400432b802600ac4e0806d12360a0c74f8039010e118c36f86dd13462a7455a883110d23b7c548803516790a0e141801313090ace3c9893685070c740368013007200ac05386d90db60a0c4e0891b0a6e0acc119894d0a720cac02d85b50b2a27a42b68b6f19d607e4400432b8056004c55e8039046626e4036891b1196270410680870db21b6c4d78cf1058e27a445288a7091a15cc4338b37053209cc143874e85671cfc01c42838072083418e806d002600ac0208d82841b01b400980390056118c36f86d9041a246c4c289c1067607ec141843f13450a0e18e80a70db614e439f8233157a0a0c3588e9f05d62fea141c0350cd23be44398451098a1472106c6dd010e00e42cb820d161a21b43f481fb00da004c01580a70db2246c4c2833b064a030406489a31452165439f87ee841b004c01589c080db00e4009806d06be2612036c013130a00e40158013017a118c1068283005600e400980bd014e14fc231820d198602a439f8233035201b448a82f716110a0e053853f09fd0836053853f041a05ac27d828300aa129415981bf0c110ace0d48a028507164402b80250e72030a106c0a7063214fc704850102ce274c6b141a98a7e2ab205ec0a70a7e3a7c1ac80b5063202f427f8501094208346dd81a915c1083674f80a7016a02f429f84ff0a02128417583590632028c0aa8591077206a60b38e4a817b029c74f83590c920c62009c039017a004c3a082950287029c29f88fd0196340a05ec039017a050c3a082eb112a1cec1748a7c817b1b6401c81430e7608cc231802b0e8225fc35286db0e52229441781a9017a25ec4bc890b119e0ba44a740bd85d6029c36f857f017a158c291859512f20ba414141a9814e1cec11987410db600cc174817d153506463bb88770cfd05ce3f28804828700e40d08013807205cc0a180130056118c15981910e82029c11981df0db61a0412d8ef90cd219bc181858916f6019c262826d0c8a1c0c38281a9180e2254011891511da24ec68289031535050e2318719028608320c8cbd9005608cc36d874103222e02106c0390e821b6c0b982330026118c1598bd900561b641068f3886073c1c337813f0e923312106c02b032322944338ea4802700e4053802b08c6077c0bc81910e8214e4019817304660acc04386dd0db21b6c10688fb19d61404447859716f6178c77780a9180e111c304843716d2221c14d821114520374009800d14320ef42e788a510ce376a108cb2f0b8908360b98039014e00ac23181df02f206443a08539006608cc15980870db21b6c214880101ba38fc17b81c51332083410885190b2a131c17d8671114a219c3b2897e84231b6c36c84370fe6173c452886713021b0c4bf420d8b8a24020c8c539011220044d8845082f3029c17985390e8200cc011819b113905ce39d80399e3600e20a1cf0716da19ba01cc9cd139600ac4df8463014e1b6436d8173007205e40a18869114e06420a1c0a71262050c77e802b137e021c23186dd0db22c34307895d086e301c48a403982863bf44e58039135a00ac4df80870ce61a04106417382863bf44e5821102e6178c1d8898282e71b64231802b137e27340bc80870dba00e44d6859b0db61c9c45288670c22229c59b821d118e05cc139848d0ae60a1c128c2a70e9d) (ReplayFast.packedGroup 6 0x18fc3848f45139e00944d1891b0a8603ac024891f0c7e2b7c28188ff016e2bca024c63f09ea0ba45794037804a268c7a289cf006e01245728041123606144e080ff038a24cc07582f112c503ae31e852b138e351467e88a5042603aa0e2c34714ee369446a40ff806e3d140c289c100922b9448d8041004a38c44d189cf12be03240e283a306ba31a44a48b5112e603fc4b082b1136907164af8185138200dc0248ae5123600944d18f45139e24cc19d81c505d60bb45fd8a0b0a1907167a28049004a268c29589cf0df225243c383d703762bf47354185804a3d14074c9a30a562532024c025134614ac7a2863f12cd00de017863f01723d1457f8995139e00944d186f90092252449480e917f61c0421b850d119a00dc15f40e99b7a0126012802f1e8a38c405c88950c7e2bfc7658995014e273c4d186f9000224142a180ed0092344c542820f12c60d246588a0f19a612ca024c895004a268c2938f45139e1eac31f86f91196257c5fd8aa30e02056445288a7184e10dc423882f0aee15e43118a690ba600240f8869b00de23641698259056d00964c2802500da01246bb8f45139e03a405c8bfb12be1bec31f84bb00822b3457f899506d20d7453b8c6904ea05544528729027602b40c241559236257c4a483390fae1f8c5ae8ca7064103a6012806d0c7e012425d891b1e8a26541c08089130a212c1b4882512d62522036cf4515fe26544e78ea9138200bc0f640499e8a18fc0248aa106be1d12024c9330c7a00944ca8531123600f40248b371026236c2308437082629a456f869b0eb9012601289850c7e3d1442688a7011202e4074895f12c601b4507856d009103a605c8895014e3d144e786fb13d639ac562813a80db21347a28025011201b405c88a7104e261431f89950a62029c4e78963138e283c61680490dca0a4c41c8ae6811326546ad8cf1161501b601289850c7e3d144ca80a7139e02e45fd8963141e01242b68b0b0e460ba473540498c7e0d1c38489631a42158a01ac63d0092182c4f440258a720b04482802514ca2b941a38353006a09ac4b08429011100d648d853712be299419a8f45126618f429c89cf112a2c243538247086e236c4068a3d0fbe01b2012c63f1e8a0b0429c820b004a03a401a84290856026c0e288b0806b18fc1608f45041600940748539120a273c675888f0c122a1c31784b7122a2c22012c9c10a722414499863d1e8a273c4e38f37006a2b741a3891505e60ba4339802502a9082e31f8f450a720b0448289330c7a0bc41758961085202241af820b06f20094678420b92c210a431f8539041602b434242c19e8a1d120e0c2c103810cb624c8668862f24cc4a483c9067a08c20aac42919860554501430f9ba6343a15fc02f0c7e283c05c88cd149611bc60a84270b260f8215dcc6d0edd09ae17b863f117d094e01780b9048a296468d80ad0c7e35743014245980a346a10dc099013e24f20f5c01314f1076e3aa865c83570cb41498c9d0309034605680d0828b16845a141258d9e3cac23040f58e821cf409283ad05d606ac38b868113de1a1c34480b705d2076c475845b06a2337c0d2822f182a383c2818113081a091407a8ed1031a0aec0a241db816e191c02081db0a0610bc205840d002e07ac27f834f0a8a09ac1fd825317e6086a135c16f1822224457c87370a41076e05b831b0a0613fc60a834f07f2102c2a2816f176e22445d741ab824a0bac1d6873d0e8206ac38e8b7b04d60a440ed828f86a22842135c125075a1c745bd856d03560bac39e87411cf23054335866f0d3621cc20684c1001a396c79282bf062e0c3c28083fd0a46066465f853b17b22cac52689cc83b727342b6826b1cf226fc48c89ad0b3627a2092c73d0e8239e414781db05ce04941ce83ed1b1226fc48c89ad0d4a166c39389e9114e15b459b875d1c350fb62bf8b5f12ca20a2092c2e703b61cf43a0828f0c9e04945ef80411cf2231c4a389bf123226b42cd86a513d21c9c2b685730ae2229c59b86cf050e1b543398777059e1c7443b83af07e619fc2f586f10c8e3494730412585ce076c020873d0e8239e4147857f024a096c5af871d1dfa051c33988c7128e26fc4db89710d4a175c38786cf10fe21ec42d8867147a0eac5ad86af0e5210745b841258e7a1d0473c8125027e0f7477e8e6087bb0ebc1fa83f31a490b9e39e87411399076e39e8741139a03ec17381db07ba1d044d089b7002204fc09289ac87bb1d044df41db8e8226fc3a081da85cf1d0446180fb1c910a3e3a08629027e2ae2135cbf917be25d20e2cd7d05ce1314334418b922a3afa07dc73d0e8214ec147818b16f6161c2bf871b07ba03ec1358e611d7e071448a43dd84da3b642418d7d08fa084428c426b8e7a1d0477e81df0c9604fa0e2cebf1cf2112c4ef418b851e1cf43a0871d09fa386c1f683f3093e03ec5e0842b133e3afc77e820481f703ec38e84fd09fe127c21284970152071433740fb86b609ac39e8b7b0b0e062c38d82e107ba13ec05483ef086200342e28e5b1e0e3a046be80fb0a3d10c64a083d116d10fbe2238b9687bb0d6c62a8ba107ba102c4ef8b6887bb38fc2418269001a2dfc28d426b8afe24d45358b5f08f2127a09fc73d0e821a0409f8603085610a424f846b0906096c1488b7a8317161c5bd857f04d612420c1c1830316))) (q (ReplayFast.packedGroup 6 0x257c00780251e8a273c4a483590e1202244d7809b1d9602ae5628f6c8137003c05c88951e8a08744e786fb004a26545168aff1372194456289a30a4e006e3d589a30a4e18ec4e786fb1c622a8c1b388a51152216c4128811105e213c0e78adb08c2002466b801a81133d140078995004a26e42a480399ab6022441183e8806300e44998031130900e600789951e8a00bc1c084d1004a26e44e085d70032273c4af86fb145a2bfc053821d03f600e44a48e33066e1bb201cc02506b20f9a01ac6ab03ee1ac200ccf4512be246c3a2801900630d740078bf700d9006601289b90c6e003c4ca8535145a3d144e78933007a2ba44a4806d1eda11844068813147a213404480b9158a225455189a2801f3d1400c8031001e190c242400f858200c400c803506623d14012800f003200c401a82e9068e299429c891b0a6e38ec4dc85190a3a064c17980e1007200342e282151b4221042d94039926600f47a98ad903e2104c51b8316806b00c400c800f0a7200d46fa87ac806b003c4af8f45139e1bec01280310a72006474f8eb9006a043c01c89370a3a15f40fc8b6e806b25240128e9f1e8a273c37d8eb913720f24499800f12360cec01885370a72006401a80c10a3a00e62258d0e806b009471d8933006214e4007891b1e8a00f45608cf1012a2dbc280856d08262b4c62140319e8a273c4d186f90032003c48d84e1004a26e4718852d006a24cc32182c106ba01041dd86370072257c064807d05d6252474f855d067207c42dd88d11a720c9421d879b0fce1f8c3e3884f114a233c2858cd718862aec15a86eb006215ec41b89e280fb257c3218f45139e22541ef8bfb15461bbc45284370fc6341c6b8403985d2076201ac21d1e8a38c44d18019001e246c01289cf006a1a6c09d803900fa257c19d80c9010e25cc08789610902228433882711369021e4f884cc80733d144e789a31c6200d435486ab043a009401c895f00fb0bc41748a1e80b718e4418882f166e212c0a7867d081100e64d18f450702135c6c5821d001e246c2968e31139e1be401289b911960c7419d80c9119e04c4716882d078e21644f182eb12923a7c1e488330616025c5de4035801e246c2968f45139e00d44af80c900720e046c58c168073003c48d803512be032419d852d1e8a273c37c88cb007222943f1882f0a1e142c28384db09b207dc0f98bbb0e9a10ec4f14039806a257c01289b90c720874007891b0a5a3d144e786f9003235145518727022a271c4b986e70dd2043c57b82eb12c220b44a483c90f3639b42f984130ce62cc44da4035804a26e431c800f123614b47a289cf0df2232c01a80390e4e0bc472f4039937218e448d88a5114e204459b8c6311b61b3c20984371cc6222c48a40358a5a0e046c5838709ae1f343d588a905ae0b54427814e803300e44998f450032362c4e08ea9001e246c4e7837b19e200d201cc21d1e8a00646c58381004a26e44e0862b157a3aa4007891b139e232c67882c713d2229445385730ae200e2027c5d715d62c3200cc9c1001e00947a280e90a72006402786491639013e0b0874505e6013c44c809b06aa10943c9896d17fe069c09c8732809f14e414140199e8a27040748539001e246c29b80251372273c043856d0afa24dc21b885510d6213c2e6859500b5003e027895f004a26e400783d91382175c7a283a1157a3aa4314821d119602f400c83811b160b1c45288a710ce1e8c59b829917362f4413982870f9e0b6200cc00f07420f640128629017a3d144e080e9009e257c4dc85d7157a3aa429f89cf01ce0ae403e85f9086e1464399888d1e0e19cc0ea86cf12e621fc13c885b003101f64e085d70c52219443488670f36229c43f801913d61b3c4b986730d0a2582027c00f07b23d1455e89c11d5214fc01289b9139e0bc41ef80e9006f30ec4ef8595086e34d4393400f801e00947a289cf006e158405582f1143d00de00780251e8a3aa417882ac801f24cc29f802513723d144e7895f006e27040fd8a8d10ca21a445382c70146003a024c06f0ba500de4af892f129224cc19b802513720f2474f80370c523d144e786fb0a7e08144b9807d10b2013c183830b159e055c024896080fb24bc0128e9f1e8a273c4af86fb130a08144b98037129224cc19b86290a7e03b43f0880f109221f44518cd500fa099c6c58cf10e4e1a6c09d8d0f061e112c5d9851880fb273c37d89a31c62335c2958b410ba615b40ba84fd00de104c3c040498c5200944dc8f45139e232c3cd8859103e013c18586e70dd6025427f85010ada104c45088430c3219cc114884101362bc41c08a5500fe155201bcae5058100b63c3891f0375009616080251e8a00b407489c0805b00944d1852b00fa24cc016895f0c7e3d1401b8d8b0702273c31e804901122b9448d88cf019220c460b88130d3610f446d407d805a257c31f8f45006e362c1c089cf004a268c37c89050a4601240448ae50746246c4a488cf0672032441a8c170fd21a6c51383248093212c423882f147a28140798386805b18fc7a280371b160e0401289a3139e0d1c3848523005a344c542820f0d363384199402d9e8a362c31f87090a4600944d1838109ae273c3d5831d0df224cc31e804901da14fc05389951ab60224425884d108e20944178b37147a13bc64d89d119aa01f401640499266) (q (ReplayFast.packedGroup 6 0x20a4018812f02ae14fc35c823317122f643868727114a229c4178b3711a60282048c02700ea258417580910cc60e2c14f822713fe03c421284290d3103c628184fd02d2252a048c07512c2024408781150a0603c40074115884a045402b416589fe14042128590821f01d44b0809105d634bc29f800f15ea03c638d8b7b04da0e2a048c09102d205ac0ee40dd864a24344bc409180ea009c4b08091081a199c66d85028123369c05582f100ea009c06e853f012219bc087837d1e0e16fc0ee84f502ce09e40cb84c50019037602881f709fd02ae01382f1015603c44b08539111e014c214840d081624dc783851d0a3224d416180dd098e1712078c96101e2015c21281f719d504564b0840d1db103c603a8539015603c41d2800e81e309b41c589611db227e42078b98815714e401380750cc625b41c581870063014466d86c0804f0bc408a826d12c2009c29c80310156015c4478429081624dc05981f701e102ae2528dfa806319a44f08477111e015a013c11506fa009c0b9800e804f04541c4896100ea043c13882f1004e0034055840b00621cec0b089ef0b7e140c10581650122065a018c9610156102c08a8271004e00340f9838900ea043c17881f90a0613f429f80910062084a0fcc9610156102c08a8271004e00341c48075021e09b417884a503f2015c29f81670122084e0cb8da70b7d02ae0078961022a1994603821304da10442128057082609c4013800d0ce607cc1c482eb00ea0bdc087815705e203cc39d8161046a08cc5c485bf0e1a082c0488041032e059427f85230e0e1c0c0558ab112fa24ac79c88a510b620bc2f88b5b0dd63c5a109c2eb03423a7a105c53f15e9009e0138961022a09b4105840b03ee140a105c1150cca25840878411084a003c39d8e1c804f045433281f30712258417582f7021e055c138826d05e20254007873b02c21a044f7868705ca08d42df82331712009c05981a11d7a1c3407984370816112402084fd1b823ce42918707114a092c417892b140a24fc4ce899b124e279451841f989fa22b4252832c83ef2dec00741dd8e3a003a087c27104da043c6d2800d0712285a08ac11513da258208ac1dd022a01d417589610ce2103427e853f1a5e1de448341dd80ea336c335818793de003a08ac187022a129424c866c822b01d40c38cdb0229061e2818afd0b6d04564b08d95114216442814075870a045417881f312c20e0c03a83e503ba19c4207847d1b6a0e5c2e2407592c20e0c1bb81f305d604540ab83bd05e2003c39d8bd904662e24386872b1146207c03a81f70ada1c5c0c3866e83ef1cec11982f117121c3439588a7166e228c40f88a50fc61f5c1ff80f316be1c7412d8673045e068426481f7030e19c434d88d2830f118c2a984d712f101d60c387630a7e01d20fbc14702de08bc04a84bd099222bc191893b0ae20c24659830b05121dcc3a880cd018a243a0f9c741001d07b629c8d9083bb1ae46274115822a003a0ecc01f001d073e36f80130aa507164cd898913fa3772056c0ad194506ee268856f07b506b62b781c8835715bc23841338a5618c409941a789fa252c281419b8b2a27645a3859b02ae066c1ca801e833716540ee871d183a15920c9cc5f0edd061660a83131259058638b816082e71c740b0c66b04da2dea0aec44b0c4e0edc1208f1082b3083c3a589c9196224540718dcd1ba5055e1c089ac82ab00fc3a68768829f0f2c121414b858a09da08ac11512c104c6079895c82572bf450940bb9c2202ea08ac57f07da1c6464340ff8ada2dec13e89dd0cbe0db42ab40f392be1d044a740eb89fe13f4059842b143502ee2408d1b0a062dfc20580bb0019001e46689d70946001c074c00f1395001e0f285e3000e116a073c28b03363962070c6dd0026195202cc0590fa1030e23285750aa502f619a833717ae248a056ca33140902ae01386691b860952050c11d1335026e37e8978811315840f7407f8c760ee2036c02f017201b203ec07f029604aa036c0ad01863acc56f40398dfe3062018c1650359009641087d3183d006e4c0894f12fe05cc49140198a520f4c3ab400f9e8a003c01289b90072003c0178f45004a0064018801b017222544e78cc90ac2268c37c8d28806302e4017815d122a083c3218b19048a1a5c3a28193057a32c200dc2e9003300940078995145a3d1457f89b9139e257c00c8523006224cc036853d13463b2c04d80b900362252036c0251372003c4ca80311266246c574894900323d144e7854300da02ac017406d804a26e40078995006224cc48d863b0032148c51683811ab60fa479488268063003c01289b91e8a00c401cc039070100c600780310032150c0368041004a3d140ae8163163200344fa8745001e00940ae8f45139e02e45fd88950c86257c37d899506ba094c60a8155114a27ac34d8d7b041206ac229406d801e01b2018c019001e265401289b91e8a14f44d18e31006227040178878806300647a2853d1c62003c76589a301da148c4af8025132a28b405389b9139e232c32186370e5e26bc05c889517f601f42e38159019a215c410884715e213c456d8cd70f1217d40504019803200c404483011265022600780890172026e7a28381001e00944dc803980722652044c089043a3d144e7895f0df6003c0538d011129022610e80310032) (ReplayFast.packedGroup 6 0x28d42038003112a03cc05e81570e2a02ec60a8ab10822001c21a8b4f14e2122438e838d171a0dbc0dc875117aa09643bf4015817a055c39d8233017614147a0800305d2266471680c1028a22545ee88a9109e174c0cc80ad086e0f8c2df82ed0029042e3218b1e802b0d640018c15023233cc3218b190c461a5c0858113032e08e400a83b50635042e058810b002a065a08cc3590046364c3818119023602c418a8199173e2d7a05ec2e9001e05144f38233000622545ee88a9109e02ec00f85051e823054240813502be2c640a080bc82bf14147a08297137605062b685cc826b007c240827b11160fdc30b89bb1112280207cc2330006225419a8359068203cc4868086817704d44f38233000604540a2889503b20ba41768bdd182a22a442780bb0ada2d0205dc48101f202ea09ac2e901e6055c0018115112a003c39d82331546229441788cf121504be17480f2822b0ba44a9410f886e1fda078c5391082305206ec0330e8902f60018b84817328e411940ab886e23d2050c6f7000622546db8977005e055c2cd8ce680bb192454a40318b4a0132013c003112a03cc50484cd18de25e2001c00f0e82017417880030062009c4bc898112fe003c70c8869114e1cec6a2823280bb0bc401880031c2a009c02e80a70172270c0ab81f3130225fc2e488651d490176007805d0a7e000c0188027003e055c3a08979152e26044bf890b09ae322a02ec0310006009c007801f02ae1d044bc8a97130225fc26b805d06c2322c485405d804e007c0ab80030e8225e426b803112fe260454b805d05fa2f5c39d8295181e08ca02ec2df00b9013e0de8c668007028429c81f3004e165c055800300620bc4079892b05d602f44bf893b009e248a05ec00303e625f2055c03b0143028400188c505e203cc4c68031131e18b437f8027132222e405c8157014e2d9c488836b0b2e2eac367887f10fa216c43387a310e230e41d586831736137c24e87550f8606d2050c003001e1d0401385970d21000e0f98091000602e40ab8031004e244417880f312fe029c4bb84d111ad024611b800e800700c401382f10a72258400b8429111e02440d487bb1862008c007801f0bc61d0439d87050c1208cc728800303060f9410c400380620bc401389111276005c07981410006086406083bd0b9e22943f180bd0645024629c89610852140444782eb1a5d00ee019800e80630244339803b00622bf456f403b81220bac01d802712220bc4079800f003e1d042cb894502ae1cec119859b0df61c9c452808f90b6023a048c09100620bac01d826a812302440ab802703b102466d382f101e608cc37d80270b2e00ec4888ab305e9023e4918b01130100ee17581f3007501d629c81ed0566140201dc00f00620f6417884bd0c86009c48880f3003e00cc2cb873b04662e2409a88a50fc603740f8803b1bd6375463580411d220a743838a9e80770bc4079873b0466009c2cb801f1712244409a88a5105e055c0d080a112f2135c46787a30bb2245a018c00f0e76003c3a082f101e608cc37d8b210172055c01380850b36023a013c00f004e02e40ab80750e7608cc38682f101e61bec04882f700621d0407881150e3a00ec055810e822b00c44b08daf08ee1702087cf390e4e2cc434d8961042e374a078cda3004e02e42cd815681231d0401380b9010a055a03ac741004e02e40ab8075010b15bc4bb40758122009c05c89c300621d040ab82f100ea00ec38e8daf0e7608cc5c4870d01560e9c79c869b010a19a2055c8a9109e2c2c4bb40858c861c34231847708e6154c40f88a3074e113c56540758e76009c05c815704661c341788b8901e602ac0428091138600c43a082f7014e25dc4bc897f124614944ad8b3101e220b44518493074e10dc34d807481e3149445a870d0f36291c40f883316ee36e42a98413080a122c56f8be9191225f2055c74100b9021601380b90e820bc439d80848123009c05c873b17b10216306809080630bdc340802701720bc439d874112c202140188069015629c41f7408592c2009c05c873b05e21d0434086730cc2043c042844b01e1043e178802701721cec3a089610cc21a6c0ab82330e1a03cc37d868117b20e9c452882f01e210dc7a08a05038903c6538841080631a0433982f7004e00c413889610e821cec05c82f1015602142258074810b055c119859b02ae1c3407986fb1e7222944538b3701e226344c7862b010903c60ab870d0df6029c26887a30356175c4be40ab8466055c5ec809100ea10dc7a081c5140a20c44bb88130b4502460ab82330e1a03cc37d89a88063009c05c81570e7608cc38682f101e61bec3a0868113de27fc17b80a70e8608443388463081e00c41c5811f025e3b0400689c317b20a8c2ac883b103e20bc3d188a3074e1cac4be86a9078e22d44bb897913c632340668bbc806302e40ab82330e1a0bc407986fb006201944fb89a900eb2efc30f403182ae08cc38680f30df629ec31389a90a32148429e8450804f25840488075071200c4337840d004e336c365402781220e24018866f081a11dc231819505d6047c0d381570156009c34d82f10ada164439d823317122f6438685570f921c9a018c091071201d40188cdb030d00c617580910062140c27e815f129500c62148187004e19843398091071202ac34d807505e2))))) (q (q (q (ReplayFast.packedGroup 6 0x213c05882ef0f45007e4bf8007014e007c6d38033803603cc00280030172225200fc007014e0014001801b01e622543218da7001e08dc5b58071097a25f44bb88b51276242c20f809d003e20843e98f4709e234f46598577178a0e3c15d401f803603cc11986fb0006225451e87df1716296c2fd40078076003c39d801b01e6001449d8923066e00cc00188951b6e14e411989990df6000452f800f0dbe004c14a8123103e007c16e80eb000e055a019c005003603cc00188950c1a1bfc3188da70466003c64088ab0066229c102892303f6083200fc9e70efa1d1200dc03909c2006c01781570ade000c44a871512fe21445a1401b800a24ec00d85611216006c002803909c21584044860d001e013400f815709a20dc4622401f95a2007a026c04d0036003c02e8157003e24540b1844b171e038c52e405d8072003c268856f07b6166c6d1404d803615840448039001e18fc3be8157001e000c27088c10b2e001449d856f09a2001443784e100e2029c0018895146a242c35d89230b3e027416883db104e225c0e685990b3a2cdc40986d507221c4a01cc977009a25fc007801b007214e4002805d0b2e01b431f86a080db24ec05d808f10fd017629c891508962104197851c809b369c026801b01ba25da026c01b000a183400188951b4e08cc37b8205052a05e4007401b8036013401789c300ba26245f3898f0006225401781570e2a15042958d5b1666368a02ec04d001e017439d8e2280bb01344bf800f0036013401781570ade000c44a87150e7608cc5ec8c20809b006c7a080a7000a000c007805d069a369c119804d0c86083c11e8a1d00da25640828263066610dc262844f077a0af415782e302ae2f6405681c480db08f41078643069a0d94635810501b61af202ec01b0a8608f4007873b014e01360028003112a206c119401b80062254026801b007201746d382331c461d14112815717b63cec452882f0fb625e202ecda7009a006c01c8005000622541198e23001e1c3c02e8157003e15fc068828d00d90176001889504661c3c711859b00d900e61ec80410071013600d8027008225fc01cc34b0c861ffa013c3d912fd006e00d8026805b2f540854027800a000c44a897f12f2026c54b800f0e7608cc10286a50265006e002801b0c7e00b200dcda712f2000c44a8233000a1be414a8204800f15b42cd8552800b003c002800712fe02846d14005800a0d6411d83190a7e02d40518023049202bc18d8c1502da0592002c005000e006c0138da701ba01d200dc2e90035009e002804105da088200dc005001e1cec02e4005801e1cec00182e902fa001400389990035001601c800500820134003802f05d2003c001889502ae1c540728b930e762f640134039800e01340178157010a13442b7800500e20ba4001889501e61c544bf803912f90216026897680eb00bc0ab808500e901de53f872a80eb00bc0ab82330b3601c400188950e2a25dc23886f717fa0bea026c005000e003c026803301ca1924174807506222992026c00f0e76001402682e900b901b635282fb114a0d8c4bc405d80062254119870f0082001c0798b9313323304452897f0d4a2a5c4898978809b000c44a800f0e7608cc3878005000e0ba40be89991535009e1198003133205f40138b0711d100166d38005035225dc0018895000e08cc00281a900da1c3c07381570b3606b417d400580062254119870f0c9e001c02e889302ae166c17480f311d2229445188a71152219c40f8b37109e003c0a180af00ee2a5431480b10b8e137426f84d1095a16ac45c86a505322e6c026828718be2afc002846d021502c62f48b7c815f032c470407782ae270c7a080a71c4608cc2cd8003112a1c3c17d81c5114a20bc7848e690ade145c238405d85d2003c0018999000e017444a82330e1e23f4660802f1152055c5ec884f0bd201da02ec00700b901de03b898e800f003c00380bd0d36165c0898643015e18fc1ac856101f2365402880b110c503e60e08dd3182902be007873b001e001c05e81130b2e0394057864301f2055c0388003112a08cc2cd89770ade17344238a3d11ba04ba089c69b076e305205ec007001e02f411b863f0095042e5d885710aad02be29c82ed05d201d422a844b015d03e6562801e817b001c0078003112a02f407c8a9516d61584314873b01e608cc4f588a711522cdc42786cf02262b140ab810b12ed044e00f8bab02ae042e2b78d5e81f303e405e8c8281f3001c02080bd00e2000c44a80f906ae190c0f78da7163203cc1198dc5182a27ac0f8844b0d2e229445487e3109e25dc6b880c10a4229742ca8be502ad03e6003800f017a2b140ab873b0466166c4bb890b1bae25f2078c51903ce147205ec007001e00cc29c8115017a03c417484550c36012a05ec00f0e7608cc0038033003e055c2cd80bb10f628f417488ee81772acc48440158cae094432a400792f2003c28280bb000e005431f85430e121cec07c40158a0a02ec0038e17017a055c053814512ee15bc2e6884b104a20bc700841f05d20472003c0bb0a0a3d041ac80bd02ae051400188950e7608cc174899917ba02b471688a3115210dc06087f1109e174c0cc810b002a1fdc2548c7b017614147a080bd02ae1cec119800305d22664056843713862254053814501e6171c71680cf019a) (ReplayFast.packedGroup 6 0x13cc5e2808303fa35c207fc5a50ba1034e051899f000a00bc031809b07aa03a40538b21003e19cc38f80a9063a08742ef80d10e1619e433b80d309aa134c07f87a1114a228c45388a90fae219c3f88871166e213c1748085033a098432f811f07860f0408584ab0d861b3409a411f823e0dbc0d381ab041a0e344e48139026632fc38e410b8eb2045440e8f8e81ff177c38585950b4e169407f8cf911461fc44388211023d03fe2d285a70bbe1c2c1e087d50ef6045440c87cb04c20b64563887110fa09ca069c5df014e1c2c3d18c0f10fe22942d385a50bda1dec3e582d904e5018e04d801f1642029c109402f805e267c17880628153023c08e8f5480c700bc4cf80ad0136007c2ef83d50e3e03440028b21014e1c2c09881fb00c60f1c1e28a6d03162cfc47884d109aa134c26785a510ca21b44f1877f022a216443887e910321e4456381b305d602140018325166a034a031c0ad003e04c404d8cf9114a219c31a8c2a805f02b404d801f07aa00bc09886331e6900be00280a70e3e0344017400581d2086c0f6804d01361c2c38f867300c60e7438e856d14ae2dec0da82f70276166c33b80ff003e03443af88a5114622a4433881f109e051460784d7011e042c0f18a51000a17442e680750332148c054835b15c5042e00f809b015a2014178813081ff166c13e80850e3e28d40f982f101b604c400187270ba2229445188a90fae1f8c40f884f02ea051462188d902a604aa031c21b01361c2c0f6804d0ce603fc031801f027601ac00bc59b009a1c741c683ad075e127c042842b0c06182432081c703d2005c38f85030246379c04a87270006299a035c99f0e3a0e341d6849f010a10ac28186030c1202540fc8641038e06c46f381310006299c62c406381fe086c0f6804d013619cc035871d075a127c1d8842b0a0607e40d8806300ea30d4713808e80c703b4031406b8b3601ac04d86ad0bbe1bdc30680ff133e1c2c51a86730e3a1d7c1c686790cee303c08588a280d7026c07f821b03da013433986df03de1c7424f842b186a023c08e806a83df03fc10d81ed009a19cc38e83ad093e0ec4215896f0a0503fe4cf81ed009a026c33981ef00ea03fc00f8075036a166c2b6870b000903fe0da859b16f6295c042856d01361c2c51a81f3027602b4621833d0c7a212c424884d108e1f5c40f8871166e28f40a28bd30e4e1cb421086e3078603fa0f7c1b50b362dec52b80850ada1c7c33981ef003e07cc056822115de2e1c10588a28443036c05e8331162d07ce3208b1483df06d42cd8b7b04fa295c042856d0e1628d437b85df0d5a19dc57788a30fe2207c438814503de20cc3298467021607cc1c88b70843f02d44aa4215837a0852035ca1500d5086e38f80a0842f19e433b876e839304745a380b90ada072457741ed8bd607b210ac1ad00ad084e2cd84d1181d047e1ba865f023e118c0a0421184be098408a420d8356069c006419d946a2f345e287eb0ede067419f8c6c8217207c438810b0aa215340f7410b903e1fc41b9865304c2042a105c81f028907e60e68ec902ad07de62d8b651e9e07120f9c55106e907be32f855304c2137401641ed813619d40264019899e00620f3c44b0609077e00b8a2a81871c4406141dd80a21ce20ecc5490b19073e2a4848682af15a40ab41cd8ac6055a0e2c56502ad04f609e81568387156c0ab41c188f6055a0dec58502ad06e62af8156826f04dc0ab41b58afe055a0d8c47502ad06b62c18156835716d40ab41a988fe055a0d3c5b102ad06862408156832f11e40ab4195802e112c6c940258de6009200cc5a100310056388801483171bfc3ad41898d3a070a01ac3c50069061e37988968043008420c40c389a2030a0c1c6f90b5905f602a832a803b007410d41798e1a305a0b6c1df014d05ae37d8d4882d30b245ac4167892e38e20b2c34f15c1058e3208d1282bf1bc41d541458db6073a0a1c403031105062b58156826b09cc00f413381be35fa001c003150104be0018efc8247000c0c5411d80062faa08dc0030b1d04660018bb6822b000c479411380061e3a07cc003140d03ce0018ba881cf000c5b040e580062ae2071c0031ad103760018e6681b7000c75f40d1800639e205ec0031ced02ee0018e608173000c70d40b180063532057c003118502b600189308147000c4c140a180061d1a04dc003138902460018544811f000c4d040898006151a042c003128d01d6001891880db000c325405d8006191a026c003136d00ee001864c8073000c4ea4033969200be1748204804f000c724401f800626fa00dc70d0ab1003e10f81b0800f22ec36740058dee27a2001c1f3000e25e4007890b003603cc0648005152e24ec001889516a22d0a007c00712f2007c0018da70466003c295802f12ee0894013801102ad00be00d80f3000e25e400188951b4e08cc55188a9109e001449d88a3152e14ac2e98cd70fe22294417899901da22d401784cf174e00243d588d900de0e3c12c836e805f000c44a870f1695007e0028da700660a5400188951b4e08cc387801b000e2e244cc80f3000a24ec4bc892315460cdc4528a9b0fc618fc68c8d48800f006c07980050006225400380a7003e1bfc0178da7040900be0488da700062254003801f0c1a00bc0ab8715003603cc37f80a70466166c47488a51152)) (q (ReplayFast.packedGroup 6 0x21406d808f01d202940728a350ce6020409c8045078e16bc55b80cf114a229c42d87d70fc620bc59b83271a6204f435282030f621ebc3e586d705b2003c14285f3061a2ef40138cd0827b0014072875c82731aa459281828103029433986ab164a0dfa022c0a313ce2d1c001821d02620014097804d010a036c04780e9014a039451a80ed0ce61dec4f187890f9604d409c84cf09b2136c3a681cb0be6215c430879b147a1f7443e86d7172a0a140228081061904e63c187a3141a2cdc45285f30dae074c5ca413581da278c0478a350dd6044c5de89ef019a051c0378133811e047401389f30ba504ae2eb86a518190296385870f0e1a026c4cf89ef1622020e0d281bd026e0bdc0b780a500d306840ab400581d21a044f3800500d20abc1de8b4701361c2c0518131010a0ce403a85e3034a04ec1d880db0ce6000c39488a51146229c454882f0fe22cdc42786cf0da618a4318801f0e2e020c1db82cb1bd6063410480a502dd020e051814f133e04c4042833900ea28d4047811d004e0aac2e9808314f6344431284370f1a2ed40e64083877a028c0d2814702e206340cf822f0f4a1e9c59084f317863234522827f010501a64f38b470d02026c0518131010a0ce403a85e3034a04ec1d880db066a0ff41678068823f1c2c62c87270336267a034c70b0ce61b4c08f8bca800b028c00280690d0203a2034c131010a0ce45a3800301460cd404d813b01d2017e3858075146a036c254806900ce19cc10e85e30d160ec40a381a50266047c39488a5114e22a43f1882f166e213c36786d30c5218c4167801f07fa1c5c1f5819b02561bac2f3805f011e009c02482ab0012174c28582d311b20a94066848d02b5017e2268c6b00be07c421185208093023c0138009009104ae09981470e1628d409584630cae09fc152874f08ca03fa08fc68b0ce60efc08f899f059e1c5c369819b196904ce43a8871114e21f461686d3059e047a095c70b0542195408f8871059e21f436941218e1619cc36e80a7002603a40f586550d1a0efc43a8b7b133e229c0cd8aee823f0ef41df83fd0736267a087c1a90cd1041e12d81cd032e127a02cc5a70b4a1c8439286d5050e0aa402c8b948207065c0e640ff826e055a06ccd170c823a4430140d3827a0712050c20f196100be19c8074800b1cf40744001969607b404d8005164200bc00080850142267c06c80d302760ba460a8131077e1c7c06d80ad185a229445388a90fc62cdc4278b0b0b2a0474225804b0a4218a40608d71099a088c36a40d9809a19cc2b680e9092a061438e40a180020bac042400181a600bc0028b2101361c7c0f6804d0ce600044cf813b01d219e433b80b901b2028407f80bd039103fe38d81bd035a15b417e80ad164228d417882f701b604c40018961032a112c314853101f2104c2ff8eb31ec6083429081410a320304448810702060e141fe82cf0daa21fc41287e3160a1dd207cc9610c1210440e081b9029e086206cc56d05fa02b4590870b146a13442cd80d90c5214c4585884b109221344238825103e2cdc51e8db90f7e154c5e9872d02f6277206cc6050c0612840ec8051037e07a2061c141038a12646a8400185fa034c0f6804d000a029c38f86730002036c061856d01d21c7417981230142127c2138a488187026c0f6804d000a029c01780d30e3e000405e80db0cf21b9417e80ad164228d433980c301b218a409d80e90cee0bcc091844b01f2104c304841103d20a6c38e81c30a32148406f808881f314c42758827148e2cdc40988490daa318c2308b0b0baa08b42d388d902a2054c0c340c38136001433c8b210b3603e4061881f1092312207cc59b01a6001405380010dca2c8404d870b146a04ec2988b0b109621244238825103e28f46dc85530e5a119c5b840d98e3e034c00280a7000207b4026802f0ce6180c06d80bd122a102c1db87f70c4605a4033832f191d034e017871f03da013406980bd1aee036a069c1ed009a00bc32086730c06104c0f98b7501d21c7c0028b21014e026c0278c2d114a2094069899f017215b425080570296258466d81bd08160af426880f909d5034e04d867303da001401780e9009e30b445287d7104a01343208605038e180c20986770cf231fc0428b21146a138c10b877310121dac06980d9096a2cd40478d77026103660348a350ee61dac45288110e3e190410e803f0a62043c22c40d381361c7c61688a50fae071c590804d0c8208740318131166a00fc590809b185a229438f804d0c82029c3858c771022104c3068eb30a62116421b87f70952017c454884f114a20442988459088a16846138a450ada0732031c20f01b1013e02681f30c821814301871f077a018c034804f01a6267c1df8131041e31aa069c0b919b626aa031c04d0c82180c38f806308163a440148d77017204c4054c3bf133d018e38f804d0c821fda017c21b0ce607b40268005005e018c069809b003e2c8405380a901d20e7438e81bd035a015c0f18f6702fa083430483891d660502069c1ed009a0014017806307aa1c7c068801f1642029c04d899f01a604c410d80e90e16177c4f588a318ea1fc445287a318ee1f8c1df8a350cf219dc08f8b8d06de097c1308bc50ea2085c0908579029203fa08fc3bf0e1619cc1c6871d037a06b402b81e302fa095c1ba814d042e) (q (ReplayFast.packedGroup 6 0x2ca203ec4d1148e207c277807d0f7d063e0448518820706b4081418d8d0219ac33488871d661e52034c069122906262f181370389061e528891482fb05f476941858cf62b5a0c1c7270d3605ca0bec2f31239059e19481f881a7059c0e281cd0a76034a0bdc13702b6140c27e80b3012105d6072804d0136047459c4169923e140a0b3c4010399034e3bc80d2829b053427f415b82ae316c0e2414d83f207dc27e40678f6a073c03384bf169905162e1895480ab2cb40f9842b16f638f2029c631031100260a680090e7a08840a4816d028a026a004c587009a00244f38b4704420394002809b1672047408d84971869001602a805316be27bc1ce8004801305342c38053028a026c5af89ef0e7a0e745a3899f02b60024098415b80aa053e17986a3122905362c38055043e0eb41a880b5022201ca0a2c587028a30d439e8413092e10ac5a382210236013409780e5198d05163278001011e04740a2814d025e1cf4345842b165a2d1c67e80ac829b0524095804c8293161c39e868b08562cb405c80ba825718dc09541458e7a0882095cb3905cd035e61e8bc109862c5a069c3290a0502fe0da80b9029e0f2c05f809109fe0bac3bc81c5097e055a05fc1b5041a07340e281c1026e0bac06985e31a82336203bc56d036a166c3868077188501ae6c2851880b31a6c0a2813a80870684334401783a617ca006c4d10255001e440807a800b003c0cb8d8702ae07340c780be800701644f38b4701d2001400381310146003459080030172005c38e849f0086026c07d81970cd2055c5dc81cc8087267c327869f00d6000407281d4802f279c5a380e9000a003459080030172267c38780590262001c05180090136000409d8c570c6e005a004c59b11ba22a442788a30fe22294417870f077e28d407680fb0e3a023c013838d19ae135c0048c370ba630cc1b7804904b22362001c0e9001a2c844f38b4700b2036c00280070262000c051856d16f606d40f9859b009a039459c809b01f6023c01382ab1096211c4178a3d063d00364f38b4700b2036c0748085000a04c400186f300f2010c0de81ad00ae003404d813b147607cc026400d8146000c09880850de601e40de81ad00ae15b429884e1000a003c03d899f077e1c3c06b8257001a07cc0798148801b028c0028131010a1bcc03c81ad037a015c007807b133e00344f54149914a228c41287f109da0bfc1b740d78e1e14c42708131000a000c051817d1b2a071c0f1869b009a039407989eb03aa2294451885b104a17bc27284ec80f709b476c814f03723372006c131010a1bcc03c8003014606b424f81bd00ae001417081d7001e15b429884e1146a001c34d86690cd636fc75981a1038609a4148899f00f600343ca870f11ba2e0c06b804d01ca03cc08e810f177a14843cc8437179a115c0e58c5080f314c4386859b09a215bc585884b1092211c412881f147a13ac2a98aef0e4e00bc20d8415095e2f8a021c05913ce03a400280030146010c07484e113ce2d1c02c80db000a04c4001809b027628ec0268b2d023e02e438e8eb31146267c1c68da902ad010e27080b9001e01e438e849f075e065c2538d8702ce2b34021405993ce036c5a380e9000a028c00f814d133e0e740bd80a7164202e429886a50c62021451a8005000e03b40988003043a028c2b681530136056c0aa884b114a2c2c02c859b0e5206f40d686e70dd2015c136814902fa01340e3885c82ab1a94318815b050e09cc0c18531104a2044433816919722e6c04f8175035e105c0aa846082b714c4352863110fe2214412886702d2213c65c809f161617542d3815a830714c435286310d9e0b3443f88850b4e20944338169109e32e404f85d502b7056c3d4819e82a71a943188a350c9e1c2c2ef80010b161b3c2d3887f10fa219c63a815282f7007c3188005014603d438e809b000206240da416990ce209429886a50c6232e427786e90dd6162c2d38152829b007c35286310262021451a8003043a028c1df870f1156075445288a3114e000441288670fe22cdc32780f5173609cc143816916420dd41b78531029a0bfc0ba8577035e13b20bac74f053206420b4c1d50daa0a1c00082a505b2193c3e0826482b72e6c0a985e10ea1054e5cd86110c1e07fc21c414985c20e641368ef2828b19a409ec1a112c1043e35583cc805f0dfc55d83cd0e4d003e35a810e801714ec0f9864116f603aa002c005000f04c40178084800b0014026812f0ce604c4051808501ca279c5a380db0016026c347813b02261c2c04080068017002c00780a30a622c8407d80e88017003c28289e7168e001407280ed009a04bc3398003043a028c09e86eb01d2002c07d8b2101e6134c68685f10d4a1aa442f88151ac21184222803f10121d9a005c0a3000a03a4098804d01ca279c5a380db010204f437586e9010a04bc339809b0276001e62b86cf000e21fc43e887b0396074c42d8871147a17c432b8ac300162bba09ec0e90146000c098800513ce2d1c06d800f01ca03b4339821d014a020409e880f10fa228c3678abb0d5204ec3bd80fb0ece03cc547413d8146279c5a380a5001e036c00280e5010a013409786731066044c07d8b2101e604f205fc00d04de02fa09ec79b148e0a046424045819e033408a400f8146279c5a38003043a04c4002812f009a) (ReplayFast.packedGroup 6 0x2c82010c04d025e00340898b4701361c2c09d80010042037406880e50d9e21fc43e885b10e2237c32a841308c61ed448a4021968e003404d804d01ca2ce42ca859b035d0036051800d004217ac01182f1005e029c05d80d1006e063407186b50c3227246f040378042008c178800d005e029c05d8b210d022d1c03a80370246079c0d08f07041a063a01bc0850b3606ea017cb4705e2267c3878681014603ec0c3819705e601d40f48f7d0b3601441d7846316be15b407a8c4302da212405d881f0dca154a011c021001a2d1c06d81310046029c59080bb00f201ea011c1310006036c010800d015a2d1c0cb859b0046267c05d83bf11ba05b4452801f0fc60eca011cb470042065c2cd870d014603ec03a8681073a02e40c1856d1a4d00860068085025e008401780330dca1b8c59080ad009a07440518037068a037c17880e7004614c403f8c470ada15bc42f876109e202545118068806f2c84574807480670bc405d402f804204bc0068085014603ec17880bb0dc603446f3844b007600bc3118595065e1482017c0ad00ea0cf402681d1156600ec057803d0c4607c411887b90f7a1e6c42c884f0bee0c2c56a85cc8043021400680ad009a0744559812f168e036c0018131017608140ca8b210042007c0fd85d702fe2a34432886b10da2164527884f0fd20c2c1d984e709d21c842e64021968e003409780db01760654590813100f20702006cb4701460084590802f02b2007c006814f05e215b44cf870f10a200a2006cb47014600bc0ac801f0d4a034418e80211642029c10e804d0072175c00682f1133e1c3c039809701da037c01b833f0066148c3f6820d0eda148401f80aa80e72d1c01780850042029c59080a302b2034400f804d001a0bc44cf870f0bae00e43528a35012e037c0198d0d0062083433d867d00e61f644538c6d16e21ca204bc0211642021403a809d168e00bc0518159003e01342eb86a500ba0104686867301460d0c0d982f30ada34545fa81f1104228bc546402f80422c84053821d0c9e2d1c04280db000604c4017801f012e17ac03c807b133e22ac45288a7104a1f5c59b8c6d013203b431886a5146a055436782870aee064204ccb2100ea01c40e14097968e007c3528a35009a00e42eb800d000e267c38783bf11561ac445288a703fa216c3eb87a3166e057c6368bc503250036386859b001900be00180db00422d1c04280a3005e1a0432081f3085a025c10a820d020d025e0988b21008f029c03c402f8262036c59080a7168e28d402680e701ca01e42988007133e1c3c017879b10b21a540168c6d0dd62f1411485f0805f1f8440788a3075100b63cd8a4710662b6c6dc80988043028c07a80a301f60404098800301b601d40dc804d025e2d1c04280e5000a02bc386859b012e005c2b680770e2e1c6c62183bf108e267c51e8182802f207c42c879b168e166c3868a35008e1bac26f84dd030a005c4cf88dd16a222a442785d30b9a03bc2a58309061632cc144802c802f2d1c051839d01722d7c3398147005e005c01040978146212445185d30e4e1cac46e81990d360ef44cf839d02ba2582023cb470b361c3451a8859103e20cc023899f16a203540628af1177a08a40174047968e28d4051836b073a02e45af8673028e00bc3fc8bbd012e202c0238392805f00bc45288a70fc62cdc5dd810f0d9d025e5de8771012e074c18540f18146044460a85870b12112c0b284f701e1059e051839d0bc61c5c0d2813702dd027e22b84ed0962027c03740678c82028c15880550d16019c4b040b5814602d41e883cf047e05f209ec1b50122059a069ced301420f4411f4005836a001c05180f502ce0014048849f01a61c745af820d0a222da409e86b717210656051803b01ea06544b04141828a028c1d6825b0d0206ac0f282eb182a116c3ca8eb3084e278477c81d910e6131c5a981408053028c340807b01b2053c10a81bd1d423acc0e28028831302e407fcaef0b2a062203dc681014603fc10a81ad00f5065e0da80a30372096c24f842b032e23ea0e2c6691df221cc2638d3f0281053e17880a30d02096c24f83af029d03665e781590d6a03620b4c1b5038a1de40b44063868619046348062830f1a040c341c3813a34f459a838d038506a64b0844b011203c203dc07b035207720e1c25b038e15b46398794838303fc0de800e828b295c05183ad028a1c720dfcc1501460eb470381e503722bec67a41898e2e06220dcc6810146015407a41018146056407a40b781460eb405b81b516bd01ce06f88691026148421b80728197083c38787270d362d5431340b58146083c0508915069237340be8ed305b6102c5bd810080e721543cf898e8097028c1a883ad016a0a3c07a8057182a01cc1cf803b15621a24337804b0f19015e05180f501960442007c9ef014602e400781ad00f6015a041c0a3073a020a03ec70d0ade2aec017879d00f906760da80fe8117028c0458111169e067460a41b381460f7438e419d8342079c208413d8d12028c049808d033a055c0b7820d0cca19841f88b62800f03fc05181bd035a27bc02b826d000d03fe051839d16be04f407f41b1977a17c20b3c4fd02ce13fa0d7c1b501a506ae4a880a2813313c42fa809915e1069e01d804a833f118c69941038b2a040a0cec103038a06f402b419b8aee)))) (q (q (ReplayFast.packedGroup 6 0x1405680030e1600d400080a30352258417b80ed03be112c3148add10fe21ec44288250fc6204451e884f03022bbc0c480ff0ada03e42ea8413013d003e5908131014e0052005c0a30e7a013459080a7010a00140568007026228d45a3800b001a2acc047811d0176133c00c807500f2020c4f7800f00b2007c0fd8d2d151a18541e283c710ca110c39889e280172c840428007000a000c5a3809b0e16044c00080ad009a0744559813b149e172a003c2e901461cf40038b4701361c2c000813b000a02b417880bb01c221c443e8adc800f2d1c0038005015a028c340800d011e047400484d705e202ec4cf86dd014e004c0b6813f030e007c31488870d4a14543358881114a228c3648867103e0a8c0fa8441102e006c094812702290026002807b032e029c05d400781461cf41748005025e00ca002c00b000a276405e400581460b9c002800b011e005c0538b21099e001c04d80090262004400f81ab0c820214001870b011e2c8426780a70e3e28d408e8f411a8a043445288a3147a309c06780cd019231dc3f88d59004a15bc2bb857900ea0254096899f02ce0722008c00b023a303a004c0070136005c59080050016023c0518009003e058c05080c102190026003813b01360004005808f0bbe1aca003c0171642029c00285eb01461a04004801f0c82036409880e300f2001a004c00b023a005c590808f002204c40048a3e80231c7c002800b002e3d0404780110051005e38f80050016023c0dc8001013604ec713801f002e06ac09880030042023c2d484d70e16009c6a281790f56229445388a901921f8c4178b37109e1b4c66b8bad00910086002871f0016023c0dc809b1c4e005c00f81ab000604c4320813b0002028c0da8055023e178c45288a702f61f8c59b899f029a05ac369809103e20b3c1ad80b30346093200bc01f0372087405183430162018c0b18d170666379c0208105081603f4280400581460b9c0268005003e002c702808e800b002c4ec8b4702ea00144ec8b4705e2002c0478017016a002c0518343004e0bc4107804105e604f46f382e91a2a00840608d7902f2019434d817c80430bc45a480d30c2e05f200bc00b000a009c07289d9168e0bc44cf870f023a01340478a35014e2c8407984cf002e0ba40168084802f203c45180ca8013002c7a08b21014e0474047882d105e2294551899f00fa001a002c00b023a013405180050256026a002c0e502620134005808f146a028c4ec8b47000a03b400b800900ae127c0978003004206d40ce871d16be267c33980a5010202cc55180870272140c45280cf019a104c42d81b113c50086076801700ae04bc005802701ca047404784d70e1a1eac0178021106620b44248cd700910086005808f01ca03b400b802f004e135c38687ab009a17742ed8021133e01140bc8e2d02661a6c0bb813502e500be38683c50d561f3415386b080432a8c04388a5114e01143f18b370d562dca00bc00b004e039408e804d011e28d410e80a7164203cc01084cf00f20334003899f1546171c4528af110221d9c547400593b22d1c098800b011e01d40648021002e04bc00240178146044417580a900ed00160988b470016023c03a80c90042009c072811d009a0214001800516a2326c0bc899f105a1a6c0b080168043002c04780a7164201e46468007105e01844cf400b80422764005802385d2036a010c0a300421cf45a3802305d206ac1758131003e267c31886a503aa00040a081be8047028c39e8b470046000404d813b005e00c401c804d006e1b3c08d887d08c621c45614031805e008c04d80a300421cf45a38031006f01340728b388063028c2cd81b5022100be011811301461cf45a3813b000201346868b2080470084051802301ea337c051815901e1008e01080a71642008c026801f0bae028c39e8b470d4a0174686867305d2028c1d6871d069e04c403c821505c2078432d4023814605640988b21014e008439e8b4700f2022a010c0a30e7a002e5a38021001603746bb80d0801700845a3800d0276026c000800b1aee007c01180a716420bc44cf80530bbe1c2c31880310d9e21fc43e887b18ee1e8c4388a3d09aa17b45c1810a804700840068d77003e028c1a18b470276026c000863100a61b3c0da887b01ae28f40b485950f41002e0108b47001a021400181310016029c5908023002b007c09d809b0002054c318856d002a1b3a011c6411642029c0988b4701361c2c0518acd00f2008c076835b005e112c6a9808d012638fc0f180c3042a14440ab815b022e0694362402f8c8204c42f58b4701361c2c09d80a31baa1fdc0f8805f009e1ac2011cb2100ea0224035844b1aa6343c0e3899f161e0efc115400b826200845a3800d0276026c000800b003e18c402986cf036a005643d8a3d023d002e0988021001a2d1c3208023002a14ec00580eb0d1a23da011c6410276026c000812103d62cb41df82b1133d005601080410c8204c40018b47001a04ec04d8001010a028c0a48015036a015450d811f0d1a229c59b86d3059e093c0a5802316d2024c6a881568047028c05f813719b9005603a860d0262087409d809b000228d42cd806715de267c45288a3114e0efc5a887d70fc621c461c8b370642031406384210da60a9c00a81b703b500865a3800d0276026c02680211476) (q (ReplayFast.packedGroup 4 0x267c6748c5880132c8400280ad000e04c405380a300060134559873d168e003c4cf870f0026005400f8011023a3d0400440158d4a175c0c54009800e000c590800901461cf4007899f026200145a3801302322374454884f002a23ac2b68ccd0022023a00ac0ad026201d40d383d3011d004e051873d168e001455980ad02621bac267808f0022007c35281091155004600281a6801f0bac001400993b2026c0008005000e04c40018b4715660bac62b899e8007028c39e8009000a02b4003813101462d1c001800f0d0204fc0cb800d0c52166c04784d7002a267c05d88dd0dba05b4452801f10ce081a007c003168e002400280ad000e04c4000809b027633a4577811f0b3606d2001cb47001202140038131000a02b4001812f009a003c559800d0176023c08e819d0e1a135c01a8011004e176c2ee8012802b067438680a3073a1c740c1856d16f6228c0cf8ed88027023c26b870d023a28d43d58045194a38b4099882f00b60f1c037884b19ad00460ce870d01460e7417c87a30ce622940c1400f810a0014056804d168e002e04d813b06050026590853101461cf40058b21014e001c0988b47001e01e4004400f814e001405d809b00022d1c00280ad001e33f4047400f800e002c5a3800f000e04c404280a71642002c5a3809b00f2) (ReplayFast.packedGroup 3 0x22431e8add007a21fc3cb881101ee294c22f40098e7a0342003c003010a013400280ad13b202f45a3800d0015000e0038003001227640078145168e004c03a80110b36040c08d80b7036a12540d08cd8802705140254011800600244ec8b4705d6267c003813111ba22943f18145000a04641df80ad06762aac0d3808e8013028c00183ad000e001409880ad164200244ec8b47001e1a0412d856d002201ec10a88f9133e2a2c3148413182a010c34d806d13d614c411f88a511520d9c0b888251022213c2768c63161617540a88200802327645a38b21000e011c098400f93b22d1c00280ad000e04c4000809b001e))) (q (ReplayFast.packedGroup 2 0xaa004c003014600240018b21010a001405686e50dc61b6437089d901b602f45a3800b05e2037c4cf800d0002026c09d853115ba21fc43e8885104a21c442786550cae118c130825d122a0ffc22587b50a42104c2ca84f103360072005c0031642021403a809d000a02b419e80bd168e01c400680010136) (q (ReplayFast.packedGroup 1 0x1c2f5800909c21cf406880db017a2d1c1108075015e0034178833d0c7a00f4000809b0276267c367812510fe21f43eb8871084231e432a81430916) (ReplayFast.packedGroup 0 0x748003000227640114001800600140568a350dc61b6437080a3010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h36 h48 h56 h60 h62 h100 h105 h113 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,Z919,(R u1 Z1644 1),Z2586⟩,⟨⟨(R u1 Z377 1),Z3829,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1067 6),Z1895,Z2784⟩,⟨⟨Z557,Z4013,Z557,Z557⟩,Z1283,(R (R Z2167 u105 105) u122 122),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z704 7),(R Z4097 u32 32),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,Z2362,Z3386⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3707,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z954,Z1710,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z442,Z3881,Z442,Z442⟩,Z1105,(R u70 Z1949 70),(R u56 Z2809 56)⟩,⟨⟨Z583,Z4034,Z583,Z583⟩,(R Z1344 u25 25),(R (R Z2222 u105 105) u123 123),Z3227⟩,⟨⟨Z768,(R Z4129 u60 60),Z768,Z768⟩,Z1513,(R u48 Z2388 48),Z3446⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3743,(R Z189 u100 100),(R Z189 u100 100)⟩,Z986,Z1760,Z2677⟩,⟨⟨Z474,Z3926,Z474,Z474⟩,(R u71 Z1148 71),(R u71 Z2000 71),(R Z2853 u120 120)⟩,⟨⟨(R Z628 u69 69),Z4056,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,(R (R Z2270 u100 100) u112 112),(R u128 Z3303 128)⟩,⟨⟨(R u65 Z830 65),(R Z4156 u62 62),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,(R Z2430 u112 112),Z3519⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3783,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1022,(R (R u36 Z1825 36) u40 40),Z2729⟩,⟨⟨Z516,Z3966,Z516,Z516⟩,Z1200,Z2117,(R u57 Z2919 57)⟩,⟨⟨(R u70 Z667 70),Z4076,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,Z2317,Z3337⟩,⟨Z882,Z1581,(R u57 Z2502 57),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,Z928,(R u1 Z1659 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z396 65),Z3835,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1074 6),Z1905,Z2788⟩,⟨⟨Z564,Z4018,Z564,Z564⟩,(R Z1292 u25 25),Z2191,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4113,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u89 Z1471 89),Z2374,Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3713,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z965,Z1727,Z2647⟩,⟨⟨Z451,Z3885,Z451,Z451⟩,(R u7 Z1118 7),Z1958,(R u56 Z2814 56)⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,(R u89 Z1350 89),Z2227,(R Z3233 u64 64)⟩,⟨⟨(R Z789 u112 112),Z4134,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1518,Z2394,Z3471⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3759,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z993,Z1784,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z484,(R Z3934 u60 60),Z484,Z484⟩,(R u71 Z1155 71),Z2005,(R Z2857 u120 120)⟩,⟨⟨(R u6 Z635 6),(R Z4061 u62 62),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1409,Z2276,Z3317⟩,⟨⟨Z847,Z4161,Z847,Z847⟩,Z1561,(R u48 Z2436 48),Z3540⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3789,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1034,Z1869,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z524,(R Z3974 u60 60),Z524,Z524⟩,(R u121 (R u89 Z1246 89) 121),Z2135,(R u57 Z2924 57)⟩,⟨⟨(R u70 Z676 70),Z4081,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1425,(R (R Z2327 u105 105) u125 125),Z3352⟩,⟨Z892,Z1585,Z2511,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,Z937,(R (R Z1687 u105 105) u113 113),Z2616⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3841,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u70 Z1089 70),(R u6 Z1923 6),(R Z2801 u120 120)⟩,⟨⟨Z573,Z4023,Z573,Z573⟩,(R u89 Z1298 89),Z2201,(R u57 Z3122 57)⟩,⟨⟨(R u71 Z729 71),Z4118,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R Z2379 u112 112),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3721,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z975,(R Z1743 u100 100),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨Z459,Z3910,Z459,Z459⟩,(R u7 Z1127 7),(R u7 Z1976 7),Z2824⟩,⟨⟨Z610,(R Z4045 u60 60),Z610,Z610⟩,Z1365,(R u48 (R u36 Z2234 36) 48),(R u128 Z3245 128)⟩,⟨⟨(R u1 Z795 1),Z4139,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2419,Z3500⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3763,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1001,(R Z1795 u100 100),Z2706⟩,⟨⟨Z495,Z3938,Z495,Z495⟩,Z1164,(R u57 Z2070 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4066,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1413,Z2294,Z3321⟩,⟨Z860,Z1566,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3550⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3803,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1045,Z1880,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z532,Z3978,Z532,Z532⟩,(R u121 (R u89 Z1255 89) 121),Z2141,(R u57 Z2955 57)⟩,⟨⟨Z686,(R Z4087 u60 60),Z686,Z686⟩,(R Z1451 u25 25),(R u48 Z2331 48),Z3373⟩,⟨Z898,(R u128 Z1623 128),Z2562,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z947,Z1699,Z2627⟩,⟨⟨Z431,Z3866,Z431,Z431⟩,(R u70 Z1099 70),(R u70 Z1940 70),(R Z2805 u120 120)⟩,⟨⟨Z577,(R Z4029 u60 60),Z577,Z577⟩,Z1312,(R (R Z2217 u105 105) u123 123),(R u128 Z3199 128)⟩,⟨⟨Z739,Z4123,Z739,Z739⟩,Z1509,(R u48 Z2384 48),Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z980,(R u36 Z1749 36),(R u56 Z2660 56)⟩,⟨⟨Z468,Z3917,Z468,Z468⟩,(R u71 Z1139 71),(R u71 Z1991 71),Z2846⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,Z1378,Z2252,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z811 1),(R Z4151 u62 62),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1531,Z2424,Z3509⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3776,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1006,(R (R u36 Z1821 36) u40 40),Z2723⟩,⟨⟨Z504,(R Z3953 u32 32),Z504,Z504⟩,(R Z1184 u32 32),(R u57 Z2078 57),(R u57 Z2914 57)⟩,⟨⟨(R u6 Z651 6),Z4071,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,Z2302,Z3328⟩,⟨Z873,Z1575,(R u57 Z2493 57),Z3568⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3823,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1055 u69 69),Z1886,(R u56 Z2757 56)⟩,⟨⟨Z553,(R Z4009 u60 60),Z553,Z553⟩,(R u121 (R u89 Z1261 89) 121),Z2158,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z697 7),(R Z4092 u32 32),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R u48 Z2342 48),Z3380⟩,⟨Z905,(R u128 Z1632 128),Z2567,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R u1 Z16 1),(R u1 Z16 1)⟩,Z921,(R u1 Z1647 1),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3830,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1069 6),(R Z1900 u69 69),Z2785⟩,⟨⟨Z560,Z4015,Z560,Z560⟩,Z1286,(R (R Z2168 u105 105) u122 122),(R u128 Z3095 128)⟩,⟨⟨(R u71 Z714 71),(R (R Z4099 u32 32) u60 60),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u89 Z1465 89),Z2363,Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3708,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z956,Z1718,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z443,Z3882,Z443,Z443⟩,Z1110,(R u70 Z1950 70),(R u56 Z2810 56)⟩,⟨⟨Z590,(R Z4035 u32 32),Z590,Z590⟩,(R Z1345 u25 25),Z2223,Z3230⟩,⟨⟨Z771,(R Z4130 u62 62),Z771,Z771⟩,Z1514,(R u48 Z2389 48),Z3454⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3749,(R Z190 u100 100),(R Z190 u100 100)⟩,Z987,Z1763,Z2682⟩,⟨⟨Z475,Z3928,Z475,Z475⟩,(R u71 Z1150 71),(R u71 Z2002 71),(R Z2854 u120 120)⟩,⟨⟨(R Z631 u69 69),Z4057,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1406,(R (R Z2271 u100 100) u112 112),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z4157,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1550,(R Z2431 u112 112),Z3524⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3784,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1025 u5 5),Z1852,Z2730⟩,⟨⟨Z519,Z3968,Z519,Z519⟩,(R Z1212 u120 120),Z2122,(R u57 Z2920 57)⟩,⟨⟨(R u70 Z668 70),(R Z4077 u32 32),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1422,(R (R Z2323 u105 105) u125 125),Z3339⟩,⟨Z884,Z1582,(R u57 Z2503 57),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,Z929,(R u65 Z1670 65),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z399 65),Z3837,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1076 6),(R u6 Z1912 6),Z2796⟩,⟨⟨Z566,(R Z4019 u32 32),Z566,Z566⟩,(R Z1293 u25 25),Z2193,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z723 71),Z4114,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R Z2376 u112 112),Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z966,Z1736,(R u56 Z2648 56)⟩,⟨⟨Z453,Z3886,Z453,Z453⟩,(R u7 Z1120 7),(R u7 Z1971 7),(R u56 Z2815 56)⟩,⟨⟨(R Z601 u5 5),Z4041,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u89 Z1359 89),(R u48 (R u36 Z2228 36) 48),(R Z3234 u64 64)⟩,⟨⟨(R Z790 u112 112),Z4135,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1519,Z2398,Z3472⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3760,(R u70 Z271 70),(R u70 Z271 70)⟩,Z998,Z1786,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z487,(R Z3935 u62 62),Z487,Z487⟩,(R u71 Z1156 71),(R (R (R Z2062 u100 100) u112 112) u120 120),(R u56 Z2860 56)⟩,⟨⟨(R u6 Z638 6),Z4062,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1410,Z2281,Z3318⟩,⟨⟨Z854,(R (R Z4165 u60 60) u62 62),Z854,Z854⟩,Z1562,(R u48 Z2439 48),Z3545⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3791,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1037,(R Z1874 u5 5),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z526,(R Z3975 u62 62),Z526,Z526⟩,(R u121 (R u89 Z1249 89) 121),Z2138,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z677 70),Z4083,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R (R Z2328 u105 105) u125 125),Z3353⟩,⟨Z894,Z1586,Z2541,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,Z939,Z1693,Z2618⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3845,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R u70 Z1091 70),(R u6 Z1924 6),(R Z2802 u120 120)⟩,⟨⟨Z574,Z4025,Z574,Z574⟩,(R u89 Z1300 89),Z2203,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z730 71),(R Z4120 u60 60),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1505 u32 32) u62 62),(R Z2381 u112 112),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z977,Z1744,(R u56 Z2654 56)⟩,⟨⟨Z460,Z3912,Z460,Z460⟩,(R u7 Z1129 7),(R u7 Z1977 7),Z2843⟩,⟨⟨Z612,(R Z4046 u62 62),Z612,Z612⟩,(R Z1373 u123 123),(R u48 Z2236 48),(R u128 Z3246 128)⟩,⟨⟨(R u1 Z798 1),Z4147,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,Z2420,Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3767,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1002,(R Z1797 u100 100),Z2710⟩,⟨⟨Z496,Z3946,Z496,Z496⟩,(R u56 Z1167 56),(R u57 Z2072 57),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4067,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1414,Z2297,Z3323⟩,⟨Z863,Z1569,(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3563⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3805,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1048,Z1881,Z2753⟩,⟨⟨Z540,(R Z3989 u32 32),Z540,Z540⟩,(R u121 (R u89 Z1257 89) 121),Z2143,(R u57 Z2956 57)⟩,⟨⟨(R u7 Z688 7),(R Z4088 u62 62),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u25 25),(R u48 Z2333 48),Z3375⟩,⟨Z900,(R u128 Z1626 128),Z2563,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3668,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z950,(R u36 Z1704 36),Z2630⟩,⟨⟨Z433,Z3868,Z433,Z433⟩,(R u70 Z1100 70),(R u70 Z1941 70),Z2806⟩,⟨⟨Z578,(R Z4030 u62 62),Z578,Z578⟩,(R Z1321 u122 122),(R (R Z2219 u105 105) u123 123),(R u128 Z3200 128)⟩,⟨⟨(R u48 Z746 48),Z4125,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1510,(R u48 Z2385 48),Z3441⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,Z981,(R u36 Z1751 36),(R u36 Z2663 36)⟩,⟨⟨Z469,Z3918,Z469,Z469⟩,(R u71 Z1142 71),(R u71 Z1993 71),Z2847⟩,⟨⟨Z622,(R Z4050 u32 32),Z622,Z622⟩,Z1383,Z2253,(R u128 Z3291 128)⟩,⟨⟨(R u65 Z821 65),Z4152,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1533,Z2425,Z3512⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3778,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1009,(R (R u36 Z1822 36) u40 40),Z2724⟩,⟨⟨Z506,(R Z3954 u32 32),Z506,Z506⟩,Z1190,(R u57 Z2080 57),(R u57 Z2915 57)⟩,⟨⟨Z656,Z4072,Z656,Z656⟩,Z1418,Z2304,Z3331⟩,⟨Z875,Z1576,(R u57 Z2496 57),Z3569⟩⟩,⟨⟨⟨Z368,Z3826,Z368,Z368⟩,(R Z1056 u69 69),Z1889,(R u56 Z2765 56)⟩,⟨⟨Z554,(R Z4010 u60 60),Z554,Z554⟩,(R u89 Z1263 89),Z2161,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z700 7),(R Z4093 u32 32),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R Z2354 u62 62),Z3382⟩,⟨Z907,(R u128 Z1633 128),Z2579,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3635,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z924,(R u1 Z1650 1),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z383 1),Z3831,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1071 6),(R Z1901 u69 69),Z2786⟩,⟨⟨Z562,Z4016,Z562,Z562⟩,(R Z1290 u25 25),Z2170,(R u128 Z3096 128)⟩,⟨⟨(R u71 Z717 71),(R (R Z4100 u32 32) u62 62),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u89 Z1466 89),Z2365,Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3710,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z962,Z1724,(R Z2645 u123 123)⟩,⟨⟨Z448,Z3883,Z448,Z448⟩,(R u7 Z1113 7),(R u70 Z1951 70),(R u56 Z2811 56)⟩,⟨⟨Z592,Z4037,Z592,Z592⟩,(R Z1346 u25 25),(R u48 Z2224 48),Z3231⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,Z1516,(R u48 Z2390 48),Z3469⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3756,(R u6 Z261 6),(R u6 Z261 6)⟩,Z989,Z1772,Z2688⟩,⟨⟨Z477,Z3930,Z477,Z477⟩,(R u71 Z1152 71),(R u71 Z2003 71),(R Z2855 u120 120)⟩,⟨⟨(R Z632 u69 69),Z4058,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1407,(R (R Z2274 u100 100) u112 112),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨(R u89 (R u65 Z835 65) 89),(R Z4159 u60 60),(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1552,(R Z2432 u112 112),Z3531⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3786,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1027 u5 5),Z1860,Z2736⟩,⟨⟨Z521,Z3970,Z521,Z521⟩,(R Z1213 u120 120),Z2126,(R u57 Z2921 57)⟩,⟨⟨(R u70 Z670 70),Z4079,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1423,(R (R Z2325 u105 105) u125 125),Z3341⟩,⟨Z886,Z1583,(R u57 Z2505 57),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,Z931,(R u65 Z1673 65),Z2594⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3839,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,Z1079,(R u6 Z1914 6),Z2797⟩,⟨⟨Z568,Z4021,Z568,Z568⟩,(R Z1294 u25 25),Z2194,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z726 71),Z4116,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R Z2377 u112 112),Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3718,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z968,(R Z1741 u100 100),(R u36 Z2650 36)⟩,⟨⟨Z454,Z3906,Z454,Z454⟩,(R u7 Z1122 7),(R u7 Z1973 7),Z2817⟩,⟨⟨(R Z602 u5 5),Z4042,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u89 Z1360 89),(R u48 Z2230 48),(R Z3235 u64 64)⟩,⟨⟨(R Z791 u112 112),(R Z4137 u60 60),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1520,Z2399,Z3488⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3761,(R u70 Z272 70),(R u70 Z272 70)⟩,Z999,Z1789,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z490,(R Z3936 u62 62),Z490,Z490⟩,Z1158,(R (R (R Z2063 u100 100) u112 112) u120 120),(R u56 Z2872 56)⟩,⟨⟨(R u6 Z641 6),Z4063,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1411,Z2283,Z3319⟩,⟨⟨Z856,(R Z4166 u60 60),Z856,Z856⟩,Z1563,(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3546⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3792,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1039,(R Z1875 u5 5),(R Z2750 u125 125)⟩,⟨⟨Z527,(R Z3976 u62 62),Z527,Z527⟩,(R u121 (R u89 Z1251 89) 121),Z2139,(R u57 (R Z2929 u25 25) 57)⟩,⟨⟨(R u70 Z679 70),Z4084,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1442,Z2329,Z3357⟩,⟨Z895,(R u128 Z1617 128),Z2544,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3658,(R u65 Z32 65),(R u65 Z32 65)⟩,Z942,(R u36 Z1695 36),Z2619⟩,⟨⟨Z421,Z3854,Z421,Z421⟩,(R u70 Z1093 70),(R u6 Z1925 6),(R Z2803 u120 120)⟩,⟨⟨Z575,Z4026,Z575,Z575⟩,(R u89 Z1301 89),Z2205,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z732 71),(R Z4121 u62 62),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1507 u32 32) u62 62),Z2382,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3724,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z978,(R Z1745 u100 100),(R u36 Z2657 36)⟩,⟨⟨Z463,(R Z3913 u32 32),Z463,Z463⟩,(R u7 Z1130 7),(R u7 Z1978 7),Z2844⟩,⟨⟨Z613,Z4047,Z613,Z613⟩,Z1375,(R u36 Z2238 36),(R u128 Z3247 128)⟩,⟨⟨(R u1 Z804 1),Z4148,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2421,Z3505⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3769,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1003,(R u36 Z1801 36),Z2721⟩,⟨⟨Z500,Z3950,Z500,Z500⟩,(R u56 Z1170 56),(R u57 Z2074 57),(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4068,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,Z2299,Z3325⟩,⟨Z866,Z1570,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3564⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3806,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1051 u69 69),Z1883,(R u56 Z2754 56)⟩,⟨⟨Z550,(R Z3990 u32 32),Z550,Z550⟩,(R u121 (R u89 Z1258 89) 121),Z2154,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u7 Z691 7),Z4089,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u25 25),Z2334,Z3376⟩,⟨Z902,(R u128 Z1628 128),Z2564,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3670,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z951,(R u36 Z1705 36),Z2639⟩,⟨⟨Z437,Z3875,Z437,Z437⟩,(R u70 Z1102 70),(R u70 Z1944 70),(R u56 Z2807 56)⟩,⟨⟨Z579,Z4031,Z579,Z579⟩,Z1322,(R (R Z2220 u105 105) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u48 Z752 48),Z4126,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1511,(R u48 Z2386 48),Z3443⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3739,(R u36 Z161 36),(R u36 Z161 36)⟩,Z983,(R u36 Z1752 36),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨Z471,Z3920,Z471,Z471⟩,(R u71 Z1144 71),(R u71 Z1997 71),Z2849⟩,⟨⟨Z625,Z4052,Z625,Z625⟩,Z1389,Z2259,(R u128 Z3294 128)⟩,⟨⟨(R u65 Z824 65),Z4153,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2427,Z3514⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3780,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1013,(R u36 Z1823 36),Z2725⟩,⟨⟨Z507,Z3958,Z507,Z507⟩,Z1191,(R u57 Z2081 57),(R u57 Z2916 57)⟩,⟨⟨(R u70 Z661 70),(R Z4074 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,Z2306,Z3333⟩,⟨Z878,Z1578,(R u57 Z2497 57),Z3570⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3827,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1057,Z1890,(R u56 Z2766 56)⟩,⟨⟨Z555,(R Z4011 u62 62),Z555,Z555⟩,Z1269,(R (R Z2164 u105 105) u122 122),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z701 7),(R Z4095 u32 32),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u89 Z1459 89),Z2360,Z3384⟩,⟨Z913,Z1634,Z2580,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,Z925,(R u1 Z1656 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z391 u25 25),Z3833,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u6 Z1073 6),(R Z1902 u69 69),Z2787⟩,⟨⟨Z563,Z4017,Z563,Z563⟩,(R Z1291 u25 25),Z2185,(R u128 Z3097 128)⟩,⟨⟨(R u71 Z720 71),(R Z4101 u32 32),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2372,Z3405⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3712,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z963,Z1725,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z450,Z3884,Z450,Z450⟩,(R u7 Z1116 7),Z1952,(R u56 Z2813 56)⟩,⟨⟨Z596,Z4038,Z596,Z596⟩,(R Z1348 u25 25),(R u36 Z2225 36),(R Z3232 u64 64)⟩,⟨⟨(R Z787 u112 112),Z4133,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1517,(R u48 Z2392 48),Z3470⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3758,(R u6 Z263 6),(R u6 Z263 6)⟩,Z990,Z1783,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z480,(R Z3933 u60 60),Z480,Z480⟩,(R u71 Z1153 71),(R u71 Z2004 71),(R Z2856 u120 120)⟩,⟨⟨Z633,(R Z4060 u60 60),Z633,Z633⟩,Z1408,(R (R Z2275 u100 100) u112 112),(R u128 (R (R Z3315 u112 112) u120 120) 128)⟩,⟨⟨Z845,(R Z4160 u62 62),Z845,Z845⟩,Z1553,(R Z2433 u112 112),Z3534⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3787,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1032,Z1866,Z2742⟩,⟨⟨Z522,(R Z3973 u60 60),Z522,Z522⟩,(R Z1214 u120 120),Z2132,(R u57 Z2923 57)⟩,⟨⟨(R u70 Z674 70),Z4080,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1424,(R Z2326 u125 125),Z3351⟩,⟨Z889,Z1584,(R u57 Z2506 57),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,Z933,(R u65 Z1679 65),Z2615⟩,⟨⟨(R u65 Z405 65),Z3840,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1086 70),(R u6 Z1915 6),(R Z2800 u120 120)⟩,⟨⟨Z569,Z4022,Z569,Z569⟩,(R u89 Z1297 89),Z2195,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z727 71),Z4117,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,(R Z2378 u112 112),Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3719,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z973,(R Z1742 u100 100),Z2651⟩,⟨⟨Z457,Z3907,Z457,Z457⟩,(R u7 Z1126 7),(R u7 Z1974 7),Z2823⟩,⟨⟨Z609,Z4043,Z609,Z609⟩,(R u89 Z1362 89),(R u36 Z2232 36),(R Z3236 u64 64)⟩,⟨⟨Z792,(R Z4138 u62 62),Z792,Z792⟩,Z1522,Z2401,Z3498⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3762,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1000,(R Z1794 u100 100),Z2700⟩,⟨⟨Z493,Z3937,Z493,Z493⟩,Z1163,(R u57 Z2067 57),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩,⟨⟨(R u6 Z642 6),(R Z4064 u32 32),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1412,Z2285,Z3320⟩,⟨⟨Z858,(R Z4167 u62 62),Z858,Z858⟩,Z1565,(R (R u48 Z2458 48) u64 64),Z3547⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3801,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1043,Z1879,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z528,Z3977,Z528,Z528⟩,(R u121 (R u89 Z1252 89) 121),Z2140,(R u57 Z2954 57)⟩,⟨⟨Z682,Z4085,Z682,Z682⟩,(R Z1450 u25 25),(R u48 Z2330 48),Z3372⟩,⟨Z896,(R u128 Z1622 128),Z2547,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,Z945,Z1698,Z2626⟩,⟨⟨Z424,Z3861,Z424,Z424⟩,(R u70 Z1095 70),(R u70 Z1938 70),Z2804⟩,⟨⟨Z576,Z4027,Z576,Z576⟩,(R u89 Z1303 89),Z2214,(R u128 Z3198 128)⟩,⟨⟨Z735,Z4122,Z735,Z735⟩,Z1508,(R u48 Z2383 48),Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z979,Z1746,(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨Z466,(R Z3914 u32 32),Z466,Z466⟩,Z1132,(R Z1979 u40 40),Z2845⟩,⟨⟨Z616,Z4048,Z616,Z616⟩,Z1377,(R u48 (R u36 Z2241 36) 48),Z3257⟩,⟨⟨(R u1 Z808 1),(R Z4150 u60 60),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1528,Z2422,Z3508⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3775,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1004,(R (R u36 Z1820 36) u40 40),Z2722⟩,⟨⟨Z501,Z3952,Z501,Z501⟩,(R u56 Z1176 56),(R u57 Z2076 57),(R (R u56 (R Z2885 u40 40) 56) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4070,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,Z2300,Z3327⟩,⟨Z872,Z1572,(R u57 Z2490 57),Z3566⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3816,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1053 u69 69),Z1884,(R u56 Z2756 56)⟩,⟨⟨Z551,Z3995,Z551,Z551⟩,(R u121 (R u89 Z1260 89) 121),Z2156,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z694 7),(R Z4091 u32 32),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u89 Z1455 89),(R u48 Z2340 48),Z3378⟩,⟨Z903,(R u128 Z1631 128),Z2565,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3686,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z952,(R u36 Z1707 36),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z440,Z3880,Z440,Z440⟩,(R u70 Z1103 70),(R u70 Z1947 70),(R u56 Z2808 56)⟩,⟨⟨Z580,Z4033,Z580,Z580⟩,Z1328,(R Z2221 u123 123),Z3211⟩,⟨⟨(R Z760 u32 32),Z4127,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1512,(R u48 Z2387 48),Z3445⟩⟩,⟨⟨⟨Z162,Z3741,Z162,Z162⟩,Z984,(R u36 Z1754 36),Z2675⟩,⟨⟨Z472,Z3925,Z472,Z472⟩,(R u71 Z1146 71),(R u71 Z1999 71),Z2850⟩,⟨⟨(R Z627 u69 69),Z4053,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1400 u32 32) u60 60),Z2265,(R u128 Z3297 128)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),(R Z4155 u60 60),(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1547,(R Z2429 u112 112),Z3515⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3782,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1019,(R (R u36 Z1824 36) u40 40),Z2726⟩,⟨⟨Z510,Z3960,Z510,Z510⟩,Z1194,(R u57 Z2083 57),(R u57 Z2917 57)⟩,⟨⟨(R u70 Z664 70),(R Z4075 u62 62),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,Z2311,Z3335⟩,⟨Z880,Z1579,(R u57 Z2499 57),Z3572⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3828,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1060 6),Z1892,(R Z2778 u62 62)⟩,⟨⟨Z556,(R Z4012 u62 62),Z556,Z556⟩,Z1281,(R (R Z2166 u105 105) u122 122),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z703 7),(R Z4096 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u89 Z1460 89),Z2361,Z3385⟩,⟨Z916,Z1640,Z2583,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
