import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507192090799) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 12483436602) (lf 6644097059) (lf 6644097059)) (lf 139100906021045) (lf 136903762043033)) (node (node (lf 1695879) (lf 8389361724) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 131953610063926) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 53332690034775)) (node (node (lf 118208171548823) (lf 3227941) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702701) (lf 136354475212896) (lf 11879702701) (lf 11879702701)) (lf 57729796874309) (lf 57731139018789)) (node (node (lf 4093911069) (lf 589829) (lf 4093911069) (lf 4093911069)) (lf 66524279136281) (lf 62127843434569) (lf 495455339820105770))) (node (node (node (lf 873787397950718084) (lf 508966138500743216) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 15436226662) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 423388948615282714)) (node (node (lf 1812111379) (lf 141304224686305) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 116561118134336) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570650179) (lf 123710025162959)) (node (node (lf 252219172996694036) (lf 3227961) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 3691405347) (lf 138555109113976) (lf 3691405347) (lf 3691405347)) (lf 129206509478091) (lf 1892455)) (node (node (lf 1302559) (lf 16107044869) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 6107603027) (lf 68726792478765))) (node (node (node (lf 1368199) (lf 9445818464106941382832) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 119856968712216) (lf 15503515811) (lf 15503515811)) (lf 106115691405495) (lf 68725718605853)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 15704342600) (lf 12685025453) (lf 12685025453)) (lf 97926090784102505085681668) (lf 141302345490653)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 252230719546621972) (lf 6241755205) (lf 1908841)) (node (node (lf 12819095703) (lf 12483354682) (lf 12819095703) (lf 12819095703)) (lf 32439015923739) (lf 46734747664404) (lf 130307900350637))) (node (node (node (lf 1417373) (lf 140754200363224) (lf 1417373) (lf 1417373)) (node (lf 15637880999) (lf 125356405981236) (lf 15637880999) (lf 15637880999)) (lf 292768064666533920) (lf 139103053766861)) (node (node (lf 7822122132367603810436) (lf 3260687) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 9445746397716005126304)) (node (node (lf 102814874558611) (lf 1105925) (lf 102814874558611) (lf 102814874558611)) (lf 252231819058266134) (lf 6375989323) (lf 136905372803303)) (node (node (lf 106113677910169) (lf 15436144742) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 51682885550102) (lf 1957999)))) (node (node (node (node (lf 548883) (lf 131407411994799) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 1187912) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 136904298930329)) (node (node (lf 927837191354318982) (lf 17249050845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 12482838586) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 6510338135)) (node (node (lf 118209782145171) (lf 3227943) (lf 118209782145171) (lf 118209782145171)) (node (lf 16174686383) (lf 131956697071716) (lf 16174686383) (lf 16174686383)) (lf 468418346611163204) (lf 468429893160960036)) (node (node (lf 6241624093) (lf 14362001413) (lf 6241624093) (lf 6241624093)) (lf 66524816023577) (lf 62128917192781) (lf 15906726059))) (node (node (node (lf 303109) (lf 132507191877809) (lf 303109) (lf 303109)) (node (lf 15369412773) (lf 16107315312) (lf 15369412773) (lf 15369412773)) (lf 35738356211759) (lf 14967087323)) (node (node (lf 5570224147) (lf 141303956250817) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 125357211287616) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 1008928926708908190)) (node (node (lf 88520954929301) (lf 3350935) (lf 88520954929301) (lf 88520954929301)) (lf 92484965266054652776169490) (lf 129206509461699) (lf 468430992672604198)) (node (node (lf 6375612447) (lf 16912449541) (lf 6375612447) (lf 6375612447)) (lf 12416622745) (lf 5839151171) (lf 68727060930637))) (node (node (node (lf 684626317392527492) (lf 679987) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100617059360931) (lf 128653061865496) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 68725987057741)) (node (node (lf 83418980732527781374738436) (lf 3178761) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 117661971955796) (lf 15906349229) (lf 15906349229)) (lf 125907840311491) (lf 141302345490641)) (node (node (lf 7969822190145161576584) (lf 3342675) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 13758980293) (lf 66528037642343)) (node (node (lf 1318945) (lf 1105992) (lf 1318945) (lf 1318945)) (lf 270248416591036442) (lf 121510599237781) (lf 132507057823949))) (node (node (node (lf 253969) (lf 1153058409375531192) (lf 253969) (lf 253969)) (node (lf 15637880997) (lf 136351522422836) (lf 15637880997) (lf 15637880997)) (lf 106115691421881) (lf 123709890928797)) (node (node (lf 30238247673875) (lf 3227925) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 138552827412566) (lf 12819226795) (lf 12819226795)) (lf 56630687883331) (lf 7181475939)) (node (node (lf 120407194820755) (lf 1089553) (lf 120407194820755) (lf 120407194820755)) (lf 105015642742935) (lf 14966989007) (lf 16175145189)) (node (node (lf 123708011454621) (lf 16107233392) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311925) (lf 119311441649815) (lf 62129856897103)))) (node (node (node (node (lf 1335429) (lf 1076488969238724782) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 14362484822) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 1117015867454570648)) (node (node (lf 401425) (lf 16980353213) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 123157785346106) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 6376087639)) (node (node (lf 7896026205551422750854) (lf 3260715) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607917) (lf 131956831289446) (lf 132504104607917) (lf 132504104607917)) (lf 468418346611146760) (lf 130307766132901)) (node (node (lf 14832345243) (lf 15033171973) (lf 14832345243) (lf 14832345243)) (lf 12416639157) (lf 132505178595533) (lf 62129722712165))) (node (node (node (lf 1351813) (lf 132507057660081) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 16912621692) (lf 30239724199971) (lf 30239724199971)) (lf 4362592287) (lf 53332555817045)) (node (node (lf 10403094675) (lf 1157563659344281792) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 136352327729216) (lf 7315267629) (lf 7315267629)) (lf 46734143692867) (lf 53332690051105)) (node (node (lf 119307817394327) (lf 3293509) (lf 119307817394327) (lf 119307817394327)) (lf 33538661834789) (lf 1053962173398221003) (lf 131407277777063)) (node (node (lf 6375596055) (lf 1187975) (lf 6375596055) (lf 6375596055)) (lf 16711688377) (lf 102157552558725185994768402) (lf 110016382146554406048989228))) (node (node (node (lf 630829) (lf 8121024568) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 100067638165556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 864796144299327646) (lf 105180088500219139439820828)) (node (node (lf 99516339626131) (lf 3195149) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 1026932878448541828) (lf 141302345474265)) (node (node (lf 50031738724379) (lf 3178857) (lf 50031738724379) (lf 50031738724379)) (lf 103366442524820) (lf 15906513101) (lf 62129454227529)) (node (node (lf 53330676293663) (lf 14362402902) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 120960776315028) (lf 139104127590605))) (node (node (node (lf 385055) (lf 1925339) (lf 385055) (lf 385055)) (node (lf 828759099600830600) (lf 12214403126) (lf 828759099600830600) (lf 828759099600830600)) (lf 106115691323553) (lf 139103053717661)) (node (node (lf 47832447000599) (lf 3277079) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 128657491050586) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 12080021509) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 16040714443) (lf 1925227)) (node (node (lf 8265006124671624773776) (lf 16912539772) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570810909) (lf 118761685827734) (lf 7449960551)))) (node (node (node (node (lf 1597575) (lf 508967238281003088) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 15033573472) (lf 11611185315) (lf 11611185315)) (lf 9298023808194401697948) (lf 51133398278171)) (node (node (lf 1450129) (lf 1153060608667254972) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 131953878499386) (lf 129205167022243) (lf 129205167022243)) (lf 6644342851) (lf 6376054815)) (node (node (lf 18143619768329) (lf 3244337) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959857203) (lf 136355146301546) (lf 3959857203) (lf 3959857203)) (lf 58829979639883) (lf 129757943210148)) (node (node (lf 12684861589) (lf 15435874309) (lf 12684861589) (lf 12684861589)) (lf 106115288719513) (lf 1080978823360118928) (lf 68726792478821))) (node (node (node (lf 319495) (lf 9445818464107210014928) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 105563317338136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 4228341807) (lf 51133398294605)) (node (node (lf 29138736029715) (lf 3162371) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 14630469704) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 53332622835744)) (node (node (lf 101715631349909) (lf 3162443) (lf 101715631349909) (lf 101715631349909)) (lf 33538930286613) (lf 7315497035) (lf 130857454854310)) (node (node (lf 14966595743) (lf 12080701492) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 46734814781461) (lf 132507057873101))) (node (node (node (lf 1679505) (lf 141303956185305) (lf 1679505) (lf 1679505)) (node (lf 15637733541) (lf 116560312827956) (lf 15637733541) (lf 15637733541)) (lf 1581121) (lf 123709890977949)) (node (node (lf 117108525703317) (lf 3326221) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 138552693194836) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 123709622460577)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 8707854109071898132676) (lf 13282196226605860028488)) (node (node (lf 53330676293657) (lf 15033491552) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 1761367) (lf 8855504637150434525356))) (node (node (node (lf 1433745) (lf 2072701) (lf 1433745) (lf 1433745)) (node (lf 1044936280432230536) (lf 123157516910646) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 141300197728441) (lf 9298167940976811278492)) (node (node (lf 84023517438318590189256710) (lf 3277083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 125359358771296) (lf 62126769446959) (lf 62126769446959)) (lf 1035941177349128326) (lf 1876069)) (node (node (lf 1946378261) (lf 12482723845) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 8781650092566125297862) (lf 59930565173291)) (node (node (lf 3422855203) (lf 12080783412) (lf 3422855203) (lf 3422855203)) (lf 106115557187741) (lf 136903762043093) (lf 7449927759))))) (node (node (node (node (node (lf 155655) (lf 132507192058063) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 12885426193) (lf 6644129827) (lf 6644129827)) (lf 139100906021037) (lf 136904298930389)) (node (node (lf 1433759) (lf 68726725247036) (lf 1433759) (lf 1433759)) (node (lf 58827026554915) (lf 136351656640566) (lf 58827026554915) (lf 58827026554915)) (lf 141300197630113) (lf 53332690034767)) (node (node (lf 118209782161559) (lf 3309861) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783085) (lf 138553498501216) (lf 106114751783085) (lf 106114751783085)) (lf 44535120437257) (lf 59930162274341)) (node (node (lf 6241394717) (lf 1089608) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 62128917192783) (lf 495455339819909162))) (node (node (node (lf 1089541) (lf 141303419363565) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 15704342545) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244535) (lf 423388948615217178)) (node (node (lf 3422724115) (lf 141304224686273) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 117660629778496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644392003) (lf 123710025162911)) (node (node (lf 252215324504653832) (lf 3277113) (lf 252215324504653832) (lf 252215324504653832)) (lf 3691405331) (lf 120410282221763) (lf 495453140528414790)) (node (node (lf 2214846491) (lf 16107217008) (lf 2214846491) (lf 2214846491)) (lf 12953526453) (lf 5704933443) (lf 68727060930661))) (node (node (node (lf 1630343) (lf 9445818463007429755056) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 123155503644696) (lf 12282355879) (lf 12282355879)) (lf 106115691405487) (lf 53332555767885)) (node (node (lf 46732801155093) (lf 3260675) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 16107044936) (lf 15906250925) (lf 15906250925)) (lf 97926681079912863791333380) (lf 123710025212065)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270245118056103956) (lf 7315497029) (lf 62129454243941)) (node (node (lf 14966579351) (lf 12885426183) (lf 14966579351) (lf 14966579351)) (lf 279256166205636650) (lf 414377900465750036) (lf 139104127639757))) (node (node (node (lf 1679517) (lf 140754200363192) (lf 1679517) (lf 1679517)) (node (lf 15637733513) (lf 126455917625396) (lf 15637733513) (lf 15637733513)) (lf 292768064666468384) (lf 139103053766813)) (node (node (lf 7822230220957683957892) (lf 3293455) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 9445746397715736690848)) (node (node (lf 120407060603027) (lf 1089543) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913847318) (lf 4058707078566841499718) (lf 16175145191)) (node (node (lf 123705863954585) (lf 15704342535) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 423386199232135190) (lf 62129856929895)))) (node (node (node (node (lf 548899) (lf 1080995317913796814) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 14227767313) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 1117015867454570708)) (node (node (lf 1187857) (lf 17249050813) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 116560715481146) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 53332690001951)) (node (node (lf 118209782210711) (lf 3309863) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607919) (lf 136354743648356) (lf 132504104607919) (lf 132504104607919)) (lf 360328107062231048) (lf 486444291670442020)) (node (node (lf 10805813403) (lf 14362386518) (lf 10805813403) (lf 10805813403)) (lf 11511308769138242404376) (lf 62128917192777) (lf 16040943819))) (node (node (node (lf 565253) (lf 141303419347177) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 16643981329) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211743) (lf 14967070875)) (node (node (lf 3422773267) (lf 141303956119745) (lf 3422773267) (lf 3422773267)) (node (lf 7315234859) (lf 126456722931776) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 1008928926440472734)) (node (node (lf 84122774184073) (lf 3178821) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 129207314800843) (lf 495453140528185382)) (node (node (lf 2080595991) (lf 16912523388) (lf 2080595991) (lf 2080595991)) (lf 16711622837) (lf 5839151123) (lf 68727060930605))) (node (node (node (lf 237585) (lf 6577340466) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 131951596797976) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309487) (lf 68725987057693)) (node (node (lf 86321931657363) (lf 3211529) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 119860995244116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377182403) (lf 123710025113761)) (node (node (lf 7969822190145161560200) (lf 3277149) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 15906480331) (lf 62129454243913)) (node (node (lf 35736342749213) (lf 14227767303) (lf 35736342749213) (lf 35736342749213)) (lf 279255615845777434) (lf 119311307415701) (lf 132507057823917))) (node (node (node (lf 385041) (lf 2072811) (lf 385041) (lf 385041)) (node (lf 15637717129) (lf 138550545711156) (lf 15637717129) (lf 15637717129)) (lf 106115691421857) (lf 139103322218701)) (node (node (lf 47830433718291) (lf 3277077) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 123159932829786) (lf 16040452267) (lf 16040452267)) (lf 56630687948871) (lf 6778806339)) (node (node (lf 120409073901723) (lf 1187973) (lf 120409073901723) (lf 120409073901723)) (lf 104465954168998) (lf 16040730831) (lf 16712016101)) (node (node (lf 123708011454617) (lf 16643981319) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311917) (lf 122609976533143) (lf 62129856897071)))) (node (node (node (node (lf 1597573) (lf 1974385) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 14630469649) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 1117015867454554264)) (node (node (lf 663569) (lf 141304224653533) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 125356808634426) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 1253401) (lf 3309867) (lf 1253401) (lf 1253401)) (node (lf 16174817457) (lf 136354877866086) (lf 16174817457) (lf 16174817457)) (lf 1663051) (lf 128108474179749)) (node (node (lf 10805813397) (lf 15033475168) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 132506252353743) (lf 68727060930667))) (node (node (node (lf 1613957) (lf 141303419314385) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 98966247473176) (lf 56628003266595) (lf 56628003266595)) (lf 34638576148527) (lf 53332555817037)) (node (node (lf 10403111059) (lf 1157563659344150720) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 138551351017536) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 53332622934096)) (node (node (lf 119307280507017) (lf 3342661) (lf 119307280507017) (lf 119307280507017)) (lf 33538661834773) (lf 1679437) (lf 128108608413863)) (node (node (lf 10805829787) (lf 10200743943) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 1744981) (lf 110016824881924623227781164))) (node (node (node (lf 9887797121271134814212) (lf 991288) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879637157) (lf 102266661453876) (lf 11879637157) (lf 11879637157)) (lf 864796144299262110) (lf 123709890978005)) (node (node (lf 117108525670547) (lf 3244301) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 128657088397396) (lf 4228259887) (lf 4228259887)) (lf 1026937276495052932) (lf 141302345474257)) (node (node (lf 50031738740763) (lf 3228009) (lf 50031738740763) (lf 50031738740763)) (lf 101167217803412) (lf 14832738501) (lf 66527500738633)) (node (node (lf 35736342732825) (lf 14630469639) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 118761551593620) (lf 139104127590573))) (node (node (node (lf 647199) (lf 1925307) (lf 647199) (lf 647199)) (node (lf 1044936280432230564) (lf 116560447045686) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 141300197744817) (lf 9298167940976811344076)) (node (node (lf 47832446984211) (lf 3162395) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 131956025983066) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023044291) (lf 6913024035)) (node (node (lf 981886983952629915) (lf 12080685108) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465886920854) (lf 14966972615) (lf 61030211084363)) (node (node (lf 1335331) (lf 10200743953) (lf 1335331) (lf 1335331)) (lf 95507501207548606221221916) (lf 999917878962077846) (lf 61030076833871)))) (node (node (node (node (lf 1335443) (lf 508967238281003056) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 15301640209) (lf 12148056227) (lf 12148056227)) (lf 9298023808194401632412) (lf 51133398212635)) (node (node (lf 1712273) (lf 141304224751857) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 136351925076026) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 123710025195735)) (node (node (lf 31338296188951) (lf 3309873) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187619) (lf 138554169589866) (lf 3557187619) (lf 3557187619)) (lf 58829979607107) (lf 127558718357668)) (node (node (lf 14832345237) (lf 15436128358) (lf 14832345237) (lf 14832345237)) (lf 136902151184567) (lf 1080987069898670224) (lf 59930565189709))) (node (node (node (lf 581639) (lf 9445818464107210014896) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 10201137176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 4228341791) (lf 68725718605909)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 15033172040) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 53332488618016)) (node (node (lf 119307817394325) (lf 3244363) (lf 119307817394325) (lf 119307817394325)) (lf 31339638464533) (lf 5436448837) (lf 127558852591782)) (node (node (lf 10671579287) (lf 12214255623) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 51132995510293) (lf 132507057873069))) (node (node (node (lf 1286277) (lf 141303956185273) (lf 1286277) (lf 1286277)) (node (lf 12416589991) (lf 117659824472116) (lf 12416589991) (lf 12416589991)) (lf 35738222010401) (lf 121510733455565)) (node (node (lf 117110136316053) (lf 3162383) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 119861129461846) (lf 4228243495) (lf 4228243495)) (lf 43435608825923) (lf 9445746397716005191888)) (node (node (lf 87421711769747) (lf 3252619) (lf 87421711769747) (lf 87421711769747)) (lf 31339772698647) (lf 1695823) (lf 132506789404901)) (node (node (lf 87045020344130017658339344) (lf 15301640199) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504365) (lf 51682885648454) (lf 9298240007368015970476))) (node (node (node (lf 1695889) (lf 68726792364093) (lf 1695889) (lf 1695889)) (node (lf 1044936280432214152) (lf 125356540198966) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 106115557105825) (lf 9298154428528259072156)) (node (node (lf 100615582834835) (lf 3178785) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446957) (lf 126458870415456) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 59930162520133)) (node (node (lf 4093878299) (lf 12483338298) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 1712209) (lf 59930564976683)) (node (node (lf 6644080675) (lf 12214255633) (lf 6644080675) (lf 6644080675)) (lf 139101174472891) (lf 119311441764505) (lf 7449927727))))) (node (node (node (node (node (lf 286727) (lf 132507192058031) (lf 286727) (lf 286727)) (node (lf 3615787041520735256611) (lf 12886089792) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100906021021) (lf 123709622493337)) (node (node (lf 1695903) (lf 68726725247036) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 138550679928886) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 6510338139)) (node (node (lf 100615985488019) (lf 3162407) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 126459138850916) (lf 132503030849709) (lf 132503030849709)) (lf 57729259970569) (lf 486445941139456068)) (node (node (lf 4093878293) (lf 14227767301) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 53331750395977) (lf 495454789460115498))) (node (node (node (lf 73733) (lf 132507192107217) (lf 73733) (lf 73733)) (node (lf 12148121765) (lf 15704662122) (lf 12148121765) (lf 12148121765)) (lf 35738356244511) (lf 414381199000682522)) (node (node (lf 5570207763) (lf 141304224555201) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (lf 3615931174303144902723) (lf 122610245099727)) (node (node (lf 252219172996694024) (lf 3309881) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959840803) (lf 129207314784459) (lf 495453140528414758)) (node (node (lf 2214846487) (lf 16643981317) (lf 2214846487) (lf 2214846487)) (lf 106115288703129) (lf 5704933395) (lf 62129722662989))) (node (node (node (lf 1122313) (lf 811091) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 125354526933016) (lf 15503581351) (lf 15503581351)) (lf 106115691405471) (lf 68725987057749)) (node (node (lf 46732801187861) (lf 3293443) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 16643981384) (lf 12684992677) (lf 12684992677)) (lf 97926681115943859833552900) (lf 141302345490649)) (node (node (lf 7969822190145161576596) (lf 3162451) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524872212) (lf 7315628109) (lf 66527500755045)) (node (node (lf 14966841503) (lf 12886007872) (lf 14966841503) (lf 14966841503)) (lf 279256166205636634) (lf 50583239688212) (lf 139104127639725))) (node (node (node (lf 1679533) (lf 140754200232120) (lf 1679533) (lf 1679533)) (node (lf 12416589989) (lf 128654940913716) (lf 12416589989) (lf 12416589989)) (lf 292768064398032928) (lf 123709890928845)) (node (node (lf 7822230220957885309060) (lf 3178773) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 9445746396616225063072)) (node (node (lf 120409073885339) (lf 139269) (lf 120409073885339) (lf 120409073885339)) (lf 279253416822489110) (lf 14027448523) (lf 16712016103)) (node (node (lf 123708011454623) (lf 15704580202) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977645) (lf 122610110881991) (lf 7584211051)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080995317913796782) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 14228267092) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 1008925627905638552)) (node (node (lf 139273) (lf 16980484317) (lf 139273) (lf 139273)) (node (lf 96218878664867) (lf 117660227125306) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933327044768) (lf 6510338127)) (node (node (lf 6715326495144419672198) (lf 3162411) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953460909) (lf 138553766936676) (lf 12953460909) (lf 12953460909)) (lf 468414498119122952) (lf 486445941139210276)) (node (node (lf 10537361557) (lf 14630469637) (lf 10537361557) (lf 10537361557)) (lf 11511308769138242387992) (lf 101553901283135817486237712) (lf 1071986469458493610))) (node (node (node (lf 1122437) (lf 132507057856721) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 16644186232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592311) (lf 999920078253801626)) (node (node (lf 5570256915) (lf 141303419248833) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 128655746220096) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 1004422578034032798)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (lf 31339638579237) (lf 981897982156300482) (lf 495452590436827174)) (node (node (lf 4228112411) (lf 139271) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 6107586627) (lf 68726792429645))) (node (node (node (lf 368657) (lf 2039929) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 136349643374616) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309471) (lf 68725718556749)) (node (node (lf 99516071190675) (lf 3227913) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 141302345490593)) (node (node (lf 1269787) (lf 3342685) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 14027432133) (lf 66527500755017)) (node (node (lf 35736342749209) (lf 14228185172) (lf 35736342749209) (lf 35736342749209)) (lf 12819341499) (lf 121510330671253) (lf 139104396091597))) (node (node (node (lf 647185) (lf 2072795) (lf 647185) (lf 647185)) (node (lf 15637881009) (lf 102266795671606) (lf 15637881009) (lf 15637881009)) (lf 141300197744829) (lf 139103322218653)) (node (node (lf 30238650343447) (lf 3326229) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 125358956118106) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 6778806307)) (node (node (lf 120409073868947) (lf 10200743941) (lf 120409073868947) (lf 120409073868947)) (lf 104465954168982) (lf 13893198023) (lf 16712081641)) (node (node (lf 7084274890716363292816) (lf 16644104312) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311901) (lf 122060287959238) (lf 7584211023)))) (node (node (node (node (lf 1204359) (lf 62129722499121) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 14630920282) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7084401006900703232156) (lf 1794139)) (node (node (lf 1187977) (lf 141304224653501) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 6376087583)) (node (node (lf 18143619768341) (lf 3178801) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 138553901154406) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 50033081294923) (lf 130307497435301)) (node (node (lf 12684894365) (lf 15301640197) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 132506252353741) (lf 62129722712141))) (node (node (node (lf 73735) (lf 141303419314353) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 100065759117336) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148511) (lf 68725987057755)) (node (node (lf 84672462880915) (lf 1157563658807279808) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234853) (lf 14227767368) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 53332622934048)) (node (node (lf 119309428007063) (lf 3162439) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 5167996997) (lf 131407143297191)) (node (node (lf 10805829783) (lf 10201653272) (lf 10805829783) (lf 10805829783)) (lf 16711622809) (lf 51132995625029) (lf 132507057873125))) (node (node (node (lf 1286289) (lf 8121024568) (lf 1286289) (lf 1286289)) (node (lf 12416508069) (lf 105565196386356) (lf 12416508069) (lf 12416508069)) (lf 864796144030826654) (lf 123709890977997)) (node (node (lf 117110136283283) (lf 3260685) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 8412670172895966150788) (lf 123709890896033)) (node (node (lf 50031738707987) (lf 3309933) (lf 50031738707987) (lf 50031738707987)) (lf 103366241058964) (lf 15906480325) (lf 66528037642313)) (node (node (lf 53328528777241) (lf 14630838362) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 120960574849172) (lf 9298240007368016167116))) (node (node (node (lf 9961593105864873607174) (lf 1794235) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1044931881714614408) (lf 117659958689846) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 141300197744801) (lf 8265136760400524181660)) (node (node (lf 47832447049751) (lf 3195163) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 7181459523)) (node (node (lf 1286173) (lf 12214255621) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 16040714439) (lf 61030211084331)) (node (node (lf 2617548835) (lf 10201735192) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 122060220711062) (lf 7449960527)))) (node (node (node (node (lf 1597587) (lf 508967238280806448) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 15302008932) (lf 15369281699) (lf 15369281699)) (lf 9298010295745849426076) (lf 50033349713947)) (node (node (lf 1204243) (lf 141304224751841) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 138550948364346) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570617411) (lf 123710025195727)) (node (node (lf 31338296188949) (lf 3277107) (lf 31338296188949) (lf 31338296188949)) (node (lf 3557187603) (lf 136355548954736) (lf 3557187603) (lf 3557187603)) (lf 12175256455500821782594) (lf 129757741613220)) (node (node (lf 14832607389) (lf 15704342533) (lf 14832607389) (lf 14832607389)) (lf 12416639129) (lf 1080987069898653840) (lf 59930565189677))) (node (node (node (lf 1122439) (lf 8892402629997261095088) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 116558433779736) (lf 11745419427) (lf 11745419427)) (lf 4228309039) (lf 51133398294557)) (node (node (lf 46732801122323) (lf 3195139) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 15301640264) (lf 15906218155) (lf 15906218155)) (lf 55531042054213) (lf 123710025212121)) (node (node (lf 119307280490633) (lf 3342667) (lf 119307280490633) (lf 119307280490633)) (lf 270246767524986916) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 12819095707) (lf 12214919222) (lf 12819095707) (lf 12819095707)) (lf 33539064487963) (lf 50583239802948) (lf 139104127639781))) (node (node (node (lf 1417349) (lf 141303956054201) (lf 1417349) (lf 1417349)) (node (lf 11879637129) (lf 119858847760436) (lf 11879637129) (lf 11879637129)) (lf 35737953509409) (lf 139103053766869)) (node (node (lf 117110136348821) (lf 3211535) (lf 117110136348821) (lf 117110136348821)) (node (lf 4058562945784431853606) (lf 123159664394326) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 47833655337027) (lf 8302034753247350751392)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945638) (lf 5436465223) (lf 136904835916005)) (node (node (lf 87046200935750735069642768) (lf 15301927012) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504349) (lf 51682885648406) (lf 9298226494919463764140))) (node (node (node (lf 1302663) (lf 8389492828) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 126456051843126) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 9298167940976408625308)) (node (node (lf 118207768879251) (lf 3277089) (lf 118207768879251) (lf 118207768879251)) (node (lf 11215908654132681342992) (lf 128657893703776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 57729259987013) (lf 59930162520101)) (node (node (lf 6241361947) (lf 12885426181) (lf 6241361947) (lf 6241361947)) (lf 35737953558553) (lf 53331750412365) (lf 58830516477995)) (node (node (lf 2886000675) (lf 12215001142) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 136904298930391) (lf 132507192090855))))) (node (node (node (node (node (lf 286739) (lf 131407411994831) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 589841) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 136903762026649)) (node (node (lf 1695919) (lf 17249050861) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 105565599039546) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 53332690001999)) (node (node (lf 118208171532435) (lf 3211559) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953460911) (lf 128658162139236) (lf 12953460911) (lf 12953460911)) (lf 57729796874249) (lf 486445941139456036)) (node (node (lf 6241361941) (lf 14228168788) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 62127843418185) (lf 16040960235))) (node (node (node (lf 172037) (lf 141303419363505) (lf 172037) (lf 172037)) (node (lf 15369347237) (lf 16107044881) (lf 15369347237) (lf 15369347237)) (lf 4362592315) (lf 423388398255423514)) (node (node (lf 1812127763) (lf 141303956250849) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 123158187999296) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 252219172996677640) (lf 3277117) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959840787) (lf 120410416439491) (lf 4058752127208773959718)) (node (node (lf 4228128799) (lf 16644087928) (lf 4228128799) (lf 4228128799)) (lf 136902151184565) (lf 6107619411) (lf 62129722662957))) (node (node (node (lf 9739988966106397196292) (lf 811059) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 126454038577176) (lf 15503646887) (lf 15503646887)) (lf 106115691372719) (lf 53332555767837)) (node (node (lf 83417800140907063963435012) (lf 3326211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 16912449608) (lf 15906218149) (lf 15906218149)) (lf 117111747289283) (lf 123710025179297)) (node (node (lf 7969822186296669536392) (lf 3277139) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447589) (lf 14027432139) (lf 57731273498697)) (node (node (lf 8191210140627843104918) (lf 589831) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205571098) (lf 121510599237829) (lf 139104396091621))) (node (node (node (lf 918828892453732484) (lf 136904768684216) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15637815461) (lf 131953475846196) (lf 15637815461) (lf 15637815461)) (lf 292766964886405152) (lf 139103322218709)) (node (node (lf 1237015) (lf 3195157) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 47834057990211) (lf 6913040483)) (node (node (lf 102815008776339) (lf 1187845) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 14027448519) (lf 136905372803301)) (node (node (lf 106113677893785) (lf 16107044871) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 122610110881943) (lf 7584211047)))) (node (node (node (node (lf 1204357) (lf 1080995317913600174) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 14362001425) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 1117012018962530456)) (node (node (lf 270353) (lf 16980484285) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 6510338079)) (node (node (lf 7895918115861830975622) (lf 3244331) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686381) (lf 128658296356966) (lf 16174686381) (lf 16174686381)) (lf 468418346611163144) (lf 130307766132933)) (node (node (lf 12684861595) (lf 14630821978) (lf 12684861595) (lf 12684861595)) (lf 106115288719541) (lf 123709085573325) (lf 1941613))) (node (node (node (lf 1220741) (lf 141303419347121) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 16912449553) (lf 1368103) (lf 1368103)) (lf 4362592303) (lf 1810525)) (node (node (lf 10134659219) (lf 1157563659344281824) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 131954281152576) (lf 4094042157) (lf 4094042157)) (lf 1613893) (lf 1843297)) (node (node (lf 119307280507029) (lf 3227973) (lf 119307280507029) (lf 119307280507029)) (lf 31339638579221) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 6375596059) (lf 1187847) (lf 6375596059) (lf 6375596059)) (lf 12953526425) (lf 6107586579) (lf 68726792429613))) (node (node (node (lf 630801) (lf 991336) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 138548666662936) (lf 127005875364007) (lf 127005875364007)) (lf 864796144299327662) (lf 68725718556701)) (node (node (lf 117108257235091) (lf 3178765) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (lf 954875284410613892) (lf 123709890961617)) (node (node (lf 17044376608787) (lf 3318163) (lf 17044376608787) (lf 17044376608787)) (lf 103366442524836) (lf 14832771277) (lf 66528037642341)) (node (node (lf 53328528793625) (lf 14362001415) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 120960776315076) (lf 139104396091565))) (node (node (node (lf 253959) (lf 2072763) (lf 253959) (lf 253959)) (node (lf 15637815433) (lf 105565330604086) (lf 15637815433) (lf 15637815433)) (lf 106115691389089) (lf 139103053717709)) (node (node (lf 47830836387863) (lf 3211543) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 126458467762266) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 7181492323)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (lf 101167352037526) (lf 14966972619) (lf 1117024664621465828)) (node (node (lf 8264866511433774596240) (lf 16912449543) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570810925) (lf 122060287959190) (lf 7584210991)))) (node (node (node (node (lf 1335431) (lf 62129454063665) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 15033171985) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 9298023808194401697964) (lf 51133398278219)) (node (node (lf 1319057) (lf 141304224522429) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 128655343566906) (lf 129204361715875) (lf 129204361715875)) (lf 5570601027) (lf 6376054863)) (node (node (lf 31337759301653) (lf 3211569) (lf 31337759301653) (lf 31337759301653)) (node (lf 3691421747) (lf 131957099724906) (lf 3691421747) (lf 3691421747)) (lf 58829979623499) (lf 129757943210180)) (node (node (lf 14832378013) (lf 15301910628) (lf 14832378013) (lf 14832378013)) (lf 12953526455) (lf 1008921229322190992) (lf 62129722712109))) (node (node (node (lf 188423) (lf 132506789224625) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 102264782405656) (lf 56628540203047) (lf 56628540203047)) (lf 4228341815) (lf 53332555816989)) (node (node (lf 1220629) (lf 1157561459784024256) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 14362001480) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 436900847076114464)) (node (node (lf 88520954912905) (lf 3342663) (lf 88520954912905) (lf 88520954912905)) (lf 33538930286629) (lf 6241755211) (lf 130857454854342)) (node (node (lf 12819112095) (lf 12080021511) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433594008) (lf 51132995624981) (lf 139104396091627))) (node (node (node (lf 1417361) (lf 8121024568) (lf 1417361) (lf 1417361)) (node (lf 11208532105) (lf 12080185396) (lf 11208532105) (lf 11208532105)) (lf 860289795624386718) (lf 139103322218715)) (node (node (lf 99516339658901) (lf 3293453) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 136353669906516) (lf 3154468903) (lf 3154468903)) (lf 1026937276964839556) (lf 141302345441489)) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 15906611405) (lf 13282196222757368004680)) (node (node (lf 53330676293661) (lf 15033171975) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 990910679573102740) (lf 9298240007368016167084))) (node (node (node (lf 1302673) (lf 138554170359994) (lf 1302673) (lf 1302673)) (node (lf 1044936279761125512) (lf 119858981978166) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 106115557171361) (lf 9298167940976811344028)) (node (node (lf 84022336846697872777953286) (lf 3244315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688749) (lf 138553095848026) (lf 62125695688749) (lf 62125695688749)) (lf 963883583311200390) (lf 7181459491)) (node (node (lf 2214830107) (lf 12214902838) (lf 2214830107) (lf 2214830107)) (lf 35737953558581) (lf 16040845519) (lf 59930565173323)) (node (node (lf 2885984291) (lf 12080021521) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 123709622509781) (lf 7449960495)))) (node (node (node (node (lf 1597603) (lf 508967238012370992) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 15435874321) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 423388948615282762)) (node (node (lf 1543675923) (lf 141304224751809) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 12885491776) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644359235) (lf 123710025195679)) (node (node (lf 31337759285257) (lf 3211577) (lf 31337759285257) (lf 31337759285257)) (node (lf 3959873587) (lf 138554572243056) (lf 3959873587) (lf 3959873587)) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 8117414157133615939732) (lf 15704563818) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622839) (lf 5839167571) (lf 68726792478797))) (node (node (node (lf 1237127) (lf 9445818464107209818288) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 117657945423896) (lf 12282290339) (lf 12282290339)) (lf 4228309023) (lf 68725718605901)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 15435874376) (lf 11879686309) (lf 11879686309)) (lf 55531042086981) (lf 123710025212113)) (node (node (lf 119307817394313) (lf 3178833) (lf 119307817394313) (lf 119307817394313)) (lf 270246767524986900) (lf 7315529805) (lf 130857387475110)) (node (node (lf 14966579355) (lf 12482723847) (lf 14966579355) (lf 14966579355)) (lf 33539064422427) (lf 50583239802900) (lf 130307900350669))) (node (node (node (lf 1679493) (lf 136904835801273) (lf 1679493) (lf 1679493)) (node (lf 15637815463) (lf 123157382692916) (lf 15637815463) (lf 15637815463)) (lf 292768064666533936) (lf 121510733455517)) (node (node (lf 6641530511650192507012) (lf 3244303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 9445746397716005191840)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945622) (lf 5302214727) (lf 15638257893)) (node (node (lf 123705863954589) (lf 15435874311) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 47834259308566) (lf 9298240007367613317292))) (node (node (node (lf 1433735) (lf 8389492796) (lf 1433735) (lf 1433735)) (node (lf 32438747504683) (lf 128655075131446) (lf 32438747504683) (lf 32438747504683)) (lf 141300197728417) (lf 1826911)) (node (node (lf 100615985504407) (lf 3178789) (lf 100615985504407) (lf 100615985504407)) (node (lf 11216124826914795126800) (lf 131956428636256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 57729796874311) (lf 55531981545509)) (node (node (lf 2214830101) (lf 12885991488) (lf 2214830101) (lf 2214830101)) (lf 66524816023607) (lf 53331750412361) (lf 495455339820105802)) (node (node (lf 3422871587) (lf 12482723857) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 123709622509721) (lf 132507192090831))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc3a48b9989ca1c8a4b0c961134a2e64609c38710a52e664b089a5173225d4609897d01ce25c41c78c3306dd306611487690f6a1c6260bc3d90789304e4b089a518130e244294bed874630525ebc3a317ad2f961fa834e973f0e8c1898484973325844d2838110a525860738b9901e225d45cf811b12c231025f1c3df078925861ba8029004e25844b8838312fa227c61b89a912f20c646214be18b161ae24b0cbe1180a2e4c61f83750226091c4cc8be312c226a444d89a117d226024b0c42110b2259c4b0802317ca25e41ec804913021394015802508c6143417a874704f608a44ca4be58d121ad431a887513192f861ba8bcb90ce2f263a08bca973f2e64078897501ce2f245f08be512fa0e6c5cf4be5983207645f1cc3d13212f864ba8bdb873e21925e4c97517922644455889d12fa26a4604897117260e541178c12979325d45e4885d183207644be889f186e26a44bc8be112e2305c5ed4bc992ea30640ec897d113e0e6c4d48c3712f22f844b88bc910cd2f860148b8c97930e6c5ed8b9308da09641a74b999312039c5cc8be117c625f41ba88630e822ff43b58bc897c70dd41be897517d6218c4cc87410ed62ef44ca4be197ca17f42fc8991130a2f8c5f0897c97c700ac0138be297c32f942fe89910bf226144c0837d12ea2fac4cc802b004e2fa44d0889b17c12fa601580250b161d2c2884be586ea2ebe01580250be230744334b9993122e642fe89910bf2261401580270b8a191431889a910da26325ccc0e713122ebc43087410be21364015802517312f0e25384f8975f2624073802b004e2ebc5e185fd0bf221744c8898517ca1084216836d12e92f0e4c480e717d225f445489a111562f0c4c84be9975e1084073842d12ea0e7c1b64baf9312039c0158027175e25f4455889f115226444d489a1178617e460f4bc39302162c01580250be213642854baf9312009c0128baf0bfa2f0c4c84baf9312039c5d7898517d22fb44c84be9804e00945e1c1d9024d2ec61ca8866975f26240738961004e00945bf85f109b215cc4c0812703b2264436085cf094e13e45e1897517d22ebc5d88978978700ac012850d0e822f0a625c7c900cd2fa64b38961049e2fa40444c498f92210a610c7cd1841310e1ef834298833104621897c988f1f9c622c6e70e45310e1ba8b9f90c61d04015802517fa2e7c4cc4c4186ea00ac012838312e22e4c123886313321d045cf4c3f92fa22ac454899113421a2435c858b130130f63018c3b981a261261cc6e70fce1d0c3924c3788820db261ac2470e7130ce1238999109e1d344c04c3185da0222617c685185b18d435a4c2b8ec22182614c39510c9309e1d38864984b1d3442a4bed97da2634611c69b0bdd30863e78066983f2f7c4c24c1d8e8213645cc4c1b8fe21cb2479c95d11e530660138025024d23d64af88f4982f0e6c2208979115211b44d08029171a25c45c9834f0052091c1148999132a1e8c3a18b86982b0c4c2464c098052009c6044c13981a261430188670e82091c3b58999132a2604608c4e5181f1b9c3944c0d8056009c6034c0b899a019a604c3e90689301e2cf85c0980b0e541b64c0387b22202600c4c70b9d2ffe3e9806697fb1d945fdc3b110c52fe6104829c97ef17f45fac8ab10c12fce2fc886697d70e7c5f74bb1877200a4013845903b226445d885fd17260e541b6824f17d52fc62fc886497df091c1b74bed8056009c5cb4bb1976225c25f5c45317d31a8c2f74be7874e218a5f2c97d17c7227c5f0c9a917bf19142e24bdd862e0d025edc38f06d92f6635385f497af0c4c2474bd587622f4e189827897a317f45c74bcf881a019a5e6c39106dd2f2e3b58765179326545de8998978f227c4324bc58756219a5e1c1d9132217f44338861075622744b889a907d22df25e0c6ef177f1fc43914bbd8dce00ac0148708977718d44404bb989c61c8a5dbc60310c124264ad8908976b227c5d9c39b10c52ec618c8340975f0dcc4b38961089a112c0444bad8052009c1a04bab873621925d4c75d10c12e9e26c85da974b0e9c5d1c8a910c52e86377884a973f2604272850c973b0e3c5ca4b9b89b21c8a5ccc50d13012e5e2d085c0972b102c2474b93872a0dba5c8c761171f229c430491191f225644884b8d86320f7c19e4b8b8de216a44254b89897a1c225c3c6e70e0d2e163d487ab00a52e0e2038066970316844254b7f8bf217ba5bec317067e118408a835e96f70b3c1444b79927225744954b778e361c642aa87cb00cd2dd638d87190aaa133a5b4c57516d12dce37487910f012dc612087650e752dbe401808896db1ba43cc877e96d71e645a44b6985e202225b3c0f501e62d8a5b2ca430186297a5b1c235046e2d0e5a1800c96c302dc2df4b5f816e0d025aec0f106bd1986330806696b723745acc053117f22fc4684b578fc61c925aac8b900192d4e0628b51801a014c45c895d119d2d3e3a78706969b1f143e1806696971e8c5a4c3e910fd2d1e25e8aba968b149c2564b4380ea22f44af88dc9683237403a4b3f820617c259ec74910a12cee123873a96731d3c4284b3781aa174a59ac21b06a52cce06d85d296630dfc4294b2f8e92213a596c2290e352cae1c28a6e96532b443a48ad4964f037406d806713ea27f41be8a04964b2c8c537838514a12c8e1bd837f14a9) (ReplayFast.packedGroup 6 0x16f268bc7990e0d34562cf85bc9a27026404a8d11873e31e2642ca250e021ba46424d038dd23322642cc85145233263c88706990b1c0451286e90e0e289404d809900f601e43c78c8510b23322680c39f06dd32163cc8c85113628c2282c0b70a0a27d46808a0d1a0618045088a091a1f167c686c4bd0b81340e5168a250e0214144fa8d01141a1ba45048753171134063038ccb945a322e5048b4f8ea6213a282c7010df2026c04c805900ae332c28287dd169e28b468087411916210c660ccc1145133e61d588629917289437487011916284467c8a1914121d4451488a9140a07646814d0b8d121aca683c59f0b7d340e51287010dd21a2468186b89a03289437487010e0d2d3e51286e90e0e1d043a28a2110a6215604c809506ea0e0464845c98e821d846804505944a1c0405b8ccb169e215437485c910da141450a4727849a1cfa282c099013628943808a191a0e2834374807b00f21c1c38587411082204468587411432044c6868a2d10c628241ba8505024e2ff43934d0d909a1842685c5f91a1332f45164d078b4233fe31885be9987016402a8cfe9917330c38545c98b9221b450a45c98136025c03d80770c2a322c2e485f70d5a1b82645ccf9191628b242acb4f10aa02dc37c805900ae1f6444c886d0c5e172450a8a0d19fb16842df4b4f944a332c38086e910da285467e8a19113a22845168b4f145133f6374868519fa28a46838b4f1459341e44f8a05141234160ec8be099ff172433a4ccb944a1e643c88a311452332c67ec89b114628b4668cc091409332e42a878f144a1e6451887911452044c04d809900f601e402c805512d6321441f8899102221b42e487610e5e19d4070860f0d7a02bc2fa4855944a332c5168cfd0f3228c467f834d0692334442a4cff999628b41e880b70e0233fa67ecccb145a0f4405b870119fa33fe4fc8387068933f651286e9069a0d24668870690ab102c502838910a9334604c80950e8209ea665c701144a1ba46658a1119861c2c6688a2499970f445128cfd19fe1e3c3c88cca99ff1c0451286e919fe33e450c4cff87a233f43808a250dd233fc44f8a0503b21a2435c87071a071c2c2808a0899ff1c0451286e919fe1c1c3a088629a0328845dfc4e5177d33fe1e880b706ea0d241a289f899fb28946678a3099f7167c32285be99f3180c5048a0d097a1c2a67bc31f06bd33d61ca834e99e7162c4104cf1813202541cf827a99df1d144274ced8e82213a675c38f091d33a625d870499cf16a445d4ce58f322212671c42306bd338643686ac99bf191443e4cdd9142226266dc1d919b3109c2304c8b9412322c5064cd78c8e33562d185a516a1334e3b0889b10c533463c787990f2228c4665cccb1451321604d80990f1e1e446424ccf8f3221fa666c9af12ce022c05d80c116a1332e04d809900f601e444d8843199320fc3b08810998f0c7c425472783b22812380c20f013202543938a210e0228b43b2827504f608bc123837507620eac4fe8a0513f2331618b8cb6998717e450484bd141933063a88a08996f10b41ae47018e4e28841078a25013202543808cb704f632fe1ba8852997b1d4c5044cbb8fc21cda65cc6e90f221d3c3824cb78dd21d043b187050f2228a20e9c1d3017e048245ec95f117932d62c58cb38fca20625adcb5b00e932c626c85de8e031c044274caf86ea215a656c0f106c11c9e51286e90e4e28a43c887e30e861c146528743141212f45068603143232ae2c58818994f0c5c1af4727841e32843938ca710ba3292654c7850f0214e428e4ca78132025413d8859194b213c5164c81875609ea393c7210136026403d807919421c9c3c78c80994702fc19f4ca18e8e2822603c0c3180d1c9e1078a250dd2026404a87050e4e0dd4138822f0e4a1fc45124727944a1ba41078a09097a283439388551459327e3f88724993b076435c4c9b87a61182393c09b013202542fc876d1422210413a84e50fc208bc3934c99870a325e18c83d30679233e4678052992b0dec4fe4c9386f6214a648c279048e27f2647c59f191b030c2df4c8b8ea631f2644c31d11752d563a88704917722ec5aa4c8789ca176a642c8431451320e1f488809903204441f4c7f81860cfa63ec4bd0e0924e614082870c42187c0a881550a36145c5a844d592ba24e220cc4a90a92135220bc41900c2105a624c595189131ee1cb8c79848e09e25e7c40f179d31de2a8854d0e2d31d6402824b0e7131ce1cb836a98e307a433686de989f13d46274c6f8aa6133a636caf90bfa2b7a635cabb0bfa2ada634c55309a9319e402884098cb025c04d8a11143217f43714c638e36265a630c86d0d0a2bd2331c1b50382122a330c6630cc1317e2b88565108131761d781eb0291316e205835098b317ec2f84c578d421b6a5b7c80516dd3156189848698a70e144294c51847e0dba627c8030e6d31363c78716988708bc39f4c41845e0d7261ec99d0f32265261dc3ad10c92f76117836e979730344c44bc98c02219a5d7c9a5175e0dd45e4896112da219c3008c3b13112ebe4d28baf12c225b461d8bdd17952ebe4d2896112da039c4c48601175e2f764b0896d187a25c4014802707422f744ba4c3f8d12176a61ecc3d179225844b683ad10ce30ee3038c3a987b26244b0896d075a18045e54c338452307e3b48718983b)) (q (ReplayFast.packedGroup 6 0x21f2694c2410e7133466618cd100aa016433c867b146234a45ca862f1b8618bc5ca8db1144228b404d80970dc636b45028d5d1b8b30945044dad915a36b26d8ca2d0136025c3718a310bda17bc2798db113f237243a0875b1b8a22c26d8c09b012e1b8c6418d77140a28044568db1145137265188dc7845235ec38c4dc592d626c46578dc502120084126822306d611b41a74dc593fa360c4284dc38136025c6dec6e3114e22ac6de8a049b83282426c8a210fce1d2c3914dbd9b7a28a26d8cd8f1b6136fe3ae87389a532e5404d8cc3012e015402c8cd10cf21b8c6948a2d115628144538a29146218bc6decc031b1e36c45004d299986334402c8055142a2e5404d80970cf21b8c50885a70d2236b44568a050bba214c0738d289b6321cc5124cd199a236c451487691aa936c66d88a089923026404a884f10a61d043a4837506fe32445104db19b6236ee6d48a2c9b731a146a34db18ed636c26dbc89d0dc536c66688da51452330c5ca886710c2224c44e8a190e2e36c439c8db584aa1c626d8c9b100f628845e185ed1b6228426d9c74b173136c62578a090e9636be272858b0a113346668886b00f201ec4074dad945236ae5048da98eaa213a6d3c6851a99349669289f899a333443fe8a211b4a368c5164da58f8e026c04c889b0ece210a6d1c84f1a4f1d345044cd18f8e330c50a809b0132025c04a805500b218bc668875b0e2e210c44d88a3114228b45028a190cea1a142e686b503b2349c4fa4cd180f201ec4084cc3972a015402c8cc30d5e1b446688a1118ca17dc2ff8a2d0cf62e765ce89f49a3b08a43af871a973b2e744294cd199a228b402c80551986180c33d860913ea283450a85a70c5e1a4464789f91a5e27d431783951a0e224468e4cd1942a1a446684da18dd21c1a6cec75f0e2d366e1af8b6706b9237e46f807499a333444294d978eb61c5a668ccc3142a18bc6688667141a28242d385bd0bb613f44274b9d87120e041c38a0513fa2e744fc4cd186ea330c368805500b218bc518867b0c0a36044fa83891409330e50a8097012a015402c8a190cea19e46618cd11b2e05041ba8607145a17ec5088a090c5e169c34085db10ae13fc3594d97943218bc4fa8d9b145a17e45048a110b4e1a046cb8d9d1b3f321c5104d9d8d02169c69787611a25365e3408d969b3727d450c862f0d0a282460989f9012e351c35a8a2903b22814451840b17ad33460738cd10d0a17ec6cd4cd18d0a039c6688d9b942236662d385dc9a7f1f8441f4cd193ea18bc2fc8a09145a34fc66888a31b2f351c5144d3f945a27d460989f910de224469f8cd099ef10dc67b4d958e9a28826c9c0771362036c06a810c9b1b36344284d8f8f2621f26c5c0e706bd35fe265872f8e2e1cbc2564d75812e02541d686071afd35b610787069acf169c68d4d2586fe0e2469489fd13ea03ec06d8d24972b359c5ca807b00ee1aac32986ac9acf2e546ba8d671ada2fc45164d679aea359c5188b950c5e0dd46c58d8f145936463a088509afb026c04c8d7c9b1f026c04c885110fa1d043c78843145236363aa8a089b1717e44308d890ed628726c4c87d0f461db45144d8780ee26c409680af021935d603d80771ae935b65ca8d6d13fa36164298d83812e02541ba837b070227e44fa85fb1aff036c0a54d6d9ace28c45ca862f00f601dc6b68a2d1afe0dd46ae8a051aea360604c80971a5a123a6bfcd6d10a628b26bec8431af71e3c43e4d79940235de1ef88809adb2e5403d80770bf235b44328d758d8218a43544d73888228026b8c8a91adf352c5024d6d9ace28c4317839b072a281464189f89ad7025c04a81031ad30e840a44d67972a01ec03b865d0cce1aa26b2c7e31ac71bbc3914d61981227d26afc3170679357604b809506ea0dfc1c489fd13ea040c2fd81489ab7040c62c4b9580b201545ca86290ce935663008c3a9aaf08a413d4d558136026442088931079354e65e8a1c9aa318bc6a64d4f8f1e1c126a6cd471411352e0ec86b49a93030c1a04d478b161aca5caca0d0c5e1af43608b95145a219443083ab13f21dac50e83b513ea28246a2c0c31a8712f42e24d41862e212a69dcd191411348e25e870c972b2834691869b142a16845ca89f90d7a314c5028d3b192627f23dbc7b7102134ee3178d3b191a27d269dc097012a040c1cc8148972b348c36086bd172a34ea69fc099012e01e403b8b9d08ae122a5cacd3f13fa214c04c809706ea0dfc5ca8a049a7f025c04a8b9d140a32fc60489f50206052269ec05512d6040c08480e0973b026404b8b9c9a77348c02c80550cfa1a6c33d4d2380f601dc35586bd1a4534e61da860c9a6f12bc2de4d358b3e3462699c741190934c62cf8c869a53025c04a8375071205244fa4d23941a28446948a2d1a4618bc69889f50132025442788530e820dd41c389f910aa09ec510822919de2872698c097012a050c05b8d069a5301ec03b8d290d821aaa694cd2910c934be68d89fc9a5b0f444404d299a462844506867f0c5e025c04a8d290d8234b44fa8143016e28346838a109a5b34b464789f89a5b167c61483ad13fa34ae68d89f49a5301ec03b86aa9a4f32fc0a54d23941a19fc6914d25812e025403b89b1021e04441c9814a9a47039c690ca111a3f167c2ee4d1d816e030c1a889f89a3703c42ee4d19897a) (ReplayFast.packedGroup 6 0x386c56b4e199c2e2b241cb8c3718962b5c1b5824715a208bc0738e191c463884713cad51c4b1db44314e238ed6218a710c39706d608bc1238ad11c1e2b3a70fc3d110fd38763d1887e9c37039c4558acd0d12177443a8e149c3322a44558ad5159a1f9c34485dd108a1c9270bc39706d6312c56b824715a22ad470b87410e962e8c56a4e17941a0e5c61b810306d608bc1238ad118962b5c0858ab51c2e17f45668e1910c622a444f8ad515b221cc6f98ad29c33216412f848d090e06540f74e1790ce1dac3b68acf1c1e2b52294c529095938562d38aca98970e5c1b5824715a2312c4274e13908a177a625c74d15691f5e3e58c4a8fab1f5403287d69c230e141bd8aa1088229ca49ac95d1269383e37387e70e493836123836a9c170c7c21b83c49c1309341b94e0780c601843ec4451838207145bf444f88a2020c2274e058e9a213a701c0f10bbd380642387229bff13dc2b38575107937f62268b689bf719c433780669bf319ac336806688f311e4236836a9bef018c03284149beb07142294df38b161f8c6f8c74b1bdf1e4c40c4ded8e8a21426f5c353069e06640704de9889203fc1b64de7952e0f645564b7596ea00cc38d4de58aa2165a6f1c6e718f93786211835c9bbf1db467c4ddd843a1c62618c0411861376e01780330ba537662d08d189baf1d9c38f4dcb86320c5c5364d858bf217426c1c1c10be935f637386e9161d236e4ae88da9ae312a42974d6f805e00cc2ea4ccd86320cf25d3c7431b09172633a85c90cba2834632865714322e9c51086891a6228222e4cd83145219d46668653143228c4632862f0b92181c4fa8d7110be21643448d811add35c651886891ae235f22e4cd83145218bc33a8c65174e33343298a190b921d9c5108a0909ca28c404d8099012e02543448d7b108622a450287170b9a178435a80e703b2372a2e4ca091442026c04c807900ae01ec02c8a1d0dce21c451287dd1022172441e4dcd8f3221f2650cca11441371611787289b0733345048c650cea194c50c862f1a6533365188c65174e28845ca809b012e015402c862f141a19f42cf8d830dc618244fa8a0909ca3714514874b0fce1c8c37886f30b7a16fc43e84b90f5633326e2c59f1a32287404d809900f201ec3b3884310821ed44084d83914e28a433a862f1b1e360a5d3cba710e219d2699c6891a8d2e9e33a8a25174e1d043ae8761143a28a450486e90f2234cc32e8c7d141934ce3c88d3914612e9e5d38c6500aa01643178d33146221846e288a71152286433e8a050d12320c4fc8d751b9937165128ba71a6628c45148d4d8f2634e6317887c9a67319433a862f0cae2864430889b14521a246a64ba79a662e9c632805500b218bc69c86d1143219f430389f51b8a22a450286891a9534e65d38d391b8b016402b8ba70fb628a403c807b101e1cdc63285d9136201ec50484f7094e1c5c50e8751190934e6518862f1b892e9e63285d90cea195c32e8d33174e226c69c8862974f319433a865d141a34cc2cf8657143201e403d880f0d122e9c39b4d338eba34cc50e4c658cea21b46324dd58fc61dfa6e9c7470e1137460ec84609b831d043914dbd8b16361625e85089af3227c693c3b110c931966328d27145a284402a80590bf217f433e4c658c5e19d45188c6513f221d46bc4d55915230aa632cd551a4e28b45ca8a110bde31943178d931b0a174a6c4c8a9184d361651883ab10ce0d4c6c48713143935565ca8d27145a28c404d809700aa01643178dbd0cf934f64398a0098cb28446938a2d0cea2e543178d550d5e194c2fe8c650bde22ac69e8a051462015c02a8c8313f20e541a88875083535565188a111a4e28b433a8b9500aa0164317867d0bf217b46aa8d85146136de4328dab90ce1db445a4da790ea114a6c2ca0510ea300c5004d558bf20e6c43288a91452219c6aa8a21145237043778d8390e228926aac75d1aa9349e5088099012a015402c8da71b06214c42787411b0a19f46ae8d271b5536163a08b950136026404b80951b0a1b8c2ff8a0913ea1d346048dab944231ec5024d859b5628a45ca86d1115a17bc50281031ac1360e6c18dd11b6d360e6c289fd172a026c04b805500b2360c1c0867d13ea17fc3714dd1946218bc6d58a291b0a371643e809b01321e3c41f88430ffa1d6c5128799143936de6e28a209b0b27f46d58a291b0a22b46db4d8580aa01646c2867c9b9f03541a84db7966228126d3c86d0ce935566d68a1c9a4b0e1c42b4cd1803a13cc08685f499871b9c660c7a318f932461d784848f6f076435d4675972a026c04b805500b2330c3db86750cf61b8c4508db7114a28a45168c9114091ede3db8a2d19a2322e6458a1c8f6f33043338a191a4a330c3178da7145230ac3b6809b013201e403d8d550f6e210a6e6cd4b13e9370e2d38db18dce212a6d3cda7142935463a18c469a4b33043338a19142a1a1444d8d51145133066688a1d19862e5404d809700aa01643178a310cf21b8c6608d251b61354e3a7884e9a4b22b44538a05145a0e146ae8d2499832e5404d8cc3012e015402c86790dc633446e18cc11aa628b2660ca1d114e33026a9cdc319a2354a6e5c14313e9372604d80990f1e1e6441e87fd1449370e5ca809b1986025c02a80590cf21b8c5188cd1143a18bc4288a2d114e36c65148dad8f46))) (q (q (ReplayFast.packedGroup 6 0x27a401049c193a200824dec9cd004126e64e28020936b26f401049b193e200824afc9d9004125764f6802092b727940104959939200824a9c9b90041253e4da802092932784010494793ba00824a2c9c1004124a64ea8020924326c4010407f80fe008203ec07d0041010e021802080830104010403d807a0082040c081004100fe01f802080a724a4029400d92520032476c92911d901d64a78074918b253c46248d592b22352463c959118d230e4ac88c29183256c460491d92b6254a486c95b124124064ad890091d3256c47448cd92b62332473c95f11cd23864ae88e0920b257448648e392ba24122d8c9470b6123864a285b091b325242d84329923a0ca203ac8e300e92356470807480a7236402948d391a6014a463c8d500a50036463800c918b231400648c391860032460c8c1001939b63a4874d1585398e3748b8096fb0de45be4de38e8e378a5b3c03716cd2d8e01c8b629bff010c6ff4cc38e96330a668c01919a12c9e0178b26917300a445c41d38706074a60ec7e31839306e3778c1a9bfb010c6fe4e558ed62fea6f4c3991bd131c64528c7081f300dc07c42ff81220bfa0edc08f03b5077604781dc8193009c06442fd81220bf210ac0290429085e014821681ef00dc07b423b807208ea11cc039047113b601d84ec898700ac26144c180561302262c02b0989011e01280468b1b024c2c640c7804e031a71bc2bb1c6d392e1d38be496df02645b74e29874638a26f2c09b1bc935ae3008d6a9787010c5e14c6f806631ba689c7651a2531a60198c688b37026c2cd44f7808613da27cc04309f1134e01984d28b3b026c2ce45978136165a2ccc09b0b31037e01780de81c300bc07040e3805e038a0f6c09703d9012601e804896f70a9c5bd41ef812e07ba5b4c04316d1043601f810c821f00fc0874111807e0442267c033099d039601780e4862b026418a41f1812e07c2128c04104a1134601984d089af00cc26b422d806208b270cc0971c3138e60178e389ae315246b8441980661062658c36306be08bc4248cb10e7922e637386f10de6003410b88b912ba23fa718c847064208543834b6f85720c52498c1d90706118246ec065083d047e08f89cd141a110c22280891caa24c446e831316de1d8c42085670e6d389e27a873e9c4b1b8436d81eb0c1d23767128ad515ae047c2208a731aa62372712c9311caa2ff2498ce6d15a2047c2208a7312622b5c7258e809c23079c2474931926239547124e0f8aee15a44204b29907615ac421493195a22b5472a8e0f15ae24c45668b2906ea2cf2594cb2915a22b54718811f0fce11045398b3d1c220e047138a59147a2b3c1fa81eb0f46398c247493195a22b547078ad7126238c64378ad89263047c2208a7308b2282c4c28b3d1262389c5674e0f956a39541d88e23159e38c437387430fce383a718c86f1c61395672a8e7f159e2b5c4278e8f156939fe08f8e5515ae110473f8a729cb32d3c55a4e4b99de2b5a707ce591031311e1bc8b5c92631f9c3a18e0f0dce1e8c5c38c47046e2064382887f0566162c4984c4b894e1cea08fcab5023e392c56b8c4b1d0629ca725ce93156a3a347254e93956a047c6258a731d1e2b3c72a8e7f15ad3a4634486b89d1f1d4c3a88ad711522b52746c11f0e961d343a38ad515ae2b3c745c3b11d1322a47114e87845e136439d4e85844e09ea741c75311bb2b3c71388dc9d032b3c73fc8531c4f0dd41bd8e269cfb1a445654e7b844e1c6273cc18b091139b61ba83b111bb214c56b48d19ce21fd403a88dd12be234473687a10f3e014a73bc5950dc11eee3dc87bb00cd236e46d8074857b0af414e4d6389ca358a73ac57b0d7139ce287851109261312738c64b1cdf0fc44404e6d90fe21f41f883ef0c92014a735c0bf07e20cfa734c187067d235e029894f11ad399e3488e658b4e176a70bc8450e09047e08f8e169cc70bd440d4e618f2621fa72fc6351595397636c88429c9f20ec2a888409c4f38a452c411f8762047c71388629c9306e42464e279c4e2b2455a876b0eca1db45678ad115aa2e162728c46823f312c5398e2715920ec455a8a0b130a272c454889f11562b5456c8acd0b161a2472488190d661e3c3d1864b10f62b3c5c28e290ed61c6438b88d114b2083c257895f062e0d0c28888cb067a047c0234e4d862e03c41bc83609c4f0ec472a8e27156a393472a83b110de2b647118acf1c9e2b3472dc5fd10c9396638284fb188d395e26c85ec9c9f162c7274e559152227c4558ad515b22b3443a887315962b4c729c6351b1d39463b588669c9f1e8c40c4e4d876228344c387e11c92393456a876d062620ec243884107f20fdc2a880669c9b1f9c725cbfd15a139264548ad50fca21cc5694e4783d2122a722c6e7159d24c62498930917b22f400649319036206417e853b123613044a78930917f0bf402988bf122d24be4ad892e9c870b4c168835c9c8302dc19f4e3f9092346a496c94112be24b271ec79115a538ee26c85e09c7302c40c680e29c6f08241164e358c6a21f2719c0f1147938c63d18ad89c5f0dec4284e2d846a1bcc3924e2b895e1c22714c22917c9388617a822f04f1386e33f85ec9c3306cc0c581ee9c2f213c56b4e139c261c8a625c39706d6091c5688c4b15ae386470b8e23159e1d1c55a4e179c2e2b241cb8c371896) (ReplayFast.packedGroup 6 0x21f2811c64b07c622027ffc58b1a8e161435c864b1ffd1316262892f11a540861f0901f8f5621fa80ec7a110fd406e3ae8718a03312a42a484d0a02f13942845015919a234a809c5890a862062808c5a10b79403e26e900aa01b027c07c4b5f841e2d7a46ac5fb0ba1077646a81dc9f53080c7d44bb98ff22ee2805c5a90bb540265e185d2a00f3c9c5074ffd96fe36140578ffc9d3f024c74f50058bf2400e3ae8866a003039c68f4d69820618046b44fff839e2d6a7fec5f91b0a173c7f080df094e18b403188710ada14ba7fdc7b50e2d3fe62728ac49fef3ef41e24ff58eb61f1c38c4feb8c6e3faa7f9cb190dd22c2a75bc6b50d6606940ed85891d6d3fc62c58d4703061ae27f7c43716b93fb62c3879510313fae0a886209fd3076c46ac8d511f93f9e35c853d0d693f96127873e9fc709241b54fe1831a02c406f4ecb807600d476589c69fbf29bc4518a809cd30c641ee8e688a1f13642874fdd87a60f12651c31907ba328a7edc6130bdd3f66049808f0d753f5e1f0887f1fab0aac1e14fd39f7a382a7e8c43b08722d027e7c4271f9b0f646e84fcb93f2005400c801712a53f2647e81a503b53f1e37b88ba9cbf191472f4fc58c7635da7e1c85315e93f063a087189f7f18d46bb4fbd8356029c0ac4fbb929605f41e2494b8ca2231c4a54fb9802e25727d7ca831f5e2932766cecd0191161632485849f6f027c2d585dc9f6b1d9c5d94fb38fe22c4a7d8c57f0d713ebe33f86891e4e2b9a7d6c0b71b093eae2fc8607147d3ea63bc828a9f4f009c012896102453e962a385969f47040c0a34fa18b56029c2ee4f9f8996173a7cec007001616c27cdc0c506853e6634b85dc9f2f13847cac6970bb53e4e3228d769f231ba45324f8f94ce1f9c5314f8d94ca1f945334f8b9652165a7c4c6ed0dd622f27c3c6891a3d3e1657d87f115f93e0e57f87e515f93e062138f789eff168c2d288bc9efb167c68d4f7b84160a6a7bcc3d312613dde12684f51ead126624c884a9eeb169405e85be9ad727f44fa8d6b142124460ac891105153dce58487e5160d3dc62cf85db00763b127b7caad0fca2aba7b6c6e915c53dae4c58ebf12dd3da67648eb90d693d9e2d18f658dea212a7b1c3d303a211827b0c59f10953d7e0eb86b49ebb0c641ee8f5b818a0cfa7acc1b909153d5e00c801500813d563c085390f093d4e3e0871c9ea31d6c38c4f4f8f4a162440c4f4d963e1f9c58a4ed3816e3b4a7a5c6391d5d3d263fe87369e8f2bec3f38afe9e8b12bc2e04f438c623d062d08c8c9e7f191c3218b588b730d0442285b90e113cf62d185a511753cee32185849d7f180475f4f399a8e292a79bc5a10c62346279ac10302893cce0738b7e9e6316bc4604f2f8f2232d2796c5f910c13cae50f89df16b53ca605b85d29e4f17ec792c1030bdd3c8e37a8f218b5a212a78fc3d3067d3c762fd85ce9e3718cc2c2c5850d653c663e388389e2f31dc2cb4f1582060db2789c5af0b5a054c5a14f11962e162c5604f0f89aa233a762c59f1d8a212a786c84f15e93c2e6a38ab69e13030c783c5c106823c16257820f0e353c0e2cf85da9e03321c55d4cff818633fa77fc6311a8d3bf61e98931149d3bee6438ac69df3321c52b4ef78ece1c6277ac3b310d13bce1bb833e9de315d427b4eef90d62b02776c75d0e6d3bae06c85d69dd3132c2564ee78ace165a772c43b08722d6a771c3191dc3169c4254edf90d62c6276ec0c9118623aa76dc76110c53b663038ed78742219276ac15516a13b4e1ba833e9da322f447780f69d9f181c75f4ecd91d2234a765c58b0a1d3b26049808f0d713b1e374884a9d6b188475a861e942b285400c8015002e24a2762c5db12561aca761c4c3001a24ca495c49f0aba16fc2de80bd09f614ec4954ec18632212a49bcc0d0b3e24da75fc3b310c924de318861f0abe24da75ac5db0bba3ad40d5884b02ae0c6c46088f69d6b1b9c3768eb49257130c495893511761bcc2764ebd89f61aca75dc60d10c924de37686eb0dce00ec2de8d07097a02f449b4eb983b63ade46388fc9d6b00ec2af893789da003449b4eb38b7a12f455b4eb18c863abe25f85bc9d5b2b34565868115913aae7548aeb0d222b72754c6850d122b6a630cc6116013a9e18f835c9d4b174c25385f09d472c0431a8af49d43108c1ec845e9d3f16242c18b5a9d3b037420483509d3703c42f04e9994fe1e6453d4e97837207ba74ac7d700ce3a4e266871c9d1f0bac177820c9d1b092c39f4e838ae615bc256405f80be016c33c8d6e9d03010c01f85f09cff292c5238df3147538de2b4859a993f1bbc64f4e31884e10dc5374b6f9afa27c63cc870493db1ba438249e193c22c5c3cc8b0893d3020c35549e5806200bc1a949e18f261e8c58349dd948203c453b49d993aa19e42e749d58ba6066c2e749d182120db24e6cd7710fa1e8c53049c980c605ba4e0ca7b074229124dec4d10b9d26e618b8e308043268c01049b5931627024d8c987137926ae4bf89b8931f25dc4da496b935626c24afc99312bd25764d3895c92b7267c4ad4959930625624a9c97312a5253e4b7894e9293266c4a44947932e251a4a2c97b128924a64c78928924325ac490403d805a00f24e2c0311c6d022616f8b6e809300b40244047811a00d402340198032022200bc0170111005600a80888043)) (q (ReplayFast.packedGroup 6 0xfa44bb831706ee00cc01785d7219331fc4c34f6b8ed621826b7c0130022003c1f483d312d632b643789449347004c008800f1ed6268c437896a9347004400780132256269c4d189b11ade32b46ed89930bf2262c34489830c5e004c008800f076244b48644cad806600bc30185d2934744ac4d38cad132e268c4c98dd7915639524d1c011001e004c89589a7195a265c6eb89a312b1375e7b580130022003c34288751251268e3228033006221f46a3878f1bae268a83ec6891d8932b6008800f002644ac4d38cad12de0ecc4c184bd225a00843d187510e0a211468c86451326182483e4cad92ee0044007801300623dac89589a71c96254c897899b06f20c5c01680130022003c01883b10eca09dc87e822f00421e8c43e8645132622ac43485fd195a262a897d09313460ec4896c76d21f944ae7b5802f0062448c4b983f506a9449e3fa88daa247324c4bb501f87de407a88fc43f01da0d7a880d1011325445e3a98850a1ab00cc017865d0ba931564518c549ed725dc86a8f6b00260044007895d12d600440078013222e324c4a9503b801e004c00889b10c0a40ea7b5c00f0022004c86a896b12ee445c4a9911f1326448c7b58379225626d47a189b1217f17e46ed4f6b92ee003c008801321aa25ac88f89932246227c4b78f6b0766449c3038983130e18c485f5123801e004400990d5224625aa85fc8630b3e1a2469a90bea25725ec894c437063e2d72893c02f005a003c1d98ebf0296051c0f08110a24700440078013224321b4494511f8022003c009911712a625ec21b831f2242448c6bc507d876641f288ac0130022003c839c5fd0c12262c839894ea227004c008800f1362180c81d50d592f625dc88f90d512e6445488989a6a22b25dc88a8852a24b193443e50d580260044007912121f6448421b831f0026004400790d5224717f4304898b16ba253a86ac8ab076221a43b680130022003c86a507d805e00b483e5121805e00b41ba837906f625bc4d3860920f9447e4bd80130022003c4c9911f12a644046bb511f805e004c008800f0062444c1a98cbf997e257288ec2d711b511a61a9846906a9446e24a851c924f03d42ee43f3918e249c1f94c638e8200cc018874f18c54466061908ca22700bc0189112a22f00bc018840b06a944561ba837b13ca25ca889c3a706a53d8e2128f62a22314ec29e8d1483074444230818302fe341a888c189030a341a887c58b12b144361088f7ea217091418382f2a2131a046a35107930644162c586baa207090c2238370a203004c008800f0c5e19146b789b0a1ff1bec43e45bb8b760d0237dc84b0df616f287ec02d006243e287dc85312b943e6189827aa1ef17f487ac8ab184d43ce79e88ff042943c61ec8e1ca1df04040f850ed8dd61bb445d405d80ba00b401890eb84ee09ec1708314a1d30f4419f50e78c0243961da8864a1c7004c008800f1156229c4bf8b4b004143863f3881a9f4700bc0168fa297bf12f40618bdea1bf180486ec3b510cd436e37088590db94366849896aa1af02142cc50d580421dac3b2899721262522869c4e51ac943463488d1aa19f1a4469850cd89ca1a442ed50cb8296051c0da81f0a193351c01050c7a1260082862c6451805430e25f84b716a143063228880926f1a242cf8963004618c4762884b126e176a85fc0130022003c4cb875d190e252285ec0ff028142ee0dc81f0a17317dc2e84da18426368285bc7c10f7e019a85ac3ad2167036c1a850b180c601843ee50af89ca380a856c4e909d62d0a855c4110826019a854c2d703fa0a22853c2290e3141d683a8704a14b0d7c844842b11b5428e423833ca14306e40f644c18a6a130284fc2290f821efc1a783530332019a84eca19002e00544af509b87de42663d7887ea12f1bb418d884aa12b0e541b550938fce1d0c37387a3170e1c145de8c3910fa21fc820881b056607d42a082d103122d6446b891712060bf45a48214a12317e42f6508f8bee173a846c3df067d422e0dd810ca1130d7c16d8360a10f16a426e85dea10b091c1cf8276a10702e418e833ea1030fa41c18345067a02fc05c884706361c1c38487ad0f5e12cc5a84fb591523ed2605c5d10ba606746054b839d3a2e0a5abc6ef16ad1c4638887130ab141fe00b8019007d41f60f5814aa0f71ff439c4c578b26315a83cc5f10ae62f0a83bc603175541d625785cea0e7343c4c15071899a365a837c093011a1444503506d8cce19ac32b8675130e2f3c550506b8d222b7a834cba11625419e2ca86e4a0cb129c26750638b421882830c0af01bd417e188883ea0bb07dc154828a83f707ec10b505b90a23f061078fc0a0b322ac767505791562eaa79ac1eb07323cd282ac38318fd414e6c285d30cca414625384d0a09f194c2e8504d89b22f02825c6df0dca15a42cc4d0f8186343a824c5a11741411e53f8d671491411635186a11ead410e3c88818a083024c048881e97ff1f445ff503f83261b9281ec6f7109540de1e5877d0c4d2e565ca9036a07700bc01989870cce175a5cac09701362e5437250398cce174281bc09701361b8a81ac03b006e177a819c053128540c6313861f02aa054431c8b509f3715ec37243dd86320f747cd502f8dd240b63c88704a057030c2e0502989ca1c8c42285daa04f1d844335025a042408c46786490f52) (ReplayFast.packedGroup 6 0x1b9c661915892a7004c007801113ca254c01188ab20ee25bc4c3405d80ba269c01680130022003c8ab912d129200847d1886293270bd422f498b81ce2f724bfc22f04ed00b6008800f002600b48b0405b8b2620e2019c1d9024100b663189970066261c0098011001e27944a9802d1326016c4b5889d20e6219202dc02d13260044007801313ca254c4bf898b114e016c010498b8066261c01689930022003c00989e512a625be6318997222a219202dcc631696265a016c011001e004c4f28953004600cc4c3897f00b6218c016894f12de0dbc117800f00260044631899722ae1db44a48c39004125be0ec80c3006200be0738120805b016c43286af0066261c017802d13364364865898a80b71abc0198987005e00b485f898b1bb625bc02d90d9219705040738f8680b7016c017802d2195376e85f898b0d12004c008800f1bb625ac44d802112fe076435c8013001e004488750bf92fe004c00780111336253c0ec8ddb12d6226c0109107001e00440098ddb12d600cc4c386312241376e008800f002627944a98033130e40544bf403392fe004c008800f22c642fc6ed898b129e00cc871899303b21a248b3889b12d6440435a50e38022003c00989e512a616cc63189972226438c4b5516780260044007802112fe458c6ed894f217e262c0ec8689221e1ae2019c013001e00446ed894f10ca180c85f898b13261a240ec86b5006600bc31785d4a2cb1a442ee51638026003c008916180ba25728afc6851a95456e34286b4a2ab169c34085dca1b3008c02d813103e206dc1b6405d90a600c60098011001e00c48ad894880630dd40098011001e01744d890d912ba008c016803122a9456e0098011001e01744d890d912ba318c6778996a1b30dd401180130022003c4f289531bb6253c1c189ab22ae44b44a480211f4641dc86ad0bf1316004400780131326260c27290d912d6435449490fd8b4e1a042ed50d998c6424c4cb4fa398c6265c0098011001e227c86c4ddb8c0e376a4cdc0230c023e8a4bdc6451a290176008800f00260dd44cd89a713ca254c011805b005e00b4018805d12f625fc1c1896f22b609dc1b48141028e06dc30481f092f70174008800f00260dd44cd89a713ca254c6318997004611044bd90fd12d60f7c6bb8ccf0c76256c4388928a1fb0dd444f915b10c50176011899b134e0dd46318997002600440078e0d22b6252487e802100ba424c4b5915d913e218a87ec37521fa25fc0098011001e27944318953114e226c4c9901512d5456e63189970026003c008915712921b9c3a0876d0042260c66184bd22b325ac382879110d6256a8abc023005a00c4842c7652109266e1ba8c63132e008c016803119de266c8aac24719da09da8a9c59f0bbd45461238e0d04e2453e1718314a29b0e648a5c103186d452608185ff1845048e0618122a24708bc64f4c6398c6269c3b59122a28b1e3c5a45123806600c438d4c63802600440079123135645140108c63109d451e0f286dca28b008c1cb876921f9448e008800f0026448c6298952a247008c0178031195b0e441a942db85b632b287dc1ff03ea0cf2656c2d108bd268e19185a5109525de484891892e7027c5a8493789622d4202fc0f106c5008e02f802312e60dd44f2477d8c7622020a1c5a10c7616fa02fc0130022003c87d802312e600bc01883ab06a5008e4d1897f12ee00bc01680130022003c1bb8317195a25bc011842d0efa0d7c07381430392326c02f89448efb003c009801112ee0c5c3be898b0046264c656896f134625fc8918c53134e181c4c38937125210b41bb802f005a0d7c07381410392326c43a8944a28710b48a0c31706ee310202fc0130022003c437887512d6017c4949139130d448e656896f076a448a89ec7e70e5544d62c5881ea0770f9419e899f855a117a3bec9a312fe25dc1bb8cad12de004c008800f133e268c656896f00461df4080805b005a00bc0a190bb0bdd40c62fd85d2a02b1914641477d934625fc4bb8cad06ee40544d1897f12ee10b4011805b03e232b44b7831706ee00bc016877ca02b25bc0098011001e267e30090fa92d3405402349639202085a011c9a312fe003c0088013004625ac1f48cad12de44d44da85ff12ee0c5c1bb802f005a10b41af80e702860724230477d9b16050a011c00f0026004489a89b5227a1a6c4948cad12de40ec2d0867f134625fc4bb842d062e0ddc4b48963004621bc435897b133e0f4c791884b199a0f0c37b82a90efa40c289fcd8b0bdd44f64d1897f12ee10b418b83771b1632b44b7800f0026004489a89b5227717fc2f75135995a25bc89185d90c120ed489a51398c76320a89bc31706ee10ac07a835e9eb70f9c7ad512380260044007912299370ddc2118c9aa26b00bc016800f028e052c0da8110a2671d944335123a2462572656c0130022003c6568c1312b932b64bb89a312fe10b4656513187d231fa6b7c6871f6132b64d1897f001e00440098cad12d60fa46b7899303b225dc1bb8460995b003c0098011226235bc4c989a312fe3de46565131934625fc2168976a257169c864c6811a3535be4bb8317134625fc1bb90c9222631fc4d18d6f12fd43264bb8317134625fc1bb80130022003c4b583e92256180c864512b934625fc0078011002625ac895912f8c5e320a895c9a312fe)))) (q (q (q (ReplayFast.packedGroup 6 0x172404d8c8b0c121b745ce8a3100f201dc03d869b142a18ec6018d3c9b3f322c4278b310e8246ac4fe4d3b935e022c4b38b8385f22e0a697c75d10c5322e6458d3b172a17642d9860f191634ec2cf89f50136025c2e486e1141219fc6438a210b3e344c6974d3b9916167c4fa8b9d146201e403b807b234618ec50a8d3b145a22ac4538a05145247744fe91e313f2367c1ec91de9b3f21fc3c787a3143a429c6cf8a08a3c70df418b91cea3bb34ec51691dd23c3344c51051dd973a28c469d8a2d114e28a43f3909323ba28728efc875140147766458099012a0e7c3b58279045e2824272874b0e55476e04c809506ea0e0c4fc8d131442424c50e82290ed609ea8ecc0c3068934ee4268c8b0bb216cc69d51d78f5621fc157881aa3a70e5c70651a3991617642d991a31452229c8e951a3a34628228eaca1d236a28828d1cc8b0b3e2e745188da91a3228b450e8d8d1b3f172442c875d2346367a8e9ca2d1a77183c42a4c8b973a28c404d809700f201dc03d8a1118ca322c51685fd0dba1a6c50a863b0b4234ec50e8deb8b4218ec3b58d8da34a16f2626c4af1899322e6458a110b6636341e891d310a627d41ba838707120e044fc8a0513fa08a423689d11bd5474e6328a11173a28c404d809700f201dc03d86e10d361df450a4d8d9b1a214a8e8c3d910fd36364fa8375070e27e4114834e973b2e7444e8a2d114236328e7c42d16b9338688b8a0896771d7c59d4b9d8136025c8e786e1172a01dc03d8b9d145a17f46704b9da39e026c04b86e1172a01dc03d886d0d5a17fc5ce51c78136025c8e386dca39f195c33a4d8da39e28744528a05145236341ba838513f208a4445834ea38f1a6c8e351cf9aa628a222ec45d19e547361a980af1bd5472e0e786b4a3930ac422f51c790aa28428e2c37304c20db28e1c7ad10f947066778a209b47368c5105033a06616324a0c9410b1946fe31d8d8ea37b1e8c38251bb8c7621f28dcc6451a953326344902914111c065128701199146de3228d8ea36b22748498a30a3671d448be4dd1885a0df46e851b18e9632aa8d7c76d10c135ce18b83191ae627f28d6c097012a01dc8d451ab81320254123839d04f10ca64618328a34f08bc39d48559b4628842ec8099012e025403b8ced10a60dd442a89f504f2052c0a48247234d46a60a58149234f02bc08851a5895e313443e51a38136025c33f86890dba28628d0c0db0ba1467e518909314512fe6220838f00c2467c0c68193079e121443982df17f20d3a8cfc38f06a14676189883aa2d31d7c8b4519b881e2d328ccc76d232f0e7c43151958f221dfa8c9c19b18de0074070518b86a60d3c0cc918aa3230d3c8c7c3fd07fe019a8c6c353069e1c6438d81990aaa462e1648066a3132c448c3c755157d46163b28bc4a30721f444087a907c6233a8c0c3f902ca067a8bfc2f108ae0214407517d8f2231f28bdc5f90b9d45e62ab819d00cd3cc62d68f30831718b443a81b3031605ba8bbc8990baa1c541aa51758ec645ce122873899d31eb467451718b0a1acc35a857f03022d6a8b7c9fd002e005400c898ea2db228c1898842a2d7194c85c4de195662a746f08a84a2d31d8c3ef516792da27cc46b516593460c84460516380a6255c3d850a38dfa428a621c7e11885458606a80dd02e1253e4fa8017003200544a75159862e36c28abc31706ee0d72896c5890c86342a890c1d70c8e1ad288ac1c1021d444e6438a5aa21f1f8c532500b8132025413a885f04e12e0e17d8b5a8927124c805400f801e2e0a855c00f215541160079044a0ff003c83f4bff801e2ffa85bc00f216d427e007909e9817003c6054f77801e3dda7abc00f1ead3a560078e9480ff003c03f407d801e01f201fc00f007d020600780808083003c0204e81801e3a02021c00f008537ee0078dfa8faf003c3eb4df9801e37e23ddc00f0f7537ae0078dea9843003c6104bcf801e2f3a330c00f0cc12dde0078b7680cf003c0334b4d801e2d32883c4e51aa144062aa84d0a1a71d2c86950fd89a21752871c5490a5941de1608314997f063c0b7495d8e9e438a3a4c00f008200fc1d1836f20ee227c4ae88a5197e1d244c7495b85760a6a3a4c00f12be008403e8041007e010c03f808110da21ac49486a912b6203c2fa873f136a25243a48b3d22aa0d6c64f50e38452251a83bc3a321c632fc205834f04ce2fec114907712b9438e0078041007e43f41b7800f21c601f403f90d4a1fb003c871807d00fe0e3c86a50cb881611bc86550e3881643661d18486a0ef41dc4a350d590de115a85fc19703dd32fe85f83a7197d42fe007807d008200fc03f83131146102c43790bf090d432e0c98350a17f0dbc22b50779aa60082839c37f16713e8e1d583509bb703bc34c85dc98c70e5c2208e0c97bb084418d834093cb0e5c1b849a781e204824cdc39f132f1db44344987915641da4c1c76d171d00b63d783eb10fd008e41286e080271ff4008c7631869003e0098011001e008c016839f22c125be27290fc90af1a9c2f746938b4e433202ec0ef0d26347a018c2e1091900b601880130022003c02e8741005a215c4ae48358912121441a88ae92a7169c8b2402d80ba260c01680130022003c4a9896f1362004c008800f22ae44b44a490d5004125be3a08c63132e12f4008800f0026455c89689490042) (ReplayFast.packedGroup 6 0x12a41168ce1073630dc246816f1ae618b442585a71429338603c82512015311e18b8c4699931be40458a050e02283446485c900aa016465285d1197b3b3c61380de994b00744de4b958b92015402c8d850bf245ec75f8c2709a226e600e80de9193022c502889f1152467a380c67514321c0451088c9146226e466f48c98e0228840458a05102f227c5fe4701811628141d888c914521d0c03c80770116281440b8a31113e1b9c04c8097091a123c1fd8457175621ac38048c980f201dc0458a05102e28c444f8099012e0ec4246848f07f6466422b48178116281433a8a192126191451488a907623602045c09b0132022c46487e1172a205c6898a210fce1b9c514876d19e220f4107878f0e0d32863039026993b1a247814b95945a2e548e04c8b8a8a14fc35d4b95945a23243f0808b172a213a5cec68d1f612e563a08c3491932324684808b1a26328446448178e821be402b8b95197a28b41cf8cf1102e08b25cac741013202545ca8a2d0e8a28841c88c78972b28243a391e0964f1b9c39248c98cea28645938a211192332450848c9909e28b45938a210dce022c1ac85d91ad61c941178b9510de23245184b958cea286422c807900ee28042298f81212a27e25afc6850c621ad2593c08b1a2632924dcc7a314521d846e449678f321ba4667870707a2083c1a748c98cea286403c807700f621cc43a8a25142a18d46e648558f4e233a40bc099012a09ec1038278902b09ec13c82070459141625584f8811727f40458a2d06fe3382045c08b14521db44fe842d0132025403c8967102a27e41d5827b04f2086c1288817142221542828a0c902b172404c809506ee0c5c8ab8815119208bc5068a1104ea2d7c6c249678eda10b433a8a1900f201dc03d867f0d121a145088a1512ce3f2c1bb8317102a0d7c7998a0c92cf1db433a8a191bbe2f1444d85f910ea28c450690c51401232604c809506ee0c5c8ab8b5d045e27d41da827890ab35d44fa837d1c7e2d72282c76d012e02542cf88151a36176c2ee89f913ea13640738bc507563d242828140902f1db44fe86f90cea286442a8a0d102a27e46ef8bc51136180451891b913e9205604c809506ee0c5c8ab822f04ea09e410783b51a9227d2045c9fd011641cc516408b902619d450c84590df22c9c464808b13ea0ed430091ab18762f1445a87410eca282451087e719561e444358a248117232437c8b27141a27f42168675143201e403b807b011619fc3428a1513fa0df433a8a191412162c3a884bd0a1213642fa80e706be0c7c8ef408b86fa19d450c81d9085a022c4b391210d72118423285890b060abc40a8d3b102e234c88f89011371232637c8b27141a27f433a8a1914221a242cf8d2b0df22c9c5068675143228442cf868913fa10b40458967022628242c58751097a23242de86b90a22117402387a7135f3cfc46548c98cea28642c58689135e022c0c186b9225a144428481d1008e13844648d3b11b61fbc40f4b278cea2864504858b10aa284459389f50c0e0ed48d64b278d12327242ac5c90132025403c805700b245ec2fc8d8509a2007c25385f11b0e364c433822d0eca09441384675941219d442a8a2c8ceb2e7451891dd203628041ec8b950cea322c5068603114e28a42138ef3142245ec6c284af236a27f418f8b271d4239041af846101ce04642f884d90a1a205c2854b2793fa116403c807700ae01ec02c8b2706ee3f2a779cef3236b2e544538a29191628343018d13073e288472891b49de7406c50091dd012e19d404d8c8b141a180c36e8b9d146201ec03b85d90d5a413c05b83d900f227f418f91d51de63f2a8eac9fd08b2015c02c8d75164e473c4fa501ba3ba2e546458a0d173a28c403c807700f621545168603114e28a480d837523b627d46ba8fcb10ce0ddc8ea89fca3b7476c1be89fca037025c33a809b1916283442a8a2d0c061b7403b807b203621d4356501b8cea322c5068855145a2e7451891dd00f201dc03d8d85016e479c4fe91e50cea322c5068d8522f62e544538603173a015c03d805901aa364c2f888731786129c3ed892109a2088c80d51e7991628345ca88a71452180c5ce8a3110e628943c98b4913f20e5443391d59a261dac8ea51b5a36a2872720c07b00f201dc6458a0d13ea35d47e58675142235ac6c283171c8147967e58d5d87d2348618b833e90ab47746458a0d1a4221545088d5d10a534868ee8c8b1a4228328eecb95140a22ac51688ad1c2736a45144d9f89ca384a6b0c01b02dd2e566458a0d172a180c5168a091ac2471c5024d61991628345ca8603145a34863028d608ceb322c50686530ce9322e6908c8b0136025c03c807700f6167c2d08a1118ca28542ff869b0db934866908a051916367c3048a2d1412471e04c809500f201dc03d884f10a61d043a6875306ea288450e8c7b04f627f4114837b1f95367e6908a0519162e745188097012a01e403b807b172a22ac516885518ca471c50a863b0b7e02dc1d7814a9b2b0fb469ec64f110134865048d21145a367c6ca884e8973193425c85bc9a43025c6458609012a16cc2e4809b0dba19fc8ee83ad0292039c6908c8b0c122e544538a29012e172404d86dd173a28c403c807700f61a6c69e8a15237e28928eec3b52357025c04a80550296052405780e2a3470e844334d3d812e)) (q (ReplayFast.packedGroup 6 0x5ba7d8ca5514a228cc529837d08463f326dec7511b793ea63a3874315853dee02a801520fd3d5e533910f14c5397e72f8acd0c762baa79fc0fd01c6052a5a9c5a304222d4a795c1010bdd3ade121836a8067030c1c180329d6b015400b8019002a25aa720c1c116d1384e177809a9b77042c2f7409b80aa026a6d0ce5f10f924ae422892a96df0df48e7480d8ee22dba405c79d1b4119de4058087101919ce33980630ced36962d38eb49abf3b2475b4d13908e4592660c751195532063a88cc0986300ec8564a3186324232516c319223128a60478fe8944b26647954a218dd2465250ec383226128663e4907094231ba48d94a0d900a45d2504c397220528162fb9038898312542604a0185563ea24fec2e71ef514162b6850492b708244ad49f98166422a4a4c055002e005400c894893eb346453849ab80aa005c00a8019135524860e183728ceb091c58945c980aa30c204dc0171ead026656c8f8715d1025610784af0e3d022e21b8ea680ab0154504407b8c8a01de2cf8d8c80b30fa403c405580aa3ec40458a1d012a28b43b38719041e01645188a011b762814490887b00ee27f42e4807986ee357a03bc08b143a016451886751432248403b807900f618d450a8095145a01547d8809901361d9c41e88711a262042490c095145a36ec50280591462320c2e4cc8113f1107e1a880b70b89025602c884d0cea36ec02a8fb1013602644598ced108501660458a1d00aa3694516884f0116287402a8da5145a36ec5028fb100f201dc03d8741214e314c7e54055812a19d450c807900ee01ec5148a0d1c2628b402a8a2117861d2c3f38059146221b450a86a90d0a40a48488a1080b328a433a8a1900f201dc03d91b480af1a1431a8d4680ab022c50e8095141a132c02c8dbb0cea01e403b807b0b921d7438c8055116a21ac436880f0d523bb439c84f7040e35d4490405580aa01640458a1d141a1d742e4889910c2218c51886071c8227d202ac05901162874506875d0e3202542658dbb0cea01e402b805500f63cfc5128863101e0d1c435841e9e7f222c45a4a258116287403d875d1dda3cb427b4a0d8cea2864514858b141a19d450c807900ee01ec8398a31235628944388f3ea0e719d450c807900ee01ec4368f3f942a360634286310d65016602c90731459016602b80591e7e1f6c4438d80a38332dc11782749b033cfc51280590f1e19d450c8a290b1602540458a1d00f201ec40791c1099e129c6c051c19e7e01e403d880f144a022c50e80950e1e1e3c33a8a191452162c2658f2d09ee36028dcc89f1ca946ae3c98a009b033bb46c04dbb8cea28646dd807900ee01ec8d588a9113e28a451891b58b1628043c98a2510e246b68cf8a14a35736ec0458e551439467e34286350d6541ce7d88e129b77471c51640958116287483987171f6228a46dd86751432022c50e90730e2e3ec4514858b1e7e28943c780951b0328843a58a2918cb1f8c40c4095812a2844632917b141a022c50e90730e2e3ec479f871b041e01e403b807b1b023f2c68989fd101e1ce412a8867062e18044fa909981860de41a04d818116347450e4095a0e6176484c8a21011628748cf87171f623cfc03d8d1313fa46ac26c84f7003a360450680950b3e380c4fa51ab8116287403c807b101e3bb28cfc6751432022c50e90730e2e3ec4514858b1e7e28943c78a2d0eaa32ca84cd0730116287438b8fb11e7e28a48698a24a0e7022c50e8ced0ed628b279fc08b143a1e3c3de8f3ea037040c1c9836ea017006c06f4fb1811628743c787c71e7f28045184d038ece2e9204bc0c306f20cfa04ac0551902038c04b809500ee0ed48d58d0302813cce07385e09de71dac6b94e4180f601e403b8c811f960ec41cf8a0513fa35ae1f48c95885a2df2500c07b00f201dc64a8a2d19023f2c43e8dc91ad62802640c08b143a1dac04c80951901385e06d8da387520d4a695c0db0c2132566d1808b143a1d7c04c80951a56280464a8a2d1b9227e4640c229190137261ef887e992b022c50e875f0132025403c807700f6214c1ba827b04f208a41238c951f95364e1148d8787460d3a6c0c08b143a01ec2e48d810baa132c49084f716e136060458a1d00aa360430385cb1a3a037a6c0c08b143a1d7c02a9003178a0ed406f4d2b8cea286403c807700f634aa6bacd85015e2dfa6b9c60721b935ae33a8a1900f201dc03d863510ea285269dc42d22ad34ae43a8e35142934264548ef49a0718040884cf1816e0d5a670c0db0ba9332e11f836a85a7118423382d305fd332670b85bc994b0c5c1b04c858dda07d43834b958e9e340a464c7ed10311c061f090988117332c3808a0d0b92022c50286f900aa01644648b95194a174464280df076644ca642c08b140a23245ca83a722652e563808a0d0bf2284433a8a190d1228240458a0500f201dc03d8b95113e22a45188a291a8e1d4431a8c8510e228525cac8c901162ff450248c994121c0450685c90116281437c8099012e015c02a805914421b9c3a388c9199232145ca801b003a13442ea80d5045a21cc4358ce1083a0e6c2474b9594422e545088a0909ca181c03b810f19e2026404b807900ee0e9c246848f07ea115c6e28b9299e3181c5ca8077021e284433a807b0d56172404c809700f2015c02a80591f96037c2ea84d1003e) (ReplayFast.packedGroup 6 0x4cb4643429f90ea4ba4042808708ae1c4c438829ea663498c997c38f069d4cb6546859f15150a7e00f84cf047e0834032829ea6572b046438ae2a6531c1443e92e3a5c62b3a993c20f264b4bcc3849323960e2b7c5828abd264313945e0531f8ec64c764279314a637213c4f8cb19161627c4590531980ca134298bc3a521654c5658c8b0b101a2c827d9cfb316314c4e58387f116094c463a0930da61a4c02987c3ab24994c065639301163d4c36979930b93c244643828b0715be2c148698abca6130eac1a7511996222c5c5848ae525f24462983cae90d122c0a972d2e515bd4c1657d868915c14c0e572868915fd4c065748b1b21a62c5297fcae525fb4be42ed52fb958e2ba46438b149cff39fc52452f99622139456152f7960e327c58252f5963e2c6c8168b0ca5e735f458386ef16094bc64278b20a5df2b9c3448b00a5db0c3416552eb962e27b45844cb5960e2af465a8af8a5d3007c26952e7a1262bea972c68915f14b8e3228af899732c7c5908b1b19722c32970c6450b794b7e5388a8114fe29f46f98a78a5bb191455352db8a9a133a96cc2af1295431e8638946822306ec0598110a5af2c7c6d48ac6a5ab2c5431d8aeea3e7018c032841c886b22b48f94433886610d45a052d384520e8c1ab5067915a419a968c54d0aa61b92967c44709194b36189876304f12d4e5c48f750b8a2d4c2de52cb8ed220e2964cd150b7a168456d52c7843646d2962c76924554ab625792aca587090494e52c18ebe1cda95fc75f257b08745ba4c4d84522dd2284c819189a142295dc5fb23414ae62fd903101b617442a98dfb21564ade112835692d3075c0ec8968a063036c81852b58ebe1ce276ac1511da94ace4118718a5630f7c73052af8ba6275406f412f8baa04bc2e752ab8d8a4aaa956c62f0b9d4aae36085cea5530c1c13852a79ef2291a952c0ff06e14a8e0618a8714622aca950c4f300854a7e1f48460a53b1d7c39d529b821611241b9529989e61cfa94bc6e50d42166294ac39717dd4a4e12383970ec639048e9529185c620fa947c19303dd4a3608485f4a5170c3414f5289889217241c784471ef60dba943c809100e3dea942c90111a54a0e1c88e0ca50313cc27a8015008549fe0ca81ec936b006400a8017136949f61c88beea4f71e4c40d52798336038293bc27904ee0afc18a527587223ada939c06724e313342e7526f80c6064c2cc86dca4db44042ea526b8c0a48542e8518b8456462c38e51f583ea0b5c15491f4a4d30ebc0f58144a24f1fdc89352678ec645b2932c63b0c49498e204840700cd498606c8066a4bf0fa416d833d207647d611d91f5042d25ce21686f112e5366e42586f11b3549761cf8866a4b70e448c55259a4b228e41bf8a34a4b30e241c08a6ea4af29241c48aaca1431b9485086daa4ab08fc02050738c6241ca4b9c3e906ee0c5c1ae835f19062d2481d833f21f6061c2a28972a4a71e44655525185023b92927c1d91859493610d834ea4970eac52d52498762180c45588648777212c1dd8780906720cc36f440587f20fdc0334403880a100c03352478a2e2d6a749cbff1d25491639c8ef10e75490e220836aa3930adc8e4499f8566267a8cdcb010c622bd202ac055233545e602a9178a31701548c5519180aa46428c6c0552319003e02a800ea1570154855504580aa41125ffc05517fd42de02a90b6a13f015484f4c0b80aa302a7bbc0551eed3a5602a8e94802f015400b401580aa005200cc055003137ee02a8dfa8faf01543eb4dfd80aa37f26fcc0551bf11eee02a87ba984301546104bcf80aa2f3a330c0550cc12dde02a8b76809301540244b6980aa2da2033c05500cd2d3602a8b4ca4830adc1f9523f80aa026c00a8019002e010c39e523d80aa197c32d8066a47706548594d178dd2345a91cc2c5045948de02a804904e148d61ce8f14a4670b1c1aa4fb980aa00647dc52318ae615dc393522f8f32378a916c0551bf61f6a915c05504524632914c42d155d489e1bf8850a44b1b7c371854f0b31463e02a918ea4470b14910c19d0835487e16482c706ad48763228dcc8047208c0114e4180aa0dbc39d8e410e71486e1148352a43317bc90bc0af0219485602a86650cd2019a909c055002e005400c8944a423239c47751fb876244cc531899714ce2194728889f23f5483e3448c86932f0ec445489968a5b15b4255852ca41b1d9439c520b82120dca904c21d1d1d481e041808709ee481600e810e9fd306ec7f45203832607b2900c79314c947fe3ad8738a3fb32e453243bd91020ef431051fb94c2424c53551f9870229428fbc8ad233947d647188fea3e707ac37151f1920a233a8f7c22f164d47b6188848ea3d7071437051e980aa20ec41c83110b2a37e45e78898a3cf041c03e51e58f1e15ec41c50338c8a1a24698859f1a2a341c2ed887d1102342c25f818509d61ebc8194fa58aca3e928f0c437063e0d928efd09314cd4776178836aa3b7070c0e2836ca3ab015436581e90f7620fa8e7c24318e5471e0558156a36b090413b51b3820e05a405a51ab8bfa17b28cac24f0e7145d63f88a64a2cb0abc40e513189ca44663f88c44a21f474452949f18dd227c2881c4e5188942b6272908b8e8e311283fca53063e2942839c6810d65338e1bb8ce28cfb018433e507195321e8c5494fe98166))) (q (q (ReplayFast.packedGroup 6 0xc647ee45658bea1d7c27c416f88a6021c6b8862d25160b8c17682f10e2601fc0b784a7031e1cfc1aa85650ed61d0459cc84f13932b5c54d8b1915ce2c4c534831926a9159622785f506ce040c91b441994ce298c52b8a5f1be62992095c87510da106498a829f25ae4c7c2b2845705da0b8c59c812b2492272265cc8ab1a4d27263a084af269e32e4975936f13924c442e59366939332e44e4935326ca0cdc53491fd14c14c468d085d10092035406e827100fe0894263806682574c542b2931108ae021c35585f91b0a0b8c176934f095e1d043b28bc3076217c44329217025611b485a827123f6083c3868a931b922c32988d3150aca115c04386ab05da45fc98885e526e14c4698a8565095e32e4457845705c60bb43a0876f26de4c449a99365041e0f44138848f009204dc2e85311a342174490b80d5254217c2985c765261915962b29315261612bc9bf876526214c2e223937b264d159622393152616261c9bb85650c0a40643169375252a1dba2b2d31526d635c42b2933ca6ef17dc98e530b888e4c54257874126ee4bcc9c1930b26014e0e98e85f90edd4dde223931527024064316936b25164ddc04d87330e6215e42a6859ca70312bc9bfc74126354dae9b5862ca2eb45d4531513196162c645628ae722622c4a9beca8514d62ba46238a4ea6f7111c35285f90bf600549448fcb129e304c7dc537391522eaa993c6a500320054740531f8eda12bc3a0931ea63b17bc2f68f7b021213bc02152d788324c54257874108a6113c04382f105da2ce496b931d0d364de499386030e7e4bcc9a385d11726468406a810ea64f021c99353718e7e1dba98ec087116a1aac98e876f0bf22f6a98ec7652639423654c908d14cd4c763a0931ca6d74a2c2e8531d895e1cfc2f59370a5af1db498a845305e20b8c59c808726d61a6c1768087095e1d0496b931ca6d740b441f876d11654c5604293149673106414f808701060bc417682e31ae218b494585d126d64dcc59c86030bee4c9e3b792d7a6f21cfa59ccd710c5a4a2c2e884af0e822ce46c2860710b2217c70c848f031e05bc00e84d109ee47cc39f932706a52ce63b788af0e7e129c26884f70bf6386496b89e126ce47cc24783751672214c6e48a68a6cf0e8c9b38350a5af4b5c5905373a516113c9bb9372a6f3129c27b53779b0a181c42f836f26eb02cc0875373895e1d043b7873f094e010c059937186de4dbe1ba89c8a6d71064041928b0ba20b8c17682f1010e12bc3a0936b26e2180c9a5854d26de13429b8c4af0e8240b441f8859263d4dae20c80832516174417182ed05e2021c257874126d6180c2fb937126df129c9b75371810e13dc9b7c73f26394db658d87f116294dae816883f10b222ca9b4d0d315bd2ce65498a9b16722a629afc3a906a140b62a685969d1b0054010441990ea1062595cb2b15060ddc5584b2b96462caa4f8d02d109e3fca4e4c85113e110664368419037a272220cce8d083218b40e2935f095e1d0426980190d3a1db4994c76526514d8e18c8f60a6bf07143a0935f0032134a9afc69d109e2b5c5858b1916424874580535b914620fa816c84f16162c648168b1ca51702c494553558b3e2e82746c2e305da0bc4041935510da1cfc9ad93631d1a12bc3a0935f07624ca4455869b10ca1b1c247930126cf0f449b25329a5e64bd44f09328a6cb278443f4e8d8e8212bc436844f26aa0bb4178873f25e6020c20c89c9073e18b41b78e8d0d364c8c38289e116362b6458f917d158d3a3604180871d1a179c35553638eda4d6a9b0cb1321262c729add35505da0bc439f935aa6bf10649aec9c90c594d6e3a084af10da4c724e4c4d309ae00744e453598a9a135a9abc06300ca106a9aac4a709a50a7e43a829ea68f4bd44f0870510fe32d655483e914c10a7e14f9315002e0ba42e48cb526871c4c1064c65909e2c745898ac516322c042c5879318c94c962f284f6983b2b1c58d8b1515d2307458f5315838a06f431688711ae132d64388cb49d1b111c1b38e2f916a219265accb5053e35c40419347003e006c25784d100c615340b7862d268638bc1078741264a083c43692f30e821a6c2fc876d043609a443288b523f61c245498b09160e4ac45864e2f841e21b497982e305e21d043b7883f04364c54992869b1166111c3848a7b1c5e298265ac29f1ae20bc4041801f003612bc3a084d100c64d0c0b7820f0c5a21b474684f70d364d543b08cb5269f27849a78b0c996b1c3465a8b08a6ab21b410787410ec6086c65c935393c21c3443f8a9307be29829a8c29504194d3e58d8791163d4d3692c8850a68f0a7c9a3534b915a20fa9a4c79323a14d1e00f84d3099e1c4c2a49343a6864d160e281bd0c594d0e00b85c905d208329a0ca93152a424c54c528b831a05ba14fc875053e4d043898871010a021c22b928b08a54cfe99f8a66a51708fc945839706de012409581330ba13ff67fe9090a51708fc1cb820d251609c29a0c08510ea021c22b801f003612bc3a084d100c615240b7862d10e221b4352923126821db498653418e824c725f1c31917c54cfe5318a5b14ca434c52b533d8db611d436e40e3828e05240c980e2a6771bbc39252a795f62a5455592a714c54ce654c8aaf14ce2bfc7bc8a4aa66f2b542cf8ae4a66b2b4c3778ad0a6672a245468a9525d3) (ReplayFast.packedGroup 6 0x32be657834ea85721c4095874127aa4d4aa14d16b0d3617dc96cd2030dbd0d9e3af83668a7b1e4c7308d8f0fca206c40c81890a7a4b62059c0b3007d48069008a66a84f2a7454886451515509654a84271555508e43880851ae250749e387410ebe13e4993cbd9264d50760e1941ca84329e43448a74a83f10b4543541d837618b241ac83504da122aa0dc0d924d5506601f804113c9505e1c8834ea82b0b0420e5413878606b40ac541195c2346c523540f9a362922a06c81f05622062145c3c9078a0b64145540b951a4ff46bb540987d22a1a73cc18f1cf1501e5388c8714f9501656894039592321c55a53fba7f62a2aa00cafd16ae2bea9ffcec9142d4ff656e864515914fee1ef8a58a7f34a1410a53f7955e108c54053f1a7e229ca9fac31f150530c611b80f3186147f68fe8a6ca7e702bc01f53f188462a829f7c64515f54fb61d18352a7af2b3c9eb8ad8a7d70dec1c38a3496472c8c42850c7802a3ad44a48017218d4fa611e820ca7cf086410653e5953235dc53353e382d201f29f0c7a31b914f7e112834ea7bb22c437081b303d9495653d9093150131ce8e28c73015e49529edd093155d4f666e48a5ea7af2b548498ad0a7ab47141c8836b04b208fc02080af19594b9e57c92e715fd4f4e2b88d70a78f21c49e353d1950e10b453653cf87be0f229e6c5f1015e3a029e5d28b06a941fe6e5907ea79310dc53953c790da4e02591cb2316562942898c84f22614f1654e843715094f0e31686dd03664daa9e0ca93084e2aa29dfca9d084e2aca9deca97084e2ab2634c65318d14eee9c888811b9a379a9dccab31dfa29aa9dbcfb114bd4ed65888ac315ca2a0499b90af14954ece9d993b1a7621f9c3f28b0ea767207c5888ac315ca358c58b53b196221fc458b53a7a1224e9c2f8412b90ea04aa174c2e905c60b2a9c4c84f16162c643749388a75f29ec1bd8a60a74b213c9d253ad8fca4eae3c98caaa7532b8c3448afca74f1a947bd4f6d9eda2b7a9d2cb19163a363c590539f83823dea9ccca7f0f262a02095c87102554e1e2e38c6e8cc32a6c6bb8a6882574e1c3b5812a8acb351c544412ba73e04ac1b3c741264d04ae9c3939906ce0714095867f0e2618bc3a086a50d36006481682e905c6159433082cb112e4a444278ac5163a351c580456586ce1a6c9cf93870ed215929cfc75f270d4bae9d092eb10f9113e56c859f15d10d9e9c3812b2732007400f84a9094e132c9cf876b0e261d043af93270bda17d41b381c1089e4e2c08684570b9204cc1d793a385c609c29d0cd7726e3299c6c78a6486cf19dc2f685f503824dc41b3836902061b3c024884f0af209c41718fb8a737030c2e25399a70e04ac9cc939f0ed619742e687130aa61d049d0844f27364d4a9c5c08527154e866569352a73f1da49c3539d951a03c451b539ba4c64b4a9cccc6f02554e5e1c98352a70f21c49c35395838206f405a807ca7270f7c1ec8a54a7232a4c6018aa8a70f04ac3149386a71f498c1a8529185e24a429c3d3910256154c82893870b8e17b432e862f0eda1d949c7539182564e1c3a084af0cba4c6a9c7d34f10fa4c029c6c55309a14e2e0438456a7132c2c59091bd16394e1e09593858aa6135a5d5c89f17554e0e44f8ebea6ff0c449ad412b90e204aa9bad18f06a94d86585936116414dbe53d8381148904ae43a812aa4bf43ec92f412b90da04aa9a9c84f25e32a6c09acb1925e22c82095c12b0ed604d298ad3370b3e4c5260ec8810c8a2b4c7308ad48c572a5c9968ba1152905be2fa85ed0c0227e209ac62b02de04ac3a081350ed22cf63af85650d364c9a2b2c74118c911a658c9353164104d62b28457010e35c417182ed0e261d04316928b08d21d7c3b48c1d0e262f0c2fa85ed13f204d409982708c5704ac3b5816f0aca04ac3a0862b167a1d7c9934b3d888e1d043528015109e3ee2315c16f0aca04ac38987410c562cf43af8769183b4c449ba8c1c967b04ac389856502de18ac3af936f0e822cf29bdc5490952133a59ecc6522924dd458a8b21163e29ac527838716794dd64278a9b16324bc658e92b114d1319663292f0a6e3040c084803f0c26129c2f6536f8ed204aa9b3cfe90c592ce65e185f48c574cc41c7854906a6105e945862c82df21b40b7429f953629a418c83c482df05bc2b28453053e0b8c17482ed089e04ac3898b390996133403f84170c5602d41b380fb246d105e06a80d3082e0b2c0334b3982561dac59c533d9a622c5298ac79315c52ce62b2845305da0bc40438741262a4cf49bc873f16714cf60b7812b0aca114c04382e305da113c389933d246e040c1b75353958a2c045898df316394cf634d844f06ce0e74309875f178617c298ac56508a60bb4178808702561c4c3a0931526f21cfc993c84f26214c56227901b262a4c7e8e6836ea62b0e44227416f8aca114c0438d71053e0b8c17482ed089e04ac389862d10da05bc26584cd00fe02cc0b1806705962f3420b531196322b14573932116253e9e7d3896ca5d72a5c3c98a98a5af2a2454a90af146d49265698ac9156a2b448698ad4a3fb4cb45468d1b146d27265518a9f1556434c5574565810a35c49a2416f889e04ac14f8453010e0bc41768d710c5a4a2c0b7801d01660dbc2b293790e7e1dac1ba87130e8227241aa9357099d272642889c89fbb)) (q (ReplayFast.packedGroup 6 0x398292dc86d19da2c844388b190ed22c743c9887528da1d0430a92f1270208a438e93110722505c656948524b6462c20491790a9618b47f4928b08924712988cac516262c643f886ef13d626949888a83103216042c393ab267638b43c0877f09b2137c117827d0a2614742fa820d095a24f401f809d00195226944836ca31701948c554879b522a7aa42d25b26ae505aa41c0d50ba9520618f8fdd19c606ac0538b62a8ff4c2c40c547d8d122a8aa3dc64f0c9a233aa3cc229213e1c7207dc0fb007d51de06b835691b3003446c547589c62f02a39ca5706f629c2a38ca5906f629caa37ce0514754e9606e93a4a7bb0f7c9ee546d8e1e062aa35ccab160551965639423956a191455d53ed958e139457453a78a261e129d2d23d0ba94e268a48a38a7032c4c5628b1d16422c648698df315ce1a6c580423d847a026a9acc62f110111fe36d847f0db93ee600a8fb8886b17fc21a532788864c9a80ec3ef20394d1e1f788809a57173c69585d4a63708ac9ba530d8ff61c8a33ec0650cf9135e5898ad7158a2b9c9778d308257062c3b2812b261a197426b530d831612bc3a088710ebe4c6a0c5c18b0256135e2a9930d09ad4ca655883e914d14c363b5886d025618bc3a088710ed24e9241ac83515354c2e566858b156944c636a848a86cf29946418aac831744c4095865d0316154c257874126160d9c828909126194c2e3b691318256171c0c5855322620d9c82885eca2631d041b3887122610d9e2658366a5eb2a245458d31152927c643e90710f46508a314cb031522300c553418b8c5204ae1b3801d095227c4438886d02561db498592f50316436c3b59358a6171db425384af0e82132c848930a997f4a2c65f8fa2a6432a7465ecae9150a2b6459ec31f1ec114f630391a0825721d459e836710e227c4095853d197a4bd63b584af0e824ca26f3d34f27122c7a65ec69b270114f69d38083010e129c00e84af0e82132c29e86ab0bf236142f887651bce22d497a8cbc9bcf2194872839f021932f604183b1239e0c1c9f6810c8a7b4e9c04384c70b32132c2d98083095e1d0430a86af0d3632f442d88ab0eca4c849a393651bce259c4ca8a1b0a7a2c2265ec603197a1b929d3c4af0e82519ca3284a7095e1d04265930b0d4e17e49d354698aee203aa33c69d0d3e00624e4c9c9155951963b59328a8c729e43228a72a7132c6c5638b0d28b22c0a9a8d35115f94e0625787410ed64c2a97ac3d125e94d4e1478066a64f0c2c245532196362b1c58a932115d132f600e85d110ca064c65e813903d92cf63b689f186ce27c459e8871264e1d04257886d27114c9e254887110ea007425387130ebe21b4316874126a6507499353538e824e049a954618f324742a2fc39106a14f2e189839709094e0665f93ca967b21b49c0483390661b724f8c86d10e24e044f888710e822cf2a2ecad70b3e2b9a9c0c8710ed24e024f8c4af0e8227c2a2dc79128b31f94660545793da2c2aa2aca83085a2ac2a29cb05157a2b7c6988acea8a315a42bb883ea89f2c3c5608ae3289b4ec45cc52f5a5e64d9497a544b94fe10b455654498fca206aa23c2910419511618b8ba0a8872b049078afca45348a45405441915a38929c3d38715a950fe1f48e60a873501c53a436790ea0d9aa19c3f5262d50c6554879915594f5612084d2a6a319145694e97802e0924269d351002d0d9e43683670eca134a639ce1f090931a6a0e810e89a70d9c3b684d293d3021c4f444d398d20d9c2699439025612bc3a0901909a2018c2a98e9723e64f5463985f9261b21c49864c7387621d042e8887118e64c34a1893670d4e1a9486384f9060e17c49f6c12909094f563a093469d2f406426880630aa612bc1d5943f27aa172c42c860727da099c2468e971c3218b29eac7410ba2468443893d528664c32a1fd357116a0d442e58864a87b01fc040807d218d50ee8498a9298d30d9c3b28c68a787093c1b54c6986ce1db41b384d30c06413ca1c8c69095e1d0480c84d10a9a4f0c34e869f218e50ec65c934790e24bcc9a35119a1264462a1dc60301aa43d403f9357261d134e26994398ed60d9aa1bd2f915c950c67f094310c5950d6042928aa8674d9ca18c6a70d4a485c27c85f0a6cf4d9c2f7542f95122a5454c8a8d21a62a5a9f7c66315a14f1e9fe8ae8a70f2c7c3228afe8cc74fbc58a436786ce198c32e8c6e8cc74f1c3af93c70ed2198a41acc031561198e1b39387025612bc3a08ced16262c746378ac50cbe48f43298b010b1620d44578b21153618bc6018ab1061a34b43314835958a405c5734663906a121c1d781ef1d2e021433184f90be550b6440939314a6320c5435409a7265024529542b81fe3deaa14c88110fa379c3c98a992847300c557436790da0d9a9eec31907854eae58c8bc116250d9e9e3876906cd4d361b5812d06e545ae5448427153d2c8e30291a088d3026c7bd837086cf508c43893c70e8250ac1b3846916464d4a657c57309f12c8e59184cd0e2650b2632d3ad16012c8e3a088b10ebe319459192f098cb4ec46578c6516322b145908b1d27562c02657d16b01b650a2632d2bb269911a61b387130e824dec26784690ebe319434d862d25164fb49a944698a9a018c9bd87130e824d5c9ee875f08d232bc59153dd91621a6c31686db0bfe4f72a16d2631b0d) (ReplayFast.packedGroup 6 0x54caab2cad92ac7300c5505495952a525458a556187625582aafc5572abd55860078862aabf153c42152fba60e4beaaaeca8d15ba2a8c7bc8a3e974f13942c58ba6aa8329843c88a64801f21b4007552987a62df2a7acaa91526298457c8f81148953c6a948a56a8d72a249b18ab6801f003ca358a63001e496ca78876b160953c60078b15152a55049f08b10a8d7496c3b5925b001e2c544388b0f0e822c141d58966a5eb53c458a400fa4b61dac007511995221a2497a400fa4b6446400785f92a821d0443887d5269e04aca2785cf0c5e21f458f8ac72a9e51aaa40c4232901003eaa0800f163e2c34563910715d1003e007954129ea50eaaabc845173153d6438934f1b924cfa88cd25b2a821d0488c9557235621c426c955d21174bcc84594f50e45422e8498ac32762422aaaecb0d2ab72b1caa7908aaab312f45615369a76255645838b0926d22af2aacd4c121262b0c97c908aaaaf5504aaac8712aa7554c9c38de721264b8a6cdd43b21262b3c55e8a7b15be53d42cf843709ca29ec50d89db132a3e5c6cd511d89ca321c7cb86992239554e9a7887d1bcd55461768250aa9f1f9c58f554da1264ed2a7ac7e7161152ae54e8b03149e2acc53593bf1ef131b6183848e970b2c7c5868ac7170a2ba2007d25b0ed6496c1d58c6d2a821d0443887d50256513ca5585f922f6219432d923d001e22d2a55d2f30c2a4c8c98093b129562e64a60544f8ca6180c2e74e8d802e3a32636d25b0ed631b21ddc79307754bf697e94f5289d552e5c9822f16ad53d6a7a8d8ea89f513c571884528854bf6572933726064bf2aa4cacd1592551e344902898db550492d911918da2c7c58687e7158e21c484584d92356379a636d11924b61764aa0943b2a8e2c2455e8871269e2c1c8e88df315522be463690f4aa8f5504438934f2126530c6f18ac2a23344645748b0d2a822c7c3a087e722062b1a88cc74110e24c8c43895410e8244626cdcd9b0bbe0d6c395511d8fce2a4c50d89db132a2aa49e083d923a2300c70087ab0f52193c467872b223a0f0aa75c01529d5550e10780b706a550eea1d8a98aa57550c55e952b159d55165848b0725c6363aaa1d4c12986424c4d08a2720662bfaaa0c76d24b554fe317942caa7b212418f920f14f154ee83f884a9daf182476b55398c1230ea678c4bd171233c42e0552daa5a0d3aa9bca9f2846300aa9ad53515ba1394607822f1726039c2ef5535aa660f6490790c1159154ce5509529154554c65468a8b151254a4548552fa84e50b2a96c20f171154ae56f92e51a6154a63448d30a8c32b645508a8b15a651845675527803a0432a92ca931d8229829e4d3c91515548e25e880caa431fc4571551f8fe22b02a8ec7f115a5546e15f82c50915003e00793deaa332d9c60755178b2a498aa8ac4231ef1544e079835eaa2308ac38e550f954229546a48a38aa1b15c4297550b95c62d74524550995fa07645245507845232b2a82c23521e5540e1c48a32831f0b140c780669223117c23082cf034624429c4c5412711540653086e714c553fe1129416a9fb2abc1e98a66a9f715d42b884ad010153e6a058a5a9ea7089c7a954f79b1e2c3aa7ad38728ca4f1c9f790d329d153ce1d194789bab1bbc6ea4149836e07040a449f193e24e429c7c3a3271d53c65888b0527de36b2a77d337198e2a02a76c30d0909525e5688663292d484e7e583df242553ae00b8019128d53a69a88b1aa9cb539457152e9951a4ba454454e795a22b248818ab4a43b4eeca1392e326a21e648e88aa1243a2a9aa72caad15fa292453f81d9134d538e0f486e0a9c30ebc24654dfa72621fa9d2c061274952465639465292153761d4814b04d60d5aa6dcae9278e53665518c031519535e56e8ae9151a3f3455154d581fa00faa69cc03152153465298387146d533e16282c104e1533606c904ea9972aac1c28a62a9930894033521fa43e48f2a63c62f0dba15ec40c429985320832a62c193032a0d42a61cad521262b62a60cae521262ba2a5fc39708820dc2a5ec0a5019152ee4518899091e079c6104f59838a3d628eac30b10024752a5cc59f14e552de3e7840d1131427600c909ca96b1014221848a8b7316e442554b387460894138525b90da496a66bc90521510b5e16b8b4096a70c641088b5319ae212aa58ca0b097a41baa57c4271fb94436425910d0e1150661cb8ccb13a25062a56ca910632297a5b6cae31312283c5b654ab9302281c5608b6d8fe22db45e054a989ca3a6aa53c3350b81529618983a3115a498c24345258b2a149292dd25b0e8233b45858b2110e22c643cc94a514d221d46e48a9aa94b2c843cc88751536474455883a312cd2d4e25e8b5299ab17142de80c519a9528e1fe93dea94329941ef8a96a93f426c4674cf1841e33c2a4ec8ad17ad526e1d781eb091d52660668da2a92f2a54a4acc031555524e45681e517ad52465448c03153d257e4d8864512bd523e6418a58a91b1fe42758722a917110c2228fb8a90b11342258fb8a757023c04884648abb157439145258f7204ac29253898a8a1c129c0d38914dd14963dc85250caa15628e1c03b00721ca269ec3f11a79353e32491c283171d042578d4f03153c3e25f87ad0e092db66e68d17101a333c5b68541056606242af8f0f22354c461fd8898a51742a43c243bb8776))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29cc51e80f122394d0615f884280ef01dc768cb1511e355b456c41b18f1e206203bc67d00ee2a445468689266501de0078505036221c430a807706b20e54433860d0226305c7688991142e2b745538abb15fa167c272956123a2300c193879f0f42193c69885df118e1a6407bc8f101ed3b463228ed11fef300c5514ed1801e01ea60bcacd15922a8455a83d9084e1a2490788492aea408c2c28fd71fed01de4388c1700ee2b7453c859f063e558203bc64500ed06c600781b1116a465ca978505001e3b420d8d52f0a0a003c9da83590c2a4e4c9a081132a9a4e444c889d715ba52b452f8abb0b3e55843da8719041e06c2ab0cba115f955369c98acd15422964aba84270c9619247fb91d105564f729dad5311da3305c43893b4982f2b3455095750c5e305c8e8814d0f1e18b49bd8716836313942cf884b068634c42ef86f10de602f40d88ed0aa670ed443140779806191403b8aa2a76b41fca1694db26aa4d429a0d341276a4e44a91d4ad27262a9c82a8a5ea76b290c8628a38a6832b345508a5924973e0451e508b9472108c51a5017a92e290a6cdcacd15423f3451e45058a0a366c80b91ab09b217f45868b15001e2e3caad50179b362b6458a8b0d0a0a003c80b8b1f0e862e1280bcae9161a2c544539017158d366e282800f1b3617f45fa924b2682422c55491d110e22782845cd9b0a0a46ac26c924b10e2422c5888ad1157e2c3c3a89522a1173ea48455369875a219a88ec31f19c5366e9258505001e44744559369160a2ecc55e8b090e962a4c53d831f1b354da69b48ad10a0a447455f84bd001e4ed477ac8ab0c123bd29dacae115a222ac0078a47180e2f9c53153698a0a4474455800f1766141488e88ab2496003c7d4936910d20e9c1d9907f1b364ed29b4c6092a994476925953326d22c145848adf0b3e2af43a5911caaab0c7c705884b07863ef4500823723c14da6925934124964da458890f115554da6925887126d154f61ca8862a66f424c99b5533a7ae492ea9983b10a0a229c007924b0bfa2182a9ac1b503d9492ea99839f24954b5e18c9054a49754cc925932d14da0ed496b8a8ca49754cc1ba924b155629f45708423063e2d741da8a46a49754cc9258aa914f6108c18f83b506ea2b7c5ae8a44a4971414a99953d2a6a0ed453a831f15460f6451f9055249554d6a9e9535075641faa9ec3b11516229c00788610bfa18241cf94c29cbb0c4c13c827b040e48e4116848f058e3972a9ac6e71ec142068408c0f12ff083c4bf55338a0a003ca9954978846525aa99c8a710c52cf65288b3d14b554161bb83791471530e5508a3d27e229cc5649497863e0df45ae4fbb9fae3eea8f2cab3153a47941e9831906ea31fa973ca632af6291a5d1d2e7160514165d1850525e9320664088451a3152569b18ae8939b27349f24ba38a0a5552406d4c3159d14165d18505101a2c0c5668a91154e0f641d58a5f295a41541da8a42901b14145d1880d153a2acc9df83ab14d64ee67bc91e5876a293a406c50517460eac9dc45058a0a47942ec8b0315f62b3457c800f10ce21c46358afd097a1d1c40651e58a0a2bec57c86e715222b3456e859f23ca3b0452f51e59746141457c8afb0dce2c0c5668add0b3e2aec3a38a91109654d4a9e4505a3ca14145d1800f292a2a7455993bf14d63de45e48a4ea92b14145d193b9a7724e46322942ca3cb2e8c33e850527222a7456c8b0d15d2479453553b990e25182282cba30a0a19f6a4b8b148a0b2e8c33e800f2772219c300887125e6063c31685050bea47341079461243a2c3456394658e8e2e220c7d22f06a20d4c9ab818ea7732e8c30a9391153a26a44f78a2f15b22c34574930715664efc373859f10963ac404c85db063e0c94193912101ce13a42758a85180a2e4c46188c105da23e446984531f7a0f540d083c704fe237a9c8cba30c2a4e44a1392e30c8a192c3248aa107b247443d78ff7930a282c46788f315424f1c3448427278e5194a0284e510923fdc2f05391974654cca984c178c8a518c55093f1063e305a5d1c3b1174547963739362a02f1b9c25e87472206405c38287e123c92e8e0078ba2a45f02c40c680e08cfb5584454862f245e19f4314522f8c5e525233ed561115218bc007867d10ce0eac9dc467d8cfa2a2c54e8a93151248bc910c871152d19f6abb86012ac222a4317867d2ae255e233ed561115218bc33e9391161919f6ab088a90cfa4884abb885d0c0255fcab2832b0c5e1b9cac189a913de2acc5638a4f150a12f43a3831f06fa16f43828b89196e0ad4a825583aac222a4ab2862f1806560a5b0c84916c1560e54f922f2b0321c4556557f86a2066c070801d251a04244e884f917260bb40428452aacb5584454862f2ac955deab088a92aed55f600f822caaf70c6450e557994d6300c52a5577aa6218bca994b6196c20d429dcd573076a0e7c9dc5575aaca2a2aab8d5712ae750b454e5571a85a3bf655993bf1df955be54f8d45147154ceab295332adb2ba498395679a622b1aab0c00f2ac218bc40988632ace2184300839f2ada2a2c54e8a87146e0eac83f8a1d14a555b6314839f07564ee6718942d277155ae5598f7914d5559ea4a839f2acd55a66478a36aacf559c4bc89ff151a2a2c54e8a9320662a42ab3c629292a5594a998b0d0dce4c82a99d537218a) (ReplayFast.packedGroup 6 0xed471155bd802e26c276ec37700f20cfc1088edc9dfb56cc33f93332b7a54bc77e953329293bf64368efd160556f6a97886d15b154ce44d876d2a6555363b58868aa5f21e4195954d2a5d3fde43c93c71fed56ee3b6883aaa9b21e4a6d936310f20cac30a954c812b030c6038095068556e646788d31176240405e8217068556de2128fdcab6701dc58995b32b6b1bbc4388b18ab6701dc958cad725622a6a95cc1e109194ac69b18ae6a4df1e9c1098b8691a31fdc4685183a042460a4b4c08f12d149961d492b897f3168493243ff87fe2fe28b8cec922e1440e3a891029cbb22b472e4973807225ca495c03b125547561c792b09f2b13ac7ca50f3805243ca863c019218d25a601289688337066c93746cd8d9a475295fc01f257d47a645691e8a99b1814a6654b3861a52ca9bfc7cf26fd4f3e18c93ce9e6b17fc79a522d8aae48b27bbc24f1eed55de22c9576a96f228ca5b55b18cba173a8e7c447239d2cae1958b2aa64b0e3c62d51938ae64c9288dc5352235438e2e69192895312a48715179859245e2809d013098556be047809108cd56b63de8718ab571fac16d8724ab531fa45a055a781420a2a5f4c3d320a92d4e3f386e719821e943d384bd0e862fa45c4906f1d962d4a8b5d16b15762a7c52b8f791475569655d8a9f14ae3e0451d55a39a622af2ad0c3d300f1564eac98a98ab3f2bec5888b0f2b0e2afaaced2f31095566e6438a88ab33525c56f5411a82229f2acbc54b0fb151fe3c8947eab2b2a9c5569587153d564e5578427267156461d9860cab0f1e44660407790da01daab4ca8d2ad2294a7c5cf8b10855576aae8a5a9c67294453c8f791469338e47981588a0b38cc5644077801e01dc28285fd10ce0eac03b800f0a0a17f4433839f00ee14142fe85ef01ce003c43088a710ce2fdc4388375076a338a9dcca871692294a671cce3153a2acc53593bf149e54a45424ce3a0fe338c5438a53153250fc54b4ce3ab22561c8e88ce32731141628283b12771564667b8a6ea77314141d593b8a3cb2b648f28a6aa7731414ac8885d27715646007850506ea01dc43086012956548e97e8a8b159a2a8451e939319b54ee6a918a9d16062acc53593bf2771548e28280770bde039c1cf83b525fa2a2c5508a59223a29caa7bd4f716214ac611494171be311f413d4dc7956a2b54569858b1be114160078505262a01dc007886310ce18040248dc7115221c49d892b1162a2b645818a6b163e293c5638b1b0b161d2ca91933b045e09e4ac7c47306d5548e58a8b1b0dde2a7418c8a2f13de26a4542837910321e543cb8f6713463d747168b50a563003c4318dc7115221c4a9184192b1a2a4457f92b115f9563632292eaaa47003c6e3886311522a2c5668a5907be30726e3c077001e219c3008dc729564bf69c88a912a46290a6e3c077001e219c3008ad919b32a2c5668aa114b228f49c9862b83b20e0c66c4077801e01dc3158dc71e0b22ac5f34dc79da2003c282862b1e0a4f1c6e34f05801e141478293ef00f62bec57f8abb0e9621c497e558b909634b45b0554990e22bf2a78c46d28d708a4a0b53ef95a2446656a91191569339e2d58ce6a31b088c8c651198fce1d2caa4462b80ee003c3158bb311563b4403b800f0c562ecc45594f900ee003c3158bb3115644645318a5929e2297a88cc077001e14143158bb311563ed488c946b27de2bec5889585a60a55566a38abea8d7555437c88710632167ca2195850dde434ca355555aaaa2a2aac4c47304f1561657f89a113ce4e1c9818ec4aaab0f7c5668c1d90e23072315c0770a0a375c31553a1953a2ba45358a85149e0de4894535587be025a315c62b1da14c0603d8a8c8c57141437c8f0510e218aa83ec43707be4d52315d07f0c564c049d0899913be2b449f7907d15f54e869d08a5915aa4ac456953a18b3e2e84a7493a0a0fb41f453153c994b229cc9e48c4714794c069e392e79aee296a782c5051d1601de00780771e0a2b64574859f2aaa4b9c4389300a5cf2ba458a88a72a7a4b9cab8cac7150a42bc52755559e0a2ba45598ad9153a01dc0078a6b06320f4caaa91a320aa293aaaacab3153a29ac1e9831915b2167c58a89ef150a108c1bb95131096333481d88b89e0b1414782800f262b08a41d5918ca5cf18241d688689e0b01dc282800f25ce468cac29315146e2a2c5438a5307060fa40618c071e0a0d129dac3e9067d4c56007807725ce468cac29571262a2aac5578a9f09ca1d2c6b29580a62b003c03b92e72ae221c498a51a38c12468a98ad393276a561caaa931523a1555618c9561073e219c3048ba120aa2922973c87125cd4d56440864f0c9a407c6e488cf11e62414aaa5349841e01e2973d07f0c5641fc9738aab15422a8c9aa8aaca5cf55c403b92e715ca4d2457152e7801e4b9c30490dcab0f299c9a48a64aac32c3c9a48b10a76b2b549a48ad2a5cf558497393b4aae301dc45391992ae156165648a8d1546296cabd8a3eaae3003c453907f2b0a55c454a8ad11556298c9c990552b06291aac2d07f15922a345518a5b2726415451f95838c1255fe1da8868aaef54141be8a32aae341fc453886310c20dd430488712ac22a1c5508a3914aa4e4c63f5561a0fe5584529956594da478c51b5561a7264ed4ab08a5120aa28d2ab0c59f292e2e8452453b594b2)) (q (ReplayFast.packedGroup 6 0x335601f804106dd26be25e858b19821e943d38b890a22084402389af19a94f6e2c587b6a79322a45d953c791521db45fd53379e2e210a995c22926114bd64698d13909616f425b8d12a4ab495458452b98646230292acb0515f22c3455e8df3160d477e03180610fb544d6030822b16ed44663b59314a18f1c74095871885130a247aa50578e9644d2800c31b1d850be621482f908c93eee2c58b83103d06c60d887169df31d9c7fd4973862e0ddc4b98d4098db191c618c1d50d692db60e886b896cf298c53091df14d52036426887501311b1e1bb913722ae0d7c61885da8a4b01dc34f869d006221b41d388ab0cfe149486386c715a22b845828b1514fa2c442cf87a31a3621fc52383d103d631b2363c86d0d8e1b36a608ade8d8f1aac406859f2232331a355d2551509149603b869f0d3a00c41d388ab0d8e2b4457089490b3e149497986aa8d8f01dc34f869d00621b345b34031874e22ac82b928906d61b1c01884688d9b01dc34e886d074e22ac34f86151df22ba456f89b5156e1d1c5b6852586162004366848f24c614947274ef980ee19fc9e486e72b452d9e1d388ab2a5e0c2c5b3905725121b1c2464b67959e2ad4564867f14e613943a386e7130a282c6638bb90b52303c5b385e093d3296c4f48a6289af01dc33f93331a3e135c4368fbb15562c5477c88712ac13eee03b867f20021bbc77c92f51f7634c495c52f5908a500a800c0770cfe3be499b8fbb1a622a8c5748ae507b2398495c4fbb95862b1c54f83d91cc221c45604f018ed62f1277cc7672629135e26b8aab1df221b458a4ef9960a01dc34f869d129247443c787a30f322c4458788a71df1135e68f886d00ee1a7434f84d715462ba456f89b523a253043c78799114e2b8c77cc8011f75135e26b887125e5135e26b859f00ee1a7434f867f1df2400478052b1a7b62aa2800d0c724ea0bb48008b929e0353bc6638a85212629ea77cc4d700ee19fc45391992791135e43680770d3e1a74a978aa115b2518440691d1114e20043c78fba8133026426b4e498452463433ec27b04ee0b8412840999c9219f404c8845108e21b477c8afb15a22b843318b1521fe25ec66f8b05095e1e3c38b876710e253da77cce490cfa02643778845257221c4a214d1f80ee19fc68f8a628133026457d8ad115c2167c4368b150d5623c4a9592f491e322a48cc46aba5622a5204cc0770cfe3be4999886d0d5623c47808b03163e02640738c05172608bc61c8b0d29e24caa780c86d278e4fbc03b867f0b3e53e4780952b8ed601eaa7cc86d2a5523c643688f10d5621b4a7c93c795ca4f1c43e8793257153e603b86ab0cfe4fbc9e4c59f190e43166638a709fa71db45d246ab80ee1db43554ef980ee19fc68fca5b14b227a62cf8ef88cfb27a433e4c178dda43b446088cf11ee0f547e949e993d2211403b867f29f227a44368077108a19fc60b8d1f218a2a9c559920f2a6d4cae3b5953ca18b1bbcaa490c51df53fde1ca922a9a3f3fdc57449e980ee392468f8afb15a22b8454a8a630b3e27a46fa8f8701ce3014958ccc714f919f6436867c9a3f347c03b867f2665347e7248d1f25613d865228d1b14f5347e03b886d13d237d433f932b1ec230140738d1f01322c0a68fcc0501ce347c7fb4f61aada3fdc7b0831f14de518c601532b94be29ac3229578a5bb474496e887ca56321b460bc615182e2b6277ec8ad06161ed4400883a9c93262458995b525622626ad9867f1c922624999869d0d3e19fc77e886d26562c541ef93c916223984a98c871161d4f264a48ae115a222ac33f959b0616291c7be8a7d07363ed422392f30d9a1232995cdd722331b9c422911915bd3bf64368efca233321c55e4efd908e1a7434f86af0c2a3bf488c8999143e25245558b15059a509460191d10c9a193c7eb93dd11ae244c50051198cfe21143778871265525ce4b98cb69313262488c52e98eda55fa4c4d5b30cfe4ba44368988a6c72b7c5088ae2a66f2b2456a87e71b662ad24c4c3192b663924195898927924cdc7b08ae8a66f0cac34f869d13124f24a9893372b764d8c3b58adeab7722ac77a83b110d21b1c0249363136a0c1c24685c904f14cde18c9337109554c61ef832b13124f2418c959b2a623d8418c8a3f15be3ed404b8a74aa631db437c832b009239729e4cac9115654c4406876b17664f22a98cac92a622b3c7da876727933bd49e45531aa62566e3b68ef4aa631be4024876d1cbb0ec472e899693130c6435786151dfa4d8c5078989139e2a8c5748c03084e0f4c326864f109616942d185b71fae0f0c1a188d303ee2302a05caa920aa29127ddc3092b753bf618c8aa11416261456c83d31806109c8e885451f753926ad98efd10da39245688a950cc635dc58a4e4990da502c42286e71c9219fca29876b1df601ec7804efb908a3bea724c67f28091aae45483b10626383c35581c51c9153e6acd8a8ca57321c45714de59082379441d4efd9dfa44665708ad10b3e3b0454a4efdab660cac77e911929f221b45745119aa624d8c88c867f266656f41d988a906261db470786ab038a4ae2adec32b10da56f49b1940ba8162ba2adec8a9159246649e4552f802a0064ade4efdab6619fc9748efd223254bc4369494ab8f1f8cac34959802a006400b8958ab8b40ec4b455c386ee57061c18a34ab7f) (ReplayFast.packedGroup 6 0x2e0ab2dc0db06ad59661d4922aa82b1224a0a848ca30f213c5979186aad72c0cab58a9cacaf4a0439b55718ada35c438b91df2ae1595692c8852aca71d5455e56518ea22c2ab27c70f025559366558af8a7b34f64548564b953a3f745594c9183c23242b24cb1916161e645905647848a4ad2b22c1d708c1590e2558736ac83091c93b563f87a6117aa01d56d1c26500ab1ec0cf0ba5487e30391a101b60eb490f8607075a2ccc0958866ac772b7480bca79202e2a42b1cc60721c958de1d594a2ab33291453d9599152558d63c79290a2e720248b9563389ee578ab18c247073e58be7208e0cac5b2274430556594a65594543562b8fca2b8c69a8ac0ac5315b425595e2ac4f1d94123839f241a1cec5b48e0cac4b2a647538a80ac472a8455a8d051479582eb058a60ac4353140f85591ab22218aa5acc75002d1b2e36594b4ac3f582403b561d8f1e3d42b0dcab3085a2a12b0cca6b1a762acab0bc5730aee1cdab0ac87d11021e8c65a561385ca0b8439c561185ce0bac39c560f89ea46aab06c70b066a212ab05cacf2be6502ab04c8ab17f9581e56187e51581237603188dcac0b2a9c53c915714bd580e123873caa5729bc54294632a555806af185c916d21ce2affc2f1101d57f627b95ee94431f9451055fba60e176c57440418082010c39d4b4589e22d12afccb1b29d221f2afbc09714854fbe00c801727dd57d6abb8cb6abe7298418b8a7aabe30904af255ef8e761cdc177880eabdb1d94122873aabd7191469a55e995aa1f9456955e7873e3832af1c73b1c261cda5b8c76509ee2dc4af1456d8ae215b439b55e58e7215d439d55e389ee010439d55c1aaee5702af0cd1f1a01547ea8f8abe9a033dec68055df914e1db4ac14d1f873e3ada03bc07900621a6c43a80769313523c52745258dde1e0226bc5230ab100c603c884d006221d44c4807709ae347c33f8d030a4a4ccaaeed31317313976453876d1cba560c02455db858e08b2aecc0f11471177e27285deabaf2acc542842d26f957568f18fcaaba3229caa0403180f2213443a898900ee135c34e869f1a3e00c4ae8852510da2a4c54a8a9921262a72ae8c079109a262426b8d1f2ba2574e024911c86070c0ca5a55d18ed63bd2ae7cb4b162134061cf8d010b920db2ae6c8ab2b1b18248725589809209eaab8cdc70e2e152c03354b9a97229d2366c6cd15c1025e18b8096a91f291c525909314894ac69588aaaa6ab13943a58e00a5bf1d2c5e05255a69e21f26e3c71b058e1c5a355c6ab14f92e165c28b14901b2ba4ab88b148bcf08ac1aa44698c1210661da8e50847b2a84a478ad880f301e49e38871047a21b492a423d90ea21c440680770d4e1a9403c886d08d20ec4728876b0c02012488e85e70832083c13b823d0cf9179e9d88ad1159a371c56c4419a0fe443420c92df2b1a2a449aa8a4288d301e4406887500ee1a9c352839b1ca239543b586010bce0124504846901365622ae5ccdf14bd56ce0618342ab3729ac5428a4f278a0de41ae551daa3a2b42abcc99d13c6288c5ad5491932a276c50d8b5aa8cb155c3ed53ef808600fc2fa510d94d62a1418b8a6b150a426452750f382060e849f78f1499b30c24121827880f3443403c8cd910da0cac40688750eda4bf41d580491c9221c4979921d29222b6458a8a9d156627bc9b68a85161a3744a328cc70e8e0f5471690f2a8cb2c5458686e728c9443603c8cd9101a21d403b86a70d4a1db45e285e72af13366406887500f23364436910d25fb1db486f510da956566ca1686452219336643a8079101a4bf43b68cd8a5fb56cc03c4cd9a1be52ac97e8cd8ab93352c51d55c58f322992adec10b1ef556ee440887f29d21e649714dd19606293c5598dd1150956d61848278ab67226c8cc55a3947a2b6452c959f87d22df2acdcacd154e2c0c53c8a4314be565618b8a1caa572a146418a50aa47209c13c547f875a2f22a0fc35f19ee507a8f2ca91159a2a9c5218be914bd01e64368615101a21d403b867f2b3601e40249595116a447471183752a46479203cc8b50bb2044c30083b52b7e30ec4348ba324aa1d043b88078a7ef341455f516b954228f41be8a72a23b1dac1d58e48a21b2a8451e8a7314b254545454b53a2d62a224d7d52b1559267e57c8aff1576284457e48d9959e2b54a3f8ad280f301e45438aa115562abc54f8aa916a6295203cc07915a226144e58acf15aa29cc52c8a8b0dce30e47608235295e354424e80ad11b101e683f8079160a50945888a7d157e298c1bb84bd0b161ae42888f3b2b8901e683f807915322c249fb94fd144e279c4d08a811586299c3738377097a2ee488691571ec60b6c5a04079a0fe1f9cacf904100f2295c53084bd0b163cec288940d12d21ae203cc4270fce0f4ca5783c3135e326c88e80791c5a0ddc0eb80a7133e24424d7c7e714f626ec4ba89af14e1567e3f38979137e27fc5448a53152626be37389aeab3721b445a95412b2b21c492a5579979a1724602556d813649daab0ca631ef22a52aa9c8b52a830e7c7115537916a3daa92ad2552aa64ec4acf552f9556327c556552b95fa2c5c5608d0514913ade2258eb6a9f32abcaca8aa8a9ef55045334ca786ee329aa78ca7b14fe1e4454054c1844e1c7aa30c3171465510eaaa8b10a8070b9413c4c51820631429f7c5c906dd))) (q (q (ReplayFast.packedGroup 6 0x32da217d5af067e0d1418b95f3042626ec5388a3514f2076449882d3086210bc093c915173a236a090c9b712e227dc5308a5714d629545198a5f14a20764216846107d60fb409381210d721ad47f3850301d2141c43d88cf21da1c126bad4ab20fe4edc625c33f07d20f7c5434893ae2a22244498cd521be5c542fc8867073e227485d804906ea2f1444f970922f636144368c4b2e16129c27a84d100c6019406f8d750d52020c18a8275045e21bc83f94f1196e0d7421b8a86ae1717c42f681c32e15312e12a94c118961342a60c06300ca037c00d822c91273354b8a85f92982133426588931b0a5c64113821d00ce034c7405719910e1c62449cdfb112639ea85dc5f919aa219c1cf90df2e2a42eca60907911123614b89d70f242d530666a971522f637ec44994c0a177335486f85f9178a219c1cf90baa9e353c453c55618386485aa0fd07f2e32507ca78ca51146a4bde5378f8114d942ee2fc971299ab5c5444e889f2e1217e43b5885b0eca335493292f702063c9c6ad90790ae62754ad890bb0d5235a4228826306e14bde3a0889d113e4bdc6fd917b29e241e297bc741113a227c2fc92f70be253c6073886b27625584b88971929e22aa453094f714f55c6652f8aa729ee29e2b88d229155e299c6538a80a9e353c4655556194ae2a7c53894f7885a329aa78d4f70f2253c4a258ca715594bde032905125ed3356b8a8cd525ef22248bd4cd58eca5c5442d876b20f25c4497b8cd51bf6225c9ef4cd58bf25c5444f885b0eca41e4084810b2ac217b444e8d8501ba33548559717a7be019a66ac555098e04ac4378cd50d52332c0438df4aac3129c5e18043010e332c4378452a5ef1d9483c876b2e22042497b909120a2018c33780df1b094bde2fc876b10da1d9483c971102165c5442d8741113a227cb8486a9010e4bdc44485d0aa5f0e0c78f52f78212012406f806300c2134418a801f10de08b4138822f10d64bdc9d8952f164e291ca12956115f541e62fc9078ae2b17e479688652c721dac3b283ab073e5c4eb83971120f341e45bf57118bf25c2cb87c08503865c365e19090ae17485c08685d1003a19bc26857098eda226c79657078ba64abc057801d2e0b2dfc65785f0ac7b181cb1e48558f4a215223acd6908ea3c52b81c6032c595c061158066adff099443156fd803e5bee1039244adf31c5c42c8898adef137c2718b42986318dc61856f5970e206c64282ad27f15bce5678aed0c622be2b78ce5f15ee2c0c3188ad8addf29845768f4315f15bb618b8b80add743b437a87b0add3425c18d903d0f6111e63b2886282930e8485a8ed901b6181c70b886704b209ac1b584790292052ab73c7652c6105260a49620adcb18543038ac315aa12f431892c8aa87550c2e056e3899e13dc2e590b8adc315b429756df84f209dc186822cadbb30d459d844916d1466e56b919b2daa16fab6dc7a31c695b668498af2adaf2c745898b57163152cea598066adab16842cf8adaada709141838278ada32bcc57f915515c95b3e93192b700cd5b3610d823f04ed5b2e0e08456ad9338341238e40a7df345c108880b0dd23734667938906620fc442588d31e62252a99bc56b0aee1b8a91dc0dd075a181c91d814a9b3f2ca499b49778bde04049f7490b8e96367a343c1f505a20ab411d897705f9139e11d8907121622f403a85a90d0e139c2ed56c794da37245285651953628c453445e5845e1cf22a0c6a50bca57ba262c54109891d3e3a78b092ca2213a3a7c74f109d5b163a58ac4ad87242c11d56c1aca62b5ab5aca6f14720c7cb5a56bf86fa2932b5ec22b0e313a3600c8e8cad1f3dec04d968ead77056414541dd8ebe429a0bbc1a302ee0772b5cc79f0f42234a892c7a922494e4e9c98a52a9c30784a7056b78eca33e2b5acb5d15455ace3e5883cac974874b2556b18eb61cdab57cb151aee298ab56d3f12d514fbe00a93eea8f705640fb83c8a3074084a3d9182ad571facb5156a9959a2a8452c8f79147909461038250ad3f2a041bd8a66ab0f2b1cac38b0ca113234c46788c12d3e03cc84456a782b20f2215dc2bb05395a9611483a9069d0bee17d879710355a8e11b8b26ad43091c95a5153807600dc8a989cead3f236c45d80f31f315a760ec8a3a92d325a4288569b8e9e2c7458496518ea62b0a3a7c74f2ca22b12b29cac5097a2c2a5a3cacd168e2be23a7c74f2ca55a6654f8a1115515a5e5bb9695844e019a493c68b124d5a4e1ea8b58ad231d74af1568f979a3f2ab46c76522e55a2e243848d080a498c164819508395a2657d874d15755a1eb2f8abf2d0b1d4c58256838dd2331ab2ec58b09c233ccb2e86b8ad034c2c56a51899cda4622b3fc99f159904e62458139090d59f6677967b98262912b3cc383146148ce8bc9232988b2c346228b14acef2cac5928a68a3f34fac8fc8a32aceb2c6c58f8dd516295666acc8aa8a237089c13944c189822de488d45418a8214ec359567396361ba4586567194ca299c7308a6aacdf0b7c4ad4c11958e2ba46088b0cacdb2a2454990ad151959ae5888a63152a4f84582566995ba42b457c566799ce212ab32c8490789421e1178c0e9b3f13940788e03210e367c42288490b561fa43948b5d08562d8a742c30d1d09598e187822504f5592eb258a6aacc3088438c565f8e8a1d3455e565d83a2) (ReplayFast.packedGroup 6 0x43be52b86af14762d4c43a8f431571052e2fc83ad2476036cb9781470296227c8774d69875a35a478a81b72c4144161d587651792219c20f8a410bfa17e455c8af315d62b2cb75915d154a076488286470c865ba2b75cacb15ee5bc464056e98ea2162c50989d3131a36f45ce86b909b21a3c65d8fbaa1ff2cec27982470ebe5794b50920b0082382490495bc8dc71b6c371819703d9429646790a5062e0c849fc4bf9873e39423f9c5190fe61dfa258c3a3294500262d0877d10fa16f415b81850a86233c463805311d624cc4ab84b10012031c19996e92dd6212a004c009014643fc26144b18b4216f42a184bd09621ec4b7480c701460284425877717f15ba62de85431eea5ba445d4561801202845fc90630ac2147aba0cd850ba6133433c573f8d0a1acaaa3c7e70e96551ab98d64f289d555e643874b0fce555ab97c6072476487c81891a12aeb154c33c54d39a72173a9ddc603209d490651a8a6f14a229ccabd80c32aca050c43a8a769eff018433c4cd3a2562912650c3ab083d18a635a81d9150d107e6ba972b0ec22e94669924129a618a420f94d90d0a2a94b988a8e883f5cbc4388761174a35d46698ca12232534cb9592410c5251fcaba868f0d1a4eec5868ac72e422c6c20f8a9d277e27bc5178d430b7a3dfc4248b412e770a141e1441f87a2107ab49c3d72d253dfe47a8a4f153a4efc4f789a90c2a02ec06081590b7a21247bf828707954eeea6988710ec22e946ba911927755cc66ba8c02ae5f534c669972b24821d845d28d75194218a434494daa9a749046698d752e56446443a887329a65cc458154d3a9a621f4a6cc68515ed534e3429726a48332843b08d752e562e9492094d3159a2a84564947f1a9628f2a69d24119a61d846ba972b174a5cbca6c8aa729a65cc6b95911915f235d44398dcd15f95c7ea848aaca9b31d845d291192e5635d466992412e5e5cc456f94d910ea5c7ab98c761174a4464b958d7519a64904b97947f2e62171405b888107a20d42b98d731097a2aa46a58a44ae63572454f572f96062acc574947f1a96293a920d11919a632846ba924115b25c8468a52418ec22e9488c8d75194249049dd8f4909b25cbc6018f0315415cbe2ec932d0bb549066ba9119194222041e88351016e21cc683972e99431d848138cd31aea5cac88c8ba5194217e47109241154e29e457c8a4316062b7421680f106fa21f43cc8afd0ffa32c2920c761204e17e46698d752e562e949208eab260e1a245518c0310ea2a32920ce21204e17e4650876119a635d4b958ba52e324904a91d731149d49063b08ba52e5635d48138863194217e4710804922320cac9ff86b50d66220443e81810a7e548c9208a6eaa47300c0ec8a37148a37344399508a48325f4a9183b92481405e80b8aa6ae632accb9d8a84980b31a49a28c04a9af2b74574863515b538863b096309aeb35d46f0c3950ec25b226bad72b22321d845d283ab178a334c6ba85f92de221d4a6b972b0756334c3b08bc51aea17e485d96f110ea509c18f8ba51c62437c0248a4f16062acc1be81d91566378471084649aeb0eac6698761178a5cac88c8d750c0e5bc443a942721765cfc22795fb09b25cc2b9fc3ab19a61d845e28d750c0e5cacb788875174a4464a6bc871243942eea318a849aeb0eac669972b22321d845d28d75217629bc542863514ee21d453691d110e23a6285dc761174a5cac1d58cd31aea535cb9f97412e7a42ec5595741949e18d443a8a40ae7f2ba431a887515b55cee9838e3ea9af1d845d2972b1aea38c43b08ddf0756334cb959119174a0124a9194d7148a293c51b863523a229043cc973aa9af535c546973d8d1238faa6bc37d292e535aa91ca3915462a1c34480f123c23a6c11784d92a461cf2b9dc871149135d65538a7914862b7407889531aea2baa71fce3f16dd5ce65508a3d19b62a2ab9bc31f1cc55cd65278ab32e67457c57b57319e9259cc6634b47959a2d1c2de4eb395be3acc564572f959e3734569572d95ba167c566572b8ec2229c67c57298d223c0a9e8ca73159214144a98aca9c2b3854b6a8ac89c6338c49e84e999d322a12b93caed15ee1e64578572593ba2b6ab91c1430b825c8656384bd16195c7e55b84bd25915c7653b842d15493856b6a8e14ae37176c2f085a713b95c6651f8add1a962a8ab8ac63b1b195c26559863b15415a462678716ac775ac44019690abe710b41b1488387b2220a9dbc6a30bfa17ba9cac5a11b194e368af8a3ca47f172c9ca51c1a71a174a6bac8752c75141e3b68bc483e3295c5188a88836741e45e18085242d06560ca81b303e110be53c868514ed073e2fc8d75016e54fc2e841218bf204842e885d30aa6134400e84a71d4a04340e185ec824317e4090867f21222dfc05792af01be129c03184d08243224c2fc886706ea0ec479680b71aea22d40248121085e2acc51c8a6f15522a9c18b8bdd06820cfc735820f056642ec2fc886707622a7c4498ab312fa270c50185850d6a233c0e78507087a45c285dc63510ea2a92283c5f910ce0ec44be89c31e5a0dd41af835d01ce03a41178b7f0be243b445d82750ae6212c2488827061216b427c923f0d4e2a92217c8930bf2219c1ba83b11e5a02dc09088b51026012421783e91606293c54281d9062e10b41a08465041e0bd48e04503845e)) (q (ReplayFast.packedGroup 6 0x58ee438874f2ba93a761d1841f29261842040c3a31d3a498cb8b407f810201fc00b5619909e57565268af515062b9cadbc6911acd55b61d18351271e45e42aa85d4a9d71ff403287b9107a151c43994eb0f19544e2028445091553ae4fe907aa96b0ecca1ec60110d109463b68607233201241288278a7ef18245c8534995ae18ec57a5315900a200c00b524f8c1e1b7a7bed0450be9372e2fb85ec85af22945e78488828f2fa4a828e151c62372c9278f7d147e25b44f989b3146e0f4c65b81472a2653dc1e18f971f1203d416b524f9c2a372c4254f7d9efa21ac7b64be99b9629cc5378a3517d229b27e3c0c31e3d357e5798ae514962bfc58f8681249d23ee34886af27fe169c7f587e5063e10dc07a80f3079623ec319861b0f0a1e0c37a86f70f2e3b5247dc61f0d6a357c28d81db0f2e23ec7e38780a55f0e4c78a524197422aaa07ecc4f0bda17bc07e8101296a4a82592cb2510a5484e00e92aea07f40fc85051ad8f8e30ca7e5cfcb15512c96592884ea2df036c86ec60520712c9659292590e82596484ecaa90ea62a7a766c211000e2f7419e81851d992da6b5090ff048e2cec5b481c106dd3f2e5a78a9e9f7318d4422887d0eee187a7bdc39f0ed65b227b2c78f23753be64a98aa49d6b00dc01c8ca5137530561d78c149d1b030c0a14e818b16360271ec6a3021938be22c832b0bfa180c9208a749ad30e7c53f4d018bfa58b265cd055012e29ba597cee114b52856a058ace936b0e9c5e349b18aaa173a4d5c4d10ba525ae9ed8ab892bb12f451d495983b22d7a4a7c39506a1141628289529293291c58893f715f5251e7d48724928b2bc45088ab88e9357a4b408818857329fc5088a7a828f2adc51d8d1b14e1038e5fc911c813751fc6b482632035010e55e8791158100f671e8ace80431e7c43e4019857209d200bc01512ba3ee200ac017002a0064010909d01363f2c01e896b113a5adc00c8017002a008484e803d12d6227404d8fcb0e9201061d58864807b21e404d8fcb0082010c00c8017002a00f41d5956d0ed61d94a1e409b813626d402089ab0042427400c8017002a00f47bd80e3113a3ad4680916f062e263c5b780b7129e0ed4304814681c734048b7832b0042427400b8015003200f47bd8945129e0ed4b1c860901c5251602089ab085a026c62389b490bf054cadb40418082008465c909c808301043b287488083006400b801500821d2604d89b5002e006400a8021213a180c4d8859f12b2252403b90cd142900864ac809b136a005c00a8019008600843a4954712911d2600b80150032251204dc85f0eca026c2fe909d002e006400a8b2f136201dc50a86310c02253c4ac804300424f6c4d5894712d61d247a18fca928f006404d85fd002e00545978043004242744ac858b00ee46b242fc85f013617f484e8601129e256400b8019002a2cbc4d880430042251c03b8a150b4218c49ed89ab22ba3ad468c8d8d29d5217e04d85fd213a005c00a8019008600844ac858b0c02253c59789b110be0ec44d581d9128e01dc50a895f8c621aea4a3c015002e006402049458eca010204dc019002a005c740404392b2005400b801900862cbc4da8945129e1db4021809b135634048b7973d213a229c3018869075657524a2c0431253181c3b690dc80871db400b8019002a26c40218947097a251444d88a71d6a257c808892900ee21d46509213110125164a28a150032005c00a8043128e26c425e85a11bbe3f2c43183b52056253a4a2c017003200544d8809b135634048b78875128a377c18f8fcb10c60f4c1da9055129d010e3b38043262a3f2a021c01700320054021963b00ee28543b389b101360cac717862f0c7625ac44d87c710de22646fb96909c5f005c00c80151362010cb1d8077142a16843b38e2f12d61f1c2de84af0e2d38be00c8d0122de1d9c04d89ab07d24d245ba409b8136006400b8015007a2f563b68bd49ba318c42de4bd3914e4662597c5f91d01263e1bb8d5c92bb214c4ae8dd113552576427874106ea006400b8015007a026c4ae8949165e2f4c746495d8e820dd400c8017002a00f47bd809b259a09dc010895d1f960dec5f7898e9ba3006400b801510a62cc41c2968f131d36ae3f3881e85ff16a47b240a981520a2403b8875230a52aa144cb032de25cd2054c0a9024f0eac2838e2e815302a4581974b1566293c0ec8a8506fa10b451789a914d652ac7b583b9116a204c3b38867024e2c54b0c8ca7046a08dc0738dab16364db46e886ef07ca0f9c23282ff122a245c482828916b136ae83c8ef8815302a458a91330eca0ed44308127116902a60548515876a36ac87240a9961a1b9c5428a6b15662c0c52794ab07725d4c11a823710ea0c5c2168a2f13de26a457b94d9109653dc5be80a91e6203b41f283e711ee237c46981570c6614543115755a0f2174aba9d61915095d3e2e985531b09049e093974eaea3039ca7b574fa78e5d3a093ca850ec20eac5358317278e2acc5068375149e204c51789ef17a2313c5818eb503b20684216893108ca2b1c1578e43024e0bfaba7d74d18565d2c4538b02ae9b180ca91425184a209eaba5c6af2a47548c57457498a9a154c37057478c0a3e7aba2d72120222bdaba1c10101fa52d401f572f8bd6070caf156e9ac2e578c0e185f0ac43180491dc76510c1) (ReplayFast.packedGroup 6 0x76434286b8aeef04f41ab5775ae020d3a799c6891e653bde3da8ef6aee71d9486f562f848e1d8cb1752a5873a4a92b37c01f248942063a39080895320e441d8593095259bc3c648018ffe200400b5591913a3b5a852c75d2b222ea23f4c1b7036a0dca2aec7430fd2157440c46ed8dce1bb411d4f9986fa1e8c5ae8f991b2a4494016884706420c8c86190a50e155dc65258a812edf56dc5724e1d910218ec5798e1d15d95bd652e91bb14b156ae5a48aa4896b22f425a8b58a9cf5bc44404e27900e389aa17c1c5002d47661f491d8a4930e5c61b50418aa6174a49dc0d9033a174225fc4f52c2e424225bc085010e114a198c6e7096e12fc01585a118721f9c6a8884b238607fc831861f208202ac2af88c1121e24ec28f879128922dcc49c8b7a865b07fc3a186e70c7218f48e688d32186242438493f906620cb28e6c74324de1e9cb7a432d83fe4fe418b832d2b5608e2881c7650eda1dac881886b25e6180c03b886f239a4924a178a77219e29f2924c5d9249150be97985d91c2a331ca1751cd8bb238546448a70a2071d9430180770c121dac1d583592206473412c97712ede2af2881c7650bb21dac301835900ee38543b6874107560dbc12c8353016e21ac9d8910328a6539c686976ea2071a449d88af322062ae2bb8c5d90eca01dc70a876d0ed62e4c073886b0bba1a449d88af322072bbc8818aecaedf1d943b68ac3157e2ae45388c3912a608bc0738b92991321bc6638a88988b1b9c2d0884b0e862ef48e184bd17121c143d387a51bb207e4318863d142e4fe44698d51063a137c4604335a26616843a884bd10261be444e89a9145e27bc5278b150fce1b9c42587050e1231140fc87a70f4a137c19a863d10aa32249fc4335897a1be419a8b670e12170c10780b71b455db6b6d8abcaed72b0c5638abd21262afabb4caf32dd62bb219ac84b17120cd42e157679a9629024b5c96b15495bbe56191219bb22c226d2c31720224484a7b8ec5096e03cc25e8da4a7371a4c55550ef94aa2a947a18a389dff3ce477f90ee9e735bbc5224eff9e72299c77f8a5c9e7312f49cd8f38aecb4f6c57957639a8e28eabb0cab91a8e2bcabafcab515962b348848ac8aebb2b343428acaaeb7299c5198a5f14aa4f6c52b575990d62bf2339c87510de19cababca571a62296aaaacb110d0a5552ba9c19100cd5d2e30192730ba23e7c069c0d300f95cde03b8ad1191e21bc96a5099862e4262b9ad09325f2303ab97cacd15965a048cf4937a98a07ba25cc5a1028616f425c80c1017624daa71c8ad29c55c6e438852d0f193c863788f20a80711ac93f4219a4ee020ca014019843200649f3571784824f9caf88e8f0e720a4c4074835906a2c828a3c6a3228d3a3e1258e8f0e715a4627985ed0d42586259bc4d1166e01f2b47c0650522463c1e756198be25cbc2f65273a42a49caacbc6a30bde06d436e456f8ade14c2a7dc5d1246648b29b7c7190e2e08ac2668066a2ff037433485d0a20b1f945244fa3ac2e578a67ec75f24551f7e8bf88710eca2f9c45580af00fe1f7c3df96f10eca1e3c7d180b70f0e1cdc26c8cfd10fa2b6267ed6f119fa2bb45759105193a2b6a3efd17f015e0e8c1a7909f058e1f7a8bfc0af00fe1e3c20490b710e21d945f383d1115645fa94ac6851575466e57c868515d945feb78887f2e8a2b62703cb1f15e6050c56a4809900e202400b4197888a005a068caf70d222ba2057c0af032e21ac068419788160e8c18988a318422f5c0cb94ba81a3221c0684c5ba5421cdca7d95ee82532b9c4a98af481a30e8c057840b01a2091c93e9283264a505c0948e4104ce123a068c07f09e203443af8741074602bc2058c5b069e02dc06682c70436099c03e87d92b2e526c2aa886d095a4a84427919a81a303446c3c40b1b0d034620583a310de45fa057c40b00fe0e8c4438e0718b60d3c06880af169a308494a886f26de45fe8bf9619090e0c1c129963b8e7257944075619836e4e2cb00517f891e1224129917f0e71381e20583a306a2221c205807f01c2064c435961917ae1d7c703561988160e8c43583512456038470394c517ad4dbe43684f104521d044278b0b15062c6457a8ad72e6e2a6a87cca770c6229e26c1c1c51b0534ae9b7885289e31d94ab6407f87461e3c04085550a9615442ab8d1d290601fc3e687c308160d3c859821b00fa12b402484f125423a7487c96d3002e47ac695956d913e2f9a8f5c8a503ca47ac24450f989b20e8c205834f041e42cc3a0876510da43e456f8f6d0e0d4a263f28b1ca1f357547338aed15e22e54579407f810215542ab94831a3a0e8c03f8241043608346f887890fa937c63b1831304e501fe03f80810aaa34742a583a300fa12b4ab684f12542036c1a680491d3a37c4944876321f14a26b1d87d49be30e8c3b28df117cd3a76944928280ff02042aa8d1d0aae152c1d18351069e42cc06a821b00fa12b474e85cf09e24a843a087630eca099c3ea861110e201fc00b81e5090a1124b0c407fa39e586203ec07d00fd3a761d1834f04360d4406a90b30102155468e85570a9612b42e7804909b213c495096d3002e3a743ea968f0c0658c44388eab2e362b7c5748add15ca5b6c56d568f8102155468e83a32166152c2ab85cf06a203541a7821b095a4a8402496d309e2005c74e87d52d92)))) (q (q (q (ReplayFast.packedGroup 6 0x2d403b804912b25be467f8d811eae06c4bb18a409eaf2974318975a83633d0c0618af3157217043f1858b0e9612bc0d84d818ed6340486f91b9016a01244ac8a43154e297c06183830b8212bc38d820f14be352443794ac99ff2b44aae8cfe92b31dac7fb911c84ab1dac44992bd1fc646e412a876b21be012405a89592f12224c680867d041e21bc6c08fee84ab3d5c449876b04aa2dd2877c0b72a0d25667f18893028e02d403b91b90ed6437c4ac8aab157e291c5778b1115a2257e2c581d912bd25665fc8fe31126051c05a807723721dac86f970b21de2bcc525895915a943be7ab886b045e224c05a807721de2bc455c874b16ad43be7ab886b1fc608bc05a91b90ed6437c6808893028e1a144d78b572ef21d2c31895c89fc73d5c1178147016a1dac68085d915fe2bec7f18bf918d61d2c43594009fc71dac68080b523722a9c7ab822f21be5e2453c8a5f062e57d27abc893016a46e43b590df1a0221bc7f197891eae41fc8f24fe3a1be051c1cf804904f249dc1718fe3241601f27abc86f112602d403b876b21be5e247f78f5714ee28d47a18a50a1171dac95e4f578ed6437c8dc80b52f125ab44378fef1126051c03b804910d64ce4107827505ea43bc8458a6314ce3d5c82b8a56a1175ce451b908b2c7d5ce60ec8f4319362a3ab56d5772a0a295299cd0ef267256865798a4b1e86299a99cd7392b42108c7bc96ad14ad36060a380771c62360499c57898ed6437cae94fef8ed6437c44991b922d634047f78a58aec7051c3188f4314961a14bb156f995fa29245788f4314c933fe5238aef15f633fc53140b590de02d2668d469101e021466840b5a3721dac86f8d011126051c05a8eed2bda2cec024886b21d651a483f96f916ea083c4368e31267247946c08888adf3334404295ee816b02d43b584f51b7e437c024814704320e7c44984f316ea08a4680907f23ca051c449876b1a02437c2798b75041e08a405a84f51b7e012410c8375073e222483f950f2b4235245338a5710da5ab2ad0ca351466568451b56ad8b1641fc0ec8d4912be2972444d6ad151502d6449876b09e62dd4114820f257e01f486f8d01028e091c1228255250211e48ae8e51020e21b4437888b1112221c718907f26725c2cb7c84cf00c647940729739016a36040a68fdd14b136065a9858b1b02290452e909914ed5ce6bd88a8eae17051c2fe8a9f15425c2c03b8aa5154e18c46dc8aaeae17051c2fe8aa70c02012451c8a9f2e1621b4552570b8eca2a847a1863114aa37648758aa8a7232acc5509391154d491e28c9246ad072b3455a8acb15a225bc564560b8cd62f3a9adc30b26b5557657785a115a1542e55c85a11569507e57685a1159d3ce651e85a114813b1e2f685f12e16070c90b85d2913729d42d38a76828f1db4bc4889b10da21bc435886310c20dd40a385f90c06181c7558bfb2332377c79c907f2a66507c53f8ec714ed507e75595331c623ce483f941f2a163b1c4ee55339c62557279ccadf14f629146b38aec9d8f169c7634be98b4e5a0a0a3d5331136377c44d8861028e17f4435886f10da5e245f44e339d8e2b4a5f4c86306ea2fec8cc8f3917d228f45208a4312ba37462d08dd097d338c47198be91f8e3fbc2d08aeb154a3de45474fef95422b3454583d32e713f1e52e85a114b12fa679c8be914a63e446634be997d22a9c5508f4315492fa683f8be907a6582a5f4ca970dd235020a3d7ab10da385444d886306ea21bcbc48bfb233241fc71897a52d6a051c5f48ac91f8e2a325f4ce151fde1a4468d8be89fdf29dc7f78a8e828f21bc4368a3d148a28fc5208691028d503ea078a7eaf6702140418810af63294c5458f43146d5ebe5528427151d5eb605a807cac17212c7c8960b0dd22ab4524905515a538ce5378e3314d95ad6b5a8a869f233e4453045e589b2179279ccf39159d00fe082803eaf57226c6ef5737ae6e291abd4d07f1b615e9e570869115dd41ae8358aecaf135e243b387c70e32226cb7f57898f8e1d9c44d884310765e2404182f105de21b438b8719041e21bc8d6886310c20dd46cf8bd10c0618243678e1525b6226400e83d1021e0dcc83f833d2f4b28cc52e8a5b21a22942bc4c7c711361d9c594883b108621ac8d688611022367c30186cf2f115e8e17782e110755e8652b8a1114b11f760f588ad091d0b1e2ab82c70f761f5c3ee579f910218841e8814d079d5e76bbf8370a59f132c38e51ed9bf210348f6511586164b3a19dcb89067617024aec95d1479435e84a9115172537d66fa845321ae1b7266ec66719b951de1d49476af37102cbccc8a51131552e073954aaf2f10b452a57958d12296aac1c89d2b055e4e1d9915caf235adc024860d115643aa340c6811a6143ae1d5822903ba09ec16190eaaf1f219c43185fd116943ae11490eaad3b5a7454f4895845207745ff889528ed5e363ae92feaf171dac67c57779a962abab5ec4d928fe2b941d6889f25f2400c776873b2d7a0bbc18a81dd045209ec44a9776af135e2444d876710c61f1c38b871910de22646fb84cf094e095494e578991361d9c5fd578781ae0e4c1a856bd8fa65af2bc2c4d925395e0e26c8b3aaf030eb43049002aeff039c4a9577d8bfa2ad43498ac8aef32b343b580771596437cb40977914795dee5508a3d00ee2b2c56696812ef3) (ReplayFast.packedGroup 6 0xe0c53746c584f209dcb37830f045908f6436823d150a3a645288b4914dd08f62fc8603047a5e5c18b95f50a8328e4551848381e2329211ec35d062e29545198a5b2e7a297a083c10701ca1d944309133073e0ec41ba918503e221b411e80a9116a200c24186c50e76150492246c5845e21d4718907f06ba3a64b6345e991020d9c6e68cb4847b041c0728765230a07c49dd944f0ca63f849e9862d2c2e1a7c34d93791f45041e0728483020e08f2241d133073e46140f8876502421a6c3298ffc847b03943b29133073e0ec4436918503e208f405487370906021427b8541a6f2484a241c0172c2e15b443a953f26d508f69dd944f0ca63f8480c862d28ce585c34f963283e3181c0c7c3b52265039603b8765031e041c61a80e4820f091490640e5890601dc3b280172c2e01dc3b280e1076a041c43a8483002e14bc0728ca110da38c40c78c4f2bca1cdc2b681f1045e136411e452f876a05a2241c0e1076a01dc0b4807701c2120c08383b50eca21d443680e519424874a9596732df22a7211ec14d0c5a18bc11e9605193a536a0f8ce312c95063e08380e100ee21d4436818f2bbe328498a81f109071804080885683e34874444418f820e03841da80770eca03940b4c6092265039643a886d116a50f4072410781c201dcbb9886d01c24f1c03b87651dea21d4072cde72a8a4d3c07286e92bf10396072874915a90396a2d8cdf0b3e3e0c5488aff07762bf2070c0e5278e21d403b80e1020e03943b2886d17a205a20b7d08502de31e2083c0e100ee1d9443a886d0092041c1cf8247210a31e4b37816f857e08b2083d07f02de041c5298f911679041e718907f0d8a041c0b7caa1159228f45b78a72820f41fc08395c102de030c625416f949228ec5228a3f276a1ba43cc84bd0b3e5832083ca6f2a0a5ad2072c10701ca21b49a780e110ea05bc241852f0a82063c0f84541a9be2a2a297caa923a22a4a0f8ca3723a228e20c7c0c303e212f40c741f1953e0e0c0f84483a21e29520c7c0c3180e2a8cb3c8a8c82df4d3c586967315b22c7c563972116a9041e072818f003a006c436934f01c201dc3b2887502de17f434d8c232c1e01240838017048a584c13a822d00ca018429793670c5e21f45868ad9163e2b1cb908751199105be436887502d34874a5540e5831e01dc3b283b102d25824241816f2b120ec400d80e100ee1d94116806101ca0124b6991b3002d120e1d880e100ee1d9443a886d2d922d4a0b7c18f01c201dc3b286a509ea583c946816e82d30ec418396431156120c239818f01c201dc3b2887510da5b9c5a991330a8205bcaf780170bd205a40e3416f90da379c03b887509ea15b40b7862d0c5e4baa362d67326411426b0b91932bdd063e43a807718b632f4906822f01c241fc436959b10ea142403b8b710d8a316c3b2886d269e03845fd94df031d2fee4558bfa997b01dc2848b710d8a316c43a80e120fe21b49a78765197a0914b09804904f209d41ba83b1041e38c4a87937d26ca2d249c94cbd80ee1d94b70887528ce203c0428b45270a4d7262dc0770eca589c61a80850106203a5b8c01f0eca4a84a8a95ed0e76091c66846c590da01dc07088750c1a379cae486c519792d4e65e86c5111359cc56c8a9d292a29aa362d34f27f61b141ef95ca8d8b28dc5299427265a3232284c0770eca01f4af882410e72203c17280830d8a21b403b87652be2090439c880f05ca1f8407088750092379c13c963107622224284959329ea2d4c9a846c580ee01f412087650d8a17f46118049021a0e7c13c46c580ee1d9403e95f116e1063eab28a8c81c301dc3b28ca1230a57f40c780e10a821832070d5fd01c221b403b8ca10eca33e40c788b5075621d4362862d24f2561c00f96c906a24e3c1e8855318b632f2070c07719421d94a8696e100c60384ac346c5abfa48bcac3922f2bfa063c03b87650756328443a886d003e5b241a88cbf07a2021465e92a12bdd063e1d58077230a1d9467c8ca110ea21b436286d111560124963807d2dc2063c31656e18a465432afec3ab00ee46143b28cf9194221d4436801d2dc21b1436888ab0bfa063c316856d2bf95b8603b8ca110da379c9a7967f10fa337c3a49386a3fb0f4443f8de6997b4d3cb7091fd26ca59cc65e56f9889e331ab70c87f260d2d4e5088b52ac872ff403b50bf891e121c0db90bea8b72adc56f8add28b62b8ab1fc6e91d81516ea2d8ae4ac532a04a7b8a668e932ad401e8acf0ea21d22ae4c39f226553bea778a988e931d2456a52bd803e4af2ac3c07d166b0eac59a550daa1a590cb70551589e61cdaa86c571101e54340419628a8530664162834d082950063a59028a6730ed423c52b18bfa2b6a951c42f1a8d4a5e0a38aff2b222a02905d139163d3fbe6418aa49dff18c43428efe9fc7397c6414f57a5622aca79cc63b285936062fe8bda99ff13e42b380850dc52d5e5598a4f150a29ac5819515153925665508a3925462952284d429163e2c6cac38b0284ab299cbd08a6083634a5c36f40b590d6224c0a380b523721dac86f8d012ef6051c449876b1a02437c8dc80b500ee0954024895919fe1244b7c81b11e721684a858af3131a274c5098aa515d6162c9ed86430c8e1f8c3a585a10dde142417d8b5709c6233c26a8f3d03fa32a20d8c76b21be224c68091b9028e)) (q (ReplayFast.packedGroup 6 0x37344398b1699930ecc662c60710cd305e03d8b1116121b9c5618747270621aca268ae484c70ecc303826301b65b3c82091a08a5f3b845794263963e416457f82630a5e21664388af28a5f416457f8a6700f62c447df847590e650ea131cb1f020e4d3c71a8af283572a044c38aff1db201ec1d981ab15ca040c23a826306dd06ae58f8b1115862c243a3847d10e221cc5798fbf153105a60a98b5a81ef003c579407b81ee299c1d6816901ee4ce457f81f1035621642978b09182e01ec45a4c1783e22b5453393392ee62b94b5e8c9c8a5f06acbb98aff03e22b545618ae5097a5b9468a8af310da4e1a0d5c0f714ce0eb489940f783e24ce407b889f163e5dcc4558aff15ca2b544bd807b2ab22c2203dd339113e22ac56a977315fe2c7c572875d00f503de99c9773155e03dc584875d03e22b540d58af30a5e1824b16920a8a5f2b945798ad516121d7457f88b50c62345425788870e2d06ae99c83b51ca2182443688b481ef03dc0f88ad481ef5564bb98ae50b3e2abc19593390226289c4f389a10b7a17040c380bd0a5e2c7c44e8aff1d6218c4579887515320c64a7e8427193a2b0c26e909710963e1c46183c50356305c07b452fa67221e429788b4997f039cb144cbd87d20cf265ac4f32c3131a6641898f0c5e3eb262dc40909092d560e29600968b2b5462d8a4b168a1d9403b8b5498b72b546028af30c62180420c96ee980b180420c8b7190e2041a5a2cb4506562b543578a4b16e2457458f93871e862bcc43a93e497f7083c8424b7195aa0cac3578aaf2b26405443a8b1f15e602d477f4b458d5e0cac1da83b1073e292c5578a81168a222456a959310ea2d567a18af2968b478c57248899126120a42bc721262601dc44485f910ae5482444c86d0e4201dc3f0810704a222241da83ab073e02a4390917506ea1fc4b8f944b253e2ab2444c1070eda219a42bd51f0e8e0412394c0e50c06260c083459b820e1db406f80e510da4db43f8859b15f6180c9dd88a7132e02dc8cc8869155629f41d5898f22e9166e06f87f10fc2041c07286af04a2166c55542518eda0ec44cb88a9062609440438de48b37037c436936d26261fc406f879923a221d454a410581be547c436931326da041c3b692f301ca1fc43fc87fb020a45d42cd8d731491041606f951f09ca1fc4083876d25e603941d5921f009229249e38aad2e7a29fc66c8729045e435c5c99095020a369a2cdc4e50d1239c484d8ce90bc203bcabc44d7961e2b045cc8ae2882f17e4283410781be039443687d5082e1d04095886d289e2e8c9a7810708fa1b3469c917a88fb4d3c97993b12ed62e646558b10882f21b407280df082e0dd41d583b1073e2d9c355831709ae4eeca2780b7095e11f443a8c4a89af21b406f8417073e0eac5b383b5076203949a784832a462d247ab441790da039406f88571746120c3668417020e5dac26b8b092a8e2c1226bd3b1215a21d4b35410790da2e8c9a792f3020d11ceaa387511609105e43680df01ca215c239930f082e21a4a9e86070b35105e239930f10da039442b84830faa037c45a8bc5243e166c67a822506a2020491e85cb01aa01f429184d718d2301471b8c37082d166e02487d50cfa089491e8889290617549d2807d00ce148c26b8e370b3621d4a1a862c9113172c1a8485781ca180c433447d96362c3458f8b150e8640ba239c86d01be039423987d5289e04ac26086cd08fa2c349b68b150abb42b4bb544c18ca6180c34d90df178a3ff2241c5f91e5a219c1d888b488e711cc23ec86d07a24d3c43f447390da037c5d1934f25e60394083cb0d10da16cc30a8b1f162a1d0c9b68b1b205e1574083431589b23542083d6751032162c26040df81ca21b43b281f1020e180c02480df194233e41d592c7269e1f5445a96d3062a09ec8fe8dcf044a01f41a8923d01ba172c0338b450b36135a18ac47d2c76094c1a7426598f211cc94140df81ca07c408380490bf21d9406f83b1047a091c3b280e5020e17e40f8804901be0ec411e822f278e099413d820f0bf221b49a78603062a2224241885716aa1d4451d8ab71c9a29c25aaca4515be393453d485794962b947268a808907215c2418b171a2e2c2242bcabd1a2e2b02241c60309061f9468b964c890717e43018afd14922b8c53f885709050c569a78b0d2ce62c7c56387510e0d099607281070bf21d940f8804901be0ec411e822f10da4f1c9a782f5062a2c6c5868b1f04ca2b1a18ac86d269e180c444831510ae2d4e521837914f1215e42b83791492291451d9459149522265338f8d14c2295c6608a5e862b180c2d9831515fe2bf44c88a1713ae2aec57c875127dd0c562fc886d269e215c18a8a49148a28ec1328a4a90af29fc53d8a7128b22a0218acca501e22b7c5718ab715ca09963a89448847b59bcb6f40df81ca07c408380490c0617e43b2886d047a59bc0b7885710ba037c13280df009209d4187952311120c5259ed3150e79222691e8749248a1cec25385d510ea02dca16959929ca21ec667431590ea537c9dc426584ca0c06aed822d00ca3e2a06fd66f00920c0413a822d00c2548c922873b003a129c06f85d50c5e4952180c3012c260c52180c3012c75215e3b284790d8a22d20b7c765073e05ba11ec10701ca07c411782470e9208f22a0ccc50a811d26b568a3514a2) (ReplayFast.packedGroup 6 0xa42361c87310ea15bc35086a32916005c1488295166d15be2fb84f31f3e3ba42f686650add0c0e7298b20852317dc14886a10d46005c18185cf0ba2133406980b1080a019c14783ce8607199490a86c10d860c0a148c5f70bda17bc27a80b327e6479c2e880170cca48541478405079d08862fb85ed09ea17bc14885cf0ba213340cd80670b320884acb93d48523199490a840504420a441e781bb27a94b764398741043a0904747963aa5ab2a6c43a8873163221bc5908b1d2692363a963c5ff1e494736581858b163d014602891cca227444c5314de790f2379a485c37d121540ce8499032a5431a242f0474f909a1d3a4a3c6e7128d4796a5691e4a4df041c92d508b803e422a3efcca10fbd47661c191d88fe71bbc3f941718e8649ba06ac7432d5501f606a807c82c3058403e415b82b601f20b3c16700f90426084807c8197032c03e40cf819e01f2066c0cd00f905b60b6807c816302c403e409d813a01f200ec01d02e1006e00d8170821b006c086410f8036043a93cca3d14821df45275187ae122a9286bcaf515ae1df45904ed9843a48da0d8c6692172064c0d84c5b8746316a71ec871216e1ef43da878f2232443c4ac8ed91c7a2c5457b8ad915d21a44ab34e3d8ed6435c77a8e3ca1af435caa08bf91156461c568921daefa2b2a8c3d1bb2439435e70a93d1230e22acb7a90d7154628fc6b58a74a30f461c93c91bb15b549e62108e1521ae0ec40f48e1f0911461eb7a9187147e28ec52390cf1481461e8dd8adb188e29da76cd2a1230e2b624acd10f0ed6446443887bd21be256476c8a6b15ee2b645818f43149d3b663de8871221e25643c78ed8a41738d452f51fd8fce46c271ed6f5169247f24acc76b0bfa443c3de87b517ee5e3c1ba8bf910e2437c88c87bf0f1e38f438d820f1b9e5bd44398b4912b138f62fe84cf003a129c8d58e3d0be1443e3b59119216e1ed488790df0bf25c1c5fc9079111219a485c81b3242e1a8c848510f8f8242dc3de87b5221e01ec30380d90ba249ac6b1862f1af5443e88c8871216e1efc3de87b50f1e4b1c90586690c0617445fc80b710e61d2477f907f1896443c93c85a714b54b1e43887bd0f6a1e3c77f92a1a54238d494652a195d64a7e57d8abb252f1a4c56e528d95e62bbc55c954715b549e686b8a5b16922a8a86bd0d70d224876ad58a5ca42701ec525520d8c76323a905c8ab0cd2180c825c1e9209547f6552970910f946ce58f807b14ce292c5408aaf2b2a2b528c9caa50b422a828c3cb1515ee2c0c5748681158d44865818ab303b2293a6afcd5f155d443e52e8a31151d435ea0894070bba321c0788a3aa12b19a4ba5505984460832820d0af153d366e56c8d9b1515406636e885d0dc13ff656892d510f93eb645a978a9dff2ba458a8af70d262b1a77dd2d515a13b66b78887c9cdb01ec71bd77115e5379ea1391d125ba2a826d8cdc91b61373e8868ad89b672a4452f8b0314862b340618a3106ea0de48018a7916d218326d8ccdf14b1305e8c38c1693a32744665807c9a2f1f9c9838d169ac74c1c58a954f1a2f2ba45638efb1b6533565448a912a8e2a3260bcb111cda213a5a2c3752455058e0b1807c966f08749f445b5908a21f42da8704966b1abc981452f909e1d04b6e969a84c71d7c05790a6835706040c486b481ef2b0c03d8b1d1c0a2c4203dc07b16222b0c07b807715e606ac30086090a5e2b920d5c07b01ee01dc5798ad5158606ac1318a81252e18c45fc912084c706ac03d80f700ee2bcc56a8ac316220d64872889d15fe433c6e88ae5097a2d14584978914cd06ae03d80f700ee2bcc56a8b1f0c7616840898a2713ce268400485be831722ac75f40f780f62c441318b3715e603dca368b090dce062a07bc60701ee2a040d58a67166a2abc59b8af3182e335445a957e99ab2cdc6e74c17a09e02dc4c7886d163d2cde0d58a6701ee2a0459a8aaf04c601ec5888a271342305c66a8aff166e2b942d3958312e62c7a66acc17158601ec588896f21be2b9265fc6351905305e59a8263035603dc03d8aaf1502299c18b8b11166e2b942d3876b1b622c2259bccbf20f12cd630383b31a2e219a297c96f15fd11d63a08d6284c706ac53386070b9e3bcc584807b16221b9c31780f715020c5c1318b1f112656c42978ae484c706ac533826319062aba0d5c60701b6174c0d580db075a181c70b90b3166a089403e84c71276019a0d5c60700360074b1e9499234208a42a98b3681ef181c07b81ab1666299a0d5c0f70c0e11d45728ed9182e0e8443381ab19aa22d20d5c6070742219c1ac8bc70ed606aa23ac6070742219c23a8d178ed6098a23acac300f62c4427280f70c0e0e8443387411db22abc68b959117822c5c3b584749a2f2c445618aff116a56c44b78af281ef181c1d0886701ee01ec68b8ae528da2bcc2d3869125fd369e06d939681ef01ec68b8ae506b22b0c07b92971b4e373e4368af29b4f25bc58840f7961201ec68b8ae515862c4407b93b1215903de03d86070742219c58f8b091a2e2b9443980f69a2f040c83c40f79a2e19fc34880f69a2f2b0c58884e50e8e21642d385e313165cd223ac07b163e181c58885cf0c5e300c23a4c17a5563c92131cb090c0e01ec5888c17163e3324131806101b2079c2e8862f0cbe48540ce8af315fe53745338fbf2876))) (q (q (ReplayFast.packedGroup 6 0x16cc2d086310b7a328454484bd15261d9c999947f174a18a451b492d898624b42c64cb598921f1c5e78f51189b22641138df892a32ddc204947691f702dcbd6480fa0e221f23c5c68f23951d5e3af96dd23a5002600481428b73211442485b88e5f03645ff8717099a132c47d80668d2b1c649b7822b01ba1744338923d10ed10ce2aa87da84430794370413580fe429a08cc31f118222f446f84332e7501d6b4d8b1d00ea5b1458940758df2046456b874100ea0ee44d289eb14561c8409a873b0e6e2cec117824515060c7c21b835d06ea478491580e714d2088458c95ef28d24bc47b3855b0bea21b45738e1515ea1a4477080f501e61bdc46088bb11be2544142875707860ce478184fd0b810886435887116424d24330413582321d0403a83b9026a21ac4388b2126920884915866084430ee43a0886b164221c49a4837504422934b2c866084430ee4110887110d62c8456b81132baa28b42798c4d14d108864358b2110e25b240a783912812435a09acb190e42046456b874100ea0ee44d289eb257a04d42ec84f3196a2dd404e8a83041e08a418f843714d23d9c84c92f110da2bd42d08ec10dee22f44778907044203e48f0822f04760b34b1d42218d2a054c81b413589b201d41dc8ae70b3e04d45418e032e52293457a965910da4bc209ac721186a19d4b6485752c760e743c541198e822c74562969b0e962c4c08c8135186a19d411096c90aea49141ce937909561cbc3c3963b0f1757fc9038372826b2b9c562807507722a0c09a84d9101e1e2c43692f1245659641ba912914991e2e3c58ae698cb40e433380d91f3e2ffc5bdd27311f75984067480f95ce21c43c5ce6715e904d603a8437063e2b9c1dc89a513d62c7439d8737258608bc1ae8375245629a48f08c4722ae039c07a8a4d0f162c64af792f1026a156c436860515ea2c04977858b1fe223ec35c828514511e2e43588710f0e1e2c59087191afe198411380cf24d63a8a09ac075077257bc97880850ada21b477480cf0ba25eb4338817282332c74562874b16265a6c3a0807516f632d45418119026a5ba42f6413580ea10dc27a84f3026a4ad4b23822f0482005c75391e706ea17bc91581bf14d25eb41bc80cf149904d64079209026a429c03e94fa826b203c904808300ea0c7c1dc8a6925e221b409a85ef0d5228140698bff1cf649ca09ac0e729aa0d7c1bc8a4c823301d45418437163a2b142fb85fb160229342c58c6514d20c6409a8c6106f20d741178cf71a8e1ae494e92b52c7618bc08c84d909e60bac59b850b095e1c5c2ea80d317fd32d658e8ac50e962c4cb4d8741186a088487f85752bfd31961148d1d214e172c2668355111e0b243ed4b7b90d621c45908af516f617dc5808ea31b712dee3a0874b16261e244388af510d62c848b98b7b0be217bc27992810d4606fc58097ad00fa3efc5344b7b96f64a1cb2b4b7b810a2d4665a91e68f13087412087190f120832361c03f0363056cbd6414f872e5b2203acac5029e06c45418a9b10e62c6458e887515ea01d457386910b4e4b544378b210f26434cb4d8b1325ba1b0c68d8a4c8d872c8471a887d160218bc2b7c6050ba23e7c067414f83622a0c54d887316322c7443a8af500ea2b9c34885a725aa21bc590814f1a362b1452693ad0c0a2c020a7ca9b10e62c6458e887515ea01d457387e50ade4b544378691029e2b147f68b210f2606c454185a7134a27ac515875f2ae21b0c70185e3149a03ccb2c8a69062e407443e884b1e46190437b8b508d872c8426c92c31dd2346c52680cf1a7217422b7ca9b10e62c6458e807515ce2c4c7fc8d6483632c7403a81b086070e74b64422196261d0411041b1953621cc58c887515ea2b9c34885a70bb613640d88741158a434c58982218cea1cea0d8ca9b10ea2bd42d386910bb62b144398b190fca21bc59087931032136486984fb16262ceca2b4075a5aa2a6c4398b1910de2c8458e8075044206c42fb8c651589088658e8ac52d361d2c1108b12836301d496a8b1d153621bc5908873163206c49b08303156235347cf844124920e5c665810886072c7454d887316321f944378b210f264b540d888190af64d8456293ad160201d422c88b1060617447cf95970db61b94350819303da13e46ad430390de2c844398d4d163106c658e8a9b10de2c844398b190f2606c443e42218e4221cc33a875f21fe112cb1d41b180ea4b5454d886f164221d44398b1d0c5e3a8c2e785d1060615bc2668221116206c414886db21421a840678103290a3822148c5990ace1a842f6422190e621d42b7844105220934704822124624a6c2f595ef0e263a5a181c62f0b9e12bc54d886f164221cc58c879328ad053e590814f161501d654d92d5163a21bc590887316321e4c43a8af5158a01d4589830316165a6c71a8b010bee053e81792ad1b9901d654d8a8310de2c844398b190f261f9443a8af5134a27ac515874b1be62c042fb881b10323fb42c086c3193e08dc11a8d650a4a137c5bd82a71226243c48288cf00ea23147988641029e1882361ca9b10e62c6433f904d0bd90c0e54d92d5163a21bc4398b1910ea2bd4361830316011b0e58e886f164221cc58c879310ea17dc2b786c315622d24534917f24e6019411593750ebe5c5c03e46c390e621d42b785f70d8617b427a948b0442) (ReplayFast.packedGroup 6 0x2db632586370c5318a454e4a97952e2a1c5488099151601441d8876517fa07c48ae8049153a18d45478b6d18f6091cac74b6d80a21d941d881f122ba2a74544881311122a3451b8a9112f227fc4df8a6d273a2db43f2922096db162c344900f0bc2177427088490b562db44698fff118210f4118836496db1eac8b2887e952f2a2404c8a8b00a207c404c8a8b1522162c4098051146e07643b288891d222a3204cc5b301321abc31894270c5321b454745df8d1e2db20c2c7510b162e0c7dd88210fde236c42a409980a22a4404c81850bfa46120c2c05115220264b9585b3230a1d94b5b8609113a5e4454e863b16e22a3a04cc0510eca294c5488099151a17f46808a9d0c762a3c61180e717ee2a1c0c28a6d1c62329a0c2d63100a1026604c8a8711562ff402840998132182451b859f030a2a7444e8863073e29b443690d1151d061651b845900925594529805117f6476204cc59f0bb2294c028897913fe26fcb168a9d0c9e19345fa8a870132468c5368e3120fe2f6c1bb8cbd045e07d49229137092240ec8444099a4ba5592028ca9700ee2a3c5458051013218ec6a68a9c813318a454c8099150e2a242ef8a91030a4f6c51b4cd5a1de16fa2efc5df15122a5c03b8a8f15162a5466a83951a120f443be8a9d113a219434985fd1519342666a932b00a1335604c8a87152e01445298d4d19062a72314c5df152e01dc5478a8b00a2051c3b38a9d0c7618a454888a717a2468ca9e95689913323c5294629952e01dc5478a8b19121a143144c89952e2a2c03b8a8f028e2a7431d80992859177e04c8a97151601dc54785df152218c46448cd51532051cab94cd58bbe2a4466a8a889913177c5488a89152e2a2c03b8a8f0d0a3a043148a988bbf3fe404c80510092177c2fe911d00a228dc5298f6b113a3224a048a9c8bbf29b45448a9715162a5403b8a8f0b42177a04cca89152e2a2c03b8a8f0b42014454a8d0915321d9c7da8a6d01322fdc77a85df951a4e742ef409980a2342454c8a9700ee2a3c5458147153a18ec2d08a91013228dc6818d129ca7083c84c4d099512014466a8dd71521335654b8a8b00ee3a045474b8f8ece2e3a636c6071a112f6e5368a871c62455a54bcbdb0756294c6368a8d11262a741d89409152e0ed451b8c89950e29b47188b7c98db2a5c5ed83ab20fe0ed451b83b1150e2dbc5364bdb952e29b4028876b152a2a245ed8bf3151a31b445488a7150e2a44b9e920f146e169c7298a8e98db01443b58bf3151a2f6c5448a95152e29b44bc89ff153231b454888ab1ff22a1c4858a3698db176454c8cd515292f6e7118050952f01445fc839f0c062a442fc8a8d0d122a5454484e513162a5c438896f151d262e2f0898b183513069ed8a8880a331b453684c1151a2f6c0288c891522180c453876d132e577c4348a87146e0eac8f18a5299132a242608a8d0d1231b45368a9515261b9c4bc89ff0e8e13945dc85e1201e5462636cbdb278e13045468bdb028e2a7454a8051152625e44ff89bf150e31b43018607152228dc54480490d121d1c27285e1181e039c1178b9314a61db41cf908098db2f6c0a39199114e3a5a260cbdb028e01442fc84c1151e31b49b98bd319113a5e1cf8db699132a7454886350d0a2a1c644809b1a9628da644ca9d152218d4a164c6d97b6051c54e8051039f17e40a392fd0a0e4f1c3b6874917a2073a260c05117b631b42fc8147153a394c28393c70eda1d2426081ce98db01442fc8bdb0eda4972622c4af0e092f6e54a8a990fce50ec54e8051112659b2028c077151e01445488a8b0c6216845498d191511159634286310b421d0c19885bc80a301445368077151e2a542b2839b15162a248678a8d0bfa43dc5e38a9d1cba50ea2b2c05114da01dc54a8a8f15162a248678a8d0bfa1594a1d8a9d113a2f6a2b2c147114e2a746148f3880a32a5403b8a8f188a2a4c5458a3718da1684373897913fe26fc74b8051028e159454e8a870c7621f46ca802d0f5a4bd2028ca371516168454986e712f227fc4df8a9928761d0c3f38a9d19122a1c42589a3187238b419685bf0b7a030402890c29d2f0d6454a85a12f5132265498a990e862a2c2d086e7074e102c6788c888acb43dc2b24d13991a294a636ca91152a1b9c4bc89bf0d0a18c42d08d13134623dc8318c6d0f16055a622ce97152a311454e92fd28753a5e54a807715162a3c2b2ca8d219e2a2204cc3b3152a1abc42685650ece34245e48a890c0e2a3404c8eab1a622a2a2b2ca991d2e2a2c03b8a8f0c621a142b24cd58d5e335274bca950c0e0ecc4cb8e5115321f9ca1d8a9d270659b20c2cc45153a3fe45488e53151e0ed454a86851d2e181c0c28a8a988b3fe45488e53151e2a5462280b5151a25bc5444c45952a394c5478ff9028e2a643f38a93206e224c5448c45151540deb368a949ff32a54aef8a990fce3fe454e889d2b06439c3b5966c9ff3577c30483b51ca250ea729c3b5152a01dc6dc860714a6394c543886d153a36dcaef93bb287602dc5fc898f14d93a5e54e88b52a9a50ea729c60710da265c54e8ef3287536e690f80769a9b01dc54a8a8f016a2a343498a889a731664042856925b116e610885b9212d068e0f58399091906164bc85a10c6216fc44081850b7a21f42a189ff056e233c47986210142055c0d186b48c53)) (q (ReplayFast.packedGroup 6 0x2a2c7c09430a09b27843b683b91f922a2c5168a99204f17e4433839f039d3f2697e89e09ed73dac54583b31f313dae7b58a9913c21d845d2902725c63f22813c0e5283d3dae7b5902713c240f63018996a06f19946c25027953221e403b97270c76507c7dd8a8b160a2a448678adf21ee3f266468a8c9f47212c19084b89f333eec0898f991f92182454c92e313c2286c4ca89db102621e40728fa29f93409c4f04fbb8226286c4ca89db13c2204c43c95df076a3e6454c807725c63e8e00497269f3327843b68cc493832a2c4f0878f0c5e4b8c30385cf0ba2468409580b7151a31b4554898f1382219a729c3112429016e456931500b6394a7b5c9e12e563972729d315002e0c2c41d4da5864240f2695c21b1be1069e1ce81a69a2717c42f681011f4534262a7859698b327843b18a8b09fe13cc50d899513b6204c43c8375034e3a6486f964906fe4ebc55480cd03c25eb40a293e30bf617fcb9396f100122a625ecc9e111fb283400b44ff89e613d4ba141db95161d044f081db02024c54a8a873d048253520edca8b10f213fc0ed964889ff18042f841db95160dd443c8e990e8227843c7837f275e2aa418981db115a1f74262d5171085076e0ed867f0be9076e4f08313151631649718c891532286c4ca89db13c2204c43c878f00125c9c3598bd90af64c5441e41a782062fba0d2c87910a60dd44278b4f0e82597c58281a506fe5b2474c41a599122d3c4ca81ab0c9633449ff8b072d7223343d0900f0c8a131443c884f2cbe2c144ed87410c6a1514429837513c21e3c55483131a26044c02381db03424c5441e857b0d72142c0d381a509b2177439e8849045e091c1b28e9883b71e8446388fd00a624f4467900f224e076c35c8b9d09fe34242ed884519ce0a0c6544d13809231e469541ab90a63344644884f169e22049ff85850d661ad427f8995056e116c0d585e1118e046c7e44c8999122be2684cd09160e1ebcabc4d098f421e64a484cd18bb21a249728c898f322bf25fdcae30f322b7a54ccad30f322b3a548cac10f322af2547c4470892005a546d5c514c12a2e524879914890ffe45692630912121c0f4831100cd082e1fa83ff071e110461b836b003a0f3c173820b05762f9200ec01d0376006a00ec0b303760072543c5f709ea17b251bc8cf10aa084c3864a1d8ebe496a407c5ff167d1bfe3b18313233a20f44568fa48b7707ac4568c1481331bfc2dd405180a20264b738a6c8f0f0e7c5b444c18eba363204cc0510eca203c04c8a1d17cd02662608a8b17f628dc3c38a8d0132322250ecbfb0f0e4e74546880f09822a2c4558f87152125e61d891328f0f1e1c549880f17f628dc2608a8b01322a244bc8d4514a525e66848a9909822a2c04c956d19022a723c3d11900a225e439b880f07622fec68480492da628dc1ac84c11516294c729871916ea1e1c668497980a22fec51b84c1151613cc5ba820f04524264529480f901e2fec54e8d0912f22a3cbc78a3709822a2c04c8d8d09822a2c5438849143a0eac5294a8f9a122a642608a8b01322a4c6408a8892f313045458bfb146e2a349ce8359265a34244078a9d150e2a6404c897913fe26fc7188f991b1a2a4a407cbfb101e2a349ce886d12a62a3a407cbfb1a022a445438d09101e2a625fdcd09153202645fd8a5328fe0eb45468867151218247dd4bfb97f62a74bc98d132ee60142689c4c1151602645468a891a2634d45494d1389822a2c5468a8717f62a7404c8979137e56fc436889d151e3aac6d28a9097f7342454c8bfb1526344c5a58a869a272fec54983b309822a2c04c8bc9151234d45464bfb89822a2c5fd8ef507662a445e493009a1334244cb805109822a2468986090c022a347b58a931a123dde45490a49ed72a440a38a9d098257ac5454d09828e2a7404c8d0900a1344e51b8a891a262a1c2608a8b00a21d845d28a53018602642e28d43095e2a4c7da871b1ca629b2689c147153a026402884591a133284a164b918c062e42407cd13146d13064078d0909822a745298bfb9ed62a1a260c0510eca203c5438f77146e224c546970315225cf4536839f028e2a640289133101e2a1c7bb8a370132180c2608a90901f014440b809900a2203c3ae93c715322fd454883b117e62fec5444bf58c062fd27fcc22f1949203e40793c71531203e409880e9f7734cc5484f7783e201427b5c099190534261d58d089e73180c1a5822b0e2a388690a85d69a9b1c649b7822b04464252689c099098134260288a89083e2a646848a910b1602648c285f91a162a32407c099101d3426028841f0132180c8018865113a203a5fdcd3315192db61ca836b172607049024629872a0934314480f901e2a72149d44f242a21dc10f8293041918a61b58b93021f0704087409980a2026454586290c0657245b64bdb9eee0dca5b6c62901322a2c317805114da2db444e88ab153a38c45438bdb14a6263c05b90b9194e07c49ce4bdb8c52014404c8a8b0c0646125b6c05101322a2c314860324752a5e30190f522f645fc850854d052118a604c8a8b00a218a454c8d75152e2f6c2fc8b6c97b72a5c53686291532051c54e8099151601446ba8a530ec218bc43085d1115202dc4c78a8696db2a345368a530c0e28dc8f193c7150d2a5e3148a991c420142314ca9116da2a5c32486330c51) (q (ReplayFast.packedGroup 6 0x22741d6807b02264f5cbb583351aa22bb431d887d10e63e626a8c87500f6424c3d18ffc831701446a885fd191230ec44e83ad27ae01dc0c5807b02263d5cbb58d89066b22742fe8b0d066a2bda6c4c3d91c393546644876528fd32266448cd1913a5632644c18b1912437c3b28cd11b762d9c7ab86ab06ee0c5c5d6842d00f617f46a88b4b275636245824dbb8bfa069496386a12bc13626641897318d2263c2db93d69aa33d5c5868b151aa213642f8880f01ce1aacb0d8ca699a3322486f818b0eca2d9c03d805119a22c3455989a9145e2b1c58a955b09b2138c26f880f187252043554cd19912437c0c5876516ce17f4a048cd10d56069496386a121e5334603d8f5716921e8c63480771c3a2b3a644c5fd0831316630b8dd48fd71facad44c3d80ce485436d854d0b9d2fee178939e977f079400b4ba598ee1662598c63b180512e631d84b8951b29040618aca9517167c25e91830e0a170405d90ec93c31d9461a46c59bc20e7c12386c484a329ec53f89e1207a22a45fe8a7d04a21d1c538425194fa22a4374876d04a23cb43f08a75173229c24f0c9e114de04141d58a9893c3278453d8a7f0dd21db454688670bf22a2c53a4a9996922942548c8a70c0621a2546ca6f1722107c06f8a7914a232fc53b4a8b94e229f45df8a7e93c329ec0828a710e8e29f45c880df14f238d453b44d7820a2d22004c63b001104160828a90898b4a2c60d41ab8636085a0d2c6a31b7504160d28879020a06acb2441db872642ca082c1db286221e40828bfb098a5c9c26b89e115162a341f48b310b422a645d28880966321e474c8a8d062e0694ace4a8b820a2fec59885f915152e960d2862f0c6a36148bd8c89036641e4ab091aa951721e42629727153218ec26b8e99187a16844f08a8b1a32286c0d292f313b62c1c3d08fa293c304147e48bfa89af27845d284d69857018c2ca855321412e965d28b31151a21e4262972703b632fca184ba590f21314b93810517f6076ca1885f90c0217f45458c891cbe457a598c50713c113163c789e1020a2fec0d28077098a2f44095944e898b13140828bfb034a01dc2fc81db10af21e474b44c5834a01dc0828bfb13c21ca4090c76d082e4bf4090410583b650c426281a510f2041474c8b312e4e1ca4644973d10ae2a2c8568fba96632cc464485a710f2041474c84c509ca2784aef8e0315152cc64b784c4820b278408284d797a63222082c4c5020a1d1c583839f09ca1a244c54105898a13942ec81a525e621e45988799174a322426b8cd1020a3994b934ba597a62782598c4c5034a4bccaee46ff9092321a0edc9e110f2076cb2488a90dfe466474c46ff90f2076cb248b31174a17e45fd860700922a2c37f8a8d13c239341178bd4974b21e40ed9649132e278237fc6ff15212cce3b68c6c8dff278443c81db2c922cc45ec8bfb0dfe13143c78c87174a169c545972718da181c0958b32974b13144f0887903b659245988bd917f6139437f8ba51d363a625ecc5f91b112e9643c81db2c9223c44f04b3190f2076cb248b3115320e9c0d280772e4e168431d92f32b152cc6546887903b659240d280772e4e2a6497985a10c762204425833302851bfe4f0887903b659240d286ff00ee5c9c342869119122fec87b8e5c8dff21e44f081db2c921bfc81e8c888dff21e40ed964913c222a40d2878f0d0a1a24b938bfb1d7e3cb42fc812b0df73624b8345e98c8239ba262c1a51db9076e54881a5035741c442741a590f20694b2480df10f25c9c0ed943103562a2c43c81a52c92278445487610bd23a642628b911e5a32248958bfa898b21e40d2964913c21d845d28a8d0bd23a641bc831715323dac061863b0b42352438185c2835721e42f48e99034a59244f087612e4e076ca188ba5151a0c5c4548ef5035652d454c96f11ed65b5437d41db90f217a474c81a52c9210b40ed8a8d07d21df45be8a9903e22a2a0edc87913c2069465096488357181c61541a5834a50c443c85e916623a620d2ca9110f227840d28bd921a217a474c8b4f10a6213c9d784c506ea0e045fd81db18b21cd469541a5a1a227843c781a523ee32220d2c6af17b243444f0878f10f2435cb9381ab0c5e06945fd86a72a2a1bfc877862c835721e486b97270d5e214c5ec808521a221e42f48e9913c21e3c1c08313151620f40f08fa50b2e2a442a781ab283a4d145fd86a72a2a071c877cd2927c5435e86889e10f1e0c4c41e857b233d2f6643c878f13c2434402d85e91d3206945fd8a91109e2d3c429838117b213d40ed41a5834a2a422f4d0d1048e17a439c50d18ec62782852c3690e7d270635086a3002d17a686889e1214a3784546876110f232244e08051279217a431a88752e4d43464f090a5114e0e7c23c50a590f2278498a964910a6091c85280ff254a49f42248a8d070a50c2852c37513c22a2c0248389259a50c2840c0492599131643c8e9913c21e3c4298b31275e50c40d28313292622b42625071acbe5a12826c83b1652204276ecb050f322c3a4e0c9c117f6413476e9430a09b27045fd89e10eda22a47968f9315313b767e4904d07062a2a4e0c9e10eda0f7c18c86af10f235dc31a86450c965c9c54c80df25e641c474c8437198e16ac2d48c471516270463687992862278c4ce8edca0e335dc3228a9913c21db41cf8cc5278e) (ReplayFast.packedGroup 6 0x4d4909811515020d8c57280f1017e3dcc2f2887512a63eea2f2cb170dd253ba1b1c135162e3dcc05f95e92762581c25e859b075644cc7dd8079202104569d887e113c102fe09a807b27623a6405f8f6f17ea04541b183a717ce01242f282651501179609a921315ca4c0c9d887e101e23a6cb6884d91dda041a1b1c1351d324ec49098b17017e3dbc5fa811515ca4c0c7c6836315021f842f284d91cce2bccb50859a8bcb4ec474c87e12c050d8e3f0837901e232942f285e0822b3a6405f8f6f17ea3e0c09a8b172426289c4d089e717e60dd41cd83a715023e3418b911f11a102fe43c813527623a643f08459017e3e3408a886710c222d41b18ae52a2a45fc0448eed1a9a49cc27a8f3929f6371c5d285cd00fa565c747801686c704d422c80bf1f1a3a6408a8bb124522a049d8886706ea484c3f080f10fda3eec2d3869106c617942f147ed90ea3a6408a8135017e3e345d88a8110ce0dd467b8050822b02fc7c6845910f204d49098e990bf2180c5728f83116a5cf4a9e8a80817f116443c813500f63a6405f85f90c06357c45a8875022a218a05fc13524260e0c1f48459162e1fdc51389a127621c8474c8867073e2a04914898f22ae02fc87d823b16922424b5c41359d321f944d78b1b026a1fb4af48cc50c0e21841d98a311ede22d45a5899d1ee528c674c93691f19267609a8e991dea3dbc3f293b10fc25e046df91a31f1a08bc53f944b22ad1fb609a8e99076a2f2409a83b50fca4ec457191330b6604d43f289af0c12581c7c194e91a6504d63f289af16364ec474c813515fa1fb4af4899d230a17f4bc88f73020e58ac31d8fba933b1fb4af487e5026a2bf488289af16363e344ce863b15e221d402894a125ae3dbc6eb8106933b1f944d78b1b06ce1f9409a8afd135e2c6c9d888ab133a2ea492a499d8fca04d457e91051f1a1fb4af485fd191e2b8a3f6ce990fca04d457e860310ce0eac74c87e5026a2bf4301886717ea3dbc7c687e5135e2c6c1f493b11d321f845a493650f1e36d46df41358fca26bc58d81351f1a441435787ed0fde4ec44ce95e929d2030c3c596e714fe0de44408a3107e20fbc3d49578946346ec5188c3b15e1267609a8f8d220a1abc3f289af1636288c4ce89e30fda1fbc74c888915c6581c344901f1ffd04d68828b5f1ede1f944d78b1b27623a643f08f11233e2bc40838d1d1dda08a4253813516e92d7e4d786af08b222d43f28b1b27623a64b5b8f8d202a57a4796886315c65cf46b449af9d3221b47e48b5f2e063e0c7fe8fbb0d0a1f944d74ffda76207c45afd5e910da3eec74c8b5f2b063e0c31886851a8e581a5afc86d1f7657a47e48f6f0fca3ff444e8f832a122d7a7fed1052bd23f247b787e527623a644318ffd15c65adc6b491e31f193ff674c88611f923dbc4368fbb0bfa3e0c4af96069f9321b47dd87e51d32227c8ae956d17660ecc7c691051f9257a47fe8ae317ee3d0c7c14ffd8b421a44a074fc99d32227c5d9915d076621b47dd97031e5a3aac8238ae29f772bcc3f28af09f47550c3844f998c625bba7b5d21315e62bfc572912b15013b7630190f49d331d949d84e6f954a18d45594e3b8bfa46ac2f886a32a4d36ce1ef80969b631e1c03b4b798eba1c5a297c0b70a5d253e5bc851e81c321f403cc5f90bfa180472f887500a201e4b739463086e03844a793c723ca1914b54494f90f2397c0709387129e397c43a805100f221e406f93510f2636c46d9494f90e2397a070d11910e20382297c3d1129d03de07b8ae51ab63c9c2b98a8f07323c5207bc07b163a0e6407b82470a5e0dc40738e1d95862c747028b111c762cec3a74c0b950248a45be411580a20c641958aaf24260dd49da839f15025c4408a8c9a85ab0d4c1158c0b06a10ab640c8821055a0b5445f4e038192001cad34dbb81e2362626c91a723c135466fd84111aa1360611483549aa337ec11583551bf608ac3388bff0b9a1c72644c635268d15f634186330afa1aca61dc87500a11cce024810d010a2f0c3ae824100310a4e1138274836735dc0284089831617f414981b301121b04332866916fe424483090510ba5022614981b3113a22ac0c580490bfa45ec85c80b71fc21ccc25384d100c60194a6088dd20164fcc83c93b725021d94ae4968d048a1d249a78275229e02241e7805120fe537c5358f1f15651cce0c58293217206cc44e88ab0bfa46ac2f886a10d46005c90b925d016e216c3b28eb716ce262402883192a5e3d5a0d9c18b0bfa06cc8d585f10d4636043999217206d26ae4dc900b279906ce2fe886513560e7c0d949ab8bfa414a0d9cf2d031626ac3b281b2935717f4796829303161d94b8342938bfa0a4c02047338bfa46ac2f886a3066b485ca9389aa852717f48bf818b00920a4c8d585f10d421a8c36092ab002e42e490b8395048649d41718271044a086c03384c702110a4e2fe8bc50bfa062c024885b066a4aac2e985cf242a0a4c0d293df299e090c11f93768527513c2fe917f16fe00740739215113a43d490c845105262624b1b80510d563d5c1be8cf68527485444e84f30e6601f4b478292866b062c82884a70cca153419a86a10eca13e219ac5fd22fe43d45bf953521b5062e2fe8c8918760eb40c591a120621b043328e5120a242420c5c5fd08323224a3f8765031621d464485fd1876))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x31fc51c44ab806221e425591871aed12ae76983b109ee288c45583df1a5e3bc49f08edb07be2b5425589a113ce18ec4b24ef18efa2b3a6d9c3b30c122192511c8ab14460ecc77a8d2f0ec22bb49f08af294470f7c18c8a8d067e0dd423c44f78062126427b8a2315962bb45778aa51da622ac7788a411b663beeaa08a769de322ac4c68acb1dae3bd475f8a770ece385483e8af29da721e4b788d76944713dc01883df1f8a2a8456788791102375cb7844f787be21e427b899915a2277c5778efb2aba259644287990f5a1ebc24c83df06323b0484b86eb0dfa3b5414583dd23e113de018831921261b9c4258e15232612ac579899700f235da255c5a115aa35dc70a8079132d00c618c8b49084e320c3c793dd17c609f44b280310df2041451184ab09ee2b4403b86e71e722b2a27bcb4900621be4082887109ed151e76985d089ef25941dc876d0a8e13dc5dbc8a7176d151e3b6902689ef25943b6831919062d243c7842727ba09f401886f9020a12ac5f1817d0a8a3f5c22c849910f20cac1dc8eab29ae13dc08a92a72b4a13943a386930dce4c342f08bb9177a274c52080ef16b513de0188c83084e2f8c0be8b490a8a4f7418c8fd709320f7c27b8375175a2e348518eb5119e07dcb3344f79692109c9ee896500621be40828a2307be333c6418be302fa151418c8fd708b2126419583b9198a570c80b94f11f4e38fc7d08ecd1f7e2442255c87907721d843fe8f490f1a21c4255971b0ada151c41c88a700265bc40e784f694470f7c18c85b31f2641543be887107be21e457595df24f100c65a48319084e3f5c641854509322f8c0be8031175a235c5c693dd12063d12018cc8316921e3c4b28ef107060ddc1ba8813084e2f8c0be854527ba0c647eb849910f21db47ba95df0062331453940319792331456796f1144600c27baca3522ce26cc51e8a4512da2fe44aa88cf1f561ec414387792ccd3bc61c1837706ea11641ef8879063216cc7c98ef1146a502cae88a429de3577cb788af9217601dc5b48a2396765a845bc84a71de12596641842717c605f45a4854527ba0c647eb849907be259401380a111ae234c4678903122623a44798a231b6a2d2c7a28ccd0706032459885b702b201c4500884a9e8b07dc10b4db595aa41549094a239692320c2a2842717c605f418c8fd709320f7c9ee8965004e234c47488d71206233c05080b70c5e16cc6c280c907062e340fb821703f61e8c4f3966715c9259619f8343070600a40fb921311ae2d2c6da44998932280c048808f07be109c23144998932282c4b28a2b14463d145c68f6f841e265c3b683b10626181cac44a2392ca28ac24c8a0b144e288c4fd8a270932282c4b28a2b1b921e3c3d18a1b1ede3dce5c6820f0ed61c627b7c3791de627ca511c3df130e285c5dd8e61142621c45114f45915246644cb89fb0c0e0de44f94f398c32212a4b2c04f009601ac036804d00d22594a488e91969e281a4d6c7632339259624c8a0b07be0c644d68a131b9222043c7862f12ca285c5bd88530ba2023c049838713e617ec6d5ce91141d2dee05b8343041e431a4b2c3df135a22043178dc90f1e12645058a13109a25941c389f3143a1814ba394cd16f6413a4b2cdc90f1e25924d6cdc90f1e35dc31a8a17135a25941c28a03144e0244036806b00d2013c0258093009a0dec4fd8a070eaa1d5c6d58a24935b25941bd8385070e27ec50189f30ed20c4c45681a316522a3a4b2d05b171912666bb86450c76285c5098499145616cc03b808f12ca27cc3b296e71dea27ec64d8a0292cb16cc03b8db32dce27ea24cc63b1426191450b83df0632304c4f984990b3e16dc507833f22920dec4fd449986320f7c31d8dc90f1e2134509884b093202f41a1820f0dfa286c50e8f450e3d126618c884b1b9201ac034804b093223dc487815914024f3a24cc319109626b44b2804d07be24040fd8ccd19320dec50189fb1e722304379909709313ce637586f10933286c3ab8a1e83f71bf40fd4497892e1262762c30b115a07ac3ee848d22f24a4274cc5cd0b8e0b52747c75b24b539f63b1925a9c0f160c34186b299c335446704dbf913245dc06e8bfe9b6b240c10b4d5f848e09ca699d3c328560db2658c2c50332019a652d71d14ee5c946584c0d9566293c5428ae901e2254c57b8be7a92e30ea5d8d09315ed2ea683597a70d222d7eb6c8af694632e8c8cd8a310d0a53648498aee94632bcc3428afe935f292c5578a81292e2b924cece7d1591124e68a8c0d225a124c7ba90011d8906c68f381b08fdb036c16a412d825a41e2297c77d0a5e050a37dc5f91aaa1bea19ac5f9212217c40e183348bcb165433290a081d703bc0758b428b37227c1d3840b090e123c0db90cb03dd04d64f08c7905ca590208ac3a1198902fe09a9213017e2c7c4368fbb022a2a04bb78135017e2c7c74c8d011f0621b47dd859b2bd218c4342921300f65ddcab695a08b3704d405f8b1f1d323404444436392a6039c93e40bf817e57a409a921306c63e34061859b150217949098379062e030c846459b817e57a409a921306c63e340618879162e4ec43f096a10b36381a2f2c87502863eea1b1c0bf2bd204d49d88e990fc204541b18dbf045e17947b787ed10ea3eec468c5a12e291fb69098a8106fa48a4b1245e59d320d8c1d3922a86c7) (ReplayFast.packedGroup 6 0xf7c4408dc90a8a126418c88e511d623cc46382ab1fae0f2421d861902b102e618c83df068622040c38dc90a8a009c66680310932212c16c8387017227ac58590ed293d0b6618c884b1b9204143b883df068622040c3854501ee009c66681fb0062126419582d91616276c8b193af05563f5c00983c9160a028437986f11186231447c88eb1226280427bc77d01910b661ef8881030e37242a2802709320c6484d9097118e235c47c88eb1226380c145863b09ed03de18c83df0686009c66681fb0062126458e89e71b9222041c38545030e03dc0828b0918fe1dc446388d7119e23ac4898e030b6e02f473740f783f60f7c6668031163a0e1c525837b150232645578319068621e444081870c5e02dc01380f7270e2b5479a85b715ca0f7c01881fb1f1a37243c78a1d0e2e2b0c9bd82d91c3a321c0738b111412091c438963a85b30f7c440862f1b9215140fd89e709320c6433f86970c5a053443883c5279e494458b40f78ba217ec302930301ed07ee018849907be0c646e488811cc2407c2a28f830b66258c30a864103f633341a18027016e231c46b88eb1226380c1c381171d463dd44a98ae683f7258c1ef8e61203e22046e485450932190401488d712260b6430c8903063207ec425496392c60ee419588790062204c57a887125e13e0e24c80311f6a269456b9183120a23cc69e8f8307be22046e483191f763e9c1a14fb59f06258e6e487a3203e0f7c73088811f6a3eec0be93cf05b207dc4b1890e9f7700a46e487a307be22042a2901f1cc2126418c88c711ae31b447c89031226212c10b82d9015a07dca0944f79a7a0f7c4408dc9063216dc05e884b02b206b427b4fb587be22046e48545203e398424c8319199a0d0c1c38027030e231c46b88f911d6244c7018fa78b6e02f442584f7140310e421d8a012d4d13de9ee8be309ee28027c1c3df006222046e48545203e398424c83190c2a1df43209349130a272c46388d711a623ac4898ef1199a0d0c1c38e029de30f7c44086411b92151424c83191de23e0a7c9d05d27b93e36579877d15a90b661ef8319078a4f3c16c905c9f0731b44254f758c5e42e49a44ed38f462b3a5c6cdc90b661e841ef8ccf11021514357849906322eb45c68e6912965ae44808ed3000a085a769c54509320f7c18c8ed31de2212a769c6f70f423b4a7b9cacf0c762bb27b7c6e715bd2d0e4f589a516851fce4f589a515ea2a0c5898f2302a6055476a81190f3e1fca7a2c769233905a601889a513d612649ee8be3050a05440b44f398ed20c4c1cb827a9da73c8c3bc8ed29de3186479881f7279d3b4e76a83c89cdf43b44254c7fa1361eac5844c6d856a4a140fd4b55899a3e2a255d61716a904761d88e508063047401888ab09562d4e3018d2680632d4c255811d0c0600c45578dc90f461e3c5548f7306ea39425a9c4ab023a00c45a98c6d02562aa2636c11d09562e440188b5315560f7c18c86e71096229c301832b0eda577c8cc8f2d0e922a8c19f85a7016e413c5524b53823a40f4255412b8c062e3a08ec4ab00620f7c08e812b154e22a47b78ccd0eda46646368b52825704746e4878f02561d9c63f820f0e3131fe08e812b07be22043178dc90f1e12ac0188319199a0d0c05b8c7f0ece0dd45f9832b0baa174426686071cde1d245518a9f1ef61a245558e7f89ca262a737c76711520c4c7c54c7f823a04ac1ef83190686009c37c88811b9215147388bbb102600c424c91631fae10dc63f8871155a3ed453f4c7f954a3ed453b412b87be22043178dc90a8a1e3c7388bbb023a204c255803109320c64082877118fe2aa457689951152458c15a8fd7068610dc05b8a7b0baa04ac5d94c7f9b9204143b883df110215147388bbb023a12ac0188499213630744c68aa511ae231c454891311d63dbc2d983df063233341a18e0306f2466453b4c1d9b922596438810490b30de467b411d87be047437c93e126ca2bfc5dd885889ef01c40ac411d90f20f7c4408031023a2a9c55789651cdd04761ef8879110237242a2878f095616cc24c8319023a13dc57d899115f22bfc80f8abb0ed6120c38c8add041e0d0c0c38693129513de08e83df10f212ac5dd84f70ed6120c946887109560f7c43c88810c5e2eec60e876b09064a3418c8dc90f1e2dec2e8860727321c641078ccd06f239fa60ec4ab10f20f7c5dd839b183a2bcc588876b09064c0c57292f910e2262c58b4c1d87be2eec2558e61183a54c45774c1d90f21dac241928d10e22b04aa38ae289ef0f7c5dd8c1c823b0f7c25584f71776047460ecaed144721c49b2411d87be37243c7875d0e32083c666811d242658c41bc8a80823b12ac1ef8dc90f1e1d7438c820f199a0dd480283190686009c440864b0a8a16cc24c8e61203e4094463890511d6380c1bc811d0eba2de42659245048e50845f08a7089ef37243c783df15f21d7438c8cc9041e290c66683792dce29e2255c3df095601dc27b8a23183a31fc7c98ed315fe3984aa44ed391522be47da8d2f14f20eccafb4c7f89561be451183df10f231fa60eca2309ee12ac1ef8879159a307437c8c7f90e256ea60ec3df1b921e3c03b8acf0eba1c641078ccd06ea34bc4548c1c944713dcb0f84aa89ef12ac018887906560ee49c88aa100ee0f7c18c84f7155e2596730958089ef229c76d93f706ea)) (q (ReplayFast.packedGroup 6 0x126418c88c711a6235c47c8901122612a4636884b000613ac002800703ee0f0c1e4843b02b100160528dc9056a0f7c4408545093200a446b891311a6240446388f90632085c667828b015a056403881ad1f25000e001806f000a275c10b8bbb199e5aea254c0a5005237241ef88810a8a0ad424c88c711f2233c154811706321abc45681eb18da212c60a842127ba2f8c0fb80ad0c32252c0ac806f1e7912465bd904e88730ad40148ccf0dfa0a2c42589130b5616a446242a983f6279c2758af3006237241ef80a505521be451142a995e61e3c1078b09143a1c6208bc1fb0062045c58e8c131495045e1ef8117055210e42488bbb13ae13aa248cc13148110e60188dc90f1e02941078e7d0e323072154c031022e0f7c44080a5041e29347518b010c2a39f47388313055212a454142a9814a00a46e483df1102151415a8499118e23e47058fbd10b105a61cb8d5e822f00c427b8a4d087205a408b8a8306f20aa208bc8ad072e045a154c4f7006229341ef8319067e030c8418e6b13d610e40b486af014a00a424c8a831c1610dc9ee81f705521a5c442849111a6252c48088c10c32085c375884a89230f7c18c8499006202940b4843909ee29347359083067e030c56b8a831c1610dc9ee81f705521a5c442862f016e14cc31f849111ee447c0ac449193d600a448088c1042e124437c90fc8d2f0c4c4f588ad041e1e3c8ce804904ea384c0d086970f5a1c6458546978052231c4698c6d11f2230442585ad02b113de21c816907be220434b8e6909ed1a5e4568375022e4faa27bc3190932029401483df110237242a28c6d10960ad446b89130d5e0cfc2db894b09d6186400289cb171a0a2a21cc4f7087113ae0528dc9056a0f7c44085450052126434b44398e820294014803109320f7c18c89eb1cfa2bd43b4876316162b14589821304223c84373884b19d23cc476a890f11a60a2c3208ce482d322b42c9843909ee00c44f5855b010a0294014849907be3724440878f0a8a0ad42758af50c823b940b48b1910020c4c41f44f7814a00a4018849907be37244408545056a13ac27b89b314821a5e3208ef111a513de3a08d2489d73a3c4b244398b26021445680a5041e00c41ef83b909d63724440878f0c5e2ca441c83110ffe15dc2b88575020a538c21c871f00ce132471284f70c5a358405985f489ef0f7c43c8c1324f113ae0188593010a22b4052849907be0c642758a831c1610dc0a693dd03ee0aa427b831318be210c420878f0ffe4c544428b190c5e18b43f944f7949a19fc34e86a115ea359c57344eb841e13aa21cc593115a10e4594871f0622133490a94e300cd13ae18984a9872e562221cc7cb0fae4854a71418783d602e43ee411786262a3c24681e5002e03de0248cd88173164c59488411c1e45e401140a586320f7c1a18027199a07ec24c8dc9110215140c380b90df2029408b88c722c623e447580f7070e212c3bc83c3079206b405084f702b103de24c81fb07be22046e4854506320d0c01380b90df2061c08b9163014a00c407b8a83109610dc21c40f7863200c4052849903f60f7c4408dc90a8a0d0c01380b90df2061c08b916320d21c8407b8ccd06ea13ac55884a90cea4202275c03113d612640fd83df110237242a283190686009c05c86f9030e045c8b188cf014a03dc6668375084e4f745f18ba1050e028458986750ed222ec5b48491248912a6089835907be22046e4854506320d0c01381870932045c5ac891f0716333221cc77927b9045e18c83df068622040c38dc9199a0aac7eb83c9035a028408b863b2b66056447b890d087210dc213838a88730c641ef83431102061c6e482ab079202847eb81ad022e18ec0ac88f52b6619142d984210f42029407b8ccd093221e464c837b025210e4524887124f110e62d9842110f20ee42548439230e4ef44e1938100263f445518f95284912a632285b3084221e457e89d700263f4433192351f2a4ff2094c37b0951045e18c83df0686372415583c9014205347eb81ad08421e8405c8881030e1e3c07b80b7199a21e408b8c9906f60e1c06488e511e6056430a8bbb025212a653c8a6f0b764faa094c129147a2a84b78843986260b6645681a282531da41dc87190e2e087426597ad01f600fc5218a491472200445684a8822f0c641ef83431b920aac1e480a11fae22040c38ccd00622b5c21b8427022e0324473891f0715045e07b8dc90f1e02e401887a116320c647eb8427156210dc541843907be0d0c15583c9014205340d680a5016e33341ba84990226012479c87690026087438b8cd91626132c42586f30de22d0cbd6855b007e005a052c0b906320f7c1a18881030e372407b8ccd03f600c424c85b7014a045c3d082ab1fae0f240d6861902b223dc47480c9070e1a5c58c4117814a16dc37c81870c5e15143c780b7004e0dd4463916311d61dc40648113070e0de41c18ad715062ac418987690baa174426584cd00921d5c66c827b209a089c10e88ad00ce3a8c308816302125eb205cc31907be0d0c44081870c5e37242a280f7016e009c6668031093204143b880b90b6e029416c80c9070e0de408b89eb16162b5c541909b0026235c589891311860f149e7828b1dca002c0fe84eb0c2a3a8c85c812889d71fe4467884511c213ac39648c38c321a5e4388af485b3) (ReplayFast.packedGroup 6 0x1b4025804f011e04d451242e5942e1a249ff41358d26281a048c06900d60134036804b009e023c21c8a2b026a0eac1cf89f713f60c5c0488a2f016a224ca488a0b00ee284c4358e632af1024621c8a2b026a0eac4fb8375012216da09ac091087228ac09a82e508cb224c2fc8db685cb04d450b808f087228ac5058077142618c47ec4135826a10e4515806900d60134036804b009e023c512889d114e17f45178a271ca2424ca484135887228ac034806b009a01b4025804f011e388c5f88a072922282c03b8a131e6e396c50b4091887228ac034806b009a01b4025804f011e28940488a2f026a17f46eb89972922424c5134135812228bc21c8a2b076204d4513876d115252d472a8049014904d621c8a2b00d201ac026806d0096013c0478a252126286c2968e50812310e451583b100da01ac034804f0096013405a889310da2f1ca488a0b142617f45038f37142d023e21c8a2b0eca023c517813513ee2f142968439145604d44fb8ca1144e1d945e2809100da01ac034804f0096013430486032f22281ca488751095104d621c8a2b0eca04d44fd839f2b92091c23c84650c1222ac45380491a220b9493b4465887228ac09a89fb2b92023c2968a2e826b023c517843914561d9409a8a03076211945fa852d226511960478a2f087228ac5058465142621d401889fe88cb024450781351406023c517843914561d94049863b191e27cc77a9073142d04d60478135145d02460478a2f087228ac3b28091142e17f4ae48bc513ee119450581f117ea1d242db4465887228ac0488a170bfa57244fd8765178a27dc0478a2f08ca18ec5098c2310ea039c5fb8e31194e280a232c43914561d940488a170bfa2f144fb808f145e2fdc6418a028123023c517843914561abc2968439145602444bc8a028123023c517843914561d9404895c9178a27ec4fb813586ee1522048c4590d5e28bc21c8a2b0bf2282c0b4901513ed023e21c8a2b028e02443b282b522ba04d40478a0a826b280c50b843914561d940f8888913e6283c024973d026a27ea172c2e513c1023e21c8a2b01221d9415a8a17011e024c6d584391456051c513806d00d601a4027804b009a02d4a488a07097a1d448374091887228ac048808f06ea0ec41cf8a0313f610b4232490d8f8e2f3c66e48f786261f1c6248bcf189a1c6247ac66520cd23863028c64918735442ea84cd21560d523f9c0d924e512662b98a8e8873214c21c8a17011e024c6d5849914060e144fb837f13f60e244f9806d00d601a4027804b009a406c1238a25109e1d3450346f384521bf224cc8c30872285c24c8a2f1d921a144368a12893312644fb837b13f60e1c4f98439142e0dd43f986890de6283c505914b0c8a35dc4ff47f388724ffa379c67f0d12401a24cc31306ea12644f9838113f61bcc50f87630f97012463c46f386ea10e424c89f3070227ec3e58a2f142e2134036806b00d2013c025804d0de618d45098e7d245633bca4846f388721bca3e5c313264a102c4518c55091e11249474499940e1f2c931884f0ea6126450d822928ed1f2e5038063109e12663a0875314361f5c8534439893227ec1bd838106fe27dc4f98a0303d6230c18988ad0b7610e41e8926308160fd42ca8a2f26b21b840e2887f2c6a115a24cc09101261f2c4f98389140612644708a270fe6207a473c7691891126624c8a2711c30c4c5038049109e1d043a68c7b143d12663f984988f971f2c461ca270fe6213a24cc7e1011a024c3f38a1f048e12623f9c755140d1f2e1ba87cb13ee0e145018313115a16ec5478ced030d1f2e7488a1b19da48aa3d8c0db1c2e089493546fd88164cba379cfd9142d1a5e2798e3a8b6f280c2a4c3e92b5d14b650b93ff1fb21a2403c8a0e8a1f08bc83d44f78f6a3fec3fe88710f1a15242968f4889d71e8c67944a9940e180ca5844998e7e143c50344918e7e4a1c1b7443b81f65eb221cc3a50fb90e2e1d18be486030c3403342b5913a218a154c7170e32133410e8227212a019a103c70710fe083c1e8930883f70874113974a83ef0ed406d90b32342487c2e9893b2ae906b63b5922a82d3328408bc8b52d6d02961d888a906261db45ea8ddf04f6081c18040078fae1f2ca0d4005800e34f40024007822e0f7c0188003110237243c780a506320ee4002864b02fa39a432083c5279e0dd41c38b2b070a2a9421081f714722a844e18aa70c0a3c54551843909224f02002c0031b920f7c4408545014a0ad401484990632231c63688f9109605a421d8427138613ac002800728f505a61ef8881014a4f745f181f702d1045e01880031b920f7c4408545014a0ad401481fb09320c64558842727ba2f8c0fb817d11ae255408b884b02d318640024117856a1bf43bc87b0815b18142ff945c8007000c08b80a507be2204056816927ba07dc6e483df1102151405282b500521264469803113d60c646368ef1000a212a0b4c0a5005237241ef88810a8a0ad424c8117000602b4463892311d6044c22c8319086e31b41c5833f109616dca5e40ad806207ec58e83df10f20c6419583b902ea192c0be8e6916020f141ba88ad03d61084a0a4003822e1164052820f00620f7c18c88810552000c325864102fa39a41e28421062604a416c8aeb1cfa05a4037d689109d000e6e483df1102151405282b50052))) (q (q (ReplayFast.packedGroup 6 0x2be2632caeb2e7a2a9262fc379062e447c644888113c610f411b835c98a3181c51d8a4312da18d42d389271ce2322478d8f6896672bbc55c8b3309ca3a6c520496592ca2ada626c96f153d0f9e1f396449857296c2d38a5c984739145684c1d9ede2b825fbcd3516092f9645d88ce97ab28f456490af15692ede584814716192ea607891e312a629725c6ca3d23c629625c1c32d187114b62968c8696f7236c4674b6394b629743498a5695231db41d58a9096b72ba44c78a5a96b32b8457795b7148d2d0e20284868a5b2ea43664035806a14b2025c04b16852d0602591629517012c75c4493806a124a004c03500960022075c035009603aa156c04b055928de0258a36945f012c01a8a8a8fd700d402587ea823300d402581189457012c01a9246830b00d402581849453012cb49432d806a012c19648558096215225ac04b006a12d2513c04b1d99289601a804b2ded12e601a804b0971288e01a804b2185139e01a804b09cd287e025803527dd242e025890a82ef00d40258176943b012c9fc4a1b806a012c8444a17809600d4b2e4a1380965ae2507c03519cd1b1e02586c6941700d402595b8940f00d476148bf809622fa501c04b20f925ce0258972940300d40258b8287e7012c1f949f7809652024fac03500963b524f9c03521d927be01a804b224d27ae025903293cf00d479849e3806a45c24f0c04b2049277e01a8f3c93b700d47c449d7806a012c7e849d3809600d4772494b8096252a4e7c0351451272e01a8e9e918b00d4462400d806a003245ec0351179271e01a804b1e25230601a88c0917700d445d49c3806a012c5a048df806a012c46f48db809600d446d48c78096231a46bc04b11ad014e025805291a7012c46949bf80962d62467c04b119d22e601a88b8927300d402589389377012c5b149b7ae7a28ca4d9d47d154d25e6018805092cb2a7cb9e8a3a92c71d9c3eb936e92b3379c43e4329806a0ca24aac10510f9043e1b7810f06d524ee49d85ce92a3485485c493b98561342491d21315ca432457f490fa7ea2a6a2a4ca9b16262c2c54186e7198d14360f081010289056e0e28f2a8247034c0ad819e806f3e2c44c83111bf500d62a489df006a276c3af8036806b048c4f380351aa627aa091c54913be1d8c0918037806a27ac01b89b31826214c5a289b6824700d44f589f313b500ee1898763196900de01a89eb13ee00d44f5854913be1d8c4e38853109e0dd43a989db006e270c1c2922b136d00de2a489df0ec600d44f5803713760dec4db80398452254201bc763048e0044b6e92a5262900d64e38039006e273c01a803b121e1a4434489d313ae513c257850d0072180c09187410ea22fd4b8189db138627bc154878f12b1243e01b890f139d048e01b89cf007215244ef89e71722255201cc037139e248c4e5403792c624ec4d9854913be00e401a80372d6e1d94b7389b71e5a1d2409189ca92c715244ef803917f924ee2a489df2c4200e64b1814713ce00e44ed89c70ea224ea4b1c96313ae00e44ed89650bf2271c4f789cb0c8a15244ef8c8113ce22a465089c3202a26da4b2c03913de15244ef896513ce22a465089c3136e25e44e9887101bd25e64b18cbf13ad25964b1854913be204c4bc88b4927724ec4b1c03913b6229c44e88ab0bfa279c4f789c30f4625662a489df230a2d244db40398a92277c3c389bb12b20dd44b18959074e270c1ba8039006e57ca4acc039006e25644e98875137e25948f089ba92cb15244ef875d17e625646d889d292b315244ef90030bfa275c3ae8bc913662fcc4e586310b4215244ef8f430b7a26dc2578d1c8a9325644fa8549139e25944f089590e823cb44e58035006e218c43083750c0226ccbc58123136d25662a489cf12ca278439080390076470c37786e713c6276c4ac872b0fc21f9c4f387671dee5bfc41d49ff8d424b1a4fdc39d18a127ce5a789c6826f08a41d183130ed2463413d827313e64b4ca0b9551009204dc5cf49f38ed208a42048b7693c327cc4f589e113e6213c4f549f793ce36a44e349f393ee276c01c803b13e6303a4fbc549139e1c8405a89ef13ee26dcbc482291e02505c03c8d2c93ef15244e780b513de1dac39089f7139601dc4e9863b13f6270c5fb88a913ae279c3428d47138d27ee05a8c8313dd27de3b585f917e62fe41ba8eb493eb276c4f9c747138d16de02586351c6a220430f8621056e14e40bd91628a9316dc2a449e18e9a271a2dbc5b712cb27ac70289c68b6f16dc3908039007625544b289e70fce1cac3a589c692cb2edc03b49639d6a26da4aac9d70d12243e01b803b0bc116de01c803b0e8216dc487493b9d96275a2dbc5b713d61d9c4f38741007200ec89e49238bb2454a487cc0f13b516de390884d24b615264e985a7206914b619092b88a3f091c94183911c81126e3f88bc109361dfa254d79514bd10e6579814715e90b968c3863b15b629dc520837d194904d602880312741024e6f285671081024649e851e811f09e413d8241247102360188c3b00db58548c38b4b1ee501ae22795fa80d31c6c2538b74809f27d453d404d8c9a3aba012c04b004a00d45ad404b940e04d450984391456023c03b82e5289e12bc0488a0f00d201ac026806d0096013c512808d0126139428542e581220b9450741358122283c034806b009a) (ReplayFast.packedGroup 6 0x1f7e05d8acb09e258e4520876d278e4664796886114ee2b6c3018c6489e313c452e87df028e22a47f78af68fbf02ec565821915da2bcc3ef8af7113a224c44f8aeb15b63aac5528d4b148207c455c910715dd25ae10c909315d913c605d8acb04322bb41d5896b1126105c2fc8af709e22bca4b5cba701762b2c1d5896b0eda2a444548cc515d62a94755976692d72e9c1d580bb159608645768af31902180c44e896a99032bcc55c8aeb1763162c75586b2974f02ec5658ab9075608645768bf108f2377c56d8aef220e2bca05dc21915da02ec5208c81157212f45d88ba70b665da49748601259132065d38af719022bcc4548aa519862bbc6508c8314b9330e6408af311522a943b68ba715ee2ec405d8a411572320c52e947f15b63aac6984c81974e2bdc10c8aed19022ae25d3cbb115d602ec520821915da213421c8ab9097a2e9c577977325912e9e10c8aed174e2b6c3008dbd1a8e136470d4bb1817629043048bb1113a43925d8c0bb1482577c5798609076a0864576896b95ee13c6849913315dd0306aef8af30c1208645769539230a22745d88aee817734b452e83ab01762bdc0608aeb113a0ad44329103256103066968a5d01762bdc4268439018213c44b54b2795b62bc6b9e8a76818302ec57b884d087208645768aef1572571c4358af081772ae46968a5d04322bb44c68cc315e64f1c6ef8ca1154a229c5778aeb1bc61ebc3a386e71e1e076425e878b173a17142de80bb0182168c46788bb11b61fec1198b26998708645768cc310f216ccb75821915da17f469a8ada998734b452e821915da141c8c28af319862bba696c0c304322bb46a18ab88fbf08645768dad15e508663ef887310ba08645528efb11522bcc4558aeb113e2b2c57b91b715e11f7e77d8219154a34b46d18433874e22a444f876b0452437c02491d504f639241868d1d214e1f7c2194da39df6086455288ab1d56227c42e96f115d622a4bb04d2d80a23bec10c8aa5113e22ac42e96f115ee35dc52e485d8ed608645528e1d10b933d626c92a090bb3bec10c8aa511562bac4548cf50bf24a3442e8cc90092290452e96d31a5a0144631887314ee5c94b1d83791ff134b677d8219154a227c0188af699eb086408e8aa498d3422c1148f010cfa012409e8da2988318045fc4a8d9692297244acd2d282d19f6114876b075609dc13d82e121d641dc67a867c8433086488c8a5c8433225410c8af7151a10643048c3fade2320a546c89515962ae43b5821915ee116477d8a4100922a341c19015131e2bac53b88a7073e2bccbc78adb276a55ec0288d1f2c822bbc3f39354912b2ae43b5821915ee11647798a41112a0e7c5fc8db117e6180c52e8adb15d63aac1f4893108425ebc4398af11c1a39fc57748959de6012410c8af7112a29746f3911c912b290453b91e318d22b6a10cc219016a1dac11495ad15e23c041d58adb028e213421c8efb1572434c57788951bce5e4210cc0b51e722bbc77d889d15b62974575821903e238547bd845914ee5c7418b8377187e1364620929c84331d7477d889d15d6051c22c8a412e7a29dc61a8b3b073e091c2ba804904313ce642684390fce2b6c77d889d1d56500455c4efb9caa2a9477d8359085a56fc79c80b52f165c946538a5c9e7b29048f1898f15b63cb45464f399caa2a9457b8efb2b7e2904216978b2b3e297279ac22f1c993cc646f890904713caeb7d871889ef1d6c27b4f13a9e613340404ef9979e5e6277bcbcf25d900de3e388a314321d6c5e7890d006d3bd63e6889894570a141408a2a9de30a1c45d4ee5a40606dc0da836c9dab1bf4133859a9d9b227c7674ecb81e22dbc77c4ec9ae2641e25edc573243112fe25f8241048a411400b91e716fd26ae00b844b1fc226ac0698199052a0f3a4d5c9ab20c22f6c27c4e7d9872503473e90569d87180c4538c289d735c3c83c43358aa6414419a4eb58c961ad2757c607075a1fb2751c147112650da74fc6a92e1939f616888be912f036c6fd88971cf93a460328f7e9d1f086c6564e7d87524ada737c07d0ba139ae04380832c6531b66368a449a0b28fc5518d05156d334e5768cd314f539a652f89b7936e295272dc34d0ba9391614389f4936f29444db8a5a945328a44e14e4194761d449094e3b81b60ea490d4e2581ce0d923e4c4cd0f91066e2f7819b20c1387677980491caa379c8ea911c9c1f218445380a88587372488e429385860a4a701c2412cdd37be03096b3057e2dda6f3c229230a0eac68e85cb06a50b5606d83930bf60b526e4c7691b630e449154dabae024cc26b0c0dd2a22019a6afcbc30e2d354ea14871c9a23313c98a9195002d1566266855899cf03640cf40eb850a0a1c075455f8dde1f9c391855f1ba9338e05f8ce28f931f2438f438b84360e2a672c18912951456303851494ff2c64532837b14fd338e9448b1893af47bc1b749d38f421e7c467418193ae21bc54d86af18c22bd44d287811eaa1e1456287970a3614640c083251a8e18dc30d89d30795275e3578c610dea1bdc562818195ea204c58080750b1637bc590940d1fda26944378a9b13ea32d428c8ce30c6e3fac42485af0d6e22f40c089d70789338e46789d311760c9c1e54cb58c4e188c4f3863711a5329649e83e300a531fea6a85ee83a3075c0e88c7b99c6233a636caa92e7a)) (q (ReplayFast.packedGroup 6 0xbdc21c8cc9149e038c5748a8501e23874535885910ea2a723c3c2dd05ee038c399d3c70d17345c58f443981c61d9c3ae8d63163d0bdeb988bf485bb375c16e911914d50b7656380e300ee3ddc8e68b1f260e2c0c43a844f15b2116408e860d02265b9c0288319158e038c5748f970eba1be44d48a85278a32747b884d90c86191c39d8eed0d72249c11787e1139e2a2c17b827f05b9038e071876717a22c0c97e93c7149e2acc21c868b073e2fcc03b96f12e651a2e5e88e0f0bf201dc144443981c61d9c5e893c725fa44643c38e0f0bf22d5c43a828881c72b1c58f843901c60f943ae878721be1ccc43a87df0d162d5a3efcac7163e10e407183e50f0e1ccc43a93c500a21d7486f804915b22ff421983b1149e2a145358379221a25fc7534733958e2c7c21c80e30d190f96581807707c91a3658183e5ade253646a340e38872062c2fe80e30eba5a445ba820f17f23c046e740e38316293c02485fd08722b6458a8077017616845fc811d01c62a14b0d8ab30e9229ac18b8b7d10960f946a48ca701d222e221cc5f9023a17e4a9b876b17e60e7c21c818b17e61a345bf9091021a02140da8ba5203248543998dc68d1b3cb436086a10d462bac00b9611166d10e60c58f2d009217e421c86c10d421a8c6c28f9f2e96005c9e684f92c26089c25f827488732fcc1cf909109b22dfc0738bf306ea2acc2fc8a852c3610e4b4893f3217225446538a6b2466353221ccb1f158e2c547a6874b1c020d7a001c43900064464254400380063aaa21cc4390d191c0e7ae88ce88731c0c21c842b1d563a2c072470388561c0c7e98703085619fc755868d1c3a1d7443a800e8d1b10e434647039d5612a4001c42b10ea000c028468da5ca4c0c849930501be3aaa215c42b1d551a2e6f38c68818b02f40628be4885710ac43c88b510ea01443468ca10d151a3643a80510d1610ac43c88b50eda01dc6b9868d10ea01444d98049223a21c4362c10523a11a362158879116a26cc43a805107b221c43b693a9000a333c2548ff725c910ae7558c3b0856377c345c031095113c646296c2885710ac27889b30a53474402844f189e22bfc3c9843915f913c659a87930d122b8c21cc8711d5510ae43a8eaa81270c4c3b180930e6d10a6557837f15010b961d2965a855b2aecb348afa847b161c45f421989de14a20eac39d01f60dba0e9c277057e09e2092c0bb1e190306346868f030902ee05d884d08720494565821915da21ac4a240bb824a02ecb7881d315de582457b821915da075457987a3024a02ecb7881d315de1d94565864f0c9a2634552823d14ba03048c28a4100f22b6c70a8ab90092376c3a88f971402348c40d820f0fc24214172423d954a0754579821915da2d2c57b41d583a62bbc3b2812501765bc457b82191942577c52e8a4103aa01e456d80490d8a397453b91e3154907560e98aef1942297409280bb2de2577c453876515ee57244cb8a771e7a2a920e9c12501765bc457b8acb04322bb48498af30eda229caef8cf91482297406181d315b601e44cb8869154a0e7c54641d39572049456580bb2de22bdc10c8aed21262bccaef8a41114e1db467c8d0f14b904960928a411ae61db457981f115de2ae410c8aed220e424c56d889315ed049611e87df15de04941d58ddf03a504963ef8aef047a04941cf919903a72fc45798a9115b5049610c8a5d15da2ae43ef8aef0e8e1b9c2788113017618bc4c68a7708522bcc2c58aeb15b604949c48daf095e074c05b85d483a70de418b89a70682075438182ac824b07642c58a7706f21d1c373811313ba05c49c48d6f0d720be40e981250d160092214ca7706f20864576823d157213c408980bb028e1db49e38af71e5a2a94324864b15b65c940ec8ca7085210ac0168d6f004a04923efc23d09e21d945fe96e71e5a2c9c552423d822608f452e83ab00921f7c4b58ca10eca4a0c1328c7905c659024b5c7df047a297455c80bb0c5e08645768aef0dce1d1c4b58cad041e38ac2ea496b95de08f452e811300920eac55c87df12d62b6c272821915da1d1c578876d2d9a01f48438b6c95e313c411e8a5d251a25ae10c8aed15de224c20b8b5e8fbf044c05d862f0fbe25ac56d8aeba2f63b246c2496b8fbe29dc27885d90d5e3aac6328b3325191f7e53b8113047a29741d58ab909e21d945f98adb2e4a1f7c57b886f113e0144a4b8aa48fbf08645768ca115e61d443b287a319561f8467a8736847b0864089832b12d62bbcb738a770eca1f7c56d84f115e22a941d880491e6a08f24b5c7df15b625ac5798a9184322bb48838ab892d71f7c56d821915da13c40a388a915ee2a948f183e914ee24c41cf842115720dac3a384e5210d1f7e27886af017618bc44985f91b0a2bdc05b87df15de25ac57988a9154a3a5c546c98f14ed1f7eae4913314ee0ec44c78aa489e308645768aeb0c0613c4453889d11562bcc57b8aa50f46424c5779185151913c6301821910ca21841d8839f07561db45528a7714ba022418b8b6f15b502ee10c8aed01762b2c55c87df15e62a443b28aef09e22bac0448ba689e32a443b28aef01762b2c2788ab904322bb43ef8af319022a941d88bf1174d320605d8acb09e258e45208ab90fbe5d925d3d10715b52a4605d8acb09e258e45208f2d10c2218c56d860307620e7c5758af11549) (ReplayFast.packedGroup 6 0xf9403580a904aa21b405d852d0b4e375c56f452d80d602a412a8dd700d6227443680bb157a2b7c866828997fa2c1212ac2551dba43dc782874121ea102c1d3886b22061be455b8f6d2a5a2b2212ac89d16a621b4028889d04aa296418c82891c2a0f962fe8d26851321ac719425590d633440a382551492292c4ae8e41205d095643680bb10d6227412a8a5715820c642d08bfd04cb2e8455f425590da02ec2d0814710d612f481586f901a3095453240a990da014444e80a901a25e2c55441798a36145c0bc40d190d62ab40a380bb155e1be40689699154105e61408be481a322744358aad0dd21be40a380890c062a8c61485a7198e29ba054ccd1028e2abc54f886b155a02a406887510f221ba463e8aa10cce180c83a40d180a2295418c8a39155203448c98aa1018605e415a83751e0d05e63b58aa881a32274b8186670c06226438785ce8153334451c83d11bee02a455480d1154205c63b5970281a32aa40288a5506322274aa08cb88153051c5578a9f0df21d443c886e918fa3344550906d0c0617440cc89b91379029631e85bf02f21882035c17100d6029400982891629029656380a915b2029457482650176168403580d12dce14b458a40a5814a099456380a925fa062c1f24289814a099456380a915b2577c58194d91a624bf457440a581522b6413280bb0b420344b908a4f014a40ac53540a580d65b9c0358395158e02a456c8265017616840689721161a2c5437380a482e301acb73806b073e034413280bb158e02a456c8b0d162a4db43a390cf15d205c408189d682e303440b88a6b01522b64132868a82e301ac1cf826501a259cc0548ad901761684b908ac7161a5b9c58a80a58e8e3e8a035cac701520344035804902e2099414480a507cb1a3458f4265815203440c7c87101c905c60c7806b02e22a142fe826515ee21d402883e52c122aca1f2ca4f292e2ba2132ca4f0f0e2a120c7c06b02e22a140548ac700ee063c2fe87df15d1063e054807705120f949e38b1e80d705c456380a915b218243008ae9260e4cf40b886090c024c1c054844f15d22c0c0898a8501a22b64b908ac7161a26a40358b1f239a1d448398af710ea01441328cc701e627cc2e08eb11fe2239451b80c680d71d94054844f031e3d2426c806a831f02a456c80d101be5bc42de41718df6063c5428ac70e6629ac2838b1f02e22032399c0a915b201dc05d85a101a22c348ac8b148df703440548ad92e42293c3b086fb14d61ccc283880c8df702a456c80c30df520360548ad900ee02ec2d080d1161a2c543738ab3150a26a458f8f4d1096268c5c197448fbf02ecadb8a4e8ec31d848c28a6a8f0f56dc5744761950a293c399961b15661d8443a952900a11d8606880a915b21a2e52780c32e421a2a399cac7132e05c458f46fb81522b6403b868b972e02ea0b8c3b1015244cc43288ab07c902a6399868b015205c406887610bf22bac37d876d1c1d1bee19a86fa8ec31ccc0548171278e1db4ba68e0e8e6702a43998bd316051cce3998ae90bf21abc05493731d2d1cce3458b1501a22c3456387470bb24fb40b8804901521db40e9822f1821074e1cf85d9021e074c13b822d1e662e4a345c0a9278e5b9c0548b910ec205c470785f92a4502a606880a90d16120e3b2808909051a2e345860315d202a40b88a4f0eca4614ae48bf514d62a14b0d8c468d172ba40548171149e034458187650d162ff40248e0302de2a14078811504cb2a143b280511b124a820b7c3b10eca09940b7468b82e222d48cb952281531ccc345817101a23bfc2fc80891d2e02a2399c68b017603445868b1f162a1d0c7a689a908b22b1c77f8089160647345188d470c6e18cc73e468b81a22dc20b8c0d10c0e35ccb1c81f1158e1d043b6868b150a1ccc58188b508b207dc5358b71062e03445868b150dce3d3458f89a90176212c0b880d51c5a279c82b891905f90c5618a8b3e8d1707c458a8d730eda58e43038733116a1a2c6f48f25167e15cc879473383e235cc3b6874101a2062c5c244398ae60dbc16ec1c50b91045643a89530175038e4e786b881a3034477980e308720454068860320060b741cf8de72bad034621c96e70e66293c068887500a2038c57482dd1566525c542473388d20452068c73305ba038c5748ad908721d7408a8ab301a23c0c26c873b045e1e1c5428c0d22ae5e04535478781c62ba456c80d11e06136459d84388e670b7421c84212bce586a21cc11501c62c543c38733163610e45c7812b0c12113c406473381c61ccc71e81150fbe5cc415447df81c63bfa3c3c1150f0e180c5fc478781c61cce58a8ae9158e2b6403b90cf017510e607193ed158e4b7c58f411585ba038c5749307022a548c3998b1527da10e44398b1b073e262a21cc0e305ba0454a918a4f08724efc6d8956a8e671ccc16e81152242038c5278ac716064c1c43a93bf0d6a1ae4ab58d7523991cce16e811501c6548c21c96310176038c57485a725f5045621c8733150a0454b1880e31da11cce16e843901c62c0c5598ae9158e10b488c8a6b1ae6113c035920f09b22c548a0873a85bb038c16e8b151bae1cca16ec787150a1d7416e80bb01c62ba456393c71bae2c7c581868d199244ac52747878eba0b7405d80e315d20e6cb6e82472f390b7616e82f708721e1c58a963105ba)))) (q (q (q (ReplayFast.packedGroup 6 0x14be04f835e88d302ec31d80d106cf255443989f0809f0ad42d983670176385431d8eb3009e254c0788a4512ba4b221b3c87500a20d9c15a846914f643c4537446990ea01441b382b508d22aa451c8a9f12fa2a8c3d18751145d11a643a805106ce0ad418f91d10f4629145b78ade86cf034403d8a4b155e2a0471b8be715c90ad6068806d0b6631a20d9d6012c220f3a0c5c0bb0a5e01b2068c0e100da229c6ef406d81a201b45e980e081cb1684b9140d181a201b41b385b310f2063cb7380bb291e2d9c2d080c32e450346036836710f216cc07086091dae229c0c5818f2b9202ecbb586cd0c761a4c5fb406d81c201b44558db301c201b445583670b6621e406883b117fa219403b976b16ce17f405d86cd0c7606cc349973681a30d9c0368e5d01c102362a185bc80db0384046806d114e03448d785fd0a8e0ad2068c0e12bbe01b61b380d110f216cc8d986fb10f216cc03640d186ce298443c85b301a246cc3d196f510ea537c02840d181c2229c5288a552bbe28cc8d785fd0a8e296c5f380ba811b0d9c07080e50c12023423485b301a102361b388790b6614e404691b28a730384aef80e488d3229c97440e586ce16cc234854701c911a61b380e10b6617f44c184690c76039607280ba88d321e42d9961523650d9e43c85b301c21a2c05d863b0a7211a42fe8b8f1bae46cc1b380e11bae1a2c05d863b10e650b21b3cd8f06cd11a629c868b017603846eb84690a8d14e63b5853901c217f45fc453981c21ccc8d185388f0f2a7c9cd8aa28a731a2c05d863b0b4214e452b8a5b0d22345443e84af0f1e2de46438a628a7314e405d473391562eca345c0e11bae16cc43a805100ee1d7439988a727ee2f448cc868a8e6721d40708dd7281201444388879006259c2345c03114aa296c519949714a1151e30a853914aa296c5198ba914a114e629c9139147114e631d9139191e2a8a294c3ab2435130e6698ade89835ddc909432993ea0ca21cac9cd00a103862d980e1098202ec43a80770c8a0e5465093c728590e561ca80e1098202ec438887500a2191444083df22324dc2260c39501c219142d084c101c2191443e86850b42187c29c8881056e18840bd83950df214a42a3802b092a014c49984c31a8e3af48cf8b110b6e14045e0454781c2168497045298b420e5407086450b7a1d9c32291a4872b038429480bb072a4f1c34286451f32351cbb6452981c219144388954872b03843228529072a02ea294c5b3110201dc43a9409194227c21cac64512aa1dc4440887d056e1684342861f0c4214e40bd85291bb25b6c54f8ac307d2295c65083948a532af44ca8d4716810e5643c86450d0a37644c0976b153e2afc6a589eb14764bf455b417181860022070c0e102e20ad643880ba81c30e5407083b3056a3a2415a8afd15fe1e4c0b880bb10ea44649ec42b5856a16cc55d85290a8e59fa294c52915f5151e1ca88a901c20ecc76d42b581c20e5415a88a91d7d0ad62d9967f01c218041ca83b30b66400c15a40e1872a16cc3458a5f074e151c57f8171017601dc399972d10e22bf43c9878701c2400a3c3c54702e202ec2d988712cfd1d86b5b843301bd1cce0b880bb10e2151c4cf85b302e202ec03b83950d16297c1d3875d2006183403c8d8c8a8f0e543458a5f074e16cc681841f0a8d1a2e3458e8d14851a2e37d80ba872b0e5452f8aa70d161bee43a89788d1716cc7f14395a2320e5215ac07705690e562d983950a8f01dc05d8e5f0b4216cc5a3452995ba000c698439595f22a9c6508aff02e21e8c05d88750a510ad605d81718c76168455d8deb1a322be2054c0a906fa108c7e6806b028e16845618923016a3cdc58440a983b218c44af92950d6901060358147113a334405484590a5a05c402082b50cce180c2e785d1057340fc2a68d38856b014444e86af056a295c435886d158202eca8582b9157e1bbc8628c292a7a31ac3a0954b12a50ae644e96b6856b334415a8a5905720e5452d859f10da02ecbd286932dce298a1cac39510da02ea1cac89d0bfa219468085a10eca0e7ca80953a8573334415a889d10da3f1c05a95412f490ad644e82b52f16227461485fd2a7a0ae48818ac88573227461485fd10d64d8c44e953d220630a215ac89d10d621b405d805108b233441d588650bfa3854a6182b9063e212cbc582b51d963db215cca7505721a446979406856b292451e8a11148901060b8806b113a051c5338ac310d60ad456a83950bfa01021cac147242621b405d85a1162e2b943488d1b15020e54a9e87412f1a2c2425e86e91f450ad644e886d028e33443338603152e30a473641718a5a02a4035854710da01441e98319084e1164668889d0d5e05c405a8e150ed621ac15a8375295e5504a6190550786118451d8a49147e0a147cb81768a8f02a4296805107a60c64035889d0d161bec33386030a8e219237dc05107a60c6422c8cd1142a0144435886d01761bec9798319295e212c2d0861d14422b4a37dc86d01760c6422c8cd1113a1bec77086e908f229247658d688df71bec56487651a011bee3b28d01156e1d445718ab71eda45f2346c69301751a2e054852d00a20f4c18c806b10d6051c584886d162e02ec3748db501123b84572452d90de01aa1f2c95301ce275a054c06b10de02a212ac62f191d02a6035889d0152) (ReplayFast.packedGroup 6 0x262e6008e6e92ff0d342e8497583d618144b5c8f524c65272491c0bb12462bd24afcaed024a1d4c55c4945969e2bb2499c0bb15ea381455c49318e0e0cdc43f49239b522ae248cc3130fb9239605d8fc29187013c03548b991720f3a2b6c56d0a6122e6b08829c913b111c245489b874648aa432c21d0ebe46d2355c7fd107910be3c787d710fa38d4b6380d903ce18bc8c08a7686cf230c2e5871c86970c4c2438bd7233a06dc98a42518dce303c9868f30826b2fcc2fc97070ba60d2c38d412786ce28d4093825114f210bca1081351502051c65093c7150a294453781d90d6a18d405d887525ed04d6538825114f20d9c51a8127026a2a1440b8a6f03b210bca108be0826b204c1288a79026a29ec3d18a710ea238d465580bb10e202fa09aca71009e29cc0938de714a20d9c1288a79085e50846a388790c6a02ec43a8134885f094453c8367146a1aac5408147278e2a14537804f03b229cc0e7887514ee10bc61646ab84a2049c3b28813111229cc0278a850d56205c53746ab84a2049c3b28813111229cc0278a8514f20d9c51a8a7127b621b487c4251824e1d94020804f14e6180c5c88bf5230a2a045378a5111ca049c3b28041009e29cc5fa8603230a294453791450551049e45c812714f20104301898310f21aac08e8f0108d22942093ca7d024e4f1c4328a8114ea551c538412786ce28d444d86af284229bc0ec8a71024e051c5f08a80824f226c53a8a7d14e20d9c024812711722a1431a80bb2a8e2a043b6889d075639244388250913b2a141b38a3514de29441f4893110ea38c244dc1270c5e22e41b38aea824f1abc09393c7150229c443294211a8d21961d888b90bf221945f9412791362a1435788b906ce227400185f90a72049c528489d86ce227451a489b9172224c48c886d1135246645c88930d5e508445c8893287122766a58a6e90cb1db43b583b1178e1aaa1b3c8650c0e2464491885b113a29441b38a6f178e22a43b591330d5522764328eaf14f6036c48c892310b61d04303876d22662a0453e86e72342174c44b84af237a2a121b3c4591232248c42d88650c0e1dac3b6913314f62a045388a7d06ce29e444e8a851126441c53a49239ae6219248cd63910c923965a58a7a90cb29cc0278041076a2394432860114e2508453a8d31267229f245cc8b914e12396539804f150a051c540804114f229c42c588e521f210bc35948e594e6013c5388a85113e29bc4728a7b028e2a040208c0514f229cc2c58975284229d4a5c8f970d66190c32385df030923961da8a73009e2a1453888b90eba2f2453a886d009e010453c8a85028e2a0453b90f9221122e6539804f150a051c540804114f201dc87c92a28e5f1cbc2e8489d8df221e440986ab0f46204c3578a6f10f222d4b5b8a98912b13346704869a0922b5a42ec22917fe42aca3b482f8b26165445694a524c62f5c0db81e90b9252ca331c82f0cc62c4a417cafb1d5e01dc55f8ad115de013c3188685162a051c6a38b108cc7214c4178e3b15a22c54331804f16260dfc53e8229112920be57d8e3b15a221b4577955d0c621a144178b13028e510a417c63106fe335453e436786ce0102406c5bb0c1d1f7e5ff80d90ba51cce06b8b768c73145c31c861e8dff0ebc70846fb871e16542c98a8f07fd1a369bf8df88d170c4ca4d464983d6199c30288f5296e49842e84547890a20bc244453988d221e426b83e9009e36dc74b837501a214e4001912f15d514e602784d707d20344641862f15d6174405b8d5d067e29f453886ff14e903460688a3c8043192401044d792f2135c43a80ba89af11a40278aa109ae17e45518a9f155625bc55344d7953e135c0278aa1155611a443c876d1ae63a5c51c8a6f0a7218bc575800329522a8a29cc4690a7202ec43c8e97009e2a84537831708d22a9c54f84d70eda35cc51c8aab06561d244be854700062a8ca168e4d10e62d7411b8aad087e220480e89e28a8f21d40e74539809e2a84234887909ae1db474b8a6f155635cc51c8a9f12fa2a9c31a868518bd135e5578879009e2a845558469154e3d5c45a8a9f2a8e2a8c3b58f2c88d321e4036860306ce135c2348bf91ead135e1b38a6f062e01b4301832b10f2260c7ab8ef305121d2426b885d209e21d405b8c4a89af2ab45578aab0f262e8462c887c86cf01b40e68367160a180c4c195ce88d301b4218c60313050d9e036860313060d9c0e688792ed6022436688710d190d9e0e684d6856b022436641cd80da0734144c76b221e0aa20e6c06d0c062fe4779812b07d207346058a4a839b0fa40368ef30c062fe4728943f1ad2512c5be8a48831f073421884608317263c05b85d080db013c550807715a201b40278acb0ed6062c539977d17f1062e0278985065621e421689731c2a437cad140e18ed60cac02788a7171e577c8cc8bd11c5e2e34564406d809e2b4403b8aa107d221e49eb95df147a01b4068cc9514e501b6453921d1335013e02780e111563954070804f115616cc068964300da038487b8adf157a22ac05d869305110346070806d009e43dc068818b017618ec2d98e1523761e8c68c8ac28317013c2d9961f01c1013e03685b301c2013c2fe818b0176461403b418b8c76034415a8366809f013c0c582b50b66063a027c2b500da16cc070804f0c120eb4234913300ed)) (q (ReplayFast.packedGroup 6 0x6444dc886f00d621d4059916124323a0c3548015242a0a3c1fe822b079e35ec17440b3803a132c02f85f913aa174c4dc813510ea21bc7cf801f10e6020c22880b316fe4edc0df810c8167020c042887513aa258c43785d310e606444fc81b5038602cc086c6791d22215c14e871d069a0f3a059d215244a216c8c5401d80be0644bc4801d0bf2017c0c88ef32e0e41e475c810c8163017c9058b4909ad007600e85f900be21cc0c880b127e6479c2e985d10166018432f819d0cd23a7c043829d079e047422a40b381624fcc0e68067263602c49f988750bf21744317805f10e6224c3b5811d00d65d042348bd126e102c62fc805f2e0900762fc805f003a02c40599754803b063443a801d003606fc5bf40df81be290a070c03920d62b7c6b38a4481bf000c6b38adc80bf21cc070805f1bce037c01c886f00d6461430185f9020a07c40c881271c6a2b7452180f10229017e3b280e103e2017c22c8bf5102e0ec49e38bf32266048643a887300d6000c01c812115c62b94a6b8d8e82430644156812680bf21bc02f80e10bf21d940f88873032201240908b9101121a5c25f82a910ae0a4c3ed412181c21d9479685f9032222d40908a19189e21d450689d9002a132cb4b81b10482087495992b48363034c0d843618d661ad42c5969c80bf21cc1b080df01c21d9402f88610c06208a1b0c0e103e20644093886f00d61d9402f88610c061d242a08e69032203840f88361024d150652d8aa31ad628fa1b0c31706c208bc94e84d91cce06ce43a803880bf21bc07081f103221d243b28873024e15043018b9103660aa402491df24e60a4c1178361062e296c519979700bd06ce0c8854110e603845c8887510de01ac082887f07a2255431780390c0607c43a48765024e17442e780b71fc21d9c2d386910ada480c0d984a70e6e15acaf1456d810a020caf7963b09b208bc2f1836101e251820d9c7650ada021c0d9456d81c22e443b28873032258ec22a8241263222e22a0c87510de01ac43980390a8215b2411c86f00d621cc01c856d820a29ba2a0c03901c207c40c881270eca21cc53a8a190ada208c117854115ba56dc52145418e9215044db4823a3fe49144118d7e94eb21bc45a46099a0a2b92070c0e102d3013c29640e18a5a047c550887315a605a452c8b6b0c1205a452c8879023e2a8443a8acf01c230fa304c16914b2047c550887315a650fc56a416990f2047c43a80390322049c8c281690a0b010402785fd0c1214145644a35809e5a0a251c4a3118103e690880f893632a843188aa6930f2bec318944286c332dc1b095d9154515ae2bb856b0db90ab6156895290af155c4d8476796b62a8a156c60301e23144519420b9c6a2e8a0e6c5f92e9d064643a852d039a261c156839b186e039c1058e890ecd06360c681911b091d9e43c80391ca217e44a9800315ba2b94a6b8f0a84170ab49e3820b130e21e401c8ba30c6a21cc4aa42ad8ece21e44c3820b039a21cc15685f91d2d0ab608280391c6a3e14156476790f2261caa98987041600e40e6876715762bec42b85f9252d1d9e01c86350ece082c0e68dc9073e2fcc51a4a41a2aa5c6251aca351906135a105cf7b18c600e44c38a41041629be71a887f14be0fa45534a5d8c6a2552105c98710f237841058116930f073430195c9039a180c5fc81cd130e11a452e8879007229847618b052ed6022434986cc94bb07344c3860310f21be443981052dce11a4979839f1306219c5b38741040d29064398104946b2d8c53141cd90de0732453c6311a8e254c55b41cd873e0734b17806b009e047c0e68bd3159a21d4b788aa12eba1ad40ec8a3d25fa11e670a9404839b0734035804f023e347c1cf847927ae1d94b2091a3009111e6035804f039a047c1cf88b508f24f5a0e6cd1f00d6013c08f8a352a8201ac0278aa1114e07346348a58946b01ac027811f154228d443a94e6839b1dacaa0839f2346229c0e680492c8128d602783d107d24cac52c4a0789d2281a3a1c9950e862ef2512c02700520d124f8c0511535250628d851717c9239618782ca847326fc4a0403991ca00e452e40bb847207f40058ca8807302ec57a803913e1239605d8af50072239455249459fce233a297c0a30a5d23964728389148202ec57a884f0e8259644a2495f872642acbc3977490ab28946b247a58b7a171442285a5018e23ac46382b3056e1c2a0ebc0db26bd07463d287a703ae074442a83cb03fa22ea499c2111181248e18e88c0807324cc57780bb15ea00e4427874123a65b744af403981762bd401c892314b928be54586b8942b091c7138a8f23a5248e6498a7691ff07d410b4125941e23fa01cc125124600e43a080bb15ea2ae4024875315da0e8c1898d5680731d0405d8af515721d4c01c8aec928b2ae405d894515e928461c7836a93e3314c55249e392b63d424eec4cd1cb61c724e6c5f724e51fb630283930fd91b2641d86c9107926f61f49157062e497a4d4c3991a65239e4568e771df120de18988e6860322b41808bcf0cd616543e686e108f620fa180c8ad060220dc61088311c8d20de2ca88ad23d23be441b9130860322b4346889929c6308216bc8a5179e0b5c24381e90601065e2218196934f0c4c86c499f82c222e24cdc7ad137d265e1128df8931b08a46c3420b90e6082a491c92315e5) (ReplayFast.packedGroup 6 0x5b9c0938015198e014209acacd009e01ac0a38aff002a014457c899115f601dc7a386e7007216844258b4718720c9c196412d80b21192092c11502260eac00a8059022e0494035889323c9049602c801500a20eac0964121822e016400a8051016a1dac035804f159a17e45e2812c822f04540898059002a014408b8121028e01ac0928049058604b60028a5e824b016457c8121028e01ac0278003002a014455383d915ba045c57d899115761394213887f1806399c3d687af129605f4b328c86824304841cf811700b204945d188b51c450496092812b90da00e2092c11700b24a7a090c05915ba04540898015202d045e02c8add022a044c00a8051024201ac002901714be378408b412180b22b7400a8115022621b401c9017073e254c0738bee822b045402c8a43024a07c4090814710d659fa090c059024204545218125002a0144553842703e25cb456689910df221ac88c886d15fa52b452f80391d5602941e98ec11ece0f0c37b86390502282a092c05902422b7408a8abb028e484c57d874b09ca2f04bac4121822a0164521801500a25dcc44980b515f601dc5668af900721b9c2d0884b063e52b404d8126822b0164521806b009e1454566410d9d0200e202cc041009e005402880591542034452c810d1942446456a90f1159d0436020804f00ee2b4401c977d0082013c43c89831e024f5a068c041011300544bc40598862180c00a805100820164068808917f21dac77981270e9204340188a551d420bd402481150d2e0aa425f829304ea48540fd411580b20344020801500a20224018940910f20a24b38408980b20344044810d80820054028803114b50346301804110f2461478082b480b3180c02c8f0101a221c439440d1802a014402088790c06016478091851eae00e402fc8792ed6399c34992f921e22c1202cc6030082005402880d100b25b9c89981f1024e38c483f837500bd03463018041002a01445fc8ef3024e38c483f874900bf00c45ae8a3280b3010443c846916cd00762fc8bf11e5a439c1d5801d0ed60cd4b83401d8bf217448bd812d15d500560c8812700b20c5c00e805f002a21cc06888751c2a04349208aac821b03440b4811e81a3034402c832b003a017c00a810d0c0e21bc03584d7278e0482086c10d00d621cc4368039003a00546bc8aa30b4e017c5558aad0322049ca228058821b034402c801d002a017c439887909ae0ec408e93c710ce2e8c366874108f9034602c805f008211a402788ab16a6047a02cc01d00b2010402780d114aa2a843d8801d01a228e402f8aab002a2a8c0c8812710ea00e42d3904081a30164020804f2b9a034452c860323f50346020804f00be064400a81271dba21d470a8bd515a1016602c93c7002a01640a3806b0006013c00e805f0322049c5518aab14aa2a84068921f153e52a451c40d1803a2a9c02f8aab002a2a8c626803880b3007400a805f10e62724437887300b2392c11480d08163082415d406d827624da02cc01500be21cc99f401d82d221bc02c805f003a1be49eb8873003a01ac02c8ad310ea00e40c881271b9a5bc4282898280b30434058801500da24a40a3806b10e6007437c810500b2017c6be84590322049c3a382070a8102c60588873003a01b402c8191024e24a4086874709ca2f0457e973d149104360368929002a02c422c8191021a049a058c43100db016400e86f900be005443980bf10de1574366405980be01b457d8015003a21cc587805916221e4405f8ae10322049cb9e8a471ae62afc3a08caa80db0074439805f161e016458887911afa1be422c8603008221bc2348b6700da081a02cc43110e6017c587801d028e01ac3cc801515c206440938afb1c6a21fcb9e803907d2291c90f8a62803b14b40c88127085a00740588135022a0c5c641837707d2455c5d68059207626f43178b7d046a25cc10b818b024a3eaa08ac873020a064422c8015240204ac08a4135832200740588873020a3abc02f95d2821b259455d40b1809e005402f88751c2a2674a02401d8322049c027805f002a21cc00e810d016221d4565898515a62b44564933510fa21fc7708e2d0efe19041f58323128102c6439801d002a017c99188731692017c00a80b102564cfc3018f00816311645a48879026a02c47d641358322116400a811594be3bcc4db40b1816214a2086c04f00be21cc4268ce32a3a4c4c0958f85006b38d40d9401d809e0644093805f002a21cc43e887f03120fac00e88752a3a2b2c4c28ad315924cd43bf863f0a363b8401a88d2803b21fc1f5887d03120f445a4874110f206440938459002a007485a806d0c060eac4318351116a02c46368ade816303744b1406d8e822f1200ec05f002a21cc1dc917514c6299452d89710dde14943bf8a570a6e13944678cd71835005600a8873003a224c03680b101a3041c01c887300d6041402f820a8163005400e806d10e6224c03581050bf24f1c28380b1036501b62fc89830111007600a805f02d2047c00e80410bfa01b443c8a590a0e4f5a00ec169002a21d401c8acd003a0054439814714ba01aa00ecacf00be2b4455a874710e602fc46c4015802a007408f80b51185007600e801500be064405a978900d6013c52c8aa107d20342059c9410c3d00763008418802b3bcc2fc801d1f3e18bc26585d313aa))) (q (q (ReplayFast.packedGroup 6 0x4345648ead156a321c568410d80f25b9c03b8039022a18c4021810d00f60164ac280792dce01dc01c81150c62010c086807b00b204ec5d88ab6827701e4b73807700720454021810d00f604ec34486810c621594249410d80f2016400a80512dce01dc01c8e1502760c6408a884d1d5605a408686311482212c5d786e71ee25c620b4d24b154104ee02c800d0952296c03c8a59022a3e1c0738beb13d101e6021800d00b25b9c09d807914b6299c2548a570e963e3c81440798086003408a801500a201e4557921329fa18aa03cc01500a20c6409d96e70086045402c80792c7235cc7798741116a21b401c874302d225bc6e18abc82d31f9c5518ab7183a2b7ca578bb91e9e054c0a8818480f304ecb7380790256005402881150d0a074c51d8f81153d04eeb738043001a2c4453180ef2dce043600a8051022a2aac7c08a4681df010c08a80592c7207c47798aab13324c145708abf160a162c45a86b310da00e473386330c6e177c2708184815327d40da4043828e01ac027801500a20034021809b800a2962021c0432dce010c0f88015028e01ac0e7809a808700540a3806b001a0454021892900f2026c2fc85391f61026e0068115002a014400289b680f30164006801500d6502402881151d2e17e4001808914aa25c45318a3314ae296c213920f09ca25bc42485ab254203bc8118fd7078a161463d4043828e01ac0278059002a04ec028400d80b2005402880a9001a051c0358079009e04ea006c00d017e010c03d80a9022a016403c80770072026c3188ad1156a1d2c086947f19561dac01e410d956a38545648ead190d026e054807900ee00e4006804300f6045402c801500a2213404d947f2ebe38540c68eab0f0e198c35988a70df2351c7888589175e2adc5d08c9d1a2a0c941938a0681371d043b5804300f6045404d858b001a01e40b480bf021a206204dc0a900f201dca85800d25e6010c00a80510136331c0934169817e01ac9a7804f19562ad203cc04300b2181c0fd81f6808702a41d5804300f20854048c12d02f901e6021801500a2051c283841700d601e40c5404380920034054801500a2082402181470eda01ac161810523a202445514043801a02a4104811500b202fc4e4820b007208540be8289157e2b0c55e8ab72ed6010c7d48168851318243498948842b0eac024876b231a19f2105c3ab035a041a104c11500b210ac09a8ea882d34bcc195801500a21a242d385db1d461394274898115822af47708325064e2314481870705f6085202fc06b02d2013c8b5400d8152017c03b8039001a045402c8209028e01acb78804f271a2a82104c0a900be003488c817d80ee00e408a805904121a1431889b1147a2b540ec817c8413045403b80390d0a016410483611f31082656a930b0d65017e435805e83a71f9ca008d0480bf01ac10481d3002a0144054978b1bbe3d5c366805f01a908260e983ab17e1074e1d5812d0412074c551420980d602a402c8003116a003402482c30eda02440e9c01500a201ac1ec811502932eec06ac871007102460248115155628e454f8aa9295213943a38127210e074a006d119002a014402c8771015204546dc80390d0a026c0938149028e01ec0fd818d28fe1d041038cc70b5a16bc2d0950b283e55744c296810fce03547168bb9281a3d3c4e3800d012206d2103cc230c62351ca2182038dce2af20fdd639112e14f20c6c0391c2a07ea0a4c115015236e401c8685075a01640358db7009e18043038478813702a46dc803900b20054028809b029238540fd8147031907ee08a868500f65014a2986310aca510a09dc07715425bc460140a9827602a40a3812590d602fa054c125027602d405441b5996a18cc31140a9824a04ec449813b028e06d49098aaf022a016400a805115aa5b9c09380a9025506d6092977303690436436803d021a010a0dac13b03f621b401c8147036a045402c94f90d0a05f41b081d90c6228f20fdc86b027506d60928893027506c63c08a2b0efd06461be81d9223e1ae47f382f919b6160c5144125824a04ec0a38059223221aca2d413b824a045402c806b009e04ec564800303e23284304413b8eca328409d416980d6013c02c801500a24fc46cd413b80d6013c02c801500a222d44308f2d00f2558a092c059002a0144092813b02d2063603596f10317013cab14169824a051c09d8039022a1a240b48ad50c6213020b4c12502d204ec01c81150d12588c318836082d3049402c85d9028e01ec1d6813b1c2a00e408a8689002a01444268169024e38c46638e6712a6127c26c8baf01e603d40be87650e7632ec117808b10d657bc2ad922b29f2116c0c585890c66342a0c5c31f1c160f0c10188c113ea09fc46f417d8d721ad4318930a82d304ec1b1803882770494650813b00f6005402c886d00d622d402789592b7e3b4a09dc86d024a32841d585d900b222d475d413590da01aa092cca11bce2dc46508de72dce049c01c85a7002a07c408a86890bb201444d784c322563fac51c896d12ca3c6c7cb89270309045e26c95ee822b016408b8125025a2b34027806b022a04ec090c5a10255045602c8aa7022a045c0898121024a04b4566804f00d604d4b73812706fa0054028831f0eca01240a38af90dd22bf4b46850324ed04ee02c811702422a9c092812d026a) (ReplayFast.packedGroup 6 0xe400e801500a201e40358fbf14b6298c615920e80f301e4093805f0072010c357801d001a051c4358ecd1ed602fc2c58b590d261d2c571881923721e440704079801a01e45da8741003a010c0a3805f10d64cfc05f8039002a01448dc932325e63b042d38ae524a62b8a03cc00d00be01ac4788043007218d400e801500a201e4048954725cd024600a8051000a299a03cc01500a20014531405f801a17e402f8bab26e6047401c804300d618d400a839480bf010c2fc8039001a0054028805f1d9a01ac7df91fa80bf17e4006970715d641e475c85532a4e0474268404380b2017c0218acd0bf20034048807917564dcc08e8ba2812300347668cc91d9e22a43b58ba280f300540288127086e17e4a568a5f14865c1c1bc8d8b20f1010e0218059002a014404d804080870034455804280bf00e400e805f01a2296c61586912225017e01c801d252e2bea02cc01d009e01ac020814700b22bfc57d874b00be2b742728d652eb1017e00e804f008201ac02c800d113e00e42d08ebf16ca343472a8af880b300e4318800d009e01ac44f868500b2395402240599e6e0072022c04f003a351c5db401d801a0054028801d156a013c035886d2a16011452b8059157e3b048dc820280b3007455a804f00b201aa022c00d003a2ad4027806b2ada01143b28abe808b003400e8ab5009e01acab6874108160e9c0208abb028e2b0c4368039252a18c4a8587e70b7a2d8430f8e070662125c29a90131742253a00ec01d156e17e4006804517b226d402f811d2ed501ce2fc8f0080bf007455b800d008a0e9c3b28bf2808b00540288a57001a011444f8090808b007455b800d00870ec45f8401d801a0054028801d1576010476e8042803b003400e86af002a0144022886d1d9a3bbc5da80391daa169c52b831904ca016640b800c808b0074b73806b001a00741cd801500a24f1cbb581ad0087001452b401d801a0054028801d1d9a3b3c03588a9000a295c0f88e3b2ed50076093801500a20c7c344800d278e28ec561898101e2455401c886d00d610dc95091e10bba16ac2d489e1204623cc49a8a0f046a07f427683cb00e60562006c045003a2a8c0218a3900f2049c078800d14aa005442c8050808700740228aa300862abc0068a55002a0144002806b153e0164550886d01de1a4c01c405980f2049c08a801d008a2a8c00a805100b2010c557800d14aa2a7c2c589b30d723fc4718811312fa41fc2cf912d124e3e5c54589cf07b609fc1e14045803a010c02f8ae500f2049c04b8377001a005483f8cb7045e014467b80e7016a0f4c66682110426083c211833f0a5e02dc512811500b254cc5be83b51ec60f9c64d845f05b640344e581c905ea23bc0a08273156e12d402287410a2102d605a8079024e0454021809706ee005402883d308460074006907f00b22b7c58492e5132a33dc65b80f501e60f0c16d81fd157a555c27340b580f2049c04b8377001a005483f8cb7045e017c02883d30846007402c9533132602d202fc079024e045404b8377002a01441e98423001a41fc426868919ee2ebc07a80f3196e001416d83c300d607f443680390b4e017a05ac76b002a01441da8273041e333204bc01d00f2049c021800d022a016453384a9012e55dc05a8a6114ae3bcc2c58a59009e01ac43686b30c6200e204bc079024e003400e8a5b00b212a400a907f022a025c53089b7196e3bcc1178a592eae3c0cbc28a62816b01e4093800d003a296c02c84a90086299c08a957714ae162c3a8910714c607c435c8a5908ba12f479d87a712d1025e03c8127001a007452d80590952010c5338971002a0144211907f022a26dc65b8cf701e6295c2c591071a8e1d448078ff10d72298c0f88a590c62327479d81d1142d017e36384e6803b025c00e80790ed602d486f805e812f0054028801d012e1c8403b803900f2049c006907f008604540be868500f61f9c86f8f210e82081c392884b0e46542ca0f91931f8e138c5de89f6812f00740218115012e01dc56880390c62555204bc01d001a005403c8127022a01640288e31021a01ac05a97730e9253d4b5480c112fa295454f8a39097a030cab785c1012e2f7432189df07b61c0a060c01500a2016408a800d00f2049c83f801d1c62043403597730086564cb5480b529ea041c4b88a5714664f6c0c886470c860302083c01500a2016408a800d00f241fc00e8e31021a01acbb980430e925aa405a94f507a63de44ae8e411ba200e408387710b720cfc7ad903b1fba0f0c05e8910821b0054028801d001a013c04d401d8086016400e810d02762aaa086c01d001a295439084d702d1007603c804300b204343908893116a0072086c10d011205a6449806a821b04340068a630eba010c02c8888821b010c0068059021a298c09dc76511110436006801500f241fc093805107a60ddc19f80b70bf201e409381cd0ba61344ba88ea481230014035407980f2043408a85b32dce01dc01c8631009e01ac02180b50122180403d8f250cfe510c6a3831515790246086804f00d601e405a839f2dce010c048412d86320cfa086c10d025a5b9c568412d821a01e400a96e7284a04ec1d0812c8277003402c8015254d04361cf8079001a010c08a801500a204b456a8a5915423e0451e8c410c020c54567407980b201e4b7380771c2a)) (q (ReplayFast.packedGroup 6 0x1d6001807484cb000c41a42158006493a105c0032d35082600196d6840f000cb28420380065b020fec0032ca507ee001964883ef000ca4241f1800651520ebc0032651074e001944083a3000c59541cf80064d820e6c003053d06be00192f0835b000c3304191800619d20c6c0031f5d062e0018c60830b000c76f417d8006182a0b7c003116105a60018b0082b3000c4d2414b80062ac20a3c003116d04ee0018b18826b000c1db412780062a0a092c0031639047600188ae822b000c459410d80062c82083c003158903be001861081c3000c57340df8006183a068c0030c25032e0018ad68183000c53440bf8006293205ac0031625026e001876e812f000c585409184ea0ebc024408984364fa203dc00316022c8403d868501a901ee0018ad70c8a3d7c4d287711026320c43e88811a961acc1f5853f16821e9437c96c080f3187c31281af238d01de535863514bd01ce3d68e3480d7169c7d0862080bf01f48e08e6e80af2d3c53840518006496454196bf1561013e0018a83198e2a6a022c00310a25b5a020c0cb2f5900f6055851b0a2e0ca2018c003134a2a6c58c815502a2250200ed0310aa6075c70b9265231e488a00ac0152a06295200ac385182628e2007c00311620ae2006c0031a362b9a001c04f024e003401e801510d601ac0608039006201040f8800f1dba037c028804f024e011400a886b000601ac0608039003a18d48958d4724250146022800d007a005443580311dba01ac0608039001e007456e805715c9013eb738040802b010401896b700f2005402280c10072003444f806b269e38d200ac031007a0034044800d006200f476e8afd001e2b7402081f100922be400a81270c5205bc5fe4015818200e400a8be900a10106020804f0071010600e800d006200f476e804115f60114588858b00be2c143a8807300d621ac05f9043161d01ce020805f160a0114588800d006200f476e96db15f5017e020800f15c20034018803d1dba2bec00e80451622017c03586352211013e0068031007a02240208045001a21b401e801d001e2b8458880311dba2bec239887108f9003e022800d006200f41d38bf3001e013c039887124dd013e0208045001e2c440068031007a3b7457d85f9136a01ac00180970039003e018804f0079000e01e800d00620e9c00a867f00ee000c2fc8bf30d0a00e48c2800e80ef00f40018031001a3b740208afb009f17e48c24003801a00c401e8edd000604d475540439aa236fa020c721001a00c401e8edd074e010c0208fab184e26d44338091009e036c0a581cd04d6498c172404f808a00f4018800d01122622020c043008a484c0068031007a3b7400e80410072487caa38a428087013c42281130e4201140068031007a3b7400e808900ee02d403d809b00d62e8c06080390b5e16b431a8d47008a00c4006803d011200e431a801d074e2fcc3a08bb913422c246748045002a014438090230086233c3fd88bb0466251a060c00d006200f4022808916e102d6018800d007a022402285a716e200e204dc04500f61b3204bcd470c6a00e2027c00d00620e9c01e8721009e044c03d809117e2011476e806b00ee00742198ba316e200e431a8d4716121b9c4258015077a0142048c045007a00c400686cd01131dac70e407b808a0034018803d1dba0e9c00e886b113e55b42cd8bf10e820bd45728add0b164eca03bc00d006200f476e83a700ee21b444f8bf11d5501de33f8045001a00c401e8edd074e005403580030bf22fcc0078f011461013e00e85d9001a00c401e8edd0d26321c01c8003026901169e3800c80831a4c00e403d801a00c41d3803d008201140a388a9083e01ac6ac807714690116020803d001a00c41d3801d009e21b4ab6840b270600e470a874100f63aac3b2804519e21b9c4c34045801a013c01e886d00824e0c755807b00f25bcc0228af880f70104006804f270601e403d801d159e2b24883881715a1013e020807b00d601e40278acf0f4600743a8803d2d022b3440c80bf10e2368203cd1190061017e8dc800c80830034020804f00d646e401e8041009e01ac436805f2de62be48cd804480bf00c40068041009e01acab6886d0072168400e87410816227c0a383a719e21b9c02f86850c625adca21405f801a00f440b8afa808300340188fd30081010e00a8051204626fc3c589c2808300f4b408ad500620034020806b2ada166c3a082f5024a207a020c03d2e5e00f40188077008218348c2404180ee00c400688710ec100f6020804f10f200340188f050eca375c9e393d6806300c40068817007a01ac0278078807b00f4018800d03e21d94b73881717ea049c021806a80b342fc44c403d82d200f443c800d006217e46aa8482807b00c4006875d1bae00f44548889006200343ae8dd7199200f444f806b00865b9c0934043800600c400a8051000a296c5198dbb1d3500f672a800c806300349e3803d10e200f40188077001a0bdc9378bf4806300f4021886d00d60054028803114bd010e01e886d00d60054028804300624cfa021c03d00ee00342fc804324de3944b2783b32e0d010e01e86af111201da01ec0590086017c048803d00b2017c52c808900d500f6435814715aa00745688acf0e8e02fc01e8caa8123016402f800d00f246e403540798112296202fc05f0086) (ReplayFast.packedGroup 6 0xcbc90d80c08c0721240464601821a211c43783bf13e117f618c83c08bcb108491a81f08a8702cc0a581ef02d2191464181690c8a025c060888107a25a92199c3330bca03040f7813b021a21bc0708543021a211c4f885fd0f2e0efa2fec10d012e46b409245f9a01e041a2a1c5450a8634522f4c7970f2a233a2f2c31913e2178e437810c8b3b014c4ab87b286670a7c07080b3029605a409d81590f421e7c28288c711d6405432285050226030419981270646031c68343338c8a0e4c42488472b1616fc44083330181166e07081690276056473889d3020e403c45d40b383de025c0598127053a160e18b8e29018115b63498106816715b40598583018116262668e5b1d2902ce09d810d0f4221240b4815906320c6c18e89f1036618d434280b30bd204322c1c56d021a0a9c0f780970f1e30ca2b6c1ef012e21bc4f883190de603020f7c6f903f607bc1e0428391464c42118c8a307f614ec933889910063422102c6e90506084411882048067039c019456b892e116c00b45658b4218c468c81068a77228c4d641ef82761e6c3ce86f903f607bc29d86e90ac32e04095453b8a7604ea2aec747020d14ee37483bf909205a40ac818b025618c421241ef8df20f1c0fd83bf0f1e04ec0f7853b0196228c44c8dfb062219bc3b18f8a8a7721bc4f8812b07a2102c06083190f3a1e6c3748159078a10dc949812683df1be40fd83c701960efc43789f10256062c09d86e902d21e3c001853b03de0f4420580c10632212c3ce879b0dd205642ae861d0c3215022aec3c90ef60a1c0da43c5909616b41e28e45078507be451813b113237ec33781ef010a5ecc2cb905e83df228c44c8dfb062219c443789f102561ba42ae808703de15841cb80588ac34c5c79380c11dc603820f7d0d50916121c1d781ee8abb228c44c8dfb0cde005c18888a31f16165c41f929118aa0bac13480c48a771be40fd83c701960efc09588a30f1e14ec44c8dfb062251447ac84e28a771be40fd83c7077e04ac001886f13e2062c451813b02d205643c783d1020e156c27181c32f6607148ce91c5024e10dc29e853a8ab70c4ca2843bf8df207ec1df812a8a93030409382a91a4114fe05a8003215914e605a80030a5b42b408343bf8df207ec1df83c190de27c20e8c0c1002207421dfc14b084e05a409d879d0f3605641df86850fea1fdc3ba87730a7e18dc4df89c302a6189c42483ca877f052c21381690d0a04ec3ce879b0dd2056429687850a820a1c31b81b507820efc29c81068a5b052c21381690d0a04ec3ce86e902b21dec2a48feb0a5a186c1e58327064a2502296c1690d0a052c213854907721884296884a8a93212430e83ca8a831e1430f82870b5a02a229fc7f50fee1dcc311815302a22dea29ecfeb02a2599229dc79d0dd214e44248327064a25043c283c10c4d14e63cd879d11a626fc37483c3078a1dec142828702a627d44f389c30966136c2524535884e14c618c83c31fba24e414385ad13e914b64f8832500611096212851b0c3d10964259063064a27d21e3c13b024a1e4404b42a782761e4c09241cb8c6614b20d4c42502a60f1c1e2845f08c20a9c1438849064e072c0d489410c4d0a8e3b4830f2cc220ec151822711c90a8e17582a280f336945d08323128201e2296c637140114ae1cb8313239e2efc24645298b7647e2293c32b070e0e9c0028a4e8a4704ec28acba1016910e60818b3f08723c92176d01b05da4aba283c9c1258d000618d800080f3212403c45058c963d7a1a5c7630695026642380988a071a8454344ed8c2a1ab2273c61510ed138e30a86a889af185433d401b8c2a006a261c6150a6105ce30a817280734f8c01c416d82da00e20b1c163007113062938038897f196c01c44b58cbe00e20afc15f007105960b2803882d705ac01c44a98cba00e224fc5230071125e353803889271a7c01c44838d3a00e223ec69b007111e632c803888e7195c01c44698caa00e2232c65300711176295803888b71a9401c418190da060222ac7e3195500060008a2686970e8c1a542b9a1c60ae2228c01f1e5510ce31d8560886318d460140a58b420292075c96101d5061e45681868857018c2f2442980c6412a148c2910b39107e2fd80fc8833129cb7144178ed25a5a1fec53b12590fa62d08638818b019477b4027804e0312094c38502510f9e3428fb887b722948f6402b8056288a014c02914390ef64e09376876f2a3c4d443b5871e52221d9c75f0f110ec61d196ce875b1d7cb6e43ab88520492163cc21058d0e9ea6889f0874351cc083439fa75e025a1cdd47101950e5692b813a86fb129c96d4377964a052a1b0c1b728050cc698a8010865b0cc41c2832d290e2aba196c32d06610b7691a82dd05ed0d3631680388663295c52a82a9066238145318b4f1b5229845338335a62a5a82198c33129960e1418a433185520e141c48a3301fe0dd45f7432d85520dd41c2832d2c5e2aaa196c3851c0a2a7a194d2c71382090c17b43159c0a295a17dca6b021a0e1455942f782060e741b742e9907a20e4185811485cb2a14a31887c8083535402042c3800a0302001c0031f650aee001880c856b000c43442ad800629fa154c0032ced0a7e00192ee8303000c0c0429d8006243a144c0031fb5012e001804a815b000c056427f80061522139c0031fe5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c08688a31b3d00ce01b81ef012e1e3c0ee80c10ebe002c0a581150066004409391430e7100ce17a814b012e0774060872101964c5440188270066049c0f882a9137a117c08683d107a6226433989f08067052c0b48247167613640b689f103ee4a941b98033017d05b62138f79193a02fc0d380e0822b052c3c781ef012e002c01b81dd01821d7c059816902da4c541198843022a3fd46ee8717041e0ccc1238b3b094e00fc0ea8373017e10846fe8f7913e10cce04b878f0296077406082a9067a0aae1e983c08467025c401875f1e2d05b60a581dd01821d7c008883d024e07c438b837d22821cf20b3c75f100a0914184873d107a0df438b40d38ed2377201bc0b30016034c0d981ef012e02cc00580b5019605a409d816d006e059a0b6c169006e05b20dac3d107a60606a3580c082db0434322826482cf04341538645026e06b20adc0cb006e02d2069c13b056a02d201bd0490255002e0f7809702b6002c08682a7006e27c405d810d000a04dc06040bb93e2043450c8081058500de005810d054e056c0f7809701661e3c01b8a190eb6101406280a9189e065c3ad82d3082e37744cf40a98eb6031450c84050152049c1698313082e37746ff816101a622e4bd68421088a039c59e822f06c902a62028f510eb61104735845101620f3c0b38161262a58cc03396b10ace37ba01bc00b021a0a9c0ad81ef012e02cc0b4813b016a000c01b80a901c20a7c714879302b203047388ba113a6284c47184d5141e247405d875909ca306c2f0822f046a039ca5f812681771bbc64f8e2d291a08cc05d40a9821a176405a86ef077216cc0ac878f026e1da406080c51bba027442586ef0f3e1e8473889d3118e24142d884a1093a131201bc0b5021a05a45d08f210b4e16bc070863511020f4404b81590f1e04dc3b480c11ce2274c45d81f3006e03140b68107015202fc38b85fb019e13342e897532f5905b631a8685016a056408494d5024e02fc62f8106818b132c38b40a98c6a1a1405a815918be1ad409381c908824f2a01bc06500c2105a005c86f02b604ec0f7809702d227c406280b5006e0494671812b0d0a002c3ca879703021dec054400b83de025c3c7813b02b6031405a803719c604943cb816d099a12bc4f8812b02d21a140838159001616b437a851b05a6019c0ba84a5030217a426d81b5050a054c46d416d9b3a025a054c15901520602062c12b02da27c40ad81ef012e02cc0b4813b0f1e031405f86850fe21bbc43c8159174216b42d78c31020e3c6c199859d056e0aac3c2861d07910cce0ac81811de217a2062c1690fe22e842d380e10bf6235478e872f01b213343898067082e0314092827d03010cbe34980e082db27c40f78097027637ec3c7816d016a0b4e3af8e7a82db1fc4377816909521a146fd82a50ce219bc317832f02b21e540c0877b0a81056e0f78097027605a40ac814b02da043416980bf02b602d4001818b025621bc4f88427077e18bc6a88dfb0cde19c406082a507a60ccc29843bf820e1bbc0ac896f01c217ec39791a10e8203043918c9f28ea136426f89f71ab6049a0adc2d3017e05b408681ef012e02cc09d886f1c7603040a5816902b227c41e9815b0c5e37ec33784a90ce20a94342853506671e54197c4170249056e0a589f11c7603041e98427020e05a40ac818b02560cbc0ad80e11cce13741e18f1b0ef60aac054c2870151056e2fd88d51ab63c9c0818f9f019e13d4704815b09c50cbe095818b029627c471d80c107a6109c09382a9196e08bc1e181cd239209f414382d50bf623547cf85cf0e5e4d0c06742d5820e05a40ac80e1201e3c6c4fa42d382da04340f7809702d21e3c19980c110de354419789f1028e025c169814b084e076423083d719160b52199c16d021a052c0b4886f1f0227c216ac81302b20b5415b859c865f010c4ee90aa85ab052c04b82d319b505b60a581ef012e02cc0b4813b02b21e3c15387a10f3e0b54317887b0c6a192c46988e9120205b40ec832f01820b4c2308dc903e10cbe0a58383067a083c60f416d829616cc09d8097017e38ec060832f016a1bbc425800513e252f44c78343024e083c967821703e6033c0b6843a865f02fc43c811514321d6c7a887171f16132c15f806704a6036446a924485ab0a9c0f780970f1e30cc15842d38226372402842b181820636641814a816702cc0a5884903de025c0b4878f05620a9c3b4818d0196405432280c1045234dc38f418d83de025c15882a70f1e30cc0f7809705620a9c3b480b30296063405f813b0f1e03040eb8383183e089c1698067099a1c5a169c79f0f421e4c0b480bf03b205640ba88d712360b4a158c1ef012e1e3c08682b110de27c414e8319018208a46a8941706ce49c485542b1821a0ac42fe80c08563063406581ef021a02cc0a58169017e07644238097027608a443789f1053a109ca0b83d12156118c29982b1077d063619981ef012e0cbc06580b3029605a40c682d501820c644f881b310de32fc086418d86660cbc06581ef012e063443789f1063203042a1c89512bd0636089816906660d6419780cb031a07bc04b810d1c76030418d831d0b350cce19780cb03de025c09383171c760302197c1690a860434197863102550cbe0f78543066602cc0a580970276180c30085e5109216fc05b91c906ea) (ReplayFast.packedGroup 6 0xaec36d4451801601e43c7845088ff2a3c2454451915a1144456855a88a32a3c295443b800a27c2211c5930aee20e20fac75b03e90f764568899021a27c41ee8423151d0f764f888ad113204341ee80170847164ca718dab05850f7645681e509120e3c16142838f1e0a0c03c81fb001622b43ab876906260f2e8e7904c87930c2c177883e83eb07d405a43458eb6016a15bc0b5056315b407041f5990e041a0bdc1970911056e2c984830dc1023606088ad024e0de43b48313017e2ca40cb85ba80f302340d9808d00f2178a053c4b9017d02866a080c080f3028407082a7020a1da405380cb0c760234005878f00f207740b38c4f002e0ac43b488ad06260794624951280f30a9c0828769014e032c31d85a1011a0ee4005813b0f1e02d403c88ad062631248268405264e11fc0f4969480f31e840938159029622041f689d311e601e2050c2a7020a029c065813b024e1e3c05080b50dde5bb461980c081431a44065863b0b42049c3c781dd01820c5c30f87771095023609d808d021a1e7c3d0829d13e2029c065812702b210dc0cf808d021a07ec0fa829d13e2029c093813b02b60adc42586f50dee1de43ad8437019605643c783cb078605ec43d871713a612bc45d80a10b850ade0ad813b042f0a7428a415b811a04340fd815b001607d405380cb0f1e167c07082b7042e1e3c3b48716842f11f41a2812726f61da410b43ada4c6165421a421788fa27c421b88ad0e320eb40f5841708d231241a6847b090248bc10b835101810eb6456974900ce0c44a8d883b05e241321a2c8ad0eb6365c02d81e52e92105a15bc00b014e032c2cf80e108fa2114046810d03f6056c0fa829d13e204ec0ac878f02ea11e44e989df056e1d6c6cb805b26f6057c1a642b782760a1c093843700064e9c1a6814d079509861bc80be842f27c40a68be2811b27c4093843702560a7405380cb02760564046819f056e3f52046c0a7019604ac2d08545011907d64f88127054e043405380cb025604ec092829d02b210dc3ca8797033f16847b3884b0dee1de44fa83ca82b7056c06089f1033e06a6002810c833f04ac05380cb0b4227c40ad80c11d8227c40a5815b01820f4c0938423053a04ec3bc83c282b70a7405380cb02b607ec139856082b71e3c619829d014e04ec3c782a7021a07740ad417f856a04aa053c17f0f1e0eb461980a682ff04ec3c7800b024e0eb40cf80a7035204340a580c103ae0aa409383170f421be40ac842d1a76263c65e81f508c205fc10b8901142506a63338cdd02560cf42e79039099a066420b40a7833e052c1d6812700161e3c153810d0cce07c41e48f9f0b9e133405390ab10de46848bf8e6f13e20a7434a80bf00a2019c111834f06be525c13080e701c24f9c2f7828d1381029e1d6819f054e0434005813b024a07c4093814b07921be4083815901820aa418b8d3b194e40e405b886f025601d44f883d31fba0f0c16d83450352029c143885523e90f262fb860501c202fca4b83c0833f0eb4083800b0f1e067c153810d0cce3be409584cd0e2e173c2fb80e10d261d7c05a419f875a002c1e4819f00c60194939419f87921e3c1d6819f00160f7421d87690e3d10ee1628cb11c410f76456812707ba1a2c05f43dd8ba602dc6b080c1062e0de438e820f06810f263c783ad033e365c0838127001617dc30280e1017e0f2421d84631092169c23285d5016e0f746b080c087bb0de41a0820f08a10f262fb80e107ba169c095810d0792118e456883687bb181405f85f701c20f7450c843ba15e02d21dfc3bf0219067e1d6800b0f1e1334486810d08760f240cf84519ea211fa0cfc605017e17dc07085c70b961334093871308a20c4403381e9033e1c4c09380f108c6016c4a9815e88a322b459488430db2122c247819706ea44a44f8443b875a002c3c7843b08a2118c23fc8ad0d161da41898f4500924134177827488c71334456871306263d1420b904d05e2391a228c4cd0eb61144334841688a3016c0f288ad0dbe0c4c7ac443b80160eb426683dd921a04341e4c40524c60efe16189f0875b002c3c781fb04e60f1c3338cdd10de04ac14e837d0c923be42ca8ee101c217dc76385cf08fe15cc4e08bc3100a4d6a1bec12b19ba049c0b6833d8bee1814119c0e12b6e02fa0b6c6671142174405b816d01b607be21590aa82db0f442a441179dc2038201bc76906262d5438b40339ab632bc793400b80660a9c08683c1027600cc092878f03de002c01b80970ebe1c641078717095e1e543cb81dd0182032c0ac83dd11a623340b680870106045c603909901c2049cb0090fe822f021c0ac88d3119a04943af8169008e041c2c581170a1505b610780cb012e1d7c0b480b3024e426402384af020e04942c580750a2102ce123963a806707bc04b803700661e3c00580cb016604ec0b6823301c20a7c04b878f03ba03040b48159067a04343228f70867b1d7c29d926710063c5a119c421019643fc093843713e21d7c0b48231021a19149ca81b281230c4c0488df082db1e3c04b816703ba03043af80cb02d204543228233189e05b400b812706670eb4123810b13c908ce0b4815901c20a7c7b8416d82d2191418980970f1e0774060875f189e005c3d0815911020f441ef83f113e2284c2228901192202fc1bc909911fe0d7208ac313012e)) (q (ReplayFast.packedGroup 6 0x4343d0808702b2032c17085a11096433c07082e70972141c05f42e783fe395c60d42e180b618bc07f40958c5e02142c9809504ca041c0d98159021a1e84065862f102600240fac5a10dde212c25c85bd03fe327c27e8c1a812b11941588f270bee1b8a02ec62f00b601e4005878f012a1b0435e86bf00ba11943338665242a07ec261810703ea0b9c07082e109d90b9e3ad93411ea10b8609d80b500065ecc23a883883eb04340a5813b13821a8c182819d107e210c05a800305d60bbc3a086ef0e46320c26c80c11dd217c482c810880bb002c04a86bf0d8219fc317813b02b21e3c065805d08fa270435185a103ea37e41528305107e210c98a80b50dde1da4170809683eb1e3c948805b03f60434132979f05d64b2a02ec13b0016016c0a580950cfe0b9c06580e10b3e18bc0ac805d1bf207d4152809704e60b863cd82e080bb04ec065805b029601e402e810c85cf18bc23983328347433c0834095812a068c18081f5021a0384065862f00b6052c03c813b00ba0b9a199c10d05cf300c055c1b313e101762cf81590d22300c4f881f71906030444083d107da274c479979f0c42187c3bb884b0156055c0d0805d002e02fc1738393269a0d420fac0cb01c2016c0a5800b027605642398df90cda21bc15289f10d22109c0fa80c106320fa40cf41f5819603842cf822b03ea2dda180c0950196068c070859f0c5e002c09d815903f6025c13984730f361e7434882e190de10944f841a3812a002c0d181fb05b3032c23985a10c5e0afe10185bc8347025403c800b0f1e068c6fc82d905a6005c0858df91142204415f883f0d9e069215fc2bf16721c7216cc079001604ec041819d016a1bbc3358df908e618bc43789f101961684141c0cb1d8216fc06080b72156179a0d1c079012a032c317805b001604ec3c7810d034604841418017033a02d4001826503ee0b6408180bf05c20dac746839101810b8637782ef05c20c0436886d30bda20f426c8dc086030b84177883f2f461b3c3a08b9b0bd90b661b982ef05c217bc36886cf107d0a0e03c805b0c5e042c086826503ee0db4440839103ad068e317806500c2135c07fc1b304c90256317805b00f2002c3c784650cce19a490a81fb012a3c9c2fb8dcb034a03fc0cec75b1a2103fe27c8bc3259e174c11589b8812b0384083810d02961a4c64180b5018208ac7a8405b80f2002c3c7845100b6032c07f8667242a07ec188828305b2068c04a86690cca36ac2fb85ef1b9606948308345201102560d1800b00b6032c07f9215062201e433381fb08ca1e3c07085a70d2207d404a819c8347002c02d80cb01fe4854083846508a222b43c785930346417c05a85751b960cba141c05b0196002c07f866703f601e433486651b5603040868441087503fe02d80cb08a2002c03c878f050603fc1808447151e11ac238859319ba4d2c0fd85710ab20f72180c00b01fe07940f488ad00b6032c2288107066652dc180812b262a30f405a84098bee0cba199c333001622b414189f103521022199c13b0f1e002c0fd80ff03ca0d1405a86ef00b6032c22888ad020e11ec19986db10864d2c2fb87410fc210765cc80e086671e3c00581fb01fe07941a2805b019611442c986d9012a3e7c27c85ec81ff016c0658451001622b414180790f1e1b8436f88e70b2617dc0fd8095115a1b842c98a8f0b2a122c18583dc80b7114400588ad00f21e3c07f805b1132043419986e10df6164c0608a8f09120dd41cc80bf050628b44f8433381fe1e3c00588ad00b622640fd807903d2079414189f1068a0ccc2238a8f08e211bc8268593269615c40d480c1069e1c446d54333915a0ccc204c9a701810cce45688990351016e00580790c5e016c2398df9066607ac05f8f410182089437e43338016016c6fc831108e6168403c862f01fe22b4675848f01820e6464680be833b22b44218b290daa11fa02dc0ff001601e43c781fb033a068c3ad805b151e07949e5419d83f603fc00588ad00f21e3c3b483131086413436a889c824311a423c806681ff1144005807901fe0484b05819d03f5095674680c0833b067496383970ed2118c0248e8500cd048603c80ff0242095420483331a21102612a80ff08a2002c45680790f1e4b1c1cb8313076f012466c904c84ab1da4090c45100161e3c0fd80970816239c06081eb017e030c08381211a1903fe2d98451001602542c981d30f1e002c04a80e1033a068c05a80ff0ed2582c0fd40ff915a2ca418880ff00cd068e0058593115a1e3c401868d10721d6c0fd409581c2068c2cf80948347002c06581a30816498c204840703f619942c441a3819609544f8800b0182068c33381a883470304065825513e21e3c005807908a2068c77c81a885774de459d41a3951e22b42ca91f30dc20c040d181e52629095600584050cca0a0a0d1ca8f115a11641808bcf20da20442ca88e7079211dc1b540958b660384228807900161e3c04a80c108161bec93181fb03a622b423485530d22365c0fa8c4910720c2c408409581c2114403c800b012a27c420281a3017e095414141a38b2a22b41db81eb016a1b8407fc107219e11a204ac32b01c20f4403c8a8f08a2002c456878f07720c6415d81fb012a02fc0f58399034644541888017083a03fc73c81c6812b1da404a42bb8b6622b45e785950cd6) (ReplayFast.packedGroup 6 0x38401e80b521a6041a01ec78f00f200441e38033007a068e59d875f26f21c5a01ec07900220f1c0438125006600f407fc75f016500f607081070276434c05a40338b6600441e382a7021a01e4005813b0f1e00cc350803d1676203c05a80bf10de17b42fa89f101fe4dec38e8229043a03040848319056a130207fc011054e0434005878f0cee15e436b858f0d9e226477c83d1215607bc0a540b1a05602fa01ec4d909ea049408392df016900ce00883c7054e043403c878f006600f405890ff0cee13e45e1801f0e3a09a41338259044e21bc1b882a102160bcc00b40b1a1fe357a01ec0330022002c03c82a7021a0f1c092813b101e00f40a58397239e56f41b6403d820e2cec05a874b017e16cc64f822f00ba03041e081b525ad00ce008800b00f216cc09d8125078e07dc54795ff13e2052c0198107007a02d43a58c9f101e06d411780bf04da01761148391263d00f639f90a50e4e3f947be403389b2049408392df2d4202d2008c079001604ec3c7805b00ba00440588199021a1e840d1803301fe00f406540ffa58e17dc85c81a51f3e17b490184f90b261b7201ec0110f1e002c03c805b00ba02c40cc81a3027604343d08033258e02fc37c80b50296056401e80ff10f6193c5098901186603048ec81ab20a900f608687a1258e02fc31d815903ea041a019c199021a02d40a583590276056433f89c108fa000c01980cb056a168431d913904ca418c30f844b007a5e7c0ff82df05d64cec3a086c8806711f435089c10d4617dc85c85cf1f3e2f0c01993cd0492139c26982231355096e05a8d31020d068e008878f001601e402d805d0162066405a878f021a068c4f8810701c2094e34981b283471da400290a70181066609d80b51142226409581a304a6032c0cc88a1025604ec44c886f0346094c06589f107a2052c96380bf04b6097c3708595215609b696b80c084bf228436c927f06c25ecc08591c51e31096e96381a524fe1b7a129c8a1016a0ac42fb81b9258e3e7c67f41a3825602d40d18107065e06ee35081ba834704ac43789f1056a0c648d680c08333068c07040b18f1e002c03c805b00ba00440fd80b102620304450889907a204ec04b879d0f3602d4377814b02b221bc09589f1084e0c641e24131914221bc25b8593010e0e441b5836d03324134a288259026106661c8859304be094c2118131995a1b8436d81311dc902c63c7805d03f6002c450889900f200440588017102206648558595107e20e4136825f179a07041b54199812e004405a878f0016016c0fd805d00f2041c3a3800302761bbc0cc81bb083906660088079001607ec058801700061e3c02e88a10276025c44c80b500b6052c0838747061206644378df683330b041e8840300ce07bc17b81df033202fc12d825d21790c263c7800b00b600440fd805d1142226404b80b5020e1d1c03c80b11022000c09d83d10dde052c41f8595080607bc05f8507083902c60088079001607ec001878f00ba228444c8097016a016c09d80b10612090c45090ab07221654948836a8613090c3c781071142157444c83d1029621bc17bc6ef03de02fc17b841c83df03044f8831920aa032a058c079001607ec008805d00b61e3c05881bb914222642fb85cf178606e650281990bee22842f8880f03de4182058c1fb0256004415b403fa272032a008c78f001601e40dc81fb06120cc401f8083016200446cb805d167602146b88735068a11340dd83ce868b139c249834d02be3fa40de83728667021408586a30bea106436f4309837258740fd41bb83760dca01fc1b903f61e3c01f8f5085db4c5483296b0807f1e3c005807900b606e40fd805d0eb6365c01f8c4f033a042c35181a50bea0bb420c403f9b2e00fc2538b3a807f365c19a82bb0eb60214b7e84cf007e0bb69ab88dd03ee0d1c1b642bb8eb628640628f51058a32c44a88247248906e603c805d00b6002c3c788a1113202540dc80cb10de04ac15182ed057642ac2ca82e107220c161a98ee50dc2476c27642e1868e58ba15dc00b0f1e06e4065812b00f2016c02e88a11132025443782a301c2169c4f882e10576365a170c2e101810bb6005878f0372032c095807900b601744508899012a21bc15180e10b4e27c486e80db285203047fa82e1863209cc42542a38bee173c0d28017262a06741278fe5253224ec82882ed1bed06e63c7805d0016228402d8899012a01e41e8814b0372165420190ab13e20a8c06082e11c1a2fec00842e186320b82151c0c10632052c151836f05c30e7482a80be85471c840c841b98f1e017400588a100f206e441f8843262a1cc43f486e1038a24820dcc5b30f1e002c450805d012a01e41238309002e0a8c17081b9038a1b9495280de85c31b8436d81e301bd0a8e12389c10fd21b8204ac59310061d8c41c405d80f2002c317805d012a199c23980cb0b420a8c17082be8547002c04a84730cce032c2d08df9027602d4377886f13e20a8c2088ec101810a8e3c7800b012a11cc3178df90cce032c450886f0b420c0415180968603041c68c80ca85cf16841f48424812b002c02e807903f60b8405a809509061a8415842e190065a8204ac1fb00ba021c0428079001604ec3c780b5012a119490a82b11b960ef426c96610e822f0204ac00b027601e402d805d016a025436881070dde))) (q (q (ReplayFast.packedGroup 6 0x6be1058107024a05643c7810d035e426c43e887f066e0fc43868d23097633944df8cab19e6245c3f782fc835f04340ac81af0c7e190484d887f119e0cdc4a9870701e627ca0d7c87d0219057671a8168826707ac3ea88a5015a1f642a88032823b37e445280330852154403341118f1e387a043c3a1023a0e6c094808706f647e4154837502ba1f5c099811114bd04ce3e38a6b0fae03643b483130f1e0ac471a84b50baa174438a84cb1be209ec120813302c65eb20bdc7d703ce0fe42a3415d83fe021a08ec129010e0dec8fc82a906ea03fc3c783130f8e29ac43e864514be21fc1e887dc810f021c09482a906ea03041bc811d0f8e1f5c08680bf04d2079c189878f18e5047609480c106f202fc043878f05520dd412e815d023a05ec0f081e7002e42dc183810d10fe06bc1e88197090d05ee12e815d023a043406080870f1e0aa41ba800510fe27c41e8817a82bb0974086812901820de405f80870f1e0aa41ba81eb02ba005c1838223800a21fc4f883d1088612120aec25d021a1e3c70f82a90252021c0608379017e0974086826903d61e3c1ba94ed02ba42dc03394650aaa06bc0d991bb0446032a0aec25d021a1e3c09480c106f202fc15481eb000a21f44f8862f02ba06cc67382e484d3065c21d425d825203041bc80bf010e0aa41ba8bff0fa2103c12e88a50cda526c18380170b3247aa12ec7bd19c604943c7816904ba041a056c30d0592526a043c0ad020e02b4043878f04d21ef40868e3501a909a6043826d015a338c092878f04bb01d4655423d89ea5794b0b822f1c4a17d2071c0e1124e038a088c0612835021e04380ad84da03fa043c26d02520aa41ba8125018205a41bc80bf03d602b45ff90b7021a0ab40888677016a09741cd823d010e019c2c7854b0af2041c26c92de810f021c042878f061a0b24242887d0492115a12ec0b517fe0434092878f0c0a041c3a5927304ba1c3ca69425d816a0c34891911a82232ffc08682a9025203041bc80bf03d6021c042878f06ea1d7c088830d22360b24120848510fa115c317856f0736092631d81b2822342dc1568bff021a09b4154812901820de405f81eb024a021c1ba806728ca163c2a5855504460e6c11e86dd0bfe1d7c09291bf069a044471c81410e36095cb1d423da37e120a111c6050b9d02b60b482a9025203041bc80bf03d609b409280850f1e0dd4031806104460bd411e87db021a09a4070825d23521814056839b020e092405a875f05bd09260ac8693140611e4241845d0491097617a826f04ba041caf280b50e964382134c375055205a411e810d025203041bc80bf03d617fc3508269016a1f9c43e862f0dba15ec40e42698ebe13d4689423d810e021486a82d6844704a40608379017e0aa411188a5046f103c37f422386ea0aa4094806301820de405f81eb044601840ba831704da04940ac878f08b21f6c086823d0e8245a408380b50fce407c40d88190b0e22fc11b872b06ca136427280e701c217fc35085f2847b0aa409480c106f202fc0ba815908b209a407082df016a041c3a587e709ca1cac80f881b103208dc11e42dfac2e04a40608379017e0b7c302839b2376035216fc807055204a40608379017e07ac43e862f05be1b72172d1bb073509a62ff86a105ca201c13442e583d602d4083874b0fce531c43e426d8f1e04a4154837506261da43e387d70f6a059413680c102d20de40c380be84db0aa4189812906ea47e41bd818714bd0596156876905520c4c094826d23f20dec0b28a6a85830ac41d041658552079c043808506ea21f443f8cdf0c5e0f441cd8ce7090a115c71a816485633814531426d818204341bc80bf03ce38d40fa845b189e02d400186ef10fa1dfc31780050a2609261a6816513e1088e2108437090a10144f841f581c221fc1e8833907be33ec4f8887d019605943178ce6825309b41d08127044604a454281f504922a043b482a9062629441ba82b1058200147028a6d14fa065c2229315107a0b7e2b392c08563049c8fc82a903c2072413683a104461abc0948249150207d416f82b102cf005c3b4931502ce0ba450c859685bf09b411186af03ea0924540876905520c4c16f8a7d1006313c41e94211ce90b7e1d08e05024d0b06542831314a212141e886af024e2204a3180051c0a29b453e8a1908090ac67028a7c84db088c093812903ea092454091f905521e3c3578a85085e0b92111c12702522a140fa824915020aa41898a5123f20dd453c87dd08c61014111412983ea0924540876905520c4c0938a5123f211641ba8fdf0f8e0044594826d14f204a40f582590fb909b63578f1684d31d7c2ff9515256a090463f426587ee0fe4939425f8bfe5a4212cc8ad179e103c1fd8c212c1616549c59291285e239a124c3a11b52049a111c00514d907fe6d4969e827b175409e85ce83eb049c0f7c3a1036b2d3c1cf40ffad3e01e66d483a0807b078498a4033914a37e4372401191460c4c8b687cd18422f3c37f400b8f1e04ec005807900220f1c1538125021a1e5c3ca8033019600f40da808701fd06d60d1850303575a84aff90fe830301f48bf9059051a49ca01ec10710de27c4095813b0cce04940ac80b50e9610242e790391f3e133477c814b17820ac426c84df101e4f3415c81f3111627d4a5781808067004409d81250066) (ReplayFast.packedGroup 6 0x19fc3028159118e23e4469800503d60c5c22c881b05ea22fc1118071087a0b444e0836501c2039c2d380f31dc249a40ab80cf0c4e07cc25141f580f20564029893d0d5e043409480c1062e0aa422c887312960ab40058f6724f6147445f82cf0f0507be1f8816b10fd048e03c812501820e7c08687a310fe0f7c4f8893110e609ca04ec079018204340928123013a04320e3c21d04820a620dac5ff1382097c63f419f903205ae439800a81ff2064005809d9aee05d2023c079021a04a4060805504ba0aa422c8169013a011c07f86850159048e6c782ac823305ac0e340ff824a041c0b4858b021a1adc31a810d015b0014055404781c205a40868e7102d2043409281590226116402386b10d1e21f43d487ab1515011e086812508b2407c092810702d2162c0ac8113008e049408381690b161d0410586b30c5e191406585fb018a17446ee80ce813b0494083858b062e056408985d92a8e1a2405a8ff1015a1d041058d47233e1ae42c286450392032c062901f05a6377438c8717013a234c10784cd11d2019c06481f510f60d0a056c6891fe2162c35c86890b16407c023cd470b0a26fc46986451516232c48b892f00e2011c17e84eb1ce501e61d081ff01fe04a41bd80ad14a601e411d807707a2015412e82a906ea0c4c08c819719224c5400b8167048a442c4e28df082330154154831304761d8c401883d0ace213cb58811881ff0dd4154825d00ee0f4448c80fe815b0e840ff83a1036a08ec154812904ba0dec03c8a6b015a0e6c03b83d106ea0c4c3ee8055074207bc3b18a5f0c8a048c1f0831f086e25c40b38c91095606f46cb8f1726f61aac6c182ad09e621f43cf8c6f033e0d320f7ca5f0c8a296c4278c9d09fa3452091c7dd14be0ee4401938b107a12142bd81c90d7502b61dc8079047601dc1e8805504ba0aa41ba80ff03de0c4c3ee8763143203146cb84171bba079c06c84852716059c0e081230b8e051203cc2a904ba01dc1e8812906f60dd403c80ad14cd0a16452949b11320c346fc423b82520dec1604087938225da03bc08702520dec02a825d0552213c3a08077023218140628ddd02be033c53593590ba104661cf8753074101de094837b14be0464535884f12e221fc44080770c9606cc06a907f14a60ab421b8e0b1426274c1e1890911e60e8414282871f7a1d3411d91e0823304a41bd8971025621ac43782ad20fe294c79184371c160f0c0a9815505020a1c4fa857d023109be2fd82d30ebe37ec397415f8cce18142e784cd1df1021e07f839b02520dec12e82a906ea0c4c04387dd14be02b48608a6a815b0c4c3ee8a5f114652ec247862f0392456c095408782520dec154808714d62f3c67682a902520dec02a825d002215341d08b4f1c0a0e7c6cb8a62810f0e6c094837b010e430452f4087873604a41bd825d055214a445681eb04b229ac3be88810c5e056c0cb91f3109e04a41bd82a9074222b402a87410e9a1d4c8ce8a63073e4c546cb841702be124c9bd834c80ab015404381ee80ab0aa412e8055046e0434060878f015a21fc1ef8174815b021c13980ad0552097402a8237021a03041cf878f04c321fc19b870a840b1d1c38240ad86ea0974043805505520c4c2578203040a22b40f587dd0c0a02b447a91791dd6019a102c2a904ba021c02a80c1040605a4083839f095e08dc086878f04c220ac10285fb04de1eec13989310bf61d1c28080b5233e28342b580fc84df03642eb8e350969081614f80e10552097404380550252030418b8169020e0e7c25984bb046e04340ac878f040a07240f38eb50d721eec28082ad04e6202c42588d30b5624cc383420585520974043839f00aa08dc0608107021a05a40948317053e09bc07084b3097605643c7811308b221fc73392a107de0fc40fa80f501e6234c46787bb151623041568b9d040a236a137c78f09fa13ec8cf86b9039207d43dd827312610986154825d00aa08dc086878f1c3e0dd4154825d010e01540608313046e0434083839f0f1e123c24386ff039207843dd827304c209bc05a82af8e8e24c2137c763189e5802130c16901c20a7c29f8763262a39d4420423786263084451823684bb04a48fc82610181015612e886b00a90476101870480ab03fc08381250552021c02a825d023a05a4105878f19c632aa08ec1eb0bfe0474099425d84ba2114043820b01fe03041cf878f1262043212ec08701fe097407f80870252030418b884b04db21ac139425d818204343ea81af800a05d643989f0823b1f1408e404b81ea03cc0254055855203fc22c8129010e0e7c06080e1035e082c0838317024a05643c7805504da05d421f869901ea0d94642826f0fce08ec48388e304ba245441082fd0d0e0abc38383431f6e276a137c2a90252021c1cf80ff024a041c1058459018206bc02a878f215a206411d825d120d09b62c088c880ab1e3c3f78cab103605a417a82cf114a2dcca4d8055027505d615480ff08b204a4043839f018203840d7820b062e05643c78375138609740ba884b0b5216ac45e82110e0d05d608988df1212270c070815908b209cc4ed86ed169a1f0c0798175139e09b416b842106c909b60b4829f0d71097615480ff010e082c08380c1024a05641cf878f0b16161c0b481eb114a02b408e86050736080c3828273169a05d46918213137d)) (q (ReplayFast.packedGroup 6 0x7ac30288f4819314bc06441539a4a292209fc08517b504f63b8800b02b21dfc0bc8780825b2e04065412985ce0a0429240f58196378c08340bb857e032a047c08f0cce0b62047c08f016a37e43e782d2811f1bbc2398667019616844258df90f9e21bc08386ef08e6199c0658df9054a18bc3b8800b02b227c414e82e7063219fc34880c101c210449638de3012e08ac38e90e306a9015605a877100161bbc08380550c5e11cc333866b1bf2032c2d08de3012e21bc14189f080ab01543e384631df1015608380970e8e1fc43b8800b0dde2e6438280e1095e423c1014037816a01540b48037024a1dc400581070e96115203bc12502d246c40834037806e01dc04780a1a52602d2047c12b006e19bc03b839900f221bc4f888a300c6308444c840b01820c64435813b0dde045a03bc86b006e04ec02d886f13e2056433788a300c6308444c83d10256049c03b80b50006054a03bc66f1146018c61088990816004443789f101820f4403b85d5016e04b203bc0631842153493340378cde228c0318c211132102c1e88055014201dc1d78313006e02a49338763011e153409e40a9ad0e2142050c063184221ac4518313239e4a4c676904c80f33c9c78a84991ab5015633788a503d607fa00dc3f5079e006c0d9403381ba07743af8d1d099a132c033807d04820a4a010d24d00f900460088079007a028414f80e1006604a408380210fc201543fe80a90169015601087e1002201e4050803b055200cc18980c100aa0974156805b017602d43b193150efe144c07a88a3021a001443f89f107a204fa07ac1e10626210c7c58c150a9e07140de834c817701e401087e1020e004401e80a1053e03840548128804301e40838011007a028414f80e10066015412e811302520aa40d48021016a000c054c4e502b61782010c05b02d20c4c060831708b21d8c29d883d021a15ec66f80cb0042025c05480ba804303840b48159053e041c13084bb0042178427e8930804303d443f83ef07e228ba008c033035e00443b481648023015405082a900f2041c422803d053e05a407080330182056412e8129190e177480780b501e61ff415680110dee40740108e7117c905960d78079014205a401d82a900660c4c02a919d107a228c06a87191e2e31dc02d822702ca019a0d7c03b00f2035413940a180f20aa4019837504ba24640f5803b0b76096408680c1014206ba0adc35b0e590286456846923e6056c0cb403b80f200f4154825d00aa00cc0fa810d10d60ab400880e10b4e02840944011821a228c435831304e61bbc3b480b51b2e0044594803b205907d601e82a90066204c094807901820974089845903ea27c4111823102d218d407086910b4e056449383e71c6a39c464485b70f5a3da2118c03304ba0aa41ba8919079a16ea111c0790252030418b803d022d07d603c82c2835f101421d403d80f2046401e41a980f204620b3c7fb2d4504fe2228c90823321ac08681af01810456189876302ae011e7a494eb1dce1aaa01ec03300f2015412e82a906ea016c023815702d200f4118810d022a04fc98a88051c6a0404222856b023104fe1ba82a904ba01540198047007a04540ab823100f204343b1805b062604fc0cb8c72827f13d439b411582ae08c43b1831303c24c5441e81150ad2138c0d941158ec64c5441e873701fa13d4773813f02ce019440a403d8552097402a8033008e01e44f881a9135a00f408a41a98182228c0d44115825201e41ba82a904ba0154019804702ae1d8c156831301820c5c4d688431f16305424793151f4a15348f9854f038a06f478e8879069a0e6c731811482af1d8c18985bb23ee061c98a8bfb0d4644ea023c0790182011c4f88005006601e402a825d055204340ab81eb050a07be12c85ba82af00cc1548079021a228c4f8831300aa09741ba8157091e121c0f0808c82af01e40b480330552043415680b50006016c094815907a204ac0a9c4370dde1a1429e8e0b02a606c2046c8a308d64e2c22b88991a124a42023c0790bc601e405a80330552016c1568107018201540238097006a02340b440478dde0aba019c07900aa09741548047006607bc0b481eb114a0a14b058bcf025607fc1cd886b055a055c3af8d9d09925d2428492d083df01e40238125020e162c43582ad001601d4659419f820e3a040954033808e01e409282a9006622940b48079020e162c05a87e70e96067a019c079016a011c083812901820c5c12e82a903de0f445e7840d07f627c40fa81eb2c1600cc06581ff8c0a4b442e74033824a02d4083874b0066163c0ff80e109ca35940c241ff83d617fc912847d0b4221ac291403383d61b84019867f0bfe34c407041f58a6604943f3874b02b205a42c58e0b281a048c09541ef80f2049405a87e7020e1d2c023805504ba0aa414281690b16067e40c886b0015055e03c812901820c5c731839e82471d2c0a9815102aa26fc46987eb1c5a230437884df0e45011e03c810d0182011c0d78ce2810f17fc043409d8ebe02743c6887307660b4c8b9829a813b1c5c9bd807105a64852023c07900ea011a038c6050ba20b4c3f94047813a011c03c810d020e04940608123203e01e408680c1000a27c40cf8079021a030400289f10c5e097415481eb02520dd42bd85810b0e07bc0fa863b01961814ba386dd02d6) (ReplayFast.packedGroup 6 0x12400f84a713721b941de81b900c23374116882d1062090c13a416594c22d3c52b4155802a21ac0188667004205443e38cdd057603cc0cc4151804221bc4358113018203844f8827306323b840954113804203ce1968852802b00c400a80f30bee27fc16e8f2481e7005450286670bee173c01881a506b2008490181131f3e011415c86dd10d6270435082cd10de06ac27c93cd03e6221c07980b500ea052c09280c1017e27c4005813b193e0e0c1e9855f031e3cc2079c0f30e823772089c021002a281443780b70226052c06080bf13e20e0c18c8f1e802b0054018886f02a20384083812b0d26399cbc180b482a327c401080c106320384095826d1dc1053638787de802b1d3c018866710de0054302974721ba1cbc2e780cf01b21c4c266823f24e60834146934d08a6078c6fa40158042005442941138042082c079c32d10a100c60b28605022600840088667006221ac450886f025641fc718814d02b2052c0938107018204ec4f880f301c2235406c8c2102da3372079c3d30d5e1a44a7b80f3196e3f741e1846105b605440bb8287050207244a087f509c23e6c2b1414d80620594333814d0042181400881730042199c46a801102aa298488b8a56829b00c40b280210c0a00443338173004221bc83f812b10d61814333814d0ba20556437802120fe004405b80d9184243a466e414d9f222cba018c021002205340a5812703e203044358317024a056409d800b06ba40ec437812b13e23c8c1e994af21f60b6c01881551baa13c20c0c9ed012d05ce6c8872e82cb00840a681f102ca030405f812716fa052a0b2c02101820aac0a5414d8042051e0088852828308cc0934131ab6e0382017c57f0d061ae2010c02f0042214a022c54d0521010e57c8cef15f500be435802f0cce05a40a580451bf610440ed80bf03b212a431786850d6a05a2017c02f22de011401780430262050413980970822041c024820b028e038400583910e0e14fc1079150828f012420090ab140a17dca14834902e6262a0a0d0ab08021f442668d530ba904c6a358273012e002c1058130812b262c0334043817e00bc005813b008a052c01088a110de04ac4f8842700860f4485584110826223c2ca842b0b1217dc083827301c2254c73384e109ba03ac22f878105ea34fa021c09519b900be022802f01b6150c46a80e10086041a031c20b1e5d010e04b80450a7e0d8c095402f82d2052c01080bf00c600bc0058045028e010c04b827300ea04c66b69416805f05a40a580bf004200bc031c3d10802336c4f8402f80c600bc04b409598420374a2f402f808a041c0b4814b017e0764010945f016e04ec1c88191005e0dba031cdc9008b21ac022812702960254031866722de02fc098800b0276025c04dc5f70b9e12bc10589ec812b049c031812b067a45fc610837c80c70114139806309520254070809b1dc10256932814b02d2018c25486850c5e352c05f406382d204ec02282730016025c093814b02b2008403180e1053e21bc095829d13e2169c49385db020e32dc7f581b109b2310c29f406382d204ec093814b085a0114139800b02b2008495d80bf03b221bc095818b053a27c488f846107aa0f5c0d889ef1289011643591ad024e052c010842d00c645bc05f8045012a04c60708b6f013721bc14e4095824e17dc437829d227d01168b780bf0cfe011471f80e0808b354450285f7138203747cf818117fe4dbc03e822f04961d040224063829600840b4886f028e27c402183d12156336c44a80be8043008403181310cde05341ba886f00920254085898b01361f44114836681370dd404d884e8217086c0b9409b8e825b24838409594760e2454f4063826219bc031814d06ea369c06d81db0436175426380fb2f5a06540a0825703a9018e3d880950042018c114874e80c704c4031806506ea05340248165012a454404d87d106ce49ca04dc0490136042c13b824320ed059604a8021029a0dd40ed834f10d6083c1ca822902ca0e245258b95148905965578b95155104c61ba90ab06a20d3c06e94c8812b199c1ba88a1012a42ac1a8889901ba308204ac667164621ac09588a1029a0dd42ca87cd085617dc0b28305012a04c20b2c8a111320b84098816510220bbc8ee41659072099c41f410b8092026c13d4021829a059404b8021020e05340b2810b01ce49f405a869302550596a83822928d6037474990aa821f08fc087410b812e06bc010c0e102560534083816501b601240858dfb10de0082085c41129fd00860a6816506ea06141a7886b0042083c09d800b03ea042c0c8836b096e114c5fd82e3253209e405a8741170d064611781bd032107d693e836f016a08bc0dec747193d06160a6816506ea42aca1481bd02e601f40fa927d06de02d41178747193e06120fac10b03ea0dac93a822f0322005c3a38c9f043204ea0fac3692746114a0b9c23f02e6332a0dec5cb098e262c4e8823f02e70dbc13881c105c6114a0b2c37506a60d4416284012156104c6fd85d10baa131c74789d1021248fc0b997ac829b0144932816501c205340d7c953025505960b281a8829b039c0a641a980ae3f2a0a6c37500a206a406d816502f2015c09389f106a20f448558e0b0cde05342ea84c706a6086cbd641a9880242ca02bc37f00ae29ea0bccfcb0295059671d805082b7)))) (q (q (q (ReplayFast.packedGroup 6 0xec06c804b10de27c4095886b018201a4008809b01d103662fb80d881d302fc3af831901961684784409b8bfe053201dc86b0096025c03b800b027600ec0658667013500ee025803a80ef05e443580e9009601a405a8ce3001601da074c0e90096032c0b4819f024903a6025886b19c6002c0b48125020e03a48d880b481d305e4435875f01d217ec137872f0fa648b2074c04b02d2004443580c10256012c05f8721024a041c2c58127062e338c09d800b02b221bc4f8843710b23c8c75380e901da328c40e82d1036208042784179809602ce435813b0096025c0b48063824a018c083404b809605e43a7404b8096051c427874106064622025c74f030602cc000874f03061ef460b96a1142a012a059c0010092305c1cb875f2da602ca0c1c74f028e05e60898c1682bf0e1c5244155947a0e1c52c414d829a0004b05888d0509053600083af03d604a406c88a50dca1b7c214856917fe16645d292d10e3a09ac79f8c5c81b3000445286670b9e10a426680d8827b00048e789c08267199c00088a503d604cc0ff8ef880eb199c03a4129931a0002089c263000103e60458e871ccd02f62e08a37017a27ca06ccbff1df1029628185f7033501d6000979b10ae0202017c00102be18140a688e080430e4467e400190d6029403a8021000200bc09580cb02d21a1406c80b5000603e41e040d9819616840b486310f8e34dc6cb40a581e600bc8d68074805f00bc0958001004205a4051c0cb0aca025a047c0cd06a5010e1018182805f05e4095811300ea204c0108001005e2be45678b070c62213c2d085bd0c3e1acc24a85190a020ff2017c02f169e2b02017c00100ea044c0958e591812168440986e9008618c44298b4f070a029442585bf005e187c35980a30a32163406388ed1285010e010812b1812010c521808f14f2091c06c839d06de5dfc56e4113804204ac342804302561a14010869115ba2a9c0478a7901b330240d38a4281632d3c55f408f803e489a03ac86b011e00840b48ce300ea002c0928cab020d023e3a7884f10a61d045a2832c804321ac0aa813b0042023c00580010196036405880b5020e378c04b87c7033103e62d0813b0dde002c0ac8129109618f41928327027902c60aa886f13e2008409d808f0002032c06c88a10256168407c832b0226061405880970f8e3fd46cb82ed11320b1419981df082902c608384bd034e02c20c2c15502960f4c18c800101961684213802101c21a44b1f80970f8e365c257812d0dee1bd42e083c307d20a0401340f982aa008406c80f90181060e42594a70e15060618e802b294e1c220aac15501e505fe54a874d1511055601091ad02a905de3a287f11bda0dd41f2415582aa05b20b9d2af072610e20b6d687109d0556079802101b203e63b1851e81b321ac07c80010196008409d815510de036409585a1042e22843e3808f11320f4443789f11fea46b41078ccd0181055607c827300020546065886f053a1582089cdf71de903e6010805710a603668d6801080af0ddc02b88528193052c1c18329017d027e4cb834e80bb11f42f6402190d60082025c807034500f642594a7171100be2d08f4a8043008409d8ac11b522c5a010c02110de00bc0258001013e052c08389f1084e01743a580b500d200f202ec9f1007a01a405a82091aca05fc11784d90632203c02e80c080d31d7cb5090ff05e202ca01ec9f1053a049c0bf80b500d2083c11480c1007a325a034c75f047a01a4af7409f8002213c3a091890eaa2a7c5448c091476097c5ba820f0452326452b402190de00bc0258001013e002c08380cb01c2167c7cb810701c2434c05a802116761364733812a80431d7c0a5800101960a74093802116de2cb40ee80bf0aaa217204fc02f0096213c3a08755153e214c1c2837f14ae36c4538404b824a2abc025874110a60eac1c28db114cd012e4278124805f0004105874f001600bc065403b8276002c105802f83fa0602010c59f0fca03040a58159002207c4093831705fe36940c1903b226e329c50d804b2222390c40e40159842199c81c85cf0326440437284a7104a1cda000c86b02260084060814b001604ec43789f10632000405a80030dde52bc3bf884b0c3a04aa000c11310de27c4010814b0002005404f812b005e0dd45b4803a805f05a406083d3020e00bc0648ff5041e325a064c00b024a338c6668fc1195500be1e983190fa61f1c6fd8125067e217c05b88d5005d027e089814b10de27c4213802101820f4c18c813b002a0a7c0e683c305020a1c16a812a80c30c6c491403194ae3094531402f82d202fc0ec8159020e00bc0ec93db0396119a000c86f02a2008400a812b0226052c08380c1012e00041ba803b070602fc0d385fb167e040c79280b509b215cc27187470dce07146e283708003041c2d980210bb200540b4803113e2052c1ac81690d0a109c06083190b663e0405f85fb167e069c26c80b520763c6c7b187470dce2ee4000825080631a140a589f1084e03041e981270a923e04a7b853d013e03247b180f8803f2be43a98aba802b00c433380151142055450285f7034a018400f92030f8e06740dd86de803f05540188015003e01862fb86670b9e281443788a1167e27fc06c84a709f230841518cdc803f008433381550bee173c00a8031034a2814450893b2406) (ReplayFast.packedGroup 6 0x1b6000801500b205a40658203021a1914060806d00ea0ebc0468d7b022902360008955021901d60008107021a032c0b48645012e351405f406d800204340b4897b01c10156000810d02d2191444083ef1a7a025c5ee805480b3214c1968011252605b201ec8ad03d64454283403786320c5c4f8914d024d005601e8097002a02d437380cb0182041c1018747006e004419d859f0b42038423e92c7017e0e0c0a580d5013d00de00080b50e8e1b9c0868159006e16942d1805917120844460806d0426015432688d280db193c2e240598002043401b85a30e8e378c013c7af0f5a16e401340378e8e00da02ac5a500561712027c5b91096426c69e81808087040c5048506807b00540b640378dce00f200ac037019600540218203000217fc08687631a2613fc027804d8c764042021c001006e032c070859f0182025c08680150086004c0088127062e01540a593b51a8232f484b86eb0426013202ac0010ec603040868313075e16ec0c38268809b01340134043806e09cc00580cb01c2167c0608043012d013e23e85ee802b000402780bf01960054060810d0186004407281b3040d013e0b2967b18262d3c51d404b87f2026a01dc001169e2b1a01bc147002b000400a80f302960434060802f9692004c0054015915a0c4c1cb806906610006017801500da000401780150f8e1da48b6831300e90056437803b005e013c025804900b2004400a803700aa2b7c88b8ab680b30004451840b17ae269c865882f03ca308494890d480ab04ac34885a710d600bc027803b009641fc425940f0dd23d82025c0011146012a027c02f0076013c00088a308162f5c4d390cb10de06dc610808c809f051c01b403b805e013c01b803b01622c12027d293000100ee01b812b19da1c84027802f00aa00041cb80370626228c00a803b081633aca628c21079500ee390803a80ab00041cb83fb08823152027c037005e004c0b6403b807633bc56f403ba5e6169c01d81772a4900ee6778b06806f21ac139803700760542025c1eb03de1a2a01dc02f0002025c050801501c221ac09d87f10a5900de4358273002a0384437812b0b4e013c000802f10de27c44358273072e4a4c02a803b01820c6401b403b80020c4c451840b262e02043e68058806f005408b812a805f00dc00a804b01c200bc065859f10d604ec01d8127012202d4089875f002221bc09580f913e1024602580010dde049c0278583174100ee025803700020e5c01d80b50ebe5b2201dc04b000200dc37980c110d604ec01786ef025621bc4f88319025900be01b801500960384000845910d6002c09d8ce3020e00ec05a80910226049c0608011062e04ac2d38691015200bc68d80be8153038434885a7020e04940b4858b12a63e5c078881d1fe2390c0714091809602d43af814f000100ee02590d3024900de02580b30096082c01b804b020e082c43789f1012e005407080bf10d6002c09d827319c604ac2d386910e0a3e5c3c08d99096603aa01bc86b001609cc01b8605026500de08e8096802b000401d8313006e00543e3876922da01b403ac00111461f1c5948f1680db0004451876911ed00de00088a308160e8c4d38bd710de432c0db8c2106a222641a782251bf224dc0368173011900560578001007602a443788a310d6024400a8313027601d411b85fb075e00dc5e7848f18aa078421c808c80eb000401d80910152228c4358015016a000c03a839700b6025c9798313020e1d1c4eb80d900b2123c62a90bf0f9e30840c9836924da55f491b40d98002103c4489061188a175203ac0bf018221bc4f883190022049c88f8074815f00540b640a990d6005401d800102da027e9798097020e032c02d80b50e8e31f2049ca6119de298a048c015000200ec45180930122199c2fb8a05296e173c04f813d18e230f204fcec7027e2f0a049c00103d608dc1d785ff07b6419c77c40918256005401d886b00aa02445678ad102aa37b2048c09310de0154b43809f01220e9c18c8327064a29844b88a5714c6378c3cd879d0b422f0426f88bb119e18f468c409f81520152049c5a12b3902460af8a6480ab000402a813a80d30794224848c802b000401d831311461d8c00a8069141a313c04980170fc20684048841f038a5382048c7630002053c435814700eb0044095886f00020564060805b027609cc05f89f1194606c2034c075000200ec189876300ee051a00ac03b0ec6000445180690cce17dc00a92670b2a3be2034c03b00020c4c3b18077002201d40348acf222e2ad2034c03b0002027c189876300ee00440488a7b148a29844378a93086e00ec000876300d23a9a048c0750076027c00083130ec601dc43580910255027e0008237075e055a04dc197091501a684c822f00d102462d080910136295c6a08a708137004488b40919f221ba4560875302a501d6000803b06261d8c03b886b012e080c139807480ef0e5c0d387ca80eb000401d886b00b60044093886f13e210dc3b18ea7045e1c2c034c20f012100ee01d812900d1018e031809680d3012c4358ce30016025c0348169024a33040834069800200ec20580751b2601a203ac5f700e901a601d8069009621ac04b80b5001603d2034c0010746102c057809f2f3500ee02580c100ee00ec435886f025604ec4f8831901b2032c2d0851500ee)) (q (ReplayFast.packedGroup 6 0x3a1406189c1002e019c03085930242538a01fc0c101b2001c1ba8011007a005402a8005074d00de0b0800706ea004c1968011007a0e1c018d46f148d00be3b480f70779004e00380110026030402d802f017e0e0c0a58031006e024408f80c300c100de0098169005e00fc018c007018206cc0a683a6805f016c0098169018203640038011005e00c40a5843102ea012a018c16901b245347df89f0805f05a406c8375006e032c322817f005e00c202dc01302d20304003801106ea005404b8037017e0e0c0a58177020e00fc921819102dd00fe06c8635035900de7938d5b0ae60b72017c1031411004e0b0803f000e004c0178813070e02cc4b6803702e2055201fc03f02c1010611f8ed8807f004c0d9813d000d00de003832d0022024409e401382c2001c008832d229a040c009802f06ea00c4037815f0c6a00dc08e8a94806f00140a3403193f60c4c3b481030ad617d478a8a8f0aea13bc2b3883d0fae058c020402f812600540178007070e59f4523402f800e0cb4008837500f1004e1968a090021001e0178007002605e2017c007006e05e4017885301b2030405f80cb241a0382017c031030606340174031800e05e4018801390a6004a018c183006205e4003802f0316214c06c80cb00b646ea009c0d9018200fc0a54007802600bc0188a19006e05e40c184170cd2001c0364013805e00dc01881830026020c226808514321d6c20b8c35048e068c33481df06e6070c0114083805e0cd40184013806205e4009800080db214c0a04037810e00bc0c18031006e020c0368139026a214c09380d90182052c05f9595019504d622690fe810f00bc0c18031006e020c036813910a603040c989f080db01b401740838eb6313c2fb969100da020c35181a5010e17bc024813510ca479a01bc02f006205e40c1803700da04e442980cb017e095406c413981061d6c95f81b480db1d6c62788fc806f1d6c62788fd0bee22b43ad81e50d461b7c2f7921500da0704a8d40318062214c0608037029621cc025c16501b100de0bc8853056e214c05a80c101b200c40bc804b019600dc74680be80c3050c06c4037806e0ad40b7404b805e060c0bc8031115a214c05a80c102b203642fb826510e604ec0058003009618bc3349215030a1f5c18882a50dde2214292877f07e209f428b851b0596234c030820f0e263ca41a0404b8bee09940ca88ad2172315c2e78017032e1334185813900964d4c0c0417182e2050a0cac6a303ca22b42fb88f50dbe394ca8940318062026a0c9c0cb01b228b405f4185a42a0c4433487d7018a210c59486bf09f2372a036c66916ed00c6018806d0309063e12295b4831b22b423184050d15062e3ad84f70f6a3bf44f14027915a1da41898069004d061e005887e800f001c069856e830b02c46128058804f1ed4013418390a605a40bc80d90c6a03040c68169018203647df89f110e6016c71a417f829601ec0bdc00b10f9002631d8c8f0011058618a8a6282bf02c4702805882a7001454a81479c0a2a2207dc441072e1da40bd8ddd018a03ec06797ad0e2e05842668416812311041cb8769229a274475b8ccb10e6031415e87d707f24f2c70c83ce80db00140bf8850805f057c0b9874110a60304036802f01b2052c093814702c900be42980d9018201b4017814a80db056c4298015115a4a4c093815313e201b4048823302f1057e429815f02e5051e2878d3a8123005428181970bee1d8c949806d2d22051c04885ef0cca19a426890610ba5051e3b183131382319c2ca86ca8123315c36f86db03d207942ca8017080a019c147809080ab0154220814709de50620c0c3cf1fc242e20bcc85302ef036405680c082e7214c0ad86af0182025c06c8159002a16cc0b98a1f027505ce429811882df21cc09d416b81b2052c060809b10e605960058b4882bf025c2ae80b482b7214c0a8c16902a227c406c803582d600d20a9c85302a303040a6c00501b1051e92491cf2b7904fe1898763008d000600084e6827b0004293413380020bea03dc00100f5003e000800e825b000491140e580020392095c001089d04a6000968a823b0004b574117800207ea08ac00123bd044e0009306821b00040e740f9800242c2075c0010fb503a6000816e81c7000454240d98002043205ec001156502ce0008a4e8163000458a40af80022ba2054c001083502860008b0c813f235c4898c9f21521e0204dc001077d02663d7899a81230f3c4fc85ee811b1ebc43f82b30e0d01b6456806c80ab17dc8e7805480db1a2c0ad840480bb17dc02e4027915a200441c883b0b26009a02cc001158d01564e085ec809f035408240478f1e011c082404b83d2012a013c30b002d00560008015004e073c02780550002009c04b810d002a04940608b4b029501560138011012e005409280550181013e00a820b009d0156000810d27c2318c4f8404f8002009c04b810d002a049406580c102b244943d1887d1a7a16d402780990179009e3a7801580aa0004013801100b20434065801502d21914060809700da02d4083808d012202fc8a681ac812300045ef810c811b0004086816902b227ac0704075a5260042013c02700ab000402c814b002a05a408680c1202a032a013c001002a01640b480cb020e043432280c1012e01b405a87471bc634642d1802700a9) (ReplayFast.packedGroup 6 0x1d8c4ba85bb1232498c2ca8e4f2abe4c540e281d2808f02a403c885306ea00e400980b10076011c04980ef01020274322895510fa1e3c0384081800a01e403781051c6a01f425f898a80fb020400240478152214c1ba80b10026011c0be807d00f200ec4aa8075109d01f600283130ec601c43dd80d703ce316c0a291732d95011e0548079007601bc0828027800a387c98b4013800a02a442983750ec601e41898013004e22b4024882f031e09ec420884313821ff498a80f9058e0882013c8530162004c01380a900f20dd401c83130ec6012402392cd031e0004068809d0136005c5a8807c813713d42f691bb0ad501f606882890be215ac279928101ca06fc47d400181360014037807f06261d8c040803d00fa005c39a91e7098e000424f84ac81370014037807f06261d8c040807d0e6a17d4000856a80fb001401e9515107a01f42a7902d0ba900f640185911079009e07183810165004e05480b110a60dd404d80270ec6004c08084ff262a1cda009c85306ea00e403c8013007700ec0504039800a09046954013800a01e41898763008e00f4429837500264c5400b95151bca45cc12280cd1be20d44112846d0542442a009c03909e617d400984968073001406697ad002600e201ec763189d009e01e8026816302a442983752c5d01de3b1831300ed02be399811106ad02b605e837f01c502a6429837500aa05b2052c0050f6217dc0d2917f00620d3c054830f246e08fc12183bc813f001493194a5293a4e2c1788bbe813b29cc1c08a3c805f001404d8313115a17dc8bf8031005e48dc9c585c903ca25aa04dc0050bfe07ac2dd89190136071422b92630b2a3b14833405d915a17dc232805d18ae2f0c2e7409b800a0eb448c409593fa48da049ca790702290a048c0050bf602048d085532061021e00295bd076902160028391048e49f40d392990092042c0844033800a077468e8e3b022a1554024806700660b246c04083800a1d7c44d4079800a1d6c44d4075a5c61d4ca11403d800a1d8c03f83a30bf6055c06d80fd0a1a585c271400f800a17dc95d90b9001e173a004c6410c7e233c01e800880b7001403f8e9d239e020440380650a421e344ad829b1b4e016a022c0050bee45fc018850307464aec2e78049008a451c00b8245255101c63fe8763062647dca75883d1dce3d22037c0050ec60c4ca75808080db44d40024069915a0794249821480b700141c8810e80b30c7c753835f01da26ea02ad2c50009012e00287ed0452541c38e85cb001d010e00080419e26001201fc137000900f619388ba806f22b400285f722fe069401b8a8f088e1a8462b931d187a199410f9330806f001437d838f0bee45fc50883ff00ca215c61e83c9138100c600282250436485404a402f800a0c4c4ba83a30bee52944d38bed0b2a199442b897f03ca315c9a58e13246d009e00280db257612d425f83b0802b0cac00240098c7e190446789f500290016004800502d5004605e8c09016500260798005801203640138005005e0042013c009016a030406c802701c2041c34980ac804f00240028037017e009c00880c1007a015401880ca806f0104013800500860042013c00901b200140088027005f00dc0604027801202d400480c101b200bc21d4015920a0a2a002c03d0096016437c803f02b60014004812501820364631812700b603842d38691020e01a400680bf00da032c00a80270c5e363c09d406d8b4e0c5c425869102b2036431d8f031a2a24ac27e80fe80d3001406c87e119c608cc04e878f004e01868dd80ca80b70024002815b007e0164025803d01b221cc153813b000a00243af812501b2363c8dd862f019600542fb8503217209940cb80a5030258444e04059800a082c0b9403f800a002409280c101b200fc065814d13e2012c8df816e809700240bb4031818600c201fc03f00830024070809b016a094c083403f82b600f41dc8009000a049405a80c102b2036402a8107024e1d2c18b81b310e60a9c09d8d8f0dde1f9c31786410c7e42e405b833f07de027a01ec009013500de631843a806301840d9402f800a0024092816901b2041c6f9816e802b009c3028014804f071c2b792150f820b4a00ac56f0b9e01c4120821d288e133407540139c6a004a004c853002200244278741029d004e8dd8acc8013001460b4007a3a227c2002c005000e0024196813303ae07443fe81868013001c03a8005800e00441ba802f002a030400280bf0706052c18988ad006e009c2318769076e22b43eb812903d22a3c05c848e800b004c00a80e1018200bc018814b006e00f4065815901b2204c0028009015500f602587690f6a03140698719019e089c9354037802a004c0708097020e14fc00a8118806300c4017401582c200bc0038387065a00c45238007065a00c4456831300220dd400a8463027a11045a14015800e0e1c1968031002a29142d98745070e25b405986af027a287c4398a48806322b41898007002216ec34581eb151e02e42c98769002a181499b86e522f24d2a017c15102c2001c1c3803102da001c009832d0022204c01b802f023e00f408980af016201640958c86807b06cc5e58170806f03ec017c15302bd004e0038011002600dc06080c90182001c0088375115a00f405f831300d200fc3b48463008200bc02480cb19b2))) (q (q (ReplayFast.packedGroup 6 0x2694980038022004c00480030196005400591ba801306cc0044003800602b4004c0110012052c4f8802f002b042c0014009807e000e00880090006038400e869104b6032a004c0110006007401080b50022025c00880e10296204c004809b0a5a0044009802d01c2169c3fc87fb002a21f444083ed00550056009801f0c8218fc4df8011017e03842d3801480570044009801f017e038404c80159bb6270a004c0110026007c07086910b4e05a403986351f2a1414440920f07d608e468540038022004c00f801d005600540048021029602d404b86e7008e00c409388730276002c001887d0efe00f6320861710963694191802d128100c62fb80f3006201d40d280db1d6e031c0f692151382015a015c011002600840a58015017e05a40ec8c2f003b06cc0044015802200740048021029602d404b809b0366004c00880cb0c76168419481270dce21f43d787ad1096268c1908d95002a00ac6e98106803b004400981690042052c00e80cb00f619140bd401d803a043a01bd1d1002500a60a58b3113e1002600880130012032c010814b13e200bc1ec877d01a9002600f8013002200840a589f1005e1dc41ec80b5012e1b9c01b802901c21a4477091d118060c943d785f9001100a60088037004200a404d80bf007a01440838011003e02d404b8747024e052c4f884270dce09fc5dc85af0b5a016201ec075014900de0088021029627c406a802e80530044010814b13e200a4017c0110026002c8e840298022004c4f8814b02d210c406a40218022025c0108029005e004405a8873001600dc00880f4806f004401b803c8077032c2d0863b007500be010802f008f004c00880cb0b4218ec05d403b80220c02017c011004200bc15b40378812041a017c029006e0274017402980260044010809702d218d40238873002200840b480a30026007c00889f1012e00840b48635008e116405a8029024e0a7413f84370b5e16b471a8d4f20461c0404c88cf123e22ec11a8ea706ca02c408d915a805300444f88813005201f4299803a808f00440098dcd027500ee0088013003e05a43428635012e1b9c07085a71f2a212c732806b190e0c9427488bb127e1634b9f402980fa1ee4032809d062602448e780870ffe14843c6895b0129008600880d50016008405a80970dce041c10182048043008402e80d50022038429c8096804306cc0088169016a27c4010812700520044009801f0196191404b86e7020e080c3a38de31772353c68c90c102ce1ebc2d283e3137e234c4e188e90b8a1e2c05740298026007c0088021053a049c4f8816908b2025c05a802901c22e2c13f85ab1a9e1c0481188cf11ae22ec49282350116478407880b080530044009801f0b6602d404b86e70bb2041c3a380d50016023443e4021802202d400880130172025c083874701aa037409d401f80220562009c0d90023008400f80110026030401d801f81ee0084009801f01820014b2a401f8e9e007c42787410206214a00fc01f109e42746048028803f007c009811f01fa18ec4aa804f01ed007e00f804712a900a64278021148a1d4c51d401f80520084b2a802901fa03dc01080490c6a213c00f8019213a0344073895310a60e2451f40fd8366004a014c0f700de00a207bc16d01fa213c3a080f681fb008407e965481db02cc3eb80ec81fb05b40608012817b17dc07989cc815b02843b481150f921f5c05980d2807b03f403e8665021100663b185f72d2203cc02f8031048234a463a801904ea270490a882710521b6a014c013015a00843b180fd00fa00a4189807f007a04040cb88ad017a22e2046c87f03121c1c0469389002a231c7ce81f9109502f670c80bc808f21cc00940218042011c03880ff0e9d046621980ae8043011c60b40058042001200dc01b000904566198004822751ac00241119b020012087d2bb0009017e02f8004803b0074002410b98320012084c98b00090416417800482072d1400241018696001207fccfd000903f61c5800481f738ec00240f99d32001207bcdb1000903ce8bf800481db4dbc002407f80fe0012075c1dd000900a62588004802b005401440e5aa0e0012071d6630009037e00a83f281bb259c00240dba946001206bd4790009034e9ba800481a349f400240cfa4c60012066d283000903268598004818f464400240c5a13e0012061d0a7000903067148004817b2e7c00240b9871e0012059c0dd000902c600a838c815f005406340ad87ea0012054c21f000902861148004813b0e8c002407587220012038c3a9000901561d28004808f011c00283a900a9015e2ca86dc808f011c02b884f000a0ea43a096c92d0d011e002804700260fd4b5240478e9e00ec002801307ea0e9448c9433023e213c03a9687008e2554027cf6500e1011e002801307ea50cc1d28919109e01d4027887c802700144298375008e33f4009408f800a369c0ed812d025d01160028045242a101c9ef4089800a17fc11481eb013a1efc38e854d0aa6132436e808f13820a5c044409d800a498c6c9409b8f620012009c0130e9d011e60b8013800a214c1ba80a90162004c02880ad0ec6011c4298013016206a2023c1dd045202ba009c005002602c4054885306ea1d8c1898047115a024c024882f1082210c98a809f00fe155c0f280df20cd024e00288ad0626) (ReplayFast.packedGroup 5 0x240a581d90b161ea43d5800d024e14443db85df173a0be43258024801b00040088013001600341538e1f022500364398013002200240a58015019627c400691d0802b004c0018011001602d4083801513e221cc09d8df302d201d407280db016649cc20481b2802b00440058009029600bc00a8075018a000403a804b01f2035a00ac0030022004c004814b005e041c0b4858b233e0352006c0010026004415380d510e600a2005c00100220432004c0010022004c05a810d0012002c00682a702760304008800300261bbc3f3829d174221f430b877e801b0004008800b001202d4083810d0006004c00f8011024e1d2c3f380c1013a01044f880cb0c763a04867888102d203841f08e2d0112029a005c0110002043400480110026030407280b70086050c0654009800200440018013003e02d408380d502760a9c3a5855f0dde1f9c08680c113e232cc2c3849b0efe147473090211949000e0008011024900060088013000600243ad800101962344008800b000601e4004c0110002080c00880130002032c02680110012002e0a580d5001600dc05540098012003400a8049115a00040018763013a0c4c08280e3108204840349314802b0034004800300aa024a006c00900060034024847d115a1d8c04e8313020a038c421884102424c540f28022801b11f4456805503d617fc21a86df0b2a048406783110fb90026009801102d200040658003027e337a000c0110002000c3ad806d002a02f407080090b4e1a4400b8127001a03ec05f40178002000c3ad806d002a485405e8a1900ce03b42ea84cb248a09343618334802b004400981690002000c0048e350f1e03aa004c011002600240a580150016001e0d98006802b042c0004009800601e4000c011002a02fc0108001024e04c400c801c80030044001802100020384bbf80d0800300440018009003a000400a85030bee06940fb80f3262a005c0f6824f1fca465494c83730bd6017c41993d501524852004c011002a02fc010801b01c21a442d380091a36049a00dc01d0006000400a80770a0617dc0ca8197002e03cc013805f052a006a013c4f32a4e17c2010c1b300010076008801302d200d4000c011000227c400a80bf0042052c00e81270032525c07040198006005402480188043000c3b18313252601fc45691f71086165404f4001802600440b489f1002a02fc000814b003a01447e7401d800601d4b1740018022004c001876302d2027401c8049031e4b3400080ef0101005604d8013002201c400a80c907a221fc4398116802b0044009801502d2052c4f883d902921b1200ac0110026000c037800b004d)) (q (ReplayFast.packedGroup 4 0x5e0078011027500568e8814a801f21cc00480110026003c041814b13e20f64005887e801f21cc008801301aa025c01d8009000200444f880d5012e002c0078127006e052c04e801502d2026c0228232802b000cb6d8012801f002406880cd048e01d40e084911012003c25b8453010a4de40479206801f002450a805a801b002400881f70199002e0018013001200443c787a301d6025a004c017002a0044001801f0026002c3c780a10e3a12bc3d487ab0f2602d4083874b001e032c00681270012052c3f38e2d1b2a233c46984d513be23a400c863b097204642e140198002004400980d5054d005e000801300220a9c00780cb0012052c017887d049227c200ac013002200240a591d102e9003e00180130022000405a80150276041c6f981690e960a9c0048bc110fa1394317800f01c10056001801f0002004c0088015001603ec05f8017020e028400681270012052c05a80e91216038400780bd0bee18bc3328f530572220c06989f0802f004408381690022000c8fe80b4802b1e3c00580a101f61c7400a80130002004400f80030016133408380bf0f521eac00681270012052c05a890b01c2003c23285cd0222034c1e889f10246382a00ac01100161e3c050871d095e030c3a081070012003407d8051017e05a400880030026) (q (ReplayFast.packedGroup 3 0x1c0028127012e09cc006814b10fa00f4510400d800211641058011002e003c000801f0006004c0068097000e338c6e693650c8218fc8eb80de801b0004008800f0016004c00b800304e6025c0038ce3077621f430b8a20800f004c0058011001a001c0a5400d801a020c004400d802202ac0078013003e002c0018011002e0004139809719c60eec43e8a210a6e4d943808b7307c6014c4678287129a277c0318650800b002c0098011002a01840048011002a03440738005001a254c070400d8026002c0088009001a140c0ae40158366001600480050016004c00889f1002a00440098001002e025c05c820b01b9) (ReplayFast.packedGroup 0 0x440058013000e01840078009000200cc00780110016000c009801f002e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h59 h61 h63 h64 h84 h100 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2836,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z808 1),Z3988,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1514,Z2259⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,Z4073,Z1013,Z1013⟩,Z1630,Z2383⟩,⟨⟨Z507,Z3491,Z507,Z507⟩,⟨(R u84 Z1190 84),Z4144,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1811,Z2557⟩,⟨⟨(R u6 Z647 6),(R Z3915 u100 100),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1385,Z2017,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2885 u64 64) u184 184),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z4004,Z878,Z878⟩,Z1534,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z373 1),Z3304,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),Z4091,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1658 1),Z2413⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3583,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u57 Z1231 57),Z4165,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1881,Z2594⟩,⟨⟨Z686,Z3931,Z686,Z686⟩,Z1411,(R u57 Z2070 57),Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z928 84),Z4023,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1561,Z2339⟩,⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R u70 Z1097 70),(R Z4108 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1715,Z2464⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1923 6),Z2647⟩,⟨⟨(R u71 Z729 71),Z3952,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1445,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2786⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3099 u122 122) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z986 84),Z4056,(R u84 Z986 84),(R u84 Z986 84)⟩,(R (R Z1610 u64 64) u160 160),Z2363⟩,⟨⟨Z469,Z3386,Z469,Z469⟩,⟨(R u71 Z1142 71),Z4126,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,Z2485⟩,⟨⟨Z612,Z3896,Z612,Z612⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1973 7),Z2678⟩,⟨⟨Z771,Z3968,Z771,Z771⟩,Z1490,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2845,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),(R Z3992 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,Z2268⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u125 Z3187 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),(R Z4078 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,(R u63 Z2388 63)⟩,⟨⟨Z516,Z3501,Z516,Z516⟩,⟨(R u84 Z1196 84),Z4149,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R (R Z1820 u44 44) u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),Z3919,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1394,Z2025,(R u125 Z2735 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2895,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z886 84),Z4008,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1539,(R u125 Z2305 125)⟩,⟨⟨(R u1 Z383 1),Z3308,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z4095,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),(R Z2432 u127 127)⟩,⟨⟨Z554,Z3613,Z554,Z554⟩,Z1237,Z1890,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3935,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u84 Z1415 84),(R u57 Z2078 57),Z2767⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u57 Z2928 57),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z935,Z4027,Z935,Z935⟩,Z1566,Z2343⟩,⟨⟨Z443,Z3351,Z443,Z443⟩,⟨(R u70 Z1103 70),Z4113,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1725,Z2469⟩,⟨⟨Z578,Z3706,Z578,Z578⟩,Z1307,(R u70 Z1938 70),Z2652⟩,⟨⟨Z739,(R Z3956 u100 100),Z739,Z739⟩,(R (R Z1453 u61 61) u157 157),Z2156,Z2791⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3104 u122 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z992 84),Z4060,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1614,Z2368⟩,⟨⟨Z477,Z3415,Z477,Z477⟩,⟨(R u71 Z1150 71),Z4130,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1760,(R u57 Z2493 57)⟩,⟨⟨Z619,Z3901,Z619,Z619⟩,Z1365,(R u71 Z1993 71),(R u84 Z2686 84)⟩,⟨⟨Z781,Z3972,Z781,Z781⟩,Z1494,Z2205,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2858 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3996,Z854,Z854⟩,Z1525,(R Z2274 u100 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u125 Z3194 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z4082,Z1035,Z1035⟩,Z1640,(R u63 Z2394 63)⟩,⟨⟨Z526,Z3522,Z526,Z526⟩,⟨Z1204,Z4154,Z1204,Z1204⟩,(R (R Z1825 u44 44) u164 164),Z2580⟩,⟨⟨(R u70 Z668 70),Z3923,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u84 Z1403 84),Z2040,Z2754⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2901,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z4012,Z909,Z909⟩,(R u63 Z1544 63),Z2330⟩,⟨⟨(R u65 Z399 65),(R Z3312 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4099,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1695,Z2439⟩,⟨⟨Z560,Z3639,Z560,Z560⟩,Z1274,(R Z1902 u69 69),Z2627⟩,⟨⟨(R u7 Z704 7),Z3942,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u84 Z1419 84),Z2086,Z2776⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z4048,Z950,Z950⟩,(R Z1583 u127 127),Z2351⟩,⟨⟨Z453,Z3373,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4117,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1742 u100 100),Z2473⟩,⟨⟨Z590,Z3793,Z590,Z590⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1947 70),Z2659⟩,⟨⟨Z749,Z3960,Z749,Z749⟩,Z1481,(R (R Z2166 u105 105) u122 122),Z2796⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 (R u121 Z3148 121) 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u84 Z998 84),(R Z4065 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1621,Z2374⟩,⟨⟨Z484,Z3427,Z484,Z484⟩,⟨(R u71 Z1156 71),Z4135,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z3907,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1373 u123 123),(R u71 Z2000 71),Z2700⟩,⟨⟨Z789,Z3976,Z789,Z789⟩,Z1500,(R (R Z2220 u105 105) u123 123),(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2880 u64 64) u184 184),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z872 84),Z4000,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1530,Z2283⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3210 u122 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,Z4086,Z1048,Z1048⟩,(R u1 Z1650 1),(R u63 Z2401 63)⟩,⟨⟨Z532,Z3547,Z532,Z532⟩,⟨(R u57 Z1223 57),Z4159,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1866,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3927,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1407,(R Z2060 u100 100),Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z919 u20 20),Z4019,(R Z919 u20 20),(R Z919 u20 20)⟩,(R u63 Z1549 63),Z2334⟩,⟨⟨Z424,Z3317,Z424,Z424⟩,⟨(R u70 Z1086 70),(R Z4104 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z565,Z3661,Z565,Z565⟩,Z1281,(R u6 Z1915 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3948,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,Z2126,Z2782⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3095,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z981 84),Z4052,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1587,Z2359⟩,⟨⟨Z460,Z3380,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4121,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,Z2479⟩,⟨⟨(R Z602 u5 5),Z3823,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1322,Z1952,(R Z2673 u20 20)⟩,⟨⟨Z758,Z3964,Z758,Z758⟩,Z1485,Z2170,Z2802⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3158,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u84 Z1002 84),Z4069,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1626,Z2379⟩,⟨⟨Z496,Z3446,Z496,Z496⟩,⟨Z1172,Z4140,Z1172,Z1172⟩,(R Z1795 u100 100),Z2541⟩,⟨⟨(R u6 Z638 6),Z3911,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,Z2005,Z2707⟩,⟨⟨(R u1 Z800 1),Z3984,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1510,Z2252,(R u63 Z2823 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2838,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z3989,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1516,Z2261⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1017,Z4074,Z1017,Z1017⟩,Z1633,Z2384⟩,⟨⟨Z510,Z3495,Z510,Z510⟩,⟨Z1191,Z4145,Z1191,Z1191⟩,Z1812,Z2560⟩,⟨⟨(R u6 Z648 6),(R Z3916 u100 100),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,Z2019,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z35,Z2887,Z35,Z35⟩,⟨Z880,Z4005,Z880,Z880⟩,Z1535,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z376 1),Z3305,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z4092,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1659 1),Z2415⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3585,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1232 57),Z1883,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z688 7),Z3932,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u84 Z1412 84),(R u57 Z2072 57),Z2764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z929 84),Z4024,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1562,Z2340⟩,⟨⟨Z437,Z3323,Z437,Z437⟩,⟨(R u70 Z1099 70),(R Z4109 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1716,Z2465⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1924 6),Z2648⟩,⟨⟨(R u71 Z730 71),Z3953,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),Z2787⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3100 u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z987 84),Z4057,(R u84 Z987 84),(R u84 Z987 84)⟩,(R (R Z1611 u64 64) u160 160),Z2365⟩,⟨⟨Z472,Z3388,Z472,Z472⟩,⟨(R u71 Z1144 71),Z4127,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,Z2486⟩,⟨⟨Z613,Z3897,Z613,Z613⟩,(R (R Z1347 u59 59) u155 155),(R Z1979 u167 167),(R u84 Z2680 84)⟩,⟨⟨Z772,Z3969,Z772,Z772⟩,Z1491,(R (R Z2196 u59 59) u171 171),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2853 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3993,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,(R Z2270 u100 100)⟩,⟨⟨Z315,(R u125 Z3188 125),Z315,Z315⟩,⟨(R Z1027 u5 5),Z4079,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2389⟩,⟨⟨Z519,Z3505,Z519,Z519⟩,⟨Z1198,Z4150,Z1198,Z1198⟩,(R (R Z1821 u44 44) u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3920,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1400 u20 20),Z2028,(R u125 Z2740 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2896,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z4009,Z889,Z889⟩,Z1540,(R u125 Z2318 125)⟩,⟨⟨(R u1 Z385 1),Z3309,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1067 6),Z4096,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),(R Z2433 u127 127)⟩,⟨⟨Z555,Z3632,Z555,Z555⟩,Z1269,Z1892,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3936,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u84 Z1416 84),(R u57 Z2080 57),Z2768⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z4028,Z937,Z937⟩,Z1571,Z2345⟩,⟨⟨Z448,Z3352,Z448,Z448⟩,⟨Z1105,Z4114,Z1105,Z1105⟩,Z1727,Z2470⟩,⟨⟨Z579,Z3746,Z579,Z579⟩,Z1309,(R u70 Z1941 70),Z2653⟩,⟨⟨Z742,Z3957,Z742,Z742⟩,(R (R Z1454 u61 61) u157 157),Z2158,Z2792⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 (R u121 Z3136 121) 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z993 84),Z4061,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1616,Z2369⟩,⟨⟨Z478,Z3417,Z478,Z478⟩,⟨(R u71 Z1152 71),Z4132,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1763,(R u57 Z2496 57)⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1994 71),(R u84 Z2688 84)⟩,⟨⟨Z784,Z3973,Z784,Z784⟩,Z1496,Z2214,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3997,Z863,Z863⟩,Z1526,(R Z2275 u100 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3198,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z4083,Z1037,Z1037⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨Z527,Z3524,Z527,Z527⟩,⟨(R u84 Z1207 84),Z4155,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1852,Z2583⟩,⟨⟨(R u70 Z670 70),Z3924,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,Z2045,Z2755⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2902,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z4016,Z911,Z911⟩,Z1545,Z2331⟩,⟨⟨(R u65 Z405 65),(R Z3313 u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4100,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z562,Z3641,Z562,Z562⟩,Z1275,Z1905,Z2630⟩,⟨⟨(R u71 Z714 71),Z3943,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,Z2117,Z2779⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z978 84),Z4049,(R u84 Z978 84),(R u84 Z978 84)⟩,(R Z1584 u127 127),Z2356⟩,⟨⟨Z454,Z3375,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4118,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1743 u100 100),Z2475⟩,⟨⟨Z596,Z3795,Z596,Z596⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1949 70),Z2661⟩,⟨⟨Z751,Z3961,Z751,Z751⟩,Z1482,(R (R Z2167 u105 105) u122 122),Z2797⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 (R u121 Z3149 121) 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u84 Z999 84),Z4066,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1622,Z2376⟩,⟨⟨Z490,Z3441,Z490,Z490⟩,⟨Z1158,Z4136,Z1158,Z1158⟩,Z1786,(R u57 Z2503 57)⟩,⟨⟨(R Z630 u69 69),Z3908,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2002 71),Z2703⟩,⟨⟨Z792,Z3979,Z792,Z792⟩,Z1502,(R Z2221 u123 123),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2881 u64 64) u184 184),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z873 84),Z4001,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1531,Z2285⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3301,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z4087,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),Z2409⟩,⟨⟨Z533,Z3550,Z533,Z533⟩,⟨(R u57 Z1225 57),Z4160,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1869,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3928,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1408,(R Z2062 u100 100),Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z921 u20 20),(R Z4020 u100 100),(R Z921 u20 20),(R Z921 u20 20)⟩,(R u63 Z1550 63),Z2335⟩,⟨⟨Z425,Z3318,Z425,Z425⟩,⟨(R u70 Z1089 70),(R Z4105 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z566,Z3665,Z566,Z566⟩,Z1283,(R u6 Z1918 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3949,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,Z2135,Z2783⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3096,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z982 84),Z4053,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1599,Z2360⟩,⟨⟨Z463,Z3382,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4123,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1747,Z2482⟩,⟨⟨Z607,Z3854,Z607,Z607⟩,Z1330,Z1958,Z2674⟩,⟨⟨Z760,Z3965,Z760,Z760⟩,Z1486,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2803⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3178,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u84 Z1003 84),Z4070,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1627,Z2380⟩,⟨⟨Z503,Z3469,Z503,Z503⟩,⟨Z1178,Z4141,Z1178,Z1178⟩,Z1800,Z2547⟩,⟨⟨(R u6 Z641 6),Z3912,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,Z2011,Z2710⟩,⟨⟨(R u1 Z802 1),Z3985,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1511,Z2253,(R u63 Z2824 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2839,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z814 u145 145),Z3990,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1517,Z2262⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z4075,Z1019,Z1019⟩,Z1634,(R u63 Z2385 63)⟩,⟨⟨Z512,Z3498,Z512,Z512⟩,⟨Z1193,Z4147,Z1193,Z1193⟩,Z1815,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3917,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,Z2022,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2888,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z882 84),Z4006,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1537,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z377 1),Z3306,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4093,Z1057,Z1057⟩,(R Z1661 u161 161),Z2419⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3586,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1234 57),Z1886,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3933,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1413,(R u57 Z2074 57),Z2765⟩⟩,⟨⟨⟨Z141,(R u57 Z2926 57),Z141,Z141⟩,⟨(R u84 Z931 84),Z4025,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1563,Z2341⟩,⟨⟨Z440,Z3325,Z440,Z440⟩,⟨(R u70 Z1100 70),(R Z4110 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1718,Z2467⟩,⟨⟨Z576,Z3697,Z576,Z576⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1925 6),Z2649⟩,⟨⟨(R u71 Z732 71),Z3954,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2788⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3101 u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z988 84),Z4058,(R u84 Z988 84),(R u84 Z988 84)⟩,(R (R Z1612 u64 64) u160 160),Z2366⟩,⟨⟨Z473,Z3412,Z473,Z473⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,Z2487⟩,⟨⟨Z616,Z3899,Z616,Z616⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1988 71),(R u84 Z2682 84)⟩,⟨⟨Z775,Z3970,Z775,Z775⟩,Z1492,Z2201,(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2854 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3994,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,(R Z2271 u100 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u125 Z3192 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1031,Z4080,Z1031,Z1031⟩,Z1638,(R u63 Z2390 63)⟩,⟨⟨Z521,Z3517,Z521,Z521⟩,⟨(R u84 Z1200 84),Z4151,(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R (R Z1823 u44 44) u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3921,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1401 u20 20),Z2034,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2897,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z4010,Z896,Z896⟩,(R u63 Z1541 63),(R Z2324 u105 105)⟩,⟨⟨(R u1 Z386 1),Z3310,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4097,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),(R Z2434 u127 127)⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,Z1271,(R Z1900 u69 69),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3939,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R u57 Z2081 57),Z2770⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3052,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z4029,Z939,Z939⟩,Z1572,Z2346⟩,⟨⟨Z450,Z3353,Z450,Z450⟩,⟨Z1110,Z4115,Z1110,Z1110⟩,Z1736,Z2471⟩,⟨⟨Z580,Z3749,Z580,Z580⟩,Z1312,(R u70 Z1944 70),Z2655⟩,⟨⟨Z745,Z3958,Z745,Z745⟩,(R u125 Z1458 125),Z2161,Z2793⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 (R u121 Z3137 121) 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z995 84),Z4063,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1617,Z2371⟩,⟨⟨Z480,Z3420,Z480,Z480⟩,⟨(R u71 Z1153 71),Z4133,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,(R u57 Z2497 57)⟩,⟨⟨Z625,Z3903,Z625,Z625⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1997 71),(R u84 Z2691 84)⟩,⟨⟨Z786,Z3974,Z786,Z786⟩,Z1497,(R (R Z2217 u105 105) u123 123),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z866 u20 20),Z3998,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1528,Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3199,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4084,Z1041,Z1041⟩,(R u1 Z1647 1),(R u63 Z2398 63)⟩,⟨⟨Z528,Z3545,Z528,Z528⟩,⟨Z1213,Z4156,Z1213,Z1213⟩,Z1854,Z2586⟩,⟨⟨(R u70 Z673 70),Z3925,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,Z2051,Z2756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z4017,Z913,Z913⟩,Z1546,Z2332⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3314 u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1076 6),(R Z4102 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z563,Z3642,Z563,Z563⟩,Z1277,(R u6 Z1912 6),Z2639⟩,⟨⟨(R u71 Z717 71),Z3944,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u84 Z1421 84),Z2122,Z2780⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z979 84),Z4050,(R u84 Z979 84),(R u84 Z979 84)⟩,(R Z1585 u127 127),Z2357⟩,⟨⟨Z457,Z3376,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4119,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1744,Z2476⟩,⟨⟨Z599,Z3816,Z599,Z599⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1950 70),Z2664⟩,⟨⟨Z752,Z3962,Z752,Z752⟩,Z1483,(R (R Z2168 u105 105) u122 122),Z2800⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 (R u121 Z3150 121) 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u84 Z1000 84),Z4067,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1623,Z2377⟩,⟨⟨Z493,Z3443,Z493,Z493⟩,⟨Z1163,Z4137,Z1163,Z1163⟩,Z1789,(R u57 Z2505 57)⟩,⟨⟨Z633,Z3909,Z633,Z633⟩,Z1375,(R u71 Z2003 71),Z2704⟩,⟨⟨(R u1 Z795 1),Z3980,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,(R (R Z2222 u105 105) u123 123),(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2883 u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z875 84),Z4002,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1532,Z2294⟩,⟨⟨Z368,Z3302,Z368,Z368⟩,⟨(R Z1053 u69 69),Z4088,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1655 1),Z2410⟩,⟨⟨Z539,Z3559,Z539,Z539⟩,⟨(R u57 Z1226 57),Z4162,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1874 u5 5),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3929,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u84 Z1409 84),(R Z2063 u100 100),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z925 84),Z4021,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u63 Z1552 63),Z2336⟩,⟨⟨Z431,Z3319,Z431,Z431⟩,⟨(R u70 Z1093 70),(R Z4106 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1707,Z2462⟩,⟨⟨Z568,Z3670,Z568,Z568⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1920 6),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3950,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1434,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2784⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3097,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z983 84),Z4054,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1604,Z2361⟩,⟨⟨Z466,Z3384,Z466,Z466⟩,⟨(R Z1132 u151 151),Z4124,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1748,Z2483⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1965 7),Z2675⟩,⟨⟨Z761,Z3966,Z761,Z761⟩,Z1487,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2804⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4071,Z1004,Z1004⟩,Z1628,Z2381⟩,⟨⟨Z504,Z3472,Z504,Z504⟩,⟨(R Z1184 u20 20),Z4142,(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1802,Z2548⟩,⟨⟨(R u6 Z642 6),Z3913,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1381,Z2013,Z2719⟩,⟨⟨(R u1 Z804 1),Z3986,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,Z2255,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2844,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),(R Z3991 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,Z2265⟩,⟨⟨(R u71 Z313 71),(R u125 Z3186 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z4077,Z1022,Z1022⟩,Z1635,Z2387⟩,⟨⟨Z513,Z3500,Z513,Z513⟩,⟨(R u84 Z1194 84),Z4148,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1818,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),Z3918,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,Z2023,(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2894,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z884 84),Z4007,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u63 Z1538 63),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z379 1),Z3307,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z4094,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3602,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1235 57),Z1889,(R Z2617 u179 179)⟩,⟨⟨(R u7 Z694 7),Z3934,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1414,(R u57 Z2076 57),Z2766⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u57 Z2927 57),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z933 84),Z4026,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1565,Z2342⟩,⟨⟨Z442,Z3327,Z442,Z442⟩,⟨(R u70 Z1102 70),(R Z4111 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1724,Z2468⟩,⟨⟨Z577,Z3703,Z577,Z577⟩,Z1306,(R u70 Z1935 70),Z2650⟩,⟨⟨Z735,(R Z3955 u100 100),Z735,Z735⟩,(R (R Z1452 u61 61) u157 157),Z2154,Z2790⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3102 u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z990 84),Z4059,(R u84 Z990 84),(R u84 Z990 84)⟩,(R (R Z1613 u64 64) u160 160),Z2367⟩,⟨⟨Z474,Z3413,Z474,Z474⟩,⟨(R u71 Z1148 71),Z4129,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1757,(R u57 Z2490 57)⟩,⟨⟨Z618,Z3900,Z618,Z618⟩,Z1354,(R u71 Z1991 71),Z2684⟩,⟨⟨Z777,Z3971,Z777,Z777⟩,Z1493,Z2203,(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2856 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3995,Z845,Z845⟩,Z1523,(R Z2273 u100 100)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u125 Z3193 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,Z1639,(R u63 Z2392 63)⟩,⟨⟨Z522,Z3521,Z522,Z522⟩,⟨(R u84 Z1202 84),Z4153,(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R (R Z1824 u44 44) u164 164),Z2579⟩,⟨⟨(R u70 Z667 70),Z3922,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1402,Z2039,Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2900,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4011,Z898,Z898⟩,(R u63 Z1543 63),Z2329⟩,⟨⟨(R u65 Z396 65),(R Z3311 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4098,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1693,Z2435⟩,⟨⟨Z557,Z3635,Z557,Z557⟩,Z1272,(R Z1901 u69 69),Z2626⟩,⟨⟨(R u7 Z701 7),Z3940,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u84 Z1418 84),(R u57 Z2083 57),Z2771⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z4030,Z942,Z942⟩,(R Z1582 u127 127),Z2348⟩,⟨⟨Z451,Z3372,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4116,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1741 u100 100),Z2472⟩,⟨⟨Z581,Z3756,Z581,Z581⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1946 70),Z2658⟩,⟨⟨Z746,Z3959,Z746,Z746⟩,(R Z1475 u89 89),(R (R Z2164 u105 105) u122 122),Z2794⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u125 (R u121 Z3138 121) 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u84 Z996 84),Z4064,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1619,Z2372⟩,⟨⟨Z481,Z3424,Z481,Z481⟩,⟨(R u71 Z1155 71),Z4134,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,(R u57 Z2499 57)⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1999 71),(R Z2694 u100 100)⟩,⟨⟨Z787,Z3975,Z787,Z787⟩,Z1499,(R (R Z2219 u105 105) u123 123),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z868 u20 20),Z3999,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1529,Z2281⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3200,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4085,Z1043,Z1043⟩,(R u1 Z1649 1),(R u63 Z2399 63)⟩,⟨⟨Z530,Z3546,Z530,Z530⟩,⟨(R u57 Z1220 57),Z4158,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1860,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3926,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u84 Z1406 84),(R Z2059 u100 100),Z2757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z4018,Z916,Z916⟩,(R u63 Z1547 63),Z2333⟩,⟨⟨Z421,(R Z3315 u127 127),Z421,Z421⟩,⟨(R u6 Z1077 6),(R Z4103 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z564,Z3651,Z564,Z564⟩,Z1280,(R u6 Z1914 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3947,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1424,Z2124,Z2781⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z980 84),(R Z4051 u100 100),(R u84 Z980 84),(R u84 Z980 84)⟩,(R Z1586 u127 127),Z2358⟩,⟨⟨Z459,Z3378,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4120,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1745 u100 100),Z2478⟩,⟨⟨(R Z601 u5 5),Z3817,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R u70 Z1951 70),(R Z2671 u20 20)⟩,⟨⟨Z755,Z3963,Z755,Z755⟩,Z1484,(R Z2169 u122 122),Z2801⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R u125 Z3155 125) u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u84 Z1001 84),Z4068,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1625,Z2378⟩,⟨⟨Z495,Z3445,Z495,Z495⟩,⟨Z1167,Z4138,Z1167,Z1167⟩,(R Z1794 u100 100),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z635 6),Z3910,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1376,(R u71 Z2004 71),Z2706⟩,⟨⟨(R u1 Z798 1),Z3983,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,Z2250,(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2884 u64 64) u184 184),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z4003,Z876,Z876⟩,Z1533,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u1 Z370 1),Z3303,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),(R Z4090 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1656 1),Z2412⟩,⟨⟨Z541,Z3582,Z541,Z541⟩,⟨(R u57 Z1229 57),Z4163,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨Z682,Z3930,Z682,Z682⟩,(R u84 Z1410 84),(R u57 Z2067 57),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z926 84),Z4022,(R u84 Z926 84),(R u84 Z926 84)⟩,(R u63 Z1553 63),Z2337⟩,⟨⟨Z433,Z3320,Z433,Z433⟩,⟨(R u70 Z1095 70),(R Z4107 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1710,Z2463⟩,⟨⟨Z571,Z3689,Z571,Z571⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3951,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1436,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2785⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3098,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z984 84),Z4055,(R u84 Z984 84),(R u84 Z984 84)⟩,(R (R Z1609 u64 64) u160 160),Z2362⟩,⟨⟨Z468,Z3385,Z468,Z468⟩,⟨(R u71 Z1139 71),Z4125,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,Z2484⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1971 7),(R u84 Z2677 84)⟩,⟨⟨Z769,Z3967,Z769,Z769⟩,Z1488,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2805⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1006,Z4072,Z1006,Z1006⟩,Z1629,Z2382⟩,⟨⟨Z506,Z3488,Z506,Z506⟩,⟨(R Z1186 u20 20),Z4143,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1805,Z2551⟩,⟨⟨(R u6 Z644 6),Z3914,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1382,Z2016,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z806 1),Z3987,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,Z2256,Z2835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
