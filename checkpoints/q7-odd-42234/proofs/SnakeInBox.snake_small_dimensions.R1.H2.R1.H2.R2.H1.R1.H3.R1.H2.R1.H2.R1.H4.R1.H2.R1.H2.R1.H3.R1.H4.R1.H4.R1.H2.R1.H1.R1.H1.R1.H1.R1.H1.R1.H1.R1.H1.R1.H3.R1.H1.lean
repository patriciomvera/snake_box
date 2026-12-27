import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2471392 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140754603065534) (lf 286739) (lf 286739)) (node (lf 31339370061861) (lf 119858042454056) (lf 31339370061861) (lf 31339370061861)) (lf 15637995717) (lf 9371954918371161194702)) (node (node (lf 810733705035423890) (lf 3490073) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449468967) (lf 123159664394326) (lf 7449468967) (lf 7449468967)) (lf 6376005711) (lf 56631493189671)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 47834326425623) (lf 13429788193594314162220)) (node (node (lf 2885984291) (lf 3244397) (lf 2885984291) (lf 2885984291)) (lf 11732412989545260630046) (lf 53332555767837) (lf 141303419347153))) (node (node (node (lf 147339658756124) (lf 1157564759124410592) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104447385737) (lf 126455917625396) (lf 128104447385737) (lf 128104447385737)) (lf 15638143113) (lf 141302345490649)) (node (node (lf 87421443301523) (lf 3227941) (lf 87421443301523) (lf 87421443301523)) (node (lf 1369121227842879528) (lf 131956428636256) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 16040714439) (lf 57731273498665)) (node (node (lf 10805813403) (lf 3342673) (lf 10805813403) (lf 10805813403)) (lf 1116994424628740264) (lf 136903762043093) (lf 139104127590573)) (node (node (lf 55528357404707) (lf 3473779) (lf 55528357404707) (lf 55528357404707)) (lf 4765294659) (lf 139103053766813) (lf 25233924152))) (node (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 12550791339) (lf 139650191573046) (lf 12550791339) (lf 12550791339)) (lf 14698520779) (lf 6913024067)) (node (node (lf 10330428900450345598996) (lf 3178801) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1532051) (lf 138555109113976) (lf 1532051) (lf 1532051)) (lf 1080987069898670284) (lf 136904835915945)) (node (node (lf 2080595991) (lf 3539291) (lf 2080595991) (lf 2080595991)) (lf 12819325099) (lf 136904298930329) (lf 16175194287)) (node (node (lf 125906229502117) (lf 3441021) (lf 125906229502117) (lf 125906229502117)) (lf 55531042086981) (lf 53332690034767) (lf 8523833403))) (node (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 1867876) (lf 15906218155) (lf 15906218155)) (lf 7315628109) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576584) (lf 3359035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149973103861782) (lf 1531274456545771540) (lf 16040681643)) (node (node (lf 8191210140627843104918) (lf 3162467) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 122060556427418) (lf 62129856946257)) (node (node (lf 100616656707747) (lf 116558433779736) (lf 100616656707747) (lf 100616656707747)) (lf 56630687948871) (lf 123710025195735) (lf 1153060608667254972)))) (node (node (node (node (lf 1335443) (lf 141304359002361) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 131952670539816) (lf 57727112224777) (lf 57727112224777)) (lf 15638143175) (lf 9371954918370892693662)) (node (node (lf 30238247673875) (lf 3244315) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 6375989319) (lf 13208337187768711561254)) (node (node (lf 1286173) (lf 3211591) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 1540278906820018198) (lf 16175177901)) (node (node (lf 6644129827) (lf 3285391) (lf 6644129827) (lf 6644129827)) (lf 140200551866551) (lf 68725718556701) (lf 9445818464107210014896))) (node (node (node (lf 13691617436) (lf 3162371) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034123428) (lf 139650057355316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1044953874094915720) (lf 141302345474265)) (node (node (lf 118208171548823) (lf 3227943) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 126459138850916) (lf 132503030849705) (lf 132503030849705)) (lf 62128917192783) (lf 66528037642341)) (node (node (lf 10805813397) (lf 3490133) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 123709622509721) (lf 62129856897103)) (node (node (lf 55528894308389) (lf 3375481) (lf 55528894308389) (lf 55528894308389)) (lf 5033746499) (lf 139103322218701) (lf 141303956185273))) (node (node (node (lf 10109185061857406386195) (lf 3178761) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 3020251173) (lf 119859250413626) (lf 3020251173) (lf 3020251173)) (lf 14698504387) (lf 59930430972003)) (node (node (lf 84122774184073) (lf 3391797) (lf 84122774184073) (lf 84122774184073)) (lf 1387141674337476644) (lf 5704933395) (lf 132506789388457)) (node (node (lf 6375596055) (lf 3293533) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 52233044189211) (lf 140203907735759)) (node (node (lf 1026919682631049378) (lf 3359103) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14295802051) (lf 69825498701911) (lf 1711436586065690716))) (node (node (node (lf 46732801187861) (lf 3391763) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 2064508) (lf 12684992677) (lf 12684992677)) (lf 14832738507) (lf 128108474179749)) (node (node (lf 50031738724379) (lf 3522875) (lf 50031738724379) (lf 50031738724379)) (lf 12416639143) (lf 121510599237829) (lf 15839346858)) (node (node (lf 1297054836638056472) (lf 3375461) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 851282596235411612) (lf 1810525) (lf 62129722499121)) (node (node (lf 127005875314855) (lf 125354526933016) (lf 127005875314855) (lf 127005875314855)) (lf 14430036163) (lf 123710025162959) (lf 69827243663455)))) (node (node (node (node (lf 1122313) (lf 141304358969569) (lf 1122313) (lf 1122313)) (node (lf 89464347826474012186542088) (lf 100067638165556) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15638077637) (lf 1585320401457348688)) (node (node (lf 47832447000599) (lf 3178785) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (lf 14027448523) (lf 130857454854342)) (node (node (lf 6241361947) (lf 3195211) (lf 6241361947) (lf 6241361947)) (lf 101717107875993) (lf 122609976533143) (lf 16980484301)) (node (node (lf 1351843) (lf 3408241) (lf 1351843) (lf 1351843)) (lf 140200551833759) (lf 123709890978005) (lf 9445818463007429755056))) (node (node (node (lf 148439304618014) (lf 3227907) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034107016) (lf 117659958689846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 50032947060803) (lf 8302034753247350751392)) (node (node (lf 118209782210711) (lf 3424553) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499317) (lf 139653278580836) (lf 1499317) (lf 1499317)) (lf 1513271053890756686) (lf 132506789404901)) (node (node (lf 14832345237) (lf 3424599) (lf 14832345237) (lf 14832345237)) (lf 11585104751533025091626) (lf 15101272277) (lf 69826438291535)) (node (node (lf 95119098552483) (lf 3473785) (lf 95119098552483) (lf 95119098552483)) (lf 97322144410151951708749891) (lf 9298167940976811344076) (lf 140754200232120))) (node (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 131953878499386) (lf 4094042157) (lf 4094042157)) (lf 5167996997) (lf 59930162520101)) (node (node (lf 119309428007063) (lf 3522869) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608667668) (lf 6107586627) (lf 16712081641)) (node (node (lf 12819112095) (lf 3277151) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 104576584825608357357961242) (lf 16040911023)) (node (node (lf 30239724216359) (lf 3473791) (lf 30239724216359) (lf 30239724216359)) (lf 125908377182403) (lf 69825364451415) (lf 14020088513050138345532))) (node (node (node (lf 99516071190675) (lf 3227925) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (lf 15906513101) (lf 129757741613220)) (node (node (lf 10404224882845128286226) (lf 3162431) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 990910679573102740) (lf 62129722662989)) (node (node (lf 123705863954585) (lf 3506533) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 53332555816989) (lf 13577312605488242360368)) (node (node (lf 819750800968704162) (lf 138548666662936) (lf 819750800968704162) (lf 819750800968704162)) (lf 15503909063) (lf 140202833862815) (lf 1720444884831944766)))) (node (node (node (node (lf 11275534473) (lf 141304224686305) (lf 11275534473) (lf 11275534473)) (node (lf 92919941079177) (lf 117659824472116) (lf 92919941079177) (lf 92919941079177)) (lf 15637979273) (lf 1585320401323032608)) (node (node (lf 47832447049751) (lf 3359011) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 138553095848026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13893198023) (lf 130857387475110)) (node (node (lf 4093878293) (lf 3457357) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 999917878962077846) (lf 132507057823917)) (node (node (lf 1351717) (lf 3506545) (lf 1351717) (lf 1351717)) (lf 1144019321196232862) (lf 121510733455565) (lf 203417839222866))) (node (node (node (lf 13825851550) (lf 3326211) (lf 13825851550) (lf 13825851550)) (node (lf 11745468587) (lf 126456051843126) (lf 11745468587) (lf 11745468587)) (lf 1486237360290619458) (lf 9445746396616225063072)) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (node (lf 1532087) (lf 139653412798566) (lf 1532087) (lf 1532087)) (lf 132506252353743) (lf 136905372803303)) (node (node (lf 2214846491) (lf 3359067) (lf 2214846491) (lf 2214846491)) (lf 12819341499) (lf 14564368537) (lf 13503584176538181550126)) (node (node (lf 125906229436579) (lf 3219847) (lf 125906229436579) (lf 125906229436579)) (lf 111063963566275) (lf 9298154428528259072156) (lf 8523849851))) (node (node (node (lf 29138736029715) (lf 3326221) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 1736788) (lf 7315365933) (lf 7315365933)) (lf 6241787981) (lf 59930162274341)) (node (node (lf 6789122479188201341064) (lf 3473719) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 51132995624981) (lf 9150666052579048063144)) (node (node (lf 14966579355) (lf 3408225) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 122610379350219) (lf 140203773452463)) (node (node (lf 56628540137507) (lf 98966247473176) (lf 56628540137507) (lf 56628540137507)) (lf 125908377247941) (lf 69825364418591) (lf 141304224522429))) (node (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (lf 8707854109071898132676) (lf 57731273482311)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 990910679573102740) (lf 68726792429645)) (node (node (lf 123156108132504) (lf 3424615) (lf 123156108132504) (lf 123156108132504)) (lf 69823216705583) (lf 68725718605901) (lf 132507192107185)) (node (node (lf 26940786663461) (lf 102265856147496) (lf 26940786663461) (lf 26940786663461)) (lf 127008023109831) (lf 140202699612367) (lf 141304358887615))))) (node (node (node (node (node (lf 548883) (lf 140754602934462) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 123156577386536) (lf 26940786647049) (lf 26940786647049)) (lf 13356277897) (lf 8265145767599913156766)) (node (node (lf 954862087250813074) (lf 3522841) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449600047) (lf 125358687682646) (lf 7449600047) (lf 7449600047)) (lf 7449747535) (lf 61029808136231)) (node (node (lf 120409073868947) (lf 3293509) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 52232641372183) (lf 16175177957)) (node (node (lf 6644080675) (lf 3309933) (lf 6644080675) (lf 6644080675)) (lf 11732696719070832476190) (lf 68725987057741) (lf 141303419314385))) (node (node (node (lf 1417373) (lf 1157564759124345056) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 131953475846196) (lf 101716705222793) (lf 101716705222793)) (lf 1044953874766020804) (lf 141302345490641)) (node (node (lf 100615582834835) (lf 3309861) (lf 100615582834835) (lf 100615582834835)) (node (lf 1369155862660497452) (lf 136354475212896) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 16040845519) (lf 66528037642343)) (node (node (lf 10537361557) (lf 3375445) (lf 10537361557) (lf 10537361557)) (lf 1116994424628740248) (lf 119311441764505) (lf 9298240007367613317292)) (node (node (lf 55528894275619) (lf 3506547) (lf 55528894275619) (lf 55528894275619)) (lf 5033730115) (lf 123709890928845) (lf 206716307046456))) (node (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 12550758563) (lf 1523770) (lf 12550758563) (lf 12550758563)) (lf 120410416439491) (lf 6913024035)) (node (node (lf 10330428896601853558792) (lf 3211569) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 837769598329962642) (lf 139654620758136) (lf 837769598329962642) (lf 837769598329962642)) (lf 5839167571) (lf 15638257833)) (node (node (lf 4228112411) (lf 3178845) (lf 4228112411) (lf 4228112411)) (lf 12819325083) (lf 16711884953) (lf 140203907735783)) (node (node (lf 810742502202319010) (lf 3473789) (lf 810742502202319010) (lf 810742502202319010)) (lf 1459212463857246274) (lf 69825498701915) (lf 8255135803))) (node (node (node (lf 29139004497941) (lf 3293455) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 1884262) (lf 11879686309) (lf 11879686309)) (lf 100344827939109294114947140) (lf 13134568226422339960868)) (node (node (lf 7969822190145161560200) (lf 3391803) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396146674501730326) (lf 1531270608053633044) (lf 15973843146)) (node (node (lf 1318945) (lf 3195235) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 999920078253801626) (lf 62129856946225)) (node (node (lf 127004935774371) (lf 117657945423896) (lf 127004935774371) (lf 127004935774371)) (lf 1468220762757849154) (lf 123710025195727) (lf 139104060407996)))) (node (node (node (node (lf 1597587) (lf 141304359002353) (lf 1597587) (lf 1597587)) (node (lf 57728186064937) (lf 136350717116456) (lf 57728186064937) (lf 57728186064937)) (lf 14564253833) (lf 1843297)) (node (node (lf 47830433718291) (lf 3277083) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 7449731143) (lf 13208364209916567142438)) (node (node (lf 2214830107) (lf 3227975) (lf 2214830107) (lf 2214830107)) (lf 11511308765289750265880) (lf 1540282755446259734) (lf 16980484325)) (node (node (lf 10699552938607316860963) (lf 3309935) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 140200551866543) (lf 105180088500219139439820828) (lf 8892402629997261095088))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 102266795671606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1044953874766020744) (lf 141302345474257)) (node (node (lf 118209782161559) (lf 3309863) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833321) (lf 131956697071716) (lf 132503030833321) (lf 132503030833321)) (lf 62128917192781) (lf 62129454227497)) (node (node (lf 12684894365) (lf 3539285) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 16711885015) (lf 62129856897071)) (node (node (lf 55528894341157) (lf 3408249) (lf 55528894341157) (lf 55528894341157)) (lf 5570617411) (lf 139103322218653) (lf 141303956054201))) (node (node (node (lf 10134659219) (lf 3211529) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 123157785346106) (lf 4094009387) (lf 4094009387)) (lf 981897982156300482) (lf 57731139264581)) (node (node (lf 101715094462613) (lf 3424565) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674337476628) (lf 6107619411) (lf 16712016101)) (node (node (lf 6375858207) (lf 3342685) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 51133398278171) (lf 140203907735727)) (node (node (lf 1368103) (lf 3383707) (lf 1368103) (lf 1368103)) (lf 15369543875) (lf 53332690001951) (lf 1711436586065690684))) (node (node (node (lf 10182836931263069331474) (lf 3522835) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15906218149) (lf 2080894) (lf 15906218149) (lf 15906218149)) (lf 15906480331) (lf 129757943210180)) (node (node (lf 32437673615379) (lf 3178813) (lf 32437673615379) (lf 32437673615379)) (lf 12416639127) (lf 119311307415701) (lf 15973564586)) (node (node (lf 1297089471455674396) (lf 3391845) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 1135011022429913260) (lf 53332555817045) (lf 13577312605488510992464)) (node (node (lf 127005338427555) (lf 126454038577176) (lf 127005338427555) (lf 127005338427555)) (lf 15503777987) (lf 140202833862871) (lf 69826438225983)))) (node (node (node (node (lf 17716936713) (lf 141304358904033) (lf 17716936713) (lf 17716936713)) (node (lf 89464347826477860678582280) (lf 102266661453876) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14027366537) (lf 1585320401457348640)) (node (node (lf 30238650327059) (lf 3211553) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (lf 14027448519) (lf 130857454854310)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (lf 136901614297257) (lf 122060287959238) (lf 16980484269)) (node (node (lf 11476983971) (lf 3441009) (lf 11476983971) (lf 11476983971)) (lf 860289795624386718) (lf 123709890977997) (lf 1007715))) (node (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (lf 50033081278531) (lf 9445746397716005191840)) (node (node (lf 819742003801809042) (lf 3457321) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1532085) (lf 131956831289446) (lf 1532085) (lf 1532085)) (lf 14027448525) (lf 136904835916005)) (node (node (lf 14832607389) (lf 3473751) (lf 14832607389) (lf 14832607389)) (lf 11585104751533025091610) (lf 136904298930389) (lf 69826438291503)) (node (node (lf 99517145063587) (lf 3506553) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 8265136760400524181660) (lf 136904768684216))) (node (node (node (lf 1237139) (lf 3244301) (lf 1237139) (lf 1237139)) (node (lf 7315267629) (lf 136351925076026) (lf 7315267629) (lf 7315267629)) (lf 6241755211) (lf 55531981545509)) (node (node (lf 101715631349909) (lf 3359031) (lf 101715631349909) (lf 101715631349909)) (lf 12416622757) (lf 6107586579) (lf 136905372803241)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 104576584825608357357895706) (lf 17114718415)) (node (node (lf 56628003282983) (lf 3506559) (lf 56628003282983) (lf 56628003282983)) (lf 14295867589) (lf 69825364451407) (lf 1711436585126035516))) (node (node (node (lf 117108257235091) (lf 3277077) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (lf 14832738501) (lf 1062977070777794724)) (node (node (lf 10404368998033204142098) (lf 3211583) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 120960776315028) (lf 62129722662957)) (node (node (lf 123705863938201) (lf 3539301) (lf 123705863938201) (lf 123705863938201)) (lf 34638576148527) (lf 51133398294605) (lf 13577312604388730732592)) (node (node (lf 1035923583082487970) (lf 139648178307096) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 118211393151171) (lf 122610245099727) (lf 1720444884026638398)))) (node (node (node (node (lf 368669) (lf 141303956250849) (lf 368669) (lf 368669)) (node (lf 101716168335497) (lf 119858847760436) (lf 101716168335497) (lf 101716168335497)) (lf 15638143185) (lf 123710025212113)) (node (node (lf 10256632915856673923090) (lf 3391779) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (lf 14966972619) (lf 1908841)) (node (node (lf 6241361941) (lf 3457359) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 122060220711062) (lf 139104396091597)) (node (node (lf 29139809902627) (lf 3359091) (lf 29139809902627) (lf 29139809902627)) (lf 1144019320927797406) (lf 139103053766869) (lf 2039929))) (node (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 11611234467) (lf 131953610063926) (lf 11611234467) (lf 11611234467)) (lf 113813212455107) (lf 6913040483)) (node (node (lf 18143619768341) (lf 3244331) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499299) (lf 136355548954736) (lf 1499299) (lf 1499299)) (lf 15101206733) (lf 16175145191)) (node (node (lf 2214846487) (lf 3391835) (lf 2214846487) (lf 2214846487)) (lf 105016045559979) (lf 136903762026649) (lf 16175194343)) (node (node (lf 99517413531813) (lf 3375485) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 9298167940976408625308) (lf 8389615707))) (node (node (node (lf 46730922074131) (lf 3162383) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 1753174) (lf 11879686315) (lf 11879686315)) (lf 7315529805) (lf 13134568226422340206660)) (node (node (lf 7969714099905612644488) (lf 3506487) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 46734814781461) (lf 16040960203)) (node (node (lf 12819095703) (lf 3440993) (lf 12819095703) (lf 12819095703)) (lf 11658617006051033448476) (lf 121510733373595) (lf 9372026984762097385646)) (node (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (lf 1026937276964839618) (lf 105784551419033653416149022) (lf 140754468831452))) (node (node (node (lf 117108525703317) (lf 3277079) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 138552693194836) (lf 4228243499) (lf 4228243499)) (lf 1695823) (lf 61029942616135)) (node (node (lf 120407060603027) (lf 3490115) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136309) (lf 1761367) (lf 68726792429613)) (node (node (lf 123156108116120) (lf 3457383) (lf 123156108116120) (lf 123156108116120)) (lf 69823216705567) (lf 68725718605853) (lf 141303419363561)) (node (node (lf 31338833174565) (lf 1376296) (lf 31338833174565) (lf 31338833174565)) (lf 1035945575865442498) (lf 140202699612319) (lf 141304358756543))))) (node (node (node (node (node (lf 548899) (lf 1153061708313116862) (lf 548899) (lf 548899)) (node (lf 57727649128485) (lf 125355600674856) (lf 57727649128485) (lf 57727649128485)) (lf 14564335815) (lf 9371954918371161194654)) (node (node (lf 954862087519248530) (lf 3162395) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 126458199326806) (lf 11879702699) (lf 11879702699)) (lf 5302214727) (lf 13208364209916567371846)) (node (node (lf 837756402579759250) (lf 3342661) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 1540282755446358086) (lf 16980517101)) (node (node (lf 2886000675) (lf 3342701) (lf 2886000675) (lf 2886000675)) (lf 105015911309487) (lf 68725987057693) (lf 141303419314353))) (node (node (node (lf 1679517) (lf 1157564758855909600) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 136351522422836) (lf 128105521225897) (lf 128105521225897)) (lf 972891882010476680) (lf 141302345490593)) (node (node (lf 118207768879251) (lf 3162407) (lf 118207768879251) (lf 118207768879251)) (node (lf 1369155862660481064) (lf 138553498501216) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 8781650092566125297862) (lf 62129454243881)) (node (node (lf 12684861595) (lf 3391829) (lf 12684861595) (lf 12684861595)) (lf 1116994424628641944) (lf 15101272279) (lf 1957999)) (node (node (lf 29140078370853) (lf 3539315) (lf 29140078370853) (lf 29140078370853)) (lf 5570601027) (lf 139103322218709) (lf 206716307046456))) (node (node (node (lf 5570224147) (lf 3547567) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (lf 13893198019) (lf 13060754226330580041762)) (node (node (lf 10330428900450345598984) (lf 3309873) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (lf 6107603027) (lf 136905372803301)) (node (node (lf 6375596059) (lf 3195229) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 9150593986187843240088) (lf 132507192058063)) (node (node (lf 1026915284316102818) (lf 3506557) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1459221259950268482) (lf 53332690034719) (lf 2072701))) (node (node (node (lf 46731190542357) (lf 3326223) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 1966192) (lf 12685025453) (lf 12685025453)) (lf 14027432139) (lf 130307766132933)) (node (node (lf 1269787) (lf 3440955) (lf 1269787) (lf 1269787)) (lf 11437260579666835849238) (lf 12544200348022960848916) (lf 15973843114)) (node (node (lf 53328528793625) (lf 3228003) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 120960977551514) (lf 62129856913489)) (node (node (lf 100617059377319) (lf 119856968712216) (lf 100617059377319) (lf 100617059377319)) (lf 1468229558850871362) (lf 140202833862875) (lf 1153060608667254972)))) (node (node (node (node (lf 1597603) (lf 141304359002337) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 138549740404776) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15637995657) (lf 53332690051153)) (node (node (lf 30238650343447) (lf 3326235) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (lf 7449862223) (lf 131407277777095)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (lf 101717107974297) (lf 12617996332616565440534) (lf 15906676941)) (node (node (lf 11208532131) (lf 3342703) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 105181121531399715726983196) (lf 9445818464107209818288))) (node (node (node (lf 647199) (lf 3195139) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 1490998) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1044953874766004360) (lf 141302345441441)) (node (node (lf 118208171532435) (lf 3375401) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318457409704) (lf 136354743648356) (lf 97318457409704) (lf 97318457409704)) (lf 1513262256791076940) (lf 66527500738601)) (node (node (lf 14832378013) (lf 3359063) (lf 14832378013) (lf 14832378013)) (lf 67624193466427) (lf 14564384921) (lf 69826572574799)) (node (node (lf 10773132750418941878306) (lf 3424633) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 6644359235) (lf 139103053717709) (lf 140754200363224))) (node (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 125356808634426) (lf 7315234859) (lf 7315234859)) (lf 1679437) (lf 57731139264549)) (node (node (lf 101715631349911) (lf 3473717) (lf 101715631349911) (lf 101715631349911)) (lf 1387139475112755220) (lf 5839151171) (lf 136904835899561)) (node (node (lf 10805829787) (lf 3162463) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 104576584825608357357961290) (lf 17114718439)) (node (node (lf 30239321546787) (lf 3408255) (lf 30239321546787) (lf 30239321546787)) (lf 117111747289283) (lf 69825498701903) (lf 1711436586065559612))) (node (node (node (lf 10182981046451145187346) (lf 3178773) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906349229) (lf 117661971955796) (lf 15906349229) (lf 15906349229)) (lf 14027432133) (lf 129757943210148)) (node (node (lf 50031738740763) (lf 3277117) (lf 50031738740763) (lf 50031738740763)) (lf 12819292311) (lf 121510330671253) (lf 1941613)) (node (node (lf 88521357631641) (lf 3424613) (lf 88521357631641) (lf 88521357631641)) (lf 1135011022429913244) (lf 53332555817037) (lf 13577312605488510992432)) (node (node (lf 127005875298467) (lf 131951596797976) (lf 127005875298467) (lf 127005875298467)) (lf 14430101703) (lf 123710025162911) (lf 1720444884832075870)))) (node (node (node (node (lf 17717067785) (lf 141304224751857) (lf 17717067785) (lf 17717067785)) (node (lf 89464347826477860678565896) (lf 1474612) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15638143173) (lf 12986944728738600452128)) (node (node (lf 47830836371475) (lf 3277089) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (lf 14966989007) (lf 1071984270166769830)) (node (node (lf 4093911069) (lf 3260747) (lf 4093911069) (lf 4093911069)) (lf 136901614297241) (lf 122060287959190) (lf 139104396091621)) (node (node (lf 1368227) (lf 3457393) (lf 1368227) (lf 1368227)) (lf 1144019321196298414) (lf 139103322218715) (lf 1007699))) (node (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (node (lf 1342097980676988962) (lf 123157516910646) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1486230763086635074) (lf 9445746397716005126304)) (node (node (lf 963870386017198226) (lf 3522857) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1482915) (lf 136354877866086) (lf 1482915) (lf 1482915)) (lf 15101206735) (lf 15638257893)) (node (node (lf 8117414157133615939732) (lf 3490135) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11585104750433446215706) (lf 123709622493337) (lf 13503521126143398363182)) (node (node (lf 125905424130211) (lf 3539321) (lf 125905424130211) (lf 125905424130211)) (lf 13624713411) (lf 9298167940976811344028) (lf 1153058409375531192))) (node (node (node (lf 1269907) (lf 3260685) (lf 1269907) (lf 1269907)) (node (lf 4094009381) (lf 138550948364346) (lf 4094009381) (lf 4094009381)) (lf 7315497035) (lf 59930430971941)) (node (node (lf 101715094446217) (lf 3408183) (lf 101715094446217) (lf 101715094446217)) (lf 12416622741) (lf 1744981) (lf 16175145129)) (node (node (lf 10671579287) (lf 3342687) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 104576584816600607743361050) (lf 17114718383)) (node (node (lf 56628540153895) (lf 3539327) (lf 56628540153895) (lf 56628540153895)) (lf 15369609413) (lf 69825364451359) (lf 141304224653533))) (node (node (node (lf 117108525670547) (lf 3162391) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 15906480325) (lf 1892455)) (node (node (lf 10404369013426501156891) (lf 3277119) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1515577) (lf 118761551593620) (lf 68727060930637)) (node (node (lf 88521290514584) (lf 3359079) (lf 88521290514584) (lf 88521290514584)) (lf 34638576148511) (lf 68725718605909) (lf 132507192107241)) (node (node (lf 1035927981531652258) (lf 98967321215016) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 127007486173379) (lf 140202699612375) (lf 14093884496544365527102)))) (node (node (node (node (lf 630813) (lf 9482770506747171700960) (lf 630813) (lf 630813)) (node (lf 101716168319113) (lf 123157382692916) (lf 101716168319113) (lf 101716168319113)) (lf 14564335753) (lf 141302345490653)) (node (node (lf 10256777031044749778962) (lf 3522851) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 62125695688745) (lf 125359358771296) (lf 62125695688745) (lf 62125695688745)) (lf 16040714443) (lf 62129454243941)) (node (node (lf 6241624093) (lf 3178833) (lf 6241624093) (lf 6241624093)) (lf 136901614182553) (lf 123709622509781) (lf 139104396091565)) (node (node (lf 55528088969251) (lf 3391859) (lf 55528088969251) (lf 55528088969251)) (lf 9371806279240076607646) (lf 121510733455517) (lf 25233924200))) (node (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 12550774955) (lf 136351656640566) (lf 12550774955) (lf 12550774955)) (lf 120410282221763) (lf 6778806339)) (node (node (lf 13745439023113) (lf 3260715) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499283) (lf 138554572243056) (lf 1499283) (lf 1499283)) (lf 16174948557) (lf 132506789404841)) (node (node (lf 4228128799) (lf 3440987) (lf 4228128799) (lf 4228128799)) (lf 12685107371) (lf 16711950553) (lf 17114734831)) (node (node (lf 125905692598437) (lf 3391869) (lf 125905692598437) (lf 125905692598437)) (lf 46734412128323) (lf 1826911) (lf 8389615675))) (node (node (node (lf 29139004465171) (lf 3211535) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 1785946) (lf 11611234469) (lf 11611234469)) (lf 6241755205) (lf 13134568226422340206628)) (node (node (lf 7969822190145161576596) (lf 3522871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 51132995510293) (lf 16040960171)) (node (node (lf 14966579351) (lf 3490145) (lf 14966579351) (lf 14966579351)) (lf 11658900734477227884572) (lf 122610245001371) (lf 1974385)) (node (node (lf 10846928735012546469922) (lf 102264782405656) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1630279) (lf 105785658228184424664121374) (lf 140754468831420))) (node (node (node (lf 117110136316053) (lf 3326231) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 139652204838996) (lf 7449468971) (lf 7449468971)) (lf 5436465227) (lf 61029808365639)) (node (node (lf 120409073885339) (lf 3178821) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 52232641470535) (lf 13429788193594314358828)) (node (node (lf 1335331) (lf 3539303) (lf 1335331) (lf 1335331)) (lf 69823216672815) (lf 53332555767885) (lf 141303419347177)) (node (node (lf 22542605918217) (lf 116559507521576) (lf 22542605918217) (lf 22542605918217)) (lf 14027382981) (lf 140202699579599) (lf 140203773386943))))) (node (node (node (node (node (lf 141841429446674) (lf 140203706269886) (lf 141841429446674) (lf 141841429446674)) (node (lf 57728185999397) (lf 126455112319016) (lf 57728185999397) (lf 57728185999397)) (lf 15638077639) (lf 9371954918371161129118)) (node (node (lf 1237015) (lf 3195163) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 7449731147) (lf 13208364209916567371814)) (node (node (lf 981871590655615122) (lf 3162439) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 1540282755446358038) (lf 16175177933)) (node (node (lf 6644097059) (lf 3162479) (lf 6644097059) (lf 6644097059)) (lf 105015911309471) (lf 68725718556749) (lf 9445818464107210014928))) (node (node (node (lf 1679533) (lf 1157563659344281824) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 138550545711156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1044949476048404616) (lf 123709890961617)) (node (node (lf 100615985504407) (lf 3211559) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849709) (lf 139653010145376) (lf 132503030849709) (lf 132503030849709)) (lf 1712209) (lf 66527500754985)) (node (node (lf 14832345243) (lf 3424597) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 136904298930391) (lf 69826572574823)) (node (node (lf 55528357437477) (lf 3252619) (lf 55528357437477) (lf 55528357437477)) (lf 6644342851) (lf 123709890928797) (lf 141303956185305))) (node (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (lf 14698537163) (lf 1876069)) (node (node (lf 88520954929301) (lf 3375413) (lf 88520954929301) (lf 88520954929301)) (lf 33538661720085) (lf 5704933443) (lf 16175145189)) (node (node (lf 4228112407) (lf 3277149) (lf 4228112407) (lf 4228112407)) (lf 12550758555) (lf 1794139) (lf 132507192058031)) (node (node (lf 1026919682362613922) (lf 3539325) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1459221260487139394) (lf 53332690001999) (lf 68726792364093))) (node (node (node (lf 46732801155093) (lf 3358995) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 2031736) (lf 15906250925) (lf 15906250925)) (lf 13758980293) (lf 130307766132901)) (node (node (lf 32437539397651) (lf 3506491) (lf 32437539397651) (lf 32437539397651)) (lf 1396149973036613654) (lf 1531274456545656852) (lf 130857723052202)) (node (node (lf 53328528777241) (lf 3309923) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 122060489179290) (lf 62129722695761)) (node (node (lf 127005338443943) (lf 123155503644696) (lf 127005338443943) (lf 127005338443943)) (lf 13893165251) (lf 123710025195679) (lf 2089087)))) (node (node (node (node (lf 13020446866) (lf 141304358969585) (lf 13020446866) (lf 13020446866)) (node (lf 89464347826477860678582308) (lf 139649252048936) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14564335813) (lf 53332690051105)) (node (node (lf 47830836387863) (lf 3490077) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 123159932829786) (lf 12819226795) (lf 12819226795)) (lf 100949364644900102929465414) (lf 131407277777063)) (node (node (lf 4093878299) (lf 3162443) (lf 4093878299) (lf 4093878299)) (lf 136901614297269) (lf 122610110881943) (lf 15906676909)) (node (node (lf 11476967587) (lf 3375473) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 105181121531399715726917660) (lf 9445818464106941382832))) (node (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 116560447045686) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1663051) (lf 9445746397716005191888)) (node (node (lf 118209782145171) (lf 3408169) (lf 118209782145171) (lf 118209782145171)) (node (lf 131953275027628) (lf 138553766936676) (lf 131953275027628) (lf 131953275027628)) (lf 1513271052884099148) (lf 66528037642281)) (node (node (lf 12684861589) (lf 3408215) (lf 12684861589) (lf 12684861589)) (lf 67624193450027) (lf 136903762043033) (lf 69826572574767)) (node (node (lf 10773348923201055662114) (lf 3449251) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 6644392003) (lf 139103053717661) (lf 140754200363192))) (node (node (node (lf 1220755) (lf 3178765) (lf 1220755) (lf 1220755)) (node (lf 3288703013) (lf 126456320278586) (lf 3288703013) (lf 3288703013)) (lf 5436448843) (lf 59930162520133)) (node (node (lf 101715094462601) (lf 3506485) (lf 101715094462601) (lf 101715094462601)) (lf 1387141674136010772) (lf 5839151123) (lf 15638241449)) (node (node (lf 10805829783) (lf 3211615) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 104575551798932480008470554) (lf 16040911055)) (node (node (lf 56627600613411) (lf 3441023) (lf 56627600613411) (lf 56627600613411)) (lf 125907840311491) (lf 69825498701855) (lf 14020088513050138345532))) (node (node (node (lf 86321931657363) (lf 3195157) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 119860995244116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832771277) (lf 127558718357668)) (node (node (lf 50031738707987) (lf 3309885) (lf 50031738707987) (lf 50031738707987)) (lf 12282290327) (lf 120960776315076) (lf 68727060930661)) (node (node (lf 123705863954589) (lf 3457381) (lf 123705863954589) (lf 123705863954589)) (lf 1135011022429847708) (lf 68725987057755) (lf 13577312605488510795824)) (node (node (lf 127005875364007) (lf 136349643374616) (lf 127005875364007) (lf 127005875364007)) (lf 15503843527) (lf 140202833862863) (lf 1720444884832075838)))) (node (node (node (node (lf 11342651529) (lf 141304224751841) (lf 11342651529) (lf 11342651529)) (node (lf 101716168335525) (lf 116560312827956) (lf 101716168335525) (lf 101716168335525)) (lf 14564237449) (lf 1585320401457250336)) (node (node (lf 47832446984211) (lf 3326241) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (lf 16040730831) (lf 127558852591782)) (node (node (lf 6241394717) (lf 3342667) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 118761685827734) (lf 132507057823949)) (node (node (lf 1400995) (lf 3482023) (lf 1400995) (lf 1400995)) (lf 1144019321196298398) (lf 123709890977949) (lf 811091))) (node (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 1342104577880981547) (lf 125356540198966) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1486237360290627659) (lf 9445746397715736690848)) (node (node (lf 963870386419851410) (lf 3162411) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1482899) (lf 138553901154406) (lf 1482899) (lf 1482899)) (lf 16174948559) (lf 128108608659625)) (node (node (lf 1302559) (lf 3539287) (lf 1302559) (lf 1302559)) (lf 11585104751532957843482) (lf 16711885013) (lf 13503584177088541343790)) (node (node (lf 125905692565667) (lf 3187075) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 9298167940976811278492) (lf 1153058409375531192))) (node (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 139650460008506) (lf 7315234853) (lf 7315234853)) (lf 5436448837) (lf 57731139018789)) (node (node (lf 101715631349897) (lf 3424567) (lf 101715631349897) (lf 101715631349897)) (lf 101716973625493) (lf 51132995625029) (lf 16712016041)) (node (node (lf 12819095707) (lf 3375457) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 104576584825607806998102042) (lf 140203773452495)) (node (node (lf 56628003266595) (lf 92369177608216) (lf 56628003266595) (lf 56628003266595)) (lf 15369674949) (lf 69825364418639) (lf 141304224653501))) (node (node (node (lf 117110136283283) (lf 3211543) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 131955623329876) (lf 4228259887) (lf 4228259887)) (lf 15906611405) (lf 61029942616163)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 120960574849172) (lf 68727060930605)) (node (node (lf 123156108132508) (lf 3408231) (lf 123156108132508) (lf 123156108132508)) (lf 69823216705591) (lf 51133398294557) (lf 141303419363565)) (node (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (lf 127008023044291) (lf 122610245099679) (lf 141304358887647)))) (node (node (node (node (lf 630829) (lf 1157564759124410608) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 125356405981236) (lf 128105521160357) (lf 128105521160357)) (lf 15638077577) (lf 123710025179345)) (node (node (lf 10256777044239291965458) (lf 3178789) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 62125695672361) (lf 126458870415456) (lf 62125695672361) (lf 62125695672361)) (lf 14966972615) (lf 66527500755045)) (node (node (lf 85837127663781805736280084) (lf 3211601) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 833265998702641304) (lf 14564384981) (lf 139104127590605)) (node (node (lf 29140078338083) (lf 3424627) (lf 29140078338083) (lf 29140078338083)) (lf 1597507) (lf 139103053766861) (lf 206716307046456))) (node (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 11745452195) (lf 138550679928886) (lf 11745452195) (lf 11745452195)) (lf 13758980291) (lf 6778806307)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (node (lf 1532067) (lf 139654083887216) (lf 1532067) (lf 1532067)) (lf 16175079633) (lf 16712016103)) (node (node (lf 6375612447) (lf 3490139) (lf 6375612447) (lf 6375612447)) (lf 12685107355) (lf 15101272217) (lf 16175194319)) (node (node (lf 125906229469349) (lf 3416479) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021443) (lf 53332690034775) (lf 8523833435))) (node (node (node (lf 46731190509587) (lf 3244303) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 1835104) (lf 12684992683) (lf 12684992683)) (lf 7315497029) (lf 13134550210374361710628)) (node (node (lf 7969822186296669536392) (lf 3227961) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396149973103861798) (lf 1531274456545771588) (lf 15906463915)) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 122060556427466) (lf 62129856946281)) (node (node (lf 10847144912193109418018) (lf 1245208) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 56630687883331) (lf 105785658223678075989245982) (lf 140754468700348))) (node (node (node (lf 117110136348821) (lf 3424537) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 119861129461846) (lf 4228243495) (lf 4228243495)) (lf 5436465223) (lf 61029808365607)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136297) (lf 52232641470487) (lf 13429734148748914294828)) (node (node (lf 2617548835) (lf 3195245) (lf 2617548835) (lf 2617548835)) (lf 69823216672799) (lf 68725987057749) (lf 132507057856721)) (node (node (lf 31339370061863) (lf 117659019165736) (lf 31339370061863) (lf 31339370061863)) (lf 14564253893) (lf 140202699579551) (lf 140754603065566))))))
set_option maxRecDepth 524288 in
private def p2471392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33660f6869899af16543ef4cd590161f72669c80b0fb533462e487ec95c72b8c4b64ccf8d3e1e72666c56909ed332e2668828999320643ed4cc78dda1f8a662c4c709922c0a57ecafd05c1330e35c88150f5d20b64dc882c96132c240184cc180c60b2a459c067116532fe3618690909f213c0104cbd860e1e82572cae5135932ee261882b80ce1382414c82b105132e63ce8067196f26cc5d684e0996b019c1654cb380621cd4431895313150db61da846707b50dae1b6802306d532c63ef87dd0b5e30524e4c7b90f9a26ec42389c915e532be02980b2995b11c4236866a995707ac3494ca9969e112a642c3f91909329e34886970e8e07c2652c47307b5328e3a3878e99431454202851a964316845904c9f8a7e18da64ec3ef0d21326e2918516993301ec2d384f8992f1cec3484c958d761a4a649cb490f3932463c8828b0f0d323e4d5879c991b273c645c83f0f39322600b80de990f17a41f68518990b1d143484c838dda19aa640c1cb0d3131fe2df861298fb0f7434c4c7b87ae13e263cc377185d31de5d289aa98eb24a43cf8843136531ce134802898e3037c27a84030a2d31be0e5869298db168457c4c6b86361ec2634c7c918cf2e644dd4c658a5e1eca631c5430f6531862a187b098bf1cf45a94c5d96fa1412498c9af1261316e4e5892c98b32dac4b44c5780620e0447ac861131223d262ac7050fb5314e0df86c90e0619b2628c875136e224260cc481183125364db894c90cb255441dc03110762192627c3510665313626585bf0aa1312e2958c4985ea1ec2623c30f0f6531161af87e2916b1c5c0144845908a22d2621c7310fd922c64d788b0988330f43e64c3f87ae19aa60ac71b182930f657188ca98772b8c4934c398e4e30de31d8684986b18ec3444c338c761c9c34e8686986307a43494c2f8b921fc2616c5fd0eae1ffa615c3f10d2130a65cc8956984f11f421a4c25852600e2611c6b90f5930861ee8684983f0c3c3d84c1d8b9a306e30b8c1989061fb2475c8eb06b923264df88c8982f178428a496b937e25aa60ac71d005122064af8880973b2b643938b9c98271b443d64c1187a613ba41fc83f135922164db8884981f057c1cd4c0d8fe212343f7485d806203cc42e88879372221a605c5370f653026377869d16cd301e39e8800980b141424587ec98071cb43f64c01861e14f43d84bff8bde2fea5fec1bf0d9e19b25fdc7530ffd2fe64d88b3f0d0d22ce26184e2908321044594bf78f32231c4e5899a97eb17cc5f9c4470acd2fc6390802897df0fa428b4bed918e2fae42389c90fd92fa63a1880097cf1e8c5f2c7cd17c726ac5f0c9bf13792f7e29087b297bb14843d84bdb8a421eb25ecc6b30f652f5e29587ac97ab14ac5d04bd391a6231a5e8c6d7174520f641e8976979f1b5c5d04bcd90222f2e36b87ac9793170c3f84bc78b7a14525e2c5f70a352f0e5db82c897831cf43ff4bbf8892159a5dec3eb15ad2eee36b87ae977316442b048d1908a2342492cbb512492ede4648bb5907a2ece4d587a097632e6c3d04baf8f4626ac4df88c905992eb6421892897570b345d4c929174f257c4674ba5937e24925d1c52b0f652e8618c87b2973f25bc4664b9d8fde2e6e4d48b99939627225cbc685172b2dac4d44b9396921e8a5c8c5f50a3520d641a80f2971f15bc3e648a9934e22a25c6c73b0d252e2e19888e1908e23825c4c84713521e8a5c3c3f116e92e1635987ac97071c2c3ee4b818a6e1eb25bfc3e10a0a12343424b7d926226bc4e74b7b87e21a5a5bcc85f1217269c485482f8062217441788b904692dde2b4854c96eb147c28b4b478f4622f65a388c8906b222c41a88bd04692dce40d87ac96e30fc435f869696df222c4c488bc96db0d441644b6b939625d25b4c47300512d9e31d865c96cb04cc2db846908ee1ba25b1c8110a821ec25a7c469169d2d86290851496bf19bc33684750e3200a25aec4a116a92d6e12186ea96b3078c360869696af1cec3754b55852e00e25a9c80f0ffd2d462358564915b25d44e588ac969f11ac3ed433f867e15825a6c7491697202c3ff4b4992d62d1e4df89aa968b026404b8aec9687279c0338a1c9683236459fc99712f52cf60cc86709677040c2b0496f908225ba59cc09105c12cde0ea82de966b0244033850709c22ca6594892c966711dc3714b318bf62cbe2fc8038965b20f446482ca965701842704b29908e248a593c6710cd61b340e14b25908e24b42824b2383b62ba2580c00703562c02590c59f00512c7e1b18af8963b0d8c58dc36100512c6615f8b178582003a58ac6e50dd609b4589c46b00512c464048802961f11040144b0d8eaa2c2e3a9803896132174583c02110a320bc42848299052001a582c4490dd12c0e0038b01804220a44db884e95ff0b7c57ec9a911a7272c4694afb90b626dc48e4af98e261c440144af7888e2bd62fc855e95e70ddc3f74af187e2144a577c44307712bb60ec81db15d7001c018882d13722172574c85d00612b9e3cc86ef133e2b963e48ae3907e2702570c3b50dc52b7e3518a6495bb0c440704adb8156145a56cc6a30f3d2b5e0f4869695ab1aa43cf4ad380fa13d2568ca65159f1a8c3ce4acd94421a8c5114acb945a0bec50a4ac995922ab455a869d15752b265648aa90d462aaa564c69f0d522aca563c1230051) (q (ReplayFast.packedGroup 6 0x22e2437c9b910dd223e4db888e91e326dc47848b7936e22da452c9b7114921d64db8874913b26bc44e4939937e36920c5c9bf031501264df8048926b26fc49d48e3937e238a44dc9cb1135218e4e5886290b3272c42c48f9939624e2433c8f910cd218647c886091d323e4474488391f2220a1d8c95f0761047e4af811e9237257c49f491992be24d2247c997091d118e4cb84628f3326943cc48fb93461e6244ec99f0f31226e4cd8798913326843cc464592c61912447c9610c8921ae4b2864490d3259c322448f9236123a231c91908c50ec647d83b08317226c0c54867913a062a431c8990315047e447811e809321a4024486190d6012242cc867009100c6431803090ab2184018402190b20082429c853004120e642a8020800f20e40034837906e001a419c833000d20c641880069c670c047194d818d3a36021c1c7270705316631d8c589c731e845514c798f8231e26f8c31d1be1378618e8de09a271a846894af38f822bca71bc7b90fdd38d63658ba29c67024457e87a09c63096c1574e2f802e0382716c4470abd38ae1fc86989c53111c3714e27888e1d3c3714e25802e10aa711c4470949388617c8b38937b26f43d04e1f802e038a70ecbb119a1232e4d788ca935b26bc4d687a09c37262c39a4e198e1a1b8c233866a937b26f44d54e1780b2030270ac7070e1200a2709caf90fb9216e42d80309c2317944014e0f8bd6200a706c68305bd382e2c28e0986b21f32703c28305020b7a702c37f1c07173c3f8406380c60d641654e0182360b2a42bc02112a6215a6ffc5d1099614126fec56f14dd37ee04882f905c633d42854df997c224ba6fbc6cd0f6537d63dc87ca933b0fc465f482d905a001a481c95312052146150802110a2230a4bdc9b1132e25ec4d589bf133a18ec342879907560f8a480c9a7120137ce13b827505bd23fe4dc88fe9be31b5c2a187b49bdf013409180849bdb005c06c4deb89061dca6f4c4170cdd379e3928de587ba1a426f1c7250d25378600b854301c1377e3dd856f0f9137762b48612937b26fc4de87ca9bb71d3440348f583b2190c34343838e521cac01888f507052bee2578afb006135c62e18d709bb30f2c3354dd787d2144a6eac5f5100d374e14d81cb044d2e565ca879c931f1b343d74975931e25d26e8c6d70f65373e2658a6e9b9b0f9c1e584289b971db43e58dc997c226426e3c3d50cd522d638c88b49b8b00c442d88c0920f26dc4834dc38e9a29d26e0c65d0cc618f41e14dbf86ee0cca6decaf3145936ee2cd87df1b7315842af826d024a36de5a780289b6b0fbc34b439782b6057c5b04395872e00cc1ca4d7d9382256c2c28d7d0f9936ce1bf85d90fe136c62d785ad005136be2d485ab005136b62e3861708fe14126d5c025004e0da26d3c3150156369c0708da9881a145a6d3c12902ee054c28a4cdf8da6337a6d2c99d0f31368e0da866c9b431d2c1c588009b3f0aa43a5878e9b3b14ac6094d9b8d8a19ca6ccc3911005365e13283689b2b14842794d93872217fc4014b9f83522e7c6894d9182b6146a42dc9b710b52e7e5cf82c898b31a1462c865a99e71e6467985049b1f209c3ff4987936e261a496c031013621844c4887a908f211c4964d8d90121ffa6c5c80f0f5933463dc8cd09b131ee43e44d878d3a196a16bc2d70cdd210e03388431389361661d84de924f26bc4934d839012353a4b6c9af12d921fe4d7887e9a2318ec3508d109b031ee43778c391a5e1f226bfc51f15e135f608a86129af7235c17048dd91f223726bcc055020935de39286e49aeb06a41664d7390161d0c3ff4d718f7e348a6b7c5050d0a2cfc4994b89971225d25cdcb9b0fd935166a285149adb1a7461c8cfd0fe135ae37787c9138226bc4d686a90f3935a664589c09acf1cec3c54d6583c61a4a6b1cbe30f3d35861dd8d5a9abf0f742824d5d93a21dc44cac9971329356e3ce8d5998ee137a6abc6c7187d2e9e0df86b70cdd24a64948ba70595355635b866a9aa70b845a282de90bf217c0184b97972e1e726a8c4510869243e4db890f0869353e3a687fe9a9b1c5466a4d4b90162f026a4c03110c2262444a8168985330a43094d4799fe0b824aec95f12b9351604382e09a87112458283470acd3506377865a9a7f1cf44134d3d810e142a69dc4cb19d934e629b87b09a6f1bb43364d35867a1ba2699c7bd06a21f32698c69b0f392ed65da89bc95cb2b543778ae49a5f2dac4dd498f9396263a696c75b0dc534ae63387cc9a531f2463387ec9a4f2b943cf4d258e4e1a8c691cc8d0fd934865f089589a3f0c540704d1d8dda1f7268dc3711001345602b8d149a3302ac64d4d17864201f41924d15877613d2689c1a916cd34460d4865e9a1f14bc6354847908e26a43ce4d0d83f21db2685c6ed0cb534261f18b7996f200c2683c3f10d7e14ac2154d0580ce0b32681c1d50d0d20f60ea87990d0e20f44ce4d0185be33fe4e788d7935e235a67ec9cf12f326bc4bc4cfb8d7e1eb267cc9d3175a137a492c92509c133de05580e099eb24d44af88da99e724bc4df899c9087210c4948cdc99e31d344004cef98b626a2676c0910a0d33ae4918091108e24b42834ce599ca0b2a674c34b0591339e26184de99cb316c4634ce387ba109a670c7250ffd337e18c87ae99bb130c2704c939926197266dcb490cb9) (ReplayFast.packedGroup 6 0x2cdc5424e8394ba0dc452f8a150ad6130c74b8a0d1b1a3a3449c88fb19e623544ac8bad0c2211fc7414e8d8c761d345034e838986138426f8067077e275c2a187b10f5a0bd418a86bf13ee354c5034e6b8c763a6a524ce7f14923b3c7578e6b0fe2273c4e68927126220fc7418eb11d6a3b3426585050a0e3b4c4fe8e8d14f13b4e49a856b09c2153401e83a91da53b365448e8d13fd3ad65568e8d14093ac65008a971d1b3a343d04e8394062a8c7468e38949339fc5258a4514ae29345098a49148e15ac74187f11dae13144e78ba5126a24c46738cdd0a9a0efc0308edc9d5f29647678e7f1d5e2a0c54689ff14fe286454087f10352131475989cc9d5f3b3c2618eb115362a3c5488a0114361fc40d489cd1d5e3ab2758c4c31d622a7450f8ab10ad61fc44e789cd124e24c444e893509be337428283ad0a9a11440308ecc9d63130c7588a29143a1fc42b589cf139a249c498893509be337428285070a9a0efc01e8ed29d633ac43f88aa71d2e283a758c4c3139e27344938931113a24d42828eb10ad615342428eb49d632a9450181a91d613ae64018e7f1d72292c5228a57149a284c5248a470ad63a0c2628ed7174a24d426f8cdd0aa215341df806900c23b7448c8c5b13a6255c3f887ed0c2604f424382831d233a440784edd9da6141276dc83111113b5e5228a4b14921314741856b125e25644e685050a0e184430987f10fda11fc09d828310762154486892111163b642a8893d124e137c76b83c10e4e12ba76cc13b0086042c0784ed7948a29242628a4b0ad6137c1df83e49dab0c543d74eb99d9e3ae450a4ed392723b4631d863f1d6d3b3e3e087c315353ae652c8eb914c13b362428ecb878a23f448388291d93190c1f24ec786f23a4a762c37912593b0e43c885e9d73297475c89fa9d83394475fc93913993ae673f8a5b1d2e297a758cba5119224e431d863d0c7e2a7c75c82f51d613ae616682c900d201841a5834d10621f7c42985691d513a5e262856b1d7224bc4ac85050a0e1844309847f02763a5c17b830318a2154449e89271d6a2272628c13b01d203bc0b48c5101353a5e23f81a9098a3afc31e863f1d6a248c49588f911a215442a682c901d203bc2278e969d6b18fc31e863b19ba018475a4ebf8352131444e88fb0f3224f45d688d10aa2153466e82c901d2113c033834d1d7b05a475dc83911293ae62b584c5174a24d449c84df19ba15442a6863b0c7a18fc1e0806900ce01840768eb70a0a316c4ab86110c2611f448ac169086a245444a4eb7890a3ad61f2800712193ace49c8ead0c760bd45428eb18d7e1eba757c2f5060631844f24ead974a232449c82cd059218f431f806900c20d34414884f1d5715f4754c3c109bd244e21a883112253a9e4d58ea58c7624e2751ca1d1d43286c2df8a189d3f29c453785bf14d93a7631d8e990b7e3a6e3a68a9e9d331d345424e8f8c7a3a3a735ce7f15862ac45538a0f14ae2a347358a7d153628a40d484cb0f3a1f0c2b583051356356c5d288c9126a24e41e083bf09c20b242a8863f007e043474bc34d16053a5644881689d2713142b586110c26306442a889502d2042c089855109c2249c49e4e91910e2ba2746c305142e287450f8a1b0d5a15ac262879d1ae226ac4d489b3174a24d462d8b9912ba15443f880ed06f23a32747c63f15d53a3650b8a1d143628642b584c50a0a138430985510a0e122c089803f01762ba4437806a9d17184c60e857d16113a264fd830514293a1e74382ff060a2842743c9f505f627da742ce551d071f043df8a489d031f0472a4e7f9cfe3a0454785d115013a062e185c914fd39fe5538a8d0b7e2a6a73ec2390dcd39ee2fe8e798bfe00e273bc495093e10aa73ac9fb0d562992739c4ab09522c22738c40f082a1e2a737c0910a1539b673689f70612276a736c30105fe275a735cab10d5a283a734c1eb0d31399e51e8a531ca22b0a732c2431c2a1b92731ce150dc5398601b849b1cbf1bac13082449cbb1aec3484e5b93ba39444ed4e59893e0fea72ace551485395e1bb8a2c9cab39445164e5382b20412728c3770fe1393e251875b0c0b00cc30446018c0a00d43004e4d8ef61df43714e4b8f7a1ee452b4e498f2a141c723ccf505c539161e484249c871aac3578aac9c830b6c15a81c49c7f0f4422484f70dc609842b2870d158d38f651b89a3142138ee006819708961baa718cc710b6e13ba6d2c3d1001d31c627a813109dd267e2cc899e98731eec3de8a48973f096c37249cb876a0f344d349bf8f7a34cc3e486ef143d26e61a887bd0dde268c61e87ca936f18ec0ea89390d1226be28082e2934f1b8c130872292c3063c4b049a58d5e1e7a4d1c1a916d9268634e8a06933f15642ce82610051266e29b89978d7e1eca4c4c1a9059125fe29c87b30156369c638496788920ee24b2c53712c71b2c3d942618dc60984375496184ba070a4afc1a716cd254e3508b9e92931a7461c48f7850a38c2010c8f70041001e47b8006912f23dc44b487d91ee21f2446c8f7111900c64a98030906f254c41b494592a6252242ac98910a920e64c4883890672624419491593122452435c9a710d520c64d3883091bf269c46f48a1934e228243cc9a710f121c64d38870909b269c42646459372191249fc9b912fd24ee4dc8944922326e448848b99372))) (q (ReplayFast.packedGroup 6 0x1a6c5ed8a669e4b170c52e4f239d9e3c8c5338a630a4233ea791ca670c7619d40d4852117b61ec417a8d15139a1b446e14f218352345274bc5690aa534564b588c90cbe34541664c85990a3a5a78fc5231e2f02ac28a4c85990a3c5c2e18de515313c7626889389e3705a430c4f1983a6073c5754c85990a3c5e6f28ac49d2f37945524b9b97361e7a642ce9708fa3b3c6f28a27141a2b041828c85156e1a9c3cf89a917321fb43938abd1e231c0c6ab4c859d9e1ad478b89cf107e1e7c3578abd1afe2e1c6428f109e2f1fb43928c2a9e2b3a243d04f139afe2e1c61584a31e2305743034f0f87763c36337866b1e1709ac0e14f098f3a299a3f2c7e509e53c1e1a681a505913c1648388fc9d2f11f474b8a689bcb1c2c6f28f039b621f6a763c4d309a203b45754e979d2e14843d684ef0cca1f6a74bcdb11bcb1c843ee826904be19c437286e907a2127465447e589de015c33282cb06961f926e1cee70fd911f623e8de51b8629a2735c4c3139e274c49389311cd622726e1c6471cfe3b3c77d8dc315862a9c5078a8d14fa2a6c74b8a289b873bec73f8ecf1b8629b454489ff14fe286454084c50ad60c143d089ab135226cc5d289351732257427085510fe2019c0768ec69b873bec73f8ecf1b863be2592cb251351370e34d8dc3143a289450d8f011ae1370e34d8f051b863c0c5514f058d362a5c781c79d13522e647814dc38d36191c78184cb139e274c4938931107e22744ae85050f3a29e42b58dc29e071fb4780c7251dff1c2c3718efd8fb61f745a78ef69df71b2c77cc70b0fb61f7433584731def04cc2d94ef596fa1fb2777c0670ad613826f2c47d1bca3bbc5344ef39ca20ddc17b8ef183aa3402777c6cb0e1619b43ed87dd04d236c2776c0f300da21c44444eeb86ee0b82774c9cd0fd93b9e5318edd8e4e2992751c6b30d21379623e8a1514d6296c4fd8e7f1d4637944e7883f1db93b961e883b89bcb3b3c6f289351192191c5338a5d09aa297c76fc3050fe20de41bd87ed0f2e1e844d489b318b625742828507075a19f42458eaf10be066c4354ea39d9e3a8c5058a01099633cc49c83dd135627343ce87ed0d3619ec3928691140d3a8e7678de51272132c52e4de593563b7223eca610c020c9c23e8ea314b6285473f8ecf1dbe379452e4ee386f60de45844de58996226c4d48de515863b845074de5899624e44e6889b13521fb43928ee31416333c3ce8cf3140e1a6c6f24ee38996226c4d48edd9dc2299a4abc4cb127227343f888fb1236246444d88c712ae3b746794ee1860a1e8276fca5f1cfe3b3c5358a5d13f61e5c26a81a914ce0c143d089ab135226cc464893518b62e644ae85050a0e3abc3f84edd9d5e141a751ce7f1d46296a76bc0bb0c253a8e7518a5c9da71ae43d74ecd8f620c544ef4ea39d46297a75ac53b1d670c543d84ea39d462852758c0ef16053a8e4fd8ecf1d463ac42658eb51d663ae631f863d0c76132c4e789cd126224d428285510a9a03bc75b4eb189963ac475ac939139a3ace3f88a6a9d6315a45348a6b0c7e18f40d484cb185e273c4e688cb1262238c28387df06960b3c1648333007a0bdc18180ed105a21dc04d4ea38352132c26a8ecf1d46226c47d893919e6255c4638919123627342838a6b1d5f051c1bc87ed0916215442d8873112a3ac42a8861301d23aba758c5710ada213c1a682cf059200f4181806c9d4729a431f863d0352132c26a8ecf1d46232449a8eb10aa203a4077832b059e0b24181806d105221b2758c56903521f7c1a582c905ea0c0c3d8853b13bd3abe195816906060b22751c63d0c76132c767892f139a14142838147149229aa74fc53719f529261bc87ed09162de41f2447d9d720dc4524847d14853a7649a8edd0a993a0e1c8803892270c54630447d88fa3a7c7578e9d18a23a8c4898a8f14fe130c7464913898a244c2df8a891d0627fa74ecc511d393abe54e8a830b7e2a4274ecea306e23ac454589ff14fe2a046c681a9098a15ac74e8eb3113623544918eae9d63297c2df8a5c88fb11f4628c7c314b911f623e8c5114e62ab45028a9d143e2a0c5488e97860a130c2b587a1135626a44d98ba51272316c735c95d0a0a370e74c861098a331444fe8a6f14da285c53c84cb060a1e844d589391b861ffa628cc51151227fc53f8a1915020c140d484c51cd53146261891318a227d45128a1b0d5a1e744d589a9174a316c2828ed30a0d31462618c511d1b280454b8e8383520c14735c7a11d5a26aa628c4c30ad63a5c5058e6b113623ec4ab89a91232246c30987a1197a141c2a882fb18a139ae74b8e8d0ffd244e5018aa3143a0c143d089ab127239ac3ff447d9d0629cc5578a9d143e2a0c5488d8d0ad6130c7588ba5126a24e427084df0a9a0ebc03084511d6a141462d89570c2211f44894ecb878a001c4824eb58ad6137c22884e100c20ebc24289129d63130c2b5892f12b21414308847f1d62226c47d89231236137c2a683a108ae243e1e2890f11f93ac62b5861108fe0eb474c892311f215442a680ef089e244e758864312253ac63a68aa89d330eb423f84e109be018422b8eca9d073a0c52c4dc38c76370a741c3711d062a2c4ff8a7f14322a046c681a9098a15ac75988d51d5e248c44d863b1d313abe270806713c6150c3d887ad05ea0c5435f8a311d37) (q (ReplayFast.packedGroup 6 0x3ca47b48af90b423dec7bec70b14c13dee3ef834b0592231c62d89fb1eea273c3f8837b0dda254c5318f7914b6130c282889b0c7a29227bcc52b19f53dd646582c91ee70d2c63687de9ed31c9419387dd0fb60d2c2b485a105920da446388cf048e09945cc895d1caa1fc41bd83791ed23dbe4ef85431d993da6309861102ce129c739878d14c93ca679481a5033606a47b485bd1eee06a40cc8f6d94c23b743364f69864e39545308edd0f5e0c544ef870b1ecf1f743ed834b0ad23d9a76eca611a3a1b1476e4f6780ce0b2c4678bad12ba20ac27386130c223bec0b38457109d3ca6794837b0b9e3dd2794cf290b7a17342e48f6c9e5306a4530870b035229840cc8f731e5219b2742c9fb1ed216f42e785cd0b923de47b387ef06f22bcc6de8a5b10aa2ba47b7887b1b72019c2b48b21059a3a1412388cf09922eb4440809f09ce03040b38b07078214ac7968a609ecf273c4658f669ef33da42e485cd0b9e16f44fd81a9033606947bc87ef06f236f45308a5b10be2ba47a08db916421c843ee834b1ede019c16588cf175a20ac26384c910613de64fd8f690b9217342e785bd1edb273c4658f45139a238c0d2819b0a8e3db41bc8ae91b7231b43ee834b1eaa0b2a7b6cf6d1eef31b46dc4f6d939e232c7a289cd11c6235c2a387dd06960b2c199806100ce03cc4448879013a0b8452d89df1eda28b27b4c9fb0fda273c4658f071ed23d9c1bd87ed1eeb06a4530870b139a238c4e788d70fba3dcc1a58a2d066605041704f6993f63da41bc87ed139e232c7a28e571eea3d9e164834b1ecd3dd64e88995035229847b986ed0e2a299473982058ed608143b74f73939e232c3ee87db069615a41658e6b00ce3dc652d8f6f93be3db62978ecc9ed3151c3f689cf139a238c4658f451ece0d2c165833300c2019c079888b110a22440b48f689ed71c2c3ed4f6993a6257441c857d0c253d9e3ef8f6598da1f727b1c54319f53d86295842c9ebf1db43b5829d1ce53d7657c8f5b84761b927acc4c30a0d3d3e04889d69e8b0d3c03482ca9dcb1f045354e9788fa3a5c7a28a6892f729ec5068ac112f617242de83050f4226a44698ee50fd63d3a7abc2cb021a0cca7a7ca8b141a2b041828a7b1e9e1c945458a7b05760af46bf800f156e112439386e30e062af27a7ca3f05be07547a74ee5941a2b0418287a113522e645458a7b15e628fc15d82bd001e11241f48ee492f7172454585cd0b9e16f45068ac1060a1e844d588c91e7e25ac55786ad1e8e0d3c4bd8f2f1e9d25ee3568a8b13522e643f78379107624344bd8f4e9e171a4c337866b031a3c2a7aac887117208d419a803f01e53d463818f509ea71c3c3384f518d6219b27a7cd7f156d3d167a28a589e9b1bc4255876a9e5f06a431d8d130e663cba7a5c1690c293d164fd8f451e930c145334f4593f60c9c7a24f4783521ab45a3cb4705913d162cd87df0fb609b43768a6706d204bc27b83bb0f421c2c38289ab14c239d44b58f438352198a74bc47d1d2e29a279bcabd0e4e2ada74bce9714b1217613e885c9b731f7c6dc87da9e0300fc7764e97864e36ea729ce97066536ee2cd87df0fb609b46dd8f01025e00a45a78565009a394a780c59b1d9f14dc279447d88fa2852756c5731d5111f623e8a5e9d2f23a44ea447d88fa29aa746c34b1705321638586708b6706a4756447d990a11f476789fb0b660c1474b85c30b9e17345378a991d1a2a443d089ab135226cc5d288c91732257479b8ae910be216c4488f011e7e3d0441584df09c201a458384571e353d062c0857d160d3cfe1828f069e0329bc18284c7099220c40cd82cd059201a403384d9069a05a4583861909562a543638ef89d2f27ec1828a590f4226a44d98b9912ba1fb474b8e8d15223c0454c4e8d860a1e844d588c912d61e6c0d486ad1d1a3cf61668f3b8f2e136c32f4e978fe20de41bd8f351d25312e3718e970fc116ce5348ecf0b663c946254f398e4e2bca79bc3791e021fba662c19b034a3312796c6cb0f59312e52e8c4b14cd3bfe28b851507ee0fcc303803303e5312e76787ed0e4a1fc41938a59098a15ac6258f351e5a14bc77f89e89e6b15ac262830300ce20ac491892b11f223442a8832b0595312e0d4852b18953a161818baa98971ec417a8bab1d9a3a125d5c067175620aa2d9c9d312ba273449a89cf124e0c9c6258a79152e13142b585c3113a20ac2a8854d01d203bc076842f184e2ab477f870b0fba1f6c374813304be0a442d9824508e6063c3384c27875e18fc41680071126245c0b48615089e309a625cf2518953cce3658bd69897312c52e4efb898e13244144c4b939e249c6258efb098a15ac415852b1e5b1eb47668f299a3a3bcc5164efb9df629ca68eca610d66298a625cc4b0352273c46582c906963ca468e869b17ad3ca6295863b139a3ca43cb8eac9e5333ec53a4d1d939e25b468e865c990b297c6428a149e47134c4184c8594d6321423e8ecf13f63c8c5308f2503520c14356879f1356232416489a917321fc41958f291532147c7964e97885e3a5a798c1a90c76344c6218f2f8cbe2ba422f8b069e5b23241668057126a13cc68a85690f2e1542794c1a9060a2324164834b0d5a147c7944f2b8fba1f7c2d78af89e532324166805712d613d41dd8d1d0cc53c9e380802113093c8e5308f251e46) (ReplayFast.packedGroup 6 0xdec2e685c90c1e2154574888b10f62c1c126833501e63ec470b4f7f8a8e3f3c4668841118e270469985830ad20d443e58e0b139e23941bc837b1fe23dfc7f787ed0cef34cc2c183510f96382c1bd8b07034a093437d8253066a03cc02380010006226c32286770cfe083a7e7c9c12001192632489c1119627144ae89bb1732238441f8fcea00b0f5c3394fcf86a20b2c1bb87a1147a40142c28063022627bc7e78612a00b0d44164819b05963c1c2a3900b0ad24012805c37906f60d44804cf75200f3d5457446499a6615a432488cb107e40161a882cb00ae268c3d08a791fd62ab2801c2cb00ae3fae1eb84f69c7f3fd47f546498a8e400446889b5119a210446389cf11ca0d443e58d330b0615a470583770f4229e451e8f7f0fda1c9432486fb155a38fc7cd4649939e1fb439288e50dda0de41bb837b0a8e20e444586e504660cd40798649008e226a7bfc37906f60d442de85cd15d22c1c1268f7f066940064728d330b06382c1bc837b06a20b247838ff503363fae42b8feb06693fee1bc837b1ff53ffe1eb84ee9ffb133c02185069ff71e844d588c91e0e2c1c57485cd1fdd3fe61e884ee9fef061c0ef4649960e215c41c88a711862ba44c1888b18861cb407982a30dfe00040d4864903be083a7facf07059620e401f888b01e53fbe4e7895b11263fbc5744ff3976e3cfa7f8c9cf12b6222c4428855112217347f7cc1902d2185a3dac7b514d53fb609e86129fbf05a46d647b588fa0c9c72587b51fbe297a7f5c8bf04693fa64e089bb1196227447083330662062411a801b034a03cc7f3c061059d3f661a88fe3181a273c4e688cb17c2238c7a28f071a660ccc2c38fd91fcb22144274fe386a2215442d888b1fc634cc3e585870b12213c5c5cf07049a2e2c4634fe3938226ec46588e11fb20cca7f0cfdb14b53f7e2bf8d3313762e643f885cd0b9e1fbc1a888e1066209f419989c11196249c2a38b2b10aa2ba444580f300d20b3c27081811f653f7603482ce9fb714bc78b4fd99e8a0b2c03080f29fa30b3c270819b1f652cae2648b2a8f6b0c9c23e8e4b1fa21ed452f4c058bae30127ebc48b0a093b562eb8c5d18851ed64fd857f1a6627144ae89bb17322704465837906f60d447e682f50606395c4ef8ed503520b3c030896d1eea1ed45744ed59d663b5452d8edd19a11ed62a18fbd0f6a227434d8f3a9ee33dc472b4fd193f60de41bd85471fa22a8c1828fd58f420c141a889ab17c223244718d330f963cfc1648f45059611840cd8061109e221445b80f31fa708d419a4fd19e923f327e7c5bd0b923e145444fcd8afe34cc4e2895d13762e644e088cb124e0de41bd835105923d1478382cb033601841de8f758b9a3dd21dec85b077a2ba223ec47d14293f2e511872714413e062b48f809f931f7c3ee872116413f1e42d8ae91e823ecc49284df07820efc427805f10593f1635d8c2a9f87216c5748f411f863ecc4924fc380ca016c1dec84f077a20b27e0c3f10a353efe44d8fbd8c7e18f44164fbb8c7e077a7dcc5c91eb111f623e8a5e9f6f337422e84e288fb11f45344fb59e8220ac7d9c4c7099220b27d8c043013d3ebe1dd866e9eef0754680cd010fdd3b160c982449d2f0dec7624bc791aa273417087f1010e2f1a2d9c7c1185e16cc4e64e858f4226ac4648f071e8a26cc4ae89a917321f040cd8f891eee0dec1bc87eb1d1511f674b847d1dca3a127d6c06900c2213c4298829109a3eae0e78013042135862b48d609d0b3a145354fa98e1619b27d3c5431e593e962618a8c9f4724a466e4fa1913625a432e4eb38a5e3aca7cdc2bb1ecf0af40074e859d0a3d9c7cd8e8914153e7e0558f7a9f3b16f42e48f8513fd3e6e7b38e851e913e661fc851b1f2f17cc01c4f7b8a5a0fc428b43f987f200e2745cf7b02d23a2a13cc7a113562324166806700c23c1c7a289b312ba26a45cc89b11082238c3f787f10b9e173413c8f6f10b62ba442488911182213c4438f4102d203cc30c83370956061400982a3041909e613c827d0502083419b80f311123e5642680129f2708cc3724f9184f20a041074f8f84fa2c227c6c93909c60e9c4344f6f8f4226ac5d28f6e9f131e844d48b990fe217342e787ef135623247a288e3174a066c7c488e3174a06940cd81a90afa3d04662885715d224e4399827d10d20e9c19882c709c53e267b98f89098e137c7c5c3a712713e2641988311116217c079827d066d3dde3d089ab11923d144d48b99174a1fb43f785cf0b9a0de47b7c85b10be2ba44278f41077a3dcc4184f679d0a151c4fd8f6f1ece16f42e785cd0b92299c52d8f890fd63ddc3d089ab11923d1447187dd0fb60d2c2b4833306623dcc42e4f898f4226ac4648f071e8a2e943f78dbd06f2216c42f8ae9109e3d041de8f731062066c16680671f0f277c7c2c0ab1f0714b428a4f738992018449243bd898e0ef426f4ec385c2381c761809c9ecf3dbc3f8837b06f2299c3d089ab136623244ae8f451e0e3a2c7bd816900ce3d9c7b982ca9f030d2c3ef4f7b9122224c42d8f411eeb30643084f6780ce0b340cd8f669edf273c794c83f0f42299a742c9fb1d0a0bdc1818f289ed30eb45244f299ede28b2742c9fb1d0a3ca47b485bd0fd63dec7ba88e518da1f7c1a583331eff03942b04f7b864e1f743ed85a106d2097c6bb4f6993f6)))) (q (q (ReplayFast.packedGroup 6 0x1f0474282789f9b0c143d088bd1e893e1e1828ff29e5317247948a5a9e3739cc78d4f298b7a3e1a77fc235066d3ace1a987cb049a0cc2747c37b06f22ba26fec6fb12bd02fe05f8a1495ff01d409a49ad8fe20de41bd87cd0f9218447ba835308b62c2248ac6a703aa2bfc3cf447d938226ec47c85510a9a03bc2438e8f113902fe05f8a6a886310c42a640bf93f626b405f832708fa392c17b83050606245477f8a8f146a2a8c4f38eb51bfa29c43f885751d653bfe1938e4b202e28cc54b89e51dfe37f45c58fcc9d67319c699491594be26b418180bf08fa24547fb8eb29dff28cc75a89e49d673d244d64e1781560bcc15d82bd1dfe003a48ac3271c962e2c69989c11376271447c8b9912ba29742e187ed14b2170c493837b098a22742a68551090e0ebc07484df0c26184422b89149bfb3acc73f4b8b8afe37f24d6c9fb135a297a4a3c8e3128d26b605f832708fa392c4d6901714b926b64d688d1138e34cc2b78a5c935b2e2c4d6837906f60d441648f070596066c70b856f0b8634cc4dd89c511f22e644ae90191a6627144ae89bb17323a567ba861310b6044c74a4e1786ee28cc7e78eb51c2e27924d6c9ad0ade34cc79489c0a033404402c90018b863dd43088ae9160e20b422784d10a992ede09680e2935b2a5c5da8bb7135a40025c5c3511716405c537857f1a6626ec4708b9906621fbc3f88c0d04fa173c7f150178ade170c7e6cd3318ce1fc25c5cfcd14b11ed621a8021122d02fe3da80bf141e29f45c582f7060a0c0c5208ac31d6a27ca80ac141008603ca688cbb51a652e2e3da80bf141e11f41a88b8b158634444e088cb0596268c558805714fa14dc7d8c3d709e9344653e8a0f17162b0c1a88d331f6223344b78a7d0a6e3442809c14b0b8e2ba2688c56909de0eec7ff8cfb1562344455c50038c761a8432f4fb18ad23e3e1658d3980ae3b3a5eec1431fe92e2e5da8d330ad22edc1a88a7d1e8e400c5584947807e0cd432ac27b046902fe05f8a5e8b170d4469987cb08c22e2c124811102360ccc16588cb11c909262c58839128d08365db82ca817f1ed42a3847d06a20c9c72580bf041a27f412482f517ba1fc44e789cd119620fc5f088e31a66382c3e583330662160c126885310e2228432a8d3914151956183879d049a3e3c03682cf030219527c7c001007e0b3c32ac655035d2f7617a85c913fe0eac5ee8a0a87573a1c1838fb113ad09261a88f5707561fc44e789cd11962f8447182c9059634cc19983310492060401f858310ae20e445f888b202603ca1d5cf5706a2173c2e683ab138226ec46588e117320b2c19983310fde00fc42e43ab8b9227fc2e685cf0b7a3d5c1a88d330f9615a42c183ab0f42282c2908bdb09de20d62008512875726ac4d488c911c62e6416483310fde095c7c7420d86a20c9c7258a59106a0bd417b8305060608343f889cf139a232c49888e306660cc45f0854706a20c9c7258d331c161f2c2c1824d14ce1ec41d58c1a841b17241068c1b0f61083651e820d13dd20d67ab8834a01b40347abc3511ead20d62a38351202a27044dd88cb11c22e641648f0705960ccc19887ef0fe2066c01f827d0b9e20d280ac547201b0d4469987cb0b062e2c80687f1139e273446588e305920ccc198884f03363fd445b9013805608d21d5c84f1072214c44288731ffa01b407982cf0282066c2858507075620c27abce0b138226ec46588e11ead40467058c3d00c5403e2e685cf06a240344e089bb119623845cc82cb06660cc43f7805910b940362e685cf06a234cc3e5858317162c1c42b8ae9130640343f789cf139a232c4718ff5066540361a8827d0e5e0cc437f88e51196268a05fc0bf13f5402e0c08249046938fe2918e3ea0131b1c33650078a161414022809a9f6316f42e48f1f13fd02fe3da832708fa392c05f8fb114b20c0c7fbce570a6e3b327f8c03d099e141a473cb0711ce2ba27f7c855200e21cc000806c9f6311f41938e4b0f6a3d2405f4f7f80ae13ca7b8c1a5059d38fe0558c9b05760af427783b3001d1926372828d007108362de85c91e3e2a2205fc6490a8e02fc1068e1786a2232c16580630592066c783837906f6385c4dd89c511c22e644ae8e3f06f20dec1a885832011385e1a888cb00c6268c78382c906f20dec69987cb0b063fd4427885710b6260c2e68e17066a23a44ea87ed0e5a1bfa70bc8cb00c6160c42788b70c1f066c11a420d91960d441658547041a27144ae860f0b0a044c30985c91ee1306e290853b13c5183e10689c512ba26ec5cc88e111963c1c1bc837b0c1e239e2e68f751832160c452cebd0c2d183e1a888cb0592066c1658f07200d08361a888cb0592066c783837906f634cc70585831fea213c58388b7112605a442d85cd046a0cd447388e912ba275460d40bf8a8e23944ad89c1139e3f3c46688c7119e25bc42088811efe34cc2c183510f96382c2a3860f0fda316c1a887cb1a66160c2b48e0b0a8e19dc60c8c4309161cb430b8a590fda1c941bc837706f60d4445281a50df6094c70b8a5b0a1602fc106821503961a6c3498a629c2f3b745ed48a5909e215c4298885114a23144c182a30dfe06a470b8a5b0a16141404580bf099a03cc1068831030a0cd270bc52117b613bc34d83bb041e3fdc32f467786f20dec42a8ae9111619da307c37906ee) (q (ReplayFast.packedGroup 6 0x113c2a6855306563b1c0cd82c89f3b180423d8c430c0e05745c38a629e5f1f0472887f1145a32f418289ab119233044b58f8706f20dec3f68f9d0bee17cc812859b0a3e3ffc79750258e4a310c81287050dc640a615e82bb204f1124007502595660af415d800f07ee00e47fbc1ef0d313e762cd8cbd136625744d48c5b1356232418287c10fe21fb452d8f9d0916307428580bb05960b341a581a90fc61c147e18aaa9f3b166c1828cbd13562324660896b1f0e0de41bd8f2f07ae13dc02b82cb1dbf0d2c7e14eaf811620b42668939075a1412524c3050f820eac3f8827909aa3fdc5248f9d14ba1e8426589ab135226cc49c88c9126a316c4ae8edf0a0a141c0d48eae949329743e08e51145a13545248a5b0a3e408e289851520430fa480fc0af0576003a524ccbd1352316c4d5893511921f043f8837b0fda132c49c85051dbe18f433e8a48a0331d744124ff7860a1f043f687250fe2166c2b08ff7017232f47c389ab136625ac464895d1982351480e84f720321abc396872707760de41bd8e731d1e1844583846107fe10541eb8f430d222aa280cc7c10fe202e480e84f7197a26cc4ae83051356232466089a918b625ac7c3837906f61fb428f8a5b07ae3cbc2458c1d0a1602ec16582cd069606a43f1870515553cbe018898b2032407c5558f2f0e69407e182870514c21f8c1a58f46a0331ab480c8aaaa03b048c0268080a0331ab434d8705187e29827fbc30513be1e844d588c90a72351270dc7c10fe20de41bd834f1c023a5416543ab8756299a4bdc12309ed0eae2e1827909aa1f041d5897b15310eae1d58e1b04f13f3607d800e9c370c1c3d089ab1192170c52e83070b7a35142e4851f14b535162cd84f30ac2015c091881d9fee0b2a1d5c5c90b9a173c2de8279017e0eac506881d13e22a2c1828ee10eba3c7c4d48a3f11a60ddc5798e0705be00c40ea8e1a875735142b485c90b9a173c2e185bd0f820eac73f8a0113ca3c7c29183051dc228cc27989ab13520ddc57980571192234c76182e105be0b347038001000601140ea81a915d2191449c43ab8ad23f342de856101ca17243e083ab13fe275c3d08f1f0a4626ac4fb84f311c636fc03d8ff786963fce57c87e29f9b0c1477089ab119238044718f870b7a15a42b080e50b9217342e784d50f823f343f7833704fa2ba443788b9046a00047e7c19b00da0b32764cf1f1cad35162e485cd0b9e170c2de87c11a8a39fc50089e51e3e0c147708a33135626a41bb901f15e535162e485bd1d9228344f88a8b060a3b8478f8523135228fc46983771a893b262de859b0ac2157c07285c90b9a173c2de87c11d920eac4ff89d70f423c7c29189ab135226cc4fb84f309de238c469895d15e6381c6df807b08ce21541a5834f069a00a444a87e30e3a3c6c5044ec9860a3b844d589b312ba26a446988e31f0e17242e685cf0b7a1f047e787ef06660cdc1a5834f04fa1f8c42a88951e361c147648a8705be35fc0ea8ab29f9f17247e6c5bd1f3b0ddc7c6ca2d13be3ca678f8a5a8c1f183c19a4ec993be28ec78f8a8684f309e452f4e938ad23f0a745c6b5185521761658333066201840a2885c9ccf3a3c7948459160d25461bc837706f62e943e08e97077a217c42a8005121625442ed84c30a123b2449c427984f23c944fd8fcf14b21f043f88f3520322a5c2c0857d1f19354648884c51d26256c4ac8927113a24d426f854d074e354213cce6704f227ec7458f9d14b13f0e38587e29f3b16042be8a671f1b019c18187c10fe20de41bd8cbd1f0e26ac5d288c9059a06a40cd8fc310ae310c6628f8c9d173a2c52c4e01869e38027c4c1691ce6185a745c5811d16299a7b4c7c10fda1c9c3f8837b118e316c44d8f690a093a2e3e087f106f20dec7c38e8a84f315a43e085bd0b9e173413c8a0b13fa15840728f8913ae0c1c65e80671356232447182cb069a3d047478f9d0fdd3e262e489ff0b9a173c2de87c11f121fbc7ce88e5107e1e847c28e869f3b0cdc199824b04fa3d045744f8986ee3e744fb42799fe609e2794c7eb1d1e1dac2308b0684f317242e685cf0b7a15a43e0827914f2278453683051f0e3b844d589a90ac2238c46980e51f0a28bc1bb8af305be381c19b81cd105d09e62a38a670b9a3e1c7a08e8f04f1399e3e083271e523e247288e6713ee28bc80e8fcc9f13173c2e685c91f12282c4fe89f71d0e1e841bb8af31ee626ac4d48ba51192234c76182df1c0e019c4158ae9059a05fc7d94f898b9a173c2a387c11fee0c0c7c48a79145e32f47c3837715e626ac4d488c911c6234c66082e105be381c04481cd15d2221c45c80f31dfd3fde2e485cd0b9e1f047fb8a79145e0c141bb8af30f4226ac4d4901f9192234c76182e105be381c0008003007a01140ea8ae9059a24e40d486449fef151c5338e5704f13ca67948ff713f6407652c90198f821fc41bc837b2032299a80dc19b059940663e08cbd1f8626cc4ae8f749fef27ec7f9cf8914b133061a78cc09f13151c7f98a6700ce0c0c3e08cbd135623247c482cc9fe70de42e685cf14ce3f0e0338303197a3e1c4d58ba511920b340cd8fc29e5327ec7948fcf94b23f345334f9981560bcc15d82bd03de003c7cc83f717893e4e7c983349f9b1f043f8837906f63e1c7e68e8b9dc226cc4ae8e8a9d0b3e145364279860a) (ReplayFast.packedGroup 6 0x298c4cbc543132d16ce4e788d71e36273c4658f451e0e27444ca897911ae22c44b687c11c2e28b477982df14c6072c5b88a5b098616cc7ef4f1b9e36277a68fc0ab0a5e347a78dc72714c6150c35f8de30f66072c18a8eb985be28b2524c9df0f820dc41bd837706f2395c18a8a491d723c6c2548ae90a861ecc36586bf14c2298c619863b039e3ecc49c4f1b93be07fe2a187b30d361b2c35f877114c2298c0ff8c329d73277c396872710aa20ec531887b121a3e6452d84c31f12401a524ce5706f20dec7838f4514921cb470bc9df062a150c3d9869b0d961afc5308a63035218ec7a68949059a197c1d08fac94932ba442a8f41112a292240eca65103a16f42e785cd0b921f0452c89df14b63f6c2978e571b7a28b428a872f05ee021c42d8ae9178e0b8444888c911b63c1c7a2895d1e823c6a40ec7c1103a1fc2662c30314ca3ae44e789d113a6249c465899512ba3c1c6608a5900ce0b340cc819b035240647da8a61077633142de85cf0b9a1724574872f0d96385c33986a51ebd331603383031196249c166901903522984165834b19893cbe3ea855e9d731f0440e87f1185e1fbc2de87271c2f296c5318d5f8a562bc240ec7c11cae20742de85c914b625fe295902292af4084289481d8fda1c943938a630d7e1a4c34881ed07d63d9a1d5c81d075629a24a0c30319823c1c58343ab84f2255c1d589cf11ae1f0452e89df0b86250472b8a2d05ee0b8416f8ef3010e072c53185c3139e24c435f8b8714b6132c6af8696928314ec18a87b3133625fc3658a6314b62984265863b11390eae05f8279102a29944ab84d50f820c9c52e89df0b861fc43f68e5506e21c9418a83ab1282296a4abc0bf04f2205405c8f5d14ca00644ab87271c2e40fa4abc9cd060614dc4ab869b0d7e1b2c7978a6292af29944e88995139e25b44e683031f1e3ae4376895714c630fc797ca61035218ec68a4eb98ed6129c21683bb07ae3cba4abca5d0b860c0c4e788cb09aa1f0461f8a6103520b241a587e31e2615a452d8eb912ad385e40a8e1714c93e3e53286ab14c20f5c216866b085211c424984c09ebb3e3c7ae8e569f1f1f0479287f09ebb20543e08a5d14ca170c3f68e178e4a1c9c531899b18371ea41748692903b29a470b82790f8202fc40a859b103a1fbc4e789d112da232c46b899514ca411460d89df0a7613cc27780571eba28b417b82df059a0b2c0fc834b198e1db27aec3bb0a760c543d9904720960b3c1a587e30dda1994797cf4314c1306e29b83030b3613cc02b82cd059606a41a58fc314c120762cd80bf04f220543e08725209a3cbc60d89cf1196277c516853b05ee13cc02b807b1039306e2cd87f1185e16f460d855f0ac213cc2778467076a407403d8073158e3d740074f2f864e29947978727062a3e3a826c0bf04f2205419380b914ca3cbc393903f863e3e3e4cd8a629c2f09e405f903f139e274446589951f1e29a418182f506f60dc419388150b36395c4ef8a65208a14ec27980571c2e3dc482582cf06960d3c3f18f5f8dda3d7a825c2f5035241264b28a609ee30d347b84e178e4a385a7c7c0bf04f240fc4e88995139e232c534837b102a166c72b8a651f1e277c29d831509e613bc3d98057208f0b2c166834b03521f8c3328a609f1f166c8228f07064e02e46608f2f1ebe1bb43f1834b1f1d41163558a61208714dc7ff4f2f8b361c94797503f86e21f041939043207e16f42e487eb1e531f044ef8f291b7940fe81f8a690fda1c9440a8e5514ca0c5470bc7271c2e298a821c7c1064e02e481f85bd0b9229a452d859b2083365480e8560a07f40fc2cd8a68a07f1fb43928a691caa3cbe79782bd0576003c73084490aca056480e8d950c11307660e855ea07b1c0c3354279817e09e43e28820a07720b474750398afe344281bc67112c21ba281ac9610cd93a4e2c0806919b933166628e931055331666284d7095618427efc9cf1262273426185051cd624e47a083ad1fbd406627384e30afa33122b8c57120313f7e449890907ca274c4ae89cf126200b47ef4ebb8c26184409d816909563aea817c0571ae909e613c902f14cd40ce0438b86a0630ddc59c502f93f6273c816c83f1dc109e613c8a5ea057031402c809ea0531d3c3a88038a03303a42a84ffb8aa2114c2ab4f8992723a5e1d683e484f309e453349418996250474b4f698792003a7a5c4350aad3a5e3e087f10fda1cb42658e8f122221bc7288e971ed2007c1a681a5059e01b400180ef1fe210d449789350aad25060848571069e03a457c85510dca250411988e906693a5e265837b06f2215444a8e8f0f823e24583895b12b215b449889350aa2141c0778e969c2f166c7cc8f2f057a0aec70b800e9e5f166c70dd0290abd09e605f8279104131f60e58c7c84f309e44fd4e179cc211243048c1d82b2159213cc0bf203209e2524ce731e950eae2918e1684f302fc13c83ab14923cbc60e8a5d060a1f043f8837906f63b844d589b3107e23244ae8e1b1ff615b4812c6131eea352260ec7c10fe20c141bc837b1ca23b844d589a9136620fc4648c5b12ba386c7fd8c1d10aa22540b48f9d8c2e11643094c1d945a1fb423d848b183a05a44488875200e296c2fb90249e5f0c143e087f106f232f47c389ab1366232449a895d198240647978a5d1f3a3a3c583856d0c22))) (q (q (ReplayFast.packedGroup 6 0x6a440b87c10606413c4e788cb05920b341a580671e562962827c8170fda1c9c826ccfb14c53cb640b8f2c8fcb16943f24187830e27ea825c91d095941262f685e9007141160d48f071e8a0b345838061198e3ef44b78898a07f1f041bc8fe18e5e1fba5f8c71f17e121362d284f2830f21347cc8a691e923f840c38a649fc3299c7a487c114ca1abc4d289ab135225ac4648b991e7e1fc43f687250e4e1cb45318fe114c23d1c1a5834f1e563b8c6638a589fbb16546dc4fb78b4a1f7a7cac84900253c2e2568eff80422482746c5570a9a03bc07485731605399e1a78fdc998f0f043788f4297d73a345f5495187ae1ad4785485d9e2e28b2426cf99109a207c5328f49030f061c46889b51ccd061e5328cc712a216f43e0818710ba1c943938e671352234c4ef8a6314b614fc1f886990a32072c0558eb8830f299466389510f82061c42ec7ef139e20fc73341878ba2175c2ec8a65198e25442de87c10e5e297442e81871ccf26945334187935626c44d48ba511c62104533904514b2217c7ca818692a316f472b8a6713be0c14357879f0a7e26ac4648f3f12a2351678b8a5a92a31e7c4d48c5b136226544d588c90b7a182c2e889511a8a2972663ca650606331c7338eff0f3e299a77fc3030b7a1f044d589a912d623245cc8c0d0fde1c94393872f1dfe17547db8a6115d240fc4a04fb79fc2298a77fc3031dfe297442e8a5900ce0b340d48a609dff0c0c77f859510ba3edc76f8bea9f6f3f8453a4eff9fc22a4a733c6af14cd331e18185bd0f821fac53386af0f3e26ac4d889a9174a23244ca8b3f17323cfc6608eff14b63edc52c8beb00ce0d2c166819b198e3a3c7339048998f174c60c8a5d0ed616546634fb78a4a16946bf851314c63ffc1ee894914c13bfe66085bd0bae17447338a5d1976351652c885d8a6235120c3cae91172221c79f830509863d1442e889b160e3edc1638061042203cc0c38efe92a317442eb88c9174a3d147338b2b12a141267d98cb8a08f14c47ddc5911ffd2bc62928af0909b1f0442687f1139e20fc53383051f7541163578a64909b21344e7883f14ce3a247ddc9a514c921361bc837706f61f043f6872514d2299c7448a650d5e1c9c396879f14c63a3c42f89ab13623f8442688a912d623244208a611e7e06a47a3834f1dc640fc37880130cba3eec108503f83521bc4166865d00b23ef281ac6b90f653576397829d1ab9408680b9019109e160c37a87c8a03316141aa87cca02f0d4c808c6f70f95403e49889271eb202ec66e4d0d98661bbc6868b66a01b249c498895d19ba3b5c7ac500184ae1f2a6aecd5d0fdd3fa632181cf0d0d3f8638586b5206a1b927cccf9914293f7e2b0901d09ed3f464ae86149f6b21344294fad8956117c3b54f99817e29aa7c7c51f09dd3e3631d8ab89f1309dc1094f718b3613ca05fc0bf14bd3d7e0c482349ebb0dec1bc885b123a161c2c48ee30dee0a7c256876e9eaf06a47f38fbc9e6b150c4b1460f90ae22fc1a8860e98170d443e088c711a22e644e387ed1a661f2c39685870b121bdc77142798dea1daa0ffc4f309de01cc15d8da4817f27ec0ff835104f21f0405f8c0b202e29642bf8d33137623845cc83330fe230343f781451e0326ec470833104fa0ccc4e088cb0062215457488bf11163fa42648fb301e6066c7ee4e958d9619b265acc3d1a65302e1a887c106f60de452c8e570afe34cc4e089bb138a249c4658b9912ba2fac4ef8f751d1e3f4474a85bd0b923f825f5c30319692f761d384de8cef30f4165460f96da2f7430740bf83fe0d443e282790f8202fc26a88230cee16f42e185cf0b922fac6058cc51eae40344e089bb119623841658f010665331617b8f8c98171f0418190110b86403a5f5ce5714ba296c78f89df20820c0c2b4859d1a66270446589a316da29840cc86c516bd19de1a887c10cee2fac80b87f1139e27344658be113be34cc29d8569201a13cc17a8057059e06a43d986c514c12fae72b89df0a760c5436887b28cef1f041818677202e1fc44e68be1201919de3e0830320220d441bd83790cee29742b78cc51a6519de18187c10cee2fac3f689cf1196268c8244beb8f820c0c8088beb1815306e266850497d70d4435c8edd14c6254c37d87310df23b8a33bc3510f561ea433b82cb16da268c02b819914c213cc2ce8b5e8cef1f044638beb0e4a151c72b87c1119a231c468884111c22e644e386771886306c5314f1b800200fc7b882349de708043b84e17853e1bdc3b64d518d361eca690cd331a421842662c9c11376271446588f9173225741658b6d1e0e01640cd9000984f1cbc11a8857117d2dc64c186fe9493006c089810b0c1e0b3a0ffc1ff13f50eae06f80e1025205da0ffc279017e0eac0ff8a68903b130c28245b38d7e30aa0ffc81503fe29943e08a5914ba170c262856b0b66273c4e689d3124e227449a895d105615c42a68551085e03bc0768c2714c21c2c36590350dd116ce2b585c30f821fc43f6837b06f23cd43968d5115d107fe662881d14ca273c46b8a5913be07fc2de85c914b63f6c29785151cae28b404382f705c107fe4ef89d312ba27444ca89cf12f224c446588b112da27343e08a490b660bd45b882f50a8607fc4cb87b30952298c3658a61186618ec6b681cf1272130c2638fb312120f8a5b8c9df0e4e) (ReplayFast.packedGroup 6 0x271410283790f82182c10586f50dee080410485d31d1e3b8c45c8069149203a408f42098c16081410189c1138626544dd88e11732082c37b86f511960c0c3f585bd0426175c1048e668427277c6a28e56840316f4100420b924e1fac1bc837b0f82082c60c8f5d10b6247410484c5095a115c26f420986f60de441d895506a21fac7ae8e8f124e1f042ed84c3113a08241bc837b10b6412a104c01f0edd08163f5837906a21f0410189c1138626ec465899511c22e647a28b6d05963c1c0cd80610412084c10286f51dc6174c3074213924e0de41bd87c118320ef2104c8cb1e0e3d142ba902e840716f469982018ad215d472b8e1b14b907fe53280bd04021fac1a887c103fe06a435586ef0f96372c4e089c313760a7c4b688cb132a2e6432e8f43059e082c60c84571d1e2c1c02e8fbc83ff0c0c3f585bd13be296410189bb17323ca42e88a5d0b2207fa101ca591a6615a40ffca6103fe395a100c0bd0fd60de41bb837b14ca16f41a887c10c1626e452c8201138226ec4658b9916da0b2c02b905314ba174c2e88e8f10b62154448887b1e52250403186f502d6080c43f902a840708241018dca840329641bc85bd06a21f043058d330f96405c2b486f504020424700811b022e044446388cf11c2220419a82130bae3a3c45c823502fa062444d84ff09e613bc06089df00e63694530421394b636545b0804b1d920202100c2490ba63b8a05ec53d017907ee4418936817b0d443e0860b14ca02f43f889cf139a27444658be111c6265469987cb202e0cc419986ed0dea1bbc088883910ae2c1c42781fb111622fc48f82010aea084c1d682351df600ac44e80f30006223c35284ad1ab90eb6465819b03120b3c26c889c842700b40178f1b01e50806088884f12f21f04305821304921a943938fe9040107ee4658b6d03360664088860b10ae2c1c45f891f046a00bc397829d03f61a6c103c4ad0ee107ee3368a60817b29940fd82070f8226ec5cc87ed0e5a0d444e088cb12da0de41bd8ae9017a06a435586ef1eae197205ec1fb0f8226ec5cc87ed0e4e084c05e42078f8226ec5cc87ed0e5a1c9c05e830306f20dec1a882130dde27044b686ab0352197431e87971e86232c16789bb11f22384574820710de244423e8c4908ba3d2a103c96d0d5606a432e863d1e86232c1678ae911fe3ef402e8fef003e0f0a0fdc0bd05ea0de41a887c11a661f2c80b86f50dde07ec2bd904d10ae213c39688bf0fda354410989cf139a25e44718fe9046a0cd4100c0ef0a9620a4320889c83f71f041a887cb0dde1bd480b8d33017a0de41bd82070b12413c605883910ae222c45f87c10e5a1fb44e88995139a238c4e7897905ea35441098fe9046a0cd40798061059e07ec100868b08fe1dc2103c2f50f82182c124811b0222354410987270fda273c4e688cb12f2238c1678fe9066a081c417421385ea084a103c20103f6081c17a87c10e5a1fb44e789d112f226543b8847f0d16084e68e87b2817b0de41bd83510f8202f44e089bb1196238447c8b9916da0b2c78387ed03361cb457488b9046a0cd4086803f160e3d5441685791d8e10c205ec7c106a21f2c37a8d330ad2405c1bb8379119a3b8c41c885310ae1cb443988a9117e1fb44e789cd13a222c4465893111c62db4165860f0336015c4a38575106201b42688433113a0eb4320848f03be1d9c3b48213017a142452c8d9514b523361bc837b0f82380408888cd118e21044708b99066a1fb439687630ebe20bc0cd8185041d309e0638c271e593f4e2ea85d306a21f0469990170a9215e42bd8333160e23a457489d5207d394e1a887c11fb23fd4729903e9de70d443e088e117320ccc81f8c0d028a3f8a733cee31cce081c779476f910e007422b84e500c23d5407981890669082e3b5820b0edd3e1e377876a984f3e1c53383510f820c144d289ab13522f8446488e3173234cc3e59017059240fc70086f503363f4c1988c270fdd3f4e70083510f82213c30788b70a923f4a796cf2d018d3e1e1a887c115760c147a38ee11f0e26ac5f088c91a661f2c700905b88c22dc642b8b709e5b1f047a48a651e5a299c4d289a917321fc43f6872d1e0e0d443e089a513562f8469987cb1c021bd47715057874e1912827c5890b0e3b8a826c5790af63b8a822c9bb11f21532817c5870c1d3e4e47489c69e5b0d443e088c711a223845cc89c70fe21fb469987cb202e1c9439686ed0dea3b8c0888f92989303bc074806c818f031c4fd4beb975a23ea0c3c8170b4a13e431c84110f59031e0c38f99209e29a429e80c68fcb416452d40c794ca205c2de87c1064e415c82c8c490fca231c52e8a5b1e5a29840638a59098a226c31d904c818f205c2d2884d16c22fac063863297d7205c2d2884d16c218cc025812901011f9682c881714ba174c2ea87e517d6296426287c114c206a43559045059a21dc5748e8f00ce018404e903f1d9a273c778cd7b14592fae530902f10991f9640b87e514b22e143e08a630e4e2fac7668e57145a3bc46de47e594b6205c3f28bdaa0b3174452e50578b2a18cc3ed87df025609b41b44d5d8f822ba47478d5ca0ab3efc57450538b2213ca432c8650bb5413e0c38f9914d214f440b87c1064e3cb453081a9209e3b3472a8a2d139e0bdc46582c90696414670985ab0fbd413e5328f2d14c2)) (q (ReplayFast.packedGroup 6 0x20ec48e890d08fa196c4b789c30f92116430684ac88fb12241d0845707c6172425644638e4e1a7431d87b90dde273c4e689d112da25e45f0899516ce196c6198d0d0f921f2c3b6825508ba09d408e8850878f2c1c1e344538e4e1a74377827f04ee30cc4ba876c88730d442ba843385962ea4270443182aa02ca1e3c489077b052c574432b85c209fc171432983d20c4c11642c780b20b2a109c6cf002e10a2105c3d31f1d08262e98c42808b08245338305008a0de41bd820b0aea3442105c3050f823f52104cf99041214c452c4209808a0d440ff8f991e92299c52c8f4714c21b1c1eb8fff0ad2169c69988b5138219cc465819916d901160ff8f99008a081629e82039036304a022c1ff1f320114101834b040a2b04182853114f6062429f89f0840b299c182834b1dc226ac46482cb040a019c29f89de840b0d2c1828f4714c208142d28a58840729a440c83ad0b56384a022c1ff1f320114533820314d20c141a58f4714c220641938715040a1654099836904be09a47a986e90dca12741da8ca8840b1c546644203860a08147a3820314d1081653487c10eba0ddc1bc834d04060c140d486ad0f3e26ac4d889a912d6232442082cd00c23cec7df8939114e230c31f863b058d080e53088190e2a1f720b5c4c50aa101160228a66813f012c040404583fe3e640228a590b7a0c140b58f47013e2abc101879f0d4e0f1c55b85d11afe2a2a101c3051356232416580571f6105ae1a58204808b07fc7cc804514b20c147a381ff1f3229a404fc8190b4a1f6c38a8a60808b40b4770834b008a29643e089cf0fda24f4195834d069e0c144d588c902d6027c7478ee310de3fec26984d100da406c416409f8e4a0c1439884870aa615a404f81a9040505ae0228a59139e05ac1a6837906f60d3c3e089cf069620ec4c689ab12d61fb43ae873504161a9c79883c682d71f043f6834b06ee0dec245816b086208161058a6882d70d3c18289a918b626ac46490070a0a21dc43d84cf099a21bc7e78832808b0114770409f8416084a022c7c1139e1fb449e832906560d341a7837906f61d744d589a91366232462d8881008a027c0b58e8f1dc620ec4c68ffb0f2e134c268882d0336218c78c873482d71f044e787ed0e4a24f4195834b06ee0dec24385570aa6134c268856902d6015c2798a7b10321c14625416b869e0c1430582cd033620b4104409f8f82132c28285570aa2122c2298ee2808b1f043f6834d069e0d2c1bc837b0c16081421880451d1e3b8c41d885511fe244449d893f124221ec44a858d02d60ef41a6830506ee0dec3ae860b013d0f1e54c8fbb155d027e4d588c9059a06a44d9888113620304258809f00060f1c37e843908c50116218834b008a0ef602b83bc886329ec5378a6d103217847ee42c783be0a8c10740458eba011452c4213956e2544557420b90323caa022c48709061cc44d5830506ee0dec3e0860b008a084c49c40458c16082c02242139356232416681a9033626c41a6834f0426000c434886b1206251442b8981078e0b1a109c9ab11920b340d4819b136622041a7820920ae084a022c9ab11920b340d489b3110226c41a6834f09de0eec1098045018205ac449893b127e2504163c58d058d084e4d588c9059a06a44d9888113620d341a782130b1a082449f8941058f1bf4231420990ee224c10442139286252c43a88970413027c0b580c0840b26a462d87c10fda0d341a7834b060a0de41bd875d0c160814747883b10aa00c44c68895118a05ac15182091fe20b1c1098734877b082c8298a99075b20643ef4213936221044d586a7041e19fc78c84cd127108264d988811352316c4d588c9059a03040cd8eae840b26a462d87ed0eba120c243848b0a16141404584cd040a29ec53788190b2a1c143f04205935623244d883050c16081410482cd00ae13cc105c5a50b222a62104c19b035220c4414898110a623f437e83c708c508164d588c90ad216344a188290336080e7bf82cc83ff00b44fd418980ce32f40a2c8bd0595047e3548a04818f060c0d740bd8986141c67787a0805b031c7cc8c27017a299408f853d005a0bd40ff83510f8206240d486ab0dde1f2c4e089bb12da232c4708b990cba0ccc81f8c0d028a3d5c5744189805a0bd40ff83510f82080c4e089bb124e23845cc8331066640fc3f78c0d028a1c9c7808ae90a92131444e818917ba1912101c02d05ee0bd418181ff0b7a0d443e0860b1a66405c7e985870b1220e40108b07109e222c49082030bb2175c2618ae90e5e0a7481f89cf139a274444e88e3132a0cc419983ad01e6000c44786a5040d080e4ef885d14b507fe1a887c10c16080c4e6903f0fde30340ff81a90d561bbc3e589c1137625b446588e10cba0b3c1988333031218f40a2803f15d5080e1a887c117c2238c69987cb202e3f4c19986f5022209220ffcedd0f6500b60ff83510f8200b410181ff0412231c10242099a6615d4779420583fe34cc2c487c11372161c1a887cb0dda15d45b681991ca61f040a2833311d227547b687ee805b1f04016802f0ba63f62100c1991a6d07fe1a887c10c1607fc1008203938226ec46588e117322db47838331066640fc0cd8145105d08063e08fd30b1507fe3e085d3181a319c2c5411f8a7a02f453281ff06a2080c4e088cb13762e6447089c3132a) (ReplayFast.packedGroup 6 0x722880c3bb0cb543fe0058080a1fb33f43f950fb8afe36226fcc5c9098615fc2828df91b1143e643d86fd085543de1e08d5aa1eb18ec34350f3831a0712878c6f3109d43be04889cf12623d6267ac5c9167233d47374b3d8dda2cf2876c57b0af22c1a4e5c3d1139543ae3f890e9828e141a873c4c31ab543962c487cca1c710bc37686e2a1c31acc3d750df8c9e0f1286ec72f06fa38da86dc83b12aa17727ebc48d1fad301662d8b99180943664e789cd124e2f8464184dea1af30ec79d4481890212343b550d58892157a56bc6b715ad434e40687dea1a31e745a4865e99931c1466450cf9fd220a2866c3510595432e1ac8bc2a193044c77fceff095d430e37790c30cb5431e4bc8684a18b040c2b250c392de270c3e450c185ee254a85fc93911aa2ce285ec4cb1d7e3fba85dc3dd192d42e61be872f0fe542de1dd866a99070eec64187c892430084583892115d23dfc2578616a16b01f427950b383c608aa858c42b0dfa10b2857c3fb215b0edc37143cf8e1a0f3c37184a1077142ae1588a2ca0fb1adc83e50a98da6429e18987aea14b090c37450a3856e42861e5800ea13f17243f6850509160f9284ec2771fc1426e3608ba0a1331f243e686f506aa213a84bc3190636006284ac91b13a5424e29084eea12311dc09980289e471344791508f926a1efc2a6816b0fe2121c0a1803f05062ba47de893895f71efc2e1879d135626a44d98d711ab624d45cc895d078205ac3f88f750c22050c1418afaa11b42242d58daf182a422e1b087dc9d23155c2a6814302223a42844c7df0fb60d8c60a508795f20d9c3ef5085897e14c431750838d7a42060f3869291e30d441ab838111e2213a83fcd7f170e0574059507d8d7a1c8a640c37715e60b7c3928c80916322c42b0507b895615f483150799d360b7c17081d5012227aa810c1ab2041306e1d08c1aa0ef067c58350758266049c1a4458d85ee1632481c90319b941ce3df85d10fd941c629c8080a0df3d34427506d88ce112a59ac25f166941ae0928104a0d3097c3745067907e2b3a832c25d04892d1e17d8b46877b12041de50638b92184282fc80d0fb5120e1e083bf0905094e31d905f033a41841294f198a121224283419d96ce257c0ce42539e322ba41078253160d41860e98f910d0d417e0d3819d833a2c0a82ec1a30599415e3828786a05f14f467d4c7798ee138a816c6d316e532d665a8b6c94931d44524502b90162002810c3571785406e26585bf0a0940462ea87f0a00f24c47dc4ff589963fd27fdc4a7084d3fd62e885069fdf1efc2e887f09fdb132c2df85069fc715fc67343298d820ca27eec6ad0f393f6626189389fab19047e9c64310613f3e2af8fbf89461b8a7ddc7530bf2201a7bfc13d027e1fc27b6c289055d3d76403877b10053d5e0558529182d3d5626489389e97165462a4f4981223d627a3c5750f761f3279dc4c50aea1382611c81b18453cc603088609e5b15fc6994f298a4613d278dc8a1035d3c0624486849de70904375439b852e0e6a770c09905c13b2636087b29d8f1fc460688649d5f16fc676492980ce24a465d4e678f621eb4366831e99d7131465d85d119d519160ea86449ca719dc3e54e1b83e21a62701c4870aad37761bf82e102921fc26d2c6f91e8611743e44d8186ae40426aec37f011a0b826a8c7a11a8b33bc284465791f61e6449c8bad11a226ac27182cd0cae1e8a69bc59b09ed23b61ae883911d9344631d8cf29a1b161c3e44ce585f640e266dc5cb1fd931ce04c850686b720e4476835a98c317ec2af4c598a72036a625c7bd2041312644d89a897f3075417f8bf91349309e3618c3098331f041bd8e0283130c1c0c44c13901a1ffa605c45708b2339a5eec11d023233725d4c72d0b9a1fb25b4c4a91f8d2bae1df8aea966b0cf41224b2d82c63772580c351137929be1be8e070fdd292612086e48c9f2f8432787c893ab137416649918e763f12327cba51272193c26f4659859a1964273498d8d5a06a466d879e9303057c0ac834892eb18f431f882892a308b41188287055d251e49484e683f707ec06149458c6a1e9c31849438a7a1eb24a0c691127f1a5c3a881f09277130c0338ce519d9053e07180df029e05da481cb2b0356068c46ec069119f0f041df8b02919b226c4dd48c789862cd245ec1630c2522c624d85649153055c1c948978eaa2002449c31b18c1223e28e84f291071c3c386802890ff075432082e3012e20c243dc6d1085921ae1ef83e115d521a61b283670051218e3ee87db06ca0d9c5b4485d8fba1f6c336813318e51f861b083630fc120be46e87988fc336c401484750fb51dbe2628eee8ed303f42b246fd87660fea33fc5c71cdd19164bb86868c1f2cb446a458d8d3a18ec68981d512d22dac469868705c60b7c0a383828b1705343184549837e19b20c3c5a50fb61f7c1368187005211c4258c62f0c72054c0ba4187825604bc0c3448f8c7e2272241c1a3160111f61ab86fb0f95118e31f893888a71ee4377863b0d3a1c9c23187ed08a61a1462c8d8112ee25e422e896b17c2264c5b387cb0ed6047412a80211832183449084ac88a71c9c3dc84630fde114c3f6869d0c761bbc23e8993132225b45f08b670cb61f243e5845d023a09541e3447d8f721c9c23187ed09121fbc229814b0d3a18ec377876b10b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1874277522f8bde304a916c03907e64832915c0a705e510e60338a43087229a2914c3f7001d483e058920ea44f488c00752259a2a26aa911c3f70d3140a605890289c8b35fc28f84951c8948860ae902896ab128c0af8b54a43f1d143a380388f1f1e3c3c382670559228645088529c5711248d341ed83da00e43ab8e2aa43b209c401521b845e08b413182aea4331d4c403521780520f64277521597c2377a909c6c30d29484629a85a309e5483e3ab87590071483673d851a8c5b037c06c812102ee18b43ff520b8712201a430c5e710c148263a0920785521e2a902c195032208aa901c8c71a0a24ec2bf85810afa06ac4764d45898635143ce47858f0a1df41374b0f8ac2157c07e8b0ea4030c541898018a3ff148428950d38b4a434a8fec80d1c1d47ee36b853706261eca8fcc9df23ef0c0451651f58a6e1b446c551f38fba1f6c2d68868a3e306d433751ef8fbe1f6c38d8868a1db06e4338504d8f8626ac4d48be1173240fc876904d0e5a174c3f6504d86f6405c3e1904d10b64262876c9a9173240fc4d58be1202e1f0c3f88c0d0baa216c57490ed213147b611f80388f071e0c31951eb8d6a32728f4cb1d0fc5479e3ef87db06c62fc2658c80b23ce32c41b08db0a3cf202c844508d903242328f2c80110060a448f1c4a3007147861a291a4a3bf1cfc3a08038971f151c61c8b8ea3bb01cc88a51dba3b628143538aa8a3b71a7c3568a06a3b32abc3568a0c86b709641ad51d78986475662487a0a3a7131c2648aeca3a31a7c0d58b6704b20b228e7c6bb0e8a0fbc34a51cd95323fbc56251cb8c761a7c32d4cf7862233da8e4c7050dcd471e2ce8599005147160d9800ea38704b427951c184d207228dfc5fb007146f651a81d5153d46ee2f58e0f0ffe0a5c1c9915b02a214642038636a373206c6ce436f82660dba8dbc26d04d60b6a8dac6bf084e108c2a18018a3672be437251b18a26146c29680b29b9337243b551af893a41862b38b910abe2dae093914e91d7012c059484585ee0754350863b0352197c4b4897316d6234c42288d121ea1a2416f82e320c2083c16482cd0916051c128811910b623aa8d6c53109e5168e2d185a7005146ae3f98cfd99fa43d287ec72721fa30ca8d4d1a9158a1eec54d51a98f721efc54c4c518566314452151a78dd21b8c1488244a34b0a3c1224c51a10e31448d1c59f0b4246864348e12a10f421c3ed519f8e2a21766e3885ca33b0f5c7ff866b0cde31c423b826b0051466e24c83b70895218622080290b2e03e42b0405f960e20b402f80e710c12dee3618b7aa3330afc00751978eb2201a8cac5250c652bee34f8d710ad613143938afaa29f05548a747818c661e043185193868a1ba28c8c297051e1b928c7c15f230d46362ba8d88a31708f4372518987da144a8c3c1570ac13a9e753879ca30b0e448c1c38f0071151600b8544a30317bc8bfc7490ffd418e056800e9dff15fc2e484c30f72273c4e689d3124e24c45f0895d19ce33742828d890f9a418c1e0811907c21bec77f50f9a1f2088e1118018a2fb0c7470f517b939a2bca8bcc37705cd0286050800e9a531ee4694517788a6288a8bac25b055945ce8078612a2e3078c116516f8a4e144a8b6c939139a1fd28b5cb9911f21fc43f6854d0506121c65951698b7e18428b3ca6314be29945308a5914b6459631d857f0dde458e2619161919a1f228afca51149a27e4527858d1455457652681a913f138f671e89f6a2b7056c1c951598ace157c0938104a2af008c2dd515594a21bbc52651538f7a290a8a8c0672245453e0288104a29b18ec8a64d878c76361a8a6c6850d421a745044b8b971629c42ba8a8ea29711942b3855f024e11bc2dd446589221194260514986da159c2af812708e616ea8a3c0a90a2932260bb81790252322244bc38f112d45162fe8bfa8c1f183c59c5143851208ba8a0c29500713ace05885149d332e2c3e44e8d8f863a324dbc6a1136d16d63cb8e98808b0b14022402d83ee00b221cc4c5087107fe3f381fe817f0b1405f45b18b6200942da4e9d89963a72473c7b911cd3a362628e8c91e30d64478404583ee0112016c7e700592fe63538bf883ff0b140ff443b8f7a3aca05fc7e7017d0f3e21d83ce931b0c144c6493b85f224ea740c3271d0136f63e08dbca0331ef480c4cc78d56331a80bc7bd202d33161818cc48ae31f0c2b8495f8d42257a75bc3a91d6d3b461d78ed09cc3128c730511f8f7a447a6fec6a11bf9420e3a3908284131efc1044e518f8239426dfc7c11b7d44fe3a68698a27b14744264f5f849a3d7a762c28d1d892cd60cb8b34a0cb063c832443180a210c289dc49b0dd544e621484930859327664e8038a26f282c0f48ab4a26b070c3385133862a3cd2898c37705bd44be2e1856f0c2144b65d28ce6a2570164166512980120202893c9610dc92ed62bf8bb51b1140364e0900d1389449658383bc96031ef458051238f7a0d44729511d8d9a4472890c5cd1885447e1a887caa23b14ec88dc31d0f65446635a8692935f26bc67641c5831e0712610cc210849445e7398772a22b14e4279511384861b92888c7930cb5443e0048084a21b0c5c29c807d1c3d442e46482c88b1b1bbc2c6510990b619fe1f0867e82ff18fc0bf865c992b1d0c64a51078e6638dc13f90f4a20b117c47651038322) (q (ReplayFast.packedGroup 6 0x13c0074947954629e42bf8946a6074a9c279530180ea003a97fc377145d05660ac929ea5fb0f7c28252fb94aa0ddc51f52f9882a104431752f78352289a96fc59b1949478e2c88ca4873b0e748f192dea5eb0a3c144826ea3c70ed4374919115c20d142b3815f23c54bce51b82fb143d4bc611e86e89a832ac455f8d4115894bbe3dc8a68a5bf2c641ce52c98206003a943ca8b144e28fc71089f09c4717e43a98e22a14b1cf43724f978bea144a3fcd191047a1b9437484470eb519a6852800e894b17d441a439d894a1fe48c886690d960e72334c00d25923da21cec4a50cd246441ce859125be057c4cf84a31f2e18221cec4a5082a19a43fc91910ad20dc41dd869b08021ad436786c725d64bbc1ce815b0a32491494392d92516439c95852ef8a260ac496c928b21ce4bb69588a8ca5d7156437184a30eb54b7e33487f9232212941eb856907761a6c20a84010d9e1b1c96f839d02b614649229290a5bf15a428982b1252119a63fc8669094a4bac74a92dea5d715643fe86e2a5d3294c6998a24a5bf12947b487f907ae4b7a5f2cbe50f394b9e5f98038a5bf20d43fc84a50d361ad436792450ad23e6c1b883bb14b24b4496f928914cd4b9617f89149ed3002c2248f68a5c73e6452b52e18b2e00a296fc9ab13522e944698ce71d354b7653d84c315154b665228a7d03fe285a4a3ca53144a0d4453c8a0b13de28940338303128d4b4e14b87fea5234a2c7cc9283948a49d46ad47f9894a1fe42ac928325214b363de90c2a523057c1cc815f0bf246141c947f9894a4b4c1e487f91f360e528c9d0d1155d3e4e7cc8a428ff3129496983c909da104420c8415259a1004948869b25b2464c36b86bf1f260a5c3fc839322b61ec40a880db248a0c7a7c9d1c70b3615a41b88f5b001e0adc372823314d228548af83511a661ef47c98330a327166c2c8856906e2209c3ff82970726456c0a880db248a464a92dc2b5001d464e5348a430f7a4b6c3e6919317c2496c51252db86a2285296cc391071e2c2c7118038a5af1ef496ac63b21854b4e1b68ca500163da2948c4a50822106420a92cd08e610041dd873d15c20f6c276859b238e388c7ad873d16a61aec36a83710d3646148c8839322b6054406d800f056e4b4494892cea5a33a24533529194c62984533863b0f3e434494889ab13524aac46488d31c7a2ce474d52cf947e2adc560891514194b36252883502be15642f99284a59707a434c52c78a32453c2b351938f3a26ac5f087cd14d13da67b48566a18b1e7453c8ce715113da60938157020912967b4919125961294963815f218a42827b4d193231e4b2c9639191218a12947b4528d8dde29822c6c58d157d464e965836d251a464c2b152cba322129496392c982be398401c52c7a32238b68c38e2d00714b1657b8038a587158494f92c1882a13ca95fc2cb14254af655c8abf1452051456c529d955a2b0c560929d1569431601c849b21894aee28d85130a5e10c295cd2892517294c561928b14154ace9598a54a56f293c3938a50a56b295456292b3941a00b45134e9b94623a6c4ff52b1948e07fc50c52afa4ea291c67689dca55b00dc1c952aba2ba284a1f9c51d07e54aa652082fb14510fce28a8513007202bc1f9800ea54f01dc00752a5815e003a951c9b11e11386e3608e1aa5432b2c533529f809a49f294ec45315754a6e41187b0a5330e2c1c68038a52f47e43cf44a5894a464401c815f2322461c01c52959c961f0452a52938fe21fbc936872724dd4a464eb891513b54a3e5298a4503122772946cb550dc54a2e0168a24a5133a1c3cf5287941e2b0c5148305141e2ae4561891514814a1601c9283852e1b8a940c15f02ae158a93fcf9914ae2934527845314a149f609181049f7f126c7df527b832a1a62252c447094931de63b879ca4f3037c0708129010949de53b84c3150d46f68de8a02a4cf29dc51188b313d912969338035006e12941cc5275948e130c5224835882a20d2252c5f9080210443a984a4a4bb497453947a59d121e92934cac3158a29f49348aa6a4e70ab4410878ca4e32b1454585c91549497e92f8a82a4df2a7c2e48a848b1b283c5588ab914521634520526d957e2a1c2e48aa0a4d72a345538fe314f949a62bf8d5aa4cf111c8525265951217245515263991a1fc2930c8250fb5497e2e48a9ca4bb15fc54e525b91aa26ac3ce8a3d13de388454452598afe297a92bc2b32039495622c8248a4a71bb43e4525180521104731524f956e15d45494b898d3e2e2487a524d86e60dd4574524b86ca1c743ee49af925e23544d7420d89ee015c10652498f1a1e1c142825b0d920ab28b8c1b322e1327e25f8c9ea48f14c473c5245856a490e15b800ea4831a4434c86b703e148fe056851aa47b1d3461545238a4642d291dc523245a01f427984731b6221a491cc1bb05b5438e871854ca45b01f47944eb18d6e1a4a074c0e91d61484e1f89212a44f0a4c0f8518386da109a73cc6b5233907b60f68c2d8bfa30b43fb8e79057a07bc15d9226985b07b42fe85ff0e9a0fe68c1880083db0af461681ed100e465c90782bb245248320f6c38f07221fe40f683f9001e48b41788698985b30b48c28802a46f0d4488f8f93066540ae3a5902aa313147c8c4523589ea31c4040523383ca0bca918c62124612ef63618bbca463) (ReplayFast.packedGroup 6 0x251e2c5894725724da43f1534da5421e7c4d4934d173215842de8e80a6d71f046e153698d9e0f54363886926cf29ac9b2ca4326c707fc50a53618a6a42d29afca5103fe288a9aec051001d4d6e3ce928aa6b32954525857f148949a67d29268a4cb49945614fa59f4a29f29abd30b0fd94ae62c586c70b161ad495c534b83fe2bcc508531780f613ca95fc02900f648427e7c4471f9d4ae64a3858b0d360eec1eb86cf2572299c95f88350b7a49149718f99256e4c5a95cc9470b163e6c3678a69103e1a6c97c85bd248a4ae44d48b9926954d569a08038a6a7292c2e48a46a6a30ac47c9534f8c1a1dc29a6c1251af14d2e72593499caa29aa99ec2a10ee14c5622385e30abd4afe3ce89ab174a37be52c92bf14d1251e2c589470fc60d2c3ed8af71bde17ec3fb93070dc61b94233825f10d200a4007812f0256014c98a53198662050c0795315882a10641eb93149bdf2bdc2c589470fc60d2c2b0855f024a119c8a7802910d24cc401c814d082a10641eb8def262b285406d8a5914ce06244ef530d950a33b44f54655866a1954199526781f200a2630c7bd2629251e98c85fb0ac203fc007817d01f231842c5930d02aa05349228f9b07ae119c01482470ac203941dd869b094a021420a841908221b3c06d8631267a251c9448e8713562e945f088e324ce4d1c1a88a4b148a3f8c52353479432285c7f18a1ca4cf39a43de8335066626f43e6827b046a4af423088bf116e499c42b8c4b0b1229c2986c5fb26194d1601c80fb26874cc4014533fa4b60c8298cd3190bca158420a84110c6204846bc53198b161b1c4139318a67b2b0453d8a8b144e27c4261806718ed4c6657b839d251e200295fca5f1fc6296a95eca810afe29b2947c755007139a69478a129a2f22840d6464998ee046c6ad4621807239a4007458b8c924b7c68b8621082a10443ed92bd104a179c2c58560a57b192496f8621183a0db420a8f7100ae11043f1834b083221a434d85fb0ac205340aa901d142a038417a8f8d828a299a691c09710d505160a2879e8c43192496f8d170d364c646918f8d0fc61f6c961834b0c4216f42f1905300ae05640978441005221a420c826504d2097c99e86d923661c948a0822705ea299c95e879f173626ac3e088c9257d4cf632492df1f1a4c6496187db0c42414c0ac84410bc64cfa7c6cf8d0c914abe53392af13524a5a957cb9918b64abc7408a8d14fa29047a489f2a55f4abc51553198c924b7c68b84151f1a1f8c1e98f710fb64b0c434812f104a0da43fb91ed84be46ca7c6d2df07b60db40128d790ac9192632491e31f1a179c2b084150822162a7c6cd170c92348c34d933d0b7a178c8f686d9082a10642088f8ca53b29cc98c8a7a9f1b00e48f183bb26820db401c934108824a7427993430e4a0a541458f8d0f3e0bd41139345005206c498253458252207c31c5343a682110498386e504724c429a0c6e305221ba28f6c649267a178c8f191ed082a0f4c99fc0390ea24c1c3728239262213ca99ec64923c6157c961836c9a8329345798a369a47478c2f2855f0ac21054208836d0c62053496146499a2e0eec34d86490d86348c94e879d135625ac98f8d40a6174c2c3938a3b1ca22942985ca4f1ca228e27c6c9ab135225ac5cc8d41252a1fb26a0cab11f1a35026b5d2951735348e68b839d1a4610042088e231ad617ec98591c72677156401c93398eaa39f2985cd17082a10042088e231a4617ec1ce8d6b07a613cc9858029266200e2995ca372656287a99bca3b14464cae17d82caa61701d401c875523cb4c1c0074d6b8bf60db401c87550dce209c8f24d239a2e1924361932b22920f4c200841507761a6c98585690a26491494e8d6b14aa2af45458ab7154a2b143e087270b92348a985c55f088e13cc961930b266b00cc3ad4d6b8f3a26ac4b58be11ad544463e987cd0f7a45526b5d333137e293437791111ad54cce5288d3314454cc63aa932f84721b9296bca53155a2b0455a92d715754cb6377911ea657345c1ce921c8c93345c1ce83bb0db2100499586491bb54cae34d9245265519267138cf10bf61fdc324913ea6574ad47cc928b149a27e49558a1314a245543318305169226928f6ce27194a0f6c1b680270dd230748f691a6a653196c993cae3223d4c963ac932383ce1a62990ca3708a628ea98fca63263b2984534931b88a6299298cca7708a629d268bc6d51a2e4b7c6698c550fc61dec40c931907a621a47c9531586a20cd2989c517261f012c0075307a3da1b9268bd30707761a6c68b91e30daa1aec9229314a61308ec3744d178daa345a939c0f901fe4c2268bd3070832105434d8f9b262649cc3928c1d06da13cc68b930f0b7a179c9229316a61f1584091804d229e05340709245010149ce98986bb08221054983927307a64c3c279527380660f6c1b680270abe179c9395313a3be105498c83d309e605642239312a6330db437153179f32294c52a8a571d12392c5cd530f87761a6c98585e7261e4c567cc8a53149a27e49558a4f1d121e7c5a49002a6271b948f69311047200e2988d30100514c3e03f807726134c2401441598abe05642b25307a60e10042088e230e7a32948e3930d0bf6156473e8038a61b0e747ae530b8ac22b1c02693099eb6003a983c415073a1cf44008e4d0dca0db40cb84f3260b))) (q (ReplayFast.packedGroup 6 0x234c68448e5a7724a54363869b0d9e4ad47e58d6b1f32411c81192d9256a4d7c94a935b256226ac4d488e509862f841bc837b180a405c42d904f213135ae34d92950d9e4d7c9de8a4f13f2284c39383051ad616f479b534b8a36102428a4f3793f2284c182879f13562f8479b8fcba6be3a1c94489b113522cfc5cc88d31a1207fc7e5934a9a13293c4fc8a2b0e4e2fe40ea90dd1bba1fb432082e30d16140c2448d08a4a7447c50a4b3d91922f8488f8b3d16d93cde15d82bd001e43549d6856924a523964d48b990fde3f2c79b89ab17c220fc1a8911f0dda2392811c5250bc2408a9e2c3e91f354eae03f93aaa0b703ec2b04d778236416a472c8e5139e0cc43f782331aed03160a480c4a787021c6a253c186a20cc27c4c64310fd04fe0e98f88818b04fc06253bf93f20bfc51553bd8cca0f6a9dcc2b30572090c38793b90d9e299c376869b251226a45cc93bd14d64eec2de8b0ea77b4a244d58be10ad229ac6c48a68a7774bbc6e153b98e06090a9dbd1c70ac14ed62fc917ea7670d0c22185669f7f1b243bd9126988b31140e08b2084871b1c1218fbf094a4ec62248b1884870e743638671275a0b0433493b10882111c12181b70dca2c3c014875b232241d29d8c39d001e4eb622483b90dc612842524c6998d21fba9d5d1c709ed4e8e1f483b8a72f3d5c4ef443d8ac2157c07e843d0051106e31a841b0c6543164b090c503854b862c992e08e7f111c39f86e2a5af164427752bd86ae1f32948c73310b549a642d88c10545455e0139156a18b09a41a4439d87b61afc1ce4467a51a1f221cec3db218a0e746ed8466962300e4080856688cf0f6c9cb8b110b361b0c35d859524d2119c1d985a1218a0ed42b3914f001604145e2856907761a6c9485269a72e2c442cd8b21257a4ec2588c3db218a4e5c95e93b308ce002c1da8567024e04140a686bb079210448a48415103e18da1edd0c5073a4b5c9348b1107b549a69d19397082a10042b483bb0d360f6c7cb93ac87b74e8c95e836d272e11cc1ed90c525ae159c2d0800b2756041401a84a527464af41b6939708e60f6c96b8b21160a097c93453aba7464af41b6939725ae4bc459052d7a7464af4862839d25ae4ed42c59148a5af4e8c95e939708e60f6c005841508220db420090c50ad20e741dd869b2292159c2cb93b527564ecc082814d0c6e204c9b992d6a76b4e5c23993a3257a0f6c86291490b2e0db42b3800b082a10449d98105006a053431b8e4d09494ece9cb847327464af486291490b2e00a49d8c36d25e14af69bb83cb25794ebe72b8a6aa75b4dcc53353ab9c1e18a47cb538b81fa0afc813c2c1204e159a9bbc3cb16314d564fe81d5145d431686293970ab24ddc9aa85f50be61afc2524cb594122af45558a51144627b40d4830319694d569c585fb0bf24e5c2ac9354a753471c2fd85f926754e2e9bb90c5272e4e2c30286bf25d54e9e53093a58f921bbc532538ba72e15649a0939ea6ef1b44862537585220a3434c50c5a71600349cb855908e60eec34d8ae1160a3efc9a08725273e4e8401c85fb274643148d3802304be16ec93484a50d8615a41dd9291a6ea4a42934ce4d0fb943162fd85bd0ad208f4590926926ee1ee43f689cf124e20fc8625377a6ee2b029d1c3c927154e862f985f700714e7e2f1939d8bce00e29cdca350afe28ba9ccca77150e28ec49d89eca24b427412891248f071e0c3185397a7160ed47e74b1b8fc60f3458d539581220b8a14cc1e505314e4e516939185fe27ea7e7cc1d1f9e4d529c7ca23150e29dc7088a3b118e27b29c6c80f1b414e2e58c8466a7133a245cd538386c21f8a97bc49f09461a62928d2f7141938467088a76994b292401c49478202179c2b148458e7a4942252c6e326821d6a233c3bb094a329495e89470f8a4b7c3ed881708ce1b5c35f8f9b142a3e6452689f9149e21145154467928e4af496f84a50fc621a42338ca52705251e4a384a4a70f3b143724605806e18129c2c45314994dbe9b79052a7071afc3688d2ca703273c72a49f593ea340c508537f81961ec2696d3411f9e34b2652c4a5194a251e35f8946994b12944048dbb0fb61f746528b21265309a474a52d5a2be284a4a3ca69094a251c95e86d125aa0eec5218a6314ca1a6c50a8a610c761bbc99452d594d20eec34d8a4326fe15a45318a650f7a4b54530537f882a13cc9b7c2b5254d251e95e8ca507b60db40128946a57b1b2c2525283a57a2a2a708cabd0afe2a824a3c565183a35e22c5c8111c21129634d858b128e4a0c35a86cf0d8e12949b7937f25154dbe2ca859b0ad20eec9bf92e326be4b647cc89f9149e1c9c6ad87971f364dba9bfc59526eb209443144a5928e4a0c1dd869b094a299c2cd9374a507162c35a858b0d8e299c94189470b1610542b483bb0d3610041eb86cf26e6491428985bd0bc23e6497189f9149e29445098727060a35aa9bcce4b26f54a0e4a3858b26f20f5c941537da2a64dee9a387cca67f0adc99f5347a5b6290a941c56907761a6c2529283158229e45448ce7124e270492292e8a50715a4941879d26ee26ac5d28be11a6649149a35379928e1a6c2f2883514ce16442b483bb26e54dde53d90e715154dd62b4937394b2439c52d53718f261ef44fc8a4f14a24dbe5fc8a2aa6db17842af536993522e6495ccdbd1485) (q (ReplayFast.packedGroup 6 0x1df43bf8e15238e33244908a629f8f471c9d5807f2581332629886390252414a4afca63018a257c0e7875d12431a6c4fd92ef19921e949c489ab135226cc398873312d62f845cc895d14be28545348e0b1b4a11f44904cc9a5de1e744d589a912d62f845cc8c430fe229a415993cf1bfa297c1848a4292bf0e7468541cf839e298a383c707088212f41e9859908f1073e97789fb0d361e7434d89b1167e4f2c4d5896b136625745f080c50b7a073c3ae8a6914be37f49e793d68f07158486a822109ee49cc93e41cf8a6216445dc90850f064c5486a877d0ef604840a6839d02ea4c1c27881a780e6003a062ca63018a028c0e781a714c11c067cc8a4c834f27ec6648705073a257c34d81a714b2297c3ca863b0e0a1d743ce89ab136226cc4b58ba511922cfc4ae8eab0e0215a47e386110e6211fc34247018f8a1d74121863b1d1228548e881a90e0226327e3c569164213843098611048e43220d3ca5912be1e744d48b990fda1ccc3ce89ab136625ac464895d034d257e3828441097a167c23c41a7988618ec382875d14be12bc2b4857d0b02090c490895f034e096480184dd1d120b4450a44af8c2618447bf885b123a12bc1e0845b0cb53e462208f85897a11e2121c8690fc5073e0518a6113f6090c062875d0d36073c53d8a710f721e744d589b1135226cc41f896b279e2cfc5cc895d1afa37f49e58c4312410c2680c8ee2839f4bbc34d879d018a073c182824314d226a45cc89ab136625745f0883f279e4ee452f41cf8486031434d863b0f3e26a44d58b9b0e622e648eb89b312ba2f8441f8a6914be4f3c0e793b88487090c17f83090c7634c44d58a690f7229647ab8fd914b5090e12185e125de3a1652c863b13c1090e0628a5925de1a6c3cf863b14d2090c4f0d1d714b5090e4d48b9918861a6c27d8243039e39543f4c2b3142903169e480c514c627ec664869b13c21fa43cf49e185fe0c249ec47e994b21a6c4d88b3f279618ec4d5896b108233244f0801b003e069c80183bf14be17242e685cf04a6217c264890b07c61a143f4893893c31a6c6648fc6818b031453148e79f2238dc13b827f041d031606289fa848712fc2928c170162477c96b87090efa090a062c69b0f3a03149e485bd0eba1a6c9ea82ff061227844739271147e3e144f848e793622cfc9e589ab12d637f447349e18b7a29c451789e10b923a12473c9ab279e1ee44d9895d13522e645f08ba50b7a151c47393cd27b630349ad8a8091cf1ee42e685cf0afe216c47387cd123a04542578618a7b728d47c289e6a7b316f452f8a2d13be17247c28a5aa7ab1d7453489ab12d637f49e787b90d3626c459f93cb136625745f093d514e24f5e2e685cf15d2216c583891d0b0a12bc3e681150c314f564d5896b1bfa1a6c7e3cfc714bd4b5e2898515015f0fb41f480af23c93f1e4d88b3f279618ec4d58ba50b9217342e78fc725ae217a062c69b0f3a4f240628a68a797074c39990f4a72f118432d40c594b226ac9e789a917321a6c4d88b3f220e25ac6fe87b917c22e943058547279a1fbc606872526b64f2c06282ff0612296c7abd3971459031634d891514b604dc4d9888113622cfc4d5896b0c7616f42928a2d1eae144c60b89df07ba0fb41f480af0d12003c062930703fa1bb432e53d3847a3d6c9e8cb05001d4f3e5f0896b0df2472c22e8d88839f18ec4d5896b130637f44d88b3f17c24394583884f1212073c77d8938a79b18ec4d5896b130626a45cc89b1167e441c5f08ba50fd6052c342848927971ee49ad8864a793028c53053c796422c3a664c59519914efe2208478a1cb0d6487252d79216073a685c53125ad0f6e34d83bb1a160f6a9dcd0fb0afe35f44d6835b0f994d6e2ec8ae9160e4d362c4934c9f8f173c7e3534d97ba1f320e7c005039e0f8c344498387821be432d4701860a1c044c1885700d20b32958c14d024205d27dfc4bf0a4a18ba646c4f70a724072472c5912109090e970862e8147028c535422180ee13da10fd35b2771028e53393bd11ca1c2c3388fbf275a090c34d92b1037e06d40de8221043e469c59084411f861f6c014834b104a04bc0958125269a13dc6468ee7277e1f040078e69014603629dfc7ed0b7a15829a6cb2110c24d3452152b1a77a239438586711f7e090c95853b983822c847e152b18e164ac49b2935b84d21c2c0dc88690882469a958c7e31f9216544124fcb85ea3f2c736424391ca1c2c1214fbf91ca4ef438a82431f7e19c40e081b91642469c7e1844110d13efe47293bd0e2a19c47df87db1f9209a459048e591ca29aa827c5890b0e213a811c567024e220a472c8e514cd342629c8ad291cb23941588d089c2f028c0074d0991ca4ee494a86c7277a1a6c3678d091c2e1e727e5c07905b5385e94a89a91732385c55b8abd1e7228fa70bc9a91732385c985848d0fd63f2c51d872714713f2e4d488d3173226ac4718be108763cdc37688830e1e362408493ab1f961c9c3978a0714ea0bfc2c38ddd16113f2e50492e515653cde9d686710372490a70bc9a9173226c459f899513562f8457987ef0fda27dc51d8a3906f2385c7f48f371bea36243b5848106aa11647714f37947228ec37686f5275a19c40e081b9234e003c220803b0052042442983c7106235ae32086849a13295452893bf0f3e26c44d48b3f1732) (ReplayFast.packedGroup 6 0x1e0e09887070f063f1c0144783809204c41ce873d267e1e0c3fd87ff276a4cea3c1c7070e7a13dc57b82210f0605642fd844924f91fee024873d1eb61fec7dd8f5d267717ec99d47fb80921fec7b49242a67f0b049e9413180921cf4098877d0e120acc15a933ea7931f4c3e587bd26b14cfe92184490dd6469440041318262008c1598e2b248904c6024873d073a04c47c880291eb61b8c98ec449248549869638a62864b1cf4014830d88821b8a098c0490262202c8d141c5814a003a098d26122ae012439e86d5061a4c7409881330e7e1b9437181c50ab20b6c19291851eb94c768ab884500910c3636a926100920acc18652c7945a24544fd430da2ae38ac963813102663904186933ea58f455c422407180e2003a8f0c7fb23c2159a957c5f5001e02949a55261809240ee39e85e510261ffa7b2c4c314b53ba603d91149ba72cfc4ca872b21ea09d43b64c6d9982213a610cebb1eb1195e030848280930124535458f82b213da024c0492791031631d80c488432be42d082c7963e1f7a062cb670906196a051c4c31dd101265338a630d36028c06286d9263a4abc21086ed03ee151c57c8109142a0b1c6678727135626c4610896b132a2cfc5b391cb0eda1dac7d689491866068c0d582750952008442b8853074239cc482890d115620c42e783c307c607740308048858f163c062931d255e374c21086ed15f2285431d869b18da27b465e89ab136226a4649896b167e2e6462d81a307b6472c16384f71f1e4074097926d150e1584458856518362b8c30486df130229443e093f12526133c81d42c78dda27b464981ab197a26ac464830715f204243e28a770cae0f04241832710ae0b1c477835c8b1f031498e92af1ba610843768af90212285434d860b0b1e333c610c727135626c44b58995167e2d9c8e5876b129206ac22b8c208b1f182c31d87c50d36151c4f683070f3e26ac4b58ba507b62d9c8e58d0b035629dc1e084830042163c5954c2188fe3c2a210ca63018a4c749578dd3073a10849308d0b0fc60d2c4ef8f651429195e51189ed154229dc5288cbd060e019c3e089ab0cae3cf40a28ba5098e13240d181ab069e20c424188530afa139a210cdd3255e4c7434d84210f3a26ac2cd856913be308450a4f6583122962610ca59174a32ec52d4421a63a16546e992af018a1a6c41280f514ca3084210879d136226a459f8b991866072c7b285bd26d6290a7b2d31d0b2a031441280a316421b643ee93f306460bac9a54c21818a30842f9855909493086610840d0a25308605180c50db2374c1ce81cf0d364abc98e8595104a299439392c727de1684590859f1eca099411382f506461e7c15d8c20a58f072c5c491f903c24a949a540f58b3e2c743ee4049878218ec2618ee912d62d9c0d584831072025c024888b1f7203d44988143139e1fca774c7c127e23ba2610c9ab136225ac59f894918420f7423284c1092a159c96492c6a7e31f0449c53bf8a7213ba6e9cdd314cd4da62cf87da9ba74c749fc93fd277e1bb458f8a630146031436c869b27f6333c39380170d3626c44ca8b3f0eda30cc9b48dd2a77f03149df882527e21f6c98e53f384d2099411353698e4e1a6c9b453bfa7fa4fcc05180c50a7e4ff49fc93f10db2005c957931d0d360e749df8b1d14c61c9c9ff836902e604bc071936985ea0c449b4879ea7ff1e74393826504d226c44d48b3f173230cc0e5822706224ae29fec0c514c94fe69f8931d018a4fe441287dea7f70664531863b19254fe69f8931d018a29943f193f38dda298c05180c50a7e1b6400b869b27e61e729fac07b20a54fce393869b135626c44b58995167e1dac2538c218d3618ec39383db18414fc698e80a3018a1b6434d8b2127de4fc41b0826527e60bd4188879f13522e6477392b8a7e7005c1138a6514c6072c5ca8c32a7e3031498e8595104a3d929f7c0c5263a16544128b210b4209a470952afa63a03149f8931d255e14c4829807f27e54abe05193ef018a1b6498e93f50b2a0acc34d82b1255e16f49fbd0d524894fd670f93f38b2a2be41ce93f30fc5387e29f831700f205cc70f53f38b2a421c43487d7277f12ec9df53efa63a03149f793f1904a468e8d19086a7df14942f08dd68eff09843bf51b7a36e471a9f6cced14814f6e5f093db0f914c7698e8a6aa67b00c473988c526794fae2298aa0a7d318c42088d0a929700842c7c94b0b1d4f9e17d82e0a7cb1bd42c18d88a7c72e649dd531d94c60314051931c9baf375c92253e194ee114c53d53df950e114c54553dd8a7242d29edc4d7127103160628a6aa7b3385486453d78b3631529eac4c3145d39f670a87411cf93cf64b588c91e7a24e29e6cb210ab24bc29dcc7c11485322e34d8c8aa747079401c538986e21bb491b52918b061be46c443098f7217342e790190612213c94887eea6b71bec1a98df4818b1b5406252d78f92447c9ac52c188fa213a864c73f219138ae0068e2aa4fb003c864c0390e824c1a842ca4b1a662872801c2fb143908ee0d8823b04dd37f622482609993090401c46159efe1852571c73107c21a12062c0c514cd24866fe86fb1241257e37c898312432b8c87d477fa38e2c3a0e7c449274503160518a61018a1c1c0e7859b0e0a31541ce87e3048613dc40c812f00520d847c941cf818a1d740e7895f0e12)))) (q (q (ReplayFast.packedGroup 6 0x704582800f1f3603fc9448e870ac226ac2b48b3d251226ac5f0933326e21f2437a87cd1d0e298c96d84f0836729a4024840700ba49dc9de869b100e431c0d986ed0b2e4fdc3c287a4a68b1d4c223933d86ea4b842af46298c52305a714c7531c51487697088610abd46be07c8562922b05cc318487f894246ba278c79d1352234c4d88b3f13562e944fc8a4514563fa48eb8bdd10fd101e2788725080e2adc02e86cf141a1a6c3ce89b1167e3fa44d488d300921d4c3aa8039026e29549de8131259e2a2c90e8a3f05fe075448a82e30d160dcc691533ba48a064400781c301fe455c2b0521d8722487297cd0d522ae408a43fc87f10a54b3e0e7934b00720554056800f0ace064436d867097f304dc5068a55156e49147cd8e87251228fc96789b1135207545fc8373167e234c34582e30c86348a203c04900ba4ef427886cf02621a6c3a9875500724be439292451f361e749b889ab17c2101a59eca47167a286297cd0230e1e3d4c12e8b04813f073c28f934b09ea31c492280390152027a203c82726f6101c4015023889243548118e2aa0271904321882d10d6404c28252778d9e0172278c13109e1436e9839345001d13c66c7804886eb111c13041b39106431a073c1bd1ea5017602487e70d36151c073805d0c160dd40d98ab7155e29ec31d87ff0e4a06b43ce8a8b136226a42618b3f18b62dfc87a86850ea60f7c9d58a3f03b62d147ac8755007204dc86d43758b222ee497c841b029a13c202ec0e70262012434d81b3157a2adc5578a55154a18ec02e8a7b0f3a26c44d489b5132a2cfc62d87ff0e4a3d3487a86850ea64eac51f88f503b606b454584c307c20f7c5a28f590b9649dc57441ad835a200a02ec1b314aa04c455e80e70db207dc024869b26761c943a993ab147e1e7426a8ab7155e18ec552869b135626c44d4896b132a2cfc46983db1e9a43d434283dd267a2a2c1f083df168a076c02e83751aa64f9c1808a271a1227c202ecaaf00ba216c37988fd0786472a9d5c803052e3a0a99ec51f1f2d4cee07387ff0091461e22389a6838f15fc52c41b3809204c407388030ffe0a5c34d87530072055c2b0856926761e720d6c297038e2d748d7803881cf29a4531804901ce06b4098869b03661e74392933d230d4ea678c85dca67f1a141ee89671f354cf64d88b3f0d3614947cb927d87ba30dc53041b38092039c0d6927d02621a6c40381b3230e1e72957c15102b603828c3c9ab22a629844b5863b113e1bbc8e593db14b1101e2b49186836704c436c80490d3620d429281cf038e4d2c7cb8c25007210342038289071e453c2b4933b0f3e4a5c17a92a1255e06cc113533b93562f848a993a6a29f1584318914f02e610c293bc05f23271bcc649824f0ed919660338658920715840aa934a865b0efc48182fb17860cb46a94b338f7a1f2244fd277127121662208b32835b039c2c88bb90a6206b40a693e8835b164419240e78262209a02eca8b154a1e744d88b3f155e18ec34283df07c226547a690f5135223d40ed8b4515da4cf442d84cf01ce227c47e8859078601740d69192a587330473944f18b222ee4298929f09e149f602484470ea604c493e9285134d48de3de9236a50b11dc2af527d888e01243a986e2a4c329ec5458cbb144d04c63638130a4bb053401c4e9b9d3627fc17f8a30a3931cf438190c6a34b1ef49e0518b8ac213dc0ab929ea18f4644860c6e520ca19c238ecb210e3a422a81dd0c713811dfe223877e9f9f1ff47e3c28f2392156462a4f918e9620027aec351218104c60988a669c5b0dc44024cc9860a268a4fecb7f01322c22422c4cf1059071e2fa815b269504c602481c70efa04c46d0873d16621ffa098c1c70e0a1bb4098869b0f3a29a43c2c9ab17c21e0e9298a42864b4b0c11cccc90ac1071e192823927ae1e0c0248131064a08e44fe93a90bf617942fc839d0daa00e486481c706d62fcc0078e2d0f0a2112716c36b0e7a4bd440049fd80922f0411cc049101604c43c1836b10260c941ce86d513fa17e42fd90c9038e4ea45f980390e0e003c11c80290f0b03ec03a84f1026a14e40bc423984721e124fec3250e0e1e0c1ce80490e7a27f486a856124e6332694f84f693fb012440581310f061b542b4869b13f91e0e19280490f06471c58782c117e62bdc2fd927c864b1b541924bf388923f3a4dbcb6d14290c9609880491c5a0c945908cd2864b04c474480490e7a0c949da87ff100217ec1b88039071e4982192c69b009204c41928bf30f4a26ac5f08e2d073a3e440148e2b11c61cf440989b7001e43242fd86e51eba08cc1b88a6926fa4d6496d87bd066126de3d289a911a626c459f89ab17c23a2407d85610bea296c15e8a69136e4df24fec7a513562f849be8a68936f4d6492e939b14c61ef431d91d7136e27f25f9c131064a38b4024873d1c9a33245f988009c9b065c3724cc9809204c41928e2d17e639347ae4bf38e7a46943724325826238b4024832501fa01245f985fb0bf21cf466486e49c9b15647264bf380923d745f992989c5b012439e8e2d10164ed43ff88010bf64a142ac8cd29c5b01243c1873d1eb6071c1b58e2d276a1ffc40085fb25ea00e2716c0492076455c3c1836b0e7a3d6c0e3878504722cc47168f5c8f07012439e918a826304c43c18e150e123f1a3fdc0232755) (q (ReplayFast.packedGroup 6 0x7548d544fd902a492c59091ee80ef01dc531432585ee0c0c4ed409f90061ffc44b8391161501de02886cb00ee2dbc0289163064a13ec2908bf912ae1b5c41a918909de13d450a91c700ae29a404f92d526621bb48918cc513f50c965348a6116de01dc02886d714ca1bbc19292d5235e2852192c05116de01dc8b1832514ca290c02882dd0dde18ec36b853709aa1a6c3de925314b627044e1896d12f2374c60483db0cb613bc2b48a151a26068c44e8a03099a133c41b8007115624140ee83c30d12115c27e8d20864b16446858411128a2ee40a68324a2c701dc5b7805122c61b5c534925d94c2285496a8a650dde46be92989c112da462e68989faa2c701dc5b7916312af01449a5852b12ad458e5348a6114b2299452186ef24a61ef44e08a5b0c76130c44e4bf980a21b5c03b8b6f17f142be17b89b897f3431c95a8bf9215e29aa863d35f157d42be22981ff143d41ae01a93349ebb2994646cc8d14c138a693089f08c8b11dc39142d58dde3d7203bc0510c8a01dc9de82d51c5201dc9de8645238e404e0e08f529c5313bc8c587a7100501de714864500a22dbc16a82b500ee34be1e4924280ef0ad429b84ef09ea15a403b800f1ed2259c40383dd0e4a29a45309153229a34bc9d242d585aa19126a0cd4115610b5616a8fd98792491216acb6f00a214dc27a8e8505aa4a6a742c5910a6613ba726cc6721f5191602886cb1b721912714c6d700a136e60288c758a56375a322ca6914c2014436b8c7516de014434d853d1b72162c4088c1f0ffe1c943aa839302a2106c31b8569094e290c31d87bd0c8a1bbc6e4cdc90f9136e65b78d3097f32fe452b4d3194ca32362298a6a98eb31d45344645941228ec44f864498eb290c5b78c6b8f7a459a5fcd38514a126b61588a610fce4f7c9f08453154249b44d68a3a96df1b4402848fb923223ea5b5c54118d52da60c6800e935b3bfc7284309861226b2591c00b016527f697f8a44920731d466e48f78b3636e23d2c71f26d118a69b686290caf157c5b585668c5b01a432b405180a2299a1b9c57f22c50cb652c8a151a0a277a073cbf10fc619c4134836880bb00d4956405180ba04c402480510db21c2c073859520bd089e1648a1481cf017409880510db21c2c9de8671043e2584374844101ce06de7e1856104d2049401440e780ba04c402886d900921c2c71493bd0ce2087c4b086e50eaa1a6c3d28039026e26a462d89b1167e1c945828e890b362c840db89fd001e3e6c01d8a5b1486298c4fd8a2d14b2297c9638d0306e6130c809405180ba01449de870b01ce19c459081bf1f860da4092856080a301740248051101a165420d8c130ea61d5492e856302fb1b6c82f405180a21c9402e869b02fa158486a855f08821b6c1ce87e3048601548358125026e240c7cd80292542089c521862d25421e7c4d48c5b13622cfc12387930f2a0cb45308a63145a296452f8a5b21ea3d045bf8b22844f3234277417d809201443aa8753026201742cd8b210e260e740be82b103760ad40fa89fd16d218b417a91f9002e0adc11388f727a12da634d879d13622cfc3c9839d0e4a1a6c922896707ba1a1453149fda69627f432cc0ad007105f602e859b0ad2012402887550ea61a6c0be81ad0cb24a84521832d0c591e165b780f28cb33a0c401417d80ba2c84389859b0ad2012402887550ea61c9409887d902fa1e14950862d0d361e7c4d88995135623245d2839d269600e405480ad13fa08ec14d8a6514c2296450a89df0cb21db23c2c785167b2984517c63b14c527f60e7800e82fb01742cd856900a21a6c3c9817d14861e14196c79d1352316c46989b1167e26ac5d2832d14291e1602e869b0f3a26c459f8b210e260e74392933f14c505f63ca805d0fb201440248b210e260e74123859b0ad21d543a9872502621a6c0e7934b010e00e409b80ad016202a400792a1252e05f411d89ab136226a414d8ba514862654469840705c20dcc52c8a6514c21dc45b48a5e880f28bc508882b13b50c36186824284bb11749cb41b3943e18ec510405180ba0144158878480a3012402e8d311352234c02881b304ba4a84203862c84bb012402e8d31135601440d9880704ba29845318a5914b618ec7ec462d94c23a14531405180ba014431687858f0a27f42b090d50abe11041218af901f6496a4fed1a300922c843ea87d9073a3d6c4fe8035215e259c92149fd8376201c97a83928f0b20d40e792448c5b26a4469804900ba06cc34d92a1080e18b2196c7950f2629845318a2d065a2962316c9ab11924a8452189a918b6234c4d88b3f174a25ac3ca8793100e1e141c9862d231d1e161b887950f2609c45308a63145a296452f8a1514b647441708f451d5627f2316c56914c2298c5168a59142a0cb652d937316fe0cb2203d34b1baa021c1b882ed85c228b2028c04900ba06cc34d82b1100e0e441c792c5100e0e441c787ff0ad21f547268f6900721e54223800f0ace01440268a59142a32e44ef8017062218b212ec2ed269506ce2cd8561064a43542af80f908822be4939405d80ba101c0d98049026249dc9a2875504ba00e427893bd0ce241945828abd0e4a1a6c9678bf91515097602481b30eaa1c94203805d026249dc9a29047277a1a6c967825d007113c644186db0b2e46ba12ed21d048e1c3c7a9825d0322) (ReplayFast.packedGroup 6 0x453a5a0cb410d151eae65680d719962f5c3d58dd697af035c0288bd6999732b417a80d700ee014429587ad0a2a144c04383e91996208c32b82eb00a6003c0c8866d0dda1b6c403837114d234c652192531de22702665c0d70a56144c1f4807700a21454381866d00a606440074cad81ae38d403b4c9f899e332a4e8c57f174a2f8449c8cdd18961904321805b1051210e4218d328c1f019c17c860e9243130c2bf85c921b24c2c668440f8a8645f214ec40f0f21035e06b8a68840f150465640d792420ac4521805100ee035c4908d85193e392c3058a6314ca296452d8a2d14d63b9c2618af3139e274446b8979113a265432086431a6227ec35281d522f21a2c04c809707c221ac41690d9053a247c2c382069a6314f45e749219242290a168c067124e232c4598d7905a124867a9805101ae24846988a1514d607fc189853d0f6524866988f531486392c2a392db14c6299452c8a5b145a28545358ee70986395c6de89c9139e27342c4858717c2238c6c0911f109e221445b89209ea7035c6c2c0511022250a698c0d7193f014464f4cad863a1eda64fc81b1285035e06b8a68936f4d044db49298a860c6c3d947858afe296c5168a6b0986436463c40d780ee24a406b8a431f32327c4118df114b2277c52f857f26f21e144e08797124e20ac50a4c9f81ae01dc02888e994b2297c725857f0f0a1c0c3cb866b077634c22ddc31b1e69035e521807701ae4be47cd40d798be01dc0288a5911d2258c64f8cc5212e16ec18e80d501ae32b26bcc1991f5d34c66c2937a995b28540288c9f25f24b6c1b587bd00a234c465680e51af203ec09382c315ee00e40c887550cda4e244034cad80a215842b38569088e4dec1fd89c10846249c1dd8cac9a634be4028933b0cda19bc376888307764f2407c8135138215a44938cad99ce296a64fccad0982125c64f4cc5885610b437e84a1193f017440348e980ee29642a189290b750c9619289fa8b7723a41b888070b76327c7dd928e993f014407c80ff25f2220c0078b6f832219b22ddc371100e15842b384690b76127409687550072271e0b080b580a602d2474c8e925b61ef419980e516dd23a63de88e9138e2e8e92c937a96df1ef42b0856926f627044938a1514b632ec4ef495f863a3cd2494d2f9248901de534807714c1248646b8dbf113a0cc480a8f5f03b645e243dc30f0f5d01de03b8a6286e720443d6407780ee14f41b9887b102234c243dc0510f59136e1ee84a708450dce03b881b00a20dcc29387ac86e701dc1b984db00a2248440d84bf193e18bc06b887b08560ecc8f1492180a2206c25f86370c5e04b49708175006a43e4384879089b714f403b437380ee014440d87ae835b0be44ef407794d201dc0d68921212e01441b9914922963d821b9cc6b148506b603b892114c601441b991492296136c5308a6306e6296417a81ad14962a8450e89e70dde454226dc0771242298c7ed831d24b906b617a852b085a480450a857f148618ec96d87bd1a6606b44e086ef0d3a227472984db21850dce52f8a6114b218ec494831d062a299496a86ef0f7a0dcc52d49298afe0bd45218a1514b6277c96d892892432dbc8a9916700ef317c03b841b94c63d745344211954a2a7454f93eb154d06b65118a3b13da4ccc1a882f900ce19da03bca6314be29a40d680770422248452c857f08352486187831b0ac214ac21885148613395c2bf8a61145a27ec31d89210d4207544af82df11aa236c46b8be112ba273c80c8308835b01dc3ae81ac80ef297c5b78a6300ee29a2470d3f1139901de03b8a590afe238203bca6300ee2dbe0288ba280ef1d7415880768423298c52f805116de1ecc2b4841b0422375c5b7c52b04231d7410849b7a0ca1ba2108ca430ad2296410882b111c3298431d878594d64a543c28a688837151c5218a5905ea3e641898a610c76106a3c2d37b13823d9444e441b94d64a545348e5726f24b6c4e089bb119622745cc88e1099230643f78331066628544db873320163d143c241ad835a0c3c1898f928423298c5358a5914d229845168a5b1dfe31e20d6ca6314be01de5218a5914d229ac7258e5714b630bc77f8a6080a3014403b81ad1b76166c3d384f30ac213bc0918af9073906b603b8051083606b410888091ed5084602881ad083601dc4048fc9277a33120d6c05100ee106c4048f53035a165466b905f04da0da409288ac835b014436b8f5300ee014420d8d8d1012200c14b81ad22c60e4c0ab88ad0ad2084450a854314c2296c5168a5913f6277c0d484c305ee2eaa108c07700a2106c40491631006363414b839302ae0844456c8091b1a1f6c36d85628423014403b841b10121ec417a8f5316de458c6c681ad10060174392869b0b3e3da426083fb25be10940088a1514c6298451689fb0c7607540d48211115a340a8b1c41b00ee01446c6880910060e4414b8b0a9ea7106c03b80511b7320248d1441b80a201dc20d8db91e6f205c2ca8f6a9b7301dc0288c010835331659082691ea530063668f930d8a4ef43858f36928b3f243d288688837014403b89451802205c2ca8cd70fb609b41b4812b0835300602886d7128a3e4a5fccbeb09bd251602886d7128a298a4abc81718012516028807709fa36e48d188170562290c52f869b106b29ac5308a5b145a27ec7738e570b92))) (q (q (ReplayFast.packedGroup 6 0x16f44118a1511f60c6c2a18a6b0f6e1b2c4d68a6893c327844048c9097770c645dd4c91a34628524f0c0770b7a1d8c4f08c6b856228524f0ca69142a296c4f0831b1e6a31aa4f0ca2d09861ef446c89de8ec701dc3b189e109fa28524f0ca15056216f45348a5b09861ef45358ebf1d0123ee53487bd13be296c2618a2d11b323ec676476380ee17e42fd880f11b200e47e7876291b301dc3688a690bf217ec4f0880f11b21d8c01c48d996aa0e4c14488d90dda1e224f0c039071e1d8a46cc8e91eca2362474c7bd24b21f2246cc7bd1199103e0518a6685a30c44919429d8e96202c7e340a393c2028c2078a43053a165440b87db14c618ec7be429d94c618ec2de85e514b20b141b585e30bce0a74535936b03fe273c4e686d711962f8416886250c3a4a4c53482c506a2494c376866b0cda0f541e58199037a06d41678029001e015c07d813485a31b5c29e87b71be20bd45308a5b14d20d4416889de853b4a4c381829d0071103e5318a4313c2028c2f285bd11b2205c2ca87db0fbe09b41a582c506d204ac09788e9102e29643768ee51eca14f444d893912d2273420787ad0d96462c530440f881e429c53593af27321c9c3fa48e9902e3d2a46cc9e1014617942f185e70b7a296452d84c3058a29a43de889b1376494c01c86ed053a2364535429d90361b4425f8c90814727840518a6314860a7452d47ab8e163ea4380d0650dc90a7695682c5053a3e6431d870111c20b147cc8a6b14c21b343d5470194b218ec2de929b14d10a76956863b058a23a406b8815053a1c02474c2c51f321b4c1628a6111d229a2956c5fb0bf24ab4404863b00722984385875523222002956ca590b7a290c52d8a690c764a6e52f8d218f2e1e4c162857f26f634844e08927126216d428252959086277a91dc5fb0bf218ec91d52938c76298291dc03914c249dc3b140a38146298a815ccbb13e53e469f689f28ec7203c7c840a3948640ac52c8763014523862a180170dae39dc304815d02a6378246cc8e126d5028e5358a650e4e028a3b1c9e1205648ec2fc85fb252629a4532803910123e9c530869d0a86244c6f887b1145a27ec17a81a903aa1d54400837105be235446c896b10822cfc689820f0ec643d2949c9e1247617ec2fc8a590b7a29a452d880913be00e47c0889714593e0649d8f81118d429e36b90a6a05740ac52152778e064642815d23b20560b145348f99102a0a72815c9e12476203c2fd85f914d200e43a58fc79f8e40aa06bc8150d8a035c3d6429d8da642a414e526f8da2150c6c552619656031292ec00b001a0b0a925c471098148ee5218a591eca366c52f5203899a0f7c67946338a7e05c431951ef8b2e220a712c53f097e38928f1c0690b0213828ddceab23562c1c7a091af80d213828d5c6f303562d9a847c4c5211d0676350819ca133405c84c519f8fce4a4a85ec7bf2179061e40b8186a2fb182c05f516b8d8e467a8b4c71325e1459e18b923aa2c720649258daf23dd454e3a688110ffe17942f7880102be309434c8039051e1bac8c8846b2335094e3508252a29f0be4901514b8f7e45aa02fcfb300bd441e29291baa1331ef484c4da78a86369a87cd3dd142901163f38044830f14cc0c34ed587c23b526e9c69d1ba5424634f9106805b0b1401641d78c86075a278c5e709e141b635093ca9f973f2c7434e4587da39125e4c7bf1791418600689409ff715ac8b44f318bea418277cc4c91e6137966f28ef89fb714d49fa4faf8b3a3ba273ec0231cf93da67b490d4989f1ef46274fa38d3e1e8a609c5e518253dae2cd84ee9ebb0b149504f538fce4a52778c3b520d93a5613690909c272c1c4278ae903ae20a26cdc57f0f7a23346994619898620ac30886190b9605a2665c84f1ede20a42e592fc98933eb41e249e180ee299a39fc0690b023e8a0ebc72b03ae1a1a21bc72915d10ec648c83b10a0a171c21b441d8c760bae6248cce84471c0c39f40cf807e195204fc9e114cd01de03b8051083a24a40678d85013e14ac28a87b30cae425c232836d0859033e20e807700a224a404f89290a56145428987b30f5a195c1f4846505d60db47b09201019e0c7c21882230ac22c843ec87d5047632b6029800e85d71c2c74a805305d606441614929902e250a04fc051195a24a46568ccb013e107453282b114861f049d788ad252629d4542926f1472273c2618931261922b652c8a5b0e4e36f44e7893113be22b45164cad9996027c03b841d00a2366c65687ab94863b9c385866b07960eec7cd8a591b7a273c52d892712621eac45989de995b32b47c94d9b999610745318a6514c2290c393863b14b2028e52f8a5b0b92028a6c2c70b043e19b2665c09f14d532b618e8c6297af0f747fd48ad81223ee452f47ab943a276450880911f71183e9868a38883b027c03b8051102a13f462a8595053a42a47c9429d902a0a742a187ac853b205462a87050fba2c8427e82650f121d043c882690f5e1eb418f841d045606540fa40d7902a3f2438a87db164209a4132829d1b35027e03b8809234601dc404809f00ee014440487ad0a563634401829706e20e4c0ab88ad0b42384c1a5854314b629645168a150c1e277a03bc0d70f56149c6eb80d700a21eac29387b30a2a0bac06b87ab0a4e145403b805122de014c16181910cde19b41fe870f25c2) (ReplayFast.packedGroup 6 0x14ac5e7899914d61b5c03b85bd1c6a399c17a89f710452fae531894907ba145c0438bad945a2d467758a4293ef25f47d48199139e232c19649998dae263e18e8c6492fb3a0452143db87ba145c052800f07b6259a4b9c08b0a5625c4108935092e30c4c6e8450f8a1e4e8c17982bb057a0e6414782971e96003a49bc2691f8524ce189898e8ce706f433943758a2614541db84310acd08461598a5912660dd41088b188e2f0a2c11742118f8a084438b86ed1b7243542de8a6b0f8a43ec9f189ba926729a43b4c7690841219e2958bca8ed30afc160800f0892219c57c87d50ed1219e5f993cd1a850dd61ba882301160ae47d3852b1ccd0f3e69688670ac90dd61e7870b163a0dd43f140d781ae4bc233bc6770f9924ae5f5882a91fb130c676892f1192453a433c0fd11051fe64078cde8f4b4bbc3f646458e4619145a84717889234b49d6934125d6452233ec7171b8d19a601181c116bd022e3cd840f0566022a1e7c70d08824d042528d2d25d60f3c2b381030cd118663858c450ab719c41ce866c8117022c52d4375964208f497887f901af156c1a4408b8116298a04acc1b07c9022e52f879b081e025404580d714b229a41ba84c30c8e29ac2e487b91dce3b742578921077624bc7f18505124619f444d408b812a1e6c207808b139e297c06b8a6919a229ac1bac167253217e43a98375088e1ffc5ad91e10dd5059e7b28fbb24b1035e38586cb26ee19aa045ca59012a1e6c207892711ae24c44bc808b02ce27ec3528a6501ae1e946f74167942a257c52f84c313be32ec2bf8a6902ce29ac2e48ced2539022e52f8a150986191c424861914d617247dc850507ba23f44fd8fe90116277c8998a2d05ee02640ea809705be0df4435408b997622cc045886691fb1b2c04388fd13be24cc2a180d704260eec6f748fd81224a7230cc84914be28540b38a691bde15fc65d8b2b13be257c4fd926f1fd22994414889111fa2cac42484c323c6191c4958c49095626644ae861892670c7400b85431bc2084c2158c8907aa00d4260484987be35aa009c849109e004c0d282149257191c7658fe911ea44cc4fb48678afa3b2a3d2c3bb095f1b1481e4277871a200a0e9c3bb2079059e4048fc90f4a2c7204aca1514c2296466d923b095e1f143cd840f064e298c52d8a6b14be2994773869d098617240b389fb035202544ad8993139e41ec3f982770de6074c034858123c6184c49581152589074e0d485c90c76130c6b783df07c22c1c42b884f11de0d744998ae920da074c13d897712fa219c4648fe7105124ce0a381431f7224cc49b8b3f1df2433a13bc4c30d3a344c3b5876d12d225c413b829f18b62eb47dc91e3028e39ca04ac69d0b9218ec2618d6f07be0f844b68927126225e48d58cc72376478c7dc906d1fd2214c57480951061059e52d8a6319b6299434e8a5914be48ec5358ee70b9218ec2618d6f07be0f8425787c50f36103c19381f7255a256c4c989cf20f61fcc7e389df00ce059c4b9876d0de6215c477835d12764a724b9c27712e621420b3c58102ce184a4b9c69d035646ac1288973258b234416752ad926225e47dc8c33168a4a7615c8a2ca53725ac5d291baa47712bc3cd840f1012108621080f581ea1f6a257ccdb0f36103c193923b095e29a292cd007007148ee66d879b081e3b9488dd007211300e47b2c2c11ec9401e15f8fcf806617ec5888b169f8f150c7bec6d722352c462248b109ecb1d5412091991e9711243754ee58bf23eec223875315ea159c8ab86451d830d1437344af842229ac94e8a6114c6114c25793de9b73455c3224cdb8f36103c66d871d902a1c748444cdb94d2296c6dc8a6b14b229843ae879b081e0c9c52f8a63095f15fc3dc84af1dfe30bc66d8147200e256a257c4c30f7215fc76a8eff185e33441418c57185e17242618ed50c76344444e889b0cf60df44ad8969095d318e3688c629c8f18b41644db98f36103c9c6880f276a46fc62f49e1a7be2a0a4e8d321147d25165218a1513c225144e88a62928b205c4a249d18562274472380771b72296452d85e514d24ebc2de936b139a238c5f089cf1262235c21d86430c8228b45328ec1012e20a441890990b0e16244294ec18f2e1434340917893a327441878c9093a301dc2de8db914b2274452d4e4780ee178c362881b0a7a12fc3db9097216136e603b85e514d5324629e896293c3298c50a8a5b25262782641c7bd0f822b12600d31b14c1278652c80770bca16f41588a6b13a3130c51689ad8f823b02490c57f174a2f846418fe291f707543de84c305fa02444e888d505c5103e2078a66915b06fc15a8286913f1c2c10f8d85277a19c241acb210ac10a1e118822d050e07d23c2c55916421f5499c476383aa0bf40488e46881f298c52187630c76103c3c2889f142a22b441a8a60915b18ec3c98a5914b629841588a5f14d629a43658920913f1e1450a8db900ee16f452d87970f264a4c52c82b114be29a45328a2d0b76277c67689d1125d1e1644f8a1509fa2964158863b14c21b143c98a5f0f0a29a244fd23b00ed1d8e5318a43081e31ac52f840f14b2278450a88fb0ec620d66008d848ec722b4207807714b21d8c4f085bd14c2227c34e8834915b103c03b8a590ec627842de889f11c222b4535489f957e1f046e1889f139923ee3b189e100ee)) (q (ReplayFast.packedGroup 6 0x133c901809103aa0bf44d782e30f92406446a858312d606724d7c9c117c224c44d78e6e9a6314dc8ce4b2f8a6e2f3a3fecbcb0ff92c2e521912314291ff63fe88971616200c7dd91be9617225c1c88b2f16161ffa597c391165d1ff63fe8167128a1ffc2fc92988ffb3e5c3fe91f51b76285453484d50a8e0dc429b8b810f62457c53282f5063e02e453086ef246e448c698810d007e05047764fc98a760c7a3fec7fd1f2f200c4008fbb0bf64a3a3fec2b51b7647d429b87ad00a21ff44cf84ef09e6272c9534f9392ce08840074bcb8a6e2f2a5c0c6cb17013d2e3a890809adf1d3c8c34d2b902e1eb2652c44922b12c466b78a5895df1d44375433f80ee03d419f85fb071a376a3abc31b132d0cfe07a833f0bf242221fac759001e0fac348433f81ea01dc58b8ca507ea0cfc03b86b31622329403b80f5162e00e407a80770eae003c5778d8d2291329603b80f5162e040c9734b178716465a1fac3f50072329403b43f581ea01dc00783f50ed32d748cb803887eb1d5c1fa86908e3b454c03b46238f7234ac3f6433f994a00e207ac2bf00ee03d419f86b90d1a1c7439d8c9707ba188c2f385f70582003c22486e30dda29ac3b48a5891c31f24534476994d2297c6fc8a5a8c47188c01c468d893e128c348433f8ed20cfa233c6bf16b90cfe15f8077067e119c3598b1111c200e4160800f089230746dc86e3073a1a344b34b1180ee0cfc07a939d11c31d4412083ce88cf01dc23382c1198d119e588833f01ea01dc23386091dba0b04914446796220acc07a82c1001e112460e8db90dc61c9415c807707d601dc83085f70b7a11244b38c1d077615a4470938f14d22c5c2338ef98f7229aa58bc9c11376249c5cc87a524d52c4603b833f01ea4e74311c75104822c5c375461f8c3e188c3d64291851a0a44349433f80ee329403b80f5093e128c34880370572386a07ac077067e2c4407a4e57943e2a0c51b8e2113d12efe5468a29148238844f94b6394fa40ac5464b11888e1d3c99e40f5867e01dc07a894390361ae44a14421847a1c2437240f5857e0cfc07a8077084232ec5b182c11622003c387844900721d444d3433f977e01dc19f8ca5888e1d3c5ad433f867e2efc16093b3001d2efe15f8bbf0d7e01da5dfc33f00ee2d745b1c101204d2d7676e8c2516ba1a4a58bc449162d0cfe19f82c100ee1ae45b187450d220fd48cc4b63857e2d8a0bdc17b02c12d8e03b82c11622385400780fd177d2bbe1fa8aee867f0cfc72b807716c6389c06b8db8867f0cfc72b807716c636e4588cb1119493bce1f59060867f0cfc06bc59f163a2c842d08af9047a035a19fd3c7067e1c4c3f14edd8d2e45043484c9d8e9e327272bc07705820afc663c00f07d60f2c4b34b63858243548cc4b0f893a1264348458b87aa2c72051c31b16c501de04580a30bca01dc2c588110ffe25163a99298840f206c36982068843009c2c98b0e8147022c05185e1084201da1b1c36314d510862f0916f04070afc1f48b168147022c3cd8203014625121b1ccc713e1080e045853d04060acc1b143cfa7621baa1b1c3cf0842022c1b1841a8b1b273c4988d6e88430ae41e783270116108472b8a691802163272bc08b0a7a3df21b1c53d102e16543ef8363163a12ec25843cf879e022a6b7ca5b145a3d244ef43cf857e2c5c22483cb275a47bc1e74d6b857e0b048508f0c9a870d2c696c7b90fe2319c6fa443da5c210f2689c09113bd336e11e88830dd1108640b842096272f54589866a99af4f545184cd18f7231a24f0c9e11509331e4f589ed08a627a265dd2e1161d30066008a6297ab19bc135866a93a329044e88a3896232c644a3c033006a2c4231ac31d1bed03d640b859519ae03d41b18b1d08e22d3c31a862f128e15040ba408b8116070c2fa80770a563e5c1f6911a8a1f00d47e744fd944228a45139177143d0c2603382ce85a70a54375421185f234120e3c2a903ca08ba0e1c2110386022c0e384fd0a1e2f54169830897df33fc72a43098da231145318a6b14b23d4c5348a4314be28b44ef89fb05fa0c22169c6c50e0619b429582d312c52f560e181c701161b4c5ea450f8562071e10880770b7a143c5f781c698931b4c4c741c794d629a47a98a5f1caa27345f081c726f12fbe045821100ee17dc2f981c3102a315459085591cfa00e2287c08b042201dc0e18f930bee17cc36983130a1e1eca108c2b304210dd628a8513014a0fa48cc4211811614ac0e186d10f660ae41ba831f0e3a084415f8bef162e11249d087411de52fbe8a48515039e0712145c7910f0e0a2c15649f7816200e21bac08b03861b4c295898f05720afc1ba85f7058225ce00780b317dd0dd61ba8b1687b70aa41174211a6ee12ba0e1ca6b12e60f6c0e1808b042201dc2fb85bd14ca298c52187c11cae29846b683dd0a5632bc28b43db93ee022c1088f930a561b2c1ed446d885610a423684c087b71eb46c28822838729ac045852f13ee25cc10880770b7a070c7c9831b0f6629944be89cf12f225b453182b507b524de4fe8a7326aa43f21edca61129218ec1ed41c3842201dc4fb808b0d9616ec7d388230be61c2c7d484a50322070c2ac8936988b0c6c6324beb825e3f0a4fbc973042201dc2de808b0a561b5c5328a6b12fa273c46b897913ee29845f582f50f6527de10889730116) (ReplayFast.packedGroup 6 0x2cfc4698c5b0cb127be4b3925a8cb319644f786850f261f2431d9155155634dc54e49ef95522acc3778b328cb32abc61b8ab68b33471c6fe925a83e700cc652925a8193039c7ef9187204e471c06491b700a22f540f991890a3e196428a41f3a2b2038c0738fdf204e2b2406481f30b36461c8db803b238e091c2b487250ea6478401c8137057a42145128ac1156a2a244f792e9147a0f7c1f089c105f20244576914c83e714e456940c981ce3f7c81391c703e601445ea8fdf0b32039c06492350a3e07cc0d984c101c6409c8c3859b238e091c2b48ac9007204dc8ac872523c20f744b386d9001e07dc15d9085157628945298aad15822ad44f792e9147a1ef41a8863b0dde27044e182f9218637246e58dd31196330422b8850a10b1e744d589b113522f84464899511a6316c884906f98da42149999111137e284c52389dd1456293487e835920dd31b655e8aa5155e295454589f1144e28fc87e8f4d060e31b28f0cac923861e745568ac1156a4ba431d903aa38726ac4d88be1167e4424342863b237f2aac52689bf155d45660718fdf0b36039c6c7514d91ae0b8a866ca8b13e2289c51f8307272907ce0738fdf230e46da064c0e71fbe461c813859b0b32471c071853909ea46dc028919d036613040649147219906ce01a844722b10326564805100ae130485884230192005c06a83dd07f600342248f6903e609841798725036625fe4bf8aba83671e744d589b117c2232459f91090d0a45340d991bb949a2abc1a8932aa36f1dfc92c51878b36038c8bbc7551b1d4336028853909ea108c21680730192329428a83fa9fbf039c86a8fdf0442496a838c0331eca04127efc0e71fbd388654e8a4d1a6f27a451b8a83189743f462540e781ce2cc43aa899e81cf4284073822109ee0564224925a8c8b009401189a70e4611248f240e781ce2cc220cc6cf23e1039e3aa90a109ee0564224805709de14e407180e70bf617e4322804f001e4c1c15d81910dda19bc34d84190f3a26ac4648bea8c8b1d5485084f702b2112407385fb0bf2013c277853909ee40748388645001d10665128a53158228f420c89ee97d72b2c3fdca151486433453446458046191498340e78bf617e42fa80e30b363dac69b853921420564224844122ee039c3fd8af90485039e7108beb01cd388602b85bd15923884422ca67108a298a710c2bb260921163ce89a918b6234c4d588c9159629845218a1520ba28b452d89df1cde0f847108ced07be211492651778e9a013c00780390c4210246554fdfa77e3f7a8afcabd14460d44528416582ca39ca8a7c3b71cb1452622e84570c2144268848ab6a2870fac1dc514194461aa450f46d98db20064213507189de41c427b510995662884527932d1551440686a855f0ac2110407c8e1524e51c0638187010cd943f6048830106564422867d11f1a661bb42b486e321aa1584220927284032f844648200a16b166c38993829667293c5998ab68f071bb43c18a68a15f1904901425b8dce096c3c550a19eca2cc20ddc2ab037608c2100d25304022db2844cbf100521f8c134866ca103333c5a4cb4923954186155823104d61e2a3f0c7e10fbd40ae5578a27131a2832813c74d0ffe038c2cd88269f9f47e43d04ed3957a1aa455746658cca0e7273cc7591b1d23de40688f69af7202c9eb497f955a2b045058a53147a42bc51247fd87a22c62174c1e71d61038e07182e90bea35fa174c53701c61afc3d688091cf2266c17a91f50a1e1d34348869307d60fbc1748195001e013c15b805309ea13cc201899f1bb60dc4612815101b62994534928d1486296c51689df24a602446bd89c08f53203c769441985f2448a0cec74316a5038e0ce80e30bea25fa071c19d0ffa203c40488110a6e47ec6dd81670562038c17a83150f52480420c83bb0dfa2bdc2b48cb514d23f3c5218a611fcf26e44fd4fcf9442287c34e8fe68dfb1bf42364419833a038c18a82b10a6e3f3a071c7fd1022067415882bb0a6e1ecc81385fb0fee0b540718b0b07923d9a071d02b07921064007807301c540ae4cf84eea04f0ae40284fe7942606cc9668a1e9f9f0674585c2bd246926be1c7880682cf0e240b3419d833a143e15f850e91b325b4604450f8a1e3d9401c877f8bf21d4c3bf42d582ee04a48e1419d91b20674028853b0f660c743fe880f101226bc50a8a691f9e4b545328a63145a298416a89fa91b3067402887fd101e202440888d90a422d8421886570ac215a48ce8a6908ca14843d982f514c629945218a610f7a18ec377869d21860eec27a842d00ae425c5854cc58d56430a46cc7fd101229a40ce80510ffa203c29b87b305ea3f3c6628a61165e298c5328a430c761bbc34e8a1524a623648914fcf8a6e0674028919c998b14dc0ce80510ffa203c4088019198a11942af859909823e5e02e8fba96df03e407f888316de0b0a38bc03922821c5a776c05d072630948a1419d8ffa203c404819d0a7626bc5348a65148628b450a8f7d13f60bdc4dc8a611b771b2c6984ad380e613d24d7c53b216a01f418d91b70a760c6c569839d0f6506763fe87f70bea16f44078809102206744cf9042833b298c5328a4313be297c52d8a69145a29843de863b0dde1a7429b819d13f62cbc96d8a1524a606b472988d99382015c4b6910109e9067631d87bd11b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e144d9895d1352316c4d588c90eaa3d9413885fb0bf216f47ac881d07ba44fc7fb9325051a46cc37286eb0212008c38587d70892157487986211f96013c15b8a5f026a058c30b8a43145a27ec50a80991e0e39ca14cc04d14b108867ac82210c25096e53089fb055206fc1188229002e07947e74221827602ec6a441f39352316c0e3c81d14b5039e73a8a6081c71e744d9895d1352316c6768099012e2ba443788ff00d631dc8a483c481930f7c04c80971c2621ac37981a1192501ce5388f591501013602680730bca204c47240738532471c026873d0b3a38547ad8dfd24860a648e3804d0e7a167470a8f5b1bfa15a407380c901c635ec15381f3001e299c039851f015a1452039c80706e205441c8915b159601cc5348fcf135608845f089df26f6296c04887bd145501ce29c8073038d07ce071804d03e6039c14c873d238e167470a8039096e111c12d42a7809a1cf43bf9299100d0a6657b80e70192013439e91010071039e026870701ce16742744221935626a45f088d305c228fc5088d331455039e073822101c60134064856121aa1cf44d781f304723d941eb83bb00664a7c383850f09e63f3c15389ab01f625ac0078a6121921bb45a44239806600dc3b442219eca00cc11c80c98bf617e401c804d05320324071804d03e60ad46978220854f385401482a71ce1088615a8f650bea13dc1108f9302b20fd48a740c9809a2cc40648299a38e156473e40c98192039e0718a66819317ec02680c90792143c0bc8d7b21420dac1eb85990826039c00782bb05311666026870709d1143e8ee8faf27b2003a064c04d0192471c2ac8e7d166103262fd85f90072013438380c909d338549a1429986d60a644d58be111922fac02b81350aba1e0c9a0441381f62bfa064d3bf214217d42de80e3009a07cc39e903d09ee015c0ac80750892003c15d8cab0192299a190d1db0f3d0a665318299199e287a14ccccf197a27a2143c1e7002e08aa0f9c6bb0261071e06e8c59002e0c82082c311002e071a07fc2a905310326531884500ab1a7c530404d80aa17945dc85310192013482940c980aa17942c890d524b601542f28bb9208e23dc2c88af721aa032429880ff077600e4007918f029a376c318841300aa179447b859115ee401c2988bb9029a0dac31884a701c6411c4f78ac902aa48742af91ad0576015c80e8acb01c21e7c19089ab136225ac5f088c9132a442469b87250db608ec14d877122be4cda07fcd0b00a9032601987550c8a41c202ac055056e03241e4925b00ab07cc08280e300aa03fc8c4851f0a2a02b42cc40ff820a0af44cf80e3019207cc14383bb07ae0154082850f13de014456483d316661c943a98039026e03fc4fa8561048e15a427486fd137e005c84249bfa51226ac4d8896b17c22cfc4df91089667015407181f31b1d267e071805503e645da143d0271bb61d3457b918f050d01560f981050b3601542b0439d802e42c2143cc2516ba100434c41f381920eec1eb85f9020a17ec01c8f65050e038c1ce8ac903e627ba4bfca0d0dde28220f9ca6503e6298432cc6ef14d10e762fc85fb00721d544cf804f0cb213ca143c5f9020a17ec01c875500120324071859b23ba25fc5998a6707ae2b242cd83bb15964a5c0f989ab0dda23243f1839d06960a1c50a84170596015c7b84b33857a0412143cac90646299c56581f30dda1f8c1a591c1050e330450a497f809e3dc432cc3ff082a1a42082c659020a1dfc0d9410581c603241eb865916662b241e983c9077604146849007001e014415d89f5004627bc4bf80811896147c2898d8f09e60f742018725032a15a46e591c3251125fe06483c91a12003c15d8105200e196459980e30a72451c4bf49ef95762ab456086ef13dd312e1e989f5048e014409b83d715920eec3ce89ab136226a44b58be11192265459f88d318b6442469b87251c42072c636906f189615a46e5841709e5312e73691bd25aa38f40ea89ff13ae312c5044dcb8362372a710d0f5219a38845554dcb864608b24fad267276d25fe02883d715920f4c1dd85391f5e1bf4014801712fe4a244d589b112d62f8459f91091a6e1c946e58057222a15a44dfd1bf0c7627d432f81a9255649444df8a089b974a244d588c91b9646ec50f4dcba51226c459f89ab12d63a1c31d89f50cbe0514955835124a134de7ad86ed2396287c52690cf155d342608280e30cb216668bb8038820b038c06483d70cb22ccc56483d30792166c2b08105020203e4007805100522be415d87e30696099413481950b320c8c11492d1142a299c660c79d135623241648a61035227ea2ccc59b07ae2b2488a90f900ae3d747c641058cb2166c2b080c916660f4c1eb83bb01c6041409287e30dda2b242cc4b49a396298a082c029216a0412599c3c9204e376c3a68af7231e2d74200862093df2aec5128a53155a2b0455a93271b0d196607180c90792039c2fd85f9251e0f241eb83bb1592299c00793070dda07ce53081f314c516665308a6314ce07ce5a4879c81cf17ec2fc874d0c422cc400784011955032606482b70192039c0e7925a81cf032468480e71fbe409c2cd91c70ad2038c287805103662f540f98039026e166439289ef15920f7415886591576294c5568ac1156a1ef4569c6ef0c7640ec3e446598f3a26ac4d889a917c2) (q (ReplayFast.packedGroup 6 0x43546b0896683371e744d58ba5098626a462d89b1167e26544da8a5f04b6290c5328a6314c2066c47a884921ea076c5a2863b1d562ba48c9805e83a3035c049808f065e3da40e8805107f61eac516804d011e352c06b8051012622a42b3837114c64b9411089fa83a3035c04981d10e161eac33290c083a30a64047832f0126035c1c9815122b63da41b88a2d026e023c6a58a5f14ca2984354879d135626a45d288d318b60fd416f81d118dd0fd69228aca83a3130c16f82e11672072c04b89df0d320f74204840d103a1b0c06d85c713f6015c0e681d115d6138a197c08f100d035e047804d01ae446c3a9844715ea159c8ab80fd10b200a2153c7530ffe111c57a93c70faa08f437340d78126023c1538753253200e44a382bf001e035c59d42a7811e024c15388070ffe00e42238af50ace1f54760430d85f6475a0cfc853109e20c40cf809706550bb6079833483370f840cd42a7871a201a149c1db21e907be0f48eb0833f216c41480971e31066e2e3881c823f24e464740e39c86047c5054093811e013404980770d7e08e2049c09314cd0316005819e812703143aa80e3011e296c6ea92770ffe066c53183b11352234c4d58be1011e3d940498755135e03140718a5b1baa0dc414c87ff033601441448033148629a447486ed21921e2c1498ca1010e02948fc82ec833708e43be9190818b023c3aa8d8f0127023c1868a65011e3d9418681ef00a20a9c564832f0532024c0cd82928127023c3aa8dd5051e0dc402882a7135e00cc01b930723661bb408482b514c6297c565879f135626a446989b1132a25ac1388a2d14c2285417092e51b0e46ac06283c110a2024c88b432f81c6296a110c36d08ca08842a2842283371d5440387ff051e066c8c842938066329400741ef811e1d54071919705261a641f88a5a833f0fa48d840e3809a13ec0f780e31eca103a071c1ef009a038c0478f6500a20fd452c832f0e9626bc5318a6914be104c323879d0f421a9c565819f0f41104e4d58ba503a63f8a1fac1ef1eca038c14c8a6314d20154261879d1356297c2bf8a6114861ef432743b1999e2982197c0e3011e45da14ecb5f037a00a212dc5cb18e507be071808f1cf2465c1498c9481c7023c0f78f6500a20a9c047830d14ca013427d81ef0532130c7b2840f011e0c34564879d1352316c4d58ba511a626c459f89b300a209c401985470eaa26bc5318a4314be2984516863b1d562dfc19782c5100e0dc497289fb01c6172c41d891704b60b8417a829d23f1096e2e5863b0986140c04b868904b62bb2071c0e30b020322197ca2d09862854565929b15d24934770430d8e962d2a153c033006e1d543858e19266238ac86d8834853b005c776425b877e0ec2110c465230507ce3aa89ae83df09c404787e70cea465c3ac8d7305260a3c14c84c32232298452f8a6714ca1aa43ce89ab136226a45d2899518b63aac89f83dd0a0a172c2e3803115d2262c39c82390dca46cc36186ed021227ec3b6829f160d066e8d987d520b503262618acf0d4626ac4d889a91366356c5d28b3f18b6257460d914919ba3d6440e8ced1fe2184c04c83e10226352406481d71d95032604b83e107be02645768acf13622cfc4d58ba50d46130c31d8eab01921cac87a408f966217d452d819b009a16f42fc85fb1eca023c03b829914861ef433a84c314be15fc0f783dd103a24bc3278d1d124229820f7c6bf1db9066e047804d00ee066c678880914d1071e3608f4a8337013403b85fb0bf2119a071cacf1352316c40e83df098626c459f86a316fe3d6406480e28263211c40e408f809a17d47b282710b7a071c207808f033604c414c8a5f14b6290c5348a63098607cc66781ef142a34846cd41f3948629a43de8a5f0afe296c4d589a9136620fc0f98ba518b625746be83e1044233720f7c79d199e1e84353819f85ea096a0cdc271104e225c5318a5915be1e744d589a903e62f8462d8a5b09863d641f083df14be290c5168a6919ca15fc80c87bd0c9e038a047c29d1eca17d402681c7081e1d542fd85f9011e1a6c564870b1b0a3ea498393311c562b340cc8b21001e3f0c15e834b15962f0a047c2991eca17d402681c7081e09c42de879d135626a44648c5b03de0b741c782b1054e297c52d8a63142a130c40e8f5907c20f7404382bb065e0c340478ae9125a21ac65c8d05033e3d02047c79d1352316c7ac808713562e94749881d07c2130c4d9895d1362210446482710276023c7ce89df05a227ec79f8b071996212c0cd8faa865f0bd49198e88861b130c3ce89a918b600ec7f8800f18ee0eec4b342a79eca290a0f7c04d0b7a3d942fa840f0f3a26cc4ae89a918b6234c4d88b3f13562e943aa8271148607bc52f8a5b14ca28b453184c31eb233b404b809907c20f7c4358b450c86226c15391a3113e1e14530830d1d562be408480c8854f190c5748a2d174a2b2c50a8d531d260cbc6a4818b1f3a41da0f7c04d0b7a17d47b2840f03e61e720e3c1c714ce0a9c1ee90830eaa17d42de829903e61e743d0869b27221a4c0f78a2c854f1d5472e41c7809a17d42fd85f90b7a071c4138cf105262d7489f869b07ba3c240f98a58838f299c3aa81c70f3a1a6c7a582910d263c5437581eb2639071e14c8a651352316c2fa85bd054e0a4c89f83dd038d0a9e2fa8cf114b6) (ReplayFast.packedGroup 6 0x1e2202fc09f009a023c2f28d4f223603ac06b805f112e024a06bc08f0bca383c06b803902b608e2075c08f0bca040c4018039011e1654609817d2501027e047881314ca027c22380eb011e059c23d804d101a204c30587e70a8e05ec52d8a4314b2055c53186a3159e26ac4d48be118b6089c4a684b51c460f746a281491039055e01b80eb006a023c2f287531f760e4c8f5815682cf023c2f2862881d7111c3a9808f0bca2d6c65d85671bfa4b2204fc08f1026299404f8229011e1794406816703a229a452d8a4314c6013452c8acf1352316c4d58be1011e1ef430587e70a8e0ac496d8a1521ca03aa114c08f0bca07cc4fb823a81d72f8480b87bd098603ac11341d19bb60e3c0e8409f811e204c04f8a65145a013404785e5101a446c028805f0476195c224808714d2290c53186a3050200e43aa8dd506e2309414492e513f608a457e8ad884530bd456591f9045202948e24281811e17940548155015a4a5c2b0800f135615a45f08d33056a285211dc08f0473149460b405f94d2017c51640eb929a22dc44288e31272190432188290caa40547fe80eb2751017e52d8a4314b2298c26187bd0d462b3c4d589a9136a2f8449c88d318b6405c11381930c82190c41480971a8a017c78c823a813f023c4098a65013e023c2f28af082f7023c4068a68813f28b4026808f101a446c2f28ddb06e229a43a686750fce151c52d8a4314b2027c17a8acb23f24e4417f82390f3a26a4469817b0dda1bbc53082738d6e152211ccddb0d3608e45ae915b02a214fc717417b89861ef43ce92a3135626a44ca8be111c6316c113901703261f2c442898706aa2c1c46182810eda0a8413a827302f50a067eb873904fa0a040bdc337202a0b9a04fca5b09861ef404f87a1135626a45f088d3044e0b7c0bd81cb012e44644ba8a6084771a0492682e68127024c01c41b3a3f23e8a0c9c6f51a1905260a485dc82f7354463e82e48207023c2f28c13052e200a06bd2d31c1d024e2fd8d98811f0134047809301ae01dc3a6817b1d46064c0e88e8b0205064e02683ef00ed040e02680d700ee1d340bd86b30d26040c19f8093036607c40c9818d0dca19bc37683bb14b2296c52f8a6914863f8c61d88e88367013406b80770e9a05ec19f808f1bb63da404983930d661a4c0818fc703c62964007918f056e15a452d8a6914864a5450a417b809a035c19f8093011e01dc6ed874d020606740ab88a90d7e1a4c2b091571b724e1a0abc1d1088e389c9428d6e8207013406b8077011e360a06bca6701ae023c0ab817b020621fc0d98d8e836f1c643c5410382f6055c04781030ea6088c6c7410382f6055c06b804d0ea6111c5fa8fbb1dca2d6c07e8103068a003c70a8b0482f7055c06b808f088e0a9c1f68f3082af024c047803902f6055c1c8832e82af023c04980d7007205ec803832f1ed2055c2b092450ad2140c14c8fcf13562e945f089df14d228549bd8795105505ee047809301ae00e4204841300a205ec0ad918f1722145459083ff17aa035c0478093007205ec0ad84091ed2104c5c885030722352c8c78b21048e0f742b4813709f61f9c2a38299248a47e47e789b312ba26ac4648ac914ca298c2748a5f0e521cac521883b12aa177c3088e731e8a28520bdc08f0126035c204841300a200e46ea880308ce08ec7d4889f0cd6140c1e583d503223e6c0db800f16de1684056817a8477035c0498039047602c49e28b908477104c0478d4b1592013406b8dd51006119c3928093081200e409b850f247e3cc45e2844908ca0db404380a902aa003c92291f9252e158436c89ab136226a459087d91192265446982470476297c5328a4305361dc45318a2d05c6076c4ef92c31429143e209808f1a962b2406b8dd50e4a0f74274450381523e0a274ca6325262e5a233c6db1e5d104e047809301ae00e46ed815b07e22e42204d3c70e2608f41608b052331035e06b8a6683372e944648e4709bd035e06b808f03363eec7b48f9b0811103e52c88e9148506ce22387530366159c07d8e628813066c06b8f9687eb03cc0c083348337023c04983f50335089e80b904f2131066e113804d0336035c0478a5b14b210240288a63065e0dc45348a5f14861ef45168ce525ca28544fd854912421c0c4d58ad08813035c0cd82270126023c3a687ff104e1ac43804227811e024c11383f583363a0c197c8071a7e200a113c04d0336035c113832e85271cac149432f94b6298c52c84c314d2298452187bd0839089e026819b01ae024c0478ddb0e9a00e43ff83711ed2456c0a8882714b2296c26186bb0d26072c1138a5f14d228b45308a430afe1ef4719864f13be235416f82f52722078c0388dec844f2b2c3d089a911a63ae2110c19303e1066e06b819b011e1d4c403805d1ed23e6a0cdca5b011e352c06b80930336074402882210e163ea415e866b0796298c11386a30d4e003c0da8a08844f01340e880511f522964385866b07aa0eec8738569036d08860478d4b0126066c0e88ac90532089c392832f1f361e744d88b3f098649f4110432f811e024c0e88a62844f023c0498e83100d07467418dda8337023c06b804d03a21d34028819b0e16227c7d4866b159606641dd87a113562e944648a5919ce15a47e1834b044d066e0478d4b03a21d3456480d705321c940cd8a2c8443))) (q (ReplayFast.packedGroup 6 0xbd4040855d1dce296c048897916a233fc95c497994d603d43d48a5c8abb45bc28b85ed195d10f61e8923481eb0afc160800f01ea16447fc4081945a1ee43e287e7058a3b243608b59063a1eb434b869113be208c0e5872512f20b8c2ae88d70582273c00787ed0b7a144c52d907314ba03d421e9053004602024bcc0870a2e024452d49558fda0a0c3f8494d8d9e30fa340cbff007118ae2e8868085af1b2c4b283d71702425c216862b05ae13e242ec70b10b9250e2938d2a927f0b145308a590352130c5fb832c91ff4a4c44e48f780ba2004251880288eb11d427748eb847a36c2474c80914d5239629083f10d7e35fc44fce7708d921fe1af8b8290df1bbc6ef4859859a0b2408c825911d9212e3c98bc30cba4344166811904b24412423d14909bd2116621873109121a2a41ac70b206d11ee406824e827f26a446981d505fe26c459f86a70d0e0b8c16f81470c821a2c7f488410122025c43588291f2a04fa127c24f08f51fee2aa84550f91092e19b8dbf049608d23f0c56b098a2eaa3ebc4bf0daa10aa3d5c9b3199d093e58f824e8f533fd42e88ef48f0b1c5466947838a6216947ff477f8d8e40f23bec023047a46ca3b4c7690f61086e18c821a8ed31ecc36988228eb314941f88518852b0fc4348869715e20a548244743814a496a38eca7d0afe2b12288c51102ba3b72384c7bf211e1fb22efc21b061e177a383c93f1d451c067bd8fc50152487a0bac62f0c6e04b40ba46ff862637da378ce9502661bc237ece95026619c4378c473076a41a4014460987a213dc74a867088e32f845d287bb098a3d1c3e484df04b2046422f884f004224144c2860908e224e2304c00321bd180e2e485bf1482013451945fb8a66414a0cec94314be180c2de819d0bf629aa301c5fb14d6180c4078d9d14b5180e30185fb04360c3c30486b914d628b4026880f0e8602443788a5d1fda184449784a717c21e1c3768dde8de3256c49890bb1cdd1a061598e548bf717ec10d830f0fce177c3dc82f505661a0236cc13d13d11a0634086090d721f243768c970e7642b492246818fce17943dc89bb17c22e6461787e70bca1ee452d8a2d0a422f1a314c9bb1732395210dc21b0d7218a210dc7a91286086c52f868114b5086e10d8a5b0a5640d210dc75704351a26896892e8437250c3d48cc3133642ac53482dd09f60b1452f8a6b1622086c52e87b912620cfc9c046818b9229aa10dc4cb14d2277c516821b19d9182615886088ce7297452f86578ade29a2314cc9707ee4912310d39b147d18264a186090632330c52f8a690afe2cbc52c46098ad2182431486b909de0ad431092448c8b273c46b8eea8c5314dc30446218766329a304c5691286177c026880f18aa13a22efc5df0d720fc464b46038eae277a2efc2b30bbd086e49889cf0435177e4a186b90eae177c66182f514be277c2f28a2d14d6296c64b83dd19e9177e3ab85df0bf7250c52f45df8bca296c5358f530b92177c61745f996fa20722fac5d1103917767d2804d05cb17741728a6c8bcb4ebc52145df939e24c458845dd85ca373a2e5ca690b8f15d452c4599a75e0b7a2aed2b9139e235c8bc8a428a8b1b4c5d0435ba246290a157c5a50fc1086e4e0893d0f7239442b784cb0aa21534059c7b91b121f3422a810f06b502b605985bd16c2021c10d93790ad2365402b8bad17a602b210dc545138102ce3dc85210166015c279856902ad02ce7a98e55139e232c3fd40ad942a0b2c1a88a42809714845e58809102e1b5c3d9898f062602b40254053836a3ea2025c04b07ae1b5c5e590931b621f54339404b8a421b5c3d983131742263c5e588090436014c84984f51ed648d42d68db10012002c025931316c20f748cd85bd22d202ca029c6d70a421ecc1898bcb0436014c40483c916322d842de8b7507ba02ce535897d139e25e415787c101650abe5288a4d1292293a059d3af14c629846b68a6480a7148436b87b306262e844c780531ee2166c820815d11d5014e36b898f0a422e843d9831307920bd45e5821b016647fc2018053004616bc6ca930f11d600cc157920480a70f4c05991ff23360f2401480530a42003c04084f30faa4c22059c087101216f40ae80b3058229ac4be89cf0a8b235c5d6421b8da620545ed40ada0fe2e1c6bf804b015a3dc43038e770946086c909450f8de243c2127c7df0e2636ba0fcc1e916f505fe5b3876d02fe093c0fc8d1689d32e2c54c8aa50ad629ea23dc7dd0fb60d846d7447192ea1bfa233ce9523e5119636087ae85a73b14169441382ba0c02204c83b121a130c7ac8505125a000c1f2436d87d60d161e584268603180c02686088093013402442a785ca0a9c27042e5898a130c53f423b8b7e08ea153cb8b0ad62a6214dc9e1151902de00580b685330c1c89542818d6a19aa11dc9ab135226cc5d28c5b12ba339c80d861107762f5a11cc7db08e218e2114c497094618da0e8c53707ae31c20bec8170fba1f6c0bdc5a910d1059e18e8ec882af39546339378829306546da86930ea21b6c60e8038827b132c75741038a26145c2fe85ff00a6003c01c87551c7503ae4418671038206e48d384690051035e5ee82ca813f3e9412d8a8c811f04f409d82e080bf0c043d0404d809a023c38e8a67011e179404f8bfb013e017c04785e517822992049c709173e) (q (ReplayFast.packedGroup 6 0x316c4ae8d89157e28a45538a41151a027c06488c708fd01ce38182b3197216f4385804d1986330452c86ed0fa627044dd89c5107e2e644ae8073144628a450e87b90afe1e743b287ec8fa737d43e9871d14bd01ce3818883056632e42de870b009a330c6608a5902121bb40398ccb157e2b3c55c4ccb8f7237d44dd8b991b8501ce2de8ccb0f7237d44e089bb138a24c45cc895d0fda1c940394ccb809a1e8415c92a880e732f43dc87ed12aa01cc5508e110c263dd47bf8d4880e71cb4039857f0f3a1d963b2861080e719d465e8e8b1c722a0403982fb028e1022660c88301fa1c3c6604cc38e1629a2660d1c719774ec42b24cb9a716220a64ec4c31809321e2618d590f412bf664e8038952b149464344d78f2e1e543e484d70cb5224627d860b0b7e2a54936426184c22bf223fc81d19ce184c3088c1b02d211fc448890707c9045608a811d0c252a560268a94995714ec3d94ca78c760bdc3508f20994b1a840ea88af11aa25dc4e6820f1bba41b44229268994327343f84c959e560d8458f8f0299270d9c7204b5b83523e8258ac74d19e2454c6a78b150c4e0e2c590830109362d6a647c6bf17e9310662082c893df1afc1f88c2b0d2e1c944f74b5d82be2d7263ec04b18f9053e03e814e991314dc5b44c7d90462f6a0d6c1ad1459180e51a86031461059e29d816697eb2fd46154c7386263b22637c3f70d210b66097826905b20da2390d1e71b621c848454c6d8d8a362a633c5eb0ffd31760ff8a4e98b310e4625c9df142a0c0c4fd4c3d83fe277261dc5fd22fd2ffe61c937a9773249c2748972974727c44158a7a92e72ee452c443994b2277c50a843914b9014e366898f00a6250e006800b17a214ac1f483130a26145c0ae8972843b0c4c5e8405380a608720d6c1ad142908765d1804b04ca01dc366894317a214ac3858fa90cd608744db83d52336227a474c31917a1219e0cc8fa8858323a443340538d9a0b04029800e952727ac5498a9f1dde28825bdc1e316f52e8e1f88bf51d452d4e5348e4b1746296258accf10e9a353c0af830111ee398424f8cd893fb1f746d58bfe927f174452d481593fa29f23c8c25f16290996368870504c91d2e50a89fb127e296a313c80102be1ffa2d4c03906021d2c5a9440582be2002145c8ff14c5099640a87db0fba04cc3d6828b005209943c886270a6e10145ff804d192e070a145c8150266009c2d485ad08de0a2c5be8cdf06d12fd629586bf07e2357c2518b328cfb1b1c33e4b298ba234920b2c61302ca18420bec17d165209b48284beba28a225c6c9803892a3286475085c9009a28a2133cbeb17e908c618c81bf04e608c41338950982f149c1b94bb780f22eda4a8c1bf12a1227e44f8512982742542a64bff8fb63bdc3ee487f90fe0d941b38bf110c521fe4068bfa90c736bc82f40eb90fe1c2c8438b8310c604cc0754bfb8fba1f7c3908dae8be317bc2f84bf789460c02456c6cd115a37a46fb4bf58e162e0c3ed8133265200a25f5c7110fb62d3c23988348be317c401c4b138d662c4a5eec31124552f5e2998b7297ab3bc424e86e497a70afc5e2c7fd1e192da63d987b10da2208a347c00d00122da4347866c978726dc3384acd959a28a25e0d0450f912eb636183130f5e1ecc5d5c53d1045105e115840b082e0ee2417c82f05bd2e7e372849d0dd111ae37286eb08d6112a1fdc543002e1b5c93c8de10016322401a83fb08d905fe34e91ab0de605fa0bdd08702f641425bec2b3142a297c19f8a5d067e15a42d88b7d102a2e7c52c8bab101229ac79284c50f7e2eb45dcc82b13bd2eb64918b990fda370c39285b2975726645cfc33f0b622df440482b30ad23f1c52c8e7f253a0b745c5ca5b142a28b446389de96fb2df48538a2c96fb37c44338a5916fa0cfc2d882b31716277a5c8c96b174a49825c5ca5b1f0228525bec5bd16fa1ffc5bfc94510052df65358b6f867e29745b3c5c314bd2cc62998b3109e63fe498041fb83f63d625b1d0d723192d8639983790fdd2d662b790451bbd2d463208f1c9697204c8c04717a43600cc38b441987ae10625a4c3eb0792108a59dc3f70bd3144c2f48b338a2e14442894b318b46485a594cdaf210d2c8601c81f125ed2bfe3468edc95fb1d3431a913e95d711ac8cd8aea95ef057c6c849af899626ba57ad1a9135626a45f08b990f9247345454aeb8db61a4256fc1e90d7a2e32566c5dd151a2d8c5948f9094ff29e42ba8a9694db013453f4a338bfa17fc1f89323007128465d88e5082b3056492b856493eb14c47ff49ef839634024f0ca630d4e27ea3ebc53f002e1f5a4dfc535109926d67f78b7d1fe926be2e88c5d1fdd1d0e1f48742933f1f043e1898594d625e60268a5c8c6b3b14375458f8d9e06fc15a90a30cdd15764ef91f905620c1c50a443d802e3c5c0558cf702a63222100c3f71f3503d68e3858e81031b346fb8319142a0bd437f8a2d0c6a0dcc695808114d629a43dc855d14b603d452185e504022f1a07acd2b14d228541b98a6b13be0b0415f80f5001e297421e83b314b219ac33786ed0332463461e8d048abb37dc18c86cd06e629ac6958a690f721bfc040863513be0bd451680910aba0b0415f8979001e3b9c6f183b3042e19ba2aeca1514862d4410088d4810337dc18c8a150d9a0dcc5358d2b14d21ee4516863513be) (ReplayFast.packedGroup 6 0x17c215ec4e9124e270453481d198721f220e7c4c1092a017490c4073856601ca0e3ca6b14c61c9c3f789cd17c229a452e918d14b101ce03981d11105070e4118b80831b3fbc52d40738e16013c8d487030dda0ac42f28a6b14d201cc2e38a5c82df0c640df88ac8293324441140739dce31a2027c04f00ea0adc15a800f0796073a027c14900ea0ad403a82b7009e01cc026870f0e06003c22490231c9e181472f414980ea0ad403a82b7198d03ee15a90a281f3216c11340c9a6ea2bba03ac04d0e161c0c039870f019203e407a8f9b01f601d456092b502de289a07dc0f90e1e471c821407581f21c3c03980f51f36013c3768075146a292c50e8aa305f62c0203ac0f90e1e471c4418ee9009a03e4387807301ea3e6c3858703009e04c444181090dda01d4971928b1f324d7c7368a1313f228ac4d289bd135626a41ab8be117321f247028ba921ba160c58440758e1e03e48e380c90e1a1c2c83e81490e1e01cc07c80f5238e220c00780751fd503e607d8a67009a1c2c381807301f24ad437687030e160134039804f03860324359832901f2063409882bd26b2291450989dd0f92019c4e08927038e139a15ec04d009e03e47cc41c785763c3a0c6d2b5038e06347cc8a2a838f295c53e89f3141e28a41819150831b3e6496c818d26b2284c87d80671382249c46584e71af2084207cc7030e16013402780c908b201cc37681c306522eb429580f9057a072c0e3445990462e1215ec131158a49c497d87f119fe4a1a0e3c1c714ae1c7453e89f31452210c54641c78262071c2bf92830b920af20e3c7c91382235c0e389510b92180c52389e306ee0be416f41c78f9227144ae89bb1732270415e847f22e6396a07cc04d0e061c2c064870f00e61acc22c86ed0386071c01c8bad110603e409891190e4a1b6c60e85670ad216f456687ed139e27344938be10f9238a2194ca4b143a2a944f38a71223e0d4403389c12246232c17a830305f20c245ec8a03146a066456b840b0651070e07d80c90e161c0c02780730386013427888231ec513c6026928a88b3111c3a786351b69070e07d80c90e16070c22c8fc71581116602684591f8e2b0a22cc6ed0e1601cc0268131009e1c0c96b89bb17321c34387907d03ee19d47e38a53002e11647288a3d062244dc7a5921a88b301342de92650a060ffe7a58afc83873f1c51240fb942a1c2c07d8a6882df2b1409892fb147e0bec3d089a91732234c3f782df0e4a072c75840fb80e6290c37680fb0aba2c0207dc0c9009a1c2c0278f990e1a1c3c83e86ed0e062c0417a82fb145a30c40f480171b6a1c5a064c04d0e161c0c03980c914ca298c53481310dda4d1c1ff87ca819301343858703009e01cc098870f0dda032455e8abf1576294451181c3223e02fc07a89bb0d9a31f45cc926d1f364d5a064c0c9009a1c2c02780730e1e01dc53c8ac11586294c55a8aa3144a1c9c2bf83510c4627242de8a3d20463e6a064c70f238e410c533404fa08e1c0c532804f14ce03ec064870b00e6220c531804d026205bc169c04d14d505be351860b0dda1c9c1ff82d314aa29ec54592dd0f3a3b5469289ab136226a42ec8ba5132a2e643b5903f02dd0ffe83389c085a71c9c35181090dda1f2c1698a450f3a064c4d889a91a4a26545cc876b0eda44943f742d38dda1f2439386a3202e0b4c22c876b20ce264a169c7270d4604243768b07159e26c44d4899517321dac81f81ef8fda0ef43f7416f90b6302c82541319906392c52a40fb809e1c3c970804d11061c2c38185e10ac2048440f9194819303ec09884470db605bc06441eb8bc22bc20c6cc3d13b105be09886db01f61c3c970888302de179c88c818d0d6a19bc34883fd07fe18c2098c0fb0e1e01cc09881eb0dd63b1488c41eb8e9e13c401c4131847e2bba064c0c9007103ee82380fa81eb11241e880f481f71c0c026804f0e1e4b84039888301f6003c86a8449273e16f42f0856505a61d44092855907ba07ac15881ef0d264a2c96c869b02624bb22acc9670cca1a520f5c07308922bbc026888307ba0ecc0f58ba70ab22b0c5298a79151228f42fc8e508ab30a443338fcb14b6027c52c41eb80e6497207dc70f25c24c5444180fb009e159436d870300e61ad407d92e10ac2179c2f085bd03d50af65228a1714fa205415e447f94322a345188a4706ee0af61a88d2c83d700e402682bd1dba0ba415b83dd25164b649768e87013f130c59287a0809f1c3c970807311061c2c04f800901f615845988077056e40bc027862506d604d204fc70f25c2027c00790d508924e7c59880770d660a44577409f83d60ad404f41eb8e1e4b843868ac70bf601dc3598148813f1c3c97088830aca4c5443086db0072032403b8fdb013e17ea064c1eb2231027e38792e12086020a039c07319820cfa039c88301fa1c3c03992e1197501ce5338cc1198601343858703056632e42de88830dda2964039809f1a5a29aa04fc04d0b7a1bb404f82b925521ee43f889cd17c2362487d90030c41027e07e810905721bb40648cbb0ab215a42de804d0682027c3758297274103261a585bd009a1bb41a482410dbe15949d08569013d01ce3818883056632e42de804d1986330452c80fd02121bb41b8807306960d2436f82b90aca15a4565809f04824e8204fc7a1135626a44d98ba517c2)))) (q (q (ReplayFast.packedGroup 6 0x336051815b014614f44088035096a08a40ba80cd0f6105f6051853d102217ac3d8817d006a12d454a8229019a05d20bec5eb182e20444019299230a441a0add28f02b61162051c45910220fe429e8659183e0dcc3d883190d7e1f4c53082f50ed2028c0be8a3e814720441fc853d0cb2307c1b987b106321afc3e98a6105ea1da4051817d156d028e31d881107f214f460f83730f620c6435f80a30fa60bd43b487ff06e216f4026882f20f2236c48c817d151627c469d8a98905f204429e87b106320bd4051804d1402275c4ff8abb099642fa3e9c81107f2441a3b4c04d0ed230e44fd8a5d14c628b452d81d5099618ec4174659902214f43d88aa3154e19640bf8627245e00e418f87ff0bd60a3c1b9804d20a21f4c57c8e9502e604bc31c841f01b602dc65486ea8cb32a8c29e83730da220443d882f522a60fe4530804d0ffe17ac5328a150cb2281c5068a0113fe25fc31d8c39099625a232cc81107f2290c32c8a6906a2254c5314969913625a48c543f990021ffc1c585f0847348bc31383f881a7034c11c4abb8f8611fc5214ab5902205f2553c81110f9099e0758266954714f45e64a938d8230c2238c57508e1053e18b814e951b17b475945f9901e4e3461d85f894e306a46538ca494a7069c06f4a359356289e2658938942f15ec7044a13902636842f887fe93f3145c28980a915fd27ce2ec90ea900b17c4402400993e6055400449f3a6ba055408349e7909e143c0d5866293cb310c3988f0093ab1e745f190e4939314a456d49bd85f637724c9c53509f1263e32989d491bb337426f8b2b11b9259e256877292a30c544cb48fb9eea315a470c533184522f60e58b8c915b43549b748a98a7643fa2ebc5d71805227e3658c3e90fb0e4422c48638d8a2dca430d24b187d210e40790a888cf3cac23390868ed30dc422c454586261da2056c52104ca31242a281ad0159207e2df8575201a21ba38bc1a30e2e118a40ac6d51b3d1f4e828886304be1b923c8c73d18aa16ac6d7879120a11f3e3ca879304ba43da06bc06901ad1ece62d8b9904b61e5470242958a562f3c00c86bf07e20a5444f479b837a36ba3b5c0651249117e3d089ab17c2161c643845f1b111d969e7909116111d2e2e78f7f0c2511c65d284711e7510f6188852d08791c7603082cc8e2f1e543cb8f3c8e1f20341c888970be2200a386ca370d5228ea340c51f2339199e2948f1682ff2024400401f803e05fa332cc4b0e95055e72581568c0b1a7494d4103809a040a153c4d5054d16c62298efe8b331e6c022457385ba1662130c74d04c115763e08b608ab31a748d542938d3a0a4a041c74d0dc501be5de8f9a801f01bc007403b8076003a005c00b010502160058084820f002c08340098012041a2a0c5cb14b9139e56c879f0d4e282222bc4c50ae6115c6ad43bd80f6169c63d409b802e2b72040c04f0e161c0c376835b010201cc5348a6514d6298c3938a5d14b6172c2e88d2880e71bb4381870b009e01cc052835b0102026c3668373102211fc2a0893306d706b421c409b8136050652e87bb14d1026e52c84e9013605043e489c1124e257c17284e11686254441589e312a220ac2df89e482832a6455285bf1515026e27488e109d20b944e089270136289c4af8ba2813727044938a6509d20b941b584e101362874033895f13cd026e17282dd138a257430884a91382249c26f89c512ba452430984e1137623e44988a5d14b62f042a88fed1fe2306c80784350282026c43e891686d72704498895f162102063858a69014a1b344c786ed0e16013c039835b0102296450a8a5d14be13146ef8bb91381020605285270e0602021adc23f01490b0e4ef813d14b508fe3668d30814b36ec052416f8fda4dac95b40a58e1629a40398a15014a05bc52c804f0dda08fa15ecd7909c908fe89989df14ba019c5b140a5814a29aa0e3ca9314e905be38180a50e1601cc02788830dda05bc11f83bb14ca071c5348a15235229ac531872714ba29644fd8a2d0c6a172c8c686a506fa075417b8d2922c237244e086430c820ef449388d7105a139401e82e2838f1c0c3858073014a220c0b78a65009e46a437681c6847f01cc36581919e1a0644337416f87ae25945c08537063e326441140a58ab218142ae86cb00e61ecc18f816f0e16285453493470dda013c6dd84e909ce0bd452c82bd14be30e462081990cde0eec6738a5b138a25741ad805706d616c4441870d0796199401b875508961bac11f828f02060b0c4038403014a16f445e80da8ccb39ec3328807072622a40a881348ccb1d4c28180388c6b2974312c4c514b1181636580731ad5180e73d85128bf339ec13bc277007115766dd852b0a861b2c385804f02de13a403986ed14b6316415f8f0d07762964673892714ba297c4e08ddf14d1156603986cb05763c341e58f6689e3015c04380de89cf30e49a387ce82df204422c816f0723225c1c8868082df20447d38073102214f4733407380e6073c0b742b78b4e2cc20e7c53d0d960dca0b7c2b102de0ad415b800f1106073c03f83d1092b14dc27a41cf8b761c2c15a82b7001e0acc15880730e1a1c0c00c8495039e1b2c1e58f608983277c4fd82fd1459125652c8a6514b6297c4fd8a2d1486298c53488fb13bd11fe4088459071a0e2c34044599022200c40083298eaa) (q (ReplayFast.packedGroup 6 0x22ea56dcbe1223e1bbc3de83510f9a11846c088e31072215c450888b114622fc49c81af04f6011c56d4afd95362f8488f86ef0f7a0d443e684611b02238c46490e5044e215c44288b7114609ec54782cb060a06bc0008adb83024c62547cbe10f7a43941a887cd223e238c26c8061127203cc0a18a8e95372f843de835104661f342b4911f08c21bb46c088e311920b1416482cf060e046c41c8857111621cc45f80cf09b2018449c8a8f05da2a6c954837997e63e6a176c37906f63d7c1764a8fa34a313c5808f5e94ff2f843de83510ce608cc3ae87cd223e11846c088e31192151c7a3857b14fe29f441c885710a621cc45f802d13460b241678307019d268e5f087bd06a21f342bd911f08c2238c5478ada84672f843de83510f8a01343e682330a8120be80591a4846708cc4178a6484f71ef41a8833318c209ec805482f86a223245f0804d134608cc2f78afd0f7a447c5b682cb0dde015c0cc882f14c12bf63de83510f9a447c37687c5058a3a2453285410dde25345304adb914224e22f7c67314cd08ce5f087bd06a2447c37689a31026238c39e86e5046617bc71683308bdf0d443de88e31346204c5f0911f0dda19cc533873d0f9a013456d87c50a8215a42f785f1112e3bc457e4b1b8c762a0a547c54b1e46060463049a3809a2f843de83510f8a268c54786570f992bf67ae820c95b71b9c1198d1b0661268e5f08351064e2e3c52f48a184ae228406346d38da62f5a3dbc7b7040e2f841a889a315363d1c53e49a38f6e2f843e2808515f91ede026820714d51a363468b5c8ce7081c5f087bd06a21f1453582d30f9a021433944af966e07545a0420795b61edc2578207162e2982103c4af0f6e2384531881b0a6623243de83510c7624e410389fb13460c0c17b8ecd1459081e40d8533058a1b4c10390a917b606b452d82cb0996015c8298a5c962f14cc43144af94be2b6c58b87b706a2191c5f087bd0f9a447c2308e0b0eba238c5b8843b06ee12bc1e88f9b14592c5e5308be106a20c9c5c78a5d17c21ef41a887cd0ad21edc4648b171a720b3a58bcbe1223e1bb43de83510f9a15a45f9847d08c2382c1938b8f11c6068c3288857107222fc445865501ca15842de8b17145a0aec01d80f300560dec11a91a4962f0ddc4d691a5008e2c5a322c2f90c8a394256dcbe115b64cb45324b17a0162c0601580f295b72f8488f86ed0f6e227c53047b7960201dc3f388c917c20d443e282c5064e2d4c52c8b17265a299435c881b0a7a1edc17a82cb1346019c4fd8adb13bd2c5e03b867511922f841a88a611a3a447c376866d03320b2417a8c9096032f843e285411a652bf62748d3295bb015c16781990ab52b6e1038a650dde494a063c651018d20be1eb853109f215a44178670874b0e947c54ad78af62f9a242c3a70a9a20742288ed1090a0f1478283e4919f1e744d58ba51656356c8f188ce959b14dc6e845c180de01da254c4a90b821842565c0871f8111be28f922d1f1e13d46388019254e00a41f4846e958f2e945f090e50f2a478a55dc6b500912ad6027855a954f18fc44d4aa38d9e217226ec4dd05950b1e16387da9533150c26d46298c524e9a272c4e50d7e236a500ca5b20b22c4243dc7e50fd913960a4841a893b114c377924f1b1108a66c48bc1137623e42a886ef1b1226ec5cc89c1124e1fb43f889550e5a050c5748911045211441df843484533314272803f1f7904c68d4833f0261065636580a5814a28020a4c49d14d64d9415c849d032a08a43658a6b142a0c7c0ff8a43067e2804040814921c11276365822910f6236c24e487b90f62eac623449d85660654260822900ee46a453585e513f628b45318ee71eed065636581950eae029403b866d0cd60f541e582b3093a26dc54ad065006e3bc20caca950d9644cc0ca83eb16324d9a0cac707032a1a5a54ac6cb014a01dc500ca950cd908a63658a0104523ea43858a9592c219ac5ea86e889b7339c1dd861109b62072494c6cb125108a65008f370451280636582b31b0a0acc4ebc6cb12ff3ea43858969936e19ac77883d5079600dc832849c91b3236443748db85623bcc922446f88de109246cc8d9138121f627984ef00f62be458d4861994e25da417c6ed0fa1127637286e9093a112a408c20502b51f4e18c8df681ab1b2c1eb8bdf01aa3ca23b4c03700660c0458b46898d122072395cd8d16ba05fa38fc3151955127e24f8d8c855f20243d641879246316c7fa40d38a66205c3d885a5055e3edc0c384f901a62c7232bc65714b91966293916f0a2e17b459146338d6619aa304c73b0dc9124e1ab90010591107e20f82da88ff16fc2e4898488b3132c08f40cf80da0004067442987ae1b2c29b842d0852124c43044378f7e1cb42e98b9a85230a448ba878a883f182492241c18b5e36c45f881c1248a0f4433843f98b7e3b5c7f643938ade4af2194c3f106510dce013871f22690ca635a8697032a250213bc7ff10020e2c73d424f8be209da114cf99067e290a0e7d0ff22524c4a0bec817049d05d6097834882b702149b340cd8af6214a042c1cf0109028e3958436810b028c19480a308b20a5c066853d10220dcc3d88aa302b62ad423f887d07260c7c0a886330c6e16ac2d2841f01b60214887930482b711fc408853d0f620bd45518cfb02fa298443e876914d1) (ReplayFast.packedGroup 6 0x28243508ab2883f244457441b7804606dc1318b5e863306fc84d8319174e13ac20f4887838a036a442c1bf0d9e401243dc6c7200920d61eb894d106920de03d8134905f057465744f98a7213e20d2c1a506ae2d1a395c11d0491034658c8947089230748e3823d25e209b44c040cb81a2032c27a42ff9352234c17f813f1f12381c42f43fb94ba298c1fd8a5e8c33132c0488fed126202ca230cca711a90fee2658091027a0fec3d4892f0c761c9c5f0893507b10fee26590bd127222741bf892f12b2273409e8460863b29ac73f8dc3139e24c41728a5b0a0e021c44e831d02922cf218ec31d07f517be50c84cb143516ce13287c5156618ec2a042679bca1b34133458596362a122a5c229155102ce49e89c1139e15442a68e51016515065558265155d136631d90bc893f2cdc4fd4453940e114c502449794be11fc52d43918e7a225c1c88804891b168c44743ff8d860ffa125c0090a2d010e4718af31ca20ddc7758a6f1bba12347618031008622fc125446192aa35f4812433186620cdc087901488ab13142b58924845315d426287b90dde08a207ad2450a7201f407a443b8d860fc429689f8884720043ff91911cf5102e28f8fb087eb40140de8db087b31eec2b78ddf0f9a15342a8825908aa043c5b840b780fa443400b831702e2491415880b701bd0de635a83f11856108c24b8b3286a3316c7ac8097173232744aa905486671e4c34341879656025c0c3430ba336269a184c91708690be69468d88846321ec19f92b88437086c18e899684371b043a6830314d2013452e874d152628b44ef86c10e9a1a4c17c81cb0d220f740428a5f14b604f4184892f142a2f8484d821b14ca21bc530840b04610c262df8dfa86071a4424f872a85f31d342d942ed8b0e3aa200acfb500290b3e70687f2856f20643c8424f9026284c6d08749049d09ee0168bb2849b089c7cd42478a763c7c68f815305a9089e1e484ee843f1c0c30441819f5225fc30c821e8287097c6d740f5879213d2079c3f70d32144c9108516819f427415040cd8bce1582063c44917e64bc4970406d809e2aec61f40598052168c60840478cd619b41ec81b5037a0adc0144045836a06f459840418dae31f2016c23314d62f843de802d03ee01048728044805b17bc5f087bd06a21f3446482c51d1202fc0168058808317bc5f087bd06a219cc3e68569223e1bb402088e3119207dc0228585022238042bd8c61060e3d7452e818113be296452f85351c7e296c03680c714c101165f0911f0f7a0d443e684610082095c47188391142222c49c80cd06f60114023800107e903365f087bd06a21f3402088e3234a313c0c0854b008f01045f0911f04ae1ef41a887cd08c2215c45f88391116238c32a804701e600ac0a1882e818f2b74829406d84ae238c3de86510caa24e445f84cf099a20da02cce010f7a01045f083510f9a447c23088a11272095c30588c9059613640228248805b01045f0911f04ae1ef41a887cd08c200b44648cc9060a38045b8404580822f8488f82570f7a0d443e6846113460332020c8c906a20b3c0168be10f7a447c3e68461023601643238b7111920d441678be10f7a1f3408d911f059208cc33988e3049a10ec19a8143007e01b42ba830901e6222446f804115860ddc022404191920d441678be10f7a1f3408d88e3223e093419a803f0876050c036857501e6221c18480410dda031c1648233058a0bec74480cf09aa1ef43e280f514d615047ab8adf1d1e296c76a8a6281eb13542b487c506f213a2067c2fb145901b6464835117c2447c02c86ed018e0b24162806d05f63a245168a590d9219ac1e88f9a80db19cc0368a78808b0114185406d818e2f8488f86ed1aae0162020c05911920d441678be10f7a1f3408d911f059200b433988e3064e136402080cf048e093421d83350286152c079888910e201b418382f914f22a5c51e80f51f35033e3238d7680b323241a882cf17c21ef43e6811b059219cc02c84d90082033c036830714cd033e5f087bd06a21f3488f84610466238c4368873110a20e423e824d08762ac419a837b0a9603ca02cc8c906a20b3c5f087bd0f9a046c88f8461059219cc49c80cf060e016455689752581033e3de893917c2447c4648351059e1f3408d8461018e0b2401682330ce6238c16280cf155a2ac45b892f3049a10ec7448adf066a2aa401f86430c8220cc41b888b10e622fc1768f4700d9033e5f087bd06a21f3408d911f08c2238c23e84631072215c4458873117e033c32a8575151d031e532802d8ce6238c4648be10f7a0d4488f87cd1b021bb423086ef044e1354199857b005a0b24167883910ae21cc45f80cf060e0c0c556894d141500b619988e317c20d44119875d0f7a36043e6911f08c215ec42b88bf04f6152c4518939018e00b45354333844e13545f087bd06a208cc3e6911f08c2360446482c5066622dc0fb83051f3238043058248916f0ccc54d8be1223e1bbc3de83510f9a360447188ba86670c9c1628be10ce608cc3ae911f0dda1bbc1138aad129a4a2a113cbe10ce62bf4119875d14f2089c45b88850f7a43945618a7f06a21f3488f88e3119200b456d82cf09b20184547893905da0cca57eca7f17c208cc3ae911f0dde1ef46c083510f9a238c54d8afd14fa00b445dcadb0222318413d81811e36))) (q (q (ReplayFast.packedGroup 6 0x1cc85b40a589aa1f1421c4061814a018426a810d14ba01dc19f85df148617047cc410d814a1d7452f8a6b0f8a1354098857f0a8e13142e1810d064e055c5cc88f90fda255460c854d0aa2121c0778ae911360ebc8a586431059055e0308a5f0afe26ec1588bfe821b0184059c2b9148502960308a5f014a125c059810d02ca095c15c815684af029424b810d09aa29ac3e281311b85059626a8a6b0f8a04c427e829b1b86135403b8a6b0f8a04c42bf89cd17c2299424e8e6a82af1354052810d00ee0b940598a5f0f8a04c42bf8a431f321b3486c410d89aa297c2bf8a6b00c2029424b81570f8a04c40a4886114ba0b9453282f9138226ec4e28927173223e44ae82a70aa2184c2548a5b021a04e480789551a91055e3e2831310461192059c2b100c1029605280b30f8a2392059ca6b0f8a13540a4931e814b0874030408b807e0434078406194be29ac26a806100ee29742e180b3011602947408a5b14c616c453040a58116018426a807714ba13143e281311486029414589c0814b022c52f83d900c2055c26a807714ba13143e281311e8e02943ae8a6b14c2298c0b289471429029605989570fd1022e0598a5f07b201840ab875d14d6135403b8a5d0b8602940458a150b1a0acc4be40a582ae1b4426a80770b760292059ca5f07b201840ab86d109aa01dc0598257188a029212bca2d0f8a02cc71a83d9063e297c0308a6b09aa01dc52e85c302620acc72a85e514c6273c4ef89fb11ae0bf2059ca6100c2298c52f83d900c2095c53584d500ee29742e184c50f8a04c42bf863b064a0b14516889d01650c9631d8a5f00c2135403b8a5d0f8a04c43278a1484af055c368875d14d6135403b8a5d0f8a04c46228a6314c218ec2628a1502ca23347a341658c760d5c51689fb05ee06a449c8ca482af29ac26a807714ba170c3e281310afe052427289d109fa055c05c8a6508a60bdc2a5872703aa34a431187ed1a021bdc37a835913a60df41bf8ebd1ce63f420abc7c50b8613142bf8363064a019c415892b0fc22d8c33b8923174a194412b8359173225640b28aaa80c31afc1ec8a5f14d61f1426a81310afe01840a485df07f6125c52d81570986248419f90d9125e29743f68de70be90fee35f8f3307e23a2c38386970eee1a3a030c6bf0f8a01841f88c9711c9018635f867507b2297c53587c509aa04c42bf849707f618a4272833f14b629845328a5d05ca21bc37789c116b228546fc8b63091e018475b43fb94d613542bf85df14b629840ab84c3067e297438490bb0be90f661fd83d91f8e255a1ecc4d5080e0cfc52e84c507b21f1409886190dae205e14589ce8daf186452f8a6b09aa101c19f8a5d0b860fec1ec87c527761f1426a813114c2298c31d8c490c9f13142bf892b13bd18663e2899111c9101e1fd8a5f14d61f1426a813114861edc4e684072692170c52e8c8f00ed101e52f83fb14d63cb44e0892709aa1edc4e68959125e0b1436b857f092e394466b8407153228c21fdc3d90f8a13540988a6b14be3f1c1fd8077067e290c64784970c32177c50a46198afe205c26186191cb627a432789cc902f2a1c5188a831ca21bbc72646198afe186451d8911146d18668778e5087f7285452f8a6b14ba170c7e386d70f8a1354098857f174214ac4ef8a2d0c32296a1ecc95f102e1d740458a5f14d61f1426a81310afe277c5168a150bbe01dc474849707f6296a045c64714be29ac26a857f12ae022c52e84c50b8625cc491892711f227041ec4957858a0a3652f857f0519205e4af87c514be15fc4118f3317760a3624b8b8a82cb25540b24195809a065210dc21b051920462e18c291ca1149e293808514d645bc28b85bd010e351c3fa417d94d2205c29e8d2b0dae20445b5817c902329a429e8a5312ae34ac36b817d82fa2042529c8170a7a1ec469586d702f60c7a472c8231ef120f631d883c90c30cfc2e084e526c91c264978931174a273c38484e08c3f23946bf8d070d7e187a32fc3c30cbd1a4e31d88611a0511862308b3683d707ac03b408b8d962fd4045428d809a1d34349869107de0fac2358221851a088250dc3dd186d284e1da866a94170afc3598bc48e371c6c5504a0980e619b24fcc06100d22c0a3ffc8030ffe0e343a486aa934735fc1f885f715fd0c1600b90b282ab0c140aa49a18e4a30da0a7c017062e2edc0a7499795162a0c543829b10de29b2259d2250f3d104e1f784b70855055635681a9175d05360a6815501c10c0600b8311060200a489c83c904c6078470b8a5284c708b4131822e86030f4c259842c82a739dc209830102a6038245bc371116d26060d482f70592254c46486fb1949251e18d8c6292531cb457449178a42424c63885b692231bbc8068d8891bf33f43f748bb86fa3f823a2cdf310a1014e029826501aa0522346cd4f0d1a33c206dc3b9163102860b880a101b50bf617e8b368a233f146bf8b870d761d14288489f8042241221ac5331036307a040c081113d107e20f8434916f1c94393817f14d510a64c0860681ab012c13289290852035400c45afa40210a21fac6cf0b5e2fc41fa4897901a119a448c5fd2311223e18b923891131f5498b8af884df1f8c1378db08e37224454346d995221b6451b46ab860200e4969880281ab035421446a18b5a1c6c1e98f8489d713ac35589a089d7) (ReplayFast.packedGroup 6 0x8f486286e520d6041a023c1310a66021453587c5205a4c7c366835b008d055e0ff80b282931ff47424131800e296206fc03d05c102962f2818c80eb0edc375406182e2029c07040078f8a13540038085026229ac29e806112c6218c0a48971014a037c52e8077067e07ac5218075046227343db8a1480eb1c947588075042e156a06fc7c5000e14f4042806110c61354052814912e229ac7e3857501be250c0ab8007010a1f1426a80610d9614f44318149014a15d47e38a15098a258c17a89c1124e232c4ef832d00ce0af20abcb1926f1037e50a89df0aea296c6758a2c80c3001c10287c509aa001c042853d014a28543e284d5000e021429e80a500c24d1c06f8f7d13be29940338007010a29ac3e284d502624c7c5308c730dde06b472940df948607fc535406189aa001c042853d00c2081419f8a5d0aea29ac06f8a6505f227044988f7d000e021453584d50f8a2804639931e81bf001c0428a6b09aa0184102833f14ba299452d8a610ba208a44fd40a5979e1392030c00723720182039cb3b163101866478a6514c6001c0428c8c800f059453280070b7a01cc63a8156800f055c1598a4314be01cc0b28157058a01840268a5d0f7613142bf84d5000e02e4622821b0d36184425484ab014a3a645ac89c1137625b449388f909c2137c2a88571074603bc03582a710da21cc4ba88291072068432e40a582ae0c6c3778f3514c1001e5218a5f02ca037c030804d14ba1eec262857f0436184425484ab014a27044dd892711f2137c2a682a70f7613142bf89bb11f215344e0892709be0e8c2b887b50f7613142bf89bb11f21544077854d1382249c26f83a30612191c2bf87bb098a26ec47c854d1382249c26f83a3000e068412b40a594be12ac2538a4300e605940ab80df014a01840268a5d0f7615fc53187c920324e9c80b8a2d0ece1d8458388e90a561b2c9268019098227ec21583dd095d086e3dd84c512b625644938be1126a137c3e493a70a9a0eec376842f178501ce52d821d14be01840268a5d0f76037c0b28a6500e6086c530881f22ca27aa10dc58f02ad01ce10e8a5f00c2013452e80a501be059410d8a6504b61b2c03989691411087652f8061009a29743dd815702ca125c262857f0636150c79a93a714b627044e289271262257410e425b8f760a3412d89eb103e2aa2146ca37103e276a12dd16513d228143b186d8843b3fb42708613010e015c0b180dc84370acc0ab41958c22296c2538ce3103905960ab8061101e1fe46ce81950ffe05940af8c06832b01844078d9d014a317c39e880f11ee10142d44165901e36843ff86d10b522fdc25b878e82af28540ca8157014a018402684d50f8a059463685f90a5e0daa100c7550c0505960ca815701be0294030804d14ba1eec2628a5f0afe38d417a8165063e07dc10089c11c161f244ef892b0fc2299437a88a0840301840268a5d098a297c2bf84d5124e25ca0cac0df14c606545308061009a29742628a5f0afe299431d87bb15cd0656030815714be15fc0268a5d098a203c0268a5d0f76317c39e85bd1cf609dc2118801051e4d1c37686eb0fa210bc822415781be01840268a5d0f76131452f87c5092e055c05c819504361d7410e82011442459450f42018f7613142bf8201138226ec4e28927126223e44ae854d113a094e40e8b2b1da20bf2100c86f040108764cb85851199086e0ab8a6524de018209cc2f7027108063dd84c50afe08045d28be1126a2b1c26f8d81032615341d1889f078908063dd84c50afe24bc4ac820109c2249c4e08d7d1b023082100c57f12b224bc0348c2106ae0c4a0cac15701be01840b2cfc70329055e052828c827342bc31d8d11035224e444c879911362fe41f088af125e25dc4b788d112460f0412d871d23c6094a086cf790a560fc428987f71465037e03086bf0436029606f895101be01840868c2d00c2037c08682b1043a013409c920b014904e690782010a3504361588a5f0afe01841928a5f0afe27144ae849714b6184425380611382037c0268a5d098a249c26f83bb126220741ee806f2369037e16e8061009a29743dd84c514be15fc06f8497062a0594407810d02ae27044e189bb138a249c49888f912ba13842a8861314b62994254803f0272403c7ac892d13d627a43778dd282af04340b28061101e013452e87bb14be15fc9d3410d8562055c0b287a700c2013452e84c514be15fc192810d13810c9602682b917fd05960b2830f05ea018418a84d5009a1f1415c843882cb429c3d786cb0da2059218ac54302ad0c4e3dd84c50afe3d1c4e089bb138a249c47c895d09be15342549149054f0e8c487415782ae0ac414dc2b9268d055e030804d14ba1eec2628f471376226c0ab864700c2037c0268a5d1e8e27144ae8a5f092e15fc4e08931124e0a6c153876f05fa44cc4f142fd903a16d47fd42a794321b2c26d429b861e258a0abcc6b00c2013452e87bb01be125c2628a5f0afe3d1c4dd88f90aa215344e2895d138224c4493889b0b0a20747fd8ffd1da216d206fc061009a037c29581571086203c15c8c1f0149055e295815712e20596158816484af299453088d914c50596030804d14ba297c5328a6114c628544fd81a911b1029662580a481bf0c54632852f0156369c6d480de82af018471a830f06260652086c92709be)) (q (ReplayFast.packedGroup 6 0x297a0e7c0090dbe2c641f3817587920ee2085c4ef1c6211dc18a40d1848208f406891c700720d1c4584009879e0024085808905662c6437583b509de14ec87f901d02e900260858a5d011215a483a84ed039e00a4372826d15f23854441834914d216dc1598009203a0214375830b193629ac1c98a1482173b3c08581cf88ee11a4373410b81123b3c83a8029163246cc21089cb09ee13d429985b681130d0c159840705722c641a080890a420e5c1cd86eb076a0edc222909318e213d48ff8517039e4a64303861d26fd022658c834106720acc2038a5d06e2089c0698c95080a39fc53587bf0fe2273449a825b011215a43ea82d50dd10226069840514d60ae43df87f1139a24d44e788d711960e7c51683271fe63f0c09a883700ae06b452f8089142a0b2c166825505aa1bac392810b14b50b5621783fb0a99096e0a882d50a7605e2044c109026a20dc02b81ad14be395c1708a150ada0b2c82e82cd04aa214c41880970112278a113cb1906820acc2038a5d06e20ae453484530dd61ba4392839b0dda0e34535825b19a215a4113445394d22c641a082b3080e29741b8843f076a111494c8a6b04b613bc7188c710ad210bc52e87bb072628642f785d118263fba1c9c42f0f76011c4708b1314c2299452d86ef099617445e0425b857229ac53487bb064e14cc29d849704b60f643768a5f0dca15bc50a872514b60e4c085443994d210660408a1487372c341cd440781a2013415c839b1976471c6fe8b18880b202464a410b8b86132c3df907313a6246c2a6855112ba1ea4309861102163b642278fe487f7132c52d43e194d20994275854115521a9450243d99bbe297a0cac19514b50c0e3a68302878f2c7458f8b4f0dc50ebe2b58a5e872304c453441958ad641cc4e789d3124e24c44ae8ce7077606521c5c4ef115213da162c7a113522e640d181a913f60b1456f85e5179229aa162c9a9058a28bc44d42c593522e6426884d3105a29ac2e18bc90fda298c3988e8f148508fe6d8823e80870b144354001981a010c0008ec286db1e5c3298c7686c745241e1433b992a1f5419d435b8fc60cee47586e4843b1cf4405821d10010c967498c20863f39cc452431588d21b8a189c6870d1619041f1430984fe315a0e2c0c5038909e62558278847f089c11f42f9844e4c0a174c81307210b162678938857b3bac6ae808915d90a9e0168ca081f340fc07c428d8c7627943b2414f8a72053c9ee418d8a721b540c642878be2209a12bc6cf23390866419889483fb2a440268ab083070264170814b017901ae271864900d5030e3d089a90f72301422f8b0880db1ee43d089a911a62e6453789ab11922f8449c849321ca0b8c170806d13c6117c6a883c7017901b63d089b3110226ac46480670422249406181fd0305017e03682570d6a30fc0c888830e160f5c5d3919d0a7214dc92386810dda0a1c02f406d8d6a30fc38183d722861b6c10c405f80da46a420c93011fd6017c58c85e4850f1ad461f8703233a14dc036819108321d3457582e904322c6472f425780de064210cc1910d6a0f5c33783eb04ae086434a405f8ad2167473f8af500be1f2412dc9c11376235c5cc87f1177d064635a88db0321095e92383d70d6a30fc1b691430922492a0c8c6b507ae064211fc4ef09e60f4c988422b802e08ac14381e30072069c0504229936625740a488fa843715e410d415990122c52064c1590191017e5608a3f00be27c2064c44921aa13dc73083b3019200e20e8c79717c224d487181d0843b0e341c580390e921c145a6849b0dce0cec3ee421b8f7624f44e087fa830716242c388c9174a138c16682cb131e060c1ab8f1b10a5085e01682fb176508163aa8e7a83d7202413341c38d8e0f5c29884bf034210b40de8018834314c42d18ffe831b0c04082803882e301e45af4165963a3f0c3cd8fa8829326cc4ae89a917321d2a083c51f1ffd02060238063020e296c0408fc702c902060038a590a6e018c0238149145a47d40404165858a001c52c81490f8a47d46448a6b063e250c58c80ac8293001c52c91f50f8a14dc16285451f3202ca083c00714b2011c03191f50a6e297c23f81070166011c0038a590a6e018c8fa8a6314d6297c3e28c8905ea28b40408a2d08fe1ee47e389df012242bc0a489cf11ae24c46ae82e319da19fc2678aec8293001c52c8fc713be28b423f87b9188625543f68e0510b608fc530814917c2382c94892c08293024446a892f05c61a0c737410794d61ee43e282c5064e3e643398545139a3952040c04714c629ac05f8a430f7227ec031875d000e2964162810714c226041ab8080820f1b145e9408185ee29c2031ca63008e297c3e28a65020e29ac0268a5d0cae1eec0a4808114c2095c437863b0dde1a7486181ab034606a44e083bb13f6232c4988a5d0f761f1452f8657000e29644b88acd1f8e28b417a89df00c604f48b08a5b1e46245c226885282af16bc4b24149800e14dc52c4081800e020452c41078f8a001c52c80470fce070c98f40478f8a021453581310a66011c102931f0dfe055a023c08514d6298c09885330f7228b402389fb05ee041c3ae8b1714c226041ab8a70820f28b402389fb05ee298c0ea808514d604c429987b9058a1f1498f8ee703fe3404521837102920d6c15f8b191ff20f442d385a30ce2) (ReplayFast.packedGroup 6 0x214535861f263d011e0be87c5010a011c27e40d38a6605f416b805f0197011c50a40898012056a005c13d13bd0026005800902f9002e0058a690013001c0048a588017002419f8a5d0112036c53587bf05720afc005826501a6039408587e316fa03dc4e78b19021e2924065410f867e297453587bf0c6a298c44e863b00a7014c530410b80162c6458e843f1a6903de6e187ed14921c9458c81f1244503960698009067e297404480db14d61efc00582b304ce0b1c3ee8b7d069603943f68725078d039615c8a2d139e232c50a89fb14c20bdc4c440db901209dc4a282051005034e2de80db01a629aa06dc00916dd032e0f883f701e61e9c4a0408980120cfc52e8089018f0ebc52c408981b6002415982b9011229647e38b8a8113002c004833f0112031c4048a631dfa020a063c009067e297453587bf057228b43f4808901b60b9400582bf14b2296c53181871492031c49789cd0bea08c41ee87250195031e3df8ba51272339c1dd83a70c6629843848e9c8113036c004833f00160acc15c8a1504ca031c40487dd0696022206dc009067e16f473f80d39b1a20245bf408984ca031c404808914b1031e33a8a5d14d6034c3df8b51139a370a044c26505ca099c5328a61145a2e2c05c8a5b14be27ec09c81d505ee254c2198e490e7e1bcc0cd89591d75002e57c800b058e049c58f82650572031c36e8349052e251406d80e5006a128c250808881cb1b74004833f0eb610a46af40db80120cfc52e80c715f2002c1638127163e1b741a4894514d61efc1b8872516320e7c2b4870b05660ae41728e7f01b61fd44e789cd11ae24c47b189350aa2296c72b8ffd1d39036e19f82b304ca0ae406940c796320e7c00580090566099419f82b9018e036c06988011b1a0d0489d929881b7031c58c82b9057e2c7c004800b058e2df457c812701ca0acc132833f0d320edc3758241068205fc06d40c796320ae415f8b1f0012002c1638b7d15f2049c07282772446031a072c221244e0d22063c26500121c2c19f80e480170afc38580091632002c06380370215002e58c839f00120cfc40482b90e162c7c15982650dba043c214800b1abe0392005c2b900120cfc13282b310122c641cf810f0dba1f5415f8b1f15f2034c3a8803901ee0d240a8813500160fac35f8fc71281043e01a84a309421d3c04480d2818f1c2c15f8009018e090458c810b90120acc132833f0572036c07283f70195039652e8a6b16ce29743df8dc3139e296452e87bf098a0a2a06dc39f01a60fac06540d39cfe0b9452e8a6b0f7e28b418e8dc3035a273c49388d71262071c52d81290a0e3b545a240c780120cfc52e880914d61efc15c8a2d0faa1c2c57c8b1f057e0acc132846b08521bac21783b7018e0d2407280f7257600e41728e7f04e2155c49e8935126222744e68a6504621fc4530872d06fe296452d8a5f15d23ee4068c0971f79031e19f8a5d14d61efc15c8343018e00cc0a88af7026a002c18e80cb9c361a42063ca5d14d61efc612869901120c740bc800b02690226289851b0a5e32ba004cb1901b602241a380d30dd20ed4004907512f5002606d834701a61ba41da843f085e034415980e5018e0e2c52e80cb00121c942b485b7080a29ac73f87bf0aa642543f640c781b60d1c06986e9076a0acc29984f500ae031c87f40d381b60d1c06580090e4a0224376810b20ea11dc57c80d314d215a408780850bf629ac3f28d2881a7022406d8347021641d41598af908ee1bb406580090e4a015c87f84ed021e3a14069410f94d215a424b85b71a520b4a085c2b301b60f2427b84ef024622a206dc2bf0012022415c8b190566036c36e86db069209b474a8b1f02160f341e880290e4607240978b570e821ddc3bc877509e607d43d784171f91042e27b84ef025e22a206dcb190216036c24a83cd049600a206dc2bf0112002458c80d114ba042c159839f01961c9415c805721fe14ec063825b14d2125c0e787bb059608f43708029089a0f3406d84ef164e0f742b4810f0e7a1d345328081143e288434e8ad2821f0f743928a6b145a132c53487bb0f4a273c4e68d290c4624c444e893504b2298428685510c7e025c0878b0285970d243748b65076a13ba068c0d11609096e64a887d0fb236c411e8348839f032c52d40c78196002439280c701a7296c52e80d3010a46a453585d117da05f415982b9145a28540238167141627ec53082f71ae904a61718d1314b5042e29b81cf1631032e0658b190a42073a065cb19019600a41e6843f0215032e0948521019613bc125cb19076a4bc2065c0890a4204a40ba8361047a009c15c8b1925e22c1437883b70b6e145c2898659019618743d84175847a0d2458c92f1160a0edc125412980121b6c58c83c902170fa406d4009801208f458c810b0a4204a40ba8029039f0f24638417588ee11d2094c6e315c210fc6388028821700241a3833d16320acc04480d1048208f415c810b0dc62b8421f83b7088a00a401c8c710a6614ec05a835b02ea18040b0812d025213da0baca6910021e9c3488418821700241a38b190112034412082b9039e00e40ba83b30216034c0bf833b15f2180427b825b0252271a085cb1902ea0ecc085853709dd042e58c817507660024068823d0b4614dc085425b8a7621f20bac0090dbe05d458c4227a25e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c3528a6901aa298423088b70d25001e0288009148601040268a5d0f8614ac0058a1514b218d44fd800714d220241578f791e66021434d8a6314c21bb431d8b5a80a3022402087e70582002c534810d00c62852020c00b008a00245218f9900a20224022804080a3012c00480450016290c7cc8999010201dc028805306d50206025800b008a00245218a2d14d63e644cc81ad0f8217944f7405181120024532804b14d6290c3e085e5008e01dc52e85c314c62964393863b098a45b2025c00b008a002452180810a5625c47cc804b000e0144534404b94b2012c53180810a423e6c1fb80f305de145a025ca5923f6002c0258675015a00245348a430f7a02240408521008e011493f804d14ba15bc0648a61196a18ec34e90c307762c2a064c081008a1c7c123840d1a3102b6044804502ad012e040804b017601460288081815a032c4898fc7010102b605680450012290c065807714ba1f0c17280c90112011c0698a6b1cfe29649b58a630ad6273c44e863b1cd6296a069c0ad0196036c06f80d31265037e0048a43015a032c03b8a5d0f860b94064804514c6277c52c80c714c218ec49540db8012290c03b8a5d0f86002c06d8a6314c218ec33240db94b2001c534880900ee011413340cb815a04c453480cb101229ac0048a430112002c066c06f26c5032e05686bf214e0024521800b011204c45349363021503260058a14815b47ec05680c91d6a020600580450012290c50a8081019629a2064c0ad001600245218c4b14b6267c5318a1513f6020453480bb009a297440484cb1b76298431d81a90f323cac4688ce8815b02b405dc009148601140058f98815b022400580091486254474f8191189620245348a6514c23f9c50a408981121ae4056880f0d1902b60048a43001601147cc826514d2001c52c91fb14d600241328a69015a002c02280091486125c50a80cd1d010226132807994d21064005c00b14b20324005807714ba036c03c82b10722022405d8bbb00ee0e443e283e114ba02ec26282650012290c51687c301be03b42de8ce114c6298441e89fa81db298c072c4c5008e15ac0048a43145a1f0c47f893d12b615342a8861114ca12a422780ed14c218ec44c8bf9167e0efc149841e81bf00245218a5d0f86011c53585e50b86205c3f840bb898a011c2b58009148628b43e1880914d617942e189ad10221fc42d989cf13a6249c46b895d09c2137c2b98eeb011e12a406f80bb074e2bb44f540db8192002c03b807905620e440448a2d14ba011c022800914860bd452c84c10ad613145e88bbb101229ac73f89ad14c21c2431d930c811300244eb400b8562032403c8b2f01ca36ec0058079165e130407280c9008a0024521826508ce202453585e50f8202248cf400b808e00245218a690f7a036c0268a5d23ea15bc52d800b13824e9a005ca2d0016011a06dc045092e002452187bd01b5039629b8079056203769228dd707d220bc5ba40db94d600242f284c101b5022667f808881b72fbc044407981ea01e444980d390120e4203cc5bb1f8e0ac418d807918c60114411889280f300242f28a2d019201e45218a6b0f82011418d804704ca03d4532919f00ee273c4e98a5d05ca39fc493895d135a036c2c2856b136a3374309808700ae058c2a180dc80f300245218a6b0f82011418d80c9008e343c29782b101a6208c53280f500ee29742e18e55139a24d403c8af901b615ac262854d085e129437184a31bad036e49b8a7480f3008c03c8c9281931d5c06480db0529032652d80c90722002407286b3030103960648a5901921afc27d875701ca2974172804708fe15ac53080f7212e1ebc4048a6b05621c2450040f781ca297435f84fb01920b9407b810b860629aa07bc0470ad61afc23f84fb0e1206546f3850481cb1d5c0268a6b008e11fc0048a4305623a044e7893109f60324023847f1621032606d80e5009a01140048757056a4914064859b10463a7a064c449183a0322072c0db01ca0c640c840e5856228b452e80090eae011c52180e508ce20245358c790016273a072c2b1145a00245218a5d0f861d5c0238a690ade4e9c4e0800b9262002a06dc265033a29a2069c04504ca14ac5b440cd805a2732065c8091f310216022800913f901464048bea808f297c022c17d000e29640048a43010a29ac299804511c2206c36987ad0f620bd40238435063617948dc808911ae273c74085bd00a21f92044c009148628b483c8eeb1e9e296a023c04502fa238406540458a660024521817d0f7a02145358089008a2cbc02386ff223a28b42f281ad14b62f1c1038a14808f02240228b2f0a660024521817d0f7a021402391fb1d921b0451685e505ea296c1f88c2b0e4a149a022c17d0f8a02145358533011201143e9909b263d01160448533010a29ac0be80091486011402391fb1d92059c51685e505ea034c0b3853320a6164480e80cd07fd01160448533010a29ac0be800914861bfc88e8a2d0bca06b402280d394ba3fbc4e789cd11ae081c59c89d8808b16440228ab4811305f43e2808514d6034c04482f501b50226069817d0f8a0214535808901b7266c98f40898112034c2998009148605f43de808514d60c3c18d8a2d01b6296c4ef903111aa235c5f089cf274e18ac740856914ba16f445640db8112425c069817d0f8a) (q (ReplayFast.packedGroup 6 0x21c0538039096e002448c89b30762005c0da8e1707ce0d12004c49714b63d6400480d2826b005c131822f087a125c52d8a6524363db4567803705a226a40438c5b1eb2142c52c83dd0a7211b2098c1e905e63e6c1fb922316aa146a096c3331a49014e2b38a5c801f3a24003800f15be298a007c0530cea001c18389df1d120bd453580450a722964261800f14c218ec66789ab27e202ca007c6c9207a0f543648fa9036a40f4053829d02da0f2c0078dec808b1b540828017025a297c21e804514b6054c24b8a61199e26a44d98c5b12ba034c25384b70c2e00e40b180a7255e05340b040d3802e1b54069842b006a0f7469e83aa825b1b54082801700c212fc71288190072128482b40758156199c4e4904905a20a3c14b80751f35018e36a81051026018a027c04f232104a63e087f0800f001c9504127800e0cba071c00701c5012600380488247001c734410f800e2092086c0070645042e0038a3c81ff001c41040f7800e2b02079c007104d03b60038a8881cb001c5124089800e2b22015c00700a600ac53340538e0a33544058c5500a6087439e813323da0da2029c70510161cf43ee9087062a21a2015c089009a1d7403c802b00a62984534865701ca03b453182b9000e1a7c31d804d14ba1f9c5168f5d17ce349c3cf835906ae1be44d589b11352213c4298939167e234c4c38f2303b223d461a848b1c0e1cda076c73d005639741f58b1881cb1fa4015405380a6297a015c0e50eba0224029802b14c6013452f865714d201e439e8a5d0d361a441ee8991092e296c265901b19e6074449740e58eba0224029802b14c6013452f8657148629a452e879d13562f845ff8b8f14d20d4c026805314be195c0448a6100f21cf452e89ab13522f846ef86ed0df2020c372842f21560b7406f8797056a01749228c6f07ee488c35e937503e1037e49a8aa70aaa24e431e80e88057013452f865714d2298403c869f0056107431a80df17ce42ac9a340df8d3e18ec51680df13be0c1c8558a1481bf013452e805d278a3462015ca610d3e18ec03c804d14ba1f9c08f807914c218ec34f8a4300ba13ec52f865714d2134426982dd0d3e2f94667835506a626ac4d889a917c22cfc4698ddf0df2213c5838875130e20a40ec88f5186a122c39b924d0056381c17391f70139017622c8a5a80a7001c044873d009a2974174881318ce0adc03c8053100a2fa45318a6714c2296c31d84cb127226ac25f881527263e8a029c24f00a6204c174873d00ba035453140db8c7a18fc0cf40d5809a353c0af85f1184a0a3c89f8aef076e11aa029c00714ce1cf44098c6714b61cf404482e910260dc45a5879118ce013452e84cb097e01e433a8a2d14c218ec49c88d51356014c29f80d32726127a069c6d50739032e36a80170a7e42c2064c00723f2299a044c0c910261cf438186e30112013492484b91de2032c93b8039071a4722065c77f0e7a1c0c371804d1de2126c90c40c98e06355c39e80cb011203241a088068193032c10e804d09d21f9c06485dd00f202b439e87030dc610bc52e85bd09361534778893d191640f2065c73d0e061b8c02680890d8e1c0c3368a952079032639e80890192201c1a0873d0192201c93b87030112419480440c98e061cf4371804d0bfa3bc43bf40bb8ade297a056c00714cd022638190a4810b1e4c343868511ea076c4354081800e33c41438dda80f305040268ef914d101de120838501fd018e00b86d50622013425f853f0be2018431b862f085a04b4239818d0b71014e00381b314cd00560038a6b1dce298c5338a691c6e273c41f8ad08017001c34d8a670d4e27ec082801706e214fc29685390072002c521838914d612dc24b8a5b14b21a6c02983dd0cf6109c3f983bb139e249c6f787150029014e53589af0446297200ac69b07ba19ec21387f307760f544e78b1d124e1f8c2b48ce68017001c2c78a150d36041429f8a5f0a72296453383270732002c00a903914d101460038a670d3601bc53186a314ca012e81e804787963e6a022c01700de10f408280450096078402383ab01c200d40b690b1097a0a72023c0a7008d012e00b822d05e62f740da80478072373470b4045820a005c9578039075612dc89c82f108560ecc11681b51c2d010629c919c8017001c52f8e891eba013452e806f14c61a7c530843d14b6132c00586a3135626a45328c5b002a406c53486790f7624e2005c0071eba3a240378a630d3e29840268a5f159e299400a8a690cae002a00ac80b22d5002e0038f5d009a297452f8e89087a296c14d84cb0f761f344e08931203619e444e40098a722962003c00914860114023800b009628b4003804103ee285452d849700a206b44ef8091002a29645e5864514d6013452e88091fda29a4016892e802b024449d88c700ce15f41a6834f002a07ea028cfc7008302ec028804100be01040048a430112002c003804b14ca28b450a89fb14c20bdc4dc815914d10106531800b0cea10e40258a2d0cea0024521804d14ba1f0c00380450f8a202402088f707c21aac313872514b627ec53084cb10790146029805114c5014e0988a690176001c025815880a302ec0268a5d000e012c04480470cea01e40208a5b14b211fc0724041809a01140f54007991e012c516805113f6002c50a82f701122994003852b14c6) (ReplayFast.packedGroup 6 0x8b60c8822c848f06b4007423b9b8a007a0a0c179001d025639386a3159e2e5c08f8d251362131c26184c90912173c59f814080d720747ac84c30812217c17d809710e2242c04a806a8473132c3df907312aa27cc84f8fd716f1045608a825910a508ce0c689f480831b3c0204231832a003a115c5250d9e368c28b8dd92549088e0f281ea832306440cd8028843b1adc3a381e705521a543c583fd0cd5081e8f387dd038e2c720f8c56909bd070628f83d71f1e43b463881c108de009c10341c59e2e145428181c482ff06d40bf803883af14e460841c39e46214a0d8cf4b010103563a6880d245e035467841a1844207c437286eb001a1c4424d81f482830f8c484890d105a075c41d412d8242147c15f8b1d047e1c4c1ad40a79122147c8c2823f100e1c4c9978e7a8137026c09688b51aad026e0e181a10e3221ea03ac51d0a262c647fc83b70416168a031c53104ad018633586710d9e258202acff10909014604c82fe809b1db422d877080931f5c1f78017097e2d24155822b04d606c43c581a70142487a022ca150012001c744830713be013400480071d12029c5318a15060e277c024806105ea13ec36a80170fae14fc25f842d216212841f38e59008a41841dd806314d6015402880750282168c48a407594b2172c34440518a7e005c216809b02162964014881d07aa014202ac9df0fae126425084bf0a7e005c36a842d0ba2026c52c810b098600a403a83d500a9042e0b9819b0c61026e29f8141031a245203ac9df0a7e01843ce89a918b61424043809b02e6398a030c3dd0fad013603a8a5a8093285418389df1d12001c053800905ea0134024806114b6412433340618a7e005c030803914c629943518223077608c408583d714b235142788c768217042c10e8a6a821717c43a9810a846313ec5318a650d461e543cb84cb02be0634116c1ad030e003a111c4fb096a298c53286a3084a10b425083e71cb21b3c530863b02161e54265815f031a13ba085ca6314c218ec532821d14d6482c0858a4314d2084c37789bb223d08765318a6114ca1a8c5ca8948809b001c0048a15060e277c74480a714c629941ee804c8427267c44d404d9392296c29f86a305723e6c521804d133e298431d815f049a16942b4818d14d2132c573415f94b62964261811e81b71e5c06d40cf8b7e057a00fc0cf0549006e00d801e81bb147c06e40b7816e053a105c02319b5081e2a385b683f7151c30341f58a8e112a0f9c56514b907ae2b08a5c83cb4b2452e41e19f9a29720e8c44314b9073e2d08a5c81fb03f452e4101820229720e4c59b14b9071e2cf8a5c836b17dc52e41b38bce29720d6c5e314b906762f08a5c8337165c52e41958b2a29720c8c59314b906362c88a5c830f111c52e417f8be629720bec44914b905e62208a5c82ef1f1403c8e0a82db1f1403c87cc82cf1f1403c8ae482bf15ac17e415b8f7628d20acc19b0865055e296837482a70bec53740dd81ea03720a8c0991a4505364d18f12828314e418040f7a05603da076ce9b01d90166298805882731b2414e40b78a7e02da09ad04907e504c635d8412825b14e41de4035862200d2090c5ad0415042e4068238820b1c3408540e5805629aa06cd14101c9034e76980f68167476407b404f98a201e2026c3cb042501260038e89142a0c1c4ef800900ea296c0f2853f002e029c53182f50572290c0248a6b009a29741c7870f03e6132c1798a690b7a021c119892f0a1901267cd8a5b03ca2994351804f00920f2417993c314b101261b88289045e01243678a5d09b22982027c2b91486267c52d81e514ca1a8c77380b314b235145cb8d25010e18ec2e882f314c2013c52e40b384ae13bc2d2931e814f3a24037800680133a24003800900de298a01ac0ab0261003e2af8a5c8017158c52e40098cea285418389df14be3a24003843d14b6125c004869b00921b543678a5d14ca2984265879d135626a44d9896b174a316c4ae85590a0e021c005853901362cb4126400b94be2964063832480133a240038a15060e277c21e82f50016072c0f281e1001e021c05380391c2e0f9c24b8a5b002e19d452f8035096e109c00483cb00a324643d58a60806b299456789b113522cfc62d80b31fda2612007c00b039628547448007060e277c21e849714b6005c52f82f5001e00d41d5853914b201445328acf13622cfc0598a6b009a2974063823a80a3003c50a8e89000e12dc18389df087a296c00b849700a2333c0258a6080a30bd401a83ab0a72296426189ab13522e9462d881d07ba109c1dd8ce709c615a4063805714ba03640bb81211161003e0058e89000e079401c81cb142a0c1c4ef843d092e296c0078a650d462b3c4d88b3f00a202cc535804d14ba132c15c8a4312fe267c7538a608167299435186751dce04b2028ca1501662b3a007ce89000e285418389df087a296c0078051016702cc4d54051999e1e740288a60816729a40038047805a02ca005ca151d12001c18389df087a125c52d82f5026a041406982f306e2002c8c2803914d6003c1c3807914d20a9c521400b85ea001c7448a15060e277c06982f3026a005c21e849714b600d425b83ab0a7204e4005879d14b2130c4d48c5b0a0a0f7402384268273285418389df05ea3a2400b822d04c6440a069c135020a005c116843d0cea))) (q (ReplayFast.packedGroup 6 0x296c24b8a43099621244cf80b081c326ac464805f14c604fc1668a5b00ae102a06cc7851a9a1c546d8826910f502fe24c9240814f3554893408780b2008c0048025142a29ac0438a43017e0f5c1fa8edf0419021e01180250e42043c38a8d5680bb2ec416040438576147c05382051d662c32012c0ad14c2009402c80230012021c021897901c2290c531899f0d3e18ec3cf805d13622cfc15d851f01b2029c1f4820081c3009402c80230012021c02189791486298c4cf869f0c761e7c02e89b1167e497406cc9790242147c44880d903ea08fc389829526721454831803881b322444bc812103ea147c0cb81030dd60f744d0402594c2010c3a68059004600240438a1512f200940f687a1135626a4464893518b6290c52d8a5f092e267c265901b08c624e41ee863d04c24b2c21789fb0163155c2a68f070ada03a2012c04300b2021c4bc925d0162132c0128cad170e296a058c059010e010c92e80b1004a32b45c340b180b2021c021925d0cea008c00489790f4226ac4d489b3126a316c4ae8a5f004a00ec5218a5b092e267c1098aa720363fb42b8863d1f7a02c44848dad07c900963a68979032e49ec8d986eb004a12640fa40878086021c28f8c95025a1fdc1018512810f02b40438a5a8173068c868408794c20ae40218cb102d2022402c802300121e844d588c903421e4c0b189a918b625e426580b90a0a285452f8fed136625744d88b3f12d60c9c3e28087109628b40d1829302a1021e64a84cb0a0a0f747f680870c1e14e444480d91e4234542b48db10fb2038450341a194c2010c0b4802300b200243d089ab0172297c4bc89a918b63fb42658505057225e42658935127218ec51c930d012e14e47688b7701b105a6011805900121e844d48c5b008625e426580b90a0a0f740b44163808632c453240e1833231fc308823d002e058c253826f01c2089421541698ed225e40b482b90e9a44fc65f81a082d3376c58c828f088a4a6205cc023092d02c609d8a5b058628b405c8097043205a2021ca6b015a010c02c80230012075c0e48b67142a29845218f990162273c41f879f197a1a7c15240b194be1efc28f87ed1caa1c9400c8a631dce1a7c31d82c5096500665c38d7f07e23e7c0588cd9197e07ec95280191c89072602193b90536075c02c80230012010c0e489cf107e1e7c50a8a61148632f434f8f99054b277c21d8a62839316f40e48f8f07923e6c72a429b83ae072428f84f3008601640f5929f0a0640720ebc0590046002402187a1135626a45cc8c5b03ae1efc15b82c114c2297c1418a4314b60dec80d84cb1fae24e442f863b12163a5a0ebc0432772016401180090f4226ac464804313522e640e48497142a1fc472a8a6103ae298c0b7863b0e0a1f8c1a58c431486296c7478213059242bc26781a31059075e7cd807b82fa0a3a021ca6b015a016401180091762075c14d85c30086147c3df802300b21fb4392833b00f60a9214dc02314bd010e02181d68007000c1d48e908087008c02c80090f4226a45cc82b70f7e0b041418c5b1356298452d84cb1bfe0a6c2318c050062262c64a810f0eba1cd431d804283af008c153407b8a72075c2798b1d00f60aba153c1c9192a043c38287e303ca2c72126c03703f507960bc81f3034f079408091de8047008c2d28531049904be8398a5a820f091c7f787bf173a2a12011c0ad0b4a008c82f86ed21a6035457c870b025e298c5309081077613da052c7c31485008e2d280230a6a029440c84bf0c7205cc60a87da814b02b4011853500b2001c2d28783014a036429a85a500b226fc0eb84ef00ae01ec01483c91fe609a40d3834b1b2e051434d8089060a039a06ccc9503ae22248f440a580b2285203fc72517624ae2011c5a50a62008c40c84bf096218e409583ac804702b429880590b4a01fc89e81070046179406c89cf014a29aa06cc8d7107e4a5c06c8105011240cc9f340a5a57225f42de8d7f1dcd01fe53580591f9e26a403f8b990a62169405282a589e6008e011812f06c244a411f40239fe60afc011823e80ff2e6429885a500b213bc42683c9203a07ac2de8b1912fa29aa02cc07f10d216b415382b100b1091e55f8fef150d016603f8869015a0a9402c8979048e0484161ca2d14be1e8467782c2848f225c02cc07f10d20d7c05682a508ce016408781210d4205e42f282470f41016603f836706ca016203fc0f5056201fa09ec9dd027a291a03fc07f0b4a072405680dd0596316c52f82c314590b4e34f8a6280ff3fcc03f8fd909ed0b465c98662859726a47e742c1a0e61fb42e18a80855f1f7c15787e2848f26a45cc82b714d507460e88246856f2f247f78a80854f01f415342b59cf648348ad8806854b0ac415242af982a043a153c3d309f10a96064829d22ce02da14ed39301590a6e0a590e8852f1efc2e18b9a852b17fc73d88910a3e4ce41029307047d0a3e1e4914283cb03f41448e6503c90a2e576885f22f221e404e428982fa1b8a0edc37d0e66076c46f4287805a45ea138c5810afa23b2116c2410eaa1b920f7c8bb03dd003e9a080390366003a105c187041608b2136c02f0bb509ae397892884cf22ec70289290fd9099645d8e050fda1cb46a4425b84b61b8a131c6e30842096e0bc802884af2e6464e8db315d1093e39782a0849713143ce856b196d) (q (ReplayFast.packedGroup 6 0x26c44ca8f4d136625744d48b99135623245d2896b092e296c3f690b911fa1ecc749884b03560c7a035ca2d0086002c5328a610d521e744d9895d1352234c5cc89ab174a043c535872500d601cc50a80ab004629647288a4301621efc2b580270ede099430940b18efa03840e782c6815716f43f58acb27cd01ce005810f14d6013c15980610b863952035ca65001629ac397872d0086008c52c8a610d521e744d9895d1352316c5cc89ab11922e944b586750f8a125c52d8e5109861ecc7a48fb920f6290c1a8885b012e0acc0358a151d26212c24189e680c3421c0e781c72341016634d8c3101cd010e0058a5e804b479c10381cf17e1002e0568a6b001600dc01291631032010c8468a6114c6290c022863b1f4626ac9f884c50986065452d819d1f7d00963828819004a06543ed4027898a15dc8d74025a2c61c1440c908d17061f6c0138dab004a36ba021c00b0e0a1cec3728027903231540a19050804b09a45cf86e90dfa07d200ec00713522e6446992b9181a296452d80b11459006e95881ea801f04040d981ea801702b400d802500160ac49b3400b804a006c007800b0d9e0ac4385812d1f5208ac00e89b707d20fb46d581f4804b006c007800b0bca00940138043218e01645208ab925ca283a02cc007277228545ce8c5c8087009c003801b0016003c012870b0a4a008c3678da3003a3ea442e866b069636ac3ec82d903320f2c844812b0086048c02c8a2d00c22b6435189a9168e2e6479c8a2880c329d4510818913d5016653b8a23031227b2021c017110d009e005800f003600942f281810d9e0a745358a6527722e7453140258e16149474586b507e20de43a78fa9167603441ea81f5136d006e007800b00360acc012906b004e0ae41cd4027804e1c2c29280431f8636bc2d5817480872c741ea82bf06e500763f1879b0cd9003e056801d001e0ac4022400f815a003c53540278e161b3c6e38164801f002c00793b9004e010c3d089a9173224fc0b740438e161ad41408fa907aa0f2c4db8b0f03e9009e007800b0e16065402c8027069621a43d089ab11922854521936305921b3c433403780462962007c00b001e0acc01287250f4226a45cc812e803b002c00e80070b1e0a7200ec01d0159009e25d83d5039100765358bb1003a4ee41ca85e500161c2c95c8e550e4a16f437186e5004e041c35a8fa91c32284c832803703e9009e38586e50dc6065402c8179030e097c4348029024201840958125260e063c0b08fa9016a104420a810a803b007453540258e161df43728daf00c2162c7e1401d8036002c00787bf0306299200dc00b0e164ddc140400b815a002c01385250046006c52c8a6b14c20074066802514c618ec26287bf023d0076022802314b203249c98e1f08762be45318ee702c60acc31d87bf098a3afc95c401b94ca002c013852509f6182c011879f135626c44d4896b132a2cfc5cc8a5914d6298403982dd019a298c773863b129230cc00d83dd01b2290c9dc903f26d61fbc4f285bd06f6146443280d70156007402189de81b31e7c4d48b99064e03643df84370fde1fb40a5830880e72984535802314b2002c013879f13522e644d58a65145a065c5798a4301b21efc21b84c511761fbc3f6814b15d201cc7528a6280e729ac06c87bf004629644648073056627ec50a81a902a2075a0cbca2d14c229ac0118a590016009c3cf89a911a62e644d588c914ca1c9477381a107e2040c4fd8c810442290c37280d905661bb43df8a15137a06a44c6826b02a31c747de40d1833a144a012c19d004a14540be901e819b033406887512091040e1f8869881a303348148758819b0fc47fb8196804f149434d808907e217a2005ca6b015a002c9dc8023004e29945308a430d521e744d48b9925720334531863b02bd033615880cc804f2984392800b2772008c52c8a6514b6290c77384c30e4e1cb439786a90f3a26a45cc8c5b13e609ac41d890d020606540a88a2d01a201149c980c91c3e009a0a8cc2705624d8a081c79d1352316c52d8dff1d2e057a068c79d1352234c52d8eeb01a2057a013caf901c2009c121400b801602b2026c04d0205035e574885b160e143c1e08d8680170c9c30580230f8a29645328a6114b61aa4261879d135626c44d4896b174a232459f8b9918b60544839800b0566298c0228a150c7615645c48ae303da212c06b87cf0346252c46e41ed89861fbc4f9830d061105460118a5914ca1aa43ce89a918b62e6426183271dce1cb4397800b0f7e17447f789f302a2315a0ebc4c5127107260bc847883430fc49918197a0922bc2039c5250d8601ca0c1ca5b1652298a06cc1690049002e0ca80d9001606cc0d6803904821bac0b4c17d1631058e0ca802502f2090a0a8c4c306a104b6012817d1f35002e3a8874f001606cc01c41218e160a2407081e103d5040e785877080171d443a780390202002c0bc86db23d102f62628eac8133176404c80bc81c32be412d40d9832a08c40be82bf0445003e385820b032a01640078179163902c60c18e071965021e7de811e80b306543f14043898a174c77185770ed500960ce8230804702b4012802300b200240438979142a297c1eb805f01b2298c5328ad90d4626ac4d888c9126a2cfc3858835190a2534030842f033227ec37287251fd2038451680430572) (ReplayFast.packedGroup 6 0x8c01580890f4626ac4d88b3f08f6029401991fd18ce0e6c3928b3d1272131457b8a73143629d2019c0890f4617744d58b3d127100a606a800a804b02b4158800b004a191c4bc802b0e1600a401b84c5006a0acc0c0869b0f3a26ac4d88935132a00f42b5824b1ab60eec5e1842f14ca49141cf83b714861f0c2a68555127216f401f80c500660ad43928fad1d96190c531403d8016009443f8a5e806b002c4bc8037098a0094385887f0c8e0acc0c0869b0f3a26ac4d489b3126a316c4ae8a5f0ad6092c6ad83bb178610bc52d901b1fda3fec2df8c7f074204ec01e84570a9a153c08983c50f8603c4446890480531d3413986e504424462012c2b114c20acc012800b005625e4011802914b2131452f8a6514861aa43e1879d1ab6092c08f89ab136226a41e0863b0ca624d44208c5b14c61d3401a923d07e2040c361826103960a744fd842f041e0a7c06f4035898a125c02a8a5a8053002c01289790046031a012c00b101a05ea005c0ad001629aa00ec56b0069002e011800b004a007401480090f421d7452f8a59018e00d2014c0ad14d600a400e80250eba002c0118a5914be031c01a879d0d36010c53082b30301010e57d8fdd14c62b7c4fd40358b8613143df89ab135226cc0a48ba5126a2e648a5895d0116137c2a6895504120e8c20f4029815a29ac0148007003a00943ae800b00461efc52c8a5f018e28b450a84c50b863dcc3d08a11135626a40a48939009e452c32186411db500a60568a6b005200743df803500160c9c9d781810d362d9c9314035803a00940058023006a00a405693af14d61f0c52c84c514be298451685c300d6498c32589ac806b02b453580070eba2d9c3df87a1135229645308a5f098a2bec2b58149229500a61598a42803b009400e802905721c147cd828902fa1d0437489b7166a3ea43bd8b82805302b4012801d0052010c382800b0012290c7cc86c91b463ea4335867d037a0f2c09c81e1006a16f45358a111459010e3638180803b00740564029804a1c1402180250e0a069c03080292322303a014cb1d069208f401487e280c31c140d380aa803b00940058023003a0ae452c8a6b14be298452187c100c2298c66789a9173230642ae82b1001202c450a406195be0ac47cc4043838e079201ac03503d600a60e78028803b29ac0058023013e00243d089a91732234c00e80430bca296452f8a61145a290c531863b05be084c3e08c192242474a021c01d0046002c04f80090f4226a44698b99135623245d2896b004a1d743e2832714b2297c5308a2d142a298c34f91d100860df41bf80b10f2a212c3e791e303460182058c63b0d3e1e844d48b991356448438b811f1f662ba2021d1d10d3e0c9c3ae87c500860b7c3ca87cf03b2478c030cf27119e472c13884dc80871c143f787f10e4a16f414491130446073c131401d8046002c04f80090f4226a462d88d3173200943ae8675016229642f280611caa00742de8a2d0086290a030c75d14be1f0451580611322291a058c0250e0a1cec1448b18813f002c011809f056629642f28a5f14c228b45218a630d3e333c31d87c103b6498c08f89a90b9a17242e784c70992234c8e9828b23ee44c204fc0250e0a1cec04ac2892489022e2be8846809f13145d2804e80d713145e4856b19f1018626185c901321fcc04f8fd71c0e0b3c659404f926a1384045816a808726a44698acb1dd5009601280ac806b071c0a040258016043c535803501d62174004869b00861c9452f8a15052e00945218aa322f9010e38587db170604cc37286e304be36da01ac0350016043c53580230f8a022452c8a5f14ca29847738a630f3a2bec4d589b1135201844b58ba51192265459f8b9900122854619855900862e6c9b587f30f2a212c13f91e30c0a068c0d488a711860a840ee877106fe39ca021c79d135625ac2ac89b1167e30cc4ca88c9174a18ec2e685cf012a1e543e0884b23c6068c06b88cf04ea4d3a01ac00b021e00d435a885c806b010c005810f14d61f145328a610d521e744d589a912d623245cc806b009e35c40308009142a02d401a87ed0f82212c0d481f913f500d60058a6b0046010c5328a610d52013c6b887c500d6043c0308009142a02d42de85cd006a290c05887510e9e27dc7e040358d521e744d48b99207e00d205ac6a90f3a26a45cc89ab119225ac24b87ed0f82212c0d4807380de27ea027c06b05ba010c005802314b2299453086a90f3a26a45cc810f14d61c94396872f00e6013c0048035148602c43df856b04522f2201aca1514b21e744d48b99135623243e08c1922fa3d1438b80351ede06ac196404f94ca002c535872d0086008c52c8a610d521e744d48b99135624d40879087009e0acc03085691486170c2628bc902d615346ad8e8f154e03bc1d1882c80e729940058a6b0e5e1cb4392806b05ba010c0118a5914c21aa43ce89b312ba26a462d8b99136221044d588c9174a25ac33a810f0f8a125c52d84c3103a41ec1ee8699039607a44fd807300124d8c50a8e930352212c10789f3053e2c22039c4c30f3a26cc4ae89a918b62e64843804f00c215a44f9824b07f21022035c0430016008c52c8a6514c21aa43ce89a91732043c53587c5145a01ac6b88dbd00c2290c0048a1500e602c43a8874f007205fc08080ab82d2014a039c6a90f3a)))) (q (q (ReplayFast.packedGroup 6 0x11f43e589fb1b4a1caa04cc6ed007f1cec04c86e4806f013c9488da51405004602787a113562f843e58d89023a11f44d9895d1352316c5cc896b006e1ab44ff8a0300224a444278907007e19843cb863d213d00fe02781a30c9a327c49c4037809e1e844d58be10f96362408e847d12d600dc4ff81a91b4a227c6e04037809e1e844d58be10f96362408e847d136625744d48c5b11a62e644b5801105a23d0c32d81a314061e5c31e9291185e38744f9819f050623c2008c11d08ba1cac42985c91202306c1b14005800a039455f40058f42002c0298005135626a44d98be112ba299435e801101fe0f64376873b0f0e129c1134011806a004433a8a5b009e316c5cc84cb0ba241cc60289f312aa32ca001c0030471004635e8531097e2d245bd809d034100165308a6b142a00d404f8011014a19d426a89fb009e349c2bd879f135625ac2bc8be108fa214c4808857118a22ac4278b071352234c5cc89b1108224d446481a9131a0014473879712ea26f41668ae9007e174c7018b9a8023002c04f8a15157a02cc506925101ee1e7c16887970c7e18f44d583bb02aa24d488580370016015c059879f13522e644d588e3141a00440534037809e002c22e84510a9a17444c88a8a8023002c02780b30f3e26a44698b99136221045068675006a0d341288a55042a004401b8aa50b860ae451f89bd199a452a01bc00b006e2af2053c04f0232215c42788bf11de20a41ae803f0b320cdc3f7827d0469027e50a803509aa014c04f80a58d5a27ea04fc675009e1bec37c879f13562f8450b88531202215c46288ab1352234c5cc89b1108225ac4fd800502a6013c37d879f13562f8450b86f910ae23141518853120222ac58389a911a62e644d8884112d606a4002820f168e26f40e687c715d23c8c2e9914a800b06a447382a3041e077c002863f0cbd00de35d84bf006d012629884bf0d7a005c024842d07a64afa04ecb8720c6487a04cc4bf0d760a4204bc11d0cba097412a8248806b00d40564043809e1314021404d84fe0c4a01aca59006a298201ec00b083500d601a8a1500a600f43548a64807b011401e402f809e00bc84e804c810b013c146406b809e1e7c4d48b9921ba26ac5f08df51362265404c8c9d010a216c128891d12cd00f63d089ab174a2324810803d009e01ac3d0403d8f2e18fc31e82ed007900d601a80ac80d3013c1ac858900d219da014c04f0212285c1ac8e15033a2f9c0d38028806b00d452c4021899a133c0104091809e0d645f3811b02890086010884f120a20a41e180b8811f013c175408b81fa38540d34035806a2982043c19d0a4a12fc00dc01b0c6100d650a8045006a014c169808680d726ac38b806a810f013c3cf89ab0e2e298c31d806b809e1e744d58be108fa25ac4ea8983109e3bec08f405580d61e7201ac0ad0056296401a870100a9021602787a11352316c5cc89f3018501560298a1500aa298402780450f4226ac4d48be108fa43945358a5b00f3013c62d88d31732130c22f8c9d13e62c1c5748153145901b63d0806b88e226aa033c19d0a2900d60158991006901860ce8af0806b02b452c800b142a01540038035155e0184558403581ca013c50a8055000e014c3d089ab13522f8446488d318b6439423e806b00ce28b41088a5b006a475a035c04f13c6276c22f809901b60c32030c9e9150628dc261809100d9015639d8e5d07d63e6a029c00b14d1013e0058078806f14c42164027804e1b0c1f881b515fd00ce3e0863b0aba047c7aa84c7051500a62b481ea804f2dec7e083ff0862418c0be8052804b1b0c0a6402396320fac65f40138f4226a45cc903f0d52234c6ee837714222bcc7758ec704d6025c27f8086801702b4005802b004e00940058a15008a004c4bc80230052182c3d089ab136226a45d288c9126a265452c80c714c6299426284551ee6137c35183bb006628b43858c8503320b2415c8a4317861f0c109834d085e2d4432189f91d1a20b47d685c5014500ce01180250016285402280290c161e844d58ba512f2296426280c71366257453284a912e63dcc3b7802714c626a462d88d30026191c385804f006e290c3e1821316a2033c321882d006500de3d089ab12f208b41938ba5136625744d48c5b11a626c459f8647006e296c73d8156806f1a8c80d80cf23ae0f7c6a98383010900a6013802500162854022801312f2008c52c8a5f14c62994262880d17f61a8c1a587a313562e9446482c903321c2c642905f077607c2013c023001625e4012804500521e844d58ba5006e13140638026809f17140478612806721dc574809d0655009e26f83bb00260094005870b0e9a029c6424013815a0094019800b00461f140158009142a25e4009802714c1010e5a88fd31271009e3d089ab174a296401384c5011223244d480bd14be031c531845509be18ec5c8862d04262162009c9790c4a002401587a1135623245d2896b142a25e452c802700261f0c52f856b1ee6137c5308a6509061aa4425401380121e844d58ba5004e26c4420804314be031c5308a650ede11544b98f7309be02f423186a9077e05644fc88290876094400989fa80871e844d9895d1352316c4d58935174a475452f80c7092e296c129854c807b27e416680358c9a0db2019c0ad00161c3c01480250016011440689790fce) (q (ReplayFast.packedGroup 6 0x48609087a113562f8450a812300a615fc9be412380b200b45224121943a00ec13d8a4a823f3c4408ec003015904662ea8128809f451413b9299040a034a009c04f0025044e02781ee821f013c12b410d809e076a085c04f117504260278c4c820f013c50b4105809e057a040c04f24c5002e0058080802b002c00a4001809e0002081c04f029104060278d2681ff013c1d240fd809e0cc207bc04f269903ce0278a6e81e3013c4de40eb809e2792072c00b263d038e0278b5081c3013c42240df809e2f9a06dc00b0b9503660278d2481af002c31040d5809e064a069c00b024d033e005836e819b013c9d340c7809e4392062c00b2775030e0278b9a817b002c97d40b9809e195205ac04f175102ce0278ddc8163013c6c040a7809e3032052c04f1135027e0278938813b013c5ce4099809e1fb204bc04f0fdd023e027854c80ef002c51f405d801603ca02cc00b14f5015e0058ab68077002c552403780162b1201ac04f066900a60058aae804b013c3e44023809e1f2a002c00b14a9000e530800b00060014014897900462adc54f856f02ce00ac5594023801629a434f8005006e00a450a803509aa00940118aa0804b013c50a89790d3e1e7c4d58be1142e18ec4b58021005a26a446989b1167e15bc012886f2666214c42b88bf0572004451d8f230346076447a82df03160a0c11b4037805600a60018a63000a29ac50a800b14d200a434f879f13562f840bb8a5e8053013c34f879f13562f8431d896b004226a44698b9913622cfc04289bd005a4a745214025809e1be42c18d26800b000c01a84d50c162854531869f000a014c0118a648023013c75240058056002c3058003006a13540298005011213f4008802318022afa011c04f0c761e7c4d58be108fa25ac37781671d4a30243e5825d034604740e1872a8023300455c400580a6004401a802314d61a7c3cf89ab000a063450a802d1486022c0b481f2800b013c34f879f13522e644d88b3f0c7627944d5896b17c200844698019142a290c0028a1714b61d9409b89bd23be0afc51680770269008e0018a628043013c37d87cb04aa197200cc04f0d3e1e7c4d48b9913622cfc4d5801906aa2b5a00cc04f17c24d6c34f863b13ca4f3c3b28ee3202100465358053142a000c6008003064226ac8ed89a911a62e644d88b3f006a298c008804f17c211f40168a43005202144de929c8023013c9e78be108fa13544fd81a92196296c31d8021011d0016027863b144d000e530804f000628544bc803500221aa456a89ab17c2014c3778167012600b46c0886f142e15a452f884f15aa26a446989b1132a26ac464896b0d521f9c33a8a4300320ae40028a2c803f002c36183ff071a06c200cc1a9131a3d0c4ba83bb02aa0a6402b899313bd0046001802b14c9000e0018a6a800b00143a2876c800b215c4c58e0710a237ac39c4003809e00143ae8a15006a000c029803700222a7400f869b029a006454187a11c3a26ac4d4883f0e4a1d7c5f08b991afa01646c48d81020a160c5838266803f1e7c4d5802d0045004601a8a15000a000c0298011006e059c56a89ab136226a44b58be1132a2e6462d804f0dde1f2c1ac8d810d5207dc26a86c3004a00ec948885710a62c1c42788c51202007c6e087730eda068c306872504d61fc41338c31028e28c464f85068077013c377809724aa2a043cb8f870ee6175c4f9872f047500de530800b009e000c305801103ee014c002875d142a00d426a86a90dde059c56a89ab136226a44b58be1132a2e646c087cb012e0d643959255089a3e1c3b98725003e269c460817d12ea00ec15f93468023000c002875d142a00d40ff80110047293403d8b18803316f46bf925e8023013c0088a15000a014c071879f13562f846c0896b0eba07fc00186ef006e1f2c1ac885312021e7c4d5896b17c200dc01a84d500f6370458c915c8023014c01a8003000a285426a8a610c16038c377809c8007013c0028a150cea00d426a80230032004404c8a9d004a2a0c02e872f0e5a1e845d889ab1352413449a8c5b0005026605d81668023013c071879f13562f8450b8d810022013c3cf89b312ba26a45cc89ab01262a74583856f0b860a5c90a826b0ec21852008c86f002100660058023000a1d7401a8aaf01a62a9456a8297086e26ac4d487250e5e24d45cc8c5b0032002c33a8c27133a28fc5458c790005006600589350eba3e6495982bf00162a9433a8003151635fc5c3801902ba09345904003809e2f242e184cb0006406a049c04f0dea15e469340238c16001450a803509aa014c53080118d52004200dc5d11a750046027879f13562f846c08a17136226544b584370dde059c2bc8857160e214c462891f120212b46e08f870ee606a4127400594d629940088005142a00d4029801b004501264d5802d1485008e28887a1135626a40168b9900921cec0114049809e4d4c56f8e548037024c01a818d001e487c35e80490a6212fc00d81ad0072079c154932319462b7c086822f080648c2049c035268e1af40248531097e2b7c2f2801b0b7a06cc0d68d2d00721bb4904401b831a006a008ca6114ca002c01a8005142a19d426a809901fe014c04989910021024e376873b0d761b940498789050a0ab204cc60b142a00d426a80530132029404ec04f0f3e349c4d5896b17c2) (ReplayFast.packedGroup 6 0x413451d40058562000a000c05314d6298453180010c761a7c3cf89ab136226a44b58be1167e2e6401080091486296c04d8085000a2962004c0030d3e1e7c4d48b990c7626c459f80eb212226ac4b58be1004226cc44088e30002290c00e8a5b01362ba404288b906aa037c2b4811b0222045c52f936113be03040088501017200d40c28c34800f000c29882f8800b16241aa816c800329845358a630016001452184fb0d3e1e7c4d589b113522f8459f8b9911a64d6c000801d001e28b2002c00b000e13ec02b8005006e00a4004805900ee18ec34f860b0f3e26ac4d4809f098a003e1bb8b9911a6394407980a701662192005c05314c229ac531800b1486039400c860b0d3e1e7c4d593cf001e1bb42928a8d01a2019c8ef80ae803f1bb48ef878c801f1a7c3cf89ab12d618ec5f0802113520404011872b09ae0292005c053000e1e844d589b113522cfc5cc8a6314c21a7c5f0840f14c2298c53586fb1486007452f4007800e014a000c1070032082451b8d4106ee44c400080e30579001e521800714d6298c00c8a60800f000c003818d26c2002c04380888017000c28e818d09de0eec9b0879f135625ac0058ab903fa472c3778087157d002e001818d26c2021c600400980ae001401b8029007601dc05e869f0c7604343cf89ab1352238c5cc88d31792025c0538c1922623bac018885500020af445f888b01fe03f480590d0800f014c5318a61148629ac52f869f199e26ac4d889a917c22cfc5cc935b0039000e0568a1500a601140018007001e299400486af13f6017c52c800b145a00b410b87a11486026400f8a6a805b002c00780450006001c532805f14b201a44bc8a6b005a296c3d089ab13522f840588078805b002c003800f14ca002435789fb004f10ec013400b800e003c53280090d5e01ca004c00f14ca001c02280030f3e26ac5f0802d148600240178a2d007e036c06c802514d61bb4041822d0e9a002c88980bf253100fe0178a2d008a003c3cf89ab17c229940048a59023a26a44698b99136226540488003000e25e4535810b01e2043c01f8a5b03ee0ca2017c045005e1e7a004c0450006017c003c0ad008e001c0048a1512f2003c0298a6314ca1a8c56c8093135602445f080b110a601240298a63001e2994023800715b226ac0048a15005a290c001804d00122854029800f14ca011c0038a6315b226ac5f080b11352234c4d88b3f11921a8c516809112f2038c04980030c8e296c265805113f6022c02089de809b01342f58074809b003c02e804e808f011c056404980922962023c00f142a014c0228a6514c62b64017c047135500260568a6b005e001c004860b001e2854029804d0226298c5168ee714b2018c56c813f08be01a40514063800e003c5318a2d1dce2964351828701c2030a017ca6b00a6011450a8113005e2b64531402f822601340048a6305ba182c04e86a313562f8405889a9173226c44ca802d14b2031c08e802e809b014c50a800f009a07fc02280030012182c5318a65011a08ca026c009008a018c0014009815a297c5358009142a014c02681f704f6044c0368a62809b003c5358009009a285453280ab135626a45f08b990162031452f81770b9e02d486e8a2c80db1e844d58be1016205dc036404d80a6285400487a113522e6416e8a6b04f6046471b8a5f00121e844d58be102ee044c058804d14c504660078ee68227003c532410786f6046206cc79f012226ac4d48be11732234c058810b01e2036204cc9ab13522f845cc88d3023a463408580f10ebe2ba42e9809881c31e7c21b89ab13522f845cc88d3023a042c0788ae8816b02d457493e5160d036621b8093161100fe058811d01aa09ac01f405183aa26ac4d4813f013e234c394805105c5023656c89ab17c2041c3518093016226a45cc89b1132a1c9c04e84370132052c58388f315d2437406c402f8e4e02640a588f3005d022e58386a301160232051cad913562f8405889a9173226c44ca80a28187027435187270186052c56c89ab17c202c44d48b9913622cfc4ca80d5018e044c1be88650146075407041138226047605880d5018e2c1a089c14b11e6253c136838081b31a8c393809d01861754017c02f070102ae4d28ad9140d028e351872721ba00fa04dc5d906f604a2046c85710a6228c0d782991061022e0ec88f505c60234051406d8f4226a45cc89b1132a1a8c393809d009a09e41be803e809b1e844d48b99016a26c459f89950d461c9c06c82791c3a173c5838c5712120132024c5751ee6010a01fcb0710a2044c3b8400f815a0114007401d97c2406460c8084801f00ac056800f003a0474029809b0eba01b452c400f815a0474045801d009202ac08e84bf001e066c0c888b5007e1ac41558d668197079c1ed40aba43e1ac425f80ab023e032c01c87030439032e8e781ad03a2078c11140ab836e0642045c0ad14d62854531801d023a048c045812100a6296405587a1057226ac5f080c71352296c4fd8a2d00f21a9c0d240ab8d8e082c05587a113562e9452d89df03a622ca055c4bf0195022e045819d0155048e05680498f42285402480528243007404d811c823f087c4b08f50803b02b45358a5f023e048452c80530f4204743238bb5142a26ac5f0857f02da096456389b312ba1d7400e8b710116116c30885bd0155))) (q (q (ReplayFast.packedGroup 5 0x6600083f1001e0014006806114d6290c01380e70f3e26ac4d48be11732234c0668c8101ad003e001800d001e008c00c807d0a7202dc073879f13562f84066856909e5006600285e5001a3f3c4d48b99048e006453540238006001406e4021a51a0034532401b80061b0c3a68cbf1aca0fac92140199352316c826801a801300245588abf003229f2004c9a911a62e644d58be1000200846408008804329148aa918c80372774515801b148d005600687a113562f845d28a5714a229148aa8a2b148e293493a845f01ee1aa4035400f8006000403d9244801b00ac00087a11352234c0028a2d0bca1aec45e82de8017000c25f86bb0a7e0c5c00b87d722e204c41f5800b00e20282005d21f240e00e2000c053001e003400089790fce0054532800b0bba1e844d58be1004215d44928f4701aa277c531802500ca016c12c804310a5002e0018001001617ac2928dd68043003452c40158006003c00a800d000225e43f3858f004217743d089ab0046001452d8a6313f60144516402388e229da010c003001614fc00085eb1bad0056006800f000200544bc40198aea059a006c00d00160f5c4fa80032026168a006c00b001e02243cf89ab17c203342b48003000f001c00692448017014c0108a5f00161e844d58be1081e1bb4014800f000225e452f801900161e844d58be1081e1bb44d488d314c601744f089fb00462fac2118a2d040a2cdc1b880d280532ff400140238ade1e844ef89b312ba26a462d8a5b14b20fe4481400b800600843d089ab0562002a010c00f000225e40448d630039002e001800112f215bc00c800f17c224d46ef8b8f0dda096444281c10f4226a44d988d318b62574005901900421bd42548b070046132c2df901b0212056c047860f0752190c07440239462493407640218e362a1c51d8d3b13d90066029800f00ba008400c800112f2008c53184e7135626a44d98be1126a316c4ae840f0dda297c532856f171e1a8c049802914b6125c084815b022a3ff47ea4029800614b42118205161a071405481b921da145c200866c8047000c03e85391f61008600c800f000225e419089ab17c2007605d80cc8033000c007800112f2053c2c7801581121e7c008c9ab17c2171c066400f80560002005ca2b027a292a000c05314d60004007800b149e2acc82687a0801700040078a4314ca413456c400194d6298c001875d001e00043238c530016290c52c89fb01b6131435380df02021e7c1a98355135626a441f8b711732086c10481070aba03bc021885e801f003c00285e50029003e535800f000201fc00187030129003e00086c70095002e78880008013) (ReplayFast.packedGroup 4 0x26545cc84811486296c0038a58801b000c008807d001e0032005c43b00150046037800b8006163c002803c800f026c07c4005800200140038011272603240018e1f1c2a002a008c00514d6001c001800127261af402980c905ea10ec0a78017092e032c8b881bb12fa09144e68be1081e1bb430440078006000400293930bca29ac003801118a6298c530869f0c760412008c00301ea0322007c535248a4d8490884f50de2223a003c0030002014c064939305ea003c29480110d9206fc2a4866902e20b6c5af86ed0696033c0b980071a5900460018001001e4e4c0648053002214a43ae8a6314c2296434f80550fae1d0c0334011800614a403e8523245a491424683b30a260aac44785bd0bda187430d801f1a85003e27d8053001a003c001800118a64e4a007ca59000247dc5218a6314c2297c516869f199e15fc04089ab1352040c2e68b9911a600ca006c003000203240a7939280030004029400981b60092003c5bd0f0100060018001000e1ad446d800301f62e9a003c00912f2003400380110f41001e0018009000225e4006801b01ce1e7c4d58be1019a00742b480068013003400787a113562f8406680db0042003c004800d0f4226ac5f08005081e182c516801514ca29840098a6a8013003c0008005001a0fc400c80090f41)) (q (ReplayFast.packedGroup 2 0xc00080070006000400580030b1e014c0028979001a003c5328a610dde00446b48008802303d4001400d805600160018001000a002e1589392800b000c0008005000f0ac406440058006163c0068011000a002c003800f94ca1aa4530400780a629ac2f2800514ca29843ce80810dde26ac4d889a917c2) (ReplayFast.packedGroup 0 0x5680030566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471392 : (runProg 6 (evenMask 217) (s2471392,get4 s2471392 0) p2471392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h96 h100 h105 h113 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2471392 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3259 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z962,Z4039,Z962,Z962⟩,(R u100 Z1828 100),Z2429⟩,⟨⟨(R Z468 u66 66),Z3437,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1129 7),Z4124,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1967 7),Z2610⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,Z1385,Z2185,(R Z2777 u53 53)⟩,⟨⟨(R u1 Z798 1),Z3813,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1555 u32 32),Z2342,Z2899⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z3313 u96 96),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z993,Z4057,Z993,Z993⟩,(R u100 Z1845 100),Z2467⟩,⟨⟨Z501,Z3491,Z501,Z501⟩,⟨(R (R Z1184 u8 8) u32 32),Z4143,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R u71 Z2003 71),Z2651⟩,⟨⟨(R u70 Z661 70),Z3696,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1423 u96 96),Z2252,Z2797⟩,⟨⟨Z852,Z3839,Z852,Z852⟩,(R u1 Z1644 1),Z2365,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3335,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1045 117),Z4076,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u117 Z1886 117),(R u57 Z2502 57)⟩,⟨⟨(R Z550 u44 44),Z3545,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 (R u89 Z1261 89) 121),Z4165,(R u121 (R u89 Z1261 89) 121),(R u121 (R u89 Z1261 89) 121)⟩,(R Z2061 u72 72),Z2682⟩,⟨⟨(R u7 Z697 7),Z3741,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u89 Z1465 89),Z2268,(R u117 Z2836 117)⟩,⟨⟨Z889,Z3876,Z889,Z889⟩,Z1710,Z2384,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z431,Z3386,Z431,Z431⟩,⟨(R u70 Z1093 70),(R (R Z4095 u32 32) u96 96),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1925 6),(R Z2566 u58 58)⟩,⟨⟨Z578,Z3589,Z578,Z578⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2140 u44 44) u58 58),(R u117 Z2742 117)⟩,⟨⟨Z735,Z3765,Z735,Z735⟩,Z1516,(R (R Z2325 u105 105) u125 125),Z2862⟩,⟨⟨Z926,Z4021,Z926,Z926⟩,Z1763,Z2409,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3291,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,Z4044,Z967,Z967⟩,(R u100 Z1833 100),Z2433⟩,⟨⟨Z477,Z3445,Z477,Z477⟩,⟨(R u71 Z1144 71),Z4129,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1976 7),(R Z2618 u59 59)⟩,⟨⟨Z633,Z3644,Z633,Z633⟩,Z1395,(R (R Z2194 u44 44) u59 59),(R u117 Z2783 117)⟩,⟨⟨(R u1 Z811 1),Z3823,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1573,Z2348,Z2907⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3317,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z999,Z4062,Z999,Z999⟩,(R u100 Z1849 100),Z2473⟩,⟨⟨Z507,Z3501,Z507,Z507⟩,⟨Z1196,Z4147,Z1196,Z1196⟩,Z2019,Z2658⟩,⟨⟨(R u70 Z670 70),Z3713,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,Z2256,Z2812⟩,⟨⟨Z860,Z3858,Z860,Z860⟩,(R u1 Z1653 1),Z2369,Z3096⟩⟩,⟨⟨⟨(R Z391 u25 25),Z3351,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R u6 Z1063 6),Z4081,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u117 Z1895 117),Z2542⟩,⟨⟨Z555,Z3564,Z555,Z555⟩,(R (R Z1291 u25 25) u58 58),(R u57 Z2074 57),Z2686⟩,⟨⟨(R u7 Z704 7),Z3747,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),Z2280,Z2840⟩,⟨⟨(R Z896 u66 66),Z3880,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u100 Z1721 100),Z2388,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z440,Z3403,Z440,Z440⟩,⟨(R u70 Z1100 70),(R (R Z4100 u32 32) u96 96),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1940 70),Z2583⟩,⟨⟨Z590,Z3596,Z590,Z590⟩,(R u89 Z1350 89),Z2154,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3775,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1528 u96 96),Z2329,Z2875⟩,⟨⟨Z933,Z4025,Z933,Z933⟩,(R u100 Z1774 100),Z2413,Z3225⟩⟩⟩,⟨⟨⟨⟨Z141,Z3296,Z141,Z141⟩,⟨Z975,Z4048,Z975,Z975⟩,(R u100 Z1837 100),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z484,Z3469,Z484,Z484⟩,⟨(R u71 Z1152 71),Z4133,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1988 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3663,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1409,Z2214,(R u117 Z2787 117)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3827,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1579,Z2356,Z2911⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3321,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1003,Z4067,Z1003,Z1003⟩,Z1857,Z2483⟩,⟨⟨Z519,Z3510,Z519,Z519⟩,⟨(R u121 (R u89 Z1246 89) 121),Z4152,(R u121 (R u89 Z1246 89) 121),(R u121 (R u89 Z1246 89) 121)⟩,(R (R Z2036 u8 8) u36 36),Z2674⟩,⟨⟨(R u70 Z677 70),Z3719,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1450 u25 25),(R u100 Z2260 100),Z2823⟩,⟨⟨Z872,Z3862,Z872,Z872⟩,Z1661,Z2376,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3373,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4086,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1912 6),Z2548⟩,⟨⟨Z563,Z3570,Z563,Z563⟩,(R Z1295 u58 58),(R u57 Z2081 57),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z720 71),Z3754,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,Z2299,(R u117 Z2845 117)⟩,⟨⟨Z903,Z3884,Z903,Z903⟩,Z1727,Z2394,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z450,Z3415,Z450,Z450⟩,⟨Z1110,Z4115,Z1110,Z1110⟩,(R u70 Z1947 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3606,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,(R Z2165 u105 105),Z2765⟩,⟨⟨Z772,Z3782,Z772,Z772⟩,Z1534,Z2333,(R Z2884 u64 64)⟩,⟨⟨(R Z945 u67 67),Z4030,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u100 Z1780 100),Z2418,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3304,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z980,Z4053,Z980,Z980⟩,(R u100 Z1841 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z493,Z3477,Z493,Z493⟩,⟨Z1158,Z4138,Z1158,Z1158⟩,(R u71 Z1997 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3675,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,(R Z2221 u123 123),Z2792⟩,⟨⟨Z845,Z3831,Z845,Z845⟩,(R Z1584 u96 96),Z2360,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3327,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u117 Z1034 117),Z4071,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R (R Z1878 u5 5) u53 53),Z2487⟩,⟨⟨Z527,Z3519,Z527,Z527⟩,⟨(R u121 (R u89 Z1255 89) 121),Z4157,(R u121 (R u89 Z1255 89) 121),(R u121 (R u89 Z1255 89) 121)⟩,Z2045,Z2678⟩,⟨⟨(R u7 Z688 7),Z3733,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u89 Z1455 89),(R u100 Z2264 100),(R Z2832 u53 53)⟩,⟨⟨Z880,Z3868,Z880,Z880⟩,(R (R Z1687 u105 105) u113 113),Z2380,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z424,Z3380,Z424,Z424⟩,⟨(R u6 Z1077 6),(R (R Z4091 u32 32) u96 96),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1920 6),Z2560⟩,⟨⟨Z574,Z3577,Z574,Z574⟩,Z1312,Z2124,Z2695⟩,⟨⟨(R u71 Z727 71),Z3759,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2304,Z2850⟩,⟨⟨Z913,Z4016,Z913,Z913⟩,Z1736,Z2401,Z3200⟩⟩,⟨⟨⟨Z459,Z3425,Z459,Z459⟩,⟨(R u7 Z1120 7),Z4120,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1952,Z2597⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,Z1378,(R Z2169 u122 122),Z2770⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3787,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1549,Z2337,Z2889⟩,⟨⟨Z952,Z4034,Z952,Z952⟩,Z1789,Z2422,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3260 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z963,Z4040,Z963,Z963⟩,(R u100 Z1829 100),Z2430⟩,⟨⟨(R Z471 u66 66),Z3439,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1130 7),Z4125,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1968 7),Z2613⟩,⟨⟨Z625,Z3639,Z625,Z625⟩,Z1389,Z2188,(R u117 Z2780 117)⟩,⟨⟨(R u1 Z802 1),Z3816,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1558 u32 32),Z2343,Z2902⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3314 u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z4059,Z994,Z994⟩,(R u100 Z1846 100),Z2469⟩,⟨⟨Z503,Z3495,Z503,Z503⟩,⟨(R (R Z1187 u8 8) u32 32),Z4144,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u71 Z2004 71),Z2652⟩,⟨⟨(R u70 Z664 70),Z3707,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1424 u96 96),Z2253,Z2805⟩,⟨⟨Z854,Z3840,Z854,Z854⟩,(R u1 Z1647 1),Z2366,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3337,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1048 117),(R (R Z4077 u32 32) u96 96),(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1889,(R u57 Z2503 57)⟩,⟨⟨(R Z551 u44 44),Z3546,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u89 Z1263 89),Z4166,(R u89 Z1263 89),(R u89 Z1263 89)⟩,(R u57 Z2067 57),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z700 7),Z3742,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u89 Z1466 89),(R u100 Z2269 100),Z2837⟩,⟨⟨(R Z892 u66 66),Z3877,(R Z892 u66 66),(R Z892 u66 66)⟩,(R (R Z1715 u2 2) u36 36),Z2385,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z433,Z3388,Z433,Z433⟩,⟨(R u70 Z1095 70),(R (R Z4096 u32 32) u96 96),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1926,(R Z2567 u58 58)⟩,⟨⟨Z579,Z3591,Z579,Z579⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2141 u44 44) u58 58),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z739,Z3767,Z739,Z739⟩,Z1517,(R Z2326 u125 125),Z2863⟩,⟨⟨Z928,Z4022,Z928,Z928⟩,(R (R Z1768 u3 3) u36 36),Z2410,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z4045,Z969,Z969⟩,(R u100 Z1834 100),Z2435⟩,⟨⟨Z478,Z3446,Z478,Z478⟩,⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1977 7),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z635 6),Z3645,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1400 u32 32),(R (R Z2195 u44 44) u59 59),(R u117 Z2784 117)⟩,⟨⟨(R Z814 u25 25),Z3824,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1575,Z2351,Z2908⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3318,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4063,Z1000,Z1000⟩,(R u100 Z1850 100),Z2475⟩,⟨⟨Z510,Z3505,Z510,Z510⟩,⟨Z1202,Z4149,Z1202,Z1202⟩,Z2025,Z2660⟩,⟨⟨(R u70 Z673 70),Z3715,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,(R u100 Z2257 100),Z2813⟩,⟨⟨Z863,Z3859,Z863,Z863⟩,(R u1 Z1655 1),Z2371,Z3097⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3352,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z4082,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1900 u69 69),Z2544⟩,⟨⟨Z556,Z3566,Z556,Z556⟩,(R (R Z1292 u25 25) u58 58),(R u57 Z2076 57),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z706 7),Z3749,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2283,Z2841⟩,⟨⟨Z898,Z3881,Z898,Z898⟩,(R u100 Z1722 100),Z2389,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3410,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1102 70),(R (R Z4101 u32 32) u96 96),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1941 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z592,Z3598,Z592,Z592⟩,(R u89 Z1351 89),Z2158,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3776,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R Z1529 u96 96),Z2330,(R Z2880 u64 64)⟩,⟨⟨Z937,Z4026,Z937,Z937⟩,(R u100 Z1775 100),Z2414,Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3298,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z976,Z4049,Z976,Z976⟩,(R u100 Z1838 100),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z486,Z3470,Z486,Z486⟩,⟨(R u71 Z1153 71),Z4134,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1991 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1410,(R (R Z2217 u105 105) u123 123),(R u117 Z2788 117)⟩,⟨⟨(R u65 Z830 65),Z3828,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1581 u96 96),Z2357,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4068,Z1004,Z1004⟩,Z1863,Z2484⟩,⟨⟨(R Z521 u67 67),Z3512,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u121 (R u89 Z1249 89) 121),Z4154,(R u121 (R u89 Z1249 89) 121),(R u121 (R u89 Z1249 89) 121)⟩,(R u100 Z2038 100),Z2675⟩,⟨⟨(R u70 Z679 70),Z3721,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1451 u25 25),Z2261,Z2824⟩,⟨⟨Z873,Z3863,Z873,Z873⟩,(R u65 Z1670 65),Z2377,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z3375,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨(R u6 Z1073 6),Z4087,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1914 6),Z2551⟩,⟨⟨Z565,Z3572,Z565,Z565⟩,(R u89 Z1297 89),(R u57 Z2083 57),Z2691⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,Z2300,(R u117 Z2846 117)⟩,⟨⟨Z905,Z3885,Z905,Z905⟩,(R u100 Z1730 100),Z2396,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z451,Z3417,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4116,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1949 70),(R Z2593 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3608,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1373 u123 123),(R (R Z2166 u105 105) u122 122),Z2766⟩,⟨⟨Z778,Z3783,Z778,Z778⟩,Z1545,Z2334,(R Z2885 u64 64)⟩,⟨⟨(R Z947 u67 67),Z4031,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1783,Z2419,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3307,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z985,Z4054,Z985,Z985⟩,(R u100 Z1842 100),Z2463⟩,⟨⟨(R Z495 u3 3),Z3479,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1163,Z4139,Z1163,Z1163⟩,(R u71 Z1999 71),Z2647⟩,⟨⟨(R u6 Z651 6),Z3684,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,(R (R Z2222 u105 105) u123 123),Z2793⟩,⟨⟨Z847,Z3833,Z847,Z847⟩,(R Z1585 u96 96),Z2361,Z3052⟩⟩,⟨⟨⟨Z368,Z3328,Z368,Z368⟩,⟨(R u117 Z1037 117),Z4073,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1879,(R u57 Z2490 57)⟩,⟨⟨Z528,Z3521,Z528,Z528⟩,⟨(R u121 (R u89 Z1257 89) 121),Z4162,(R u121 (R u89 Z1257 89) 121),(R u121 (R u89 Z1257 89) 121)⟩,(R u100 Z2048 100),(R u100 Z2679 100)⟩,⟨⟨(R u7 Z691 7),Z3735,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1456,Z2265,(R u117 Z2833 117)⟩,⟨⟨Z882,Z3873,Z882,Z882⟩,Z1693,Z2381,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z425,Z3382,Z425,Z425⟩,⟨(R u70 Z1086 70),(R (R Z4092 u32 32) u96 96),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1921 6),(R Z2562 u58 58)⟩,⟨⟨Z575,Z3578,Z575,Z575⟩,(R Z1321 u122 122),Z2126,(R u117 Z2729 117)⟩,⟨⟨(R u71 Z729 71),Z3760,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1502 u32 32),Z2311,Z2857⟩,⟨⟨Z916,Z4017,Z916,Z916⟩,(R Z1744 u66 66),Z2404,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z460,Z3427,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4121,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1958,Z2600⟩,⟨⟨Z613,Z3629,Z613,Z613⟩,Z1379,Z2170,Z2771⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3789,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1550,Z2339,Z2890⟩,⟨⟨Z953,(R (R Z4035 u32 32) u96 96),Z953,Z953⟩,(R Z1798 u67 67),Z2424,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3261 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z964,Z4041,Z964,Z964⟩,(R u100 Z1830 100),Z2431⟩,⟨⟨(R Z472 u66 66),Z3441,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1139 71),Z4126,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1971 7),(R Z2615 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3641,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R (R Z2191 u44 44) u59 59),(R u117 Z2781 117)⟩,⟨⟨(R u1 Z804 1),Z3817,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1571,Z2345,Z2903⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3315 u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4060,Z995,Z995⟩,(R u100 Z1847 100),Z2471⟩,⟨⟨Z504,Z3498,Z504,Z504⟩,⟨(R (R Z1189 u8 8) u32 32),Z4145,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,Z2005,Z2654⟩,⟨⟨(R u70 Z667 70),Z3708,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1426 u96 96),(R u100 Z2254 100),Z2806⟩,⟨⟨Z856,Z3841,Z856,Z856⟩,(R u1 Z1649 1),Z2367,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3339,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z4079,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u117 Z1890 117),(R Z2511 u53 53)⟩,⟨⟨(R Z552 u44 44),Z3550,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1269,Z4167,Z1269,Z1269⟩,(R u57 Z2070 57),Z2684⟩,⟨⟨(R u7 Z701 7),Z3743,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,Z2272,Z2838⟩,⟨⟨(R Z894 u66 66),Z3878,(R Z894 u66 66),(R Z894 u66 66)⟩,(R (R Z1716 u2 2) u36 36),Z2386,Z3158⟩⟩,⟨⟨⟨Z434,Z3390,Z434,Z434⟩,⟨(R u70 Z1097 70),(R (R Z4098 u32 32) u96 96),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1935 70),Z2579⟩,⟨⟨Z580,Z3593,Z580,Z580⟩,(R Z1347 u59 59),(R Z2142 u58 58),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z746,Z3769,Z746,Z746⟩,Z1525,(R (R Z2327 u105 105) u125 125),Z2865⟩,⟨⟨Z929,Z4023,Z929,Z929⟩,(R (R Z1769 u3 3) u36 36),Z2411,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3293,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,Z4046,Z972,Z972⟩,(R u100 Z1835 100),Z2437⟩,⟨⟨Z480,Z3449,Z480,Z480⟩,⟨(R u71 Z1148 71),Z4131,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1978 7),Z2626⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1404,(R Z2196 u59 59),(R u117 Z2785 117)⟩,⟨⟨(R u65 Z821 65),Z3825,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2352,Z2909⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3319,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,(R (R Z4064 u32 32) u96 96),Z1001,Z1001⟩,(R u100 Z1851 100),Z2480⟩,⟨⟨Z513,Z3508,Z513,Z513⟩,⟨(R (R Z1210 u72 72) u96 96),Z4150,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R (R Z2033 u8 8) u36 36),Z2662⟩,⟨⟨(R u70 Z674 70),Z3716,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1432,(R u100 Z2258 100),Z2814⟩,⟨⟨(R Z866 u2 2),Z3860,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u1 Z1656 1),Z2372,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z4083,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1905,Z2545⟩,⟨⟨Z559,Z3568,Z559,Z559⟩,(R (R Z1293 u25 25) u58 58),(R u57 Z2078 57),Z2688⟩,⟨⟨(R u71 Z714 71),Z3750,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2297,(R u117 Z2843 117)⟩,⟨⟨Z900,Z3882,Z900,Z900⟩,Z1724,Z2390,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3412,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1103 70),Z4113,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1944 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z596,Z3602,Z596,Z596⟩,(R u89 Z1360 89),Z2161,Z2753⟩,⟨⟨Z766,Z3778,Z766,Z766⟩,(R Z1530 u96 96),Z2331,(R Z2881 u64 64)⟩,⟨⟨Z939,Z4028,Z939,Z939⟩,(R u100 Z1777 100),Z2415,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3301,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z977,(R (R Z4050 u32 32) u96 96),Z977,Z977⟩,(R u100 Z1839 100),(R Z2459 u64 64)⟩,⟨⟨Z487,Z3472,Z487,Z487⟩,⟨(R u71 Z1155 71),Z4136,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1993 71),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z647 6),Z3666,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1411,(R (R Z2219 u105 105) u123 123),Z2790⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z3829,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,(R Z1582 u96 96),Z2358,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3324,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4069,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R Z1875 u5 5) u53 53),Z2485⟩,⟨⟨(R Z524 u67 67),Z3515,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u121 (R u89 Z1251 89) 121),Z4155,(R u121 (R u89 Z1251 89) 121),(R u121 (R u89 Z1251 89) 121)⟩,(R u100 Z2042 100),(R u100 Z2676 100)⟩,⟨⟨Z682,Z3722,Z682,Z682⟩,(R Z1453 u25 25),Z2262,(R Z2829 u53 53)⟩,⟨⟨Z875,Z3864,Z875,Z875⟩,(R u65 Z1673 65),Z2378,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z3376,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨(R u6 Z1074 6),Z4088,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1915 6),Z2554⟩,⟨⟨Z567,Z3574,Z567,Z567⟩,(R u89 Z1298 89),Z2117,(R u100 Z2692 100)⟩,⟨⟨(R u71 Z723 71),Z3757,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,Z2301,(R u117 Z2847 117)⟩,⟨⟨Z907,Z3886,Z907,Z907⟩,(R u100 Z1731 100),Z2398,Z3198⟩⟩,⟨⟨⟨Z454,Z3422,Z454,Z454⟩,⟨(R u7 Z1116 7),Z4117,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1950 70),Z2594⟩,⟨⟨(R Z604 u5 5),Z3610,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1375,(R (R Z2167 u105 105) u122 122),Z2767⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3784,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1546,Z2335,Z2886⟩,⟨⟨(R Z950 u67 67),Z4032,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1784,Z2420,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3311,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z991,Z4055,Z991,Z991⟩,(R u100 Z1843 100),Z2464⟩,⟨⟨(R Z496 u3 3),Z3486,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1170,Z4140,Z1170,Z1170⟩,(R u71 Z2000 71),Z2648⟩,⟨⟨(R u6 Z653 6),Z3689,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1421,Z2250,Z2794⟩,⟨⟨Z849,Z3835,Z849,Z849⟩,Z1586,Z2362,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3331,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1039 117),Z4074,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1883,(R u57 Z2496 57)⟩,⟨⟨Z529,Z3522,Z529,Z529⟩,⟨(R u121 (R u89 Z1258 89) 121),Z4163,(R u121 (R u89 Z1258 89) 121),(R u121 (R u89 Z1258 89) 121)⟩,(R u100 Z2049 100),Z2680⟩,⟨⟨(R u7 Z694 7),Z3737,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u89 Z1459 89),(R u100 Z2266 100),(R u117 Z2834 117)⟩,⟨⟨Z884,Z3874,Z884,Z884⟩,Z1698,Z2382,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z427,Z3384,Z427,Z427⟩,⟨(R u70 Z1089 70),(R (R Z4093 u32 32) u96 96),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1923 6),(R Z2563 u58 58)⟩,⟨⟨Z576,Z3579,Z576,Z576⟩,Z1322,Z2135,(R u117 Z2730 117)⟩,⟨⟨(R u71 Z730 71),Z3762,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u32 32),Z2317,Z2859⟩,⟨⟨(R Z919 u3 3),Z4018,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1746,Z2406,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z463,Z3430,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4122,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1962 7),Z2606⟩,⟨⟨Z616,Z3632,Z616,Z616⟩,Z1383,Z2181,(R Z2775 u53 53)⟩,⟨⟨Z792,Z3792,Z792,Z792⟩,Z1552,Z2340,Z2896⟩,⟨⟨Z954,Z4037,Z954,Z954⟩,(R u100 Z1826 100),Z2425,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3263 u123 123) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z966,Z4042,Z966,Z966⟩,(R u100 Z1831 100),Z2432⟩,⟨⟨Z474,Z3443,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4128,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1974 7),(R Z2616 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3642,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R (R Z2193 u44 44) u59 59),(R u117 Z2782 117)⟩,⟨⟨(R u1 Z808 1),Z3818,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1572,Z2346,Z2906⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3316 u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4061,Z998,Z998⟩,(R u100 Z1848 100),Z2472⟩,⟨⟨Z506,Z3500,Z506,Z506⟩,⟨Z1193,Z4146,Z1193,Z1193⟩,Z2011,Z2656⟩,⟨⟨(R u70 Z668 70),Z3710,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2255,Z2811⟩,⟨⟨Z858,Z3854,Z858,Z858⟩,(R u1 Z1650 1),Z2368,Z3095⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3341,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,Z4080,Z1057,Z1057⟩,(R u117 Z1892 117),Z2541⟩,⟨⟨Z554,Z3563,Z554,Z554⟩,Z1286,(R u57 Z2072 57),(R u100 Z2685 100)⟩,⟨⟨(R u7 Z703 7),Z3746,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u89 Z1471 89),Z2276,Z2839⟩,⟨⟨(R Z895 u66 66),Z3879,(R Z895 u66 66),(R Z895 u66 66)⟩,(R (R Z1717 u2 2) u36 36),Z2387,Z3178⟩⟩,⟨⟨⟨Z437,Z3401,Z437,Z437⟩,⟨(R u70 Z1099 70),(R (R Z4099 u32 32) u96 96),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1938 70),Z2580⟩,⟨⟨Z586,Z3595,Z586,Z586⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2143 u44 44) u58 58),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z752,Z3773,Z752,Z752⟩,Z1526,(R (R Z2328 u105 105) u125 125),Z2871⟩,⟨⟨Z931,Z4024,Z931,Z931⟩,(R u100 Z1773 100),Z2412,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3295,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z973,Z4047,Z973,Z973⟩,(R u100 Z1836 100),Z2439⟩,⟨⟨Z481,Z3456,Z481,Z481⟩,⟨(R u71 Z1150 71),Z4132,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1979,Z2627⟩,⟨⟨(R u6 Z641 6),Z3661,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1405,Z2203,(R u117 Z2786 117)⟩,⟨⟨(R u65 Z824 65),Z3826,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,Z2353,Z2910⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3320,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z4066,Z1002,Z1002⟩,Z1852,Z2482⟩,⟨⟨Z516,Z3509,Z516,Z516⟩,⟨(R (R Z1213 u72 72) u96 96),Z4151,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R (R Z2034 u8 8) u36 36),Z2665⟩,⟨⟨(R u70 Z676 70),Z3718,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1443,Z2259,Z2815⟩,⟨⟨(R Z868 u2 2),Z3861,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u1 Z1659 1),Z2374,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z3372,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨(R u6 Z1069 6),Z4084,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1909 6),Z2547⟩,⟨⟨Z561,Z3569,Z561,Z561⟩,(R (R Z1294 u25 25) u58 58),(R u57 Z2080 57),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z717 71),Z3752,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2298,(R u117 Z2844 117)⟩,⟨⟨Z902,Z3883,Z902,Z902⟩,Z1725,Z2392,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z448,Z3413,Z448,Z448⟩,⟨Z1105,Z4114,Z1105,Z1105⟩,(R u70 Z1946 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z599,Z3603,Z599,Z599⟩,(R u89 Z1362 89),(R (R Z2164 u105 105) u122 122),Z2764⟩,⟨⟨Z769,Z3780,Z769,Z769⟩,(R Z1531 u96 96),Z2332,(R Z2883 u64 64)⟩,⟨⟨Z942,Z4029,Z942,Z942⟩,(R u100 Z1778 100),Z2416,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3302,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z979,Z4052,Z979,Z979⟩,(R u100 Z1840 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z490,Z3475,Z490,Z490⟩,⟨(R u71 Z1156 71),Z4137,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1994 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3670,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,(R (R Z2220 u105 105) u123 123),Z2791⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z3830,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,(R Z1583 u96 96),Z2359,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4070,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R (R Z1876 u5 5) u53 53),Z2486⟩,⟨⟨(R Z526 u67 67),Z3517,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u121 (R u89 Z1252 89) 121),Z4156,(R u121 (R u89 Z1252 89) 121),(R u121 (R u89 Z1252 89) 121)⟩,(R u100 Z2043 100),Z2677⟩,⟨⟨Z686,Z3724,Z686,Z686⟩,(R Z1454 u25 25),(R u100 Z2263 100),(R Z2830 u53 53)⟩,⟨⟨Z878,Z3866,Z878,Z878⟩,(R u65 Z1679 65),Z2379,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z421,Z3378,Z421,Z421⟩,⟨(R u6 Z1076 6),Z4089,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1918 6),Z2557⟩,⟨⟨Z570,Z3575,Z570,Z570⟩,Z1309,Z2122,(R u100 Z2693 100)⟩,⟨⟨(R u71 Z726 71),Z3758,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,Z2302,Z2849⟩,⟨⟨Z911,Z4015,Z911,Z911⟩,(R u100 Z1733 100),Z2399,Z3199⟩⟩,⟨⟨⟨Z457,Z3424,Z457,Z457⟩,⟨(R u7 Z1118 7),Z4119,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1951 70),Z2595⟩,⟨⟨Z609,Z3613,Z609,Z609⟩,Z1377,(R (R Z2168 u105 105) u122 122),Z2768⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3786,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1547,Z2336,Z2887⟩,⟨⟨Z951,Z4033,Z951,Z951⟩,Z1786,Z2421,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R Z3312 u96 96),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z4056,Z992,Z992⟩,(R u100 Z1844 100),Z2466⟩,⟨⟨(R Z500 u3 3),Z3488,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨Z1176,Z4141,Z1176,Z1176⟩,(R u71 Z2002 71),Z2649⟩,⟨⟨Z656,Z3690,Z656,Z656⟩,(R Z1422 u96 96),(R u100 Z2251 100),Z2796⟩,⟨⟨Z850,Z3837,Z850,Z850⟩,Z1640,Z2363,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3333,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1043 117),Z4075,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u117 Z1884 117),(R u57 Z2497 57)⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,⟨(R u121 (R u89 Z1260 89) 121),Z4164,(R u121 (R u89 Z1260 89) 121),(R u121 (R u89 Z1260 89) 121)⟩,(R u100 Z2054 100),(R u100 Z2681 100)⟩,⟨⟨(R u7 Z695 7),Z3739,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u89 Z1460 89),(R u100 Z2267 100),(R u117 Z2835 117)⟩,⟨⟨Z886,Z3875,Z886,Z886⟩,Z1701,Z2383,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z428,Z3385,Z428,Z428⟩,⟨(R u70 Z1091 70),(R (R Z4094 u32 32) u96 96),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1924 6),(R Z2565 u58 58)⟩,⟨⟨Z577,Z3583,Z577,Z577⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2138 u44 44) u58 58),(R u117 Z2736 117)⟩,⟨⟨(R u71 Z732 71),Z3763,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,(R (R Z2323 u105 105) u125 125),Z2860⟩,⟨⟨(R Z924 u3 3),(R (R Z4019 u32 32) u96 96),(R Z924 u3 3),(R Z924 u3 3)⟩,Z1760,Z2408,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z466,Z3434,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4123,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1965 7),Z2607⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,Z1384,Z2183,(R Z2776 u53 53)⟩,⟨⟨(R u1 Z795 1),Z3811,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1553,Z2341,Z2897⟩,⟨⟨Z956,Z4038,Z956,Z956⟩,(R u100 Z1827 100),Z2427,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471392 ok2471392)
