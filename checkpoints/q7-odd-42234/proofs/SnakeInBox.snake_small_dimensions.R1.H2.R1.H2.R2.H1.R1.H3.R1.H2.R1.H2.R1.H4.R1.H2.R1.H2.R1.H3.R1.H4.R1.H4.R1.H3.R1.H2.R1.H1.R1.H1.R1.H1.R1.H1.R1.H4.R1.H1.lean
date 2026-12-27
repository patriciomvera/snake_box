import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (lf 7315234859) (lf 5167996997) (lf 6912811049)) (node (node (lf 47830433718291) (lf 136351522422836) (lf 47830433718291) (lf 47830433718291)) (lf 34638441930803) (lf 1744981) (lf 69826438291535)) (node (node (lf 4093878293) (lf 125358687682646) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 122610379350171) (lf 16980582625)) (node (lf 125905692565667) (lf 125908377215173) (lf 140202833862871) (lf 3522871))) (node (node (node (lf 13691617436) (lf 3383707) (lf 13691617436) (lf 13691617436)) (lf 4228243499) (lf 15906611405) (lf 15906726091)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 1761367) (lf 9372026984762366017742)) (node (node (lf 4228128799) (lf 126458870415456) (lf 4228128799) (lf 4228128799)) (lf 1135011022429913244) (lf 53332555767885) (lf 3350935)) (node (lf 127004935774371) (lf 118211393167559) (lf 1843297) (lf 3424585))) (node (node (node (lf 5570224147) (lf 125354526933016) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 16040714443) (lf 68726792429645)) (node (node (lf 101715094446217) (lf 1785946) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297269) (lf 119311441764553) (lf 24830951474)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 140200551833759) (lf 139103053766813) (lf 3293455)) (node (lf 101716168335525) (lf 119310502125765) (lf 1892547) (lf 3359067))) (node (node (node (lf 86321931657363) (lf 131952670539816) (lf 86321931657363) (lf 86321931657363)) (lf 31339638579221) (lf 132505178595529) (lf 9298240007368016167116)) (node (node (lf 102815008776339) (lf 131954818023496) (lf 102815008776339) (lf 102815008776339)) (lf 33539064487963) (lf 123709622395033) (lf 210015244632158)) (node (lf 2886000675) (lf 1613893) (lf 69825498701911) (lf 3178789)) (node (lf 58827831894059) (lf 58829979623499) (lf 61029808136231) (lf 3359083)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 6241755205) (lf 8121000009)) (node (node (lf 47832447049751) (lf 1490998) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947558) (lf 1531270608053633044) (lf 132507192090831)) (node (node (lf 10537361557) (lf 136353804124246) (lf 10537361557) (lf 10537361557)) (lf 68723570810925) (lf 999920078253801626) (lf 139654890193136)) (node (lf 125906229469349) (lf 1026937276964839618) (lf 122610245099727) (lf 3440955))) (node (node (node (lf 148439304618014) (lf 3506559) (lf 148439304618014) (lf 148439304618014)) (lf 7449600047) (lf 6376005711) (lf 16040943787)) (node (node (lf 963870386017198226) (lf 117660227125306) (lf 963870386017198226) (lf 963870386017198226)) (lf 31339772813337) (lf 1540282755446358038) (lf 9372026984762097385646)) (node (node (lf 6375596059) (lf 138553498501216) (lf 6375596059) (lf 6375596059)) (lf 69823216705591) (lf 68725987057693) (lf 3547567)) (node (lf 100617059360931) (lf 127008023044291) (lf 1585320401457250336) (lf 3178833))) (node (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (lf 131953275027628) (lf 8781650092566125297862) (lf 132507057873101)) (node (node (lf 7969822190145161576596) (lf 1917034) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 136904298930391) (lf 16711876792)) (node (node (lf 53328528793625) (lf 139653681234026) (lf 53328528793625) (lf 53328528793625)) (lf 1144019321196232862) (lf 139103053717709) (lf 3227925)) (node (lf 97318121808009) (lf 119310502125705) (lf 1053968771944300706) (lf 3277149))) (node (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 11363446580124630417428) (lf 1080978823360118984) (lf 9298226494919463764140)) (node (node (lf 837756402579759250) (lf 117661971955796) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 8265118743802991411352) (lf 1720444884026638398)) (node (lf 11476983971) (lf 55531042054213) (lf 69825364451415) (lf 3195179)) (node (lf 102816082665643) (lf 12175328513094859710530) (lf 15503777959) (lf 3309933)))) (node (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 13758980293) (lf 8121098281)) (node (node (lf 87421443301523) (lf 119858981978166) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579116744491030) (lf 119311307415701) (lf 132507192058031)) (node (node (lf 12684894365) (lf 125358956118106) (lf 12684894365) (lf 12684894365)) (lf 103916399665309) (lf 1810525) (lf 138555110064352)) (node (lf 1026919682362613922) (lf 47834058006599) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 13825851550) (lf 100065759117336) (lf 13825851550) (lf 13825851550)) (lf 11745452199) (lf 6375989319) (lf 62129722712165)) (node (node (lf 18143619768341) (lf 128655343566906) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136281) (lf 122610110881943) (lf 13577312605488510795824)) (node (node (lf 10805829787) (lf 131956697071716) (lf 10805829787) (lf 10805829787)) (lf 69823216672799) (lf 123709890978005) (lf 3244301)) (node (lf 1035923583082487970) (lf 1035945575462789314) (lf 15101305049) (lf 3391829))) (node (node (node (lf 29138736029715) (lf 1376296) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 53331750395977) (lf 139104127639725)) (node (node (lf 1269787) (lf 2080894) (lf 1269787) (lf 1269787)) (lf 833265998702641304) (lf 136903762043033) (lf 208915598639164)) (node (node (lf 123705863954585) (lf 138555109113976) (lf 123705863954585) (lf 123705863954585)) (lf 5570601027) (lf 9298167940976811344028) (lf 3424537)) (node (lf 792726454291169416) (lf 119311039013001) (lf 1603340847750348836) (lf 3408225))) (node (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447573) (lf 6107603027) (lf 69826572574827)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 52233044189259) (lf 140203706269886)) (node (lf 29139809902627) (lf 11953940565911115702338) (lf 69825364418639) (lf 3391797)) (node (lf 102816082649251) (lf 129206375243971) (lf 8121016421) (lf 3457393)))) (node (node (node (node (lf 147339658756124) (lf 3473789) (lf 147339658756124) (lf 147339658756124)) (lf 15906218149) (lf 14832771277) (lf 1630363545496281162)) (node (node (lf 118208171548823) (lf 128655075131446) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 120960776315028) (lf 140203773485263)) (node (node (lf 14832607389) (lf 136354072559706) (lf 14832607389) (lf 14832607389)) (lf 139100905971885) (lf 68725718605909) (lf 3219847)) (node (lf 56628540137507) (lf 12027736546106405347394) (lf 8265145767599913156766) (lf 3227973))) (node (node (node (lf 3422724115) (lf 116558433779736) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 14027448519) (lf 68726792478765)) (node (node (lf 119307280507029) (lf 139650460008506) (lf 119307280507029) (lf 119307280507029)) (lf 66524279021593) (lf 118761685827734) (lf 16175177905)) (node (node (lf 10671579287) (lf 128658296356966) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 121510733455565) (lf 3162383)) (node (lf 3825541157) (lf 4899528773) (lf 1925349) (lf 3408215))) (node (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 12396716465226540220488) (lf 139104396091597)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 1116994424494424216) (lf 136903762026697) (lf 16980353213)) (node (lf 123156108132504) (lf 1614019) (lf 53332690034775) (lf 3244315)) (node (lf 1400875) (lf 972891882211819656) (lf 130307497435301) (lf 3375461))) (node (node (node (lf 954862087519248530) (lf 125356405981236) (lf 954862087519248530) (lf 954862087519248530)) (lf 101167217803412) (lf 5839151171) (lf 69826572574767)) (node (node (lf 6241361947) (lf 138552693194836) (lf 6241361947) (lf 6241361947)) (lf 103366643761306) (lf 12765570287955625001034) (lf 17114800369)) (node (lf 10773348923201055662114) (lf 117111747289283) (lf 123710025195727) (lf 3359031)) (node (lf 1053937981860438178) (lf 129207314768067) (lf 7584145481) (lf 3424627))))) (node (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (lf 4094009381) (lf 7315497035) (lf 8121098341)) (node (node (lf 30238650343447) (lf 138550545711156) (lf 30238650343447) (lf 30238650343447)) (lf 31339772796951) (lf 51132995624981) (lf 69826438291503)) (node (node (lf 6241361941) (lf 126458199326806) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 121510733373595) (lf 16980517089)) (node (lf 125906229436579) (lf 125908377247941) (lf 123710025162911) (lf 3211577))) (node (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (lf 7449468971) (lf 8707854109071898132676) (lf 15906726059)) (node (node (lf 118209782210711) (lf 1523770) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 52232641470487) (lf 9372026984762366017710)) (node (node (lf 6375612447) (lf 128657893703776) (lf 6375612447) (lf 6375612447)) (lf 1135011022429847708) (lf 68725987057749) (lf 3416479)) (node (lf 100617059377319) (lf 127007486189767) (lf 1585320401457348688) (lf 3162443))) (node (node (node (lf 3422773267) (lf 126454038577176) (lf 3422773267) (lf 3422773267)) (lf 132503030849705) (lf 14966972615) (lf 68726792429613)) (node (node (lf 119307280490633) (lf 1835104) (lf 119307280490633) (lf 119307280490633)) (lf 101717107875993) (lf 136903762043093) (lf 2039929)) (node (node (lf 14966841503) (lf 131957099724906) (lf 14966841503) (lf 14966841503)) (lf 860289795624386718) (lf 123709890928845) (lf 3326223)) (node (lf 92919941079177) (lf 110514274869385) (lf 1892515) (lf 3391835))) (node (node (node (lf 99516071190675) (lf 136350717116456) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834773) (lf 132505178579145) (lf 9298240007368016167084)) (node (node (lf 120407194820755) (lf 136352864600136) (lf 120407194820755) (lf 120407194820755)) (lf 34638576115739) (lf 136904298930329) (lf 210015244632126)) (node (lf 11208532131) (lf 46734412128323) (lf 53332690001951) (lf 3227941)) (node (lf 58827831861283) (lf 58829979639883) (lf 1612349146650951718) (lf 3391851)))) (node (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 7315497029) (lf 8120999977)) (node (node (lf 10256632915856673923090) (lf 109963377180726) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11437260579666835947542) (lf 1531274456545656852) (lf 132507192090799)) (node (node (lf 12684861595) (lf 138552827412566) (lf 12684861595) (lf 12684861595)) (lf 68723570810909) (lf 122060556427418) (lf 139654890193120)) (node (lf 125906229502117) (lf 1026937276964864197) (lf 140202699612375) (lf 3522875))) (node (node (node (lf 1433759) (lf 3539327) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 7449747535) (lf 15772246187)) (node (node (lf 963870386419859607) (lf 123157785346106) (lf 963870386419859607) (lf 963870386419859607)) (lf 66524279136309) (lf 1540278906820018198) (lf 9372022478413690945710)) (node (node (lf 4228112407) (lf 139653010145376) (lf 4228112407) (lf 4228112407)) (lf 69823216705583) (lf 68725718556749) (lf 3383707)) (node (lf 127005875298467) (lf 127008023109831) (lf 15101321437) (lf 3211601))) (node (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 131953275027624) (lf 1712209) (lf 132507057873069)) (node (node (lf 7969822186296669536392) (lf 1966192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 123709622509721) (lf 2072701)) (node (node (lf 53328528777241) (lf 136355548954736) (lf 53328528777241) (lf 53328528777241)) (lf 1144019320927797406) (lf 139103053717661) (lf 3277077)) (node (lf 101716168319113) (lf 119311039013061) (lf 1876069) (lf 3318163))) (node (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 1080987069898670284) (lf 9298240007367613317292)) (node (node (lf 981871590655615122) (lf 119860995244116) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559979) (lf 9150593986187843141784) (lf 17114718431)) (node (lf 1368227) (lf 55531042086981) (lf 52232909938719) (lf 3260715)) (node (lf 129204361732267) (lf 120410416455883) (lf 131407143297191) (lf 3342701)))) (node (node (node (node (lf 11275534473) (lf 3391869) (lf 11275534473) (lf 11275534473)) (lf 12685025453) (lf 14832738507) (lf 7583899689)) (node (node (lf 100615582834835) (lf 123157516910646) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 121510330671253) (lf 140203907735759)) (node (node (lf 14832378013) (lf 126458467762266) (lf 14832378013) (lf 14832378013)) (lf 139100906021045) (lf 53332555817045) (lf 3162371)) (node (lf 1026919682631049378) (lf 56630687899719) (lf 140202699579599) (lf 3547567))) (node (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 7449731143) (lf 68727060930667)) (node (node (lf 10330428900450345598996) (lf 131953878499386) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339638497305) (lf 122609976533143) (lf 16175194349)) (node (node (lf 10805829783) (lf 136354743648356) (lf 10805829783) (lf 10805829783)) (lf 11732412989545260630046) (lf 123709890977997) (lf 3260685)) (node (lf 1035927981531652258) (lf 1035945575865442498) (lf 15101305041) (lf 3424597))) (node (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 50031738740763) (lf 116561655005256) (lf 50031738740763) (lf 50031738740763)) (lf 1116994424628740264) (lf 123709622493385) (lf 1711436585126035516)) (node (node (lf 123705863938201) (lf 139654620758136) (lf 123705863938201) (lf 123705863938201)) (lf 5033746499) (lf 9298167940976811278492) (lf 3490073)) (node (lf 828755251310133384) (lf 972891882211819716) (lf 15906676933) (lf 3440993))) (node (node (node (lf 117110136348821) (lf 117659824472116) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 5704933443) (lf 62129856929839)) (node (node (lf 2214830107) (lf 128657088397396) (lf 2214830107) (lf 2214830107)) (lf 104466222637226) (lf 52233044189211) (lf 17114833145)) (node (lf 55528894275619) (lf 112713432342723) (lf 69825364418591) (lf 3424565)) (node (lf 129205167055019) (lf 129207314784459) (lf 6913040457) (lf 3482023)))) (node (node (node (node (lf 1417373) (lf 3506557) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 15906513101) (lf 1630363545496281130)) (node (node (lf 118209782161559) (lf 131953610063926) (lf 118209782161559) (lf 118209782161559)) (lf 104465954168998) (lf 118761551593620) (lf 140203773485231)) (node (node (lf 8117414157133615939732) (lf 138553095848026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971869) (lf 51133398294557) (lf 3227907)) (node (lf 56628540203047) (lf 113812943986883) (lf 9371954918371161194654) (lf 3342661))) (node (node (node (lf 5570207763) (lf 117657945423896) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 14966989007) (lf 68727060930661)) (node (node (lf 101715094462601) (lf 1638472) (lf 101715094462601) (lf 101715094462601)) (lf 11511025036863824265240) (lf 999917878962077846) (lf 16174948529)) (node (node (lf 12819095707) (lf 131956831289446) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 139103053766869) (lf 3211535)) (node (lf 2751766537) (lf 5436416069) (lf 1876163) (lf 3424599))) (node (node (node (lf 46732801187861) (lf 125355600674856) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 114912858317001) (lf 139104396091565)) (node (node (lf 102814874558611) (lf 125357748158536) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 119311307448473) (lf 139104060407996)) (node (lf 123156108116120) (lf 13624729795) (lf 53332690034767) (lf 3277083)) (node (lf 32438747504683) (lf 972891882211803272) (lf 129757741613220) (lf 3424613))) (node (node (node (lf 954862087519273109) (lf 126455917625396) (lf 954862087519273109) (lf 954862087519273109)) (lf 103366241058964) (lf 5839151123) (lf 69826438324327)) (node (node (lf 2214830101) (lf 139652204838996) (lf 2214830101) (lf 2214830101)) (lf 104466155389082) (lf 12765570287955625000986) (lf 17114800353)) (node (lf 99517145063587) (lf 125908377182403) (lf 140202833862875) (lf 3408183)) (node (lf 1053944579064422562) (lf 981897982156300482) (lf 7584145449) (lf 3506547))))) (node (node (node (node (node (lf 141841429446674) (lf 3424633) (lf 141841429446674) (lf 141841429446674)) (lf 7315234853) (lf 5436448837) (lf 7584129097)) (node (node (lf 47830836387863) (lf 139650057355316) (lf 47830836387863) (lf 47830836387863)) (lf 34638441930775) (lf 1531274456545771588) (lf 110620845065368920025317422)) (node (node (lf 6241624093) (lf 128657222615126) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 122610245001371) (lf 16712081633)) (node (lf 99517413531813) (lf 954875284611965122) (lf 140202833862863) (lf 3359035))) (node (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (lf 4228243495) (lf 1695823) (lf 130307900137643)) (node (node (lf 819742003801809042) (lf 109963645616186) (lf 819742003801809042) (lf 819742003801809042)) (lf 1515577) (lf 47834326425623) (lf 8855513644349823500462)) (node (node (lf 2080595991) (lf 131956428636256) (lf 2080595991) (lf 2080595991)) (lf 1135011022027194524) (lf 53332555767837) (lf 3449251)) (node (lf 127005338443943) (lf 127008023060679) (lf 1585320401457348640) (lf 3195211))) (node (node (node (lf 5570256915) (lf 128653061865496) (lf 5570256915) (lf 5570256915)) (lf 132503030833321) (lf 16040714439) (lf 110016382146554406048989228)) (node (node (lf 6789122479188201341064) (lf 1867876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 119311441764505) (lf 25233924152)) (node (node (lf 8191210140627843104918) (lf 136355146301546) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019321196298414) (lf 139103322218709) (lf 3178773)) (node (lf 101716168335497) (lf 119311039013063) (lf 1925315) (lf 3440987))) (node (node (node (lf 117108257235091) (lf 138549740404776) (lf 117108257235091) (lf 117108257235091)) (lf 11363464596172608782372) (lf 132506252353737) (lf 8855504637150434525356)) (node (node (lf 120409073901723) (lf 138551887888456) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 136903761928345) (lf 210015244501054)) (node (lf 11476967587) (lf 55531042021443) (lf 69825498701903) (lf 3309861)) (node (lf 10994520702001000833058) (lf 58829979607107) (lf 16040911047) (lf 3441003)))) (node (node (node (node (lf 13020446866) (lf 3187075) (lf 13020446866) (lf 13020446866)) (lf 12684992683) (lf 7315628109) (lf 6778593321)) (node (node (lf 10256777031044749778962) (lf 116560447045686) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11437233557518980268054) (lf 121510599237829) (lf 140203907735783)) (node (node (lf 14832345243) (lf 139652339056726) (lf 14832345243) (lf 14832345243)) (lf 11658617006051033448476) (lf 120960977551514) (lf 139654890127584)) (node (lf 810742502202319010) (lf 1630279) (lf 122610245099679) (lf 3277117))) (node (node (node (lf 1695903) (lf 92369177608216) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 963870386419851410) (lf 125356808634426) (lf 963870386419851410) (lf 963870386419851410)) (lf 31339772715033) (lf 1540282755446259734) (lf 1974385)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (lf 69823216705567) (lf 68725718556701) (lf 3178765)) (node (lf 127005875364007) (lf 963883583378350274) (lf 15101321433) (lf 3342673))) (node (node (node (lf 84672462880915) (lf 139648178307096) (lf 84672462880915) (lf 84672462880915)) (lf 3691421747) (lf 53331750412361) (lf 139104127639781)) (node (node (lf 7969822190145161576584) (lf 2031736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 136903762043081) (lf 208915598770268)) (node (node (lf 1297054836638056472) (lf 138554572243056) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 4765294659) (lf 9298167940976811344076) (lf 3227927)) (node (lf 6789194545579406164104) (lf 114912455598217) (lf 7315693637) (lf 3342687))) (node (node (node (lf 99516339658901) (lf 1474612) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608667668) (lf 1080987069898653896) (lf 1957999)) (node (node (lf 981886983952629915) (lf 123159530176596) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559963) (lf 9150593986187708924056) (lf 17114718399)) (node (lf 1400995) (lf 11953868503918762827842) (lf 69825364451407) (lf 3309867)) (node (lf 102815948431523) (lf 129206509478091) (lf 130857387475110) (lf 3285391)))) (node (node (node (node (lf 13423018121) (lf 3416479) (lf 13423018121) (lf 13423018121)) (lf 15906250925) (lf 15906480331) (lf 8120770601)) (node (node (lf 118207768879251) (lf 125356540198966) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 120960776315076) (lf 140203907735727)) (node (node (lf 12684861589) (lf 128657491050586) (lf 12684861589) (lf 12684861589)) (lf 139100906021037) (lf 68725987057755) (lf 3187075)) (node (lf 1368103) (lf 56630687883331) (lf 140202699579551) (lf 3178821))) (node (node (node (lf 1543675923) (lf 1245208) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 7449862223) (lf 68726792478821)) (node (node (lf 10330428900450345598984) (lf 136351925076026) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279119913) (lf 122060287959238) (lf 16175194321)) (node (node (lf 12819112095) (lf 138553766936676) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 139103322218715) (lf 3293453)) (node (lf 1384489) (lf 1646665) (lf 8302034753247350751392) (lf 3490133))) (node (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 10404224882845128286226) (lf 117661166649416) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116994424628740248) (lf 136904298930389) (lf 16980484317)) (node (node (lf 88521290514584) (lf 139654889193596) (lf 88521290514584) (lf 88521290514584)) (lf 13356277955) (lf 9298167940976408625308) (lf 3162395)) (node (lf 828759099802173576) (lf 936859236700815496) (lf 15906676901) (lf 3490145))) (node (node (node (lf 810733705035423890) (lf 119858847760436) (lf 810733705035423890) (lf 810733705035423890)) (lf 103366442524836) (lf 5704933395) (lf 69826572574823)) (node (node (lf 1946378261) (lf 131955623329876) (lf 1946378261) (lf 1946378261)) (lf 104466222637210) (lf 51133398278219) (lf 17114833137)) (node (lf 29140078370853) (lf 117111478853827) (lf 105784551419033653416149022) (lf 3506485)) (node (lf 129205167022243) (lf 120410416439491) (lf 6913040425) (lf 3359091)))) (node (node (node (node (lf 1679517) (lf 3539325) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 14832738501) (lf 1630362445917274154)) (node (node (lf 100615985488019) (lf 136351656640566) (lf 100615985488019) (lf 100615985488019)) (lf 104465954168982) (lf 120960574849172) (lf 140203773452495)) (node (node (lf 2214846491) (lf 139652607492186) (lf 2214846491) (lf 2214846491)) (lf 851282596235411612) (lf 68725718605901) (lf 3293443)) (node (lf 96218610196643) (lf 118210990497987) (lf 9371954918371161129118) (lf 3227975))) (node (node (node (lf 1812127763) (lf 119856968712216) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 13893198023) (lf 68727060930637)) (node (node (lf 119307280507017) (lf 1736788) (lf 119307280507017) (lf 119307280507017)) (lf 101717107974313) (lf 122060220711062) (lf 1085498367919390896)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 121510733455517) (lf 3244303)) (node (lf 3825606697) (lf 12101424440460528091144) (lf 1876131) (lf 3490135))) (node (node (node (lf 10182836931263069331474) (lf 126455112319016) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3959840787) (lf 132505178595533) (lf 139104127590605)) (node (node (lf 120407060603027) (lf 126457259802696) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399019) (lf 136903762026649) (lf 2089087)) (node (lf 1335331) (lf 1630403) (lf 69825498701915) (lf 3178785)) (node (lf 58827831877675) (lf 1663051) (lf 1892455) (lf 3424615))) (node (node (node (lf 1237015) (lf 128654940913716) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 6107586627) (lf 69826438324303)) (node (node (lf 4093911069) (lf 119861129461846) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 12765570287405265141786) (lf 17114734817)) (node (lf 125905424130211) (lf 117111747322053) (lf 123710025195679) (lf 3424567)) (node (lf 1417261) (lf 1053955576194228418) (lf 8121016393) (lf 3539315))))) (node (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 7315529805) (lf 7584129065)) (node (node (lf 47832447000599) (lf 102266795671606) (lf 47832447000599) (lf 47832447000599)) (lf 34638307680279) (lf 1531274456545771540) (lf 140203907735787)) (node (node (lf 10805813403) (lf 131955757547606) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 122060556427466) (lf 1144052860462170336)) (node (lf 125905692598437) (lf 1026932878649893058) (lf 140202833862815) (lf 3391803))) (node (node (node (lf 647215) (lf 3473791) (lf 647215) (lf 647215)) (lf 7449468967) (lf 5436465223) (lf 16040943819)) (node (node (lf 963857191877664914) (lf 116560715481146) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339772813353) (lf 1540282755446358086) (lf 9372026984762365821102)) (node (node (lf 4228112411) (lf 136354475212896) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 68725987057741) (lf 3514795)) (node (lf 127005875314855) (lf 118211393151171) (lf 12986944728738600452128) (lf 3342667))) (node (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (lf 97318457409704) (lf 16040845519) (lf 139104396091627)) (node (node (lf 7969714099905612644488) (lf 1884262) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 123709622509769) (lf 16711884985)) (node (node (lf 1318945) (lf 138554169589866) (lf 1318945) (lf 1318945)) (lf 1144019321196298398) (lf 123709890928797) (lf 3195157)) (node (lf 101716705222821) (lf 114912455614601) (lf 1925283) (lf 3490139))) (node (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608782356) (lf 1008921229322191048) (lf 9298240007368015970476)) (node (node (lf 120409073868947) (lf 139651399532616) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 9150593986187843240136) (lf 1720444884026638398)) (node (lf 1351843) (lf 46734412161093) (lf 69825498701855) (lf 3162411)) (node (lf 10994736874783114616866) (lf 12175256455500821782594) (lf 16040911015) (lf 3457387)))) (node (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 14027432139) (lf 8121098313)) (node (node (lf 10256777044239291965458) (lf 117659958689846) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11437260579666835849238) (lf 121510599237781) (lf 132507192058063)) (node (node (lf 10805813397) (lf 123159932829786) (lf 10805813397) (lf 10805813397)) (lf 103916399665325) (lf 122060489179290) (lf 139654621692128)) (node (lf 1026915284316102818) (lf 47833655337027) (lf 140202699612367) (lf 3277119))) (node (node (node (lf 1695919) (lf 98966247473176) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 7449731147) (lf 1941613)) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (lf 66524279136297) (lf 122610110881991) (lf 7584211053)) (node (node (lf 6375858207) (lf 128658162139236) (lf 6375858207) (lf 6375858207)) (lf 69823216672815) (lf 105180088500219139439820828) (lf 3195149)) (node (lf 819750800968704162) (lf 1035941177416278210) (lf 15101321425) (lf 3375445))) (node (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 62128917192783) (lf 139104127639757)) (node (node (lf 7969822190145161560200) (lf 2064508) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 119311441666201) (lf 208915598770236)) (node (node (lf 1297089471455674396) (lf 139654083887216) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 5033730115) (lf 8265136760400524181660) (lf 3277079)) (node (lf 828759099802173604) (lf 119310502109321) (lf 6778560549) (lf 3375457))) (node (node (node (lf 117108525703317) (lf 109963242962996) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447589) (lf 5839167571) (lf 62129856929895)) (node (node (lf 981886983818403986) (lf 125358553464916) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399583387) (lf 1794139) (lf 17114587327)) (node (lf 1351717) (lf 11953940561512800755778) (lf 69825364451359) (lf 3375413)) (node (lf 129205167038635) (lf 120410282221763) (lf 7584145509) (lf 3309935)))) (node (node (node (node (lf 13423149193) (lf 3441021) (lf 13423149193) (lf 13423149193)) (lf 12684992677) (lf 14027432133) (lf 1925227)) (node (node (lf 100615985504407) (lf 126456051843126) (lf 100615985504407) (lf 100615985504407)) (lf 101717107859607) (lf 990910679573102740) (lf 140203773485287)) (node (node (lf 14832345237) (lf 131956025983066) (lf 14832345237) (lf 14832345237)) (lf 139100906021021) (lf 51133398294605) (lf 3195139)) (node (lf 56628540153895) (lf 56630687948871) (lf 9371954918371161194702) (lf 3195205))) (node (node (node (lf 1812111379) (lf 109961363914776) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 14027448523) (lf 68726792478797)) (node (node (lf 101715094462613) (lf 138550948364346) (lf 101715094462613) (lf 101715094462613)) (lf 66524279119897) (lf 122060287959190) (lf 16175194289)) (node (node (lf 14966595743) (lf 139653278580836) (lf 14966595743) (lf 14966595743)) (lf 105015911309471) (lf 123709890977949) (lf 3326221)) (node (lf 3288670245) (lf 44535120453701) (lf 1892581) (lf 3359063))) (node (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 12396644407632502292552) (lf 132507057823917)) (node (node (lf 10404368998033204142098) (lf 119860189937736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116994424628641944) (lf 123709622493337) (lf 16980484285)) (node (lf 123156108132508) (lf 13624713411) (lf 1826911) (lf 3195163)) (node (lf 828759099802157192) (lf 972888033719779464) (lf 15369543845) (lf 3514795))) (node (node (node (lf 954848893111279762) (lf 123157382692916) (lf 954848893111279762) (lf 954848893111279762)) (lf 103366442524820) (lf 6107619411) (lf 69826572574799)) (node (node (lf 4093878299) (lf 136353669906516) (lf 4093878299) (lf 4093878299)) (lf 855787295844155546) (lf 51133398278171) (lf 17114833121)) (node (lf 55528894308389) (lf 125907571876035) (lf 123710025195735) (lf 3522869)) (node (lf 837765199746654370) (lf 129207314800843) (lf 8121098343) (lf 3391859)))) (node (node (node (node (lf 1679533) (lf 3359103) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 15906480325) (lf 1630363545428901930)) (node (node (lf 118208171532435) (lf 138550679928886) (lf 118208171532435) (lf 118208171532435)) (lf 101167352037526) (lf 990910679573102740) (lf 140203773452463)) (node (node (lf 2214846487) (lf 125359358771296) (lf 2214846487) (lf 2214846487)) (lf 1135011022429913260) (lf 68725718605853) (lf 3326211)) (node (lf 100616656707747) (lf 127007083520195) (lf 9371954918370892693662) (lf 3342663))) (node (node (node (lf 3422740499) (lf 123155503644696) (lf 3422740499) (lf 3422740499)) (lf 62125695672361) (lf 14966972619) (lf 68727060930605)) (node (node (lf 88520954912905) (lf 1753174) (lf 88520954912905) (lf 88520954912905)) (lf 101717107974297) (lf 123709622509781) (lf 679987)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 139103053766861) (lf 3260687)) (node (lf 97318121824421) (lf 114912455614661) (lf 1925351) (lf 3539287))) (node (node (node (lf 10182981046451145187346) (lf 128654135607336) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1482805) (lf 123709085573321) (lf 139104127590573)) (node (node (lf 120409073885339) (lf 128656283091016) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487979) (lf 136904298930377) (lf 69826438225983)) (node (lf 2885984291) (lf 1663171) (lf 53332690001999) (lf 3277089)) (node (lf 32438747488291) (lf 50032947060803) (lf 7449927751) (lf 3457383))) (node (node (node (lf 30238247673875) (lf 131953475846196) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 6107586579) (lf 69826438324271)) (node (node (lf 6241394717) (lf 123159664394326) (lf 6241394717) (lf 6241394717)) (lf 33539064504365) (lf 122610379350219) (lf 16980582641)) (node (lf 99517413499043) (lf 125907840344261) (lf 123710025162959) (lf 3506487)) (node (lf 3020251173) (lf 5436448843) (lf 8121016361) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a3a58bca3b0d9d204e40a88130d9d2c5627286c896271574588c67b0dc125f64be8028961f0e7425c4b0d8b161bc2585c51115812c262fe88d2960f11dc4754a2387360ddc1eb46638cae288a330c661003e198a582c1a705352c0e12a832905cd2c064ba888895ff06ac1514afd803a006c3324347827e050c4d34345868e00ac1a24ad5902e1f4c2948ad50da12bee19885730dc92be611a81f895ef152c2a480208397072c1ed4af5803a007c18e4af382860d22578c27904ea045403b47f78fee1b02577c471131d2bb6109831c95d7093c126888695d3130c24c4a97827e12f2538ca71152e2a3a39cc80d0e712b9e1ab83fc95cb1b0454b84a6811700a4045873f0fda1d3a571c24f04c92b86126899095bf18d43664add8c762b723d9c8070f652b761b4896b890a25ac3d947db900e1f6a3a8c8070ea12b6e315850e95b31afc24347a1900e1e8256bc4c112e52b5607e85a48f031e4c3c04a7f8012012c53f4ad38b7e2b462dc8956959f18ac17d4acd80120ea405284bc95970da42454ac98d9a2b2440b49f185fa27c2564c8070f76129a3f8c7f30fe127261c98a9f156a129a3dac7b51392099a563c67507262b1651a86e08e7b1cf40144ac380521cfc3f6875f02991f563eb87d4958318cc3664abf8012039c53f47e18fc2186a55ec38d00fa12b255dcab50b492ae618186d0956f0bf43684ab5945e1f3a559ca3b0da12ac651d86e0955f16943688aad93da1f42555c2c701992aa6035827a954f18a417d4aa5874a13341ec4aa3899a1b22550c05904d12a7e22a85a2953b20943bec8070ef91f7640387dc953720a439384848f7b026c066477f8f7a1f5c3bf4a99800e00242e44a978f7220543fb4a9588de0e4c1b484a713161212518ca3115012a4e0bb826c952328bc4004a8f810e12a2544ca8904cd2a3633686bc951711bc2424a89945e1dba543c6710dc12a161c683d495070c9c3724a8188de121a53fc3fd0a1d29f64ea826c94f719c453cc5610dc11b4e2378523090e287c3694a77858209d253ac6350da529ce31a86ce94e309543604717901e1c5a4c2c985005129be1c684aa94db021c2554a6b849a0a2a534c61f0c36100c1f34a6780aa099a4ffc05913fd1cb6396801894cb1b444f7c9ef0d89298e4b5880494c311bc52fc059090d1c5615b86c48e271c543894a5d8726129a52dc80b0e4e121a52cc05904cd295e01486850e821f2c3f747a3901a1e8a190c35708220e2218fc32100360c7a14bc163052e09e252ac1a703a9294e20e838494a3294446c84c911a9294626684df11fd293e20e8388949b292c52688530c0e236a526c6130c0a216a525c93111c218344304a4994922374306885c949317cc2fa8852948f143c28384bd009615040744a45896e0f1425e49898a822622521c7f50f5d29061948a1a947f065414f4a3d8d9a28ee4df881094730e4c2b08a37943628d64d984a69467201c3dd4a319316129a517c8210f6d1e3e166874389a21b22199c02906661cfc3f6878e885701ac073804c885310a4215472180521c843a14a2d86060b9a515c32705391ec63d888150fa128a615286c8944f0d541d746818d021b82512c0e705f5288e32a8020944308dc1a4465b8cb2196a4b4c9690ee5287e4b487b2943b0ce417a4a1b8ac21b9250cc6e1142f26fc3e74a15846e00c2215c42b0dc11dc640a8770942715dc25b465b8cb600823a9c7d70ea5284626189c4941f19ec2f14a0d86fa1252392c72510091d5640687549417050c1a54a098dca10d43714a078052035c39d8757901e1d5a502c4d90d91207e25384330dc11cae395881f0dc9280e18982f494030e0c01049ff88de12224fec2c1053927ee2c483f70a1d27e61bc849493ef197c01049f58e56207c37049f3875212f24f8c6d113df200c4f6c81510251c8e40185150e46204c36849eb89861b224f4c2c10d91279e0d3829e93cb25fc3b749e38aba1b924f0c557096d277e25f8581096d27762c684bc93b70b1414f49d990021b123bbc5310a151ca6394877693a7274c3d849d784d227563b889d38e46274640186c4939f270436249cd857a0a7a393c7270f69272e3da89c98fae1dd24e3c8150f61271616586c8938706240e749c1900226fe410881e937b062413a49bb8b1612f24dcc5150da126de17287858e561e124dac3a513611fd639587f50d8126ce3dd880710491e763ff879c9363130425c49af85820a7a4d6c3a5099a12e23b5c75b0fda1daa4d5c24f060609924d4c06b0931269e26184b6934b1e8c406879493471a7c2228030934318c430d47e1902220843f0499f83d20bda3efc7f30fbd2676027848693370cf42ca86f09333046417a499785ea26560a1850a9327039c2854991810e0a2a4c7c369090926360cb828893171edc39587ae931314fc0104987862e25ea4c2c73b0e33006438c872e8e271c4c0024983800a0064389880d0e592606400897f90421de24bec739101a1ea24bdc6510c9e00824bcc3f712ef163c283497586521b8a4b9c3a5096925c60cc819b12df00140148717101e1cea4b6c73b005125ae36689698e4a205a4b3c09b09712596038849a92c7231c4b0c5f71195257e43d85f710fd257647885f711e9256e4448959855621b24abc957126624f42f7894a92af255c49685f71261255e2f886031275) (ReplayFast.packedGroup 6 0x14bc38f87c88fd3275413347678ece1eae127830317851d9e127830315721b3c29389b70fd21b94412882310521d443b987870faa2b8c13382e705ca1c64396871f02e200dc5ff87ab0ece1d2c0118025024a047402f81e70c6616a405a800f08b12f0e59e881710221dcc3c28bc2981f2cf44b48054981b15942b3824f06061fa440b88110ee61e144df826705ce0b943718051140d1fa62b28567049e0c0c55c86cf0a4e26dc38c873512da1fa460686e3104a208c3b9878717fe0b9a606c24f060619fc111867905ca19143c487730fed26de12789b688a3149c228417582ea09aa605c32b065a1ccc4b6875b1572149c18186cf167a0cb4127871904020ba406b80450fe9301e40b8c0698130e042ed4c07904a1e2455c8527167a0cac196824f06062b8c1328bff02e21c6439a82e912da1db42b281e70e5e1b82602c3810929300e571826502e2260a600c37b09292ffe127826504ce1c7c01b875b01ad2ff609085a497f7093c5fcc737102d2fbe127830317ea282441288230ee627b43c38bc504ca2ae4173852b17de2fde3aa872c97eb093c18187330e721d6c5fa8ab90d9e14ac296872d136f099410089b70edd2fd6127881710221dcc3c28bef05cd2fce5f888be80b7016c1354bf189a22eb25f7c24f178a099c02980d697db09ac243817117c52fae23a8053090d207e2b8881e97d310cc2534a358ae228d43404bd58aca2f521b1c73912da1cb41b1871697cf15845e44be58cf6248a5f1c47308ea1c5a5d0c19717421b8a5c8c32d172127863bd882305161b9403e89e097c32e3c4114bdf88de24325eecbd7097a2f6e2c4803097b3133c1d284b897af0eac018436388e60d8c242474d8516089c3a6808c97ab10a42d14bd38cea231a5e8c9310ce224ba5e7c8c90ce2232a0dbc1b70d612f3626683da979711cc39b4bc988de12a2416c08710592f1e2378736978b093c180805b04cd2f0e13380f505cd1d5e3ab876903ce0ba401b80d6940f088c5034b9f806e2e7a5e0c43f0f6d2efe5dd82e694b7296c3624b8b8a2e2e2a5dec67112e92eee3c5882a9773290c52f4265849e09925dbc47308ea1c4a5daca9f108d2ece23f871a9763185446d4baf898a2eb604d84b6975711f43e1445188a2168a5d4c09b0539099617f817504c9034e23f847d01a625ba5d3c46f0ebd286633a8a19153d2e9655a8a9e974726cc3704ba1953a2dfa5cfc0d700be1d243ac4b9d86520a2a5cdc67b0f862e6641186e0972f0cb41958984972b09543af400586de00143cd4b85970a03525c9c11f007a03cc06a4b918656022a3a6c74d0e791e7e58e875f8f86208a0a6c14d0e3e1d7a216c42d073200143cf4b8f849e1f0a5c6c52117170dac2424b8991da23ac2ac88e8970f1d740a64b858eae25b25c1c47709510ad642882b510d92e065c08b83121e15a447f4b838aba158447e4b81925624342ac891c96ff095414441eb83d618b25bec49b06aa12e25bdc5930b2a00c25bcc43b08860f625bbc00d06ba12e25bac8510c0e232a5b9c453089e26121e5c3cb0d792dc604384ac96df2dbc42782b910612dbe15882af10592db6495851512392dae2fc883696d305040554b6788860eca5b2c9230a2a24525b1cb5d11452d86194888896bb2c744444949929218d449b4b238cde1862407c80f128618d44984b1d86521b922cdc02b0b3d165e2cd802d0b2d20860a080a6902b181c3088932901f18cc31d892e901b247c28a8910900f1ffc2a984948fff126c08b84948ffb028414e47d7800e1f5a3fdc3030c761fdc3fcc9690d9d1296252828c8f8f05943e347f782ee26aa3f6c5ef10b91f5e03587cb84f209dc10b818e8f8f082c0c6479184562d7200cc791003100163c8800480531f2c014471d8f961c72399c7ed0e651c7e3f6871e8e371ffc38d47638ffe1d8a3a6c7ff0e991d263ff87488f4b203c3d24769901e1da23a3c80f0e8d1d9e40687668e6f201c39b47c3902a1fda3e0c8150f851e1e40a87868f2720843e0478b8f261e2a3a0c7d70f8d1b063fe86c08e7f1fec36047378ff21b02014c74100511cce39f802880331cdc00c47318e62006238fc7330031001638f80048e3b1c74002471b8e3600123bcc2b10ef12b9e1678b1c94df082c59147b788222b9a3bcc0870d8a200441087790f6e0a3c14581950d7e29bc2f64b5f82f606140fc4b5d841209225adc1190aaa2d6600f832496af18244694b5585122a743714b538c0623ba3f9c01107b11f9e3f987e696a30e9426383d2969f27bc5394b4d8022033a59cc9cf14f120164df8a868c4b18942864773900e1dca3f1c8150fc51cee40388050d891cbe59e867d00521cec407872f167218e431b8018969716fc4784b4986fe176a409c6c51026200a5a3c13d05e92d1623b88e8968719243258020968307bc17947398e7200a259fc20f03f12cf62948b3b86161b4259cc6cf0d9a0c2c18485270031089e114822705112cde1988b358ace1b9202ac0550616099a599c10304cd1cd600c87cb0e692cc62b48477094d2cbe31986ce965b14544754b2b849a021c154828d0efe12b2594ca8714762b0238bc71700092c9e28a8ac08f331ffc3cc4b25809e099a3cbc7ab101e1e5a3ddc8070f7612a2591c16503252c86225838d07b12c7e0b482f2963b004427280cc963714543664b199366)) (q (ReplayFast.packedGroup 6 0x26ac1338171006e079c0118bff0e36146427b88e917e6234a0bac175056620e441d87bb106d05d612783030eae205c4088773137e22f43d5817510751d5e3578ab90a321fda357c61311a50f7e181824f108e23d448388e10f560164237876f0eea28bc39384a707721222069c303049e232c06986e5104a208c4f6878715721b3c60c82e505ce18f43198a290ee6093c18189ab02e203e439a876d03ce008c5ff84f70e6d034e4658a2906560cb4181824f0d5e205c40887730f0a1e4c4df89ab04ce09943708a8702e219dc4b6876903ce0ba407a80370e321d5c38b851d01a60f7a357c3030d9e18cc31e8ab918320cac12786af172e1cc433b86e1104a208c3b987871356099c1a88171136e1c6c23e87368fef0c0c55c86cf183218cc357863d065631dc3fb867706a22eec37046af96661dbc4df86af0dc120ae4ea846f049e2ae460c852d0a561c644b6875f0cf113ce2b7856d0606093c55c8c1909e6147428f82e70e321e2c4b6882b0cf11ac6181824f17de2ffc5df867883730c0c1278785137e0b9c33c8a0902522fd202dcb970372016a0dec1bd0d6100f601e8bc88f7711bc0ba8825104628cc4f684a7072231e20bac7f708de0ca4370867702ea31e4029881717221eea63ec82514662f2263dc5b9128931e655c8c1918ed05d612781750f3231de296852b172d31d62de800c98e720443c984f898e3144424c47898e6e1e22637c61511c131b61aa838698bf14c424c4c2d985a2e1c627c701119d30b661188508cf30cac33c86e293ef19744fb47ad8a8a1262180c0190f59016e127830100b530ae4638ad7117d25ce26389729847233430888ca970f2e1c4364c19860a18fc3674c1194661ecc5e480b11501303e31c86ce981b065c5bf4c0b86ae10441c34c07985e12722d3c7d50b4d2fce1c784a697db11c42424b9f81a20ba25c3c00f11a1299e1c08a598982125201ac035011927d629d8498801f003c461423f865a0cac39c87a90a5614b45cb863f047e184c22b86b086a31cd43b68303049e0d423fbc3030ede1ca44df881d0dc22ae436786770a5614b431f8b96877b25b43388c18801f21446158303185a093c00787f7077a22f42918ab910221e144df82e70dca282437181290445275640889bf0dc6088e12788110f0a0b9411182e7102e1dcc399896d0eb62fec23a8be301ae05c402d496992d22ae23fbc303049e0cb419588bd16c2148c55c88171022206c3d98773137e1f543d5883517aa30545f68b870aae15845f947ab856629623b3c96904cd0d464d589d518bd003e6158303185a093c240800f0aae15742b3856106a21fdc4fa87ab0ece205c40887730f0a099c5cf82e693eb0a9c61147f7849e0acc607855d18190d465b088c1117e130c5d784b5134e20d462280a10566144429e8ab900ea205c24d877306aa1fdc00685bd1189003e240800f06a20ef4372882313da20d426e8a290ecd0d465b08c4b1069003e24082b3001e0ef4372882313da1d9a007c24f0566303c181832d0656003c460851518222ae2028c3810935003e15984810606093c27789f500a21b8441288230ee627b41338ab9009e14445028ae91176003c45f4051849e0acc607848106061b2426184d9117e22ec1a8881710361dcc51987d504ce09942288051172e300c21987a188f2129a1a8c32b065a1cbc464800f0ede1e144df8c4f1815003e55c852706061b3c007832b065a093c1598c0f180e099453387a114660d424fac303049e1b1c4fa82670fee013c46284990a222ae440885b70b7231ae4df8c69918e319e58888c893eb1dbc4fa84ef06560cb43b787290f0a26fc40e872f18162324627c681189d319648285b91201318e55c8aad0b45318628a8ab89823205c408881b0ee61e4c4df87d504ce26ac132805102e2304262fc2e902e2079a62ec4dd0d9130ae615885098b7032c066810f02ad316623784a69557026c2688aaa98af0b1c58a4c55899a25ca615cc2b119d299e1598a6704ca1c62629c6711871314645f84770e6d313e2df88c6985730b437f88cb0bf6181c6154c4d8b6e23120bac24f05fe05d2625c4dd18930b1c3644c4789b23012610c83518422c02622cae9185e142a61dcc3b0a0d0dc629183709887110c2ce4c4188aa2a7c07f85a8816b17fc490408f816a01440474c2d985a233261fc13d009930f6617850c985b30b44284c3b827a143261cc5bf119130de3e18802986b06a414d4c33849e30c623b87c2985f04240248074985b17fc3058c2b918a30a62db88c6984f25ec36d4c25975e2d82599c24f1665308e444883518432ebc45f4a07849e099c17382e500a604a45034c1f8aba230260ec64d0db52cce1808b3298370ad43624c198ed2079a020c0410f85299e127830114cd305e18286cf04020b9260ac32d065625b25cec2551739304e372832b065a1b4436685a317aa0c14203898487bf0f7c27c4b2d8a462cb23cccbf915710d46398879906a12e1e5ea85a501f71ce407d8b86982315745ea85a312da1c6438b83ff08fa13e25e1c113019d0ef628a855d1572049651d86e4807b049401e80d686e327bc55c4351978625b41c883bd094e17341a88370877b11341c883bc978704bc2af896c93ab049c5ff49b780761f0a3e4c24f06062ae4367840d136e14bc07c810305ce099c3b987888a5f) (ReplayFast.packedGroup 6 0x2fa240fca2f137e207a679ca1f177d33c628c8bec99df0fe42834ced84f2011c5784ceb86ba0eba674c35d0765339e07382f899cb19043664ce38a3a1b32180c30108b125ae319896a99c314643664cdf8a462b0266ec3590711336e073850c99b30d641c34cd786b2327a66ac7c30ef62642669c4770ebe3092668c04f14b5333e06780cd008e02b2666c62f0d79332e0388498999306840e84cc787b21abc1ed4cc586260bca661c6310c31129635f84a499830a7c5ff829c997f045c5298cbd801201da219c27904ea04542194cbb84ea32e61878311004110ce10d80208733158437084a708660e62183c6cd0da218f4183872c996f0b2c1668012996b13a400983d49967130c24a4cb1884204640104bb388fa2eca657c9b5195b1704655c09506a11c6e3e084f902e21b942178127006e03d411487330e7a1d6c38d80d504b61f0a5c2c4fd09f2049c07c8b84995311442d185a5089a03f44c247eb95ae26d40a080a48c8b00643f586448f931f242854ca7849a2b92229c4530a42322a652c11500e9328e337887c981b3034144828b032e021c4214c0d9206303445447a1869a1e82650c119021a0bda64fc41f070d32762b486e0993710541fe4c9989b601d264bc4db018d325620883fa9927084c1244c91821603a2647c10d01d5323613b827b0596063a645c5610b4532260b9825104d125a64b489aa990f04e40534c858ad22a1a641c393190311dc2ac84a698ff163425b456b810a15ac5e44c7981460a8a63bca3317cd30b623b8c2c98cb19ec3714a3f80fa28fa616c569095130962b486e4984711dc2ac84a89843148c54541238d32163c37841218242048c3724c03845e09225ffc23703612ff612c84750f852fd60438bc897e70c4c13d4bef8a321b425dfc4710a32121a343c6870e212eee0f982fa972f08ec1a54b9183e60cec17d4b3583f20be2562c6710dc52a261b2871a8f6b11c452d473f8ab22a3a394c0590f6a2982393c67d0e7104b6198828b025a1b92360c23103f1020e19880830515173e39f86c10e4e1ca424485cf04d1298e2ae86e514a313ec19380d105e90f9e1a783e68f1b158c5fe4089811212a2186c71f0f1a0c32514c32d1669282608281011501016e2b8805a9403156454f49d58606204a4e5ca630d89272619782270dc526de29d849c9317050c09e82f68ff31fe4133498388de01645448a8e8267033c065813302ad20ae23789c88fef285c54f47f186d60d944c147cd88de2a3c4c58a5e8f9310fc28647bb818a04dc0ab47ab897e12623c4c2cd0ebb01c413b4757803a006c3344753872a0e5c4b7475186320c6c01046b188ca0f62357c3550765157e2af8b708cef0bd410682fa8aeb0bd417c8233167d13ce19c82f286db10041b644ab84a21cda251c341014d115e18486430d9d10c612887c287bf0b0414d42658e3209921dec3030a32099c4e584868723164c34e86f0871f04e405243638b820d462e1800c84cb10c4097896c847f11e41c784aa8447069c16281d283ff126424d8119140106f600883d683770df452c41b98c1623ba0dbc4b90886289a0bac569120105c623884fa829f011c03a41298e06233a012c02510a1023e0af81ff03cd016e33b8391158900f6301885a804f11bc2548a910d8900966168b870b42308c01e88cb00b6009427184d50992137c1818027056620e441d808f0ae615a44154027849e0c0c357808f004e205c40887730f0a26fc3d582e70dc620ec09485690445009e181824f157205d428c852b0a5a1dbc3d5883b0ae61ac2012ca29029e0c0c127802502e2053c0ba876f004d05d655c85190371009e0a78ab90a5a14ac1818519049e099c24186b102521e241734025804a009c2b68bee829f0c0c12785a1029e05d40b8c81710221dcc3c289bf1356099417282e70cf21b8c0b88129077905d627987c8829f15b45048a3b0f91016e465803d0b42016c27184d509be053c1598613106d053e357808f029e1ca440e8c78829f0cac1968303049e2f144d5826704ca05c40298c7718f2287c1b1408f8ae2184c528405b807a232c04785a1029e05d440b88190fe220444df81b70c7e18f43b982b30aae06ec2b8805a837720d45b08bad117d06de3d986df06560cb40de8429047e1ce43d481bb08e206dc202848483770cb419587210f9a093c5e38574836f184c22b4175860603fe367863b01fd053e36f832b0606093c3fd80ff102e206440887730fe21e144df8bc51356099c132817100a6053c0ba81b70c7a18cc5cb856d06a105d63d9832b065a10a41b1414f849e0c0c3b9826700a62f142958bcb180503fe18180d38d9e18cc46280b38b722322047ca29007a1b7c1958329065a232c2ab8303049e16843fd88bd0166205c4088773137e26ac133804f18be23042b685690e721ccc3ae874f184201540a781bb0ea2023a059c8bd0656155c181824f0b422ae43678c190a2218f431980d301e22ccc08180ff01f21dbc3ba87850ea60ba40ba8571182a1da40f3815d0fea128c24c8495016620d403288c506f600320bacc6515d2269c0238c2500e9034e297856d172d00f6181824f01a6138c26a84c909be0f7c0ba86e5104a208c3b98a3313da1e1c55c86cf18320b94173863d0c6603e438f875b0eae0acc41c883b0a3200f23abc24f060603e439a876d0e62))) (q (q (ReplayFast.packedGroup 6 0x3aae497867b12593aa629184849d4f0b2c7084e9d91ca3a744a64ea5859609d2751c955121615844944e939d262402750c9210ac2240a74fc94f120e15844924e9d8bf224fa74dc39311753a664848561124d3a5e43089310c16252a74ac60312693a4e2b0891e9d23148c48f4e079c0e2402747c6cd1d1b22f4745c5231185368665c8da09d1304fc09c82fa9d0f04e402580ac9d0b16dc25c84b7088633aa691c7b90ef6348a741c7c91d031edc28647e9893a013c3f44e7f9516121423888fc9cfb05ec0d046978d2e1bc273cc4c51cf201c424c841d15ee1d4473dc18504f939e60388dee9cef0e942f6432186420f5273acb7b15ad39ce1a085870de1083609e82fb168e08340fc4e55835a3952738c031035a36ba737c75501a939ae73582fa9cdb144c52f4e6b84620a8a734c303165d367e2608d9e9ccf068c1514e65867e398e1a080309cc3126c3ff80749cbf127405c84949cbb16b42d584949caf393c2ca8e569c5f00c41d38e2e9cb70d0404e82a29beb1a746fa4e59812e0a821dec05911460ef44674e3387520032051c0a31c65395e7278593006139566d7836298f30d0463c4e53936a394605083629c9f028425e4e4d8d1e1a4401845eb8b2a028c2f584bc9c970af45824e49857a279a723c1ad1c8b2f5c25e4e438c222172720c6f5127d38fe0ea81d30422092271ec2bd1ab92bc657880770036063a71dc9ed163538e621c83ac9c6f135c6de84989c6b06b419f829a9c671a7434f80309c63085c1914e2f96f612f2716c3a1097538ae19c86f09c531a2c713c2430d7938962378ae48e4f19fc3934e238626347413b806d0cb538865748cb3022a107c0104e1f8a16141c06f83f30041387616382c50025386e26184b496830c545a04e1989b2385e16286c89c2b0af421942b1906a0ac44444e13867e36a2708c17b04e9383e17c813b01d5383636d8e0b862e0c540104e0987c22612703c603120d381619c8d3f0de20a8c16188209c0703ac010813b062a07b417946898d121a2c0184e0180ca346a6ffcdff10b617fc4964dff8be2182c42e4dfd926a182c432430d840e0c32647c2f905e604ec6474dfb88de30de61b86c49bf311cc23a89709bef1a3c6fac3a30bd937ce48d8c2512a91ef616187bc9be314f429c80209bdf131424d4ded82221d726f5c2bf1bb301c46ec4de9842e064a6f3c5c1001937962dd8c749bc7086413d4de18b1e16440184ddf883e108424e4ddd89662da26edc9cf184937663ae8279042e375e08c83229bab086c10c827c9ba7148c56f4dd187aa0f4c27280129b9f12d425e84cf014937362fb88c69b9716043884dc98882371e28789bb0a0e37160868d6e9b8717dc44d4dc1896e36fe02380a4968f050c5a34dbd8a86151c0104dbb800e26bc16080470f9536e629c850c9b6f18b42e3823303ed36d608b82769b67050461f4db1887a0d6c1fd4daf81420a8a6d6c3ad1b5700240534da98d3e1bc26b7c1391add369e08781549b4b18cc43e4da3828604ec2854da181be0be26cfc3a10969367633d887c9b3717bc43c4869856221a251bc46f146d366604f800c8c87205c3d98a8a86d704fc02643018a46158454a846f104a208c41487b3146627b43ea8a8b1502129c36686d119160dac08083970c860c026cbc32904aa0a426cac0910019364e0718aff00192ac655886cc9b2317bc43f4d8f899a335a0d0c1a103a5363626484b48dd31f0c41186e89b172ac456f4d89842e0bca6c3c2551af521ae435825510d1361620983fc9b0715642d14d819186232c46288bd1aff22fc291863b1afb11bc6bdcbf90d9935e645988ad0bde22ba6bbc50f0a0e04340744d75803615526b9c63b119535c602c8d349adf012c0744d6d8d9a232c6b5c63b118935a62f985ef11c1359e43f887b0bf221ba651c87f194621ea6b2c5f50bde2182596cb2d11da14644874d639ac2143c283810d083215526b0c437081e11aa6afc3210a1e141c086841d0aa935760d1829a9ab7055c0ac810f0022032a6acc1150649355e16282fb02d206c21c4c3d707b2105c1c44d55845e07526a9c01103a9354611c803095c3028c25b43bd88e20ef2012c6dd0049003e12f800e930709344c146a385522b82350c10900411546350802f0d4515362a6801d0aa10ef612783bc804b097c01249838552260a216c3530859340e25f87ac86db0d3c1b64cd7887a340a2e9c5d319ad0e3e025838e9a9f0f5c21c83da990f012c6434d4d80ca01326a5c3810939274e4e984849a9309543e14d47800e060c5784d45809e122a6a1c55d0a2a168a6a0c9c7151534fe19c829a9a7b12b44d98a1a9a77026c15f829e9a73001c03a4d378d5a1c424e5c523139534d618187f89a67016415482669a6301c4697c2c904f134b640b87250e2934ae18186ce9a532ba402389a69a4f1374692c2cf0d91348e2528a8e9a4311bc56e4d1f82ca063a68ec3130db5346e26d84989a3301c424e4d1780e209ea68ac19f0535344e16484db00e22d322afc3970abd3446126828c9a1f1f0c3dc4d0d801201d2685cab30dc53426363829c9593158423785231591341e0b1818e9a0b075c0ea81630325340e1ad83ae9a0315844c8877f16e133fe126826699fb11dc2b48a5c99f7001c0744cf98dca33de09584a899eb14b436843678a560d9c2424be9886a) (ReplayFast.packedGroup 6 0x189606f86251b4141861f583ef07652d3627082c900da054c5a6505fa08637c282ec5ef124929ae1558a6aa0b7043c0888276a0b317bc47a4ccb89b6332a7fcc50f022e3fe282bc23305e9415612787f48e53093c394505383d20bca828ce830939413e18a904d83de0be2825c8ab049e21da824c39316e1411e0d18030a08b09344f0503f8c9640fa821c30f1e810dae7fd836b006141066da80209b433684010503f861e09140f78185043940f6072903b8cee402281cc0e71ff627ec17d90378b1a07cc01850359be2387a817ccb9205d40ce3a886daa0631ea422c502f85ea0bcc06f81ef004140b64c48e1ea0570fcc211502988161b3267ac30b19e933962938ce49feb134c7fa4d1f8416347a813c131020e0552812c49d09b630ba811c0a1073a003270ace151d763d9a810c8af0cf622c280fc86d1a56233a80ec06b0939406e4598975113540662be850a904f1f9c4134fa19f4231a280bc52d0a561cb24b2c4db12c94056049800ca02734ac436501190de0aac4454ffd80e63ff2807c303049e0b92806c6710dc5402e6f887c8a01337c42855003a0062392147c197051d401e1fe8cdaa00b16ec006500391a6148c46c4f0f9fd225da750c337066a00c2395c9bf0e563a846328f0ea0030bec11e8fa29fff34740c58988947b28f43714ffd9be212727f2c0e71fca264a7fdc0e7132619dc17a850f1be23c0408c8ff9882615527fbcdf11933127464c84949e0314cc7804d899b1206327fac5310929303e1848c0e9fe70c243684ff1800e039c4c9806b1fca14e47f7c18b1dd93fb67278de49fd719dc6f84fe987ea00327f3c3f5006135d600f8d749fcb143c2098cb91fc70bd417c823303f13f8610b83249fbf00c4072850e9fbb27b47be88ce9dbf22fc2378ede9fb72d844684fd999723e127dfceed04163efa0bbc861129a24c4459887f108e05dc1598968933f0c544cf4fd78cf6362a7eac8031fa727b47e8cf1d119d3f3e26e8cca9f9b3b944918f7d165e3e1a7e5c4470d4d3f2647288650c1a24d27e3c8930a4622327d2cfa512453f1616c829c9f8723147e0c60311953efe65c82f29f7b232454388ca97eb2fd441a4fbb88de29727dcc889159f0abc42845058a0a2b3a7dbcc6b10013ed633d88c89f6719c43704fb18a0e142c20880df0041213e126889b0c0e213a3f0c6330fc22cba7d7c90513fe21127c3cf8711e93eb60fa82fa9f5723147d4c63511913e9e1c18eec9f4b148c4794fa381ca00c27d0c8c31f3f158445f459b805e166a7cec5ef11593e6e0d6829a9f333cbc6604f97904a2d8a7cac19710a13e4e41189ed1ef93e467928e830f6e3e3e0168eb29f1b0b0413c81670f953e2e29188ce9f133d344784f539ea6242a7c3c94d0a4624927a6cf4d127d3e1613d8275059a01da7c1cf5b0da13e067828b0d088a0eba7bfc09700613df678986cc9ef722fc23788bc9ef32c044514f7797a61b827bac02510d93dce0438b9c9ee3135c6654f6f896e3db622183ae9ed7012c0064da59b4a21fa74cc8b71156148c45349539d32254a5efcbdf11f53da6037849897a72f4c4654f67857a09d27b2c8bd119e230c61088be9ec7005416a81cc9ec3240c54788429ebf23b447f887713fe20fa7aec2e905ce08840f34f5b9dee228a7acc63311913d5e4458a5d112d3d5647888e914ba234a7a9c8ff0a4623a27a8c25511113d3e16b87ca9e9b148c490483185560adc4184f4b82ae325a354c02b0d513d264598ab910fd3d1e071800c9e8b18ec6954ec783460a6c15182c31d8d3d0e3788f350a0d3d060c282749e7f15dc25a4f3d912a17bc44d4f3b918e3ce64628f378bde232a79ac4410f6d3cce18182e89e6312e4797c04700193cb646888bf14f2230a795c4b91e530284793c5c700193c962838f230a192bae485893f14ba2392435caeb10d53c8e09e8eb29e4306b41514a13897e284a78fcc0b070e10742834f1d918a2b7c46446719e3a19d433889389e3b24ec33d89429e37232c78cca9f11753c5e5ed8e1a9e2b08cc117821c9e27232431988ca966b0cd459a4f11912a0aac43c4f0f920a15844914f0d86963bc60a18ef09e170e3c25d4f098b8e3bd2783c0310d120fdc3164f058b1612d2781c8d311da2a7c47a4f018a6e008277fc117023209ea77ec2bd04f13bee15f82789df304fc09d8ef49def0c0c4364ef5809a0032777c2b511990e2e20e838b18160e1c29e850f00123bba779c6d1119d3bc6016813b0f6e143a777c13b01d13bb665c827a9dd7264c76585069dd300c421f8cda9dcf2ba42618047097139a645a894512a2252c73488809dcb1b4429188f3165e23d2771c4bd096a13441c74ee188220d5c1c24edf94862a2a76ec8e3127a17e44a54edb99da0a7a76ccecf11a13b5e45d88c70bf2232a76ac75f18c93b4e0638295019d3b464df8ecf919231944634ecd805e0d0a765c357001936766ce887a9d9322cc69a887e9d8f012c0534ec5859209da761c19104393b0641186e49d7f256c4664eb380923aca407c80f0d9d3af65c388a29d77007400f83229d7312bc1d64eb5901e3ad449a4eb786760cf40184eb5928e18c44a64e9f8dca1b8c74f86751d4135e65c38d789d6704240744a2d849e28b203cc0cb019a043c03c4eb191ea11bc4834eaf93fe211a756c8a908de229a748ce9111dd)) (q (ReplayFast.packedGroup 6 0x3bdc4df82551e5a22826becd7d11453bde40b8811137e3cb45ef87369afb22f4461852321a128a61668b148f17228c37c84750f1635f445e85b91dee3f3440c87e71f1221b41278a289afb0b0458a8d7e8f171be423a88bd0f161b246b18f49196e16e443588cb119222fc46186331af93d261ec83db0d5e11146c0cecd0de11e2e23a86f9117a1394363878b1aff423c40ecd7f0a151e2e77b878b064e1bc440e88351b02048c84f4d819f9a205c40c87b30fce21b47c48a61117d20762dc90a28f171e2c4358ef705ce03446c0478b8f1620746dace8b1f05360628585111f06205c3d9886d117e35ce53088349a430b3c58a447588ea23123b3c2550e6d11d646384751e6d1ca61c6844b07a511d638284748c870aa441a4475919e231423a87290c860b0465b87671abe358c5e68d728ecf435c4514643918a230c36484750ece134427288bd0a46190c49d89031a422372321cf870bde190a6bfc50f1aea104c6eb8db50aa91d9e23a8767154635ce4658d718c0a22ea3b3c475117a148c6b988170f661ca43b386bf220e423c243804f04f2085c6eb850a8ecf11d46c0472988ea3d246af8d631afe23144638729117a0a943b388ab124a412c43b883f0c7635c26bfcf49118e0b3c8794767a15213341ed8e1d0a46228c2f787668e53230c46288bd0e520b1c465886b1afd3e766be88be8e53148c15288a310da22fc41a8ef70e513d2646390cb1186231c23a88bd1e9242e47ce4f498a4628a223ac6f908e929d645188c511923bdc53a447588ea1c32751c95512163a8c838476790d621fc44d88471e920c0c15480590ecd44162f790ea8ed741644774475918e230c467876b220a22f42918474a20b0b2c87950ff899a0e3c25b476b9186233c87f876b117a1b2429184cd09a2442287fc8cf0ed622f429190fe8ed7231c3b590cb8d921334854d1051189423e885827704f23aec854476b919e1dac35686c92222432c285910b04f209dc7c68185211d444627290d311a1443e29188bca217012408480768ed7231c461910b0d92144423a876b22161b2425a8d751bae0b2c65b8a49073a293c1ed84190aaa045c77f8167191944362fa88c4949329244625109918a4424436510b918a1dac2669104a20f1afc4cec99d04ed44162f988baa1ff4344451476b8d5a1dac86586c905820b1475e50cb9146441445e476b8d8e1dac45184e90a2222f488390cb21a321b41278a29119d432e6ba8dd704ee09d408b80770aaa001c0048047083a10640c789af13fa070c11b83d5069200b41d9476b89ca43442728511117a441c3b586bf049e43fc4398879110a432c43750ff89ca35d46eb851104ee09d402780b900c6121c4d787af0f66058c5178817001a43fc2e2907a88eb13bc45188bd054a2e1c162847511a1442645e88cf1f06205c3d99103917620d402c8aca94533e0c40b873708de22fa3b5c8bd22061dac86989348ed722f4869890b1d461a0e54a88e488eb233c5b0886b1f063bdc40b88110ee61cdc4df878508ea319451486e305ca0b9c43689ab0d06023c5e2876aa20f22f4463910591a2233c4628889117e0c045205103926e2f7c473836921ed434e45d90d31189434645c90d11159440648f85f510b143fe7518aeaa1bb437449d50fd90f218c443e50fb801242f428750f98142330287bca43090943d637f88caa1e72314878c5f510a143be285850719ae3b8a876c5ef1189437686e8930a1d717e446d50e9846e06ca354c02d0d51439e210866aa1cb062c13c50e3a1560d7c7328dc513f9438629884d50929437e79787caa1bb17cc47050db86d2239a86cc211042609ea7c3c5f311a9190e4708f8706d2190c6b950d79ea236027cecf9d1165435626190c8a1a722f445f85232195434645488a7114a22ac74c90caa19f0e4c2b08b70a193432425b50cd8582171c7c68cc10b8a3cba796c8c90cf63cb2865c5611529432625a8cd71b89431e486867b1209431646f867b11cd3aae7558936a18723cc33d88fa9b8b141c6e2850e9afb148c6be50c1a0aa21b285fc8bd10da2a8441a50bd88820ff285dc01d07f942e6127886ca16f062477e50b58a7641da859c8030fc623244658cc3118942c630188c4a15f37ec45f50ad95fa1b6a766c02d1d9942ae016800907ea03a428750a9842e042c0105025a04a12523b5c76b01ad429e4c486d9214b06147b350a3805a00ac35250a182a616d284fc69b006137262228dc89f1314447c38f89128e141c319909e94ff012c53f850f0826142a84fc3dd164542767c390030bf23e2284dc135027e03326b9cd730d993ac67588d491135426645b88f91216227c23782550fe9425e19d8030a12b0cf47fd800ca127195c33180df201142460988030a11f042c191508d8826143a845c50b093a04ec7595077a0ee142a844c47b0ac625c2843c4eb0935420e84188da9fd714047f550859aea3f927d2c49d0f9609e40bf8df0928f3e944a35083925a23bc7dd8900a10322bc45488a51d5a297283fc80320fb27b4467907b9e3a3a447d288bd1ba6230a83cca2d114541de759849c935726ac4364adb81ce2b6c6734ffd80363ff283ac8bb06d22312839c095001941c62378b98a0df12648358494a0db30bc24c506b985e3a0a834c1ef19cd2e665c78b98a0cf039c006506589b61252831c3f31c15) (q (ReplayFast.packedGroup 6 0x44be23a8557199a3f1c45f84750b22163c2ab886d225e230a898c5b9219944be160846f0a4600c419f89fd00fa12a43dc8ab7938e27b455b87c2a25b0b14894c6ef1aba00c27e3c8cf22523f1c45f512b955a2a7a7e3c46f22560954449889b1f8e20ac445512b9d362b92894c86d117e28a4444846f21a729c441a4ccd88ea1be437f859b15e6155c436912913fa0504018843b088e233c4fe83df058222fc66688bb0be61b2486984e90b7a02e40d881891df53336237807d0d9213942548ced0f72058c4f681b1223a06fc66651298aae22fc23788d1224f2d744128f510e6d449641a88bf08de29c4444511d9d161b3287cc1b1031233b27d0ce3d21992f86466876791463e843b3857b0aae22f445f846f0e0a2f82869c935126e434c48f4767918e228c88e88bd21f21d9a5f0cbe111a1448e272801116f2167c0a0813715cd2f865f08f768ecf234446586750ecd43e687c911f8de6233a88ed0f922331bfc4675105883611aa87cc8a3117a22fc2378799118542be23c839515c91fce27084650fe51c6e238871a8e5f19fc397430798320c1a7a5c0111e953a7e36e8e9e81df001c07750a7800e43e25edc58d17b541c619f8e549e131684007420d8286083273cc5c51e1138861648e789c0732c47104a07886a281a312c62500410dae073836a81df380c0774a35872e28d2812c53b20493b1e0158ec6841b00ac1064fbf803e3efa7c8c4931f21360e2898d829b8f162c6e34d35849e34d25eec1ad17b93cce1278f329e7f12fc79f4ee99dd2264a710c21b1c4141862388e6ca03714ec24a4eb984be3afa65fc4431d710f9e20083e6992b124c65f435786ae3252658c21b19611e6612785230f313e8623a88cc9ec315845884bf997f23e0a770c6f1053a1a543498f7e9d6342bc4664d719ae2231223ad11d08ea363e46585b921d922be45e88bf0cea2c044128a33106a3b7c444481d9a423af23b3c8c3117e15848384475a23211d4380881d0ece1d0c16782cd1d791d9e40e911d0ece0b1c36484e51dad1d9e463881d115e0b3458a8d8f08ea447440e88af059a1d9c75881891afd3ac62838ee10bb619742194d8fa23a446440e88af11a219c46c782cd2209363e459901b178f3ac441148af88ea1c0488c886b11a222bc45f9119223a23443388b01104a21ac45ccbc7117920763b3911f103a142c28388b91633012c6f248b9896e363c25e481da23e1d9c23a8701223a207458c88b911452c6616086c90a16141c8858d6104f209dc0c485d70ea2418465a48b9917e11d438088b9117a11bc7d08be110d922e688c88d0903b11d4380911d2232207458c88b8903b22fc88c911d08ea1c047ed88d11d3e209451988bd08de222412a8edf103a210a76fc08717ce230a36bc6d716921d4258cc8ab11523ab44598833110e22c42b08b1914f52e567b08896915f22bc45588a91d5a2e523b3c475223a44644c486d91dbe448c16690a70e861d9c0c582748ecf1d9c45150a7859a1b644c490a70d9209d413b817f017233023b3c8d10ce22c0441288bd224a240c44b846f0ecd449616688cb220b2c5488251239dbe11d436a86d9131214fc380911d223e062c2ed85bb1d4a09d413d838500261b1c885850f1ac21edc21e83d8a1db43b44635121908644462f788409dbf447c23a86d513121444380911922223b7a811c4cd096e408c25a4edf914621b445e824f170e061c2ed83611dbd444688881871d7944462ed85bb14a6133425b84b50742444288fc8c5223a232c2f788c6a23b1bfc23a5101a202248288cc6f308e91e96468878b8ce2228c58088250efa2e7444444758f1611d43d284c9096e446488dc0a11bc944663c587a5099212dc03e84750d921bec2dc82a5222f228c468911596c222247679113953a2e723d2c7a50f16444c36390c8a2271e2c23a84cd096e12d41d085b9222329fc6f24d7f9afe18042fc88609aff23842fd88528f4b1e2c36484d11afe1e92884c0151afa439645d90cb8c022142840c8d30bf223d23d2c47509de22f484085b9119e231c46188d10a463e0c40c881110361f9c4df87d517aa31a446485670cf621b445189bf0dc64154195847312da078e3d28be303c629a2840c78b0df22a8c76b4f8791e2234c30088549e9317ec4324c498a4629e441288230f661cdc4f68ab7956e441a55cc1891ecd287e55c8a1f14c1207641f881d10892e56458881d8ac22e6a3c5c78b103a2e541608c490d923cb684785b10a153bde2fd88509afb062416585bd03ae074c12181b2903b228c6be878b172a207446388cb10da234401282c50d92137c7e64c4989c631225cac81d1afa228c45e88bf111223445e9846f172a2c026bec6fb0f152076382878b919e231c865878b08ea16e440e88ab115222e42b08f2d1366420240ec4750f1635f42dc90cb1e920b0436484e9117a230c45f85230b7616f440e8ef70da244440064ef78a46205c77b87b3220e2a0475d810b009e43940104f498b7222f47a488ff112611bc12a91089e93148c2dc85bb0b7a3d247c386d1001a0b34888c2fd00c609da884c92b0ebe3cb286bc3611841434637c904aa1971e2c85cc6f91dad412e4658fcd8bf222ea3c5c8a31afa28a43c54f89859a1b223c5cd7d0f160b046bf478b8f1622f44618f87906a22fc237888911a215845384f499022) (ReplayFast.packedGroup 6 0x2fc41638ba90b123a8274ec30101ce3a744fd82f9206e2b6a74ec6d91c160fcc66d4c7d858a17142e3800d0ffa039c050833713f631de50a829e96bf2d7c68f4c49927e3d244a64a8998fa2c42341c5070a1e037c2aa4091812222fa20dc1891d4904ae3d98737090a096412b8a88812322f463b86f90256106c63b86ff0122231c46788c3118a148c7d486cd102226fc3418f61119104ae63b86f9117a231c0958c770dfe0244165841b118611bc62488cf0a462adc41188d11592177c53c4c4998923ea44674c4988de247c49b89351d5631226d0cef7118d1b4e48f86d3126935a619c8d1498ef106c79d4867a1ba219c3028d6911b9219e875892c8d83250449b86838bea219a048cc770b8e1be409586c3115e387c1b5859b18ee1b0c457812b08361bfc04890cd1c3e1a0c344836b01ce0d2c0188ee90cee0bd421d8cb1048e1af2341c36b168e050c6d982fd0a0a013c793436b81ce2b6c65a850e812304ac63b86c3115e40fc70f80e70122166c0f9850f07e63682048c6c3115e04ac20d8c770dfe3c1c70f80e7059617140488689069600c4774902f1ff60bd42888a4f196211742ab8b6705fa1af445e836b04f2013c74e436b84e6072402683d500fa11bc5e487b9156e24fc341893481231b0c457812b083631dc37f8f071c3e039c16586c9207e00b404886c106d613a47528be11976013c23183cf05fa1924779902a9e0f171436188af001a3c1c19a8fa09e0f3ffc34482cb0b8a00c477483f71e0e3a9413c8cb11e5e18b417589fc9e0f3ffc01880e707ee143c21d8689059617147838ce704ee188c79786bd037e26ba783cfff0062039c1fb850f08763ba43448cb11e0e1af417581bf07bd3ffe19b809d13f93c9e7798cda946311bc5184ef38a2222f474eca810f66205c77946c181ce00b4048836b04e6339c5a386c086d7039c0268b6906d5024603180910099387e2e2800c98ef106c36188af1c3e1bcc63b8b911e4e00c270fc6c3115e04ac2e285c70e1a1896189862520d20032312c9891a3a193c312476b8ed623c265ac3f319711b060738e1f1ff6143c17583f32081106e7ff86f91ffe16e4360841b1d3a22f220dc5bd0b761b0c457812b132a379484e841b059a450400f8d7519b6264c21f83fc883716f42dd86c3115e09e413a8cbb0d92018c18784e91fca0dfc5b385db083632d284ec0e71d4a0b2c1878fe50b1e1644377803105f608ac11881ce9d3b16f436086c3115e04ac7ff85b9132a37940c586c3115e039c7f28fe30aae164417e8273009a01f40558bc914521ee44f68e9d213a1b4289ac01d0036199a360c6c3115e04ac7ff85b905820ce469f89fd0b7616f46f28f2f01ce3efc36082fa9fff1b0c457812b132a16e47ff9135227644f42de8de501ce450433b8657031635d41878da31e2a3ba28a0cfe501ce2da47f18271009944fe65c802101be3f8a89ed13b025616e47ff86c3115e16f489e801f0b761b24274913906fe118c0c48cb516ce3f94006513d997232ec13b818b22163f8a89dcfff02560b342dc91350d9228a489d90e5a1ca231a89dc1891afa030e0618d2ea26b1b0c45782c10b7a1b242dd913509d244e40c4818b0bae004c6608c871bca3f8c7f28cb916ce118c1ea5139997644de32a8b48a26b0b042de85bb226a062484a8cc0a26b16f477d913380c600327ffc12b0d8622bc4ca870c94c332e465d8277031601b4010499586261bcc2dc8a61132a1b542a089891ffe3e140738ce7140607a4873cf0d0bb526561898d1d13ee197432f80df1b42280c2ba81f1132a0d2a530c5b906260b042de82751ffe27dc06f8574825722fc09588c682472e440918ca7006114961288004825704ac2928a610df216e4465866f11912986468867b0165149645e812b0a4a205c41288c314c2233c2918a7911a216e446486f91e6f2b044654a6191861bcc53c88d08bf319dc0fc4525917a11bc09587b3146621b446185f910a217ec30088cb11761bfc467852314c220d462b8525111117e64618f370bf23eec465856121013cde43688bb1a42230c23785cb106a29844ff8523119e1bcc468856117ce1e8479b8251173602ca79bca6113fe020479b50958126379279bc521000914961268736829714940a585a49e4f0cf46534b918602039c5c84ca781ca3eb40158591212a0fe47ef4c778b1e048c1fb869912ee143c6ba90e705e218b2095c8c5118e3cdc37f886d119e22fc37c88d1117a231435686c3115e0b6c09588c286031714793412b918e148c653830114361e340958c770fa5355e14e8d570545329e2378a350602286c53c8229194e0cca897c29d05460b140d84ca78ac211bc2ef8ca6929323ec4958bdf12aa22844a48523049a35ea840c6f911a13f1e451886d118e3f1c23a85570e0a3ddc4128a33225e0b04891908111763eec45f512f88ea155c7e388bd117e11bc893512389be1b2279cc8c70e0a3ce27e3c4750af623423cfc2550f3d22be45788cc999b06242de8be183ae074c11681b2915f231c4518be1117a22bc45f8ccd1f8e11d42cd8af310da27f403e846f0aae12a451988251eee2342457c8af17c222f46668bc79dee232a457cbe108ea22f46668fc70aae2f1c7e69123115e23425e3c94f178e3dda7e3c6f308ea16442c78ccd0aae3f1c89788830062253419f8e3d1e91))))) (q (q (q (ReplayFast.packedGroup 6 0x22f45fac8bf17ea2222780c0610e02411c01785b91bca00240738f8b0cee0bec192801d1e020ff47ec50478e02411c01885792229411e2be9114a083324c0eb501980c21c1476b4fd985de143258bcb170dc93f5e1518fc7990e0bea7dac2191fb13e86123820904260bca7a4c21903253cf604388349e0b083c77982f88ecf1d9c7e34e9b802a075a699c24d1a6537764219111108d33360c58fd898ef3a6c45f489781ca4062048cf3d112d018604880610b1611d463b84cd1e0a12dc1d0839d0de61be46b18ca700620cec7fd800d0b7a357c66680a51b231b2405d83da999b13341db8e1700262f3263bc0610df231da653c02d13360cf465390a298ef219c04880610b1611d42de8c770b720244030858b08ea1bcc8778d75199a07e46f28f4916b6339a666c6f30b160cec88a4c778b7a1bcc2c583391ff64012635c87b1b2221e25bbd0c311e12a8621086668d830aa4550468396c623421dbc09b058e31dc5d4407b8486068c0ea406180c211d42ab807b01221a0c3608b77179616e43c788c718d60a9488484cd222e01f425c838d11a22d8c41287dd076d31f654e8b6298d72a8c8844bcba1e6231a5bbc6c10d0602444e2902b0596133400a8ccd1bf11b06341809100c211d42c685890582437425886c88d07018423a855700f61a0c37f88d1119e230c5b1882313da443c7c146838122018423a8ebd0b1a162416290470d910ede44488511192065c507406180f62f2c04884cd076e1bfc3648b7700c232dc166868307120e841ce8bf11afa2a6446785c90aae1634018816718fa0bf463586c098fb3e1406f8f8a97e3171c00680e706d616346ee8031009a09c47c54683859a13342dc85bd0b7635f400685890b1a039c0188f8b197209bc89b406196ee2f2c03d8091099a1b2437f83b705a22fc403088cf22022344341855718f91a0e26686c90dfe357c25b84b501760e841ce8bcd08c60ff434140618dfe133474885890b1a379407380950062013403086631f162d6c7f08cdb0f6e176a7c5d05705f13a4625b80951bc92fc60488bcb099a01ec3648b77076e0b4437f85b90b8e2fc42ab85890b1a171400686c1119e3a444614bf1896e17148394b7781222f2c266807b0d921bfc1608e1d1f162fc41c48a9907420e740068ea102da0bcc5bb8b5b0966141c6af83fd081e2f325f8c5bb0b7a2fc27c5c0910b8e17145f8d023001a2fc45ed4f498b7a42146f24cb5996a18b25e5c3b721c92b6e45d88510c1a23121dbc8d115b60edc048807b179613348158e170dfe35f44618557119e31f645e8523118e23147eb88c895b7024403d8bcb099a27148158c7d0b8e1bfc46188cf15b6155c2c4858d161e3a4681c80e700620c9c11982f90dca0bf441189ed221e1b42587c00d014a2c3a56dcfa1001a264c5ad8fa115b60032635ce9118d62042748c6d10d9e251c31a8e909bf342a44634bcb918e42a41dbc8d1012201ec81586ff17960edc1da84cd138a16e46be855718d2172c41487d5104627b441287b3118622f44678835119221b429186cd0da2052c52f8059061218dc239848b00321e6c1b74d7d896a12dc7d083a120810ede1db88c6877312d425b8cd71e910ede461807b0dfe02445e585b9205600546be909d104a20a43d987dd0faa0ee48778557089a3ed41db444d9f1622f21dccfb50a220edc2b38565117a222445d883510da297c02c8df90bc60ee424543b78b4a168c45e8889117620d4436844d14be052402c8df909160edc2f1509d98ce155c03d86ff213a0c9c88acffb1bc9427663288c89ff31adc0ea4bcb858a35742dd85bd001a039c05087fd009a0cdc7508ee90b123fe203dc07b11951d861ec83d7082e11aa03dc8c71dee232c876807b213a024476b84cd138a40ac46884750aae2a8c152876096c322245ce88a28ec32d8c41285cb036a16e433888bd118e1dcc4358835114622244369115217e2d845aa8bcb1a6601fc0cc871305fe1d840bc513b937e2d8a87ec2cb199943ae30288c48e870b1c3a1509da13a024403d84750b1a162487584b11d7a437686e89aea1d7427403d89e91d794276048909d099a385a84ec2c5012201ec23a858d0b12385c26884b1002a427286eca1513f9427601881a31aaa0a82823c4b1208e0a7a03dc07b0e1935fe6bf893b10ba184c46e5085812242148775041871e36162878d850a1501ee03d8f3a96ef2ddc81fc16b05450e261eb83590711357619a8d5ca06f2dd4462502b859e1d0a74ec6db0846382a64dcd711195265687e887e80f7326c2de85bb132a3a7404884d1099a003403d853f0a8226245298e0b13ee339c10585da80f7039c4c98cdb0b1212c41fe804d003a01ea7ffc5411312294c4fb8fa9830e176a64dc5bd0b76265474e8091001a039c7ff85890b1a00c464d8bf11f5216ec2de800d01ce3ffc2c4858d00620254742804d1546030481b8cdb0f6e35845e64bf181ce2fc40508335009a0bd408a807a9937024474e85bb0b7a00340738fff0b1216340188557132a1b2415282c5059e40dc66d8c9b205540de4c486d903d2339a815ccdb0f6e176c0b788d118d220948158889049a21b2815c773217d3ffe25a84b714fe10f42874fa985a21b227d0c4b5096e0d6c7a4c38f0a1d3a7674e8f278d961c32783c33700613bce10d83249d3b024474e88ce97e3) (ReplayFast.packedGroup 6 0x1abc4bc851102ee233c6cd88a3118a3ff63fd88509b37366c43d46af8d5e1d82310c0b70c4e387416386fb0df242e47eb8e19094643342e3819109b2398431083d700122d9a7ebc4d90d920e0470e8d4f2279128e05b90b91c32136437c86f30c4e0b1c16084a306ea3f5c7c884990a2243b40bb4fd7867217240b6816b1fad3a4664382a28c4f281485c44a3953242e426c84a31cc1188683686f3016e359418f86f9093630bc28786270c4218ac378821d067e092a6bec33f0de1359619c8122994f3a0c80e4bff8b1e164489444a3816e0b0454c84a302d600341af8bff03460d647fe8de121c6417c2834bff836208e45ff8cc110421bc2251c2c1135e128c14d40b7816e1be437991370942162c2618ca72282451c6be8e911a4a23146b28c2aa28f44dc2c586f909860ee46928d7ea2832e442e39141006144de05b86f90df644dc85c84d9070244f42c78de501ce143c6b08474a283163c1fb850f17971714833411382ae043c0898498816f45048a484dd0d920b3c8a389a721aa02dc6f78381179545268a086f9228e130c86a8d8f1af9451e37c90b91e7613648a086f90df6311c1c0913d0a72126c0168ecd0b72379475990fb0de141b68048df120d935567668343142a35528a2c06509353e2626e8f88a2873c9424c4d23902e27b45198d2316e145062c7858b0df21bec89b8ed7227b136462383810a7233a423583d2a26f1be479d5123919219bc46350ef89b22712873cbc7118d42ee4518d3510d9421660585d30c5929d640b8a7495e31274792807506be42ea518caf10f95251e4648bcf104d12be1b58441095e164419e86970b861b4e07286a7867a445a257c4410df211041b584af0da60ce42e186a70012039c87382f50b1e00c43798e3517220b041c446d3888243bc2c7858b0aae12bc1b585c30d4e002407380311f161a7c19d8b9105fa28943798231071217b42db838d075a28a445e8eb501ce02ac026804f0da6251c84288ce928f24144a38a30a10b29cc84288169f5f0b2c7d750ef895e439c813505ba0b6055a873c36b0882401c00380e7132600c428783f707d61bcc8775007867636a2738cadd11751a9e6f3836a895f1bec220c36b0882170c2df84af01ca050c88b44afa1ce12bc35386ff06d616fc2e185c10882401c2c4836300620cd473850078b3e166c00684430876111c0738ee90bda17e46ba81a7048e2cd45adccb10d7912be87386a70dfe0dac2df85c30b8211041b180e7149e00bc348859b1f160e2425785ed142a44da257c4b3095e013413886c887132d645ad9006817716dc1d284cd071212e436480bb0025439e38286a69f9726245ad4a4f869617e2353c36b0b6e11047e586a70886167c1d28c9a909f213c13346a786d616dc2df85c30b821104353802f0876111c00680e71dd217e452790e69f970dac2df85c30b8211042bb857922460eb4353cfcb142a1a9c2f64fcb9f9600c42f6800d226f08c45124fcb9f9608d489aca250019448e1b584410b5e16ac2bc85bf0b86170426f86c90e02003401880e719b63e2c5e083fd07b632dc5ac5117805617e2559cab30dc144564f691098d9a233a2fcc5f905f540662718d2488830dac2df85c30b8211042d8cabf0019110680c870106d6170c2e0802d005e00340738ffb1326143c1a58441087a17b414985b10d911a8e43c8901112a1a8c4205069979e23425e8cbd1126d40661b590190dfe170c2df836301ce264c55f850f1aea00bc1f59068957f039c55f899296b300745ac494992922212877cd7520d315540fc811919cd4066834836b0b86170400680e70a1e10f42208d610b6e264c527802f005a4064873c34b0bda069c6e88a4ca11b07b417c506986d616fc813906901ce2afe8468abea1bb0f240e846a784761a9a413c619104e1b8a862c36911a91b4e3698900a1870e8c6e850699326409e1b1836aa0330dac2e085c3001a039c7fd89930cee2622318c8c5119218c4465500d8c0a21ba7dac9930019260e45e88bf118623444368889106a15844c14faf8d920f240ea4f93858a2c127accc9b1d5f16dc1b54d5d80163baa1b5c36b0df60182666c4410a1132d633580309893431446e4767990e0a72335c2c51ab911d621e83d286d70184382806106d615dc23a8f3b0aee13242de866b1d22408c2dc8d7c8cd715dc6c68cd70a13143c0738de486d70184361876700c21c1479d850918923abc1b5901900c21c043359135196a32e43338ccd1e03083c6734cb580c240642848c491d5e0dac3358533082a336c6f2466b8b7a3794514912301ce4504187818b1f16439a1b5c0610e0216e41b58cb5197219ac00d90691f6932d629983f319b60c021b5c5c70b8a0034073836b0af215f40188b97046632d47c54eaf9e76312428490190b72018451491231bca001c07386772281312628480612032137c4f445099e761424780832700c21c0446788d10b72312480685111046232c44b89ed069608cc7ac86cf05fa36966738de498933e4c80645099e76018480c90c30e02137c70b8f01066a0cdc19385b918922344009900d104627b46d286cd0a2200c42bc845f07b216d421e90270a11369641287b31b4a00c422f83db06c23ebc31988f51d5e241a7d7cfaf11e5430e62b90189e033c0479d509d904a42165198bf4a0af2094823ca331fb3)) (q (ReplayFast.packedGroup 6 0x13144cfc0b71b3513162c8858f006206bc05b84c5133e4074035837d1d06037401087111fef40cc3a88de2933f02dc4cf4409881210142d14afd916e41544414a038b4624a2262c4c5035e280c57e8f9109320f0405b88c512ae180c2f681a51d2d2bf605b80090b1e127479283fd082a1c4457acaf50db5280e0d780b714060dd40068af18b86255a501c58f035e131424a84db15e113162c8858f098a00c24cfc36312ad213e032849789b6125a262cb5b098a0cec0d780b71a3a1b6c17e8e0b062a0c5c1be8ff7133e26dc0038e01144a013c79781930f2208c415182b105aa40444018771118a073c427886c898b0cec05b866115fa13146628a0303e2039c00685c112ad131619d85910b1e06bc4cf902507fa382c66d84c5001940961be8415204a14324cfc00906ea3fdc812899ea2e32374304892ca2df1bd44674c07980e142a8b6c38b22d72374307893aa2cf302c1c3862d082e459a8b4c5b91c9d459e11586bc835f02dc0d788cca2cb0afc14e41af835e45728b1c5fd118d0e2e2fb838aa2c302dc466503d867240f28afc245030a075a546c44b15194576463915b8bfa22ea87dc0e7157e43ec28784370d7a08241098ce6a2b324e456f892ca0f3256c83bcfd50d8940f671586770d2a1a4c7d14f6390da3cfe3c390789c9f17c42fe88da9bd717c44634a13918e268e2f888c4926709140eb82190d79131601881f11d6e0bca1c5c5fd11c106be2df85b71266162c509868d22a624cc2c581af14261a3458684c5071614e46f885110dea268c05b8acd00622854233833f045e17041b186bd1b0a012410c821b1bde2aa47b19156959b162c01783ab1fae393c25144c5942606bc499868d161a162c2838c0b211506be50989330d1a162c803903d133600c41d584bd096a1314566838f014a402400381ae942724cc2c58a130d3a1a7c01885c106c629d60718d849427284c49989a30b16454c2e08f1f216a2d6a509c9331346162c509869d157e0d8a509c58b200e02dc4cd8711006214ec8a849a38b16284c3bb8f3f02720eac1d489a31ade3adc58649338b7e16dc4998a751bd614c43bb8507181641da8a4c8cd20230ac43624deba29214e466c91490a7224cc6f5869d0d3e00c480885c121794046808850ea10f183c46d4deba29214ec28880b7126629d43789153210e455c6f59155067e128a8aac5c122a937ae0048deb22a9455e4668fd3056a27428aac6f106863f5c11b83ad0bd9421e499915314ea453c8435153805a3f9a8a7c6f1229e0cfc0d38031087a17b2843c9330de229d405b8dc50a1e04ec759914f13ce0b0c843514f86863f5c8714f119e221b128a4ca751266141c605850b20ef41dc808c0e306c53c4680886091e2137ae6f5806b210d24ce2db914f0dea1a3405b857b0b22163c01890e3229214446f885390482119c7ea86bd0dde083c11e81ad12660abe89b86c510b60abc44a5149a29e16442c7868d006202dc2bd85c30b820eb42f6822d22920e1c64f84170d79453e2c785b7149a3784871c69f1f0306947c085ec94eb16fc53a4f0186763faa6cdc53b0e2129d653a85b71b3629d45e085c30b8216dc8718cdb001929d653a9007207a453c34686f1067a00c42e08f0122a3264c7874f01806237c42e181ae9267238c499860d10c506be00680e70a1e10dc21e85ed035e091435e821b1e01453e53a914f22a140f68038e2b06721a7481e8030a29f401c298914f0eed454653a900716b614ec285914f932603940188f0f8b863c3a8a6c0e50ced452e302893296b702dc3884a75816e163c2c8857b0b8629d434680310dde2d6c8a4c49d092a44a42755147928a24cc31a8950a26f1824305885296b737c429c850103d209042338b5b05ed29d653a9137203529d605b8a74a26f02dc2bd84eb14ea14ec2e1849d225301946f350ed918a42ee3058850a0db182c42c4a758af61c4205bc0b720da29d42c58ad694eb02dc2df90ed016e41b4502912914ea1a747eb8df505261bc253ad12920da02dc26c85b70de61be475a90ed0df6281415290bb06ea3e446c284990a2237c489b80e3006236a44658a7521de4506462860710a129d6330831f119e3c5453a816f13571dcc4d588a2a26f13642e19136a25341b405b85b70de61be475a90ed0df628142c790bb06ea0d4426c8a050b6e3ad485d8f91093214048948e19206d44a626c85b7009a2da46929036a1770a9426c8495093614e4027846b07b632dc85d88cea1db41b426c80b70df61be450285c321da44a48039141005a1a741d18df51c5617040d78fb5001a34940e280e701560f5c249804ca2832afc89bd137227b0dd40065137892a14e4006846b073e0f4a894d0ed016e170c83684d90dde379c0738feb1d0612526b7cdc507fa361400e8d6ea1db16fc05b50e38a72336286ac1a50bd942e6776830f04160be2836c0b720bf16dc37c8c9a9fcf1bc409d85c11b093f5e34e8d809f0317041d64f21832a228c45f88cf111220d443690130552348a761c7d511963c644614d9b8b823c7a6b2c33f1e411abe0fd8ec28947128c6bb4627834e38fa310ca9f10dd128e7f38350816f1be405b84a30b1618848118e190b7a40da310c4a30b16386c26180b721aa0ce41ae8f80894702dc37c86f30df642e426c8e191fae128c6b290cd0c4e0a941638e1d0c42) (ReplayFast.packedGroup 6 0x6bc1ba838105be02dc3788ef102ae032419f8ed300620f0c1e6801108923f142818df509460a646a640c99d9a35bc064450183020f1405f86f5035e0e0405b82df0a0e142c3db80d10a021a8c7a18327119e233455689ab1006231c79f884e955b0ecc60d8f6310051a8e16f81810a0e1edc1e28ecd1e8514060d78181078a3e4468d43c583020b7c05f83c51e6a1a543498fde878b06bc0c0837d016e0b7c71583c50a7a37c42498aad0a02032471580b7035e14441c080bf0dea3f4a280ce2b017e1bd40d78501067600c46cf8e87015a3c1487d45019c563fec58680ac878b0b7c71581af03020e0405b80bf0a0e142c4c987b7087a3c3c2308d9f078a30bc2808327119a4044400897f1bd61a8a280cfb11dd607b405f81af05e6086c10983cb09310f1626d83d900223f120c0c50105be06bc05f83c50a7a37c40c086630b7a176c2dd8211001a378c34984610d79378e53a8030830306041e2851105be02fc37a80b71bc61bc43468eee9e0313045704eef919a38067ea89aa9bc70f142888181037a140405b80bf0dea06bc1a08ad380623f544668c1b076626ae46389ab109f17c443c43b3834e37d20dec0bf0dea02dc7e94181835e45cc0d784db0a020b7c05b80bf03022ebc427803106821bc434686b51bc63f120c0c1af09b602dc05f81810d1a3f1400886b507b506060d781810a020b7c05b8ad3005a454c7e281bd00220ecc09d8dd986b6143a1d9c0bf078a37c405b86f50a223f141228501161a0ecc00581b303aa2334152907695a706bc26d80bf006211d45698d76935717c438a884083030b7c4d580bf035e424c57885db1be214e40c085bb21f600324d5c0b7017e0b7c1e28df1207a26ac37a8d658a223f4a603c1f909e526ae16f81af017e136c4d580e5155a143c1ad86b507a526ae05f81af016e14044d54aad867a1bc24d5c4db0062213e23083db07a600441d18fc488eb118423a4501816e02fc37a82df035e00bc0158695078a144429e8df10a0235f4427800914fe361475980c91fa6198c2ed816f030e3bbc4678f831356205a064c15709b60322427c501078a14e4015802f05be3fd46bb41bd89b606f2280c0bf05be1a5419d86f0878b301c16fc0b7035e02fc556858f0b2200c41e28695178214044278d650a220e0437a82df1fa5213e1be8e8319b6450c06e802104823fc41e542df955a140403580b7017e1bd40d783c50702163c2c880310d2a155c66585111be23c041208c991bb21af415282de8a0302dc0d780bf155a163c2c88031078a14046b2851107021bd44278fd29acb02fc6f88241035e0e0434a833f153206b42f6823d077e083c35e484f8a0202fc37a8aad000e163c2c88031001237c41e28511035e0e0434a80b70b92455c12081a5109e17b410c8a03877e1af2427c1a500220742280c0bf0b1e16445568031035e0f141be8e8301ba0084120804b216a02dc37a8bc10d2a162c2ab8e0122860f2c317820f0dde08f46b28f20878b2ab41e28501203a01ac6f88c9920c9140605b8aad078a02fc2c7859100621a542ab86f50a02144429e8df11e02198c12085db0d7a061c22590dd1836200c40589ed0faa3e0c5014501817e06bc34a8009000e42d424e80691e4a198c1fe85db003e118c713818c878b02fc2c78591155a00c434a858b035e213c80e806b12ca37c4280849b009a32641208b69153206b41e28f4aa1bb249c44088b518c625427e2cdff1199213e05f858f0b222ab4018884f1be2090400380090a221a5437a81af016e2b4c7e98a99067e359471a81ad1e963cbc16c823d093629bc86e484f8b1e2ab42c88031216a213a6b2c33f1f890f161e286bc909f02dc2c581af155a213c2c78591006202fc37a849d008e3c941ee82dd1aca2a6285ac009017e1bd40738cdb06760bd45ac83fca0cb062c2ed4f4b8d1a17b2556cde51e950b7e22582df0d8a249c4a885a3155a3c7216fc803101627b43ea8f1d14050b7646288cd20220ac4401880113da1f8c4bf88c9119e228c31a8a730c3a222445f883505be0b727e9cfd3100645227a5c0b706c615ea0d4c33f03520a8a169c2c3002201ea064cf4b05a603227e2c3e71f893fd61af83fc9fe3086c10c8aa89bc700446634c999962378a569c4db2289267e2df895690d300b41fb8d768af723146f588cc898b34d445143e7867e399a0aac83110d220ba05fc0bf016e2b4a05fc1af07ce14c42bd84d30eee141c26287b7005a117c21e85b507b2041c0aa80bf18bd13161f38ff5035d0f9e1f3899f193202dc0d7838106fa13143884d9b9e863bc41a144c59f2214ec26243e7816e1c4464c899f07ce14ec28590b516b614ec80e8362993302dc46681af19320e047e1435b887a0d6c6c24c99816e366c1f38c0795e206ba5add0a302761bc2578d065180d267e1f38af1133e3fc46f24af196b632641f380b70a762bc28bcc33b20a5326605b899f12ae02dc2e185c119321c428bbc69d0061326629d901d0019267e0d783e722ee0e044cf850b1326037c64c514d867a45328bbc99f07ce142c06f8993035e02dc64c8af195e23baa8bac38122e7136c8b0c49b00ca37921f3c3e722c140965128de49fef40746f24ca38c6634d216ec2dd13210f9e1f385b712c52696651861e898b40cc7fb866487cf458437584c486db0db44d283e6898b))) (q (q (ReplayFast.packedGroup 6 0x16fc2c8c8cb1b9a164419d802f015a17046b789bb074a16dc42bc8cb109f180c8434799914a1814456433b8af60cec3cc8695161a22fa3ccc33b0f3202b47fd90071bca255a3ccc0ad0dea2e440178abf1bca02b480389568b2315ec45f458b873a373a2bdc8cd0af602dc056858b0b2222f423786a30d2a35f446388a30f761e6440147bb8b961b142fe85ff12b61b1415287bb11751e666a488888d4706f438845918af6284a2c7ceb30a15162e056833b0b161a54378458b8af6258a2b1c637061902262b180888af702dc0de84a1005602b46d490070d3e0cfc11b822f0b6e16fc2bd858b124e23dc45a8951113a451c23785231b0d162e3629011054a45546a98fb88af7200c40089ed20f642621cbc6f512ad06f60de86f5118e258446643219ac20c820dec6f505b902b66f080b7015a06f42df836a848317dc49f41bd816e162c0568b91043e155c2bd88af0b1e1c4416f88c3117e228c46788c708de06f42c8879910d906f646788c30a4622fc401880110161c9412089c7145e1f5456a8397037a2a022c8c5f10d8a17fc8b482a50f75163e37a80ad15a215ee2df80ac884f17dc48341bd979216442d241078bfa24ea056c1bd0df2162c45f86a30b1602dc05688af020e06f42ab858f084e22f42bd86c5054a231c2f885ff0f77231442882430312075c0e78011034640422bdc8031002202c3928241145e1f544638bc9072e271c237821f0f86230c2bd85230b4a2b545408591823e02c4561457b807e01f410f88b72132096c19f8753053a021415f884a884f02dc2c786a30b1602b445788bd08de109c0cec803100227b457e819d0a463e0a1add0c11145067643b9055115502b6466858b117e02dc0de86f50676041c2c586a30d2a16441ad857b109e270c36282a51bfe090c42b9011015a00446a9915f03ae08c40ce913f05e6007413987ba938725f440189ed119e268c7a6915892fb23c42f888ee909f15ec6f2435b86b6109e60d86c5054a2ffc4ad435b816e155c0de86ad117a041c1da821f1006200440589c7145e1f5462c8bc911860d6c2918c210b461694204842708b2047c4be435ba2de06f2083c0b70b161a8c42788cd0b1622fc16f835b06760b6c05b81bd0dea097c2c586a30b22155c5128ad30d8a0a94812833b046208ac69f90111386041a569c46f100620044058725138e27b451787d5017e2bac2918c2115aa1b44556c6cd08120c32512ce4f22e10d6e2c586a3016e0d6c427d15d115d163e37a81bc86b7163c0de884f06b63792427c8cd016e06f437a86a30aae162c45e8695109e2a646ff885783463812427d07912b6400c7a98f4d0d8a2a447dd46a38b6e02dc2c581bd0aae1bd446288bd119a1a5435190ba8483200451782408d4743541c688bf18b241f43dc457b8d2a0cec0738a2505ea08ac65c84630d7a32c420a8cda89cf2ec442d44a391ee23cc4778b4f11f10e2637a893486b7002405b80e70dea0e247c54107802e139c6678157020e044417a41bd816e155c1ad84af0af6162c2c7859106d6128c0de8a29078a22f489288a2894722f425190368af702dc757450190e6240442b87fb1215128e34f855721aa0e34896886b1c4a22fa23ac60711890f161608e3486b7233446582dd1b990b7e05b88bc85bb23342db8fc28483316445f41bda1c629320d7ca2f1fb102fe49088ed11b23eec47f40b7817e1bf405b40c98b7e284a05bc0c9016e06062df85b90af5032606482df035e02fc0c08df10a7206f41c0837509260b741208c9921b20d6c3468f350d2617246e28e65207d0d6e05f81af1afa1bc435e8ef108c200c2120c181035e06f405b80bf0dea0e042888fd305be03240d781bd016e02fc1c082410d1a3cd434a86930a1e42446898fc484830b7c06481811be214e40d781bd06ea124c16e8d8105be03240c08df10a7206bc0de837509260b7405f82411de21bc2120c3751ade124c6f8853d02ae00c464b8c9904820f3435e42dd9dda42e40bf9066837b06046f8853d019202fc0de866320c906f60de81af019225940c08df105be02fc16e835b0d1a1a5434980310d6a0f147808ce8878b0f4c1ea848f0026061477e435b817e06bc6be86f1068200c41ad8a9900d637d41d982931f490d6e29e90ab08c225946f88d7701d200341ad847502fe0f542478efd00250b7605b80bf0dea06bc06489651aca06020dec1af019225940c085391be20b7c05b80bf0dea32e481e914d22f200c43498cb922f200c423081bd1dda326410886bc837b144424783db0026091435e862f22924454401418181920b7c0d785070a1606041c087b7005a06f47c882dd15323b2c648816704f50b767c8850b035e332c28387b71b3e321c01783811b36170c7248df51e860a4c3e541bd816e06bc16f850703021edc1c081bc830303240d78ccb05be142c28380b7017e1bd480e8a59190e060434686950d263e8c8458de507ba0b74151835f02d617220c0c2df0302422c3784181819240746f282df016e06040ded1510af5060628580e5212e1bc2064c1af03020dd41c082df017e02dc1e28f9101921a3479a86950d26141c2878dc5212214440188fc51bc63bc400684a3037a067c15144a38022325a064c1af03020e0405b80bf0dea0b7c2808511019206f46be86f11de22b4a064c1810a02123429e83c51f22) (ReplayFast.packedGroup 6 0x176c12381c7037e0a7a074c397015a048c0518dc9161a0cec04a871110d2163c05b802d055e357c1fa89bb1b8e395c04d829507d610dc0de83d5002603a428585111aea375c2aa8669022e1af40e4827d1c0103a60098eb3192203a43ab86bd039209f483f89aa87eb3724586871110d2163c016843d0c390cee056812301460e5c19d43b996a623d21cbc3b90b720ee404a80a3015a14242de83f5072d0ee6051812307721a544fd43b9942602542e085c3072f0abc05680b7001a264c6ba81f91fca3f2c6734095815a048c0518397012a0ee42de802d055e1a1c5238e571fd11a1e056812301460e5c04a83b90b1e1bd405b83a1087a0e9c2838fff1afd163e0168acc877333347154095872e028c09180ad067616e404a433b9b923b345864095872e028c09180ad0dea00b415785bd0b6e163c4dd84b500fa025419d84cf1b9e3cbc1c789930a1e17e44c4853f0db20f7419390b919ce40440ec880310021f8c4bf88c9111229ac4d24095824602b405183970b1e26ec2de85b70772025400683f50a11163e21e8508872f028c09180ad0dea0e5c1fb858f1b8e0eac4ab43978dea0e5c4ab461d953235da1dcc0b709da0ee21cbc0a302460abc1d583971cae0d8a1cbc123015a028c1d589bb00fa0e4419386f5005a3f5c1cb80a5071e36fc80889930a1e200c40089890a7e1b641ee87e312fe42e417c88c903b2222453589950c390e5e1d58cad137506f605b84ed2191028e05682af0062028c0de8687016e04ec285850f07e6155408b813b027e39e20dec0a30b720e5c05682af0246028c37a80310d2e04fc4dd83a5033b16e464d40a3824602b41578031033a028c6e389dd06be35ba051c0ad02460abc01880a3142633ac1ce8d8501c631d2051c0ad02460abc01886a5014606f2352c13f027637644dd40a3855e048c0188b0d0dea1a9436980a30bd626ec57f8daf1c651b4e1578123161a02b437a86a5033a1b4c6b785e513751b4e1578123161a1bd4352866d033a00c41d48dc713ba0f7404c90110b6e42ca0cec2af015a00c407286d300163612091c0b7033a048c3cc85bf115d21a61fb8699016e21a44bc850f1aea03745a18db690c7035c0af82e88f3306742dc8798860f306480b83068d0f1a1c3784799942616fc0ce46a38dea3f0a091c19d015a048c1fb850f0d2b039c18041239d6e1a54091819c8b1f1a642c74695833a16e40ce86f5133d163e1fb8977205a1b542b1c1ef0c590b7e1558694833b067446641bd8de21a34388419d917e218c35180ad110e0b7c2b180b7037a0abc237819d0f3200b44ad88c70be217fc4628851016e163c0c48d751bae3d9a4e1c063216d256e237895a8f331b141528a1312b616f473180310f320a6c87c829c92b73a2c7c1835b1021067616f846f10c61a8c0de8563100606744e18e8b016e27b483d89c7055e02b47be8a8115161b443668693009e0d8417e862f0de242dc4ad82771bca0a546ba804d048e037435e845d0aa9270e05b89ed20f60abc05685bb0b7a361400680e30061256e6f2850b0a0e03741f5866320ca00822c7c58f216d221e45f82df037a1a8c2b188630e223a2c2db82af0d1a02b43788341006202dc83d88170f661c9454086c5009e0a944438c1b11c7170c3e548878de20d041d989e7229e3712431c1bd119d213e37883410766453c4bb46a38ac606f415780ad1c560ce4388869300621b4c072816d05f5158e05b81bd0d46158c45f88bd08de284c46788c31112228c291859104aa18bc75890f717f22b3c1b087798312176a2b1c8bf111206f435182df14260b6c15780ad1186233c46485230ac60a944ad82b10b7a1b4c0188a6107d614222b1c6c51d62200c12689c713da1b443668a090ac51a8e42782af015a1a8c7eb88cb0d1a1bc47f383428d4722fc35181bd05be16dc157868d015a1bc419e803110c62324157868d015a1bc419e8031064e230c44488c50ef2374c3058609106a205c42888bb00221ecc1d1846121ae0f52431c0ad0d1a1bc419380b7113e24d46fe87790c12212c4728011074611846af83d4909f06f469b483383121b5c7b34815841607e23ddc6f511951e6604b91648c23183c30888528d2b09346fd458b9d2e00f640a803d10c515ee427914b11c50abe05b82af06d616fc15780ad0af602dc1b58c55005612bc6d485c10de61be419f8327005e35bc6c284b701a23acc26886c7002a16dc2e18d550f963f24465907b10221e143cc8a2d10d915ee05b82af06d616fc05b82af06d61a7c0568da9046e12bc2db86f30df23ad419f857b0bda0e34461858b117a1646467888904aa3e722c5cead115222dc74c88871af641ec4358817145228cc53688328af700ac34f8da9067e4552157c2af11990cee004858a855f0abc064c5b901910abe0568ad10d2a35f415788c714261eec568833b015a0abc34a80b70af6164445f8b0d045e00bc45e88c7100627b411b8a13119e447431786bd0bfe230c42885231f0606242ed81d11bca0f344e142af816e02b42bd833b0b2222fc5688695161a08bc11b8d7d005e00ac2e08d6f1b0a26ec25b8eb3074a13b42db85c31c66037456988170e4a1b1478882af054a3b1471881ce95a741ec45d860912692b462c88710916b17fc43045918dea164445a8ad0938702dc67590c909da02544dd48b58dea)) (q (ReplayFast.packedGroup 6 0x2da4467883511a222fc2918087117a43bc00a8e7d085627945b188a3104a09543be8a3305222a565b88195071a3fe42f6442b8b2e1704215800c851714441458a9509322a662e1806b1bcd2a5614585b70d8e1f5e3eb8362948f3e7c468428b8df20a2637f812b933e0a2446788d10e0a1e642db88c5111222f4460855d08e216fc4648dd31b1619fc40b88110cfa04ac4df8b370e790a262db82890f1e12bc52385bf0516205c7e8428b91461df44f28835118a22244288255055a0a2c03e89ad0c1a22ea523c44d133d0a2638288c3152a291c25785b70dfe1c145c0825f119e20d4462888911a222f445f88c1145222ec1b48c210f5e1ecc4df8288952b291c25786ff0e0a2e0412f80af133e233c44488d1117e23047ec8a4b946620941444a479ef61c142db86ff11a222fc46189e50ac2286c41189ed0b7e222483d879f116d28de4688a1f8ac228da504c56918b127ee5ef804d0d2925de19382f313c906f645f846f03791a564bb869511d127967ed88a293bb23941b48934933f1c1446149778d2a2c1a4abc8cf114b146445e47759fb62dfa228c583099212da04fc09f187e12da098c6771ab20bd2088c1110262055a144c8170f8a2c7428a847709f613e4101c6cd0da2100c07b830c80ff01fc2ab89a700fa080c7c1851115d2013c5b089e51149080e4bb881680ff130c4ab804f093214441f540558986015424c849b083a0e1c004835516fa02940a084b480ab130c02a85571c36269c0238e6100ea0d5400e838680ab21a446780550ee6205c3ba87d50ede25fc4df877111a230bc26186c9054a21b4444904511120cbc4628457111222ec461824d025a0a2465486d080ab21a426186c9054a013c4cf8c2f0e1a0054468886d119e20d444488c511860934644826904ce01540b78203051201fc3e987d10f9e27b44df86cd0dca3eac32083270e621cdc2288bb3118111462e390391c3d01fe45d8869119e11442d2872d029201fc1978ca88513144428a8cb31182302c286407f89861b2415286e5104a1df4145828900fa01fc0ca89a709721c4c0e884430e6e090c23e8031134b1634460499f91a2255e5b188250ee6233c452c86b10da099c18188a290d3130c37f86f30e021b2481582c5133e21a44d288a50a2215242df85c10b86336424d8f2f134e155c4688fbd1d8620a2452c9a520561bcc26186c9058a1c044cf8869002a271437f8cb315d2302c4ab89dd114a0d541d58387003a007c03a8d290b3a00ac12485e903a1229625c84b5028222924eeccd91377007400f8075000e064a4d2c5b7133f130c36482c5054a40ac37986ff133e26941c0837b036e26ec57488af915e36fa4ddc38f00fa1b642de85b9001a027c3d28f8b149d26966598af70daa3ea24cfc6ff1e7525e670582f492ef1df45b0495b983e230a4abc9f50a7630f20dbc4c3036e269a457c02d0282289c70d48a59b7e029424c80090a920e1a443c49b1cc2011c00489a71eda12e2434c7eb136a2b5c023809f13ea16745bc8447038a39da136c16f04d9213e47789110a26247a3cccb2d123624a428988f88e7f15fc71646d38a26156449d8a951a422382357c78900e21b643a8837d093d1a9636481a713ce02f471f469782821662343c37707a9187623186870d1e107c35e437386e600c41cd861c8b331664026859e8b1f1a542c784868d2b11c423788fc8d0f0e8c30ec45b07a917ae488891f184624022c8c5f112a1163e5968513123515560bd819f03a51426301894e819f01cc16684dd1bda033a281c4711239140613b8cbb00e6086401043f58d661b6a1f5cb6314763e0a1d3c4770e7d0e5e3018936850f0a1c3fa4343809a234204ac8fb21b624da026c04d0df602520dec889106a09540de433b8c860a2216ec69b1af90ae630788ca855f214415c88348393232c7e185b71b9902de30788ba812b233404a804d0dfa258a056c6f7119d025602686fd05b9013605b809506d616fc04a80b706d616dc05b809506d602b402681c9055e1a3462a8c9a83930d0c37681c9012a1be475a804d016e12bc1b580ad067600b42e08d6f1b26361219dc33b11790d0e04a80b706d6013405691528677230c2c888a2863f3bfc7c242af805a02dc7f3836a809b02dc04a84af06d60abc026858f0061013619d81c9012a02dc257836b055e02b437c8343009a00c41d98d5f1ac6430a026c0b7012a12bc157833b06861bb437c81c906d602b42e0804d0a22170c18f404d816e22f405b809506d60abc0e480ad0b821be46b184af06760d0c37683970b860c7c0188449001a0fac2818555022e013414c85ec863f198405b84af0a16141c7598031001a0fac06e802107ea3e3418f83a687eb02dc257884f06d50e9e12586ae872f02dc04a84af03921be41cb836b055e02b42e0833b06860eb46ec843d1d6635dc2838dc5000e35d46eb8c8d07ea0b1c16283a710823f244808a1f10f10fd604a80b706d617a414f43a7854a0b145258fc91ce211bc28043979d5a22cc45688b715ba229219dc095016e0dac15780ad22ee1bc20e4c6f3012906f666a88be824705f40e740e98bd631e204ac0951199028e0728d84812b048c05680a3012a0e5c19d871101d206f47f641c78cae1af20dec0ad1b9200b415780b7074210f41d384391aee141c2878dc51aea294c06e86630d7a) (q (ReplayFast.packedGroup 6 0x126218fc0770012001c37984411642264c66d901d0c4a2f0203bc64f093e01dc68e865f0c9a0c4c18f8063221616f47f1449f80ee34742ea8bf2863f01dc68e83130c9e27dc32e80730a022fcc36385d9093d098e24a8499083e1a8203bc6f30e02018c18986d51642323c03b8af70416098c2ed864e80ef0c7c0b2820b001a01dc2dd8aea80ef003403b85bb19192c8629d844095d7006c08b8c8c95bb0c4c5b041838de62342031c2cd062609d413b80630c9e060c802464f8dfe1bcc380831311862344465864f059a1d7425788bd1182144c2ae847115d62a7c51488ba8c9f1bfc46586f311a21c04461831315ba2d7c4608b210a223474327903696c3383c662464f86260b2c7538f4104ee140403580730c9e15d4075802b027607e46624b5f86261c0446186f311a21bfc4658add0a7634745a982cb04ee1404035841f06c6125426c8ed696a71bfc81b4b2186261c0446186f311a21bfc465883515ba15745908aeb153e22ec5af88230f8213ec5a980d1117e0be47c582f510d2347c1a3827505820d2a5afc6f311a21bfc57e4b53904a28cc1d38889169f0b045024b218de6234438088c306261bfc4658add08ee22fc4349036961b130c1d28ad7160f2de43b04afd91962a1c37088c90b7e2f4a56ec8c5095e22f446085130aba11c456e88bb15fa168c2258b070f5e26fc3c98a62960f12142438361009e09dc65b86c707b52bf6238851315d71f443e787c1137e298a56ec5130f632a7c3d88aee95b718ec58d474d8a5618dc36646b189a61ac210ac21504910106020874c959f2f5456185a4959b30b42b48ba2959711dc2b48ac6952b09346874a4789a615146024a3193823d824eec2cb01f526a625a84b90b1a16241c78f8b0061267e24d841d15d1246e0a089a9014d1fae4ee8bed12351f6e0d588208e371c6c370478d85fa2fba144c0fb05820a2235ac2cd15562ea409a905a8bd739447244263883a09ec77f84930a9d04064f689c708e22fbc3668485040e0404205871f0e9617ac02e82630f8517ae01c87c2891715842ac88a1009a224214bcae909360e0c2a9412b89aa317a05cd0810d9603ec16582c10b6e1b74095848b133e0a5c05c88c4852f17742ab8561185502e607d82c111121b7407d82c1052e267c16586cb0256122c26c8cb7059a02e42f58acc8c83006c2a945eb902e206c51987d5106a22fc6458b2116e10a5e4cf80fb05960b0436586dd0256122c65b82cd054a1c145528ad7074a26d43f584610d6a17b40a08ee7142a16747f58296891716dc07d82cb15b5101e1d38840852f17ac45186dd13ca20444f689bf14363d4436e89e5117e222426189e0829744ec40840fb8dfe233c07d85bf0172101c2db86c9099a22f478e88170fb61ecc46288bb11920da45658635029503ee37c870501f6291c461414b809e17440b7827881f7101c45e86f911a203ec2db80b90dfe233c3d98817159d03ee07d88bf0b6e02e436486ff080e233c26690750916052c027882313da1b4417e827682971e3c242848b08e2013c372832702962d8c4fe8b0507be1ff414b8a30829712bc46040fb8dfe233c37c88d10e0a02e4203814b118602bc2f588171022206c3d989bf0faa2f5453c8a1b045222f43c685a501f62a022f5c5b701722b3a145cd410f71052e38288c30b6e1c1405c86f90dfe101c14588cf04be20d4462888911a222f42f585a50296304440b88250d9a1b4460986410619292e6fb80308bd71f3c4df87d113da1b4450d82fd064e09d458283df13fa058c410428b84fe128412f88c311a23f6414588c1146612bc7cb44078e0a230c36484c30df2291c37f86f9119e234405c86f90dfe1b2462e84c30bd622fc50280151496457c12f8add0b4a168c575882313da1b4436680fd080e222454a82db06192bae12f8b63051623046f883630b7e039c6534add817216dc3e889ed159f2314566cadf187117ae5258c5d140a005436484c30dfe1be438285b71c96069c4f3807b04460c9c2df85c103aa01f4643813f16be1adc1a482f90bda0bf41c68cbf1bb22e0456685eb11a234f445f45eb925623fc48789230bd63092525c5b7140a2b6a145c477119e20d44448a4b151d02e62db828b058202e456787d695a714544674ad196da2552567c28b058202e462e8a05002a27a426186ff0df2144438285b71c96069c4f3807b22be39f4193813f0b7e0d8c03e804b069207e47268ee905f217b45c082fd071a2b345b285eb0dca2db22f5c825104628cc4f68a730bd52b364858df3136612b205cc28b05821bfc37c89e90a221c142db8799159a02e44f3842b00960d8a05cc799095e0b044f48f8d01720a7c4fe8acf035a04ec1a44acf8f3212bc1608511053e27f40d68af30a152b36382828b05821bfc3cc84af0df227a428885b7211e10ac566844d096216345ee829e959b1c14288828b05821bfc3cc84af211e142a410c7cb008e28c2226c2c10b362bcc1ef89fd0356437c00488208857279c285850d096210fc34b428b8e0a0a2c4e2842b09863a3488c442b8dfe233c38288c30516271421584dd221d10ae44487050dfe230c215844d0a22233c28a88c113260d8a226c70505161bfc461844d05961be48778015152b20d446888bf114615840438a41104a1df45198a951b2d10ae382828b0df20b2c37f88c30aae) (ReplayFast.packedGroup 6 0x1bfc434818306d62a8c15284cd10d61e2c464807d096e155c4638b9b08e2230244dd02b21fa0b2c44d4c3f90d222f23fbc8690b6e40ac61e87f7117930f638088c28fef21a41b5806310da1fdc460906110691fde434836b11821bfc0c1855d0fed244e4218913124239b443d4c398c3623ca309c61311952b9e37f84c9099a22ec45e8c3906d6231c46086f31186144c4658ae711a1184e309885098731334615c6ff1853232c60fc5b71ae12fc64678db511792f0e1f18e08977736cc1b1409d813a0032281c50311f5229e165827682eb05d4488488d914e23a4538888c974b27b43e086d109f60bf406882f6969708c40d885bf0bf101de03b88388eff021c1568a8f0efe2e72036c06d17852bf658384b495cf157450c45878b7a0632033c067001916162c2858689c7138c3644ac78dba1c322c3c5870061298e22181410061024e0d38b0513ce04fc72683630b8617b4050809314c638e400a89330326074a531c1a70bda37dc018824300f6073c1e38f490d7928ee1618e588a030e744b3449f858a1b241d9c4df0e190c06016850083eb1b8c51d9012831f063c2df81f4831f00bc0f98f8b05e60cd411d838f060209ec13b85c70766063c47e85c50986007c0f584af07f50ece01785c70972063c47e85c517e2007c1fd81ea86033e2c024830083eb07d413a82771a3e0bcc17c813b14c600c20fac2c115ce347c0fa827b0b8a0034797804905ea2b1c0188143093e0eca563c02d158e0d2a573c2f305f220ac09d838f00622b1e2c986c7096d298e0248109221603ac2618589219a370250bccb904e212644a0c41d093523ae19a8bba91cf00b4017834891af2e9464148d381f628a47248e4b034e33b409f81850692300c11d8faf0bd92246129825d10ee018c45546a588e2224448b454d8d4a238204ac4af0a9a018c04a886c91372a8c00a4095918612bc46084af0a22153437f88bd012a1bcc4688c1f08e21fdc445ca5f10691fde3d789bf15f9025681580948da71b4c7bb47b1927623743d8892c8da720943d986d311c22bbc49846d390521f5454f86a591b617bc46e4095895e153437986ff00c6144404a88d110da22f45c088c1117e1a9441287b31ae51a9664e8c25064e1a9413f87cc8d4b22247c98bd2812b12bc2a6806310da0b3c257854d0de62e0437f85110da61a944758b15012a23b447a88e911f6234c3fb8a7a812b12bc2a686f30d2a2e0436c86ff0a22230c44588cb049a16dc04a889191ae181448840958e6e43dc3e2882514c60252445c89b1122223c450888b11ce2a7a475c4af0a9a1bcc37f8511117a34845c08ae690570be4179813b06951a9636984af0d2a15343798b810dfe14443358d210d4a20ac47a88eb11e120ae5c089411056245c492894f11c224ec7b089b319f9250630b8b8111fe243446a8fb3142e30a2415c82b125623645638920905720ac48988dd12822804473ca17190920ae41588d711ce32145cd88251052094c12887b314661f5454584530f4217bc0024ae7917e230c4a188ca8da712bc2a686f317021bfc2888ae70cd634845a586a50da622fc4618943917620ac46346d3895e153437f8917124a241c4a186d30b7224c2352c2cf0d492d2e47a88f311d62d2a573c889095e14442a686ff0de61a544618b8118561ee43e888bf0952169403e814715ce3c6a615c24d095e1a543e147cd917e21b444487cd106930a654f8906956b297c4e387d11e3123ae46988eb11da23a434a8a01156a297260dc24d177130662ae8ab0982714f41b5406980d20032360c24d0d812ffe6778fb48b1f28cc3d98695017e163c7aa4bf999e633825f9c2c1198200ac09f81b107bd2fb60fa82f897bf14546398b1a952f0e7c537c37507a523f610c818e8c4f146447e43b9897a12dc1d284ec8767050c54b40d981b214321a8ca6f03a1011e47b8519123100f602385c106a216dc01e83b907661d8446543b3834e0ecc16286c90c4e0a7c05e80148ec316dc8a0457b8d9238745bc43b9808e17041a885b7007a00c47398e5b068202740d385e9053a29343638e1d0ec100f61dc857b007a069c1d98e5b00610ee64a589310c160ee44308031034e396a1dcc60b0c1221841d988e0808f00bc0158e1320e20cfc0d685990aae0d8c2db8e35054616b42d586fb054a01f40238499119a0ee40138e0697ab164c2ca83a521aa00c25d8c2bf17512e8e2698c049723231c5bfc5ff10a12df63268ca896db182445d4b6989ae1eb25b0c4711af52d7e61289b318592c8608c855295d70af48218af71a392aa646887bd809a23021a6c71717c60d34244465d867e0d041d98030813f0e942df88c90b6e23142e185c1001a1b7462a84cd0aae1b2479884b9054a027c03e80a100962224370882510461df44f68b9d1146293c0178f8b05fa29cc46787010db2167457484ae8c9f00445d6809b0f7a04dc6ad464d8dc208a43724625990a30e22d9ca05070232dc1ed85b3188d153e20f84948a0300bc1a5406380c6193a24fc4b7099a33aa03bc369106d018e18f8077000e1c0424f80630b721892031c31f093e1c0403185010bba0c4c20d801300ee1bfc06d804913ee09dc68e86c70a9e106420e83db1afd189618982f91fc6006c00f820f0a9e34722eac2c104ed1406614864e893f01dc189806b155209dc0c586c715ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2426c886680eb0264025804d01c6135403a80991a4e038c26c801509aa012c02681c50d8e064a18ece4d0bd9064e0c9870c847b0b1421e41c581c602646938195034e21b4026804b0986135446781f5038a222446888c9106a230c45f8561010e348c688872f0efa209457d41f598e622220c9c1d503a6170c1228192838b2224261804d09aa21b44688835118622fc0438a79153a34420dec8930916223a071c0991a4e012c02689c5037a038c04f870c81c71a4434780e2837b0264364804b009a07d40de80e3074617b40e283d908be118438640e381c600c20dec1f501321b2416282a5138a349c025804d005e069486a8e7706c60c74467870d0b36090c55f8345037a08f41e18350863b04ac8708531185e3a020fac099063a07d40178f80863b1b2416289c51a4e013402a85770a6231120fac0990d920b14152804b138a349c02688cf0b820d8c071834b037a302c1c3853919b6450a0dec49b009e30bc09888c5119221b431a84c481c70d8c2e1804b009a1b2416288cf138a038c18e855702862eec2fc8f91092a14441f588d0813f04ac870853120d5026604f82cf162a027c167836b009a110404c81f5037a10541a48b0483eb00bc0d285ed0b8240ac1d641bd809a11041b5809f20320c7c4ee804b205625244f288c320fa208c50d88be8133027c1b5804d0882012c33681f50e0a27747268415037a134404c8c7e837b25247bc882313da41ec0de4415859e0cee04b89e683eb027c16784e3063d027e0fa836b082a0cec04f8c551cee1634726409f813e07d40258705118a233c83d88170f66230c43688bd0a46440a19dc04d08820dac04f8415089a279443581f50096065438288cf20f6205c3be8889067621b2226c2c51546170c00a843d844629541088192882b012c04f81f5009a110438288cf20f6204445e88bf08de0d6a0fac09f009a11040258c9b093e234475a88cf179e07d218fc04b009a1c3218ec009005a29d20fac9e503ea228a0dec8f9116e3a8c441409f8596271402684410096027c2d68f2c813f012c026836b00eb2774386404b809626242cf809f063201d40c28ea480eb0c7c00980750096167c04f85350dfe0dac0268441037a0d8c18e8f8d13d211346dd910b09d217a4190850e863b012c03a86ff009a110429a81bd063e279446588bd11a210ac4128835117e22245198ede837b1bfc0de8414813f012c29a807506d60134220831d0686027c43582c5034e17041b18b0513ce290c473869714fd027e37f807506d6012c18f8511117a20d44368bcf1936027c45f846f17710c76025853506390c7e0258535063d012e380804b063f0c7c37f841580ea3d6218fc075009a1104514881c837b01d405d836a80971bfc03a836b009a110423a87010b3e0c7c02589e5037a2344465841501a2012421e82fd114d1056026807508821c0437f836b08ea167c18f804b13ca06f420a88d105962a8c465842b104a28cc28585571fb110f621588230f0e228c581888888572b14464441580ea0c7c0de89c50e0210aa0dec0750dfe0dac23a87010b3e0c7c026804b000e06f436387cb2216142c2ab841508572b9c27444158176234482b8fbc837b013403a844113ca1bfc1b58c9b01761b2415288bd037a228a025c007009a110416084151042012c21589c4882b01344fe89af1b46288218fc59f0e0211d403a836b009a110420a850d1876141c025843d063e15ec5ee89db1d7915ee2748e171d790c7e02689ad063e16645798d090af510f62ab86ff00ea0dac0268441087a26b464d443d90d6234445f8fbd1172209220ac701009a01d4220847500121bfc1b583dd082a42f41fe843f087a142c02584bd1d7a17b40d389e513060bf436d862f128e23424c1c075009a260a20ac41515e9167e03a8eae88eb01d4813431f809a166c283431d80ea01342208ebc81cf045410b8273063901d603a86ff1196039c7c889f509b222ec76b85b721d5039e03a86ff009a23445e7870111862324465853b203632cc4db84d9117e3c9453d83dd10461f8c76b8cc3189901d629d86ff063e1c0423a80e70b3e406c4db84dd09b201d4450c5b71dad167e29d87010dfe232c23a80e71d06037c2cf88c50bde181446388bb0b8644f223ac53b0dfe232c18f8869098632cc5748851114201bc2cf8474914314ec83740e78a76001c073407580ea3294856459f870627dc70640e7809a039c4c987c90b36167c6d185f88c27184c45d488b8e0a232a03bca5f090a01dc42042b3906a21b415988508fef222c45e43bd917a20d443683bd11811e9634c909e8f1721fc80688788a07002c0048aa3099a0e7416284b50972050458741b38b7616e461f87f70b6e140c36e87a5036616f487441b38b7a1fdc55181c50e0230fc81586ff099a2bf41d088690b6e0dac0d9878b005608c417d859d21fd1e9636e87a5186a1b223d2c5b7187e1fdc43486ff06d61c0415285bd036643a4017802b04620ebc2ce84bd1dc601f417d87a48a0716dc61f889b187a21a41b5902b0de6228447d891d109a140c4428513183531d602790b6987f385c61ac86915cd1fde3808a430fee230a521d02b0dfe0b14551801503aa38fc1178c351b5e00323fbd02b0b6e226c3fb8c3f10d621a41b5883510da23048308471148531ce321886c8f1716dc44d8c3f0b72) (ReplayFast.packedGroup 6 0x200c38a4441928e2212148c279031607fc13b428f8ab2158455441cf870213641ed83d7087211aa0c7c36b09b2063c0cac9e91111063e1b584d9118e0134468827f039e20943be87dd032a22fc7c490ef0b1a21440cb859511461b2450b89a9071a283c46485b9031d073e02688d10eee0daa0cac04d11a20dac463877d1466065487088c30ac2073c4b2883516e22a3c877827f10a216340cb84a4832b28cc13f88c7009a23441b581950a22124c298853b1186233c2b081cf070223143bb882313da1b4417e88a721e1073e1b588c7117641247c48834832b1f74519877d118e0134468836b1f9e20d40ca80870ac215c42b988c3039e22ec1c9823f14da1afc23d897105221b7c2f141cf988e3ce20caca3308821df413f804d11a220d4043904911760df426c837500421264006828f02fe228c5818f731b2e09d42c681950426073a220c04d11a201cc29e84990256137426c88c3106a433c45d428f84fe013445c8cb9051e037c22082f4851f09fc65c80210f123a9c0f6883510a216344bb8087051d22e61be838321511dde6348b630dca171c193902f07e614e433ccbcb0a190c1e45f88d11196155c2b085710ae6230c38088cf0eee228c45c8817104a19e439c8307117a13544f48f79137716fc5e748b98ac2230c46588b913d2137c60f48b98efa155c2b088c30eee228c4448255137622e2581c2a5059a3dcc41a49bb9112155c2b088c30eee228c26a8f89138a20d42c68f728eef12bc095853121c21ddc2e18d5d0091221646685b7118e126c1c0915a8f231be446545438a8e0c6657b83190a85151e2a389f700e60c6c24e85d904f5151e4a3849d070640ca2a1caf70316251c13d44518a2a3fca17bcafb09922c0c17b85ab0a86151c4d38e1b029e31b424d42f796061c0457d801509921bec65987ab009e30bc5878355070e007400f89bb16b234e479789a7036e11442ab8bd7149a385c2df81a503ea3ad40e88c030f220bdc45188851f7a208c4f6901e910b255469a8884961f2bec58187ab19661324587801d19b12c3e6868d391e612c0e79d85c1161e2c0c3d54b0f899217042a1838709362c0e2e1800c95f72bec8158a4c95f7132469285b71afd2bd628f873089eb1f8c27a8b2295cf237c59788e095c318244374add9eea228a562c51508ee35ea55fcc4b11112aee1648132819700442aa846509c21fcc1ed8355226640540654a6f873a29ba53fc58315c11d7620e8cd885c30afc3ae411f89860b1c160888680ab2844815805481fb0194065403f8ab214544018801101627b451787d50da2081c3e08477095203f42d287c309f6047c01f872d05c239ba53dc51f167529e68338ef494eb069c2f649c18d8a270464e4a5f9c9a28542f64a43834e37dc58289e7027e00c4726822f00f643541e386bc81f70b0407d4a3f8a320402510c5c10141286e12b87c293eb0b0c4fa4a07995a12e21d4c3a9195527d604d89e693a715cc67c413993a604e400349d39ed604e400449678996259a4e1c2ab049a04b24dbc13f014d26b66778c5f1327171c006498989ba343203cc4d100f1161e05081b688d70e04882846b0bb6007c2c349839622209451987dd095a28fc5074949a16e251e2de892b8b760032489c5151169234e0db849a916b156455d8c8280ff130c37f902b138a07d403f48b39f120daa447c1a705451e5e26689c500262a941d28afd0b5e3632296c36f0f2e116202bc52d00ae296a21ec6c5100627b429590290879219e56d88b2909b159c09085a48203271c0808bbe8c9f0b0c267864e904317042e18f2e8ffb16f4032446988d210e42bf84b489e32c8c27886cc8eeb132c5d64345978a281a03cc34500f11a2e70c88d28b3f12842cf45eb8d16459a2cac27f0ee90a2609e8b5a81d7038488b406b93ba0a22006c06b0019036e06d800c81c3038400640a181420032032c06500190126024800c806700cc0064009801203aa054c0090151001e00380ea814b001c05240a7800e029a226c3450bd616dc226433f867e16542c98a150ff90cfe19f88210ffb1ff46f248218682285219fc33f07423fb219fc02f067e351c41080a119da00340c485c1036120f64ab88c090430cfc00a802f005a351c14e8e2f096e391c19c8cc1031209d441086f9208120860c4827509da1bdc75d8e15070a176a19fcbb1013634ec1a0833f1c5e2dec72385bd0362270c006481d8742133c25d47cb916a24ea39fc5f7108d0b76017802b0b320b7224fc49f10991cbe41a83a7117d1ad62b488c0893f20dc41f849f17691a4648988f08d1f230423888bc8b3f2e547ab84a914ba021c41b458d906a214415688888af71ecc40b91088a6b15a445f44e3984a22fa24fc83f0aba20f2245cc2d117d11d63fe8d150019037606e800c88bf11bc40f4441809a3e2c5f68f0c887b11bc4e9426d8db6176c17e826c8417131c39f4117822e2bdc29d806b04162b7220ac29f02d6330207ec0fd020a169203cc09b058e005c85386b500f10f0e0388efa876f145460c43ad809a1bec48b851512490d8e54e898c86a332b45ec4345858e13445d6896707560d140a183b6868b1ff471984b315fd0716434870c832737c424a84991d060df4350413380e204ca071c0e31241027e382809e81c72f94495409f8132038c16782cb013e0c7a071c09900ea)) (q (ReplayFast.packedGroup 6 0x34c3688d2b0c5e00ec3c38771049e0b6c0da80010a5203e4599851f05ce3ccc15282b71d722304193815f106a22f446184d7175222fc1008267118900064f68d2b06061b44206803b040a1e1c127871f0eb61f0c047832d00be008c0008862811f27b418186d100761e1c8078a2d02be13dc011404581a62332011c03b13da34ac10283030da2103439a876d0e621d8c38f875b0f0e093c0bc8a731eba011406b8023024e023a133c9a918bd0806102878713da29cc7ae87c30eda11ec23c871c82072ccc127803b13da0c0c3688d2b081a1f0c10285a10ee2099c241852f00bf00ec4f68d2b040a0c0c368840d06862bd201dc24f0f861d143b8824f060609ac4f686d1020634ac57180d30f0e120c01d874b0c72080460b82e9024e13dc06b87590e92017c15b8c7a8e9700ec2418103081a1c7c3a588f28e8b1dc4127830304d627b4368810315c6034c5c7848300761d14479c05f056e23323a2c9ed06061b44695840d01fe1e1c12787450e961d5438f84570402305c49b82e9065a13dc06b434393da0c0c1a186d0811f023c807475d922e2fbc47a40ff93da1d7407f43438f0e093c1a187c28ecb11dc45f475d8dfa079a1a1c4f71766057c79941e7809a27b418186cb03ce243c09986d083cf27b418189b91185034e3ae86fb0686034c4f68d2b0df2079c31d891f18c224421a1c03306851d7601988d081a700cc1a180d28bd730c447f40d381a600cc4f683030d9617ac48e88f317de135447d45eb93da0c0c37d85eb0da22cbc2dc8b648bd71bec4f686f903cf2494630891681a700cc3b889ed06061b2c12786c9054a34ac36882670a22013c2db85b909320dac44287990c661bec3ae40338066034a07fc30301fe232a019c70511861e1c4f683030d96093c59e8d2b0da218bc20685110066172c0f3816f040a176c2dc87350eca003c0da81790266057c5cf8e8283cf00cc4f683030da214444458771049e2b8c135804f03ce0a944f58a0504be126426e81f5117e22ec2db8561118e07de1c9898283cf02cc019c8c513da0c0c4dc88c113da34ac7d583030da2144431780d311161dc412782db0b8a00cc135804f093a2ba424c84d9070e302c2f58f1f003a007c4aa8db91876111c67d81f7210900ce4f68d2b06061b442e284570c2e103459e89b90f0e093c0b987350e3e1db43ad8f5d0b8e00cc06b8023065a079c8074a018552444c58e40d393da034c7a288ca81a727b418180d31195222e50089ed0d96097c16d8bf1142e3d144454a17989a0daa500c8c1117a27b41818bee93771b2424c82a5164926a6027826b02de176c4cbc5b91f2125de6f88feb0cee0e3c4d3496f86ea343424d4969a0ce0be24b2c3611a8925662db80608ab73bac5e0850c889f113c2ad85a2814b2b5c4da81410149255661d85990a0d253e18c8d18922b096c3fa48f395a21b444aa40d98232045406c83f91de922e67cd8f7f0539225e29888969127019424d44a5842e045401043b3a0ce143483184a48297052c6b64307a1ce23444dd90e714521e5c1d988d1060e14d44128a330d6b22fc35a8fd88a6b14d4370430791a212bc4518b01104a28cc1b583071fb114d629a88c0910b245428c88f287670ecc4f4483f93ca1e2e4288889118e2f4c5d0472995160d842d1872918b1149641487d5104a28cc3d98a8b08a61e845f58525174d1e262db90e68eef126c1ed8c2f08c204c44758f068ec30e341eb429180e20a423aec705129d1b0e03284988d4b3a841794259849a2e6a060cc57117502161c089eb018237ba040c085010225ba12bc77700ef095c03b88be84af1104365870d0d86096435286ef009a110446183b50bba3c4c460825711111bbe32e8f928d4b232c3b086c284af11dc12b457b805e00ac2cc9006894f1974725444192b2233a145c28b18b1096603b88bf11961b0c83486f3009a110212bc55916362b145ef881704b2095c519842d094d110646488c1118622ec467813314021f444f68adf1899088e47f8893121e21dc3c4883e834b385c0d381a509d202f44ed41a58446069c1628a550536084460140778d8601dc36484cd185101de36185b7088241a437d8959009a06943cc88b90d8619b475a86ef0eba1e2c2bd88bd0d4a01da3aecbd518a91bbe45c90690df61b0c46580131ae20e942668b0718a9110636185b7059622e444286c2834b256483488b9054a1b0c33685c10b6e170c0d285ed074a17a402780491e5e00344d386ef0262228c22088ce8bd3130c574875d093506962e185b709861bec2f484b51e622dec574849b034a10740098b0d070d2566379906891731b0c1a88c28910b1e5c526478988ee0aa41268cd48eef1bec834413395a62302067c2cd09ba033c09946c3a246232a35fca991f19165643085f5127514162e285c717fe419c475850d0f9200c46d185048ae316dc03a44a5894a3e2c285850d087e00c2252c0e5132d11ae6178130888323244658ca310d909a643685bd0b76125424d87ff009e019402481f504d2176c3178cb1084227dc01088cf041e0be4262426984d223342dd85bd093601940fa8049092a14443ff886d0b7205bc36482d1030e2bdc467832512d23f8c45142698b6e231c2de85bb11121b0c220886d12b209342fe85f71176232c1c0849b0ffe013c0328663106a176c0b782690ee2) (ReplayFast.packedGroup 6 0x230c101805301221ab4468848106d623042ae814b0b960ab43c781970aba11c441189ed0f822224463886d04b208fa156c8890296080c461805312b22344240836b1182157418688a316c627944638255104a20d4428877d05590c362ae852305b6065c41189ed0d9a2fbc41287b308e2146c242840b0619065e2dc8c688297231402988c7040643c2048c8d109020dac460855d0d96148c3c48307012231ac126814b015e232c27382a70a5e19d40cb8ab115661b845aa863f0c7a0c2c414832f066205345b985a68297024412684710a462ee46ee40538b6e080c24080bb0bba080c1da88c311a21b2c240852309060fac0a58307095e22fc46288cb11821a5456d863b102e2f7c4368ac900a62fe21f5c5dd11a21204291806b117e23141f5846f095e23041b28a090b7e3eac78e8bdf10da2fe440b805380a612ac21642038cba080c6908ba68407230c2408203095e230432e902b08e2148c5d642038cba080c46188d10902228c44588230d0615745ca88c08cbb080c2408b9510da230c46888c10aba348429189c5099a20d4444865d117d080e6908f2712b2230c46884810a4620d4444886d00d60dac44d86950906080c45f4959918612042918959118211c45d6c835183622225d3c25f1186148c24187cc97433abc460471b91b22b2c47f410f821e056a1b2c7b91466271c4128a8b090e0d9438d440d904a10344144b9f8b7e110228dc8230f8220943d9851b090e03d427d4b9586d616fc04c4b8f968607bc833862d11d60fdc0184a79898627a470b801314e61ddc2e285050b8e124c0508a78961b1c9c396442988521ce48184aa5961a2b5c2d78aa496cb42dc6604b5b874a1be437d8e1b1cea2c3437590d5002519be4a88945129624f433787e0967729b437847e5978a1cb2278c6330fca205c2784b33821604e2592cdab1e5d2c8e2dd906720752c760088cc8961f152c32d4b078a96224c077c54915ee14ec70580ef21192aee1c0916087470b0c80a829e80db0044164806d157508461d1846107b103f600882c3160e00846a7837503aa067c80a80fc83ab074c10881d4960f0df422d83da960707bc6464a7389b217142df8f2b0b8e0e8481180a10b3a00ac19b8a72881b1ecc519840c95eb0c34368479d99661e74574423d8b8608f253bc4c319661ffc2a940c38b7a06244e28a7701860052047cc5709a2385c00b808f00f12b4e70e83d695a31c143c44acf8f8e362253bc1890596074c0eb822d0b6e324c53b8be0955706cc554c6ff0f1129ce09e8d5694db00bc0158598818f05446ca80c6855b0ab44c648af855a3dcc54e8bbc83bb07840ee8bc28f3b22bc0db473d8f3a1cf2516cfc713f9285e0508cc0936f00345f98daa87af0e041eb83db087233a2357c4dd059a0a42067c0cf09b21aba4c5c98b0b39021643486ff0e02073c0428012935338740e7411f93520dec08f49a9823e16f42c3426794ce03fc4fb826692ab01c457b86d912a9190600f864092eb05ec77e4955859239ea4a9c3391d222872493c00d09312476434891985a227aa36ac6d51ed225ea48bc6c7093524463638498847b08f470c8014880f24442038894921f1b5413347ed9e2a414a042c085039d16562ca86070fd923d603882c9031209e23adc3830eb5072e1c084210832072c60448f3929243f244bc189181121d6037811a8ab7419c2ad48638b7616f489947598eb200c242cc189057a44e23adc6550bb5050e65c8f8a81471d6c051800b01ca00ac42c81430bf1216607280a306be143a3b1cbdb1bb2386a3adc5c501451d6619b85f881b327bc78e40a381ca0364285853b009a225c38580e501b2142c29d9009009a19dc05181ef02f20bf444b83270a2223441a388cf0da220444df874b89061b9206cc0a3028605047f580d91875028e072802d0146050c17d816d01d5036607282f50cee0fcc7d680d900411d262de85b901d51d162dc8e828e6318e431b872c8e3f249c48489530ab2013448c440d8faa1ca2101c8c1151e28cc461840d04051c7628a840d10d9197623b8087184628cc101422785520934412882310521df44f687d5010611443688ca9065e089c0cd8b54881b093423b8cd30f861cdc19887b90fa2208c1d3840c8b4309cc13881d68a5f181c49642038f8a205c41284fb09f22c74101451f8e0a31aa284c9310dfe24d227bc87310ea33f443744e790ba17bc42d4433843210ca0c7c18f0907230c14788be88f344dc2734435853e26dc14d43298b82170c6cc404184aa25d458e8329173a04b421a8040816b02d442c440d8c9a2b5456743439f56204a181c9170a3223d2174c57f0b0600c2173c65d05350a1e2ed85bd0b76198c033827a84d740ac44d82cb0312252419f8eda84cf30240c38af6847f145458d86d109f213ec103840301ee1912102ca2f179226fc14386e484030af4724882104ed06f637988cc82f300ac01686a5105504de4ba81bd0dc1044e6b586cc820714d42578f7881ff13041c087fe81f30c6424e83830ea209ea06bc0711a62061471b40cf802e033a047c4dd175e2aac09b811280bf0dd424a40458a1224da01dc0211b7a2832011c393010e0aa44bf8a2f1a2229b411f90490abe4222000c0ff11a227b401d81b5004633d4000403b808a27b418186d10ee2097c15a8103001d008e02289ed0606))) (q (q (ReplayFast.packedGroup 6 0x10e26f86fb138a1c141834037840600dc465403d84d6326a01bc037008613340cb89c5007a3682021c203029500de0548101009a230401b84830086228c23881de815308fc461803d0406120c05488ca8087080c4658043090600f446180a98a46250c45f40438406065c08082db0906097c01b804d118211c44618523090202a45148043090a2fd43dc8a3313da1f4c56a8aad1dc902a60548203032e040401b8483009a230423888c30a4612042e385b9047e030406a8487009e09dc646827b196e007c0f782190c5a36c419040d5840600dc080804d1182230c3d787b3145e205c07a8adb119502a606a85b90202035434d869900620cf424081970b8e00dc24188c3047e03045a382f301522c0a060c4810a460bf406086d08153043c885814501523cba11fca29032d03560cb8a290406065c080803d009a230423888c30a46010c243804f01aa0b2c13c81891e750356080804d118211c44618523032e010c243804f090a0d8424180130dda3efc06a85bd15f22e943dc87d1040f168c45f844b150a316206ac48101a9010e2408483006e010a0efc8bf21a622220cbc86d02021be40cb814ba096052a0cbc14b006e040402688c108e2230c2918197175906be5dc8834832f232c6908ef6829700f446340f5880e2402021c1af0f5d00f62db85bf007a120402180d5890600dc46185231e3a030682388168087010c080905f012313341d284b50dd62f52021c101007a004c02186f90c25010e26683a50df22bf201ec03d06a2120c4618101007a13942df804d118211c429185c30b8216dc45f8f1d102e204440d87b30f261f545408c2109f6360c027836101a2112c6c88ef4807b417c0804037806e010c1638101007a1a7473288b8807b040401b86f90079010e01b8101008602448388b7a81231204080803700860244226804d018238ac0cb40c18d3a1a7c074803081230f145bd8091058211344fe83df067e1f6a048ce650756394425e40439186040401b80430df2013446088cb15b63132021c1010f22230c291881b0faa120c45f85a3089616940808817006e115402688c108e21ecc24283611466304462c8837071a1bbc6e840378202230c29182070906052c37c80370086205c40d87d50b4a22fc4658c112241010e01b81010df2230c2918d6c806f010c363814b040e040402688c1090200dc6a3809117de0bf413b841b19822fcc59240918b96040437c82070906013446088c3102e206c3d987d51196030404840378b96010c3638101040e052c24084e9076a120c02688c11186148c01b8bef1f060bf419c8767143900de2388523102e20443d98a330f26121c24284f909f600dc200834f06de03d400287950e6e1d54128825b105e21cc2b580d48297010c27288bb040e120c080804d1182230c0a585230df22fbc89588ca8297010c27282070906040402688c108e2230c29184810d960bf437c88cb153e1f4c3e8858f0f82013c27d85d501a228747ad409188e2148c5f78aaf102e204440d87b30f261f54243848509f213ec2278409153e00dc1a7811d06de00143ca87550f461ce404883e90ce6077c3f040438086081c10182fd0202120c02688c108e2230c291823f0fa203043d78793029508fe17e804d11821f040a5c4fb01a228744f48f5a81830bf42418101009a230423888c30a46232c54f814b20c2030441a4043840604041038483009a230423888c30a462fbc40b881110361ecc51987930faa13ec4658a9f047e1fd402182ad13d20962156c5cb0906040402688c11186418412882ad18421e842048004855b20ec62b88d484b321cc394886e847f080c79d420782021be41038f3a832f0acc0cb4207811e080c080804d1182230c1038aa30582232c41a886d0b72418446487b3102e337a103ced704071be4080419789021b2c1de41218dc216e46ce41019e4e120408088c106d612bc03588a3170e16dc5ca41019186234429184710aba040416d8121137e1e4c37284fb05c61fd2090c0191186148c3d788110da23e0c17e81208203230c468855d08e2006413f8523024e1ebc40886d105fa04040a5c86d02430b044ce41019186148c46888110d9a120436882070f9e1ebc2ae8471003241843fb8b3d058e2c5445d83670202169441181210299049e4df87930dca1b8432684f909f6049c217833281ef20a43ea8a9f11aa1494437405391a22304465849f0aba418431040198902014c5d088c30a4623440a5882313da1b342ae84710f8213e420186d1040e13ec07b88290faa014c2e58197069e00643cd836f0776350a0cbc14b104a1ecc46184711d51052e46188d10aba014c0cb85b700a5024601b80f501a9014e02988bb118a181446188d10902014c10188c1095e279404886e509063de4291814b10221e1440b877311460dac44488cb00d63d6c5c3886d068a40ac32142038122234429184710aba231445d8aef0f5e271c3d987930fa2205c27d85a50d9a1b4408e820716f90246291882313da052c04888c082971204368836b095e3d6c0358d6c8123148c468882313da3c7430b86d10d9a081c41487d50f8220943d984710aba13e427d840301ee024457788ba8123236c54f864480a7052c04888c300a62344240836b11821574101909d032d080e468848106d623042ae852309ca22fc20681968123) (ReplayFast.packedGroup 6 0x82198c53b0b8a0eca01fc80313da00fc58d4321940a1364168894700a10c361688a04860f30043fe8498855b0e0c4a7426b898e09aa136c62711d109ae1d285c30b82028425c426990c609e20c6c18d181109662de87c7031a3694320423f893a013c13642278702134c232820307b6061c009420389a636f460241df927e24846968b1a836f0f8428b84f88337202c3ea8801137e21320bacabf06d50526235849902ea126a096c1871811034e281870d1c2e16e42e3819b21d20c041a380310d12090c0f981b71bd2380c0e886bd078e0f34798849a8107030c12f80370d96230c45e88c70226008c26c8083117e04b469085030292144409980d314b2126462285c71e6201a45ed83bf168638a2096c25f006e22f401184d90226020c45f80c3118e04b40cb90f28293097c01b88bd09b204b40cb8889049a1b2c37c8a05054a234446182d10a0601fc0a485c703360c9c180834713c200c44f681f30da20bf40dbc9691f16262c7b584b6833711ac24c849b12ee05d620e8553021a26620a4c889049a00dc45e825f11923c74468881113da26fc4f08b1116260c9c2ab88c112ee3112096c037117a1be446886cb140a1364461825f1c2e0b1c70e8851170e228c53c88c901a604b440889bf162217d42ab88c50b7a408a096c4d904be1b2c78e86cd070218bc24d87ff1a9e16f46048c2f0eb23f847c540d38a2204cc52c906b0931020e01b88bd0046281446384d90942020c70b8e1d10a20f5c8864083818600dc45e802302261be446388d111862814152825f010621441688037117a136446385f515762312041c889049a0a3c6908835010e42bc06988250efa28cc0418d11151e157c23d897081a7348441a8889051e1a0432686e118ce2cdc39c85b9118a034c4f68b3d19ca115c39640d3810e1dec3dc8d110bc22dc2011c8c7006e22f4061825f1176008c2618483117e0e4c0ba88d1025a228c5c380d30f72208c2568b630dca01f41628a2a825b05d406181491182234445d88c7006e22f401184c3117e0e4c24184dd106a044c09690491112052c4648983058a432a096c835118e097c3df8a330f0220943408b111192052c44481f5049a04b459590af12e211ec572414982ea23440618037117a008c26188bf0906137441a88bb118e230c12f84771906244c38e8a39146a1ee4519814901a62094326833282eb1be40894023804643920a5c0a30b8e1a2428285c518262e3c6f840239176044c01b88bd118e030c461825f0df2349c4688e17106a07d4444824d0296144429385290f3a120c45f8393004641245958d010ede28cc0cd83311376209418486811309052e01b88bd02261be40a588c11c2e231c12f90a904d200dc45e8889049a030c46188bb0226349c41a88c711a2097c0fa8175090622fc1c98023165616e468088110f9e066c46483310da2303c65441759a4e0054468807f0f3a06dc2dc8df1071e25dc2eb82450ec608dc0e8414b806e22f406181130df2385c44488c711a2349c41a88bb1186097c28a855d0e3a089c45f8c690b720152089cf3b0186231c36588cb0226234402688c1118604cc1018037117a097c0a58e1702ea26a450241758186231c36588cb0226234402688c1118604cc101814b006e22f412f88bb03be05d4047888683bf077c4614203806e22f446184d9098622ec0efc48311ae22fa0cbc38104d1052e0a581759196231c01b88bd07023f320a5c037117a097c13441138d96030c563410189aa385c56840c3918e1c1404c84d50186385c5e340c38e0a2224080824d0df6234404c84d51e76009445180a9118216e406141019112093404c84d50df6234412f870511963cec69385b903ea232431980c31182317c054804f0989030e4648bd31196231c0808569018622fa080c6331f662e6c55884f51045030e2ab856f0ada13c425a87dd0e6e0e342f1847d08fe25c2054c4d50a6243843a28c010b7a419a04cc0371179010e2e185c12266238a01bc0370df6234408081130b7e2f3c0618fab0152010c2408a4d138a026426488c119c2052c4088931125e05d4402411389020dac4608519018604046b68101018612041b588c10a3211c402188170f66044c46240c38b6e030a0a5c51909021a540a58ce10c7623844838369153632720a5c81710221ecc4df8e7f193a4312089c98f0a99030e05480430202030c6bf40f593ca138a06ac151012e0332054c0a9006e1c1446580431ae102a602180370152230407a870515f6232c2db85b9118e21b406a8b6a821f1c146bf40f581ea0406382803681eb22fc05485b71196010c46080370df623444638acb1175035602c88cb119218cc5fc40a989023aba021c48100862e8401b80430e0a232c28c80a9158202ca054c0370df61b2c24084df0e0a02a443684711022035412687f481ab00dc26f80430e0a1e2470b8888808700dc38286cb090200dc37d84df015221b43658481006e1bec26f80a900863d6c45180c11a4a20d4465824f00b2231470b863b03ea1fe2060cadd11a1010e240803709be010c38284af1182146406088cb0226205c5198d25006e1bec46884811c2e1ad2060c0370e0a40da054c9c5060d010e01b87050d96120401b80a91e76010c26f83a506a212e44b98e17071e16bc2bf858316a200c466e8b591f1502a624080bb1e75)) (q (ReplayFast.packedGroup 6 0xbe419b80310c5618a411543c9800a1374261801f0b8a1064209848f07923bd43638cc1053a341417886b70c590f26643809d11d60e0e34484490061091e00281590d96171c2e2805311a203ec46083830906091c1c388070792137400a83cf093a154c08681191dea0bd403e832716be1b9414988fe879f00142e280691e5e008466081ef048a0d9c0eb43c9800a1b1c4034387800a281426c82c71c3a1dda123c00502b21b2c18e85c50242014c1c38a051c3213646258e1d02920cdc19a8689006211841ec86bd1b62158c1234383800a171407d80530d9629cc2c38a76863b048400285c50d96014c460862f0c922d0c1248811137e0c745398c9f14ed0c762e288d10906171c37280db064e188c17d4159824200141608a05000a171407d80530b8e264c86685e9114e165c1d88cb902b2027465a868907da08ae22e844882b327f41768ef4824316e436580530e1a1b2c02980fb000a056409088c282b30e0450284d91c3a0f5c5e6846314ed048646888c10aba03ec002815912920b144f5812082b3001407d8159098627a4011886c82b32344460855d000a312c07d8159058216f4660807d136e321c13b83111972198c1c1849d08320a4c37086e50cda0c9c35e8a2d045617e2149c8251466308c45f415981f62344460855d0243008c43d8121136613da07dc5b701f5046e40b8a33091503ee46088d100a601dc07d86cb0492204408d827f05b6056424188c3024f145445f8477024d092658d88c282b3001462584c3029200144f58337066a0a4c18e803082371b2c029870c81f7014c36580fb0e19040627388c080a7014c080800480a7014c46240778b7e3eaa029c00509aa1c1470b8b74800b03dc3658c4f118622f4029811b21ea1bfc3658c4f00ee018c00284af1182144c0ac86f311a22e0437088c7143222fc2f785250f1221e20acc11b095e1bcc26f88d0823712bc02986cb189e1bfc00288c10b7216fc08d8c570de623445c08013118622f45e984e282371bfc0028a4c817b144c46140539556014a04ac4710aba28644378ab5106d014e37f800500a602ec2ca88c480a7025400286cb189e01e403186ff095e230405e86f311a2230c2ae8fb3104a20a43d987d500a6144c45e405391a223042ae80531e0502f625780bc812b00142df84f50d8e025205ec6f311a2137c45e40958b8e171450b4005895e0b1433580f70d961bfc0318c4f012a0f243798005017a06cc551902b002a02fc61386db0036085468240bf862a324c68240bd81ee0f2425786f3000a16e407b80bd1a42046c643807d0d96313c04a83c9095e1bcc0028e17117a018c37f866b058a23040ac83271a2a2d0417a82491a0a382c4c383cf07a202fc74e803107e202720acc8d11d3e2d7c4128829120e23fc48187d509c9046e07b80bd1a421b2c627809507921bcc2578b81000a385c46088bd08e2234403186ff0cd60b1414e8327066e3a7c65a8159104a208c3d987c10d2216e405f897b130e116c24384fb009e034408d445b9182144c82e884e817f1b6c18a8e0b1926341422d83ed079e3a7205ec0f70d96313c1e486f3095e2e040028e17117a234403186ff0cd60b1427480bd0b7202fa05ec0bd1c7e0a645a08249212a341205fc8c1058a0a741938e9f104a28cc84180bf0a26232c28bc5ef0f6113d62e385c501423dbc79543c9858a12bc46085bf089a069c7c989e71a7e0c9c03e88d116be137c47442078d2a3d5207bc099119d001646088d10d961bfc0318c4f0aa213d42e58e17036616f45c085970d2a3ecc00288bd10521f5441187c1104a28cc3d9866b1182144c46584fb09f212142d180f701a20f741b0844b0eb2081c1e48448800b1bfc7d988230f82209451987b30d96313c49288771242248c476871b11fe1f0c0db83b51a42316444882511ebe0e5400244f58d96313c46188bd11a223042ae86ff0d96110446385130dc2209441487d511962a7c27285ef11b5139646885130aba0b146908aa30b4a22fc608911089bf00dc46786ff0882313c460848109be315c05d8b8109ca0b144f3807d09cf2b3445f44e5806e233c37f8441189e004c46184e3917e144c64e882510521ecc51987d515160d8410340bb889a02ea26fc0371856233a264c359092a262424e44ad80961b2c62786f317021bfc4688fb310461f8c3e082570a221b642a580ef0b9212b417c81d9119623144d088c8895b2304068800909f605e423b81d9120e24144d0890089572bdc02f44a5848a087207cc49d01f20e0c2ec903287d31d4c12983e8893f16fc2e185c101d6028472382a288fb251c2eb8fa6889f1304028442f86320e0c7fb442d8b7a16dc4319015057e2d9220dcbb11cca026c2c9881c881b01c4762440b85e607bc57b4225844a0cca1d5c511092a1e6218ec3ab063907860f0861a81df152c077433f8216001a148c4d7057e0a4202fc05f067d1026032800d05b1101e02f892688031a941f5cb3305f50fa623d87c287c309344e4422193a61c9c4b686e30442186a1e6c0011d810f1e56b89b50f56160c6df43c593f2249a036c4db00da332a130c7b30e6e09845404269831209a21dec5850e21057e0af81e487672ccc17943938d8a200440f843d13090dbe1268c3686cf30bc25282f8868b155c5c08df115e106860be81a0867f125424c837d00d2) (q (ReplayFast.packedGroup 6 0x27408082c7000a013446880a3064e0cd4018810d185e04ac2f48483024a2442086c04b119e013446887630f92144429884830219027608080a70582014c02588cf000a02a42db811f024e02740418d66824f16ec2de90670bf229b4591409d80a6013402588cf000a02a42db809d0202029c160811f0b7616f483388d101460c9c19a82950e5600c477a88110f92124c03485110cc61b442ed82fd04b104060538e1d058e0b04029804b000a13640c9801b12de04042de85b700a2419c23583d7066a1d8a080c12700a6012c467804d014e001416082c709b2064c00d81011a7204ac24c85111e3a20643f3816d02d6170c0ae8fab03fa027446880a305b60bec7f582a305e6321c17e82131b3e440480080310cda087c55985670aca25b43b481e50c3624e449785f510bd049e029804b119e0134053800505820b1c26c81930036040469c812b0932144478e8811137e387446883271d420a545bc84b70e95040605382c1058e001426c80530326006c4b78e1d0146419c33b8335052a00c477a87c90926353a053c005140a00144f5800500a6040404e80a70b7a16dc2dd84150d923cbc093848d0ab5049e02980050b7a16ec833809d0096013424e85390a7a37c485c870d0cc6176c7f082588203135436440a780a6012c4678483000a013446880a3014e170c2e0906702020c9c19a80310f920496288810d824a3c72080cf9b0bf1029e524809d80a6012c467804d11a200140518e19058a32d404e832718961b244f5801509aa120c38680a713ce1cac40881010a2237c445f82451192075c56f8187024e236a080c09d064e001470c82c500a627ac36484d5009a23440518cb51896005405389e70e561f644ed816b0096233c241842509de12043e480df20ce0bb42dd84c91f563d9c0b78101021a2404093c92d03ee24ba086c5f3118d040662488db11be209c1b685d0814f0a6464381d52015027633582c500a60014051827f1f26345414e85f920ce0d7478b8175190d014e0298339013a0b143358d69053a029c2fc813901f7006c0858c06814f230405388cf00a61be419c809d058a0a7403e8d691f261bec2e285b901f63dac2418a1d05fa040428a83ad101a17bc49041018da2205c5198b83117d029e3798052813b014c379809d014e014c19c86fb0c82040408c80bf07be27f409c8b4b05f5040619c84f3143a043409c82a3046206c42df81f8813b029c02986f90df6001407786410b8e170c04e80bf143a0a240868006817f0464192409d80a60ce41ef809d13f9029e05385c7000a014c05385c50de60ce437d821d0b7e16e4866846b02922ba424e84d905ba33640d88b5912a5029e02983390df6001405380bf020202841ac8cb2820304047b58c8706b2397a080c2fb0cee17e457c8b3a817f014c00286f306721bec4fe829d058e1b1c0a440a780a61be419c85c3014e0a8c0d48b1f1aae042c1448006814f014c37986f90672001404e8d3f07be0b1c23580bf15d2029a05fd0a3028238aa04ec16907d62c7a029c8c1000a234402988cf0dfe018c093809d0b7e17042208101117e02fc10e8acd00fa08ac61781590db60be417a820f166905660ac8053119e018c002809d0322049c11e86ff062a12ac526423d80a6233c002809d02b21364031800503221bfc526422b800a126424e8ef509b2174c36386db05da0a7210ec4dd0d850646693823c817f014c46786ff000a02742df8441020222fc62788c315ee07f428888d111820b6c05f410180a60014093809d0b8216fc62784c30142269c25c820d188502fe2ae8477193a20a43a084f909f61f5456685a50b4603cc5c983ff17ed02760ac812700a6233c37f8c4f11822344002819109862e0410e809d0a221b6457b81ef16820be419380d11d3e208c3e0876509f502760028053119e049c0ac8191098608742e2822b013a309c36d80690ba6127204ec0050322130c02988cf189e049c0ac822b043a17141d886c709ba00542cb88d11c1602fc660807d190e0274797810111d600c424e866d07da105c22440bf80c61bfc33580be843b001403186ff0b9212b426483172159064670b8053119e313c09381590456001403186ff11a2064462582b3048e171410e84f515ee12640278c2f00d23cbc4758c27225e0bf41938e9f104a1dcc43688c515262142123c00500c617241ac8887095a1252115c00500c61bfc70c84d9032212ac00d821d0b9213244b787430959087618a865103de08743f6824a82b3014c467800500c616dc0ac8085140a1364569415980a6233c2db86ff1dad049e2de816b000a014c467812710d20b146258434824f014c5a988ce8243233c37f85950a1224b42fd885a81f71714794405380a61b2c386812100a6234407d88c1000a0b6c0ac81270986385c880855d118223447d58e3b10461b8475588c9118214544688adf102226fc58888c6824f23042418fab11a209fc1248811137e1b8409380e282b3048407d80530d9600142e281590b8e091c5ac822b06fa302c20b85870b2e0ec418e82f305ea07cc7b5912e863b0cdc19a83828457091c00281590d96171c2e280fb00a60e1c1158893092a0524443841908260cdc19a859707620e0a115c6cb00a605641c3824716b2001418e85c70b8a048407d84c309ba165c1d8801507921274617846b11d6) (ReplayFast.packedGroup 6 0x40401080a320e6001448c84c300aa21a44678297014b030c43640a3810a41cc797844f002a130c24c849b0202027402a8053000a1b244bb8763217243a411785d703a20b42042c09d098601540298005134e12e477a8443001a01a403283af140a0e040428e5d014601340c9870d0642195c09640a3980a19042a981cb014e063204ec4c300aa16f40248f6b089e234a02ac5b700aa02740298fab119e046c06d805300aa3eac467809d000a028c48e83510bd1028e06d84c30146015431786db013a001424985c1160e2472051c05300aa16dc7d588cf01b6382c2a480050de6234437f825700962304627809d1186157437088250ee6265417e811b1112093426189ba80ab16dc00280a50df202a406d80530206230405185c3024a01544f585990b8216c202ac0a5015217040028055013a0b4406d86c70146014c37c85c3024a00c437f90671f1636144498b590b3632bc66c4125805e17048338a4e820702a446180051112027405286ff119e040c02a80db05a221b44f5824d158a22fa081c09d014a1bfc46780a900aa036c0028889118a230c428886d049a2b1430688bf195e22ea055c35116b502a62db80a8813b16dc04e80a98e0a029602a9036813b018c467809d01721c3204ec0550df2184c46180630df2014c02688c1119e001406d8f89111216dc3cb8fab1c761ee43974075874e20d202ac0db00aa16dc87789dd1935015606d8d2700a60014092809d0152015405285b715ae26d4281832900ea20847b580ab149e2ba47c585ab1641015606d80550e0a16dc17b405581b600142db80548153036c04e8d270df22d6c614409d8b6e001408186fb11a2014c06d870504ae02a429a88230fc627b446084d5024a233c69388891f563c74367851105fa12646178131117e0be419381d9013a186c43e40a981b6014c05480748207014c2b885b7024a014c0028889119e23047d582490206205a092c0db10d2046e00288890de6234402986ff04ae012c29a8825020721b41268c511181036e45e8037119e1bcc06d88bd006e233c070c6ff1196214430387891189036e00288d100a622f401b88cf0dfe095c0318c4f095e230407081b302062e0405e80da81c322f401b88cf000a222437f8063189e12bc460847110da02f464d824d1a4206ba029c0e100a6313a070c0e1119e014e01b80531179038602984af0de62344002888900c61bfc08d80e1104a21b4126868f0e6d046e0c18053095e256a05ec0bd117903862df8f7681b7001441487d5119622f446187cd153e348445d40d380c621b202fc55d1185014e02f85c700a617140708689024d014e02f8053154d029e210854e80bf014c2e380a703de17142dc80db05ea046c0928927092a017c66c8b5900a6171c2df80050236171410e80a703de049402f879d0762126479780690b72125466c841701b618ac06981f30e021bcc2cb815b0892051401841258b7e13642dc8df88237014c06d82f505fa171c2e280a701a623040f7851102322bdc6de8021119e04940958ef5020201f434b86f111a2046c368414188ee343c254412b814e014c0f78af701b61714095412580a6171c05381ef15ee036c17a811900421714002802d024a04ae4c98130824b02ac77a40db814e00142e385bf0b72171406988c103de222406d804905de00846468101025636f420e84830936136426e81248257171c2df80050b8a012405381ef01b6008408085b905de323406988c11112087424c84d509b2120c092c8bf10da11dc54a859e81a707cc0f780a3206a37c4018843f0cf1029e02985c7014e171489a40a780a6171c05385c500920bea053c0d3014e1084209862c814f014c0698ca1014d034e24c849d09b216e484240a780a600847df85bf0b722d0406980a70aa5034e24c849d09b24212029c00500a60bc42e285c720ce012406d813b01a60494093c5bf1b1d04965a1862d024a0fec1ab84130939049637c8300813b093466940538b8e171404e832700a618ac17c8127024a0bf42df800511121bfc38086f31c161b644688411043a3a7c24e81f5104a013c436877319fd049e029862b05f2049470586d9082232ca029c5bf013a014c08fc6f3023d014e0298005060204948278af7024e00c409f8e7900d225ec61382eb0c59049e1198f8b130e18b2092c5bf013a047e467810d810621b2053c0a7119d014e2df809d00a60c9c002866d0c52034c17c8347067a04fc73c86a905fa234403286ff119e1c1446082230a2a342a055c101015613744a0821c8203130c4cf409d8b8a00142e385b913263bd409f809d01a604040f782eb1919040617c862d1bbe32e2069c7a5172d027631582f91972104c208849c80a7001402680a30696014c11982f919720fcc6dc40538b8e0cc446780a3009a0c9c002830106962e5c04e850b0a1a0fe42dc821d0b7e014c053c0c30a3d014e2e383310146013400285990f3a130c029409d809a23442e38331119e001428885311be217147c585bf05fa32c436881eb102213fc4df86e50906130c4d384b520e6335c029c0d3061900160028053009a027428285bf0a7614c40a5870c813b014c002804b014e0b04163810d08d6027433b8df120a10276029804b000a040404e80a7058e0b04086846b0bd2321c151816b20ce0d6448b410d814e0b04029804b119e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac34a85b9219a1bcc4688b811eee20943d9829300fa27344fe81a3069204ec73c804f00ea121c3b540759182144c427905911e101ae1608aa28067030426c89e9002e030403590ef002602a4053807500d60304877858d0152005c01280050dfe1bcc46889e500663a7a03ac053119e033c02688c10df2145445f8075102e35b203ac88900ea014a067c0250906033a054c0c109b243bc0358017000a228c2dc80db1112163405486f911a2279407985c50b8e249c4c98df10936192c86c810f104a1df408188c6821f00144518b631602155c3368a031c35040e12a898d10a103ce00289e511a2228c44482550b1a014c460855d118e2d8c1b1885081b72d3c06040a9818213642e38407004a17144c980db01e6190402680a881e700146eb8c8c81b70014451806b018243bc2c680170de620fc46840c181b627ac060801700d60054079810191e6005c6fc40f3804a120c00b806b2262033e468800513ca16340674033953a00ca06dc01705964392067cc7d0065030637c80171b1d01ae1668c5d00d6029637980f680d701ac35780f700d61abc45e8053002e23440358a290d5e3abc37f88cb118215747bb88290faa0292035c00511a2005c029806b11663484460855d019e2d8c4128a3301b61bfc079878f018103ce4aa8fce8183230434a80c081b7014c4688017116623042ae8d21059a233c364803709a2137410340cf802e22cc4608d210f1e312c34a80c101871bfc07b40c180a623442ae88cb1eee20945198f552106144c28b406b802e433403588cf006e3e2445e406b800a222400b878f1146234401280cf06d61a545c0879e802f16dc035878f002e01ac37f8797193502962898f18813b186c0ee8618802f005c45f88cf006e0274165809f93d622f204ec09d0c2628a4035809f0f2d01ae45f8017814a03dc2db86ff1196029445e80a50182128400b800500d6230434a8053051e144c46280c3196e004c37988d10d160d9435a40c380d623040c180530dfe1b2c14784a1173e138a060c4a1014a01ac4608053051e22f42898f190fa61ecc83a8e7e802f0294250806b0d2a014c147800511461bcc46891270de61bfc2df88d114520b34002806b1182095c566807d135e27f472481ab035a0d2400b8135018a1704899406b809a02e4052806b015102e62df804a814b027c05285bf004a0c7a03aca3300e902a6012870c814b16fc7c480a500fa02e472480a88173029479e8888814b23040298c230f7228cc4f68825014a277412b88c9193a234437988cb164e233a052c0a5015316dc35f40a59182014c14780051146222441a847714e1027e37f809d8172233a041c0011045018e4368023223d014e4618025989e00dc45e8705004900ce00288a3111209546068b9d105a22fa012c4d5000a228c62786fb11a2009402980631c2e349c44489e510d607d445f89e1006621b2031c4d51389014e26a8025138a009426a86fb11a2313c00288a300a6018c0c886c91a4e22244f2886b054a020c2df809e80a7009426a86fb11a2313c00288a31c2e349c44489e510d607d402980839182309441288230efa00cc4c8882e80a713540028c5f132e4382012c02500a62302012c08309aa1bec46880051146317c012894710d9014e029808309aa001445186fb11a2027445f8afb014a27942c685b70f15029662780a510da16dc01140a589aa27a204ec851000a228c2b484771eea1abc41a877f0329020e526805380a60a945024053940a020c02984d5000a228c62786fb11a20b04166888913ca232c04e88bf10a220d43c588af1ee623243bd877d13da20946b6862516ba14444608557135902760418cb700a62a9479d40838df600140604063989e030c635405389aa313c2d985b7014900f602988bf0de61be4467808310a200f443640558b8a264a029c601117500664638083119e1bfc5e34005813a233c029804b1182006445f847700aa231c46480a9090600144448063049a1bcc5cd88d0813b027403140a980c601540618c4e80c7036c0318c4f006e22f426a80a881b7018c6278037117a13544368055118e214430088bb0bea16cc46240638032018c37f88cf090600dc02a8053000a222445f88c710da22f406d804d031e23447c488bb18ce20d44128a332091036e461886d00aa231c02988c9003222fc03186ff119e120c16d88c1026611dc06d88bb190622d43dc89ed0f8238ec27d863701e62bd206dc6ff119e00dc45e88c300aa231c02988c900321be426c88d1140a19ec1db8cb707ae3eaa031c0551196231c4368063119e00dc45e8ed721de3bda069c1651029029e26c83d6810b00dc88f40198032231404290f100aa231a042c0a7010a130c054c9c510d9029e0428869119e027602a8082810b22f425788c100a600144448471006e233c6278063010a21f4491824d0a262ee48158844810b01544638037119e1bcc0028889006e313c25788c108e22344042824d00be2e6a042c03701a6233a00cc055013a029c08780a7013a021402a800501521bfc37c88cf00323e1a054c0551afd029e04280a2813b021404e80a3836603da04ecaa3013a021400282d100c603da04ec09d09a2349402a86ff21cd02764678099010b16ec2de809d0986014c0428f2f0932028c00d81191fc5028e0428f2f020200847f780851e5e) (ReplayFast.packedGroup 6 0x28bc36884a904d901e600282a5009a01e480a8c0100ff2334362880313da20f43684079800a0a94015807d009a23046d582d90b6e249c33786c5100620044f68a2f0da22e0c13640758bf207e400d813880d73a2403040638d8a200c46487e313da01344608f370a320c0c3198c3880c30bcc19f82fa80b700142c84053800a0ef4378404b800a126c13b827b06b2059c0c2907301420b5a01ec30f03d20be2011c005119a17fc42882d300220c9c27084cf09b600c401188a30672234423088c3090622fc45e8a37071a177c1ea86e706c220943d98f650ca60e342ef83d50dce0d841bf88251c161ecc36d85111515008e00282c304d221b416984e11186136c45e88cd05b60d2401186f506e2233a01bc4cf117e136c45e846f09c2230c24182c30b6e231c134886d005a00dc1938e65066e23444518a1f0bbe2e6201bc2c3053900ce00882d3006600f40cf829d012e00da01ec01103a60a8451d817d006f00c4511901480670b4c008909b0062316c2308d4f05320f641aa81d302fa4052012c4db07ad008e00282a51d720ad401288c7009a230c2fb88cb0dea233c0998022804b16dc0d388c50c120b9c45d4023800a3ae402688c111860ad415285f70be217f446588c51176193c00882d3117e120c01182fd1eb60ce450e8d691dc204f414e859914c610ec3439014804711dc2fe88bb054a1b445578817028e28cc611807d04c2033426d88bc8033001446640178e12001600288a3004a014c00b80331112006443688bf0906008c41a80871402234402688c10de6308c46780010f71008e01180371a4e22f201bc0331112014c00c88bf000a228c012803711a2290441487d500c2232c011801710da208c69088bb08aa120c2d48c410f0e209451989e5015e21ac23784530112016c0a68ac305fe076c172403780460b3c01b88bb140a029201bc04d0de6014c00c8061119611540128483002e21b400288a3119e04cc6314023814e008c2db80051146018400b8033119622244368851118a0a9c3fd911e8047231c00b85dd023d006600b8025000a228c00c803d170d006600c80230145006601e8023006e177400c806100e900de46380370046006400b8005006622240308053114600f402588cf036640ac46581f5118a22f443688bb106a0da402c80630f5e1dbc88184891a6632242908bb705fe1f92031c03311a2001445189bf18a62c02025c023013100f60528023803201840118c29118d00de03080190c25008e00c801710da128401280051146177401e8023119e21a45c34019806e018c055804b0031018e05280368097018401b86dd0306005c4678091022621b201bc017004a00144518b87006e018401281c4806f00dc019801700c2009400288a3111223445c3902b03ea2794266886b0b7e27843e1868f00961c3201bc061000a005c465803311a22794435805306d623042ae88c7117a19d423886e88067005c01280051146020c01984cd1c2e02e45c3403380fe014c240806b06d623042898083002e009401988c700f2023c04a806311a100ce03f8037119e020c0d982c500d60184379803280d7020c226807f090202ec035407f917a021403f408f80c2232a042c085058a027c0414085802e009400288a3170e02141da90d0810b22f40428e191175021600b80850bba023c00288cf00c2014c0128d79009a230428a8c4b118a17bc0bb408f80c2020c2618017004a00144518e17011e004c0e78063170d0216041886901c1020e0418025000a228c042836b0d2a02a41278061017223445c0875f1eed02e604180a4810b020c45e8083004a02e40308085034a029a05cc0830182230445e80370172233a060c083004a02f404188bd18ae020c2778695000a228c054824f035d02a600b886c81070184465807f010638647e6407f8106231c00b807e8107020c00cc017003221b2041c083014f00144518025002e2e1a041c061002e0014451806b18ae16dc15986f3119e232c4628ffd10d901ae30980618df200144518017004a2e1c37f88cf006e22f4035801700c201fe2db819080c3234400286ff119e01fc030406b8dfe233c00b810c80c3005c01280051146120c436808316b9005e00b86ff119e01ac04c4017802e28a4030406b9f12005e00b806a806727ac03a4017802e029c37f8a1101ed005e0538033002a005c01289c5020213a2053c01700664392035c03300c3005c76b4033806601ac03082c1140a2aa407b406b80660b2c87789bd03121b5c07b40618066018437f832101ed01865e38017118d00ce00b88c7002e0184460806b006e00cc09082c1006e233c37f88c100a6005c0128aa30de62e044688f77104a20a43ea84e5119500ce0198061118201ac01b88cf0dfe095c2388025000a228c44482550e6e209405382cb15461bcc09b88d0814f0184460806b002e00dc09040618066005c01280051146013403088d121de281415282c11112279412a88c90cf63e545aa406b80d62d3c45e406b89de0094002806b059643bc55188390d2a2e24446406b89de005c07986f921cd00ce01988bd002e00cc1b588c100d603dc2388053000a228c44486f311a215743cf406b8066030c0358017006616e4052807586d6230401280bd00a60dac46088d10aba1b4c45e406b800a005c019836b1182014c01280f70dfe)) (q (ReplayFast.packedGroup 6 0xfbc46041358a7e2302099c57d118104c62bc88c0825715dc46041278a6e2302092c5331181048629888c0823f0fdc460411b8b12230208cc3f31181044e15583e0821f13040cb410d88e2146a07ec4db01f9042e234846c8077134c01d40f9863203e2083c4050a59040e23881b6820316dc1eb40cb857e032a07dc01f217103de2608a6e81e716dc3eb40eb857a1552070c51315dd03561648268819f15240dd406b92ba01aa05bc95f00c5024e4658dcd006f21b415b883500460ad405d82a5005a00dc45d402d8022138406a802c806f0a9405d82b510da0adc41a833b054a02ec15a82b900673934049402d834e00440754023856a02ec152886d056e20d401188c7005a232c05b8011019d00b605d82b510da008c46381a7056e20d4152809313ea1a3472688bf0906234451d80e101ee233a011d15b056a02ec43682b7106a03cc0d1819f0046025c0189015073600444b0846107aa0ddc4d1402392c200cc43682b501760adc41a82a5005a004462d85f1118a008c14e403381e60ad405d81a30062258415a80bb10da0adc41a82a50be2231401b803281ef0c9c19b80fa81e721b415a80bb056e20d43278483117e0a944b082d301e60a8419380f71cca00c446880e1066e233c07dc3cd114503de15280bb056a21b415b883501e60a844b08011005a316c01189a281e72584169801103a6025c0188461134600440be901507361a1a075c0cf00f6292a074c50f1181038615a80bb054a0adc41a809701c2279c46340e18dea02ec15b8835056a0a9446885fd1176036c26d88bd1346025c250848308de03844128a3314ba22ec01b80da81c3230c7b080b281b71c0c01989a2819f069c52a81d518062c12049ca750b6e0d7404940cd888a3544355823b0545030e25e8439148a0eba060c94d04820212002c005081102ee0028ebe8173001438f40ab800a3d3a054c0050771029e0028e68814b001416b40a3800a1c3a04fc0051289026600282d4812b001444e4091800a252a047c0050e0d0226002870a810b00144a84083800a1c4203fc00509d501e6002890880eb0014276406b800a23da031c00511010186002884880b7001449e404d93a227b402688c11eb626e445581e710ed014e0028180808f001415888cc804f3eac124400980160ce402680470056009c15181a9046206b417982fb0b92042c0044027808e00bc0058339009a1004118823503e234fc71582a5004e0284258858106b200641d59076804f001446680050016011c026802f0672100411a8e2b14da1bf475a85ad0b56155c1188d3f054a01f402982bf1236254c17e802680a70014023800b009a00bc19c8401046a38ac53686fd1d6a16b42d58557046234fc152807d00a63b1c17a813105fa1264013c4a31026009c4854053800a011c005804d005e0ce420082351c5629b437e858a808f013419c804700a605b403540538bf201d41d9404780160ce402682a3008e069c0cf85f900a60a242e480fb0011014e37e8339053a0a8c0d382a50016013446080531f56092440b87250d8a0062029c93500b624fa023c3390546002c02680470cc2014c0b4806105f604f43598e2a80a7001400580470cc21bf43ab862f06720a7415282a3009a230436e85f903622cfc068868d05e638ac35c8ef305fa155c1068b7b0b320afc1388cb90026377c30e89fb0f32128c27d87c50e821ecc40d86cf0fd5011e00283390546002c0b581b10b82179c0758e2b006210ec2c58fa10d79002e19c80790546002c58f84f304620214002807906720a8c0058b1f09e608c459f81f90412011c06981d9053a0a9446781a70bb6014c466866d00c60e0476b4047867216ec3a480310d2638ac21d86bc80170ce403c82a3001605a411882ef0bf1002e2db8005009a0ce400582fb0512018408580090092011c10d8667083e2a8417e8079053a0a94467849d00fd011e005833905f6042c17e8079053a0a9415188cf01060f9c0d382bd03820a2419280530bb600c4223844506c212f4023812d000a3b74362880313da2b9c3078106808f013436e89fb008e1b1440189ed0da21d745978884808f00140234083800a002c19c82fb02160bf403c829d054a0a8c467804d010602242db828900c200246a880491c5616642d585ad093201fa023c9451296011c4b588f681130ce4026802d005e0184042408386720bec151804d01120184041802f072206c2044c28901d2266a041c00506720a8c6a88dcb1c55002e19c82fb021601e415188cf009a198c0418089011e02145bd800b15fe058c03085db005a12f425b83c1075d023e46780790106042c33186fd06720a74151802f035208e411680910d7a176c20b808f08ce0efc25c409184de2b3a047c4170796119a044c6fd06720a8c2de8085047229b471540858b6e06c2041c0050216198c37e80d105fa0ce414e82a3009a0f9c0d382bd058607042ed832506c2020c042812d09d60522042c04d11821b7459689fb0da2205c40887b30f2612145c484fa81072dec25b8e2b097a0f043498a2680f30ce4026807907d60bca03cc5bd0672013403a82351c5601e437e8a6d0b76028203cc005009a0ce42de8075046a08c458c82f505fa34fc1528e2b0aae07a40ec807d119e1b7438885ab0b5a160403c8e3d0b6e04c433781ff13f61b14401880113da) (ReplayFast.packedGroup 6 0x151c351401f82f605ba00ec0d7036206bc03f80cf002a056c1528019055e152400e809f0a8e039c00f8659032225d424e8379014211d477a8ef901d90646139816f032200341af84230d76168200fc01f014506be00c80d7055e06c400f801d02b62bac32d80a280ff0a940ad801901ae0abc00f81b10a9201fc54c81119292284a03fc1af00fe126206bc1b10a92007c0ad82a5078601c417080d702f612741bc90151dea044406281c30745035e0d8854900e200ec00c82ad08f100ee1be8496803f056c381801f0522035c81b401f8e0606c400f801d00320abc01d81b30312326a0d9c1b1003a007c152815b00320abc01d81b30e06005474d81d30346324a0d9c7030032056c15282e104ea0abc0c48fc2836300640ad82a50ea20b8413b827500e600840c282ae835f09dc24e837d0ea1039e09c815b054a388400a809f06261d44073849d12ea302c1bc80a102960a7c0d1811a81cf039c0c6816f026e003204fc2a504ee027c36d807306b2196c24a84bf014505be0cf816f1a2906462488379078a11d40cf816f853e073409f822f0691056e023810902c605562a1812f803204b65b688c482133ee400c40fd825e33da060c0c1185e05340a484111cb9030624c849d0b5a10440a540b98cca02e205fcad71cea1a7c5ea40b980422bdc24c81150db502de09c8c27183a0424053cc0b0939027e708800c812b14645b040918b8a171c0a2408f8b720092043c3511e7502162ab814a80f31b8454685a280c7047c098814a80c3037c0a6405b88ee327432689d307322fa439e405182422e8a012c025121e291c2a3805100460062028c025121e16f46a585bb00d227dc36d82fd0702176c0b78547009e16dc0288a7d016d0146012890f0b7a352c2dd806913ee151c2db80bf148e0e0404f809100c602e411f876f137e2a1c0c8402580c2009402d8ba3011d00962db80bf00c2016c03c80a700a2013c2de85bb009200940438dbd025a083c10d862f05f20214030894d10fe056c7644085810e16dc05f806100b601e40428240810f018402d808e810b16dc05f806100b601e409080b70bee021a03cc511013e024404288d100f2025459485690241009615285bd0b76029c0288f2f009216dc05f81010a2201840128155053e068c0e18c090c5e32c459f82f901fa200c06040fd93da03f43668882818302dc38a81af1085029e030805b09a6023a04ac09f0122021405c8b2880c30e0444b8947093a3264550405b8f7a16dc05f886d018206c402d808700c211dc21340878b6e02fc01289391276210c36286331006077c4f68b0b1745018602d81b110da0dbc6e1800902b630da02dc5b7017e21b401280c10f7a027c02d809100c201e423b80a70012025412680870f861cdc3dc84f11705029e2db80bf00f211dc05341b18b6e02fc436802501821ef40d884770366018415488890012029e4518bfb014d06ce43682b71062211442380090c66228c5fd8d2a836301e415b883a835f0adc39f40258b6e0044012415b849e228a07fc89f001222da05fc4c10b7a113c2dd8f2f096e155c133838114b2144405f86710dc23f7441140bf84ce13042de844f0b763cbc25b8049070245844a38a59009e03fc05f815b13be23420adc0a30f7a21b45bd815b07ce007c5ac80471fc6131406040bf84ce13042de844f0b763cbc25b89470092013c1c08a590c5e006409685db1b7a02fc0b780a3004621b47f18b7b07ce21ac4eb41ad872a1c4a0d4c1450291049e0928127004100160028f98832306f4468418784ee09ec0c480a482771b7405185bd0352155c08d8b110486208c3f18191035a04ec09a86d90042061c0f484a4835b1b6c0a68e0b07ba103c30f86bd03b208ec17d41a98b7a0644074c14901d204ec09a85bb07fa42f40108437034b09140e341978b7a06447c5875902363fb407483a119ad06560c4847d0bb503ee09d80fa81a709dc13a910b01a5064e2db85bb142d06462dd814481f704d401040d385f23e2c069403d9a3a170c09d81350b8200840a280fb007a44cc41080a90237269408d8030831f17040b480a1015106360a58f230299060e5e087b71f1e05220c0c5c3225105f626d8a0c82ef17e4536814882eb3eac1c48fab0be239020b5c61118de21820b2c1650b7e16dc37a863082d3170c2e082bf202a279c02141658b7e16dc7d588ce82a745d411382030cae302201fc803007e18dc71d40fd856e228c000884a808716dc02140db8b860a7c14d8df7027e16dc2e088210062437c13b83351486036c32c8eba81b70af42df85b714863754010866906360802049cd3b046e2ec201bc86d004600dc05d82b5056e231c41a809301b622fc0b282d322b5036e01180bb056a00dc463886d056e20d40498169054a12840b588bb00221fcc270846507b6331c222839b16ce036c49983610dfa23440ba815302ee03f46de90a082ef22f44ab828a82a71384008815307b505d641a846509c200441ed856902a7054c010837f1345054e0a981270b6905ae01b916282d30e344b387f318ed0596174877482c7035c036415d8b7610b20adc4ef0aa50566277859c800f13bc00340ed89de03b20a6c50d1181052e28388c08293142c46041479e8e23020a2d0671181037606e88c08277150446040df81be2302072c0e5118104e629d88c0826f))) (q (q (ReplayFast.packedGroup 6 0x45c11486df145e200c3e082db025e0ed443688bf08ee2cc407e8431103e00a43f780030c2e028c35683e90d09000e63388c908ee016c00183e5170901160978007001a04e4022806f00fe130452c8069093101fe003812f001a008c03f86c5100226fc541808680df136c0be84991c1601bc0d94087808a04e400680871c160c5c1be817d093a30bc69c8176810f04e40d980df05e9011609c80a30c8e011436d4085800e230a022c0451c1501fe09c800d0aae052406f81b3062a382c1be834480c3170c0304065923e182446c4061893e170419a833701423912022c11901220532017c0ef0929001e37b8703000e00bc25f8061013601145238e8480c300bc6818545097e12540038a7f1b4e01145238c01021616d42bf85b7075e16f47984045805e001c25f8545092a326c1ba804500fe0282022c9b51e7500be00c802f09a61eb452388d1008a060479d4045801a018403285bf117e15a4022406581ce209439280370d8901863d6800d185e151404c81490b7e155c022cf77104a1c944d5402f9142326a003c6f70e06027c0228545000e299c04340078032234404f804509ae15145238007005e135c2a2800d16d205f424a806f00420dd4613821700ca2bb479d8b1d206d00be0be86d51c19001e02284d7001a02ec2a2800700c20152003c00d013e011426b80bb0a8a2da40be849500de382c05c83750db6083c03286c51056001c400802f137e170c3db808518d1027e381804509ae15141838c9a80c3273c07340458e0600640308545008a299c7e1404591a200348088801013e26fc022806109a6151407a80a7893230bc0538115062a34e425540a7984e2fb400d84aa813f26fc022806109a6151400687ad185e05340a4811f0aae04cc0188683013e3e2a022c06109a6003404c8045004a004c0804045a02220044df80e7008902662a284950f5a01a661780ee80c31c0c00c819d00c2003464d80a71a0612fc0348115029e3a12034c5450db600342a28c9b00c2029c25f8c011a06005404c89f700d20e2c0b581a122d5029e00680bb01da1b12030c0c10b72003405d86c5100226fc2a28061013e23445b185570292052c61780a680c3030400680bb0d8a20044df8545184e01844688b630aae052405b814a80c3018406f8c0b1cba0522060c00d01761b1440080c1013e27944df80c481f303bc24e40c19936003400a80990a8a1b6c060865f01ee30bc131849d0b5a0dec2ec814b07fa00bc10a81d702d503de0a480ef1cb90316468842b1195027e2a280c11c1500ae14e829f0682341c0ab81c30189003601587510a920064006803b013e04b2006c02b001a1bd404f81ae810340dc00ec4a71e75003601587510626006400e81b102aa033c00688d1106a230c45188bf09061b146ed832b08ee200c4008915103e1f045178c81184602041a987f505c613f2006c1b100561d440aa80cf06fa15241898019003a12740c68119026e00342e188d1119202ae46188bf118e28c436240799112230c3628a910e5d01560c1849880570154206802b00e203e400c85bf1bfd015600c8079063200ac02a85bf15ee42946ff405580f20c6457b80ab00aa00aa025c04b145e230c397888880f300ac36d8647183a16fc79d402b82aa00ac37a85430dee01e4036903680f300ac2a186f500f203dc13b82bd206d03de03c802b0a861bd40aa80f701562bda07bc6db093a0df4055866480f300ac37a8a990a863cea025c801202100ae0aa8019003a00ac03882e109b6012c2068d170a86347c03c813915ee05fc24d837501ee056483989b51bfd056646889cf01c503de1938cc513c901e60158ccb02a900ae0aa802b0096150c07b813915ee01e4260849b06ea09ec055817f014226c425b8ef5074204f40ac407981ee2bdc09c851102aa00ac0258019003a326486c88d10d8a028c0dd88031002202c3e089bf0faa038c08b88bf0dbe11dc03c84fb0fea0b8c4554117993a1b842ae88fe81ef055401580f70a861b6c1fa811704f609dc15e816711f9045e24c849d06ea0f0413d8277014a05ec0e085ed0b9103de02580a281df05345e08148809715142698498805700640aa854300e605bc06780210056429454c8dfe80570554025854302de064409c80a3161e033c00c80ef153201cc0108dff030a12940b684c1001a07ec1ce802f005636fc0ac84ba81df2c3c03980cf0042130407781170fda00341ce80f708c200c45a384b48323012c0db417982b6230a025c07302aa05bc06780210032291c0bc90a5009637fa0bcc70302aa291c2a283c71e75001e0f6908d02f2001a0b7c155003200740b7819102722bdc249848f214a004c46886c5100228bc45f8761166106ee40188010f8226fc45f847701c615a4528419180e606c40d9416f803240440d88801137e06dc09c816f13ca06420b7c1b1036e04e424784930a220554077800d06ba0f4c225816e836f01cc0d9c0a30cb61b6a0b7c80b0faa230c0b785a2836305545238703035f3f0c00c4183831a060c24a419181c62342055c27b02fe09ec0c280aa82df15642ae890c82b71574634410b882e042a076c801137e2344073c8c9117e321446540e393c6309447f40d793ca278c0718f78807701c401d409f885e1d42025c4c1009626d203fc5c31e75012e54c804a803b06c42a48019003a) (ReplayFast.packedGroup 6 0x27b4022874d00ae1cb2043c003010b1824472407f80ea09ac570887880fb182443c40578d8a200c3b889c700b232245db8057091101d600c886d117a00dc362880313da23144e3806f08ae20d445f89ff08de015a037c003119d015e034805704a2094c3f8406980b2173a030c4d307b5017e2fb8e42808b24bc30488de8083052c0a48cd71e1500f62388b44800b208424c40038032000c37a800512c500d605280d2800f23c42ff8854800b16dc3518003800616e400c8a130b7e000e00c88d1006a00140038045000622f4238807f0aba144c01e86c5004623242db815b118e20945cd85ff0f662b6463a8850807b20044df85b702f100d60028069000e0114001803511a227942e586ad117a16dc06b882310521f043ea88c908e2230c2ae8513008211c44f18513153500d64688005000e00f440089bf008a00d40bc403d80d2194c02286c520220a9401181091c46298420e8778800b23244688005000e011401e85b700be008c3628801137e018463485571d7a01a4003865301d216dc03085bd0b76446c7f680c301ba051c06686bd048a2bb401081350db501862de85bb2236051403081a902360cd473540618db2065a02fc069000e16dc022800302ba446c02f8557023631a441287250d8a0a9415781a3053d017e88d815d0b7a194c25e84b700ea20cc1e081930bb609bc0c580fb0db500f600380450b6e00f401180aa807b001c00285b7118e17f445d883316fd0016468800500d2001c3298045006a00f403080230d8a20044df88c71d9e19ec02f89e480c301140038005006a00f4463867b00c23de42ff882510a21c940c4901110c634ba030c67b00d2001c329804500bf04ec5bf403d8906222445f88c718d211bc544882510461f0c141873a806b16dc003c0070031003e8998278800f234403486ad008a000c01a800f007a22f446188c9118a02f409784710be2182430588c70d8a2144152802300be278c4128823105204343d987370f821f8c3ea8485000e441c0b884f90b4616942e6831307c6116408e88a30f521c9c04e405f8d8a0c9c725888920220a141408351028222fa020c4f90b460d3c1f183bb020d00f6007803500d21ab402280031006200440589c70f8226fc3ea864d117a230c46488c5017a040c07085a3033610a2007ca1300d20114462800f007a04bc30586c50082214201ec00f04fe231446480451186000c45e803500d21ab44018801101626fc3ea86e50dc20c9c336867d007a22fc030806f170e069c3048e77117500f64df864d145e271c23789d317ce31643e18b8d12da0ccc12e825b0c12022c1a68429016216a2007c8c5008a000c45e803500d22224007812f0c164044362885106a20a940118011117e457c73e846f00be1e7c451400f9112232402288c3000622f4034880310021dc44df86e10c9a2d8c59b867d001e25b445f803d004621b412687c317c605cc30490bf06a222ea030c0350dca0c9c030809e80df01bc030ce550235017e71183131fc604d4350827680830a940428022806b011402f8a13010e01fc2b385650ac2155c0228003117a23244628041004621b4362880310021f8c4df897f00fa1b8c01a888900c2027c1ad8c1508e6078a01ac7e30ee20cbc12687330e4225b43e1874f0f4e11cc5f18a6902e632240b086c1006a0a3203ec8bd00461b14400897f10061dc443688c51192159c2b285610aae1b7c33f873312da1d3c03e888900c2027c1ad8f09049e2f8c4fa8173217d01f65358bfd00fa0264046404180d20114001803d00de228c4448041008e0d44097404180821b1204fc061114501064018801137e25fc5ce804100fa026605780a8810f01142414085834e036a03fc045118501be2e1818e807b170c01e83130cb6037c2ba406981460116381804480b70394099814880ab22f445f888905be21b2024c12b223612da022c1c9003100a623786e313a60b7c112401b874a43541748972801f11bc102400d826600c2003c4711715001645e80038032000c00285b70dea258a002c00d000e008c001886d11a20014451824f001e00a445d83810b6e099c48787e909060bf43628c1d1f6d001600388c311a2003443680030146194c00288c7005222ec8ba8c090b7220d400d88c90e2a28c445f4029800a458a00dc44f019e099c3e38366800b16dc001c01921621eec4688019000604bc00680070036001402f886d118a00a44128725008900a65b18e531bd50016014812f003600340018005104a1c9443688c5008b1c542f8883506a2231a002c11b0aae04e452c83750982126402a86e516c60c9c79585bf0b8e12cc7338004805304bc00d813914b20dd42608499000601540a485c70091006e00680070046000c3628803003621b44518c33117d006e006800700461b144018771000620044df8139090621b4517801b0dca23142df88c71eee191c36d82fd0d02228c45f824f182a415457190af08f605cc38b401b800e003424186e50dc231a45b183270cda228c45f8b8714ea2af4447400391a2006400680070046273c02280850aba04bc00180cf1c161304003800d13c60c9c00d840b00de029a00dc0cf1c161304006802905e605b4255801b00b61724280896e80b728844da4029819e31a44da8caf071e25e2001c045000e230c003800d00461b1440089bf01c6)) (q (ReplayFast.packedGroup 6 0x23e03882bf11c5020e100800080b705a40004037806e020c05680370f7a016c04780b7117a14644f785b91ef9023e02d916d016e016c047805f00b6232a041c05b010502de02d8f3a8153200c4f688a51ad9016e02d806e80f3106c000405b806e1bf48ae8037016202dc03c8a1300b62e4203cc03700f21ef202dc05b0d8a200c4e389ed1d1e18bc05440b78002284c05b80410312252455c80a30b76027c1c28778816f02c45098037172202ce0008189129242dc55c82bd19da027c08a829d00423994122869308c2071a058ca13000202ae46380d516fd02a600087bd0ef20d8467888bc80a328fc45e404d900627b4017403780de2344463805113ca00dc509804d1146222445e825508e23b54059404d8002014450988a3111217fc42888f5106a013445f805b22b5014646380371426014400080a70bfe214455c82fd14c901460008a1312922dfa01bc01711a200dc4f2807d1da2276201bc8c70bfa22ec2ff8089006e284c42880010b7206240658ab9216e028c2ed82fd2216299428880ee806f2344000808902423dc45098051006e1b1440089bf008225242dc89e5118e3de463290c720422264026884480fb16e450940698ef20002031c15d0001016e0008947089d010605d80a8806f12fc095803702420102026c6c513023dca01fc00109a6101a01bc4bf024212640958a7f1d660522019c08b0be201a200dc25f0003006400080370035000600c800112c500be58d86cd0a3223b200dc5b7003500a602d80630061008e2b9832d0dc9002e45688671155000600c8037000100260cf81228003006401486fd016200a4436805300121ab401786c500021ef403e847700450006362880313da1ef42e580330002092453d800b0c72222405b824d007e11fc3e1403f849a2eac3898765143500be037802910da1ef401f802e80931454476403f8052014c01f915d021e0022022c6631692008201fc003009900ce49189050a2a156423b86c510061c944f687c11c762b5422884f908061912000c803000222ac458803f115100a6058801922ba00a4044800910da01bc0a9802f806622f2014c0090b6e0064468886d008a0b6c05c802f0092231c03788bd117e2324237843d0d8a19ec51a8803101220046fd89ed0fbe26fc517825104a633d460780290e5a06b45074049918e01bc8ad86c50112131c00480b9005e22f40248801137e31a440189ed19ea25fc40487df11122324767824d02261d3460787c304ca02ac3964045808a006205cc0190112002405c8044817717fc2fe8852817316e409085bd0b76051407b40458d8a21b4022806e816f1cc4671872c8067146423886c50066296a058c5b7001102ae5db8199141d02a646e861510b900be2dc8009805e0062001c0030011002e001800a814f000c4ab40a38006385204fc0031d7502760018756802f000c00b408980060222041c0030105026600188f8811b000c4a6408b800624fa043c0031251021600188e480fb000c485407780060c8a03ac0030cd101a6001893480c3000c432402f805e231202cc003126a2c6c48f405780a60362017c5f10036231a013c51501b1006e46286030035008e0018022803701bc017801b13de1ef40298026805f006c37e88ca8047200c40087c320aa093407f401b80360e5c00d8023005e01642df86ad0c06247c4978bd10c1e2ce446d890100c226d42608057165101662df89cf0006008c00d80590c061ab45e8892f1d6a0484543855702960f7436288030fc61862030c55715ae3a4a02cc01b00b200bc301891f0a2a157459485bf125d016600d86ad1936008c00d802f0c0616fc26986ad125e2f444e0890115ae0e942e085c30aae3cc46388b28805f000c74a801b918a232c001801b00de00bc044404590060004451402f808a2db40178022808b3d6c2df8342805f16fc2698465152e04842e18145005d006e46288d10d8a000c03790ed10da200c40088cb0112008c022801b16d901164f6845714f628bc4df80590d9a22fc28e804508ee327461280fd1619016631a80458bba011445f4057904231c2022ca2f137e11dc2b48c9d103e274c3268a568037134c2328a970b86011400d4005936a1304002405588ca0182022c9b51b323932011c023003100ce4018059147d008e4628fc1003201140198022808b23146f580330d8a200c4f6806f00ee3a3a019c019118a37ac00c86fd117a16fc02280370066015c26580af140e0ea402a86c5147e200a02bc003126a0d440424055825612da019c1291f5621b4019892f126e2404237843d0d8a204c401880106120c2c3f189bf145e117c38c82210e5900ce0948fab008a015c23c80550586069c019881314760cdc7ad4057808a42ec02a802d858600b2022c6fd003222f42df800300fa011405d8057126a24bc49b8841112a3eac36289d51026200c4008309061627b43b887e3137e25fc3a686c11386044c39a872d0e4e1db40af861a80af01f40228075017601a47d586c51026200c184830b13da3c74670852b02561cb44b98057011501a6001889f109609340348471025625cc042407d808a02ec03a88710d8a200c4f685bf0006220c7d5807d19c221bc03fc12b12e5011603a826b00fe01145ab88ee808b16fc13588c5010e0114045c609106d01167d582b70e2a204c40183090616) (q (ReplayFast.packedGroup 6 0x284c004800f00a6000c023801d003e00be6688028805b0024509802b11790046037801112c5008600787b30e4a2efc808804f006500460088b908017002c004401180a2284c0078021005a00bc23885190022011c8088a5b1006013c4f680158f1a0152008c02100a200b4017851908e2284c2de800f002a16e40048033002201ec88580310bf2208c1938ed8805f2c24478402d8042284c00e800f001200fc00f80470052013c01687b500a222f2016ca13001200fc02c800f008e00842dc80510a3223ec5bb89c111d216f4509801d003e00f41bb8465001200a42dc80391e5e198c022820b048a1fb435581c68043284c00e8051001e00240258059004216f402d8125005a00bc64a803c80b70074007800900b600a4885800c80b700242dc802d0caa01a42dd814501dd008650980510096016400485b9003a003c232801f005200f48858f8b05ea03bc18081270d56069200fc0090042007c022404b801e002401985bb2216012a02cc00f00a2284c00e90111006271c4f688bd00b21b4417e802912ca00f202cce8d00a3284c03e805122da00940094051942600240158b908097016400f86630b7200fc0348a5301dd00ae00e805b0eb6198c015802e80170224005802101224134005400d9f1600340a440358b86010c2e0814501f1006e025800f816216dc0078fc28027017c3e5400f80de002400980530006003c00d8fb90f7a02bc362880300a2003c2db800f22ea006c0204001806a000202dc1950001016655c800080ab061c0004049880e0002021ca99000100fe42c8000807b0a1c000403b928e000201cc067000100ce85b800080632adc000402f9dda0002016ccb9000100ae0398000805309ec000402384ee0002010c30f0001007e1888000803b06240004011857a0002007c0130dfa01bc00080090026014c00187bd0dba3eac509801d0af6007c01689fb005e04b40268811054a3ee424187930b86004427d915f01a23f8c3538cb900620dcc6fa861d037e003a00fc01300a63eac00480030f7a007c7dc86c5100627b458d906d00b1007e0318000803b284c1a8812c8037035400040138002004c2db80aa8017049c0054013802643b2005c00b0001005e0dc8854801702440054013825a022400f8a1280170534014811902850026000800b054a004c00b82af008e006c85b8ab90b6e045446380770426002400e8961000242dc55c8115197a027c0c480a30ef202cc1c2401d9256000200dc8c516da000400580170026011c15784a71bd5005e000800b0036005c0ae8fb88037000400b80490015005e000800b002e0a940218dfe802f04bc7e18001002e004c02986fd00da004c3de806f1f5622f404a8f511145005e00d8857002e1bf4009401b8002004c00b86fd0039005e00b805b1449005e00080130102000400984a700660004008800b054a457c0758013094e014c169806d0f7a41ec40b87b312fa2efc0278017000201dc010827d0056025c1b99014802f000400d801300f21ef4036803d005a014c83d88170f66129c0ba897d1af62efc01c827f036a02bc00580f100ba1d1c3c182ba8027005c01f85b70016004c01f80891f72011c096801f80022d3401d8b430045004e000803f0016004c00f8169055d007e000808f1c963924473813f14be05a46d64013800200fc00582a5003e0abc5d4809311ce2bcc04d89f30025007e047801e807f000400582a5007e3ee402a804680c701b4096405584d2284a024c2a504d100fe5c880010112002c152803f0092231c2f885fd117611944628ab90b72062485b809f19da3b6c08a8021053a068c12281c711ce1aaa024c0010112032c0318a24807f0444000400d8262003201bc6fd010d007e00082bd1c9227d42e08015003e0282005c06f006e16dc005812c805b1464024401380022ec469d81ab142a44cc77c400b806e16dc009803f0f7a01540099037000200b401b803f0026058c005901109a6200c4f68d6d0a22170c203405581521b1201fc013002d002e01b85bf1f5602fc3de80130d8a200c4f688891636002c12a85ea805b00dc009802d0d8a200c4f6880f05fa020c81b4013815a1bf400940238002119427080d5059200448af83db083e01d2009c013006e16dc0168fab0d8a200c46489ed1e3a029c01b8013015a01fc011403b8002119427082c900221fcc73e8211073e02f489980c6805b16fc01b4013800200b405680370b6e03042df803f013a00ec00980a500aa0df421980748077000401d82190436345a01dc0011b7a00ec010403f800200dc056802d018216fc2db8fab13ca00fc05280f2807f119403886bd0cda39340a880c5007e144405d403f8002134c01f85b502fe155c0618d16818b00040a884d31b7a00ec2da80210aae04f443a80c385fa2c5c4684071800201c486c8e368183000401b80ad08ca00b44e780c10cda02dc6de82450d7a2a6464c40c19ef2234205ece4d1c4e00c2016c0370b6e00dc056802d0d8a200c4f6826b0b7e3eac78e88c90047234440981050d8a200c40089bf0fc6228c18288bf117a008c23783930cfe078205dca3d11a100b6000808f08ca00b400980550d6202dc6de849321b232642f286bc8173048405bc5c3007d023e00081a7057a036a016c0010b6e00b4047404d809a1b12056c03701121ef40b289ef0491) (ReplayFast.packedGroup 4 0xc806f000216dc001800f01923eac0028017055e272c40980d900160bf428885190002170c000800900220032002c003001e0abc06484790002001c00280b6800f001c001800f055e032406c8515001741b448f40078192000400480350192000c00782af000b144406c4003800216dc7e180010b6e003c00480050f7a1bf40298fab0006011c0268007004e0192003c0090002001400780530006011c7d585c300860364409851105fa012424e802300520f040e08f4a800b000400280070192002c047812c8017003c02380a701b1001e096800b1f56003c000808f008e0364409851105fa000404780090b86001c008c5c10289001609680050002003c047804700ad0016008812d0a220004002808f016e006a008c12d000202e404440079f160bd450581488003002450980110f7a000404585f70bfe17f40468061010a00ac04c801f0a2600da000c00900221ef4007801500a6000c0098007000214644f890108027005400780090022004c029800316de01043de8a130076054c02a80b50d8a0bf4391401580221ef4509800f0012007400a802500d611c428c80210b72205c0018bef008e0bf40174025a2da284c03e8024802b00443de802d0a3211c45098009001e014c00180470042296c40b804f0029007e00887bd08e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h96 h113 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1067 6),(R u6 Z1912 6),(R u52 Z2657 52)⟩,⟨⟨Z478,Z4060,Z478,Z478⟩,Z1323,Z2117,Z2823⟩,⟨⟨(R u6 Z650 6),Z4125,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,Z2306,(R u128 Z3302 128)⟩,⟨Z878,Z1733,Z2414,Z3579⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3881,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1124 7),(R u70 Z1951 70),(R u113 Z2732 113)⟩,⟨⟨Z516,Z4076,Z516,Z516⟩,(R Z1373 u123 123),Z2170,Z2853⟩,⟨⟨(R u7 Z694 7),Z4141,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1530 u96 96),Z2340,Z3328⟩,⟨Z928,Z1777,Z2435,Z3654⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4025,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1193,(R u71 Z2000 71),Z2770⟩,⟨⟨Z567,(R (R Z4093 u32 32) u96 96),Z567,Z567⟩,Z1405,Z2251,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z730 71),Z4157,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1579,Z2365,Z3388⟩,⟨Z979,Z1827,(R u121 (R u113 Z2528 113) 121),Z3733⟩⟩,⟨⟨⟨Z448,Z4044,Z448,Z448⟩,Z1272,Z2043,Z2800⟩,⟨⟨Z618,Z4109,Z618,Z618⟩,Z1434,Z2267,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z804 1),Z1693,Z2388,Z3488⟩,⟨Z1019,Z1860,Z2613,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),(R u6 Z1923 6),(R u52 Z2661 52)⟩,⟨⟨Z493,(R (R Z4064 u32 32) u96 96),Z493,Z493⟩,(R Z1344 u59 59),(R (R Z2141 u44 44) u58 58),Z2835⟩,⟨⟨(R u70 Z664 70),Z4129,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1499,(R Z2324 u105 105),(R u128 (R Z3312 u96 96) 128)⟩,⟨Z886,(R Z1744 u66 66),Z2419,Z3593⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3885,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1130 7),(R u7 Z1967 7),(R u113 Z2739 113)⟩,⟨⟨(R Z524 u67 67),Z4080,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1378,(R (R Z2193 u44 44) u59 59),Z2857⟩,⟨⟨(R u7 Z701 7),Z4145,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1547,Z2345,Z3339⟩,⟨Z935,Z1786,(R (R Z2460 u44 44) u64 64),Z3689⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4029,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1213 u72 72) u96 96),Z2005,Z2782⟩,⟨⟨Z576,(R (R Z4097 u32 32) u96 96),Z576,Z576⟩,Z1415,Z2255,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z746,Z4161,Z746,Z746⟩,(R Z1584 u96 96),Z2372,Z3415⟩,⟨Z989,Z1834,(R u113 Z2537 113),Z3746⟩⟩,⟨⟨⟨Z454,Z4048,Z454,Z454⟩,(R Z1293 u58 58),(R Z2060 u72 72),Z2804⟩,⟨⟨(R Z627 u69 69),Z4113,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),Z2271,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u65 Z830 65),Z1707,Z2394,Z3519⟩,⟨Z1032,(R Z1875 u5 5),(R u113 Z2636 113),Z3816⟩⟩⟩,⟨⟨⟨⟨Z187,Z3873,Z187,Z187⟩,(R u70 Z1095 70),(R u70 Z1938 70),(R u52 Z2665 52)⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,(R Z1348 u59 59),Z2158,Z2839⟩,⟨⟨(R u70 Z673 70),Z4133,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1513,Z2329,(R u128 (R Z3316 u96 96) 128)⟩,⟨(R Z895 u66 66),Z1751,Z2424,Z3613⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4017,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1148 71),(R u7 Z1976 7),Z2754⟩,⟨⟨Z528,Z4085,Z528,Z528⟩,Z1385,Z2203,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z714 71),Z4149,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1553,Z2356,Z3375⟩,⟨(R Z947 u67 67),(R Z1796 u67 67),(R u128 Z2473 128),Z3708⟩⟩,⟨⟨⟨Z424,(R (R Z4035 u32 32) u96 96),Z424,Z424⟩,(R u57 Z1225 57),Z2022,Z2788⟩,⟨⟨Z580,(R (R Z4101 u32 32) u96 96),Z580,Z580⟩,(R Z1422 u96 96),Z2259,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z772,Z4165,Z772,Z772⟩,(R u1 Z1649 1),Z2378,Z3434⟩,⟨(R Z1000 u116 116),Z1843,(R (R Z2566 u49 49) u58 58),Z3759⟩⟩,⟨⟨⟨Z463,Z4052,Z463,Z463⟩,Z1307,(R u57 Z2070 57),Z2808⟩,⟨⟨Z633,Z4117,Z633,Z633⟩,Z1468,Z2278,(R (R Z3263 u123 123) u125 125)⟩,⟨Z847,(R Z1718 u2 2),Z2399,Z3564⟩,⟨Z1041,Z1884,(R u52 Z2649 52),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3877,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1102 70),(R u70 Z1946 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z507,Z4072,Z507,Z507⟩,Z1365,(R (R Z2166 u105 105) u122 122),Z2846⟩,⟨⟨(R u70 Z679 70),Z4137,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1525,Z2335,Z3320⟩,⟨Z913,(R Z1769 u3 3),Z2430,Z3635⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4021,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),(R u71 Z1991 71),Z2762⟩,⟨⟨Z557,Z4089,Z557,Z557⟩,Z1395,(R (R Z2220 u105 105) u123 123),(R u128 Z2900 128)⟩,⟨⟨(R u71 Z723 71),Z4153,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1573,Z2360,Z3382⟩,⟨(R u52 Z966 52),(R u52 Z1802 52),(R u121 (R u113 Z2519 113) 121),Z3718⟩⟩,⟨⟨⟨Z437,Z4040,Z437,Z437⟩,(R u57 Z1232 57),(R Z2034 u8 8),Z2793⟩,⟨⟨Z610,Z4105,Z610,Z610⟩,(R Z1427 u96 96),Z2263,(R u128 Z3200 128)⟩,⟨(R (R Z790 u72 72) u96 96),(R u113 (R u65 Z1676 65) 113),Z2383,Z3445⟩,⟨Z1004,(R Z1850 u116 116),Z2586,Z3775⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4056,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2078 57),Z2815⟩,⟨⟨(R u6 Z642 6),Z4121,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1479 u89 89) u125 125),(R Z2297 u61 61),(R u128 Z3295 128)⟩,⟨(R Z868 u2 2),Z1724,Z2410,Z3572⟩,⟨(R Z1053 u69 69),Z1895,(R u52 Z2653 52),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),(R u6 Z1915 6),(R u52 Z2658 52)⟩,⟨⟨Z480,Z4061,Z480,Z480⟩,Z1325,Z2124,Z2824⟩,⟨⟨(R u6 Z651 6),Z4126,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,Z2311,(R u128 Z3304 128)⟩,⟨Z880,Z1736,Z2415,Z3582⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3882,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1126 7),Z1952,(R u113 Z2733 113)⟩,⟨⟨Z519,(R (R Z4077 u32 32) u96 96),Z519,Z519⟩,(R (R Z1374 u89 89) u123 123),Z2183,Z2854⟩,⟨⟨(R u7 Z695 7),Z4142,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1531 u96 96),Z2341,Z3331⟩,⟨Z929,Z1778,(R (R Z2456 u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4026,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1196,(R u71 Z2002 71),Z2771⟩,⟨⟨Z568,(R (R Z4094 u32 32) u96 96),Z568,Z568⟩,Z1409,Z2252,Z3052⟩,⟨⟨(R u71 Z732 71),Z4158,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1581 u96 96),Z2366,Z3390⟩,⟨Z980,Z1829,(R u121 (R u113 Z2529 113) 121),Z3735⟩⟩,⟨⟨⟨Z450,Z4045,Z450,Z450⟩,Z1275,Z2049,Z2801⟩,⟨⟨Z619,Z4110,Z619,Z619⟩,Z1440,Z2268,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z821 65),Z1698,Z2389,Z3491⟩,⟨Z1022,Z1866,(R (R Z2620 u49 49) u59 59),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),(R u6 Z1924 6),(R u52 Z2662 52)⟩,⟨⟨(R Z495 u3 3),Z4065,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1345 u59 59),(R (R Z2143 u44 44) u58 58),Z2836⟩,⟨⟨(R u70 Z667 70),Z4130,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1500,(R (R Z2325 u105 105) u125 125),(R u128 (R Z3313 u96 96) 128)⟩,⟨Z889,(R Z1745 u66 66),Z2420,Z3596⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3886,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),(R u7 Z1968 7),(R u113 Z2745 113)⟩,⟨⟨(R Z525 u67 67),Z4082,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1379,(R (R Z2194 u44 44) u59 59),Z2858⟩,⟨⟨(R u7 Z703 7),Z4146,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1549,Z2346,Z3341⟩,⟨Z939,Z1789,(R u128 Z2464 128),Z3690⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4030,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1214 u72 72) u96 96),Z2011,Z2783⟩,⟨⟨Z577,(R (R Z4098 u32 32) u96 96),Z577,Z577⟩,Z1416,Z2256,Z3158⟩,⟨⟨Z752,Z4162,Z752,Z752⟩,(R Z1585 u96 96),Z2374,Z3417⟩,⟨Z991,Z1836,Z2541,Z3756⟩⟩,⟨⟨⟨Z457,Z4049,Z457,Z457⟩,(R Z1294 u58 58),(R Z2061 u72 72),Z2805⟩,⟨⟨(R Z628 u69 69),Z4114,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1456,Z2274,(R u128 Z3245 128)⟩,⟨(R u113 (R u65 Z834 65) 113),Z1710,Z2395,Z3522⟩,⟨Z1034,Z1880,Z2639,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3874,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1097 70),(R u70 Z1940 70),(R u52 Z2666 52)⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,Z1353,Z2161,Z2840⟩,⟨⟨(R u70 Z674 70),Z4134,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1514,Z2330,Z3317⟩,⟨(R Z896 u66 66),Z1754,Z2425,Z3620⟩⟩,⟨⟨⟨Z368,Z4018,Z368,Z368⟩,(R u71 Z1150 71),(R u7 Z1977 7),Z2755⟩,⟨⟨(R Z550 u44 44),Z4086,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1389,Z2214,(R u128 Z2887 128)⟩,⟨⟨(R u71 Z717 71),Z4150,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1555 u32 32),Z2357,Z3376⟩,⟨(R Z950 u67 67),(R Z1798 u67 67),(R u128 Z2475 128),Z3710⟩⟩,⟨⟨⟨Z431,Z4036,Z431,Z431⟩,(R u57 Z1226 57),Z2025,Z2790⟩,⟨⟨Z596,Z4102,Z596,Z596⟩,(R Z1423 u96 96),Z2260,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z778,Z4166,Z778,Z778⟩,(R u1 Z1653 1),Z2379,Z3437⟩,⟨(R Z1001 u116 116),(R Z1846 u116 116),(R u113 Z2573 113),Z3760⟩⟩,⟨⟨⟨Z466,Z4053,Z466,Z466⟩,Z1312,(R u57 Z2072 57),Z2810⟩,⟨⟨(R u6 Z635 6),Z4118,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1476 u89 89) u125 125),Z2280,(R u128 Z3291 128)⟩,⟨Z854,Z1720,Z2401,Z3566⟩,⟨Z1045,Z1886,(R u52 Z2650 52),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3878,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),(R u70 Z1947 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z510,Z4073,Z510,Z510⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2167 u105 105) u122 122),Z2847⟩,⟨⟨Z682,Z4138,Z682,Z682⟩,Z1526,Z2336,Z3321⟩,⟨Z916,Z1773,Z2431,Z3641⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4022,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1156 71),(R u71 Z1993 71),Z2764⟩,⟨⟨Z561,(R (R Z4090 u32 32) u96 96),Z561,Z561⟩,(R Z1396 u32 32),(R Z2221 u123 123),(R u128 Z2905 128)⟩,⟨⟨(R u71 Z726 71),Z4154,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1575,Z2361,Z3384⟩,⟨(R u52 Z967 52),(R u52 Z1811 52),(R u121 (R u113 Z2522 113) 121),Z3719⟩⟩,⟨⟨⟨Z440,Z4041,Z440,Z440⟩,(R u57 Z1234 57),Z2038,Z2794⟩,⟨⟨Z612,Z4106,Z612,Z612⟩,Z1428,Z2264,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z791 u72 72) u96 96),(R u65 Z1679 65),Z2384,Z3446⟩,⟨Z1006,(R Z1851 u116 116),(R (R Z2593 u116 116) u122 122),Z3778⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4057,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2080 57),Z2817⟩,⟨⟨(R u6 Z644 6),Z4122,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1480 u89 89) u125 125),(R Z2299 u61 61),(R u128 Z3296 128)⟩,⟨Z873,Z1727,Z2411,Z3574⟩,⟨(R Z1056 u69 69),(R Z1900 u69 69),(R u52 Z2654 52),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3860,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1076 6),(R u6 Z1918 6),(R u52 Z2659 52)⟩,⟨⟨Z481,Z4062,Z481,Z481⟩,Z1328,(R (R Z2138 u44 44) u58 58),Z2829⟩,⟨⟨(R u6 Z653 6),Z4127,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,Z2317,(R u128 Z3307 128)⟩,⟨Z882,(R Z1741 u66 66),Z2416,Z3589⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3883,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1127 7),Z1958,Z2736⟩,⟨⟨(R Z521 u67 67),Z4078,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1375,Z2185,Z2855⟩,⟨⟨(R u7 Z697 7),Z4143,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1533 u96 96),Z2342,Z3333⟩,⟨Z931,Z1780,(R (R Z2458 u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4027,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1202,(R u71 Z2003 71),Z2776⟩,⟨⟨Z574,(R (R Z4095 u32 32) u96 96),Z574,Z574⟩,Z1410,Z2253,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z735,Z4159,Z735,Z735⟩,(R Z1582 u96 96),Z2367,Z3412⟩,⟨Z985,Z1830,(R u121 (R u113 Z2531 113) 121),Z3737⟩⟩,⟨⟨⟨Z451,Z4046,Z451,Z451⟩,(R Z1291 u58 58),Z2054,Z2802⟩,⟨⟨Z622,Z4111,Z622,Z622⟩,(R Z1450 u61 61),Z2269,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z824 65),Z1701,Z2390,Z3495⟩,⟨(R Z1025 u5 5),Z1869,(R u113 Z2632 113),Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3866,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1091 70),(R u6 Z1925 6),(R u52 Z2663 52)⟩,⟨⟨(R Z496 u3 3),Z4066,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1346 u59 59),Z2154,Z2837⟩,⟨⟨(R u70 Z668 70),Z4131,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1502 u32 32),(R (R Z2327 u105 105) u125 125),(R u128 (R Z3314 u96 96) 128)⟩,⟨(R Z892 u66 66),Z1746,Z2421,Z3602⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4015,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨(R Z526 u67 67),Z4083,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1383,(R (R Z2195 u44 44) u59 59),Z2859⟩,⟨⟨(R u7 Z704 7),Z4147,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1550,Z2348,Z3372⟩,⟨Z942,(R Z1794 u67 67),(R u128 Z2467 128),Z3696⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4031,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1220 57),Z2016,Z2784⟩,⟨⟨Z578,(R (R Z4099 u32 32) u96 96),Z578,Z578⟩,Z1417,Z2257,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4163,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R u1 Z1644 1),Z2376,Z3425⟩,⟨Z998,Z1838,(R u52 Z2553 52),Z3757⟩⟩,⟨⟨⟨Z459,(R (R Z4050 u32 32) u96 96),Z459,Z459⟩,(R Z1295 u58 58),(R Z2063 u72 72),Z2806⟩,⟨⟨(R Z630 u69 69),Z4115,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1457,Z2275,(R u128 Z3246 128)⟩,⟨(R u113 (R u65 Z837 65) 113),(R Z1715 u2 2),Z2396,Z3524⟩,⟨Z1035,Z1881,(R (R Z2645 u116 116) u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3875,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1099 70),(R u70 Z1941 70),(R u52 Z2667 52)⟩,⟨⟨Z504,Z4070,Z504,Z504⟩,Z1354,(R (R Z2164 u105 105) u122 122),Z2841⟩,⟨⟨(R u70 Z676 70),Z4135,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1516,Z2332,Z3318⟩,⟨Z898,Z1760,Z2427,Z3632⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4019 u32 32) u96 96),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),(R u7 Z1978 7),Z2758⟩,⟨⟨(R Z552 u44 44),Z4087,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1390,(R (R Z2217 u105 105) u123 123),(R u128 Z2893 128)⟩,⟨⟨(R u71 Z720 71),Z4151,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1571,Z2358,Z3378⟩,⟨Z951,Z1799,Z2483,Z3713⟩⟩,⟨⟨⟨Z433,Z4037,Z433,Z433⟩,(R u57 Z1229 57),Z2028,Z2791⟩,⟨⟨(R Z601 u5 5),Z4103,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1424 u96 96),Z2261,(R u128 Z3198 128)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4167,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u65 Z1670 65),Z2381,Z3441⟩,⟨(R Z1002 u116 116),(R Z1848 u116 116),(R u113 Z2574 113),Z3762⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4054,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2074 57),Z2811⟩,⟨⟨(R u6 Z638 6),Z4119,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1477 u89 89) u125 125),Z2281,(R u128 Z3292 128)⟩,⟨Z856,Z1721,Z2404,Z3569⟩,⟨Z1048,Z1889,(R u52 Z2651 52),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3879,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,(R u70 Z1949 70),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2168 u105 105) u122 122),Z2849⟩,⟨⟨(R u7 Z688 7),Z4139,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1528 u96 96),Z2337,Z3325⟩,⟨Z925,Z1774,Z2432,Z3645⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4023,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,(R u71 Z1997 71),Z2767⟩,⟨⟨Z562,(R (R Z4091 u32 32) u96 96),Z562,Z562⟩,Z1403,(R (R Z2222 u105 105) u123 123),(R Z2908 u116 116)⟩,⟨⟨(R u71 Z727 71),Z4155,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1576,Z2362,Z3385⟩,⟨(R u52 Z969 52),(R Z1821 u44 44),(R u121 (R u113 Z2523 113) 121),Z3722⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4042,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1235 57),Z2040,Z2796⟩,⟨⟨Z613,Z4107,Z613,Z613⟩,Z1430,Z2265,Z3211⟩,⟨Z792,(R u113 (R u65 Z1682 65) 113),Z2385,Z3469⟩,⟨Z1013,Z1852,Z2594,Z3787⟩⟩,⟨⟨⟨Z474,Z4058,Z474,Z474⟩,(R Z1321 u122 122),(R u57 Z2081 57),Z2820⟩,⟨⟨(R u6 Z647 6),Z4123,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,(R Z2302 u61 61),(R u128 Z3298 128)⟩,⟨Z875,Z1730,Z2412,Z3575⟩,⟨Z1057,(R Z1901 u69 69),(R u52 Z2655 52),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),(R u6 Z1921 6),(R u52 Z2660 52)⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,Z1334,(R (R Z2140 u44 44) u58 58),Z2834⟩,⟨⟨(R u70 Z661 70),Z4128,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,(R (R Z2323 u105 105) u125 125),(R u128 Z3311 128)⟩,⟨Z884,(R Z1742 u66 66),Z2418,Z3591⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3884,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1129 7),(R u7 Z1965 7),(R u113 Z2738 113)⟩,⟨⟨(R Z522 u67 67),Z4079,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1377,(R (R Z2191 u44 44) u59 59),Z2856⟩,⟨⟨(R u7 Z700 7),Z4144,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1534,Z2343,Z3337⟩,⟨Z933,Z1783,(R Z2459 u64 64),Z3670⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4028,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1210 u72 72) u96 96),(R u71 Z2004 71),Z2781⟩,⟨⟨Z575,(R (R Z4096 u32 32) u96 96),Z575,Z575⟩,Z1411,Z2254,(R u128 Z3097 128)⟩,⟨⟨Z739,Z4160,Z739,Z739⟩,(R Z1583 u96 96),Z2368,Z3413⟩,⟨Z988,Z1832,(R u121 (R u113 Z2532 113) 121),Z3739⟩⟩,⟨⟨⟨Z453,Z4047,Z453,Z453⟩,(R Z1292 u58 58),(R Z2059 u72 72),Z2803⟩,⟨⟨Z625,Z4112,Z625,Z625⟩,(R Z1451 u61 61),Z2270,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u113 (R u65 Z828 65) 113),Z1704,Z2392,Z3517⟩,⟨(R Z1027 u5 5),(R Z1874 u5 5),(R u113 Z2633 113),Z3806⟩⟩⟩,⟨⟨⟨⟨Z161,Z3868,Z161,Z161⟩,(R u70 Z1093 70),(R u70 Z1935 70),(R u52 Z2664 52)⟩,⟨⟨(R Z500 u3 3),Z4067,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1347 u59 59),Z2156,Z2838⟩,⟨⟨(R u70 Z670 70),Z4132,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1512,(R (R Z2328 u105 105) u125 125),(R u128 (R Z3315 u96 96) 128)⟩,⟨(R Z894 u66 66),Z1748,Z2422,Z3610⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4016,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u7 Z1974 7),Z2753⟩,⟨⟨Z527,Z4084,Z527,Z527⟩,Z1384,Z2201,(R u52 Z2860 52)⟩,⟨⟨(R u7 Z706 7),Z4148,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1552,Z2351,Z3373⟩,⟨(R Z945 u67 67),(R Z1795 u67 67),(R u128 Z2469 128),Z3707⟩⟩,⟨⟨⟨Z421,Z4033,Z421,Z421⟩,(R u57 Z1223 57),Z2019,Z2787⟩,⟨⟨Z579,(R (R Z4100 u32 32) u96 96),Z579,Z579⟩,Z1421,Z2258,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4164,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R u1 Z1647 1),Z2377,Z3427⟩,⟨(R Z999 u116 116),Z1840,(R u52 Z2557 52),Z3758⟩⟩,⟨⟨⟨Z460,Z4051,Z460,Z460⟩,Z1306,(R u57 Z2067 57),Z2807⟩,⟨⟨(R Z631 u69 69),Z4116,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1462,Z2276,(R u128 Z3247 128)⟩,⟨Z845,(R Z1716 u2 2),Z2398,Z3563⟩,⟨Z1039,Z1883,(R u52 Z2648 52),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3876,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),(R u70 Z1944 70),Z2700⟩,⟨⟨Z506,Z4071,Z506,Z506⟩,Z1356,(R Z2165 u105 105),Z2843⟩,⟨⟨(R u70 Z677 70),Z4136,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1517,Z2334,Z3319⟩,⟨Z907,Z1763,Z2429,Z3633⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4020,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R u71 Z1988 71),Z2761⟩,⟨⟨Z556,Z4088,Z556,Z556⟩,Z1391,(R (R Z2219 u105 105) u123 123),(R u128 Z2894 128)⟩,⟨⟨(R u71 Z721 71),Z4152,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1572,Z2359,Z3380⟩,⟨(R u52 Z964 52),Z1800,(R u121 (R u113 Z2516 113) 121),Z3716⟩⟩,⟨⟨⟨Z434,Z4038,Z434,Z434⟩,(R u57 Z1231 57),(R Z2033 u8 8),Z2792⟩,⟨⟨(R Z602 u5 5),Z4104,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1426 u96 96),Z2262,(R u128 Z3199 128)⟩,⟨(R (R Z789 u72 72) u96 96),(R u65 Z1673 65),Z2382,Z3443⟩,⟨(R Z1003 u116 116),(R Z1849 u116 116),(R u113 Z2577 113),Z3763⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4055,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2076 57),Z2814⟩,⟨⟨(R u6 Z641 6),Z4120,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1478 u125 125),Z2283,(R u128 Z3293 128)⟩,⟨Z860,Z1722,Z2409,Z3570⟩,⟨(R Z1051 u69 69),Z1892,(R u52 Z2652 52),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3880,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R u70 Z1950 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z513,Z4075,Z513,Z513⟩,(R (R Z1372 u89 89) u123 123),(R Z2169 u122 122),Z2850⟩,⟨⟨(R u7 Z691 7),Z4140,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1529 u96 96),Z2339,Z3327⟩,⟨Z926,Z1775,Z2433,Z3651⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4024,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1176,(R u71 Z1999 71),Z2768⟩,⟨⟨Z564,(R (R Z4092 u32 32) u96 96),Z564,Z564⟩,Z1404,Z2250,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z729 71),Z4156,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1578,Z2363,Z3386⟩,⟨Z978,Z1826,(R u121 (R u113 Z2525 113) 121),Z3724⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4043,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1269,Z2042,Z2797⟩,⟨⟨Z616,Z4108,Z616,Z616⟩,Z1433,Z2266,Z3231⟩,⟨(R u1 Z798 1),(R u113 (R u65 Z1685 65) 113),Z2387,Z3472⟩,⟨Z1015,Z1857,(R u52 Z2600 52),Z3789⟩⟩,⟨⟨⟨Z477,Z4059,Z477,Z477⟩,Z1322,(R u57 Z2083 57),Z2821⟩,⟨⟨(R u6 Z648 6),Z4124,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1486,Z2304,(R u128 Z3301 128)⟩,⟨Z876,Z1731,Z2413,Z3578⟩,⟨(R u6 Z1063 6),(R u6 Z1909 6),(R u52 Z2656 52),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
