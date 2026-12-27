import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2465809 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490121) (lf 155653) (lf 155653)) (node (lf 783718705347707014) (lf 14362165334) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115288670369) (lf 1603340847750348836)) (node (node (lf 9961593105864873607174) (lf 3539321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91277957943850287122169894) (lf 1477224663142137864) (lf 7584210991)) (node (node (lf 7895918115861830975622) (lf 14362001415) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437260579666835947542) (lf 123709085556937) (lf 141303956250817)) (node (node (lf 53330676293663) (lf 125355600674856) (lf 53330676293663) (lf 53330676293663)) (lf 11584834534455804051482) (lf 9150593986187843141784) (lf 3162407))) (node (node (node (lf 873787397950718084) (lf 3391835) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222823) (lf 136355548954736) (lf 101716705222823) (lf 101716705222823)) (lf 111063963566275) (lf 136905372803301)) (node (node (lf 1543675923) (lf 10200743941) (lf 1543675923) (lf 1543675923)) (lf 91880723694654925561987088) (lf 7181262915) (lf 1657386792527724592)) (node (node (lf 101715631349911) (lf 11274616849) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136309) (lf 1744981) (lf 3547567)) (node (node (lf 7084274890716363292816) (lf 12080611380) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311925) (lf 1024077) (lf 3440943))) (node (node (node (lf 1237127) (lf 3506535) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 125908377182403) (lf 61030211084331)) (node (node (lf 83418980840616371454885892) (lf 14362001413) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557187603) (lf 1695823) (lf 2039929)) (node (node (lf 2214830101) (lf 15033573472) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 1540282755446259734) (lf 3326223)) (node (node (lf 55528088969251) (lf 15033172026) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 14967038159) (lf 3506487))) (node (node (node (lf 368645) (lf 3482023) (lf 368645) (lf 368645)) (lf 15906250925) (lf 5839052867) (lf 62129722662989)) (node (node (lf 30238650343447) (lf 10200743943) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608667668) (lf 16040845519) (lf 8389500989)) (node (node (lf 4228112407) (lf 116558433779736) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 123709622509721) (lf 3522841)) (node (node (lf 125906229469349) (lf 117661166649416) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 1153045214162190496) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 31338833174537) (lf 125359358771296) (lf 31338833174537) (lf 31338833174537)) (lf 9445602264933595545760) (lf 129757943210180)) (node (node (lf 1433759) (lf 3391869) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 128107132035271) (lf 16175194319)) (node (node (lf 13745439023113) (lf 15301640199) (lf 13745439023113) (lf 13745439023113)) (lf 105015777091735) (lf 8265082710607389065360) (lf 3187075)) (node (node (lf 87045020344130017658339344) (lf 11275305000) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1548349) (lf 679963) (lf 3375401))) (node (node (node (lf 303109) (lf 3490145) (lf 303109) (lf 303109)) (lf 6789194545579406164104) (lf 55530505150531) (lf 136904835899561)) (node (node (lf 3422740499) (lf 12080021509) (lf 3422740499) (lf 3422740499)) (lf 132503030849705) (lf 5167996997) (lf 132507192074417)) (node (node (lf 6789122479188201341064) (lf 12215001142) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772715033) (lf 119311307415701) (lf 3326217)) (node (node (lf 1335331) (lf 116560447045686) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 1826911) (lf 3244337))) (node (node (node (lf 40134926082057) (lf 3441003) (lf 40134926082057) (lf 40134926082057)) (lf 3020251173) (lf 125908377247941) (lf 13355929156955920744490)) (node (node (lf 117108525670547) (lf 15301640197) (lf 117108525670547) (lf 117108525670547)) (lf 3959840803) (lf 6375989319) (lf 25233924152)) (node (node (lf 237589) (lf 16107044881) (lf 237589) (lf 237589)) (lf 101717107974297) (lf 122609976533143) (lf 3195157)) (node (node (lf 55528894308389) (lf 16643981370) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148511) (lf 6510338129) (lf 3391803))) (node (node (node (lf 9887797121271134814212) (lf 3391859) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8707709976289488486564) (lf 118210990497987) (lf 68726792429645)) (node (node (lf 47832446984211) (lf 12080021511) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524820) (lf 62127843434569) (lf 17248805055)) (node (node (lf 10805829783) (lf 10201415704) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 123709622493385) (lf 3408159)) (node (node (lf 1368103) (lf 131954818023496) (lf 1368103) (lf 1368103)) (lf 11806208975238779568176) (lf 6778806307) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218145828) (lf 15033401440) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1597507) (lf 1062977070777794724)) (node (node (lf 139273) (lf 3539325) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 128106595131529) (lf 62129856946257)) (node (node (lf 84626873552489231146975240) (lf 16107044871) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 104465954168982) (lf 696403) (lf 3252619)) (node (node (lf 123705863954589) (lf 109963242962996) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311931) (lf 1558297153620230170) (lf 3506473))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (lf 8560118009301034123400) (lf 55531042054213) (lf 132506789159081)) (node (node (lf 1220629) (lf 475141) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 630853) (lf 9445818464107210014896)) (node (node (lf 1269787) (lf 12886089792) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 118761551593620) (lf 3260685)) (node (node (lf 6644080675) (lf 12214681654) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 53332690001999) (lf 3424565))) (node (node (node (lf 110512261243017) (lf 3162479) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 8412670172895966150788) (lf 62129722712141)) (node (node (lf 117110136316053) (lf 16107044869) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 14027448523) (lf 141303956054201)) (node (node (lf 10805813397) (lf 1015825) (lf 10805813397) (lf 10805813397)) (lf 136902151184567) (lf 999917878962077846) (lf 3211543)) (node (node (lf 88255274414894044026257412) (lf 117660629778496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691372719) (lf 123710025179297) (lf 3162431))) (node (node (node (lf 918828892453732484) (lf 3539315) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228259887) (lf 963880284776317062) (lf 132507057823949)) (node (node (lf 100615582834835) (lf 475143) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 101553310987325458780586000) (lf 140753462083774)) (node (node (lf 12819095703) (lf 98967321215016) (lf 12819095703) (lf 12819095703)) (lf 9150449853405433495704) (lf 119311307448473) (lf 3211553)) (node (node (lf 3154436131) (lf 123159530176596) (lf 3154436131) (lf 3154436131)) (lf 106115691421857) (lf 7181459523) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218129416) (lf 15301836900) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 6644342851) (lf 196819964149798)) (node (node (lf 1187977) (lf 1089543) (lf 1187977) (lf 1187977)) (lf 62126769446959) (lf 8560262142083443769480) (lf 1657386792662171728)) (node (node (lf 10330428900450345582600) (lf 1015815) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1515577) (lf 5839151171) (lf 3416479)) (node (node (lf 106113677893785) (lf 125356405981236) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 794653) (lf 3244331))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 112713432342723) (lf 1080992018976014504)) (node (node (lf 29139004497941) (lf 13422362629) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320592) (lf 15906480331) (lf 811091)) (node (node (lf 10404224882845128286226) (lf 14228267092) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119897) (lf 47834326425623) (lf 3211535)) (node (node (lf 11208532131) (lf 12885426234) (lf 11208532131) (lf 11208532131)) (lf 103915929829532) (lf 15101321431) (lf 3359031))) (node (node (node (lf 237585) (lf 3375473) (lf 237585) (lf 237585)) (lf 90673421238059478307651620) (lf 4899528771) (lf 59930565189677)) (node (node (lf 7822230220957683957892) (lf 1015813) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782372) (lf 14966972619) (lf 140754200232120)) (node (node (lf 2214846487) (lf 100065759117336) (lf 2214846487) (lf 2214846487)) (lf 106115288703145) (lf 136903762043093) (lf 3408153)) (node (node (lf 125905692565667) (lf 131954281152576) (lf 125905692565667) (lf 125905692565667)) (lf 12953575583) (lf 1013431976446263456) (lf 3375425))) (node (node (node (lf 385031) (lf 3424633) (lf 385031) (lf 385031)) (lf 7449468971) (lf 44535120453641) (lf 1957999)) (node (node (lf 118209782161559) (lf 13422362631) (lf 118209782161559) (lf 118209782161559)) (lf 34638307680279) (lf 123709085573325) (lf 17248952545)) (node (node (lf 1318945) (lf 109962437656616) (lf 1318945) (lf 1318945)) (lf 33539064487979) (lf 136904298930329) (lf 3178789)) (node (node (lf 96218610196643) (lf 136353669906516) (lf 96218610196643) (lf 96218610196643)) (lf 106115691323553) (lf 55531981545509) (lf 3375433))))) (node (node (node (node (node (lf 286725) (lf 3539273) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 131955757547606) (lf 819750800901554310) (lf 819750800901554310)) (lf 141300197630113) (lf 130307766132933)) (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 114912455614661) (lf 7449960527)) (node (node (lf 7896026205551422750854) (lf 14362402902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437233557518980268054) (lf 132505178579145) (lf 141303956119745)) (node (node (lf 35736342732825) (lf 11275157544) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455803985946) (lf 778323) (lf 3211559))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 16107143280) (lf 128104984289447) (lf 128104984289447)) (lf 1613893) (lf 132506789388489)) (node (node (lf 1812111379) (lf 10201636888) (lf 1812111379) (lf 1812111379)) (lf 91882494582086001678942224) (lf 113813212455107) (lf 141303419363565)) (node (node (lf 119307817394327) (lf 12080021521) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558569) (lf 5704933397) (lf 3383707)) (node (node (lf 8264866511433774596240) (lf 12214288438) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311917) (lf 1024029) (lf 3522863))) (node (node (node (lf 1368199) (lf 3539303) (lf 1368199) (lf 1368199)) (lf 11678343330) (lf 117111747322053) (lf 59930565173291)) (node (node (lf 99516071190675) (lf 14362386518) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 5436465223) (lf 3080313)) (node (node (lf 4093911069) (lf 15301640209) (lf 4093911069) (lf 4093911069)) (lf 94300641405253634983526424) (lf 12617996332616565440534) (lf 3391763)) (node (node (lf 55528894275619) (lf 15301640250) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211759) (lf 14967038111) (lf 3522871))) (node (node (node (lf 630789) (lf 3506545) (lf 630789) (lf 630789)) (lf 12684992677) (lf 5839118407) (lf 62129722662957)) (node (node (lf 47830836387863) (lf 10201653272) (lf 47830836387863) (lf 47830836387863)) (lf 101716973625493) (lf 8781650092566125297862) (lf 208915598770236)) (node (node (lf 6375596055) (lf 117657945423896) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 136903762043081) (lf 3162395)) (node (node (lf 125906229502117) (lf 123158724870216) (lf 125906229502117) (lf 125906229502117)) (lf 35738356260897) (lf 827491) (lf 3391811)))) (node (node (node (node (lf 548899) (lf 3342673) (lf 548899) (lf 548899)) (node (lf 31339370061861) (lf 15033253984) (lf 31339370061861) (lf 31339370061861)) (lf 9445602264933595480224) (lf 129757943210148)) (node (node (lf 1695903) (lf 3416479) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 128106595147913) (lf 16175194287)) (node (node (lf 18143619768329) (lf 15301927012) (lf 18143619768329) (lf 18143619768329)) (lf 101717107859607) (lf 8855378520966094717072) (lf 3195139)) (node (node (lf 87046200935750735069642768) (lf 100067638165556) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738222026805) (lf 614427) (lf 3408169))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (lf 8560118009301034123428) (lf 55531042021443) (lf 128108474212521)) (node (node (lf 82814444134824463330082835) (lf 12080685108) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607919) (lf 5436448837) (lf 132507191877809)) (node (node (lf 7969822186296669536392) (lf 475153) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136297) (lf 14497259716) (lf 3178765)) (node (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (lf 95507501207548606221221916) (lf 6510338135) (lf 3309873))) (node (node (node (lf 79790579942186610048679940) (lf 3457387) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094009387) (lf 7822338331541218279556) (lf 1941613)) (node (node (lf 117110136283283) (lf 15301910628) (lf 117110136283283) (lf 117110136283283)) (lf 3959840787) (lf 7449731143) (lf 25233924152)) (node (node (lf 499741) (lf 16107315312) (lf 499741) (lf 499741)) (lf 136901614297269) (lf 122060287959238) (lf 3227925)) (node (node (lf 55528894341157) (lf 1015866) (lf 55528894341157) (lf 55528894341157)) (lf 11732417495893935505438) (lf 6510223393) (lf 3440955))) (node (node (node (lf 1417373) (lf 3424627) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 118211393167559) (lf 68726792429613)) (node (node (lf 47832447049751) (lf 12080701492) (lf 47832447049751) (lf 47832447049751)) (lf 101167217803412) (lf 62128917192783) (lf 1958111)) (node (node (lf 12819112095) (lf 131951596797976) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 136904298930389) (lf 3440927)) (node (node (lf 2751782947) (lf 136352864600136) (lf 2751782947) (lf 2751782947)) (lf 11806208975238779568160) (lf 876643) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 10920688686960707141640) (lf 15301689444) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 4765294659) (lf 6644359207)) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (lf 1450033) (lf 7969930299079227113608) (lf 62129856946225)) (node (node (lf 10330428900450345598996) (lf 16107233392) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101167352037526) (lf 5704933443) (lf 3285391)) (node (node (lf 106113677910169) (lf 116560312827956) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 794709) (lf 3522857))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (lf 8560118009301034107016) (lf 55531042086981) (lf 136904835670185)) (node (node (lf 29138736029715) (lf 1089594) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 7315497029) (lf 9445818464107209818288)) (node (node (lf 3959660571) (lf 13422362641) (lf 3959660571) (lf 3959660571)) (lf 66524816023605) (lf 14295793812) (lf 3293453)) (node (node (lf 2886000675) (lf 131953610063926) (lf 2886000675) (lf 2886000675)) (lf 105565801316524) (lf 6376054863) (lf 3473717))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094009381) (lf 8412670172896167501956) (lf 62129722712109)) (node (node (lf 117110136348821) (lf 16107217008) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 14027448519) (lf 136904835801273)) (node (node (lf 12684894365) (lf 1187964) (lf 12684894365) (lf 12684894365)) (lf 101717107875993) (lf 122060220711062) (lf 3227927)) (node (node (lf 99517145063587) (lf 123158187999296) (lf 99517145063587) (lf 99517145063587)) (lf 106115691372703) (lf 123710025113761) (lf 3277119))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (lf 7449485359) (lf 963883583311200390) (lf 132507057823917)) (node (node (lf 118207768879251) (lf 1105978) (lf 118207768879251) (lf 118207768879251)) (lf 34638441930791) (lf 101553901283135817486237712) (lf 17249018097)) (node (node (lf 14966579351) (lf 100066832859176) (lf 14966579351) (lf 14966579351)) (lf 34638710399027) (lf 136903762026649) (lf 3277089)) (node (node (lf 3691307043) (lf 125358553464916) (lf 3691307043) (lf 3691307043)) (lf 141300197744829) (lf 7181459491) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 16107044970) (lf 97318121824421) (lf 97318121824421)) (lf 6644359235) (lf 196819158614054)) (node (node (lf 1319057) (lf 139269) (lf 1319057) (lf 1319057)) (lf 35737416605737) (lf 8560262142083443753096) (lf 1657386792662171696)) (node (node (lf 88520954929301) (lf 1106044) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558581) (lf 5839151123) (lf 3449251)) (node (node (lf 123705863938201) (lf 12080463924) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 696397) (lf 3260715))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (lf 58827831894059) (lf 117111478853827) (lf 1117020815994978472)) (node (node (lf 46732801155093) (lf 13422862408) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 14027432133) (lf 811059)) (node (node (lf 10604478619) (lf 14362001425) (lf 10604478619) (lf 10604478619)) (lf 35737953443865) (lf 1540282755446358086) (lf 3244303)) (node (node (lf 1351717) (lf 13422362682) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 123710025162911) (lf 3408183))) (node (node (node (lf 368657) (lf 3408241) (lf 368657) (lf 368657)) (lf 12684992683) (lf 47834058006599) (lf 68726792478797)) (node (node (lf 1237015) (lf 1089660) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 16040714443) (lf 136904768684216)) (node (node (lf 4228128799) (lf 10201022488) (lf 4228128799) (lf 4228128799)) (lf 106115288703129) (lf 119311441764505) (lf 3424537)) (node (node (lf 125906229436579) (lf 136352327729216) (lf 125906229436579) (lf 125906229436579)) (lf 12819292335) (lf 1153045214564909216) (lf 3408193))) (node (node (node (lf 647175) (lf 3449251) (lf 647175) (lf 647175)) (lf 4228243495) (lf 1477224663142154308) (lf 7584211051)) (node (node (lf 118209782145171) (lf 13422878792) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 123709085573321) (lf 17248952513)) (node (node (lf 35736342749213) (lf 116559507521576) (lf 35736342749213) (lf 35736342749213)) (lf 33539064422427) (lf 136903761928345) (lf 3195173)) (node (node (lf 100616656707747) (lf 14228095060) (lf 100616656707747) (lf 100616656707747)) (lf 106115557171361) (lf 1603340847750594628) (lf 3408201))))) (node (node (node (node (node (lf 548869) (lf 3359055) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 136353804124246) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 128108474179749)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 128106595147973) (lf 7449960495)) (node (node (lf 1253401) (lf 15033171975) (lf 1253401) (lf 1253401)) (lf 11437260579666835849238) (lf 132506252353741) (lf 141303419248833)) (node (node (lf 53330676293661) (lf 131952670539816) (lf 53330676293661) (lf 53330676293661)) (lf 11584825526706189451290) (lf 778315) (lf 3227943))) (node (node (node (lf 73733) (lf 3440993) (lf 73733) (lf 73733)) (node (lf 101716168335497) (lf 16644014200) (lf 101716168335497) (lf 101716168335497)) (lf 46734143692867) (lf 132506789388457)) (node (node (lf 5570207763) (lf 11274616837) (lf 5570207763) (lf 5570207763)) (lf 91882494649641645491191824) (lf 13826097355) (lf 132507192107217)) (node (node (lf 119307817394325) (lf 12080783412) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558553) (lf 46734814781461) (lf 3178761)) (node (node (lf 8265006124671624773776) (lf 105565330604086) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311901) (lf 8389402709) (lf 3178801))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 125907840344261) (lf 13355938164705535475786)) (node (node (lf 117108257235091) (lf 15033171973) (lf 117108257235091) (lf 117108257235091)) (lf 3691405347) (lf 6376005711) (lf 25233924152)) (node (node (lf 270365) (lf 868369) (lf 270365) (lf 270365)) (lf 106115288719541) (lf 122610110881943) (lf 3490067)) (node (node (lf 29140078370853) (lf 868410) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 1008928926440472734) (lf 3178809))) (node (node (node (lf 368669) (lf 3539313) (lf 368669) (lf 368669)) (lf 15906218149) (lf 98530627489893313900199942) (lf 68727060930637)) (node (node (lf 47832447000599) (lf 11274616839) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 1712209) (lf 2105567)) (node (node (lf 6375858207) (lf 123155503644696) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 119311441666201) (lf 3195163)) (node (node (lf 8412490009117514285188) (lf 125357748158536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356162593) (lf 7181475939) (lf 3457347)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31338833158153) (lf 131956428636256) (lf 31338833158153) (lf 31338833158153)) (lf 9445602264933327044768) (lf 127558718357668)) (node (node (lf 1695919) (lf 3441021) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 128107132035269) (lf 131957436039342)) (node (node (lf 31338296188951) (lf 868359) (lf 31338296188951) (lf 31338296188951)) (lf 105015642742935) (lf 8855446076609772716176) (lf 3219847)) (node (node (lf 87046201075363972919820304) (lf 12080070708) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738222026797) (lf 6376022043) (lf 3424553))) (node (node (node (lf 1122437) (lf 3375461) (lf 1122437) (lf 1122437)) (lf 8560081976655523119240) (lf 46734412161093) (lf 136905372803273)) (node (node (lf 10134659219) (lf 12214255621) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 663629) (lf 132507057660081)) (node (node (lf 7969822190145161576584) (lf 1187898) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136281) (lf 118761551593620) (lf 3195149)) (node (node (lf 2885984291) (lf 123157516910646) (lf 2885984291) (lf 2885984291)) (lf 95509714830349899919622172) (lf 6510338127) (lf 3375413))) (node (node (node (lf 79791760533807327459983364) (lf 3309933) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703013) (lf 8412634141899923931268) (lf 62129722712165)) (node (node (lf 99516339658901) (lf 868357) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 7449862223) (lf 141303956185305)) (node (node (lf 10805813403) (lf 16643981329) (lf 10805813403) (lf 10805813403)) (lf 106115288719529) (lf 122060287959190) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 109964048269376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11732417495893667069982) (lf 1585320401457250336) (lf 3522875))) (node (node (node (lf 1679517) (lf 3473779) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 118211393151171) (lf 110016382146554406048989228)) (node (node (lf 84022336846697872777953286) (lf 12214255623) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366241058964) (lf 62128917192781) (lf 1958079)) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (lf 7084382990303170461848) (lf 123709622493337) (lf 3522847)) (node (node (lf 3154452519) (lf 13422788680) (lf 3154452519) (lf 3154452519)) (lf 11806208975238511067168) (lf 811075) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 10920724715757726105608) (lf 131956697071716) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5033730115) (lf 7449665575)) (node (node (lf 401425) (lf 57349) (lf 401425) (lf 401425)) (lf 35737416622121) (lf 8560226109437932765320) (lf 62129856716849)) (node (node (lf 10330428896601853558792) (lf 16643981319) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 855785096552431766) (lf 5704933395) (lf 3326211)) (node (node (lf 123705863954585) (lf 117659824472116) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 794701) (lf 3162411))) (node (node (node (lf 1105927) (lf 3506533) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 97926090784102505085681668) (lf 1117024664621449416)) (node (node (lf 46730922074131) (lf 12885426181) (lf 46730922074131) (lf 46730922074131)) (lf 7084346957107568115856) (lf 893005) (lf 9445818464106941382832)) (node (node (lf 3959676955) (lf 13422960712) (lf 3959676955) (lf 3959676955)) (lf 31339638497305) (lf 118761551593620) (lf 3326221)) (node (node (lf 3422871587) (lf 136351656640566) (lf 3422871587) (lf 3422871587)) (lf 105565801316508) (lf 6376054815) (lf 3506485))) (node (node (node (lf 7379382255801213173892) (lf 3309935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315234853) (lf 1630279) (lf 68726792478821)) (node (node (lf 6641530511650192507012) (lf 16643981317) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538930286629) (lf 14966989007) (lf 140754200363224)) (node (node (lf 12684861589) (lf 92369177608216) (lf 12684861589) (lf 12684861589)) (lf 136901614297257) (lf 123709622509781) (lf 3277079)) (node (node (lf 125905424130211) (lf 125357211287616) (lf 125905424130211) (lf 125905424130211)) (lf 12953575607) (lf 123709622460577) (lf 3309887))) (node (node (node (lf 385041) (lf 3375481) (lf 385041) (lf 385041)) (lf 3154468903) (lf 1646665) (lf 131957302001868)) (node (node (lf 100615985504407) (lf 12885426183) (lf 100615985504407) (lf 100615985504407)) (lf 34638441930775) (lf 101553901350691461298487312) (lf 17249018081)) (node (node (lf 14966841503) (lf 11274764328) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 136904298930377) (lf 3359011)) (node (node (lf 3691372583) (lf 14227947604) (lf 3691372583) (lf 3691372583)) (lf 106115691389089) (lf 1876069) (lf 3260743)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 16643981418) (lf 101716168335525) (lf 101716168335525)) (lf 97322144410151951708749891) (lf 196819963920422)) (node (node (lf 1450129) (lf 1187845) (lf 1450129) (lf 1450129)) (lf 62126769446957) (lf 7181279307) (lf 13577312605488510795824)) (node (node (lf 101715094462613) (lf 10200743953) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813353) (lf 680003) (lf 3482023)) (node (node (lf 123708011454621) (lf 131953475846196) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 1024085) (lf 3309867))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (lf 58827831861283) (lf 125907571876035) (lf 1117024664621220008)) (node (node (lf 46732801187861) (lf 14227767301) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 15906513101) (lf 679987)) (node (node (lf 1286173) (lf 14362484822) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 1540282755446358038) (lf 3260687)) (node (node (lf 24741763391523) (lf 14227767354) (lf 24741763391523) (lf 24741763391523)) (lf 35738356244535) (lf 15101321423) (lf 3424567))) (node (node (node (lf 630801) (lf 3441009) (lf 630801) (lf 630801)) (lf 11879686309) (lf 5302198343) (lf 68726792478765)) (node (node (lf 30238247673875) (lf 139271) (lf 30238247673875) (lf 30238247673875)) (lf 11363446580124630417428) (lf 14966972615) (lf 1153058409375531192)) (node (node (lf 6375612447) (lf 105563317338136) (lf 6375612447) (lf 6375612447)) (lf 136902151184565) (lf 123709622509769) (lf 3473689)) (node (node (lf 99517413531813) (lf 12885917760) (lf 99517413531813) (lf 99517413531813)) (lf 12819292319) (lf 1153045214564843680) (lf 3440961))) (node (node (node (lf 385055) (lf 3473785) (lf 385055) (lf 385055)) (lf 7449468967) (lf 1477220814650114056) (lf 62129856929839)) (node (node (lf 118209782210711) (lf 14227767303) (lf 118209782210711) (lf 118209782210711)) (lf 34638307581975) (lf 132505178595529) (lf 17248821441)) (node (node (lf 35736342749209) (lf 117659019165736) (lf 35736342749209) (lf 35736342749209)) (lf 32439015923739) (lf 9150593986187843240088) (lf 3227941)) (node (node (lf 100617059377319) (lf 123159664394326) (lf 100617059377319) (lf 100617059377319)) (lf 106115557105825) (lf 1603340847750594596) (lf 3424585))))) (node (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 31338833174565) (lf 14362312790) (lf 31338833174565) (lf 31338833174565)) (lf 9445602264933595545776) (lf 130307497435301)) (node (node (lf 1695879) (lf 3375485) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 119311039013063) (lf 13503521126143666798638)) (node (node (lf 18143619768341) (lf 15033491552) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579116744491030) (lf 132506252353737) (lf 3162371)) (node (node (lf 53330676293657) (lf 136350717116456) (lf 53330676293657) (lf 53330676293657)) (lf 11584834533905444192282) (lf 680011) (lf 3260711))) (node (node (node (lf 172037) (lf 3473761) (lf 172037) (lf 172037)) (lf 128105521160359) (lf 55530236715075) (lf 136904835899593)) (node (node (lf 1812127763) (lf 11275378728) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 13691871426) (lf 132507192074449)) (node (node (lf 119309428072601) (lf 12214255633) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023607) (lf 1531270608053633044) (lf 3227913)) (node (node (lf 8265006124671624741008) (lf 109963377180726) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570810925) (lf 8389402653) (lf 3211569))) (node (node (node (lf 1122313) (lf 3391851) (lf 1122313) (lf 1122313)) (lf 3288703019) (lf 125908377215173) (lf 13355938164705535475754)) (node (node (lf 99516339626131) (lf 15033475168) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 7449731147) (lf 25233924152)) (node (node (lf 4093878293) (lf 1187946) (lf 4093878293) (lf 4093878293)) (lf 101717107974313) (lf 119311441649815) (lf 3178773)) (node (node (lf 55528357437477) (lf 16107044922) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 1843297) (lf 3359035))) (node (node (node (lf 630829) (lf 3359091) (lf 630829) (lf 630829)) (lf 15906349229) (lf 113812943986883) (lf 68727060930605)) (node (node (lf 47830836371475) (lf 11275395112) (lf 47830836371475) (lf 47830836371475)) (lf 103366442524836) (lf 53331750412361) (lf 2105535)) (node (node (lf 86441664369572614550798358) (lf 125354526933016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184553) (lf 136903762043033) (lf 3277083)) (node (node (lf 8412526040113556504708) (lf 13422641224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738221944865) (lf 6778806339) (lf 3490115)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 136354475212896) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602263833815416992) (lf 129757741613220)) (node (node (lf 927837191354318982) (lf 3473789) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 128107668906181) (lf 1974385)) (node (node (lf 31337759301641) (lf 1106026) (lf 31337759301641) (lf 31337759301641)) (lf 104465954168998) (lf 5839167571) (lf 3227907)) (node (node (lf 106113677910173) (lf 105565196386356) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026781) (lf 6375956507) (lf 3457321))) (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (lf 8560118005452542083208) (lf 55530505183301) (lf 136905372803241)) (node (node (lf 84672462880915) (lf 12214902838) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 7315529805) (lf 9445818464107210014928)) (node (node (lf 7969822190145161560200) (lf 12885426193) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542185) (lf 14497259668) (lf 3244301)) (node (node (lf 3422855203) (lf 125356540198966) (lf 3422855203) (lf 3422855203)) (lf 106115557138605) (lf 6510338079) (lf 3391797))) (node (node (node (lf 79791760605864921497911300) (lf 3342701) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 8412670170696942895236) (lf 68727060930667)) (node (node (lf 117108525703317) (lf 1089642) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579221) (lf 100949364644900102929465414) (lf 141303956185273)) (node (node (lf 12684861595) (lf 16644186232) (lf 12684861595) (lf 12684861595)) (lf 106115288719513) (lf 118761685827734) (lf 3162391)) (node (node (lf 88255274378863047984037892) (lf 116561118134336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11732412989545260630046) (lf 123710025179345) (lf 3277117))) (node (node (node (lf 1679533) (lf 3506547) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 927851487757353094) (lf 110016824868412175078228012)) (node (node (lf 84023517546408279781031942) (lf 12214919222) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163456660) (lf 62128917192777) (lf 1827007)) (node (node (lf 12819095707) (lf 10201563160) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594024) (lf 136903762026697) (lf 3178785)) (node (node (lf 3691323431) (lf 117661971955796) (lf 3691323431) (lf 3691323431)) (lf 11806208974138999439392) (lf 811043) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145800) (lf 136354743648356) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5570601027) (lf 196819964149830)) (node (node (lf 663569) (lf 1105925) (lf 663569) (lf 663569)) (lf 62125695688745) (lf 8560262138234951729288) (lf 62129722499121)) (node (node (lf 10330428900450345598984) (lf 16644104312) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 104465886920854) (lf 712787) (lf 3350935)) (node (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 1024097) (lf 3195179))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (lf 25841543503907) (lf 97926681115943859833552900) (lf 1117024664621449384)) (node (node (lf 46732801122323) (lf 12885991488) (lf 46732801122323) (lf 46732801122323)) (lf 8855234388183685070992) (lf 14027432139) (lf 9445818463007429755056)) (node (node (lf 3959644179) (lf 14227767313) (lf 3959644179) (lf 3959644179)) (lf 66524279119913) (lf 1761367) (lf 3162383)) (node (node (lf 87650737709102135901454371) (lf 12214829110) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105565801250972) (lf 123710025162959) (lf 3522869))) (node (node (node (lf 7379454313395251101828) (lf 3342703) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315365933) (lf 47833655337027) (lf 59930565189709)) (node (node (lf 7822122132367603810436) (lf 16644087928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93089501971846011145191444) (lf 16040730831) (lf 140754200363192)) (node (node (lf 1302559) (lf 98966247473176) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 119311441764553) (lf 3375385)) (node (node (lf 99517413499043) (lf 12885770304) (lf 99517413499043) (lf 99517413499043)) (lf 12953575599) (lf 1153045214564909264) (lf 3350935))) (node (node (node (lf 647185) (lf 3408249) (lf 647185) (lf 647185)) (lf 4228243499) (lf 40136939708425) (lf 131957302001836)) (node (node (lf 118208171548823) (lf 12886007872) (lf 118208171548823) (lf 118208171548823)) (lf 31339772698647) (lf 114912858317001) (lf 17249018049)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 123709622395033) (lf 3522851)) (node (node (lf 88858040197222780681601030) (lf 131955623329876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197744825) (lf 59930162520101) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3539287) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 1015914) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 1612349146315407398)) (node (node (lf 1712273) (lf 1089553) (lf 1712273) (lf 1712273)) (lf 62126769446953) (lf 7181295691) (lf 1657386792661942320)) (node (node (lf 119307280507029) (lf 10201735192) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813337) (lf 679955) (lf 3514795)) (node (node (lf 123708011454617) (lf 136351522422836) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977629) (lf 696349) (lf 3457325))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (lf 10994520702001000833058) (lf 117111747289283) (lf 61030211084363)) (node (node (lf 83418980732527781374738436) (lf 14228168788) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187619) (lf 15906480325) (lf 203416228479026)) (node (node (lf 237595) (lf 15033171985) (lf 237595) (lf 237595)) (lf 66524816023577) (lf 1540278906820018198) (lf 3293455)) (node (node (lf 29139809902627) (lf 14362001466) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244527) (lf 15101321375) (lf 3473719))) (node (node (node (lf 237573) (lf 3457393) (lf 237573) (lf 237573)) (lf 12685025453) (lf 5839069255) (lf 68727060930661)) (node (node (lf 47830433718291) (lf 1105937) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 16040714439) (lf 1153058409375531192)) (node (node (lf 2080595991) (lf 109961363914776) (lf 2080595991) (lf 2080595991)) (lf 101716973658265) (lf 136904298930391) (lf 3490073)) (node (node (lf 125905692598437) (lf 116561655005256) (lf 125905692598437) (lf 125905692598437)) (lf 864796144030826654) (lf 9445746397715736690848) (lf 3522881))) (node (node (node (lf 647215) (lf 3506553) (lf 647215) (lf 647215)) (lf 7449600047) (lf 1477224663142154248) (lf 7584211023)) (node (node (lf 6715326495144419672198) (lf 14228185172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579666835947558) (lf 132506252353743) (lf 141303956250849)) (node (node (lf 53328528793625) (lf 123156577386536) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455804051498) (lf 9150562459341049888920) (lf 3309861)) (node (node (lf 100617059360931) (lf 125358687682646) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728417) (lf 1603336999258325028) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p2465809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2c45a834d15bf0f541884acb830e2314364887515be1c8c35c8511107222f430d855515952ba64528ae780520094572c79b04292aae555878e95c72934570c2c311612b7e015802710ee1c644068527117a2b662aa873880c70acc2074003821a036c031800301ca2b6256eca6b05b12b6645688a503d22b6446a835506252b6645688a503d22b643c288a9057a22c23dbc7210f6d2b6656c878511512b6e1b382b304611e1e56788a88e271c64002c8770d8d000e03188a503d204340af80db00be000c0008895000a22b407787510eaa1c3438987650f0e04e40fb827b04ea1e1445482bd15b223541aa8ab9062a1eb439187c706fe0e2c1ea88b495b300a40138acf8d9221dc44587af05b91e161a38312800b230403188a5021a057c06d82fb05fa001446a87850c6618a431788b9119223442f18ad5159e231256bc71f10212b560158029004a13bc569c4810ff61c64568c82f0bfd2b3e2af8acd805600a401285ff105e1c643fd847d159711542a7480f8a4e20cc430880e9593204441587b48f0b1e1445a836715852b1e3fd8ac591162032561c6f70dad2afe1b086da957b17fc3f9ca5d0f651e160c388c50e9f157c388c6f50da900164608105000a061c462874f117200ac01287108e9f23040c388c50aba1ce62dc854c8e231b2c43e85b90e3a1ffc23e84550aa50dee1ac81e10455001645888b5114a00a401380050d9221d443b87230e321f1c3d7837f05ba0e24454835906f60184464437b8bc62afa030c1e105cd001645a88c1114a07a444e889700c2017c44d8023000a000c44a827506f62a4445483590f0a1d3c04087370e721cec384870d0e221dbc3cb87f3031a09042f58abf1192078455e822b045e0acc02a88d108ea19ec23286cb0c2e2b065418874957f00ac01485ff14da1b2255ec62b0c4a22e446884ef0cf61b2c34f8abb90f221ec42e474f95661d3c4664ab188ba185a557c5e30bfd2ab63ff8aab90c221f23c2c27500c2226c001889505421e9438487370f2a02041208ab30e9f1a0c2f5883910ce185c22a845d11722a5453c88bc8b1721cc3c2437d86a21b5a16bc6d706ba0b74454406386fa07a4086815f01b600a4012858b01ca22b403188d505ae08643c587190f5e22c45458ab911510b5e0f488ad156209bc54588a900be226c00088950e9e020439c870d0eca04e415e8aaf05ae0dfc554c7230f8d1d3e45884c10e9e22d41f383e5151622a415e82d711262ab23a7c89d112e0d4418a83d307a2023a031c10d0052009455588b104de162c07288ad06fa041444b889d00460814029810d02be036c031889b005600a40138025112a1d3c04087370e12201c365887510ee21f428b87230e321c743e3880d105e1ffc55d83e507ce061c14f837f118a234427a86bb0902149c2ff88b9117a2324283856915512aee0f488b507aa0c5a3a7c74f15671c8c43a86c88e9f2054547458b86fa07a4086815f01b6017c0148025000222540f788ad01de1d3c3a887530e121c3438887650e7604e42c588d5151622a455c87af0e321e2c559821895730af455bc029004e0b7255ac3510db12ace0f48a8b11520af455782d70e462ab4558c3bb07ca0c541a888b4955f0e5c46c4aad852605e43e3837f07120f9c45a83510dee103a2c5c8c1113600a4012889503da02042c58aab84321e6e3c7871d1549162e3d2876f0d9621d443b887d0e461c6438e87c7100a203441787ff0f3622e42c583e51555162e030805f1136063415285ad0cfe13ac2c58593099e22f422a8a949557041444b889d00460814029802b0052009c1f38187053e0dfc46288d10d761af42ae85070bfe149c46488bd1553188c223849a954f11f44008790954b21f43644aa388fa200638f8800954315bc36a4a9988c614ec26686168ecf0d7438086d686fb057c13a876706f60df40f4810d01b6018444d8003112a07bc4568a991182145c16b8723102a219c54780810e721c343cb8241153f17ac35f4a9d91722a6e22f847c951f145c2d984630a750b5e01480270f5a21d416b8a8f11512a66456827503d2036c44d8001112a14dc07787530e221cec04084c1113a225c18b83dd07b6023a54bc5110a4d2a562ab854e95271bf42ae85b90bbd2a46014802705ae29ae3648a6b0f5d1e6e01580250f352a3e5458a8d8d962352545c34b06252a2637f86d48f3711f426184808ecf018402f8003000204e411f876710a61e6a543c2bd072e0b62542c2bb063a07bc16e861b0f5a2a0e4498838950310c42ff4a7f8bc617f253ec6f50af21b6253dc0cb0a5d29e628886be94ef15642a64a758c1a182c25f867300e129ce306860b097e112a538c5e50c9a191a537c887108b224c4224a6d905e29ae445887694d303ac0748a3e94cf0bfc30c8a658f7e298e430883e94c306ec3074a5f8bf6297638e883294b703941804a5983de0bfa52bc73914ab01a4396c70d0e59294e33d861894a31c1c0064a4f801a01a438388830e55293636482ff10ea292e44987b894932054523c72310ea1b0a522c65f14870e843714a418862278a51fc1f303ea28f600680810e16221439c4a3b8e72020251cc71b111928de35f86c510ce224c43a4a3581f2153a519c3270d8d28c60f0860c945f0ccc4d24a2d934a28ae19e89729453289c4d283331315289e1908327131d) (ReplayFast.packedGroup 6 0xe2409888b506a20f542038315052607a410786d6967300ac0128a8b069607a436b8b2f15392b1e3b288958dee22d23b2c3eb026304c446c470d805600a401286d90daa0d541a8862d0c4e229445a88d111920a7c2f182190bfe0b5e599878a8003000c06d82d70002017e02f837786720cfc45482f9916a04e61ea8aea80bf009c0128b2a8003017c0af8001112a0b5c17880ef0ea21c343b281391182000c06d802b004a235417c83bb06ee2c144548b1b06320cd419888a5116a1bdc36b86d90c6618bc2af85591172234446288bd09de2a5c5638480963700a4013802502320b84569875885f3235402f815f0002225416b82f101de1d4438687650272230400180db05f20c6434b8b1b15be22d258ec28d011d2c6e19888a905ea2bbe2af855915de2312546c71b10491a5e37a88d90b2e231217cc027004a04643ac875b0e321c6c3d787dd157222a458283d5116a0fac1c888d885eb0d2c36c42d79182000c0138025115a1a5c45a8a8d05ea0bf417c8b1d05ae2c6a59bc71f10fe1b1a16bc8b5005600a4013802502321d643ae87190e3a1ebc3c787ff05ae2cbc10a88b9114a12041b3862f0db223442af84ef11892cbe01480250c662c52596c35d0db12a160148027152a1b5436c84550c66189c1ae88a5119222a42f18a84963b009c0128b2e96372cac46a4ad391161eba546c00301b6009c0128b2d15a60bdc17d81190eb21d743af87190e3a1c7c3d787ff10fe2a340158025163222e416b8b1b08fa231422a85b90abe154216bc029004e0b5a58dc02b004a2c7424084ef11a12c662b18b1a95c31b641b38b1895a72cb4001802b00520094570831906520cb445288d50dae1b6431986290c5e157c45c88c911a2231427785e315a52cd63fd8b33911620ba570c027004a04643ab87230f722b8417f4b318052009436c835d06ce22a445282bb042a0bfc5258788965f04643af871f10fe1bdc5464b2d8006009c01286f711aa0cb4595c6c702322ca643f8b2790561d7a592c62d0da92c8e221852a8fb31ee444987d896372c6c36a4b218e3621e258fc87910f61f7258ec62f16312c6e3198b1983de229258bc7dd0e3621e43624af98c662afa34bc8ad064a000c0138025023223643ad871b0fba04c457c83ea82630e44458400381b6043409880e5000622d445683d50d2d2c1e015802515361b6445e8a918ade2a72409c65f14fd128e25184208d2f22d4456869715ce2352107c223041d1a5e45688b51162236457588a9072e0af454843e385661032001c13101ca22b4001810d01b61a5c1f283e31025083e10788a490270eec0148027004a204c36388d5160a22a417087af0e321e2c10788a506aa0c42409c3bb0052009c012887710fa1c6438e87af0f1e0b84107881311511a5e0c388c5026203944568003021a00a4013869711aa2364587879b11522c1c1d082e0962b08544524b0f8dea2312574ca630c352a6e0158027161d1e6e0158027004a0d2c36c856b0aea22f445c850f0a4e203438c87fb15351a5e5748187118a04c407288ad0006043444e88970052009c1ed83dd1162023c46c83910d8e21dc43c887d0e321c6c38e87af11121f743ff82e10dc60fa4454864b05261a5c46886f90d1213fc35946978c9600ac012879b0d2e197c4528481119222e4589c1e10c56182a588c87d14c618623cdc029004a0a7c3cd820e95d304c406d810d0006039457488ac960f00ac01387b50e3e204458388a506aa1b642b588bd161f143c2934b078f5e1c643c58029004a0852582c34b06212bee38e878e95d300a40128ae911aa0c4446c88b106960d5445488a515f62a1a57ec6bf0f5a224c4334ae98622236445886c710ee1c643d78029150e22a4565c34715d1204e58288a48f0f10fc295413195960eec46080db02621e1c45a8813115a2b9e1a883109027000c08680db05f2204a56ac3670dad204e45a83bb0052009c0128ae30dee231456a88a510262bf445448138dee00a4012835d0db2156410a88bd0f262a5c390881295ab05e41b3840d0566234436b86330c5222e446485e315a91e1e46080db030e2b8c46241319596230446a83bb0006043406d8b07116a2b9c4528131115a0d341884131821a000c46a8ae7114a036c0af8b0705f2235401480270f0e22d41ac876302612c361bb88b0961721dc584c88b11111d8e2cb88d8826322d41dd81790262227444b805f1136000444a88c5031a1dbc38487370ec604e41e380810b721bf42608177081a0a9c0474b07877600a4013802507ca0f8c363887710fa1c6438e87af0f1e0b8410788a9114a2be44568b05868e0c4257cc3bd11612b3638186d49597230456588d50006043406d8acd15f222b2581c5590db52c061a8889700462a2c575828d0402006c0dc82e705d60ec41f980d715ff156436c4afd85ba2bee3d787190f16085257ccae3118a061c45a8af586a22b7a54bc02b004e2a5a566cacd15ea229257bc35d0dad2bd60158029004e009410a87890f161c8c38c87b91072203417f86bb0d7a186c2938455117a15642a74af38ac61b52578ca4b0f592b365708ae3118a2b342ac8aef8b2622f2576c71910752b36014802705fe1ee439187ad05ba22a455f86330c5222e446485e315992b8e2af87389597000c08680db15c62b2c4564aeb868a0c42565c8c115d2)) (q (ReplayFast.packedGroup 6 0x17942fe4b7b867e1b223efcb010862203a390c7210fbd2de641685fc96ef0b0c52c4b7594722d525b9c0e516e30b0c1804a39947220c25b7c34b05cd2db6277869896d713bc3504b69868a103a5b3c51715cd2d9633c861896c710bc2fd4b6181ca2d7e1de830096bb07bc30d4b5b8bca195c21985fa8f731ee4449875696b302c41754b5788be14fa5aac6550dc52d4e2d5853c96a307bc1814b4f85861afa5a6c5e5169719342fd470b910a1c2a52bca5701012d2612686a09687039429f4b3984a609341f74b3185760c02597c59712812c6e05c82da948f291c41c4b1987160faa58ac0db0aa52c3e19982bd07160b62395c72b00d12c1e58586c6960310c42fd4a5186721b1a384c70914a1205636188750e462054573c45f0a752b861ea840c8e3302ec16d43b58e3222221d9c3b500d60eca185c1b906160baa548c50515212b461a6830e95970cd455cc04902312a9e15d82bd1345121e2a684870aa513f634484fd0d692a8e1b2819f02592a762ad854e913b16dc2eb489586661b1a419ca6d0d8520660fc822e902307ec189480d8a4e203438cc7190fff21dc36147dd96421b0a3e9c8610ffd1c763ff871d10fa1b0a3e3c4470a691ebe466865511911e6e1b186d88f1f0d8c36b47658ace1b6a3b1c87b10311d7e44988148e730a7c10c47138c421a5a1bbc567041f0344297400181b6000446a820f01ca22b41bb87128e3f1cf442987d28e370784312860a8e27083c07288ad0002235406d8713116a1b1c1ea8029004a21f438e878f06220c5c1a681e916291c4e10780e5115a000446a80db0052009c01286c710ee21fc38c871f0f5e22243af811902f2061c46287130e361ce44544713913a225c1ee83db11621c4c047475b8bd61d0622f86168e2716f437388d9119a0e44371864f0bba13fc468420f8002235410783390e261ebc34acab91161083e10788ad0d2a22d406d8ae68d2b000446a833f1182036c34a471b862e0c440f48aca841f036c00088d5065a23043b188c5041e1b1a38bc35907c5083e43b8719101a083a031c35900c51a5601380250d8e21dc43f87190e3e20343af8119030e083c46243f387120b9a17cc0810e2e1d02107cad9152e22f2086c3ed0d2a1732000c10d01ca22b400080db05f20c641f9871b11520cd4452802b00521b5c10786290ff6232438c85e315a11c6e06d8001021a039445682f907e62d0c45a83d516091b461cb838087e70fcc368470d89de17321f9c3f3160a2a2c44a81e9161e23641dd88b10722169445e856f1172117c38687230f8e20e41c086bb0c351c3601580250ff211f21f9c3f30da322a4198889487e70c6436d8897160a2a2c14686d1114a0cec45a83f305ce06e410046d18056009457c8aa287cf20e444987f885f3036c08680e5115a1b441f3870d116a0be4454835111620af4014802705ba1ebc3da87190e3e1fec4088b0685f3043407288ad01b61b441f382f90e1b00a4013870d030e23142b588bd0f3622a454d88110e3e1ed439c470d804e009408c875d0e3a1e3c3ff8b3915c10f9e456870d0e360bd44548029004e009436c86d506aa22941f382190f161c643d78739954e0b821f3c029004e0f9c14f82e111a21ecc310871d119220cc5a0471b956a22d2386c025004e04643ae871d0ffe22b4015870d15391b4658788ad0e721b445808895004a009c08c875b0e361f7418883bb0ec91ce639c8b01830e2252577c3bb06211ce644a8025004e04643ae871d0f1e1d6c38d87dd115a1ce4570c8a916362a9e1d088d88e7300a40128b0515160d2c1dd81e90db60fac1c4821505ce087c452469796822322086c8c101b61a5c086873915de2a1618c86d88e732bbc39c88b50e061c0446288d911a22d2439c88b5063200ac0128a770a9e16a436d8455150a22e4277847d0b9a2a343fe4a85820a18cc4528329066a22b458088a88e73227444b832506620cec45688a9114a2c1454581fd0a9e153426e8175011d1a5e4608aef0d2e230406d8029004e1ce445a8b2d156a22a445682bb15c20bf454288bd05ba1ed438f8811152d172e2e58480950b2ad4456802b00520094542854f0db222e422a8367114a2a9c10a4ae1956a22b45708b308e731a5c46080db163222f439c859311892c66013802516321c743ae8119030e2b644624b198daa153c22a802b004a1e3c3ff847d11721c345978b1911592d262d288bc968f0aec16e4b4586961b6a3c9c41f08dd1e36338807082631c843c9405f90f61e32001c7b90e461e2410a40018006036c00080e5115a04c402f88d4968300ac0148aae967b111c3044ae7827222a2548c6710d6d04c6001800101ca22b406d813107762c144548a9115ce22d2586ca390f612a461988b0d163504c600080e5115a000c06d813106322d045a188b507aa2a4458283150e4622a441c83350dae2cf44524b43863200ac0128331067622a44528a8b0dae18cc551c8b9167a117c5518840968304c437b88b5066222a43738b04967f178c30b4b3d83d218cc31488b911922cee22f8ac78bc6186a548c319020a1fe454888a9066a229410786d695231fe45458b0505ea0f4436b820f112e00ac01280230402006c0dc82e705d60ec454880d6841f00ac0128633153904c60148027004a04643ad875d0e361c743ee878f0ffe2b1c59c88a91636) (ReplayFast.packedGroup 6 0x21ae477802090c3246c0104853920e0082415c9170041208e4878020904323ec010481d91d60082402c8e300411fd648580208fdb239c01047e791e600823f2c8df0041021604280208107020c0104045808a0082021c043004100fe01f8020806b00d401047d7912e0082043c08700410106020802080d31f5c034400d8fae0032394c7d70e51020641180808e2b214c38a47e390a61fd23f0c8530fd91c3e439870e8efb21cc3be475390e61d4a3a5c8730e951c9e43987268f2f22143cb477b910a1dea3a4c8850e911f4644187d08f2b220c3ca478191061e023bac87b0ee91f364458bec8ed7222c3b540ab911602aa3e4c88b10411e8e44587c8899f224c267474391261d0a140c7e1050106de3f081b682cf1f840b347a18fc21f323b0c7e10ec11da641587688e6320ac398479f9056207220ec8610839096643082588d7f21c435f477790de1afa3bac86b0d7d1db643686be899f2014267441d8fca10723b5c7e308391da63f3841c85031e8c14047458f420a0212cc79f04b106de3bb81b68e871dd40db41678eda059a39fc76902cd1cd63b5816681571d0c05547318e8a02aa040c73f010101a639a80688e5f1cbc03447158e6201a2006c71500191c3e387800c97fb179452f4a69807229a251fc03b147d1c1e01487069583178c5604bf98cf61d6a3c9c36b184114363148ad48a170d3c5fe42a5812a0a92151c095054506260498188831b024c0c6418b8126062a05fc027017d030601380c08543025415041d1805207420e6c0290399073e01481ce81df00e407741f7807607da232c03d08c910d60158434886f00ac21b44f1812e13c2026c0250099012e012804a89eb025c27a44f3812e13ca027c025009d142604f8bf888e701143c94471808a11ca237c04508e1113e022846e806700cc2274057807e015a229c09f0a190ade04f850881ab027c285402f805e035206bc02f01ad036601780d8813b027415b42b5813a0ad20d0c09b0341069e04d81a680a700fc0294055807e01520d1c09b034503fe02080fe8203010408041038082040a225c03308950ae604e82b8834b026c0d242038086080a100c043040111460198450889b00cc22641e78066114a018c03103cd079601881e48e0f178c2f685ef001a073c38388830ef1312635d82c5039a17f2623c18706620faa54fc051025921a64458869153d311627084d50d69310e35884d70d6d31060288498987f0c7c52d484b90c2212a61dcc3b0d8d30f6028812e8f6321ec3d848479116211a0a6c14d081130ee44488768e6f1cdc0404c0988be302261cc679186f16a43784c3588fe1204209843684ff09fc13e82fe986702e41d482da9863052416d473380d2208c3994c2f8a2e14ea42fc64f0dc5209e42f8861104d30b615d80e5063e0c0c5cb85409857157c36c4c298c521b6a613c5e313e51c2e385800c8e5b0a84034872d0f4d1fae43987ea984b09c413782fe984702c416d47e9910a1fa2610c633183f15ec36e4889911622243714c1d8af61b6a60dc1f30bde186238fc67f0d02020438f83ca983318cc2b186dc982f193c4fa4c1588d2152a609c1e904512ca659481169813302430b4c118c5e1b5a607c6290dad2ed632f878c90732ed441c4c0d8c661b72605c5eb13e9302635c853e980f1c1428386b48f1b1a6c3718b0910b519de22286088ce719cc3c646758cea01bc33b4c0582e205d453b45b18b621734601c4c30a75122e1ab80f9180604b4245854e980705440d2816d0a993006277867b0c9e1a62560c6c51582186a5ffc2eb05ce055406b4bfd87a603d41884bfb938a0e444eb4a7394e600cc3064bf9897a14225fbc32317eb0b0c5f9c3bd05fd2fc63178b8497df222c2888bed90d21afa533c5eb14cd2d3e0ea860a90cf224c4338b4e966b2cd423e4b1d80862c725f5c2a90d161ad253cc5590a5d297e2188a5f14f12f9e0e48be717452fa60b88552951b2d3c5468b8c85af0b5c10a4aed88be1afc57686168e6f220c39b4a5f94be21b25f3c7f305b12f9635f8a8d0a75214601780330a651cf6441885081db0204076873d10a61d52417c88b105d2f8e331829d0d412f8615e82d897bf198c2fe4bdd8de61b525edc29f0d412efe2f18bbe906321ec4184bd98dee1b625ebc70116591ff643d87fc8f871f843e14bd583c208a25e9c5e30cbe2c025e8ca6310352ace5598838979f218442f4bcd8c462cf25e5c45f167d2f263268b7c85fb0bf430e473b8e7602025e3c0e516ad2f1622f883f8a76206c430883f0c2d20a64158828978729bc3234bc181b60c025dfc65f0bf52ef6325860a97770d442064bb98a2e2e325dbc8910f6e0b625dac89310b12ece068812e97630d5c096482f905e29fa5d7c67b0bd6185a5d6c2bb05b12eae22a8b86975302c45d24ba781f22a721b7c36f01a20dc25d2c4230a612e8e0e48a7e9743159c3cd487990f21b0a5cfc1ef0c312e760f786bf0c322bb657688688f7b21ec3de483d90f620f25cdc0f902592e661c58380972f207441587c0972b2d3c17f886911161eea391c72310ce1afa546c817111621a243cca8d10f12e4e14f821697230d043644b8f8ebe21d25c6c0e50a792e2e29e8b37966e20725c4c29f0d352e1e33c8616970b0d8436b4b8382fe1732419c8330bf92e063658a6d0bf92dfe2878a3696fb))) (q (q (ReplayFast.packedGroup 6 0x9d613a81b3047d36160f0860a9b070e8419781c91afd36065c48b3310b534be37183a5074612b46974d7f90621ec42fe8d7d8d760b6269ec16d034112a62548434928334f42fd48219282005c00a88209af70e9c33586e29af317a415f87cc9aef0d2c1874d758ab2152a6b9c5550a5535c641c869a9adf059451d4d6d860209ec1814d6b8a32115c29f4d6981660b0416d4cd38e02334a529c5eb14a5359e00b8019008135962a78d6389ba11ca6b0c56b1569332e04b80911995357e28285e09abb067c1a7812e9ab714446acc8690009355e056802e9aab02c45354d53835a09241204d518362073a5c5c50f17152ef60dd8bbc9a9f09e451d4d4d8e062ad26a5c65f0d3135263d088909a8f17b43ba4d45826e04cc05f4d4385320fa26a0c19f0bb51c661988718979307245e44ac99592149a655c575195534fe2dd85b7194534f652e876c9a7700dc01d890903920852683c0971a0d34e62188b4c9a6f32d40e489429a6b026c04f85e08e4b00f401c853e809b1c940264d338432085413782a49a6314444344d2f89e201a44054d2d866e0012695c561190d34a619b832f13b5349e10383e89a4b0e64691c6670dc53486139827d042d347e12a86e29a3b0cec0c383ec9a3717bc0f586189a331c9c3974d178a1e2b9a259c4ed09661a6268ac4571a11344e2238d118aae14aa687c55b0a5d34362ab852e910715ec4414d0b866a1c62684c5190a75341e04a869e89d7025c27547f18fe211925d8c0f90ace2ec2682c4ef0d3d340e22f8a069a030cd458d8c7714a931ae1c58c6a99ff15bc6644cfd8e9602fa67dc795048133e650e85e5142d33de1c58c4699eb12b42e64cf383fe0c3a150c4ef0d321a7c12882a098630af41ca8c3099e31b1443a8a4b16ed33be0df82dc96370af41ca8b1a949b07bc5264ced8722061c1f547ed924a005400c80170fd933ae0e3866b14fd33a62f6870e99cf012408b4ce588be11fa671c27b04e2085a670c16102b6045a66fc14914d729ac16d4cdd8ae61b6266dc0170fad336600b881c99af1b1c48a4cd58cbe29fc51c86e299a718841be4cd1816214ba667c027004a000408a4ccd91ea23f462b88e0999712044994cc9888e14aa663cbe118ee33160df8a4e998711042954cc194c61db236ec62d0db932fe265853a997b10c423e4acb8bd2179c38545cb8f6a2c9c3d987d30176012421885cb159532ee225860e96f31c8c5bc4cb98ace317265bc5e3150132d60488095043132ce139827d042132c620c87cc995f0af45f34cad88621802655c6270da932a634d8699052e13aa653c50f0a7932961c5818107d5328e00c8015008532860248216993f01242404c9d8cc213b434c4c9b8bde28f264cc4230a4d325e19b8c77857a31da292c2dd0d7214942ff4af195e2222a64aca5d0bfd144e28985150e1131362b38c4c99270c044b94c918a3e1c3a647cc210d8932362ac86d4991707245d4cb3315a617fc5d482dc9913156c643c0f90a9932162f88c838a3a1f32640c1ed03d628f263fc55b0a5531f614f83e898f70d3c63cc0f9062131de1c98c75838a0b6243dc29f10f531ce28f851d026a28f2638c29f0d3d31be4e68351134d31b62f58bc498d70a7c19783e898d30da436f4c6788821082632c51718c71f343ff4c618bd6284a627c88b189e1eb212cc1c7071a0a6c11c825898bf15cc62ec3570db1316e06d831098b304dc5274c578ae6313262ac09701261732629c3570af61b62628ca090b5627fa439c29f10e5313e2f18722989b0da436c42598cb20962625c65910e1131e2638a3a8313062438a877298571b0c6158876989316ac4ca4c2b8bc61f32610cc21067a0ccc4b84c2192ee0cdc4c74bed97da0cac19b898a97db25c4190897291170e2c4454b0d85860bfa585c531083e153a48dc597141d245e2e085c30031244e26a84dd0931243e1de839107d113ae27684eb14ad242e4e289d7077a0e02483cb0b16a9240e06983b105d123fe072854091f723ec4b9834112b123ee196832b12a923de4d88655135d23ce0b681a289b3137426c842091df0114020854e91d725ac600895e91cf165c50548e38cf6191246fc5e30caa17ea46dc5e50bf5230e4618a1b0caa285246bc4ef009211fa469c1730201233e5cb8302919719ec50540578132015a463c8c712e60c944aa48c786760c8c4ac48c38c9e197c50948bb8b2e282245bc9af113e262a459c0fb062122be2cb8820912f006c44b48ab872e197c44f88a7961a1b8a29cc7cd0c3614e418148a392ae0d5c4c5489f83922a1a44cc9af06ae259a44bc0cb11270bac174826303c9222e15e832f03920b62442c56f1107189c36d487b830e0cec1f7487385860ef419181ef05fe1f641f44871838e29fa437c2bb189121b637a8c2a8043234c010486b918621c2430c8bf10dd214e45b886c905722bc435482391b62182410c8c710a5207646b882a900b233c41147f5917620823f6c8ab10391f9e45188048fcb232c3fa47d7914e1fb2047c8b30fcd00fe44f87e4805b00b401f4035913200d2011c0230fad015e016805680a700b40294055805a0152026c0910099012e048804a809f0244027404d806e0132025c0370095013e01b804e803300640474017802e023a00ac015011d0086489802090e3240c010486f91fe0082436c8f70041) (ReplayFast.packedGroup 6 0x394e2f28e52995f0cbc657439d865e0e726b7c0971add37461a68dd0895310542544eb3892e134c24d48538132005c00a801910a52c7604c8b1c9947005c6514eb186ae220a757c2c306053ab616188689d5703ec7144ea98036076c5ff4ea787422eb618d8bac9d4b02cc16e4ea380920cec10c4ea181f20d241894e13868a384a74fcbff1ce2006c7144e9d8c421d9a74dc0e516a53a661cb88a69d2f02ec18f82da9d2b18a47464e9386be0baa748c3970dc53a3e0f0835905cd3a362b98e8b86d61b6a744c013108531a63808c689d0f1bdc62b4e838af618e271ac0f9027136561c48dce9b070e846c18d949c6707ec1874d35803603625b8c3bd16e12cbe1af857101a230f24a9c3eb07de09c4151409992a602645974c3f803606e45ff4a6185760c0a0d5c5e9035617f24a7c5e50c9a20ca4a5ce330a5520be361882f10ed251e71a86c28007000c181493d857630fa017c01d005d093e12782a2927319542f28b550bfa24d61c481bb05cd24b60dc81e4924b0cf436248158cc61caa04fc233046206e4018409b8c96298204cc953102a24b41c8809b129e026404f8c3a923f05141f5409f92a6027c37c894b0c9e251a04dc6f5013d026674189390136026418c833f0666247c492856d176524c61d082bb05b52056498809f9d0624e469a8555127a145c04f809b0bba15ac4a78569126a16a440a4e8582c214f269fc2991a7d3a0e2ce89529d03036c5824e7f89e21a82498c6fd126139f61d18667187532fe2668cbe8e73012419d87389cf716e42ec4e7987221b8a73bc3a307d139d626284cd0d3139ce2f586469ce30bac0568bfe9cdf09441f44227862e089c1884a6d8d8629b42ff4e6d82fa0faa735c6550bf939a628b88149ccf20242794e6581620462731c31d17cd39863e687bb14b533be15f8cee9cbf04bc09680ad0205397627985cc9b2312646c8849a9cb70e444d14e5985661ac272bc62f1cab0d5436b4e538c9a1912714ce290625393e17582e702aa393a728c2eb05ce182c3068155097e393e13380709c9b15642954c918a3a3242725c511146d392628385690bad391e2aa854a9c8b19a45b1418f8e023914204818f00e139163808e438562101a494c929002e005400c882a97e727744e58bf3136d390628387050bc1180601580290c0138fe034884f0cd938f62fb8d7c8fcf247c00b8019002a1f9a45fc2bb117d38ee33d899a96ef2ddc4df4d3f853a295a684c4131a11003e0078d3e9acf003c6b34ca3801e328a042c00f0109020e00780828083003c0204087801e021a021c00f008523be00788ee808b003c0224673801e19ca5ffc00f17fd29d60078a7480e3003c0384e39948e2fe2636c67b18d938de43488769c6b21dc5998dfa9c67108c6fd4e31852608b2717c15108152b7619082bb15b92f561ac8bd49adf13146b74e2d85d20bb41b081e4899314fc264853c90e329fc4388e2c996707b46598618838f071c716c1c1149d38ae1ea834d062938963168e249c533824188480f8176203a713c0fd0621358631786de95931c0c6b046a58d4a1772407c431101e2b22712c5750da9388e22f8e218a2e16ac29d4167826a0f040b34e0f8092383a657c38b195d387e07e83169c3b0af40474e1b875202e41704e19832e103270bc28308192b260e48ac90d762a0270ac1690819384e1ea830e9c23109c2f385fe9c1f116423e4e0d8ad61bd436c4e0b8bc618625a9c51716a5382614682009c0f20e434f4e05853e0e843c64e0396121f6a3eec7dd10b92b7e07c8ade9c030f545684dff8cf61a6a6fec34705d509ee13d826f07d1145616385150f9937ee2f185fa96cb2d943784df9896a17ea6fbc59d104534163cf8ae698eb0a7c682439d873a31d26fac39d05b237ce12683e8849309245274df18ab614c268ccd19009537be3be81ce9bdb0aec18d83c501d60c02662c1c519892c7e3638b1f07d52c6618d83bd163137ae43a875f10fa1f4c22f8ae708f637a62d484e50bad379e0b481029bcb18bc1b645cb8176172a3dcc1150f720c0a616c1ef08be30b236ec7010db9348e1d38d229bc7038418047cf971e14fa1d6c3ad0e2a1f3a45fc5e317c9214632a8c3a80271f0c18140118bca28da007c0130022003c41188510b3a22fa6f0c36914f9377e5c78b8c87571c543e783aa9bbb0e2461d4ddb83de0cac588cb110d89376633d85eb173932961e08ca49baf309434f414387da050c1f44dd58aca15326e9c397187537460fe83d10629373e1da86e29b9b072c1ce82d89b97145c51b4dc9833e10325c0c1c91701371e2af8dc58e062cb26e1c7790399172e0e485cb05b92b260e48ac89b830a7c0f78d710c312b262188a8105ba1ae45644dbf86d61b626dec29f0421229e45382da9b7704bc0958169034936e62f58be49b6f197c0104db5886610ac5274db38e46221a6d8c5550a5d2df60e58b7c9b5f07bc2f6830301d21c3a6d6c0d105d136ae29f8da997a2186a6d3c45f0092186c6d2c3e708fd0f960f780e508be01245a1881b103e2bec3b087c3042e045c1f283049b4711842318a3c9b4320ec30d4d9f877a362c1804d9d8a7e366e3e688169b33143c05d8ac50a4d365e3ba8d95911a1b8a6c9c5070931364620f84709b1f223441885fa9b1b145c3ba4d8b8f9a1eea6c4c39110e5361e34c8abb0d89)) (q (ReplayFast.packedGroup 6 0x400615586b299e3272c5128989136e277419583bd19e13ffe1de89d485130a2414282689ffb26bc19089989ff7281c4d089b7127a25ba7fcc9b10c9e26ca7fbc64f0cf63812526c32b14993fd64fd850f140d3fce4df80e512b53fc650f89ed140e2fe45114fef81ca3bc27f6cf2505cd0fde1fa83f70bbd33ee37e8cfa9fd70b0c6ec4fe986920baa0b7c17102de02bc0414fe7872e0e444c74cf1939626dc5128cf113113f964d7832d12cd35c614f867b0c9e35c27b0c9c9143a28945108f61133d3f8e320837e9ecb0af47b2418f831e27e27f0cf2505d93f7e7388312999f333c4504b99857a2e627eec08d07bd3b2e765898c9fb70d144494fd98e022ad27ebc54d1fab152c6b380fb08da0112517c1ef14a5289e51389b50636276a513ca27145d3f4e4e7832713512d2e50c8a1f1696288a7e8c8c30dc5123624684bb03cd3f3e036806f076d00ce242841f00653f364ea83a113313f2e4f68a1f140e288c4b78fc7136d3ee64d289a3136225cc1c88fb8985b26144f489b312d630b45014fc9944227ac50e89b5140a25b47e3c0e50a813f1614f89d49f87230c50c8a1f0c9a288a7e0cf1f0d893efe1ee83db002d2d3650c8b4d14451b4615e86d0969b2d3450f4fbd932a266c5fc89909f770af46ac4fb9853e19ec327878c9f6f04ac096815101b13ed62f586189f6719ec2f58dda9de73bcc4bf4fb19e4a3ebe1a282e69f5b26fc28789bc891f123c242854a9f433e844f94fab8bfe237c4cd81c913053ea61ad8dac9f4f0d841734fa58c3a279c22f8a0091d723ac4b44fa388be27a2630c5e318c13e862d28a0894db17945364f9f88be33027cec2bb1bb13e6e51f82fe9f3301b403783b89f2f072419782149f2b1c1467d4f939566382a7c8c3c7079228ea7c7c6471f1b211c41d4f8b83da3e2634286189abf1c146af4cc18bd633027c3c2a71f0b0f442064f83880e102c1a781a29aab35542994f81896e1082793c0711e4a3c9a7bfc4bb01a93df6044808b0d193dee3128ef89ef30b2c3914f77884614aa7bac55b041d3dce0ee82ee9a3306140c38d18879b059473a80810faa0f327b8c0d11be131660998c5898fb0cf463e4f6d8b863db27b7c11b1dd13db62e08ca29ed7193c7024d81979219346c04f699c0631aa7b3c04908693d961cb8e911ec735241c04f61872e217a7afc5571db93d760fe83169eb70f6c1ee8018922f245c7acc1fd06293d5e299811f0a553d5615382289e5700642368f2a9ea70f7470f4f5187420faa7a7c5e10b6e03527a6cdf3053608627a5c0fb0aa53d261e98b1d068a0f446b3831284c31ad4357826105693d1e3be872e9e8b0e443278f43853e1e327a0c153034121ae00c8015002e21aa79fc0a101dd3cf63448eb69e770e3c2754f398762068a60acd6701f607fc60a8040857308c4117825d05713b0e1a38ec29e6f01c4224852a81af2ffc06b806b03c93cd61a0804915c93cce12e809c9e6315b42974f2f83b60baa796c0570259393e0f18e4f0c1d3cae48b85529e530a0c04e47cf8a1e1f3c3614f27819a0ba2792c3b1075e01c2741c78f1d061e6a791c6330ade0d5436d4f21868e393a78fcf1f12ba0c9c4ac4f1f867e0cb44d24f1d92d20cfc4eb4d3d8bc234f42eb4f1b8ade18b45ee4f1997921fcc44f4177832a0f7407a81769e2f0d747064f15853e3472789c1d305cd2dde4d58b7712f93c460ed860e9e1f014c249413f877a04fa786c3b510bd3c2e0fd863c9e130aec4344f07893a295a1b7c2e706de0bb2782c67b14053c0e22f8be49cdf095c7374df384a637ca0c7c593141d026604c818e9c9f02647274e5181323942007c099001d005e04c8016802b026400a40198132006248bc099122d122e04c848a8ce702643394a75813229d2029c09900a5015604c805480e302640384f01839629fc12b82d897370d4c5cd4eff85d6074c0204efd82a636b2735c5e51cd53bee1988d6899b3026400c8cd8903b026440e85c30b82005240ec0990b86170400b891710393be604c81e11b0a183425f8e4e9def2a0c5258b5d1deb1aec1814ef383de26b209fc327027e1b12778cbaf14ca0c02777ce031cf13bb61de813e8d4b152c2a9856501fd1a8e35186a499b7026400c8cda9dd71534774c0ad01fd0b5e16b8aae89cf1174273847e9dcf026400b80150032023a6b0c7490ea12f461b387011ac1150622f8bf917a21502772c01d02013b8e08d8ee182a2068276fc64f13353b76235854a9db70cb44c54ed987ba0f6c3f64bef85862fba76bc1ef03e607321d1c3a3053a0fa267dc19f0bbd06ce3ca872a827f22043908875149621dc3d18b0907220b0c73c8d25161a0e041bf84b5027e193c395827b036633ea76ac3d907ae1fb2769c2c3146d2e1e2f18b869da303542eb4ad183fa2b42767c55f0a953b364c682c313152d7e18d8b5e9d97270c0e48974916f22dc4b94ec9938e197c4e14ced864a0ef46764d67813200546b34e3b9c762672763c5970b3a27c2762c0f70a9933066608bae9d8707f418741a7834a069c0a8805102553b0657e888a9d7f026400b8019002a208a75ec47108a3125c24c84bb08a13aee0dd88129d7301441194eb7851e328a75ac0fd0a99328e04c8ca28b970cd42e54b7d8cb22df20e3c029038d0f9619183e49b4700f46d14c81807632025c0c3371701) (q (ReplayFast.packedGroup 6 0x434e4f9899313ee22ac4bd50cd9b6629127f7c2c31b162fda131c26300e12bc64c289c7142a26744ec8af121f9305e4e18975131a26e46c089c498272664326899a96d70d2c74f47fd88be3fba3ccc31d066a25623c1cc1721a5029e1de80a6808f197c2f18205219a22344478887106220f48658aa90c02204c8558047057a070c0e587750a32146c387870b0f321e0c0fb861b0c32294c22f84cb048224cc4e6873b07824252023c88d1062204c0dd888f179e20f43fe865f0bc6265c4c884ef16d6117c23f82930c36011c609511d851a080a88dc35d17b1446604483d3222f08046bb505f83de417a6d2cda50c2d445680a8892a0d341a45cf50d392f63d0c4e750bf802a434a837c2c3134d2d660dd8b58912f03441b18573112d417e5a180e5065242fc40f4c5d8af23172001c97b135241bc4c9905f00062582889ce9f037639aa888c80709e9443e2278171221b007407f50e1939627b44c489dd21c226da12ec25d04c6102a885c31d133d44261618e88a20f03941948302a20b0af4660510394ca28ba880c3d707b233627b1c2c3072239e41de8f62976b0a643408bb4a1ff078c30750fd93b226cc5fb8984a1f7275c4d88bf7130543e60f08dfc9fbb022c7ee50f78fda214c5878ee69bf312c46fc50f58bc62662879c853077a24a2878c1dd207d43be1a48100a1db137c26d8421010d38e64e389bb137e38e44e248e38bd6238a113cde701ea089a875c8c9128628544e189d5027e26ba6dbc015002e36dc3f250e987ae0f6475f50e7855a10124a7ca231432253c50f50e583de17ac4348da0a1c71a2c1eb86f0a1c3117c86fcbf714ca2d7286ec9bd20de2c344d44b7796ee25f419589aaa1b71fb41cb8ee69cc70b0c1cb8e62a1b32fdc4da4c3998721d6a86bc68b1acd14e643a8a4b10fa298c43b832b03de0b0c29c50d599ca24ca869c01700321f9217dc61b05f61c8a7d6c9bf13763eb457343df8116023434483df0de143464c089d517ee26ba867c365081943367f386e2a197298c5e786811c1609bc34d50c9931a0ce44ad50c784c6097c114419b8aee0d7c066819b18793d5616985fe83f307e47aa50c586422cc2861c15102a60ba2052c0a5017d2b461e88ad09ef315c41074bad8a263de438447f38bfe1fcc5d650c1857a1c8a85fc7c3060942f63dd82fe9e1f17440cf8f0e90430064410452596662b4c29287cca1770d640ee8228a173270415e899699cb025c0488ce5127542de1698526a16b0eec15983590e0a3c942034a3996fa28e46bd50b386ca067c2074b8380d229544058a3b09e62e0a858c093012a0fb266dc01519b542be2618616a15b036c08941ff868a11ac2348f49116607fa48fc8810e420e9448f50ab807a00ec30d4e77853639da854cb33161224e2853c2bb0f9942960e48e6aa147036c08b4e4f80de393a850cf211f9e40fa0afc33d067e2552053c2c317322d7c0af80a7147d3d0e1c88f42a13f03c4020509d819a0bba84dc5ed0c2d026e5698b091d22026c54342fd88be0bf4604509993260c844d4509785862932846c2f910164232847c163211d42561cb82bd06fd424e39d8daf8bde36ba848c3370682255a847c15d022d423623e847f095613d2845c18314ad045619a8114a113298c5294d039a0627b2843c6890d65421634486f0a10711545d75081943e2ebc51143ff8bae0ffc2ec507f86b63c9a66cc01519b13e562b08f94a0fb1cdc3d282a4a0f706fc15f81eb0e8541e61ae8892a0ef276c1d0899ea0eb142c6f3507392fa28044d5907183de3ed2837c97b03de26a2836cfb50c3a117c4f35005a00a272a835c5eb0c3541a65328bf6a0cf26ec4bc89a717ee27322e5c9a113da27ec4c48a191422172c4b750658bd636ca831c34705d1418619589a89fff3ffc4e1505f932607244bd4a2d945a0c9c195897689ab135427086b2a0bb0ad435950018d161bec8004003863a012407280029787193c5e1885ea007400c4c4505b8742217a82cd02b1355049e4ea865513ad049609281271e5d415e33d8b88a0ab2c247e84b7596ea237a829c67b1e8540be81789b49f8f26ec7e389c6985b30b44ce4fc7937e256c4d18fc713892af62f181c9157a222a828c29f17692fde0f78bf6954b1f4c55250319fce40c44c6414f8106053a827c56d041d137626e844ea09b2ab464f504b8c9e1a6a824c0b102253b7e76f899ca08f272c4e085a5137940ee4e289bb2076271a822c7d3193d410e2e9840aa083033c798503f868e0b9a81ec25f077140ee5fc89bea0731d044f1503792d626cc7d18b42a06b17b466342518d3e094434c5033870a0e0413b8240a0630e844dc502f934e26cc4d88e391355053e66c80171dce3afc42989290042008c01f813e829b053c0a6502d937e26ac4e883bd16ed40ae57389a6a05327bc57389dea04f3ed450f502594a6282a717c1551c5d408e05d880ca04327244c38a2113b636244da501f9e8e073280ec9d9077a26ca809d0131351406e0a4880c9f8b3f144c05019858626d280bc2c30f9940560568040a0270ef44e7501186b20baa807c321067225625dfc0151d7e005c3f28bbf004140360ee82e6a0173a444cb5009872e0e12803ca0715ce27b2802c3bd136d3b365538ecc83ff0c44187804103fe359a6f3cd670621225e09788971bce04aa801c1c91341) (ReplayFast.packedGroup 6 0x11540f4861ea40f056c0ac8300847f08fc32451e9a3d227e23c1c78313ed0c96192896ca3bf359c65191dea17b21a485e520589ca2f6a901c87714a148064ad8e97131947fe32d865d0e5d201600c8015002e20128fec977068225728fdc2970e6d300e73a8c030d3147e633d8d869a5f34bc5ed413f917a24dc4de813f135147de7f3898ca19f064c86750d3a1a626f23c1c78313f547d63d18b98907320e45cf4e3183d238c41f64dd581ee3752615c2c3185547ce06190f89eb70f747ad80150085476e4eb85eb23b547c60f48fb4a3df426c51f4653853a194c34d51ed9a0e2a6c34d8699095a34fa8f5c9c5077a26c27ffcfff135d47968f289d6a3d327ac2188a16948327c45208a08a3cf27044d683bd13a547964e68d3913a93ab64e08a0b1d5a26b28f1ca7503be01c2515c32714554786161913ea1df0c3c8778316a3bf1fb43c28cdaa3bb1a0470540ed807203b21dcc407081a3c9413381530771476e4dc90c1131d47664f789f717f2277a8ebc22d046607a418c8b10a3ab045c48e51d38f762982154c35300a20aa269bc9231a6e24828e8cfc110ee2ccc6fd90eb1431403e59f8a18944f289c514899e9ebb0f6c7ae4edba01e3b6c4ab4a9f86ca2a7a537c64514de3f428e7c83d145d4736511899d072e271a8e5ca1f0bca28628e4c99b133a217c4d04b3b93da281c59d8a189c0726ec4e18bcb137d0e8e6928e03074535062b68d409f1b17ac33d864f1f1a2fe28e3c45f01ca2d0c6b58c090d721af428d867f0c36296c1e28a3ea147115423c90a2a38b0abc0ee823283b3076430551bb866646ea8e1c35f1df1470655684809eb30f6c7ac5055a0aa21da67bca111396277467b89a0970328644d08b81131146fe73c89d49ca7288c50f8e531431402e80589c0a37b287450b8655144946ee1d08a6aa37306141f547d994461f644ec51b7865e2552879c3c51b4636aa0d2c1a51dcf05442974dbfa1e63b9a676c0c50a612be62b78af88fb325ac4d98a0d1406271c3ec8cec98eb15cc6df4839907231d28dace890d7a0f928d9c95d13a227344bb8e89134946262b791889543189c55051b19d12117c35c8b429d13117c0f7832901ca3a245ae4f6b9372271c4ba89c513963dac4c640d781ae224a8d7d0c3034946b6380837ca357205c29d4d819b0228628d4c4830bb1469e4cc82bb135d4576892915ca34b0d8c53e48bf88be22fa894c6ff0c5e44a23dcc7e710d61fd43f6892919b6039405d831f00920aec0f787b8a3470994018517386d2067c8b951a18af236fc31c86d49f1b3e343224e9785763a5a8cfca0713da25bc4c483e5136d46767e190531429461e15583d1230d466e466890d128a295a8ccc8c91212250c52b5197808a01042a94c1186ce1c0460842a9855246560fe8230a263270489889d2a267272c89989dc996f32dc50c47658c5e1d928c9c6b70d5e0a1c15a45cb93f625bc2e589a1143226244f686bd101d464632a899aa1fb43f44e3476586d61d928c7c355181d360650f89a113ba288c6c08988a147428c2a94b6b83762daa598c31b1661204607c8810a31b12fc0f3518b8ac6462631986d4808701040218312a30f10342038153034546161b48882a3071bcc5f8518193ba287c4db89890cf63702829c9d5130228648298a12a2ff0b1c38746778ce219da8bdc67b22f545f603581e314e945ee51788391711426e230909a91af117c46b51798786368a8bbc2bb0ee945d614c869a9e9300f401c803b1b553a2e2bd86331d15385e41e87bd057637b43ba85190a36368c38786170cfe1cea6f3c35d0e0635347a4830f0ba2385c6f351698bc645a28b9c5791cbd45c63148ef8a2df18ac77c516d846608bc1418202a2d720f4839516985863c0a8b3c967135e45965c68b9716c130763168c1ca2c7438450351618402457e0f08e709eb30d4c7ac4c0d86ce3032893c62f224d142635a85090d611b761b4857b0db91fd600a8019002e1fd28aec33112b1456e1b58c0ea2b319ec4fa51578c6639528aaca610c2614fa8a9c2ad03be3ae28a8c84b0ed9453e2bb81950bb531062bb850718813e6e33181cb14fd09260148248982b03f460a42279d86089a755c01b1d5534660498d1897070c0407580e91f350926161824890e331545c146018c0221c2654cd07195134be04b8d2e977f00645df448b8af6122a113c35f044d21be300886e9e1f174c787507d812a41f268cc0251a313bde0f78ef6a28f17bc8a34db7803236da7c5c5eb1f153a6615e8e9896bf0aec5af50bb855a42ea83dc5ef20f5402615e900882ef16fc0bb4f87869a3e1a8a6c5b91a5533be19b8ceea24b0f8489250e38df6438a513c2cd144d452e52a872b1476451c3844eb986ca3ae28a4c093012a0fba8a3c68103e218628a2c67f1475450e34281f51f6945060519032a27f31843e6513d93de273c4b08b61135144ee08f8e28a2731adc62182b6a26f0b6c86087ac8e330e2c86087ad0e3144d672881e1046608bc1538202a26726dc5fb8988a26326b45fb897ea25f078481f4e5183b63942896cb5d12a944ae1b486d6a25315e4893c36b0dbd449688f832512ad3a4e0f08e92a247430444347d98fb22d82124ce79110e2aa41c883bd1ec60dfc0518248a2430d2c36b4b6185860c945b0480f866a203a82fc45f20bd447e18d831f12b9))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0e8d8911b0fda005c00a8019008600840168d670fca1c0c46b8cdb15ea07244949173063a07bc3f3849917922012381c019002e00543f2911b159a46c443585170fda010c0168d6719461fd431c845f15460d9c71587e71c1a24a45a18861102e10c46cc403180621b4c8d8886b002e006400a9195104215ac430850f0aea1fd42bc87e7008600846b38ca311de24a422f8c9b168500c600b8019002a4654410856b10c215d42bc87031ace328c56d91b10032005c00a802d19462bdc3dc850d06ce00c28cac019002e00542e388232257006400b8015115d326e40d8a6317f2201256dc35111df0f5418a404380861fd478d801700320054022802d00861fd464d912a87cb46d435c83e48087006400b80151046005400b8019235e010c85f862117ba15ac4574043802a005c00c91af11de21ac22f851700861bcc49485f50bc62b6c3eb8c7523061f9c3f68b430576366a56dc015002e00648d788ef10d6117c28b804315b6214c494802d040a46d45ae87e71076225c3e68e1d0fd937de6fb886095b7005c00c80150e02470c56d886b191a465256dc01700320054022802d15b61fd464d8f1b225720842c9886095b7470c3b387ed008624a46518019002e00540168adb19b61c045cb912b0fcd470e6518019002e00540168adb19b6010c49481ef0c5a18843fa87e50bc646c4435845f0a2e2b1c6d5884101ca1e7c3f38e2322e620828d8c019002e005447791949d8316744304adb8c5e2b6a5cbc1ef063a0aec07291b1172e2982246c56f0919010e00c8017002a3b041a880429d83359c6518a8b0fda005c00c801510a646bc477886b23861bfc2b58e570daa336c31087e50bc6006400b80151c3a023c28b8ec0a387005400b8019235e23bc4358d6719462a2c3f688211c3a3c6c40287f50bd6145c2d58f0291df156447751af802e006400a91959b26218264dc5751935364e00c8017002a37da64dc62d1b2517c628c85f10f9929ee0b98a7b020129a60748a690c3a186c3408c9aa2db12ec2ee4bf397e6272c16189b69ddf0d8c5d88c7902d646ba487ceef121d30a61aa8c28a26b127c341864491af1c0c2ba8c0c89ef13dc46b50e78ae6083a85dc23b06fd40360dc80d69fdb274c4d6896516c227027c0c40313f9035e44980ad01ad396e4d28e5b136d3dce28b851113dd23de47b89b69dff2c347f983049d7b16742938eb993da10c450c4d9193ba16744e74d658c5e2afa676c5b90bad32b640c847301163ba25acc1ef08ba19fc30e4b2f8cf6287a40ac8151dd12c960b98ee8922f403403848198ab2359453b4815811605cc2398d748d4b15cc67645498cc2205227bc7f90ebe388a268c1e300e112de0e4865f1afd129622c845d1479126615d882d106e292c09887b714c2085408482dc891b1c0459244698e5e407c3f5800b0869119e374891688a30c8415d8e4a884317cc3e642278b2e288a0fcc43116662b14656819996b2149a0c9c1730b8900c6118822f055a00c207bc59313f503ce31591c281e30fc41744033806615c42bb9228806700cc028836502560344551922880833b1c4fd4033844e488c07881930c563de407b80f30c620d9402886750332010422881d3006607e46b382898b82152a0ccd2230332064c07c8f7901e218ac028801f08d2108424984391e4a01c40ee90bb0512080a0ccc365019a066461e4421891a108425b84d10949089e0c980f701e6488c1b28051044e114423484931f02119a24bca2114a62872233d22306ca119c61e81991ee5119e1b280cd0236439a228c04103a607e46b3846b092613dc7f64227832603dc07c80f306ca0144113811b033211446b38f73087201040e981f888a3023477f801f0872080c85d8070844f064c7bc80f10c5600cc07c80f701e6488c1b28051187a03348738439202a074c0fc8d670b821a920c9c365032603d422880cd0236119c11384fb0a02359c1e890e6844f488c078819308ce33ec1ea85bd044d119e7bc80f10c664882228cf7901e218cc91180db06ca114461e41939ef203c4319922301b60d9402881931cbe11460cf921e8807165c503419381e2488c1b28193187a03340b890e702e618cc91085010bb103c6911836500a203c404580f701ea064c89a8b2f0806007c75e440381e2488c1b28193187a0144066808b01ee364407a916d03ba01c42808b2f245103c6911836500a2114461e8499092e359c235891308ce137c90a801b01e2080c118840307f21bc224bd22309320d9402882a71d7208c40e981fd242203cc2348549232d1146911836500a2034406180cd0236114480a9219092e119c2348d6702060a9c8ca4451803e074c7288819002e48542358450a433405421c8f2500e20ab490c50e79e4a439c03852299d8e489e4fd92258b262842031c6fb00c5488e2b285710aee15ec910c0db243f4874361818ea43b21d43af8ec72437281c5a98a10a433485c1188405061a080a90bc08d01120a9c1188b1d080912661b28051187a126424b819909763dce7928f7300e14846101808d0112484290ac0410206484e0e981fb045d4846238801d0205347614a83bf1a393a9619c82c11d49483e5998e6b03862df458485e516aa37e416883a90f9a3244397520d89ae13842ef4efd86ba240a097c0d306c615cc77e812ea417272474c899ea413) (ReplayFast.packedGroup 6 0x6400a8823002e006400a8ec11d7e00c466c86c311021c8443a875f10ee008466d8019002e005401f8023006a359c651808f009a20ac8958ad910d6145c54785a10b4608b4429833d072208bc87783bb1eb60fa41f58e7706920a5439587e702fa1cda117c019002a005c0478853072200c466c802119b60cf43d18ad3161200fc01180350fda43dc70e84ab18ee06fc43487cd0f2a17b462c9032845b168c2d08019002a005c047803119b21b0c43b8ad30042336c01f8023006a359c651802d027223bc3f690db069e387463b8a8714d61f9c3e6872f037e02cc674404d8032005400b808f00623364361802119b600fc01180351ace01343da886a809b0cac43a8a4b03de2c341e383c905861d7c54790930a71011643a8a4b03de0cac43e8a630c321aec18182ff02c217b430e8d1b0ebe2bec17e80e501d2368c384804d19c500b618c832b11de20aa010c02d0c0e11a401088530032005c00a8e1d0062336436388810e4221dc5698df50f460b341028035008a145c04790f707162e643e682db01461c1a022c4690062336401686c711021c8400b8019002a364c43086070042214c0228d6710d62b6454e88210fce061c7a88822829f2cdc5ab402d802e006400a8273217e1f5c010803119b21b0c0168625029d00b6440872110ea292c3eb892904e642fc3f681e108d2005c00c80151b262184303802110a600fc01680231ace328c117822d06be0a4c3f383ed030e05f44108ad910d6039416381f506091f5e10291de88d3008442982050062336400c8017002a0c9c199846884e7181c0108853040a00c466c8019002e005475f86c30fae09cc193846884e7005c00c80151d7e0084429803119b21b0c43b8b0904e639e404742738042214c303803119b23afc361891f002a005c00c88810e4221f45318205007e008c3348e6f0cbe29543d385e304e60e44047427387d20a8c13d82730c311f5e440872110ee2b4c584803f004600d41998e1d1bea0e84521891f0b420b6471e872f0f73070c64887cc8c0f006400b80151d7e3b0475f860710d6005c00c80151ace1ed656c88ae8c0f006400b80151046145c1dd802110a608140188cd90032005c00a80351ace328c361887716122b4c0478dbf072239e418a878523be0c641a990f71c3a1f9c12a87cd1ad21c1a255c03f004638741d08a430b46168416c82550e550b1e3af8a4b14b6039435e82c7058a368c29f42e583c24042010c021232a2082010c019002e005401082e510d511a68ef882a85cb16e48cb40218062336400c8017002a00fc0168023006a359c6518e2b1252145c172802108d21fb470e83210d9221dc43e887515a61f345318a4b0ebe17b42f784ab092a06ec3fa86070fce03945c68ea50a7e35b42da8da28c0f15dc55144ab8032005c00a82e508d21fb470e8517006233646b38ca31c5624a419086c910ee1f3425585e30fc912ae17284690fda00c466c8d67194638ac4948321002e005400c80210d9221dc70e85170f9a00c466c83210d9221d43af8a4b10fa298c28b8019002e005401f802d004600d465185ed092a1fd4315822f06ca1f9c0729154892b2a3c28b8ae708be2d5c2da8a6888d3005c00a80190042145c6b38ca31c5624a4102803119b200fc0168023006a0b341ac8ebf0d8621f443a8a630ebe12541498607045e2a3c234862b0fea2b9c22f8b570b6a29a42f682fa88d33afc0188cd9002e005400c80210d8621f45e7887716122ccc01f80230fca36dc31a8bbf10261b8c35084750956052c2ce825308d1181e0188cd90d8621dc5998017003200540dd81e110261f9224ac0150032005c75f803119b21b0c43b8b3306b200b46518bd504523aec3f242e58a2e359c6518e2b12521bf40188cd90032005c00a802d0566125431887f508be181c3f6835904520b943f3832d166e2d0a172c359033e42cc17281288c0f125400c8017002a18943f285e30062336428b8d67194638ac4948e1d064228da24ac2b30a2e359c6518e2b12521bf40188cd9002e006400a8045005a08c4116835906ca1fb43f380e5092a0f0c3fa44958a0e125435b860723450f0e5ab8b8f14a1010e1598631180d00c68ca88210032005c00a80310ad637da018d19510421bd40188019002e00541e187d700861fb41b086d88087006400b8015005a359c16680430fce0dac63a8fb68087006400b80151c3a214c8d8886b0086008419886d90daa0d5431989290fea36fc3fe8804878746c44358517232a208437a803110a6005c00a8019008600846b38ca3078620ac545808f0fda0af438190bf19561fd422f8cc110091cfe09a817d078216d407191f50e7d1e4615e8517026e037c0598d690e621ed2381c2bd189d0f0e00b80150032010c01091b110d600c4429829f232a208437a8323078603943f3879b0fda1c0c5fb808e8e0746c443580eb03de005c00a80190086008437a803f004600d43df87c115f6298c3cf8211151e072485f8cab0fea117c5ae85ed14d10f0e0f7803110a60c8c00b80150032010c01091b110d60a7c28b803f00460f0c3cf853f0a7a16d438187bf14c6294c402470386060c1416382c522f10f0e0f783230f221f041088303060a06bc35d82c7078643ca018d195104200c488d8acd0fda46c443587030c4e18a46a68de10fea336c4948b970fcd)) (q (ReplayFast.packedGroup 6 0x334046808b1d523cac09c8e2903c20b9c754808321f2031c7e783b70896393a066c82b01f23a841ea83dd07b63cac58e8f6d0a9a15442b380cd040247cc04140cd83b63cbc7288f0b05ce03343398fcf1975154623585650aa13d3e4348a1a83ab0754114822b0c5601522ecc4e502f217625b6cdb102a23d3a3eec7dd16d903ae2da80eb194d40ae50885ab140d3ede2d584ef0b9a165c7994fa3844e25aa799ca1113ba061c4b74f298dee2ad277bd19f13b93bbe2cb89e29d5740ac29e8ae701ca257a6c4cd891405231e463895d12ee0ca44d24d899b1226aa72ec9c1135a274c4b2916513f9362650389bf12fa36244e84daf93a225744bb89a520be273267ac59713e122ce4598e330105301e3ee8d0687fb394460382e8850715342a9855d089d086e0cf85770bb102b667a8f25075e0c3c09c83fd05063ca45f38e3304361bc48b68f7d1d6e43b405682ea99eb0c3c203828305ce086c7994bb399ea397257bc32b10fa21d40228a6314961d7c77b8b5d01d61ae435d8daf197e09fc39d4227844e2bc64fb859d1445225e2ce89f684c703e41ab80571d563bbc7db422790c21bd48bc8c75130a3a1c57889b321ce267415d8573044e27a450d85eb04c611cc1bb8a030d4b16e42a5437788be145c8724263930a27644d985bd138e437c22a8fa30a96280a081c0d106c6015c097810306ee225c2248dad04c60baa081caf706c615cc5d981690d4a3dc408151798ae614aa8b9c0d11fd12bc662f8af11445459e2b986daa2bb0aec2f1831d1915089e113857b06d22f62113ce8b044d2bc637a9154844f089c1ab8a7d10c1089e2bd8227141a4694388862715e145660678534a2ab165c506512b8fde1664034512581a236ea88fc1850b993e167c2895913160cc44d25119935a16ac4d54bb794860e848ae8bb6a22f3a2c8d050f792e237644cd50f38c422f7225bc32f148a0e8425b888ca1df25bc4fd880f13d9436e0cb85bb0bb542fe81e90af89ae175a84ed03d02d6176a828c99d23ee25c48288998a127424c4ae91b712ad424e8498335066225da849c98f067625c2407c9a11312203c50c503d8bb629ec0d05011889e3efe26985d69bcb1b546f286d89b7f26746df89989f3b2834505899712fe3e744d64f4f9e9e176a7c2d125223e263a783c5931379127e24f8f069edf0af43bb4da988be36a45734d939d122652469c311061e364c4694f5b82020a3c6c94f519f7e3d6a7a0c3bd16a13cee2bc879a9e5b14444f94ed18a2225ea760c517135511de3df8a6315f61eec59985e303de2d740e48f9708ee2aba75dc9ff137e26544e8870312f939de4f28991137625e438189cc917f26fc28b88be807f27fc28b803e9c7314444c940af815e020a45fc98d137e270c4e089bb0b5622fa715c9a3240226f270ec99512fa32bc4e84df787b2102a6f1c28f05061ac26dfc9911a72264a53dc06d1da1103e0cf8705081d1aae04491868cef188c33b41e587aa0c3c0f28be70de21a2475b8197081a1aac2ee41e587aa04e415590e319d233cc20385b90ba617440a9900114f619cc0f28e709b6f0aac6ccc3d7081904a6094897f0b2e262262dcc5b16a5359e4c18655130104a64b88c2106322fb419c86fd12aa067c09483d5081a353620483d504be3ca4187412992aa067c6748d4d00460f4c07a8409062a359c2bb856d00ae04a40aa80d91b27006c1004d67833e39047964d4d833e13fc2de85dc99d30aac7c24cdb833e15dc2f04cd98bde1f340da861a806300c44b04cab877e0f041c68f3a99470d7c84e4c9b847a3162641c6291709233e0728e9b065207bc4674c4f88aa437a140c1ed052a0a02603c0c701052f9e2de8be6850b061c2c285cc813b1024207828501392fa62d5916497cf16fc0114bd58ad62a22060c117023202840604bbf82d605a418b4bab8cfe42bc34c4b9b8e1610a452a4b9594ca2e7a5c7c39717cd2d461618b94967b0b0c4e54b37819e14ba57bc57306c6034409540c98192020a56dc34b1c5202240b891168d9b159c36985591d521b3474f911903c62b341ea8d771e521032566d0c303452a8e2f68c82953f0f641eb802294d338e44e443f187e23d02494c1690bb1247e305860903c61124038482781a614ba0f2c26503c91a76413869c922f05cc72f417593660cb44b5408582ea2fa2041c0830109021e1ac89031e4a245a042c087010a008a477c19f0aee2a7a46bc3690ace1b7a457c59d13f10536204840d029a40f2435c6f706f921861138a0c90a726fc16189aa90570d2463c48238a5614bc22180d300e120862b48cc88ffb0b0c34c869b09d230947c88de314751fd62aa86f915b216e42ed81691edd1fb637c85b90de11f9e37c85550b72152c5d586f08fcb11cc29547d78a0e33b23dad0c303411e5e2a685df02d2008a303c0db15b112fe4ee84ab8b2e274a234c0db0a99069e0288c8701f22e6c0b681a687c7170c2e08022875b00e401d8a6111d90bf61b283e2858f18a456142738f2e1c2c09b903284af18ac59e422f8a2e2bb2116c98306aa26c20a3c69307dd023e1ee8022809b45644fb403f93fe27548b389c2806b12fc29540318862257a016c2c316a100864d88d39135d006616e82d9028e095c1d640178092423200ac02119b600c466c8d670032005c6518015067a00b44294023802e) (q (ReplayFast.packedGroup 6 0x8340468689040238441858a1101a203da106ceb71d7e1bc46db90010ba6064a104c92d05dd081e4f68a0708be286475c820d1676081c1048b35196d083641d884116662004557820d08f9075e04c83191f860df44c489dd067a0c8c19791bd11ee268460e805703ae1bcc6ddcf3b24510df604c83191f86359c1be89d5067a0c8c19791bd11ee390c60e805703ae16744f94b698de63f0a1becd6701320c647e1865513ae0cf4191832f237a23dc7218c1d00ae16744fa81d781a215cc62f812f0dfe36ea04ccb691ace386c19d81271c5623dc5b48e1b1ace0cd47218341237a0c647e1870106fa3f643168c6107aa35dc58281e901b602644968f6b1d3e19542ac8a011e0e279a04cc06f075e02640eb4f6b96d2359c70d8341237a3f0c19a8e2b11ee1c041be862d13ca0c6472183d5160a036c6bb81e918c23f644968e9f0ab23c1c4ff4e43a32226625b4ce2b11ee26244b7833b13ba0f5472141d78e0201bc1d782b11f622da40eb8acd1c522b2406b4e4392de262419d89dd1f860d048de8701066a268418c8f6b075e390a7b5ce2b11ee26244b78341237a0cd44d08b0501b635dc0f48fc30676277438091210c5a27b417a8319239624b47388559140e3c1e22f8ecb8a2e36aa715ce2b13120ca44b74e2b9ace0ca470dc9690caa259a708cbe70de10046161832b00212b8637e8ae09bef065c6fb4c69a0022f9a0d7c1af03990b462f18b3316121f3440982d10dc52f4e0cf870505f929f61a5830f151605c477248b182e2040224cc4bb1b8103ee07d8bd2878b3e2c60042638ace098a07dc0fb078a25d424c88b115920d4466989c1110a271c53e895b18d215647944c699c3626ea458c8b10dea0f1407d8499116215ac54489c705ea3842544c621151122fe31086f32241126645f89c7078a25d463489b913460c8c24c81ef01f633fc4dd810312b601245c98789150628bc4e24c6989320d7470680fb09320d7444289bb1d0e256c45f89c7078a25d44e08c690ab2386e27b89be98d3446c24cc49918d23a1c45f83c5138e38464e2867b1ed531a607d8aa113760f144ba89a3131a0c7445f89c703de256c5cb89bf0ab214ac40c80db138a440c53048bf93460f144ba80fb0c421bcc78d8bdd191a22fc4dd8573137e26345cb895a917f03ec31083c512ea268c6468aa1137e26ec081895b07ca1d9c4dc47938ae631a21e2c0fb0c521e4c4e0856b0e2103ee5e980fb078a0d5470688b08dbf1bcc72b43c581f62f4c4d183c50de6460c78d862f20be323445f43c5878a126637a88b0878b12644dc80fb17a6270c36f8559078a1b641b0898c8dbf2f4c07d91891376268c36f89bf1fe6145c22f853f1036298c81d449981f62f4c37b8e8718220d9c8c48bd91c1a15644e089bf0b563f1a07dcbd3138625d43c989c10ad638444ad89cb01f626e45648dc5093103ee4e18bd30f26270470889cb12b6383437a897507c2271407d8655138e360c78d898d13760d2c4d183e5137e16e46ba83df08e63932708cbd30f26270437a856b1386178c74391a518be26e44c68ecb1346272c8188f770fe512664e289a3131a3b2c32a81ef09322e8a60bc4ff08e5293e2f18b331c8a38445274c0188be145c3fd88170a7e2a3c071908c949f2ccc5698ceb1c3635a452740fb9372271433d89c30c9a25d460b80fb0696268a5e9c9bd0b3a272a53ece871e0d1b7e36f88b193821e4e2cb89ca8dbf0dac53e44b78d76184c18143c5859a271c2fa89cb1d920e8452284b7176a2234447889112ea20c43d8883d179e1c845e986df13823a2c7cd83a1059a22c449588f112b63c1c1988c471ad23c8c4d18ecd078a30cc07f8f6d14751b7e31986f50aea1b7c3c9918906aa38aa5e9c5f513963b244e38a45111a20c46fd8423111e2f3c4dd8bd3137a30044e0856b0a5530064e58c01138914960e185251af145b60cf834f081945863188beaa29717ac72589bc801f3a8469581fd001d44d62cb89c0891f158c3a78ae30b721bd4767848f091214c42ef81691dd13ce615986fb07aa04e4876871702d23ce267dc3d507b215542ef83f719f63bac07850ed87aa0d3420350bb8aaa176a2b2cc61146d069e1a98565034d149635c86bd0a49417e4e58bdd0ad6112a7b6cacb0bfa17ec0e18b9a9a933a446a4909499b71bf466d4f5185861c3c385873b1f2242ea7a5c57119913cbe2b6852f1b8f330c0624dc181aa134c2db854a9b1316144714cbb8bc636a260aca1109de288a5ffd0ab22952ede1668bb69757178c8eb4b1d8bc64602436c3e11b111b366e386cc89330ca424c40ff8bc62eaa07dc5e31b81032e2f591348107032c04140d981f6020a062c0c50105030e0618082803b007406c401b803603fa080c01b02011e0e4de804d0f05031e06385b92451031e0f480cd018e2ffc74f81bb163a0c4407e8eb70de2305443686f9245121b60668cbb1e5e22bc4368ec69b7b0cec6de4f2f944a21b49144cbb99761bf49144c15818e2c741888c150aba48a2754ca1f14a6288a58ec3dd16392ffe0f081fd1ce23d4418840c7819a3aa404680c708d63d2c7978bfe818f02340668ea922c2031a797c1e1040132ee361887d15f63c2c65d8a231312277439c89ec99773644727815f04223cd465d4f0b92c216744b74e4f8b3a25ea65dc29f13d1112e2ce89bc818f) (ReplayFast.packedGroup 6 0x230c04c820d0c62141c37c8beb17ce36821d2c0150d89030e02892130a0e15dc620849b083e030c84f812a830716dc7af41518b763ad204cc151013246f416b812718c219a44618597023e1be426788350d86117c43e887518c61f4c531875f19ca1d0454c827d16ae2b9c59d867905f602a42da86f1023603b41dd83a503060cfc58f44cf8b2e047c0a88099237a3184267810518c616e446186f905ae32dc161859d11ee0b3c2aa8ad90a5e176c07e8ee0899f165c08f8151013246f416b81271c36453447b8a3310ee478465b4151899e054428882cf0aaa108213ec61b04fa185a267c5171069054646181510a22165c167811f0fea14ba0a8c1510a220b3a0a8c6e10d7a02648de82d7024e19a446181510d8a21dc43a87a3196e168c2c185970b0e162408f83810b721be41dd83bf0782152c2eb87ed023611542728679099d079e1a48dac82a302648de847505ae049c19f83331c36390c643892d1ee1026623a82d71186026441a81e702a2169c3b28511059e15643798de48ecb23dc72182d7024e0e8470d8c6115fa1d9416745a7813220d42d38559065d169e4618d650b4d1d962cb8a791c9a047c6568819164a3b3a2d3cd6703ce23dc16b8127013220d463080fb21be165c22a86a5023d08260e3821482a3026441a88c30ace054472186f30f3505460a88099106a082421184311c9a0b3a104c2d7024e0e840a88099106a079c47b8c6111861fcc0e487651acd079e04c883508ea169c10481e7190e24b66b18a3483cf0b5c2d38099106a11d410488c3125a047c37f8a4f03ce16e43d74a4f80da141469e47af9aea107c80845a7813220d42ac855f1d8d0826295832e8133026447b845f05ae049c63088c30a2e165c08f86ff0412359c5ae83e51076386c3e682bb1e76390a104c597023e145c04c88f708be318446191291c362d0c40b9183214e390a04cc4210132390c46186ff05ea15ac19740998132230c5eb8e5681333184461868f1ace005404c803b03da07ac1048e1b0092169c4a185970a2e30043e682bd01f5169e02482d7024e0e8422f8c610f5e230c325865503922514527878b0ff620ec10c847f0e820a4c27286790de61aca262c6f318bd0266166845f18c2186c41d8b3316d22f5c04c8e1b18be054416784311f55026600a8d6708be318430d8843026234ec1668d371082200459382d7024e19a4461868f0092369c7cb908f042e131450982950132169c00b4bd78de6230a5b4c0151ace117c630861b108604c469d82cd1a6e21043cf883b15a60b5c09383a10f5e19a46d48d150d7a146c16c82db029233123c9c70118be1e4c317810296cf15645eb42d796ce0cbc21086c105ae46f25b3c6c1237a3a1c19746c18842230c32586c116ce141c6344b678d82083436188750ebe2cee2d485b916ce20d2360c8c30e0a318432590e31c560834361887d14c61b0459a8023153e065c37886790b3a1d0416790bb10691b0671586c11c360834361887d14c62bec46190e30e0a318414982b31ace0054024821703d207bc47b83d50de22da418b8679004603f459d4e2b91861c146d0ce49065d34d601181970bb91b062ce82cf11861c146a0819f11861c14360864b17ce0aac1eb82fd20021a2c283863b0d612cd627f8b3499bb0d6415983d515a22b84708830f032e3cf2574cae90f7d0b5e461856b17a2359c56488f706fa07bc00a8e1b1e363c5c1068e43009207247bb82d695fb0aec57e8e96996f271432a89c28cd319a432d8a1296d31a244614b3b8e8220d259ac6fb210d2bae0438ad1069a2bac71980fd01b2008c236843f094524b62e384218b2e047a1bec32f118615ac5e88d67159223dc0a88e1b1e2e3c6c721820d172e27fc2dc8ecf0a5632b453c41518d82230c4968209196e0542104c357084105466b391bd118623dc0f78151040f3c6c1974151a37a24b45098b3515a6054418c836906ae0d8c7e68e43234e0b6c43480b10a5e3cb20a8cb35237a24b450988c3040e3cb4434820913fe05441be8d65234d0546103892d118603e43b280571c522ec409581511a6a2da45d04b35a37a2cd459d4cb78de6449a59dc42123792cd63dd836906d60d5c86880fa84130834630845f1b4231842ce82cf040e0d5c1b18208925b15e42b98fa08843081c197437da37a081c7968c611ace230c47b81ef0de61b642bc85670af6314441a8da9041908268d387cc840f230c3798cdc83af0b14210411f966a282208dc099142619ac8cd40998cba19548cc40158132081c6b3811f237a0cac47b81d706fa0c642858fc30df60f5409c830f04120ebc496811b19d200543448e1122e63b1a59ac6551415046e09c811b1fd10826204840702360ac41044aaf8aee390241aca010caa27fa08fc37d040e075c04c83191f861b7408f8103065d0c2e16180fa823f3f6441a8139023e0c2c1ea8d76906b44ec83c437d840e02640eb8fc31ace390c19b91bd0e020c6466e832f8b3a0b3e4fa865513e508364f3865513c9081e0eb809906323f0c8e58a191312081c4d09003066e46f436e870113da33744fd8eb9150220d452e8ad7189a27ec7fa8527059e1db2103c98903ae02647e1820d11ee0cac8de86dd02061c044fd8ba1040d08360eb8fc30df60832177c3d107a6008a106cfc3063202640eb864b07aa04e4285830f1056)))) (q (q (ReplayFast.packedGroup 6 0x260418c82f5135e46944b38dc513aa38944f281ef07ca27fc13880fb1e5a0b0c85e8a12807f1bd401086d906c2260417a89af1b8a00fc378867901f631845ca90d0807f1bd401082f5234a37142d485b9007d00862af80210989058e15e8718804319a401083db07ba008c5f386f507aa03ec2af856b1ee615d42bc85c702c6143434784ff0d12098431086d30e4e3c2c2ce89f513be24dc47e89f312f60cbc3f988c31666444a393c9fb13da25bc40786dd8f6a1772286c0fb1ee61e0c2ce89dd13da25bc50f8a231fe2262422f910510860a7c4d0813116d63a8a183c96b122227a450d832f1309058e7b9918f06aa1b7c0b1883b1fe207e62ce86e082c73f0c63080fb166644fc15e81f902c627ec75c8b4a83f327dc4f48a1503f226720b1cb09166639e48f289ce804303ec33483bb0abe15ac2ba85790dea00840b187bb102e1b741838c830a1a3fec2ce913c860f3dcc3d780fb05863dcc52c88c706521e6474e8fa312be29ec4b741638ad61b7401080fb0cd20eec2af856b1ee615d42bc86f500970b0c3e685eb15ea25a440f80e50f860c0402583290a1a260a025cb61127a36bc641898e8043157c07d856b1ee615d42bc802113ca26bc4b3845f05862d0c89f8816804315ac36e85c70abe15ac2bc85750cd20eec07d802100963dcc8f0404b8d1e3dcc3dd87fb102e20ec57a804b12be269c5b082c3139a296c608832912f1012e3928eab0bc6117c29f827d21aa2a640b1873b211a1c9c36e845f058643945a1804a8043157c2bc85750ad63dcc07d87650bc61fd401082c30f9a03ec2af856b0af215d47b987650fea00841618eab0bc619a41dd87bb0ff620ec86a8a990fbe22e44ef895f0b6a03943bb8d9d060e2b5c2308a3f016a3af23efcbf915e900862f189a9134e2564218845f0a7e00843fd883b08f611f45e581090d221f7a010cb3300411fd62f1856b0aea205c40d8b330fa6298c3fa89a9134e10c422f8bcb08f61a442fd47f5902e03ec2af856b1ee6405a3b2c9b30eca178c1618d9a8ecb40dc50146e1a3b227d2334c6690abe15ac7b9857501f61b843b28a4f0fea0af451a845f19821bfa57eca3514f729ec7cf8af48f331e644ab83291315293e3b286e101f619a42af856b1ee615d42bc8a4f14f62bd4578883b17f228d257ac9e712d22f1c4d84af190d22b2616186a894f7205c40d8a630dfe2fe48378868949f1d94370868f0ad615e437a8d7722420d2c5828e71043e06e456d8201011a0a3c3788de7125b16743c147658dc21a3c07d86690abe15ac7b985751fe2287c4f6883b108221a422f879f057a0b0c29f89a11d0226da370c6e10ad62bc2370c56b0dc2287c37fc59d13e91b8607d86690abe15ac7b985750af21bd42e385eb0dc20bc437f876506320d2c1a88d9111860af4860838b0f5a1fe416d90d5125a27b44968a358b3a277a496c5eb0eda298c7c587770f3e2a6439287cd08be2b9c1978d9d0b6a028407648c38fea26823b2c6690b8e1bd42af856b0af215d437086ff040a03ec7b987650c421fcc41a8d77160a403474f4835a1de1fd62ce89928fe717ac7a48205059a0af486090ef0f9a20b43fc90a521aa259c3c5c32f13c91d9637a86d68dff15ac36f8e4f13111b862f58f730dc21d943bb86bf0dfe1e7c3e186d30dba1e2c3d7c955178e25e23c5c0fb18222e1489e8d91077a16747fd476581f63b34161918312e51bfe3bb879f1d5616a437886790dae18bc57689788dc317ac07d8f730dba07bc16187770eda1e7c5318eab0b521bc433c8fb48dbb26dc354c59d135119a62af84c58ad627bc2ce84c48b4f07bc7a044c58abe281a247c8531bb226aa217cde1091d108637a86d90e2218e48d08a7b0bb60d9c0d044158aea18cc388420d8222047c56491ad1fb230442ac81278e020d4435583d515ea0c3c46982010de204043548e14822302644d78111074a15ac5e889731e2e383407d8ecd13160c645c74111935e26c408f8099024e083408883a58b2e26b2088c11112e50cbe024832e84e315ac5ee8f1b0dfe2b642dc83df1aea113c8868c0502d21fb435385de822315ac37f8319134a17944ac88ed115a249c5ea862d134e01241d28271082a1d6456c85b901f60f7c72d80db1aea1ebc73c844f16ea14c4447910d085e02c4425825902ae0444065908a882b2ccc2fd83c588463932138c9a503da0a5410b82710f150e9602485c70bca23b4493868f135609c4197c83b078909c6599823f9eee17ea106c1270632269408f895911da22b449389b1135e1a3c04c82050c5e0d844c5820d17aa26b2106c3a10bca061c51c8a43111a223c44888310f6235fc42587210bf63bec0e18c4712a60fbc3d287a704e21e543848f6d082a2c6c11f42078ab21bcc36c41278b2e38344d6411f813213144d7811f0dba269460e810506d625cc1b18d831145047e37984c5135e047c4d285730132449c08189731b06262a08fc70118ad026604c820d1186046c10391bc82370cbc0938421074a21d43af85a30132083433488c30b2e047c28386f90ad2175c6768be7106a09ac547811b059f145c2da80e30a79049e04c820d1c361674167857105ae049c21083a511021c8400a8099041a230c3258597023e141c37c820f1c860e842eb85e117ce05e434583ef05261aca267c3e31ebe375401144218842) (ReplayFast.packedGroup 6 0x15d44ca81b312f909264ee89b71312178c83440a78222000c33c803f00421bd436c8e25082a03ec18c8c610492469417a80a713ba26dc83489888493157c28682bd0af1044608882490e9d044637a802100061d3c08885b91d9e137c7be8420822316e434586890d4e1e5a001c0210dea000c6e291a505ea09c408885b90de23b3c1b683df221e1532104d10d089d044613880030dea008436c83610e220bd410489b70b3a26a40888638841309c400186f500421b641b0831905ea46946e28209007d10768b2896e86fb145c503420981f60b0c2f191b3077a458c1be8391077a178c16181ef14b2169c3dd87bf0a2e2ccc3d18afb13c224ec48089631c8a0e0428e851f009204cc10442718dea00840018dc505ea1c4436c83611c4a4694124803f0632029c138437d92aa25f416bc5171cc109c64c48a23136e44cc0f78a1f21121efa124c6f5004216e476784890bad029e07d80a7203a09041de8fb8848325dc4d289d113ae145c7f540a7814e25dc4d289d103de145c2f18b50814f21b4053811d1366261428b85e30b4d047632f8e78814f0e4444688910f7a1c8487e83e9053e25cc5b9895480070df437a80210db20c643888271098a03ec01f85e3014e37841b3863904821fb408e8141134e26ac4db89b111ee08345fe8002828305044be8a0705ae398a0a0c5e30a2e3dbc3b687230f3e298c3d6814112f2227c4f6414188be2d0c896411d931626444ab8d9312e1029e01f85e306fa0084388827101f6029c4c58991131e0474317897121be115422f86a5132904764c7837d04e2262c37a80fb004246844ab836d0b5216e44ca851722c9029e01f85e306fa1bd401086d906321c4413884c501f60474317911706da16a42dc80a71d82145c501896313a2278449d8901140e14741c5865f148a22344538bb7106202e40e18e450491029e2f180fb0eca029c4d38f031355029e2f1841d0dea008436c8319077a029c4f08e6112bd029e2f186f500421b6418c814108ba117c22c893b11821dd43e68f410f961eec0534141877a0e2c2f18be5127623046608141140d10764e689a512ba1ddc3cf8bc713a10db63788fdd2139047601f837d0dea008436c83190e2209c426280fb0c720db408e841d0b721fb4571854b0776036c22a842f12ee275c87289a4885f44fc3dd9133013232bc649411d8dea008436c83190a22145c21785b90fda2b8c2a583df07760474239853121ba3b444d489cf08ee277a217c9e1205a27444d5847712f910762f1863922c603ec75d87750eda1f343918e770f96297457d8a630f761eb422f8aed0e26391469b90ab150e227c45b827d0386072c4bb83bd1bda2e640998c5914aa109c263841c86fb105401087110c5a1bd436c831904e2131407d803f18c23f0c2ba86690caa262c4d0899d132a43dc1be842f1c7119a64b98985130625f42dc854d0de2036c1dd854b08aa3bc232ac1c9036617f42dc88370de21edc1dd854d0a960b6454380db08aa473450f8ef1136d15d620a80210e2218b437a86d9063203ec01f850d1bc215d47e18c610a2e1c8c3ba876d128220b43c4884914c600ac2fe8d370392400c4aa8973130a260c1cb8e610cf6294c0658791079247ba2bac98b133a145c87b450d9f8631842ba4271898a1bd407d803f0042318438886d9156a0d5413883db0de216a42dc855f0a1a18b47e185758aea15e61be89a08aeb145c2ba8723105a221c2fe8ba3200629144bb457593b21c0c4c2450d81f62ad41aa850d0abf280450386551c39143628b8c61156a1ddc6828e7684e32f9c70883dd0046175c27f8270898b3b3435e803f00421bd42e382f101f60af44cd88e91246268436c8ab518ba19541aa88a312e20df43478e251cee13141ed87ed1c3a20d41978b331eee237a262cbe71c22131476c437d931e38ec82841b3940e280c78c8a00807f008437a803f133206cc286837d0de203ec2dc82bd13fe1b646f08f290a2e0c641b38967135e2604072913f03de474a1bec1b30dea008436c836713023ca44d7803f234e19e450c837d0abd15ae0cb80228abf284c6308b9f1076211c43485870c8914360d9824107ae2f9c1ec802300421bd438886d906ce0fdc138c4fb0c7109061eb83d900462f9c01084ff07ee2f620d9c03f1332008437a89d50366284c07d824107760f6c1ee8be70046286436c8355130209c450a84c589fe175a138cf6920b509064ea803f133206cc07d838b0dea0084120808d1c221a2450a8fc30db20d54829424193aa00fc4cc81b301f60e2c15e86f514260bc448489430042171c12086f10b7228644ff80990db2145c1aa889913023184829919d1c4a1f343c542418cf200fc4cc81b301f60af437a89d500421b6450c8355013226047a18a150d1638940118c6113ca054411789fe83673ffc07d803f036628644cc89d5135e469c464890912860084388862f130243443dd8ad30f462a8c753839d212a2e640d685a118b106ce50c803f13aa3f347ff80fb007e266413889ae82830c6c1d18b510f9a1dd439181f503e61f6c3e5888d0f5a2c641bf8a4305b605041208665036509c618d8a1507462324484894314260264630867b14de35247b184a1093a326a01fc0210dea371417a86d913aa26bc1b08981143200fc50a8a13013245ea01fc03f07761bd401086d906c2)) (q (ReplayFast.packedGroup 6 0x25941ea8c790f6e3e0204dc3971612165c46289050b46148474884b502361e8c56982bd150e0b6c12a87330e5e1e743a5886d0f9a1fcc0d8809b0846111c4f186c510fa1f4c40780bf2066012441a8c58901f1e8c6428643101d21b62c48c91035a402241ac41b08f9203e62c83848feb17d43fa47b995a60e5c15e8333161e38f43dc47fb8a2e21a23dac7b50feb2c2404c8e908fe709547a385f68fbf000c91447cb889244e23dac7b500060af491485970ab227f43dbc5170f9a17ac47347b580061edc310915516120e5c00187b48f6f2b4c58486db06323a445de8a868f6b217c47347af859a1e644b9831f12a91e5e18c8c228237046c4a6878b80061d3e2cb893e82371d3c584811b1d211e0e32f86668e3b24cc38e8ce48e9f167449b8597127e1e0c199874f125d1e0e2ce89370136108c22386c50ecb21f43e98cca8e9f0cdc19083391242249c48e86fd033e35047c38be68e7f1f4c23e4727866e0c8419c8921124e247415983d522d91c6664c86108bef17dc6a84713866a0e5c15e82db0162342c6b4889f1636331c47e89090b2e1b24482803d10fa1f4c23e88f90a5b111c2b4852c882f105c6584711847a41ea37acea11c1231e2334c4550f9d199e361865595761a822f4c5e90c070b2439140c5818a14c22bcc96b13b226cc5b08a028aeb14042afc445093514363138af280bf178c02f8763107a38845a9846101be038c0e38cb2898f061c19d8116809715646ba854f02e6012a262d15d1075123e30784410105038e07180df147912261ab916688b3416c473436386ba2b0a0cccb33158a06642ff416781c6059a097c3630ae604bc892442f8b562a32210c421000628342cb84188327000c794835107aa1bdc2b186f111a60c440468192884310640018597119510665978a22880306ec7d743fb874e347c6be439d87aa0d3c0cf8d4d22d90db6361887716121484748885f1a46197c33285a3057a1b0c43a875f10fa1f4c43b87a315a622d4497872b0e5e1e543a5877d073a02fc1b685190212318a1cec2bd0d8621dc56982db05be0cdc0e781b118c902fe05f800922810db615e88f5116a0ce46b482d90e1206c46e5410988ae10646b5810908f909ce2d985b50e7509c618c820f1b62330c514881101890906220860e844f2b644c942098de61b5a090c9970b2e2682025cee9221a113429840219022003a001c6f500421b64025800315c6048411a400380061bd40258c5d00422a241138f3b0db20da438886270c52082413882411d9a17ac8708273132210544b842738bd619ec7fb822f12f1090607d80030dea012c62e80211512089c36c83690e2218a412042718412000c37a804b18ba008454482271e761b641b487110c52189c4c1899b136207bc15d89e708be275c4668945121a03ec8f5838b17ee437c3dd87bf0bda17bc56987a314c60e74485837f20da2d6413981351a9d082650080030dea012c79d899500421c44314897d0db20da44e88a89044e3fdc503404b8dea00840018a890e22189c104823500963ca46e283e10db218a41b682711e0a280211ac5b90bb50826025802100063ca46e283e10e2218a431386f50db22a241fa8197046a1bc433c836d0a96153426f820886db3b341b68a1f13da281c4c489b712de17ac744436d84e22804501897d20e6193c41d848f060f211c2c388e284e309c47d1898513d226cc5cb899c84e33b3413842358dea008400186d900960fec200819d1e52371476680fb07c21c443148627151216a42dc8fcb185a0db479b852b0c0618141348235084209c618389e7130609c44b443078cf60c1a210ca0112fa26ac2f58f050c9e3e3c517436d985a3b347b98afd1402123c4be43078bd6145c57689791bb231ba138c9b1172e266a025c00300421c4431386f51512012c2dc827106da3df485f42718b72000c01087110c4e1bd454481511d9e3efc81e404b8096000c01087110c52189c37a8a8904e227644e689d113ae25744bb867b08be145c024883f1bd23692138c00300421c4431486270dea1b645448271130a25f44bc898312aa2fe422f851710762104584879f168625cc1a5897120b62622138c00300421c4431486f5151209c45008a031e0a0a7c5038ff7132a412c17a916b10b909c6025800300421c4431386f5151209c418389e913da19ec14f8ff71322412c17a885d239e269a183c0fb08be012c138800300421c4431486270dea2a242e390df060e0df421089a105ea3bda210c27108be437c2e386f50042000c54487110c4e18a418391050042000c5448a22860f117c1838415133a0bd44d944159ae22fe2183c2bd0a2e33044348949060d09c600180210e22189c37a86d9151224344a288cd1436279c4b4851708be01241f289b10696266c07d82bd0e7e1db4391822f0fa61eb40d9847d09623402025c04b0bd6287a025c6f50042000c36c87110c52189c54480fb0632012c1a58fe70bd617b42f7890d128a233450d89831402275c4b4899b0f221cfc38587090366381433286670b461caa0d9c6812289012e2f589d723d628042f589b10d722bd40258816822301c4053c5d7097614aa01fcbe70bad000e00180210dea1bac388803f0d4e175a01fc6f50042000c375803f1efa42bc210403f822200fc01086f5014e371460680fb0db2389479483191d9a) (q (ReplayFast.packedGroup 6 0x66e49b89330d8610c43b2412b83ba074c2bb8051033604ac03880db213e140421c86690925079643c85cc834b06944a841d1868a07940e887b6834b173c4a681a50d8507465f3819f19d106960d289490b9e253404a809110fa21d457d875f03a2248c20b832b067a0d04493892f123a04e437d8e1301f21edc06d81e9127616a41098ca7037645cc49b441783a2248c440872110fe2c9c43e8afb012a0244049821703d207bc4938e13125e0fb41dd830f062e0d241e7c0db23a907462e781d1129906962e7894d12a2069449181d186da24aa0d2c951059a0694497874f0d1e173c4a682050dfa07441958341124e0e7448e41d18b9e253420d8944834b173c4a6895100e601d402d80950122024c04b833d0d8a105c43e8881179e2bec3908bdb042e45241f6865f03d607bc1c881d1079e1f443bc416d8ae632245d8816d0349173e3c58950887710ec295441b812a025c327841a8a47452449744d7920e1b0a21bc0e5022d105e20b86c4883719543624417955632d2207c095012e1e0c4a843fb8122025c552847e87871a6c60191fa86db001c69642fd86b6103a13bc5a30b421cca138cb2300e1095e41688870bfa1b8c0dd83891f4d06c625b8b4282ef4104339411ba09a2e42084c0e50a2e0f0a05fc19f09fe310c35a8c450d45028e382916c800f046c3d18ad316120e5c15e809b000e042474884b502ee095c55b8a8705b630c412a87330efe1e7405f889710be06c4051859d0b1223f43e690350bed02fe56982bd1612026c003810902ee095c55b8c3102363a4425a8a8704aa01a4427872f017e24444ec82fd0f7219b205fcb09072e001c0848ad3013605dc12b8c3102360af455b8e91096a2a1c12a87330f3a1e8c42f80bf03630e5c15e8381201209dc6a940bf9612001c0848e9115a6026c0bb8257150e09541cb8c310f460af455b84b502361c543a687330f3a0b6c290885f017e197c3bf80690fde16243e685f7036217b462c8437006e1c4a12bc3971d22192c166833318420ce44ec8d9112ba197c2b689d504e2095c4e8836d139905de58480070f6a0b347b041098f6a001c084809b057a05dc3fa8a1c82ef1bf42dc88af0aaa152c676852b0906134c7bf41098136105c5f38ad3072e0af45848007029a0fec16d80b1150e2adc37e811b0f46286c4868fd11d22348c25a8c310dfe05dc397852d1ad221b46d889e70f9a280436381b110fa21d438787d30ebe042220bcad3072e0af4584809b000e05341fd82db01622a1c55b811b0f4609ac50d890d1fa23a44691859d096a30c437f87150e661cbc296874d0f3a21b44f38d53017e1f341c281b10fe61b2c62c804910fa106c20b873e87f71bf41668319066e0ce409483fb17ce0f5c153889908190fee19c86fd02ef1bfc6a08968829b026c37e800716120e5c166885f07f60c6419b8321067226144d9896b07aa067c0a68f8702ee2f9c0118e1109ae17721fdc007072e2c2442f891111a22b4c54382fd82362c2474885a30b9e47fa003c09b02362b4c58482bd1d22192c1fd82fd0132148c2f98ab7150e30c48ff80070b9e1e5e2ce88fc800f026c5848e910c960fec17e80990a46001c2f9c6f9059a0c6419b81290566189459a86b10d16008c1ec8e18800f2c24748865d072e2d5425a811b15a60af455b8a8705b630c46aa80b123fe108c642852f0efa15b42e78007006e238438981ce8b9f12d408d87a3072e0af42f9886d0f99148e5848e910c960fec17e839701361ed456982bd115e22d437c83190a4626d418f896d033e35046db8be68a470f541878ad30fea173c2aa81511e790fee5848e9101361ed415e880f07f6287432e85230f2e0e5c3da83fb115e287404d8ad3057a22d616d80b11b621fd23cbc33112da45343fa45238f6a046c3d18397057a26d41de90950da208f43cb43fb901e148c58483971d2212d4347811b15a60af419987cd156e30c41fd8e3d10d238fa407c52316120e5c74884b502360af445a88f50f9a275c2f9c5f30cba203a291c39701361be43d182bd0a46364428b858913a20e042dc855515b20eec67685db0fda13fc0b490d68a472c241cb8e91096a1ed408d87a315a60af445c88af06662c3c55b82db18620954291872f11fa21b245cc09b0df222e42dc855515b2176c0b48ee31b6122e63da88b916123a4425a811b0f462b4c15e8333161e2adc61882550e5e145c480886c9173145c50248b78df216e42aa8e49114f33b42a58c170a55228e2b08ec4913f1a2c5f38689113e008a402c91511aa28f23cbc8470f46245446a89b5190a04d409b8c591ea2196c06545cf8df20fe45f390010b9e174c29787971b6d0fe637c86f107f22a7a17ec09b0f6a046c3d18ad3057a201448688cd14260bf454385a10b46072c397886d227d201604d87b515a60e5c40281bb17c20bf637c8a1d05fa0ce444cc19f12d10bf61668a1d066e0c8419c8129136225a41ea82fc900b026c37c880507b20f5c0118be707f32cd427f83f90bb9201604d86f91132438c3788689100a227e30586f9032e1a9c2ee489981361be42dc8be720020aac28385cf0ba6103418c860f01361ed42118a1d1402279c28b8deb0d9120d63128e588feb1fec50247b7869e0f5487186f10d1241d204dc7b512361fd445d9229057a165c04d831906420ccc19c89ad13a6) (ReplayFast.packedGroup 6 0xa96559861e80f71704842407983ca1a3c03d8079007600dc01e8ae50d9221f457d8a63042e186c30e824d054a17ac343873d0f4905361ea809703ca0dec082803700723ce41a682b311d210340bc8117121a2464478814d0eb10dee082832d06720cfc1a088ed11d223d44728cdd1e71079648886c3007a0792118cdd107c5084e1a98810812f025c01e821303cb21f45318baf1219025e04b86fb122101861ac80610c4a07841d88a74812f246404b8796834b1b1443e887514c6292c77a90aa812f069404b88e9012224041bd823103c90dee47a8915067e0c9c47088ed10561ba46444097834a245404b88f5066608d6362823190fa298c09590aa812f246437e809684270694361891483cb335c0d2c9190006025e2cb89048123145c01d8039007a024448a80970a86206c531861b025717ac48640978b56000c4824095812a244448488e51746197c48c40959212178c01d80370c5a18bc47c88e51f2e34ec19a81c911ea2a043808ccc8123145c524872480ef0b148bf40759892265a039c4d30d690176306841f14e5016e32f8a0880b3274c6088a0c804b002c012803714ad002e20d800b00062532005c12b0d8a21dc43a8a4b00b60174039807500ee016404a91992336179404881e90016249c095892b05860c0c3e680db0a22145c49b893b15b2106a04ac945034a252404881e9012a025c33d8e0714a50696005892702560254109892f034a192c4a8890f1255069620d81a512421894048800b0df2378c0f282028427106c0d289210c4a02440058705042639646f182030372227a109c1a51242106c3828213126e18941598a91012207a40058927025605dc48e88b7127610dc07287571496298418290b51245084e2ce895083cb06e430540ef89fe008a049c6fd046902460058927042625241e7892b01220eec1de8093125d0246005892701de24fc49582c303ca24ec2dc837b1266025c048812b0d9621f43e9847f08aa21d45258b150601024e1bd812b0d9621f43e98ccb0846024443f8b2703ca24ec077893f034a24840498bd30566247402a8119046202c41ac8923017624dc2aa8534879f01cc03a805b00ee016402e8213129204ac365887d0fa621fc59381e5127603bc49f81a5124218948cc85b9079d07961bd83fa81df103c1bd89330256024404b86c710fa1f4c077845508fd03be1bd81e50b5204ac363887d0fa621fc5938ccb084603bc49d812b0122024c2a5855b0a66399448e43cf92760dec499812b0122024c04b849308fe24dc22a854b0ab60f3c2a940438c62141c5f58be700861a2469a437b86f624bc005892709020ef4495437b9256069449089510aea25243188417034a2484159807700ea01cc02e805900b621dc599800712460d641bd822b233206ec3608a7e8aeb04ac0d28921012a025c362887710fa001c5e789230d42192c32f8b131285148e0288365033e23bc72f81731a8112060958480886f002c493812b0122024c21b4481962e42c2207c5ab03c90fee499812b08be0fea174c19f069a15dc31588ef00a230f48a980f50aea01c40aa9217004613ec489821a8017002c491812b12562544010c0070009002e0d28921012201dc03a807300ba016404b805b00160ba449780331266105c43e87d30902108c0109199092624dc06885328043069449083470016008449f81e122e603ba174c1a512420d1c0058021127e04ac20b88810e4245241c481e701df164c49b400b825624740498091034a2484005840f1285002e48e82cd05e204ac04880730126016400589330e3a124c29b86c910fe2c9c08c8117018202846b080ee801724740d28921068e0bc40958091012611d417486c9001621dc43e887f12762ccc5318b270232045c050852280170b3409581a5012201d402e809300b21b242f1887710fa21fc5998a63164e046406080b10e8e1d3417587810fc206ec2ff8435001611840fb8ac685d30ba449f891d02560244049841710ee21f443f8b3314c62c9c4148119022e02d4291893b0b563152291c07300b601dc0d2892101b60b3417888dd113614dc07787850ea21d540f4877b15961f8c56384650016104c0e685fe882f04ac36342e980ee01d4039805d00b2016c20b82e92331124e0958091012e10c48e086c8882f24740d2892102560244049840fa1f202c459542e9923a069449083470256024404986c910fe2c9c08c80b105d204ac36488810e420e242078949082e148a21cc34722dd0796049809703c904ae095841b927e165c4a8412b86320694490812b124e0c84196832712462474497819f08360acc17ec2fd1e4a14143828db717ce177220dc9490427025404b89510cce193c4a2412b8256247419c833f124624bc1098417180e252220bc1a512421c1466e4213834a248433c819b8dfa0f545688e1082570c640d289210042248c199892f033e04ac4a486c310fa2f3c68386790dfa0f547c38e1082570c640108923066624bc38287268043069449080210e3a0694490904f025602c4010893b126e143c03b807500e6017402c805b0aee014440684230336466420b86310425105e02d805d00e601d403b8059034a24842bb8051033646640618213881e25220cdc62b0aea07847908610825724dc0d28921004224ec03b807500e6017402c805b21f246640cd812b1fd1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4e3a9841689530724567400d895200343f747378cf6238c64e87370951030e31880c2902b2054726467d872203ea2b3c00308b1098e75885671852015c0b682628b17023404485c4893f19f424f41f7882e162c0fb42fb8d7a2a0c3af82fa91873ed47d248bb8652296245cc1a11cf504660c3833b098e3cfc08c48b5847608e424f42c786ce0b1a458c5ab12c922be770816b02d20c4240aca79102a206244dc08315b63b92426ca791c9a02c4856881880971564025854f00de3f3c00d8ee91c5919be1e7884d0cdd22662d589e284df09bc3834879859e103a142c4ef050921c62e08f5e90db481c39a48059e9a2014060484f83a637f2411c0830a5d20762d58a028d3b1a742e6481181a23a4a1d3c449074d203e5b089e0900b1d2c1d647fd8c4a1fd61a38ef889a313447d8408f87b6023a3f9c55519d91f8e0f48e128fc3034c87f80708fa3060436647b9847608f407140e781ce107a308ca070aaa28421d3c6710c2107160e283a715b91e7607c8f5910391e5e34091748f171bec1ea86f08f07025c39147818cba196c18e477b941e16ac50247658b2218042cc83ac8eaf2fb44c3910b13691d5643a875f10fa298c17dc2fb0a7d1d4621b84168e9f0e7c8dc47478a2e265239fc215042e093435143c3883e0c7203bc40f0639004e22f81ef01ca0ca45a18dab103e1aec0094037806e01da005c03700160f0a13bc00b04ed1cf600588048e77002c71f418980160622139c037001609ca071c0370016038a02fc0370016017a197c03700160cba0d9c037001606ca39bc00b2255127e0058037093d1cce01b800b15ed1cbe005803718011cb601b8caa8a93002c2a4472b801600dc5cd44a5806e002c2524727801600dc3fe4045806e002c0224495801600dc24a4725806e002c6da471f801600dc90740198016006200bc0370016005a38ec00b203d1c5601b91ec8e27002c8ff470f8016471a385c00b170503b600580ec8e13002c5ff470780161cb2374c0370016385a366c037001634fa360c03717590eae00583aa8d4700dc83e466d806e21c2334c00b006e42321e6c03700160f3232ac00b006e3e4230fc03700163162306c00b1dd9180601b8c90838f00dc00581c68bef00dc6b745f3801600dc30045cf8016368a289c0370a2515d60058d008a0300dc65444eb806e13aa006c0370019124e01b870a890300dc0058c72886f00dc387441f806e1c2220dc037001628ea20bc03700161cea207c00b006e1cda17cc03700160be2040c037001602021fdc00b0e290f3e005873280d3002c03443ad80161cba1bdc00b14a90c76005872a8617002c6404305806e1c1a152c03700161c7a124c00b147d08d64e985ab13a107967358a1913f6472c75c85fe834b023434484ff20b9053634587ec8257092450c4115862622c418741018ad2208a05dca8b1aee0f740804097a032272204ac6d70db2158c31c40798df636da01dc03b00f248a2048c5ab13e101e62bb819f0dfa176c37e835b033e2f9c1eb84091e4a140466d403d833e2aba01dc57101a23ea479284430a6100e637e81d1073900de0958079012e0244480803b006e42ac41d8843166604c405d8909007200f447280951a763e5c19a88f511ae238201ec039215602ec48488430f8621044008079012e02444808115183200f447c411586320d541d6403d8122240403c8097006e00f408a4039a15602ec4848841100202444808079012e00dc01e88e90072462c1b088f9022b2bfc65e88fc807301e447490ab0176242441d8b331086025c048890111ca00e4476834b05ea053457f8563037623f454088f88073025c048890100f22e8447087c3007600e419481a48177210c3e181310122240403c8097007600dc01c80bb11d2320c4728115042a06ec0a688ed034b0c2c181414d97420d2c57f8e9e822b025c048890100f22e844708c8311ca0c6419d83290dae1b6447a88ed0c421b3205dc8430f8621045938079012e053447e80bb11da0eb418c831d181e239205dc079012e02444808037007232e48c788e111ca02ec08a414d8f8604c403c80970122240401d8037191a2bfc31086290632244447283ad17260d4447a4079922a0244480803b007a079403c88e1029a24342f581a504622ba4476803b00720c0c16188f084630d3c56f41a5812224040d288e506560cdc4768e3511d106960488901012e24342f581a511da0c84474803300c223c447c8919121202641618a5f215623f441d8f711666108c46f41a581f208c43db414d80f2238448a8091120223d40a68327067a23b447280f9229a3d741f18c892451053611a891480f324540f2809706f601e447a81a5029a24120d2c0370072061c59486c6829b02444808097122a07940a6837b007600f43f68679121a17ac152414d922a025c0f2809112020eec0a688ed07ba0f6c1f180231232165c48284ff0bae15543cb414d922a025c0f2837b00f200e448a803b060a1f0c4408a3311e901e604b81e506f60244480803b007224342f580790b7223c40a683bb07aa2a7c47684ff060a2d4448c87bb0a22001c47e8cfb11d10536048890111e216e48718097121a17ac01d8039007a01ec3f680230cf224640cb861f1076210c00387c311d21c5c0e88eaf11d901e604b81e507c20dec01d803900f223940a681a511d9) (ReplayFast.packedGroup 6 0x287c7e180d720ae217443288310e4217f40dd8b6f05d60e2443d848b12dd017e025862d0c66189c02f856305ea035e2108d8080bf012c629804b140e000c508896f0a2e40ac4ee863313120cec799862d14460a7c3138a190bc6236450f84211f8603ec41f869d20ae166423184ed10ba21642f4805e8097000c50889ed023e1bcc025902b140e145c07d80d7131204ac3108a192396401c65d881f0f3e07a40f787611ede26dc4d082f51c262a2c4ee80db010a25bc2b98dba825703ec50f80030096281c28b902b023e1bcc095912113420af46818db88257035c4c480fb143e27b40258a07136e0b0c1bb40d781f6012c5038517000640ac08f86f30c5e2b5436f86d713ba26dc1b5841c810b0124263404b823e012c34583e30d12008c33c81410de6000c37680fb010a18bc310812b197203f453b8b050b95021608f86f300060212025c11f0de6000c0258085991a48a2025c11f02821bcc001804b0dde02141ef922915fe0c2453b404b823e18bc4c486210282287c2f580fb13ba1bcc00186f107c6035c4db8c4f0095035e50c89891972035c4d085cb2006222c72687b30846325206bccb906962c1457f8cf301ad012e2e1811f0c42286431789890282277437989ed000626dc899847713422e840259228810b047c3108a190c5e26240a08a1f0bd603ec4ee86f313da1bbc04789b72266437c23b84551342152c2a9808517421b4c00d910d2229050608f86f3189a1f7c2ac8f291029047e001811f028206bc37b824524522bfc64683670c71091608f81411432178c4f680032056281c28b820d88422f120d7c003023e05044ee8a2313da28444b78c1508423f0c34c885b10c6211c41482851ca5047e08f89dd1d0e27ec0019224823f000c50880f70006287c21085eb023e40ac5038d030a2e20fa08fca1f0bd610844f68a2307c2000c60a8a11035e047c1318989107226da0d7ca1f0bd610845118fc30d32217441883c51695050608f8989000625bc0a089dd1e660cec0018a1113da288c60a84f72452281c4268e4d0eba108c82241418dee000c50889ed12de047c4c48a23182a13dc5038a1f0fbe2bfc7268351084626dc64f83e7145d047e3ef8141140e145c001902b13da18a474682c713ba401c40f87630f86209408f918f190626dc16b8ffa828318a47468b0306aa205208fc00314221bcc7db8a2280eb289450e8a210bd619ec5e140379d8e047c01b85a900ea0d740a0870117e23a7462b88e1041a07bc62880fb058642a43dd883b1f6a19e437883bb117622c44b1414180ea00dc88d856f023e06bc122883d017a2fe444c407580ea03ec1cb811f04ae026462885e5028210842c28a6e8283314403a803701f60af4743848d041a304417887af0281095e03a80370b521bdc07d87b510761eec15e8e87023e0b1c470825719a644643d785eb03de29641dd8b6484af01d401b80fb072e047c0d7885f110e2aa4447884b0c9e108416388e10f6a216c41d83e10f1a28bc4718297079a163c3684235892214d201bc0910de600dc0d7c81d141900de01b88e1046a047c327829f01221bcc210867d0f1900de04886f3006e314405e85ab141a06bc03a8361023e091441e8bf91132221476342458c9e21246c441af846a0b3404886f3017a16ac5068517023e11642f5888721721c8a01bc20501221bcc11a85e3006e218403a865f148a0e84446888f110e2ed4418883d179e37ec4098b411cea070c0d789fd0b5e105c20d8601048a45dc0fb861a848b104c24982c10e4506be41e85170b6a1ba43ba81f70582173c30d403781221bcc11a8037037619f405e85ab19aa283205ec59713f900de1b0820501221bcc11a8f810b56145c2da85b3118a283405e911907e6197c2f186e3176a22344478417081e20c43ba8bcf0efa00dc4038dfb102621bc2138429049a39fa05ec65f059a178c1028b6f1bfa095c1c481550e461b8c5da888d082e20c43be8813035e09141db40b7816e02f41e14091823e08d43a9809122320b5c07d9119058608d41c888e1064617ac5fb87bb0f460e042c685a685af0ef407d40918122448403a8091224240c407d8ec70ea60b5c3da85970e5d1e3e20787808e5f1b542b789e311c2317c4b2804913fa20ec3ed912121261a3c11a878f07760fa414a872e8f1f278c61c89fc8ea703ec16b8e5717e2024436b836b0b2e27f44cb8fed0f6a1eea16bc0910f1e238472a80910f1e23845c2811f0bd6108407d8753046a446476683bd11be165c8ad89fd12ca3e1416b478f823e08d407d8391012223943c79121223221cc3ec48e5846a21847fb807491c325fc2d5897c91bf0e4462885e51ec6163c53748dd8b0a3e3208fc11f14151d4e3a988d7941a193c5054753903a193c08fc5ab140102462cb80908233012468e87530231024611a80fb13fa145c46b8091023e265c85c88610e46221c22c48d78bd6282a048c235023e28344fe88d70b3a024246bc9fd046a282c1c8885f0c9e19ec4468f43107a25fc57c9038823f0e444fe868f0c5a18bc3108a0b13c625fc6288b5508be437c5ba8b0914820cbc08f88b091a344c41b58fec9197314c1a8886b22ae049c18783111efa3d6a17bcd9d10760bdc56348c9a286173a1ecc3d9219d1c2e43b88751546292c38548c793b20c9c4d944a9866e12a23f7c3cf0f55)) (q (ReplayFast.packedGroup 6 0x45c45044057808e041400189fd1fda1f043cf84910f6a0032023c05700062594006820b13e215cc23b8fa3041e000c10589f11d16278c74a8a090cbe03ec4e9811d111a20c46fd84270846178c7228813110e2aa463a836b0ae623144cb8f9b0386187c5cc8f630776479c0238e3313fa031464480f908cd015e0018965001a082c4f8879b0f8e1eec8988357091204bc02d89e300ae05b401b86f30f723e8a02dc00312ca18b44418fa300b61e62097c4890ae6000c09780d1046a015a3e3c00312ca082c4f880fb000e439c4cb479b8006082c4f8857301f6317c3cd87c68f73000c4fe845f0a2e265c85c89d301f60034105800713e21eec3ed88170a86036c3dc8e9514121fc62f18db302391ee600189d301f625fc8988c6b06ae2bba116c0030fb202464fe89e3132e117c0488a0d0f72145c6368a0a8123145c00180fb0de6003404880072355081e006822d040e1564879422d8416000c67a4207801a082c0018cf5040e08b429b834b05ad08b60068003045a165c4cb422d840e14dc11682d782061242116c0fb001a001c3ac82d700060d5c72684231032036c3f8822d1302259c04289e4845b0bc4006903101f62dd455e822c8fe325fc55e8a088207040c3f88559000620345ec83670fb225fa406c00305e203ec006880d07221f64505897f1c9a20542118e9516ea2822406c00309551fc600189fd0fb3165c00647b9806e0032081c00d040a000c17880fb0b2e27f43dc89651d0e040c3e3d1310f7b265c00387ba8f73041417888148e6b0b0c0bf80e1079204d418187bd0e691ed601b8bb913f91ebe0b481a28f4b165c37189970742274a3ccc997141225fc6c189d285c3009c01482e08f0f03ec4e44773894212741e1476d86663732134c2af04d11d8e88f8df906391d861bd8e668ebb155c3e345519056023c07c85c10aa117e635c85f910191d5606d8b70886b12c421a44b7896e14fa275c2c1086d062627581890b991d4e43a8a4b162a4312064c57101911cbe24986548dd319741cc8c3a8dbf1aac1f146db89d219fc34c46d782c2059465346d3813239e2367cf5510191a760cc88768877141c2ae85d6819310ec06446938876208a33ec7550d9118e638284ff0a0a008c79290e307ae0aac821440585660d642034315868a0bbc2028acd02d2022408f83148c430fec3b945cb8f0e208a2dbc19f0ada357c7928fa88b1f1c1c34d41d18e0a074216ac0b10c1e108c40641b981a245cc7ed81b91c250b162fe82d50dc506ae0d582c505fd13b63d282a2898f17bc21b448b84160032221c06d0aaa2db20b9c17312510326295852f08860324038410f821e15a4245410f936212444da89a70916171c2b6855512b226ac76084c70d1e13b4087875f059e17ac34284f78ebe32fc541845f0c361c8c0da81f717222ab400b410f8d1e3b044d5805512b2171c4d38491136a20b443a87f908be17ac52886850d06262c4db84f717221b244b9831900c20acc4d78e6b037608a40f48cbb1b5616d4087866889db122c2aa89ab134e26c4276881b0b1b298c3ad44ed891615544d8858d0b1e13b42d189b68b1f26ac4d3849d0bd61d6c41d8847136e196c322458d9356269c2f5875b1076211c4db865d0c8e08e44d144ed891615b44ac8491136a15544d584c70d1e3b042e389a7115a01a440584ed10ea1fe422f8b57151e13d423f810f0d9113de2488fc1136913b624585551356269c4d88a830eb506be3e682cb035d131e2458555092240ba262c5e3158e09f40fb44bf884e17ea248c00309170e944db44778c5e3a3222cc4a516b910a669889f882bf057c8fe441d8d2606cc0adc3e902b60fba209cdef07590fce2b0819f01250f9e1a08ca0879b0c9c15d887715a60b6c440872110ea292c6fa90c5188e0eb40508cfc83a333740e8408181021eaa1e2c50720020df65f38e48861339bc6f9882e85eb18bc5ee42d7800612fa0cac89d004503d60ca80f502590a5e01184ff0b6e3e52142c43111b5098e3cc87af12e1082e001820a81af1bdc8ab80d684af023c0118e1f01fa08042a9801f089d09161c48e8e8417148476341af908a1c8c32286470592064e250849d04720f0a0a0ca7d222904ae17c880a812b13c4034880a80bf178c2628b9e809719cc5e6400d8096003467f87de801b012c001800d0ade48a2006ca1f1432017c02584750006284446c8bdd0daa1b6c51184211f861bdc18c89dd012a0d841aa89a1136e1f7c15d85210256147428f837d0a420aec50c8a231f86287c2f188d90a6e0504599884717522d2c4718a71035a00320a0c83b10b62cfc60d80ff09261fc2095c5e30f9a1db44a0885b1096194c39b409580be1b5437b8bdd1f8610845118a191b022d1458e405f8096189c3168fc31432178c31989891446017c4db8a1f145e20ec599884711c617f42508bc91342108453880cb107a217442187c303de236458e869b0dee0d7410580951d062cf407d8a0712de1ee4181405f809618b4319862700be1bdc1a88c53012a035e0c983d50dee000c465405f8096189c50c85e30c5a288c319898913ba0a7c02f8a070a2e287c2108fc301ae415c42e885b10b22194418883d108e1c845298e7303d235dc39185fd077603ec1bc8d26823f06e4100405f80be1b3c025862d13ba189c50c85e3144618cc4c480031422) (ReplayFast.packedGroup 6 0x3c7c4da832513b508964e18967135e260416188ba8443419c898821d9c4640b2106c5070205082e04c87a4840f000c41e8b210d8a125a0f8cc611621079653188c283230584152416d8d0e0be442b41038df2177207dca111e662eca027c003144a0814347896f13ba0cfc50388d90a2e03ec5088f3320561b1c43a887f110216642ca85930ebe2c9c4148721059e14f42d88e210b9a037c57384610ec213cc59c88071012202c207841f0e921ca42f781f1046e1d0c02782bf018103ee0018a2505e21a3c4b789dd067e171c37c8a1f01f618c4283816d02064584344802282db1be404483dd1c2219e4318816d0df2141c2df85dc82db000c512816903222efc188821d0442089453a8bab1431058e4db8a1f0d9221dc43e887516662b14531816307ba1fb470f867923e1058e4f689b7024e287c2f589cb0b8e1a3c0a083db011e1a2427f8103032a18942aa8a1913f6079421885110376149c86089a1016237f20a0c7ed00f604be3458022824f16e41a682b307aa2b84871807b0ad5041e2838577007d040e4db8a1f0bd6272c4ee896f067e040c3f683db07ba023c27f81950d5e15542ae864b13f627b428886c910ee21d459990c11602268450c81e12141040e4ee896f067e26dc50f85eb1396281c28b80fb0a0e45845f38e1107ba39244fd810302c62682081c3470db903ee50385170bd627b468186c910fa21d4531875f0eb609f4062c2cf09ed017e00188d51392287409b81330ee5011e2aa8ad91b6214ac774849902e500de1618d9e801b0e242004003801a011c00187df1e2e0d7437b8102801b031402f847501f60034083804700061f7c78b8537006e145c0098ae70922206c7098a6303d2108446140fb81f6041e02380030fbe3c5c74387d912c903ee07d804700061f7c78b835d0dee145c081caff1f0103ee082804700061f7c78b835d00be11d407d86f706c6040c57f849112fa384c1ea82231dfa050207dc00d0b2e011c00187df1e2e14dc006803700be03144bf82c71412178c10640c5808e000c3ef805f08ea1e4c3808bf10ece3a745b38f17024e124407d8517018a259c009898081f7011c3ef805f08ea000c3c98b671e2e1d9c3808bf1024e0b5a062c00d008e1f7c02f847500061e4c5b38f170ece1c045f88127092200dc07d91690205016612683c90d45000e3ec848b00be11d402380590a6e000c09789f080b3000c062848b00be011c4f88997217227f45058c570a2e117c4b28cc100be011c1f080fb00b225fc00680d7800e0cba062c6f7008d017e02f80c50916277a062c0470dee03142488c53008e3ca42b180d6818b05b402386f70006017c06286330c5a08b41038e83001a082c01b8106840f017c0b680c50c5a18cc02386f7040e0bc4131857b150908b6023856317b2017c0b680c50c5a011c37b8563165a18cc18c8207845a0032062c0470dee081c57980c4845b082c8694207808e0da460f40c59ee6011c1b18003018905b602386f70006017c8c286270a1a21ac1b18f730922031600680fb041600dc4f78961132603145c64141808e0d4418887af1775041e7b980fb13de25846138a8c80bf041c0a0856f008e123407d86f722362f646068aa10632017c4ca8a0312fa27fc455800c80bf15bc02386f71542303488d8f2909221234210816d130a285402f899c82db15bc0238f290922123488d8ecd0dee30345508bd90632318421086d501f605b44528981130619341038423090a37ec4a0854f105a147c28e80db1506211452583011f6a032c104c3c90491081e2b7852a82db15bc0238f290922123488d8ecd0dee2a845ec831918c2108436a8b9f03de210c3e1830301b62a542428d108283041c02389e1025f156479482d6820f1f64083800313c5041e2b78047091a041c1a8836706ba000c28b8f9c820f2f6402340c5800e205a05dc45f0a2e2f92048c1850fa1016e2ca876480af191c45a8644808f00342cb800313a6015c4bf81070006015c006820b13e2011c78d8206808f000c006805b008e04144fe80370122145c1a58e5c8123000c006820b13e23c6c048405b8006274c02b897f0282016c57f86f3020d016e00189fd0282016c02b897f008e04144e988c5018a22144f1804907ca117c248822d117e283409781e9151602ec06d889b0a7e0bac40d81bb15f61ce2097c33b17261e24541875f0c36187465f853f0bde17b434080e2818b000c4fe814101f6016c02389d300ae25fc19d81051412178c3818997001a00dc2d38491025e07a40b686d90de603120b6c56f1b52278a0a0c003091627c2097ca8b0176050202dc00300ae25fc02d89d3020f0034062ca0d01f6282c2108f4480b7000c006820b13e21bcc28b8aff13f9015e02d8003018a282402b89d301f60034105839113e21564581862f1f86178c371888d106208fa02dc00d0006015c10589f10ab20bd400180fb06c2265c00387db0f760d542488319018a282402389d3141a197c58c805b1d31031602b80470006274c07d8629001a082c1c889f10ab22c0c6148abf0632124485c8997000e1eec3ed8b1917ba28342b3888d0f620b6c02dc10716bd015e02b800d000627f407d835506c21ef4468405780ae18bc1044057800627f44e98a0d00ae145c006835513fa03ec105803713e23c8c4f18ae7102e2c24003811d132e))) (q (q (ReplayFast.packedGroup 6 0x266c4d0836710be0aa458341af90ee06bc43a409189de1a6434f822708ba02442d784b50b321b32113c4ef0d3e0a641288c7108fe11ec2598d190e1a16bc2d685990049024627785cd0b2a0242023c047024108361ea90e30f16008c33c80fd1c3e48242a94047808e089c4c6820d0b72265428b899b0bd638ec4ce836711521b0c43b8875090626846098282844f266c2f5820d1c760d9c45489a1131a3b7c11389950a2e1b0c43b88750507168c0d74227808e08344d08edf0dfa0f543788f7d1c7626741b382271d6e0c3c18c8d870b3a139467685551325089e02386fd041a0f54378899d13360d9c26f82890d8615542ae887709062ccc6df420d808e0f5437e87470436089c04485bf041a03f470f8283003e0802106c6fd008e0f5411380891c2219e43a3821b12e20d9c2859091032e16fc4cd89950d92083443e858d1321089e37e804707aa1d1c10d8971131a266c1b388a90282008c4ca826b21c60aac28b85a922da255c84886c910ee21d43af82cf0a7a14ec06f88690592173a10dc34d05662b442b5840c808f0d9c10d8047044e3b6c5e9862e808f086c37e8367133a089c0238edb0eae15840cf863d1c224834011421b86ce086c76d822684370f5c5f38ed50dfa067c10d84ff0bb9086e0cf899d008e1584049404784360d9c02386c28437265428b822706ce1d5c5f38edb131622a476a8ecd043626443618c6309f721d42f6875f1506125210dc4fb0435089e35a82270ef51ad64c586b50eca21dc43e887514c6292c766899b12e229641dd87830ff626523c1c99b0fda19e4838477b932a262c454899d0eca011c1dd8ed51d9a13043854227933a0d9c11380470d89089e766898b07760d9c36488751496268418080db0b3a089a35ac98b0dfa0d9c02182b3133626443bd89951d9a1e0c1dd8ed50dda13fc59a86b50c9618944cc86c917fa21d44c98a4b17822b623c1c99b0086264437e8367115205043f681570cf217ac364887710fa1f34531851f1836185c8a184a48ef7010c4c8898b06ce145c36488750ebe1dec5e98bc712ad1dee15986fd06ce3b54766868909fe372c35a862521e91d9e0f7910920d51d5e31786fd07ae0a9c3ab44838d1e26842ce812113261bf44108483229a2b646d884431aad120e43e8a631f79092e2888e36808f1a3c4d0824b132a16e42ce83f3132636c456c80470aaa152c6888ee9090605ca125c98b0dfa0f843bd82050ece1bc433c868f134221f45318bcf10ee211c58488a913363b7c8e491431ce6412c0a5824b0b421c1a3bdc971131621f45318a2f13351d9e4c58be707ae1bf428b85a906ce0a9c3ab877b06ca1d9a3bdcbe707ae1bf428b85a9081a067c3b3c957171a1e7c43f87658d8e0d9a3abc3191b923b6a3a3c3d50df602343448e1102411d0e344878a8e7b0f8c07e8fd48e730b3419c863b000e25ba191ca2b08ce0c8c2484733857a44da257c69b095e1a7a395c55d0b723b74011428d9d420a3441541f7931e0bdc319833912ba1cac361873310e9002630d827d03ee002407647338a2e476a395d14d13a102b61a280ac8e53157438e42fb8d760bea392c45f0e65059e0be81668e3b1be43eb426384c610c2126c24d0861148e2b8852282cf16d40b341a58df2069205fc705017d114e6e084528e07253c2184701970210c237bcb7707c91bd6875835684e315a413846f38c4a478a05bc3411571009e01380b681c70d2437a40018002038a1cec6fd0739030e1a480c28dbb074479c402b80561caa36cc02b0e4900a6014871c8dab1b0c21846878df61eda18dc31b1261010e37d80428cfb1bf46fb4213868e484a007c213001d1936463844c8c7b16ec451463ba1921e1a31bcffd06ad18d684c8368890f3c7423b43f182d60fc2094c12909210aa64c7833f12ae18cc17b914d05510bde17b842885531d1c4ca899b0bd6263c19f89571842081431982f1055238ec3428683131a041c4c886c308be318c43e88750592298c3af861b15ce16d40fb42a9932a263c2148c210c6640c4523833f12ae266c3ad8991090e041e31882a90df2041a243c3b5239110a64d08431066627721a9c55309a6121c227431381f20d4c1894003800610a2319c003144d18be00187568c5b000c3bd462980061e0a03ac00300e9189e001879c812f000c04b45a780061cf22c0c00319f115fe0018a68892f000c24b457d8006482a2bdc00323d115ce00191bc8adf000c86c4567800644022b1c00320ed063e001818e8ab3000c7b0454f800633c2286c0031f9113ce001902086df000c1b74499800634a21b8c00306e112460018986891b000c507448b80062352244c00313b51216001857c88ef000c50e4467800626d2226c003144110c60018a248843000c4f54401800616021f2c00314090dae001857e86d3000c4fc43678006267a1b1c00312d90d86001863c86bb000c31a43578006285a1aac0030c6d0d46001863a86970d2c50342639a06098a1a5c5172056013c4b786c31bbe26da11fc461047e426a192c5331ef2113217cc09b00090bde04d87fe85eb2b4c04d89cb1432262444589a08137165c4e0809b132d0b5e73c9134858f1f345518a590a3e107c6e142639422281c5248e20849b26dc6158a18847f09f434342358bc6145c6e5845f046908de22f867c846b1f3417b422d8006) (ReplayFast.packedGroup 6 0x8ec6718280878b023c1f884ff02050dae1d9812587ca143c29084770bd61c6c24882ef0842117c09284e509fe0aac3a08da510820124400879f06c611ec29f83490846036c7888e28824b17742eb836b069204940918e2885df1c6c283862322fa464a120c6030d8100be2278473048214c40f1802e829b023c0a642ab8cf2023c06bc6f90de1028e1868705074e0da40518e490ae6035c2aa854b0bae330c27f844e81af11dc325830d074e0da4051813307ca035c05187430265035e17787050d1e171c34381d1078a10c43c3836304360d9c2108007065e1242051c573061a1c1434781330b8e11dc21884830c4a188c248842109ba02241e882ab01460d8c0e881410f0e035c1b344dd97ce0c32241c64b061a1c1424185bf00460aac26e448389fe138435740d781ae0f9210bc0490652085a099c13307f30da41d3c59d08610c8e18f836283b314447f74133812e11dc099864b0ae60fe4187843109121e1c1c8871b08ce0ef424883230ade07bc3dd8a670f463f8a099c4770c960c34233857307f20c3c218865b0cba12242fa848b06ce158c31982bb0df21e1c1d983bd000e1eec0998ea7037615bc5fa849103e618940ec81cf074e01c43bf813d079d04ce3c3848b0f5a2aa41c0837f0266190c11e87130c0218a21fcc30f09060fe429544838ae6120c2108467061a11dc2aa856d07ca0d8c28b84c988be004c5a18491102e01847848366896717ac22f8d9c87f315cc241842108ce0c34245864b089210c41fc85550ada0f941b180e509660e247928787012e0d9c003831f0f76205c52d8eaf1ad60f2428b879109920922259c4670ada0d8c2aa83e501ca14a4224842108ee12cc7f083670bd6117c15d85171b3912ce2b683630aaa0f94233860509660acc2488517002512ce3828c430d6e17542b3840a87f315cc224830d0e0a192c1fc819d166a19f425980230c0a137634586b0833b1c1415882ab00e22f9c0ce85da89671c1459a867d0ace008c44f840b0de2174c80043f988ee0c342b98483012e1c1421084670c960fe42dc8be707ca1a2c1bb84b287f311242188f2506ce1e1c0038817084213741b183f90a960f9427ac517178d0fe6239868907f113763828d40896720d424844838ae62084186446b8c4e322215bc67722fa3c9a05dc62d01750a2637d807b04ae0f8c2e186eb20020aac08b82b700da3e6414440bb884202ec1f24257a1c61d0c12b4463979a189415987cb0c11117609981350f1d10d65d384dd1911038e1a48e5101c50e0e3128b4e86a707bc8834351820a1224116833b0ffa124219ac59709190c3e1398430861b12342cb843085ff169424642c78a06157a154c2bd0f0d06de11e81b68533179411e81c3036f07cc0db428d866a0d8a145c51707c90a261778f8283e318041d641b5830a060403b41138132281c04c8a190132044c50f8a1101ee45cc06881bb04c629b42b88ba482270264361887716661a5c4b78a110d8621fc41488750ebe21f453188770d1e2d4c71080df143e195c32c85ab0b320c7428b8e2308c61184434866d0d0a107c0da8e0a804b3f0c2b980991432009433c868b0d121bb40118f5301fa07a41888e0b06322aca012c0990ae6192c03e82f1022e27740128f531d4225bc19f81130df21fb404783db09fe0654357855d02c60d42089c07d013215cc08b802503e22774750896f067e3d4c50f8a190cae196446c868f14223ccc5bd887f11022c9c39081130046164c2cc89fb07f60f3c7af874d0f5627b406080491312254c3c2838901b6412483141139d4225bc19f83db1d860c5c4c480db010a044c4f680b10b2634344fd41f193ba3a844b7833f0b721bbc5088f33062e1b5406d854510fe164c59389fb19a2044a08bc2310f160d1437d81d10dbd00960f48099143e286432b86590ae62364347864b004a16a42dc83e30dca284413581fd1bc60a3436a801503e20d444b7887f0b321a0c23a88290cd900964ee81e91432009408b882b0fda25bc508833f158211542a5855701ed045e047830d08d6154a012c1e9143200941ed86e707ba0c3479583530d5e1acc1118350804b27b44ee8a1f10561fb44b78a111e662dec19f8ac110fe3e4c22a845d164e20a434285532146036c2e68599022e16bc012427b84f6280a141c6f91c2109ee500864f140d09ce23b864f0899039e28b87790efa103c139853d1a12039a123c6810cfe06cc20787e9086a37ec33186910ec5089e2c1870c83bf1b1443b87cd0a3e2a8c440872110ea292c59982ff03e6107c0ef8a7f0b3215220efc2ff03e637cc16341218d8a21dc58490310dc501f6023807d024226620bdc517046d05761e0813507060e041f483eb048e08f435e82cb02f605743b985908243266c1b389a1055240c4428407d808e263c1b388a90bea089c347899b131a04842e389a1055240c4141899310422644362887710fa21d444085a10b462c243e98a6314961d7c3908e790cba1c4c1bd87eb0f4e202403e8957048613d461a82690092077c01242698bd609ec7c442438bd61a0c558407d8f4e1dc42e38047131e04141448953031601f40efc2a302b5076631282af03b21ac412181df04d1090e1458242851317ac023898f17ee3e2c4c5914d132a145c22f87410d0614ec2da841a850716744d04227931a011c4ce89a11fce)) (q (ReplayFast.packedGroup 6 0x178c0ad8dfb0bfe198c04a8029021631c20adc42b0db2107c14e838d02b60bca0efc2c303bd073640384f1039905b6266816c870f06141c783ea85a72ccc1c38b7d158a179429285130f9a0b0436c852705a629b217dc8810e4221dc5998659167229fa0ebc8770f9a21f4531887505f614540eb88c8870f2d6c1c343219536230208dc5110b3e0ecc08d8e0f095a0c821d9c42d084a0c8215fc2430bd6144422f82bf1a2e41ac2da830a8293312c5ad85110bca0e9c2ff8527029217940e3877308c21da21d3c59f0db10e1e5be831c86d70a7c085832302b20d465c482df98e212bc17f8e6f09e20efc095410b8d021b1c43a875f151e2204390887d15f62f3c14f832302b2103c3b7880706a2019c1c682df07de09540c582191b7a042c30a87ce86a30c7404a84b517b50256256809486770aec6ac433389860bfa127c3ed049e0faa191c38f028a0fba190c2410639056636b815907d90bfe25782fe839b199c5ed829d03990bce40382f2863f2ccc56287cd216e2a02187c5491bf50c1e36685490d350bfe04a869e85e7152416fc4f10d9a1a82162c1e106c105662da815917150afe21284a108ae1da2156c9a7136626c469c89a8855727144ba8fb31345087610e906683030ef40c04247857e13aa02bc48b014611dc33d805684570efc6a141b58bc6024434084ef054e08ec0b2418187161b1c2ca822a82cb06d42e6859906f608ca086c6c710ea1d7c29d846111021c8443f882910ee2ccc123816503020432153c66116c5061e43f8829030e16542cc87610b9909e62b48278852b46a42a541f7866607da13cc5071a7a3b9c2f0426d88b616cc61741df8bc60ef40ef426793ca388c4ff41ab835618020b7c4bb08a504ee25c84a681b3172c03840af86223b0c07e80231c66172c04185290a8e128a036c06d109e14cc21f80d9116602bc0b7813a822b07ec08a4265833e15b46af423b8bc619fc558416582ca3a12119c5af083508ae19988810e421d3c1e641938146122c32281930c8d08a6114822b0c620152096cf13010503563d18c850b42147c2c483ad086e08f41c340bba18619ca04fc12d0c5e18cc06a823b055a0d9c15d809f05be0acc37d83d9025e1894318858101762cd42b38bd2825b18cc15682df0862165c1f9848c81ab0ab416f862f0c660c6406a8431046618d417f8051033e15dc37e83f3025908ce06a82df0c5e18cc18c82ab033e1bf429184cf054e366206ac2ad014603520facc1b0c32185c0fa84a481ab0ab4226842108620d9c3c3800710b60e5c11d82bb09160b7c0828e910db622341198d491eca035413c826d0f19035609b81350f620e5c20d84170e9203540d6859d052908ce15683670f0e10c4003883b04760bcc24b40d58c02351c21b409f855a10c419a82df0c6618bc06a8637058a08ec1b382bb013e1c1413382330c6a192c28885e3128108ce0cf856d1abe4104038409f863218bc16f80d5058a18cc159809f084615ec1868705033e15b41338d5f22b201c204fc0510c62027c132823285bf08ec76d832306cd0b1606a8674856b2ccc58482c4855b0ab411d40d584760354156c32100f9035631982ad0ace18bc18c80d5056619c437d83b881ab0c64319862f055a08ec1b3831f06c6159c186819f0dfa1034153802317ce453c2ee84bd01a90ab611d863300fa0c8418f836308620aac2de86fd1a82167431a4267855a099c85942ab847601f4190830c825f1bec1598e59188604ba14acd4505bd08ee4db846713161b0c43b8007134504b609689170bb5087e16683370251068684d8000826704cc3158447146104ce689821f047604cc28b8a01140609ec362830710ed04ce11d821f1a2601f47a58133050206846ac42818042271211dcd1300fa3d2c0998d1307ca145c23b85eb1e9606846d98558843f344c03e8f4b0266087c28b823b08ee17ac31d91230ab108ee03e833912d225ac2f5864f0c76448c748421f87ca0ce44b141a1857a1e1c4ad89c714a2193c43b8b090b2e208480541338862281c50f896f0a2e0ce4092cd59057a272a051c30f02660c3432580a30ae604942dc8d2b0df208ec2ae808b011e050407e821f0aa5022e37c808b011a13fc34481030d661abc0d0862500d60ad210fc08f08e6113c0a683170c1e182400f821f040108ee37c815119da050427f808e824b0c340998573086211dc2f5848b07ca04942d483a706d22084210845f0b7a2f9c28b8787011e09ac11d863f0d060a0430d81e9062e036c2a188170f9211742c8428187ca21043cf8c2e847710845e283e4824b0c3437c83e508ee192c18680a30ae610c42f584890f0e0e4428b81250c4a1c6c305836703760af486087ad05be0b64058833106c63cc40d2c59d06d1049618681330c96028c2b9843108ee0a043c383e50a2e12241c885eb092204941b382bd0932430435f87ad0f420b640dd860b0c46108411786790c82035c1dd9094824b12441f284890d1e171c23b812505de0da421081e706c604c4155808b09fe06941a885dc82630cec024845f0a2e17ac3a08bc51082210c41e85b50b66200409880170476338c14a81ed0e890d4603581a085031e1c1f284770bd6122434785c707660dac1b488210ffa413c210849106c6117c1a880490a2e0f1437886790e8220fc42088430b6a16cc40081310cd2) (q (ReplayFast.packedGroup 6 0x272c46c807d154e08cc4c442d1824e0a5e68986fb0b72155445342578c7a0a5a0e1c30308aa036c54e413d827a0fe409e82571ee601f416881c313950b467b9844b057a16741e642c19ab225a2135c687069e067c03c8be684af04f403e825707f209ac91342578df60f5407785b90282065c12b426b8042411a09ec07d024e04f4135843107ca0aa423b80a30f0e145c2f583971b2d09ae093807d027a09ac144ca07143e145c092426b824e01f409e82f10d1e0be42e380ef104209ac364887710fa21d40038a630ebe26ec4e2895b137e25d43ad82cf0bd6145c7c584f684d70f5437d856d04ca06748b6421b8d8e083643b8007226904f61ea86fb05460c3437d83d50546086c339813d0c9601ec118828911b228444e5896f143e29442f5887710fa21d41f48ad30f92211c53180cb041a0f8c1358ad113121c4464b805a854705042aa81508513086c32582888517001c90142899ba644d210dcd130df60f5423182888297052c4c941ed802e01240f68d210c39065e0cb87050a0e16ec2ae85de8413008422541f18aba141c3828cec83930aec1a941c39f76287a0cac17707063cba0c2c5a10639052e1e989fa826f1be42aa85b90fe6391c26987e4824f001400cc57306ce10c400c888d1d221e1a00cc00508ee0d5c1b38431147215cc2c082a9001220c43d8877500320a2a077c6f907aa086c344819a803b03bc0ca401986ce17f40e185fb084610c4245857d016214ac6f8855706c6108461980b31c8a109c1e14005800a266450c80211385001603e80050012148400c801d14221b1443b8b3314463e6c34b887d179e211c7e18419169a287c3ee8736803b001400c86c510ee2ccc34b807d0b2e052c50640198d1e178c03e80050d8a21dc43e888116662b4c53187210d2e00645088a1f07d22df435e801d13ba049c1cf818504d20b641f781c903860b4c15141278d8a178c1f488771666287c5be88810e4221f453188470f922b4c4e5838b161e09a40e1805b0c02032c32b83ac803b001403e86c510ee2ccc34b801914221664002807d0d8a21dc59986970032178c1f48517140e272c37d851d0a3e1af450f8a1110fa298c347801d026e26dc1ea8ad100f60f8c10640198b2e1c7c505400580fa001436288770032002403e80050d8a21f45318127024316e42aa854b08aa420200ccb33000e1a5c0a589c6800b001400c80990241072e04784ff0fe5006600286f9001201f44ee8019024e16e42aa8ad90a96036c4e58455057a0e2c0e587bb10762dc456389b703d20c4c21d816283972b4c16d80b11b61049e2f18a070a2e0faa00cc9dd143e23642f1807d0b8e262400c86bd0a2e147450386110b72152c4e584551916222c1c58caf10761eb432b8659167e2aa4388861f0c820e1200cc5e300fa0fa46474005801201f400c88b7000a049c02180990bc62ccc003869714fe37ec0e587cd0a2e26fa0e5c1c30396026416084b10b460c7420f84bf1375049e04c80051666001c5d189748033002403e85e300321b2402189ed143e236437c887d10ea0fa45318a4b0d7a145c28f851d0486281c56c812701b6272c4db90c504120c0a00cc07d200600144c48a1f07c2178c5998ad317462df432b86c5143e236443a83e90d7a0b6400c83950e2207c20a5c5e30d8a21dc5848d7b1666197c16888130dc637e40e1814b03e1093e3f7824e84a719ac37182530bf90b4e30087a88083145c8e58a11085e25ba00ec8d9143e472c38086570cb20eb43f583fb0e9a0f3c3d5807d200626243628877166617fc43e8afb10ea002429082f5139634cc15e90c1095232147b380a480130fe4004801d0081009e288838c803b1674912800987da0cdc18f800900fa07dc2ce86c510ee2ccc2888a2313ba3e6c0134009866e1674169809f00fa087c18c83d51c661bf419c896f0012067c4778051213e15dc2048d5d02aa0072169c07d0b3a0b4c50f431f87f20c7c1f6412f87b204ba18fc31f0b3a489218fc3f9063e0fb64c989fb0d8621dc1e9c00713790ea61d48cde863f0c7c19bc59d14310c7e1e9807d0b3a0026630851113da3ae450f845120460c7c4db896f102e20ec43b914d200e090c3648a071a0616d419b800916ad0f4e2ce83d318c2144403e83eb8d920fa643a90c113950b4e36282d310ed0f4e03e84290086087a1e8c5111da5084616181ef1c1629647c587350d061954351849303820842119c6c91ab221f443a851f0a3a298c52587110926090c32a8a5880b7147428f849309021dcc119805a853316d4004413790ee2ccc5be8881026e0a6432b83c28703065c1e9840c84cf099c50441378bc60aec43b887d11022ccc56987a30f92211c3e68c8514c60a6478080cb0a3e450c24984810caa08cc02d8381072a1dca05ac9c3137a2c044dd40ab8586144409b80dd016a02aa1e6cd5913e90ece8a88646853b191c24f864883170ef458c83e903160a74310438f814637fc23b42d3958a167c54b82d2804f1b1c43b859f1666009c6bc8c6305821b64367438d9546131c3e640278d761b1c43b8ad30b361db46bc85e7004e17e416e4323984e1f32119c5ad04650bce2de8be7011e3b0a16fc97b181601346ed4159952e274c4fe897f141a2704547833d053e042c191815905be1c520ebc34703c2031c7508fde81d703ac2f581d6812b) (ReplayFast.packedGroup 6 0x1b0c508815313120294361887715a60ce44e58c770d8621dc2c989fb0bea21fc414887d14c62f3c569833911b22c6c09e8177165e14043288a1e82ef0ce458d82bd11b215d41d681b31a3614043008d590cdd054e02386c31342029402389a100d225bc19c80051422002451186c310ee164c4fd834d07aa081456983e1116611044e582bd163616540a983931aa9054e508896f0d8621fc414859313f604f446c837b079e1e9c3bf81b30bea1b0c43e8a63179e21dc569896f06722844689853313da02c415082dd228e073a09ec5af02fe1c34094cd1313d9049e0e78ea5086d01fe0f98c1b060603840d9404780fe011c034807280ff086c023406980d2268403f89b705760024093821f0d8a21dc4c4887d14c6288c5178875149607bc1818a4d10fe20a45e78ad314220f840b089a1136e00142fa8009144604144e58c770b3216541e388d90cde0dec0c48e750ca901fe09380691342087c36288750ebe28441a783d518f6316c5034069824e00241f081290c5e011c2cb88c5141a26b44bf8ef30d8a16840e282bb149a0db443b887d10ea0ea45518bcf15f6298c52583cf00d20c0c3ea87f702c20a941e580450c3a01fc6128ce308ca11e434f4129824e011c09489c106da25fa094c127008e087c1ea834f04621b1c43b8875000e1d7c62d89be824f049c04f8047027a26dc50886c510ee2b4c09489cb01ee001450888d9040a156c15d85f5186216546878153016206a45358b470726104a0a9cdc71a1d04f60238127013e086a093c047024e04a60948a111396281c15e85ab0a2e318c73485e313da286409bc5931e9627ea094c20d0d85049e1ea836518f10086848828d06cd0026010809f00fa0024093842903ee122423b80a30f0e0cc42f58363229a0f9428b90c1110e290a093c00900fa008404f80ef04d604a410f828c8013008404f807d0012049c17b842909321224246878709220cc40038363102e04dc2108e2307ca11ac0d241379e96063a093c009004201f4093821f0619049e010809f06321bec1ea82b321da10347cc81530de5002603e8021013e0024630812705ee10a424c848904160aa42488331111a0d8c2358d8d07c9049e1868021013e0f5437d807d06320ce410f82b321da0e247cc83b9021225bc4b484d712cd042615986fb04621a1c1ec84d50b89033e0fd81d480e71ce43ff402180e610c40108563014611dc03e82a90bd6033c1f285171b2d033e039830d019e0fe2039c13700fa0a2403e820900e601f40108137024e208409e868f0b8e042417890310d8e21dc43e88751102001c531875f0e4226e44e289bb137e256c2f582690eb6031628b80c4827b01cc0938821026e008403e9031032a1b1c61d887710fa21d4569800714c61d7c2d18695138a26ec4df89750f02117c5478c2f1f1616d4207413780fa04dc50f85eb0302033c039413780e601f410480cf824e208409b407380fa01cc363821b014b281c50f85170bd60fa2039c02100fa049c347807305f223644ee8a1f1e6628444b785eb0d8e0fa428880a5027a26da052c6c7143e17ac1f4851113f62204390887f164e21f4531887715a61af450889dd0a6e0bc44e58cf70716329458783bf05b60fbc59c80b10eba27b4121840f023213b2039c02100fa01cc06780a513ba26dc50f8989057617ac0f7892507d221f443a851114c6292c4fd81c320d5029676380cf00e60414010807d0a42239c647887716122b4c3d285a3074a0aec55b871310d21d2c30080a5063633bc4bb40cf80e6008403e80cf13ba26dc50f8a110bd605dc0c0c9fb0a220faa0bbc8d90a4204f60c089ca819f3b1c0938c7f08921bcc0678d0e80e7008403e812701f204f417c89dd143e272c4c4838b0bd60af449283e914d6144405889fb0ab61d74039413d81f201f40d386c710ee2b4c04d89dd143e272c2f5838b057a0b6c72580b113f6156c039cb0b0869008603e8127027a008403983e508ce0c3428b8477055221a43dd80bf06c613240e484210086124205fc477007a10841bb84910c4a02fa039c02100fa0a24010813d00fa01cc7b986ff06761aa2092c9a9134e0afc4b940bf85662f4c05f8a9e80e701cc2e38021027a01f4093868f1042049409781770bd61b2443b887d10ea2bec3e98a630ebe067428b8a9910d23aac15d85b512b2269c4b981bf88be07b20cec6c910fe2c9c6678875149621f4531887713c226ac4b1897d04860aec8a181ef1ab222ec0248c851e6a147c67081bf0ea105de0928073024e008409e807d1d9a15b40bb8265033a2cd40cf8821025e1bec2f58a9f08160e2459b807104ba096c44f8e11052214bc79781e9016206a416d87b30f5a298c52587230c36230c28b851f0a3a132c46089ab137e1cbc37b412f919a28044d889e713061c94364412580e6049c4108021027a01f4092810982123b346ac8517137e0a2c4b14109940226c44f3810912d1049615986250df605dc097407385f201f4144802180e60fe4039807d004227ec50f85110249008603e80730dfe04f45538021229501ce168830d05a2049c689813d0df601f417c88d9136e287c4f682330c4a0acc2f586c907d2147c03985c10dd61422039c87d14c61bec871815707762a7c37680730ea5055e03d86f1004619e40ab81f484670b4417c81271a2627b450f813d136e))))) (q (q (q (ReplayFast.packedGroup 6 0x447487187ed0b523dcc7d6886720b105164e189af17de27ca096c005187e080a093c00505660d640cf82fc822f018c763401b8aaa001441381d10b6e1bec2dc8ad902220ebc158867d0c720504775801b07ee224a03dc0050df60f547098139022e03f403d8eb68247001437d834507aa384c8b981e90d563ed433c878b022e234a05cc9a713c201a44af4063800a001c1f08c61013202e403186c510ee21d42cb85a10b462ccc5848a4b0d2e1b8c06c8399075a1df409181270b6e08946fd8a7f084614ac2aa810f02533b5c77f4123908e2ccc1b983750f9a2a8c28f85870c92284c2f9898280c7001400382b306b202e437d83e118c20264362887710ea165c2d085a316662c2452586970dc60e24031840702d60eec1eb8a9f098203641cc83ad0efa048c093863917ce175c45b810f1dfe0b0c3858ed714fe27fa093cb330d2e282475681ab1359048e00283591b5903a631884fc81b3001c4e18253075502e6002834503a21b1443b859716662c245048939141502ce002813907aa074437d86dd0e2e042404381230069029614d82550431027e1e08e6c813b10e4002409b800a247c162860e81230c8445e404b800a0d14481804a80eb188c03e848500a60b1c002807d00a6188c1a28f2509a23ec41fe843d09363acc03a860880fb00141a28623056d01ae002834500d60ec4861912f013901d6356831480db3dd4002406985860394364887710fa21d43e68a6314961d7c28d851914b63abc6b683c903e609242e7861711fe1a0c0b64057800a15a4349400d8cbe204c00686e2804300140ee81d301b1002e32f894a801300141a3855502a22b4404385b9004601b42a584f908da0ffc0964007859a00160028431034a015c002807d004210c400584890012113423382bb07ca145c03483570c6613cc3c38205000e0ef43dd88170746296c5988ded06c603a47a584211c4601d444687b10eea0c14753407580fa001421880070fb600842338009089a002c2b18489091618cc52185a30cca062a034c5e32199015e03e8021000a119c218800b09121e1c00387bb16be036c56c83348043001401083e50a2e01f40048477055241942ac4021800a10c40d2800b000a122403e802109320cc4248846b06c500860028009089a10c4005856300fa00842dc878719120d8c139847700ea15642be85eb0cf608f444780b30172212c0c94021861a001603e8021000a015c4fd88950a2221f4531807d0012106484090270c260fa2002c02100fa024400280a511290016048802100d201f41d0800b03ee001444a85a110ee21f444085a316122b4c003809b1112298c3908d2305c226fc00c83ad0a2e426c12391bb071a02c4050852d029e26ea048c00b00fa07dc00280210012015c4e5889507160af4535887d0162298c3ae89ed0242008403e80091446225443f882910fa1f4c5e788d91422017e20c809080af01a403e8021001607dc44a88771612416c1404021801601f44ee81f70d8a21dc00389b88033051c20e814506f5002e0948009001611341b38431004209cc23b82a90f0e17ac33d8007107600641f2851717f21afc3ba8777076610843d08849047208f4471805f0b3a168c368836900ae064c2b484470a6a058405887308033002c2188019013e04a41ea8021229a049c0d2413d8b7215540a88fd68043006404f800b001204f4010849108620d9c3c38007107611dc2268a5303d2380209ec00b08620d9c00c809f025200243c38397089a11dc33d86fd07aa0d5c32f916d05261e32093c6fd0b721bc40048ad90aaa152c26f87e50d1a1d741438e2f1aad006600580190252049c1f28517001211341b384310f0e001c1cb883b08ee17ac3998bf9016210842ce852d06d1049e004800b089a0d9c2188787000e20ec09381a48253002c186401980160062093c5b90aaa152c841847680e709fc6eb404782d2006a022cdcb09f61b22005c00b134201144b783390d8a272c15e80a50012002c4d0804512de0ce4362887d14c6011c2dc8a1f2102356422a85110a9615544fd40458016268402280a50d8501161f98046801701f4005809f008e011403987ff043e027c0238009000e1ce4174857e80e7002c3ff8009000e270c76485e3056901168a68072801701f4034804707c2049c09486c510ee21f443a8b0915a6001c5e78a4b0ebe1a544ba89bf00163b344d181ef149a01140c88a60801726fc4ba8d2300120e742d185170b42256c140831d0c9e19ec167800a8253049c00280090d8a21dc003857f026616740a5412780d2011c09386c510ee21f45848ad3108e001c5318d230d2a168c15585a1063a1e5437e83d50b721bc414086790c9e294c13a8e72824f01a410281271d9a0f8436285a1075221dc43e8b0915a6001c5e78a631a461a544d182812286193c33d858e824f01a4023820507c21b142d0887710fa2c245698bcf14c6348c2d186950dfa0f542dc86f1050219e4825826f14a501a6004899d0d8621dc00389c6808f00240238a230d8621f4531813d136e01a44c48a2f143d01a602389a1027a26dc15d8009144601a436188750ebe21f45318bcf10ee2b4c4b78339000a28442c98e9b154627ec5038127083209442778128824f166410285f511b2106460d8595079e0eb43bf8126827b011c4d0806912de0ce400280091446) (ReplayFast.packedGroup 6 0x21a41d881a302d21444479854d0aae27ea017c03b0009005e01e80630d1e0174017810f0d9221dc43e887510fe22043d187c914c6292c5938721199e005c06a807d024a17ac05c812d04860e4413486e90b42168c0ae8076824b26c44eb8a0116c225a203ec9c50bd6051a00bc05d005e043c36488750ebe21f453187d315f600f403e85c700c617d434781250d9221fc5938ccf11021c8443a875f10fa298c3e98afb10ee1f243d18b09002e0e4473c85a10b4604bc0ae82690f02103c1218a8f13c104be4c1896913ce1cec02480a4802f275c4bb89d1139a25747c5845f151e0b3c00b412592b626fc4dd897508be2a3c0b5410f807a0174017807d00c620840a940c58fea001203ec6c510ee21f443a887f11022c24531875f164e1c840878ccf226a12ac16b83910b2e168c04f8a0b13fa1e041348a8f081d00be002805d007a018c03e86f90b721ca406285550a96032441383df0ce600bc79b40c5807a017403e872908961b2443f8b27199e2204390887d14c621dc5848125018a36441c885a30b3a027c4fa89df04d21e04121840e81931be40e582a280fb017401e80630d8a21dc43e887f11022c245318b270e4201f466780c901aa44d408785970b42168c4e98a0b12fe278c16b83910cba3e2c121809f00ed03563fe800481931b1443b91351612165c2d189d31416479c4d68ead05ae197416180d480bb00f403180c902c201740a7812f01db04142f581470d9221f443a8a6314961d7c81690670a2e117c5478ae71b9608dc5ab827d0b6a0b2c076414f800a07843128a751b0a328c3258ddc80bb05840a780c9007a018c2dc8561022e0174225859d12f626a4809909680bb00140f0862500ba152a0b0c005029e00f4827914d02a7112c2ce86c910ee2b1404888810e4221d43af887d14c61f243d189cf13ea27bc1c886e904d2057454785a3081e06120a7c005019200f403186c510ee21d4525875f029e3b1c7ba8811043a05020a7c005069203ac763814d800a0d248b980d103b638a42998441213d03ae7bd8004819b00141a48f7501990326002803d00c603cc06486f9104202ec0a68f730d9203ac43b887514962bc487d414d8aee1c7205dc0050aee141c1a482ef01761782064c00500c603cc01e86c510ea292c05e80050c460d248be8e510b3a165c06489f0817b165c898403d800a018c03083e10d1e00f405e85c703a205340a9812f0d9217ac43e887510fe051c57d87d314c6292c3af8b27199e02e41218161029e01a48a186f712fa0f240f780490e7d053e4b9814f135505ae16781ec82c325544ac853912c5054e002814d017a074401e86fb00c6018414b85b921c61b2443b887d10ea21fc5318a4b164e333c22586a905861bfc2f588690a22147c4ef90dd02a30eec0ab414d800a02f40e8803d00c6018441081f11ee61b2443b8875149603ac0a88af1029905464ac82c3058105364d8898314020b0c1a941258b3a2582075c877158a02447b980eb137d02f601e806300e2049405e86c910ee052e2cb814193fa145c7564125800a00f4031807100c20f843479135021e165c364887f164e21d4525887d14c62bec505897f1de6278c4d686e91f16012458683e704863384351410f8b2e259205ec06300fb344c7634071800a1bec030834507aa384c03d86ab03d2234c10086c90f16394443e86790c46079201ec00500c6018403881d10b6e00f403c812f0d9217ac43b887d10ea21fc5628a6301220492038c00500c60184038803b1d8e083c036810f025e1b242f58877028e0b0c3e68517017901c600280611c2608c4343807d0b52162c364811f10ea45cc3af8f730b3a40a2031c063013201c43648877161203c622580c59cf23642038c6c5000a018c038814b018a0dc443b88751496050487d90a921a1031643e8a63029601c403180f10b8e318404c868f05e2053400e80c510ea1d7c43e8a630fa62bec43b884716121b8c73c8bfb12ba25dc4e889cd0196053e16781be818b21d43af887d14c61a3c4e2897512b626fc70189bb1f1603120a6c0050df2141c2b488271a79052e031811701e105060028b09166602644e189c514fe2d540dd838906dd01c6362809918c2018c07881170d1e21dc43e8b331612298c34b814100aa007403881471cf204b609689a4828f268c4df817b137501c60028b09166602641a3814700e206ec53f91be80e3001417986f9068e40fc1758fcf01a622bc03891c5218e17741e281fd0d4e0a0a0a3c005138642a44e2401d8df216e42aa8ad90a961f9c808817108da44340a6801c82831be4283916106f904b64e8806912b9045e827800481e31b1443b85971612274c36989c080c71b24002809900c6045c0e88c6110ee21d4599869701e23dcc3918853159203ae43a875f1346271407589bc81e30014630812d10ea21fc43e8a6310ee2ccc34b812503a2051453f8a4b01e205040a382c30aca144428f89f512f643744ef914303820f2422c414793522c044d34141938a26f414289ba81e300142dc81d10df6141c2ae819715263bac0a083f501e10496002875f03a200f403c8f73025e1c8c429814705860b2c0924147934608dc4dd4079800a0d6c0cf807904ad04b63648005024e010c159835903a2318443b887d10ea2ccc531875f028a29fc0dd822903d2186433c8c3f025a)) (q (ReplayFast.packedGroup 6 0x360028597141a0034504404b8022013c46c8a23142201644ee804b00ea27b4365887d10fe2f3c3e9882900bd01d609b8a108097013c02c89dd0022288c50888d914321b1443b887d10fe2ccc5e787d314c620a402589ed182a2f8c0da4059809e284407b804f005e01b4131404f809e016403a80770d8a21d4525875f1d8e00147ba814d044101de008807500b2013c23a8f4b0d8a21dc43e887511022b145e78a4b0ebe1c8405e80cd0b2e05644f840759d8e0164038c00506b6034417581e320fe1124299405d9ef2001202ccec7000a004402786c510ee2c24033802f00da06e402e404f800a004436288771612013c02c8067a26a165c50689d3023a2822027c005009e01664088ec6809f013c02c805d00da3b1a02ec6c510ea1d7c1338eef0bc601744fe817b1359017643a875f1c46100a02cc00506be0f5409c8e33213e3b1c0028087087e3d5a027c005002f3de476340118d1e005c4e58a1f0bd600444ee80590b8e013c4c4805d12de01c403a89ed00ce01dc89991630f7e298c00e407792de27b402485c713ba287c34780c9140e340c09886790d0a1a0c03b87f90cd2059c40f82ce80ef281c28b8d0312de27b450f85eb15061d7c30d900716ae07a40f585a901b6000418b8411011e11bc27f84e30276022a033c0490bd623644fd8b910a2221dc43e8875108e2bec3e98a630236090c03382390536029473983e70c921854250847f0482444203ac96f13121be44ee8a1f0bd6236434785070e52188c4108a071ee6010403486c905920b2c4db887d10ea2204531875f02ce3e2c2e7861b0c2e14fc0f4867901b60c5c1ed826080e3005c02e896f009e262402c85c70022277450f85eb139623643478a1900e227b45c8887d10ea220457d87d314c609645258243023644cc4fd80c9140e340c0b381ec80e328644b789890df2277450f88d90a0e1ca450385170aca1b2416482cb10ee21f443a887f11022ccc5628a630ebe059c7c581490b9e27ec61785690b52175a02ec017009e262402c86f90022287c2f589cb00ba01c403a89b70586045c0204075800a27b446c904f229a27ec50380410d920b2c43e887510fe298c3af82be80e327744e58821017627ec0ec89b680bb005c027898900b200444ee8a1f0bd6272c02e89b71fde144408b89fa80bb286450f88d9022e45344fd8a070d92010443b887f05920b2c5998ac50291013e02c80170022272c02e896f0df2277450f88d9009e1ca40b189ed05860ef4364887710fa21d44348c8514c6292c28f82430079013e4b78a1f0bd623643478a07009e01a44db405d800a005c50f85eb00ba204406a89fb136e2cf4725405d80b2005c50f85eb139601744db82c3022e392c4fd403f8df2141c2bb9161007d01760028a1906be287c2f58117229a030c4fd8f731d721a743634059800e005c00889dd143e272c46c8a1100ba262402c896f1e661b5443e887510fe220457d8a6314961d7c59388290e423e2c8998bf700e201d44f680490486388c08c8593078216542cc880480eb3ccc4b78a110d1e11d407b8d13140e145c2d582cf0b6204ac07d4071800e262450f887d14c63e2c43f8829164e21dc4238b33142217ac46c868f143201c46258595004a032c0b28075010a02dc25f80a10b3217ca03ac5c9030d01c600286c510ea1d7c50c89891422281c08985170b562d4c2cc8947105e159468484b10152071a031c551000901760028017142200444ee80591e6601740f0862500c6015436588751102292c39080d5200a38c45f940638c4a25bc4ee8a1f139603144db82c300c6344c503851717d1018e4fd824b16f501760038005002e01640088f3312de081450889dd143e272c3478a1906961b1c43b887d1102165417d8b33108e298c390805d004a0d1c53f80cb03760b9c1c4809f04d202044a9405d939623644db900522860e1c1274059800a005c02582631eea48a2025c00514223de407b4011800a005c50f85eb139600440e889b70586012c4b780591312017403189ed1d12010414b8a0680c7287c410804080bb00140e889b70586012c4b78a1f0bd623643478069140e006c0204059800a07444db82c3009625bc37d8a1f0bd6236402189ed1b96281c36485b910ee21f443a90e310d232145318a4b0a3e090c0a8803c8097001450f85b70081004600283e1002e287c4e5868f142200444f6804b00c2262402e896f00e226dc0f780490d923cd443e887515f61f4c5318a4b07ce139c7c58059161901764f68a1f0bd601744db82c303de01040368a070a2e16ac6d4405d800a287c2f58e13027208c40f480db140e340c765404b9422287c2f589cb11b22864364887710fa21d44408a6314961d7c91482431c46281c03d806d136e25bc1618869190a147c01e83bb0caa124c0db804b03822622025c0050df60d644818717034623cc0448156807b0b0c586830101c20922008c0051422287c017896f002201844c4803d136e0b0c0208d13119e281a020cd5b13f500f6002806100f6012c03a4011805e25bc50886fb07c2287c2f588d90d1e2864364887710fa21d45998afb14c6292c01e8989189601044db8011173e0b0c52c851f0a3a19e41dd8c370421010600286fb068a384c3558201023e048c61f403d800a1bec50f82b30dba03a44db90e900820b0c2028717140e) (q (ReplayFast.packedGroup 6 0x22473c8391003208ac050809f081e2a3c13d40a192be25544b18c7d18e217dc7344089800e25744e6897713a20124167818d0181021600281e121f20204850848e80ff0014827805c80eb0014005804b209e004401d805b0d8a220439088750ebe21f453187d315f621dc58485c7138e27644b589e9072239e404f864b00ba280c22f8a8f03da26140f090f90102123a02ec0050aaa2b6407e852b104e05bc45c405b80162084025400b802200ec02586c510ee21f443a8b331612298c52586970b42168c02e800b0dea045c045865f0dc6396c02d8d25010a0b0c1bd83ad00fe178c3008a3680b7004402585e323a2051c2118d7280170174008803b0d8a21dc58485a30b422ccc34b887f164e21f45318bcf0096045c02d80751a4a0c7443b8b09010a220439088750ebe2ccc005808913aa27fc1c8809f151e08ac207408990ea1d7c43e8a63179e21dc584865f023a03fc865887913a1002e0038555004a002c8df4075800a1a5c4e189b912b626ec76485e301fe204c3cb86e304a606ec1c4831d207e0bb42078975016205f405b405b800e0044362887d14c621dc5848b3310ea28544e389d900b6178c73c82c91b960094501405d802200ec36288771612168c2d08b330d2e21d4525887d14c62f3c02585c708ea015c0d480890dea017404580751a4a04741d689a50c02178c769408b938e27642bc89b30eaa2b62044c04b002200ec36288771612015c0d4856908ea168c2d08b330d2e21f45318bcf10ea171c08b805b00ea34941bd807b0102021436288750ebe21f45e788771666022400589fe811320241678a8f036613c434f8d4b1f8902164ae811d12cd02060028347022901ee2b485b915b203f46888db11dc20a5203ac0070d2e270c4dc8ec90bc603fc40982531a5e00a202dc0070b46168434b875f142a271c4ec85e304a60e4473c8b5504ee0c741d6802510aa18045018723151e0b2c11f841e808f001437e806b09a201bc138403b8076012c008804700ea1b1443b88751496016c03d81170d8a011c03e806905861b1443a875f0102145c6ac8af481031b1443b884704f6280447185871ab101f600281170dfa16e42aa8ad90886436c0888ee903c60ebc176407b8022012c362887710ea292c02d875f022e268c4ad807b028e26fc7f986b9036101ee00281170dfa155456c90db05563ba4172405b800a045c37e89c71366016c16181e106b23d3c1758517140616e42aa90db1dd501d60258821007501a643b8847161222b44d88ff90cf6217c2f588e30736161c0d7405b938e26cc4b58985058607bc1a98eaf0c0e280a023c0050dfa0d141ea8e1300d602b40f484d1080e01bc224838904e2081c44686e30c96026a01dc04b0076045c0088059008e1b1443b8b0907c2017c69285a116661a5c43a875f149621f402d806900e626bc4ff84f513c901ce0038a63179e197c40980ff2196168c18e837b075a103c3be82cf1356195409440698aaa01ca02dc96712b201a42f182c30aaa372c4b14047800a1bf450a89c7136627a416182351406155456c809321b601b4023910d104500ee002801100960164362805b10ee2c241f0805f1a4a16842b4803b16661a5c43a875f108e01a40398fc318c2013c1cd83ad00ae06a43008a370586214c1bc89b1059e0a72039c87d14c621dc59985b90a96002c22a8baf142501a6005896680bf00442d086c510ee2ccc34b8b0913863b242f186e30b46036202dc005009615a401d801110ee2ccc34b887d14c61bf450a89c7136625ac2f18069140616e40c1854b153e11545c386f080b3001437e834507aa02b42038389009f4154362404b809e284407b804f009600444e5896f00b2277451186cb11021c8443f882910ea1d7c43e87d3179e284446c805b00e626dc74d8a071a26017a039c0051446236403989890872017a039c8d910f63c543968b2f18e1016e003804f0022272c025896f00b227745088a2311b2286402d81df136d016e008804f1396012c4b7805913ba288c365887f105221f43e98bcf1422236402d805f80be27b202dc04f0022272c025896f00b227745088a230d9628642ca85e30a4221d43af887d179e21dc59988d908ea016c503851716a616ac7108599151e118416785e901be043420f830680b7001c50c80251bf6108c6884059942203dc51186cb10ea1d7c525887d14c62f3c43b87c91422016403a89ed182a166403b89b7058601cc1618a2311b2106450f825118363564121805a80ef001470981e91d5101d65088077136e3a6c03a4077800a284409c80db16a601d66898a0680b3288c365887f105221d43af887d14c62f3c43b8b331422236450c85e300b226dc1268e9b0a3e147403a89ed182a08ec15382270b3205fc384866316922f7a03aca070aae14ac2118b4c80b300145118e1303d22cbc7c9404f8b2e00440278a0d13a62704362839110ee2c2442f8a0a809f012c02780110d8a21fc5938ccf10ea292c43e8a63179e21dc5848597141a27044b289e31a4a168402c89ad05862a8c46b86db0b460dec32a830101ba00f2027cec7009e0044362887710fa298c2cb8a0d00b2344c0a04059800a384c0f49024809f012c00886c510ee21f443a8b331612298c5258697226a00342cb8a0d141225944d685a11a4a178c16185a30e460dec1d6807f0c01) (ReplayFast.packedGroup 6 0x12c2e38475004a2774365887710fa21d44408b33158a2f3c525875f0e42059c5b08a8f136e009c4fd859f008a2864015898903c243e431590a101621c62015c29f02160d42013c96f004a2774365887514962d8444081670ad2288c36588750ebe2a3c28b8cc9000a15a44db86cb11021c8443e8a6310ea236450c85e30bd2318c1658027131213142e7882704e208ac1c490f0804f28642f186cb11021c8443a875f10fa298c43b8b3311b20a7c013853f201e2b1c13e80db036607a4207831707760c240a1802b061d009e23085cf06164772012c96f0a2e00944db80e505861b2443b887500e61f32012c0051c2607a420c8ab3204d0066000800b12de004451189cb11b2012c00c89ed004a2774365887710fa21d44408bcf14c6292c390812113f6166c2cf802d136e401416180ab1546009c01e83ad1cde1b6a016c005144627b43658877166627ec017887d0fa62f3c43a88d903ae262420c8a1f0bd6194c08d4025800a106450f802d000a1bf44f685b90aaa2b642a5844301b6024c22a811102f242040378841010e2c9c673898880330004005896f0022288c4e5804b0b8e11d400c89dd008227ec5bd851110ee21f443a8881179e298c390859f004a01344db82c310d2287a026c00513ba25bc5118b7b10fa298c5e7847511b2171c0eb8989053e106450f908118e2194c1994025800e2ccc28888d9143209342f1859b0bd200943e68dfb01fe0b2c0ad404193ba16e42ae8a230a9611546898a1916f6178c43e8a63165e185a00cc0050832287c00c802d8d92010443e82c314c626dc3f190268033001437e85b90aba2b64438854b01b643a422a81010de242040378f7d1086021c0ff87c3131200b44db400b8022000400c800b00771b2c43e8a631fe1002e00280010032281c008804b1396002c4ee8a2311b2171c23a803b13f61b5443b887d10ea22045998bcf0ebe1c845478045143203cc1b58988808b001c3af8a8f0a2e178c2cd85e916fe0b2c04a8065074e406a01dc11700950066008804b0002272c00589dd0b72158400c806d13f61b1443b88751666292c0178059136e11a45b8402f800e144450c8eb9049a00946fd4019800a012c00880011396002c03189b70586045c4fd86c50a9e144443b80f323961f32005ca2311b200bc02d83f313da26dc0228a0680031674000800b1ee6013c008803b009a1b1443f8b27199e225c2d088810e4221d43af887d14c621dc58489cf137a277c4f789611cf239f41c8845f16ae2a3c00c822b19b20682005c59d000a013c008803b009a1b1443f8b270002333c44b85a111021c8443e8bcf10ee2c2400589cf137a277c4b080751cf239f41c881d70032168c115809f1c9e31c418e84e9081d013e2ce800100220134362804f10fa298c370404f8b3a013a02cc005001e0d84071404f800a012c2b085b90022000401d88970d8a2204390887d179e21dc5848075009e003c4bd404d8b3a000402c8011007601343638877158a0244440872110ea1d7c43e8bcf1612225c23a804b0b8e273c4de89ef12c20e440b38e7d1cf2168454780190b461b3417f4059800a0044000803b112e002c025855d00b2075c2ce8075827e273a02cc04b0b72000472786c510ee21f44408b09179e1c842ce804f8076013c2d080010096273c45e89bd1cf20e4414f8d2500320fbc2ec8c70809f00040088896809b0014008803b00160004079892c8077002c0008011009e00ec364887710fa21fc5e78a63164e333c44b80590b4207e45848d2507c201d42ce89a913ea013451791432096168c3834075800a0d140638e12807700ec008804b0002002c027805f0d8a21dc584859d000a26a44fa82df048a217a01dc01100960004005804f00be00ea039ca4b0ebe12da02fc0050dfa0d141ea8e13027201ac05680c71ce21344570838103c2047c2228ee5011a0a3c2388f0f0de1013e0258001002200bc02d804f0d8a21dc562805907e602442ce89df135201144f740598002112a027c0110096016c000803b938e27dc4d985110d8e0b0c7a7887680170004008800b0d8a00c643b8b090b3a36444de89f3023a27da005c0730022012c000805900160f8402f803b0d9221dc5848d2516661a5c43a8a4b10fa2f3c2d08fc318c2013c0a285fb07361674156803106f6277c026872680e70f8400880010096016c02f86c510ee0fcc7b9859d13520b0c191405b800a067c1ad86fd07aa02b4570403b87c20044000804b005e016400585a100be1b1443b887d10ea2ccc525875f0d2e00ec5848d25166616744f9807312c100ee37e855d1f86167467689f509ca47e2005c011000228544e389f71366178c1e840018096004401d800b00b61b1443b887d10ea21fc4408b0914c6292c3af8b270e4201d403f808b0b42022466780a11a4a02940548e790722183400c822b12b226ac3a08c0921362a3c2f78000815326944e8804585860112052c95f139a203c4d340a19372256c4dd89a30e1e26fa044c0050aaa2b644138f3700de114c0b988b880ff001403a803b00b61b1443a8a4b0016204403f806d01da43ea03fc01100761b1443a8a4b00ea0aac87e4075800a004401d805b0d8a2204390887f164e21d43af887d179e21dc584800b0096171c82780750b4201fc2bf80851a4a333c29085a3063a0dec1d687710e96)))) (q (q (ReplayFast.packedGroup 6 0x1eec03540138002045c410836300261082021c00101060164233801b00c212441f084770bd61a3c14b81f100f21e1c04b836908420d8c001851100860ca402487590f761dd41e48135211e0384436406b86a60d8a021c00100ee0124233832903de025c3c385eb0c52010c5a88b9d21ca1e2406e83c70d06129410b8215037a1a8a00dc0750002006c0d240438002119c3c380971b163aba00dc00101060164233801b07ca145c1ab84770bd6028c03583630086124400984210ad214ac21180971281010e000801b07ca020c02c846706c6039428b84770086108404b84b2803701d400081a50df6020c00d85550b72029c014408380ea000419a407f80ea363c73c40778002122a03ac00108610016179800480e73c4400240718fc20012035c5b7000901a6408800480cf384c002406180c2001201cc0390009017e080800480b30744002404f84260012026c0830009012e8b98004808f02b40024029810e0012003c0070051011687c800480834714002403f83fe001201dd03f000900d66fe800480673b0c00240319ce20012017ce51000900b609c8004804f0d14002402581a6001200fc007068500661758004802f0ebc002401585c60012008c1e1000900361ac800480170d1c0024001800a000418c800d0016057c1168011002a078487c912f214205541c483b704be033c243801701aa3c3444b4017891e001200ac005001a0044000800b00820c6436188772152121a008c00b001a00044ee833f12dd003e0028871011e38cc761873d0621002e000800d00160044000800d0016007c516400b800a002c006800103c22044007804d13f643e4850851105a9003e002800b102200542ce800e802b001400a800b102244bc1c48dcf112e193c37f40158016012c000400f801a3f4c000400b80020034005800f002301142ce803a801f0014000800b002a0034516803b1b2a079a005c001001e003400b804d002200140078001001a013404c904f00020034005804c802f0004006800f009a006432686f50cbe005c08b83b501e1005e0028001001a005c0264019801e00fc0068001009a0264005c3b50015003e0028019001e413c0128f7305e208140828001063231840088a1913f627b45038eb908be066440b883b200e09b414c853e802300340084025800a001c00c904f001e3dcc2e3800d08ea041c01288d91396277450c89fb0daa288c50385e30b3621dc43e887516662f3c531875f0bd22a647e1894714fe432c21580e704820732012c005001a0064083904f00621b0a00cd229000a0064006917303761b0c43b8b0900ce1c0a00cd229000a45cc0f3806d03760e2463081131b9e20cc50c400d800a000418c800d004a013c47d83d51c26009c00c86fd03a202b4035840d080e0ebc01583611ca2080414786f10ba23cdc2ce807e8057011c02f4027800a0034000802511f60f54027831900321bf40e880ad002a3654203401980020034012804f0b2e0062012c005001a0004012802700e604e401c80cd01b628445038b530f3e21fc36a4027801a0004013802b000a003401c8ec7004f01c4012c005001a00040128073027200e406d80f9012500960028001001a009401380390057167403a40279d8e009608b800d004a00042cb8026804b06e4002400d80020034012802b00b21674016402b804a0034015802f1396288c4db82c3244e0fcc00289fb0a2200cc6818cc1143d00be002802b00660034012802f07e6225c22586c310ea1d7c43e8a6310ee28d42ce8ac5012226a44f782c315461252017c0251d8d00ae012812724510096002800d000200bc408806100b200ac0ba8133004a01f4361887710fa21d40348a630ebe0cb416188a112c6257c4b485f109290096000805902ea00ac01286c310fa01a45e7832d11d500be00680010632318401780591fca02640028dcf126a20ca017c005001a00cc03680351396286450389b7005e27b201ac117001a1b0c43b806d029500360028001063204e4045803522be001404586dd001a1b0c43e8a6300ed00d6002808b0dba000418c83d51c66384c09c8903010e023487c84390fea00d40418223015e100477286fd07010236002808700de000418c89031c2607a409c80db011a003450c8a070bc6145c6d58d0304e2024e524921a801b022c00286dd07aa003437e80ad1f863654876400d8d8621dc5998b090019023600283d515d5022e002800106320f54719813901b603e484f808b00b6023490e86c2811b001409c80f900b6036c40886c310ee21d45998b090ebe003490d408b800a2b442858023006603bc059806102121a1c8c684d8808b01144e7407f92f60d044b04075a0c225ea015c02b000100d62248035013501ce4c4832b136d01664db832d12dd013e4c4834112dd01364ee8327136d012e18c80ea808b0cf44bd404192ce0cfc4ea403d800a413c2b48693104e07ec0e98271055e08a201dc9dd067a262200fc14d000a00040af81e71f9e034418c8893003e0c92008c0110ffd00be1618234805b26a419689608057256c19689a2804f25fc19589ac804b26b41968964803325fc1a08964802302645998b090dc62fec0088391139a275414289ce8023270c2f280b480170b5c25540018032000400580110075002e0028001001625bc00c8a070a2e004451189cb11b2) (ReplayFast.packedGroup 5 0xe0008477000e00240018001002a108433d85eb012e003411783e4801b001400080750b2e123403e81a480070054000846708ee19ec2f58083003612445cf81ef1076210c3e1800f0d7a145c00183e500da2b641b180db0f0e0ca4757400980ea001400a8001000e11dc013802d07aa019c06d80090842165c24686fd001a0d840178201051e1bc42d485b90a820f92006c0050dfa009c1ea80470702016c0168ad1033600440228e330046136c018901509be319a004c005000e027404180390055001e000847700120f9428b800d000e003e00a800108ce025c6ec4007800a000403a8015001a00241f2851706ae11dc33d85eb04e61e1c04b877507662de4424823d0472168c471849d000d003600a800500ea000400483e50a2e11dc33d85eb00ce1e1c0f484971076211c43485a305960b240c9400980ea00140008477001212440068597091a1bf42dc83f30f0e0d8c009855515b2110c2a580db0222115400b800f08ce0ca43b3400f800a1bf401383d5008e101a006c075002a0004004849106ae11dc33d85eb001a119c5cf883b1666211c3c38e6b0b463fac0e0851f0325003601680fd007e020c2ae86a4801301d40008005001a003c2cb848d0dfa16e41f980130aaa0024221802121b63bac00c400f802a00140008075040a0d5c23b867b0bd609cc007846701061e1c04b801d06d2000c288883b07662de44a08c1b047210cc2d18006803b00a4037805e801f000403a800f0349006e002800100ea04cc0d24015800a00042264005800a004e03a800103490016000801b0002020c00280d5092211dc08b83630d1e2084210801d07ca004c24485c70f0e04c419786850d06012428b85eb10d20b2c1648035084614cc01286730c1e01cc03880151c52013428288af1dca16fc08140358002117c28b847d0ff2200c3af816715ce169c2c2876a800b01d400081a50002001400dc46708ee17ac00e83e50a2e004c244801b045a0d8c07280370f0d001600080750f0e020c00d836306ae00741f285170b8e028c23b868f0b4616840028491006a10841978b3310d239ac46d82cb084e071a01ac0830df2004c13c400580021e1c178801b06c600741f28083002612240518477040a002c002803d0842015402181bb007600d40aa83c5115e0edc06b81030d4e0102021c00100ea117c1ab85170bd639ac5bc882d106e0b2454181670486131200ec0750002069400080830f0e004c24484770bd62b6406d801b0e520324233822d003a29945b8401b822e020a007c00b0aae003a009c0010106016404b800100360184248808300b2119c02183e50a2e004c23b8003017e)) (q (ReplayFast.packedGroup 4 0x1432004c00100ea005403b83570cbe001c233800309121e1c04b811d07220ef47b187f1111a223c4438bb5106220f45e78aa914fe03fc1bf81ad0901001e03a8001034a01d400a8001001210840038003091211dc2cb848d022e002c1f28085082a1242005c005022e0024001805c8013005403a8001000e000c244809d09220a7c004838f001e216a004c0010145001e03a80150002000c1ab8013000e124432f84890f0e00347a14007800a01d400a8001000e002c041800906ba10841ab865f0006122408b8055009e0ae40f4813d07ca117c563883b001f2c2473c87868013000403a81a5000a000400484910006003c029808306aa0d5c2f185690f0e000403a80150cbe122408e801100fd003e03a80150002003c1f28517001212441ab85e30cbe000c2448787023a01fc3f8888d05960b244188a7f19d606ec02583a706d1003e0008075001e0692008c88f08462f3c902849a801f020c031800300f5003633d8476801301d400081a501060024006808100ad003603a8001002a01dc041800907ca145c00385c70016081423a83570bc6197c17880030912041408b80510aee1e1c078836901ea01fc3f8888f110e2244011842b08660b2c1648bcf04821c8426083a70f8a019400f815a8013001c005872b07ba389a003c3db0065) (q (ReplayFast.packedGroup 1 0x1a4210800300160f92001c001000a01d4004800d092204cc2cb848d00d2000c044400d80ea0014000801508ee09cc0038467000645ec244400b91ba) (ReplayFast.packedGroup 0 0x201d40d280050002005403a8009000e11dc00684910266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465809 : (runProg 6 (evenMask 217) (s2465809,get4 s2465809 0) p2465809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h44 h45 h46 h51 h52 h58 h59 h61 h63 h64 h115 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465809 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z947 u115 115),(R Z4127 u117 117),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1630,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3864,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1132,(R (R Z1825 u44 44) u52 52),(R u51 Z2813 51)⟩,⟨⟨Z522,Z3959,Z522,Z522⟩,(R Z1345 u59 59),Z2048,Z3308⟩,⟨⟨Z749,Z4041,Z749,Z749⟩,(R Z1451 u61 61),Z2274,Z3498⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3735,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z982,Z4162,Z982,Z982⟩,(R (R Z1687 u105 105) u113 113),Z2684⟩,⟨⟨(R u1 Z370 1),Z3903,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1184,(R u45 Z1869 45),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z559,Z3981,Z559,Z559⟩,Z1379,Z2117,Z3339⟩,⟨⟨Z786,(R Z4061 u126 126),Z786,Z786⟩,Z1494,(R u46 (R u45 Z2337 45) 46),Z3539⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3791,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1027 u5 5),Z1727,Z2704⟩,⟨⟨Z446,Z3919,Z446,Z446⟩,(R u57 Z1226 57),Z1958,Z3052⟩,⟨⟨(R u6 Z644 6),Z4000,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,(R (R Z2195 u44 44) u59 59),Z3390⟩,⟨⟨Z849,(R Z4082 u93 93),Z849,Z849⟩,Z1537,(R u127 Z2425 127),Z3578⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3830,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1099 70),(R u51 Z1760 51),Z2765⟩,⟨⟨Z480,Z3943,Z480,Z480⟩,(R Z1295 u58 58),(R u71 Z2004 71),(R u46 Z3178 46)⟩,⟨⟨(R u7 Z703 7),Z4021,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,Z2256,Z3439⟩,⟨⟨Z886,Z4103,Z886,Z886⟩,Z1587,(R Z2487 u110 110),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z959,Z4140,Z959,Z959⟩,Z1636,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3874,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z1831,(R u127 Z2840 127)⟩,⟨⟨Z529,Z3965,Z529,Z529⟩,Z1354,Z2059,Z3318⟩,⟨⟨Z760,(R Z4046 u126 126),Z760,Z760⟩,Z1481,(R u46 (R u45 Z2283 45) 46),Z3508⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3762,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z998,Z1699,Z2688⟩,⟨⟨(R u1 Z382 1),Z3907,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1196,(R u6 Z1912 6),Z2892⟩,⟨⟨Z574,Z3986,Z574,Z574⟩,Z1383,Z2158,Z3359⟩,⟨⟨Z792,Z4066,Z792,Z792⟩,Z1500,Z2382,Z3547⟩⟩,⟨⟨⟨Z161,Z3805,Z161,Z161⟩,(R u6 Z1063 6),Z1736,(R Z2725 u61 61)⟩,⟨⟨Z454,Z3925,Z454,Z454⟩,(R u57 Z1234 57),(R u7 Z1976 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4007,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1404,Z2214,Z3413⟩,⟨⟨Z860,(R Z4087 u93 93),Z860,Z860⟩,Z1546,(R u46 Z2437 46),Z3591⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3835,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1105,Z1774,Z2770⟩,⟨⟨Z490,Z3947,Z490,Z490⟩,(R (R Z1318 u89 89) u122 122),Z2017,(R u127 Z3247 127)⟩,⟨⟨(R u71 Z717 71),(R Z4027 u117 117),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,Z2260,Z3462⟩,⟨⟨Z898,Z4109,Z898,Z898⟩,(R Z1609 u64 64),(R u57 Z2497 57),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z973 u52 52),(R Z4145 u126 126),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1640,(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3879,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,Z1841,Z2862⟩,⟨⟨Z548,Z3971,Z548,Z548⟩,(R (R Z1371 u89 89) u123 123),(R u57 (R u45 Z2070 45) 57),Z3322⟩,⟨⟨Z769,Z4051,Z769,Z769⟩,Z1485,(R (R u45 Z2302 45) u61 61),Z3514⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3778,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1002,Z1707,Z2692⟩,⟨⟨Z421,(R Z3911 u93 93),Z421,Z421⟩,Z1204,(R u46 (R u6 Z1923 6) 46),Z2907⟩,⟨⟨Z580,Z3990,Z580,Z580⟩,Z1387,(R (R Z2167 u105 105) u122 122),Z3376⟩,⟨⟨(R u1 Z802 1),(R Z4072 u117 117),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,Z2387,Z3566⟩⟩,⟨⟨⟨Z187,Z3818,Z187,Z187⟩,(R u6 Z1073 6),Z1744,Z2756⟩,⟨⟨Z463,Z3931,Z463,Z463⟩,Z1274,(R u71 Z1988 71),Z3097⟩,⟨⟨(R u70 Z670 70),(R Z4011 u126 126),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1408,(R Z2221 u123 123),Z3424⟩,⟨⟨Z870,Z4092,Z870,Z870⟩,Z1565,Z2468,Z3606⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3841,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1118 7),(R Z1796 u115 115),Z2791⟩,⟨⟨Z503,(R Z3951 u93 93),Z503,Z503⟩,Z1322,Z2033,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R u71 Z729 71),Z4032,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1426,Z2264,Z3470⟩,⟨⟨(R u51 Z911 51),Z4115,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1616,(R u57 Z2505 57),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z977 u52 52),(R Z4151 u126 126),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1650 1),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3897,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1172,Z1850,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z553 u44 44),(R Z3975 u126 126),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1375,(R u57 Z2078 57),Z3331⟩,⟨⟨Z777,Z4056,Z777,Z777⟩,Z1490,(R u46 (R u45 Z2333 45) 46),Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1013,Z1720,(R Z2696 u115 115)⟩,⟨⟨Z433,Z3915,Z433,Z433⟩,Z1213,(R u70 Z1941 70),(R u57 Z2926 57)⟩,⟨⟨(R Z601 u5 5),Z3994,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1391,Z2185,Z3384⟩,⟨⟨(R u65 Z821 65),(R Z4077 u93 93),(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1532 u93 93) u126 126),(R u127 Z2414 127),Z3572⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3826,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1079,(R u51 Z1749 51),Z2760⟩,⟨⟨Z472,(R Z3935 u126 126),Z472,Z472⟩,(R Z1291 u58 58),(R u71 Z1999 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 Z691 7),Z4017,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1412,Z2252,Z3433⟩,⟨⟨Z878,Z4098,Z878,Z878⟩,(R u127 Z1570 127),(R Z2483 u110 110),Z3614⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3860,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1126 7),Z1806,Z2806⟩,⟨⟨Z510,Z3955,Z510,Z510⟩,Z1334,Z2039,(R u127 Z3298 127)⟩,⟨⟨Z739,Z4036,Z739,Z739⟩,Z1433,Z2268,Z3488⟩,⟨⟨Z925,Z4120,Z925,Z925⟩,Z1621,Z2551,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3660,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z950 u115 115),Z4128,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1633,Z2579⟩,⟨⟨(R u71 Z308 71),Z3866,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),Z1826,(R u51 Z2818 51)⟩,⟨⟨Z526,Z3960,Z526,Z526⟩,(R Z1346 u59 59),Z2049,Z3309⟩,⟨⟨Z751,(R Z4043 u117 117),Z751,Z751⟩,(R Z1452 u61 61),(R u46 (R u45 Z2277 45) 46),Z3500⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z984,(R Z4163 u126 126),Z984,Z984⟩,Z1693,Z2685⟩,⟨⟨(R u1 Z373 1),Z3904,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1186,Z1879,Z2887⟩,⟨⟨Z560,Z3983,Z560,Z560⟩,Z1380,(R u46 Z2124 46),Z3341⟩,⟨⟨Z787,(R Z4063 u93 93),Z787,Z787⟩,Z1496,(R u46 (R u45 Z2339 45) 46),Z3543⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3792,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1056 u69 69) u93 93) u117 117),Z1730,Z2707⟩,⟨⟨Z450,Z3920,Z450,Z450⟩,(R u57 Z1229 57),(R u7 Z1965 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4001,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1399,(R Z2196 u59 59),Z3403⟩,⟨⟨Z854,(R Z4083 u93 93),Z854,Z854⟩,Z1539,(R u127 Z2427 127),Z3579⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3831,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u70 Z1100 70),(R u51 Z1763 51),Z2766⟩,⟨⟨Z481,Z3944,Z481,Z481⟩,Z1309,Z2005,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4022,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,Z2257,Z3441⟩,⟨⟨Z889,Z4105,Z889,Z889⟩,Z1590,(R u57 (R u51 Z2490 51) 57),Z3623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z962,(R Z4142 u117 117),Z962,Z962⟩,Z1637,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3875,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),Z1835,(R u127 Z2841 127)⟩,⟨⟨Z532,Z3966,Z532,Z532⟩,Z1356,Z2060,Z3319⟩,⟨⟨Z761,Z4048,Z761,Z761⟩,Z1482,(R u46 (R u45 Z2285 45) 46),Z3509⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3763,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z999,Z1701,Z2689⟩,⟨⟨Z391,Z3908,Z391,Z391⟩,Z1198,(R u6 Z1918 6),Z2895⟩,⟨⟨Z577,(R Z3987 u93 93),Z577,Z577⟩,Z1384,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3372⟩,⟨⟨(R u1 Z795 1),Z4067,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1502,(R u45 Z2383 45),Z3550⟩⟩,⟨⟨⟨Z162,Z3806,Z162,Z162⟩,(R u6 Z1065 6),Z1741,Z2753⟩,⟨⟨Z457,Z3926,Z457,Z457⟩,(R u57 Z1235 57),(R u7 Z1977 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4008,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1405,(R (R Z2217 u105 105) u123 123),Z3415⟩,⟨⟨Z863,(R (R Z4088 u93 93) u126 126),Z863,Z863⟩,(R Z1558 u63 63),(R u46 Z2450 46),Z3593⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3837,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,Z1777,Z2771⟩,⟨⟨Z493,Z3948,Z493,Z493⟩,(R (R Z1319 u89 89) u122 122),Z2019,(R u127 (R u125 Z3251 125) 127)⟩,⟨⟨(R u71 Z720 71),Z4028,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,Z2261,Z3463⟩,⟨⟨(R u51 Z902 51),Z4110,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1610 u64 64),(R u57 (R u51 Z2499 51) 57),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z974 u52 52),(R Z4148 u117 117),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1644 1),(R u51 Z2610 51)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3881,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,Z1847,Z2863⟩,⟨⟨(R Z550 u44 44),Z3972,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2072 57),Z3324⟩,⟨⟨Z771,Z4052,Z771,Z771⟩,Z1486,(R u46 (R u45 Z2330 45) 46),Z3515⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3780,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1003,Z1710,Z2693⟩,⟨⟨Z424,(R Z3912 u93 93),Z424,Z424⟩,Z1207,(R u6 Z1924 6),Z2909⟩,⟨⟨(R u45 Z590 45),Z3991,(R u45 Z590 45),(R u45 Z590 45)⟩,Z1388,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3378⟩,⟨⟨(R u1 Z804 1),Z4073,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1529 u93 93) u126 126),(R u45 Z2393 45),Z3568⟩⟩,⟨⟨⟨Z188,Z3823,Z188,Z188⟩,(R u6 Z1074 6),Z1745,Z2757⟩,⟨⟨Z466,Z3932,Z466,Z466⟩,Z1277,(R u71 Z1991 71),Z3098⟩,⟨⟨(R u70 Z673 70),(R Z4012 u126 126),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1409,(R (R Z2222 u105 105) u123 123),Z3425⟩,⟨⟨Z873,Z4094,Z873,Z873⟩,Z1566,Z2470,Z3610⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3854,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1120 7),(R Z1798 u115 115),Z2792⟩,⟨⟨Z504,(R Z3952 u93 93),Z504,Z504⟩,Z1327,Z2034,(R u127 Z3295 127)⟩,⟨⟨(R u71 Z730 71),Z4033,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1429,Z2265,Z3472⟩,⟨⟨(R u51 Z913 51),Z4116,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1617,(R u57 Z2506 57),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,(R Z4158 u117 117),Z978,Z978⟩,(R u1 Z1656 1),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3899,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1174,Z1851,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z554,(R Z3976 u126 126),Z554,Z554⟩,Z1376,(R u57 Z2080 57),Z3333⟩,⟨⟨Z778,(R Z4058 u117 117),Z778,Z778⟩,Z1491,(R u46 (R u45 Z2334 45) 46),Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,Z1721,(R Z2697 u115 115)⟩,⟨⟨Z437,Z3916,Z437,Z437⟩,(R u57 Z1220 57),(R u70 Z1944 70),(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z3995,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,Z1392,(R (R Z2191 u44 44) u59 59),Z3385⟩,⟨⟨Z845,(R Z4078 u93 93),Z845,Z845⟩,Z1534,Z2415,Z3574⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3827,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1091 70),Z1751,Z2761⟩,⟨⟨Z474,(R Z3936 u126 126),Z474,Z474⟩,(R Z1292 u58 58),(R u71 Z2000 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z694 7),(R Z4018 u93 93),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1413,Z2253,Z3434⟩,⟨⟨Z880,Z4099,Z880,Z880⟩,(R u127 Z1578 127),(R Z2484 u110 110),Z3615⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3861,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1127 7),(R (R Z1820 u44 44) u52 52),(R u51 Z2807 51)⟩,⟨⟨Z516,Z3956,Z516,Z516⟩,Z1336,Z2042,(R u127 Z3299 127)⟩,⟨⟨Z742,Z4037,Z742,Z742⟩,Z1436,Z2269,Z3489⟩,⟨⟨Z926,(R Z4121 u126 126),Z926,Z926⟩,Z1625,(R (R Z2562 u52 52) u58 58),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3680,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z951,Z4129,Z951,Z951⟩,Z1634,Z2583⟩,⟨⟨(R u71 Z309 71),Z3868,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),Z1828,(R u51 Z2819 51)⟩,⟨⟨Z527,Z3963,Z527,Z527⟩,(R Z1347 u59 59),Z2051,Z3310⟩,⟨⟨Z755,Z4044,Z755,Z755⟩,(R Z1453 u61 61),(R u46 (R u45 Z2278 45) 46),Z3501⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3760,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z985,(R Z4165 u126 126),Z985,Z985⟩,Z1695,Z2686⟩,⟨⟨(R u1 Z377 1),Z3905,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1187,(R (R (R Z1902 u69 69) u109 109) u117 117),Z2888⟩,⟨⟨Z566,Z3984,Z566,Z566⟩,Z1381,Z2126,Z3351⟩,⟨⟨Z789,Z4064,Z789,Z789⟩,Z1497,(R u46 Z2341 46),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,Z1731,(R Z2721 u61 61)⟩,⟨⟨Z451,Z3923,Z451,Z451⟩,(R u57 Z1231 57),(R u7 Z1967 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),(R Z4005 u117 117),(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1402,Z2203,Z3408⟩,⟨⟨Z856,(R (R Z4085 u93 93) u117 117),Z856,Z856⟩,Z1540,(R Z2430 u109 109),Z3581⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3832,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),Z1768,Z2767⟩,⟨⟨Z484,Z3945,Z484,Z484⟩,Z1312,Z2011,(R u127 (R u125 Z3240 125) 127)⟩,⟨⟨(R u7 Z706 7),Z4024,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,Z2258,Z3443⟩,⟨⟨Z894,Z4106,Z894,Z894⟩,Z1595,(R u57 Z2493 57),Z3627⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z965,Z4143,Z965,Z965⟩,Z1638,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3876,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),Z1837,(R (R Z2855 u115 115) u117 117)⟩,⟨⟨Z533,(R Z3969 u117 117),Z533,Z533⟩,Z1365,Z2063,Z3320⟩,⟨⟨Z763,(R Z4049 u93 93),Z763,Z763⟩,Z1483,(R u45 Z2289 45),Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3775,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1000,Z1704,Z2690⟩,⟨⟨(R u65 Z396 65),Z3909,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1200,(R u46 (R u6 Z1920 6) 46),Z2901⟩,⟨⟨Z578,(R Z3988 u93 93),Z578,Z578⟩,Z1385,(R (R Z2165 u105 105) u110 110),Z3373⟩,⟨⟨(R u1 Z798 1),Z4069,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1505,(R u45 Z2384 45),Z3563⟩⟩,⟨⟨⟨Z163,Z3816,Z163,Z163⟩,(R u6 Z1069 6),Z1742,Z2754⟩,⟨⟨Z459,(R Z3929 u117 117),Z459,Z459⟩,Z1269,(R u7 Z1978 7),Z3095⟩,⟨⟨(R u70 Z661 70),Z4009,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1406,(R (R Z2219 u105 105) u123 123),Z3417⟩,⟨⟨Z866,Z4090,Z866,Z866⟩,(R Z1559 u63 63),(R (R Z2460 u44 44) u64 64),Z3596⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3839,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),Z1783,Z2776⟩,⟨⟨Z495,Z3949,Z495,Z495⟩,(R (R Z1320 u89 89) u122 122),Z2025,(R u127 (R u125 Z3252 125) 127)⟩,⟨⟨(R u71 Z721 71),Z4029,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1422,Z2262,Z3467⟩,⟨⟨(R u51 Z905 51),(R Z4111 u126 126),(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1612 u64 64),(R u57 (R u51 Z2502 51) 57),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z975 u52 52),Z4149,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1647 1),(R u51 Z2613 51)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3895,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1168,Z1848,Z2869⟩,⟨⟨(R Z551 u44 44),Z3973,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1373 u123 123),(R u57 Z2074 57),Z3327⟩,⟨⟨Z772,Z4053,Z772,Z772⟩,Z1487,(R u46 (R u45 Z2331 45) 46),Z3517⟩⟩,⟨⟨⟨Z88,Z3782,Z88,Z88⟩,Z1004,Z1715,(R Z2694 u115 115)⟩,⟨⟨Z425,Z3913,Z425,Z425⟩,Z1210,(R u46 (R u6 Z1925 6) 46),Z2910⟩,⟨⟨(R u45 Z596 45),Z3992,(R u45 Z596 45),(R u45 Z596 45)⟩,Z1389,(R (R Z2169 u110 110) u122 122),Z3380⟩,⟨⟨(R u1 Z806 1),Z4074,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1530 u93 93) u126 126),(R u45 Z2395 45),Z3569⟩⟩,⟨⟨⟨Z189,Z3824,Z189,Z189⟩,(R u6 Z1076 6),Z1746,Z2758⟩,⟨⟨Z468,Z3933,Z468,Z468⟩,Z1280,(R u71 Z1993 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4015,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1410,Z2250,Z3427⟩,⟨⟨Z875,Z4095,Z875,Z875⟩,(R u127 Z1567 127),Z2479,Z3611⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3858,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1122 7),Z1799,(R (R Z2800 u117 117) u126 126)⟩,⟨⟨Z506,Z3953,Z506,Z506⟩,Z1328,Z2035,(R u127 Z3296 127)⟩,⟨⟨(R u71 Z732 71),(R Z4034 u93 93),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,Z2266,Z3477⟩,⟨⟨(R u51 Z916 51),(R Z4118 u117 117),(R u51 Z916 51),(R u51 Z916 51)⟩,Z1619,Z2541,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,(R Z4159 u117 117),Z979,Z979⟩,Z1661,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3900,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1178,(R u45 Z1860 45),(R Z2883 u64 64)⟩,⟨⟨Z556,Z3979,Z556,Z556⟩,Z1377,(R u57 (R u45 Z2081 45) 57),Z3335⟩,⟨⟨Z781,Z4059,Z781,Z781⟩,Z1492,(R u46 (R u45 Z2335 45) 46),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1022,Z1722,(R Z2698 u115 115)⟩,⟨⟨Z440,Z3917,Z440,Z440⟩,(R u57 Z1223 57),(R u70 Z1947 70),(R u57 Z2928 57)⟩,⟨⟨Z633,Z3996,Z633,Z633⟩,Z1393,(R (R Z2193 u44 44) u59 59),Z3386⟩,⟨⟨Z846,(R Z4079 u93 93),Z846,Z846⟩,Z1535,(R u127 Z2416 127),Z3575⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3828,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),(R u51 Z1752 51),Z2762⟩,⟨⟨Z477,Z3939,Z477,Z477⟩,(R Z1293 u58 58),(R u71 Z2002 71),(R Z3103 u123 123)⟩,⟨⟨(R u7 Z695 7),Z4019,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1414,Z2254,Z3436⟩,⟨⟨Z882,(R Z4100 u126 126),Z882,Z882⟩,(R u127 Z1579 127),(R Z2485 u110 110),Z3616⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3862,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1129 7),(R (R Z1823 u44 44) u52 52),Z2810⟩,⟨⟨Z519,Z3957,Z519,Z519⟩,Z1339,Z2043,(R u127 Z3300 127)⟩,⟨⟨Z745,Z4038,Z745,Z745⟩,Z1445,Z2272,Z3491⟩,⟨⟨Z929,Z4124,Z929,Z929⟩,Z1627,(R (R Z2563 u52 52) u58 58),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z953,(R Z4130 u126 126),Z953,Z953⟩,Z1635,Z2586⟩,⟨⟨(R u71 Z310 71),Z3873,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),Z1830,(R Z2830 u63 63)⟩,⟨⟨Z528,Z3964,Z528,Z528⟩,(R Z1348 u59 59),Z2054,Z3317⟩,⟨⟨Z758,Z4045,Z758,Z758⟩,(R Z1454 u61 61),(R u46 (R u45 Z2281 45) 46),Z3503⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3761,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z986,Z1696,Z2687⟩,⟨⟨(R u1 Z379 1),Z3906,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1194,(R (R (R Z1903 u69 69) u109 109) u117 117),Z2891⟩,⟨⟨Z572,Z3985,Z572,Z572⟩,Z1382,(R (R Z2141 u44 44) u58 58),Z3353⟩,⟨⟨Z790,Z4065,Z790,Z790⟩,Z1499,(R u46 Z2345 46),Z3546⟩⟩,⟨⟨⟨Z141,Z3803,Z141,Z141⟩,(R u6 Z1060 6),Z1733,(R Z2722 u61 61)⟩,⟨⟨Z453,Z3924,Z453,Z453⟩,(R u57 Z1232 57),(R u7 Z1974 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),(R Z4006 u117 117),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1403,Z2205,Z3412⟩,⟨⟨Z858,(R Z4086 u93 93),Z858,Z858⟩,Z1545,Z2435,Z3589⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3833,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1103 70),Z1773,Z2768⟩,⟨⟨Z487,Z3946,Z487,Z487⟩,(R (R Z1317 u89 89) u122 122),Z2016,(R u127 (R u125 Z3241 125) 127)⟩,⟨⟨Z709,Z4025,Z709,Z709⟩,Z1419,Z2259,Z3446⟩,⟨⟨Z896,(R Z4108 u117 117),Z896,Z896⟩,Z1601,(R u57 Z2496 57),Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z4144,Z972,Z972⟩,Z1639,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3877,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),Z1839,Z2859⟩,⟨⟨Z535,(R Z3970 u117 117),Z535,Z535⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2067 57),Z3321⟩,⟨⟨Z768,Z4050,Z768,Z768⟩,Z1484,(R u45 Z2291 45),Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3776,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1001,Z1705,Z2691⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3910,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,(R u6 Z1921 6),Z2906⟩,⟨⟨Z579,Z3989,Z579,Z579⟩,Z1386,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3375⟩,⟨⟨(R u1 Z800 1),Z4070,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1518,(R u45 Z2386 45),Z3564⟩⟩,⟨⟨⟨Z164,Z3817,Z164,Z164⟩,(R u6 Z1071 6),Z1743,Z2755⟩,⟨⟨Z460,(R Z3930 u117 117),Z460,Z460⟩,Z1272,Z1979,Z3096⟩,⟨⟨(R u70 Z667 70),Z4010,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1407,(R (R Z2220 u105 105) u123 123),Z3422⟩,⟨⟨Z868,Z4091,Z868,Z868⟩,(R Z1560 u63 63),Z2466,Z3602⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3840,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),(R Z1795 u115 115),Z2778⟩,⟨⟨Z500,Z3950,Z500,Z500⟩,(R Z1321 u122 122),Z2028,(R u127 (R u125 Z3253 125) 127)⟩,⟨⟨(R u71 Z726 71),(R Z4030 u126 126),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1423,Z2263,Z3469⟩,⟨⟨(R u51 Z907 51),Z4113,(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1613 u64 64),(R u57 (R u51 Z2503 51) 57),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z976 u52 52),Z4150,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1649 1),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3896,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1170,Z1849,Z2875⟩,⟨⟨(R Z552 u44 44),Z3974,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1374 u89 89) u123 123),(R u57 (R u45 Z2076 45) 57),Z3328⟩,⟨⟨Z775,Z4055,Z775,Z775⟩,Z1488,(R u46 (R u45 Z2332 45) 46),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1005,Z1718,(R Z2695 u115 115)⟩,⟨⟨Z431,Z3914,Z431,Z431⟩,Z1212,(R u70 Z1935 70),Z2911⟩,⟨⟨(R u45 Z599 45),Z3993,(R u45 Z599 45),(R u45 Z599 45)⟩,Z1390,Z2170,Z3382⟩,⟨⟨Z814,(R Z4075 u126 126),Z814,Z814⟩,(R (R Z1531 u93 93) u126 126),Z2413,Z3570⟩⟩,⟨⟨⟨Z190,Z3825,Z190,Z190⟩,(R u6 Z1077 6),Z1748,Z2759⟩,⟨⟨Z469,Z3934,Z469,Z469⟩,Z1290,(R u71 Z1994 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z686,Z4016,Z686,Z686⟩,Z1411,Z2251,Z3432⟩,⟨⟨Z876,(R Z4097 u117 117),Z876,Z876⟩,(R u127 Z1569 127),(R Z2482 u110 110),Z3613⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3859,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1124 7),Z1803,(R (R Z2801 u117 117) u126 126)⟩,⟨⟨Z507,Z3954,Z507,Z507⟩,Z1330,Z2038,(R u127 Z3297 127)⟩,⟨⟨Z735,Z4035,Z735,Z735⟩,Z1431,Z2267,Z3486⟩,⟨⟨Z919,Z4119,Z919,Z919⟩,Z1620,Z2548,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3724,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z981,(R (R Z4160 u117 117) u126 126),Z981,Z981⟩,(R u65 Z1670 65),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3901,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1181,(R u45 Z1866 45),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z557,Z3980,Z557,Z557⟩,Z1378,(R u57 (R u45 Z2083 45) 57),Z3337⟩,⟨⟨Z784,Z4060,Z784,Z784⟩,Z1493,(R u46 (R u45 Z2336 45) 46),Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1025 u5 5),Z1724,Z2703⟩,⟨⟨Z443,Z3918,Z443,Z443⟩,(R u57 Z1225 57),(R u70 Z1950 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3999,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1394,(R (R Z2194 u44 44) u59 59),Z3388⟩,⟨⟨Z847,(R Z4080 u93 93),Z847,Z847⟩,Z1536,(R u127 Z2418 127),Z3577⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3829,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1097 70),(R u51 Z1754 51),Z2764⟩,⟨⟨Z478,Z3941,Z478,Z478⟩,(R Z1294 u58 58),(R u71 Z2003 71),(R Z3104 u122 122)⟩,⟨⟨(R u7 Z697 7),Z4020,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1415,Z2255,Z3437⟩,⟨⟨Z884,Z4102,Z884,Z884⟩,(R Z1581 u93 93),Z2486,Z3619⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3863,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),(R (R Z1824 u44 44) u52 52),(R u51 Z2812 51)⟩,⟨⟨Z521,Z3958,Z521,Z521⟩,(R Z1344 u59 59),Z2045,Z3307⟩,⟨⟨Z746,Z4040,Z746,Z746⟩,(R Z1450 u61 61),Z2273,Z3495⟩,⟨⟨Z935,Z4125,Z935,Z935⟩,Z1629,(R (R Z2565 u52 52) u58 58),Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465809 ok2465809)
