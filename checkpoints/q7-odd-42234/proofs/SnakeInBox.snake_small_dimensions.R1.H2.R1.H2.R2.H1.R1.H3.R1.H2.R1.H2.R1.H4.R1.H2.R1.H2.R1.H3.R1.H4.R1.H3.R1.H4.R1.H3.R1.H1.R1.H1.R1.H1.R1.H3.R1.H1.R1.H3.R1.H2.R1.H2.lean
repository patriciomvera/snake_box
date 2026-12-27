import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2112756 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 69826371108926) (lf 286725) (lf 286725)) (node (lf 23092294615075) (lf 98967321215016) (lf 23092294615075) (lf 23092294615075)) (lf 1597507) (lf 53332555767837)) (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 14227914836) (lf 129205167038635) (lf 129205167038635)) (lf 40136939708425) (lf 1013431976446263456)) (node (node (lf 47830836387863) (lf 3342703) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 6376005711) (lf 131407411962059)) (node (node (lf 120409073901723) (lf 14362001415) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648939) (lf 1761367) (lf 1144046262788374702))) (node (node (node (lf 1122437) (lf 17249018097) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (lf 46734143692867) (lf 52232909938719)) (node (node (lf 1319057) (lf 3326251) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 128106595131529) (lf 130307766132963)) (node (node (lf 118209782145171) (lf 10201636888) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 16040845519) (lf 62129722662957)) (node (node (lf 10537361557) (lf 17046757502) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 999917878962077846) (lf 132507192107217))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 123157516910646) (lf 100617059377319) (lf 100617059377319)) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 14161240211) (lf 3162439) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 16107044966) (lf 4228243495) (lf 4228243495)) (lf 129206509478091) (lf 7382818854)) (node (node (lf 119307280507029) (lf 14630821978) (lf 119307280507029) (lf 119307280507029)) (lf 101717107957927) (lf 132505178579145) (lf 16175177901)) (node (node (lf 3468267126628559306774) (lf 14362484822) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4228341791) (lf 119311307448473) (lf 1859763))) (node (node (node (lf 1417361) (lf 3326223) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 136351925076026) (lf 128105521160357) (lf 128105521160357)) (lf 47834057990211) (lf 53332689952801)) (node (node (lf 99516339626131) (lf 3195229) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 5436448837) (lf 1117024664621449384)) (node (node (lf 7969822190145161560200) (lf 1105937) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297241) (lf 14698569875) (lf 61030076833839)) (node (node (lf 6509830175) (lf 17046839422) (lf 6509830175) (lf 6509830175)) (lf 140200551833759) (lf 423388948615217178) (lf 876635)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773386943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078338083) (lf 116559507521576) (lf 29140078338083) (lf 29140078338083)) (lf 40686628405315) (lf 1826911)) (node (node (lf 1433735) (lf 3195173) (lf 1433735) (lf 1433735)) (node (lf 128655344107691) (lf 139652204838996) (lf 128655344107691) (lf 128655344107691)) (lf 360328107062231048) (lf 1153045214162190496)) (node (node (lf 47832446984211) (lf 3195259) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 6375989319) (lf 1071986469458690250)) (node (node (lf 981886983952629915) (lf 15033491552) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911276699) (lf 5839044630) (lf 1974385))) (node (node (node (lf 1105927) (lf 1157564758855909600) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (lf 55531042021443) (lf 105784551419033653416149022)) (node (node (lf 1543675923) (lf 3260721) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 125359358771296) (lf 12685025453) (lf 12685025453)) (lf 7969930299079227113608) (lf 125909316706469)) (node (node (lf 7896026205551422750854) (lf 12080685108) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846777897163571364) (lf 53331750412361) (lf 16175177963)) (node (node (lf 12684861589) (lf 11275477032) (lf 12684861589) (lf 12684861589)) (lf 11658617006051033448476) (lf 136903762043093) (lf 132507057856721))) (node (node (node (lf 7379382255801213173892) (lf 3326217) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 131953610063926) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 140202699612319)) (node (node (lf 46730922074131) (lf 3293511) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 136355146301546) (lf 11879702695) (lf 11879702695)) (lf 120410416439491) (lf 60480052314150)) (node (node (lf 119307280507017) (lf 15301910628) (lf 119307280507017) (lf 119307280507017)) (lf 100617327796375) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 14966595743) (lf 15033573472) (lf 14966595743) (lf 14966595743)) (lf 8523341879) (lf 136904298930329) (lf 141303956185305))) (node (node (node (lf 1679493) (lf 3277077) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 119860189937736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98530627489893313900199942) (lf 436900847076114464)) (node (node (lf 117108525703317) (lf 3162463) (lf 117108525703317) (lf 117108525703317)) (lf 7583703085) (lf 7315497029) (lf 1925227)) (node (node (lf 50029725442067) (lf 11274616839) (lf 50029725442067) (lf 50029725442067)) (lf 136901614182553) (lf 6174711876) (lf 69826438291503)) (node (node (lf 6509830169) (lf 102264782405656) (lf 6509830169) (lf 6509830169)) (lf 1144019321196232862) (lf 120410684874907) (lf 17248919741)))) (node (node (node (node (lf 1597575) (lf 1153061708313116862) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 125355600674856) (lf 55528357437477) (lf 55528357437477)) (lf 15235326147) (lf 53332690034719)) (node (node (lf 1695919) (lf 3162407) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 14362132566) (lf 3288703013) (lf 3288703013)) (lf 119310502125765) (lf 128658163130562)) (node (node (lf 84023517546408279781031942) (lf 3342715) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557064724) (lf 14027448519) (lf 1071985919098699946)) (node (node (lf 2214830101) (lf 1106022) (lf 2214830101) (lf 2214830101)) (lf 855787295844221082) (lf 119311441748119) (lf 62129722499121))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 131953475846196) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3277119) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 136354475212896) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443753096) (lf 130307497435301)) (node (node (lf 18143619768329) (lf 12483338298) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163456660) (lf 62127843418185) (lf 130307900350669)) (node (node (lf 2214846487) (lf 12215001142) (lf 2214846487) (lf 2214846487)) (lf 12685107373) (lf 123709622509721) (lf 141303419314353))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 26391030841380) (lf 116560715481146) (lf 26391030841380) (lf 26391030841380)) (lf 8412670172895966150788) (lf 8265145767599913156766)) (node (node (lf 46731190542357) (lf 3244363) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 139654620758136) (lf 12819226795) (lf 12819226795)) (lf 981897982156300482) (lf 136904835899593)) (node (node (lf 119307280490633) (lf 15704563818) (lf 119307280490633) (lf 119307280490633)) (lf 828762948696850582) (lf 14430150867) (lf 62129856929839)) (node (node (lf 12819095703) (lf 1187942) (lf 12819095703) (lf 12819095703)) (lf 69823216672815) (lf 9150593986187843240088) (lf 140754200363224))) (node (node (node (lf 918828892453732484) (lf 3227927) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 128656283091016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118210990497987) (lf 141302345490649)) (node (node (lf 7822122132367603810436) (lf 3342687) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030849705) (lf 13758980293) (lf 7449960491)) (node (node (lf 87421711769747) (lf 12214255623) (lf 87421711769747) (lf 87421711769747)) (lf 1116994424628641944) (lf 119311307530437) (lf 140203907735787)) (node (node (lf 725166411895472272) (lf 119856968712216) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228259873) (lf 120410617757850) (lf 17181802684)))) (node (node (node (node (lf 73733) (lf 17249067233) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 136350717116456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14161633475) (lf 69825498701903)) (node (node (lf 270353) (lf 3162411) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 139652339056726) (lf 7315234853) (lf 7315234853)) (lf 119310502125705) (lf 7248584740)) (node (node (lf 118208171548823) (lf 1187845) (lf 118208171548823) (lf 118208171548823)) (lf 103915996995749) (lf 14966972619) (lf 62129722712109)) (node (node (lf 6241361941) (lf 16107233392) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 999917878962176198) (lf 62129789599792))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 109963377180726) (lf 56628540137507) (lf 56628540137507)) (lf 117111478853827) (lf 140202833862871)) (node (node (lf 10403111059) (lf 3178821) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 131956697071716) (lf 3288719399) (lf 3288719399)) (lf 12175328513094859710530) (lf 1062975421309026468)) (node (node (lf 13745371906056) (lf 14228168788) (lf 13745371906056) (lf 13745371906056)) (lf 4161200150) (lf 101553901283135817486237712) (lf 16175177957)) (node (node (lf 6375596059) (lf 13422960712) (lf 6375596059) (lf 6375596059)) (lf 851282596235411612) (lf 123709622493385) (lf 9445818464107209818288))) (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 125356808634426) (lf 92919941079177) (lf 92919941079177)) (lf 56629748359235) (lf 9371950412022486253726)) (node (node (lf 83418980732527781374738436) (lf 3211601) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 1679437) (lf 136905372803241)) (node (node (lf 7969714099905612644488) (lf 16644087928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 14698602707) (lf 69826572574799)) (node (node (lf 1318945) (lf 16107315312) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 1794139) (lf 1153058409375531192))) (node (node (node (lf 385055) (lf 3195163) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 117661971955796) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 963883583378350214) (lf 141302345490593)) (node (node (lf 1237015) (lf 3342701) (lf 1237015) (lf 1237015)) (lf 1080961228892078224) (lf 15906480325) (lf 131407546245291)) (node (node (lf 120407060603027) (lf 13422362631) (lf 120407060603027) (lf 120407060603027)) (lf 279256166205571098) (lf 118761551708308) (lf 140203907735727)) (node (node (lf 1008894837687255184) (lf 128653061865496) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4161241120) (lf 53332555816989) (lf 8523735135))))) (node (node (node (node (node (lf 286739) (lf 141304358887647) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 100066832859176) (lf 1351717) (lf 1351717)) (lf 4765294659) (lf 12839366271999406669852)) (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 128657088397396) (lf 129205167055019) (lf 129205167055019)) (lf 44535120453641) (lf 1153045214564909216)) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 7449747535) (lf 131407411962027)) (node (node (lf 120409073868947) (lf 14362402902) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648923) (lf 52232641372183) (lf 1080995317913600174))) (node (node (node (lf 1220741) (lf 17249018081) (lf 1220741) (lf 1220741)) (node (lf 810742502202318980) (lf 116560312827956) (lf 810742502202318980) (lf 810742502202318980)) (lf 55530236715075) (lf 69825364451407)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 131956025983066) (lf 12684992683) (lf 12684992683)) (lf 128107668971721) (lf 128108474425541)) (node (node (lf 118209782210711) (lf 11274616837) (lf 118209782210711) (lf 118209782210711)) (lf 101716973625493) (lf 8781650092566125297862) (lf 13429734148749316948012)) (node (node (lf 12684861595) (lf 10200743953) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 999917328870719638) (lf 141303419363561))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95668787273862) (lf 125356540198966) (lf 95668787273862) (lf 95668787273862)) (lf 117111747322053) (lf 140202699612375)) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 16643981414) (lf 7449468967) (lf 7449468967)) (lf 120410282221763) (lf 60480052314150)) (node (node (lf 101715631349911) (lf 15033171973) (lf 101715631349911) (lf 101715631349911)) (lf 101717107957911) (lf 132506252353741) (lf 15906676941)) (node (node (lf 10805829787) (lf 14630469649) (lf 10805829787) (lf 10805829787)) (lf 8523341883) (lf 136903762026649) (lf 1728691))) (node (node (node (lf 1679505) (lf 3178773) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 139650460008506) (lf 128104447385737) (lf 128104447385737)) (lf 56630151012419) (lf 53332555735073)) (node (node (lf 117108525670547) (lf 3244381) (lf 117108525670547) (lf 117108525670547)) (lf 7583703087) (lf 6241787981) (lf 1080992018976014504)) (node (node (lf 1269787) (lf 1187975) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 8043744303020015894674) (lf 69826438324303)) (node (node (lf 2214830105) (lf 92369177608216) (lf 2214830105) (lf 2214830105)) (lf 860289795624386718) (lf 122610245066955) (lf 876603)))) (node (node (node (node (lf 1204357) (lf 140754603065566) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 117659019165736) (lf 55528357404707) (lf 55528357404707)) (lf 13356277955) (lf 53332690034775)) (node (node (lf 1695879) (lf 3227941) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 119861129461846) (lf 1417261) (lf 1417261)) (lf 40136872591368) (lf 15772459235)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (lf 33538661720085) (lf 7449731143) (lf 1071986469458690218)) (node (node (lf 981886983952621714) (lf 15301640199) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 51682885550102) (lf 62129856946257))) (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 125356405981236) (lf 30239321546787) (lf 30239321546787)) (lf 46734412161093) (lf 105785658228184424664121374)) (node (node (lf 1812111379) (lf 3309873) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 15033221216) (lf 15906250925) (lf 15906250925)) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 1253401) (lf 12214255621) (lf 1253401) (lf 1253401)) (lf 846777897163571348) (lf 62127843434569) (lf 132507057873101)) (node (node (lf 846764701413228692) (lf 12080021521) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399665325) (lf 119311441764505) (lf 141303419347153))) (node (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 136351656640566) (lf 22542605918217) (lf 22542605918217)) (lf 7822338331541218279556) (lf 140202699579599)) (node (node (lf 46731190509587) (lf 3342663) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 139653681234026) (lf 12819243183) (lf 12819243183)) (lf 129206509461699) (lf 136905372803301)) (node (node (lf 119309428007063) (lf 835589) (lf 119309428007063) (lf 119309428007063)) (lf 105015642742935) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 10671579287) (lf 15301640209) (lf 10671579287) (lf 10671579287)) (lf 8523341871) (lf 136903761928345) (lf 141303956185273))) (node (node (node (lf 1417373) (lf 3326229) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 123158724870216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 98531217785703672605851654) (lf 53332622835744)) (node (node (lf 117110136316053) (lf 3211615) (lf 117110136316053) (lf 117110136316053)) (lf 7583703081) (lf 7315628109) (lf 7449976939)) (node (node (lf 10404224882845128286226) (lf 11275395112) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 833265998702641304) (lf 6174711828) (lf 110620845065368920025317422)) (node (node (lf 87046200935750735069642768) (lf 109961363914776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1144019320927797406) (lf 122060489244874) (lf 2097388)))) (node (node (node (node (lf 1597587) (lf 140203706269886) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 11275124776) (lf 55528894308389) (lf 55528894308389)) (lf 13624729795) (lf 53332690001999)) (node (node (lf 927837191354318982) (lf 3211559) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 128657222615126) (lf 4094042157) (lf 4094042157)) (lf 128106595147973) (lf 1876069)) (node (node (lf 100615582834835) (lf 1105925) (lf 100615582834835) (lf 100615582834835)) (lf 32988905898004) (lf 14966989007) (lf 1941613)) (node (node (lf 4093911069) (lf 15704342535) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 122610110881943) (lf 62129789829200))) (node (node (node (lf 1122439) (lf 3227907) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 136351522422836) (lf 56628540153895) (lf 56628540153895)) (lf 97926090784102505085681668) (lf 140202833862875)) (node (node (lf 10403094675) (lf 3309887) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 139653010145376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 1062977070778040516)) (node (node (lf 18143619751945) (lf 13422362629) (lf 18143619751945) (lf 18143619751945)) (lf 1499191) (lf 62128917192781) (lf 130307900350637)) (node (node (lf 4228128799) (lf 12482723857) (lf 4228128799) (lf 4228128799)) (lf 12685107357) (lf 136903762043081) (lf 9445818464107210014928))) (node (node (node (lf 237573) (lf 3293453) (lf 237573) (lf 237573)) (node (lf 22542538801160) (lf 117660227125306) (lf 22542538801160) (lf 22542538801160)) (lf 8412670172896167501956) (lf 9371954918371161194654)) (node (node (lf 46732801155093) (lf 3293515) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 1053955576194228418) (lf 136904835899561)) (node (node (lf 119309428007061) (lf 16107044869) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552431766) (lf 14698586323) (lf 69826572574823)) (node (node (lf 14966579351) (lf 15704342545) (lf 14966579351) (lf 14966579351)) (lf 96114251522628260181950494) (lf 9150562459341049888920) (lf 140754200363192))) (node (node (node (lf 253969) (lf 3277079) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 131954818023496) (lf 1400875) (lf 1400875)) (lf 118211393167559) (lf 123710025179297)) (node (node (lf 7822230218758660702340) (lf 3178861) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132503030833321) (lf 15906480331) (lf 495455339819909162)) (node (node (lf 102815008792731) (lf 12214919222) (lf 102815008792731) (lf 102815008792731)) (lf 1116994424494424216) (lf 119311307530389) (lf 132507192090831)) (node (node (lf 8264866511433774596240) (lf 123155503644696) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4094042145) (lf 999919527894007962) (lf 1933500)))) (node (node (node (node (lf 172037) (lf 141304358969585) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 139649252048936) (lf 99517413531813) (lf 99517413531813)) (lf 15235375299) (lf 69825498701855)) (node (node (lf 401425) (lf 3195179) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 123159932829786) (lf 7315365933) (lf 7315365933)) (lf 128107132035269) (lf 6778552356)) (node (node (lf 118209782161559) (lf 1089553) (lf 118209782161559) (lf 118209782161559)) (lf 103915996995733) (lf 16040714443) (lf 59930565189709)) (node (node (lf 6241624093) (lf 16643981319) (lf 6241624093) (lf 6241624093)) (lf 4094124085) (lf 8191327264458147414166) (lf 62129655382064))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (lf 125907571876035) (lf 123710025162911)) (node (node (lf 12013723795) (lf 3195205) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 136354743648356) (lf 4228259887) (lf 4228259887)) (lf 12175328519692063703115) (lf 1062977070777794724)) (node (node (lf 17593863946248) (lf 14362001413) (lf 17593863946248) (lf 17593863946248)) (lf 3691298838) (lf 101553901350691461298487312) (lf 132507057823949)) (node (node (lf 4228112407) (lf 14227767313) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 136904298930389) (lf 9445818464106941382832))) (node (node (node (lf 630829) (lf 3244303) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 12483084346) (lf 128104447402149) (lf 128104447402149)) (lf 47834058006599) (lf 1843297)) (node (node (lf 83418980840616371454885892) (lf 3244369) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8781505959783715651750) (lf 5436448843) (lf 132506789159081)) (node (node (lf 7969822190145161576596) (lf 17046683653) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 14430134467) (lf 69826572574767)) (node (node (lf 53328528793629) (lf 16643981329) (lf 53328528793629) (lf 53328528793629)) (lf 140200551866543) (lf 6376104027) (lf 1040491))) (node (node (node (lf 647199) (lf 3244315) (lf 647199) (lf 647199)) (node (lf 10994736881380318609451) (lf 119860995244116) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 963883583311200390) (lf 141302345441489)) (node (node (lf 30238247673875) (lf 3211631) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 1062963875027697860) (lf 130307900334283)) (node (node (lf 120409073885339) (lf 13422878792) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559987) (lf 972894631594852500) (lf 140203773485263)) (node (node (lf 2617548835) (lf 131951596797976) (lf 2617548835) (lf 2617548835)) (lf 34088887386144) (lf 51133398294605) (lf 8523735103))))) (node (node (node (node (node (lf 548883) (lf 141304358887615) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 102265856147496) (lf 29139809902627) (lf 29139809902627)) (lf 5033730115) (lf 12839366271999406604316)) (node (node (lf 1695889) (lf 3277089) (lf 1695889) (lf 1695889)) (node (lf 102266259734699) (lf 131955623329876) (lf 102266259734699) (lf 102266259734699)) (lf 44535120437257) (lf 1153045214564843680)) (node (node (lf 30238650327059) (lf 3162491) (lf 30238650327059) (lf 30238650327059)) (lf 12550824083) (lf 5302214727) (lf 131407411765419)) (node (node (lf 837756402579759250) (lf 14630838362) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399583387) (lf 6308945990) (lf 1144046262788145326))) (node (node (node (lf 1351813) (lf 17248952545) (lf 1351813) (lf 1351813)) (node (lf 1026915284316102788) (lf 117659824472116) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 46734412128323) (lf 69825364418639)) (node (node (lf 1712273) (lf 3211569) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 136354072559706) (lf 15906218155) (lf 15906218155)) (lf 128107132035209) (lf 130307497681093)) (node (node (lf 6715326495144419672198) (lf 11275378728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996881045) (lf 1712209) (lf 13429720636300764741676)) (node (node (lf 10805813397) (lf 10201735192) (lf 10805813397) (lf 10805813397)) (lf 4094074925) (lf 123709622509781) (lf 132507192074449))) (node (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (node (lf 100067236438150) (lf 12214648886) (lf 100067236438150) (lf 100067236438150)) (lf 125907840344261) (lf 122610245099679)) (node (node (lf 1220629) (lf 3227975) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 17046683750) (lf 7449600047) (lf 7449600047)) (lf 129206375243971) (lf 6912786470)) (node (node (lf 119307817394327) (lf 15033475168) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091735) (lf 132506252353737) (lf 15906676909)) (node (node (lf 10805829783) (lf 14630920282) (lf 10805829783) (lf 10805829783)) (lf 4228309039) (lf 136904298930377) (lf 15168323762))) (node (node (node (lf 1286277) (lf 3195157) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 116561655005256) (lf 128105521225897) (lf 128105521225897)) (lf 56630687883331) (lf 53332622934096)) (node (node (lf 117110136283283) (lf 3277149) (lf 117110136283283) (lf 117110136283283)) (lf 3288703017) (lf 7315529805) (lf 1117020815994978472)) (node (node (lf 17044376608787) (lf 10200743943) (lf 17044376608787) (lf 17044376608787)) (lf 136901614280873) (lf 1744981) (lf 69826438324271)) (node (node (lf 53328528777241) (lf 98966247473176) (lf 53328528777241) (lf 53328528777241)) (lf 1144019321196298414) (lf 122610245066907) (lf 745531)))) (node (node (node (node (lf 1597573) (lf 140754603065534) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 119858042454056) (lf 55528894275619) (lf 55528894275619)) (lf 13624713411) (lf 53332690034767)) (node (node (lf 1433759) (lf 3309861) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 123159664394326) (lf 3288703019) (lf 3288703019)) (lf 43985364631560) (lf 15369789635)) (node (node (lf 84022336846697872777953286) (lf 3277179) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4026966052) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 15301927012) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 122610110882003) (lf 62129856946225))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 12080431156) (lf 56627600613411) (lf 56627600613411)) (lf 55530505183301) (lf 105785658223678075989245982)) (node (node (lf 1812127763) (lf 3195197) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 128657893703776) (lf 12684992677) (lf 12684992677)) (lf 8560262138234951729288) (lf 130307766132901)) (node (node (lf 18143619768341) (lf 12214902838) (lf 18143619768341) (lf 18143619768341)) (lf 828761849185206420) (lf 62128917192783) (lf 132507057873069)) (node (node (lf 1302559) (lf 12080783412) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 123709622509769) (lf 141303419347121))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 139650191573046) (lf 26940786663433) (lf 26940786663433)) (lf 8412634141899923931268) (lf 140202699579551)) (node (node (lf 46732801122323) (lf 3162443) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 136355548954736) (lf 16040468655) (lf 16040468655)) (lf 129207314800843) (lf 132506789388489)) (node (node (lf 101715631349909) (lf 1089638) (lf 101715631349909) (lf 101715631349909)) (lf 855785096552530086) (lf 8855446076609906933904) (lf 69826572574827)) (node (node (lf 12819095707) (lf 15302008932) (lf 12819095707) (lf 12819095707)) (lf 8523341855) (lf 9150593986187843240136) (lf 141303956054201))) (node (node (node (lf 1679517) (lf 3162391) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 125357748158536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98531217821735768159698950) (lf 53332488618016)) (node (node (lf 117110136348821) (lf 3277151) (lf 117110136348821) (lf 117110136348821)) (lf 91882494582086001678942224) (lf 3984911095072614334532) (lf 61030211084363)) (node (node (lf 10404368998033204142098) (lf 12080021511) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116994424628740264) (lf 5704810516) (lf 110621361578709332567638062)) (node (node (lf 123705863954585) (lf 116558433779736) (lf 123705863954585) (lf 123705863954585)) (lf 4228358193) (lf 122060489244826) (lf 17181802684)))) (node (node (node (node (lf 106662426886276) (lf 17249067257) (lf 106662426886276) (lf 106662426886276)) (node (lf 55528894341157) (lf 128654135607336) (lf 55528894341157) (lf 55528894341157)) (lf 14161600707) (lf 69825498701911)) (node (node (lf 1187857) (lf 3227943) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 131955757547606) (lf 7315267629) (lf 7315267629)) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 118207768879251) (lf 1089543) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447603) (lf 16040730831) (lf 62129722712165)) (node (node (lf 6241394717) (lf 15704580202) (lf 6241394717) (lf 6241394717)) (lf 846779546229620890) (lf 122609976631447) (lf 62129789829168))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 139650057355316) (lf 30239724199971) (lf 30239724199971)) (lf 97926681079912863791333380) (lf 123710025195679)) (node (node (lf 12013707411) (lf 3326271) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 15301656676) (lf 1433647) (lf 1433647)) (lf 58829979623499) (lf 1062977070778040484)) (node (node (lf 144128933447761928) (lf 13422862408) (lf 144128933447761928) (lf 144128933447761928)) (lf 34638307581975) (lf 62128917192777) (lf 15906726093)) (node (node (lf 6375612447) (lf 12483436602) (lf 6375612447) (lf 6375612447)) (lf 12685058221) (lf 119311441666201) (lf 9445818464107210014896))) (node (node (node (lf 368645) (lf 3326221) (lf 368645) (lf 368645)) (node (lf 26391030841352) (lf 119859250413626) (lf 26391030841352) (lf 26391030841352)) (lf 1630279) (lf 9371954918371161129118)) (node (node (lf 46732801187861) (lf 3342667) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 1053962173398221003) (lf 128108474212521)) (node (node (lf 119309428072601) (lf 16107217008) (lf 119309428072601) (lf 119309428072601)) (lf 855784546461073558) (lf 14295916739) (lf 62129856897103)) (node (node (lf 14966841503) (lf 15704662122) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 9150593986187843141784) (lf 140754200232120))) (node (node (node (lf 385041) (lf 3326231) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 136352864600136) (lf 58827831877675) (lf 58827831877675)) (lf 927851487757353094) (lf 141302345490641)) (node (node (lf 7822230220957683957892) (lf 3195245) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 797232803100295312) (lf 14027432133) (lf 131407546245347)) (node (node (lf 120407194837147) (lf 12482723847) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 119311307415701) (lf 132507192090799)) (node (node (lf 1008894837821505680) (lf 125354526933016) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 34088887386144) (lf 53332555817045) (lf 17181802684)))) (node (node (node (node (lf 303109) (lf 141304358969569) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 100067638165556) (lf 125905692598437) (lf 125905692598437)) (lf 8338874188302428700867) (lf 52232909938767)) (node (node (lf 663569) (lf 3244331) (lf 663569) (lf 663569)) (node (lf 3984766962290204688420) (lf 125358956118106) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 128107668906181) (lf 59380406452260)) (node (node (lf 100615985488019) (lf 1187973) (lf 100615985488019) (lf 100615985488019)) (lf 99517816152213) (lf 14966972615) (lf 59930565189677)) (node (node (lf 3394471143134332141588) (lf 16644104312) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 4094124077) (lf 999917878962176150) (lf 132507192107241))) (node (node (node (lf 40134926082057) (lf 3326211) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 117659958689846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 117111747289283) (lf 140202833862863)) (node (node (lf 14161207443) (lf 3293509) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 139653278580836) (lf 7449485359) (lf 7449485359)) (lf 12175328519692063694914) (lf 61029808136231)) (node (node (lf 17593863929864) (lf 14362386518) (lf 17593863929864) (lf 17593863929864)) (lf 34088551759894) (lf 132505178595529) (lf 132507057823917)) (node (node (lf 6375596055) (lf 14228267092) (lf 6375596055) (lf 6375596055)) (lf 4228341815) (lf 123709622493337) (lf 9445818463007429755056))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 128655343566906) (lf 128105521160359) (lf 128105521160359)) (lf 56630151028807) (lf 53332690051153)) (node (node (lf 99516071190675) (lf 3260753) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 5167996997) (lf 136904835670185)) (node (node (lf 7969822186296669536392) (lf 17046741118) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 14430134419) (lf 69826438324327)) (node (node (lf 2214846489) (lf 16644186232) (lf 2214846489) (lf 2214846489)) (lf 140200551866527) (lf 6241869851) (lf 1040475))) (node (node (node (lf 647215) (lf 3277083) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 123159530176596) (lf 102816082665643) (lf 102816082665643)) (lf 1646665) (lf 141302345441441)) (node (node (lf 47830433718291) (lf 3285391) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 1695823) (lf 130307900334251)) (node (node (lf 102815008776339) (lf 14227767303) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559979) (lf 117112082825364) (lf 140203773485231)) (node (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (lf 4161142816) (lf 51133398294557) (lf 8523604031))))) (node (node (node (node (node (lf 548899) (lf 141304358756543) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 109962437656616) (lf 55528088969251) (lf 55528088969251)) (lf 5033746499) (lf 12839352759550854397980)) (node (node (lf 1302663) (lf 3178789) (lf 1302663) (lf 1302663)) (node (lf 128654538801323) (lf 136353669906516) (lf 128654538801323) (lf 128654538801323)) (lf 43985364631620) (lf 9445746397715736690848)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (lf 837769598330101906) (lf 6375989323) (lf 129207851638955)) (node (node (lf 981871590655615122) (lf 15033171975) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276715) (lf 6308945942) (lf 1144045712696787118))) (node (node (node (lf 1613957) (lf 141303956250849) (lf 1613957) (lf 1613957)) (node (lf 1026919682631049348) (lf 119858847760436) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 55530505150531) (lf 69825364418591)) (node (node (lf 1204243) (lf 3244337) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769540) (lf 130307497681061)) (node (node (lf 7895918115861830975622) (lf 12080021509) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 6936804533563976614036) (lf 53331750412365) (lf 132507057873125)) (node (node (lf 12684894365) (lf 11274616849) (lf 12684894365) (lf 12684894365)) (lf 4094074909) (lf 119311441764553) (lf 141303419347177))) (node (node (node (lf 6198790635083801870468) (lf 3260681) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 128655075131446) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 140202699612367)) (node (node (lf 29138736029715) (lf 3260743) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 131957099724906) (lf 11879702699) (lf 11879702699)) (lf 129207314784459) (lf 60480052314150)) (node (node (lf 101715094462601) (lf 15301640197) (lf 101715094462601) (lf 101715094462601)) (lf 105015642841239) (lf 8265082710607389065360) (lf 8855504637150434525356)) (node (node (lf 12819112095) (lf 15033171985) (lf 12819112095) (lf 12819112095)) (lf 4228309023) (lf 123709622395033) (lf 2039929))) (node (node (node (lf 1417349) (lf 3227925) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 117661166649416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 53332622934048)) (node (node (lf 99516339658901) (lf 3342685) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 6241755205) (lf 1117024664621220008)) (node (node (lf 32437539397651) (lf 10201653272) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280857) (lf 51132995510293) (lf 69826438291535)) (node (node (lf 6509830173) (lf 100065759117336) (lf 6509830173) (lf 6509830173)) (lf 1144019321196298398) (lf 122610245001371) (lf 1702429935492874298)))) (node (node (node (node (lf 1204359) (lf 140754602934462) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 123156577386536) (lf 29140078370853) (lf 29140078370853)) (lf 14161584323) (lf 69825498701915)) (node (node (lf 1695903) (lf 3326245) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 125358687682646) (lf 3020251173) (lf 3020251173)) (lf 43985364615176) (lf 15772442819)) (node (node (lf 84023517438318590189256710) (lf 3309947) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4026966036) (lf 14027448523) (lf 1062978719843958954)) (node (node (lf 1946378261) (lf 835591) (lf 1946378261) (lf 1946378261)) (lf 855787295844221098) (lf 119311441748167) (lf 62129856716849))) (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 128654940913716) (lf 30239724216359) (lf 30239724216359)) (lf 55531042054213) (lf 123710025195735)) (node (node (lf 14295127719955) (lf 3277117) (lf 14295127719955) (lf 14295127719955)) (node (lf 15906218149) (lf 131956428636256) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769480) (lf 128108474179749)) (node (node (lf 13745439023113) (lf 12482723845) (lf 13745439023113) (lf 13745439023113)) (lf 846776247694688404) (lf 53331750395977) (lf 15906726117)) (node (node (lf 2214846491) (lf 12214255633) (lf 2214846491) (lf 2214846491)) (lf 12685107381) (lf 136904298930391) (lf 141303419314385))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 109963645616186) (lf 26940786647049) (lf 26940786647049)) (lf 8412670170696942895236) (lf 9371954918371161194702)) (node (node (lf 29139004497941) (lf 3195211) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 139654083887216) (lf 11745452199) (lf 11745452199)) (lf 129207314768067) (lf 132506789388457)) (node (node (lf 101715094446217) (lf 15704342533) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552530070) (lf 8855446076609772716176) (lf 62129856929871)) (node (node (lf 14966579355) (lf 835601) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 8265118743802991411352) (lf 136904835801273))) (node (node (node (lf 1679533) (lf 3211543) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 13422608456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 113812943986883) (lf 123710025179345)) (node (node (lf 6641530511650192507012) (lf 3318163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318524526761) (lf 14027432139) (lf 7449960523)) (node (node (lf 10404369013426501156891) (lf 12080701492) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1116994424628740248) (lf 50583239688212) (lf 110621361574202983892762670)) (node (node (lf 123705863938201) (lf 117657945423896) (lf 123705863938201) (lf 123705863938201)) (lf 4228358177) (lf 122060489179290) (lf 2097340)))) (node (node (node (node (lf 1089541) (lf 17249067249) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 131952670539816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15235342531) (lf 53332690001951)) (node (node (lf 139273) (lf 3309863) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 136353804124246) (lf 4094009381) (lf 4094009381)) (lf 128107668906183) (lf 7248584772)) (node (node (lf 100615985504407) (lf 1106053) (lf 100615985504407) (lf 100615985504407)) (lf 101716973740197) (lf 13893198023) (lf 62129722712141)) (node (node (lf 4093878293) (lf 16107044871) (lf 4093878293) (lf 4093878293)) (lf 855786745484361882) (lf 122609976533143) (lf 508967238280806448))) (node (node (node (lf 1368199) (lf 3260675) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 102266795671606) (lf 56628003266595) (lf 56628003266595)) (lf 112713432342723) (lf 123710025162959)) (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 128658162139236) (lf 3288719403) (lf 3288719403)) (lf 12175256455500821782594) (lf 1044961022799544484)) (node (node (lf 17593863946260) (lf 14227767301) (lf 17593863946260) (lf 17593863946260)) (lf 4161200166) (lf 101553310987325458780586000) (lf 15906726061)) (node (node (lf 2080595991) (lf 13422362641) (lf 2080595991) (lf 2080595991)) (lf 12685058205) (lf 136903762043033) (lf 8892402629997261095088))) (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 26391030824968) (lf 123157785346106) (lf 26391030824968) (lf 26391030824968)) (lf 47833655337027) (lf 9371954918370892693662)) (node (node (lf 83417800140907063963435012) (lf 3178833) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452263) (lf 1053962173398212802) (lf 136905372803273)) (node (node (lf 6789122479188201341064) (lf 16643981317) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 14295916691) (lf 62129856897071)) (node (node (lf 8191210140627843104918) (lf 16107044881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 9150593986187708924056) (lf 136904768684216))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 139651399532616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 963880284776317062) (lf 123710025113761)) (node (node (lf 7822230220957885309060) (lf 3309933) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1080961229026328720) (lf 15906513101) (lf 131407546245323)) (node (node (lf 102814874558611) (lf 12483354682) (lf 102814874558611) (lf 102814874558611)) (lf 4228341803) (lf 118761551708356) (lf 140203907735759)) (node (node (lf 1008894837821472912) (lf 10201382936) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4161241136) (lf 53332555817037) (lf 2089087)))) (node (node (node (node (lf 565253) (lf 141304358904033) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 102266661453876) (lf 125906229469349) (lf 125906229469349)) (lf 1613893) (lf 69825364451415)) (node (node (lf 1187977) (lf 3309867) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 14630568026) (lf 11879686315) (lf 11879686315)) (lf 119310502109321) (lf 59380406452260)) (node (node (lf 118208171532435) (lf 10200743941) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447589) (lf 16040714439) (lf 62129722662989)) (node (node (lf 10805813403) (lf 17046683655) (lf 10805813403) (lf 10805813403)) (lf 4094124061) (lf 972895731106496662) (lf 141303419363565))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 119858981978166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125907840311491) (lf 140202833862815)) (node (node (lf 12013756563) (lf 3342661) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 15704342630) (lf 3154468903) (lf 3154468903)) (lf 120410416455883) (lf 7382818886)) (node (node (lf 101715094462613) (lf 14630469637) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091763) (lf 123709085556937) (lf 16175177933)) (node (node (lf 6375858207) (lf 14362001425) (lf 6375858207) (lf 6375858207)) (lf 4228341807) (lf 136903762026697) (lf 1859795))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 131953878499386) (lf 101716705222821) (lf 101716705222821)) (lf 56630687899719) (lf 53332690051105)) (node (node (lf 117108257235091) (lf 3342673) (lf 117108257235091) (lf 117108257235091)) (lf 3288719401) (lf 7315497035) (lf 1117024664621449416)) (node (node (lf 7969822190145161576584) (lf 1187847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297257) (lf 14698569923) (lf 61030076833871)) (node (node (lf 53328528793625) (lf 17046683665) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833775) (lf 6376087579) (lf 1040443))) (node (node (node (lf 9961593105864873607174) (lf 3326235) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 125358553464916) (lf 129204361732267) (lf 129204361732267)) (lf 44535120453701) (lf 1153045214564909264)) (node (node (lf 30238650343447) (lf 3309935) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 5436465223) (lf 130307900137643)) (node (node (lf 120407194820755) (lf 14228185172) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559963) (lf 118761551593620) (lf 1144046262788374734)) (node (node (lf 2886000675) (lf 139648178307096) (lf 2886000675) (lf 2886000675)) (lf 4026925088) (lf 53332555767885) (lf 69826438225983))))))
set_option maxRecDepth 524288 in
private def p2112756 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x5404986090802155427e8a7d0b0a161c34b8699085e10c4101832f1452083410a805d1096213441688311056215c46088d9001211ac29b81070f261d5c03f4b3996222c1437c87f2965b1c2429085ea96472c44591838d160a2cb2591cb11160a2c8c2f98a9b0fba2acc59c87f30df2204a59cc387165b1fcc37e87c496472c142f88a9b0fba2acc59188070fdd2c8e58882830be22a6c58287dd15662c8c59687090e5e2aa43898609139226244a28391060a005434b841f083a115428e80930c9a16145464b2d8df2200c3f64b238f821bf43f6880707212c6e324864701252c165918ab316220df41c2838107320a0c14089c9128a0ecc1d78b3100e228a458d8399061e03144e48989128a1f143818b051026030c30480f903a6024c325858715192c6e26c8a29139226243df87090e922c6c0d68b2d15552cde066856a966b1ae435986d304452cb64a2898915b62a344e3898712861b0435f830d061e08a4233846503f62cb400a80a7017a00241aa882f14822cce418823b15d12cb610187bf138e261c4a18555081e29f435c80d5019a2aa457fc009042a2bfa591cb11070a26244a287dd153617c4590c5610abe0052588cb1116421efc5918b2d15661f742f88a9a965b2c8c5888b210f820e541cb89c9131225141ee8b1b16621c32591cb1116421f041ca8397139226244a28b1d15660f741ed809309822cb2590cb11139226244a28b2115662ccc58d8711166a0e541c983051646005259ac98913922c845598b3316361c2c4a28b3096672c845598b11139226244a283dd07260e5c1828015165e1c3c598c3b315e12cbe4e48945098a2cb61d983b100e12c8658889c9131225143ee8a9b1642133c58e839516570c1400a4b1d87662c72590c70f15e20ecc1ca8b198f8617c2588c9c91312251459081a3162206040c18b05164e2c6c5598b1d15e22c62593c70b0e220ac4279807096232c840d189c9128a2bc45884b2193922514590817716512c864c4894516422c9c00a4b21928a262400a8b2b030e06840c6894513122c140b18b2d071e2c845918710965b10044e3898712861f0c18082fd0fe6290451487130e5e2aa434c8697041a085420f857d14fa10c4217805d14d6212c416882b0012033405780f9021203ec54689f308e216d42cf4b2b928a27240b98b2995e21fca593c9c9128a05ec5788b06964b20543f74b239392262426784cb1536024c3ee83db15652c860e689c91312251416c80930ef6146c5598b190fba2a6c0bd8af096232c644e48989128a0e641bf81a307060ec41d78071145213142608b1102fa005258fc815101d2c4654d87dd156627244c48093030e1df4060870b0d161fac5548817155e0c341878213042a2c445074b1d939225143ee8a9b0762131c0384b19939226244a2870f0e1a1a3c00a818302fa2a6c3ee8b1b15652c464a289c915361f845568af10fba2acc4c4818701722c4458c870d16371df43bd80929633031426c89c91312271c4a184c109e2024c3be82db05ba15f41aa83f707fe29f452083c70322034c02e81eb109a2c5e48588829623031426c89c91312271c4c3894304522c4426084f101260ad41208aab14821b0419b857d0eaa0f1c53e807f01aa2c5642c8b1380ba20c44264b118e1a1d243608aaa96070e140d18183160627244c48945002a2c1c5568715076201c42618697083e13ec2928793161f1d2c5554b0d95562c2e3a586c0961320ac0044b078d1e133c3874b058d1e0052581c1a313922514158807109f213640c183991312271c4c38943075e28a4186830f002a083410a80c5080215f453e80cd01aa2c060048aff80ba20ac57dc907109522863ed8ab3030606044e48989128a228404986470bd6132400a4af9902a202a579c07f0a6e2bfc42b48a195e629f43ed8ab302f60dd438989c9128a271c15a83db15f212cc27985e700e20a2c3a2874115522abc409874915561b0435f86f30d321a5c3c981fb04ee10c421784ff11412be63ed8ab307b605ec0c185d9139226244a285eb0c12190c5468af9071e1f043f780151006161457d845500e213e420e4af98e2627244c4894504e609f4038801509b21cfc57c8aae95fb20544064af9951a16142008a8d138e2aac3a58b0095e71f6c559817b0306060438986e90bb227244c48945138e154c57980930fde0f6c40b8aaf15f217ac304864310062a3457e827304fa01c400a84d908022aac3a5858516031bcc3c9846708be12dc29b88cd15ff241c46b4afd939226244a2838f0f82005457d8071087a107422a858495f71c4c3a282ab15520b6c34b8229083e107422a86c515552be64e489890302024c1ed855302f6060c4a284f30bce01c426982a5081a0e3c2bb857d05fa204c07787490b5617045558af7951a29ac57ac45f0d7d2bce2a98989128a2bcc266851909922ab42f687e314ae060c00a48a1914214dc41f88de95e7154c4e489450be217ac323852115661f7c3ed8a57155a05ec57887f3070a1c32578c7370e6a01c2577c4cd0c8e17aa237c46f09921072576c23904762bae004807f105e242c42c4ae990b201fa573c0c501852b963f28a5695c71044206870895c30d740af4adf8b462b7622a86c495b7156c2ae801495b3046c2cf4ad7843e1ada56ac185001601c2569c023016606840c2808100e1) (ReplayFast.packedGroup 6 0x2e245f3895b1232244c00d8019027a07a44a18b9107c20f641ef8093125e206431e87e310161dec4a74be7803a006c3ef87db125e253c5c4801f003a0ebc3f987130e5e1a744a348b190ba23f44584be584521b1a5f1c21f0d9e1ad2456c90b11592c5e58b88e097bf0edc1da8bde97230bec5c84be18d161f125c1c0f91276007c00d80190ada04f449b81e91706250a5c8c355069e08a45c84bdf8e7e01c2474c90711d12186478883f80fe20fc4304bdd87fa2f6e3c7866a97b314d43354bb78ab22eda5ebc1e902792f565c0894697a714d42474bd186b61f5a5e7c40b08e92f361d787f29797060c1cb4bc98e7601c25e3c61910011d0639f8740978b117c5e1c7530d7d2f063a986c0977f0c041ec8390977b006c00c813c971720345c5880e97770b540494bb986b61f525d5c01d00321b745d54bb78c5e16723a0c74100e12ed636b87d09767110c2bb4877920e21da5d8c6dd170921e64858878975f0ebc1c84bad864a1ae25d5c25312452ea62b68936974f0bec1ad834e97230d5c5c84ba58c8213342f94ba38c5e17b25d0c43d0aed2e7e3a28070973b16a43eb4b9b8b521f525ccc01f003615b25cbc5510b3d2e56304859c972715442d286390b392e46491801d0032094a5c7c6450b452e362a985ec971719343bc809297130c444934b8785f60d5c1a84b8586ca1f5a5c1c5510b4a167431c862f12b61f7449f4b81803e007434d4b7f8c86168a5bec45d0d7d2dee1818014912b240c44a4b79924e2dde00e801b06212dd622384b096e71cbc3f64b718b7e1f425b7c4670b0a2db628686be96d7216c462c90311892da630e8b6788ce16125b2c4550d7d2d8e2a885a70b3d2d8617d835b06a12d7e41387d096bb10bc34d4b5b903a17243ea4b598aa216a42ce4b558d6e1ad427c873d00e12d2e35b86b509f2112a58dc51f16352cee2b6869b16570314590c203065d2c6e16c80929607206c405498789e60a9403848a1930e2ab43f08a9b16562c0c4508987155a1f8454d8989128a2c82581c987155a1f6c5598b0316561fbc40b8aaf16361f8454d85ef072a12cc13987f30e262d52595cb031696261c55687db15661f8454d89c9131225141d983b100e22cac2f784bf163a204a595c987155a2c0c5a587db15660dfc4094b1b9606261c55687e115362d3c59d4b0396562c0c1c18b589607261c55687e115361f6c559898913922c6c1ed8b4b101a261c5568b590fc22a6c59585e503061f6c5598989128a205c55787c516062aa4346801496b3261c55687e115362cac2f288a191421fca595c987155a26243f08a9b128a2c844c38aad0fb62acc4a289c90fc22a6c5a5898916360f6c4068643151a18242f88b590fe60e641d983af076228a403884c3061e03142c380f91656030c00a4b598966261c55687db1566205c55787e1153626244e48b1b07b61c4c3f4839304e62d5658786f29697261c55687db15661f8454d89c9128a2d2c40187ef07660ec403887eb09e62d543e183830be12d5e11986c096ab261c55687db15662d2c3f08a9b101226244e48b1b05a60e5c2f288030fde0ecc4a283b100e21fac3a18aa90ef22c0c5574b4b930e2ab43ed8ab30fc22a6c4e489891696201458e851b0bde2d4e1bf87ee9697261c55687e1153626244a28b4b0a362c842f54b5189e61faa5a7c7c3070617b25a5c987155a2d2c5a789c9128a0ecc03887e1153626245a88b210bd92d464c38aad0fc22a6c4c489451642261c55687e11536060c4c489450bd6130c00a4b4b930e2ab43f08a9b1392262459d838f07220b4c5a54b4f930e2ab43f08a9b139226241d88b3b071e0e4413e8b4b8302024a59dc987155a1f8454d87c30fe622842f64b2f84fa0e4a58ec3dd07b6024a588c777160b205c4054adb821604245764987963a2acc4e4898916220a0c5a5809307ba2cec53e8b0515b62a344c38aa90e0a1c1c37f881316361fcc1cc8b2f075e134451484f1061a2d3610186b896972c4458286ff050227244a284c100e22d261d987f295b71c143838283139226244a28adb167a024c28b84cb0a32168c00a80bb0f892cf61ee864d10252cee5888b050e0e1bfc4c489450fe62cbc1c080151673155c3e24b1d960a2c4414189c9131225143ee8b1d1536133c2668b21002a024c0c183051665261e4e4898916220a0c5828281128a2ce41d980710982024c0d684d9165e005405383af14520df41cc8705138e261c4a188130c12161c2c2830f061a0354069820d042a0174425884d105a20c4415885710da220c004810d03d611841fc83c500fd2ce65888b050dfe1fca599c39103aa17b2591c1830bd92c165888283139226244a28b0516461efc3e18adb16422a6c3ee8ab316721c243898af10e5e1ca45548aaf16760e441ee83d90126290459e80150aae2cca5a3c42f0d2d2cce1dd871314fa13f45548b3308521a5a59ec18d151a10042aa841514fa2cf43f74b4582060ce25a1c42f0ad12d061198336967f040c2c34b33951a271c4c3894306720cdc34c8109021607ec004882f16662aaa59ec3bb138e261c4a188070a46149419c83370d2e1a643cd810903f610c41748b00967725144c48b1116462c8454d87bf16721c243948aaf0e5e2aa44e48af1031a1c4c3ee8ab315b62a343e18b050506271c4c38943071603040b981a11026)) (q (ReplayFast.packedGroup 6 0xcb4194842f018a0e644dc856b0b8e269407880a718c51fd64ea86c3135208441038213135a26f463a8c530406257c48c8095010a018c02f891d0fea26946388c69065e2cec07884290026029c05b80b30012134c415882d109601742fe85f1138931c663a85690ad610a46304c6993aa1b0c4d48c55842631544d64c63840e08444af8919012a10a42b38009105620b4425805d03c631a262bc5810406196c2e88c5318ae1fd60a98c6281b71b0c4d48213135a27544e080db190a1c4c62a87f281b7080c36189a9042608441038c5d138231c406d89bd135a275402f891d18f2031419080f1014e323c4e485ad13722d1c389871513b220943fa4c8f98ea257c48c8095191a10a4004882b105a212c02e86010ad5323641a869698f3317436189a90406084c4e08c7101b626f46468c79139132364ea86930b5a26e45a3871513b220943728c0498f3275462e86c31352080c1098211138231c406d89bd18ea26944d6895f12320254646839918f20ebc1b880c901a226d40f4833300ba0fe41ff884b0782093c416813b10da0442646c32f05f60dc206dc9a5138226a42b285a70b4a26e44e480db06e1322e629832e9913107c2be48358e261fca06dc03d135a257c48c809506660bec0f4813d02760314054832f07320fe41ff81bb05be04444368871105a20d4431885b01b601fc0cc85290cd9321e11986c4990b16d42d589b919032d1c4de4c718d8626a410989ad040631c44d285b50b5626e44de842f1902320e062856c9903028404f8157066203e408d83af136231fe4da8c7b877a0ce2638c6c31352084c4d6820313aa31c42d289c918f60e641d78c79136a03140f4832d05f631f64d883bd07f131ee4ea8c53065131e61cc8c6a98e304ac10989ad040e084410189bd18ce0e6463a8c7112c624740628c61065a100463bc2ff002931d638d8c7388621a5a638cc6b139216b4637c9b918db10bc2b64c6b83d231a61ff824f0279319e02f891d06520cc417f80f098bb31744ea86970e261c5462c89d898cb314c2b680c50659301605280a30e261c546024c5d8d8626a410989ad040e084410189d512be246404a805f123a31744dc85bf0b8a172c4de89c9134a10c42148c610ad6180402e884b105a20ac00480a701e2314c631cc55065d31864af8919012a03240688b0098bb313c4e086c31352084c4d68203085e26f42dd85c31392269401e8c5d06b626c40818c2e98bf08cc4e84c5d93aa314c62b4c5b84860d4262cc8210fd5315e1948c55875e3062629c2fd1831314640a87ea8d871b0c4e84c4f8b6616a44dc842f1379313638a86969897120409c4c4983c6033c09b4c4787760d52622c009112620be485882e988707a41ff4b1583ce2bee58a807e917b017457d8890909b040c2c4483b852e0a441ff483182060cea361c9d50d86276438a874b048e080c4af89190146027c04a86970d821afc3c98795045207ec20184e108fe13fc1488267109a26b410b836306ae221c444888d134a26c44168831107630b44158843117a00240218433019204e242cc5350f252136123895f1232025436086bf0f261e5420184e108fe13fc42c8831105e213445d800900ba10cc065830f033615aa42cc2b912be025442c8893118601fc11e8469187f0f1c08583388d87275436187db187d31060f083c707f930fe40b89e08d871b0c61ec7130fd530ee067830e986715a44de4be581a615b2361c69713aa080c20f86c3137210bc4de80a3013e2f9413382290d821b143a4875d08be11fc4f089c10b4a16ac4e489a510161824610c1e90cd52f964ea8203083e1b0c4dc842f137a2f942118c330e921d744f08c210d8a117c4e085a50b5627244d2880d07760cdc4d8835707b226b44da8c3783d230d61cd83f898431d744f0875f0e9230d461b875d1842278261bc08301020eec1f18c37135a30e61d787ee986f26c44af8919012a0c241b783390b562b6c4e04c35901a0f6460c4c338d7e115422f847f090227042a885a50b5627244d281e90cd604ec3048c3181f2168a617c1e9027530b64af8919012a03ec07f8aec97cb0294051809f0b521b644e087bb04d6117c3a48be48d870294051809f0db61eec13584ab0e9208a422a86c298571d24614c2290d81309e1cd830c984b080c611c7130d3130863a4874b101a205c4ec4c1f8fb6275260ec715168d306e2fa856898331f8c4da4c178f0e1ee260ac84b00b9304e1098b5c98231f6c4f04c0f84d626a2606cb4713712c264168b0898172744604c45f0b09301e069856a980b1ef44ec4c0381a60c3a5d2c5591749233648388cc98031034278845097ff02ec0924bfd8e861faa5fdcb5109a12fe601a80390b46260a5fbc03d02792fd654c85a915112fce2ac85ea97df167424a85a2972f16ac5cb4ba98c16199a5c4c9571286247c5d4801d00362fbc5c48be986ce1f525d5c3670fa52ea600e801b1712255c5d487cb0f92250c48f80f91232244c00f801b002e2eac2b6893701d605745f4804a97532fcc4ab8943123e007c00d87d70b862ea25f9c9571286247c1b38b7897e308a41a84bef8b862fb65cc893697d716dc3eb4b038ee22c0a3cbc7130f2d2fa63698bd497572ec45d58923129608a41198b6112552f9e1758256972316dc0758b838aa215e24a1cb83020624ac07c801d0036) (ReplayFast.packedGroup 6 0x16cc5da4d798d961aea56ac81b18b6367c64282b10e721cfc3ce87d10b6e35e43218559101e17b40e681a315a935e63e38d790ee236146d04da78fc22ada6d1c2a90771367e62d881b1016203431c864b0c9a367c3e987d10b5216dc2d98da306be0f8c1658da58f6a1eec39f85469b470c241b583df012625ec4c4896b12fe259c01e81e901a604f26cfc81b18b62034405864b0c9a190c1cc86cb0db232dc6cf83df0126263466a896a9b3f0f8c16587b90e261ca46cf8da1956e1f8454e4d9f99ce367650687e11429366e2a885a90af132de3d487ea98b7206c02f8061014602946968cb5190a1fbc4e68d9b1b3a202c40687bb0db20ee43f780830102258c65b83e30f9e164c17d8c5a9b3b1c4c40d8d9c9b37206c3f78c850e2634b44e68cb5075e26b46cd8d9d8f3a1f4462780db0d39366e69689cd014a028c40d87bb0db2366667389a89b23024c58e8d909b2f0f846c8c64d101d36166428713168e0e6460189ea9af31ddc3bc88171af236146428d7b1b221e743e885a9127a1d041d98a530ee236563f18a929b23267454b80930aa215e46c8857c9b2726740494d91810e169c3268bcf101e07442d14d858ee236426a2cd450b4535e63b88d791b0a36465418939190a1d041d98d8f8fc629426c6c5ed0bde10642694d858ee21ddc6c28c851af61cfc2a9857d004e35fc3a08d89834617c26c2c771190a35ec6c4857f1b0a253455f87410766362e3f18a5a9b0b36142df85bb1b1624d44a28d311281362e2dd85bf0e820ecc6c58aa10fc629526c5cd8308be161430587e1155936266428d878e2636026c2cac90fc22a9242bc90710ad360e3f08a709b03107c34b4d7f881a134a6becaa50b7e29a26bdc02303521d026bcc77112922adc6428741076635de3f18a5897bf25245ef8a2a9aeb182c2c24d738046009c2be4d7180fe043442e88fd10e535be1dd88129adb0f641aa4d6b885e121a6b4c7210d31359e3898d6585d61e6a688c0a5013e115422f8d109ac70c041aa4c77923a258c63b4d3d8b7e34f26b0c7070be5357e3ef89b4986311546184d5d8e0e0e5a6adc08100be356605f81849aaf1e3c1fe4b7b923a258c5bd4d558102017c18083030309354e2ac87c49aa30bec3e24d4f86021f12655ccab0e15353648e896318ee1f126a5c0b9072135263a589d49a8f029404f8963010a12bc258843908f5351623a8013082e0c1c3e24d43814a028c3a4875d0f721ca44ea4d41875e0f8a69fc3c9067134f63688b75814a027c5ba4d3b88be34e629a84869a6f0bf43e24d35810602146944d33890a095a698c60b181134be17f87c49a5b1ce405280a310421b2c3de4d2b8aa21662694c68b0f05349e1cd830e9a4b0e643f64d0f9a1e2752691c33915b60cda42dc85b00fd34860818d1f88be162268ec0c51a3703e40ab4d1985d626a268bc739191534563ee89e09a2702044b180eb01ca0492688c4a91371343e06d8d0d8e2a1a62685c0f90671342638284d29a0f03e42c34d0587b22032681c233067534060408963027e02c40924cff85fa0e4267ec0eb02c133ee3a586be99f311546554ceb818a33aa67bc3bb19e61e5267ac3370d820eec679c749101933c6072832e99df0db4075837099db07a44d24ceb883e15ea674cccb0f89339e109869899cb1f844ea4ce38e060e5a670c5b717d1337e3c2870899bb1c4c34b4b6b96d601fa66dc5b30fad3366069831099af14d43324cd584260c32669c75313a1334608d815e999f08e43604ccd82a6052c0614ccb80261a42635c0a5013e02144b18063123a31aa664c2130d35331e1758254998b11542544cc383d2199a660c39b136932fe040805f197b03040c34cbb8102258c05e81269973017c48e80b701e932de0418081075e2ee41f14cb5814a028c3b88c178e521ee2602c9d501b6305c34c8715180a2762659c2eb0f2932c63198684982f036c4ea86990e2a276436b8c17137132be29a8cad8c161992655c7490d7d32a62b08184994b11542554c1781b6329434c89d5014a028c04280830e2630143e48c16994b32944e84ca78e263212652c45f1036161435f86090e92202a651c35f06a130164108c049943275406d86990e261c544ec8c9f990a304264ec3990fe5326e1b287d299331e4c64bc74b13a132560ef866a99272bd44e84c9183d22f62647c0db0d31322e40b87ec990b205c3f54c798d221f12638c7870f7531ae228847b095531a63ae86be98cb0e640628321062626b262bc3af065d2f4e2178bd298ab14d43cd484b8146027c1af827090731d7436046c38e921b0206dc9d50d8626a462a80da905b1b044e8482b866e1fd612483f681b71b0c4d487f5042626b410189d501b626940758c8a81b71b0c4d48213135a080c4ea8c8b01b61b0c4d487f5040e08444ea895f123202540628c5701fa20e409e81e903c627242dc89b918ba0024415882d1096017438d8c63885a1a5a62ec42308ae122a41cc6c31352084c06d87f5018a315c1088693007a093c09889b90b72272463583fd0776275448c809518ba199c335819b09c601744288839115e1f8c1d44c5d80c60184304861513c2203c3f988170e8d315e09c8137007a26e42dc81e91391314e0818c7a967720943f547f598ba036c36189a9042626b410189d500be24744de8c7518a6315c4e487f518ca))) (q (q (ReplayFast.packedGroup 6 0x5245bc9130029022e0458014806b00d400a405d916e0172004c8b7001122d645b88b4911f22dc4474875916e21d2424c8b7109121ae45b886a90ff22dc43f407f91de01fa469c8ef11a5232647788c890a323f4428483d91fa20f241bc8fd106d237647e88dc918f23f446348a991fa22a2423c8fd108d20ce48188329117240c4454871920621c2433c90310cd21164818844920b242c48248f5921623d2470c90b11c1233e48588ce9137242c44d488992162222432c90b10c9217e483885e9133241c44c4891920e2242436c90710d91f9e48687e6920b24243f3485f920a1f9a42ec9110fcd215648787e680ff217c03f485190ba01fa02ec85500b9213e427805c907b214402e4009907a002241bc837001120ce419800895b700b456d4aed805e2bb2674c0bf19d138c63458e3097bf1ce45ef4e558e962bd23ecc3690fb138061b48e00975f0bf45d7410f805a043a176c09b05d907ae04c81ea81b3006c06c4217803a085a10cc01d043104460168110821b00b4086423f805e08fa11ec02f047911a6018846888db00c4236446b806211aa21ac01f086910ce00f84328a6f027429b40418032010201fc019007d14ee04e853a8a73027429c40438032010a06bc01b01ad336e3688cda844f0a841134e4b8146392a58ec0a516392f3e01c8bce996b205c65a4bff806a2ffa2a6c0a50a9911ee01c847a88ef00e423b4479807211e223ac03908e9113e013844e809700cc025454f814a153a2a3c0a50a8d152e052854a8a9302942a440ef804603ba079c02301e503c601180f081eb008c07a42f581460bd217cc0a305f107c605081f083ef02840fb40478066011a0fcc0a103f101260198048963700e458d4125806a0492093c035024d04a601a81288897009c22540f7804603da17bc0a305ed07d605081f4848b00dc1224243806e090a228c02708a11136013844c88a7009c2294e53804a089a112c0250449088e012822283e702840f94d7f89e235fa600c0271801394636987d69c9f16bc3ea4e4d84360a1a725c29f05ed39260f483f89c8f13342f54e458e521fb2721c4cd0e11390639787f29c7f01142574e3d8ab2166271dc6090d0138e602281609c6f1bfc2f84e35860a0e42719c4450d7538c6398870909e21aca717c1cf07211cb6395872d00e138b6140838e90af215c03f4e2b854a0a1a714c639101d389e292866a9c4b1af419b4e23858a0b0c19b4e2183320c3a429c05d11de214a70fc2dd04e138764078e1b8c12302270cc335026d385e1148e1581f20cea458c8b100fd20be41780089c2711542d04e1185760ae419b4e0f85060e3a706c3991c17031418748bb921622ea704c6dd0fa5381e38a8a828fb31b742e587d89c0b01140ab4e03850e0e3a700c0450b96057a6ffc10313d937f62e587d69bf71d244094df9859e0e5a6fbc7db150537d636e85b30fb137ce238859e9be30bf41c74def883e1a6a6f6c5590b3937ae36e87d69bd30e646f3c2030619379621d86b29bc7080c1344d4b860a352a6f0c4710b31377e3f08a829bbb190c4094ddb85ba08a41334dd988aa37620f9c1c3033e07ca6ecc5250951375e36987d29bab1f7453d4dd38d86204a6e8c6090b0d373e30a85869b9b11143594dcb80fe215c4204bc98e261e6a39ec73d179133a60608ce89b9301fc42b88a29183241c4604dc78ea62a026e2c06d00d61d1a6e1c5530fde2e346e0c5eb0562068c5a8807087cf07440ea8b5887cb0f9c04683e49b7f04e409b81e9141e00f45354cbd86021f141c7839507ae32f26dec6130cd636b627f85849b5301b403783b89b4b07541f44cf590361f425fcc32d065206a40784b4b96962e2e01386b6963b13dc2a34ad595aa2fe458e8035006e021c044896f16c22e2c6a08c8b0e5236a25c5cb1d132200d401b8ad512de2d844b9881b171625ac65bc2330d86203262dc3bd066d2e2e36c8c9a963b36b462d881b171636b440d8d8518b62c743bc82cb101618e46d286d9163a0b2c3bc881b18b6202c31c8dad1b0a369465b87b915aa33d44a68a2d0e8236ee1db87ee99eb206c62d8d851b5a2fe458e877905960f7c40586391b4a32dc3dc872919ea367652387e1147d33d640d8c5b1b0a36b45fc8b1d0ef20b2c40586391b4a32dc3dc8cf51b3936e63f28aa09b3b1ca46ce4cf58466206c67a4d458fca296258ecdad18b6024c326881b16062c7456a8d450db21f4c1b28db7945e36d63f18a1e9a8b36b462d80930c9a074440d8d851a8a156c23a85a10b6e0f8462d881b17f236b4049864d10162c0c40d8c850fde1e743e9836b076e1d044a887e11281351640d864d101607445ac8b0307c2316c6d68b1d17f236146a285a308aa1fac3a487130e721e743e983651b6a36746db8db315022d1c5374db794762d1c51c4db594862ad45088db384661b1a5fccdad18b6206c2c086430ab2203c4058bf90ef2024c6cfc1cd0bd92b566d6881b1b0a316c2c0830915aa190c2ac880f10162fe458e877901260f840e88d449b231ce43f54ad59b222b525ddc037177536466d68c5b10361ca43b88c8b101a367c1be8b1d0e1a00445fd4ad59b5a206c62d8ad51b5e36426d8c3d91ac536be3bc83db101936466d48d909b5b192c5884dab85e21de43dd4da9930a1f844ca4ad59036361456a87ee9b43008c013857a9b0b) (ReplayFast.packedGroup 6 0x3f064bf870e9f7f18047dec0d50ad53eee29986649f73158418187c49f6f0f0c61b4fb58a6a335c0ca866a9f6714c438b87929f630e6441a4faf807a122a7d6cfa50be13eae0e785f09f5321444424fa78cd6138c3334fa5834202cc0774fa38ea62a7a594c5531ae615dc2bc8b8d0bd603140d080b3030a1034278830f011e02041cc8b2909a5388626e84b887470e8c7104fa19e162ba27cfc4130a2e11d27cec72f0d7130ee1d18c3a9f3716742d184710bad3e66215848e9f2f26b4007801112213e5677d86c0836f15442bd40ad836e02b40b64f938a52116c2464f91837606cc09d4f8f837e184c5744f8d907a23927c5cec701b13e2605485869f0f14a43354943803600644a181389f0b111c35d4f83823605727c0c48f136d3dfe22385769efb08145804f7b815a161a7bcc4410aed3dde43b8c149eeb15642db8efc9ee7142c2c24f5b90ae3d6c5744f4f9e9e3dc63ef8a349edf10c457d4f6d945e1d345184f6b81a204f27b4c3990fdd3d9e518875314593d960f489e49ec7215c5748f0b0ad615a42188429182a032c4174f61885e122a7afc2111ebb215c5748f0b0ad603440648f5b982a3cd44174f598fbe2aca7abc1bd06713d567858c069ea71a2c35a4f5190ae2ba442d8833182a3c2c79a4b9581f22e527a7c7df0fc62b2c50d8edb157a3d3661e8ce69e9703540668c15109e2c247a4c845045a3d1e02082529e8b107c2b44f298b963ca27a1c3bd14993d062db8eca9e7f0c0c4b04f3d812e026c12b4f3b857a0b0c1284f3990ae2ba460a8f0b086215ba79bc85710b62ba460a8f0b1e6a2cdc4194f35884a15a2799c3391c463aec0874f31819a15b2797c42f0d3d3cb63a9894c9e572524397873912a21d344aa4f298da21f42793c5b309613c963ca879305c23a82791c39b1e4307841fc4f1f87463c7606a830e9e37004400780369e3323fc3c4876a8e671a2c39986b89e2f00f42474f158e3e14cc3c94f138e5e307a788c2130d3d3c3e02e88e70c0d370e06c886710b537063f787eb1b8217b26c4c7ef0fd60ac42a98d731b863624397874300e2068c0d485f10afa3c3628c8d7e9b131fbc3f582b10aa635cc6e18d89035201c45a885f101663a1a6c4c2b10aa635cc2bc857d0b7e13e42268071081a3622785c6010bfe2c4a778c5ff1de13c26391805d11f13c1e2d487d09e0b273c4c78afa9e07084c6754f01988626544ff8361149933ae34d8ceb06213bfe2a885ab1dfb046c2ce4efb846208b45754ef990ae22e277bc5ab0aed3bd61018c269de717dc778c52f0cc93bbe10186ba9ddb1adc35982af04453bae08d834e87430e84774c20f06193b9e46088b89dcb0bac6214ee385d61e62770cac70a6a29c276fc8cd18293b7621a80d710d622fa76dc72f0fd53b6617583f69daf1ad435b87130e72111c5678a771dab0bac62a4ed38e322c4a768cab70eba2ad2767c7c1069d3b362e18ecb86c21f52764c0f9069d3b1e433884e9d8b027404c866a938b2714008800f12053b0e21a8009117d3b0638e89769d7f1f7c75ec7e5154d3aee438885a9d7313e43f54eb78bfe10c42b44eb5944e182c5124eb38bea15aa758c39b19a93abe3ef8ead8fba2952755ceab1d5a2a6c30f8a8c9d5b183c30a8a8a9d572acc54c860b154d3aa613f870c9d4f192c32680109d4b144c28e84ae9d473a3c20b859e9d4314cc2968afa9d3f073c0c34e9d807a095a74dc0850102195239ec73d00e23a6622486b88e5b1cb43844e978122146474ac71113060a12749c51d0a321072748c08701161942747c039006a167a746c5130a993a2e4fd8d6513c53a2628e847a9d0f073c0c24e8599422732741c69712152e2e0128b8a9d0314d401e848c9cff286c5628c87149939f629086551cf702343c24e798a421e1473bc08d0cad194e01280230659193e329808f0c9d39d604580870cad39ce3d187a70e1139c62aa8e6f8d1e1f12736c1d3024d39ae0e98128961f2c3c5564e69844a0cc2733c09f0095399600583069cc727c40818a3e9cc31a3c00a4b3985fe2ce272fc121069d392e17f8e4a9cbb0c1c01a803706a5396e03681849cb3009401183309caf1c2c4bf86b89c9703944d0c32d06560ab4112499d8aa6133c2638999889a15da4cac3bd07ed264651c830312252636267841c931316fc4c2c6d10fad260e38482a50e2125fe150822292f70ef45a0497784221a6200ac955002925ce49e897692df24e44b9496b925a25ba4b3c94512d5258e4ac896692c325744b1494192a22582489c935122524464948910921f2484487490d929a2432485c949121524264928908920f24c448349039282240a049c91d012523f648e88fc91df246c4774033804200ca014c915005122de00b88b6844f00941134917858e392a025c0210095011e0108046809300840244041812e010201fc097007d010e04b8042808300ac020403f805600fa021c02b0085024e48b809280230044049400f801e024a00ac999002925de4c1801492e725fc00a496f92e600524b5c9890029259e4ce801492c7268400a4961932a0052489c97b002924464b78014921f259c00a490d93220052485c98d002924264b58014920f25dc00a4903930a005247ec963002923be4b080148113022400a4087810e005201cc039002900de01b8014806700cc00a40298052)) (q (ReplayFast.packedGroup 6 0x2c85988230fde0c5485c8307001a43ac5a78902a1730c540338065217143ae005800d2166208c3f7831512221f0c6b9893d21ca25248758f4d121143ae006800b06be0da44968307121e434c4ae861f167d43a63ee895ca1cf1f9449850e58f82009c0068069001600947ee86b70da21b4c365872f126a2434484801512a2117c3a585850c12187c4ae880f067e36cc49650e38fc22542870c16102ba07140fa50df8fba240a86ec027004201a47e6c4ad1f9a12c286dc2fd12514366604894ca1af1f8c4a850d58fca240a869c815101e2be416c87490f82019c013800d00d2002c012830107ba0dec49680930fda1ddc3bd890d0e8e1adc36886d3126a242422f8db2a1a32cdc10a820d01aa433e21890cd88522c02863c6b9129142d617e90c0a16742cc4ae893d128a1f0c6b98939218e24b430a8b3f124201940118021001a002c3ee8903219243340ab81590f9a1fac38990b4a19b1f0c73581292197072c2f650c98f8607d40e190a30bd9431e85990c592ba430e18090c18fbe24c285fc1d90ccd42f6604890ca17714642f850b380ce019440a87ef21660bec85cc301077142ce40a87ef0fd61c4c49e89450f8635cc49c8065001a002c49690b3213e0dec4078e6b214642d485bcb3f121d42d63e08023004205640ab87cf0b962e2c49a8b471291427e032800d0016399418a909f2152243a859c8150fde1f0c006800b0c12182c57c880f12060dec16c85ed039a0f8a858c92905fa241a857c7c30b523682854c92d1cca396449883bd073220543ea90a9215b39244a250ab88ea168a854c5af214f2d1449e41f983f207c433990a5838e203a84fc8150faa008c010800b16b6427c2db8e6b02ae428e0e481f4a14307d40ab509f95f2203c16c83e303a2071c0ab4b838b4a2e0a84ec2150d31426e1b3909981d60caa1fac2df058a3cec1fa8203212f0e641975095882a144423d509388ca119c5755091876a0edc038508f87de04da846c7e11595422e6c487ef21131fac1d883b309f201c2843c3bb072142162fa8c06a10705ec2f850818c12161283fc545095d41f6205847aa0f715143445079854a0e5283bc39105460e5a15fc1c30d0107fe15f81ff04ed41d667f839505a238aa839c21f0d6941c68238696a0df0ce482d83c710ad40e63f587ef056240e403884f720db19fc34481c903e140e60d381a9207141ae1ad8b61069a02c41eb8126a0d30f641c74ae591422b92833c8a114ad41964e4800f12cd2bfe1068afea0c70d6c1a6506180622c4c82e505f8396049282ec509037e2ba282dc33905820cea82cc4570b11415e063830ea0ab1b5402284aca0a71ab435784fa9d2b1f0474a5051802200d2827c45b0b09413601180270afd412e2cf851d179d412628f8bcea08f107c2bb4f81813a025c7c05045816203ba821c8250fdd41060fe828f04f140fe0668832a07b14c42765011819a404281dc6e70d6940e6411857f0d121a0c28984f50fa2126c2a45037834e40d615883b8a067124c205844c90c32184314503184263432817c8d70a6d40b631d86371e35320e20f8c829faf02747eb502b814202943424b9f8e862e7a814cf3d0426272a813c42b090d4096345872f004a009c35c50238046009c2bf8938a04302840528688a03f00c40168588a03b18bc341501b8a6e017446f501988621c7c78850178bf615a280aceb115393fa62dc8fe8a027111c359404b80963dc2808c10d0b0d403e0f483fca01b1c843ca500b845a1b02804c577200f1034801c4f108993d3e7d2857c90570f0c724404b8fbe2acc7a7804b10553cfe22f84868097286c0258f3e9feb1c7c3908f01908a213a025ca1b07360c34101830f018a208456782eb0fc62b2c397868b0d6a1f244f08c4307fe3c044ff81d902c23f940254fd194ee3024562482b8fbe286c4158f3f9d622af2594c665036a19b2415c82b16513b5e29984e90f252ca63ef8f4f1052309c101873906ea1f8c3f98acb1b522c9e34586b90d6a1e8c3668ae3089520ae3ef8a1b1e9e3fd41cd8cd5157a309c7e88609165227fc5938eff149a0ef44154b279fb618241cd830f018a309c101873913c22acc4ae8eab0bd617b42be87f309e2068c03882a31ffa27844ae868b164e1e8c76b4b298736286c18780c5184e08144cf895b15660dd409581e91c92310c063837307760ef41e0824f149a04ec07c8b290b0204441a7886f1e7e10044174b299fb618247558b290afa111c2ea4fd18fbe2acc50d8fd11d7e27fc1cd90030b5640167058feaa0070e6c4ff8565133e256c5598a99184e0c3c10280c51f123fac2e08a771ffe03644318b092003115c2c24fff83ce06643334fd18736277c4cf895b198607a4613830f0cd60fe462180c709c60ef41df83c1049e3f4409d886f15d236f40884ffd8fc62b2a7fdc4471fed3fe6062857c9fef15442d385769feb20a47a74ff38152043a7f8cf17083e1b9c3594fef8b5615e27f6c5c10afd3fae2a985789fd3154c7bf4fe79f5207aa7f2c5cb13093f8e27587929fc313c42f84fdf8a6a281a7eec6b50d721b442254fdb8aa2154c7554fd9888e15ea7ebc09b0f313f5604e8ea09e0b252c7824fd38a6a1e627e8cc3b07422c4a7e7c39b1db13f36288854a9f973a1c2f84fc98b7e3dfa7d5cfab0bd53f1e39386b29f8b219c06c4fc38d72) (q (ReplayFast.packedGroup 6 0xeec30488130e9200340058341002a17d432e89030f261c4c3f983bd169e241a895d11312720ce4894cb3712520bf41de8930a24f0eec006800b0682005448a80170c1206fc4098fd50e921e4a453c8a7128a0f2419c90ef8f86008c010800d001603e408480fb12e624842d8859d0cf20562862c973124239962d8859c964f2c4c0de8ae8914f1fdc1a08b8b0cb620a21a0c00d001601940118021068239944ae8825128a444c49c91271292431449683c9067203e459390ef114e042405480fb12e615b42b58921085e17d448989030b6a43240ac4b27a24e25248898939001a002c1a08825128a39944ae891b002e10a42b487df164e241c45282fd1e16449448848a7922a005c41988a7164d431673290c4a24f1f04013802522312c9e889800d00160d04732895d0f1201a401287db0fbe25044838729164e0bf418087f312922444496839907920cdc18683f7042a092470882eca24b085488ec3a5061943be006800b1cca25748778907060224b41e48337221b08e44a650ef9cca439285ac96b07860c044834e65902e0d02722c2830e150f3e6b9896e86830f3c886834112ba203419f880b03aa391432580931b5e399418a87ee9c8b0f3c886834112ba203419f892d07760cdc19c880b0c120034005891b122a005c49e810902161614486823b0472424a1a0c7c1004e009487783cf0682391449683c9066e42d4496910d079e00340058b8b06da444c13286db127224d4486842f0d2e1c4c3dc8525090e1af488e4e45801a002c17d8301122224c4889839b1d6224e44928c0306ba24821a0c00d0016430c006800b079e0d044868021004a0f243ed8337128208cc492826b05ba0fdc1cc8e44a24703e41998b8b004600840ac90b506dd0d061148341125a44861e48336a21b0034005910d12ba1d243ef8907060224b488e8749001a002c88fc6bf1219447622a800d00161f0c1e48339100203e430485830b4625ca886c749079e003400587c31236245400b87790eee1dc4486809312a206b436086bf08aa443440783bb067e074449685a3199e08ec19c893d0212424a886c00d0016443288dc31506f60ee288cc7390d71445e2b38310a22b07943365113804e008c3e1857c879f009c01187c3001600341e791118afa25ba886c64922171f8448150ef92921ae439390dd8fb62542857c23312990f3e7b483ce8ce718f458843cf801600341e789110ce6300c4874673801600341e7891121ba25740328023004242bc33989730b6243bc0ab90a5a14642940fa50ef8b260464854880a8ce742bc0328023004219cc0ab80f90b0e182440783bb068e0ce4496467383b20fe41dd8673101d42be0058065004600840b0815d038a03e40fa90af127a04a41a38dd1101d42be71483bb215d4376006800b1806248486e90c3a18625aa86ec02300420f2419c83f921af03e4860c1d902ad42be011802102c2427e0ec83f8879f0f3c85a895c9cb3161c49e43cf879e39641cc80650046008484f90c10c7225148518e491242055c2c990aea183427c17d892d001a002c3e18021004a203c40587490ef21ddc4868245012607442ce85a308aa11d424b826d1b66242284fc2fd1262430484f880aa18324f41e782fb125a01940118021001639ac5a2892102ba055c339c673214542a63bc877701250f3e17d892d05fa24c41dd83cf12ba203484fc77121ad2e2e5c5892905f642a472c82fd213e43044ae50d396822532854c94d171624a4006800b06ca242417d892d05fa25ec4984b9585d6403a5c5d0a921de20844118b95124216dc85787cb21ba2e2c49a50af80ca008c010816102ba04640fa4b8ba15242bc49c800b001a11f45ca89210b6e1f045c587d712920da48698908972b002c00690ef1046251485490af1272034c40a895d104200543e08069004a443449a8535172a25247ee87131e561e4a5cad0a9215e24e4005800d21de20840698b950f9a1f24885910f80ce0084012826d04e20b2417b4b95a15242bc49c800b001a43bc411894501a607a44108015221a24d429a8b94991b0c3c1cc8c8c972b1f0c09b8b950cd54436006800b0b66437436886dd1292442e484910984260c42877d0a921de1f44006800b0b6e243c8578939220f034c87b51058e263a0a877c00d001643bc4a486d312121b2c00a90a9121a1f040128069215e3f7439789510e960c24033806516ae25ac180910387721fba880c7e3126143fe1cc830ea1fb332448450efa1de24d485490af127243ee21790f9987a1a5a87bcf69061d43d62db90f386d21f52877c00b001a42a42d986d10dba1b5c3ea89491212243400a821321dd43c61758250a1df42a485789390622034c4908361125a43b617590eb846609427c1c02300423e0a869cc13126942de22f8c86a1670bac4ca50a9a16624f43e1800d0016208c6b987ef12720e6485b87d50b92243c854896b05f6300c48850a98fde0ccc869892905fa24c485490e58fbe2572869c333001a002c1848b3f060e18245a790d3120642e630f895ca16f42cc41187ef0fd61c4c3e18d73127a00340058315122242e449690eb0c1242dc48190e512922cfc490836919ce242285bd0eb0c1242cc41187ef00160c5485c8307070624b43e1800d127a0e643f580690c6617c4318895d09a60f2439480151db224941b490b6a1d7) (ReplayFast.packedGroup 6 0x229e3ac8bc68c471d64312880086f7444488989390c4644e41bd419387fa064c1fb4623801a002c1a080151cca444c49c87c1004e00943118793114e252435c872f121a1d2c4a848a798e6188e006800b068200543e08027004a1c4c38f90c686f700340058341002a399489f8b8b22220ce48588945218a43bc19b82290666246c48a8021002e009441e8c1510e6239442b914105ba0bac4928267228a1e4c389862312ba206440787ed06f60c541834623971625148a2800d0016444419c90c5222624e445388010fbe18943118907021e181417e8c0712214516006800b068200543a4875912ba450e40c880aa28339948588945222200340058341002a1e643cd83f70eb21c4c1cc895d10321fb289fc2e31c461e62732d111066e44cc5c5800d0016444419c90b1128a4314889893921de03e41a080150f86246c48a8017227e25cc2ce8e650b5a243c49a85310a562ba458981e301a20fe409e819b090a15ba89fcb8b22220ce48588945218a444c49c90ef1236245400b91392276305442b913d8a0236b289dc4e109c615a289cd12307f244de0ca81910ad5448e0cd81970ad539963e18e64a18b03e43e1800d0016042c07f90c4a16343bc006800b22220ce407c833717160d0400a87c3122a005c8918535122644cc8588fd5021603fc4b98921226b16d42ce50b1a222003400581e707f20e7c1d390b0a26708ec4a65123a22200340058341002a448c3cd912b9f620fda891d123222624e448d801721de3c2c43791110672229c48a8e11225619ac0f081e915d2043c2c28467129944ae891800d0016444c49c891b002e43bc785911106720d0400a8915037a197c57483f90a1a0e6441a8792a24700340059113127243bc888833901f20cdc4538341002a1f0448d8915004e008c0108017004a19b433281d9036a07a40f3892102ae44ac70882eb07e624941b18911061a07ec7ad850d0c261e4c0878713224621ba895c00d00160d0400a87c1123624540138017004a1e643cd8e230a1a1c4c57491238d722c4c38f8948a1df4444006800b0682005417490ef07ed4446006800b0f86444489183cea223003400587c3004e008c88883c912ba2e2c1dd880f078a246c48a83c7001a002c1a08015103225142968ae9077a241c17e891110261d243e08027002e009489587950e261ae44a487211d4244b67858fbca25700340058341002a246c48a801705d20fb478e8ea0a2470f244ae8b8b0776203c40c894510261d24006800b068200543cc90db07e244b433550db8f320fc43364b8ba256436c4ae8609001a002c5c58341004600841e488290fba0ce433c8671120603e48918161176e243c59f893ca257003400586090682005486d895d0fb6250445387c31236245400b87eb0e261cbc4a48d730fde24e41cc83c922520ce419b880107f21a6434b8759036207ec2148aeaa1b700340058341002a1f04013802521b61c4c35c89490e2a250489587eaa2630e04142512b8fe60e64199800d00161f040328023004201a440c8803128a428c3858709070214642688931060e192432183bd062a04a4724911b82ae248286dd0db22560eec88d8f6907ed446e006800b07760cdc1148341002a019c0328021004a0b74175892504ce446c3f7512ba1b6003400586090682005440687490f2a1e4c7089133128a44c4006800b1c220d0400a82e9225544c60f39130a2671d24304800d0016229c48d8915002e18e449e85870b0a24340858ccf212544c63e1800d001644c286dc00d001618243e18819128a436c0f391318cce18041e750db801a002c1a08015225220644a2806521461824453891b122a005c86d82e918aa1e6c29690ef07ee0ffc1de8663120e0bf489883c703d224444818ae910b60c3c186887910ca0364104816b106617842028568a2630034005891300b6182419988a7123624540118021002e1924321893d02522cfc2c385851242042c0ac8ae910b6170443288bb127215ac2b480d708060c34419820b086943be006800b073a0e9485850db801a002c1a08015225220644a286092256199487790db120544ae006800b0c120d0400a891b122a005c29685331faa30540f0906f0cce042c87789730c86240a894c2e31c461e52877c7c3001a002c2fa83cea1b720644a2800d001618241a080150f86246c48a80170c92191c3218093127a0ad42c3858502163a843c986650a162ba46b98f0b1271229e006800b114e25ac17d8911060224c43e1802700460e6c18780cd2221432629a866c914f1f0c006800b21b6042407d89731242229c4b785ab1b41229e86d80fb1242002c006810912e602a407c88a7001a002c3e190c90b6216745db863921d2240a864c00d001601940118021128a15ac2fa89030fde0e6418790c912520c540ab48a7801a002c86d80fb124204244b980a901f21f0c3e0802700d2009445390ef12ba25142b5856d0bea240c321859d0b4617ac2da851709a624d42178f9d1291436e86d8945225244aa897d0af1211436e86d912b8672444c49c87eb0e26003400583bb068200541e483bd12ba241c40682fd0e9224443ca80cd07da0c3a894c8a71032257286dd113127200340058339114e25743e191290b0e25cc89585f51206190c2f68163077a02bc48380cd21b544a619c91131272229c4ae9129225b))))) (q (q (q (ReplayFast.packedGroup 6 0x3da41fc83f703d638447d4504f8c4a413a7ccc309125a0f248ac8939001a002c19c80f90046342449080210cee19f40ab836d048e042c2e389350cb6209400a86231f320b8c89591289f3344e448d8915002e2ba442b8841110200fc0f583f9074a3cae589913b1f3119de8ac8939001a002c49685811a12248448d89150046008400b86770ac643744ae83c9067244e407c810b02b207641fc83fd07320e9470887ef104a1fcc00a87130c462ba4589913b0f2631cc79550dd8c6643741dd917b9032203a86ec81921b945e60ec8158a1bb24b468489210046008419c80f902b2076461acf6907f119de1848d09124216048a9836d048e456449c892d0b023424490891b122a008c0108017001619dc0ac80f9025245c482d833b0b0e16240d683990a120c3c186885b019a07ec44a9093047d19de496800d001607645c58677120d2e2e1de8c348cef342449081ed03b224b419f806700ca002c86e839907f20eec1e4895d10322e2c0c383970cee20448bbc2d301261dec1434677804e0084006800b0c1219dc2c28455095224d422f890c9717206431987eb0bd619fc408851517154376684892103da07648ac8939125a0cfc032800b22ee0fe419c913907fa0e940858e1122ea25748bc8391071e061c3f786790bd61fcc37f90dca2f325748bb833f12362454032800d002e01a400583eb01220b441ca81870fde209433c85eb0fe6005426987130c463904574894918e62c4a8bbc92d079225748bac8190fdd45c64968581067e003400580f90252072c19c81d1077a45861c88906a2b3342449085652225454e0118021001605740b090ef838a04a2866d059105d429e01380230b4a06da7b0c62f176e168c2d684551ec224d2684c00b001a24b46848945214e43bc1d383a50732246c48a8023002e1fbc3f9881912ba0f2419c8337020603ec4b98b831272034c18881fb22a615b427390cca1df246c48a8023001a005c0058c0312de41345c185b9127a24d40819057061a0ce482d833b0b12416459f81fb105e4172853d0a7180e24e2853c00d0016009c01190a72282240a853c92d214e0f244ae800b001a0ef448383bb1a122514095830920461764684894500160cfc032863d0c7e3a7c04983970506438a853cd09128a24b43ee895d21de18e485350ef9a1225140958309204715940338065204620643f7880b077207e4407868507b60f746d0c51501253426006800b22b224b4184812b06de008401281e91a120cdc1fe822905ba43ba684c00b001a24b40f483bb079225746848cc30cda18248b0896f228a240c30589730aa2368440785a7102e24d429a8014a2c3301c684c00b001a24b41de8907079225741e383c507760cfc48d8915002e01a48b8893922c2300c2fa85ff0c0225cc1cc83a512062c4c321838f0ab22ba42f5881309fa34228b8c00d001645146b989030aa224f48b6c60b167d459e3098f86a2b3002c006916712e645b42d9893522e245644a291691272034c0f48e4907321fbc006800b10421f243e6910f17ee24228b6c92d22b22514005800d22ce25cc8b4893922e245d472483a7074a20544ae8821002a07a48b680f901fe45dc33386090c1e16742ac8902a2ef246c48a800d002e002c2fa89030ab2167c2ce851d0c12191404982b51d4219aa8bac00b001a459c4b9917122b225148b9cf691c9145c6496833f00ca003400583bb077a0f24483895d102a203440786430c9619348b7ce9f01260b4c1cb516da2b22514005800d22ce25cc8b4915f127145ae0f48136a2d316a48885167a2b22514496800d0016040c8b0896f22cb451448191638c16161a8b0c92d0206457e0f480d3026d45761d29060a2b343940699159061d456e3ea87d10da60daa8acc39910461fba8abc0d3221145561078b128ec71d8c42b515392921cbc86e5151859e0a1a8a7c0ff0671453621684e3090d452e01380210a8a16b42585149804e009436786baa28f437c8a2c027004645062a9857c915f20f4457512795b6161a889c00b001a25bc2de9022a22315446d050ef84ce44ba872c00d001625bc2dd9022a18f101425b50c5918a11aa861c4670d7d42c608585869ccb168c2d384749717003403486f709a50dee0218138868f246c48a801703ce078475043418c12204a19fce651242002c006837b12d642c44ae833f1cb20d1c3a48b8b128a002c006837b12d60c0449882fb12221f0c6b989391e3e0d0400a891500ce019400b83b90fe61c4c3c9879505c60ba47ea90a187823c8a1a3c00b001a0dec4b5830112620bec48887c31ae624e478f8e651242019c03283b9106a2e2c4a2800b001a0dec4b5830112620bec4888341002a245400b834706ba24241758fcf07421e6c1df83c11fa90d1e5c58065004600841a381572146204a72cc0f9023639621a3cb8b001600341bd896b00ca008c0108346867f42c44ae8b8b001600341bd896b060224c417d89110f8635cc49c8f1f1cca248403380650046008430483b90fe61c4c861874910260cfc1a3c3e1068e4282861c00b001a0dec4b582fb12220c04498839b171625141a080150f261e5433082e305d2449c1fc50b1801a002c1bd90c29ccb1f0c6b98939001a002c1bd896b05f624441808931178f034c6934b8b801600341bd896b06020bec033806522060c04498881921c9) (ReplayFast.packedGroup 6 0x248448d8915001a002c1de839b0b2a25bc46385c1126a0fe40f381e1061a0c3c19b833907ee02a412488479c220364431886910ae211c694c03f1f25231e184806700ca0dd41dc839b125a0ef4244893d1a122484011802107f207648b881588b2b24b41cd830d091224f41de833703f630fc78e820f128a246c48a800d002e002c1fb82911c223cdc309858508ce2432244c92d091224c41de839b171607648ac4489925a00340058d091242231c10789450b2a45fc49c85b5126a02340478027004a438c0e681cf0386060448185f50ad210bc4a4848907922574407881322661fa440b8d290d7144ce19f8067071e447e72082868913342449088c70b6e083c2ca811922fe24e44968945166e0c24011802102ae0db41238f1d0b6a24d40d685810672122419b50e38b2a003400590e303aa0f744ae87dd120615642f64489a2aa0e9424450e38b2a24b419f83910732447c1e4895d0c9a438c407511f9a122484107859522fe24e44968945061e033418681ad0b02246c00b8fa106720fdc0ec810f05224554785886ea1c73424490820f0b2a04648bf8939125a003400588c7128a3c742da8935035a1934409881703ae1d2400a81d9121a14d47d083ff199e44fc8be48c79a1224841078595023201940118021001a002c0ac90a3038e168422a88c712ba204c3a4911e9f4324b419f800d00160fe45c5839922c1231e6848921041e165408c800b001a0194010802302b2428c899859c836f16ac0db45959a122484006800b0b2a45fc4b74595925a16544ae83c9041e01940fa8d091242008c01088c70b6e438a463cfa1125a16544ae83c9041e251403281f50b023424490830900460084006800b12c62cdc2b580d506720cdc8aa80f9074a05640ab88c70b6a0db41f98935048e199c30d84889f4316544ae892d0792083c03281f51a12248401180211f42438e68581589f4324b42ca895d0792083c4a2806503ea34244908309123624540118021002e16dc2da8935067203e40ab836d21c6200430d865f0c320fe41fe83a51c223e82871c92d07920cdc114820f128a160401080250ff245bc87181e107f20ff4335839905ba14d43f787f304d61e9c4aa516f8ece2532871c92d1c460f2410789451a12246c48a80171e662ba40668f0b074a0c3a5edc3a51e15165619f8d091242083c03281f517b616543e2800b001a2f6c32189030c96024c0328e9f067e438c3f289071f321a428a9c283072d438e005800d17b6190c87189028b2b008c010858d0b2a0562871c68b21c52f6e107806503ea45bc1cc915317b62c944ac4bdb874e0e94684892122fe24e42c0820f128a24b418480230042003400587c7118e0fcc19c833701f205640ab85b506da24d41239181120615645ed51839e0200fa8c0c5f5166e199c308848897b703e4708891b122a003400b800b0b46115423a890d09fa2c4411c86bf1e6e00540de8bdaa2ff16ac88848c78f8e160410789451a12248449683091236008c010801706720cdc1fe80f903c205640ab85b506da24d412384890006033459b856d062217fc217884f11160862244c91b122a005c087886f10e63c2c5898847118e14bc778842b1e6a00fc417848904721424236516f925a083c03281f5128a34244908915001a005c005915907760f141e3880f1026205c3a48015121a0c341878ccf22de413449c8f1d22fa1e543cc82991fa945f648d8915002e0fc41748ea11e6e19ac8bbc5090d7d45be48d8915002e16d42d58935127214d478e90db0f32159c174848708ba3cda8acc581041e25146848921125a246c0118021002e0ce407c81590b5624e4186830f07f20fdc8aa829101520784785886f021d45561078945125a0fe40f083f70b02342449083090046008407c815902ae16dc2da85ab06da24d449c8247166e043c437830d066e222414881fb168608628a9c92d067e019c006800b07760ef4483838f22ee204a6d0c45517862432107c92d1b4225741e48d0b041d44ce2ac90dea2570b3c385420f9b42257468489210016003410789730b622edc86f4f7d912a08fa6d0cd091242002c006820f12e616c431c88191016203c89582d91efa44cc0a181191b421a1a899c5b1123a008c01081590b4207b458d4f7d925a3424490800b001a083c4b985b100460084685815c841f3424490892d001a002c2c0820f0b92454c1b489091efa257440e90d3225724b419f8065001a002c1dd83bd101e2034483863d0c7e18cc8b74f9985060f6c1cb4f7d841e24b41e4800d0016342449085810b92454c1b490d312113cae1438394841f24b461f820f0cef0f148998336841f24b48ac89391a12248433b85c71e3a24d4184891b122a008c0108f2b10862ba422d85850b12140407c8109090e12342158421007e091c1b681570cfa083c7b4830c841f246c48a8017041e3df2795c92d22b224e468489210cee171c7cc895d1e3a24d448d8915002e3cac420884510ae116c2c285890a020424243842b0842213c41783a504120c3278ec3a71e393cae79590dd873245d2866c81f10153cae187830d019a246c48a8017219a20bc1028209007e3caa866c91b002e108422b8569090e122c2719155007d3ea648a8017066a07ec8664f999a12248433b85c7126a456449c892d0cb6246c48a83c9067244e40858f99209e)) (q (ReplayFast.packedGroup 6 0x1f6c3f0890712ba240c1ec8bdb228a244449c8c0312420d741a7910f02361b54486893d1caa24d229dc68b1f3908ae39c9148841f0cfc48e8023004a083c4948fa112aa08ac4a4832f0a7624945ef91488a770034005890d1dd22d04496422b801a002c11589131dd224b485283f705ba3e844aa8dc9045244bc01080250db609aa115c53b1e5e318c1154f2fa14a14ec77483f705221a62115cee9214a0fdc29d8dc905720fe47d0891b002e3e4c0ca8b13114a08ac176893904923cba29dcee9125a0cdc48d90ad09d6005c77490a507ee0a541fc8195162623644528fa1057208ac1768939049a10bc247848b0cc613fc29d50ad9dd224b4006800b214a0fdc14a83f9041e24a419f8023004a37247c9842d09ca123c1268925065a0d8c487813106713e4e006800b214a372477483f907ee2d0c115896e9b9324b477483368457246c00b90ad1626229419f8023004a083c494832d1f42372411582b905da091c1b885bd1f2607844a250ad8456079c0f189450b7a24827c9c33f004600941078929065a3e846e4891b122a005c60a8b1310ae220c45282ed048e09341b8812b22fe07ac7c9893ca14b083c84bc929067e008c01290969f5319b428085389f432534115800d00163e844a2892d041e24a47748339067e008c012832d065e0e641fb82eb124a0d8c487810312e6169449c83f9025a16b449a80fb03c60ba419b82391236245400b856b0ada139c2108b009f433ba4496820f1252008c01080251f420e641fb83f905ba0bac0ec81e9124a24841b1815704ce03e4114833c9f43083c494833f004600941974ee9801a002c496820f1dd224a27bec79107fd37261078929125a00340058dc91dd30ef45ed89069b930034005820f12520cfc0118025065a0d9c487832f073208ac6e489730b5e42b26e4c00d00162434496820f12520cfc0118025065a0d94484823306ce243c081833c9a130e647244bdb867e008c0128c56976f18f4049422b841e24a4496833f00460034005802504560ef462b8906963f246c48a80170d8a1b042858ae9162616562188697091313ac2b4422b925a0ce407c820f12520cfc0118021001a002c012832f07320fe40ec8159121e040c0f48973128a0ebc498800d00162edc86a420f891224f410789450456257430a892d07920034005890d10020cdc35e858488af0bac7e9422b841e002c006822b08ae008c6848921004216540ab81590b960da448489350f9a24b4244893d0cee0eec8694677801a002c407860921791656115800b091204a473581d1163d115e0328815214908ae005800d0456115c826896e88af16541078945125a122449e822b0cee115c48d8915002e3c746e4833b0b0e16248578f8f17b63df406685691f5210ac8ae830c9b93122449e800b001a1654483820f128a24b411586770776115c61f8d0912420cfc48d891500ca008c010801701f20cd40ac913303b207d40e18dbd0cce0e4457483991b923c2a33bc92d041e342449080650046008419c80f91f42056222bc92d1a1224840118021078a384482d83fd01f245e2115c92d091224f410789451a1224841848457127219dc123836d1dd208ac1e2822f066d08ae4968489127a083c4a28e211e3a30fc48d8915002e2ba479b8f0b162608ac89d833b22661992774c0230042184c6de90d70b0d38861d28ee88cef24b433b892d091224f4107894508ae24e478e8c3f1c420ce419b810922ce44348b8517d87b60e3a8b8c91b122a005c79b86130b0a424c8b7c461188a08fa8b3c3a5061a456614883f69c43122410784570b9a11f4496893d001a002c49c8f1d187e165448d8915002e0eec8578109066a44cc2c2890d2126119c574883f10f2233c0b58e2122b220328b0c30d04020e9413d51598e92333a710c9450b0a119423387f7001a002c40b80150d821d2c42e85f50bc238842b451338b061b144a650af925a122449e820f128a3c7461f891b122a005c19d85870b12182c7c7861310f2216c0b788c51a523df42b4840315da11aa7bec91b002e197c78583a51b9320ec1864bdb9236005c1878bdb0ad534a606680ae88af24b4244893d041e251461f8d091242246c48a85c1126a115c1e290af1a52000c084833b0b0e1624309845f1efa216a694c91b122a37244218d2915d137262b2891b122a21948ac91671b9244ca8acc1e707de0364187513390ca159448d800d002e002c86480d9061e0e9458991450a5e240c305866aa193015c1d3830f07fe066486482eca15f24b422b83c5091224f41078945187e34244908309123624540118021048e0db48578f8f15d2116c8b390d70b1542be184824706da002c006845707761594244893d041e251443290af22660e9c1878fff0c1645568a28902a15f24b4857833aa26724b4244893d041e002c0068595120e3424490833f00ca008c01080f90212055c06c81f503860c3c871c3990721115e496820f128a3424490830900ca008c010833901f2231c22b824706da055c7d0c1d903ea071c0e18fa0918f0e9c423c1e707f1115e244893d125a083c4a2833902120cdc2b28c3f1236245400680170016211c1d291451206182c77985851626213c22d845715d208d44194847891224f4496820f128a0ce40848c3f1a12246c48a830f108e0fda2cac92d091224f410789451a12) (ReplayFast.packedGroup 6 0x245400b8b13182a210c86ccb09007e116424550d384562524006800b04264094486869b08623d2e214822b1292084c48d8915002e0c4471080d31e9540961158c1312913e0e33b822b0f121b843c4800d001619dc5db89390456083c19f890d0dbe3e0c869834d041e002c11482410d822f043a4895d102618240e98e590126192c7364f83801a002c3c4890d041e019c0118021004a0eec812826704520d2c5e0895d07b224c41cd8c0307f224840ec8e048cef08ac4a48bb7127200340058653122219dc4a288230faa17242e2890f126a36860698c6c8cef196c6d0895d21b224847c191490b9624f449a865300ce019440a9103102a083c1ec8676a1b336844ae865b001600343298911041e2edc19f812b21b20d3c40a91470faa203c2c985cea28f1f542d98e6d101d436610783bb07b230dc4984da1801600343298911041e2edc49c833f1b421f4c86c890f228e0d3c1a8822922ca244c36e90aca2cb002c00681e901a62fdc49286d9121a2f0400a514783d2034c7c950d99b421f547c185cb127a24d430a90d89b43196c01180211b4224f48a38921229243940ab915d81f2373a8a4c0650046008487051479b4224f430a8bb7127200340058821002a194c48880d303d2301c300866b026e003400586531222083c19f80f902020d3c1dd912f83d2245400b8e4907fa0e9486bc2e31fa93686006800b1f06243c0f48bb71272194c48880d310420054013802121ae44bc33585250a6a244c2d98da1095144be005800d176e24e42fa89030ab22084304865d001a002c7c1890f002a08ac4a4912f0b661f2449a910f085e3c5c484512f801a002c6d08598a1af003400586670cda182430785351206244c2ac85b30b3a3e4e07c8136976f00340058bb7228e25725dbc00d00162edc86b890f22d224f485c894503d220548a287d50fa6240c2df860b126a19ac29a87eb0fde25547c9879d101942e62dd881d0fa92ede89790a7176d346e1e583cd15f52ede006800b0ca624f48978d1b041e0cfc8a28903176e0d3c07c8e6d0b0e408e81190b8976f002c00691451206083c3ee895d07c2408c1ef8bb6a25f00340058d1b121e194c488820f067e009c010894503d244bc88c893d228a240c30585850cd61154292904d0baa0d3c25583bb07f230dc1cc89070fe61fbc1ec87a7105144ce1ec8906a25f002c0068945220225cc88cc5511ae5443640b880ea20303e4005800d22c9346e68d894ca1cb083c19f8065028a07d40e3834e9a37159403280230042346c0b0815d038a444c0fa4d1b804600842de85c10b5624d449e845f0d8a08a468d820f00ca05140fa81c706a5435e2e1904c9f07083c2db8f829dd3083c19f834f01f2046c77450d5899a1dcc3844653867e194a869c20f067e0d3a860c20f004600841dd834b21820fea857c32d125142963bd86471025409616582f69af31d4c4864af390261e8c407495187b2204a3fac3df07c2024a115c027004a08ac4ac87f512aa1ce46bc47f5801a002c486902512a2009c01287890e961fd435d8713214a443c57950a5804a009c3fa86bb0e2640944a8800d001608ac4ac890d0e96429410747f5845625648128951001a002c486874b0da624243fa87cb05d630f43ca47f5845625643fa86d3215a1b4449a800d001624248128951121a1d2c107833f06a207448578457128942be41187d50b5e172409350ad85aa090a3fac789204a25441158959041e009c01287f50d761c4c856835f221d42b6006800b121a1d2c57950a586be2bce6598908907343944a247f5a04a2544006800b121a08ac4ac87f51222083c19f86d30da2242449a883904860d341aa8361121e00f457981231caa24f2579c00d0016243c07c8af3024d20e6005800d0fea244449a820f067e023441c834d06aa0d8407c890f024e00f4579d1691272247606981389073002c00682eb041e08a441c8af306c22472579c20f067e2bcc1a74839902a20e44ae4af381f22bcc774cd1f12792bce005800d041e3d0448ec90f007a09523fac20f067e008c012835b065908ae115894c868f08a41aa422b801a002c11589090f8e083c19f8027004600840128ee9002a0bac48e87130d721aec34586e712a211f43a587170e321e6435f86c10a4a13fc22a8229046212a41a38399065e24443fa834d06aa052c1b94347923624541ff83f7068e06cc579491d801a002c11589091dd20054175902512393ba601380251dd244627c9c399041e0eec1ef83e107f2024c0f4867312893ba6115868b12a2083c774895d1f26205c107833f101a203c854877903a63e8612183549f270f648804f2f841e0cfc1a6835502360dca3fac20f07761f6c4ae83d912620e6c3fa8c269dd3003400587db1dd1346e68d85889dd340944a0491d92a21d2c3ca422b801a002c486833f0046009448e8399065e24441d2839b204a254411580150e961b04114800d0016254448386931f263cbc0fd8311041e0cfc006800b0fb61f847744f2f848e083c1998f2f1f3b224c11e4f9392a2083c19f8067056a0a1c3ed906912b93cbe114800b001a241c123820f067e222410c87db0fc20c44774c95d12060f648a2834d12720d74069890e97bf0b045ef4dc983f60c3245ec8bd04792f7e15c83f6925b0d5c1a6491d845640944a8800d00160054107833f0fc6))) (q (q (ReplayFast.packedGroup 6 0x4ac0f48cc3020203f41b985f90bee3bec3608e5907ea2bea470c00d0016019449e8c091226161422a865b004e00842b286ed121e17440f48e2709510f3e032893d001a002c484822b1292009c01088e1128a0f3c2b289310dda243c2e881e912b2244c4aa85851bb219aa4aac00d001608ac4a4890900ca24f41e789310dda243c4ac89130aca23842e88945004e008430486150c16257426f8455095212b437087af0f4a202a498c3cf001a002c4848067041e0d6c1b089111262243a494c067004e00842c2866b08aa149425487cf09550f3e005800d079d22c645883d291c3003400588e112060f3c1158949001a002c4848955042624a45ed90e692ab196c1158949001a002c484869b085210c434c871316ba1bb44878065127a246c48a801716de2c7c4aa86c11cb22edc79d856b15d217f4589495580ca24f458f800d001624245b7891b122a005c1188efb10ae03f446b91470b1214dc4ae86bd1dc632144aa4b1f82022c7a5dbc0d104a609440978df9163f18842c346ed84562524006800b1212019c376820e91c308ac4a4800d00162424033820f1ae624e433b86ed86b224446738213176d19de032893d045625242ec865b001a002c484890f09be1bb4360874911c22c7c33b82070d32094438982dd05d6255488d88250f712c7e3a487690eae25744aa8633219923861158949001a002c484865b0bb2243c3768e5900ca24f4360874909be2dbc2c3860911c237ec0f18b1f0ed21d5c4ae90cd12a93966172821104a137ee032893d04562524006800b1212246c48a8017026e04ec06880c91bf20ff412882c5040e424a6fcc22b1292246c48a801705ca0b7c1278f6f0d352386304820f001a002c0ee8627037e25741fc88131bf244ca376c4df00ca24f4006800b12122dbc118822d0cee161c37681dd037e04ec12683fc8ddb08c411686770456252448d8915002e2ba484988e1019215ac2b681370862078c30246779236245400b867689bf019449e822b12920034005890916de246c48a80170b121b1435f810101fa08c477d8ae908521024467869709be1bb425d4d6f8456009c0108d6e95bb2424498891092b3117c2178fae80cb0194107800d001624240338bdb122237ec4ac836122d22b744874dfb84562524006800b121201945ed89110426019c3e38ce706e645fc49c8bb78d3640942748f4a95bb24e4498c0d3045644244a4406592621f7c4ae89311bf200340058067041e24245db8e5912520d64487822b1292446449c855900ca190c6fd8add128a16b449a803d1ec2048c0c285ec95bb0034005890903d2310c1fc82eb0776255456e90a910253966498822b1d6225226fdc559041e190c2cc859d08aa0d146fd86be9bf30e6c84b4bb7801a002c4818bb721cd35be25484ad0a8a1b825f8c3bb101d2ede005800d1206083c5db83d921d12ede005806515ba061c0068bdb12220034005890900ce08ac4a4820f067e0c241098bb706c245a4487893901a6438c1894bb7867e3cbc6fc824295bb083c19f808d02463e82492c12306a91fd615a82428cef040407e90928a7b14f412146538b4e444229ec2d72255024e29282dd0f6d01a6211869a80cf0cfc011802500ce24d472c90ae80cf00340058f830126443c484865312ba19dc49e90e5001a002c00a82eb04562524013802100d212ac25685250f363b8c38987150e922504033853d0a9619ec4064067841e019c04885130a1e204c38683d9050919de006800b002a0bac013802100d219dc25584ad0a4a16b42da8ee3128a152c4878749201e144c6b74677841e0cfc006800b08aa11cc29e890d069a08a43624653801a002c7c18093002a443c4848653004e008425585251e5a3b8a329c45517862532193c5250955024e0498931001600343298911073608ac4a48bb71272083c19f8e5912260c9c33b834f069a3ac4187892501a6090486989208cef24c4005800d0ca624441cd8f8304562524010802507763354492827105ba0fda29ec7f5041d0c9e7c1800d0016009c010853d09561154239893d17e22432049cf83067e009c0118021001a002c0128add064e244433b89731cb2244c8a589451dd2024c29e847309553ba65db8939041e0cfc881834e8127083c1eb83d5012539667c1800d00162edc49c822b12920084012842f204a24941368271121a0b745ae856d01a60c2c49090c11dd119de005800d0cee24d4486845f17e119de5db86771f063964872c45517e2253272cc581041e009c0118021095612b42a2853d0ba243944a2815701f2045c72c8dcf012618244ae877907aa204a5f8c20f067e162436280f917e14526114826ca23708ac4a485250a8a24d42178f3e95bb0e64107833f15ba25741ec8817069e203440781d321512b76005800d17b6244488d822b12922edc49c8f83004e008401291490e262d1c6738913124a151413684ab04522b744865149801600345ed89111676446a8a3c61f0b0d446e5db8939128a446c07c91031b9e24f288dc945041e0cfc032802300420d3c1dd83d71c9207d488d5103841e003400580f90236457c48750d3822e024a7c1c025067e008c857800d001608ac4a48bb71272245400b8f8312aa434c49286db126a2434217869716ba0a64106856d019a034c06a910309ca13ac79a848f1612210401f51039236) (ReplayFast.packedGroup 6 0x134a796c6930f861e244ae87131e5a25046e28e830fc6107c48385770afa0bf4797c5c101dd3cb63e1895d0e2641c400588fd12ba2bc40c68939122200d43e180390b4625cc389802911de22dc2e085b9121e259c6c0857d018a06841fa820f062217b410a89030c16458c2c280fd121a11948498b090eae3c5460a4c4780161a4c3c4895d0f8600dc044803311fa1fbc1cc82b11bf624e457889111ca637640d48c470afa335424e826b121137ee15887c30e8e371422185770afa17046b9c31b01dd2f6e2e08158976f002c3e18bda92bb002c04487f31bf22edc4ae80150f861f040458d730afa107c6fd89731c4e1c3c4a08c4d1216111c774c9131cbb39544864e2789e213426fdcb8312b2259a6fcc2a32261376615482f6988f1f0c6b98578976f002c3f587f3010e2edc62386711ae63faa623c00b010e1fcc5db87eb12ba1f0c01a803911fa311c40a8b7f100e35cc2be85791bf2376484883b709e23f2a6fcc00b0f860ec41c183b30be213c40384dd980160e64488830d0406259c01b8033060e36a472e8dd9121e17541b981e9093a0ffc16e826a9bb31f042e0835d207611326b9c399018a0c6c6b7c30f1221311e00587c3010e022c414865717b716a4747495d8016021c01a803901162cec4b387f3190a0e644b0895d15ba2edc32b8b971c92243a5dbc7c30bda2d3c57fc1a303092b7686f896092bb0f2485a495980161f0c01a80390b462e5c5b18609121e3244489495585420a1249cc93900162564397890b0e52005447e8af1076e0634389802911de22dc3f7881912ce2b744b5895d0f261e5478a852d05c60ba460a895520dd2b760058037006a2e1c1aa835112120eec1ac82eb201e243a49cc729002a25846bc893912c1257600589590e520054397890b11fa2bc4389895d076e1fbc0c6802911de22dc40c8967121a1a643aa8203065e031407380ed121e25bc0f4883b0eae04dc07f8f3892bb1ca400a8d7912c1256600588fd15e20edc39480150e6a1c4c17e89070fde25643ef896092b3002c17d896b05fa241c0438089011620644b383e3077a44a419b833912aa1d2474a881309a2243430486430d7a16144b949558016063401a8033005222dc3c98795196614d4174890912263f5407f810b121e25cc1b180e70b6a05724a6c7e5120d2526195832f06ca08924a2c615167d24f636e85ce9273002c47e87df120e0bf41d789350e5e1cdc578893910021f74304890302f60e5437f85ee9273002c1d782fd006e00d41dd83c9175e25ac0d08353065e0d5c11249358fb62502498c627079a2002494c6150cc9246e40c87ea922b10c42148afe9073154c3d0c7f31c1a15f2376cb6f08ca12ec2044653867e0dec26f86528cef162428485868ca73bec5748251052a2c4a26fc2311e761b021fac1010b0e06d409b43cf8d32084410383cf0f36093c09e8139032a03f458043cf879e065409b813d01fa093c419879511b6008a1e7c05d109e237c419853701fa13fc2c4437b8d320cfe1088207160108ae069820f0ada10a42188c030622448c10a883d109e2394419860501fa1774057420f841a0c42033c103026d01962e287d0804f42b41a7400b80162532011c5030a6d008640b880c802f072c093400d8f421a12005c00b001a083c033802306ae24441ae890f004224e41158949048e034c0128c030736241c78e802712e615ac2b6820f0456252448d8017086210bc589883d10862394021813d03d2251430287dd12ba18e41ec917a804f08ac4a4800b001a083c033802306ae24441ae890f004224e40698025048e246c48a801716de15b4218842f08520c441068027074e44e462481e320ae0ffc080882f05762ba2013c91b122a005c60a8b131612210c07e837a804b0e9410a8312804300340058025128a45144818021126a4464698893c8043003400580210ca625ca010c00b001a45144818067041e008c1ae890f004a25140f4835712220cfc01380212202458c30581011986161433585f908aa1494255825d0db60054623912e804b0034005820f00ce008c1ab835d214e413449e85b9126a455460486092045008e01180251072002c00683cf004a25bc2a9890300ce083c0118361121e019449e81e90c1630244948912804b0034005820f00ce008c1b0890f06b62b72011c3cf00ca24f4006800b07ea2514012890f0046161460484550ced00961fa89450dda444a011c3f5128a003400583cf00ca24f4033833f004600940958373065e0e6426f81dd03c624c422a845f0cef244c6b785b9127219dc2b1493184562524006800b1212019449e8b6f041e0cfc48d8915002e1b142c48229046203e407e8ae906aa3bec1dd83f705ca092458984270d35137e19f8023004a019c0958373065e0e64032893d041e0fe41dd84df0d8a1624490c22911c303e41aa44df801a002c19f8023004a019c0958373065e0e641fc81bf07fe0fd44a2890900ca24f45b7845508be160c489813b1ade09342dc86c11bf624e21fac3cf001a002c4848065127a2dbc033833f004600941fa860b0c2e240c2a989390dda243c1b981e909be0cbc2c18399026e04ec62180d11bf10fd61e7800d0016019449e8b6f00ce1614604858708ca244c470896f0aa6240c1fa89210b8241321fac22b129200340058909067e246c48a8023002e)) (q (ReplayFast.packedGroup 6 0x15a420785f5230317ac4e2517f8af2020c04080850aa645ee3ee89c4a2f303ac2bc51698f8e45a28b8c4af20fa12c28b4c0a50142027c412868113b218243a98bc11786200422a845f1a220f244dc841f095e1a6c0fd869312be02940508095104a1a044ec86e10c121d4c5e08bc3048e20044988467079601fc44b823ca2cb1b1422f89b917821b6c4ec51618db245561af87d29be30ebc6f8514b86760424081833703761b0422f8e232126215c10388411e8d400e5719002804f009c1a85131865a0ca40d49130a28b0bf4194913387560eb40385131856201c2897c83f120144ae182896aa2371df4409511986ca0d9c023511382f606aa888c5510b5215da887c5610abe25aa885c2fd2131441e0cf8186a20b1fbc3f583b30e8136ee6dd8af0a20715142dc867ea20326c4007801112d543a6346896aa1cf074c09250e5803e007434f50e38f86204c2d181d10249437e07280ed030d42ee2a990bb1719434e05e8e6ca1a32694008800f121d433629985ff125143060f386010ccd42d63e1834d06a2074409350958962425425650af835203ba640c74b145d1f3e5008a2d143a1b0e4bd8a1e8b1b2d0454845638452274436187c90db2018403186d30e8e1fbc12d89cd0dba26e43e7808315f220342b1824500c2017c1ec83b88ac71c4c041808100c20ebc6a082fb050a0cb42b1868f11fa039464045638e221f1420c80b70ae6178c2c68562a1530cb405b8bf8a14f028c04f826b0f9e099a4aec81912b9425e0f48c9d07f142461fc83ff0576422e1748afaa0a3107c2c081e90256159432d87c712be02540418081123202142be8577018a175409b813d08fa040407e9051138a182c2c28dbd1986422427385f9086622e445f88c1109211ac3298042a0a3107c2bb857d194207a40628137020626c407e85810f8e04ac32d85d508fa15944af891920a2182466184e7211210cc45c8b09041e26b407282fb1ce223f2844c4030b0941465c685eb0afa15dc65080b3209b133c47e503b8106020404285530b0a182c4e25025883e159481280c50afa40e62ab902d8aaa23f2812c40303d2257c48c8137027a160c07e84811986139c21988b9117e2c2442482070085408e20f85510afa031409e8ff7090226e27e5c7130f1a3e863f9839907fd35ce123847d196226942da835d138235cc4d84f838d260c24051809f00c23e0c4e886c50452394c1354f8393a2027c05284550956107c34980a300c61a5c34d87130406036c1358cb50452276436087490f1a2b8c22887f30b823d2e1cc8c431349002e005908a9e5b002c8444f1b80164242787c00b20593a8e0059050973f002c5cf4e91801640e26e0c00b1b813a3e0058f1a8e7b002c39e40898016022273ac00b1ce91cb6005872c810f002c0434035801600d2045c00b011500de00580369cbb002c7474039801600e26fdc00b1d452fe60058bf88e83002c3a049878016261a5aac00b16a92cd60058b3480e3002c0384af180162bc2598c00b166135ce61f895f012a246436d89d113b22dbc68786e91ae6119469183c5077a2ba444d89050bea458c2b48b37066a25648b090929ae72dbc61f895f012a246435f85890d8a1d5c19a823922ce3d8a658c0951232311e06981e9004a04f47aa884300852b7681085c7220e26924aec0a5014232c24acd0d10ad51eae00587c3007200cc47e895d0e2625644858d7315ba311c00a8d810afa12ac6bd87ab0fdd311e0058959121600e46b98add12ba1c4c0198c471b0212ac27b8e5c95bb24344898dfb0fde2b744b18bb7104220544b98015178a258256ec00b1bf61fbc3e1895d12b23dbc2be80371ae6242c389808900661a641018add00d603b44888ce7121209ac3d682f695bb002c4868f2d1bf61fbc4ac890b1226257438988fd0e822bc400a894115ba1d2c3388f4b0f2537ee00587c312ba25647b7857d122600e4486803511fa3c3c0d4831b002a2bc40778941172e39544b94d739e5a25644ae87c31bf616fc2e187c91ede35cc3f74dfb80163cb44ac895d0f8623f474887ef1f0612742be8d7b03522bc46fd4f839d221fbc4ac895d11fa3c3c36f4d738afa06a46b94f6f89f21132787c7c30e7e35ec226857c9d23002c4ac895d006a00e43d38e9112e62d8c36f4e9180163cb44b18959121625743d3801515ba19c44b386090e2615943e188ef116e160474885d90dbe1a642e0849d0d2e243c2be81e91986031441d813709ce3c3c081818d12d60bec0774f61802a31344a04f2d92ba1f0c2bb8959083e441272ec00b12b2242c4ae808b0f5600542a588230cea2b744b149598f8625644b18fc912262edc4b9895d0e5e250439c8e5d00292566005808b12ba1cbc3a184d311fa2e7c3e1803500723cb47b0895916c6111c2dc857d1d2206842f84f618016022c4ae872f0e86134c47e8b9f0f86021c7478579034206a42f887ef1d22206432c49599226257439c80150e5e25043898959121a39543a589730f262e0c7a5c53512cd2566005895d0e72005479687c711fa2e7c07481a90fde19c44b389590ba93cb6005895d0e86022c39784d312821f0c2f5910a95bb002c34987c312ba23f47968f4b15e21cd4226857d0aee002c01a87c30072168c3e381a901d206843f785d50bda206456e4f4b80161f0c04589410fc2240c2f58f3b89e6) (q (ReplayFast.packedGroup 6 0xffa632c7bf0146027c137826b04061aa4632857c99db16043048c3313a21a3447e868b13aa020c04080850d421fcc64f839913b21d2c8cc8c11230227844e489a90d7e1b0432186d508aa27144dc85f50a6a116422e89bd0cd6461c5cb8cec9a6b386c4ec4c338d1646848d289d9186630444e489c1014a027c69a860919ae330c4dc89a50b6a2dd42588f45137934d661989c113a21a2c4ea91a1234a27643a587bf1a6a2d942cc4d358d1646848d289d9186630444e4918f13c234d440983bb138227444ea874b0d1a23f4052809f010a31c44d281e90cda0fe435f8535073211544dc87f30d4a12aa608c68b13aa304481591851cc946a634589d5182320646084c338d1a02142c0847b0d1646848d289d913a22754052809f1caa26e4255841f088e30ca8d2c0a50146020c04287390f6e1ef440b8786a3431a848d089d9193f1a2c64f89d4a343274434589d50e961b0435f84550d421a3447e87bf0fd61fcc1cc918113521b544dc845f08b211744e091870b3e168c304867119ae27228c3c0a7012a246408a8121134a26c457683c703ba0fe28c0c6a10fe60e644e8868b13aa1d2c36082290d7e1a3447e80a70f82257c04a891916ae402c11889b105d60ffc1fb81b30776424c1aa8121138139963048e1ba33227826ccc1830729345620f80a5013e1a3420b89cd095210bc4dc4c718f7e16d408a90aa98d71a3c3df8e6498331efc4af809512321afc36084550b46270422f8b6908ca26e41fa86db1df626a2602c7bf1645212e46c85388deb1efc040808500c6366437a89cd0d161a344ea84d311fa212c4dc85b30b8a301432885f103063062602c6f5139a1a2c4ea868d010a1efc03184d3010602042f587e1138924f6304860b2301212e60289e11096276449e89c90a6a1bd44e689d10d1627543a588150fd6305e3898792980b1bd48c789cc927b1bd44e689d10d16018c042868d09a636643df8083010216bc4e08c7108be1614338881d0bd6461c4f0484b8dea34b44e646f59b32020c040808500c61a4c49e89d90dea46840628e850d1e23f40728f971096301436c91091351212e042808301021bd40318d990d264684742868f11fa03947cb85bf1372464c4254c05814a028c68a46f5927a27643498d99014a027c031919d0dea26e42d986d718d51bd66cc86f5180a27044ea893d13b22b5460846f5927a276437a8d990f9202940518c17127a276437a8d990f921e743f54c71814a02842d786851c36270237ac9d1127a27646cc80a5014631c44e08c0508be46343b886f50b0a27843de8615104e27228c6c0a501464692638c93d13b202940518c71231a469639487b6a31b24f44ec80a501461bd468ac8210f7931c649e89d9014a028c041808510422b546384c6b98d6105c2554c4f8e0217aa49ec9d1189e34544d687890d2636643e087bf0142027c041808100c2021403191a50fd61fbc3a386fb0dea0ebc34789392352278457c880d0c120f8c8c6835b0ca21f4c2f880b90166055c01391a1127946a668a89ad234a1fbc8d3c3af1abd469662789c1104620544e489e10c2a4662627cd99189e34544d686970e261fac3f98815075e357c4f04d158d263664051809f00c20c246878d151ca6313c34b869b0e26084c4d487eb0f9a1f241384d159382274434980630d1e46944dc919308be212c3f5881517862782425c06106121a4c7298d990f7e020c04080850e261bec34b8ce7085e26a44de90a70b8615f41228fa5109617c42b18d15138946963498d990b7e31ac36e87c91e9b3d344d451a387320c4a8d0c7bf0b7e464c2be4d99a34227646cc881513c245948cc51a1904236628cfc6550b3946762088450a333334c3ed89d50fbe46644da51658f7e029405080830102021430491650d0227044e485990b3a183c20b919b938a17b405c88fca3331a3c47e87c10f7e020c040808510021f741dd89c5030635742f85197879220028cac1830be14646122826aa31f1a2c60f4d998fa2366435087ea9b332734042808301021f443ea919513b21fac389918f13c2334c8c88f972042272442c89b90dba36628cad18f13c21fac3948c1ea31f1f443df8063231e276436586d7139a26e48c9857721f626f28c9c411089946461b28cb31351463e3f787d50fd601843c480630fa21a843a386f5101a0eec1cc902113923b644d483691c9226928c6c5c5230a462e60489b8a31310447b751878c3e27128c2c9c10c7240aa70bc0a30142027c186830f040603141358e1702b145fe050809f0102351a8b4c0a1013e0d640af4f9587a21d6c4004d4782c2057c058812895a727444af80a5013e025448c916515a630244dc8d47137a161c2c2845508ca119c68884af083e1b54366856d135227647c48753100206ec7ca4d478b02351c366844713b234445e151658c2a27240508609014a1a02569c9cd22d2272430a89cd22d227242c087f7010a020432b80a1013e0254041891915a626948c2917f01d63e5c2c380f902be1614232845f08ce34444dc841f1a8e1a6c10989a906ba459456d89b0a2ff028404f8d0702b145a68b4902095a727343fb8581010202144e48657230a45fc569841f1a221612569c12b0106020404286970e261f744e2806100c61fcc5c68ad3075e3e928c2c0830102021403189bd0b0a344420f84511802) (ReplayFast.packedGroup 6 0x7a409a4e1b8fe60e640df81b507f10fee1618e1b037e06d41fd89e122ca186c2d689c887f71c4c3f98399190a27643c683fa9c3714343a487130fe60e64304895f012a2ba4616916513c2321440989d907761e341fb4c2d8e261fcc1cc85b50b5a26944e48c2d13b232144f087ff1c9130b660c89bd0d4e273404a89190f161c84785911516252c9e35389cd183226f430483f50b021efc4af8095010a03e40de859d0b46115420b8475092e1afc36285b50b5a143416189a51392216c4388b270d3610a46168111191f029c47e4b27845230644de86a7139a257c051809f012a246410181fb04d63d7c4d443f58d4e273460c89bd12be025448c89c116de0fd44dc8b5d168e10bc22f8c09053215a42b686bf0d8a16248a6819905862c9a1fac08519421a9c4e68c191382018c8ce87bf014a027c0418081095612a41fa80f90b0e182464789d91a1e386c347919a9d3702e42f64e1b8b0e182405280a10c16451c4e489e110321a12647c6a7139a386c3f587130e52323a70dc817104a278430a89c89a33020c11486c1048609143a486db069627644098bc113c1328620b847a87eb1a9c4e68c19137a270404a891907ea328438987f3073234644d683af136a399489c83f7052a386c2b4869b09d6036c427805d0dd2222c47c8723193e0bac36081fb042d386e65087130fe60e6460c89bd075e26d473283f7052a44e470d4e658f820eec1de83551361386e60c89bd0d4e273421887130fe60ebc4da87eb0dea028404f80951232017447c87e30fbe275439189e10d1e1e2440c88fd0dc217441b180dd02ad346638987f3073234641864d41852a0fda68cc6a7139a30644de895f012a246406d86950532083437485690ada13ac06980d5019a26944278c150b8e20cc46689c90bea1bb2650c6a7139a30644de87c112be025404180811232021434b8699086210a406d868f11fa029c6508355136234644acc9591f2d346635389cd01b61a3c47e80a704061bd460c89bd12be025448c8d1913521b8419f8cb522720f244f04d198dea30644e08b6f014a028c050809f012a24641338363134a174459f81030c121a1440c89e10c4e2bb419d4ca18d4e273406d868f11fa029c1018c19137a10a4218895f012a24641dd8d19135a32844d49139067d3286051809f01060204133835719420faa68ccc19137a1a9c4e6895f012a24644acc959122a159c676c19b061d328660c86f5010602041ab83631a8245d42e843f58d4e273460c89bd16de1f044af80950106246411486c10486091436d825b04ba27641a78d0f0eae0eec34788fd2272029c64f869907ea1a5c48a832d13590fd605386a7139a30644de91390f82257c04a8919018a15ac2b684e7122a26b406e8329134a0e641fa908b07ed327e389878d189f1fcc1cc83f698331a9c4e687bf010602040428c19083e10446278579018a23f40728c8d1f2d31961aa825d069d313e3538c19083e273462780db0d35313e03186a71832464c2d389c10b72272424e841f139a1efc05280a30106020404286970e2631944f086570c2a46643ee89d9138a313c3db4c658d4e27344e88c19083e1a5c38987f307321a6c1018063232617044d285b913921274051809f196a27640f48fcb07fe1b041758229181d306635389cd0f7e029404f80850aee32843478c1918ca12ac635cff708f5319664f89c918ca1a9c3df857d139a15dc650868f11fa037c4d286f5010a02c44dc85d518d6182474d8cb51922276264fcc190d4e273437a87bf0aee15f465089d100c21a3c47e80e51ca6037c4d280b10f82028c04f85b90b4a26e44e0845f0d8a213411489b104d60dcc1a84c198d4e27343df857719421bd460c85b90dbe2cee3948b3a98330204041808518ca271435387bf0afa27342bb8ca10d1e23f40728f9701be269437a80c513a2083c05880a712be025448c89c9193e31ac4e085d507ea182c23e858521261194584884119da32d460c876913c133b635386f50dc2091c0218bd6993f319435389cd0f7e15dc65086f50102021474d8651196a3fdc36f4c658d4e1efc2be89cd0aee328434788fd010a020c04080e51f2e02cc2f886fb107130ce1dd8e489823029404f844709551a9e03180850d161a3426989d513a21efc052809f0106020461986a70bd6271464f91a513b230444e0847b1caa26e425584470d4a26f43f585f523522722608c9d10d16275464f91a513b21d2c0408083010a1efc031868d09a630cc35385eb138a029404f8581182227242fa89bd18ca1fcc35f87130d4a11543c984ab0a6a26e264fc6a713a21a3447e868b13aa1efc35087f3193e0e644ec874b230226a435f86c10daa11544dc8e5508b211744e091870b451a9e34589d513a21a9c4e08ced0d42327c4ec91811caa26a436a89b899db1a3404286a708f6270430486f513a2018c34584d311fa27543df80a50142027c04a808100c2017c48c91a513b21d2c8cc89e11caa26e425584af088e1a943f9891b0ca217442c285f108ca119c05980b903061b042c3815707722b6c1ac89b08d4f182461989d10d162754051809f01060204042858119da46944ec874b233230444f089c90c8627142fa89bd0d8208a463287f30e261a9c3ca826b1a3131964e8868b13aa46944ec874b0d8208a4619839918ca26a477182eb0cc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x461405280a10d0a18e43f587130c124084004809f134a174c56e89ad0d2e1a6459f8585083e080c06d89b108aa32d417d84ab0dc21f141ab90a8983f40842d785c5014a028434286091372302c4e046a786f618244f086a7137a2e3460f872f1c8227840048083010a1f7c4da83850f0a1c2a353c37b13c227643538c1e98e326e472a89d08d4f27846af8e410732028405286090d02196c0418081010a0ebc7cb8c03134a16c42e389c113721a9c6494c1992be02541fb83f922720b8c7f346a78c4a189c4af80950ffe1d6c1fc91391fcd0dee4f080830102021435389cd18e20f2c1e483c3079a26d43ed89d51c820e641d78f971a320dec4de812b12be02540418081010a1f7418789c5183216c42e389c1137240448278eba983302940508c190d010dee05280a10106020404285bd06f534660418081010a269460189bd0fba0c3c4e280c50aa615e45c189c113a234562dc918a991f034c4d24c7f8e2632ca638c9e10d4e27340048083010202143ed880113aa1f7c3ee87490e5e26d44e287090e16133c72088fd070a15842f68671183318bc56989c08d4f276435389b1105b0f2441546a793b21a9c60c89c10b0e03e41e189b507761fec1808355045220b260cc9d91057334c40046a78d4e16b42d289b9137a20ac4008c9f168d20ae0048083010202141e186f5936a0c043ee8d5313891a9e05280a101060204042837b8d022b4c09ac9c10c5e45ea004c9d100121bd44e4882b13c20dec38987f3190a0e644ec8135134a0fd60f48bf8826b04d435389cd183226f441589e106f61c4c64289d91a1e1a3c47e86f5139200241fa8083010202142da8c711372190c5938cd697f33df4335437b8dea272435389cd183226f409a800907ea257c04a89190d2e2d1c34c8431085226e406d85b50d1e269447e80a7218207a4661837b1076159c4acc84f027a2114021482b8d4e273460c89bd026a00248cc86f513920fd44af80951232430441589b90b6a26940f48cc30bfe256434b86990852159c06d883b027a1a3c42788fd108a029c1bd804292b304d41fa8c19137a00248cc86f51392430441589b90b6a26940418081010a1c4c3f983990fbe26d41d78c031f2d20ae37a89c90d4e273460c89bd026a002404a891916ba2d1c77880db05321ba478446f58d4e273460c89bd026a00241fa85ad13722d1c38987eb123620aa09ac00907ea04d437a89c9204218e4415c8251a691bd609a83f50d4e273437a8c19137a1efc0418081010a25644dc88eb16ba2d1c2cf871301f21fcc1cc882b023626c45fc8f97042626a419c8e170dbe0f24616cc8513c12fe61d78c7e90570e6460c89bd00120fd40418081010a269460189ad075e26d44158cc313c217d432189c4932b0cb40588bf892b3306435389cd026a0fd4031919d0f820294051809f096212a422a85970d7e1b1411489590fe60e646168c8f06a226c411989a904ce1b6c10189d90d320c343c689ad07320ebc4ca89b4991f26941cc86f50f8207a41fc83bb1cca0d544da83af06dd30b61cc80a1013e020c040808502be05640628321061e3e5a4acc6a7139a30644de8063233a029404f84a908aa1b1435f813507ea165c20b84b112be028404a80830102246404287130d2e1a6461689a502b223f405380dd12b130b623e86a7139a1bd460c89bd0e261a640fd869708520b0c4af809512321a4447e8729014e2764370882f0eaa091c421889315d2010c11e80ff03be04ea09ac3f50f7e029405086810b3216744e48417026a0fd43df8599082e1674602c11511f904d64d2813511f92c9e2fa89c4826b30644de80090f7e020c0408085017217b44e280c98bea330a004c60907ea1a9c4e68c19137a1efc042800913722d745a387130fe60e6447585a30b32036c09a868f019223f435f86c108b211748c348eb882e11d209ac3f518321a9c4e686f5010a036c2eb868f18e223f2064c7eb104a246c4ec8cd313c1002659386a7139a30644de860907ea1efc23e80090406032434b8429026a301406d88eb0d1e07ec47e86c508aa168c090833b136130162868749183226f435389cd085218241fa86f500c646743df80a50146028404f80950106020448c8085096212a48b286810b3a345422a89e113923464362880b1026205c3708267068a26c41f188fd180a029c4e2861115d923ae23e81350a1a18241fa85810d4e27343df895f012a020c0408919010a16b406d89c90d1e23f4053882f1066230c23486c50586216c3088e1b138a0fee37d85ea826b18241fa85810d4e27343df895f12321afc36084550a1211a40fd85991186036c417868f191d032600486a7139a30644de860907ea1efc4af809512321c4c14c80c90d7e1b0422a850903f6168c2cc85b50b5a036c4d289c90d1e386c47e8121136208ec7ae40c98d4e00244e68695183226f4244850d00121a9c4e686950e2630644de860907ea16043df895f012a0fec36284550b3216b461689c911d6386c57487690ad217d4316400988fa1a9c4e68c19137a18241fa85810f7e1a6c34c84310852002436286c108aa14242348599185a230a004c6a7139a1a643898c19137a1a6c214843108fa2c9c30483f50b021efc4af809512320fec35f84550a1211a42cc88cb118a16d42d68849134a272470d885b046e08c400480430192) (ReplayFast.packedGroup 6 0x44be2aa84391d0944561cc8bbe9d0b3a142bb50a990761a6281dc1351392154481d89c09a0334042f6508b83f61a6281ec95f012a40ae897876e988b311411e50218e2a1e526a1d0391b0215f2569c2030d3126662bf85790aaa1132468c0130aae266237ac01301dd01a603486f51a86274237ac135139227744e880690e921d744ea875313b246343b4876712be025437a89c10c2a2b4c810902b0cd640f409585d508fa14e446b88d110ad40f609a89c90dea270430a89dd13a201a43b387690ea627643a4875d13aa46345699021205619ac3338095123226942c28c090d7a26e429c85c10db623644de89a91cb23c2a815c1351392257c04a891903ce078442b8c150b0a1af422f89b90db639644d45021826a27247d381e9134a161422f89b90b823adc4de5011852a0a6c1ff4fe789d613943364f8789d20e9c7844f7385260bb27afc6191f0d39965898843008101a673283c3136a01a418080090f8a020c04080850fba3c4e41689c48deb1bd40344ebb85f6418a37ac0090106020404287df0de939960348135139200240418081010a20043ef87dd0c2a26d44e289c11c370c046a94e178e4230526a1c75313b220846a1406980d227426f6c82d0f8901a64d880691352357e1e48b409ab70914137482d8ac2157c47e4069905a26c409a89c900d218542c291210d7a2742034c0810106021403489d9105a1d243ee89c5138227443ae89d50ab20204041808513621f744e283c90fee0fac00487290e121c2c2678d010fbe0ce44da80f9175e23f47cb8305018638341c84d018106018447e81830509334e2098474981715743e2482d93620f240418081026a272404288010fb61f7c3ee86090c2a27544da89c5138215642f585ed099e060c47e482b904211b639487ea80d31e244d883c9026a27243fb882d105245cc09a89c907921fdc4d28069137a334c19c880101f2182430a8fdb138216ac2ce4069826a272403489c10c2a20aa034c9a5048e020c04080850b0201a44dc85b519a60ce43ee880101f227143048dec80d304d44e488a7012a246429a842f091e121c01f884110862304034846d0ea61e4c78a8b430e4218045894069885e04d44e48095123201a45a3856905323c2a416c789026a27243fb86930012020c03080851a02302c41689a506d216dc67b8bb1137227443c2875310b234d6389871513aa346638587f3075e0a12416cc0b0d2634044de89b1079204d44e4895f012a24640f4882d0c32186c1fc83fd05260b8c5748f0b0cda14d475089b9074e1b742d98b851359302e4d881351392270430a8c0b167e2692605c9c106d245fc2e589b9026a272430a8c0a9a271d6c3cc4d019362346468089c10c0626942e1836922fd3406051809f0106018403191110aa216a46cd844d0816167c6808d131ca609141334d1993620f24004805f0b7e2ec436e87d706d226945a289c10aa2366c07780b50f893456062830f01d626b267bc0a1013e017c0b0815f016203d2672c95f012a246460cc2e321153036174879497cf028404f8d110ad6162406280f902b12c8e389870891e32d841f548e38abe1f12315c83f11e218aa468c1010c4e161a353c50d1ee5174e2b08b22897b00f45f343cf801217b43e282fd1ab50dee3e1855d01e20cba115c5010a1a1e4a09ac0a5014204d44118825103227741bd89e10c121a0411589c10b6216944d289bd079e273478984bc879f04d4412882313ba20644f080a1014a0dec3048681045627042d889a50b5a26e42d289bd079e12f63f98399180612f21e7c713168d08ae05080a5026a208c4ee8819104a0dec304868113c22764004808301020214031861f138a1a9c4e68d0f045626f42de8b8d0b72154c2f584cf089a15f46a68fa4845704d441189dd103220941bd89e113b21894313865b04561fcc1cc83cf02561ff460c43cf826a021404180811032278411587f30fbe26d41d78f970732300c4d2422b879e04d441189dd0142029440c882506f61824340865b13b227840408083010a187c4e286a7139a1c4c3f48c0d0b8e26942b28d0f12be025448c86990406174c633822b0ad50f3e09a882313ba2064412837b13c2020404180850c3e271435389cd0e261a6409a882313ba02840528819104a0dec30486810cb627644f080810106021430f89c50d4e273438987e9181a171c4d2847d1a1e257c04a89190406174c2b6856b086210a41e789a90c0626c41ab822b84563e5a301c3c91689174e06280d3135a0cbc3e18c77032b133c2f541358ba6278405280a10d0a020c04080850c06065409a46038ba6278478987ea832b174c3f789e1032a12f68d389ac832b273405280a10d0a174c04280810b0219643f783990bb227843f587130c12408432d8195137a16f42dc8553134a26e434c905720021c4c4af891901b6083410a86e90e5220cc4ec88d1209e12f418788e3137a025448c80c5019e15f44278603083e40f20cac0a501421a1430490210b0e1fbc1cc87eb0e262d1c4af8095123226e42e389a501fa034c603856d0626083c2148915042620bc0ca88431927010c09e4c1f85d62b7667b83f692bb0bac1ff45d38fd60204041808512ba27142e989cd0e5e33922e9c9d1230a029405086850c12408468a89d1230a029405086850c1240842e985c72315174e4de8c1f0d26)) (q (ReplayFast.packedGroup 6 0x307c630871f0e422c4c421803f18d62f4c4dc4c6b80d2278409a89c91ae63e0a633c06913c2036c199830906da091c40b89d90192269409a89c912be02546358399061a345463385ab0b8227044dc8c3f0a6a44fc6378695090e123c22d8dcb007d319e050809f010215e4633815898d71fcc3898c6b18df03244d281531a8531ae03080db00d2278440b80630d261fcc3a380c9134a00246358805207215dc2bc87c501be0e1c3d5840d0e2131ae3f98c6b0f86154c65f839098d71c4c8384bb98b8215e2591c0eb065d164607c82078ab22dfa06dc2071372021404180810b223e5c7a680810b2203244d280a1013e2c8c1ae8bb901b626f42e08bdb0af2319e2ab85510251036e0348085010602047cb81351392036c4ec895f012a018402f89191e3a319c3f8839907720c341878375042a033463089150e2a1c7c60a85690bea217a633cf1d0d26018403187130e8e1ba4630830f0736307a630c95f012a24640668c610ad2245434c4c618ace1a5a60fcf1d026a27240348095123200942b585ff0bea303e4298854964716445918bb9818a0214041808121ee3e5a591c085010602042c88f97026a272406489a50142027c702816101f216d44e086770b0e182430b806913c204d44e480db13b2202c4078749077630f478a8795118e33922c8c0db13b21a4c03080630fd61fbc389874707320ebc2c889a9014203244d288d1137a0d8c09a89c90012028c04f8083010201840428b23018a0374192826704520a144e886c10e921c442b585f5209a2712591c0a1019226941b181351392027c0418081010a38140b080f90b6a24b64e0858722c618241e7c9c5105a0f3a468c3630b8203ac71c459180d2307c4f042078fde0e643f587130192269487d89bd0d2e107c81c8d150af9036e4e8806913c232d406489a5014a027c10389b90fd61c4c34b8699083e036c25484b108aa24f436d86c51352339c11989ad1362046c8b4420780d2278465a82068ac707841bdc3c707f1081e34987eb0e261a5c5a3841f137a3a1481d855108be27020efc3f907fe0aec17640c983be03244ec89d100d2278434981351392020c0408085196a205c3f58713040e26e434b841f1d0a15442a989c1049734c44e242078d2601a44f08cb5225e205c3f58713014a027c04286990d2e036c20f8c6b0951077e09a89c9137a03244ec806913c2274465a89d518ea029404f81df13720dec34c869701b6107c21484b109521b6c22a89a90d8a25dc103824b18c22f5a1bdc069194e27820efc9bd0192276403489e1194e2d1a064c06913c203244ee88150fd6077c389812b00d227840418081010a3e5c67386990d2e26a4101837b0b220d7c2b145918d26028c04f805f00c609ac85386dd137210bc4de899911a203ba2b1c08304890dee051809f0fa61f542b1826683bf04d44e481e900d2278440a87eb0fde0e641d789b518fa01a44f0812b00120bec1ad8bb90f8a1f4c0ef8b610ac6009a0efc5911975032609a89c913a203240ef81e916461b0435f822906f61c4c3f98399075e0ffc1fc89b505d60eec1de89a913620bec496437b8d320dec34b4b23819204d44e489d10f8e1a4c3c480a3013e07a47e586990d2e080c20f837b0d8a40ec114857d0aee414406289c1027a169c12586df181d0dee09a8b231391077e09a89c9010602040428f9703be0dec0f48fca86f7021404180811f2e077c0648135139227443c48ce70d321a5c4d4820306f61b14591c1e9204a408c4e0437b883e274409a89c90f8e1a4c051809f04521af4135903b0dbe3fdc82889c083bf03242b28135139227444af809512321b0435f8f1503be339c34c86970f261e548458215080614d429682b9086622e445f88911612215c02e823d020a31220efc1351392274478a86bf0d82257c04a89190e261c843f9839920ae37240f48bf917be392428481bf20c2216c8498c4910e20cd408840c98106020404289bd01921d241bd8f9703be1c4c59141df93a204d44e486c1168e1e4c3ca852d0572077a591cc9d18050dee09a89c913a203243a48f150d7e1b044de809512320c241bd87130e421fcc1cc81e917f22f7c84b83ff20c21e44300866c86f7274409a89c90d7e115436089bd0f8e04ac052809f0d322d1c34b87930f2a422c4dc841f085214b41488249042e12a444385d11182160423440c9937a04d44e487c700d22784349878902560024052809f0106020402f8085164631bc4d68c9319a61a6434b8203083e12ac25486e10ba2343c6808d1906f6319c3e2835718ee0bfc17e8e95099e438c4e286090191346609a89c907321fa4619880c9a03002404180611a31334e004808300c234d2658c2850e15324e004808300c226e460e8b4713aa1c4c68c4c6f937a034c6378135139226f4591847d1926339c6584c9388fa26f409a89c90f8e1a4c3c48009014a027c389871513aa1c2460084ab0dc2091c6584b23937a274403489e10012020c040808500c6115436286bf05861d543a589d5127a2c8c23e8471229a3e5c0ef87130e161c2426886430ab234020efc1351392034c107895f012a24646738699042a3d547ae884303be324a591c009010a26e46698b23168d4536004847118ee1f142ae88fc927b115409a89c90106020404289c108f6161420a84131279451e2ae855b11f9) (ReplayFast.packedGroup 6 0x1f146128267062a3e5c6018f1d2305326609a89c91932276265fc9d91972275438981351392326629a8c98908321041dc45718ae21f1265dc5510f8932c60638310935b27440048069139a26b43598c6b13b204d44e48535197227543898ca58e961e4a4d6c9ad1382274422f8ca5195716141e7c1351392020c04080850c12182c1e74ca5994a27744d689c100d2273436589d913a22f144f0845f0012020c0428cab0d7232e43c1908115f132ae03489cd0d96276436989d108be0024356897f1caa32ac4ea4ca5935a270403489cd0012274465289d9196239544ea86b9197301a439789cc996326b44e089d1194a276403489cd0f8e11f4373821f1caa27541018cb0996b0c041ec834c9963021404180811f2e0c341cc80691c822732652cc6b135a27044e88c711859324e1cc830c98e304d44e48bd38c2a30224d6cbd313b201a44e689d10d9e26a40418c71135a090c6498c97136208cc70a8069139a002463586b9228e028404f87c5063a0c5c0ab4c9785f6046c1ac8350992701a44e6800918d61ae48a38203134a00f41298233136200246a84c7197a627646358069139a1b3c1848069139a00240308c6f84461ae2635c0690e722732633c3991db12fde0f48bf698c320a43f54bd397a61c4c03489cd00121fcc35c9147184b080c1cc80090106020404287c506320c347cb4bd3826a272429a879300d227343a4800900c2017c4e8874b13aa1cbc3858e411a020ee41c08bd297cf021404180811f2e301c4d28be713b215a420f8c2500d227344d482eb0f2a31843978c9713a931863a48069139a002435c897f13a21c2c6a44be7826a15a420f85810aca1f1c03489cd00121ce435986cd13a217345f34c5f826a272404a891905d6359462a825722763992612c569083e021404180811f2e301c4d285810aca1f1c03489cd18be1cbc39c89d5184a276262fc069139a04d400486b30d721b5413085cd19ed309661289d1026a15a420f85810aca1f1c052809f17ce33ec65285cc984b01a44e686d518e12f4e8a387c4963303ac496c3630659210618288fc8ae7170c06dc3690fad032614b829304a101a603489e10192205406d413f8b961b8a064c06913c221044d8813f01b6205c4ec80c9134a04d44e480090142027c0418081010a15cc0ab816101f2046c68789c122c6271449687c516f635542678b18925b020404180850192269409f80a1013e15cc09a89c902ae03e442089b1023627048b18f128ae702140418081125a3e5c42089b1027e03244d2813513920024050809f018a2f4c3e28cb90ae6154c2a8815f138a270407c916297a70c04660830e8ae715cc65c492d80d2278442089b1027e036c40b89d90192269409a89c90012020c0408061010a0bec3e28bd30fd20ebc496832d018a03ac4de856d0ad6107c21785f5137227142ac89c1184645a41a78d0f100a32c2611c0a5013e03e40a08c1f998a1622496cbd3108226c406489a5027e04d44e480a1013e020c0408085064a055c07c811b12592f4e42089b105f604fc3f98c250651210609f869300c221045e983bd136a307c4d683af05fa08941944c1f80d2278406d881713b221044d482eb0426317c1284bd3908226a409f80c9134a028404f8083010202145e98f9704260ce468e831097a701a44f080db102e276442089a905d60fdc1cc83fd026a272409f8693019226940308e690fe603140758713137a3594331856a90832f4c1148337108226d409f8c1f135a0ebc17e822f0651307e03489e101b60f1c1e28bd3045204fc40b89d90192269409a89c912be028404f809512320cec07c8157018a00941878399074e0fb47508bc997921fca5e9c841136a04fc34980a3013e01841338e53045f080c1d7822e908304fc06489a50146028404f83bd066e0ce411480f904ce055c1018c27135a0c94117cc230fe504fe03489e101b6205c4ec80c9134a04d44e480a30142027c0418081010a04fc4da884113620ef419b8339045203e411789a906c63e5c613839b1716080c18781e704d603140ac8bd318d631bc4dc4bd381b601a44f088170192269434989bd0b821b7a117c9b1026a27244af8095123242cc175822f07320e741cf8c410fe63a846b34841819226940418081010a0d641ae8f971d6226a209fc06913c2036c40b89d90192269409a89c912be025404180811232021442089b106b20d7418083d91f2e26a410982eb04a208a41aa80f9027e046c0a589c122c627147f589bd0b0e44242c48617019a274426f822d212521061ba806913c2036c40b89d90d2603244d281351392257c04a806100c62f4c4d68363075e26a43f982eb0e261d1c3cd879518aa1ba428185331882307c81e8857046621040208254983f01a44f080db102e2764175809512320f1411783f703263964457c8af07512f4e199837500d2278406d881713b2029404f830906da091c63389bd1e3a2f4c63789b913a2324c6308697183e107c3a58ca796ca12a2649c06913c2036c78e881713b203244d2895f0142027c04a89190e2a1c7c3908c1f109e305406280cd02b203e419d906f04721d544198c7d88c61afa637c1351392036c03489e1102e27640648095123210bc29a848f168e3fd401f4bd380d2278406d8f1d026a2724199830906da091c40b89d90192025448c8d0f0dd2))) (q (q (ReplayFast.packedGroup 6 0x240308081137a111c637408180d2273403189b900be1b344ec89d10daa26a41758315162a00240308081093a31ba040c0831382159409a89c900d2273403189b900be02044f083150d9a276436a89d11352028404f8cf7010a03140ac80f9068a161c2c483411a221d2420f8ee30cba15a2042c0631372029404f856d083e24f4254408380d2273403189b900be1b344ec89d10daa26a41758315162a0024050809f00c2163c08d85b5137a0564062856d083e31ba040c13500d2273403189b900be1b4436689d913a21b544d482eb162a1fdc630405f810a020c04083151f2e028c1868095010a020c04083151f2e0e6c4da830100121f141cc8069139a018402f882d223e32f2051c069139a018c4dc800904061adc22389bd083e15a40048069139a080c35b80850106020403189b9088e26f409a89c90bea271404a843b16f637b204ac0850106020418a8f9700c626e403489cd026a272400480a30142027c4d888e116ea30444de8f1d180a04ac2da89c1187e277420f856d0ad203142ff8be70d6a1c4c63589d9012a0c2c48c865f0cc6161c07c815706da09ac114833712bf0fc43cd4919826a27246de8ce507fd0256042808301020c547cb8135139230fc78e895f0146027c04a8919061a0e9462f8f0b135209ac1148337078a0fbc6de8ae897cf02140418081062a3e5c03489cd04061ac447e49dd810a020c04083151f2e26c447089dd026a27245ba8063137230444de8c050b6a270461f8f1d00d22734004895f014a027c04a89190d6e1acc25582030e2631ac22a830d17ce27642c283a50bfe3c2c309865f19ca2ba41e283fc982302140418081062a3e5c03189b900d22734004844718221adc22a820320763fe41884c05862a2694042808301023e5c03489cd0012034c66c82030d6e2dfe20f856c96eb238403489cd00c626e45ba80a5013e12c420f8c25010a020c04083151f2e10ec25780a3014241f45bf836f180a0564062831104064642612c0850106020418a8f97137a0db42b68cf7191d23864d8831500c626e403489cd001234f469689d9184a080c35a8c2d134a172c67b836911c130b60048069139a26c461282030d6e107c042808301020c547cb8063137234f45f289bc984b01a44e680850106020418a8f9700c626e469e89bd184a33644d24c25862a01a44e68063137234f42e58cf706d226a44e88069139a34b487689d898470d847f24b7f80d2273403189b90daa028c04f80831ab52ce63098584935b111c2be458f80c626e40348ffb13990f3e0908026862b01a44e6806313720f3c4d88b39062a270403189b90012029404f89ad096212ac2c784711a9926b618a89c100c626e403489cd083e111c21d89bd18ee04d44e48009010602040428d531836271218ec1e900cd0c5603489cd00c626e40048b7f062a26f422389ad0d6e1f0c18e857c862b2dfc03189b9014a027c18a84ab08aa32aa18ac135139201a44e68063137200240418081010a107c21d856918ee0c525bfc3cf136201a44e6806313722ce636a86cd135227644e882eb162a1fcc1cc83af216626d21e7c2fb135a0f3a4eac1e91f4126b600487c5167240b2470c9a913a20bac58a43cf937a01a44e68063137200241e786d50d9a26a44ec89d105d62c544d688e113aa320c35c4b158e2632e46a4879491c3270458a8069139a018c4dc89d10daa26a436689d905d60bec04186af048623841ac802718462dfa470c9c1026a27244d285d1201e34441dd88e10b112dfe17d832b069a0e641dd83f693ab0bec09a89c9065a0cbc1ac8f4a935b00248a38d50879f26f409a89c905f601a44e6806313720024052809f0106020404283cf1382354c4e285f50ad2107c35984ab18d632e422a89d913aa33ec4e843cf962a04d42c082fb00c626e4052809f010a0f3c1ac85d122e10f3e4de806313720294050809f135a0f3c2c2858708aa03e42558c8302ad26b64de8135135a272258ac2fb00d2273403189b9026a272469e835b137a336c7f289c1135b26940f48135139200240418081010a0f3c33383158bea37b44e24063862a31ac616831518d6018c8d387f280c701a44e683150fee04d44d6847d0012020c040808500c63e5c58a86cf1352012c4e889b518e227045bf8d4f1abe26c25bfc40f0aa2112a58ac069139a0c5463580090d6a080c18a8c6b11fb32741864315862a04d44e489d90a6a26b420f89d111fa15445bf48fd93b22c544e8808508fa26b45e7813500d2273465f83150fd620a422089c90a6a107c79f89c10b52366c2cf80b111f92c564e881351392276429a89ad083e2dfc18a855116290c5665f831513aa30944d6847d0012020c031844b081e10343878df90f89309665f87f2962b27444ec8135139214d44d6841f00d227340048441162a32ec5bfcf3f13812c5647e80a7197e0c544ea89d113b204d44e4808508fa26b45e78535083e00244af809501060204030891900c631dc5bd830501763e5c4d889b5050a0ef4387870b09a21d245bf913f090e333c791909313810c5665f87f313b2326438b8719062a2742420c1e116290c5609a89c900d2273429a89ad083e0024030805f0e9639544e08ee3091e1b041148315088232ec63b8840862b26a41cc89ad08fa0024051809f012a020c0408919010a018c4de844b081e) (ReplayFast.packedGroup 6 0x48163669012832b157c0ca451d8f7e167c2ce851d11d5480e11892018ec21b028a5c63b0c6e470262bc2fd18ad2dae11986c10a16452c19d83371c4611a40dd8b6aa3ff154c85d8d7f0be147f6705857ca3f7154c3f787eb0e5e2e7c0d181a9217617c46bf857ca3f31dcc3ba89d8853f1ee43d982c7053e1b3c17a51f7811a023c3c151f5a1ee16ac8bc51f384360cc28c1c1e703d2460a8f8c843007d47be45983d2a3db03ac0db4c1198220ff28f5cc01095547a640b9172a3cf044c1b951e5951a115c53351e3839e0c041cb8e2f05460a1a8f0c3a707fd477e1cb82cf06a900863bc80209a03169c68051dd9156077a8edc24106a947661ef83e10021475e1208352a3ab15f40a08576a3a719c42bb51d18c7a450a8e5d1bd0c9a472a8e7c3e1023a0d528e6c11706a5472e8de864b001d24961f08924a3930d747338158a38f07a455951c5918a213a8e1c7eb22d2410a8e0c00f002225828dfd06b05ca095a7b5c1e31ed546f6090855d0b4546ee445884ea373133c72c51b7834e07c28dac011001e25ca088c0a9022146ce1cf8fd4854f09bc13682a705ed46c63bd8812a35f0bec1ab89d0a35b01c42248576a35716f42bc51a99d4e156c2d14d438c6a350a8d3c2850e191d8e3b28762a04f44ec81351a59b5e20343bb89d8a3430ebc5e6832b01ce1d028ccd1990bd9466e2a98b8d233317ac0bd84c700e1463e3df8711130602025d5c55f0ac2243209fcbab027e2fa28c6c36106be011a8c5c5a91a5538b61d88e2ca313206471451878dba16fc1af87d6a30b0d5c17d905ca3031f8c3f08a54a16b00dc85a517f8b7e1b5c67a4cad8bea32b28b9c7ef0fd645a639f8f1a8b1b28f42c68a0aa2cb011c25451598fca294a74cd159076a0edc74c5159a28a45365cf87f2a28f0e540e68186a28b1f0c076832ea27f1e0c4095133871e0e541ee8186a2631efc35c8449225f1fcc88fc3b322330ec403851058fde1fac1d98b9ea1f743ec5454e998f7e01c45cf8e98a1f71f7454c4e7b811e39ea87bc5510aae15544b950e38fc22a4a853c10520dd425e40b904c99df0ca4677832ea1272a543a58a90a0e3209482648d1945a2a0450989f711a229ba6a0c29b1a8141ae14b9158818317042bb80c10872244268ccd19145d0306060905ea0d31dcc3ba800ea0bf037c5dc40098012446282ec0092261414600491449b7700246dd504d80124412005c00900153cb60048f2c9e37002478d4f0f80123c3a751c0091d452e7e0048b9e9d2300247484dc1801237026c4c0091b111cf6004873c8e5b0024396400f8012003a008c00900213a9e0048ea69af700246bd474180121d024c3c009130d2d560048b54808f002402340498012012258dc009163501c6004807095e300245784b3180122cc281ec30d06221a6c0cb84e9109d33461ae8cd0a0771ca4386503981d6069c84c87c30af140b61568e52a04b0d747755023855e0cba806c0090022258a6c9c0090c8e19246c94ff9901a3fd648c83549f971efc27c857c9f07002410f90730d6e13e48984f5d87922b3a7aac55d02493d3600491329e9721944414f238d1a2422789c00915e21c2a77dc5990b4616d40924ea18012157c03884c30bd51e7e00483b307620dfc03884c70bdd00363cf800c9d2f002400889089d1f146c5f94e8581620492734c3db071e0b4c4094e2f83aa38ba732c5790afa16e42264e5f8012003c00889389cb31c3c38482d305093856174900c9bf700240078011120d37b66b3870c9b972dbc6b9c3bd1a45359e16882849ab7297c3f28aa29aab00246dd87ea9a9b1aec25880450445352626582869a870024263807102ea17b20b3cb13105e032c0b380ae9a7b04841aa4d39860a244269ac013024d34b634186850b5a152258ac1cb162934760d281f09a331f6c51a4d1583aa367a688c7dd1469343e0bd83949a0311cc2cc4cf78fb628ba672c7e1145d334e2fa8a22998b01141334cc18fca287a65fcb6f1a4532f629687929973085c11e8891110d32ae3f18a2e99330f841ef8f96991f08cc11c8216990714c4216848699033054894885698ef129c2558c71808a1742635c7771015047e08f808698bf040c4f24c2d8a9219fa612c04b143d30460f08fd4980b16cc7cf4be78b5e16625ddc7df143d2dee3ae8b5696eb29641098a04962b02e40c249e194de27762178d3893b300240078ea293ab28c46408a2c89df143c277854a93a309041a649cd83ea07dc0d289c9808a05724e0c2730e2126d61ef89b4937b192c4dcc77b101526d63be880c93630b643c149a9895a12bc27a8450934b0b2c137493d808a09c248cc2d711c12456091859c91c30024747482d80121934753800f220200dc01a83548f031c7484e477f8606397a2c7c009034201c219fc77f01221e0218ac01d067d04d600e8914814b00c484940a3805e3bea050c30120d5027e2908e96812b1efc6fd408580624172041c30120d10206167828480d31a948c440638172417a030c009001e004448640178172005a02fcbbb0013018c4dc8069139a002402f86d10daa1b344d489d913a20bac58a8061136208cc12882030d72107c223849d1849018609a89c900d2273403189b900be1b344ec89d10daa26a41758b1500c227544d2406180d2273403189b900be1b344ec89d10daa26a41758315162a)) (q (ReplayFast.packedGroup 6 0xa8c78987c12646195c73a808d03a6037c1218355247e49fe025927f264f0f2451b528188a23004036806f0bd617c47d591a71d0e02e40489280a64b1f7c53053238b3e02c472e532182fe021a98fcb572201479e1aa834d23ce00d298ec5eb261617c298dc08106a94c662f692630166021a98bd265065d4c566008e5b0e1a17c41678b1506a94c4e5278a531812296a988cc852509434e3e18355069a0d64869530f806a0d3a986d1ff1fd64c2e0e79264a6131b941ab92d504b60d4a97dc5eb25f63002751c00f1d4623841aa53078efe3972877c1611c9643bc0ae530594b24c0e950869aa6030f0c52c52ffa00e17aa97ec00f03094bee2f5926325f3023c6bf52f7a5ee1d4c3a68abea5ef2b043ae8ac6a5db154c8c592ed0b3d3cae1ea83011e554bd61ed864700214bce140870ea5e31b3c36d844ca5df2a4c30a8aaca5db19044ec52eb888e1b9a974cabf142a2d0452351f993b247e4266870ca5cf190c71e524985fa4922972d26f05021c2c38784cd0f094b8e0e889d8a5c31f1417f8086a5bf124c71e52dd946a301c4ff52db85fe397296cc7df149d4b5e197832906b203c296ac35725454b4e529810313d1497e92f8a30a5a30b6440552cf94a24b363ef8a88a5970d64951527f809649f65298a37168a27a2934c7d5217b0d7c3714fe18606022a04fd0bd013e3f843518e4107620ecc1be807109e21c3a924cf4d065d3f8604f92490aa61fcc1d883b306fe3f840385249813e42f4600927d0e1e0df43f9438b8e121c343df838b0be1027e85e809f0d4649bc965927f24d249bc5c692b724914b2e85e809f0d4649bc96581d524d349a43f5529d8ab24a72965d0bd013e1a8c93783bb032a400c36a86cd24324adc484801518ce390295bc5611c8e003a90cc1cd010e15842f65003a5724864225409fa17a027c93f90030fd6498c934c80707d1498e2a985eb0bda401c9329262a00742f404f927f0aa60b6490a8ae32006022424e857924ca2e3493485530af2039406287f307324ab691287df061e287a912c30f1469027e6009267242a396c94685eb013e14848ce806f1bd9396e6008e5b002217c422887bf243301bc72c521585b23aa46f650bda42a1abc9569225256e1fac3f9837f07620ecc8ff807109e2111421f92190c12201c85e83eaa59324d44b052c78ba64a9e95385eaa56f024416882cb250635fc8ca85f101120dfc0bd843f256d4b160078519232942f63518e1b257242f48cac561232942f64b990bd12254b0e5658a77159e2b1472a8a9899e30bfc67852c18b4616642db8062a57f47043ef8dfaa57b298495dc7df15a13db67b68a34a57313c4206844aa44b489494252b7856601c2952c7df14a5250e4a1891ea44b485435192a50aa6489440391faa54b49a495252b595064ace53c92b194ca2a0472a8a84a55f294c59f89e8a55b023c6bf9266a557012c53152a5a54a4aac2af85612506021c1f152ab8bda17ac0e68d7f255302441f152a5a42a1abc35183e1244a1f0c2af8561006e00cc01a92a706a217bc932818500da068c0cf844b1fba0cbc24e86d502b20dca912c7c50bda17ac05f92a6a42b489490a92a4a54f35fc206808aa54b489493f855323fe1fac9328feb093a401c2f5880725094a8e17d832ca5432dd450f529f95ea2b1294ec6410022003c72e529994b21f7c55e52958172049a949ca5d14b2313452f526b86c60caa912cc0124d648643f588072526208c9125293a4d63004949841f253248643f5880724ce20a4318929524f54a669358c0124321fac4038825244b4a642af9224a5371f6c925ca7124962afa94ccc01089e127494c85590ac239d294cc5f10306397473a5297801e005294ac011001e24d2949d26b18024a0c912528b9e3a3c22935d28b250a300493392911cb649aa948c647251f17ac946c55f0ac2022a72dc011001e396c228528b98024a0c2f5926925094a260d18b14a50b4a143ef92878fb62972942cffd14c549960599264a507157c2b08088a503167c32b5215a42a47fa93fc1d5039a2e3293ec7bf244949ee55e8acb189a2b3a93cc7db158d49ce187925724e6034c93bca3b24eb2d04504527393c62d044f3527194a2300c4f4526f85b20b44385526d94362b145a08a4ca4d717bc934c8070fd5499e0ea81cd0bdd49960d08184a4c712742bc52618d2e296292fca2d144a28bc72a8a20a4bb284c52d8fcf1459496e6ca8a52a4b31f8c56441a582ba057c0d280f4a4af2aac92aca5b145a30dc4fb525394be28c45578c3713f549463a58b56a49f2a145188be513f5493624e84930b31492e6048a92a49306140d187f2a48f191c2f74c69956e2a3c55a8a6d08be31a2922cab3248739244ff52418fb6228472489f8a47f28d450d8cc9157948f61b28328a4434884547523b955618545485239959e2a5430a8aaea46f48c491a8fd10ea620027e8cfd1153148d656292338fb62afa918ca95245f1614916cac108be29ca915c7db156d48a66268abea44f3b6450d5225a42a17c2911ca970c2a2ac2910c6151551487e194832f06c603c290ecdf71511486e5478a95189a2a4a90cd2150bdd485e5188a2f189a28aa90ac37f0fe5484e1d98070a4232bb419b520f92de300c868520d80e2131c3964d0f9e9a343a905c2d507d548260e580b90251481e0b08e511ccd) (q (ReplayFast.packedGroup 6 0xca41b380f0962f1f0c2f88fab1ab1126e3f18a828927281452d836d96ae28da060c36d250a03041b687eb0fe6124c351841f09361b3c80184490aa61fac3f98829165a11d49aa8f1b07322c5c71dc7df149e296c52f8bc514a52c5e5678ac514ee2a6451a845f061e03147f5848b090e16f44ff813307fe1e3c35f449b8fd61fcc24983990d5e1a8c04f86e70f462094739870b09e24ae41518f1b0aa61cf404081a3035217b47f5804b149e295c52d8a63093616ac2c9837313d20d4c997449b8c12302452944938732107c2ec849d0926126c22386d5088a1b3478d882926ca196c9678e3b266e2c5c3a9938d24b92c5e99b87df140a294c50f856917ca4c3c17589311dc60ffc89d81eb162e181271dd2cf13be256c5318acf158a286c54c8a351f9e15b418682eb07820efc066820507fe02940ec8e3b0b094e7e2ac862f0bd54e763ef8a56a73716f48bc539991c227641a95397959e2b2c5628a1b24a229329cacfe106a94e4e2b09372a72302e401a538f8096295a7a1cf4314c52e3e2ac8b8ea71b0f0c52d527394ba293c52d927314bd4e260e99388a447488c568538b8fbe29429c4c1cb0bdd4e1e0d58070a70b18d42f781c30d094e0e0cf8d58a70303a42bc4b2d899a2cb29bfca570c2a294a9bec2fb06ae0ca29aac62f0b4a4d529bdc1a31ab14d9631793558ab217b494485a08bc7133431885ea86db0304351809f0fe632141b685e326ca48c40d19354a6f3297c9bbc7e3158d49ce72a8a52a46317b42f886471afd178e1b680c10fe60e643f5891b190a1abc351841f26ee182432188030f8a1c2438584f1122e0a8c6fc8f1b00e2020415a8089031a06a40d380a7060602ec2f1844b0dce1594938812b24623e049ac9273151a299c4c08a91144a14d4187848701b211744328a5321422ba2939cf8124e6407c2c38585061e042c06c886310ae119c22d8a6e8bc7127425084470daa178a9bbc36d15de03043f986a30bda17ac0d184f100e24cc499092fca6af0c3c24383370152117422c8aeca4e728845148d3b145949c6024836f04cd178e3e7815924e249cc99c85e3268d396e50c8d6f958625ec52545e39806279c85989e286db030448d8c850fe61abc04f841f0f86154c2ac8561269a178c57f93570c120db422586e71b5235bc9a9856d26c203144968e5b0fc6493a9a1ca91167e27da927ca93167e27e21b6c399083e127425086d5088a3c6c9b8937702521f3c1b681a5249e396c9a19368a6ef25049b980f90b0e4dd63f18a52a6e71f0c01b8354a6e3295c9b7c7e315594d5e40993090bdd178e2a980c10d46027c85290030daa111478d93570e12178c40953578ac21f0c94189191bf6018474b91e726ad4cae52b932b14814db6507895d155d4dae3cc82950f254da64f68ee514114d9e4ae8a12a6cb1924046808f227d4d8e0078179266201c29b0ca39149229145238e5514794d6651c8a41147a14d49ac535f94a628f41de858ca6bb28e49adcc0914894d6651c8f3f14894d5e4bd910ea6ab35643e25353950229e46048a64961b2c3455653519d8a271a15fd271143d030615f80c1269b1584043534b8d361a5c39091bba376085a9a3c3bd14914ce61de8a3aa61f15b40cc8568a5030bac50842bf8182154c228806f18021efc72c80c10aa630042b0845100da06142f7934b057d35be1ab930e857f03042a98c010ac2114403681850bde182422784a1093a1fcc1cc85590f864a0404f841f03ea36a415f80f106424c3c6a342bf8dc2486c2c380f902b2319472d934d167e4d02060d2811ade3eac803849d09361fac06088290c6a0afc2f640c19ade3eac6009007093a3fac062808f1afe131c3f983991e3619242f68fa5061e0302956c109014935be9a38d6f26724d443f987eb24c60e643388feb018a4c742638f1b25594d466b793392502027c228844f180201b424e84a10bd617c498e86e11ab22c5430486310c5e1fac751867902b24d3e72d87df26672a64957ca4d167e27fa72dd2af146d35be9a39281013e107c36f86e1093a12842498e5b0fe6110c7f587eb24c60e6478d80c524ca06a43048829077242ec321880305520a8c78987c1262a31946b7905f001e0b6c114934d061e0cec62fcc5f14494c5605880349cb7107c2288c0100da17ac2f8931d1ab22c54304933302c6191c3218e5b0efa1c3498a87f304e60e640fa8159269a4cac957534d9492290452189e707ea1a5a9a5c63325094d261b889a0a68f4bec94086df093a4c342288c0100da17c49a2cce903094d0e5f293418fc627e299fc7db148d4cf638482d30e1d4cee3ef8a58a67318cc97f85eb0bda127424d8c010d02070c93153378fbe297a99ac7df14b54cce2288c0100da01bc2f88fab162a167c73c86570e1a02441424ea98efa3aa298cd3190af14cc63be827f0e154cb618180869d473a8c94ac241069a0d541ae9294a653204c98485eaa623086c19453098a3635fa940c09f26223214994928125e21b6c036806f09e2113c97f85f1263a3eac3f981631d0e02e47f5846d073236a483493090ce2469c386809104e6195c2d5932d0fbe295c4f4932f946e07a41e483f8a65b298c526932b877a0de2994c7bf0aa611b46008e72a5034c443728493093a027c642841f08da1fcc3d188252502110c7f58f1b263a4c640d483b9099a) (ReplayFast.packedGroup 6 0x414e34586cf0f463c8e4bf870a926b3c8c49a90530d1a25848a886d518c2174c304862f1fa1454682989350d1a25840c187c11e4631845e687f30ba60ec43188635272e4bbc8a8524f840623f249acf2318c24ba482986d5126a174c304862f249d24d63468934a5d3414c791809f0dce318434687c125ee2f343f983b3076201c429f84fb282e18242f392e910020eec8a854178f7e174c2f6837f282d414e04f86b9179a080c7919423043a1fac63087f307320ecc038905328320c14a13c5610f8950963ed8a92a8330c3448850538abe5064261867520a550465638ed914293c8e36786cd284a1f043468f23179a2b1453b89610306174c30494110776075493683d5238219047ee5411946a286c5658ac524062584053899f12b6277c1cb907704e64544a058a4d24da08cc64383c70d82142c22c8aea9e472f34a12868d0f8241c436686cf013e3c8ca1387eb0fe61ebc1d983b100e213ec2f3893525d245441eb9410a2a30e5c8a891e6a5d31f6c9eb92e8a84f190494d4f238d1a1f043df85d30fe617b4a008f231282243401b837f16f60d5487452ef87aa470294dd29b0fb64bbaa12c6cf2847027c35c8bcd04460ab43f94d99860a3662a10c55f099e1074384851f18a1507e16b8784a83b11c420e541b8abe50662f685eb02f6130c03854178d1a1f04a00890d006e24241aa8b5721d13cbe2a9857d1e5e15da237c46f0115505634284a30d054036007900ca2570c048954e458eea3912a09cf9f0b4542ae00889d9215550461ea800ea81f15dc2be80eb0ba950368de9404a81708141168200a8131324045540789920042a02d4010b45500e67f839505a20a1aa00c68d00694ffe2af8011030217ca9feca7715663f4c56753fba4562af29f4c7db27d14fe61e18f42a7ef29743ed8a62a7eb282c5488b5714794fce0448782a7e329f429a8a64a7df3d3417e932ea7db28241198a3a88ef15a4541433f867e11dc29191c100c246d497b8af5122531a692482fd054231a29f5c039006a16829f4c61515254f9e5048a8314fe40c451153e5949e281c537897b14714f8e0f08ae8965f0ec459752d785f64b5a04fc09f0026157c206841127c31fcc2f88fab0f8a0e0c57f53df8c82191400852ed8b524bb29e2ca9514922cfc4fd53c194e228545178c1315054c5e57f9316a7670ef452c52f19446084c50451198fe610f488c524fa4961f6c7e84f61945e2a0c556915f13f131a67a6838e8f730f2452545138a2614843dc4b2d8abe3eac596933d00211abe6348abc8d471c549d940c1a49e291a04fcf610d5e030404f93c50d461fcc9ef8d5d232a17c4044808b070a1c343c288030fd51a8e0608f610d5e1fcc35192f109e217c41c2870d0f461faa351c7f3013e03047b093c50d461abc9e0839927be35748ca8911121233544854d5d8f82179c6ae46a39ec239043518f610d5e03049efd3df09e2447a9efc5f127bb0e1438753db888a447a9e9c649060a060c7cc92c4a78b4f147b04fdd98122a627b0c6af01824b1c786919512823f7406086af27a632149638f0d232a3d829ecc5eb0bda13c40bd8070a7af0f2452353d38d5e03049638f0d232a25049e990971fb94f4e06086af258e3c348ca89411fba1abc06092c72462190c0c1817b12e6005448689411caa244c22290fd00e14f1635780c1233243f61d887f29fbb1f6c4b046afa782107c2a98561278a1abc22786dd21f91abe2a993c50ac215643e187bf013e1b4c36892b90d5e1c2401b8913006a2eac4b989090e920d5422f8db3221d1abe3df93c50aa61abc7ee806d0ab21b4495c86d30d9615843e193c1013e107c3f588150f921f2c41193d327ab29c455f8a93155a3b8479f53d381ea399c9ea9389034a4f4a9eac1f5240e049c9e9c34f0fb64f3e5628a771532293469089fea78b15842a993c1083e4f1422793cf0db643f648890fd12154f3e06087f30fd6154c9e28c010ac21efc9e987090e1e400c40193cea7a74f142b08f61883e3d82914d22915693d867b0890aa7933d7452453c58182154c9e4849d257215649e285cca7a30f2452253c58ab215843df93c4a79f0e142f753cd94e22afc57a8a92a793154c9e48559257215843df80c1279a4f16838891b2006244c9e28baaa7874f0c00a53cd8aa64f042b093c9089601b407a841f006625bc4888035010e15b406981f502b2243a9e5ca930fb62a629e4c0c1278f1114897495d958e257450a53c5802a25cc9e1ce5512814f065e680c0a77b1d2c65953199522282c5498b7b14794c1e0c086350bdd400e0458c518e124cf43c240c1813e107c0608c5120061fac3f987c90f96208c9de8da908a211342a98feb0dba4c7498c8519260e1f3c02593bf94b233245025307a60e195c99681d3004d4ef606087eb0f921fcc78d84f12776400c06087f3076e3c6c2788b17076a1fac3e58c51089e1b749de931d13414ef63df8e59250939de0488e76a777154c98e8578a7731d4c5ab500381821a8c801855323f61f143e48579276f02d43d553b5a32e28da801c0c10da21a8c628900325094ece9168a94a763298c5628a1b12f629329d7ca01275b2d5c50e53ab8aa64c748ff8d7f2753023c93253a7948e2afc4bd8a14a74b4cf45968cde98a3314406053a3956a284c7588a2ca7430bec1ad89a0a6ab0ef4522532f865e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2459d8b8126a21f7c83382f3149e2944a38c42f168e2d74778948c85e71b6ca44819505e6174c2ac89731812244a91dc935052a48eca4792210a8651c2a47c60928af1564a2b933aa9170e6c1fb523b8c1248eca44c729013e154c5c685eb0fe606548a084c70b1e4c841d89264a4771b6c394809f2912522c59d923aa9171ba436d878917022ceca4594870ff2419c57a8a79085e2d745a38eb7291b4c3c722548b94ce185453554898c121ca42ac9489171a17ac2bb9141098e16aca338fa4a91318242ac86e90f122e0417987df28f3293c52889b3085e2d745a18b47261e13ac722c2991e110bce3948e4523320ec4179828128f236644b75487813a025c4df845f091952162a98576a9070904470545b8a16140c6b545438a86516aa40c3ab04360bf4194547f9b9208f28dcc08b09a533e634791b88e5b1a3c267841d19f21cb2a3ec03f091d51ee0d38684a1ab08347b14e458d1e133c86a8e4527fd343e17e8d0f00e151e61598d9904062d744895477a18250763328b1309fe236481f527f8c8a0a0c0074c9580ba2c4c46f8c94a1771d9c8614c9595d214e464a503f95d214e40f086688e571a3c267941c852b24d4372903f052a1cac2a9872908da027c3f994670aee3fdc8a088250b823e940d48373215e17b485d80710162195c73b83b11a2a090c1a9927ea8eb287ca39cce71409518602082568e571cac2638541088613ea26fc09901360ff214ad03f0dd224d43728789052a273c4a58a13156a2a04394809f28da137c5558eb728c228b41098ce7061a0a6c81e44df8e5220948e187f1145a0e6466a4295852a24d481f86e50e52027ca3684df28e31f7c52c946fa23e1ca43f954698096296226fc729013e51b459d84df1412283c75b946128d2280274bc00f1d2d51a64d3896912461ca437487892182449442988f70e461a5c34c8135019a3e1e64e830e89bf2cec394809f28da1ba43c484df137624dca308a2325e2339c1868e211f0e1a6aa30c72928cd137e83387290f124d4426f545d89fe1afa26fd46128b23adc5c087df0dd2137c860945d07760f24a34546d8e52131ca35c54109f551a6a338a1f143a0c04909c4971c5a484aa33cf1b0fe5519646b8538a8bb1f7c40094470ece512a24bc391071e05eca2e4295926a40fc3728609092e2cec14a923b0ab24cd48fcc72923320a041d88b071b32243214ac60916760a545078615141615648fc87df140947e6394919905020ec45838d9912110a5659d829514fa185453c85590c1251942ac87290c121f7c3fc8b4114a21afc51d830123320a0422a83b11c5a0e542d183d5039a47e2a32c3bb07860f245288a3b060238b48cc546383d23f9c33684e10d2d0a5639482952887026404d8fa0852b2cec394847d0f12510c4bb945917021ba426f8d41052a518c5145443967611f4a2190678fbe419aa31c3c3179a295aa2dc72b013e516aa28c5390cd92636347898ca8875184a2c8b810c2a186430d944328a2216aa30c2310ed21b02a2fc4eb0d2d51761408070a8b71caca2a5459806200bc36244978c1224d481f86e5156a284459d92210ab2515c52c804b12f6290c17d8d530d1e242c09084972379515e394919905020ec45838d991215515626384faa8a705bc6945451918a50fa81fd03f0fb645cc3d387df179a2972a27c5530b7215daa26c41f19ba027aa25cb13115e3c84574544985420892a23cd4112ed0a5630d86190ffe0f2c805944310b625dc10882950536211412b8c430081511607c85a0a887186c7b1543f800e08b423486c4a87b3c2c945c1e70cd9470e41291c28a0f141c8634407880e12da8d1c4f9013d40fe49a87890fb6274c4c9894f156e2afc5178a1519ce084c389809f2346137c541503d8e4623dca1a885289bf084c34d8ce709d2137c81e8767207e0f346a0928aa07f215c47991250e4540f6109869b0852339c8058e21207a40fc18851a3a2821fcc06291a2a86b03541d38312a0a745042e08fa4974728445ab8a42926b2e8c35590530d161cbc49a86b914c6080c71d8c27146950660729140a0a72e8ca0c86d514ee2b145659053159e1d2c96192850ab22e8c49a8713173e1e4c0bd85350bda18bc55954199746414c5678a1b05d62b14565874b0f2a1c4ca1a4e3ba87e39025d1c6ab287a1cbc34586b90406414ca108ba328861b5410f821d1cb239043f58829098e01c40d18399283215842f6862f1c75510e355943d0e5e1a2c35c8ba328831cbc3f982ad044650fe156872f0d163c6c2638e58a87b2e8c942543b8d5a1fcaa1ccac7155a3b843c953f78fbe4fdaa1bc08f0c6a36325d1c935173e05ec829872f0e2650dc36a923325ee1f6c5638a710f2614d44508af5152615645d15437926a414c397871325ee1f6c5638cb31429414e3558739126a414ca1b868b0d72088472c8e41098e3c6aa1bc739286b24d494250538e7224d435592850e721a2c35c90530fd5166e2ac862f0b5a166aa19c113006950c60738330a85f168c24bc4970b3950b62ac8d50a8572eac697890ca847154ca115429a21e34bc4b5542381da15f2a0bc1790bd91aae355809ea81346642f787c30dfe0e523dcc7b915a14bbe96285d2a5d3502494850038c8e31aa49ac09f126a1a2c35c8bcd0fd6414ca1091511c820ecc03884c7232a400a8a8c2ad1c81) (ReplayFast.packedGroup 6 0x50d60af8935049a1b7ca269435105250fc3f55447898e447aa1ad435287f2cc499b5435a16a447c99b415f849a057c9a7c8290fdd057e1278935049a1b7c370934f25be1fcc389815f27ef4cd47cac935049a1b7c2e386e1008a19d26a3c0e91fd519d63a987930a4a329a0afc71303de01ac0c6806d0b8e01140bd94090356182431786310c6a031407487ef0cea057c1ae8ca7148a28b454093d115223e5418882150c4615ac61f869709ce3c12653c753289a329a0afc15f1a8e276418083d5092d4d3e51892df0fe61c4c34c8697042a4cdc0f7818d12a6275c32d85d902f606ac06280e9150a10c43d8856aa5bf2bc43f952db8e6e245c1778f130e1e146c3c24fdd8ab21b9271bcd551052483491f4d0f82f638dc687424f849a3f7449a824d0dbe093ca26944e849f24d412686e1049e4b6c1d79284a5b71fcc3898dc50d32080c9fb82fd1c8b487c0c19074849f24d4722824d0dc21b7c127923f00da519c3898b1715a6468e0369467076e4df49a78609032a468c17f8938a34706540369467076e0cbc0708938962f01b4a3383b700d60bf40bd92131a1e502416886310c6a397a127c363241a48fc96d8f1b23463c6c29f83af241a01142e384a925be13ec38987e915a6093c744855f162e4c7449652df897e130c23d52db8fe61c4c569832905fa4fda91fcaf1013e436686c87f2a41b171c1b180e703de38e286ccd551e361fa485ac53f28a940fe81f87f2a0d30bf41d78bcd207f49ac81ec0e715e1391649a824d0dbe39141268fdd9052355461c92849df3152c2544e459c8a16b431792df289d39162ac85ad0c5e194c9cf8c011bc2354c71e84170d2137862ac85ad0c5e17b49cf872b098e519c578817927d52c862638f1b28ce1c4c39b86990b1e2c823d8c05d0f5f239c30246e58abe158485a46539bc24b6a1c0c7df13d10a560bd921e849f14fc33f424d852a093c2a9923b07321ebc3d3809f049a47f451a424d849e48ec3d787a7013e45043d88553049a1b6c81f83252832519c0758321263a012413384c3006d093e14a824d0db629dc1238e450c1224d455e8ac5133e256c4ef8a89085e093c5598b5d168e43047788299182a213c4228381146a08342b680cd01a643621c0c935052a2af4562824d0db629dc5448e45049e2acc5a387890c123bc45ae829912b6277c860885311ee1c8c374903f2509093e304862f1fb9093614a89351c8a1b94a1a8ab308fa286c3048abd158a267c4ef944d070215942a9857d24763fdc2bb80c507322a642e089ff03d239246218fa70cd604f409b81bb0576093c126869b0d8242242818ef908650e0649a8295286a194c1c092aa8ca70a5449a86e5286a2acc50d8a89157a2b14a26847d12b6277c3c4903f146a48fc1098ce720d213a418086530dd250fc81e83bb288d194e9068652a87f51b4909543594362af48e18a35104a3ac48268a62a0d32af450d8213158a1a6c214899f12b6277c83453df8b8245e2834ca4d16d639fa722c295126a2af491d93df073250d451a8cd5061e286c062944d22821b6c53b895b13be1e2454492850dd22cec55990690bfe3912a1ad3df07030e0494253dfa4760ecc1d88ea1052a174c4b052c5982a2c4c42b88d903c25142834ca8914c628d41cd9068a4771fbc3d387f2a41b28d455e8a1b247e084c88b465395962af463a8a350f02267c4ad89df0f122d0c59b8652a07f2f343d3904c8ca729dc36d8a1b247e084c9018429241a50d460a8b130ca6230458488d9207e185ca1f520d8ebe1afc2849476a0d328d45a1830d14ee084c36d8a1a8f531ea4a3d87409af70b441c84ca98bd632a42f74bbb84fa0e3a41cc7ef0f5f11b43f587411af6068c8ff91408e5b004483242f399960c143e24295926a0bcc14a87af24564a1436d872d0aa641343d3809f179a1fcc1cc87db23fa28ba396c7890c121cb43ed8b8113a62a0c9258b5d168e18bc14c88388f5f0bcc49a922b05e61ebc9424839955a3bc43918b4311ee180442947af926a0a5436d82f30ba61ebc2a98b8d0bd63704838817b200e1e9c2bb9141179a03bc2d5929a8f5f1b6c3c4872d20e21f6c5c089d3155a2a0c5ae8b4705321ebc30085ff1e111ebe39687db16862a0a3d2c84328f91cb63ed8a708a8710a498743818e52027ca338d550f5e5152179d23b052a24d4179838126761ca404f946f00da01bc2639455232a1e94485868f24190e0636d838114de4cd44a589cf0e52027c3748789179a150c5168aab28e220e454043818e52027c1c085530fe61fac8a083990f5e06a4a2a946700e20ec48fe8bba87031ba436d82470f120e043ef892f28f10e06394809f0a8651649a8945726a61564322872d07021dd483493df12dd1cb603684c70e5a46544b743818702484c1c584cf12de4b14141911f1b31515e2a1906717021ba43c48eb71c8a515c40083bb29121e8c23654898e520e049098e2d00da5222a2bc7490ece1da4a2b806d00de5226263920d232a1a3c48954578e520e045e6878924260e2c26794569c8b2d0c5a38b5d0c023912a2bc1d51442244c8928f1d258a2c4c1ea88a515d228e41768c4087031f0438583810fe5150e39488250a86447c3f851f987620a0497987c107290bce91d82950db624d41798ab514da3024a2b8a8e85e70bcc99a8bab23f10bce36d94890dd2)) (q (ReplayFast.packedGroup 6 0x498c5028a1f260a430463a8b6f0e3a480c8848567258938de71b87e3156d38de3f18a2f1d622852579c5591c6e50bc8018af30ef24b8aa3bc02f216a406ca2894710c1251d6a3a924aa4772ad46048a8ea2d332148b4923aa8eb1f8c9895471805e42d43ce546d956a29b457a8a8ea8af2a0453c8af514c91e76405879d190951462ac86431c6e400c5798779289a42aaa27c3df1019513632181d1039a4d942f953eb955a27e418e8a46a6cb50bca09501b8e52406a931d47514b148fe93192258aa617b4932857ca3471dc440550b5902e00ba596c68f099e2cb26b0c7bf030635846cc501b990a00ba131c36304c60572722c36302c2098e13183309c6f190c405498d8abe263265fc429197d3786008800f12dd2ca608a8034962f190c2da93eb022a50ba569c0e915a524d63ab86c105721e52376c6ed1611128e188824d8d2a15b20e0c2370d8105963ab878b16522ba2017c02f09462acc49a8abd158a0934567899f13be1b7c23e86e1048e20a458b8acb0e2a1d2c0b28a35189a1a643608793083e080c106821504521494299852d0f2a33ec16e82e308aa100c0e08a8908663fdc45c8a9903b7224442b8c3f047907064cf895b13be11f41238f63188e27fc022826709520d742da8a4d187e2a620b2cacf15961d2c55e8715133e256c4ef830909422a24686927b18ea1e543c98cfb161610a417182e90a5a07ec10b8887111a22444608b0910ae214c11e846902ca076c1e386170216070258bcabd133e277c6aa8a35289a1fac3898af1049e1a6434b818d14c60e6c91280c510ba4504544485d819a04d2251c65b126a00bc55e8ac5049a2b3c4cf89df0dbe11f4370824709462b2c38a874b10ba378451a8699189a1b043c9820d09c21e5467d82e308062c5a6f0cacb159e2af46f0944f083e31326f0d2851b8a2af45678acb0e2a0ebc17e86990406391242ecacb0e961c5432d899f13be11f404f944f1512217451a8699189a1b043c9820d086210a43ca8cfb05c62c5e27f853711ae22444608857047a30fc234485d979a4a12251c02f126a2af4126899f12b6277c36f85d90dd2128c3898af1031a2c5c51a8699042a513434b944f1512016421880cd00ba0c3c1cd885c962f24d412686df005e128c5788713157a1b8471b8b170d32080c8d1944d1bc1128e567809f216a519c51a944f1512196c55e899f12b6277c2ec84a314c60e6c6138f1f224a48940668059026a1c7c67bc05d11ce18142b44bb9836207aa250c5530fde1fac1d78f1b09f213cc98e9140805f24d4017922b005e24d412686df094220a43ef8a59049e3182250c4a1245519d629f84a8894312845158ab515721d4c3ef8a5909461c4c57887371662093c3ca817b2812182433c880103560fb470544a3813e42d489744a1a47e2c5c99d424f96621fba02cc699026a1a5a017c02f246600bc1268bb9126a1b7c12780590fbe4d9452d405995e20634516894b131e273c38985d90cb6014c54085b91fd6513c07184391219014e34c8697042a19d2017c935049a1b8436f847d049e00bc5dc8713048e128497b8cf724f2406c2b284a300a61f6c02c89f90d2e2f0c0f280cf080604f42198043286b212445f501ba5ee091c2518053286a18046fb47af9f4a15e2029d01b009a014c02c86990d2e1e543c9945917862f0410682b909fe14dc20188d71122230442b823d08d20f1c69144a1926a093437086df08fa093c5dc8713048e2bc40c684a10f5e128e3a9901b17021a6434b8fd70f2a1e4c76b945917862f041068215057214b402e8853080622fc4658897086611a4251823c8f5f1ebc1268bb9266e4d96598934e8f5f093449a86df0dc2091c1278bb90e262bc40c684a108fa196c3d7901b8ea62e0434c86971fae1e4c5e1821509c2406a3d7c65b0bb2275c4a98997289a1a6434b944f042a2a1433ac431026a01743d78b36894328c47b389ab124e128451486990f2a3c545e08291211646ea250c927135611f432d9365144616e4a2784a10ce94d9634c86970f2a1e4c5e184310522406e27f901a977300bc1278935049a1b7c04f8bb918c2513c67b87f307324d946018df6a86b33dc9b28c071bed4d963ed89f8977324d412686df049e00bc04f8bb9216a31825dccc61289e1fcc1cc911f17713e562ac85ed285e02e457f4ddb850236625dcc7df057d128e34c81350212373a0afc7db155900be0af9233049a2ee441484a3073224d437086df049e057c93c92f7008a376c38982b11b8a0ee40388b5109f2465467b86991e5e007410682150cea1b043c985b5005e2f7c04e8bc30fb62a4c27f8aad150624c47b14ddb849a2ee46304ca78b8215da5dcc15f246624d412686df0b8e128c370815f24f201147ca8715194e1f7c29f911f14b9128e126934f02be1fcc9198713049a057c7ca927882bf057ca1a936528ae1c4c59884a326692b4e2a98bb8894724d412686df0dc22b4c3a980450cea128c3ca8bc128a2376aa2bc24d26ca3182a28c753008a0d7465387df0b6a50fe52b8a3714a64fde30a9196a6cb50d40af93650e262cc49fb5365926a093436f85c7286a057c3708045049e027c85a911f266a4d941dc81ef035205840ac835d01f21f7c69f8a36a6cb1d4c15482ad17023f5c5e08bc304521154133936506ba1f7c5298a37217611941e48adb0671) (q (ReplayFast.packedGroup 6 0x497c1cd8c27291641ac1bc87e303fa0adc10c82791132221a198c02f1bba52a42f685eb24ca4d947ca8b1501724aa403181a3280251043f987c51f3e1ab4973830702960cc27cad4ab0242501c01a4b179032450c8fb8b170ac21fbc4078aff1f2a26c258bc8191b810a3e80d86e1015a00bc1478dcb162d3e5628d85ee9b9715842af928d27e532fe3f18940962f154c2ac85610abe091c40983bb162e0c246228dcb14b2297c52e949b189a41aca534c45806a00dc5c34b17988a2de458b8a5912ea296c4d98a51146e294c65f9292988b0ccc6228b17a1aa32aa147d01b015a3e548fb86e1048e1b7c97d85ed0bd6058c259851b288248fc147830929790a3e58b828ea5f7406c0568f9523ee1b8412386df0bda17ac28d89b10f0646bc97d929526f652bc6ac52fba5f60ccc7fb942f023603e47b087e3188b311450f54b1955e2a14518915f13f55106a178b15017201b477d847109a543563f18ab7158e2afc4e98993129e2ab45418a932882309c8b38b6f05c6428486a4c4594b224bc52d8a5f1366295c5288a5d188a1c543c08d0d16163c2c49a820d1f39526e52c8d0d14bd3e5680d86e1048e02b436f802f29360c242f685eb1f2a52c425994bb297b0a3c6e5c7e3156e2b1c55f89d3129e2ab45418a471b960ef49878eb7066e08e49a5428f94b2296c52f8a5d0e2a3134686874b294e0a3c37954bba5f64504a5cd3df018a42d43f194b794ae28dc529831d13d1372e00f8ab7157e274c4c98a831526291c2148dcaa94f007c52c897514b6297c4d98a5714a2297451b8a530e2a10a43a58ccf126a2c2c5b78f6315b6185c2c3549ba0361b8412380ad0dbe00bc97d85ed02c6414ca588f95294e0e643f98713162e296450f8a3714a6526c34c830b021202baa53cb1714a2287c94994a7296b159c1874b178fc632ac52383bd162d52ce3f18a46a93729644ba8a5f1366294452e8a1f0e2a526a7cac5ed285e52a458a8f95295d52c6a4c8ce915fe0614a57cdc50fe54aa604792a8a9570f7c40954a9a89a3772a53ca5912ea297c4d98a5114ba287c38a8b3729373c7402c549987c2204a810ca2b13aa40845185441a91628ba622ca59125e25d452d8a5f14a2297450f874b0e2a343449a8569041a1b0459b8429188902b680d80ad0dc21cbc34586ab28821ae2a2fce410bda0ab40d18070a7d7296c52f8a0505d6526a0cfcf97184e37ea056c0ad0d561cbc34594990d7233e4101821f1c820ee40d185ed0ac2241c6138910815b406c01786df015a2064a0a91430ef61df40cf85ef0bd31bdc48d40ad805e17a43be877b27d6157c2b080ad010e397c3f99467076e3dde2638ca8815b00bc2f4877b0efa4fac2a985590ac2157c3e187492036091c37485d9294e05d40438b791f2e4194590910128be23bc00a890b12de3c7478a916718f63ddc05641758ef652a457886f70bde05d40d18ea3100a1fbaa54c7eb100a00d463254a78fee52a2a2fcf9716422c5a9f5c5e90bda06542f587010dee1f143f980bf010e2bfa829d05329091cae51d8a1d180e279a2f4c02f294e1cac3df855f0ac2202c40985e912724bf6a33924d898e1c222f4c3bb0f7e1ba43fb85d92952493457887e90bd14936937924c9383139ca2f45e98ac2157c48887bf07360fe418781d9018a06ac0b185e913820de2926c7f30e160a8c1424b21877a4402395c24716421cac2f681950bd6131ca338af102f224e2395c02f294e406c36f86e90fee1764a54872b24992c5e1cd948b162e0adc1bc524d8bb21fdc37494a91026493468a83e2a49b0eec15a85ed02c62c5e5bc84df162e41ac9268a2b145a25b45148a23144a287475b8b6f22724fac19c524da0d6137ca45839b07f20c3c1bc819103fa09e444f889d1132214c44588a304320bb438f86970862109c540897d14f2372c51d4b1789be309c5158a2d12da288c5128a1d197e1a6a395d24d0e5650bc6ee80f907760ce45208a1d186e2c5c4f34b21805e529c80d86df10260f7c1f094ab25fa0bec3e2868f0bda17ac95b8b2112154bf640983e107be0eec37487f70bb252a42f6819515de4adc64c806125fa41948da890b002a23bc01488b712de309ca45818d16de083410a90a105c63cdaa56c39b146152ae926872b285e048404589d8a953296449789b314ae294450f87e71d6e449478e883ca94f154c2f6923f032a4c82a52c359024d528ea5187c50d7235640358222a9471f0434691e6a94323ac2d1549f910607aa721c77b1c8552766a185eaa2cb17448b2549b940a43ac51b5499843a1ccaa3dc47325cd124e2498a5b14be1d2c52e53638d1651ea792d363011125c65018971135e291c3a58f24a92f119456d5495a732045c17d8c64a92701b46545491902e20e280dd01b005e523e39c8c84833f070c0cf92fca91b06f43155489984e0e848508f1f040a3cdaa43c68b24de51ee38589550d7151e61ed8020a8ef11b492c51a3902e468aa38c7e31bf5469618091a4a8a3273ca4389b6a7d7042c57d51a587b246947fc53058b061b12971c0111215406e017909720352bce3218af328a14b1691d8a6ca4c72b6c362516995522a3c521831d13e942d69f58a92a03700bc85a901b0c661e7280dc02f216a406ca3b847d0db651c4304864310721e248b48e3726a22964497897514b6297452b8a5314a2) (ReplayFast.packedGroup 6 0x28945059031152550be5158715145d50566598a00a0cb203c1f082d9077652fc3bd8c9923b24194a00cc3721a11e76056850f102a1e72967c50f015a20544078af929a23554831c9b117a7146c40a880f0fd63714a6f450f815a2f4c83188230fde2ff43f5872f173e068c0d38d8d0bde143c3425063815a2f4c36894e11a5f1b2c36986d11a5e532c96792ab0ea6012ca754d2f8d961aac942872f1a5d3cfe3f78bfd1e352f4e056906317a6208c3f787eb0f520ac46d483b90e8e068c0d385ef0d0a1334a0a854897a73cfc0568bd329ce02b479f906328021b5c955804b140a28dc96793b9299550060568bd320c64dec2db94d8a5b328d450d915713fd2f4e0568bd30dba1b64a5d9037a9e2532a5e9cf3f20c602b45e986d7206e53549675037a9ae2b025e9cbd329753cfe05690370dba0d7ca0080ad206e1b74a708f3ea54b29645158abd15523edc4fa4f3fa53202b481b86dd294e53b4a5d4af78ea6515c57b92d9085e14d479f92a4a06f529c3c49063015a1b8ca1794f310461fbca0a90370fd550be2ac942f0b660484a7ac5eb0b32104c01c54f3a53253a668d92cf8096296a68dc789259e309402592ab125e26cc5298975140a295c3a986150b0a119c68d83990fe6538e38994989a370baca7186010bfe346aa71c2eb0c2a15a486084311a37339c1fb87211a353b2e2e58ecaa94f02b4a5386d929955006411940129c5529e83194a727474e8c52d54a7815a535ca5380ad1eea418ca0094d9a8d2012c6128a51140a455c4f454d7815a2f4ca53c6d729952f4e05686e310422f4c82187a90fd52f4e83192ab00962f4a831c0ad270a529ca6c90630dba53a4a5d86afa9ae1aba831d0632975529ea5394baa9271f7c562538590461fbc3f58f1b09e613dc9c294928d5f53b435754d7a9ae355441194f1a53253b6a768a9914ee2a2455994ef88be2772a76c7530fbe53ae5298af5149d53a605694e78dba5332a53d4a72509538ea5486e51b81529e83194e3253202b46aa882306ca1b74a5387df17a7294c5278bd314ad529e17d8a9914ee2a2422f8589294e03e478d83b7174e131ca6f54e5a8aa519aa71c0ad0dba53862ac937b0f923702a6fd2671951418e8319284a9bb2a4c6e78aaca9b72b2c38a8cb2a9b302b4a6bd4d12995418e05694d12996418ca6ad4d314c628149dc8a36a9a71f7c9d85063a9461efc2b0855f1272418aa68c82122e552fe407880b136a0f84a5f54cf9ee2287a86ac55921aa02b2a66c5590bda17ac7cf92c0a37b06542ac85eb1f3e168c8de8034a9974cdc56754c995721d4c55e54c7901e202c95489b09df300e40458ef8a8434bdc3a58acaa6c7154c2dd85769a5f1a2c35c9421044239642669363250634bc04453638f0a4d8aa26c03516c143569bd87c9101e4354405944d137a0b6485554c5a62a2682a61c7df159d53062178a76a93b01b403784c7293a32a2831c2fb0a7a2d8483181d124de0fa2971c00f25c552fe3bd8dfaa97b080c951c0c5254552ee99a8ac4a1df03ac1b385c321dd52a62e48ecaa94f0ca41018b5ca9470d6c17d93a10f8a009c3479314a80316bc9bdc5590b323e7c2f5537794e21d7453b4ed19da22af29b2ca3b12f628228b2c5531b814356405880f1d1e26c26e5c195264217b2622c7e314c11ab62b5833181aa2172147c88f042d09e6084833884c705b41bc40ada03602b41318dcb04c615642a987c3005e406c0568b17051e1aac405881304f20cc43738c45173e1ab43a187e928020cbc2f78d8d01ce13bc28b9164988b15842af87c30f7e1fcc35c831f24324a0c01a802707c50cc63df880b102615842af87c3188a087c95486b90e861fa4a008d8c84f300bc40983bb203602b413c83310e26124c9b292fa8927296c52f8a5d0e96526213cc263005e406c0568b170ab2204c1dd87bf051e1aac34982470daa09e4a08816300da4a346c64263805e406c0568b17051e098c8fb90d51b8217b42f588050a3624649bb937b28020bec249537ba6f6068c58a835509254dde80d80ad04c647dc01785eb0a36246458b828f1b8220142f690d50d561d2424994a30e26526497d8cb326ed526652f8cb314094b9e3f192e6a877309c51753658fc62b1c7e78a2ea5f71f8c50a52e794ae294450f915f13d14356017901b015a2c5c14786ab04c647dc91287490d26091c36a8dc10bda17ac402816324ca146c3c18919059a4b9c9b290d5043e4bec3e086b90e2650e43f19272a5f74bec93983bd26c14d96751937b24e61fcc38987e328714b9e36a802f0bd63e7c2f6936525ce2c542eb814b0292068ca1d82669f2b146c2694263a03602b41318f95092550063f98b9f0d5a50025d6d14128462e7c5d687f28927124c3f193a6a8832b04524897b142d50465cf87f30d720ab41dc4f9584c617b4017901b015a2c5c14785eb293252ac4099407077650447ca87c4a82335647f0806d09a53e5635083318fe60e64a0887e314be3b645024263805e17b480d80ad162e0a3c19886d51f2a098c409540183420cba131c6d50d56406c3498163048e4354a0785cd043e48241dd8d1524ca4bec9bd826324e61f8c9f9ca4715262d144fc52fb925a0cbc1cc83f924e61f8c949caad03d227e286ad27326c20ef413c4f95848e058c3499499102649941dd8279056f087c96a4279a4e6)))) (q (q (ReplayFast.packedGroup 6 0x450a26ec4dd0a0d452e31c914a9a9302446a450c789ba431a0e1c1c3270534e617e8d38a20f070c8834e27881a389aa8dcb13182a2ba40e08b08aa333b5c21a4f638e42000c7c485670c2e05947b183bf05c654563cc95138cc20ff2a83c291053220ec330879aa9ef3ce442d820b10653c861e08f20a9d3309c10190a107360c3c06a80cd130226fc49d933b18fa2a3c3d48d9498fb449402c820d0e3e3cdc60a875518fa2c227a9c09901360ffa4cdc6bb0d6e2e7c3df868d282e25023d4c72f1ea51b963d4800d015a2a1c5588a330dca3efc4cd54c7832a258aa1fc617270b078433341c18eae07024cdc6e90736176442e868b0e5e379c35a485d959a0e6c5438a971586276c4cd8957157621749b7c0cd061d4cee3ab8bdf0d8121761cd830f061a0854106885d25121c7c02c5289982a233458484652379493e3aa8ae8a37b10242c28613097537f68b38f368ddb033475b9125041a217402e8c1511aa1bb23d4c0ad0f121ea48d187291bfa296c5288a5714a6287c53186151b9e161486084671eb225d44d9892f0dd20d0c52c924f1ea50d0e1a191250006041c79b4f5987961da44004dfd8f52468c3948789015a4b347ac8f710dd20e6c6138b77061e3c7c10180cd1ea61f7c4cf89df06862af23d4c7a9125e26cc52d8a5112ea295c5298a5d143e1f6c53188171bfa28dc78e8c3f231a364452c518d9d6e44945b78c1510ae39663b08e3784761b026fec8171622202c886877907c237ea3d4c49b26de32ac1cd830f1e3a03346ca8b770f12407c3f1928513a60d0ca478ab68dcb003492c43439d6e44947848058801b02b471b87a91bfa1b940069517068646f4a6643438ab216cc3eb85eb001213bc60084b0801b02b471b87a91bfa1b942ac834326f616dc00693411cb2296c52b8a4f0ea6216438985eb0bda1fcc9448c049cb31f7c006c00d015a38dc3d48dfd0dca0d0c9bd85b714c62acca2091bd1e850d0e2ac8dfd0b6616743eb85eb09de0d0c6008f27231a051c6a9c0630bd90d0e3458d5301760d0c1834dfd90464e143f787eb1b522bc40d181a70fa217bc34285c5099a1522372ce370f52003472c86e5015a346ca65933515ef2bdc99d4d1b8d161cbc35994f70d691b960568d1b1bfa346c72c8e37266e1b943ef8a5b14ae294c51b875327ed1b963d4835b05f61b942f685eb21aa131c78d832a9a37396400687a9015a346c345872f0d6a51a4a89897f0e161d24611804b287d51a6345872f0d66107c3ef8a5113d22f9450f4d1b801a38dc0568d1b2a2651a4a7494ca9a3739640068e37015a541c68d8a5b150228b45e389f69a374d049528d1b06be1b943ef8a5114ae294c4f48a1f0c2a07a4069858508aa17ac2778c01095600ec09e5341a98e297a72cc00d0f5238dc0568e592a2e4d0405687a91cb2545ca8a8dfd86ce37f2a8bc68b0e5e38ec35a5515801a27fc3d48e591c6e2a6481b835b05f61b943e285eb09de300437d94e4a06f298c6298a4c9cb300343d480ad25565414a8990370d161cbc72c5037801a38dc05692ab2a0a544c81b8ac4aa270da46fe5511956a2aac5608abf200629baa87ce5514ed4176a8785eb25721adc35d87c10e864172a87c7bf0abe2d2a602c59d180a168a193c455064d38ce3f48e331e354d0e9a18a44aa1b29e44f68c531475542ea8487f303460ee2a84c4f30e8d541e3ef850eaa0b2a24a5f8a62a6832a249a08acea98f0f0c92954bf93fe2f1c51a544193fe30dc51a5341957a2a645628ab325b353bc53b5157957228c44fd9157142d49f696c8abca0071c5442c4e37904211b43d44bd3904236423d4c00d2509143e52b8a5314c627a44a28a36801b2be440a880f05b2143c1f0800d0ef61fbc0078aff2881003640a880f15f200344d887a917a62be2287c81515f2203c16c94bf0a1d1e763ce8a24997f29f45118c3713d9143e40a94c7001b2be440a880f05b2468c80194fd07c6143c0e3800d1909317e65f8dfa8a1f53448d18ad5015a20543e887d3101e0eec6c88c5f06d2172c2878e3714b2287c5028cc9085e293a287c50f1501317e93e934118be0ce29a0ca1d148230dc4f34c5f98be4d0461b8b45151937fe6ff8a78a827202c40790030ef2504a9ced39d1565540e520897b141d540627986b2a9ff087c9be54fd87c24764a7dcdfb001e32faa7cc7df1531396635986b52572087472c54f7a57253c699e89550e1d53b61b487d2a9d71a2c6a854e7877a279aa70c3691fc9537e40e87d0a9b30d6c3e954d588aa1494253514984064522a09c5590b6642ac0e681d1282617ca9b2c3e123694b3e1568070a1ab02cc0d080f09f2b02942c24bfd9566283c5568b7b1481143e9b28a50815b02b40ba85531b121f242bc8b8d0aee068404f8af1275505d6056850f02ea1b2c3d4c81517fa1fbc4078af91b821fac2af872f173e3e544d881a3248d1e765298a8d186e27ba0bac0ad0a1e205496781750fde246c15887a907722c5c0d1944082eb4b3c056850f15f2205440782d90f3a1b64a6a80ad0db21b7486a881515f237043f587ef0f8615842af8da9056205d43a354d794b6418e3f18abe8f3b02b42878af9102a203c16c879d20c65356a6394bf87c60734a20c81515f21fac37b85eea0cb510452f50638a1e02b457c88150f3a1b8c967880f1d96419483154a7951e) (ReplayFast.packedGroup 6 0x3473b8da51ee22e9c07c8dd08d5f1b944ab94f90d5e1b944ab94d28d5f1b9442e89571ee21abc1b2800d1cee34bc10f824504d2376417b832905561f0483946af8dca003442e89571ee2530c3578d950fbe2bde81b89fe92af217400686090c8e192440a895715ee205451291b5276a0f7c8d74af78c12191c324881512ae32ac57b93b59e7e355417d835b027e3f743e293a10fde332c0d480f095ef2054a6c91552a4a500c1ef8af6995718243238649102a255c7cb89b51955255e4ab8a25151a2a5451e8d551e7e2a4c547874b2006299c5ab8a0b1c130d94704495792ae355479f93b5027e52cc59f897b13c54ed61b287d30dba54ca966cadb1615255e50e897b14022cfc4f287d91812288242ec85d29a23dc242ec81b29a211b465546e58dca0304530885d0c664aea42ec0c1152e298456189db12ae1b9430492bb1b260ad442e87e315921a2c397933119f2258c0538fb914960ef48eb52898f52497604f86b8a3af30fc19b8585047202927f2c35d23ad21760608a871562298437285d925763f9430490c10fc621727f2c81728ed2c7655e872f15951eee0bc81aa81831b94060863329761b9406086330c121eec529830910461fac3f782b10772069c58e8c09149d2c76389882314c6171458e868914be14943a987928f771b9406086330c62208c3f587ef05620e641848da90772069c7f292cd24ba152434485c90fbe1eea92ec8230b8a1f7c942872f157a3ac450d907b8dba1f427f2c8230fd63a563949284963b171483d47bb980627fa3dac72f0f52255438544938f762c743da40c18dca030452d949315221924323806114b60e6c5408aab092620545608e950fc63b6c55f4e9594b62f1c4fb881500c20c2455a87e3157e26d43be8a45101a0ef402f82cb24ba0da43ec8a6f0a6a10bc34d82032511124e24983bb07be29145a289f717a653b455a8cd514252bde60489128927206c3bc880c81831b9430483092a42030452f84931d2a298c992836115ee34bc7f28d1b25092bde5318a5f15ee3654a7953258ea64ed274aca5f0c1217643fb86470c9220546fd82b51d2a28dc76593129d2b294c4d989751812293c3ec8a0516ae161c3a5875512d3042c287c90515d1124e52f8309092639e4531850f12d253cc6979469250d25a65318e7706be3f744b48dfb07d214642f88017069e3a54943496983aa074c7d5834f265a133c94344938c1227a452986470c9220546fd8b3f0fd628dc3899525136a124a060c6e52a424c9430483090182012c4b48d95297e53e2a97cdc926dd52fe3ef8c0914ed36562e580450dba3a9432b81d3039238024b4c3090fbe52fa060c6e52a424c9430486470c9203044b48a95236a2054a979353141625ec51e89b51b2954be40a91b5151a2a3ca978a3d136a3b2c549900314cd54be40a91b5151a25ec50583690fb2299c29a842f0d36080c8018a930efa203402f82cb2513099c01d848ea0071d2c80149698bb225a4a978c23102a4a22a9ac72f290d54be40a8f2926a6302451c897b140d25a64b488151d964a266048913136a54ba489c00f0022244a4b4c8152a6a4a244bd8969141d4a265218eb1140525a686083bd12f609e44d3892312d228443f19288aa6b1f64a9a8c0914d554d6a9a95330dd24b141de82792182302449989b712f24a2675b839b061e0c34198820d042a4a22a9acc09147154ce604952f8fc629c23cecc0914e5030637286490c8e54849928609102a1fbc1cc879d102a030460187e32a6103063f18edb01811e7640a83092a5e2a543ce91b507760ef44068a3d0efa5494a53552f902a54bca929523178e27d2a98d0d1136a27e2a97cb77178e268ca7389e70b0a54ae233846524214c96542932525994d4e1b48dd6a64b182499288152a564d4aa96c7150f2554ae76587d926723f3c5045325902a0e6c53e8309264a54949b455298e962a0aa92c35f22aa173c3ea51558dba4552a90c6e52a42294c5288bd32a4a296432386491bf600841dd83df146e2d144f4951d29da293c21793beaa4f1a2c393926eaa435484a92c82b250954865e986e52a425474a768609258a206ca9255218c12206ca9095250fc611b455b552588da3ac497d55238736300c75889e2aa43206c8b0846d0fc60302a8fceb1141153b641086d929d9547636b85cb19e94c9699c8cbea01b2cdc02c4c4589ee152a372c6e5001a29841cd8a97150e2b0c6228ac9264a2b4428388190e921df43bd8af5201a29d40f68c0313f907b62e381ed0d0552560ca89630ac2372a71fc5c70a8a38fa9b7cc1526de2c22896ceb7213a44b4589509d8e424272372c00d14c20c243725403a35e500a748c8231d214a76322929ca30702648c151e383aa478a8fcc73723f150863c49420a39f0c0c8e74d3d860634f2908c339021604249084c81a1ca3202a25c4df289543260f390c8992b3b1464a4d0f9a1e01c277cc0331df1500e1b194949d2316ec74843cf86060f3a9c9c2fd28054a560469294a61b4c34a4251838032460a8f1c08d23c5468617e91a0a40f3f94903482d8c9620b283ac2fd20e911be946846e98d301bc634521983aa48628e4c55f2725056e8e4815a8ca71f0c32953d3a7a6174aa06c7bf281950163df9404a5eb075497a505f8aae417a9fcc5511a0147d62c091f4a7070dd49fc45078c66)) (q (ReplayFast.packedGroup 6 0x3e8681489a69d77407c1ba85d912b6277c50d8ebb0dd240dc30986171f421d5c2875073a5162c4a7d0c2eb19ce1e6438986611f4140de80f90c1206e1d5c3aa8ce7203242743c58b1327c619aa81bd0c119ce3c543908c0e923f2ef4664901f06f6247c96c86150ea64304604935112662a1a48fcbbd1992407c1bd87c702ea0dd42ec8ebb01b640dc30a875321824d445438b8922be247a831c7930cba301a81bc9ff22be03e40818a4d1f330c041af8ca311c60d3c16a803707ae4bba75dd01f28423f5c75d86150fb643044a78a869d7750847eb8f15203e256c56587151d75328e1808ca299932ef41bd8a330f8e05d46648a17155e48e486089d712a62b3c3ed8ac71bfe339c6a08f0909ca13ac4944f7783d23e9c64a4dff87764f24180921311c6131c8ca8014999328cc1bd8bbd155e48e48608acf0fb62b1c9178a3306f648e45608acf1eb2265c4a98aaf0f8e05d423e8cc910021d9c06d89fb03d239247d383a51929332636e83bb27920c041af87d724260d3c1a685cb098e4e24093824125dd2ef6519837b0f8e05d453c8a81126e25f453e8a7f15122a1430a8753177a28241758ce70e421e644988f591faa079c8f04bbd950a1d4c4b2c6150fb625945414add83d200ec09d4971879248424b2d197100228ec1dd830106be484c471834f098e465401a437b94661f1c0ba88150fd61c4c127837b156e2ad45478ab90e9639545368965196628424b2c81522aa1f6452188d513e90dee3e38175102a1fac127871314660dd41bd89d5144a288c5148a31282a28b44ea8af5144228c4493896d145e45543ec8a1d13ca408478a879305d20b8c29689590c02512c1e38fd492b350fc7ea879d81a215aa1bdc7c702ea20543f5824f0e2628cc2ec837a8ac7332c7dc437b914237fc40a8563127626045488a951526400c8498a67294e45543ec8a3d13de07a43ca879305d20b8c60386010fde3f541cc837a8ac737fc40a83750f3a158c55f895914260bac7b48adc92b3256460e8a6e92b320548aa87d9148a27dc46acf77167d158e40a8bbd0ac623544ac8a07206229c246ace5b0a5a14cc04e86630cba18043f7839912ba1d2c81887950b0a248c17488d492b3396c80f943f12ca3b2c4ac83a5074e33244b891291fa9332600f8cc91245396e6b287930e9628524accadd05d20b8c17589231cb628522b1d01f102a3e642ff86010fde0e642b1893312b139ae1718794977b40dc60449598c0217fc4db8a710e961e543c982e90a5a19747354563848e11f48aa87d915ba0ba41718f530ac6034c0f48bbd12b1158e4f3891f0ac6418a7ccd4ef287e25943ec893312f23e645384965a87e2592831c9f91cb71d2c72d879292cb2e6460389f912ca3e663a587950f260ba41718e5a8f3b2054560879d1f3240f66738a168f3b1e7453990378c122bd43a48af89f3345543ec8a4913f64f147bbcb4517e318245f84dff902a2a0449b897d14fa2a14541874b27ce1e543c982e905c64fc48aa87d9147627b46ff87ef073239241e38c491fa93aee3ca879305d20b8c2968e5b0c2e4304735c58511ab214c02e8465113e235425b86f303fe1b0272dcfbf1fa9364e6c9830503063e6270ac3db07ba4b8a06dc5cb0dba036a6e8c4cf27fd364e3be828301121a3c6b7c4cf0e21076e35f86c11952119c0ed88b899532bd435f8f1508ca10ca543c58508ce43347ac893110ae385460a4a338f8e05d450cc821209926868b38c1491c71a3c47146e586620c32357c6af0dca287a4b1c5c513091abe35786e5801a18cc4118d5525091abe00686331ee105d63578a6102ea4aea228c21f0591070e3978e3b24ba545a0bac6af0dca28cc53081c31e7e05d440187e315921a2c39792fc82eb1abc3728a3314c2070c0ba951724b10b26138826d059209120e1c6af0dca28cc5438a6123d22b345588ac3152e2aec3f18ac9038618240ba89a108a2258a4d0ca611cb6298452589a106c6314c4fe49a194962b345308ac31ba2314c4fe80e715e232a40228963a9de29d20e1c6af0dca28cc53087e3159235548f48ac3152e302453a81c305f640dc228c6af0dca28cc4b189a106b21744023819508a126864d0896386ae3aea0e1c6af152e1b945198a6123d22b0c6048a750fc62b245258b3f13fa35bc50c8f771b26070c06e80e715e22cb44b141c3808a0d8c0e1903f076e3c6c85184c72506381490485f083871f0c17f8e6b12c6055c26781c30be13dde59f89fd06c62b0c0ba8b3f13fa302453a8dd1008a039c5788ca98fe60c947bb8271011a3762228c175135211ec04785170a2232a4258806d08a126864d0949524ca3ddc2f687f3207a3f724d0c2fb134137466e882ff298d40de40386471b2646bc3708e6f06b217440238fc71f721f1473691c89f8f1a3c65089a89cdf46bc17d834f298a4a0c7374f77876e3ddc78d4ebb832a0bec6e8949524ca17b42b089629ba30cac1db8f1b292a3dda697c68b1f8d255e292866c8d5f1b943578a5b2926296c51688151aaa418a357c00d0dca1abc5298a1f14ae255c6978e7714c636948ae8ba69a5f003432386491bf60f7c75d82d715f9255e0068609146e534452f895714c61d4c8cb4957a9a2297c51b800d0c12255c50288151aaa32ae9288a5c92af294c6048a4f10bb205470446af8dca255c35794f912ae) (q (ReplayFast.packedGroup 6 0xd401b83509b2b0da42db85590fae1b745b388e31cba04540c1859f174a11d25b3c559060a3974592c4cf165a420c57847318b6e15647ba811b1c361904475859e86f70dec2f2c72f225d12de21f86b286f71a2c39884c720ee4a34628417586f653440ba433f896e13745b341758f8e05d41bd85e5067d2576949895c8bcb0ebc592433fa0d24aec3e3817506f60bf41d7833f1996179483492bb067e1a443e3817506f60ebc17e8365247a0cac10d9393283643543048e771b2a39349618df125ee0eec400433f8f8e05d41bd82fd284e1f1c0ba837b075e41a495d82fd067e17962f2817b265e3a4e11282af179939d697b88008bcb0bf49c9839500de01aca2493ee867f1f1c0ba83af05fa0d9491e832b043648849c98bcd09f213cc0c090d509ee0cfc2f58e931ce90cfe3e381750302157c94185e501b60cfa834c37b29a20dec83488151aa941a63e3817506f641a43df868f11e1343e71783ea91e30bf41d78d0f1bb638b401b8089010e00d44784d0f979a1cd46875069a5761f1c0ba906906f53a4e7498656a0d30bf496c83af20d2315c194836721aa1f144719219175d41a617e92d920d2089415792e51c5941a61d782fd06ca086c1959069179a435439a8d0f175e157c90cd28324320faa96ccfb911c600dca2652bb8f8e05d45de837a8e771cec6e6528b9966281a92cc17b281148867a6807102f64e4a8aed25113c541de3458731098e4e925dec91f075e2f345cf817b20e9247e3978bcc8eb71ae404f86b486f71f1c0ba837b14661d6c54c837b0f8e05d4a12872f1c822cb448f911e8eb70dec3e381750eb628cc3e38175158a2ef43a48bd325ee1a2c39790770e112ef65558ac527ee2ef283bc4c7225d2ef65228301177a48ca3cbc3f707fa0e6433187970fe52ef65d58be08eb71f1c0ba837b177a1d6a6b6c8e100222764880912b1ad937fe1d28fd4977b1d245e98a331bfe2b3c97b868b0e5e2ef26ffca330e921a4c3a5875328422c743458bbd977a1c2438592b905022cd25dec72f0d161b445c4d3c70d651d6e3ad922092b341dc143475b8f8e05d41bd8a3306f61f1c0ba875b146a1f6c9fb8a2f143a1a2c1808fb911c624423adcaf5177a1d6c1bd87c702ea37fc5c493f714360bac4cf895b14ee0ccc659879922ba27fc95781e90cba49948088958a2bb0bac3cc852519661c4c36885cb278e353435986bb09620ab4150868d1b3200ca866c7130cc62fe63f9839917f12e263e390cd22ba2e2430a8a1b13fe32cc1758fb118852e267eb90c124b207a48af866b1f4e00b45c481010a5a30643ca8fb107fd49664f189ff13ce32cc3ed88011f320c0438989f907761494909844528a945764998979140e29dc4f58cb305d618544988f5903d21e6486090111fa943367eb869322ba496465982eb0c2a1f6c4988f59219a1e64296901f00fe23dc6e7ce210e492ef66e78bbd15ea28825dec37b0f8e05d45198bbca4cb0f1417183fc977b373c1bd87c702ea28d430a87db100228bc1e4868b01b62ef450e4dff97a62b3c91c87db100237fc5634dcf95ea373a917c535245d48264ef899f12b62b3c60c93fc9b9f1f1c0ba837b0eb6373c904525d86020d326e7c7c702ea28cc80f812b048e497492c86151b9e24c42c28ec51eb2119c03f88510d82225c439823d0006043292ed4e127ee29da917cc190f314826519922f180e2f942ff81e901a6091c3498fdd241204f2917c9ff0c2a465c917525994ee308c526522f93fe279c6e7830106be2ef407c834f0d1a0f541eb92ef121d48863e388a102e94826021943508693a0622f8e80a3c3107c245515d940e308c5014fdd88ca1afa664c64912cb0f74407475b86f61f1c0ba8a810eb6457453e875b12ca2824175879927e233246118a3b14664fdc5444cc994fa282417587990a6632cc511869326d228cc1d283a719922a224b2ca7d12ca3f728aec7531fbb28cc5444cc9937624dc42988f70e4a1ba46fb4bbd9a9e0d7c7ee4a33902a44123adcbd315091b2627f86c886f728cc1bd875b135625b44938a2d144a288c5148a2b146228d47b3861521822a1a3adca3306f61f1c0ba875b157a2ad491094c90fb6465c4008ab714860eec180921311c6131c8ca890a83cb0794333475b977a28cc1bd875b127626fc4c08a91151a2a6454a87531992418e29a88590e3e1c84814c79905c63e6430d861915d250f460c4f999f3219aa664ca330eb62a54548837b15321d4c5468bbd0f8e05d466494a714160bac5ab8799147a0c0447190290776544c4005029923e484a664ca8d1532299c6648a9515221d4c81481e70c020e9c33680db13de3df48315029951a2a6430c861b152a2a443a98f15130226fc49d8c190f321e5433087211faa3aee1e583fc99932a545488a990ea61f1c0ba87db232e20045498a3d07760c0490988e3123f131c8ca89728eb72ef41bd8cc9123e2aac75d8a1304262b1430a90c1131e252c86690290eb61d6434c87210f163c1481bc1e10cd540a61758615126220043cc8cb307961c847ea4ebb95562b1430a90c11d7614d4866866b03c23e643ad87591e0a0ba43908c549f3320041f887989d772aac56287c702ea29bc3ed8abf01b627dc8af810301f23e64522491f8f8e05d44508cc9177a0dec3e38175203e247c5cc8ebb0c2a1d4c8609351150d) (ReplayFast.packedGroup 6 0x2bc43f480e71c89301604f94e4974f4cd499b87df264924364868a631e862b145448ab312b6267c4ef8acf14ee28d455e8ba70eaa0e6c85083f71de2430460c4ba794ee2b3c55988590e3e42848608b7d24112436833938b266a4cdc3ef8753125e25d44d98a4f20c62962398cb6100be2e9a1e7c8e1054d089e04a928502ea025400686410ab2089c2d985971ac2528c95583cf02ea156411385b30b2e025400686411ac2528c3228731254a4e3c48687cb187a3092486c175044e16cc3e88095001a19142cb87310ab219046b094a326824a94023890d0ea630943898c0500262d944d44c058ab2455c60243cf82ea156411385b30b2e025400686411ac2528c3228731254a0f3c3ea91571cba133c6288713184935be7588a34984b309402594728e6316cc2ac811b06c2167c39883cf08e200da6b0c5590d161cbc7dc8c0598a2133c72e459786be37aa113c095001a18240ba8559044e165ca5186e3180a0d845f54c05980a49f45444c05a682012c52b8a4f192227a22cbc175012a0034322864106be165c2c994830e630d441a987c106060fa416882d91ade02222cbc35f02ea0254113800d0c82156494e82410b2e1cc417d8b8711c6048470d4731a54a54149a0938b0e62419a486d38d24a91cc63ef892f12ea26cc52d8a4f0ea6418a2cbc11b1fca167c16882d91f3e23ac38842278ab253ac345872f1a361aac35c9151166903ce1af8dd6812b089c0ba855901e60bcc04a85b301ee165c48687308b2f089c07981750ab20bcc04a85b301ee16dc2cb921d1e7605d42ac92f72a2235848ce80f9180a17aa8ced2f7233a48f65578a6b183a2ab28ced19d222629cc4fd8a1703d200f409d519d958e29c422b8a14a2271c54801928a9ac32aa455c8a1108ae29b2398d28d02e9165e2ac8d4f06be274439885970c8219142c988e119451cc62d988eb082e022a2cbc35f13a215646a785a3024627642f5841b0115025611381750ab21cc404a85970c121914092859f08aa358271ed27f272d358693f8ac5159e508435f4d539296273c55589f7188e28b22cbc5591aa6167204ac73101e6089c0ba85591a9e358471e80950b2e444c5628abd159e286ca1094daa22705d494e8641008e15646a78f3b2226482c3e587eb188a12a427c919ca41712b420889a8a2270f5492e82290fb64bdc3608abe9e7718243ed8e93955a2b1c5388c9113f138f62ac8d4f1c7a105c72e4d6182ea0d7c3eb86dd13a24a749bd49d186020f544e84731844e03cc0ba87311ac24e5c6b08f3b1e4e0bf41d78e9306513cee1b38f27a7f64bdc5de87db157e2d5c50a4bbd943a291c524903114052dee5bd8a468e63089c079817506d22fac36e873101ed2e963f984fb223d2dee5218a45148229248018a38930b50bc518491d9486291c38a8a488e6305d41b48beb0dba1cc49bd890d8c1249fa07bcac5157a2acc5678a7720062b2a079c22701e6243490e40f381e61a343e08bbd044e05d42db92c9030615642e991950c82164c26980c300da03da486c0f30d1a1f045de822702ea156472e890d0c121904322800f16f62e94793836b130a147407c927f146a286c53b89ff007a2472793c68d0ab239740c1890d0c821f0408a851d0186336c368814f232a35fc2778f26974b060c2ac8d6102420f540618391035203da5bdc175044e03cc34685591cba24343208609177a1b4c728835f232a3cec8ca87f31afe0e6435d820324fe0c3451a49618fb64f5a486c5591d361672079c1750ab21f141828d4f177a089c5d2920b0b6e03cc946864503ee2434889923c921b0c144a0912b121225845bd890ca51b16cca66520b974a05d42ac87c5060a089c90586090ab21f141828e5d1a9e1a4c91e927f158a2b3c5268a1b24a22c7293fd2f7232e4cfa91ed3e10fe64866261911ea4171564a7a4d95882617aa5d2c1750ab21f141828d4f177a1b4c5d285b70b6603cc6ca94cd0c8a07dc9059113973e0ecc889520b8d661fcc21f911e9b2b012436983052256259c01b89610112243c1e482a71c921f347b44ba58da615643e283051a9e39443e88e5d06d203cc5d2864503ee04942cf840b0d662e7c3f49112974b15642cc859d08260dee03185f2844f05d42ac822705fa238c478422782ea15641bd8a81150a2a243a9920b044e28245d28b571a9e28ea592c2cd04dd114e27c845286f70dec0ba8d9516493586180811b06c2009a592cb25174b1dfc2ac87c122ae060c83b8ba5072a49fc6b051578d1e1f047308e5d006e24244b0890d011600d404480871af21f341a8931e964b482c2ac87c522ae49f45928305225624244868d7916ad482e2db855916ce238c72e8115030641dc2ce8ba524fe36626cac1751b2a089a834c5b320f5089e113877f849e1faa113c1750efe0dec2ac90690f821a3c11385b31cba060c83b8d991ac20e44141864507d541de88f84c72329089e0ba837b20d21a3c2ac8049089e089c3e68e5d03062e942a688eb2432167c2cc8d9903a60a0c4ec42278d1e1f043bf855920ee060c5d2854d243236646b08391044e245c322920b04cd486688f87e928a941de72e803701121f2415350698efe15643e28b670f921f342d980490592089c729806b0e6e4bcc96d8f13099a507c137477f86020d7c4718e1b0efe060c09083d7174a3dd602f83509c37))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x387a9ead4511296263c5378abf15562b0455a85350e2a335c7da952d0f3619ac4e0874f261b078460c438da9220e32664c553281e45042bb931d0baa03a406f8cc90d1a47564838923122142de323817b035217c43de93c509a53ba655f8a9314e242dc50a438da0f6190c319838d1dd24c342ea91d525eb107c93987e327a947562a9940f22824c7407480df28222e7c34687f31b5246e2774c38d0c663a34321907b23f6201c8ea8f0d088246544a080151dd225ca8eac553228215dc2ea80e901be2e7c90c8ba50f5602242f38958871b0e3432491d51d0f3a1c8ff50359b8a40d2743cce915ff2bfca578e86a3ab0e34319864320f6154c81ed40f24e6497c491c39b23f90e361c6892308221a42491c38d207a0ad483d92f50c66190c30485530bb245042bb80c50baa054c0a885770baa47543e0834f124540f69e286909247503c36f925f061e0c441cc82030fe61c4c1648922871b4bd41c68803207a4fde79687eea07b40f497ac6490c8e190c97a83db00c246d400793c2871b40f48ff817b1e1a465420f85530f8a1eac88c838d278a10f4389874705560b6c1148697156a2ae45858ab6a7874f0c489503d8c86191c23c863320f6154c3e29141290a0bcc2ea87ab01d24f1420e85e709862cbc0384fdf9fbe40f28b2c81922c90eae07283aaa4332e7c3f9921917494fbe5148a3118aa2882491d03d27ee248c9f753fb9daa28529fbca6d15523b5450849238aca4fec9fb8923134e285450091fd189a0e9c273860711ca0e9441e53f785d631546738a20a07b2ae481e8a30a7df4ff49ff93ef27f64fdc1088d0ca7ff2ab466b8a70a7fb29b466b8aa8a7df4fec5c093eea7f728a46738a0ea7df4fbc9fbccd7140d4fbe17593510cca199c6598c550a0614cc0f081e712f22bea9f3d4e713d11a7652c92a10d394f8e88091b521a2314c6fd43ab85fa49241d582a107294f860f489f49fbf50e43c98795282a4a048188fdf141d41ee40a907aa7bb07a44f4507da0fa089a9e3c01706a94f16323864900214f065608d6514252ef65de8a42a76b003c0088032964b2c846fd47af8aa61ebc5c649a580260c1c73843cf879e2464592405fa5520f8c02f89a485df09fc17782daa73b037c2bd53998b86154c8bc4bb18b7e2ec283dd07b272f1dfc6c4538fa00e1c3480380690e2141ee83d864722c94e362e190f2a6ef0d94a40534190b227ec5638e551a42292283dd07b10721e0c40586492682003c98f536993ea290c52c8c53151d41ee83d880d07b6362283dd07b2683170c005c00b290941ee16982d920f64c7a992d0af07254c7e2a984a10fde002c857857ca0f72f2c6c44eed8b7e41ea5b8c6d116e12d2e3a48af488972d2c776822300de112a983c8230fa14bce5a89194a5cb0b3c5e552db8b0a28f296cc585152925664ac8396a5832a3c5218b4513e93c9e54c8a4d168a27fa6c6d4a715292e265c48a84994700449044bb58122023c2af94070bd52e263a68a82969f2d3c3e192130e6a131c3f993dd0bdd2d3e3e29199169e274639b87f2818303040bd8b9f171103062f78d8d09e25402006c0c1012a18cc00643898be6060c1c492c10f891abe0ba89d9194505d61af89d081830254060862f001b05d400640c1812a1f1c06080950d5e1714793882717693c9e04a8f27104630e292ac4c309f53c9e357809525b64b6492a80950d5e208c3f5877f0fb21c4c7938abd146a339c50d52d9812a1abc96c92db8b8a208c3f783b3223e14fc83652d9904652a2964c68d01114b06346808a88df11bc21d808a97970c145e552bb9dda10ec04446af812a1f1c35780c0a54b2a3c5368ab5148642dc50846af8d5e41c404a528b855e394a92ec5d304fa506c0444dd1a36a244c60480608d5f02543e38dd1018303043574dd19ba218249458fd124ba49fa94ec5c921e64a3637187d0a4bb4a2c6e89255012a208c3f787eb223e13cc92e4ca386020d7c651805f069d49761d786091fa20c0404a86350c6249742f8837f1d4648ac3ed93c0a517025493ec8230efd49762af85612591495604a9151904644126e8c1750129332666486b309e601c2664c6b7055e1aca579c08d011e37424d8c3691ca105d641187ef0fd60ecc88f84f716a21a1433f93070b9207c204ac175012a190c4d8881b15e6504c3e849b182ea0254321800d0c86205457c877f101e33241ec89b11636146c8a8523d929e264c4e98afa9317251c4c589cb15f5482601c80350b453dd62d98dea9af7046c1b08f751dd520ae1f493988f67540c52b4095812a1ecc9424095905602523decd7b07291ece50c809485eb1ef43d982cd05e946765379377140e2d5c51c51578d1a25ba6f9ce5d024a37ca8a8c559258217ca6b0c82122c12436114820304d50dee2ac85990b3a3e7c1bd4227895e12b427a854a812b243411380951ac24ec21b6c36d1409418e34581c29ac3089c04a800d0c122e9a486c227012a00343048175121a16cc5d88d61174e298c7a1944115653cee52b8a7d13e62f1c5144e45910e08626b0c6dd17d70da45f54c258d321a6c389841f29c91146369836508a1243604a939d012a243400682270c122e9c56789ff192229da486c095001a3a34113860902ea16dc1b48beb21e639444869284980b48f4554490d921a2e9c5598acf14ee14d433581d9180a) (ReplayFast.packedGroup 6 0x2fe5218ab51a461d2c7ee40b1817e099405843078e5a46d4868831d1ad9099632181510aa63dfc2e08447283239b4a1186490c8e47ec5d68b9f100e1f0434692c9179a00dc1aa93e28163154c05f8151088e45047bf85c11f4a17c4321864720f647ec403880301620c1c269868d0f8a12844478cd5278a09943a58c2899ab28bc4918a5c911f28c44918a5e894328b44918a5a860f1d0c44742658aa6111c8a08f7f0b821f0405a94111cda01ac183828906a60b6c1b9825f84ca097c35b40b1817e47ec4038151088e45042a98f7f0b823e94324864701624f1400787ab12b102c60a880bf23f6201c22384a1228203142a98f7f0b82190c1678d59016227e4949813719aa42d26accaaf152a27ec0f48067026e292466ac0f91ac502c60a880bf23f6201c22384a1058e0b3c321855322823dfc2e08fa5018a182483d88a11c3e0c1405887bd06aa0e641b78cd51ab2370c9fa830f167e287266ac447228203142a98f7f0b82335270fc553017e190c0a88f7f0b82111c8a08fa50be212cc8fd8807094209cc45082c7059e031483d90af0fe62efc389836f19aa35643798dc3a1261d2c70f4d5993ee45744f34cd58daa09a4137820300762f5c1888a2513ca040c09c44a19796128257fd4671b8a1d1c6ac88d090930f7c1aa41f38f1e0ffa05fc151017e200c0f945058a0a431a250c5530aee45042e08fa5264907ce25087eb0fde370c1588746817f192432381f3017e4f14a7d40bf82a202fc42482ff2832039422191ff02f201c4468d4671e36408a424c1f30c923a1c2a98151017e128440393df03e6190c7369141263a52e417d83550f8a106c01b483188263a2224ec4e709c2199205fc1f302a2154c424905f11a2107c22193ab23fe15e405f8179093a127c0388643002e41ec41883df069e4a541b9483186de485c90d93690d2e1c4c48e87f30fd60e6415482ad0546201c66a82db04e208a441889e2933b4ecc96048d18026191c2a99141263a134c279888f9b521fca424c1f30c92212457f91fe909305448a08f2f035252ba13ec6e1008e12aa0f9c6490c8e190c30481510aa607cc9e2800f236a4b8c6b6801512821c54741827d27be2cfc868427d883e1924323800f278a05442a987ab22823cbc03690b683e707cc0a88553179a1fcc88f83b308860bcc79741f387b6190c0a8847d20f6154c2b287131b8a267418493df05fa37c41d78baf03e6005c13e82cf030601c41aa80890f8a13642008fcb018a42d48b486991092080c1238cee9093234434b8699086622fc424888f00862f5c7da8fdf15292f5e5208bd713cd3f7e7da8aaf063a27ea7dac74b16161e541488c8e91a32aac4688a911c3f0c74522499d8c8e05444ce8dc309a646540444dc38aa6110c27990530be1267600984391e5d1cce0e6881284430884399417f82fe17ca0a8c99d02a136360ca85ed08ea072c1034d5d8aa636342f643a38a6a4dac7e986c11e2a1afc15c8c1508ba215a1c6c6c515b6347a0a8c38d015a05442a98dcb074526760a8838d125b466c3b7c73721f90e8e2a9922525fe1124a2f87a8871b52440a88553071a47ec3f587ef15e2068c0d485f1200e45021c6c6331d1a41ec32186490c8e18240a886e90aa615943fb85d910060e141c6940f083e1dbc80383a3263a4eec2ea899d14da1a5c612871304061c2496587c1125a4f924ced451181224ec4c08a8d236a2a545478cd7056a14d434b8c251382121c335829908ba21021d1c98f139e29bc5488aab1582018415a83a28edf1aaca8b43a38a6a335c2438fb50cd6116c0f0883f11ce2404303876f1fc50e360a883850c66192432386430c1241ec1d184c7071a1754a428feb133a1a2c72086ab03523ba21c6c15120f6182432186470c9218cc1c283a3099e154c095838d1b86107c803868b1c821cbc35586b50f8a0e6410187ab060635741868a209b87154c8a080df23a90e362b28a2d14b60e3420f892287474eec2ea85650aa64c748a0841f02560e341d18a7312f226dc5338a6b1442293c489839b056a3c841878fff1f12036443188570eaa430a1d1c5650aa64c748a0841f02560e342ec94511812260454691b5152a294c51282b50a6a335c243848f0746428422e883f10b6239c4228607007e13ac76a4d5da8a22de46ae8c09151a2a545298a2518f614d485083bd07364d5a6aed35914910e364c789cf14de2a445558ac1145a296c030853507360ad466b8f21061e06642438f8908b6370a1c2c803100e19242a98d9325de4f143d587c52426357439a870d0be20e143f94151871a45940a84bbd8aa617ac2f6817b177a25441ec8df1261236367d2914099932a4c57a8a7082a352440a88553071a17ac7cf85ed1992168c05c81cb25d22762664d07b0aa60e342f58d8d015a387c97a8cc89dd32e7c03887f3055a1ad270fd007207936361c681510aa617b42f585d302f60604a0387ab177a36341bf87c50fe62e7c3484d8da80e0e3c88f84bf00c24f0c8da4bbd870a261c3f94151a92205422a6c3db10250546048854d0aa60e342f58d7f011a17b483d9141290a48940d080b307b649746f880ef0b56054c0a88bbd243202225dec3db011a024436f8e1f10261d2448c83cf0d7e32d45de8fdf1b1a4a9477487152459387e5378abf15562b0455a87151a1a14d462a93c10406)) (q (ReplayFast.packedGroup 6 0xad41ed876f150a265c4a98aaf152a2b1c5188ab915824b647df8eb70b0e2dbc3c0941d192a03e460a84d313f6215c50b8fe5187e29223b7d3510ede288c517896d124e28a44ea942f145a28ac51290210d823c547ee86bf2182119c2c382e91832422c60a810716111dbe1ba93510fee1dbc541894f155a2adc3d6cfbf213a3adc607476fa6a214143518947151e2ad42c285871616119c23280f915b608a46b18a428d471c54626878118ea4394214838315222a348498cfb2a5a43042968c15118211a21c1cd0d041a1c548728c750f0231341ba901f0b0a161c19888a11f7e04d460a81071132233479c82770e9e0e0a282c97d14fa29e453f8a810e2a339c6868c4d0e9608340ed44d3842644242b3869a867f190c304833f28e911e65398b471571114e9f88a8487eb1fbc81a87ea867f0ad4321860901620cfc3a4880306ea17643f791050732447ca8884d9093e514492f8cc90d8251b435f92b31b922e043c090c1182a226446682770d460e0e37985050d2d0cfe94180b10c86191c304833f0026060c182919509a61ef426c876e867f0fd494183830c860f6c4068e8d016218242ec92c9093e514492f924b258a4f5495990c1067e447c3f4844f24aa0222227c411089d0cfe5c0878118ea3054466889906ea1fcc38980890d2e1a645a38401041a299c539833f17590e0e1c185f124621f1425983db165e190c15a860906020224261911f00e244bc3a38393031a1c4c35b827304064d845bc925f24961a749a8830d06221bcc1d280c5212606ac61f81d91f4e36f480f8afa8707190c32384790162179c0bd87c5070602243f9841d173e114a1face8d0162190c304928307ea027c89784d909f649542f38089060a1ef43b7c39928a2497c925869d256643043b780f90b0e2a4449d898114ce2a548498b0b19f614d46e4845926d64dba3b7ce0b01851a765558a6b18122a3224fcc0514f90fd61ed880d0fd20fd40c18e3487eb0f6c40687e9250602241fa84010e260f6c0588643056a18240bd85f1177e0e4c259827326c22de4a28925f24961bcc8498c3f2562161c2c286a7203e48b45748b0f093e0424785882f074a08246e48200893f15ac06290bf03550fd65cf86de858f1eb4163870a870b30a413540b1a92202c2183c04517b50bbe1ee881284cb011413541519f4226aa058c26501620544183844305de127c1c285531b960fd224fc2ef02a20c1c22180b10c920e141fac0e502a2519c78d905f03ee1eec578438585de05441838443087202c449c946685df0bbc1c28151060e111c20f80b120f6154c2f68dcb27a6417c91f80b3256e3fac3be85a7093e52ac3b742ef8162191c1c28649001e364c3218609060e054483d905f05de111c20f8d010e261fcc04f83990ede0fd424f900485df0e147dc86470c92003c1ef830320f6190c058830702a2111c82f8d93056a182421c841f0dd211f42a982ef06e6479c1a7822901f2005c2f886fb0fe60e649d194590d821a7448786970d361ebc1fa82131876278a487cab9155227d49408c428f5f250c9a886970d360fd410989e31222285a34eca5f0d3a1e343e742ef82a20c1c22380b1070a191c324800f0efa190c82f8fb907be0c0c1998d93056a18240538443083e1ba423e85530aca091c57f8ea3048203e42f882ef0e0e1bec03882db0fe6063416e83990f5e1f3c4878aa9188627d2487d45912864d4434b869b05320fd4106890f0d8208f44498b13105e1c7c7ee8a9487eb28c451483f513c9243e14c8943061e243c4888c43155d244614c871f0eaa3054427889910ae2114820804302763e440d78378921f27ec06c871f1d8d1f3e52b8c4313d11ebe5558c4313ed1dbe1b78d010e261fcc1cc902d05921dba1c2c151060e10e404383848edf1f3c9df830d26d24d7c1098a0318a6278a1c2c553070a17b41838151088610e4223841f016206140bd8ad303461ebc3f987130b4e049c4878d00830b01c43b78184870b190c0a880b1060e10e43248647070a329c736890f08723562487c90712ce00dc48789110f560d541cd8c329ab302249f14d018d2e4da2653c151016210e432386430b822b4c578809f006641f2418c36f04d10c1e41880b102a2154c57781950bda329c9ef942328323fdc8a080c51a020c1c0439224860f06041834d01811a364c0c24ca79062223c0a84aff87be476a418c6490c8e190c058815120f6154ca4291410b820e1498e84cf098e20c4a118af128cd20c6418868b282206a47204831906213bc062827d15fe4edc3e287010df61fcc3f581a9215e0ee4403800f04820bba57fd4b7124628a44f28a1d063a28921c2c3850efd02c605882658c664592058c1511a02111c0588265194e110c9d585530bda17ac97c8afe9a03099405885530bda1ccc9124ca782a2329c22382650162154c2f685eb1afe542c047806b2689329e0a880b1111d1cce8fb8732911f154c6538d5c84cb0544132888f088e508c5decb9f1799223e1328151111e110c21c841f05fa02c42a98bcd0bd64f7c9ec871309a62ef44688d01018a1a5c8b44bbb87b62eea66ad25d22f9223e05882650aa60bf42f683af179a17ac0c09509054a0e3c1ed9407111d2eb63a5893504ee1bca447c553179a17aca0c84f32371128613986f284cb02c42a981510ba617b40bd92c71e5d) (ReplayFast.packedGroup 6 0x97a424c58514a509d65288a7f2a3e288a12fc0b1001a190c12f80b10c12278c13a8a91127626fc4c08a79151a2a4c54a9093161633ec114829d1e7e201c42482fb235e0d34505835919663b8c4f790cd198521265338a911526260449d8693147a4fd4667821f0daa212420f849d08061adc76180a7259121262b680c518ae4dd214ed0c10a6a3bc47e9845d122109d612f89e30d260c2405882b50c1209d4541894f1326274c5638aad157e161c2c28c09218203e4233846510ca291c17d83df239235441a7835515fe4b241ac8229142a029c4ae89f9252603240808fa72a3509d64f1869304be0c2405882b50c12212454289d7132e254c5578ac116de161c2c28c09218203e4232886514920bec1ef834f17b60d5457f835914be08a450b89fb03d23ddc13a80c920220b9441d829c90cb2cfc085810915d2219445d80d70ada127421a484984be1824424893d161b161c07c82b505f60f7c1a7835515fe0d641148b0b161a27dc50990c1198607a408082eb04a217fc6de9367052e3c1249ec643109218249a88b9913c6097c15a8c0f127a1f8c51b83db05fa4a0c3e290e903062eba49ec5850b0e2e64606847d06122aac9a190c1185214b43a78ee30f32284c16e821f0daa0d8c49e4c298b0e04240858b3f203e1614574885b10ca231406b846b211215b2607d01f0b0a161c34e936102163014606cb6f292e2c2a602d0c114de3bc422d896d0e323c12424c25f01621824540874b0d7e119c23289bb126e2c2c114858701f22b6c4248a3a93c7190c058860926a2278c548893b14f22a345498a9521262a3c90d9003218233eca968f150e2a10a4296879508d20ba48e249e381621824321935104be0c2415a864713420a3c5cc85850b0e407c22a80f913c62b1c5568abf156e43045b78eb715ce291c17d83df069e46bc1ac86e10ba2011c1134bdb87b60bf41aa82cf1be12b9e232810b0212546c05287210417082c34c49e38162190c304825f0b0a115415a89a115ce278c5d6c7e314bd278e55c83db05fa0ebc5d78bcd1776060c3899221002a1a6421b820313c52b9e058860904be0c24147858701f216145cc935115ce2ad45b7846516162b6c1148a4310930bec4244ae78162190c304825f06120a3c2c380f90b0a11545cc82b513424d446868c4d0406107c2148ae7165e0bec1ef834f15fe0d6437085d1008e12b2597c7e315a7296c5698a3695cf278c12f4ad396de4b324f1c3db25060bf432380b1075e2ebc62b82f306521fcc0bd80f102a6053c62284a8851f29f45418a85150229fc38a8d0d189a1d2c5858ca919661e5484588bf05d20a3a4d0d351093e4b149ea924b17024acc2c28587218231d45b7922d08ca1c543a58b0b19661e548458adb117b0ba445e496d8a6a116c62a8911a61a19aa19fc46508ce41bc11c8c3f11720294a8c8f3084bf190c19f847d016218242ec87af04be2abc54a8ac714622b043f185850b0e297c1ed928301f2190c54a846508ce02c44a9899713ae2a1415a86090942292456d82f90de21b02250c30112221f1217cc467218230fc08480a515d2080410482db9e162c4c144d13b0cc9097e32184a124b61284058864309364dc42ec8609067e11f43d78b990b0a407c9a88db70c12161c15a825f157e29741cd846708ca2f1c790830f1ae603346b8425f8c12161c07c80b11b161d2c585846708ca1f8c1148adb146e0f7c1a983550f820c0c483843b282201ac144825f05b6200c3f787eb07321c4c15f8fe52931097e12f82f88937126c52844a187b6190c30493510942249c4ea8a2d144a3f7435f86c108ce161c1148adb01f2358c50e44a181621824321935109422a0c5568a93157e3efc2c2858708ce190c5498993129e02c45418375056a1fdc2ec87ba92234b2497283548f77217c42a807f287e06ec2ff89a0894302c4304864326a20f6c94185d9067e11f43d78693056a1eec4888a91127626045469093161633ec86084a122be27bc4b689e30a5a1994569866a92db11541ed840112da022405c8d4b0176044c918839927ea415418686d5008a333410182c893c711a446188cb117620fca8c81e10ad219ac78590cd1819128630490c12506115407c896d13c6128429682390cca19ac3cc936b0bfe0fcc9b7496d8802100c4b649e381f2115423e82b508d2128446188cb047220fc082882e922302c432185d90c120cfc23e87af11421eec304858701f2161422a8b9926a20f6c488874b1616119c2328adb09434a0c25087c52592060c3de8e0d0185128694187c1225610ec20e84b30bce130c88f912f07261c4c25049119f7e18242c38585203e2e649a883db250611f448889e30a5a1d3c6de84610cca2b4e3cc936b07e617fca9749e38b0e03e4488852d0e9e36f4771879903d20fc450989f7066e3f94522491181f2161480f8b99056a24442358401211225b6044856d03060c1457349119186232c41f943f0376459c78547bb816218249a883db0c8624dc53c8a810e962c2c67d84671fba08a42c380f915b6358c51d47af856a134c9bc85059b6e4d442828a83129e264c5568a93156e2afc52e943b1f7e0e6c376c6ed061d14169a885051aee1c546868c4d20621e0487287af1302294c1988d268f5f083480f85870d5a4dc47df87e31e1604d452d8893021208f458544d3a6a2))) (q (q (ReplayFast.packedGroup 6 0x137c60c8b13073a0fda3ddca5f14b23adc58995071ad119261ce8b128c8f505c78946438abe3652089c1130c8e192403093c5001e23bc45b80290e5a190c8da80b11bc218243dd83331ada37ec471801523d23e5c16dd0c107363c84601830f0b0e161406684671ae204341df886f22ce0b6a471c1130c8e192439686470c92018405886470c9237843dd83331ada37ec9e2800f11de00a44ec88e10c8646d430487e31282238c7cb8d5505f62446403835491c71614233839b26763252424cf97170e3a5a3ddc6470c92190c8da93c5001e23bc45b80290c12440442480150b0e161423384650162378488091e91f2e48440858fbf0fee17646b983c5291e1eec8c692e290934f143248647001e02c46f088ef116e190c8da86090b0e04242c2846708ca042c5768b0b128200a48608d731bf62124971868b0e5e44143f9911f10064932424c10908ce11940858aed1d6e2b9c3ab86c0822702c400681128df700b46b8444f8b0a11945b7858715ce219212fca79121a2942089c25f0926097c0588643122221243df87c10d161a3c04488e307be18246c99351014e0ad432381130062113c548893b151a294c54a8a8f21821bec51291af1cde1b841ac85d113de011c6488fc714cd1bee61390a118f9113e12f80b10c862444424868b0d1e02246c987bf0f82238c1ef89b5022618249a880a70c8e3284324858701f20d3c57f83550dc208a437d90c1127a26341ac85d103ee011c7e38e8d089e539457887e902f203840d5493d8062297c52d8a59140a119475b82eb062a094237dc6e10f82161c07c834f0d3a295c68083590ba2011c90541138d161f043df86430c1202c42c28a91151a1b14114835501f2044c05c89ef0be2457c60084ef0df6539451248e38bb21fdc3048643056a097c3748d9326a2248405388e3006224f4548893b151a2a5451e8a8f21820ef44bd833918b64d7c11c86bd053a3c54654934b12d2100c3908b00927b00c42ec87f70c12190c15a825f0dd2364c9a88921014e1df45cc858717b603e4860893d194e119c2328d731492358c0f083c11e4204041fe839913ce0bac81f8a02994f18245229343077a037406181630bce05e457887f30e1a0e641398378927b161c018893d13c7119c2328d73194d24f65608a45145a0ef40858c0d18b5238e2ec87f70c12190c15a825f0dd2364c9a8892125b2161496d8a91127626045468a8f077a25ec19c8c5b0d7e43044ee935f047232a44f148499222212412f893d11c618243219351056a3334018898d152224ec5468cc91529263622a803107be0ccc05893511b260ad45cc85871a02352c233898d1ab228c4a5690a1180635c26acd0c106660ad46b190a11ab1358e5748d71198607a42ff8f0b18320e741ff4d5981f207841e081010cd60ff44f287910f1e3f94a0a498d814e3e24044856d083e263264acc950b0d352e2c380f900620ccc15a8ac1145a0e6c5e390a1061e27dc7c48fe51ae2284c296850b1dc534062c380f900620ccc9a882b5155628a4233839b1e760c3c6018fe51f124db40d88d70999b4d4496c8585152224ec4c08a8d19932894860839b184e42841878203019a31f45478c298e5e4a22424c25f0c86244449e88e30c12364c9a886e9056a1fdc2ec8a57125e25d452d8a531092287c2c390c108ce1eea49ec93d0bb21fdc3048643056a097c3748d9326a224846148953152a2b0452493472a5530a601885d90fee182432182b504be1ba46c9935112421df46148a9112762a3451e90c1077a25ec19b833926be08e435e829d195228940e18a8f25fa1c4c4b44ca994ce24ec1cd830d061e4284a7480a918fa1b545474c2988aa00c42ec87f70c12190c15a825f0dd2364c9a889210efa2e645ed8c2908ce11946b98ca70386290c97e87130d2e107c4c69428994f161c50e8c958736300c18790a11f1235c2614c6092182161c5cc80310efa364c15a8a45077a0cdc084810b181a28b40e18ab525fa3adc389896d185214b4619c50b0f253036018839b22ce3f3c6e4916f1e6d2f6e0188aab1482119c2328d72927b17643fb86090c860ad412f86e91b264d4449092d90b0a4b6c548893b13022a341de897b066e430411c893d144a070c54786bf13c7327c4b4c6990d2e41ac24e91ba927b0ef485091671e6e1d5435f492192ea296c5298a370b0a161c23389689223097c6c9864301620ad4323860914fa29e45408a51121a0f7c48887c10d161a3c650892108be24f453291af1cde1b841ac85d1008e26a2490c58b12421b12488c0b10c120ad43218a791b26294448688e3127a2442471c77d25fa0bec7dc88e3127124f622f8a65137624dc511839b184e0c3c85082031f120294106820514fe282436a87a89223420453c490d937624dc51d9339066e0ce411c810902163e52249c81708d9097e058800d04be190c80d8493122224f40588a7914a62a443bc881723d2513c5128a3d07360ef46018b4113de4bec0228c27066e0bc4486493d9222097c3bc82b50c12205ca27893d129e274c55f8a5d148e161c1de810923ad24f6058860904be244440b91e90936124c23e878926a2362c4cb8d910b0a119c80f8b99056a36d486087e3127a29624cbc7e314ad24f663a878100ba2c4c46f8ae90a7240da249c25f20361de4323881709260b2c0104911a8f2) (ReplayFast.packedGroup 6 0x117442b84d311464322569c5890d7a0cea47fc8ff0ed926865cc9123182a0a6c14b869892ef2d5410e80708f5f185c858403f822622cc01f43159112085a093d01f1732273c55f8ab5145a26841c1403f8226049c0568315089e00fc9bc444f811a02443be868b0e5e38c49988cf91e4a4a0c2f6403f8b02049c18a844f022602b404894d7007e1f8c3d782032876087c9d38a15250652ac1ef82fb05d6095c3e285eb0e924ca47e9803b194213bc2558a708f5f0244089899b1afe4a0c2f5403f8b0200fc80f8b990d26044c05682b5136649cc52e847d0e962c2c67d8b6f1fba08a422a8c0f0b0e03e45698b0d07be52ac058835523921f0418185eb257613bc9848fe50ba2129a227c113015a295c9b895170f523bd45144315807e049c15a81130fee17645cc901f089e1df4a5589e3062a275c5608a5f1492316c3dd8b010b090c560938113089e1df4a558315013a026c7eb89af13661e6c1de8c9e862b176415a803f024e044c056844f0efa52ac3fb89e30dd21ebc597901f17320c5430b861300fe21543dd8a431d6e204c1dd89688f77184c1de8d73000a1eea490c42923790c562ec87f7056a02c42c0803f02261df4a5589e30dd2407c5cc80ad0b0e1614860892108aa11942338d7314864d7475b831515d2306458987210d2e25dc3cd841f1406149463b431583c20404083866b13ce14946128203062a280c1b1804505912cbe80f89cf14b62ad45228eb7077a314c62d833913ee08a408581090f7616144b4852d08b6142c771879914de284c16e804506c609ba4b4cb9912d22ba24f1d01f17322aac4e38a5717b616142c48b6f29191ebe5cc82790f5e278c5978099135626bc5c589b2965f184c30b901f173201fc5748855165e28ac6028a1c965f2ba478f8c27225a541c5218f370472316a4f1d01f0b024d442c289e312411ebe80f8b99138e295c5548a2914822f6c78f83bd0d7e014c3c6948a84f3273c5558a5b148a28b41de8c5b187e3c7c13c87bb181a1612227c12726f202c42c0803f024e407c15a808d0122044c2ec94d716de2cbc4e98aad14ba2adc75b94ef0f5e113c30b8ae9194e52ac2b1891907be333617d834d294a0d52653cb99148e30161de898c889f0c244e9901f17320ad404680910b0e430422780f9148e52ac1ef82fb1fe91ebe2c08b6f203e2e6415a8cc90f5d2cbe01f80b1024e1764a6b8b6f203e0ad43a58b0b1fae4dc46028309165e185c03f888d112e1f8c52c949b0e2a422c6598fb504792cbe3a58fd719f611945cc8587161a2cba602c5810e963f5c72a8b6f203e2e6415a87af0c2e2ba43f18a59225a287a250c2fd075e3352093c12707b6044c2a682d317964b246f88749007e364c1ba82b5012217645cc901f094230147ee8ca713ae2abc51886170c261b0457a8fbf10a21afc539887d0b0603040b78d290146285a653cfd71fba407c5cc8693056a2bd45b788a1181f185c41f8ae9117e54642b4865d26d63c2a602c2b50122273c55f8aab158228b430b86131f7e134c53780c1142632cc77187191fa9134e7d9922e894300fc80f8b99024e0f6c089854d05a62f2c9648df10e92364c15a85870b0a4d4407c84a109a6303c3608c0516022922607ca47187e333c9564c058b0200fc6c983db1732161c2c293511142430408981270a9a1d2404882d31be22f2c964901f01f2128426982b50d82303c58080c1140632cc7718719219a50fc7ea44d3a6a22aac5608a2d148a30fc26944a1a3921282269d0c1157e2e6415a8091180a03045098e211faa3b8a093c03f07b6364c2c080b1056a023404885d91732407c653874912320b4c6f88bcb09a626845b786bf08aa33244508c7d060232d41aa8397024e3a8c0a581470dc2089c916911328d933264e98aad158e2adc5178617225a2ba263ecb99203e26843608af50d7e2dbc45086171992275c63e4cc98c2e407c5cc8fd700fe2ba44468cc9148644b450e4cc99fae160c80f8b9924a2333c654833f145532a6686912d2a0e085a4d0c9cf157e2ad463a89a0994f0f6c64ac113102531f65248ab9146231767df918c93432afc5558ab5145a185c30987811f7e2bea269c581056a268423e84d2807f044c01f88b38ef22c1201fc8b3022602b401f8c5d01622944a8b87a91dea288a62ec0b10935017e7ee8d72807f02c44598a51022602b453e8c7d0c2626ec15a897d0c2e216c4228a81126e1604046809114fe076c3be94ab1476543499c897b18a635cc62d9277007e100462e822908f629940228ae710260b2c02f921504d60d8c39b8e5295cf13bc8f548b3856a02c44be89bb14fa31f4309861700fe22cc54081131b260f6c57381db0162364c54183db15ce2a143a58375056a02443fb8e5514ca1b042a682d317964b240608a0927da494404183d318cd030636a80c083b72a045418a850e9629f44be89bb14fe0a3c6868715206208340ed869698fb31f40588a810b020ad4089825f29561df424d4c7d81622a0408983db15ce2a146c98a830e961afc1ed8ae7150a26ec49b8b0b04522c0451d83011a0e0d52580c46508ce449a573c779102e20424c6ceb712d344e447147bb8c26185c5cc901f2272137c4288ae910ae21f40b687bb066e0a34629893d18290a361ce83f7051a0de249ec85110d2016c2ff856b1eb6035c0fd8c2691c7)) (q (ReplayFast.packedGroup 6 0x30641fb42cb875e0bf41dd8383175e06340f3912303064d9c10f921e85371ebc4e783af05fa0c241ba81130e921d44574885b115a211440983bb22720b2c76c8b9507520a6c8df8ed500810b2e509821f06522d141b189f6824b0ebc17e8a7d150228ec58593ed043e0492147c0bf005a02c41848789051e1a8c27e8b990f12228418482cb1caa1d2c585876f123a290c34c893519661e5484582e919711dbe3a58fd716163f74093ccfb0f5e4944667823b16022ba40938c0e85972e642ec88a1075e0bf44e78a45156a1ebc68682cb04060eec1e28c57175e2ba406281a1030615ac90f8f0b0422284a351cb990bb21e24450803f02261e0c06082ef0e9633ec5858b6f22024b8c7eb8b0116ae333c11d82cb1f1e049e4448ca881831e0c1778060817f044c05f80c1114200b4349803f0c86049a323cc192a361e5c59b46438ba64ba22c8cfd7148a39547ee8b0b0582303c2c381bb11610e0e7eb8b990f5e0f1419fcae903b61c5c76941db9fae2e643ca879322763062093cb990f121e0c1779101001e00440308f9711de39543a58cfb1fba2c2c5b7823b067d03063c480b1126e26ec5408a3b0e9633ec7ee9251161630fc959846714122bb4053915708de030205fc0b103b602c401685d911422fb401f81130b2213f405f83bb024e3f5c1c18ab5148628ac72a8cfb1fba2c2c1e2833f95b60cfa1c1c7890e2a30743ca82e318fa1dba093c2c50e96049a05fc4df017e0b2e26f913906ea343463a82cb20d601e430b8383289516463c4878305de440497180611f2e1ebc3c0874b1f7e00c20edc789150228ec0ed874b1c6d12861f091d9252d125630b8587036219aa227c8571612042433b43fb877a388c353896885973434835871521ca31d426f913900622c4c3a886a715d100c638a952d21ae1e52016c031005a16244c042b3801e004462f429d8e2e1c64457427da272512a0a4c42f16ba15b410180c518ad049662b8329018a0d8c18e89ec807f02c4006829d0122044c45981250efa52ac056844f007e15646ee83bb05aa0b2c0ca827d1582292455c8b41142e0ce407c82070b3a11d424c84950b6a09ac0a4925284fb190c0898091053a22cc092877d295602b4227803f1bba0eec16a82cb032a12842ac80b104fa0acc1fd921509de131c60087b3022602b432386a30ab2164445185b513ce30dca338a1c9147167425880f9022a00ec61789e68f6702c4475937b0bae045410345918ab225ec19c80f9040e167423a85910b6a2844a91946714011a8e2ac80ad14821ecc19c80f9040e16742c884748c8f15645558a45067203e4103859d08ea16442da8a13172a27da321c11301220a7445981250efa52ac056844f007e377416a82cb032a15640588a5704fa0acc1fd921509de131c60086431d36081a321ca3714b61564056845508ea1b141198a050b22167425880f9022a00ec61789e88b2316d424c826f28ce0dba250c559016202b45408a3b14fe2d04504833901f2081c2ce84750b6a125424c826f04d60dbc0a4c203184900fe9418113053a22cc092803f0efa02c4056844f14f22a3454a8a53295628f45478a91077a0cdc13e81491682282c88d82cb05660fec90a83cf14ce14d44ee842f091e2d7435e803b04060e121e7cc0109de2b9c63884a685671df440982d10c8d09f60ca808882930244321847a824b02440468113053a0acc2ac812507be52ac48c8d3d0bd635fc27780ad0292297413e899b259250b4101943a84fb2afca55874907be156405886bf08aa081c2cc80f902363d842eb91af04f905260488113053a0acc2ac812507be52ac2f58d7f09de1d2405680b11b161afc22a82070b3203e408d85d70956011c8d792e6824b0a749bc829d0566044c0568559012204945568a5d157e291c1de8b41142a0cdc19c822901f2081c2ce86430bda11d42da849913f24a4c61b83fd145e0b74135821f19d20222092c29d0566044c09287e314b6128451b41258776204c3f18749015a1564046809114b628dc67d8b5708aa281410385991d3604940a4814b079d153652b83bd1481128667d833908aa1642159c29d007e496a14ec3db02260a744a8830105a633545e583b307623a84044429d8566044c45988a1053a174c2508089283601bc3a2912e89430f6c6ee87490122044c6c985590ba6023435f8455040e166477d812516f61b7c0a4814b16ae0f3c50a8ba32226285a14ec1130942228c01f88b3056622841ed8d93056a02442ec893b137e26045498a25152a28f484986bf27ea3c742a682d317961a8c54792c90182299c29a829d1f6611749b590611eae134a351c715183a54b402c86a30cba2cda159c8a30226128445983db1b2600fc046809115222aac5168ddd0e92246416982cd05660c041aa80f90236457c4fb42b38ab2174c55f8ac1056a02345228f1d117a02245868a6f0a6a1e4c389941b08ae0ec4159821d14252c362388efa917b2b044c789cf12962ad46868c4d0f0254b478a8135182a14b48538fd4914702c408984a111660f6c6c9803f056a02340488937137629f453c8a811506288c54285591bba1d2c2e9891905a61afc3608455040e03e44518333023632d404189ed06e60e6488f81e91892091c6e484d9117a0ffa451c74b0d7e11544be89bb126e0ad40468a3b1df62d5c19c8a65078e) (q (ReplayFast.packedGroup 6 0x2c449b89bb14fa294451d80ad08f62a0462d833924ee08ec11c810904be02943098adb0812107ca9a833e88df0a6c5cc83fb066e017c11d86bd0f761612227d2a127d50fee1de83c50a1d02fe2a680bf13c50e0e5cc89cf1556296c5608a4526aa2ad489c8eb707f60e0c214856908121e5c2308c1887070ce4084883705b621f40b6828c867f29fc1e7842314c90be659291011bf63784007872d00c2005445b802911de44e46298c5b06720a6c3d7823b0212017c49e83fa85df00c401f8113067e0be417791b507ba429440991b515e62d3c043870317950cfe19983d9060242949098d6d098e06042f742ef80620bbc3bd8749005a044c01f83750dd21fdc2ec833f07061cb4880800f00220a6c3d788ef0d8208ec287433f80c22bcc5d58087233241dc6ed42ef822600c417788130f3e3902177c11305de00c419f803f173200b41ba86e90fee176440983bb089e0be470a872d2202003c0088eb7053623bc42a8d2311a61194490444f85de0be4030433f807e044c058833f0ef637841c1caf30ba6021a19fc113007e02c41778de105f3133494842db909e3054419844f0212416a165c3e123b2003c70d427d94ae309c5144147843e1aea05fc23b066d00c605f803f022600c413e8147152a4434588936484fb2b1c8868b1107c247640a5c00f1281051e05f803102260b6c5889379006202fc08982db162209f4058803f12a20f643a4851f0a2a0b2c18083d901622bd43608a73045232d41aa80f929620d740a3814b095e12a435586e085b7044c01f82db05f244341f0947085f3128489f42db92a20f6414ed10d0f0509f655f829d1b1500c619f803124b505060c98c10806302c405f833f29ae0ccc089803f015a164427e9371093600b401889d314ba050413e838310260eec16d82f9142a0ea66598fb11db10be679f83570c850b6e3ab8343193e13642998e5b1e3653fa13ec0bf0162044c199833f015a535c01f859109fa4dc424d803114ba050417d802d011e2adc2b18eb704fa0eec16d86c11fba3adc4e98b9922720a3c60c896907fa1e5c1fb8231252615ac1cc8a15018a49aa147ceb71732185c790943f092a161c4d0828f020e422c58442db93a613f43ab834284fb204c6158ccc8283274c5cc802d145e50ec1cd82db1f7e428410181411336107c23b85ff0cbe42420a0c78926763322018c4fd26e22e640168113015a1e243a58cfb1616030422a82290fc649cc018830902823cfc1c183a910262814a4c83bb24061c5c13e41418f1202c452c949b0ac61c54626952d0406526420f852526fa4b545c384a7076e050407840318fc6287c2ec80b109fa4dc458582290e963f740608fd7173200b43c481130fc63efc939803108de0be41dd850503b61c5c32345058f12185ca1f84950b0e0a3c07c810129320d441ae89e885f31f8c58582290e962e6427e85d90a0a0d5407c82f888df1f04181846e8a0b185c2c380f9176a4e52018c74b0182296438a8031126a185c282449b81620cfc24d4643843e0ea482e45918f121e0ca7e88128753087c719937c8707146c947434392d207846ab8494867f0cfc05f42f9a8b203047ee8fd71f7e076c38b951b182a21dc17c433f8f1200fc08989510f06146c94842cb875e37c45d7817b03064b5c14ac2a1050d0a3e32e90cc824b087c1b18328817f02c405f81251506253c4c989d3155a2a4c5238ac7157e47a45178fbf0536425c52e948f18b631ec55b823b0685049605f8125152a425c9ba4125817e0a541478125132e362c5cc802d0f5e2eb48f487e31366287ca478f1d231a296214ac0bf052a425c5244295807e02fc14e8125114200b472c829b0f5e2e6405882cb0d823f745ab909706ea17644eb8a1715d22b6c57688790672029c1dd82f914620bf41d78df1175e393414a42f99f7e514a165d09713ae0b2c51882fd075e275c1658a3105361ebc5cc8ad30de21bbc08189fb05f208cc35e8adb142e10241b184290652087c55c42f98212040c42b886317321b14232845f0b060294860820101ae53dc43242cb85361ebc5cc8fbf15a61bc41658239066a37f2165cb990d8a160c17c429da12e2b02092c0b1150a425c6c740bf816202fc541894f1326274c5568a93148e2afc3d7829b024a29741de805f18a60cdc6b98e2322720fec002893c8537119c59c412586ea2afc55687f70bb20494093c23b078a0cda092c7af13a6264c28740bf816202fc9ba8125005a265c6c58127051f1f8c51b41278e963f5c5b78fdd161639545cc8126824b24dc4dd897d14fa2a045288a3b0e96017c03e8613121902fe3c480b1007e044c05f893b137e260453c8a8d147a424c5488b5714162c2c11d80c1051e13f40928a2505fa0ebc14d821f18ae0ca4062836313de07a409b80ff15d23c2c2b5429b99f61e24547921b0e2a343460e84291f6a11a4464888c824b1e248498a91151a02c453c80c1199e26044df893b007e044c78e81251e6d0a3e3c182ef236904960d686432369030617487190f2902fe05f828f005a02c45f6812511421a4c18483750fee03043a58af51fba2dbc7eb876f0b2244e414d807926760a740ed429ba2723f5c607829b03c20cfa14dcfa707fa0ba4a2540c181622fb409288a106120dd43c4803f0226273c52280c10f5e13f414d82cb2272076c38b8719115e) (ReplayFast.packedGroup 6 0xb405f817f007e081c5f991cb097e13248dc4207822600b412f80be82ff02fc016811302fe3a3c9548ddc82ff05fc05f802d0226023c2ac8269040e174c77d4207805a044c05f817f04d2081c131811525d109a62ac851f0a2e0e246ee417f817e00b42ac8aef017e00b40898559007e05fc2f5851723964ba20bfc0bf005a044c047803f02fe3a3c1f18ddc82ff02fc047802d0ab2044c0bf826308e60bcc77d42638162175c1bd417f817e00b40bf85b528f505fe08980bf005a2c445bd817f0776098c685820684c7044c12fc5590a2e17aa0e1ca7316862ae20bfc0bf005a044c2ac8ddd0a3617aa08bc339147502fe089803f005a15640ad8d15022600b405f8117015a15640588ddd04c605fc34587a91a361acc222945e82ff00b46ee8749022602fc01f855902b602c412f8123040e11540e1826908fa11c413a932d02fe0d3c1aa83730452091c3638d53156909a6089803f005a02fc6ee8749234615640ad825f0246081c22a80b1038609a435f8ac113c22ad2134c6bf1555097e089802d0ab200fc0ad825f21962e3a12fc0bf022600b46ee8749007e045c2ac815b08aa097c238827504d205fe2ac92e10e0205fc9044275823244d2134c2690d7e4d5492b42698d7e296a12fc25f017d098e37b85ea84bf00b4089803f0ab236340ad41c38d7e2a0205fc02d022600fc2ac815b017e15646cf415b801e328a08bc55923321cdc14083b11b322c1c90440bf805a00fc089829d1bb9017e372856880631d5c71b402d8062017c016868b0e5e390a016c113007e00c4177805f022e1dec40992a9234602c405680bf005a2a345298a95144a53a4548402d805a044c01f811723461ba43fb85d902b62e64089803f022e1dec40983bb09fa468c37485d90386097c13189d7157228c4a568fbf0dda309a131d1a309fa1dec40983bb022e097c5cc85d904c626ac515877b10260eec27e82690e26390c3df8e4684d33adc49a8697068625a4214828f0d81098e7df839b184e4284a45916709be0c3c17180cd1e6e2ba40fe887904c5097e5cc89cf15822ad417c8a2c8387271c5578aa904fa28a410a8f1f00a61c7c34a8cf682b72e6452b89b314be29643d68a1e822f1dec40992a9032a3f8408b87bf15dd045e266877b011e1c447dc8955262e491a05fca510776288c13a825f197e0e6ca45820306ba0c3c1fc82dd04d209c406281d9069601142e6815a80bf00c408982ef00be294c05680bf0d16070a05fc0b100be29e4018811323462a5401f80bf152246d41f088130e920bbc0568a53151a1b0435f822908aa09e49968355069a03e408b93890ba227bc2778c0122be129c51291e506ae282a13cc0b114f2468c54a855f0d1e3544a748a24817f017c1778a530062044c05f868b015a070e0e187a91dea289205fc05f151e044c01882ef151a00fc8da8a3d0162468c54a8a91015a294c0d68a79130226fc49d83bd18b616340ca847b017e299ca7483cf144a09e43df8faa84f34b842b08972817f277421786bd261e0e8a02fc03102260bbc01f805f017e02c434581c3015a1ea4101872f1a361acc21d8279033d097e5288c27144502fe01882ef00be02fc3a48113007e468c12f802d17320ae41dd84a1100a0f847eb8d551bf61cb403092e319320a6c17cceb721423efc60c948a857300c408991a300be097c17780bf015a0ae417c819508f60e0c3a486c10452473c0434383866600fc08980b113b2003c47092e323920d549da801529de17ac573899085f300c4089803f00be0bbc05f874905721cb43608229239e06544b342b9822600fc030819504f21efc6e542799f72021a12fc0b10062044c01f805f05de02fc3a480ad14fa378454083e10d82515c11486bf08aa0654996835501f2045c2e889ed15ba26a205fc113007e02b48d180b11026065425083e108f6018405f84950e5a003c6f093b512162b9ca778912817f17ac3df87111306359a02fc0310226468c17780b1007e02b402f868b0e5e1ea468d86b30876111417c934d28bd017e01881132346097c01f82ef00be00b405687490dd21fdc2ec80bf148226bc5228a49146e4404521829b15ea1b040d68a390d7e115413c83bf126a070415c823129161c8475b8fdd05362e644c691390f2e546c9a58f630ad509e60898031032a29045218eb7035a29244d78b99005a2ba442b89a104f202c450183cf010e443c0bf427985d632cc1ff872103ce2c4a05fcb99017e0fec3d783bd18b6137c89c846f15822ad475b827900fa08d423b838284f32b04597827888ef2e640ed84bb0e423b7a1fdc7af1366296c14d8fdd07f6348a02fc0b10e9224dc4dd897d14a228ec54086bf08ce017a12fc2ef006200fc0898c95032a097c056847b08ee125634587b488ef0bbc08980ad006200fc1f19267035a0eec8d180b1005a11dc52089af148a292451b8a43053653bc75b8a39079e2b9c501803b12d20bac118825488ef17643fb80b105de00c408991a3017e00fc1f1849b173200b40569267096606b40ca83bb0dd244e426f8477066e11bc24a449b8f7e345224ac03f07c606b45608b990bb20e0c11a942b04f102fe05f8aaa88ef295c52d8a5f14b20a6ca778eb71832293c1e78ae7140a00ec204c23304a90cfe330879884bf044c0188c95007e0bbc1f19267096606b40ca83bb2346))))) (q (q (q (ReplayFast.packedGroup 6 0x20ae008800f1c360c0441549818fc2052a2f4c5511cb9150607789c4892b1b5c83f42b1a2ea0ac448d425fa4a2052a080c9c50fba452a01bc447010e022c04480371fd216e44e2857f04be03be3ee91c0806f111c01c8033006e1b342f48739095a12ac3df85c10a8203bc2be403782021efc2238ff70f5600e404580331efe15f42e080370a9612ac35080ef8fe6519c8574037806a021c0458089006600dc036874301de1fcc5e68dd9064a0c849f18267004d040604580870112111c3d58035020201b40378743092a1ae436a80611d2e088c5e6890712f61fcc4b5831f004d040604580870112111c7fb91b5002a1cb401c88ef006622dc2a58ef9095616fc2e086d521a201842308e97138a13446ba916316d2119407e810101462c2c0a5872f0d722e94a7849738b723dfa4b4c4b90bc1259e03582811e2525062ac9208914b196c237800f002200e445292ed00192296008800f121600b48e09101079218244a0896f257e20046bc802d238218243ed814b22423adc1e488011c464304008800f11de22dc01482790e522f347cb9167182a2c4c7848891114a1a5c34c908b19ce08fc17683310ece310479c49418022003c880865b08de00b48e083c90bb223bc45b86090aca25042d590d103d2330c1fe83f91f4e066c30382931f1925060169485005e25024aac02d238244041e487db257e20040a587491c6217924a0d1c10022003c485841f0d2e1a6c3ef8713120e080c88093b5002223840078bcd1f2e084c484826b05ba0f24627493d988249946ff83fe92430f2419c880101f2182470986be923b0bec7c1490d8f823d34924858f072a1ef437e8e2a91d743dc2bc48d39a622a62464c35f1ca122f64e1802d13bd22ce30a860b149a00b451f48b18fba2932456c535114707a4336488d8b763faa324c39f0c91219652089f318a6295a424cdd5151120de7a19383264d1eee7318a8a8f6b0f2451f46c7a7060cda351c8270b5e1f42343c6390cfd17363728bcf011e3a1224bc5510b3e1a8c2cc40f7a22203dc5f585a9170a1f5c1af86ed0d0e1b1c08a8b6308e620545ac8823092e19540e783e7088610e42e68797a23e16441c845cd96b218242e68114892f182408a8443104620542d485511fd61bbc3228fa51e1a125c2e6cba7159e2acc51a8a631e861732380ca5f1786296a1a4c3491481125e5b3911f092e1ef41f546c781ee2fac2d487d706be045421c93151b351a8e0e986a2869328744f38fb7146d04665268c7b14c504562d486570d8e1b9207bc6ed0d0e16a42a886d30dba0d248fa80f702361b942bb40f78b52154407b91111b3603a406f8071087a397207bc815104616a42a887970b3e166408a81190c121c0493f80f68f674f5c19c470180d62bc438087ad813e5212380c06b1d3e195428c91f90e011e5e037903322211dbe3ed87dd15411c0e75786f08e0315444d28e5c8de33af45314349a2221b7437286c706921bb436e87cb0dca048417d8d9b01da1bc478d86f7a62201c2378c2fb087a386a1a4c6dd0dca1b4c36381210692462c819806d01de366a1a4c5510b521b4c36e90070dde1b9436381230dda1f2c41188150d0e1954048857902420124077806d00d6464c17b8e5304ce0d243e246ef9f5a3faa372c5a90aa21b92376c5a90aa23bb43ea938d06be195c36386e5a0962d62363c5a90aa21a8c04781d3179e462a351ce850af11a1e36c88211e0d195e2a885768ca3170c2ab939c8c8f1c7c70b4643949a340c56246339a622b122f4c739240917361cd8c37244e036c4ff4591860a1eaa2c6c2030625158e22c845d15d5143e3df8fc883cb17e40f24507880611a2148c6990f2a422c1488249237514165728a9a897f1f7455144bba13603ac78d84430afd12be40a84a78fba2b3a250d4bd0ad9126e2b68a88892b01c45cf8dcc88ef1f043e1841c88df1944016865688c300b401743278bea182c19342df85be0efc80743278ad235d4332841f064d0fee101869a87c71454290868682c303b41b385c3207205821e7c65b07472a641c4ceab18110e0e41187ea86f700341b28369154e0dec9838ab286f728d44ff908515110d2e2cb91870b8a16cc0068a8915662a646568aa686870bf4195905101da0abc03842f9826a15b2177c23f1126225c417807f0c2611842c242b98d161cbc15c851f0f0a3e7c99e42b98d160ace7cf8708853b167c147c0bb006909f63bd847484bf45d448d81a9173d093e2ba81a11f4a2bc4a72419f904a440a0bfd4211589044e0d981b1067102c693c8ace815b2a24a608abc805b05fc0168633022626e40bf8113005a18cc8d1825f101e09f413c86e9005a18cc0588d5504be203c1dd824f015a09f46fd8de11f2e0f8c9da839b180654c40cf8ed907ee080c74b82dd06ba09c213ec02d0a0e17a4933424f849e1e7c3f8427980224a5a13ac9d911c22122134c77d2955098e1ec880e829700440a5417f8226098c0bf802d0c6609a458b8673056509a6016850704d2425c3c14269805a18cc40785070a362d4c9234263805a18cc40781cd24ce2d44a1b40539e3a014a12fc02d0c66141c16c880e840f4b44714417f82fe00b431988b3162d05fe089802d0c660f6c4074113903200b205fd1251f7e3adc14d87af15f500fe3bc944e805b02c400680bf005a15640898e470226) (ReplayFast.packedGroup 6 0xcc45b802913b20cdc19c8e11015204b4868806102ae08e41b18f9722ce173a1d6c56b018a0044007838d11de22dc0148197075a0cdc19c81bd0152018411d82390b9f3d6c2848b6c8b3746d4080872c875b0e640c291c1071a00441d282931f2e34e41fe926b21a207a48ba872c871b06148e0859b236a0eec008800f007227648c4872d075a0e344b790f7172e2d8c0ad90d1122618240f48bd90897425c13c438d830a47041d68d6d0b3646d41dd9189005a0e34008800f0e5a271445b80291e3a17d422583ef07da199c3368609127a443413c444b830a470401689c5075a166c8da83bb23120e3439685f50ad2107c2b58011001e23bc014830d00be080c971844b0b9e1ae434589808b9f2e7c3a2872f0766380a225c185238200b44e285f50022003c3e087c30d721adc0ad87390daa18242258014875b0eec12389d9002223840078907164a0d4c13a835506ba0e6c1d6459b877606148e0802d048e166c1c6827516490e367cb8011001e0e3449c8bcc8b3706148e08011001e00b44e28581077623bc45b859b120e35b43f0814b00c21dfc40c872d08de35d43058b011ba5166e008800f077627644708b2107360d4c1aa835d075b1eac907438d8022003c7cb8d3912b2061c03583ad1c0506160078011030a00541c6896b13b21f6c0a580610ea615043ef86090fba241c481912b0b3638b49b991988b371fdc1f480610ea61504304879f0fe62bc439b9258830b06142cd872c871b06143968061071a09e42cdc011001e1f7c8388906871b0f24008800f11de00a43a9854106721f740de86bf0d8214242c1823b10c106162cd87fb01de173c19b8333001e00443ee8903071a35e413c901b00c2255435e88a50b0a06122e7c7db0296003c00887dd1206166c3fd80ef0fee0e3495f874912d644ac030802f0ea609e43948e1b06ba43440f483fd012619aa2cdc38d0a831fdc4ec801111c2003c95f880107760f244b5912b06a90e36008800f0c12185430791b5120615640ad4185928246d2080c011001e00e44ec85ad0b3604042d040f596d2117c1c640ef81ea4704077872d0022003c3ed87df029649f448340f581de1cb401689c5030a16ec2e485c521a203d4008800f12de244c3f0814b092a368448544958e5e0e0a07ac0ef0e5a06142e289130b92434407a91b513b23e5c39886a322010616077872d103a00440078185121212547cb83650fa91256008800f00662764184849521a20da49c681a4892b03d48da87d50fa20d7c36e91010d46244a0c2c02d138a003c0088185049735b44a6418580c203bc396881d04660cdc1dd8cb681df0614489865b01de00440078039006615041138495005a2714008800f030a244c2df896f0bea172c86880f5236a182c4ec88e1167e092a2a0c18512261b7474b849501ea196c2378815101e0eec007801101de005463387ee8497301c125449581ea470432d846f0022003c3ee87db0fbe240c0a58907125a0032125c96b16c23e5a0c2c0f5236a003c00880ef002a01840c28bc52381061603080f5236a00b412540f581ea16bc39685b721a216cc4898011001e17a44b780ef002a003459388ac81eb0044007803913b2238472e85a10f86061431c872d092a03d44b5882d1ada2d846bd83bb120e50047cb4495830a20543ea40f5830a2054008800f007227642d081850c721cb472e8559138a17a44b785f501ea43cc1b290d1180e3e5a07ac3330022003c01c89d90b42061431c80ef002a39742ac85e90f8600cc74b82eb092a3e5c1b580f50a82056207ac0f503521fba2a0c1d903ea441c5c583fd034e421c4834495801e004401c89d90b42061431c872d1cba15644e285e912de17d43048ce119864342225ccd712250616008800f1cba15642a040ef8022003c07785e90c3d03be008800f007200cc2e78913092a1b5c237844b0b7e12b422180ef1206154c9538553001e2e342bc81a1030903be22585cf122645fc077444b889644048da8011001e00e401985cf1226125439688270b9643444a291c1005a45b44e248278b9e244c36b800d19ea150230fc5cf12261b5c008800f007200cc24a89d90b6600342d08cf50ca9173e41391c10c3e173a413c5cf08964404008800f103617a403091b508be2134868938d190e3a5a2e7c011001e173c03086d91d2e112c880897b1432241a2e7c011001e173c40d91c10fba20e22e7c011001e20ac00689c5131a4704413847d0b021f94483907129da173c3e8498d801a45ea415c011001e20ac41cc00d120520ae008800f17a6242c4b7842f1056306c396482b8022003c74b9071120e20ac8e18f96905700440078bd31d62242a413cad523691a8e69080608897112c3518827105641c4008800f13b223841f487ab06a920ae008800f005a265a351c00f0022112c2f4846f0d462c0c016881b234a46040a546a38896470430fc821107245ea2f4c5a90bd1112e410899b10560d7c30f91b5001a3614008800f12de3a5c4ec88e116c23e5c01c891318264b8c36586a308961954a02461f9336263486889d911c22d847cb858123820044007896f001a271430f8c07001a2714008800f12de00e401985f50e5a374424ac5c50929266e008800f005a206c4cbd1a5132325344e2498d86c220ac016881b2a3a2d6c4e280611e82244c3968d312369)) (q (ReplayFast.packedGroup 6 0x2d643048e3c82a70ebc3f782fd075e0d9c19580e72216003406e806106520a8440a8153034a02341438af102ea1a3c038808f1042131466f41a585fa061c3de83eb19fd05d60458089010e03ba030c2fd075e01820adc5351959054e17e83af06ce0cac07383292216003406e815b0542054ca248175207e0a1a0adc2fd075e37c41ca83d7030d054e17e83af06ce0cac0738bbc82970bf41d783290656392ca2480ed00c3451c6f8403985fa0ebc1b2931106560d0c07280ed0e6a41d40c3808d039a0a1c6f840379d4a089a019c7e513d100be31c8206805329b438a8a708023381c53f400f80c200cc8e0800f0ffa004401985412381004600780330ff64702007c011001e00dc4b580ef005200cc8e089d911c21f6c0a587dd0fbe240c483912b005e46d42ac8355004e056c72e860910021d243a982790e520e2c5e684c70bce0dcc88f839502aa054c1409386805f00cc8e0802f18121fe457a402f8022003c2c08033238200dc3ef890722561f7448187db029625ac4ec88e1122600bc396846f0c2a20043a9827906aa1ca43cf87f2805f00cc077800f002247043ee8903005e1f7c48380290fb6052c01c8729104a15143f883b105e900e6008800f006647040148e97002a1d4c1d4403780523a5c0198d5f238100ce008800f0066242c01689c500523a5c01b8f9704260c343f289071ada08cc19b83ed04a100de01689c5006e397c4c04037807200dc48d872c806f0bec01489d9004e0d6486888e106aa0eec01b82791a12322a01cc0291d2e003c008910112f62f34483403780523a5c4ec88e105f60d5401383bb06b22e548684033805a27140148e970022003c019896f006e35b411980390e5a17d42b580c5034a0ebc62b820304a20bac68b8278834b0044007803312de00b44e2802900721cb42fa8569083e1f840a5872f0d16040435c84d1030b01bc11141018e5e1a2c7e14039806e35b4008800f00523a5c40c90710efe097c00a40378022003c0168990806700a474b8011001e00cc4bd8907006e3b6c0a59251089500de008800f00523a5c019803712261eac01689c51032205c39680151a62494487b8be1029500ce008800f006e244c3d5802d138a2764470896b1ada0d5448380331032201c3968d31236a43dc85540339db61f8c0a5402980c206148e08011001e00b44e280330052092a019c0330022003c080896f071a06148e0803913b246d487b8b9316c642ac5cb872d1226182486881e9186e2f64225890680530e3419b823904760ce40c291c10022003c01492e3005a271447788b7187e04240528d750fc21cb40a588191db500ce008800f00524b8c03081a522023e5c10f810112de06148e087ab006e3a6458c89130f8a434401986cf0d4200543f58d21103246d439690ab03d20eb2019c1a5220200a49718f97043e0044007810112de0e340c291c100662764470826d04d60d8c16e90d107fa07a43968b93168a46d20d2c24704e900a63498011001e04044b7838d030a470401689c5048e23bc01988b7005223843d581a5002a166c18485cf0fde1fcc8ba87130e5a4a2c155826705ee182c8b18d750bd243441ae9101066e44a461f810921162c0417745e9871a06148e0802d138a00440078c3722da35b448342f78022003c080896f030a4704077803913b223848da90f716c648245cb891124e10aae15582f68b9f06148e08011001e166c18481a5002a04044b78693071a23bc01988b713b223841cc902d1bb20c3c1fb83f9061a09ac06282e3041a173c8688e4920ae04b40ee872d172646d42c480a500c1173e0ec8011001e03bc080896f13b20c1c36f459b801e00440c291c1005a27147cb859b075e25322cdc1a51f2e166c0078011002a06148e0810112de1eac349838d005a091c47788b70fe645d43898e5f0e5a052c7158dc50e8e343489984d90406241c58c937d21a244040f4906b066e0fe4845839f2375166e0078011034a00540c291c1020225bc3d58693005a2714037806b0562086c1da9467030e1cb458c937d0e26397c86891011d0641d40f4916d083e4f8c87b8ff72412244c1d6c60917b106960c291c10022003c01689c5212e2532080c185238200b44e281a50bea1cb440c81011f2e35544c04101875a06148e0802d138a06942fa872d0bfa17ec1c682470022003c47788b700520cdc19c9167109e222c2cd83110ada07ec10c8135085e042448981012369166e0c291c1005a27140d285fd0022003c45b88ef0bf60e341d691671626220c19c85f50e5a20640698bb918690eb60c291c1005a2714008800f049506960c291c1005a2714008800f0496004400781a5120e06148e0802d0fca27120d2c011034a34e47cb83ad001e15ac06285690b9e242c2178913075e49ac8688b3f1986166a2e7cf97043e315a0d2c3ad030a470401689c50aca0e34008800f11de00cc45b802913b20c243f0814b0b9e018400a856b166e15a460380d5083e434419b9167047608e48eb91b5219e4b8c397868b0d661ae436a82611226069466b85b10e59173e40b8771005a1ca44068bfb19160df481d43ad830a47041c682470022003c01989d9075a25ac6b6890704ea0e6c601856b21a203141ae909f02ad0eb6008800f030a470401689c5129a0eb41c683f707f206d42b5819103b20314008800f11de) (q (ReplayFast.packedGroup 6 0x2a9a505d069102a04624f1c9e315592826396808693c727e45509085145d27864fb8a9f1556421451641d182e638bc1c881d10b41277652a8a5113d2421450f49d990423a424e7c7e514a127363f28a3693730d6c5294145828a0d4a4d4c7df262526863ee8abc93371f9454f467383aa4a12010c673004200fc103499987862952061c0c3010d208662c8821209a266474a4349869229324ccc821209a316439481d5805a265a010c0211212443208ec80d03aa202a01ac11d0069265e8c08db914b92646175878927dd26360368c2c8e771b3439d49818fb628524bec3bf07820e748d9497986c650c2326c3b70c9925be4de89b51b2e003a4b5ca251d6a18540168a34844f20547944037806e089c2cc85a1011e3d524aaca5713d222b4527494d887e1ae24a4c97b153d250617f808692730eec5ca492da2ea0edc5cf891a922f039c1ac832a81c3038404349098c7a2422489c815101e20348fb89118a4211ba486ca65001a29ec22987db151220544f68a7d03d22a1449b89bb12fa22b433585f90bee184430687eb18321c4c3ca490b8d161794a7849098c7e003a182c305010d241e1ae91cc8d531aa42be49038d161acc35a94f112fe23c6713851b0e151dce3b98775001d23be6a18faa91c3213c7a490ce91a3034c390856d01a6083c34a8cb10626066c86748b78eaa51743c948a5905e109c58942658db60992426c2fd072920e6385851b0e1d15762ae855b010d20c60ea800e905b0f548a9482b8b860d9c075815c8f572acc08c8a77158a1eac1e7c00d079d209e2fa8aa68f572a6408c8a77158a2b3c55985350b861eaca4283a28f572b1422f841f090d1d169d284f11dd2401a08cc6dd0e8a2a242df87d70f561d145449187149a1b742df80f7153201941b489ff0206046441394851fd6110c21c8fa5168a0eec3cb482795662a648b68aa68e8b1eac3a247cd8b7e1e7a3d5c7ab17622a223d5c03914c615943cfc00d1d7d1d162b2800d0dba019406d8aa7156617d496e406590460192148d09d0e420a42398c6d90da61f246aa8731157229b455a8e55156d1cc62c085bb001a00e4398928512361c4c5a392b48e6329a401c87e5149d1cb61828c0a8dff3cac1c846f99a22289a357c395071e07341f546a384ce2a7a350c8b1147d1a763ec90f50d3a0da435089b712f243049a9864f14d91a866eb8b432475193e806856b0e26349402f464d9b8a1fb230fc3dd07b6003a2f4c64d001d179e55185d38fc22b1a2e7ca3113ca28a44568a208b372acc4568ace8b1f1f6c55045618fba27fa2afc7dd158915062dd91ad0af23de4071c0e3010d13ce2ab8555010d112e0e281aa87cf29ac3078a76875b43944a343ab8ac2157c043408b947e17d45204089953a2a846868aa2810f021c0458089001d0ea62bf857d0aa217521c6ca1d190e28021c5c5870b0a043403d846a86b71f7c3f28a99005a2a2a132c26510610d2e6f6881285ef0d6477542f59b521132177c20d0006083c18681971f1507260228efd023633440e489cc855f1b5480942a1801e18f44dc42758b5e4c1a137c9b5137a4624103c3e1001d054e80a8a0c816754a454240a1a5522034290880e80730ebc17e8c39104620544108039002609d405081530aae0394059832b12920d6c00487cb0f9a01bc2bd83ab089a05f483e809107d5054e13a803902a6081c86a80e104de0a1e5788bcc84eb0ebc13a8e4104dd09d601c8177177909be17e83af072a4e4c1528bcc840f0bf41d7894902eb01bc46840b3814200e42ae80b31872205441182fd075e039467885a901ee0f9c9d0944907d60e5404880b9233d03c61ad832a816700e40098c39102a00342a985d3232a50644788f0c814300e417e83af175e02cc634894880c327e459f8a46807330e441088151046054c17e83af179a00e4006820704de0ca419580f121aa01b46e2839519fe1bf437c86ff289205d413a83d70d5e353c2ad84150142193c29182290a4a153c030834b178212fa13ac00d0f8a156c87d8eab0a0a4abc13a82798fba28fa13ac9450fba27c2137cc39040e00e40068bcd10422054411815305fa0ebc1b2835b00121f2c3e6824b065e4cbc86a806d00d633fc48683bb0f8a05d42ad840f212a4f3c13789f7152229144a28aaa84df3aac133c8010fba1d4c551424b855e0892103cbcd0e5e00e40068c39102a052e3b7908d154d018656287dd153d00e65e68c39075e00e45cf874301da0d0c62b87cd0d6215fa01cc061179a0bf41d782070496099c01c807101da252201ccc3902a613e427b94850072011c0a587cb0961099e61c8bcd0e26208440a882302a6099c3a384f92222521401c8eab02961f2c5e88fd1246a4bdc98c919d26822ff2133caf10e6a03b44cc425f81da2bc2125cc391042245c0a982fd075e1f343e485bf06520d0c02494490e6a0a1c167826e840f30e40308bcd1042205441182fd075e37c41ca83bb039a081c195834321be1cd427984f90aa617ac88894850c1216fc91b422393ee2b045558c9114dd081e17e8395039a0d6c00487cb0f9a0fac0488c45034a15542a8855322e2437c7b7857e834b15dc2bc84f90b1d01865e68c3910422054411815305fa0ebc037806b0e6e0a943a29377068637c41ca8061008e0d6c3e587cd0302018c2a9948507d61f148c9809120fa) (ReplayFast.packedGroup 6 0x21a06fc0df010d037606e80868307060c04340b5816a021a05bc0b7010d061e1818086817b02f404340a7814e021a009c013030d062e009818a83ab0f640ea4ae78aba167a570c5f5270917ee2fd842b0ad12b762fd84e10ad12b6e048808d08de09a2569c0e9088e15fa4f1c04515c1243631090b091671f7c52a4015802a27ea376c6ed143920ae75385988e8b4d0c9ae85871812040c4f542a1936a0f841504683903a19441ee83db0541194640e880f101a1df4484417982f2021a2c6c30517c1155e3f986bb097f0e642c641618b02196c305816124710f461e88e23100112be460846a838b1f040134015802a22cc53981c50b9216dc0068ac1155e2a546988aa2865b3b6c03041c5802a003455184a7002a0034459881521e6243456940158b86071400a8aa30aa64e04196809f15e20182196c5c3002a2a8c2a99381005a07144598feb00c22bc406f8e610e89005600a85c30fba2b3c0a6c8150fa100562e187dd159e005440a90f2802b1f7456781c5097e29244598a170dc600545578ac1046629cc19d80f90dca34c454a4015903a071422084490b861f54459832d029a15e42ab8014865b1a0c344863d0a9107160e284bf0b8622cc5248a17158208cc83283371eba2054882928c85ff0e6496f41c58b8643cc2e19485095d05860168aa2825303ac1b385c31cce058467e882b038a19445c8812921de0bfc2249099259e0cb2328c82b06ce170c67e81c50ca247b409444bf95aa278c2e18acf290a12fa56ac8151d9928ce07592ca93c7170c1b087d71d9a205456787dd154623543f4809e93b31f9452f48b391662054a6588b3102a2b3c25f85cb001a521446a8443223d22ce3ec8ecb11664192257c4af1545264e03c807b0ed523562e180611fd603a496f48b38efe01823d5c5c30fa91cb60f3866a8ddb0f2451a45e7948222cc51e45978b3a428c0ac43e380da3714a3342f383520ab419283b880c301840169285104200342b282f3104622841f185a90b7e165c3ed8acf17ea543c5624597958e2b2c5498ee125ee18547cc43e380c200b4942803905e6208c0068553104215dc7f5841f23fe03140bd818303023e940fa83e30bce03dc3d587db158e2a4c55f8bc514e238042cb81288bcf34642f38ab7221228522f3cd190fb6286c5678abd0e2a3c421f1c449173e44ba179c00d00161fbc2e1911f25e64c7a131c3dd001d07c640a88d480c3052c4cb8815220a098c0a58abf1042265c40a80b9148e00e451785e7156e244c50a806107061a746e282f313f20eec1ee83db03e2003c8e883e30b5e2d14549406184c6052c55f8821132e205405c8a470dda2a0c550803900c22a4c87a89e28ddb265c01c8a2f02962a8441085e7102a1cb44509105156e244c50a938d0dda3bb4549860b1d25244e175823315b51cb64cb8039145e052c40a89d922a20e0c9c68ab70e26339c50a4263932e052c3f08821102a02e451f8a9f0bce2b548828a9d0e5a22848018a6920d21f641318a8a8e5b208440a80b9147e0e0c34e8dc513e21cb440791890c122cfc545472d93e220541dd83dd07b607c400791d107c62d14327c5af15150bce4cb88210296205455f82f3101e2034290874923ee003c1698087220a1fbc6e2911f030e2d4427c839716ca11da179c2f31042265c0a588150172179c5508a9f147e1d2c48942f3932e052c40a82f3104202e43f08abf148e2a0c519910519962adc3968a930c9e1d240308af514e21b74032469d81b64a72030c7e1132e00e4517814b102a22842fa860b0d3a0182327c99700721f8451789d31326052c40a8af9101a18241ed8909114217d4860864e9467265c01c8a2f1042179c50a823305d628cc55b8adb84260942519c9971466052a179c557220a0bca489c7e1153e244c5ab8a0c9227265c3f08a9f029620548828ccb0e5a2a2c57a8a690dba1f64032826393e2244c1dd8b4481730c041ec8263101a14848fb87831ff20b4c0418397076602e40c34ad58fc249445064ad39042179a504ca9f141a28fc4f0c7b5168126360568568921b1f4476d86e2921718e440548499092071e0e3868287030e044ff48498d0626340f848279c9227c232ac64b18d516463bd877d001d11465548aad0e2a2aba15cc827151102ee05988210d161cbc13a80bb001a0ae476d88150f92208c18bc4510aba0c5a228c72f0d163e7c08090490e110c5e2cc859f03a639f432a85190e110ae613a868b1042355440a87c9057215745f08d510b32167c17f90e6817715445f0911108821b9405d8bb684eb1cbc05987a904ea11442d485510fae2f8418b93b70b223fac48144518d161cbc35987a91a364ae401c8fc084eb1a2c22840b38da62fac424868d04ea02cc228c72f0f521acc21f840d121509d62ad80131eea16cc238835f0b32167c0e98df28167212434680f7104200343698beb04ea012422889e1141202cc4868a8294131b4c5f580f704ea208400688490d1a012422889e313c2282456a8ad30fc227c256aca270bea173a569d08501a62a8c534856d0e9614d420f8c170d6527864f08a8088a31b4c2288365123928663f08abe941303dc00686d304ea1412424c6d3109203dc0068a091a36265a504c0f714160034757484981ee00343698beb04ea28243459105102a212407b800d0072278c40a87e10ede)))) (q (q (ReplayFast.packedGroup 6 0x2054154805301ee014c1548eed149e28dc0ad8a5b14a64b4c68f42a989c22084502819500a6296c52f82a9149e1b8c40a87d11e0e170c5298e8113d10aa602985bf055227a41b68ecd17d2113a1b6c81503290aa60ca8815140a04ac52f82eb0cb61fbc1cc87ce832b2084531805314b6296452f8753164a29542a981950552294c07b9111162e107c98142a994b61d4c0ca805300c236244118a57178a293c2df9187290a3fac502843901c60bac06f92df13d20e64621419580a636244118a5714b628dc1b682a901ee27a44a28a5280a700340298194827f172c2d989e914a607a45d44053894604fc50f800d0046295c410805313b904fe528800d14aa128c0118a570bea208452f88151c1204fc50289e903d20bac1fe8bf10ccd128e0068a5514a2296452784a30bea13860118a5689472d0c52842f98b861f5a0adc02314ae0aa452a836914be0be440a80db21ea1eac5278a5302b629421c5ca4f070734c452942f994c63abc154c00d05f2170c6a3836900c22354a428feb27762bc417983b9013e0aa43d48271008a401a17cd399001909be006882114be296c0ca881501e63b6c52e874b29c61faa113ceaf03db01843978553165a02560c38be080a7297c32d8a5b012a014c0caceaf14c5014e40a8ecb146e089c52c87d912262812017c6db1b55008e339802314c600bc48d4023805e3abc1c18a6100a6209412787f3032a287c011906314b1008e757802f070629840298825049e1fcc0ca8a1f28ce131c52880230ad2107c21784fb0a7e293a0cac3091b522482029c7eb005f00bc5818a631d5e014c53088231b120032029c02f1606298c757872f14b21ca439a8713049e294401184a3143e3c6c17d8699165615aa017caf1031a1cbc52c87290e26196c0ca8a6104de206402983bb05f2294401781ec85f30654530872f14b21ca432d871315e2063413788190d32355450f8697136625d401186ac84df297c34b8699146e26cc4ba8a63106e093c5978d3f20d629440de822b08623202029c7130e5e29640ca8a61146e1ca452f86970d322bc40c689b312ea355450f821500a6298c7148a5b14a622dc61f8c8109c21e4c3a4826e80a724bc4d989750cb61f74127805314a10656578818d0e5e1ca439a871310461fbc0d481a7032a19445318eaf111a00320cac3bb07ca4aa41378195101234b4529426f92361c4c3978af1031a202c4068639077607b65298195960628dc52c87ef0732355450f892f136625d432d8699042a30fc5a2833907f204240f588a5110500be5c187ef0fd606a45784023925e26cc4ba865b0aca2704380838b14a6107c2178567149e008c50f802f13d20afc66c819b052e0be43d887dd0bba298c057881904de03ec51b402f832a3abc53188190c7200bc4de81ed1bf5065650f802d0c5e0654531438b925e26cc32d838b16ba4c3c34b871305321ec43ee891b14c50e2e3808a530aca1a4c1c58a1f1aaa20645318eaf273e3004011438ba1f22064531838b03291c0649789b312ea196c380930f0ada1a6c34b82990f6230543ee85db14c616147c48b21143e0834584846514b51c0620f842f0ace008c3808a1e8047293c49789b30cb635548e1881914be298c75787dd0046063457890d880471ec4302872105d223943cd879511ba008a380c701061e1f741cc917514c51c0678e892f1366196c52a802d250a2ce452c859509461ec410a91170d35128e0169285167229645318f1d136625d42b58b370ad2017c09a83990d321c4c3f883ab0716527425141958fee4a1475787df167229640ca85ad0b62293c6d089e8832b1fdc9428eaf0ab217b40ca93910e01278e0c387c48e033abc2ac87df0b42115438088251b8124863ef84a314a119e63a9892089473abc3ef9467143e1fdc9428b3914b2209452f8f1d213a196c49789b312ea1f74029871f09461ec464e805e87171f7c4128a5f1e3a427432d892f136625d43ee8eaf0c1219e43178671165e294c51b858700a603e438f84a30f623e240698b4313d20e2c52789e314092ce63458c2911df37a4720424f8fbe1fdc9428eaf0aa62ce452b88ef0fe61fac1278b4f0d1630a4224945f05e62d4e3388578969f1fcc1cc87eb165a154c5a785531cca15e4338949c969f031498e830f098e519c50f424f8aa64504a4291d30b7a19ec12785ec91df154c389872f0e6e2bc452c88ef0d2e107c8a09485244a06a433887ee96733abc3ef87f7250a1f1c32d8b392282318457881a9269d2ce694287c7083e3184389872f24c12cbe52b87f7250a2cec1998ba6964f25041974b258fba298a590c02d14aa15a46aa85f51032295a58cc55d192e2bcc1208f0e962f528c0304b0d847a1b12583c1970add07261ae85b5039123860668310871740641098ce716ba1a6c39086470852238443688c107152c0e40c82a1136a242440748a58d321a5c10688a482e30bac62081930282215c3238d64806b00d40b880c295f3152428886371a552bce2d88efc95df11fc2b44aeba8b2546a148c05b052102e601680b89057061c8f347458b021d122a0c4f30a811b1e19986c68e67073c39946ef8ab620aa166c5530ddd0b1e16682c6922f1574991482d85f6245a181c30110590bde17d82f681cb15547bc408781ca021a0bbc177010d05c60b8808682fb05f404341218242) (ReplayFast.packedGroup 6 0x1d1601e81e90a6a04f478b80c519110be61b082f88e0329c455688ad13f11be645689f48dcb1d2c54f46e195461d3455044a189421a6a0e1c5f503851b5e55a8ab70e962ae2365ca6f0e9629c2354c17f159d0e0e2a9802d200e113497f838300de39e473b91a68d070c0408d80268caf166c53b46518ca21ef42f685f10a32003a328c181166517263e18576830b111c36885bf096212b4288818481e30bec078452788821ae21c6c2fd09e62f345cf874301da492435487c486b7182c8b1812d0ccd04fe30685f70a4e1992079c06f0e8631ba01bca010ca20d6c5138a0101e628b402389e5143a4eb43a4865714461a0c514897b22da287c51286c3102e275409f85c90b4e1b8401b845507191b0e405880d07b6143a341ca2d10321a0c36146578e922804516897b143e195c40c8683a0e21dfc4ea4657940228a42fa8cc30c122c144098939146117263978edb0d16205c385897f0a764bac3d4435b940200b4328422792121b9209fc9e5145207a451889ab124e28844c885cf1fce17e409f40f386d6279450e8657001a289c1ad80f31442336c51289630dad03ce1ad8a2d13ca28746908a250d0628a42d7822701e628d47b385c88d07279432b8a2306b60034513836b0bea22b451886cb0fa6206c688435b8cae00345138a23143a28b41b589e506b628846908a250d0616bc51485f5115a208451846838e021f5a1adca2d06d62874500835b144a16cc341435b8cae00345138a1d13ca1b5c1ad8d108daf45b4514465794022874516836b0cae16fc341c7d70faa1b5c51893b9102a28d232bca1d14020dac3418a2d13ca28846908a250b52195c3eb87d50dc61e9c40d809f0df11a0e516823313ca2624510803d1a4228945ce86cb198e28c2328c6ed143a2d0451645c9a75e28b20a1c8230aa2050c2d785c917ce167c31d86511d0a366a328c5af24d23c1a2e6c6f5122d17262d787d51e0e366c85e81430b9a16bc32b4143828616bc4118be88287050c411929c8287208c2d7855d028616742cf851d0c6e2f3c2e4868903de2e7c35c8b35055a1fc22e4c54909ee01bc59a41438b5e1f540a19151038e16bc004901d1d7d071e030835b103a089ca5485c90d061944397868b014249bc0e3422786b61724a6f86d1103a03cc03086830ca2089c397868b255249bc48488488d3b1d5c92741c79212071c007435b86b61a741ad85c9103a203c16c81c7001e1dec030469d92121df4030435b86b62074252cd5500c10d6e252881d0b92537c44688410f561b6434e88110c1218e4004802d06b61d1451f435b86b600b43f28b3f13e1204640892a910911eae25285c929be1c0641086e2894b018440e85c90faa1c044468afd06d60eeca6f87ab0fde246c3898af103de06a434484a502b203e446a802d19ce1d1451348d58672280a446c81d10112106406880b07b62422404d1d1023a513c00747ab805a2a743a2c0610fca1a0c01145c98f5600242d7835b103a172411380608b931eac004802d133600b42e485c50f56002440e87450c121f944058b4b14d11f3e217845f15ea121c3c586968f571a0c03047a593e2034c53d47018b8a1b74a6f46e584c6203a2f4c0450a8a171c71f84b108160374a19815c8bbb18ec48a45718d8a0b0c35f454b86b24262287c64b0bd1138e40f8daf1212202a270c1b107f1113e9c881cb00250db6332866709ca2102154c7550f1641cc0b242a180b613ac27188a51e221e92137c5b115b1056e3b38b7c827f00f417581e9027a12f46219011061622ba029c61b206d0026029800914a2003452a815b0da204fc2fa8a570b8a537c592413f8012003452a802314ae3abc531805302b61b4409f814c82b7056c004826f00a5056e1508a370552008c52b8a4f001229440068a550bea014c3c4853513ba15a40ad841f140a0db4175872f0d161e6435c87491e450aa60118a57149e00240068a5514b60aa4531844f1a62294c40a8ce0894715ac0628367240e0764336444f9042297c0118a57001229440068a550bea2552154c009001a3ab2150c82114bd00260118008844f0a8432840f38d962d7a004c2a90012014c41080f30b52195c220838281e7297c1548a4f14ae00240798a0500a6296c529844f044e298a227ce8115aa27a21c1c1210dc90aa600480f300a6308c2df84470da2011c5e884b1095a14444108185888e31142a581850d750026079805314b6208452f82a900460e0c2df8989088e1b4400484b1095a1444622850f20250e0e5028a370466293c09489e9007a331a154ca5b01e6281451b882114be0aa49dc8a62855320540798a05146e296c4108a5f00a62dc452782a914a6117c76d8a5d0e9636ca154c2a90b86014c5b88821146e03cc2a8836d137a269423a8b290b3d0db652d8a051956297a154c05316e2293c51b8a5b13d2348452985a922b503ce07980f714a503ce07982a906d227a451b80531042297c270894503d2298c0168a550c1619ac29a8a4f102a2dc2154c82100a61b4c5ce8a5309c20aa40798a37102a298c0ad894513d10aa66eb805281e7014c36988c901e6298c15487c1030e1104359872f250d0aa653180530fb62974397868b0ae21aca0cac68d010d03ce029881501e5014e52d8053032a0aa41b68815230e293c1af90b914ae00b452a87d50b520e0a1b6c821032a)) (q (ReplayFast.packedGroup 6 0x1b6c4eb8f050f363f5c3a987150af7277c58189d28a8305444d385c7008a026c04e85e90962275c29f879b0e26519a21bc6d50da2087c8c286ba87a705444d38b19137e01dc03a807300a2013402782b7131610dc1e992ca886f26ec4db842f1f010f4e10d85c7008a48340ae807101f250cc29f8437183d0e0e0c384390b910ae60398075009e01dc026805107063c120a8c15105720e8e0398075009e01dc026805107463c120a8c151135604640398075009e01dc02680511e0a026c04b8255046626bc17d8f3d040602641e94151848e0c240a8873928850ae62a089df0572275c12381510e720464645454193be0ae48f489d686f71f8491e42b980e601d40278077009a0144782809b012e0ae412a837b13563cf410182fb012e02647a9839907a70cbc19480c506b204f44d142b980e601d40278077009a0144782809b0132027479e82130f32359415c8f5307fa1d2c1cd872507a622d447c449580723aba13ac9c3038e09d2204d08513750e8e4eb83838ea63f5a1bdc233135d0ae60398075009e01dc02680511e0a026c04b840884eb1f744ef421d887215da0f6c7a90e5e1acca7884f128cd04661cc8f5281e310e42bd40bb9f52199a00ac0bb02320052077c8230fa50056077800d002a018493e86f081df005440880ef157a1eac05d801501e21d6c03040f1843a1502077c01526c6154c2dd869300c2401c2f193bb1f564e7c077881d153100560788061002a02ec0f68abd0da61cbc34586b50d660874220844909e6125403841ed83da2b140788061002a02ec349811914ee0e8c2a99485200e17c49dd817b0b52060a0f6c0f101ee02ea078c015156602ec544800d057203c44d88119131903c64ff8ab303da167c07841ed802a02ec1bd87d681e3208405d86dd0cad005605d80150b8627fc0788afd1ac215945fa85bf14ee2b1413a855303da0e0c30492ff1ab90e0e55981e911a909d613a8ab281e32acc00a8ac50b7e29dc2b28bf504ea005441080611aaa1f242df80390b8615945fa95170b360bec738808701e245043f483828b3700e457b40158176046453b8ab30b3604ac2db8a99001a2a9c15c8caf104200522cdca7713fe2acc00682b91042166a57ecac513fe29342b285bf17ea348453b4ae1899e0c1231dc63b001d2b569c885a28eb71a2c3ad44bb84e612ea52ec4351dce11aa4eec2fb192e42b47754963966e258c2b4499f8b7e37aa4cdce71010d005e1ae801693231d7c5ab49898a5a1834332497583ca03f457549639f7e433a4aacf450d6524e634680dc924303b45cf491788d63b9c21949038c222b823f8c9030fe220a448acd550ce5244e296874f2a59240e3f88a6310522acc51a839b12062a241878913018a3b6c55e8ebf2282361c63049138fe219ca481ca6307360c3c0668903157a3b6c7fe490394c6428478f8c2707362b3c4ef895b133e427410681350ad217fc7858c1516122b1499d869d0d7e118c79b47f18fe22b2c478c8290efd1fc641487f1220a2af23f8cacf0fe230e451a47f18e2a1ba44ef899f189a1a6420f814b1ed20c3c062914106622a223e6c55302950ab615681a900e11e7e1d581830be2511c32846d18a7e111425844a38da2128c00680610d161ea4397897f0d6612ee478870e894702ec094c0390fe102ee05d81290da2018434584bb0d6a128c01c8e3b1035128e05d81290da2018434584bb0d66111425185e5001a240a25dc7ab0251128e34586d10e5e404a094c82102510e2627985768253286c55e8129146a2b141c480bb00c22b3c10990f11d6208cc0048a4d0b7e128c1cc911f0626110c062857e89470c0473892df09e6125607185788713003424a8ab305722a9c5448abd158a286c0948a35017611f44ef895b10422b3c95592dd210a0e241b086831d5615a48608431079f339c17582130e422c4c42194608713286c1758abd146a084c8758a4c862f0c143e2412982520bec17e93b0825304a401c93b0825302ec01c80610012528c3e68a1b10422b3c17580390012125405d8ab312b6267c09484bb1fb627fc0f4866b172a25f4621412980721e7c00440bb90421254567812913fe02ec53b8ab314360f3c27987448253208424a8317149a128c0948a351436170c05d8a7715322b3c0308ac50466244c55e868b0e5e24543ad8388922b286c175820304a1244e7818fdb181122362aa85790aee03a42d4caf122310f3e1e78a76862f0c5c251c0bb14ee125455983cf879e2b1218bc821092a0be45598a7701762a6456286e303da09d66988aa6817702ec2518a89172228d42a885b7092a286c03086e91e062af458e82750f5a0c5a251c565092a2acc251859f801a0ae2251c0bb092a15945598a7710422b3c29a80610b6e167c00684a3062f1a2c3978821062d167e2b2898c8177167c24a8a1b104227fc5598a77159e018429a80bb015a3c5a2cfca1b14ee27fc01e8495156616a42a8888d0b3e03e461748d595662f64567488d943629dc4ff803d08aa4784888449580c2223424a8abc911b018450d882324fa35546b7800890930a8c386481d8d2629dc141938f0e924a7a40dcebf001101963688064902301840e38ebf24fa008a005c00b00191fc63ef80088f571cbc03047a7871e0f5c1ea800e836f011c0c2414f8da2111c5ce814f036d1d366be8c9113e1) (q (ReplayFast.packedGroup 6 0xfa673d83e8830b138c47b8724829f2c7c4ba406581ee20840328185029e011a269c1e703c2134a5aac18706a92d3e32593f8967315447f74b358aa23542599c2fb0a952cbe1b191f296570f649e38bbe964f021c2bc4b1d963a2902590d38115e105860b08a94963b29244f385e7192228e258cc46f001e4b44407414f829e061258bc07f11560bb2433c86708c105665948158840f0f7c10346878b4a1a1a589c68b29e21ae2584c5c9205d2c1617986b896031b347c24afd888e1a2c157810095f72f645758c5483a7074c5ff4af79552330c4fa4aed87fa0a4c40e4aeb83c2214a574c5c9020e18da546c4431fed2a1e6a88ecf06aa277e1ab824293b7289c6f88a5493af0d5c49c854093a74514076809a935b13cc4d649cb8602272c007475d92b6252c3ae894e93970f5c4ac49c78d822b12131d14323121df43bd826293872ac454b92230c1600b455246518aa619424dfcccf014a1afa4ddca9f136f3024534486590ca2a32153c7dd0029091612282a6936718dc1bd49638b920dea04ccc8f0d35005e04c801712c525d600b8974879f005c1e742a18132005c15042a9802e0264154436d8132005c1b6469d8132005c34e48a5802e02644524171802e02640b84291802e0a42324c0170c9125f604c897c91a3026400b88d08c8f005c32349b18132005c80642ef802e0bba2b1c099002e158a07ac01701e926be00b8099205524f604c893c9357005c93149a78132005c86749a3802e46ea4c7c01716010b6e04c801705b5238e04c88e2931b026400b8f508c57026400b862a80bf005c04c805e828302640a0496d802e02644b640bf8132005c05f41db8132076a269c099002e134a37dc0170df525c600b912c923b026400b922e91ab005c57548bd81323b0a45ac017013240a2457c0171e11218604c8017150d216e00b897090af026400b8c5c90a7026400b8c188663005c04c833082cb026400b81648f63005c3d84059802e026402c4851802e02646b9484f8132005ca444841802e311a41fc099002e348a41ec01701322182419c099002e2daa3b1c099002e1d8a0b3c099002e059a417c0170132320240ec017115d04d604c801702691ab600b80990d591f4e00b809920dd021600b8084814b005c05247c9802e41823d5c0171e151d6e04c80171e6d1bc600b80991e711b4604c8fd48d6b026400b8f328d5f026400b8f8e8caf0264417463b813220ca31bc099161117a604c801715d1178e04c801710b5172600b809910ad16ee04c8017107d16a604c801710a101fe04c801700fd167e00b883c89c7005c429405d802e0172230c017109d102600b8b1286f7005c60a40a3802e028a13ac01715d9097ea33825f1fd505ce6aa876e82a31f9453140f192821f0c2e080eb01e1027631b863a813351644c74097901a202c937850e807f00fc28740778d1a3542005c00d0b76208c005407592d628a2039c3dd072205cc96f4051850205f40b984c500e1013e046808f0f4e1aba026caa310422a9200cc01700323c04021402b802e00640158afa802f01344df801713b601444e1804f00c24e5c41189c708c24d42028c04d137e005c4ed87dd13be071c04b404f802e276c00689c3009a26ec4df809d009e32b44e3404f802e276c0068274809b01cc03a804f00ee0134028801713b605444d3809909c60d941b4835f1356268c4d780f7001a270c5c584091366271c93e837a89c7005c4ed8151134e03dc27189c7002e276c0a889a7137600344e1859f136e137c05989ca8b3f005c4ed81511eea269a271c4e3002e208c4ed44e3802e276c0398075009e01dc026805102a2269c6fa8dd7173626dc4c589bb001a270c26f8e4f138d137e2fa8b4287a70c2c09e43a381da4922113ce251001026e2be844908823c6c5934017844e005c4ef83a3013602641fe83bb26a218248864017802e0f4c4d74227802e26bc11389df07a70f2426f42278746209403b807500e60144026804f044e26cc23683d2844f207c2718daf0eee089a1d1c9d70746005c4d7809b013a137c1de83c91366277c40c87990e9221022cdc4f31efd15ee0ca857c8747275c00b89af0136027426f83bb0792277c3cc8749102618249a842b9a23e45d208cc17700e1025e4e3860b26a1005e0a889a70136026408c89ab012e3d4c1fe839907360eec4d9830107220ae400b89df20e20e8a00bd189002d0ae62bd82b913ad15ee08c89ab1ea60e6c4d99071012d0ae60398075009e01dc02680511e0a08a404b82b9161615ea00bc34d002e0d5221bc2a50349025e4e38119135605444d3809b012e0264762860908c226fc7a983fd07320e6c1dd89b306020e448128fa5134604ec09e80f901a626ec2a8857d0af21fcc3e285a3092201a21e9c7e3247904660a889a706ae04641e989c705f6026c04c809d0cd63d4c1fe83990776152c17b89bb137e32b421b44618c1610de30a88bc882b11cc2ae85988233268c17d8151134e0d5c04b8099027a031408c832a87a705444d38b190f8e026c03b807500e60144026809d009e10dc3df84f307a651442e385411316105436d89d708c21e6c4e187150fba15ea20ac04501ba103c20a84ac8a831b5448e443782a2269c58c945102a2269c9cd83d3018a26ec04d807700ea01cc028804d013a013c2e380450ada107c21b898b0a82) (ReplayFast.packedGroup 6 0xcb451c8a3b001a002c0458065029a2e1464d80390b66205475785e726650cb651d800d0016022c4108a491482053445689e680cb1b4c36e8064829b0cb40a68a1c865b0d9c2e184f322f10536196814d0f960d9c2db86d9133e292451c8a45102a03dc5268bc5147916de196814d06ce170c2db88151162013435594848b6f16dc0a6c14d06cd16de1968a03148620541b385c319ce1c4c45887ad00990cb6030877f06ce170c1968a391e52290c5f48a1d271a280c1b4ceb1146d0cb61b385c3271a1f44410847d065a1b8a1b3c00b06ce0da43ea85cb0b6e195651c85e726b628f21b4c8150eed0d9e3bb88150caa28ec4108a4906d2280c1b38a1d001a002c045892b148a25942b484310852442484e811092cb084c11690f08eef0034350414d8eee28fc2e1814d11611fb607280df0af11dde2e185530af201845908b2d01bd19561968a428a27144c588437d87ba0f6c00787770e522c4428c870d06fa1fb208ec6551b5e003c2878964812f00b43948771023a025c007868f17f6485258cc3c702260fe2574c78d0d3a06ce1fb81b307fd2b86204949e954b0c3c8b383391c9211840548fc4927b27dc0e48a6e8cc703fc3e9419b8cc60ffc0cd893c94171df42874a098fca296a503c5330bee228a4dbc07f115526d62be80c50aad07262ae81c8928b3504464d06b0d3122d651780d313f1217642e801490c302a419c485d8fba01320e3cc7f1429063e055818f02d5019651c8b431485002e0e3800b00c9208e0be8390903710c480b48118b76237a3ecc5c928c91d360c987318a6e017446f468380d21f12328c2b7004d17162f480f9189210222adc68d0ab634da206c68d081a1aca2d7c66107fd05860b08aae85bf068c22741b790a60ffa088c0cd01aa26ca01ec03d05be06dc08845739ad61e2c5a345058d2e24d424e843315d222e225fccb310b2281a25ec55325be05ec8418ae10ca1128e4f88c3b14a912560d8858687d311248fe43658d2e4a621b0c57f018a1efc35c84bf0fe50d7e016850485f3313455741f19fe606de43885e282870d7471c412984662a7a06dc69d1dc5028638a93bd153d01360268815014101360268a9b00cb0054030927d1d5d013600a80db141a019454e87c7025229ec757804d0072289c1098a9f277228fc6738713036e27c425e8a691afa050a0dbc8210b860be437181438712110c8974129802a036c50480150252019406d8143153a15945068a27036e1e9488441b7802a036c1b086831165050e32d8eab1516005454f87c7009a019454e893f01df1d4c860886081b71f1c0268a9f06be036c0e393070b8a16bc00a864f14d1036e54f8a9b036e29a406d89f101de1fdc40a8a0b22aa2a2c0f88a3e81df1f1c02680151536050c53d80ef00ca2a74410893f06ca125451343658ea617fc300909d116a0dec296865d04ce3d641e685c8836f1f1c026814314f603bc2ff8065153a2a7c49f8535036d0d7e3e3804d00ca2a7454f814314f603bc49f86dd14d2204454d85350bfe06de0508815002a1d4c42c87211169050e0a189f10ae61b645518a9f06d20d940db8015178a03dc54541b7828627c440a938c828706dc2528a9f036e3bb45348143144e128c1af916117362a8c54583e9002a1cc46798c3d10b11cc61dd83d9186e0022251c1b71dda29a454f812b022a2a2c6908a3e836f2a7c07b8a8b10422a8c0db83e982862f145349187128a28fa0a1c811153503be03280ef14f6128c7768a6910422a8c54f83e91536071c0a180150c9f2f1454543e981de29ec251938d13e23bb41f444a3904203bc53d8aa3104603dc40a8a9b1516005432789f106d2128a327c0ef14f6251451f835f09470d945e28a9e86cb1f1c5348d7d1bd50d0630489ba81df03bc4f880db14d201945a18a9c81df301c513836506822a6c41180ef1c121f54398864e8683301c513836506822a2c7ba83e994d21f1c456804c86830d0454f865b0f8e01346038a2700ca2a742c094ef1d5621745344341953e301c513803900121f1c0268065153a0fa454594ef14d2382440a834087d31f1c0268c07144e0d947ba8cd714d10d063ef801480cb0cb403281b7902a0052059c7490681019624a832d10462a6c3e3804d0fee06dc0598a0d07d2019422b8a6880cb02cc03284a287d31f1c7d1804c836f2a7c3fb832d10462a2c51388210f8e01343a983e9141a4ee457a8a3f14d2128c61181b687d31f1c02687f7065a208c7558a9b10420fa451f835f11921f644f8874d04ce3abc53d83bb06023b248af47d987d228fc3e3804d0ea61fdc19688231d562a6c6118a690a6a3e621f4c7c7009a1d4c3fb832d10463aac8cb40a18f8e2a94030877f154a1f640508a3f00c23b6c6aa8a2710423abc004801512de2a2c54f881b14f60fa430481531dda26da1f4c9b510160fa4407481b954a01843ec80a1147e3abc00a8a9f12de2a2c4da80091aaa289c4108bc713e23b2c5348c091c3a18241f4880a8fb301840e3877f1035028655280610efe2a941998eaf001200541de80a1154a01846aa8a270736013454d8ed9141a2a7c61b89f121ea1f645458b1914d22d2c08e447788ee0c125b0c091011a11ba44ac5e3112a08f2088c1e9185e044409e4b5f93e2182c4f943e987d21dec1034b5b830e04840134b599a820502424c8491bd9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2094553876f0e0614843a48609232e28fc0a9878482330b64418405185060a04028800f0982352408c42df89e62e84129426982120292132c0ff0b9109261e385e883fb422c19b41af9fba1b0435f81fb014a195c61f8f9c81570c041998a0d0f4a40945458a9f0ea61b0485d80aa82db0e3c1cb83b3089d054e18082d305ae0c0c1c782df06a902e640c8b03017102ae0fd8894812f0dd40558999154e0ef451f83bf07820eec613820307360c3c124893f0ce62c0c54d815307fe20ec1758a0d02da2a7410681af0c12025a0d7c1af153d025e7ff8096835f283451f893f102609a48d88749001e1b041148895047a241c45b88910946191a0b6c78915360eec3d4853b0daa107c5348bd90a6a1824243866d102602140cc87490845054e05583f107360c3c0c8837513322a9c1de8a3f0ce62c0c54d87e3077e0f041dd8c270406092449f816d14d206bc50681531c4214ec36884470f322a7c53d8755109d06be1ba80ab13322a9c1de8a3f0ce62c0c54d81e913e207641cd830f018a0d740e48e05151603e40fe858682db24fc62a853505321e643a488130c12335c275837b0b3e138c2e488e511ee142c3038d6b0e4902ae613820307360c3c124837522ce0fe41fb8fcf141a0b8c3f1867304ca2a7434587a90e5e14ec36a8a9f14d202ac25d8378815706440d780ab02da21f443c85a90d3a2df2132c1d903220e6c49f820d04ca41041bc81af015605b443d887d10ee18ec2cf8647084e1a5a132c0c5127e227c44e889909c6191c34b8431084e10b453d863b14d202a40638c7b13e228fc2e0814284930dd43818aa306ea09243048265153618e41c38a8a84932a8c1cd83750a260dac51f83bd070e2c64613830f18b631ec8b383f717be0924054812d0949144e5c5836b147d12f6581867288db1e643ca829909ca10220fec5810c1229541cd8a9b1d563c843098387154607f41dd83bf0d5e204c3a4846d07fe197c33090da88db29541de8a3f077e0e6c54d830f018a0e1c5518f2105d60ba41f88a0d084606347df8199094629ec336835d0a6a29a402285c121c1108e551893f0da210247f1866c83fb0e6c1878c27118e459c1fb8c3705c601fc44f81fd01560de43f1904083fb16a443e85c910c624fc06c816d0eb607f41bc438794aa0e6c3c484230c121c0c1b58387147e2a7c54d83bd1632049c5a0861322ce2c5c1fb438794aa209423683868847099454d882508da19ca132ca55097a09943ef8423154d12f62c08a5507361e24613830f0fbe42845538423147e0ef462d8c7b22ce0fdc61b824917be02a4252c10f05da22a44394265809a0e6c1848a3f077a2a2c6138c5b07ee080c114824905ba283413289ba8847205c211880d0ee219ca211c817084645cc5134423840e0eec40b8a5507360fdc16e85130e520e1e3f18aa086d74434588820686d3478c4884367987e20ba196c6a7045636b43c942e7958a00b454f42e1837e161a166c9690fcd0a7e304888f1d5509e62a990f70b0a16240818b5e84bf13cc2bb85790886038c038425389e62c9a07bc77f01ee0c143cf41b780fe47ba04fc7510bd1002e005808b805a367201cc7e1148d002e00585bd0b8216ac32a400b8016279c04f80391472022c2ea414d9976204c38583870aa21c24a438f9f08820a3c2d1408b948200b451f814d0116292429a85db11450536648808b149100e604f8a4513ce00e450185a7147a179c0a68a41005a28fc495868b0d1e290c0538d75163e2da40f2846503d23e9c0db414d8bce00b451e8a4113ce28fc49591631aea2c7c5b481e501fa11940f48fa7029a290c0dbc2530fe632141cc81b71491094e49587130e521a64524883b11a9053639782ae822b20646dd409f805a28fc40c877f139900e601c8a43013e1dc434587270e1629149028a39022a28f40a685e71811053640f880b0cde0a7a08ac08b013f00e4521872f005a28fc01c8a431492027c51c800b0d16091c08a85bd0b4a279c51e8a450dce117c359841f1f5d04560168a3f0072290c524809f1472002c3458247148214d432a85ab1fe2279a04fc68b1256170422385b90b4e279c5208a3d0bce2c7c8b18d7503ca03f439786b9148a080c5b484650146094412982e105ce04c404bc6d10cd500e6123802d147e002c49580391492025c2e085b90b4e279c1b88a41147a179c77281e9172a2c7c0f283990cd625f496f8a370fe601b4389834319662874162909d0da1025e01c8a49005a28fc51c8a45012e1c4c48d8a411a6243dc51e87450b56279a04bc2eb18aa339c5208a1d10323552045c771102e1dfc4de8097101900e68f488170efe0da450e400b813e293401c808b029a205400585bf0faa12941b5409f8fee1a841668a43011600e4501814d00c2002c2df94850886097c50e836b19ce1f5c389809e80172084524800b0116053408a8278859b022c522814d0072280c4f388210016292452082cd14723a0408a8a3c859b16fc2cd408b801a28fc3ee8a4d102a12940a68a3b00160034045872a84f31e240a68b1c81ef12f43f48b2c80cb108c34b40398072002c52040398072019407b8eed0dba2ec432d8815149a09e441085bf029a01841668feb290a1334062907d00762f5a07bc065147a196c2f3935c80cb03dc01cc14d13ce28ec006800b011600e46038a1c8073) (ReplayFast.packedGroup 6 0x4641d18252804b0e5c38981191516094c2528a9d0712289c012865b127e44e419684eb141a0b8434c820320d61ec41b3856b254628fa275c1191516094c25283970e260cb40129139153a196c49f8d6509771a645a3906b0e610b8654580250712289c1ab836305c228fa1cbc389144e246c1cb44a58712289c251c92d154e1f6c550872f072d108e1cc8e40872f2f343814389804a04645458253127e025c52a913908460e2454e8397220a1d0c40c87f3154e0e6431183f907ee214c31384948713108c1c48a3f023200941298a8b2272025c2b2865b127e42741bd87b10ad215ac60386ad085e03143d28d0d14d20f3c42f85c7141a188c1ae8143008a05740ec80f907fa161c31388528847046412984d9072e2a741d1c71f18e50e5e04b8a55223e1fbc40c8aa7071f1f6c7208aa0871304640128253151644e404b8a550cb60ce461f8b450712136489d911f071e2ee444087ef10322a9c31185c905c6344a1c7c253012e29541c484d9223e0464545802522ce0ce40848c3f227249941c78aa70c461f6c2f48aa11c8224fc54e871f11490e3e08c825315160e240128339021244e440c838f153a1c7c02c43898232094c545802522ce0ce40848b45187e44e432d893f0812220c0f583fd24ca214c35389bf153d04a6101812904a10b865a289f0815706ec1704025872e289c0128819154e266408c82530cb624fc1c483990fd20ec488f84d907462a74055909d05720f6e3d8805e87472a2c34984d9144e094c0178a9f0ea63f741d182eb20163b8c1ff852503b21a0457a8119127e29a42e389f117ca415c45e43a3944e04641298565141a2f1453484450a7e1b542ab87a50b8e35321c4c02510322a9c1e683cb071102ae1cb8a27004a20645538999079a0f2c3da83bb01562a721cbc02510322a9c4cc83cd07960ebc1c4c7f3153e1c4c08c82531516196c3a9832d0f26172489d88d715ea14da012c3bb005e00944078aa6804b1fbc7b481190776196c49f87b507960f344cc9105075e447c54e8a2709b202ac15c8341004a017e02f856a85734c3c06a8695062102ae08c82531516159449f832d0d32172410980ab05710e1e78e8595068200942b586ad00be1a641d288ae804b159c01287b0868315a434d82150f610ae62b580250ada139c78e837a84a72a8c12991c3144d094e1ed8aa28233094c5138a7b02322a9c017891b22ea206404b8a5505720ecc27b867f0d0a16f40fc425382322a9c08ac91b22ea04540a9c3af0ce5046653d811904a62a7208cca9f0fbe29541c383b302a629a41a08a7b20e22a8c08c8a3f005e1d4c5e18af508aa2a2c2d28eff0b9a2e0a1c3c7f30e261a5c3ef8a5514f6054c53490711546107c27985770b4a193c54f434385d63c441098d331ac90d063ef8a5514f641c45518119147e0c040a98a690d260ebc5e6854b0e2627c40cf8a0d05d632cc74e86e104064b7c39a83a2833f0ebc1ab937d0686080c39a808882331f6c5508119144e0d04578819e86833abc1a08a7b0232289c0768b8315161f6c55081530706180c4f84119879204641a08a9d0fb62a8453d833302a6196c49f8097213a0ce452a812d25be0e0c3dd85a50cf22a7a1c1c06d0b7a03a42bf888d089904b619c8399223e0fe41878b1909b204b40c88ae0868329ec129c253144e025c52a87db1542097e345872f1c820e6488f830d08922d32129c7db15421cbc0cfcbcd1d5d046608c8aa282db28fc3da8753232e1afc19c86790b062a2a0a9ca7b02a605b40cf82531236052a129c5b9033e0874037806b25be519c1d88386833f067c39b85b9043b13cc10e825e833f16e40cf874708860e220cfc2b1029505b653d84f312e5054e017819f14f50296279821d04a500be0178aa7014a04668388eae805f05b45458341023228fc052881f121215140178a0d153e08cc62d83968233029440f89090232513a052c153014a2a9c48481191032513c5534347a002117c35f858b0eaa26aa0a9ca3f014a2a9c551816d1516182449f8819153e16145b78465131e21445858a550efe2a82052caa30c122a7c3a99197147e0ccc1a38a9f02da2a2c3048aa30ea62bd453481530cb60e0c53d86bf0b0e119c07c86c11eb224c42dd822911be0d4c05280031f1222542b5856d1dc6139c29b40a588ce1194199893f0df6029405181fb141a33641ab8a268707054c2dc83830aee10e43ed8aa11d5e38b412f4347953e05b4545860902a61f0c55187530b0e03e413386c1068e1ed21f2c359175e435462b4379911a037a0b6c16d06f2289c1edc097072f41c452a437982da209431c8173154d05b631c8aa711662a8c31c8aa7013a054c1bc8a3f06020e5c1aa816d0506163a1cbc22917822a7a1bcc639154e0f2430486a282a718241dd839702a60de440383db14aa025c48a8a26872f0de41dd8397100e0f7c51f83e514d215140178a0d16822a7a1f2c3970c722a2c304847d13750e5e1bc8aa7072e41c41f2439787aa22ca1bcc3bb121236941bc907115450de6304878902a71a8c55341198a4204643a4860902a60de4553863912121de43be8a9f15422a8c545893f071e2a741cb8a55017228fc360898f0d7d0e5e38a8cb3141a24fc04b8a27235e28fc35f952d09fe1194428438f925a44141c3ca27012e29521bcceaf02a61dfc2c741539006)) (q (ReplayFast.packedGroup 6 0xba070ca0d009a067c53d80251536009c51f80c5050e180449f832106e21fcc3f780e70e26205c96f8b9f1546022454e82eb1aca44a41088c410da1009e06280251536067c17d838513e243540f4813701f203843e282cb141a0fec17d802685970d5c1658419016d0386062838513e2009454d81e9026e03e417d85bf06ae0d3c1dd83d907f219cc1cc92df0d1e03822dfc0c5070a27c40128a9b03d2067c09b80f921aa28340e283fb86421fbc5df881714aa02cc5514385818a0a1c1fd819f23d22a8c50682eb004a2a6c54f8a7b06b20bec49f852115162dbc01380f90b0e197c1c283ff153a0e642df452186b227721fdc2fb07f61f142ae82fb07f61f140128a9b153e067c53d91e915460d640628287127e2a2c5b780dd08320b2c07c8d1f0b0e29a41c289d715390b2e17d8b8715fe0d3c1ec82cb0ce61dec8c743fb804a2a6c54f819f14f647a455180c50ada0d6417d8287127e24e454e842f14d207245458b6f070a161c07c834f07b203743478672870b18042ff865d0c2e214c3cd87990e421eac34e4287833e15ac53d419f89e601340128a9b0d622a2c8fa89f103d2067c2be85790136107c2d38a9d0d5601245e687f30e060e6434b83fb23d20ffc5518a9f0dbe0b743c682eb070a28320cfc0ed033e1c0c143814a833f03b40cf92df010e0c6c738419fa3d22a8c3588a8b23ea27c40128a9b0a42031449f8aa10ce62f341c686ab153a067c54f8913147e2c2c67d82e101f6100c13a46b18d6203ac07685211cc61b4c1d792df02960e340cf46d385f6266c33946b1804a2a6c279857d083e026c3558bcd28ce1c0c22191e914d22a8c69d8a9e8d57337454e409b8afa026c22486b128cd1a8e204884a8d431d5465e436d8cca161427f836c8d2b1d9c54f466f841e083484591251ffe1a6c27488ae8cc3023ca5046558caa218c43080d7032e211a32ac86d0b923fcc161833c8ca30bec78d882d0ded193e2d38fd88c5b2ca45cb457b8f7e11242bd45cd927250cc1ac86508b97265463244eb86b2354405e80dd0ca109ae78d874304d60e64346843f0d72080c10f831f141a47a455182eb21663b641288a3f077608a41a64319a91e2a8a135c7c112820c644a64125954e345c55181250f860bec4a08a3f04d627c40598a0d043e170c4e98b9f09d5170e0128a9b13e207a40268a3f077a24fc63d83fd24ca0fe407c87bb01fe0ba41cf86d10cd618247cd426b9292283410f897922990496553826b13e2049450685bf129228fa2dfc82d229909ae68b8aa3004a2a6c49f81e90166283410f832f26fa39040628a3f15420ef462d8c7b027a0b8493283fd045203ec01d82dd04d61b5454f8a690472158c67d40b3804a2a6c0f4893f172a3b941dd897d0cd602cc77145b784520d54595855b8ab64e422d9c233135d140628083148b1f0bf41ac83d9105a2efc227834e857b009454d8eb7127e0d6454f858f1516325c17b82290776081c36083f907ee350427e81e103ce0af44b1458f953e009454d8eb7127e2dbc2ab858f07760d3c1a680f90452161c05986c08b1f0fdc6a0913906f617245ef82bd0d81155e0f080ab07f101065a180bb00820fcc12b454b81d649aa293c2eb172a3b941cc897d1791067e17d91e9075e020c5df819f2892315c86f80730e65067e0cf8bcc8a43009454d80c501d645ac4f8449d893a10ca289c4f308921e82275c68d0a4d139e5b094aa894b430402c437d8ee2205c1be880c8947390454e43a38c1234aa1c7c42f0a6a2d7434b8213042a15a424788d10f5647c218ac62d0b5223b2133c5c1043905963aa816484c71a3c38385190a2e2b5442642538a6a31541f9866c82db020c4a882830a1d04663f983991bce44c2050caf10fd24512017c2030111009612980a1144e025c52a816d004a1e240178267147e04644f885b104c646248a191f707762c6ca22833882330284513816d02324374601426782da094c0508a27012e29543c480b882db04640508a27004a1594017816d147e099c54f8315071e0e8c0ec89f10f4a3e4a18ac315004a099c2d68aa702da28fc12981190142289c017865b127e1d4c1c789f1180e2f9427386810f6214949b543a38b5a0e5e2ae859c871f157457943158142289c78e811884cf028451381191e3a046453482530142289c04b8a5502da28fc180865b127e0a8454e8267072e0d541c78314872f0eec18a42a1a13a0a821c7c1190142289c012856501f2046c4f887a5211e300a133c2530142289c04b8a5502da28fc1808aa7004a1e2411482670dc21b0454f431594d20284513809714aa05b451f8301004a2a9c08c865b127e1f6c8b38aa105422a74133c55d17c105b65538253004a16043c4865b06660f2419c8a9f02da049c13385ad037a29a40ad883c854310bc5f2856d0ad2033415087b081430c5450680a1147e2a7c1c789e1154d0e3e1c783af22e9028654f8315141a02843818aa704a61d4c1c48cb281430c545068253160624b455080a115390c562518a9d062a0e3e52a87df154e20646aa8996862b2a7c123830904a604642b282fd075e08bc62b937d0652031451f8363006227c486a82e1175e0eec4a283890d3222dc0fe83150bd10e263898bcc86cf14ac3aa879285c3077407f8136804b0e2451382e1153a24b4553802509b23c6c1c742e1804a) (ReplayFast.packedGroup 6 0xbb41388e1106ba28fa0cfc025153607a44f881e101122a9c3da83cb0392172454f90bb151506661d388c7061e1ff47ff416781122a9c3ed814b004e289c02680251536025c52a893f02ba29ec279877f10521ca40b3841f0f41059e0448025009a052c49f8a9b004e289c55387db02ba29ec04b8a550efe20a43c4869b0d2e08540b389c10a5e228c4948665090e27c454584550b560e8a0b3c8af0e46231c0f388f7079a0f2c7af807e82bb3efc75b8b47085e2d745a1829917ca084c3d588af108614d4a3e4089804e289c04b8a550112425c551408981122a740138a27004a2a6c04b893f213a059c62687150d3208340cb815d0332067c1bd89130dca05ca0cfc02515361b9478a4199804e289c0128a9b074e3ffc18741739132233413b90c70de505760138a2701122a740b38715032e1a641068c4d213a025c0cc815d02e61d2444c88cd04ee1374379419981122a740138a2702ce1c5411581970d320834626909d012e17a444d88cf04ee137437286f2832f1d44735417381122a740138a27213a009454d893f037e057446387491e2a0dea0b3c089153a1fdc0138a27004a2a6c04b893f10be241454f81670c8e0e9c46381e7061e4cec1ff8ae903321e4435f80850cd1059e54f893f004a2a6c0138a2701122a743fb809710be2414550909d126a1a842f481ad03c216440ae81659f4e199c1bd8199074e0c3a0aec027144e025c52a8609037a06fc4a88339147d04a61098ce722120c340cb86468167199439689c106f502263fb8027144e025c52a80890dd20df442f890515462a7c397868b004a2a6c0598a0d02ba04a429a8a69055e1b544aa8a7a82bb1cbc0138a27004a2a6c04b8a55127e1fcc1cc911f061a0c3c26c820303321ea41bd86d505320ba462a8a688253009454d81290cca19b417181e10bd21a748bb4129804a2a6c3cd81650f3102ce0138a27004a2a6c04b8a55127e388417580b30fe5036e175933b07fe06cc0f386d101b502ce1cc911f07fe13640f3837a81132a8454f8089016604a45068319004e289c9018e210fee009454d809714aa24fc928874b16160bac51f8ee30452050418083d90a5a06dc1aa81b3089e4452094c027144e025c52a90971546091c5508a9f0112009c5138025153624fc3a58b0b018204a453d815d02ce1c5c2998ca482cf3efc34984611116086447e415d8452009c513809714aa07ec11c8311147e1e941ae8cb4825302240138a27012e295427981258fe60e641f4911e8167009c513809716922952044c027144e009454d8097127e1c4c5cf8739031a2a8c67d874b0d42329458580c10a660dec44c88cd03fe101c3794027804e0224506816715460bac0598a3f024a04a462b4125811228340598a3f12922952059c089141a059c55182eb02e61fdc01382fb02ba2a740cf8a550ce60494059826b0d1613ac4f8419f85f60ebc62b858f07b22efc10185b704a1059e8f4817282bb05744f88693004a2a6c0448a0d02e6009c0598ee514aa0e6462b9449010505760b982fb033e29ec013835925960cac1018399057a1a62044c173004e067c53d893f01120bec96a8357056e2a7c101832b153a0ebc34d843114aa19cc2148d55102e2a8c6b4815d07760ddc1e0834f069a03e411486c10402059c34e415d804a2a6c0b98089033e29ec01382b7153a0bec1ab832b07324b541018699057a209a044c173004a2a6c0cf8a7b061224fc51f808902ba15a42b685ff0c022184143839906e20fe41fb8c8503d22a8c06b82e910cd0a1e51f808902ba0a1c3f986730e261cbc34b8a9c811305cc013830907760ef41e283c713b6295417e83af18ae080c10f82cb212e0222165ca550fee1ba40398283120a271427e85e882bb067c53d8025153628fc0b98027127e0ce407c815d07320ebc78d8b1907f20fdc339918109b207640f481e71aaa27c440b83631c0a055c5518a6900760ba4429842f0a6a12340c28c3282bb28fc0cf8a7b004a2a6c19c80f902e61fdc013893f050e295433981251aaa2a7440b8eb7085e2a8c53482cb0f8625042e18363008a38140ae81d90b6a0fe49328a8b0c9236f461f85e88597067c53d81730fee28fc1438a55024a2a743398d55102e2a8c0128a9b06720cdc013893f065e49ac10189f11ad207a407d83f9153e0e7c11c89a6850f067c53d80251536009c184893f06ea0bf462b926b043e27c454e81e91d6e0fe41fe8293224620720b9c04d004a05ca013c04d004a009c0b9caa70e06052c0b98829005f1ca45e64027818a009454d819f14f60a1c2ff86010ada107c1658a9d085e0c6c38983710d32080c01382fd005e0ca4123836313e207a409e883b0031009e18d8713018a0a1c0128a9b033e29ec0138a3f0ada107c1658a9d06e21a64300893f14aa19cc62d8c7b077a4b7c845906b01ce269c07d89f086e30ebc78d87350ce50c6e0cf8a7b018a009454d8027147e15b420f82cb153a10bc5348bcd0fe629541cc832106360bcc62d83bd005e08a41fc83f703d20b7466289f085970b2c5e687f30ce60bcc29d42cb973e1cbc1db81a120ea19ca108c5351949038634c883b134d00be0128a9b004e28fc0628a0d01c208443f78329005e205c10180e7154627c45ca90f103d23862108c399075e295433990b31aaa205c551402f8fe60ca496f8b9f0e82))) (q (q (ReplayFast.packedGroup 6 0x5042fc81bb0da1011e0578a31014603240238a01007628b466382290466287408d82dd15cd032601d81d30c8a011436a89e503d204ec09e80f9018a03242f98a230bea330c30483968193196c51280751aea535433540a3815e00ec32d8499014601144f281e9027604f407c80c5019226b422740c983a6169c51185f5198618242ae85a2815f074c5188645145a249c08080a30daa03242da85a713ca288c0f485f51d66240c66189890cda034430485250a6612ac429845508e20ff41ff8cfb077625f41cc8a2f1026287c05785908193196c51280751aea0c9c22a8a23095617042928c2113c9028e518865b08fa1a4c516892703a6280417584b1144a01d46ba916316d211942cd85c113ca07a45ca8c43163e079407e866b1f4e25f405180c91039166e512865b00ea288c22785f51d6632b42b490c115ba04ac277cf891db912c65188a0105d6074c32289270fee16d42d38597006e27941b98a230a5a0ccc5ca8c43120625f450f81b70fea32d2080c1d30c8a12c42778a31145a165c29284a908aa11cc2388cfb145e1a2c0e9810101e613422cbca011462359477187130e9227543458e5689df074c51886450962280432d8a251aea1154254852509de35947718cad0e26275457e8a228963074c36a84b10a4a166c51185f5064e289433685971ec9191620f84471836288a2cbc6d50cb641547e6847100da166c511855d16523acc06285968be3022451744e58926339220ac79509ca1e6216ac5ad013a10540074057992e0b5417b405580ae0152030c5a700c1026e279809a8b9b1a342e645d98bb21962009c5d90025062e2ec818a89ab176426a44d18bb2134226bc5d909ad06262ec8188804b17c401245ed8bda0092320d3210049060e0c1802482f305e401244c9899200920bdc17b004906060c080248987130c01246358c8a0092318c635004918be31880248ab318bc01244cd899a00922aac6410049133e2678024898f131c01243ab875600922a9c55900490bbe2a9802485232e0442b405580aa0a420d9c5550365000600082ee88db0074236429da1ca2292134c7c30539018607880608217042c13446ab86022caa2a7caf90a9d163e1038ff882231b3c4bb402d805a163a00dc01b022100d60c380348d2b100c48b4669803e269a329c01d1345192e00f88bc85ff192c17f465186b219422e6c9410b9902e683880b883db1a2c0f6454186ae1502327c3010f4d19262e08ad28be7154432745ef90322022010c8170041022601687e1011117ae2f58024882717bc01242d98be60092168c11b0aba2bcc137809d04823f942eb82d105b21f040c384130e21144628f89190f0e0b641aa44758b4614445f784748baf046c1ae83508bab1f6c20e45d18d1a04822e1c7df012d024e0f4866b01260ffa2dfc12106a90b2e07682ca801300244e143a980120ea22dbc009269115b600487f08a5f00243dc45138012503a275c00919dd1376004882a8997002495e437380120dca251c0091561115e0048828889f00242e8441d80122b221b7c00906dd101e0048a4a87f7002456643e9801229d21eec0090ba90e8e0048a96870b00242eb437d801227f21bbc0090dcd0d360048ac28637002436f431980122aea18bcaa927c219b217fc4730b6a166216ec47308e2081c5aa42cb8af215f42d38f6e857b143c4038e0e83ff2cf4141800f0aba143c26585171652168a0bec68d081e1ae20b4c59107ba05a43be87490d7e115420e91a90e0a072c1c941698f7e1a3c0be81fe815f0c144114099847608e4153826908ce11942dd85c9117e237c44385370f264dac323809902d210cc06580ae854f00c44df40518e16014438442878eda09de2dd890084d71c4c5628a1b15961d049de8ace845708ac56789ff23ea28d413580c501d20c3c3a08c9c84d72ce44ff422b801227fc2a8878904d628d41158abd0fe22e0c06280e9061e2e7c64e426b80124e6c3f8422b946a1a4c3c489ff0b56154459c8577018a03a420f830f05fe49ea10cc02d1ab500a60148a7283a700b404440619282194c23881d316c500360f38aea8013003400487c70fbe018400a40f7805a1f940444061805a022400687e500110036030877f01ee00320b3c7c102cd08065478caf14d907fe1828ce3062d06ce5718576833f288422b8a0081ef03dc40a877e81ef03dc42e4195860239c4090408f811e02344e5400d801a009440a82a682cf1a3c37e81770729052e42983ff24ca0e944b1409780122982026c1950135005600a8ad0804f0de447540258112052c026802502ce2a743978c610112052c0138a27012e29540b38a9d0e5e1a2c0cf8399223e0c3439d851304061ea429d92b91ce644120cfc0890296128c0b3c025009a009c51380890296025c52a88f1004e289c89280890296025c52a872902ce136489741678f12059c53480251536009c5138089154e06643ed893f115e0dec271805d19ce22ac46f88e7141a067c10089f1036607fc1e687b507de17240e48dbd151508060f488410c0e02ea0ffc0251536009c5138089154e066449f837b0f1229a40d981ff0d46014c2e441ff81122a9c0128a9b0c321a5440041b381122a9c01281b3147e072454f8eab1eb106ce0938a9e833f283436d8789004e289c0128a9b061a077c10181e913e201140cf83f705ba) (ReplayFast.packedGroup 6 0x10762d58d4f0236147220dc38d075e0cac19490d509a50b5e1ec82d706d713cc3e242d78d1a50cc1a7835506ba090c16b84e686d3205c1b583691a0901de03b8b5a81131074044841a89a721343de829489730ebc6f88baf21aa0cac197835728910936069824d19b112c631a8555001d12ae300879c893f073c0c4449d8baa005224cc5eb26160092246cf0d1afe4ea42f6446b8b822eca20dc7db00290f7e1b683f8872f25645b085ec86db079c0f0896283ab0ebc17e8b228113022420e41bb86b20bec2b58587018a03e4965835102ae0964121414f9432074a091c1c30e2600ec17d81d31236114416982690c160e5c0ea835722c635d44a1814f0e2a1c8438f812306da2afc4fc81bb1b7a11944ba414f9aea458c30586d7156e2ad44fa8fdd0e321c5c233814e872f1c4c48d845105f60d640eac1d322c603e40ea834e85a7174c0e941c3807e1c4c01d81c307be0cd41cb82d31be219ca1cbc713066a246c1ef91af1026182402b82fb0aba1f14348841b08221c4c3f9871307323c6c4ae890f09f61c541b685250cd62aba19ac3df235e023404882fb03a61df42ae87c50d1e04845ad8355059e37c438684d100da06243f983210185070e01f803b0b021c4c17d81d301ba0cd43a4878309fa145428d83971236070c65d946709f610f4348444f80de519a0e1c01117aa070c23e8da706da40442278ac713f62abc38d85f50cda3acc06886a2889f1c5455f8aad01961afa0e1c0110052127c26f81c30bea1be21cbc71305ee20143f543358a1e1c4c06e833486db4a4c38a834b93f607a4557433592a219ca091c715155a27e45ca8a1481bb143c17d81d312de03742a88e71010e04840618a870b46073410383d9100a145c0c4806b069503764b782fb01ba164440289250246277c1a740dd9606143c409820701ba1efc38484c128cd0376409820712a20bec3e2868f0242168c2ce84730a2e0e14424834b0a420374597432788e6168a134ca930e2a2a3a008c0111509095627f846b1186232c4678875021a3dec2f087e109b612e20f8c5350e5a2bec3a78858815f17dc057409f8e321c5c0f384d30812027a0cfcbd903c214d439681d31de61fdc6ba845b12da24744d782c5193d040623580d710d6232a051c53517b2028c39681e104d100ee0808a290be2124c518803b145628b449381d30fca287c0f8807509be34c429a87490eaa288c512819f01f206541b68a1d0c121f4c051872d04a9067e2f88493146200ec51581d3020228a451681f11a62289426f8a2321ee249c03a87570eaa14d423e819f08aa320c24683270c12176c2ce85ab0b9d0c9e29a8bd901461cb40f08c550e4200aa0f8c39701f20c9c3a481f0864f074c3f28a1f020228a451689270d821afc11483270c16263c6d88a1c83e328840e987e5143e040451485f1092628c401d8a2b145a249c3aa875703e21824308896b0c16176c4a885e305660c9c50e8a230d8a0cd411c8eb30ad210a4430863a83e328840e987e5143e040451485f1092628c401d8a2b145a249c0f88d7508ca082c05981b103762f72059c7570eaa1a742e488bb093a1a5c390878b0165082e6ba84650eae3acc656890321823e243c586d10d3a082c32b41f18be2124c5188a2d0eae1d540808a2903a628941598a231d6617d44818cc303e10e5e51081d30fca287c0808a290be2124c518803b14561ba451687f722c6289419386bf0ae21d243aa82b314463acc2fa836d0ad210a421889030c121a742d48879119e063c166436d83a61f9450f881312a20eec19c8a1c864f074c3f28a1f14420c9c0808a290be2124c518803b145628b44938a2501960acc51140cb9d6617d42b48429120611a416e88cb1182032c2dd864712690c9e0808a290be2124c5188a2d03a61a842338713144a0c9c51185f513110c9e546912e85bb11a446188cb0cae07042dd42b3951a169c88f828f93a20872134c5c904ab191c62a41b383a62d3c54685a7040e087440987370a1e3aa413f84d10d1e1c2a0cfc5a316c62e5c3048a2119222792080c1d3198220643bf85f0807f205c01f836a8077074c272803a81fb2f7c90040c98ebe2df201dc03b1452074c40c91051981011e35986b90daa25fa01dca31145a249c0e9865b0076288429a8d31144a011c03a874913aa1cbc064860919ae19ac2fa81e9144616ac4f240c98d161c2c384814d10260e1495c81ff290d01d629a8ee30f261e64171807508ba028c30885e3108a032400681e91dae51f2064c66d1fce02be2fc885280eb14d43cc82e326d63b8c24684871dae460c0644047946200ec510853503a6011c12380af091a121c03a936b0f323b5c8c182e301932f6433686110c1a17e40154075946200ec51680af19f628bc397868b0e920acc03a40af83a600ec5108a2d146234c4512845508ba02bc4ea872f00e902be29a892726d61e6417180a30c12184469585e914461eac2fd800d0cd9028e29a866b1de6003203ac1d3007628845168a311a6228943a489d50d162b9c2ae85990f8a18241478cd70366334a023c1d3007628845168a311a62289429a8a010b2e067c76a841f0e92275438984870d1611545718709257243dc13487c48077196c5188a2d124e074c057803b0146032450082eb008e289403a825504ae35d48b182310d7a3b8c659829906da)) (q (ReplayFast.packedGroup 6 0x3b4155831386261d043f942f985de126424685768557069401e424b8fba05420c4c49f0cc2062210dc451048907de74589eb0a6a27ea0eac7dd211902d64a1860f0c2218341f389ff149a2b140f488a3026e04f407d848304ea1b12033c32f043616da031c60b0c1e2a6201ec03d25be39043f980ed00ce45d405a84a30632018c3478b34816b019c8ba91f5016a13cc28940b5807a39043f9871300ce45d48fa81d3083e1cac34b8a6d151e34c455a4063a2ea074c96f80ed0fe63904251817706320ea4347840b1976018c8d4808d03ee062c0d54069865e0cac1ab824a80cf00f472087f325be03b438984f30afa01a469b841f06c900f603391e9009a45d43f787f307c61c4c0ea82fb16660aac2a88cbb048a01a41d48577018a0be401e8e9304f21a64101937d065202d4403859306aa08a41118b0b13f629cc5fb8a16816b013417d855123d209140628cbb068a168c20b80b4807b03143898b3305f609142a88cbb0b020ccc0e986090c221834191847f007a11542d1834504960ca223fca7127f62b1a01ec03d097e33ec3658ed5142500f64fd8a7314be00f450b434581f20d144098749097e36fc4fd4323818a1544599937d010e080c20b86990b4627d49f08f9285f3020c23f8e2a855713cc17d87c500d2144a0eac1d50ce509e65368ab927c22f62122c27905f10756033804d23d20f8c3f9917505fa07548fa8cbb009201a418d83a908fe091412584ea848b0aac191824488ff074c04687bd00261a42155c2ab232109e65568a6b155e2aac67d847f1949075617e80670fe61c4c8f4804d22ea09e42a581d504061a6495242798e26074c18c80c522d209e46c0851284f343dc13c860b0fc23a4a13cd0f714d629044f982f904f2040c625448589ea153a033c06705f61fbc3f984850aa21a0c38344858fe61ccc3f780671666121418c870308ad12168e192c32386078e97b87db279904e626485f080cf1c9c24b87f323861c4c39980890d72293455e89ff12b629dc567927b15962a64081842d1a1a31ec1018a6318ae0314033813905c2078c24287930f361d3c429408981d616f49cd80890afd1ae64b086b88e67248404d4727864a1fbc3f987130e662af434b8699083e080c3934733864a1fcc3f784570e821c4c399914504061a649154733892e0c943f987ef08ae1d0428990070e650c661ee8318892f1cf48fa87430aa216942bb87f31ede102c24b4743970603b48a6473d864a15443f787f308ae1c4c3838741083e401c39687338ce61f74292472d8d2e2af2395c69715510c963f7832508ad1c9e38384570a2645143a047078aa215f42bb80ed0b4a1c1a382c0870af915ee0758704866b0bec4cd8b8281bb0cd406e44a38fe64b7c7b780ed0751112e78d83af09e61d0c224857b160a15f2207c6ab01060b3c7154319875215e4044c40f1edd00260048089034b16e40524089811235540048819002a01340d280ed25be0ebc78d87dd05de131c24c42cb8b4a0b7a0d2c819002a1f7417785790afa025e33890070bd5002639380891aaa013422b809701d6128c59c83a300123c6c38283e903a634c41a6400981d60c643f98713001203c42e08b230afe080c20f869e801303ac59c83a300120fa4604834c812f1c9c0448d5508ae05dc04b40618aa20b2c0308e70812f025c0e9406380c6112c5ff4177875e0bf45e6807325be1cdc0fb80ed035613cc0b38177034a15f465d843907b91c9e8f4801501121ca45e685c28e372d3c5dd861f0a1e44fa38cc5a701490e36279939a809b13cc04d804d071a03b45cf94670fe6112458243258e7213cca33809b009a1fcc036806f064a1cf2388c77320751c365e687ef0e0f1d0422b470588863fb2138c7dd258509b6024831b04e209b41208dd88e0703b43a0427180920c6c138436b85f60daa380c7e105dd04ce0628133235627fa37ec75516f91be60f188528def0bbc3798fa5004a17b427891d28de70bbc2bc857d0ce213c42f546e78e263e1a06cc86101b11b9630885e884930f1412446e3918e2a92370c60b131d117601481d31b4e1a5c389891a8053074c17c802908ba0b4a014ca6d00521a5a17ccaad05f22aa222ed2290a6a121c247894300ea11743a586d70eae028c94987010d361a5c3088fe70bf2541c01546df8e8e1b7205ac0b518f11b76038857903521fca36cc50f0b4e3aa410e43718fba0dc21c9c025130e0e4a0d0c2ef25be39040d090070af9181e30386d38b3e23921b8c2ef0fee115c3f787eb07320dc412793f70efe47f468c45198a32009235cc7db27e5051e36781468d6f1a6453f46b18d42060a0e6c1cd08251a86267868f0e1107fe38581ff0e1119fe141877d0e15158e66786c10d7e08ec2b14659a67a003c1d586310bd5191638484c700e1025e3f280968be70eac26685f18c5e17aa2e7c4c70bd5166e31b86468b2f154c2f5452582f60092189c4570fdd038e4d680e3088e1b5435b820315ae0314188852481c726b434680e3173e1fcc1cc86d5088e1aec10184f3009a031418985258076346228ed12f049d146e0c185ec83971f74177415583960d520a2c6850cfe46dc0aa81448a2f0e443e185ec8a2b061c0908aff0a1e168a273c7f305e615f2272c3ab0bd512de0c187f30d1a12dc88f44db8d9e17b40c1840d881a17aa269c5511ded) (q (ReplayFast.packedGroup 6 0xde0048037006616e400480671706025c06281a5038607d63ee8156834b3fec7fb841f0019048e88f83050dbe41e43f94067834a00cc2dc81230386019a0e2c4f30af1048e3ee812283870a3c1d8821c8247069401985b900120bbc2bb857908723e9401285ed099a18c40078123014a0c143de41a5806616e400481d503130bbc2bb81778af23e9418c40338066054e59d8049a0e219ca019c009006600de2978015006e1f7404b4037880e0df45a283a2806700cc0a981770aa22e0c2d28577006e3904345872f01ca11240d4807105461c3c41c84d0806f0314024800906de06241cc902d06360b24187803683130024024836f0fe61c4c945831b059200dc3ee8abd14ee2b3c1a18a1a82ef054c0198009128605dc72083990fba28d44ff8a77149a2a6479390570206028419d90590492372432b41778012250c01981770fba28d455e89ff159e293454c80671e4e427458f80a102060f1488f85c9189213641bd41778012054c374803325be1fcc0c687130fba28d455e89ff14ee2b3c5268a991e4e42746908b1f01420f1441789af02eb14c43c94157946a349c531415383aa00ce00480970066054c0ab8e4082a7002404b815302af029409141538066002404b87ef25be03c4091c24f00cd03c6177852502f6401c01ed1d30bd900ce0048033014a19ca019c0330012025c3f787f3173e03ac0bd803c81d70bbc2f6831923a500ce0048097006600f4052c2ef223e1bdc5a88f2d1e9e0092019c009012e1fbc3f98033007b20dc03387db007a2a4a04bc2ef17061564043cfa50bd900ce9e58033147227ac3018a768067021c37b87470516371438982ef006600f41dd86ed07263e948fe80970af100f601e808793f2291c56581030f6500ce1d68033007b1f6c79340338dda4f241f683a70f2a1e6c3fd874f0a6229342048248801300f478d83b5076e112c00480eb0af647d40198087014a0bec5198359040603c407c812321ee2a3c6f7857c8247074c8b1835e81e30d3c1a883e1044a07d412c8156814b00f41d78009006647d40e99159007a3c6c22580090af600cc8f48087075e19cc37481d315ca03dc044c1d30c1624bc52f8a37149e0d1c0cf40878112246a030ca77153218cc559404d95660f0c52b4033807a3c6c00491f500660ed41d780a51aaa115c125873505de131c2f5802516c2073c3b991a680670e34004400d8fba49ea004c03d1e36112c1d78309001a0bec00481d323d200cc0268551151a070c0438cbb048a117420f857d018a0bcc190826d038a03e46df81f6809b00f478d800d009a110c17d83af0ce639c438287bf06d5013601e800d001205d4019c2fb1e360edc40c891b0bde13e427b868720da07e4342863d0c7e081c2c7891921a634d498a857c80130184019803d1e360024546847d09b20ebc1cc804d070219cc6aa87dd08ae298c54c8ab30f120efc790806303d236f43ec866a80c300f478d800908860ebc177857d0932131c3394009807a00340308009010e054a061c5290c1a19aa043c55105f60edc1d78e71010e1f1409081890185002601e83af1e360ed400682fb0012018433985510e7e131c73885eb024218d42588711242a4c6a030c03302ed01361c087dd238e0fe2004c03300120dc42b64033807a01848e1803d075e03c4019824b007a0ebc02692c3078649ca078c03d001a0ebc19a8672806700f478d84d90732250c01984a70ac20284076c3f707f2077437c40a18fba29dc54c845b0c3a1612019c3af009a19ca006c03d1e360ebc1cc80ed03a647a4078800d151a00cc2a693e7024607a44a183ff0142179c51e8cc3163e36f4057403390ca0fe40f48032801b00f41d780ed23d20e6478d80f1001a048c9f3854d1286074c0f483ff05be002c1e383bd149e22b45ec860d015d05de01e81759e360f7416f400d89b205d44a181d307ee0fe457281e9001a27ac37e89f682eb2abc72489fa81430ef40504123a68e297a078c11501db03b401e83af106e0e6407887dd248903c607680a51aaa115c01e8f1b075e20dc1cc82ef098e17ac01281cf02c61c44139932b24861f7c9ee83f881db00f4052804d1e360ebc16587dd00cf27fc0338a4c809b3c6c1d782ef098e126402640a582a600f204dc2ef05f215e2033ca6318a62a62030cf1b0b720b7a026c2ef0afa1bcc75c403d809a0184075809b007a03c42a5806723d245d43fb832f0406170459986e90fe615fc4758713083e1a7c5548a431572284494087af1966094435382c30b6502864f4916d14a5018602687f325be3904389872901da019c8ba806105f60cbc195820306ae512404183ad0d3227d45548ab91422149c52c406180ce45d402692df01da1fcc3898e41007a05dc2798061014a15f4005841f0872250419782030d3e2672033c04d25be03b43f987290e2639046aa803d08ae16e42bc857f05de028420f82030d3e2682026c03d034a47a4026806701e203ac2bd87f302ea1d1a033c1a5009a47a4033831d05f60cac1ab832f04060c2409186990645019e18e81a5009a47a401e84f30fe615f422184390e8e2504033431d807a1c6418e87f286472ae450886d719650c760d2831d081e19ca18ec1a522ea022c06281d315ca0aae3f089f9063a2a4a0d2c03d0556069419284f30afa10e44a08c788633009478685ec8557) (ReplayFast.packedGroup 6 0x543398635049e533c3b987290d421fcc17a87a0809f004c004800d06ea013c0308a35045615b45598a77025607a43c480c3010e2b2c394806506660c046a78195158a023c3f983991c920ffc1dd82bb1d9e0d540db837304ba06b43b98092811f182430885a308aa1afc2b8828680cb2acc53b81e9018615b43c48abd12b629348928ac5024e01ac032808d82ca09943e94065825618442f488f508121c8c06785f900ca02d2043c7e1009d020616089c680d717dca3140618fba013e0098009001a159400a86090c6a12c4030804f159628d44ad822b157a2acc66181e90f0200f47ff8cec809f00340098009002a18d4258804f00c31dfc14184570e221ca4263912e809f00240068013002a18242b28d1911421f6c4a78ab7224a066401e9293167203a40628313073201aa01ec6671f4e181a00ac2250bda17ac2d58fa5200e0ea2009c015002605443ee8013802a19cc00a8013001a002439487f31b52013c1dc82a3034a15f42bb849907ba133c06f40158026003400a87290fe6447c01980610fba00ca01bc68f098a1c22019c4c7004a008635881810ee500560108acb0fc200845658009146a003455e8a770f022a64559895b0aca00541898399223e136418780c50af215f41ee9007025617ac000860920023ffc7c489b28043003494d401582f60c642be857701d20f72009c013001a115c2b680150fde1fac57887dd009d005600483f48027003422b93f70afa03143f783990efe0024035400d801200cc006802122ea02e4158891b160636a40388747035213cc2be84410d4a278a006c1530066003400985a50aa215dc56c840b01be2e0a009c00d170616942a88577006617740048fa51a3a004c4b980e5089212140c3868117c2027433983d50f2d004e0048033001a2e0c2d285510bba34740098097018a00240fa401397063e942d285510aee004c6a7848508221a0404e83030d210036279800d0012004c2658009001a004c2dc8579018a023a009c5b90aee10e42bc897301be15dc21c844303863e94091400d801a0e8c1fd801507d22f141a6400d89e6003401b8013007a021c00680811c820e640048a3512b62b3c54c8a7713fe0b9c8fe845f061e107c067848b090e04cc097852b0a620fe41ff858b037e214a043c013049d02063398013801a004c01bc5bd0fd9004e019800d0012004c138872f1c820ec488f83b3089246b4076857c802744140528e410fe603ac0bd8b9e801b13cc00985bd001246ac2bb80e9083e401c01b8499001a2bc496f8da907720a8c0d24037802616f48d5803706f209c201bc0130b7a15dc9fb8033200e0894012862f006e447c21e81f880d70c3c68c40378fe610dc3274013806e004c177803d849e0542009c03700260024019803d00d60e646d480870afa399420080810e92093c51a895b159e29dc55e89ff14c60c348929057041a30ec31d86370c8e05d42304081a326401c9c78ae3130602046b382850fd2024404685490bb20512043c009006e01ac6d481a90dea1134043406b802600dc01e87ef25be1fcc036818d00d61c4c1d680f1018a15f42bc8e650cfa06ac0c5808d035a0a149c78749049e2b3c53b80a10f261e54298885281e300dc004808f849e055a043c0370012021c51a892314c5021e01b80130fba00f6004803d009e36a41dc8af105461fac0d2857d23a6021a027c1a9034615f48038024807b1fbc0279007034200f2027c49916a617aa01bc4f30012004c027837500660ccc04787f30732447c26c87dd006d03b63bf867d0cf619c4076403797aa2b3c54c89ff158a028458f933b036e00da076c7f30766447c7d28575208a0c0c5d284c1001e0f5c0eb408f802600cc5788b310602059c3e2404f8efe029407892de802700240098189001a1f3482340138ce6002401983010f9a004c3f587f30cf60294006801f083e15f43f9911f09b20ecc1cc80091f4a15d437a8ba5009e135a009c713075a371401983010012004c1cc80a50fd2447c9fb84d909ee15f47d2808f1a3a1a142ec804f812213f44ac83bb006f129c076856080270c04009806f09f215f47d286fe80270c0403882a5072a193c0278fa51cca004c09c403382a600cc48d917503a600dc59880d98fca008a01bc033103200dc033d1050ce500de01991750732002401d891b05621d1c27c84f323f900ce01985bd01b200dc41285450d1207bc3a087ea806f019c01b80150396005406c80330b7a07142e14067893a00de06c80330b7a002401b8a35040e019c27981f6840f16f44b984470c922e7c1b041f7a356031407490ff25bd07162358b21225d00de01980d9038a00dc3ee82ef235611ac0748af10a3907160e5897281b3054c06c8033002a17542e185bd03ee081a0d2d00723261c3a06cc03301b215442de812b0fda08ac3ee85590449036601985bd01b213cc3f640d9834a00cc09580090cb615941228a35149a071441b8a6306720e6c5c5830f03222ee47a580d8838b16f41c192df07320c3c06281c4848b06940198207049d089617790090bd5081e2de8383111a1dfc96f911f0fba07e606f86f2834b00cc2de81a5258607de0e587ec834b00cc2de803700cf2b2c93d8701208d00de00480330b7a1f7417791ab0aee031420f92170fb6323455b4033806616e401b88250a8a41b434481a72085))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa046c0270ce5021e018810b22c501ae232809e804f13cc01340398b5618b42cc8a0b15c500a61b6866d0cd617e420486e4804f004c01c802705662a3488f8b4f0b4e425c0e986df09aa1c6c182843908e211da013c0290026425c004800d17aa00e401d81d314da2aa455a8ab900ea1b5c01380b5010e290a014c009001a00e400990970076074c0148027083a01ac6c140278b561604013406b97aa086c2e9909d012e14d450c80750dfa1d5c3a580a306da291c30880910cd900a600980090072074c0358029010f0f646a78301032a39c4767835506e6090428a850f04fa2542035c013212e00240068bd5007200ec0e980870dd202345358a73147227ac537909d03d201ac01880650c2218340a585f9074e033c2ef819c811b2f540e987f7011a2b940478a4513ce01d437e88ad0eae176c051408f8a6a427404786fd0062025c051836d0bb619b2047c22313ee184430681e9115a499450385f91e0902365578a49069627ec5608127018601ac892808d0c22171404740878026074c014cd830012004c01d800d212e074c5ea9125005210b42e98ae5010e1824308860d143201d43a4874b10260eec4638757247902d65368aa9157214d44a393e104f20c5c06186110bee02462fc814a810f3a4c38a81f08073024423e8013212e002401d81d3001a02d41af803912762a3c54a909d21c62a440438a3d06020f64716826713de07a433581650a5a224446080df19ce1a6434b8935041a141c58640df8e262fe2043c93b024e019404389ee80cb02bc0f480650cd61afc3c7819a815f199c33289890a660db2032c1e903ca19ac0b286d109fe198a01cc00d0012004c04880b506be0dd40e987f722c603e403287e116f200e455a8ab716d2037c521830107b20d5456d834f0452090c360835d0eae27d457b93e1163e02bc0db83fc81bf45b404389f48073004c004800d16f2019401d8091016a0d7c0e9916301f2161423e85650072037c18083d906aa2b6c1a782290486091c1ae80e50d8202ce2c28465016602ac0f08bdc81cb27dc031909d03d22c7c5038dbd10a61a5400c83ff07a61a6a06fc0390026003403280b501220d7c06f8009001a004c0e9858508ca2da45bc916308fa00ec2b28063213a027c0058f0319d60834282871f0c8e006431b8f89038a2f5a06fc087268500e60098009001a2de40e987e100ca024405a835f22c603e42c2847d0aca2afc232809f00720c041ec8355069e08a436087490166254458f8b6113f20d741214065801a002400981d3016a00ec048835f08fa425c4a98ab90fc244945638ac116d2019404389fa816b003400480910026425c01d81d30c1205841af860b0c22183454787e10bb62a4c54880b500624cec51e8399060225440398590816b427449d847d0b9217a42f188b9118a029434c8697041a141c35f8749016a0014213829d06da0e9c0f9866c816b24ec23e8565086618ec50380a713de1a3c2e0896704390296323871f0552231c0f383a71efa436a04dc3a70c8d024604d8009001a004c84b8b7903a62b943f0809114da2a3c55c8c09033d024604d8009001a004c84b8b7903a62b943f0803b224a02445338a951de6335c5ec85f903c21024548869d00e9024684b81d30aca35d48b180f9245a02445388a6f08ca027c51c830107b20d5456d834f0452090c360835d01662c7c4f5409f987e042405982a6813700240068013212e2de40e98ae5007605842ed860b0c22080453391250a6a19b40f38a9100ea1a7420480978e3e318a049cb6908ca166c282409183a6018c8b18d7518120052031c1e70bf22ea200ac1d31de62f640cf845b12da06c404f4013802600540318a63157a02443f282ee8123002451a8a6307360c3c06280910b4e15e2048c009146a298c1cd800d061e0314892856d0f124aac1238ab315321f94850839b12b615942bc85c113fe07a461b8c3b007a077c1df8613136d018e0e580150b861f7400980630b4e002400a809b0af2031412787df0e523e1c50f40638fba00240068015002615943398061299e2ddc12790670fbe1ca45298a590fe6161c0cc9125073203e401e830d061e07640f48b75018a0c1c4f440618fbe4dfa00ac4f300c200540098a8d223e3fdc3f9841f0e261cb200ac009001a018455e856d0f122acc4ad8a35002611f454c801500c61f845658ac516d2449403289ff010f17040e2406583d201ac0f286a30cd5005654c800d1566256c0048a350aca005404989ff03d20194526830101220eec46380971c9101960f48103224a312401e4061801a01843ee804e80c317543ee8013001a0024027809300c2169c0bb8ff680c300340098093009e159400a806500c2250c043830101220eec3ed924103324a4c04bc3a50079024e2e0846b0af2447c07483128123013c0048091223e110c235857d1f4a0e5a048c31302f60e42043c00d0fb62a4c52393d70b0a30fc1e8880106e2089c285807f1e310196006804f00123462027c77f08ae1ca402787f280c30034833404f8066447a00ac0090c1217b40bd8313223e110c14f4013801a004c2a88fdb1fa2072c009c009001a004c0278061146a298c55e839b061e44943f28ab312b628d42b28065002a27fc30481e9019e00f2030c7dd00c1019659c84d3200e1262030c04f0b860034004804f0026) (ReplayFast.packedGroup 6 0x36e2639466812b001401180ad15122b3c04a8abd159e29dc562872d0d7e1b04390871f16ba116410181fb18da031400d8c571469025600280ad157a2a2453b895b28b602541dd80970aba1cb4390871f0ae61154987840904922934180826f13fe12e4058cbe51469025e1628a8912b62a6498780ab0b9202c204aca77000a2a2455e945b015a025c04a8ac50e5a1d5c390871f0f1a1e2c2b9848f08aa157413789ff03260ff40ee802a812b00140568abd1512025453b4097800a2a2455e8a4d158a38942b9409595322b14396845f0f1635aa011c0230185024e17d8357043e172a027c5530026133c04a4023801a023c01183c30126003432d800501b6013c5288a5901be293a027c3bb079a0f2c1e4804f012e038c1808e2d0fba15642a980130bda131c0bd807081c70f2432d8a4301be28e204bc005147603ac5118a7f213a299449b8a8102b61b0404b85e90b9204a42048895074e372206dc7fb0045013e1e483cb07860f341dd87fb01b6038c52c8a53125e013c52740e3800a196c071893314da299c51c8a6f16de03ac5108f1d01db165407440eb86020ebc25c882d25bd038ea36865b01bf1f7400e40918b92214c3238794809f10bc827930f0b92191c0ed4023801a008c04780c28047003404880230fbe200452c87dd0c12013ca364023801a024c04880e301d61f7c40087dd01be008a075c65b0fba165400e893314ce188c498913901d3076c429872101cb1cc43cc401d8b2a10bc5a18b4716ba4c3c3028721003a1b4a071c0db000a4e2c40087dd01bf182402740db800a515a067c647018f14dc429879a8123024c3a98ab5012600146e387530121030e3ef8022812329bc3ee865b085e2fb42b4859516ba02445a340b58c4e42c2058c6470d2d028e5788644813f1394267800881274cdc002800d011e29cc54289530cb62ae421787dd168616545ae847901234c3c14c87b0811f1f74046c68b0e5e17cc3f98659098e447a045c7dd00c31564027c553002617b4263817b223e4b7a01cc2770ed500360068672802b188424a40138ab2165a006c013001a2b2c01c8ab70fba005201cc005001a2a0c0588a711596253c32d8039145e3c743ee82a0807300140068a83029229c2006c013001a1f8400ac5590aa600542f6837f02f6453200ad1050aa600543f985eb223e130c004400d800a1f6c006402785ee12e200acb9f0fd205ec28b401383c64b0a006c0ad24f5002e86a907480130eac28d40058012004c01d87f7001a00140058027088e523c00a872f0d1614ec157804704061c2c3a48591035a2ddc6138a5b14ae297c50282eb19663b8c128852d046208cc0db8b58804f002c00480130076001400a8027009e018407b868b0aa22ddc39781d314b6293c03a87490e1205347cf860917b207a43d0803913d101860e987e50716296a027c0150026124c0058218802b19cc005c009002600ec002825f000a004c004803b002a046400a800b000a111c00480130f4200ea00ac015000a004c00591050fd23fec279844703a63dfc2be85c1018a103c155808a802b001400990970016038c004800d155e2aac5878aad141e2d5c5208301161608a47fd8cb505ae0dca005c0050012004c01d825f09e6001400480130076009c092909703a62e7c0c68d830016005487b400b973e063488287e90e26425c00a804f011a00ec8fe857d018a15dc2698fa5177e002c18882971286425c0e98061024e023c29a836704a617dc014408fa12e0b4a046c4410d4a0c1465d406192962b0455f853510b2065c62a874f05d200a425a85f709da094c20f91fc809f2a4454a8211152500560e9860b1a62458c6ba894b002a2b02013c00d06be004e00280130e72013c0138447240a2c043df84e6804f013c125804f004e00140098009001a018453192ab184e1b3c10187a90ce50186004800d009e0bbc00280130e721fcc0308da90fd64cd40468635096215543ef86730ee6549c2a3868b0e161a84163827f059e1edc36e86cf0b5613745028349106e2d02046c2ef0bda17ac0d18f9f162a168a030c0611351013e013800500261ce40278447240a1b343df89b4809f013c01380130f120014046808f0aa202444ad8a77158a08ac0f480c301262b2c3458d4f149a049c04f80a3078e453a051c07f11fe158a04fc0c701f604da049c7e1009d02463ee804e811f157c3ee88d314ed0236027800d15c9013e013800500261ce41778124804f009c00494ce804f002451a87dd001a0024177804f1a31004e006800508ae3b6c0334005804e004c0e980051a8901ae32b863701b63912002c01303a61f94004800d0026074c01d802700d619cc2498bd515ca159452d8a5f213a0224527808d14a60014305806316d202cc0018007041a070478a900b0d320064014800111aa3e443c88140811b169c04781b308e21df437740058aca294c046860b22c634c45b480051f121b9c282408980ea1d5c044408d94a6182c6ba916300c634c4049406b804e002400680130076074c035808d134a2f548928ae50926074c3f28a3714b6297c093808f0112293a047c55103a62a342d38b4f09a2087439b86d91d52167408f800e811314d404b86fd005101ae0138009001a004c01d81d316ee0234374849315ca27643f281d30aca294c51b808914b6182c6ba916308fa)) (q (ReplayFast.packedGroup 6 0x3ac51a839b0fca37242ca801c81d70ccc1ab84a1083e10c42048893047a1f94845871301d6519a058ccb305d602c2072c95b08fa196c0768f1f261e44e404c8a35083e0efc17585e3143621140218ac51ed61afc4ff84550b8e19440228674812f256c41b8a4d227230fc076409594c600145678a991512256c006847d0cb61a9c04a8ac50eae025c50d82eb0132008c1e083fd036a125204cc39f226e0ffa011c5c9013e016c01140978cb6298c544895b012e0f0489c8945013228d41cd87e50b2a0f6a04cc65b06ae128421887e50f62327c2b58699018a080c96a4097848e196c562875715322a24353874912b611f434e85e30b9221140728043012e107c2188023031a3c7c7b58af1146a27fc2e38651008a14fc01b84fb0952130423d409592b620dc5269139187e388c4a2809e80230dd40038005157a2b3c54c8a8912b6002c374800d08fa196c0088099158a271c5b7805501ea286c17582310142025407840f595322a2402a8b6f149a0dd44ad847d0cb6091c07a8a3501ee03c42ca8f1d08120dec449885f047a188458f820f0b0e27fc06280f90b8e0d744e440f785c62f7c1d380a081e306dc89c809e81330014006800b000e2b3c55e801115322a244ad847d0cb62b144e386bf1fba00c46678b6f131e01542ca8c3f05b618ac78e809880230dd454c8a8912b61ba423e865b0d4e03c45268ac50eae03dc51a801101ea206c50d82eb002a17240db9139004503de3ab8a9915121a9c4ad909d1e3a165404f837b10be188400a85870f1a041c02c40f5875e08bc9be4015815600541fe40f192b6196c56287570b2a30fc2e4802301d3063478e8af1179a28d2003c0070185039689c864718e6238a051caf1089e028a058c72101431054072409f8bd21724204864718e502761e582e32676064c20a881c800f002c374809f014202c404e8007128e2a3c5158931156a3c7485d80df83b601f40c283a505320c3203ec4e90911001e04e80b10142027c005800d08fa196c06f893b144a1f7478e8a910d7e1b04003807d116e142427f8647232e2004771879911220fb4a3f40078d821afc0748079079a20040dc81bd036a0ce469483fd00b20bac3238891118208f4003846881d31b040748f59126a18a4474864681d3026c41e919681bf1f744988595000a2fb4006847d0cb6037c51690bb01d2063489c930f15e20eec376841f060238b403880eb8a7e038e26384fa81bf427478e846101d21ec443886250cee301c59b9197021902c6050809f001a11f432d8005126e29fc53c809d144642744988a810d8242ec7ee885b01360f2c1718799082a1d3204dc5c902522254845809b1b91028604f800d0ea602740508ab50eb21d4c23e865b0fba1fe43fd8a9112963d9c89c909d0b0a16541a0846108524312050c0051501027e00586e90cb600144a98a851572027451887dd070d027600587dd00230ebc17e92df02f6027c3de8e2f0c5e003a005c673001a11f432d8005001616040088acb15122b3c55e871524f610c40bf8ac50f261afc45b809c8023003400585ad000a02c40508011130a49e43ed8ab7157e2f0c33c8455148e09344fc80cf8aba09ba058c3890143003400592f724f2160423e865b000a1f6c5418ab7157e1a5c3c98bc3116e10c404ec5070a6e231446d4093800a0eec9eb802785fa009a005c00d0cb600140058093014202745658acf0e2a2af2050c2691529027600580050cb600340498985002211f45cc927924561c5438f82b9157e4bdc85d893101d1024e1ba847d01262b2c5448acf157a2a640bf8ac5146a49ec65286c10d320cb421881fb042a24d429b88d70fc205ca049d42524f2024c9154095815644e2049c0931bee1e543c9893105c644ec04a409397da2e247b6909d0fba165478e86990d2e1ec4356400b979a0ebc17e80051b8a024c5658acf157a09ac686820318ae0ca41b1800a81270034002847d24f2509497b8dc50e26196c04983bb079a0f2c6f882a500e213643c98095865a2c22049d2f70cb637dc3c987951262188c89d82e31611008e46b80ce803b006c3d8856a801b003400280231512007404a80df07760284720809d1a3620dc1bb82d113fe024c058409d87321cbc54483af223e28d45f289ff013a379c29d409d8b621a2c95c843f0e124cf46288b29013a147c2d040df812a003400e8023159e29dc0508e4101c6298c3f2868b0e5e00142a980130ab2037c2f692b903465042071c005151239041cc8ed91436256c32d808d261e0ebc2fd8a3517ca0fdc1fc89ff05d20b442cf8a4d110a2ee419c40a1801a0074345872f0046107c29d86b304060ddc10f8a351926390204ac01d000a008c5448acf14ee256c006865b15322b146048d1f08be06f481380950142126c9878487091602a4097852b1c82214c1cc80e3110207ac1ff40e390da17241e2810c814302541dd800500462a2454c8a77001a00745628d1f01f21a2c397895b083e108429d86b306ee098412d8353106e293407a808c812b008c54c800514ee003400e8ac50d161cbc04a92b916961c2204ac023153200145448acf14ee003400e8ac508be409c68f8c09037a1a2c397895b0a761acc1018377043e28d478e8c271c82298c1cc808d07ee0284429401d804602545318005157a2a245678a770fca196c00e40df8026) (q (ReplayFast.packedGroup 6 0x1f7c5ea8a2d0d822f0c02a809d013e17a42dd807d119614d4283930e80571f745ea8a7f1502288c03380611e2a42743608bc30aa628ec22a802b1eb220041e68081013500ae30486190c36168c07c811b13da07a4624813b10a63aec015405ba0ce2f545428ab9158228c4360805b0b0202848608f59100219bc2ca83c9224a138c45788970157339c11e40a18d7e18642ca815d0332449420488af11860266283869680b72a140b08a951eb242ec02d4097800e15b40058457012e1d4c3ef877f14b5025e003856d0016115c3ef877f14bd016e0b08a951812430475b91250d46016a04ac00b000e115c6aa40918e5e1c2c384897f257214ea047c8011f3243041e683cb0a5a0242045c00b000e115c2b68d5501163c545cc808f100243041e683cb0121023e78a8b990c3625ac046c1990ffa214ca8a408b8c3202062968f9880fb0db43d5866c80cf24dc53c8615126220047cc8d5507963c542968a230bd242740cc840880c324dc1e49197114e186c6aa8a231e2a231c0a58853067d016e1b6866a809f43041bd85ff1f75002e005800708ae019a005c673000e15b497b8bd524f2002c2c09067008e1f6c55b8abf0d82015435f8f15009e28bc78e838f12e2230c02d83cd07961ff43688f9880b739d4453861b10a6141c1fe865f0ad1013e0038457075e19343864047800a4872005c0070ada49e45ea800b02be1f6c5498ab7157e1854077400b800e011c2b6400780162cec003401d815606dc1628080803300149c540138f020dea006c5fd1f79002e3399071000f004c003800b001a006402780c302a100360058837001a030c936400d803a002c006800700260064345872f0b5a001436a87f30f521acc1cc8da905e6080c21d8ee9034e016c15f830d1ee1016e0228158803b0034003800b003207b436a80c327610066339800b800e0034005872f179a0254720868b223e1114079400b800e004c00685ad001607542a985591a9e17442ce400b8026003400c8acb158a1aa435f84550fc216b40054019a4f2003400985ad246619e499f40158daa0adc10f94ff035238cc5cf87ea8027004c003800d08fa196c002808b12b62a245678a99003a298c0468ac500322da40308a1b05d6016c04c801519663b8c20a80a11a8214dc1df881080c31a2c36a854100c1016e3ab8b6905d6026400a85c91102235c03e805b073a031c1ff829903d6095c87881310d7a162203ec37b016201f46b240198e5e298c4ad865b0fe600641cc8f1b146a3c7418682030f5214ec36a841f143615a41d087b100fa44ec6b2408d8ce60076002808b15122a645678013000e1a4c006847d0cb6023404786e90e5e2f34562801d146a2da43a4809514360bac6598ee3082a14dc46c88f51b9d0256345872f0daa37342f2408f95122a64846808d959e256c23e865b011a2b2c3548ac519f62c2c5b780c1011e0b8c1758a1b012a28d478e80b1194a1c4c38b87f310a60e64055809709c2161a058d13b0e61025e50d895b0cb6160c31581b9036a34a41fc81af07320c4466c87f3018a27fc5cf85c703de050a047c4150f32028429b913911ae02ac16085c88117030c003808f0116030a04ac3af29fd022e0038013008e49e434992f70fb6253c5498abf126242ec0458d191e3a037a045c3af179a53fc0e34047800a37da00cc53f088a038a009c007001a004c00c804700f21b549d8407994c607b4030c7a91dea28d2023c0c30033001c009872f0dd21a4c006847d0cb600140468bcd00322b145448acf1532293451a8f1d187e049c5b485c911ae23cc00e874903b601f4392853726d50076345872f0e16011c9ed8e408033004c04780068027004c4ad8acb159e2a64526817f158a33ec3608b6f1cb2263c3f08a4d0cb630fc3154013800a4bdc919942524fe2fb47ee86250fb61ff441f8a468017154c2ac8598800f01e4006800b000e007400c8a630b5a1f942a98559002616742678120803b006403c8a63001a001c2d68a4d18f603e400e8ac50d7e11542d087e50ab100760068007000a006403c8a63149a316c63d8837157a2a244ad808b08fa196c7118ac504721d543f285530ab217b40b18c9f051a1a5c34c801d02262c64082839f01c100762f4802311123c7c6474019801a002c00380050116196c030801d12b62a2455e8ac5012e006435f8455012a28d406789ff049a301c058881b116e1e4c3ca85fd20ae0fb425d4019958a2af4544895b00c211f432d87550eae025451a909d1e3a008c00c8a1b2212406406983ce8033091c16889ff03ba034c09e881b003102c61268c070bfa016204bc01d157a2b140058007000a2a244ad800d011616b423e865b149a00c404b89c70d7e2d5c02a8455143602c451a8f1d01ca008c1e38339025a041441a805881cb1afc66788b708c61c4c38f801b1f0d02c600282fd075e08bc62b832906c643545d787bd07d6074496f4097803a2af4006800b000a022c5628a4d00622a244ad847d0cb61d5404b8023078e044c58c833706720ff41498239020a1e343348696812f00140748a88812b009c1eb83d505a9022e567807981860076003808b001500461fe8f7307f1001e0038a9900222dbc56240118016001c55e8011012a298c0028acf15322a244ad800d08fa196c04b80e500f20f0489c80b114362b144e38fdd128a) (ReplayFast.packedGroup 6 0xe6462183f905ca0eec1e087ab06aa17a4114875f0d910106020867280b71ce45f182b7028e1efc02d40418fb6011c0138ac51532001c559895b0016004c39c8041146a3efc14d8081181229dc02a8a1b240602142f48e210f560a242044085993a155a02ac6cd0e7201541d591e3096e1464237408185363efc4ad86090c2e015450d92030bd2178c4228e210f5610243ad8569180e10ac11682051e8d0106020800a80ef154c00580130e721b3c03b840d030d01de2a9800b00261ce42f686cf00c21f1434685d1281a11d40bc86410a221edc6d187f280c3154c1808d4f0d1a17440c1800909620f548ef40158aa635442e885cd0e72168c2ce83850d9a005424880770d760c7c3f9405b891a1262013c0470026002c00387db1566009c51a8fbf00b619cc2c08ac5149a049c4ad806100fa286c3218b411c422d5c1e3875f0bd2178c3ad87ab10e2330c001c003021d01f62a987390d9e12dc3f98399061a0c647774061958a293430480551436190c5ab81bd0a1a0c5202dcac5149a2acc4ad873915320a6c339805b0b0a30242328a77107e1b341dd83ab00c21f14346818312b22d8400440618f823794182405b958a29343048055143608cc982864280ab1ce41d584da804f002c0098739004d0116005801300831ce45e64027979a19ca00ec8dd0a71004e02a8acb0fc2001402a8a89000e2acc55e8acb12b6002c3c480272182007451a8ac518ea1e0427184091156004c33980411436015c4ff8045149a0c040e485d714ee08a45a386eb138d011650d87891cb20bb462085e90ebe032435f8ccf14ee115423186db0b6a011400d8b7f0959015e0698c6d1081004e544895b2182004c4368c750f021e2454c858718120a6c53b86a30cd607840f4836d00820a444ff87611436293408680450d821b6c1ae914911c10076013800500aa2a240038ab3157a2b2c4ad800b0f1219cc3f18eb702922b1400e8a9900c207a44ff808500ae286c5268ec124062d5c3af836c803b2af45628eb7061243044ad829b003a27fc0428a1b1d82480c1bd881d0aae172200ecac505362af475b90c112b62cfc00e805a80af154c03e8057096101861ba8a89157a31d418490c112b619ac0458081011a1a8c4c88a4c804f001402a8a89000e2acc55e8acb12b6002c3c48ac518ea19cc3f180271a323efc3c0801309c6102402088ab1086286c0308a77108227fc0478a990392293472c82ed188217243af9176811f3efc00988770f0231d42308617011e05bc3b085710d823f742c182371a5218ea013c0071566002c0028a89157a05243f18ac518ea18244ad8789004e27fc0428a1b1d82480c0478a990aa601f45268e7f168220cc2a187c8811f185c14d85bb0bd20db446f87ab0175009e1848a89157a2b1463a895b03d212ac013808b103a102454c80fd0d5e3922042c3632341009e1ba83090aa616045448abd18ea18244ad81e9010a009c04083d707aa1804068800f0ade04dc05680f9064d021655e8ac503d2022c63a895b149a3964047808d0812091c5a080851cfd023e0f4860101a219b41708500811b207427191dc81030c241ba802707760202045c71d2151010675b8fbf2212084c02e846101a61a6c18688df108a159c0204061885e2d0c5f2865d28f9016e0f48aed1c9101563ee922b000a001c02a8df702be4304005878900b61f6c4a780610b2a022c517815d224a29c44578ce7130221040e489f88117001c00280551bee002c3c4805b0ce6057c3ed8abf0b2a01842a9894f21821f7c1848093004e0f54258807d252602064a2881d07f101860038055000a002c3c48df702be1f6c55f8f59129e430454994dd05363adc0308a2f224a22bc91e810709490186002800700161e2402a805b02be37dc33987db157e3d64a6e8a931d6e03e486083010fbe018440086c1077608a425c835906a501861848abf0ff60a6c4a78945247a20742ab405b9bee19cc45087db2182253c55b93d7148e2afc75b8801128a0f443b38b4109c6016a02ac7dd245600140058789005601546fb86150ff21f6c4a78a2f01422afa02ad22b0056186430d8005000e182403085531bee002c3c4805501021ff418487db129e2afc35f84550b4601f43ef80f913f24a4c2ca8137128a0fe4068881c8103002c3c4896124561f6c4a78a47157e25145ab81271d6e019e03f805b86da22ac00840558612186c30c86090eba3b443ff806700aa2afc3b485e900fa016c4a287aa80fb325c08d822915bd016e4a285bb11be27e4949946307f202ec02d923c80cf1ffc30d86190c2a019c5238abf0ed217a44a287ab00fa04ac32a856a80fb251430c861b0b76237c03f88f713f24a4ca3180bb0e462d1a033c7ff0c36186402ac7650ec601542f4401398ea004a030d3e90055015646b8c7500aa1eac1bd807d06da14e41fc805b885e2c1a02ac71d119100ae00390668017001c22b800b1db6002c374800708ae15b4002809517aa419c04b805b0056015455a8a2b1f7e01844008f991eb20f34033852d0bd21b44429846d223901867df86190c361ff48b3806105c624d420a818480c317a403087ab1dae15a2033c5ff0a66436a030c98b10a64dac1d285ae80ab0014003856d00161ba404a906708ae025c02d802b17aa3c540458581011e3c545ea86190c36023430d86191e2a)))) (q (q (ReplayFast.packedGroup 6 0xd7c00140198022000c00381d3002717d45724011800600240038005147600440098007000a29f4001800909262a140e98011131224dc1d782fd00e6164418486c3057a204c1dd8a810062251405781710c22172444380190e3e191c01487910325006635b81fd042d004e2498a3b150a29f449b81d314f2182c3d78cd722c6042454080b3054d00460028007001229f40088bcd0e260ebc0048d55000e001453e800303a617dc2fc8493150a24dc17e80730b220c2415e8e691026003c1dd84fd03fa2a0435b8031128a05c43294011979a1c4c1d792df000a000c0e98a790c162cfc4f680e718ae080c35b400b85f6000c00283af07b200b425c40098006074c6d380070006074c0028ae50ce61f845418eb3018a08bc62b4007822a000e00380110005001e00980190d16000c0058007000a00245448ab3146a17d42b4841f0a7634bc10186cd0d9e0c34048839900490066001800b0026001c002801900231f9400840198dd21e243ee895b15122acc55e8a351d6617d406a80cd00be15a409a83a508620102008c003164a002c017801280131f74001c0130016001c00280030012008400c802700960042013c0270056008434587290d9e346c3d486b307561ceca78843b022213340bc87f30bda0ab401a846e802300140058013000600240108019000e009c015872914c6295c50f937f14a6021452d8f59002100ae2a98be0804f00843458729030e1a8426787750e1e53c46fc87a9004b1e8c5b9401194a23efc52d892f14a64c4c00a829b0d9a17a43d4840904064472004c00b0026000c0048019000e004402586cf0fbe01e2008c007106e004c374800b0f1200145318a37125e294452b8a1f22ce3c748908339004e296c5a081270472281400886cf1002346c3b3847d002a1d6c351805280331a2c3948d5503da036c73940098016004c3948033002651bc00540038016004c00180210dd21e2400380050012256c5448ab3157a298c00c8a35224a3c741cd830f019a016475b88ae8033001c0048ab3000a004c005800300560eec39494670032131c01e87490eea1dcc4e384b1039e08a4012403d8e52519c263806f004200f48d382cf207500e6286828680331ca401c80190e9208a44e3402b957a00845318047128a2af44ad87290dd21e24a3384d9098e22bc34b841f28d602b200cc72928ce00ac01c84c7039a1dca004c00b0026000c01083330dd21e24003800500320f0c0269301079624bc5288045143e296c7df80550ff6002202ac6150ffe0282022c3c30042296c1dd87290ff61b0411494670056131c01e87750ee612c40e78025a1a6009201ed467098e01bc17d86a1234e16fc5b0402b85f61ca4a338039098e1dcc0aa84128033002c009800300421ca43748789003200ac02287df14b2287c497803c808b011400c802b0016004c001800700421f7c1848a59125e25142ca80551eb220048608767103a0f7a02ac2fb0c121fe49bf86bf0aa611543e285a30d1e0482022c00b0026000c01093348073519c03685cf0f7e028a00cc00b0026000c00c80218e52008401c8033875600ca01cc3030602447c1c8839507560f5c140800f00e21334292400380261ba40058789000e0014001895b15122acc55e8a4d158a00e441b8a63128a1b1c4bd8239008e01141cd859500be52d44578696808b3adc022404783ce0e7c1fc40458ca6010645786988073256c3748375005e28d47df912510aa1654271400380261ba40058789000e00140208003106e4e2c5bc90670fbe28dc52c8a1f14b6009c19b83391682251475b8fbf024e08e400888af002e200434b80590ace1d9c08286f080070014003804116f2004c374800b0f12228400187fb0ffa4f441e583c90dda28ec5218fbf0013449400a86c1081222bc84588930155000e00388a10026002c394802100822de437487890072000c0048a43143a00f675b89451f7e22bc34b89b1193a52d2004c01300161ca401086e90f12009c5a08339024e004440087490d420c141d580090066447c1c887bd1a1d004630c861b0b5201fc43988ab002207a432f8ff30ad5000e5bc8ab5148a28b475b8027066e0ce47df9167081222bc548886f112623ec673855300ae00f440083d11326000c11f403d8c1217b201cc0071142004c0058729004200140208b790f1229fc51d8a811446045c5a08945024e231c01c803d044e20040f081e90b0a1d243b386b50d42029a01cc6090c32185430d80390b5229e44e0946310e6154c08782d9099e029a020c00b002600bc41b8005000e1e249c5830920ce1f7c51b8a59125e296c5a08337047616544a28039100243043b3836d011900e630c861b00cd00562ff8288802707543398039002601841ba8039000e0054556800515062b2c4a7800b00261ce45498615157e2f3451785852182119c22f8a711eb2021402a85e9142a226c710827b28161d6a01cc673002a001c005878915962ab49eb8a47004e2a4c0098abf008a28bc03e8b411429009e30a80b5100216143538e23044e00e200ac0470026002c00380270fb601040308a63002a28d4955807707361b3c2588c0305e209044ff8c2706ba378a00ac7db0026009c020800b00c2298c5628553000e2acc4ad80470e72001417d801500b6354429086090962286c2e889ff056a07a466187f30cd6) (ReplayFast.packedGroup 6 0x2e641998ab90fca296418083d900222a3c08d902506aa284494082291c421b141288403040a0c2c03540118bea26242b4860b22c6302484480150df60704325400d802600740038001000600ec0e9881b001a2e641998ae50bea421448184df166e15a409a84290fc2449434c88af13120f3c46a8a13127a0042009c005003a00040018013092600fc54183691b1d004e0028a81003a29f400380010666000c01d81d30fee2a1400981e70bf2231c1d3866713124cec30887e5036d004e0028003000e00ec00e800114fa2a1453f81d3126e2a0484e8089002629e46ef89cf0602008c2048019035a16444a8816d0a1e0e64598911f061a00dc978812115fd008e26c8f15223e1d240b6401987b20c04421869d0d8208a465a835501f2046c4f6837303d204ec1238042802729fc540893703a6182c8b180b301f21b041148db1139d0006003801d0006001400c84930dd200ec0e98b79000200340098aa914862ae455a85f51d66240c4c48127166e15a42d485e910fa1f940c7801713161d6c0578f350bf608e430582dd0d89005e1d2830d0412541c32b84050bc1004e000881b001a2b9489285f51d66240c02e8b370ad2005c19888f908521a64391898911aa3c1452283c5046a0cda000ca7d147629fc5408a85224a0224000812703ce17e403188c7074e19b41ff8989078e1e3c3c885e30d7e1a5c46285068003049c8928001131202bc30880130b921b44052866d0f360a741f883f310c20c3a000d1250112049c4e085db06f6019446080010046009403d8c4100521e3c3c880990d7d009620486d10d3a1e6433583f107e61b8a011c0871ae900862fa89890ad2182c6ba8caf2112005452e401f9c4626ba00cc007003a000c01d81d3000a007c0048b99001a2b9433987e10bea006455b8abf166e15a45638903224a206c214898911a9007e6ef8b9915ca1f8400f8a47156e2a4c09380be803f2b943f085f5129e2adc5498b430ad615a459b860b01aa10c421481350b0a0c341d28cad08c244f4862401d8006007405c84bc803b000c0e9801d01b220643bf401d8ce6000c00e9189077620644858639000e00ec0e980050032187c27e851f17aa377c00687e1158e291c55b8abf213a0ce4018809f01f203fc2d085b113f1007600380030076196c0e9800500922f546ef800d0fc22b1c5238ab715262afc3e7890d00622da40114019902e0472009c60d0dc9002e93a8a80800f000c003892d00160bec00984930e5e1a2c6aa8be101ba2b6c00c853d003a07b41bb801f088a3c6c720401f85f62f843458b130442106414280bd0e1620141aa401d875e00b43554019856e087c0be80b680232a4448180108027001c005867305f6000c4968005075e0f640168083177e106c1f282951cd20b3c5b0855b06a900462fa85690ad6182c6ba9163195a0d6c8448aef04a9002e001800703a6002c249868b0022006400980210bea15a420f853b0406087c83287e5146e296c8768a048033000c0e98011000e002c397892d09261a4c00c81ed15ca17d47598569083e2c4c29d84b3043e0ddc9af847d1aea458c656860b1752100c0d880a915ba17840c884350fca05ac43f88be8033001c48f800a802300140018007001624b4249868b03a624dc53e8a3b150a2a04008801303da294499c8c5b24ee087c36a853b08a6299420f84870d7a01d2009c55d1a6d00460028003000e002c540892d147629f449b81d314f235d45b4846510a2247c528400b8ce6008400480070006074c1d78d171d66031462b8203043e28643f08ac7148e43b450a40098006074c0028dde800f004417d80030012004c00c856b018a001c4b780dd0fd201a2003c0210032000c0e9801300120044003800b15b61f942b58a530c162ea41ad81d9037627a2009c0070006074c0098019800a000c0e980110016273a008c00303a600446a28011000e000c0048309000a007c00c800303a6273400181d309262b942b48429120615ac5cc881b16861ba43fb80250b0227644c48a090062032c2f485a90d7e00743f28879119e1d241dd818f10261824166402592062e6401289d90fca294c30591630212082c15340258ad210a42b58b4313b226244dc916d1aea458c03181090201007e00880070006074c00280130033273c0e94011800e000c00484930612074c00283af05fa01cc2c88011128e2aa455c8a7f148617d475985691206262400c85810d860af44098ab50776218400e840305ba22b432a8562803b218435f86c50caa09d40f484ab084a214c1fe40198bea15a47598201151e11f4305916d00c6422400a84ee8023004400380030012124c0e9801916860ebc17e80730b2200742c086c3057a39a4409800f077615a427e801f086210a42b580c518ae080c5728903004a292452280cb0d322514013402585fa13f436182bd10c2009413a86c5067a1574618402585fa1b0c15e8a6f08e6157469b82ff04c627dc29181e912ad007600880070006002424981d300320c24010881b173215a42b589030852031462b8203003a29242f38a3d148a26248608f891ad2235200ec569085215ac5cc881b16861a64012801d152a262439080cb004f0aa435f401d8c1645b46ba8cad00c62dbc7c486e101ae1b04434878b003900965a18ac115222624390860b1aea12bc0274021800e)) (q (ReplayFast.packedGroup 4 0x142fa8569083e3acc0668903210a3efc5bc80010d261fdc00486e90e5e1a2c29d8203184e0c341cc83a500160034007801113ce28dc51e855d0b1a05a40ff400f8bea26241d28eb3019a240c09386d10eb632b43368ccf07de1ad2006c5f5131215a475980cd210a2914010801f001a3b5c204400b8006001c01d80130002074c00285f50ad2107c5bc80090a76080c18683a50732309c397868b0dd23acc06689031f7e1fdc5248ac114be049c33f800b199e263427e813f001e006c03984010609002e01c80150cce1994281836c801317d42b48eb3019a240c8428fbf0ba6262450c87e1148e049c3f285e90b9221e40c78017009e1b4491e860b0cda3b5c274895f0d6900160038005000600ec0e9800b001200641868203139e00043d4868b0e5e000c18083d90f8a05f405e835518ca14f200cc4230001002e00080050006074c003803b00262de451d8a810fc22a0c345872f150a1f945288019061a080c29d87a9003a1d24384805115c64ae427883050daa447c1c883bb00150076360807527da1b5453240198002001400181d30fc2108c54140138006074c5728001000620640e9910501b1003643785e9021e416a000c00303a600740038013000200ec00680190926369a00cc1d3155242144fa85f50ad22cdc4818eb3156a) (q (ReplayFast.packedGroup 2 0x4a478002800b001c001803b002600040e980050bea15a420f800911de14ea004c00300120ccc003803b0026074c00285f50ad23acc0668903210a2de400086930ba6262400587e1002222d4549867302360c041ec8355204a08a450a86c5198e100c24082dc8017053c0014009800e000c01d801303a6) (ReplayFast.packedGroup 0 0xa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2112756 : (runProg 6 (evenMask 217) (s2112756,get4 s2112756 0) p2112756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h61 h64 h81 h110 h115 h122 h123 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2112756 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4032,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1640,Z2342⟩,⟨⟨(R u71 Z301 71),Z3469,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,(R Z4117 u115 115),Z1039,Z1039⟩,Z1803,(R Z2483 u110 110)⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,(R u121 Z1255 121),(R u7 Z1967 7),Z2738⟩,⟨⟨Z622,Z3959,Z622,Z622⟩,Z1459,Z2170,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u126 Z3301 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z4051,Z889,Z889⟩,Z1695,Z2395⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3525,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1841,Z2568⟩,⟨⟨Z516,Z3904,Z516,Z516⟩,Z1307,(R u71 Z2004 71),Z2766⟩,⟨⟨(R u70 Z664 70),Z3978,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R Z2221 u123 123),Z2888⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨Z929,Z4069,Z929,Z929⟩,Z1727,Z2419⟩,⟨⟨(R u65 Z412 65),Z3642,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),(R Z4154 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1881,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z557,Z3922,Z557,Z557⟩,Z1350,Z2049,(R u126 Z2794 126)⟩,⟨⟨(R Z709 u143 143),Z3996,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u32 Z1537 32),Z2264,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3390,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z4087,Z992,Z992⟩,Z1757,Z2444⟩,⟨⟨Z453,Z3743,Z453,Z453⟩,Z1170,(R u6 Z1918 6),(R Z2695 u115 115)⟩,⟨⟨Z579,Z3941,Z579,Z579⟩,Z1411,(R u121 Z2109 121),Z2819⟩,⟨⟨(R u32 Z749 32),Z4014,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1579,(R (R Z2298 u41 41) u173 173),(R u61 (R u57 Z3122 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3257,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z850,Z4037,Z850,Z850⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2382⟩,⟨⟨(R u71 Z309 71),Z3489,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1055 u69 69) u81 81),Z4122,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,(R (R Z1821 u44 44) u164 164),(R Z2487 u110 110)⟩,⟨⟨Z490,Z3867,Z490,Z490⟩,Z1269,(R u7 Z1976 7),(R Z2747 u125 125)⟩,⟨⟨(R Z630 u69 69),Z3964,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1466,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2859⟩⟩,⟨⟨⟨Z88,(R Z3315 u96 96),Z88,Z88⟩,⟨Z898,Z4055,Z898,Z898⟩,Z1701,Z2404⟩,⟨⟨(R u1 Z370 1),Z3548,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z4140,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1847,Z2577⟩,⟨⟨Z526,Z3908,Z526,Z526⟩,(R Z1317 u122 122),Z2016,(R u126 Z2781 126)⟩,⟨⟨(R u70 Z676 70),Z3982,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1506 u62 62),Z2252,Z2897⟩⟩,⟨⟨⟨Z189,Z3359,Z189,Z189⟩,⟨Z952,Z4073,Z952,Z952⟩,Z1736,Z2424⟩,⟨⟨Z425,Z3649,Z425,Z425⟩,⟨(R u71 Z1142 71),Z4159,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1889,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨Z562,Z3926,Z562,Z562⟩,Z1362,Z2060,Z2806⟩,⟨⟨(R u71 Z721 71),Z4000,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1541 32),Z2268,Z3095⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3417,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z4104,Z999,Z999⟩,Z1768,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z460,Z3750,Z460,Z460⟩,(R u32 Z1178 32),(R u6 Z1924 6),Z2700⟩,⟨⟨Z587,Z3945,Z587,Z587⟩,Z1421,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2824⟩,⟨⟨(R u32 Z758 32),Z4018,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1584 u96 96),Z2320,(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3261 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z4041,Z858,Z858⟩,(R u65 Z1676 65),Z2386⟩,⟨⟨(R u71 Z313 71),Z3498,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),(R Z4126 u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1827,(R (R Z2537 u81 81) u115 115)⟩,⟨⟨Z500,Z3872,Z500,Z500⟩,(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),(R u71 Z1991 71),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z644 6),(R Z3968 u115 115),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1477 u125 125),Z2200,Z2875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z4059,Z905,Z905⟩,Z1710,Z2410⟩,⟨⟨(R u65 Z396 65),Z3610,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z4144,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1851,Z2586⟩,⟨⟨Z532,Z3912,Z532,Z532⟩,(R Z1321 u122 122),Z2023,Z2785⟩,⟨⟨(R u7 Z691 7),Z3986,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u126 Z1516 126),Z2256,Z2903⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z4079,(R (R (R Z973 u28 28) u52 52) u148 148),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,Z1744,Z2430⟩,⟨⟨Z434,Z3665,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4166,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1900 u69 69),Z2687⟩,⟨⟨Z568,Z3930,Z568,Z568⟩,(R Z1372 u123 123),(R u121 Z2093 121),Z2810⟩,⟨⟨(R u71 Z729 71),(R Z4004 u115 115),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1552,Z2272,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3425,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4108,Z1003,Z1003⟩,Z1774,Z2467⟩,⟨⟨Z469,Z3757,Z469,Z469⟩,Z1196,(R u70 Z1938 70),(R u61 Z2715 61)⟩,⟨⟨Z607,Z3949,Z607,Z607⟩,(R Z1426 u96 96),Z2145,Z2834⟩,⟨⟨(R Z786 u96 96),Z4023,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1595 32),(R (R Z2327 u110 110) u125 125),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u126 Z3293 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z4045,Z868,Z868⟩,(R u65 Z1684 65),Z2390⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3517,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4131,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1834,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z507,Z3900,Z507,Z507⟩,Z1300,(R u71 Z1999 71),Z2757⟩,⟨⟨(R u6 Z651 6),Z3972,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,(R Z2217 u123 123),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3324,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z4065,Z913,Z913⟩,Z1721,Z2414⟩,⟨⟨(R u65 Z405 65),Z3632,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4149,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1875 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3918,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1345 u25 25) u28 28) u59 59) u155 155),Z2034,(R u126 Z2790 126)⟩,⟨⟨(R u7 Z701 7),Z3992,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1528 u96 96),Z2260,Z2909⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z4083,Z980,Z980⟩,Z1749,Z2434⟩,⟨⟨Z443,Z3690,Z443,Z443⟩,(R u71 Z1156 71),Z1905,Z2691⟩,⟨⟨Z575,Z3934,Z575,Z575⟩,Z1404,(R u121 Z2102 121),Z2814⟩,⟨⟨Z739,Z4008,Z739,Z739⟩,Z1573,Z2276,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3443,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z4113,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1797 u115 115),Z2471⟩,⟨⟨Z474,Z3817,Z474,Z474⟩,(R Z1215 u96 96),(R u70 Z1950 70),Z2730⟩,⟨⟨Z613,Z3955,Z613,Z613⟩,(R (R Z1449 u25 25) u157 157),(R (R Z2166 u110 110) u122 122),Z2841⟩,⟨⟨(R Z791 u96 96),Z4027,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2333,(R u61 Z3225 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z4033,Z845,Z845⟩,(R u1 Z1644 1),(R Z2352 u62 62)⟩,⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4118,Z1045,Z1045⟩,Z1806,(R Z2484 u110 110)⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,(R u121 Z1258 121),(R u7 Z1968 7),Z2739⟩,⟨⟨Z625,Z3960,Z625,Z625⟩,Z1460,Z2188,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u126 Z3302 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z892 u81 81),Z4052,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1696,Z2396⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4136,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1842,Z2570⟩,⟨⟨Z519,Z3905,Z519,Z519⟩,Z1309,Z2005,(R Z2777 u62 62)⟩,⟨⟨(R u70 Z667 70),Z3979,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,(R Z2222 u123 123),Z2890⟩⟩,⟨⟨⟨Z164,Z3352,Z164,Z164⟩,⟨(R (R Z947 u81 81) u115 115),Z4070,(R (R Z947 u81 81) u115 115),(R (R Z947 u81 81) u115 115)⟩,Z1730,Z2420⟩,⟨⟨Z417,Z3644,Z417,Z417⟩,⟨(R u7 Z1129 7),(R Z4155 u115 115),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1883,(R (R (R Z2617 u49 49) u52 52) u179 179)⟩,⟨⟨Z559,Z3923,Z559,Z559⟩,Z1351,Z2051,(R u126 Z2796 126)⟩,⟨⟨(R u71 Z714 71),Z3997,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1538 32),Z2265,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3412,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z4089,Z993,Z993⟩,Z1758,Z2450⟩,⟨⟨Z454,Z3745,Z454,Z454⟩,(R u32 Z1172 32),(R u6 Z1920 6),(R Z2696 u115 115)⟩,⟨⟨Z580,Z3942,Z580,Z580⟩,Z1415,Z2112,Z2820⟩,⟨⟨(R u32 Z751 32),Z4015,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1581 u96 96),Z2313,(R u61 (R u57 Z3123 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3258 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z852,Z4038,Z852,Z852⟩,(R u65 Z1670 65),Z2383⟩,⟨⟨(R u71 Z310 71),Z3491,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4123,Z1057,Z1057⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u121 Z2519 121)⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,Z1286,(R u7 Z1977 7),(R Z2748 u125 125)⟩,⟨⟨(R Z632 u69 69),Z3965,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1468,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z4056,Z900,Z900⟩,Z1704,Z2406⟩,⟨⟨(R u1 Z373 1),Z3550,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),(R Z4141 u115 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1848,Z2579⟩,⟨⟨Z527,Z3909,Z527,Z527⟩,(R Z1318 u122 122),Z2017,Z2782⟩,⟨⟨(R Z682 u110 110),Z3983,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1512,Z2253,Z2899⟩⟩,⟨⟨⟨Z190,Z3372,Z190,Z190⟩,⟨Z954,Z4074,Z954,Z954⟩,Z1741,Z2425⟩,⟨⟨Z428,Z3651,Z428,Z428⟩,⟨(R u71 Z1144 71),Z4161,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1890,Z2684⟩,⟨⟨Z563,(R Z3927 u115 115),Z563,Z563⟩,Z1365,Z2061,Z2807⟩,⟨⟨(R u71 Z723 71),Z4001,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1543 32),Z2269,Z3096⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3420,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4105,Z1000,Z1000⟩,Z1769,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z463,Z3752,Z463,Z463⟩,(R u32 Z1181 32),(R u6 Z1925 6),(R u61 Z2702 61)⟩,⟨⟨(R Z601 u5 5),Z3946,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1422 u96 96),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2829⟩,⟨⟨Z761,Z4020,Z761,Z761⟩,(R Z1585 u96 96),(R (R Z2323 u110 110) u125 125),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3263 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,(R Z4042 u115 115),Z860,Z860⟩,(R u65 Z1679 65),Z2387⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3500,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z4127,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1828,Z2541⟩,⟨⟨Z503,Z3896,Z503,Z503⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u71 Z1993 71),Z2753⟩,⟨⟨(R u6 Z647 6),Z3969,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),Z2203,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3321,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z4060,Z907,Z907⟩,Z1715,Z2411⟩,⟨⟨(R u65 Z399 65),Z3611,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z4146,Z1105,Z1105⟩,Z1852,(R Z2588 u122 122)⟩,⟨⟨Z538,Z3915,Z538,Z538⟩,Z1322,Z2025,Z2786⟩,⟨⟨(R u7 Z694 7),Z3987,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u126 Z1517 126),Z2257,Z2906⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3378,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z4080,(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,Z1745,Z2431⟩,⟨⟨Z437,Z3668,Z437,Z437⟩,(R u71 Z1152 71),(R Z1901 u69 69),Z2688⟩,⟨⟨Z569,Z3931,Z569,Z569⟩,(R Z1373 u123 123),(R u121 Z2096 121),Z2811⟩,⟨⟨(R u71 Z730 71),Z4005,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1560,Z2273,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3427,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4109,Z1004,Z1004⟩,Z1777,Z2468⟩,⟨⟨Z471,Z3810,Z471,Z471⟩,Z1202,(R u70 Z1941 70),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z609,Z3950,Z609,Z609⟩,(R Z1427 u96 96),Z2147,Z2835⟩,⟨⟨Z787,Z4024,Z787,Z787⟩,(R u32 Z1601 32),(R Z2328 u125 125),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3295,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z4047,Z882,Z882⟩,(R u65 Z1685 65),Z2392⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3519,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z4132,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1837,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z510,Z3901,Z510,Z510⟩,Z1301,(R u71 Z2000 71),Z2759⟩,⟨⟨(R u6 Z653 6),Z3973,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1482 32),Z2218,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z141,Z3326,Z141,Z141⟩,⟨Z916,Z4066,Z916,Z916⟩,Z1722,Z2415⟩,⟨⟨(R u65 Z408 65),Z3633,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z4150,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1876 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3919,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1346 u25 25) u28 28) u59 59) u155 155),Z2035,Z2791⟩,⟨⟨(R u7 Z703 7),Z3993,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,Z2261,Z2910⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3385,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,(R Z4084 u115 115),Z981,Z981⟩,Z1751,Z2435⟩,⟨⟨Z446,Z3691,Z446,Z446⟩,Z1158,(R u6 Z1909 6),Z2692⟩,⟨⟨Z576,Z3937,Z576,Z576⟩,Z1405,(R u121 Z2104 121),Z2815⟩,⟨⟨Z743,Z4009,Z743,Z743⟩,Z1575,(R u61 Z2279 61),(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3445,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1028 u5 5),Z4114,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1798 u115 115),Z2478⟩,⟨⟨Z477,Z3820,Z477,Z477⟩,(R u121 Z1246 121),(R Z1952 u110 110),Z2732⟩,⟨⟨Z616,Z3956,Z616,Z616⟩,Z1455,(R Z2167 u122 122),Z2846⟩,⟨⟨(R u1 Z795 1),Z4028,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2334,(R u61 Z3226 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3246,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z4034,Z847,Z847⟩,(R u1 Z1647 1),(R Z2353 u62 62)⟩,⟨⟨(R u71 Z303 71),Z3472,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4119,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1812,(R Z2485 u110 110)⟩,⟨⟨Z486,Z3865,Z486,Z486⟩,(R u121 Z1261 121),(R u7 Z1971 7),Z2742⟩,⟨⟨(R Z627 u69 69),Z3962,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1462,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u126 Z3304 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z894 u81 81),Z4053,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1698,Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3546,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4137,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1844,Z2573⟩,⟨⟨Z521,Z3906,Z521,Z521⟩,Z1312,Z2011,(R Z2778 u62 62)⟩,⟨⟨(R u70 Z670 70),Z3980,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1492 32),Z2250,Z2891⟩⟩,⟨⟨⟨Z187,Z3353,Z187,Z187⟩,⟨(R (R Z950 u81 81) u115 115),(R Z4071 u115 115),(R (R Z950 u81 81) u115 115),(R (R Z950 u81 81) u115 115)⟩,Z1731,Z2421⟩,⟨⟨Z421,Z3645,Z421,Z421⟩,⟨(R u7 Z1130 7),(R Z4157 u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1884,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z560,Z3924,Z560,Z560⟩,Z1354,Z2054,(R u126 Z2797 126)⟩,⟨⟨(R u71 Z717 71),Z3998,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1539 32),Z2266,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3413,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z995,Z4102,Z995,Z995⟩,Z1760,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z457,Z3746,Z457,Z457⟩,(R u32 Z1174 32),(R u6 Z1921 6),(R Z2697 u115 115)⟩,⟨⟨Z581,Z3943,Z581,Z581⟩,Z1416,Z2117,Z2821⟩,⟨⟨Z752,Z4016,Z752,Z752⟩,(R Z1582 u96 96),Z2315,(R u61 (R u57 Z3124 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3259 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z4039,Z854,Z854⟩,(R u65 Z1673 65),Z2384⟩,⟨⟨(R u71 Z311 71),Z3495,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4124,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u121 Z2522 121)⟩,⟨⟨Z495,Z3870,Z495,Z495⟩,(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨⟨Z633,Z3966,Z633,Z633⟩,Z1471,Z2197,Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,(R Z4057 u115 115),Z902,Z902⟩,Z1705,Z2408⟩,⟨⟨(R u1 Z379 1),Z3599,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4142,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1849,Z2580⟩,⟨⟨Z528,Z3910,Z528,Z528⟩,(R Z1319 u122 122),Z2019,Z2783⟩,⟨⟨Z686,Z3984,Z686,Z686⟩,Z1513,Z2254,Z2900⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z4076,Z957,Z957⟩,Z1742,Z2427⟩,⟨⟨Z431,Z3661,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4162,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1892,Z2685⟩,⟨⟨Z565,(R Z3928 u115 115),Z565,Z565⟩,(R Z1370 u123 123),Z2062,Z2808⟩,⟨⟨(R u71 Z726 71),Z4002,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1544 32),Z2270,Z3097⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3422,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4106,Z1001,Z1001⟩,Z1772,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z466,Z3754,Z466,Z466⟩,Z1186,(R Z1926 u166 166),Z2703⟩,⟨⟨(R Z602 u5 5),Z3947,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1423 u96 96),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2830⟩,⟨⟨Z772,Z4021,Z772,Z772⟩,(R u32 Z1589 32),(R (R Z2325 u110 110) u125 125),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u126 Z3291 126),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z863,Z4043,Z863,Z863⟩,(R u65 Z1681 65),Z2388⟩,⟨⟨Z315,Z3501,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4128,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1830,Z2560⟩,⟨⟨Z504,Z3897,Z504,Z504⟩,Z1296,(R u71 Z1994 71),Z2754⟩,⟨⟨(R u6 Z648 6),Z3970,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1479 u125 125),Z2209,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3322,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z4062,Z909,Z909⟩,Z1716,Z2412⟩,⟨⟨(R u65 Z402 65),Z3612,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,(R Z4147 u115 115),Z1110,Z1110⟩,Z1860,(R Z2589 u122 122)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3916,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,Z1339,Z2028,(R u126 Z2787 126)⟩,⟨⟨(R u7 Z695 7),Z3988,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u126 Z1525 126),Z2258,Z2907⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3380,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z4081,(R (R (R Z976 u28 28) u52 52) u148 148),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,Z1746,Z2432⟩,⟨⟨Z440,Z3670,Z440,Z440⟩,(R u71 Z1153 71),(R Z1902 u69 69),Z2689⟩,⟨⟨Z572,Z3932,Z572,Z572⟩,(R Z1374 u123 123),(R u121 Z2098 121),Z2812⟩,⟨⟨(R u71 Z732 71),Z4006,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1571,Z2274,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3430,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z4110,Z1013,Z1013⟩,(R Z1795 u115 115),Z2469⟩,⟨⟨Z472,Z3811,Z472,Z472⟩,(R Z1210 u96 96),(R u70 Z1944 70),Z2727⟩,⟨⟨Z610,Z3951,Z610,Z610⟩,Z1428,Z2158,Z2836⟩,⟨⟨(R Z789 u96 96),Z4025,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R u32 (R Z1608 u28 28) 32) u160 160),Z2330,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3296,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z4048,Z884,Z884⟩,Z1687,Z2393⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3521,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1079 u150 150),Z4133,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1839,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z512,Z3902,Z512,Z512⟩,Z1303,(R u71 Z2002 71),Z2760⟩,⟨⟨(R Z656 u142 142),Z3974,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u32 Z1483 32),(R Z2219 u123 123),Z2886⟩⟩,⟨⟨⟨Z161,Z3327,Z161,Z161⟩,⟨Z919,Z4067,Z919,Z919⟩,Z1724,Z2416⟩,⟨⟨(R u65 Z409 65),Z3639,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z4152,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1878 u5 5),Z2613⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3920,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R (R (R Z1347 u28 28) u59 59) u155 155),Z2043,Z2792⟩,⟨⟨(R u7 Z704 7),Z3994,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1535 32),Z2262,Z2911⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,Z4085,Z986,Z986⟩,Z1752,Z2437⟩,⟨⟨Z450,Z3692,Z450,Z450⟩,Z1163,(R u6 Z1912 6),Z2693⟩,⟨⟨Z577,Z3938,Z577,Z577⟩,Z1409,(R u121 Z2106 121),Z2817⟩,⟨⟨(R u32 Z745 32),Z4010,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1576,(R u61 Z2286 61),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3446,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z4115,Z1032,Z1032⟩,Z1799,Z2480⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,(R u121 Z1249 121),Z1958,Z2733⟩,⟨⟨Z618,Z3957,Z618,Z618⟩,Z1456,(R (R Z2168 u110 110) u122 122),Z2847⟩,⟨⟨(R u1 Z798 1),Z4029,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2336,(R u61 Z3227 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z4036,Z849,Z849⟩,(R u1 Z1653 1),(R Z2354 u62 62)⟩,⟨⟨(R u71 Z308 71),Z3488,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4120,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2486⟩,⟨⟨Z487,Z3866,Z487,Z487⟩,(R Z1263 u81 81),(R u7 Z1973 7),Z2745⟩,⟨⟨(R Z628 u69 69),Z3963,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1465,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3307,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z896 u81 81),Z4054,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1699,Z2401⟩,⟨⟨Z368,Z3547,Z368,Z368⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1846,Z2574⟩,⟨⟨Z522,Z3907,Z522,Z522⟩,Z1316,Z2013,Z2780⟩,⟨⟨(R u70 Z673 70),Z3981,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1493 32),Z2251,Z2896⟩⟩,⟨⟨⟨Z188,Z3355,Z188,Z188⟩,⟨Z951,Z4072,Z951,Z951⟩,Z1733,Z2422⟩,⟨⟨Z424,Z3647,Z424,Z424⟩,⟨(R u71 Z1139 71),Z4158,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1886,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z561,Z3925,Z561,Z561⟩,Z1360,Z2059,Z2802⟩,⟨⟨(R u71 Z720 71),Z3999,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1540 32),Z2267,Z3052⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3415,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4103,Z998,Z998⟩,Z1763,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z459,Z3749,Z459,Z459⟩,Z1176,(R u6 Z1923 6),(R Z2698 u115 115)⟩,⟨⟨Z586,Z3944,Z586,Z586⟩,Z1417,Z2135,Z2823⟩,⟨⟨(R u32 Z755 32),Z4017,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1583 u96 96),Z2317,(R (R u61 Z3129 61) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3260 u123 123) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z4040,Z856,Z856⟩,(R u65 Z1675 65),Z2385⟩,⟨⟨(R u71 Z312 71),Z3496,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4125,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u121 Z2531 121)⟩,⟨⟨Z496,Z3871,Z496,Z496⟩,(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),(R u71 Z1988 71),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z638 6),(R Z3967 u115 115),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1476 u125 125),Z2198,Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z4058,Z903,Z903⟩,Z1707,Z2409⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3602,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u70 Z1102 70),Z4143,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1850,Z2583⟩,⟨⟨Z529,Z3911,Z529,Z529⟩,(R Z1320 u122 122),Z2022,(R u126 Z2784 126)⟩,⟨⟨(R u7 Z688 7),Z3985,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u126 Z1514 126),Z2255,Z2902⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z4078,Z963,Z963⟩,Z1743,Z2429⟩,⟨⟨Z433,Z3663,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4164,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1895,Z2686⟩,⟨⟨Z567,Z3929,Z567,Z567⟩,(R Z1371 u123 123),Z2063,Z2809⟩,⟨⟨(R u71 Z727 71),(R Z4003 u115 115),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1547,Z2271,Z3098⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3424,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,(R Z4107 u115 115),Z1002,Z1002⟩,Z1773,Z2466⟩,⟨⟨Z468,Z3756,Z468,Z468⟩,Z1190,(R u70 Z1935 70),(R u61 Z2714 61)⟩,⟨⟨(R Z604 u5 5),Z3948,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1424 u96 96),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2832⟩,⟨⟨Z778,Z4022,Z778,Z778⟩,(R u32 Z1590 32),(R (R Z2326 u110 110) u125 125),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u126 Z3292 126),Z35,Z35⟩,⟨Z866,Z4044,Z866,Z866⟩,(R u65 Z1682 65),Z2389⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3505,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4129,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1833,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z506,Z3898,Z506,Z506⟩,Z1297,(R u71 Z1997 71),Z2756⟩,⟨⟨(R u6 Z650 6),Z3971,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1480 u125 125),Z2214,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3323,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z4063,Z911,Z911⟩,Z1720,Z2413⟩,⟨⟨(R u65 Z403 65),Z3613,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1113 7),Z4148,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1874 u5 5),(R Z2591 u122 122)⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3917,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1344 u25 25) u28 28) u59 59) u155 155),Z2033,(R u126 Z2788 126)⟩,⟨⟨(R u7 Z697 7),Z3991,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u126 Z1526 126),Z2259,Z2908⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z4082,(R (R (R Z977 u28 28) u52 52) u148 148),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,Z1748,Z2433⟩,⟨⟨Z442,Z3689,Z442,Z442⟩,(R u71 Z1155 71),(R Z1904 u69 69),Z2690⟩,⟨⟨Z574,Z3933,Z574,Z574⟩,Z1403,(R u121 Z2100 121),Z2813⟩,⟨⟨Z735,Z4007,Z735,Z735⟩,Z1572,Z2275,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z4112,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1796 u115 115),Z2470⟩,⟨⟨Z473,Z3816,Z473,Z473⟩,(R Z1213 u96 96),(R u70 Z1947 70),Z2729⟩,⟨⟨Z612,Z3952,Z612,Z612⟩,(R u61 Z1443 61),(R (R Z2164 u110 110) u122 122),Z2840⟩,⟨⟨(R Z790 u96 96),(R Z4026 u115 115),(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2331,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3298,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z4049,Z886,Z886⟩,Z1693,Z2394⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3524,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4134 u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1840,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z513,Z3903,Z513,Z513⟩,Z1306,(R u71 Z2003 71),Z2765⟩,⟨⟨(R u70 Z661 70),Z3977,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1484 32),(R Z2220 u123 123),Z2887⟩⟩,⟨⟨⟨Z162,Z3328,Z162,Z162⟩,⟨Z921,Z4068,Z921,Z921⟩,Z1725,Z2418⟩,⟨⟨(R u65 Z411 65),Z3641,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),(R Z4153 u115 115),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1880,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z556,Z3921,Z556,Z556⟩,Z1349,Z2048,(R u126 Z2793 126)⟩,⟨⟨(R u7 Z706 7),Z3995,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1536 32),Z2263,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z4086,Z988,Z988⟩,Z1754,Z2439⟩,⟨⟨Z451,Z3696,Z451,Z451⟩,(R u32 Z1168 32),(R u6 Z1915 6),(R Z2694 u115 115)⟩,⟨⟨Z578,Z3940,Z578,Z578⟩,Z1410,(R u121 Z2107 121),Z2818⟩,⟨⟨Z746,Z4013,Z746,Z746⟩,Z1578,(R u61 Z2292 61),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3449,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z4116,Z1034,Z1034⟩,Z1800,(R Z2482 u110 110)⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,(R u121 Z1252 121),(R u7 Z1965 7),Z2736⟩,⟨⟨Z619,Z3958,Z619,Z619⟩,Z1457,(R (R Z2169 u110 110) u122 122),(R Z2853 u115 115)⟩,⟨⟨(R u1 Z804 1),Z4031,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2340,Z3231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2112756 ok2112756)
