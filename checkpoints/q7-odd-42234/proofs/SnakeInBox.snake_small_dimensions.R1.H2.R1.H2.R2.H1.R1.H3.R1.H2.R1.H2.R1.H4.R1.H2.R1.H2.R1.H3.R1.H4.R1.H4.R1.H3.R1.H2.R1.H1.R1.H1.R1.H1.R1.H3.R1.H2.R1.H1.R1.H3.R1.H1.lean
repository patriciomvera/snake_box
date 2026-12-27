import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473689) (lf 286725) (lf 286725)) (node (lf 810742502000967812) (lf 117657945423896) (lf 810742502000967812) (lf 810742502000967812)) (lf 860289795624386718) (lf 69825364451415)) (node (node (lf 927837191354318982) (lf 3408201) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 128656283091016) (lf 3154468903) (lf 3154468903)) (lf 127007083520195) (lf 130857387704486)) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163456660) (lf 15906611405) (lf 68727060930605)) (node (node (lf 2214846491) (lf 12214255623) (lf 2214846491) (lf 2214846491)) (lf 103916399648939) (lf 1540282755446259734) (lf 208915598770236))) (node (node (node (lf 172037) (lf 3375401) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 15301640232) (lf 819750800901554310) (lf 819750800901554310)) (lf 1597507) (lf 23623090256)) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (node (lf 3288719405) (lf 126458199326806) (lf 3288719405) (lf 3288719405)) (lf 5436416069) (lf 7584129065)) (node (node (lf 101715094462601) (lf 3441023) (lf 101715094462601) (lf 101715094462601)) (lf 100617327796375) (lf 14966972619) (lf 69826572574827)) (node (node (lf 12819095703) (lf 15704342535) (lf 12819095703) (lf 12819095703)) (lf 8389107771) (lf 136903762026697) (lf 140203706269886))) (node (node (node (lf 40134926082057) (lf 3375413) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783114616866) (lf 12080513076) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 15504023779)) (node (node (lf 83418980732527781374738436) (lf 3539297) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840803) (lf 136354743648356) (lf 3959840803) (lf 3959840803)) (lf 58829979607107) (lf 58830516477995)) (node (node (lf 120407194837147) (lf 12482723845) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136297) (lf 114912656949392) (lf 140203773485287)) (node (node (lf 2617548835) (lf 12214255633) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 12765570287405265141786) (lf 3449251))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 109963645616186) (lf 3288703013) (lf 3288703013)) (lf 125908377215173) (lf 125909316706469)) (node (node (lf 30238247673875) (lf 3342703) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464596172608782372) (lf 139654620758136) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 1071986469458690250)) (node (node (lf 2214830101) (lf 917509) (lf 2214830101) (lf 2214830101)) (lf 101717040857240) (lf 121510599237829) (lf 7583965233)) (node (node (lf 12013887651) (lf 15704342545) (lf 12013887651) (lf 12013887651)) (lf 8523341879) (lf 139103053717661) (lf 3260687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 128653061865496) (lf 30239321546787) (lf 30239321546787)) (lf 4228358193) (lf 140202699612375)) (node (node (lf 401425) (lf 3260747) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 139651399532616) (lf 7449468967) (lf 7449468967)) (lf 118211393151171) (lf 7584145509)) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437260579666835947558) (lf 6376005711) (lf 130307900350637)) (node (node (lf 4228112411) (lf 13422362631) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 122609976533143) (lf 16980484285))) (node (node (node (lf 1220741) (lf 3162411) (lf 1220741) (lf 1220741)) (node (lf 26940786647049) (lf 16643981352) (lf 26940786647049) (lf 26940786647049)) (lf 6644342851) (lf 23622975520)) (node (node (lf 12013723795) (lf 3490135) (lf 12013723795) (lf 12013723795)) (node (lf 7583703085) (lf 138552827412566) (lf 7583703085) (lf 7583703085)) (lf 119311039013061) (lf 8121098313)) (node (node (lf 7969714099905612644488) (lf 57349) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 828762948696850582) (lf 16040845519) (lf 62129856897103)) (node (node (lf 1318945) (lf 16643981319) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 1117012018962530504) (lf 2081016))) (node (node (node (lf 237585) (lf 3522869) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 102266795671606) (lf 129204227498147) (lf 129204227498147)) (lf 55531042021443) (lf 15772475619)) (node (node (lf 117108525670547) (lf 3424615) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 15435956326) (lf 12148170915) (lf 12148170915)) (lf 120410416455883) (lf 13355929156955920744490)) (node (node (lf 102815008776339) (lf 14227767301) (lf 102815008776339) (lf 102815008776339)) (lf 8120639541) (lf 5704933395) (lf 140203773485231)) (node (node (lf 3422871587) (lf 13422362641) (lf 3422871587) (lf 3422871587)) (lf 851282596235411612) (lf 122610245001371) (lf 3383707))) (node (node (node (lf 647199) (lf 3473729) (lf 647199) (lf 647199)) (node (lf 90673421238059478307651620) (lf 125356808634426) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412670172895966150788) (lf 125909249589412)) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608667668) (lf 5436448837) (lf 1071985919098699946)) (node (node (lf 10805813403) (lf 16912449541) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 120960776315028) (lf 679987)) (node (node (lf 29139809902627) (lf 16643981329) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148511) (lf 1135028616763637916) (lf 3195157)))) (node (node (node (node (lf 1204359) (lf 3522851) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 139648178307096) (lf 56628540137507) (lf 56628540137507)) (lf 4094107681) (lf 140202699579599)) (node (node (lf 1450129) (lf 3440973) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 126458065109076) (lf 12819243183) (lf 12819243183)) (lf 7896134315035445444742) (lf 8121098343)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 6375989319) (lf 139104127590573)) (node (node (lf 6375858207) (lf 14362001415) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 999917878962077846) (lf 210015244632158))) (node (node (node (lf 188423) (lf 3309867) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 6778806339)) (node (node (lf 29138736029715) (lf 3440987) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466419) (lf 128657491050586) (lf 1466419) (lf 1466419)) (lf 972888033719779464) (lf 13282196221107966115880)) (node (node (lf 7969822190145161560200) (lf 10200743941) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655861) (lf 5436465225) (lf 69826438324327)) (node (node (lf 2214830105) (lf 17046683655) (lf 2214830105) (lf 2214830105)) (lf 8389107765) (lf 1117012018828214424) (lf 3195139))) (node (node (node (lf 630829) (lf 3473719) (lf 630829) (lf 630829)) (node (lf 129205167055019) (lf 119858981978166) (lf 129205167055019) (lf 129205167055019)) (lf 97926681079912863791333380) (lf 15772442787)) (node (node (lf 117110136316053) (lf 3391851) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 15704391786) (lf 12282388627) (lf 12282388627)) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 6107586627) (lf 1144045712696983726)) (node (node (lf 87650737709102135901454371) (lf 14362001425) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022027194524) (lf 120960977551514) (lf 3195149))) (node (node (node (lf 1433745) (lf 3178821) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 136351925076026) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 6913024039)) (node (node (lf 84023517546408279781031942) (lf 3424627) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996995733) (lf 13758980293) (lf 62129722712141)) (node (node (lf 10805813397) (lf 1187847) (lf 10805813397) (lf 10805813397)) (lf 94902964506261946789871642) (lf 1761367) (lf 2039929)) (node (node (lf 55528894308389) (lf 17046683665) (lf 55528894308389) (lf 55528894308389)) (lf 96114251522628260181950494) (lf 6376087631) (lf 3162391)))) (node (node (node (node (lf 1597587) (lf 3162407) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 13422362664) (lf 100617059360931) (lf 100617059360931)) (lf 1441185969646010400) (lf 1144036915530088606)) (node (node (lf 1812111379) (lf 3375445) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 138552693194836) (lf 12819226791) (lf 12819226791)) (lf 8486466157489704943750) (lf 8121016361)) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015777091751) (lf 14027448519) (lf 1135037413930401964)) (node (node (lf 14966595743) (lf 15301640199) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 119311441764505) (lf 1720444884026638398))) (node (node (node (lf 1237127) (lf 3457327) (lf 1237127) (lf 1237127)) (node (lf 32438747488291) (lf 119858847760436) (lf 32438747488291) (lf 32438747488291)) (lf 13624729795) (lf 6913024035)) (node (node (lf 46731190542357) (lf 3408225) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187603) (lf 139652607492186) (lf 3557187603) (lf 3557187603)) (lf 43435877294147) (lf 59930565173323)) (node (node (lf 50031738707987) (lf 12080021509) (lf 50031738707987) (lf 50031738707987)) (lf 3825655849) (lf 7583965261) (lf 69826438324271)) (node (node (lf 88521290514576) (lf 327697) (lf 88521290514576) (lf 88521290514576)) (lf 68723570810909) (lf 12765570287405265141786) (lf 3293443))) (node (node (node (lf 1679505) (lf 3391803) (lf 1679505) (lf 1679505)) (node (lf 1053944579064422562) (lf 12214730806) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840311491) (lf 6778560549)) (node (node (lf 7822230218758660702340) (lf 3539307) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 16643981424) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 131407411962059)) (node (node (lf 1286173) (lf 15435874309) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 186922681647124) (lf 7584211053)) (node (node (lf 15235063971) (lf 15301640209) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 121510733455517) (lf 3326221))) (node (node (node (lf 1695879) (lf 3162439) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (lf 98530627489893313900199942) (lf 131407143526599)) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571364) (lf 14832771277) (lf 68726792478765)) (node (node (lf 14832345237) (lf 327687) (lf 14832345237) (lf 14832345237)) (lf 11584834533905444192282) (lf 1540282755446358086) (lf 2072701)) (node (node (lf 99517413499043) (lf 100065759117336) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866543) (lf 8523604055) (lf 3326231))))) (node (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 119856968712216) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1144019321196232862) (lf 52232909938719)) (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 13422690376) (lf 4228243499) (lf 4228243499)) (lf 118211393167559) (lf 127008761233574)) (node (node (lf 118209782145171) (lf 3473785) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 1695823) (lf 110016382146554406048989228)) (node (node (lf 2214846487) (lf 12214919222) (lf 2214846487) (lf 2214846487)) (lf 103916399648923) (lf 12617996332616565440534) (lf 208915598770236))) (node (node (node (lf 303109) (lf 3408169) (lf 303109) (lf 303109)) (node (lf 1035923583015338118) (lf 15435874344) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4765294659) (lf 23623090208)) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (node (lf 3288719401) (lf 128657222615126) (lf 3288719401) (lf 3288719401)) (lf 12101424440460528091144) (lf 8121000009)) (node (node (lf 119309428007063) (lf 3473791) (lf 119309428007063) (lf 119309428007063)) (lf 105015642742935) (lf 16040714443) (lf 62129856929871)) (node (node (lf 14966579351) (lf 15704580202) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 119311307448473) (lf 17114833145))) (node (node (node (lf 79791760533807327459983364) (lf 3391797) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 136351522422836) (lf 102816082665643) (lf 102816082665643)) (lf 42336097181763) (lf 15772459235)) (node (node (lf 99516071190675) (lf 3309923) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840787) (lf 138553766936676) (lf 3959840787) (lf 3959840787)) (lf 12175256455500821782594) (lf 13355938164705535475786)) (node (node (lf 102814874558611) (lf 12483338298) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136281) (lf 5839167571) (lf 131407411994831)) (node (node (lf 2885984291) (lf 12215001142) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 122610379350219) (lf 3482023))) (node (node (node (lf 253969) (lf 3375425) (lf 253969) (lf 253969)) (node (lf 7315267629) (lf 116560715481146) (lf 7315267629) (lf 7315267629)) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 30238650343447) (lf 3408241) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464596172608782356) (lf 139654889193596) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 1071986469458690218)) (node (node (lf 4093911069) (lf 1089648) (lf 4093911069) (lf 4093911069)) (lf 136351858475188) (lf 121510599237781) (lf 13577312605488510795824)) (node (node (lf 15235113123) (lf 15704662122) (lf 15235113123) (lf 15235113123)) (lf 8523341871) (lf 1135028616763703500) (lf 3293455)))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 10201464856) (lf 30239724216359) (lf 30239724216359)) (lf 4228358177) (lf 122610245099679)) (node (node (lf 663569) (lf 3342667) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 117661971955796) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 8121016421)) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11437260579666835947542) (lf 5302214727) (lf 139104127639757)) (node (node (lf 6375596059) (lf 13422878792) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 122060287959238) (lf 16980353213))) (node (node (node (lf 1351813) (lf 3195179) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 16912449576) (lf 3288670245) (lf 3288670245)) (lf 5033746499) (lf 1859683)) (node (node (lf 12013756563) (lf 3539287) (lf 12013756563) (lf 12013756563)) (node (lf 7583703081) (lf 139652339056726) (lf 7583703081) (lf 7583703081)) (lf 972891882211819716) (lf 8121098281)) (node (node (lf 7969822190145161576596) (lf 139269) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 62129856897071)) (node (node (lf 2214846489) (lf 16644104312) (lf 2214846489) (lf 2214846489)) (lf 68723570860061) (lf 977398781112287384) (lf 2064632))) (node (node (node (lf 368657) (lf 3359031) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 109963377180726) (lf 129205167038635) (lf 129205167038635)) (lf 46734412161093) (lf 15504007363)) (node (node (lf 117110136283283) (lf 3506535) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 136354877866086) (lf 12148170899) (lf 12148170899)) (lf 129206509478091) (lf 13355938164155175485482)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 31339638497305) (lf 6107619411) (lf 140203773452495)) (node (node (lf 6644097059) (lf 13422960712) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913260) (lf 122060556427466) (lf 3211529))) (node (node (node (lf 647215) (lf 3506497) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 126456320278586) (lf 11611234469) (lf 11611234469)) (lf 8412670172896167501956) (lf 1062975421309026468)) (node (node (lf 47832447049751) (lf 3539313) (lf 47832447049751) (lf 47832447049751)) (lf 101716973740197) (lf 7315497029) (lf 1941613)) (node (node (lf 10537361557) (lf 16912523388) (lf 10537361557) (lf 10537361557)) (lf 34638710399003) (lf 118761551593620) (lf 203416228479026)) (node (node (lf 29140078338083) (lf 16644186232) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705591) (lf 1135028616360984732) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 12080021544) (lf 56628540203047) (lf 56628540203047)) (lf 3825606689) (lf 140202699579551)) (node (node (lf 1712273) (lf 3457357) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 128657088397396) (lf 11745452199) (lf 11745452199)) (lf 8486430125394151096454) (lf 7584145481)) (node (node (lf 18143619768341) (lf 3441021) (lf 18143619768341) (lf 18143619768341)) (lf 105015777091763) (lf 7449731143) (lf 1135037413930598604)) (node (node (lf 10805829787) (lf 14362402902) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 122060220711062) (lf 210015244632126))) (node (node (node (lf 319495) (lf 3391789) (lf 319495) (lf 319495)) (node (lf 58827026571307) (lf 109963242962996) (lf 58827026571307) (lf 58827026571307)) (lf 13356277955) (lf 6778806307)) (node (node (lf 46730922074131) (lf 3490139) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691421747) (lf 14630649946) (lf 3691421747) (lf 3691421747)) (lf 972891882211819656) (lf 1925227)) (node (node (lf 1269787) (lf 10201636888) (lf 1269787) (lf 1269787)) (lf 31339772813353) (lf 7583965263) (lf 61030076833871)) (node (node (lf 2214830105) (lf 17046757502) (lf 2214830105) (lf 2214830105)) (lf 8389107757) (lf 1794139) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3506487) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167022243) (lf 125356540198966) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 8634112179769926238370)) (node (node (lf 117110136348821) (lf 3441003) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 136355146301546) (lf 12550824099) (lf 12550824099)) (lf 120410416439491) (lf 130307900334283)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639529) (lf 6107586579) (lf 1076488969238724782)) (node (node (lf 11208532131) (lf 14362484822) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 122060489179290) (lf 3244301))) (node (node (node (lf 1695889) (lf 3195205) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 138550948364346) (lf 15906218149) (lf 15906218149)) (lf 47834057990211) (lf 61029808365639)) (node (node (lf 87421443301523) (lf 3473779) (lf 87421443301523) (lf 87421443301523)) (lf 99517816152213) (lf 14832738507) (lf 62129722712109)) (node (node (lf 12684894365) (lf 1187975) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 52232641470535) (lf 25233924152)) (node (node (lf 55528894341157) (lf 17046839422) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309487) (lf 8523604059) (lf 3211543)))) (node (node (node (node (lf 1597603) (lf 3211559) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 14227767336) (lf 127005338427555) (lf 127005338427555)) (lf 1441185969645944864) (lf 1144036915530023070)) (node (node (lf 3422724115) (lf 3391829) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 6912811049)) (node (node (lf 10330428900450345582600) (lf 3359103) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105015777091735) (lf 14966989007) (lf 1135037413527748780)) (node (node (lf 10671579287) (lf 15301927012) (lf 10671579287) (lf 10671579287)) (lf 4094124085) (lf 136903762043081) (lf 17114718431))) (node (node (node (lf 1368199) (lf 3522863) (lf 1368199) (lf 1368199)) (node (lf 58827026554915) (lf 125356405981236) (lf 58827026554915) (lf 58827026554915)) (lf 15235342531) (lf 7181459523)) (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (lf 50033081294923) (lf 61030076801099)) (node (node (lf 10404224882845128286226) (lf 12080685108) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655833) (lf 7583965257) (lf 69826438291535)) (node (node (lf 88521290481808) (lf 1187880) (lf 88521290481808) (lf 88521290481808)) (lf 103916399665325) (lf 1558297154224275482) (lf 3326211))) (node (node (node (lf 1417373) (lf 3440955) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 13134568224772871192612)) (node (node (lf 7822230220957683957892) (lf 3342701) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638579221) (lf 16912449648) (lf 31339638579221) (lf 31339638579221)) (lf 981897982156300482) (lf 131407411962027)) (node (node (lf 2214830107) (lf 15436128358) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 1531270608053633044) (lf 62129856946225)) (node (node (lf 11476983971) (lf 15302008932) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 139103053766861) (lf 3162383))) (node (node (node (lf 1433759) (lf 3211591) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 119860189937736) (lf 3288719403) (lf 3288719403)) (lf 98531217785703672605851654) (lf 127008828350631)) (node (node (lf 118208171548823) (lf 3375481) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163571348) (lf 15906513101) (lf 68727060930661)) (node (node (lf 14832607389) (lf 1105960) (lf 14832607389) (lf 14832607389)) (lf 105016045559987) (lf 12617996332616565440534) (lf 25502392428)) (node (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866527) (lf 6376054815) (lf 3375385))))) (node (node (node (node (node (lf 548883) (lf 3522841) (lf 548883) (lf 548883)) (node (lf 1026919682161262724) (lf 125354526933016) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1144019320927797406) (lf 69825364418639)) (node (node (lf 139273) (lf 3195211) (lf 139273) (lf 139273)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (lf 127007486189767) (lf 130857387475110)) (node (node (lf 118209782210711) (lf 3506553) (lf 118209782210711) (lf 118209782210711)) (lf 34638307581975) (lf 5436465227) (lf 139104127639781)) (node (node (lf 4228128799) (lf 12482723847) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 122610110881991) (lf 208915598770236))) (node (node (node (lf 565253) (lf 3424553) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 15704342568) (lf 26940786663461) (lf 26940786663461)) (lf 5033730115) (lf 193520355377184)) (node (node (lf 12013707411) (lf 3408215) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688745) (lf 14362214486) (lf 62125695688745) (lf 62125695688745)) (lf 119310502125765) (lf 8120999977)) (node (node (lf 101715094446217) (lf 3506559) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552530086) (lf 14966972615) (lf 62129856929839)) (node (node (lf 14966841503) (lf 917511) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 136903762026649) (lf 17047716088))) (node (node (node (lf 684626317392527492) (lf 3424565) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204361732267) (lf 138550545711156) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 15369789635)) (node (node (lf 117108257235091) (lf 3424613) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 139653278580836) (lf 12282405043) (lf 12282405043)) (lf 12175328513094859710530) (lf 13355938164705535475754)) (node (node (lf 120407060603027) (lf 13422362629) (lf 120407060603027) (lf 120407060603027)) (lf 3825639465) (lf 6107603027) (lf 131407411994799)) (node (node (lf 6644080675) (lf 12482723857) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 122610379350171) (lf 3514795))) (node (node (node (lf 385041) (lf 3408193) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 117660227125306) (lf 4094009381) (lf 4094009381)) (lf 7822338331541218279556) (lf 129757741859012)) (node (node (lf 47830836387863) (lf 3441009) (lf 47830836387863) (lf 47830836387863)) (lf 11363446580124630417428) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 4093878293) (lf 16643981317) (lf 4093878293) (lf 4093878293)) (lf 136351858475160) (lf 121510330671253) (lf 811091)) (node (node (lf 8338730055520019054755) (lf 917521) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341855) (lf 995415378645057692) (lf 3326223)))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 136349643374616) (lf 56628540153895) (lf 56628540153895)) (lf 4228325409) (lf 140202699612367)) (node (node (lf 1187977) (lf 3375437) (lf 1187977) (lf 1187977)) (node (lf 91277957943850287122169894) (lf 119860995244116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127008023044291) (lf 6913040457)) (node (node (lf 7896026205551489900678) (lf 3375485) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11437233557518980268054) (lf 6375989323) (lf 139104127639725)) (node (node (lf 4228112407) (lf 14227767303) (lf 4228112407) (lf 4228112407)) (lf 102816351084699) (lf 122060287959190) (lf 139104060407996))) (node (node (node (lf 1613957) (lf 3244331) (lf 1613957) (lf 1613957)) (node (lf 3288670217) (lf 17046683688) (lf 3288670217) (lf 3288670217)) (lf 5570617411) (lf 6913040483)) (node (node (lf 801725406134829203) (lf 3359067) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 91882494582086001678942224) (lf 125358956118106) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7969930299079227113608) (lf 7583899689)) (node (node (lf 7969822186296669536392) (lf 1187845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855784546461073558) (lf 1712209) (lf 69826572574799)) (node (node (lf 2214846489) (lf 16912449543) (lf 2214846489) (lf 2214846489)) (lf 4094074925) (lf 1117012018962530456) (lf 3162371))) (node (node (node (lf 630801) (lf 3408183) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 116560447045686) (lf 102816082649251) (lf 102816082649251)) (lf 55531042054213) (lf 15504007331)) (node (node (lf 99516339658901) (lf 3211625) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550856883) (lf 138553901154406) (lf 12550856883) (lf 12550856883)) (lf 120410282221763) (lf 131407546245347)) (node (node (lf 120409073901723) (lf 14362001413) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119913) (lf 5839151171) (lf 140203773452463)) (node (node (lf 3422904355) (lf 14227767313) (lf 3422904355) (lf 3422904355)) (lf 1135011022429913244) (lf 122060556427418) (lf 3227913))) (node (node (node (lf 9961593105864873607174) (lf 3522881) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 129757741613220)) (node (node (lf 84022336846697872777953286) (lf 3359091) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101716973740181) (lf 12249124497688531386436) (lf 62129722712165)) (node (node (lf 12684861595) (lf 17046683653) (lf 12684861595) (lf 12684861595)) (lf 33539064422427) (lf 120960574849172) (lf 1859763)) (node (node (lf 55528894275619) (lf 16912449553) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672815) (lf 1826911) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 12214255656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806195463340117327904) (lf 1144036915530088654)) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 14227996756) (lf 12819226795) (lf 12819226795)) (lf 8486466154191170060422) (lf 7584145449)) (node (node (lf 10330428900450345598996) (lf 3473789) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101717107957927) (lf 7449862223) (lf 1135037413930598572)) (node (node (lf 10805829783) (lf 14630469639) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 119311441764553) (lf 210015244501054))) (node (node (node (lf 581639) (lf 3440941) (lf 581639) (lf 581639)) (node (lf 58826892337187) (lf 116560312827956) (lf 58826892337187) (lf 58826892337187)) (lf 13624713411) (lf 7181492323)) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 136354072559706) (lf 3959857203) (lf 3959857203)) (lf 972891882211803272) (lf 61030211084363)) (node (node (lf 50031738724379) (lf 327685) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813337) (lf 5436448841) (lf 61030076833839)) (node (node (lf 270365) (lf 10200743953) (lf 270365) (lf 270365)) (lf 8389107741) (lf 52232909840411) (lf 3227907))) (node (node (node (lf 1286289) (lf 3522871) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 126456051843126) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 1876069)) (node (node (lf 6641530511650192507012) (lf 3457387) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824083) (lf 138554169589866) (lf 12550824083) (lf 12550824083)) (lf 129206509461699) (lf 130307900334251)) (node (node (lf 981886983952629915) (lf 15301640197) (lf 981886983952629915) (lf 981886983952629915)) (lf 8120639513) (lf 1744981) (lf 1144045712696787118)) (node (node (lf 11476967587) (lf 14630469649) (lf 11476967587) (lf 11476967587)) (lf 4228341815) (lf 121510733455565) (lf 3260685))) (node (node (node (lf 1302663) (lf 3227973) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 139650460008506) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 61029808365607)) (node (node (lf 100615582834835) (lf 3506547) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447573) (lf 15906480331) (lf 68726792478821)) (node (node (lf 14832378013) (lf 10200743943) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 52232641470487) (lf 16711884985)) (node (node (lf 88255274378863047984037892) (lf 10200875032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309471) (lf 6376087583) (lf 3227927)))) (node (node (node (node (lf 873787397950718084) (lf 3227943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 14362001448) (lf 127005875298467) (lf 127005875298467)) (lf 1441185969377509408) (lf 1144036915261587614)) (node (node (lf 1812127763) (lf 3424597) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 8121098341)) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (lf 101717107859607) (lf 16040730831) (lf 1957999)) (node (node (lf 12819095707) (lf 15435874311) (lf 12819095707) (lf 12819095707)) (lf 4094124077) (lf 119311441666201) (lf 17114718399))) (node (node (node (lf 1630343) (lf 3178801) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 126455917625396) (lf 58827831894059) (lf 58827831894059)) (lf 15235375299) (lf 7181459491)) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 128658162139236) (lf 3691405347) (lf 3691405347)) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 10404368998033204142098) (lf 12214255621) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639543) (lf 101553901283135817486237712) (lf 110621361578709332567638062)) (node (node (lf 88521156264080) (lf 12080021521) (lf 88521156264080) (lf 88521156264080)) (lf 103916399665309) (lf 1558297154224209946) (lf 3350935))) (node (node (node (lf 1679517) (lf 3522875) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 138550679928886) (lf 3288703019) (lf 3288703019)) (lf 117111747322053) (lf 130307497681093)) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33538661834773) (lf 17046683760) (lf 33538661834773) (lf 33538661834773)) (lf 1053955576194228418) (lf 131407411765419)) (node (node (lf 1946378261) (lf 15704342533) (lf 1946378261) (lf 1946378261)) (lf 136901614297241) (lf 1531270608053633044) (lf 7584211025)) (node (node (lf 12013854883) (lf 15435874321) (lf 12013854883) (lf 12013854883)) (lf 4228309039) (lf 139103053766813) (lf 3211535))) (node (node (node (lf 1695903) (lf 3227975) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 125357748158536) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 131407143297191)) (node (node (lf 118209782161559) (lf 3408249) (lf 118209782161559) (lf 118209782161559)) (lf 828761849185206420) (lf 14832738501) (lf 62129722662989)) (node (node (lf 8117414157133615939732) (lf 12080021511) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 1540282755446358038) (lf 208915598770236)) (node (node (lf 125906229436579) (lf 109961363914776) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833775) (lf 8523604047) (lf 3408153))))) (node (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (lf 4228358201) (lf 122610245099727)) (node (node (lf 270353) (lf 3244363) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 138551887888456) (lf 4228243495) (lf 4228243495)) (lf 127008023060679) (lf 1071983720075411622)) (node (node (lf 6715326495144419672198) (lf 3539321) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 93694038668630720082395158) (lf 5436465223) (lf 130307900350669)) (node (node (lf 2080595991) (lf 12483354682) (lf 2080595991) (lf 2080595991)) (lf 105015911276715) (lf 122610110881943) (lf 16980484317))) (node (node (node (lf 1122437) (lf 3457321) (lf 1122437) (lf 1122437)) (node (lf 2751782949) (lf 917544) (lf 2751782949) (lf 2751782949)) (lf 5570601027) (lf 193520355377184)) (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (node (lf 7583703087) (lf 136353804124246) (lf 7583703087) (lf 7583703087)) (lf 110514274869385) (lf 6778593321)) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530070) (lf 16040714439) (lf 69826572574823)) (node (node (lf 8191210140627843104918) (lf 1106032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 136903761928345) (lf 2081020))) (node (node (node (lf 900799099506311300) (lf 3506485) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102815948431523) (lf 139650057355316) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 15369789603)) (node (node (lf 99516339626131) (lf 3408231) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 128658296356966) (lf 12550840499) (lf 12550840499)) (lf 113813212455107) (lf 13355938164705535279146)) (node (node (lf 120409073885339) (lf 13422862408) (lf 120409073885339) (lf 120409073885339)) (lf 3825639449) (lf 5704933443) (lf 140203773485263)) (node (node (lf 2886000675) (lf 12483436602) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 121510733373595) (lf 3547567))) (node (node (node (lf 647185) (lf 3440961) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 119859250413626) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 129757741858980)) (node (node (lf 47832447000599) (lf 3457393) (lf 47832447000599) (lf 47832447000599)) (lf 11363464594523139899412) (lf 7315497035) (lf 1062978719843958954)) (node (node (lf 10478020867438799962132) (lf 16644087928) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136351858458776) (lf 120960776315076) (lf 811059)) (node (node (lf 1351717) (lf 1187952) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 1135028616763703452) (lf 3178773)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 138548666662936) (lf 30239724199971) (lf 30239724199971)) (lf 4228259873) (lf 140202699612319)) (node (node (lf 1319057) (lf 3391821) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 6913040425)) (node (node (lf 7896026205551422750854) (lf 3391869) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835849238) (lf 7449731147) (lf 139104127590605)) (node (node (lf 6375596055) (lf 14228185172) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 118761685827734) (lf 2089087))) (node (node (node (lf 73735) (lf 3260715) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 100067638165556) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644359235) (lf 7181475939)) (node (node (lf 1220629) (lf 3391835) (lf 1220629) (lf 1220629)) (node (lf 11879694480) (lf 126458467762266) (lf 11879694480) (lf 11879694480)) (lf 936859236700815496) (lf 8120770601)) (node (node (lf 7969822190145161576584) (lf 1187973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 5436465229) (lf 69826572574767)) (node (node (lf 270367) (lf 16912539772) (lf 270367) (lf 270367)) (lf 4094074909) (lf 1117012018962432152) (lf 3187075))) (node (node (node (lf 368669) (lf 3424567) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 117659958689846) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 15772442819)) (node (node (lf 117108525703317) (lf 3359083) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 139653412798566) (lf 12282388643) (lf 12282388643)) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 120409073868947) (lf 14362386518) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119897) (lf 5839151123) (lf 1144045712696983758)) (node (node (lf 6644129827) (lf 14228267092) (lf 6644129827) (lf 6644129827)) (lf 1135011022429847708) (lf 999920078253801626) (lf 3178765))) (node (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 12483166266) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 1892455)) (node (node (lf 84023517438318590189256710) (lf 3391859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103915996995749) (lf 14027432139) (lf 68727060930667)) (node (node (lf 14832345243) (lf 17046741118) (lf 14832345243) (lf 14832345243)) (lf 32439015923739) (lf 990910679573102740) (lf 1851570)) (node (node (lf 29140078370853) (lf 16912621692) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 6376087639) (lf 3326229)))) (node (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 12482723880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1441185969646010416) (lf 1004422578034032798)) (node (node (lf 1543675923) (lf 3342673) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 136353669906516) (lf 16040452267) (lf 16040452267)) (lf 8486466157489772093574) (lf 8121016393)) (node (node (lf 10330428896601853558792) (lf 3506557) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101717107957911) (lf 14027448523) (lf 1067481769849749676)) (node (node (lf 12819112095) (lf 14630838362) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 136903762043093) (lf 1720444884026638398))) (node (node (node (lf 1122439) (lf 3522861) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 117659824472116) (lf 58827831877675) (lf 58827831877675)) (lf 15235326147) (lf 6913024067)) (node (node (lf 29139004497941) (lf 3375457) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187619) (lf 138553095848026) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 61030211084331)) (node (node (lf 50031738740763) (lf 1089576) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 62127843418185) (lf 69826438324303)) (node (node (lf 270361) (lf 10201735192) (lf 270361) (lf 270361)) (lf 68723570810925) (lf 1558297154224275530) (lf 3260675))) (node (node (node (lf 1417361) (lf 3359035) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 128655075131446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 59930162520133)) (node (node (lf 7822122132367603810436) (lf 3506539) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6863008549520194945170) (lf 139653681234026) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 981886983818403986) (lf 15301910628) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279021593) (lf 186922681647172) (lf 1144045712428351662)) (node (node (lf 12013838499) (lf 14630920282) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 139103053766869) (lf 3293453))) (node (node (node (lf 1433735) (lf 3342661) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 116561655005256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 13208364209366475784230)) (node (node (lf 118207768879251) (lf 3539315) (lf 118207768879251) (lf 118207768879251)) (lf 103915996881045) (lf 14027432133) (lf 68726792478797)) (node (node (lf 12684861589) (lf 10201653272) (lf 12684861589) (lf 12684861589)) (lf 11584825526706189451290) (lf 52232641372183) (lf 16711876792)) (node (node (lf 88255274414894044026257412) (lf 98966247473176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551866551) (lf 6376054863) (lf 3277079)))) (node (node (node (node (lf 73733) (lf 3309863) (lf 73733) (lf 73733)) (node (lf 127005875364007) (lf 14630469672) (lf 127005875364007) (lf 127005875364007)) (lf 1441184869865881632) (lf 6376005665)) (node (node (lf 3422773267) (lf 3490133) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 125358687682646) (lf 1450033) (lf 1450033)) (lf 4899528713) (lf 7584129097)) (node (node (lf 119307280507029) (lf 3408255) (lf 119307280507029) (lf 119307280507029)) (lf 105015642841239) (lf 13893198023) (lf 62129856929895)) (node (node (lf 14966579355) (lf 15436144742) (lf 14966579355) (lf 14966579355)) (lf 4094124061) (lf 136903762043033) (lf 17114587327))) (node (node (node (lf 1122313) (lf 3260721) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 128654940913716) (lf 58827831861283) (lf 58827831861283)) (lf 1017924579749298371) (lf 106993846205060452603936802)) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405331) (lf 15301738596) (lf 3691405331) (lf 3691405331)) (lf 58829979639883) (lf 61030076604459)) (node (node (lf 102815008792731) (lf 12214902838) (lf 102815008792731) (lf 102815008792731)) (lf 31339772715033) (lf 114912791199888) (lf 110621361578709332299202606)) (node (node (lf 1335331) (lf 12080783412) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 1558295504352788506) (lf 3416479))) (node (node (node (lf 1679533) (lf 3309887) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 139650191573046) (lf 3020251173) (lf 3020251173)) (lf 125907840344261) (lf 130307497681061)) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 138555109113976) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173398221003) (lf 129207851638955)) (node (node (lf 4093878299) (lf 15704563818) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 186922681532436) (lf 62129856716849)) (node (node (lf 15235080355) (lf 15436226662) (lf 15235080355) (lf 15235080355)) (lf 4228309023) (lf 139103053717709) (lf 3244303))) (node (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (lf 118210990497987) (lf 130857387704518)) (node (node (lf 100615985488019) (lf 3424633) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 15906480325) (lf 68727060930637)) (node (node (lf 1302559) (lf 12080701492) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 1540278906820018198) (lf 25502392380)) (node (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833759) (lf 8523603999) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2c020811a986b2aac2cb8a9a98672a0c3538a26986329fc3538a22985f1a343478a18985b174c2e58593014e17740a84b278bba2c9a615c4850cfd30a61ea8418984f0d243b94c25860a24d4355896098471bac3324c218bde188a60ec46d0d0d303e1038308980b0fac5f54bf796fe23f25e8c3e10f252e661038680927b11842b548438c9219fa251c7c9114615e2182c30509460d1449a48238ef61f16495890c89472594182832f1272000449887770b3e128c4a645778cca1e1c2b345758dd61d8a182c965183a15dc49c80011262008c01083050b4a169c4a48945176a30145fb889f0f7e25a43e288b90f46211c4b0896d05d214ec60785f90816189a182c7770aee24e40008931004600841ae893d126a0acc172884110861f243df88ed1236208c432830512da30641f0857517321e4c3b58207041a1c74315868112b10c16011801f12c20aac11783050f462f4420b4c1f8bf2306260ec965000224c44a6859f183a1dda602c02500460084421889b18092fde1d8802300422fda60ec0011262167c2bb893901be008c010835d127a0acc1728841108a1f243e0891b122616342f68c1912da1e8c4b48c1b87621dfa60cc3e10f29305e23885f9182b2fac609cb730af1304648088a6981b2cbc2bc4881923a228a2bbcc0d09470004498835f004a007c4b087770b4a169c4a48945176a14ec44d87bf110222e425185770c41303e2d28949176a2cac5f54c0d929a00044988c0b86be30062cf877697bf06a40974bd78c861dba5e8c3b112d100060008bd112c91f9601280210abd1ef603687bd0fc92eee3cc841d0ebe189a000cbd70001209e1d38374900314ec31340019802039c07280df00011f0e2a585ef0b75000649e80010eea06dc00f802102361ffc3e088670ff61f2448d87c3175e0c9c49c82cd17be0e6c4a047c387a610645f5896d0f460fdc4b483a1128100060db800088131db43714001803e008408d88010f86209c3ff87c111761fec3e4891b127a008c5fe893917be0ec44b487a312c225b42fc87950c4e1e441f184090a661c9c0008bba98032f5c6004bdb97b6157a604c89b180f244445c4c0585ca1da42ad4c038866124a600c94d01be0094010801f036e046c3fe87ff0f7e1f0444d88bb17fe2d842af894897ff17b4311473b8e761e425fec35b0eed2fee0a78396904b24044124bf98532100a5fbc2e917eb2bf43bf4bf388c2199257ecafd10892fc6166839097df2bf444e4bed859a0fdc1c84beb8bf21e525e8c1b717a12fa63208be7890e19fa5e8c3550042007c5e84be58c462f8e3c88be1925622da5efc0230042007c08d82e917a61ff25eec29901012f6e44e862917b31f0445d4bd786a224d2595cb2b12352f564328bd39222210a5e8c77302362f3e4828803917e200a5e6c7270f252f2e4258bc9923a218a5e3c7c111fd201e4848806978b23fc480886697871e5428a879297830b1c1c847dd80da04f43ee8809921620225dfc4d90ba1144e2bc85130f212ef63e4891b0f292eee117893497730efc1c84bb785ee19aa5dac02500422ec25d9c46300c12ec62a1855a975f0b141ad8326975b0e843bf4bab8f86209a5d4c76b108224744764ba78c0e135c2e94ba58e2201825d1c8fd174324444874b9f8f7e243c3bf4b9d925621025cdc5970eed2dc6012802116e12e66011802105660b941848b97962e21025cac5f30f292e4e2f6858c9723182c2c94b8f8e3a1a025c6cb8b05c121263e388489717210c3df8b8991fa1dca5becb7d0ee52e1e3e2889e970b0b945c1c89f170322fc4234b7f9222226a5bec8fb1257247448d49298eda0be240ec6090b25085e16882cf003900064958001125201b410b87df11f2207242bc7c910ad2dee158876a96f3008c01082e496ef121c5b74b7588c212d25b9c8a71202248243ec8f910f92dc62a2855a96df16542c74b6d8c821a0a5a2cb4510852dae162835b06512da6243859b0b1d2d9e406882f91ba20ba5b2c2b5074e0b825b1c17b0bd213cc28086e696c3165c2c64b5f8cd2199c27f846496a7149c5a94b5d8e9a149c0404b5b84a61ba25acc62f0dda1b125abc62f0dea1b0a5aac90d119f24744674b53853a02025a8c64d00392d3e27a826f00c12d2e3228b4a969b0e0c2e64b4b8c8e00725a4c24307252d1e323876e968b244447e4b4381d603a45824b41815e156259fc3fb0c261e8259ec17b07212cee1c88b39834a173259bc14f0b992cd6073830a966711342ab4b31841a0c22597cb2b11452cb6324876e96571f2444c4b29840219aa593c5db00c12c961e18b1296470b4c16a801c96431b8c374827509ea018258fc59d0b1d1f463ee87b380a61ecc3e847ad8f5a002258ec64f09b21b9a58dc64f0ca2007258cc00900a61eb448487ce962f24744254b1588da15e2589c70d0e160182588c4d7161f18342e54b0d87d61e4a585c3b10ef92c26243858a88fb11f4583c4d3087d2c1610882131607002403687b112161f72580c7dd00d92bfe3bd8afd8f82244a57dc437086a1b8257cc0fd0b1d2bde0fe82cb05e6007457ac45b0ad52bce068856a95e30cf43b94aef947a1a445204aed867a0d4c50a4aeb95221a4454a4ae9867a0d245174ae78d162b04565868915b11a2e3458abb0d222afa345c68b0d3a2b22572c029014605ac0a8806f00c1) (q (ReplayFast.packedGroup 6 0x347e35489ca9a3b01bc4b9811d0142041a686c77f03e233f648c884905c11a2e686868b19fa17b4039806f0c36171468c89ee9a371d5c3704d19938627cc038806f080a306448d87c9121a1dfc1cc83b1074226fc5e089c69a2f024c04686a5096a11844ed4d1581a204c2689c7c50efd34463b989ea9a1f1f143c84d0d8d1633f43d287af0b2e1ddc34589f319fa27bc2f6807300de015c02a835b07a226fc1d8877f121a1f2448d879507a60f6c4e382cd0c3617141c84d0b995a1c9c4f18b2d13bd34261d88d078c4634163bf8d03974222e2680c08f011a03f467fc35d025d33f63d7807300de175c30d468b93ce015402c86090bd21e8c4f586a913961ebc02a80590c1217a43d189eb012602342ca84b509661184243868a96b719445ad4cfb85660b8267cc0cb05fd33d6205862299db0d8c06883649983331c3b747af80b201543d78cc10c121792660ccc113cd33a636d839697e3271c5f889c29983016402a85e50b861ebc4f98ccb0bda01cc0388cc1138633b44e58cf513d633e467487550d222fa44ef4cf993e61ebc665805900aa17942e18cc1138617b467689cb19ea27ac67bc69d13b533d66708cef99de277a679c68913b533c603880570036193c374876f059a0952677c695137533b666b88b70f92246c6768cad13c533b66748ceb8d3e276a674c07100ae1c1432186e70ede0b34673c2cf04a933064f985ed1981339624389de998333044ef8ce513d61aa44e5848719ce338c47d4ce7812602343b98343096616744db4ce59982277c67089cb19ae22dc671c7c912363062670c093011a337e243859b09653306393879112361f2445b8cd71396330434889eb19bb166c3bb4cc18e4e1e4448d87c9116e33044df8cdd0d2227aa66ec35f136e336e0db862299830cbc1598cc119a9336605d82e499af14ec3104cd587c230641848cd39242213e480884e919324044644cd1924a2e1c2ab4ccf8c921b82666c055125e03f408180d69997016402a85ea8f5f01cc037861d00b201543d785ea99930e6c1ba4bd980ae24bc0eb8200915322a445f88528f5f2f642f687ae998f005c00c8652994f229448888ee8f5f1ebc6534cc1841a26ea3d7c9cf13a61dc42d487af0ee60d4c4dd47af8a86024c04688fb11fa1f243df88a3113615e43d7855696a325cc497864b16a12fde047808d065e0d5409789b697b3273c4e98cc713d633042f6808f011a23fc4db812f02520cbc057877317ee32a247fc355036e1dcc3118bd911fd331e039806f00b2015430e87a30bd530366068ca89983273c2f6807300de016402a861d0bd6329c06f89d30a86024c046857d11461f2444c855708823302662c9cb19871abc4dd4cc193761abc25a89ca997f023c046806f12e604240878359026132f644088fa997702bc05d82fb137d32e633289da996f039c2be4cb58966272a659c89901ce1f24451857c9963150c2ab4caf8f4627ba656c7210f2132ae23684ae9953150c2ac4ca78f4627aa652c21d0d0d20060db8800994713742e94ca187b62e5264ec3db192706dc20c4c5998b227aa436c92708321f1e3e3886c9907279c640c6a113752dee390855a8cb327cc2adc5f90f2110562a18b7b0ab108a64f181e70cb21efc3fe884d10ca31644f58c9d137607c44df8415058e0bf417c80af07320efc65189ef13a61bd42ad89b706a2325406f80e713860c9c1e981b70451156e2d285a7139e272c2a1844d0ab62dee5f78782882b18bc0f389bb03e226fc02b8055138e32840578ca313a610544db85a50b4e047c4e789cb0a8611342ad88990f9223b46428b7b13860be41938c81079d10564dd89c7194202bc65189d303ce01c4037805700aa0d4464a8c9301be039c17c89c3079e320c193422986a2046c11484149947166c2cf89cb136e06dc0208351023532860f3808f011a0bf418082b1058a0e644e1833907aa0c2c18480df044a049c20a8c9f836e26da64ecc590eea27aa64dc2bb061532661ad82c505f1325e1128416992b06dc08a4c9385620b144e18c9181ce323e1ea830a8cb326ec32c86a513d5323637a877a99171bd43be4c898a8e152458c4c8785920b2c00e4659937607c44df88ef1136079c32c8775190e274c2cd8c88990f278c64389cf0b42322635389ca9097212c48e87fa990f18bc2a18b7b0ab602bc17e4c8585761daa640c07100de3202641c7a3080532063d183bf08051ec648587b098ff06dc20f47d18fa201b263ec26504c3098420b4c7b88da15fa63cc0e70afd31de159830a89871b2c36284e7098531d60d783df083931ce05b82e2976302ec5d84c71836e189a637c39b083131b61a482b507360b823e7c7cf00a531ae1d883490efe2e8e5d1877298d32bfc47f4c678f7e243c60d4c658b36169c4e989b718c7150c630c0bb0ab1317e1a7877298bb1efc4878b0a8f5f11b422084ae8f5b1ebc3d64c5b88e215e262acc551209316634e89e698af245c62acb870ab1314e05d82e298a312bc4e54c4f846e08fc2dd85b7026a04e426084bd163131361ed87969107242444143cd886a13c423443cb879a016c1e54c4b83a60c7417e4c498152041a623c4fb09ee1992622c21b0d01310e27e8464988313f42344c3f986630f661e8a190d4229f261ec6ad0d3e288261dca9f0d122a82619cc33157d30e63208668986f) (ReplayFast.packedGroup 6 0x1a4434e8b4a9ab31c9c39089df0c92278a6aac1e31636095a697cd2f0ede1a2c2c98d55162a01bc4b98d59189135861f089f29abf0d044dd4d2f9a5e121c68f4d5d80de01546adc0ab02a135566978b151aaa35662ce8d1e842f24bc4b982169aaf01bc02a82cd05a205426aacb150ee21a2c2d884870b26040c5a8876f06421a0a6a9c6411aa30b143b74d4f8df61dea6a5c92f12e612345a8801d059e1dba690c92f12e6321c3b74d1d80de25cc0838c491a17029c1c84c598a762e060db8628962b1aa45c089ca95ef015402c85e515ee276c58a8c5899e3024c046897300e612cc25a8453093132fe16b876e90d3239c4344bf1865e348420b4b1595ee276c678868b00aa24bc02c89e7162a274c5b087770b161a244ef8ce1091a119c2b580a1023a34741ad80d4962b32fc4eb87a313e617cc4f3878b19e2152c5f88d0b124224044538cd713962c54049808d0965342e4eb85f317d6307c3c883db1386271c1668d0a97e3152c2f988b9117a244445f88af124a16ec5f5813317e13526197877699cb33944894af780aa016457b85e899cf1e442368c1299cb2404453857897e30f4c1f083db17e1330e2a58c5a9703024c046869119ca12ca57bcaf7139633c402a805916ea179257bcaf719852dd6049808d16e9239e47488e695ef2e044f38cf113ae1a2c02b8055125e25cc02c87870bca339c6a486410d02199c3b781dd15ee08026a4cd4913bd339e3d18093011a24bc4b980730cca12d432086450c8e272c2b58493003a162c06289d319ce26da6a4c461198b1a4c4e54b8180e2015c02a892f12e601cc02c8d49198a27ac3c38d4b0cca199c5c085e508b6136c3b786e71a9b2c8c12a4d4b80e201cc3d18754998b35243c38cc49a9301c403986430c821d4a662c66500b201542f284611989351e2388cd71a8b34942bc4d4385961dba5c0c07300b2006c0ea84db0dcd227e44f8b8105c535061ed87929a7f1c9c2388c130f21349e1858b4306111f7e3ef806c9a430aac4dd4cf193ae015402c85e50bd234846784cc3998627aa690c5a513d6168c6624cf1936e34844f585a10b2e272c4e987a319cf27cc2f7854b00e2015c497897313ce14ec31088bb117222f44808911117e229c4578925196e15e42db8791195a270c23884b70e3a278c4ef864919e21dbc3748b2319cd34864db8561198a16544e9854b0bde34844808d269a7b17bc66d4d279176336a690c093011a229c655ccab0af134462f98cda99ef2f843114bf7917e22f23dfc05900aa1efc2f44b4b97ee277a3e0c6ef0ef51efe4f7822907ee270c1e9868b12e6016402a892f0bd62d2c3b782b116460b1c1c489bf0ba60ec419884350efe243c48987bf0f82219447e884508320b8c0db80af136e15ac2d28d10969708a41fb89c307a61db402a80590bd627bc345897300ae24bc4f387ab0f5e2c6c321814f13b6174c37d86df072a0e641e887851a76243c4db87bf067606dc43284188f5f1a2c03980590f5e1f2600c814f19451ebe4b9892f16a2277c3448b4b13b508a6345805900ae01543e48cf70f4627bc4f387a10bd217ac693871904521db43d783908453278c3778973125e1dbc15882cd16460b1c4e189bf06620ec43c289130f82211417182e1015e34844ed82290ad6114c34f89ca9a4f27bc345897300b2015c4978d27071e0ac43b682cd16460b1c4e18d39137e0cc4375871b0762116c3c289130f82211417081e70cd1349e4b9892f0db61b443b78d391645348e0f0876e96ab2d543624cf78f921a2c038806f00ae01543d08cf7071e0e443d78153002e349c3b747af829e1ebc3b74cf793d61a2c3d08d230f0e25cc4978b230eda279c67b866508aa347a69cc4d9163a0e342e94d2393ce016402a85eb1a461d04697c69113bd348e4b9892f16461db44f3805900ae1c6434e89db1a43116c33247c980ae01543c587c9058e0f425fbc64113b51f263c5868b00e6016402a85e90f421dbc3d78019029e174c1cb86dd09b91ebe039807112e624bc5a88b1b0ea51a2e03789730bda1ebc3458d2113ce2fdc4f587c91386348c1ad82c51a761e7c5d78d39021222e406587bf05f6243c6974d278db6095a691c7c913863484691805900ae01544df83d11a4e271c5f685c50bd1349e69189ef07621f244e18bf713d61ebc4f385ed175a0ad448789130f7e1f0445c8845011e023431086230a7606dc4e589b70b420d7409880af13760d1417147c98f5e2fdc4f589e71a46348434589d30bda01cc037879f0c2e17144f787c91a7222e43df890f1a4d34ee047808d06be169468a4d39811e023431086230a7606dc4e589b70b420d7c68a47c993de024c047808d137e0ec415983310efe243448789130f921efc3e088a311722114310862305c614ec0db80af139626dc2d084b3025211b406f85809a6f2fd41704d3592261dfa699c1b7196e34c669286229a5f0e64691877f13dd34b61d3877e97ef34b448787bf11fa2fdc61389be97ef34b448787bf11fa1a2c4f387af0bda1aa447f8773139626dc2d18bf6997f016402a85e897ef0cf41aa8bf7138626dc07a80d1197d34b669189ef13ce2eb44e3877b18361bec37789bf13b6278c695c2c717ad34a6163876e9a4f2eb44e38bc107321dfa692c881116d348e34587af00e601bc2eb86169a431a2c039806f0c39))) (q (ReplayFast.packedGroup 6 0xf5418448ef91de1daa5eec03b17b92cce2a28b32990b0ad41598a4898ff165c2b44c6593560202628c1a10b25301e00c801b197d2c8e316862f158d2c566428ca7196d1f6e48487da923710d426e48bd956a168453d48a78ed6329c2bc489d805200b42b6489b80da03b43f088dd0fed1efe1e987a08cb30ad4170431387ee0cb2114c9e70626277c1148cf286371e8c4f94229863608a457b87bf0bae273c2a1831313be15c4049808d12e601cc32c89cb08e2226c4f98b150bf2351244dc7a30f7d0c6e3df87a304520c4c3df8af70bae273c44d89e70a8601c4497807300b227cc3ab85f90f0e22f4490891b0636240448e844115f6119444e88a7116e157c2d3857d0c46044c4db48bd8626277c4f387270ab608a244dc9e713be278c38f87a313e617e43c8891b123a22dc58a86231396169c64f47bf8f7e279a42ac2b316691efe6658229062615c43df89df0d2633c44e547bf99960c4c4ef85a11989196625a84b308aa126218dc093011a248448d8901123a229c45b857919ae11b4628431395ee0c4c2eb865906361924114868b0ede1efc26c85d31aba1e1c69c47bf93b6273c2a186490ae224bc4b9807300b211a410b89c30f7e26fc42a89cb0922113433f85570e82226c6038b1490ab150c049808d096a12bc2d38c6508da26dc44c80e7123a228c2bf47bf925e25cc64343138cb20c6c3248af704521a2c02a892f12e601644f785eb0ede1efc59182171aba21542d08777062627cc2fc8d1890ab19242b8807100ae24bc4b980731396124433f874113ce22f44f947bf80ae016426c85d31aba1c6c69c46598636192457b822900e2015c49789730f7e27bc2eb8705139e19942a184410aae226448e891b10aa1c743a0865890ab19246a647bf8636279c3248af704521a2c038806f00ae0154497897300b21de42f5876f16ea272c45e89f30e821e8433f87bf10aa1002189c31b0c921dbc345807100de1d043d087bf0626100245ec5f919ae22e445e8911117e243c492877b0f221bac38e8d4c96eb16845ba4b518df62d425f8cbef0aad2f36480889c96a3113458dc55715ff2bfc44e4b1593ce27cc2fc8cd6918b0b343b7431b93c60c6c46289ef13ce1bbc1148777065e2c543df89c707421e04487891110ca2fc41ea89c306ba26ec4db82ab18fd2c564f789e70dde27cc2fc8823195923161148af7012602342eb89cf0a861e8c4f989e70e4217e43c889211236240448e88a7116e15e466b846d19690c6e18d86411906276a3d7c90111890c6e02c805706361c644f380550bd615842d0866519d6272a18dc22915ee175c4e7854313c601c403989e70f4627cc3aa85f90e42339c33f42298d1601bc4b989d3162a27ac18d859f0452164c58d876f18920c843d7868313bd2c6e4e9868b162a27ac57b82290b260c6c2cd89cb1636277c65c8bcd0c8a2d4265cc68b15ee274c58a89eb0452164c58d89df0636166c4e5864316a12f362c98b1b13be166c4e5859f00de25cc03980591696041c68f8b518d1a276a58dc07300b22d443248b4a8453274c58a89eb0636166c4e5897300e608a421d84930c8233ac4f3422995ee274c345892f12e61dbc11485d31aba2c8c24689df0f5f274c58a89eb0636166c4e5869313cd08a657b89d304522c544f5831b0b36175c0388057125e25cc03980590872137423287af0f0e35323d7c59b1396279c039843900b213743678b1a86372c544f582290f46274c3458b1513d62bdc2c687af020608a42c588550ede175c4e78d01136e33344f980df0f16279c0db8bcd07a60c6c17d8cbb137e0d1c6ac811512421ffe48087fe90ab355c42a8216979b01bc02a892f12e601cc02c876d1aaa35b41c781508f5f27cc3458af713a62c544f582290b1616342eb807100de270c20283e10f161e1c3d7877690ab10e42e947af93ce27cc4e180df065e1ebc185885510de249c65c8bcd13bd32e642a886f124e3564497805919c212344e5846516371a7c65c47af93860acc15d89bf138e0d7c68e422984522c544f589d300aa01642cb85ea8453352c4e189ef13a61a2c2c680df1a7626fc3d78229138e0f546b3422995ee270c34589d30b1a037c2c5892f12e62c8c21c85d3071208a44f983e11acd1ebe57b8b1513d6352c34589d30b1a34ec2c5806f00aa24bc4b9807300b235d407b876f1ada2c6c0a887af13cd35b66b6876e9aeb0d843bb4d3b95ee332c58a89eb0d16274c2c68d4b00e201bc4b9807300b234ec4db81071892029c6ba89f30ede2d2c2e986d90f421efc2004d758b1a029c4e1807300b235dc1e983eb1aea271a6bbc58d014e037c4f789c30f1e01c4037807300b210140db833b1aea271c1d082bb08322f2c1854d758f920e5c3b78d738dbe174a6b3c2b318360cc46b34d71876202ec1a38c1b1226240444e884505c635be3b485589a97274c58a89eb0d16015402c85eb0b2e2d842c581031a9535b658d843b1945352e2cb8d011a961ddc4ef8055125e25cc039835b01aa26ec2b58c0316ea1a3c4ed4d6b8b2a2c226aac07100ae24bc4b98d549ad3058c3114d679226213c1854d6590de21526a6c76f0dc21b8c26c81e11a992c564e98b1513cd347e4978973003a085c5a34b4b8032029c6514b1596962c542ca8d1e9a5f190c5734b4b969634ba6accd590f25358e36f83969697) (q (ReplayFast.packedGroup 6 0x1a1a6e0c07f0a4236fe374890904a936f62928521087d36ee01e80390b1d36e65058a071b6f1a4c4fe4db5834604326d9c525093136ae6d58db187b61e526d7c71f0d8536b60cf81509b573064524499393262b4437a8abe9b530fac3ca4d8d80f6187268ec6510c330b243b746158c3201f430a4c2980f201d430e49b38c9e1dba4d7c1a3021126ae454830c934f192c33f49a38d421aac560499f85921dbc0ec82f8933702340234997932e285419d89f4932f0d4419c89f893271bbc37d8abc931f294c4a38a2e9317280c0738a50930f006c0f084db0dd1260e3278651003925fe4a185e90acd250e2b581790acd1a2e34585d5128525ee081832692ef10d422b895a927f005c165893e92e734b43bd86fb147525be1d386fb128e25ae57e877c92cf0b5c01c803b0655257e01e803b0d0d256e37089090e35254e33588f983aa23e24a7c32f06be0d6c5058a59036e30a24a5c9f706ba28ba4a3c1f116c9250e2e185d91212018249fc0cb12770bf417d8271040524ce26c84d10b86119c2b3492f856a0d140f882e0923b168c3bb491187aa0ce420b490b8b421dda484c6e104de1ba2480c1b706a2107a47cc26b040123de15d83d50672083418488f59796105a00ec963003923ce4a788f691e3252c47a48ef927e23ca476c96b11e123a64b388ee91bb25bc47648c392be23a245fc94711b922d649d88c2916724cc45f48af92b622d2456c9571165224e49b88ae90c3250c456408192a6224a01bc92f10c1009e0138036808f009c0234045804e0112021c085005e010a00ac0150101004e009808080230044040401d934e007247bc993003923d64c7801c91e7260c00e48f1935e0072477c9ab003923b64d9801c91d3268c00e48dd93160072461c97f003922fe4bb801c916b267c00e48b393360072457c97b003922b64c3801c9127265c00e486192e6007203bc077003901d603a801c807b00f400e403b8076007201bc037003901e603c801c807300e400e405390c2014a004c86100111fe643087f88fdf21843f7406d916a01b23dcc8b50f711f5646e87d48f7723743dd47b791ba1eda444c8dd111120fe46e883e8f6b23e43da481591f220523fac8f90fe91fae47c87ea8f9b23e43e6488592162212415c90b10551fa648587e8905324244144819921220623f8c9090fe120e64808838912324444774811922220423f0c9110fc1223e48888ae90b3244442c4837923a20da437c91d11591f8e43787e284d321bc13441d190de07420b3c86f02cd2176437885c900b21bc402488d917e22ca419c8e910650a36474828c8ed723dc3b5483b91ea1daa41cc8f10ed520de476876a906b23cc3b5463f918618fa276c88d09d920ce44984ec9023223c276480f912213b2146c83905191f8e41d828c84d320dc13447e1906609a23ecc83504d1074640881d082cf203c0b3406d8fc601b23eac7e100d9014e3ec80528fa71f4c02947bb8faa014a004c7bb00111ee63dc80088f6f1edc00447b58f6a00225a1c03116852c160198b04998302ac6604d018c863632625c2cf189533c601e8cf098930b3c68e4bb9858e2ee25aec03d16b903be01880ee855b022415640c1804203020fbc02303ed07d601181f481e300c407840ed806203b210ac033042911e601a847888f700d423d4451804a1142021c01f008514f6045853c817f008405f4c438b3e3402601c03d180531060168c428a8300b4620453f8072312224cc03d0931124601e8490892b00f424a4497807a125a249c03d0925011e01b8046855f024c2a040d5812614fa014c02901a9036601480d881af00a406b40db8052036a048c091055d06ee04781ba808b00dc02241bd811e06f25a9c03d16a5041e01c8106821300e4084410d80720432085c0390215088601d8220821f00e40874465805a119206ec02901b906e604781b8844700ec1114469805a11a2233c02d08cd11ae016846a840700ac101420580560812100c02b040135de0148d76923713c448d43cd805a0f3263dc30f0616081c3b48c7b0d09369e0db8347083136960bd85eb1b47017c1e84da1891e1a1a6cfc4d70dc1367634182071b370c2466987929b33135c32487430dc1365e26b852a9b2b2f8431348d591d223526c9c6d10ccd364636b85d0908b24044224d8f8c022a32468c91111a1363638386e109e21992487c773121e23f26c5c19f07213626125838e8fb71f6c0364d8784de095a1dcc3b90efd36161f785ff0f29360e05b83b905c51f5e02988b50fad3606300854b0af135fe377877c9afb0acc0738335061a22a42c047b18f620022204c409071d21d647c88749af71c74393872115222a4c24388429af31da465b4873921621ca6bbc0a302d6036a6b6c1dd03b60e3a6b4c0e713fd35665b98cb6921f2444487877c9aaf1cc43c84d5584a60e3a685c2d51a1535362f6858a9a9711fc2c54d458c121e8269dc54b15192c8622f86648e2b0e5c1c7816d16411c4e389805f0e2921e648488789a3f0aec1f583749a3b08741964d1980ba016c38b4bc9834206945b048a39792228a679c913117635a43bf4cf187ea2d4a675c29704ad339e2f085df00c133362f988fe999717dc31385070af1331602e805f079132ee0d2840299730bf417c817701ad32d61d08a6c96bf2d7c0168668994f0ce464fc2bb190f) (ReplayFast.packedGroup 6 0x5ac2b64ef1856a0e6c6d383751ddf216443247dd856a0b8c1ba8373016a062c3ee4eed889611ea775c7050f193ba66ec877298e71c1433543a5856a0e946394ee787b63a5615a8e949dcb022c04380850c52046c3ff88ba9dc708c437143eb85760faa770c3db19253b7e35286990d5e28ec51e8edb1465324e1d08c929dbb3ad42cf8a2f05762e4a4dfc9bf0022005400988b49cc3044c311496781fa0cac19382cf05a239844b34edb8c822fca76ac5f31da91f163e287949db3061c04e813c832306442fb8b0097472e8c6964b8b97160b8a76bc013112539a600988e887730ad41d383b91226243442288571cd13b467688ed58f2a247c769cba11a593b464c689cd0b660ad42fc8d2d1d9a2a2c5d089ff0b3e2e4a767c3b915fa360a766c5fd0bfe0ad41d38d2d12262434422885712560b8c1ba83730f263b2e05887dc9d93245c5fb86228a9f17b42fc8e4f1439045e04b854f0af9007e2cb85a514010006010801f0002045a763c76d0d013b1652689ff1d6a2a2a761c4610acd3b0632c83a3163307a458c4ebf8a9e02742be4ebd88b6159a35ec2b507460b8c3dd8099101a04f2027c2b512262434422883910ae0dd41b981cf0d7a090402781ef027a02d41734ebb900e1f3a75cc2b51226243442288571d660dd275bc0bd05cd3ad62cf8e4c9d670ad473882e3016a04f2758c549016a1562289c6050a251cee3028c130e753abe3178a3e9d5b29043938a3c9d5728fc3908a409d5306dc4fb4ea78b3a163406f80fd193628ba752c7db16023a942a38c549d4b02e405987cf1d021ec2751c6330c621ec2750c5f91021151e2a385490f613a7e22086689d3b190c3334e9b8c8238742468b5e9d331f6c3ef87b51d021f3a74bc1db04a93a164208bd312562fac3ca8aa90bda167c2c68b9301fa29725c9c84d123e0c2c3ca80df1725361658b885712560c243ca87931b0a08242fe8e849d2b0e6c7394e938a862aaa748c3d514bd3a3e44f8ca89d1b202c40687b51d021eea745c59d090e163a744c21d091e39aa741c77311fa2dfc7414e8788522242742c7b70f6a20343ef813d050a0de2741c7db0fbe1f3c74087b50a9202d462a4e818a8e111c2ab4e7f888219aa417c80b101a1ed44178e75048139f64e189b71886274a73dc6490dc52d9e09e8b67048139e655f8721157939de2cd84b49ceb151c31d88389ce702ec6d3883f97aa0b8a124cb130ca20924371406b87b601ac3ca48118a8615f237ec39b035e106225cc0e713e901ae49088451ce2249c3e3891f10b20ad41ed839b1cda105c1ba83730cb20b8c0358099038604f4405880d102a1ed441f87bb03ea112415684b90dfa14e44084e71856a0e94737c0bd05c539b649387c7123e21644908845056a0f6c1cd837506e60b8c20b8099027a09ec6f04e6b802a004401d4e6985c605741ba4e678d8a139c3654e438cd219940e98e4290572024415824106ee026409e4e658c82199a3f5c2b507b60e6c3f54e29924e1f1c48f88591242211415a83db073638a23eec2850fb91fae1718375082e369c20c809902b60a8c06087eb0fbd389e04c8e269bd3148448d444f8a8a248448f8925179a20e44478bf70aae18c4319862f0b7616dc310844f027214146f44c5598aa1dca731c85d124d0e8e15a83a2991307a40f78c889cc3163c2c6848d0912186c03d8222970b02ec5c28c609cbf110461c4e5d8a8e15243d64e5b99ae282a72cc5ed01be2d8272bc5530f6939564ee899d0fa1394e480891114220d7452f4e51893a1882727c5991c9b03f42c64e4b8c7615444484e498a5a1882723c5350c41391633486651c8709cc1004e4181fa0c9a1d1c3a31c7f07bc170487990f221c271ec2ab120138ee568853b150138162a18921124a2f346088e05107138e660485568947128c47d4e3797ee188271ac72717c6335a3fbc7b70fed38ce110801b03a62d7a718cd2519ad38be5b987909c5b1f1c4934e2b85560d1420b4e2985c60dd46d3841902b602640c08e27827a03043f5880a87d70fac1854e258c6a1cc4448891f0f21388e3f380c09c43149c2484e1f996e296270ec6410cfd386e067856e9c33116c21f4e178c82199270ac76d064d384e06087b70fd9384615d8df09c1f04e458c4e0d8116021c3134e0b911e16ec6fe85b69c1318b43178a6b0e8229b2703ca9f0bde2ab24ebc9d7002a004400980809c0b2fdc2bc8df50c4123de15588f69c07114400488769beb10bc28385590aae02d424e84e91be9380615a88909bff21bc4678c4f0d8937f62bc857d1bee061c448813b056e37ee3da880a9bf3060c04e815b027537de31686331bdd37d6228887110f21eb431c847a9be736a46f8c891123d37b631986310c5a00d42ab8ca9089a02d46f64def806a142c6f6c47b001221fa6f5c44f0aad37a626287b5110d379e51c85ef146d379654685ef1515378e5e688b0973b0f6c4978b9d0f2937864048b009bbf2c043f480be9bbb2c0444284c49bb7152c2be4dd986a60d24509492f873624ba6ebcdd70be617e454e4dd7955617bc55c4dd585760c226e9c2450dc9374630886130029373e28d8525096537366dd843b0b1d372e1ea83a1082d1c5612987149b9314e429987d09b8f0f541ba4dc581ce16021a0c341142a0d5c4fc434186860d044fa41e5852e0a6c0f24dc38436)))) (q (q (ReplayFast.packedGroup 6 0x25c077406b8bae15a2011c7a9056a01ac1d38023137225e41dc8a1b1a5a244c486884510ae24ac1ed8ed506ea0dcc3ca8beb17861e4c0c582850bda287458088091d66113c19889f51d6a28521dcc02300d61ea41ed8ed507721e545f585ed143a2d8406f854713ea153c6b38a148a8f0d1c6498ed310c90ee62aa8e29065e0d1c4fa804f8b4a1dda011c06b074e1ea415a87eb07b63b542a383b91a5a244c4868919109e215c49587c706ea1e545f58bc30f26062c2f6804f004602244888bde8773151c76a8a8d068a38a41dc879517d63b442f68ec48a8f0e9c15a8e2706963b545c98e290f29013e018803312ea26441888eb51301008e15a890d10ae0dcc142837512262114011806d0faa2c04418880d009e15242a3813d03d23ada713cd7b15fb2bf46964b9386962e4c15a8ecf1daa26347664d7b8696314a5efc9b513823ad44e84b9d95fa0b8a5c9c9cd01763b923f5c06b074e0ad42aa87eb0be617fc1ed8b93068a0ee46968913121a211442b82e31c4e0dd25c9cd2d069624643e38c928fd715541ed8ed51e0a1e523eec54d0af1008e010802305cd09266968d030c41071e0458dc880d71ea415a8249145626e44bc83db0736071c50d806b0bda17cc2fe85f9143a113c4fa859f1d6a163450a80df06622e4c1858bd310b2359473887dd124e1e4a227c3471d2901ae1cd83db12f224d44dc82b50f2a248448f8859111e0dcc118806b143e151441c85b7189e18ac25b8a250dce1c142278a2080d70f6c3ca89270f8e3c2c4fa82b50736247c42c837306ea24844bc8935137216cc3f58a1d00d6167c1978331142a3ad407e89670c16266c096812f02e206e2035c2b507360f6c3ca891f10b20dcc49387c71242211432c86fd04be01aa4b3c5a7123b0d743bb48298d1228823f5cc11108a0e6c15a85430af23afc4088839085e061c0e787b10f6a1fcc40580ed06623aca0e3c7a9049228ac1b481c70bda17cc2fc8a1f143a175c2cb8b610b9a15a40cd80a71dea033c0a841c78aaa09243d48a2b07b6289c4bc8937126a0da43ca8921123e2494493884518222fdc3e38f0b13ea16943f58a1f038e28541ae891d1336286429d8bdf143a393c4b380fd0b1e2f2478341c7856a0e6c1ed885906ea04e409a83730662335432c82e30502071c12f8828923b0d7448e47eb924e1f1c78589f50b4a0ad41cd83db123e21641ba81330aaa16cc2eb8e290ba217342b48567066210d429080c512362854781889284931ea415a82490fd626b44f68a9907b60e6c1a28e95141e2e742f985ff0bfa17e45548e851e3a167c7388a5d1cda2c345c988590fb92e761a283db1d2a283c1cd8969135a0ad45ce87951242249c422884f0f8e196420b82251baa381452e8aa915cb0d74600482f88da20ae2a185788fd70ad43f5882f07b60e6c1a282ab082e219c4328863108a216449582e30cb20e8c1ba87950f262f0c0ae81e9031617cc3978721132a27544158b00905f0ad454a8ab3134a25844f28ae50be615141ed839b123e2e744488859111e2afc3158373189e16dc1188ad1096e1c1437347eb8b661fac6bd8921123e249c42c87c71e4a20ba793c5a70eed33fe07e859f19fd20be42282b5152a26944b083db07360d1437e841705c619641ba837307460a8c04c81e9105e3aca6bdc5b3056a35ec6d885ff07b60e6c1a282ab0f26105c397872110ce2194422885907460b8c32c837506e602640ae81e916cd35ee2d982b5152a26944f28a0b07b60e6c1a2879517d61e4c5e185ed154a3ad42cf8a5917262f4c42c8e710fb91fae1a587eb1e1a0d2c6bd83db17d61e4c38e87271e4e21141cd8e95125e19645458a91151e079c74d4f2790ce3c2a791c6e11dcf1e1c2e54d7b86960f6c5f587931d2a35ec5454b098b362c223f5cee71529092612487ea97bf152c2be862701be2f7a765c86f116d0e961a583a507461eca3f5c5550fd63b2c490891f124e21143e38f231e4b0f6c715c39b1c553c8e42c82b5156626944b083db07360d1420c841705c619641ba8373074606d4151809903d220a606087e710521eb472582409d971fac3d482b515ca0f6c1cd834505561e5420b85ed0be6375c4338a0316c2213c72780df06162942572cca115651fae78687ea913b146406a47eb86960f6c15a87950f262f0c2f985ff132a2754559839b1e163bc439788670faa211440683a505c602c409e42498f5215542d983db04923c144f689ad0aaa0ad43ca8beb178617b42ff8aa90b2e2d8406f889d141e393c52e833306162e4c7428b1710b2218c3f5489d8f2a17fc5e1879313da26b42d982b506960e6c7858ef110ce21944228859074a0b8c765837284930f6c2d9855504923c143c942498f5216cc2aa83690e3a3c8c78285d7113a1e545f585ed003e172c2e685690ace13c421a8ef5019e0314572815100ae01f403a824912353c8e2eb85b30aaa3c147788795026617b42e64f1d8bda17e478e4f21933604c278fc5a11d853c7675a8aa89df33be42e54f1b8ef21e9278cc66b1e2f23e43734f1591f2199a789c48d11d13c4629c86209e1f0b443b74f0d924e1f1c785c3db1e130e6c6d34f078a4a186a782c3451c513c0e1678f018ca21dba77fc2cf168d3bf609a85ba983b081c60e4efb9dea174277cc19f0ba13bde10f86869deb05ac05180289de7) (q (ReplayFast.packedGroup 6 0x3dd60d2819f07253dce350801c9ee304c409680fb03713dbe31886330f593db61d882e292d725ac1714911855624427b5c131025a06540dc4d478a86351a7b4cbe119ad3d9e258889d09693d960db8c631ec730243114f618d1200727afc3150d053d7637d853b0ef63d6e48b8bf717013d660db8f57876218a468187849eab245c5fb8cda9ea7252c66b4f518df600727a7c77f1e9b20dc4864b2f8a8632dc5978c609e9706a43114f498a4217427a3c19d08013d1674a84189e8706640dc4f4186ae1dca79fc7090e0e018279ec35f1e77034417d4f3988ea11dc5814f37878a0f1c0304f3587aa0c2c799cd650ed53cb61388f2c9e63051c2e84f2f88661262796c16d07a13cae1c8826d072d3ca61d088f69e3b2f041ca82951b0d06c61da81b1083d3c6e1fb838e9e2b0ffc0844f058c660adc4484ef186b60c92772c3a71dc30b8c5c185589dbf18443a587a09dbb066c0834ed586160a1c1864bb38ad215ac0bd8bb29b7f1db46df4ed18026005401c4ecf8b1e14946014ecd8c022a7a62fc5450b752d1605d8c5f168a0b8a75cc69d14413ade08c8eb3900a22aa753c90d10de16da752c54309453a7642e89189d1b2e1c41d4e85854e105a629c34718a539c62a18a1a974b1c3c5d24e4f8d122a42491c035006215fa44bc635112103c60298896808f011c5238a1301e2248c1ed8e270bda17e451b8bad12322e843e38d8513ee3ad47274e6d823a1dda727cedd067228ba713c3db0f2a372648f8ba1175936161a88ee09b071de43d343ab87520eac3e78d7b8dfe1dea1d5c3ab0efd0ea61d48ccd8e021df25e1cc11179a20440898ca8974711046584b7d979a30445fb8ca91cc220424a5cd030ef5248e78d80f1808e291c5098a4501e2290449185ed0bf228dc4a58b698d5a28ca4a5c59b0b16121c4a3c6951479248e50989230d5a0cbc1ed82ab0f2a249c3e3840f13ee3c9c519492394261ab41ed8795124e1f1c50982ab083a06bc20b839d073e103c49188e7124230444278a33128e2df451a89f707b61a543508a3d14763c9c320894b05763354185820701be1a0c5b4846d105628da5beca33055626f44be89390d2a1a8451e8a3b12163b6c4a586eb057633543b1820b1b91251e50989470bff1a8451d440f86a20a8e0db841c81e3011c5098a430d5e011c5218dd9008e28cc5218a470ee623ec58b892b01e227dc1ed879517d617b47538a36845b08346ea40f1808e290c522840f146a1dcc48387c7120a200c47d892b11fa2dfc52389bd12fa24e450983db199a06dc64e879517862fac20e839f073a17fc1518ea50fbe000c00382c10fea3614078822d0231251e38e87210e4e28fc51e86490e0a1af678a86e28a6310d42788466881f011c5218a13081e1a9451d440f808e290c6ec80471486291c509840f0a6119662e685359dea15b2207ca43081e1e1c76f440f94862df420745318d5e28ca207c4610a8e28dc1ed8bea808f008c5168659068a28b40238ac515fa251a023cafd008d0e9632381fb0ccd011e5168ba315c20e9454d8d2d1226213c15a83a7145a35ec5088b6503ce011c2f68e4f179a0ad42ab83a39cda20e2023c96d145a2d940f48d2d12262f3473889f1074626c41d382b505c602d474689190f8e35ec50880af049238a40d7840f082e011c1eb85a71d3214c4544440f921a21bc4898bcd0546103c74c8eb90a0a15142db43a59c4e28b45d18ae1074e0ad417180af17be2a242aa89f1136225b474285a5186a28442f785fb0bee360c0db83a50a6a34b46818628874b0e9435e8b0107ae3bc2742cb65074e0ad417180af145a34b448c87c70456011a713ca2d17462b841d382b505c602bc5ef8a890746389c2d28a111ca706dc714cec91a59389e05783a7145a27c44d8896d1a5a092448b89190a6a14c45fb87c70fd6188c02387b3035e0a8c5804bdf8b4224f25d1c34d174519660118a2d15c61ea456e8e5f145a2b74155839b1ca628b41a2839b056a0b8c0578bdf0bda2b747148a9b1af62844713886710c6213c7278bcd056a19640f388370aae39b63158e9e9c9f150c555859f1d6a163452f80df191d389e51682ab008e169c7134e29945a393c2eb8dd70b2e38a42b54bdf945a2b745ef8e5f8d422b125efca2d15ba0aac1cd8bdf1ca72f4c43289011ca628447938e2697bf28b41a2839b0cb2079c7368a9b15ba2f7c56b8c898e0a3a725efca2d068a39c41cd82b505c619646bd8a11191207a40f380b5015e0e8c1558bdf116e218c66b80470b4e2a225efc9f1136225b45ef8837117618d45e68acf1cbe155a644c0af145a0aac1a2839b13e226c44b6854319122aac29c859f0c423a54023ca2d13e6240420f8e53142206a40988f27008d39b65168add05560e6c7368bd310ca2404729804f142139b62aa8a2d15ba0aac1a2839b13e226c44b682b505c602bc7368e4f0bae2ae474281b50fd6107c74ac7c711813a161a283a305560e6c7428e95116e218c3108623082e14cc29c81af07ae1f4274ac65903ce0ad441b862b0ccd3a161a2839b0cb207a415a82e30556154c2a88ec10f6e14e43f68621018223043e389009cdb0e6c15a8a2d068a0b8c0578add0f0e393e2b68e2988c2389e3568a8897bf188429c87cf1cba1eb431d8836972718ec3da47eb836a188a2a7c22b1201151e2ca85668773) (ReplayFast.packedGroup 6 0x420615982e2a0ff152c3008c5a92ef116c4bb507d8eae1b8a83dc44b0aad41e6220855ca0ef023c0468055026204bc05080da9e6f0a9c79b507596d6101235ecc810e3a1c8435e89e28a2722044958512a0e707f417f50719242247c5e68ba12082155a837c0bb20db306c5f78fc69abb32042e6876f058e3572835c3e1166941a626c85caa0cf0aac20f4cab8a8632aa832c43b09251d6e3ad841aa0c710ec24c506184c6105a57bc5d715ed417e2f68cd68a7b053c1ca40f181e214f244ac8950a792c6e3778b1a99df22047f44c8193ce33bc64089daa0bb0a1c20c505b8c36163282cc1b719ed415e21b846899df33bc4f35055829e1742677c64119dd414e5fb8cd6a0a310dc233504f886e3fd2826c54b1be23f6a825cd6d04411f8e054876e87db0af41048f76854b0fb439782a504161f8a824cb0107661eca823c4910cfd41162208664a08704c409780a1021d41062208c230ef540fe0688568a07b12cc79784b4a0771c1c22c86e10a4e10fa81cc3bf058e0e3a81bc6ed0d8540d61948fd3064d40ce7778372a063094c373502985fa0be40bb9028a05f0b1c17c902d87760ef4030502b8592191c17e82f90cce19a40bb84ff205309d4030502785a60b54477502586be0112811c14702f940862d58045095d407e4468924a03b191c335501b8c16052c2e650198b2e159a80bc50102f6018272bc5511cad40561638f3a8a1f223c2db8c5f0f2a143c0c4809902ba0a2c3ea87df160220343da8ea302760b0444850139386004c008801511dd40463558a14a01f1a0433f8481043a00f2806c0cb01a6054a7a4cf490b99402e05e87eb181232a2444c4c511122032804c9b70026005400888b2a00f0acc1988308a00714e47bc500182ee00a27ffc71f147d3ff61168309061608340738a069ff3284c51e8a2f148223dc518422d954208b45324f3785521f423eec4230fb9002e0058f369da3002c7684ba580162e9279fc00b1e7d2ece0058bb29d13002c7444e6b801639aa38ac00b0e2901de00580769853002c614468b80161a2a03ac00b00e900e6005803880f3002c03c403b801600ea6ddc00b1b7500f6005803c92bf002c4af4dcd80163732673c00b19cd32e60058cb8964f002c5934b4f80162d3a594c00b1651018600580609627002c5894b2580162c927b0c17b02de0e4a040c00b007600f43b68683115e02047b088ac9feb13fc23340818016020480388e91e3e22fc00e876d007600f43418693115d3fbe30087909ef7168c01440818f0e0074040900311d11e5e2d1812881031e5c04088f28f2f002c7ff408180161e5c2f080750bbe06e403c80d50bae020400e8039007a009c2f78fef117e3fe42d08893055604a445981b70c4623043e3840f1ef61e8c46e4fef80161e5c2eb80810bde152c00e876d007600f466b88bb1822316c7fa4797801600743b68039007a1e347fe808120121e8c46e90011fde3dec2c985f30f2e23cc490854b1822403445f900b0af1403600588dd006e16842b4856702ee0bc422e8061116a0f040118860a017002c3b6803b007a11c47fa500991d2401e801801ca00b13c426d500380161db401d803d0d223fd27fec00b00ea1e347fe801d0eda40043d1879b11d2257c34888aea003002c03a80790f5218747ffc5971b753ff62e68b4d1ff705b40a84f7b87c23dea7fcc1790bca15942b184ac9fef09ac12a4fef80163fba7fac683115d3fce0b781529fe319243a086869fdf1c74393895f115d3fb610182fe9ef317e43104f738afe14442be4b6581ce045257ecafd16c9258e32487451ef1255e7b98892926f066c084400b926e258c00586a112ad3fae2388fe98a9617bc2bc4fe18926164a301c46d1fc10396072860310213f9e05d8fc69fcb04141964fdf8a963f7a7f1c7310f253f8629684ae9fbf18042be4fdd9f3a1da46304fdb8c021e527ecc54b0bde15f27ebc5430afd00ae2e585290dc1003e3a3860d0f41003607c83668017258c007800b001a00ac7eac8af0d2a224a7e9c29904453f46155841718e71df4143cba110c909f6143827d082d00b63218c72805700b40158c389f9f1a944494549857e15244484fcd81ce204263dc84f182231ea7e5c3bf05fd3f26315876e9f8f15142ac4fc5909e3f0e4908c1e9f8324ac60f4fbf8eea049a71fc3ad1c7d09861d6826105c13ef60948f430b193eee2cc856a9f730a4c3424fb784a20e5a7dac62b10713ece1b18126992f0acc19889131232211442787c705c2325c1834fb198ce21927d7c2510dd13eb614e84049f5709441fc83969f5308947d3c3b1082d3e9612b83949cdf0acc19883df01d60c2a58cc1ef16312f161d78e6e8c0b1dcc5e2841888df1814237857898df0cc41ea8c6e9f471c843c94fa1832a043a7cfc5ef196d3e761d880bb1f35227e05d889f18c53e6e17188451f33244c60d4f97841a35f62388d7c9f2b08843434f93813204ea7c8c29304ad0fbe1f780e306153e3e2eb856c9f1b2e5c1714ee58a8a3b927c5c0eb0af93b9605d8ee49f1320dc47d4f878bda1e8237ec3d90df9058e20e8163082d3e162748cb082c33e1420c816119513e160b28ca89f0716742c64f8187421df27bfc5ef19ad243e1d3890e9efb31a43b94f7b91de0f6c16688609ef309443714f7787c20c2232bcba10ef62dfc44886570aad))) (q (q (ReplayFast.packedGroup 6 0x29047ff8a3c99c313bc2e985cb02de13e42f544ef8a2e13bc06a4cd9879a174c2e5816f09fa17aa659c1b71ec6318264ac0bb068e3252657c17707a1325e1cb81db0445320e2a188a70ed611dc23a8d651a4d2cd619882b301ce02ec0db8b3510960452640cf8d16692ea65d4892e91db00dc0098015002223b2234c4b1096613dc2344c6b8dd61b844c94c43953e30ae3478a1c97eb0a6c0374bdd939e2802037c03700dd2eee01b86131ba2004c0089013007600e41964af792462bda5bac7651be92d162a18dec869f0d3c5a2402385b2008a263c64f098d25ee19d906a90ab0cd442a475185a225ea3a7c03702d601822f3c74f00fe1d422f1c5e300ba179a57bcebf1bf927ce2a58e0a93df1e3c02349eb806a3ce24f3c2d9008d008e3c78022898f131c81d49e3856a3b924efcbe91d3525de21b8976930f1db44c349db92b239524e9c62f206d273e1a38f9c93970d1471f49c7885637ba4e1c4311bed26ee2948dc0936f19346e149378ca240c2496c2cd1e35243e3228e188d7b0a4c74b465d8a3e4212174c65d209d08a60ea8ff6842f029c76e40938962146425a408f806e004c0088015115d023661580728107029c49b4073806e004400a801312bd01c601b8bdc80df004c7354037811a320404189eb04522bdc4db803713e601bc4e98c430edd00de04189eb006e32ba037cc8313b600dc4f7808313d601cc038806f012626fc49689cb16ea273c0468af7136e1e8c4f985f91ec90236046808313d502364f389bb011a1a544ef408d8126320c4ed8c81138602340f38667042e00dc4f7807300e201bc3d18789080a011c3aa89c720961a02046c03713de02344908c8313b6279c49689cb012626ec17489df19c2274c3d189f307c217e45bd879913c6085c35e408d80e601c40378093137e320c4ed892d13962dd44e782b30662023c0468845109e0b9466c80af136e169c09480df0f46358418542e98d2a279a01bc07300e201bc04989bf1906276c640803707621bac33381e705d2270c5fa8ba285d300dc375890f139e320464189db0cce079c17489b700e601c40378093137e2bdc63589ea95ef24b44b389ca85d301cc038806f012626fc1d8834701760ba45c18fdc921f24b44e58c8313b632045f940939376024c67d833913850c6e05782fa81270c6c4e9892d13963204049808d192e12bc23f8d208637320c4ed892d139632045dd89ef0636273c230909315ee19a4179856c86372eec4f7831b13d6320c4ed892d13963204049808d0a861dcc47d8881192e1994257846d0af21e1c4874c979906276c4968d5d13952eee18d89eb0ee623f45bf80370dd624b44e58c8313b632043328c9708c2273a18dccfb1386320c4ed892d139608a45ba89cf1abe274c2a18bbb1e4e26dc18d89ef121e32cc64b4bbb93a60d7c4db8c8313b6320418d89ef006e1bac33382eb21250c6e64189db125a272c5ba89cf1386279c18d80e7036e17e45dd8ea09abf320c4ed892d1396024c046859b096a357622a908a99f70b148494c979906276c64080370dd641146584c69802e07f465c4bd987622e8e1988cfa96fb0b4c3b7497196fe32c2496c9e70d5a26ea487c07100de01cc2f685ef1aba275a10bcc8313b61bac38282168f070b341fb83248a5f0b1407e83590651085e01b89ee8107279c35589ba80b3244c5be8916806f424c038806f00e600dc4f58059137e020c4e382cd13860cdc7be408380e601c4037803713d601644df890f00e601c40378349137d016616289c30ef6244c5e38d5f0ee5015e1d3896a806f0ac463489cf00e201bc0398037002e006405282d501520b2c16889c7137e270c1d387831226211402b89b701760cd417140579906276c640808f011a015c09485a704022d7a01bc037058e271c3bd89190f8e0b144e189bb13ce01561d08910806f26ec01b89b718d2273c039807100de26fc158834b1f3900de039807100de26fc5858913179a2114634805501b62f64039807100de26fc4dd82b1139e01643bc85eb1906276c640808f011a085c4e183331cfa0ec45858e3f178a0b8417181e9016a00dc094859f13a62e8c3344037922e2fdc4e18971010601bc49680df0246043c64b83dd07be0f544e382d3006e10843d887ad16021f3c297862100e201bc03985ed0be2162c4eb84390b9539f602a80db011e02340379076842f0444039807100de26fc4b88083125a0c0c10b835d059a39f42108f27138e150c65489cb074e3ac405e907b068a3b0283bd0772152049a85ccc67114942361598331211933f61d88cfc9e83338c4864d17874e1df2634c9bb217227ac35789cb1a2e168c4db8c691e8142e64dd8c8313b62dd44e586ad13cd42de1f09006a16b077411050b383ba1dba858cc5d11c542be1af8776a15b150c5a850ab850e2442854c59f021d429e0ea8202a14b0efc3c650a38b4615a264dc3d519353e1e7c38622a1430acc186509f87322fb284ec01b0921426e44888a4a13321041705097803200a284ac94b0c45424e640876e84c7098c133841e9887310c038806f00aa01cc16682d1058a271c4df802907b6113c63f89cea1230d1c7ee4ef1858a3bc2847cba10ef542361d88cfd1615422e6408d20a113208c843c5f31831421621c849297770f844558c110f8e22ec4908bba9f8730447e150838762) (ReplayFast.packedGroup 6 0x292c52c869314a946ce52191b194821a7451d51af878601828d6c2c71de946ae5828308a0ef40b483b51a98342066c1cb43e98336029c08743e787ce0fa458051a78c82163c2c6852520c9457e009915e9f970b1c7e551a59e92246c2e84b8b8ada02bc5c551a39962155c2a28a9ca3430b0c41b519f8e821e828cec76f05920b2c01e519b8eda0bf28ccc6411f29465e46787faa32b04042c951938c921d045f3485f8b16163424780fb1ab90fc642f83f0a32303447dd518f81ee164a707c1351c1d463614c8220a3170f3425751858c2646125bbcd6b16ee184c3088d5ca3131a1c8a3881ca30f03dc05651858c2201ba8c1c6410119460632090c4a2ff0b3c10e8c49001a0c928bec19f059a0e5c6c5826d04ad45861438e2a9b43122430986110f3e1e6c33e8bbb0eda01ca33ec6130c2219f410f8da10eda0b3c8b586869b43087c19691610b1226da33ec2d10022087c85e44898912005c8ae867d07fa0ffc8a9467da2ba0b443d0867d2179122624487a122d231248b5859289130ff41ff879d1b42454c88380790c96122419186869a2f0e9c68b917b9d3a0dd28bcc2cf00e945de42287d8a2eb0e9c6bf506b8b2a41aa8b9c3fd07fe00528b8c56b128600a28b3c56d023e159a6c3c1e31b0d44fe8ae861322cd122600a8489227d45be1ff80ff065944263a59108a2db14943d0516b891a00f28b4c1052281459e8ae8611002145867f2832d217a45048a3916100713f961ff8fe4a2cb0ec420c5163933604a28b0c48d0d0d3d8e7b18558a2bf004400a88dca2bb040c2c9515b8e8a1d0c6ae51598c26041433e8592a2af02e40e3515589b209528a9c48d091e004401e4da1843a1934009874b1b41454600a8011002623ca8a7c21f1d12164a8a6c6ab1445452e1d08c93173f2e7c43251498e8e1e828a3c64d0c9600e265cccb901ae016c101514583fa0bf28a1c21f07fa0c928a0c74b0e9a357289fcdd10b2544f64cd85a9025933d60938169037120661fb87a085030704140825f10312f8e5f1862488230b2c16488dc880f17e489e877f080e1dcc47d890512562fdc67a8bea880f17e4203841119ee2faa89ec5f91226243448b8bc712562fdc3b98beb081a188a89dc54518a9319e63f901902ee13fc030427d8b9a172c0a384d100c108961d8827d082e0b8413082251033085440c81f48ceb0f8433a8c66a273105c5ea82e0a26f0d7402251358b2e162a6c4c3c11b1138e62268e391da1319e3c98c67123d44ce1fe90a8a2631c1c70e8681217e076c374512f99ee1e52896c2ab081d38863408e210d0544ae1278012a253287471e8a00a24f23f45e98c6ca24b1a445505123872a06740a95121954a447e3558a1ca23b1e3488dc3c322330f04030511787862e9288ac4bd0fa1444e1f08a4ea2231a745524ced85f233b417f510f8d322872830c26720c10fb619c83eca21b054c030819d0782091c1c7510b8716432280bc0c5214500de01b9016a04b00dc8125029806e40a2817c037205d408601b9020a05700dc815400b806e002a5d2c03717493cfe01b8f3e976700dc5d94e89806e3a2238ac0370e29004e01b8012802300dc0084015806e00526e8c0371ba1339e01b8ce699e300dc6784b27806e2c9a5aec03716b92d3e01b8b4e808b00dc0224b53806e2d4a030c03700c12c4e01b8b12964b00dc5924ff3872a0e3c0ce8ff29f13150c7c48772a21312143425107806e01bc0088015002600f43424285854e0a143b15105806e17642ea8060a2070344880c1750ad143fe326864b11d143f6322864711d143ee13982fe9cd300dc00a8e6898cb00dc306860f18c943e601b8ce70e3143de27f85010ad943d61f08adca1e716246da502d806e40b2878c17b079d43be13a8273060143b61438f8081e318843f580f0a1d700dc25784ab0b4e0112874c03716261b8a873c58b0b26167408350e5806e0f0c1e0837f00c22c9c26885ce9daf00dc00a8ed6a1c7148c870c5d3103a172c86fc16f1bdd43762c690db8142041a86cc3f9071e0a5c3d04d8b834a362a86bc76d0d06269c86ac29b0441434e168801716d60d6c050893aa1a317542e850cf87c21e6212ac6e70dc20a5c12a50cd806e004c008801510c1432e07680bf0fd31fa43f950c9852a0952863c17905f5431601b84611d86199433489430a0209cc03050c38cca19b4860c647040142fe28f843909b542f6081832ca177006408450a98e9a1e826f7c19b1bdd424e3778a3ea10b0694842508b874228c2842c19d0b9941de0a38394a0d7120c2c54c158a863052827ca43067a28ba40cc819102540ee31a86c2a06f0ecc818c2a9082d3e4e2df85b703163e4a7ffc10100e93fe64898bcd196103ce07980749fef052c62480749a1f343c3bd4f419e821dea7eec68914813e7630789be9f1b166c32e4f7d843e1a0279cc44116353c6e6d88a309dcb28c415d8a2e9dbb13cc26e4ed18bde188274dc331191d3a5e31686fb1cfb150c735cf4d0ef539565348a170d1e29aa71fca6903e2285a4c7c98f1429386651883a11ff1382e2e985cb02de05426fec05b0bd537de53786fb14d137d60db833b023137be05381509bdb28bc4fb8a311b870cec1ea8c929ac3358437d8dc1983628ea6b0cc1b1481357e5208a3d0d2628ca6aec03700223b42693ca911a4328f48488a0699f7)) (q (ReplayFast.packedGroup 6 0x4d061ea8a68a5a34b443c8533f946a07c450d51198f1a115c88c533d947e2a4c64a8a08a66b40b41c74cad8f2a4cd4656931ca6770a4c34353398a86316a99bc22126494cd660c8a5680573be401592a500292cbe5208aa5152a29645978a0aa667078c3b75331871a1b9a6b1c76d0b92358a6aac2d31aa941f616a838100ee41f298bc2d3262d4cbe93e8790a65b172c2e684f1028e0182995c3e114ad4ca60a68396a64f0b543b753258a4a14a4343532385a648aa990c2b314b24c7e3508a149aff1a545164b558dde2d546bf41e583ca1d4a943d287145548ae03b807900ea48aa5c9cb930fbd4c7687a8a58a6370f8452a5319876235fa833cad120ce289298bc253072d30ae6158aa0a62b2b245488b1b158d4c4e49b807926231b849528756a61f011c966930d94d21a8450b4d8d80fe3632985d2910ad14c263448a68a60f087c192530599a6401a981ca591c562852980cba125b54bfe94891a5123601f48ec52fd94ae2b1c47b8a249a374a940158d1aa5f72aec511892f14794be60eb876e9e5328847948a52a5ef0b141ad92130ede076449d52f58d2629ba7cbcf9714814bce8eb92f187aa2952977c3a111ee2932976c2ff05f20d7c06b52eb8ba23be46ad52e98d520072973cba125c54b963938d40994f083465352e38efe0e8460d8a30a5c349b46a2852709254b7e1d083b114614b7607c8d5ca5b71dfc3bd8cb50dde4b665d68a6ea5af38b46a052d587b62982968c79525a24a22969c06f1aba0caa968c73125194b3e2c6852509254b36537802314814b2e0538038a127424c5204e919d2229d28ddd1bb15c14b260cd85929d273a4c54d52a3a5461e42932cd4124c94b1e0b48d5a8057135c01552c58b9a1744306891aa5872a8465b8a06a5831a544fa437793fe38f450d4283a0ce288a120c37706ea0a0c12052bf9a5a299295ec011028a091403052bb96f224e295cca65149e08b61ea822ca56f292c62d8a54a56b0aec45352b395222a2c62d8a76a5630f5452c52af87aa2932956c2ab14414aae15d8a5aa5530aec448521da43a2922953c0a100714a9637082970dcd4a8e951872714b236a453752a394d636a452a52a180f61d5a94fca6f1a5a2902122c749048a1b8a8bcc2d122f14a763d085cb2537148c48d529987c2292294bc58f014236ea895c65122561b8a94ac58f0ede040c3288038a523172c94885d09dcb2aa45668c5b150d32166428ee4a5272a8c9448beaa523067c8ec528f843e0cb27d0c131127e3e84096528d87b629aa945c53108ce13f42e5528987b629b2943c1f114894a162eb8540a50700440a8528180fa246a93fd2470efe323465a527da4fa1c9c3908ac6a4fb2b243988ad0a4e30b1c9384291852a0a4413b4fa587e60b347d2527b84961b9a93cc8c5080949de2fc8aa2a4eb101491fc1a5247d49ce3b782d505a636ea938c2d3040949263b68651249149be5548a4514ba21545074d978c1a1d1c6cb526d8c12162a91cc2c7247149ae8f1824b0dc61b9c26b8756a4d3295c3778a589afb292450b8a75146229845358a6513f608342fc8d7ca4cf170c37085290ead49962ad8a64a4c72f2c89652619c32291292fc76f1a3a0b2c03a523b8032136491d525d94ee335c54a525b9536291c6598a10a4b33da43ca525594f22a843498aa4a43f495490f877aa4af0b241658dbaa4ab34b452087c1147d494e0bc817b05fd49461ac9212a49f29cc522924d8736490a74ec3a71a5a3a741b9524b8bae1eaa924c0ad00e9491e5d68a68a48b01f4201524394e629745668adb11ee28aa920c2cf05a201e291fc07d033a246c2e9523d801632fa8f5ca2323d62aea91dc5d302de06740a85239a05a0bfa91bc05f04a948d659b92170b9548ce008852120a945d65388ad315be2b648ba8a42a46303142b44cf9859633e235bc6b706e548be15a8d16a45b164c2c5859f042d48ae3aa80729d573aac523522989e210d4232522794d61c9c537422d949e08b450e522594e2290c15a8374a447032c06483cb04ee0182910ca8515961a4c56c4001800224c290fca6d0dde29ba90ed1cb14ca32dc4fd4cc9856a332290dc04714e9486603f8400a42f246c21a8078a42b45ac2c75213858a0bf271fce3f146148462e791d90ad1483e303920d802a00446dd51f1a3e236c2905c433092148265348a71240f1a745375205840a09da614cdbb1851480e1a4833114b548060238a62a3b3028c8ec51ff93261df28feca73148a24bc51551fb80ba017c1e751f9876228ea8fbcac5145a1a3c56751f585a646da8f9ca87159a1a4c56d4f979592289c5418a5914163e5c55251f19c5a36128f6c99323da2b0a8f7c3f907f6004a8f6cad50dda2b6a8f5c6a1159147a65478a9123cf1a3c50d51e58f2a1e4c8e087272385478e14e82950dc547863e3912ca3bf285489689f8a3bb01f403f8402a3b71a2453751d982d60542413c2b5104d42ce8598686a3af288c5358e2b14794756096812f02e2036a8e9ca6b147a3c2450351d194de29042278a0aa39f2a542a18aa4a39b2a4c31a8a90a39729942a18a62a3932b0c566868f1455471e57185f9155147162fc8a9ea38717e455051c195ba17e455251bf959211c454151bd95122b743498ace96472c8c55e8635157546ee2fc8aa6a373289c55f86a515b146de326876ea36b) (ReplayFast.packedGroup 6 0x17e48f84fa181a20d7c2d28fa0a8ef165ca38547583a600ea738ce71143951c6a38858ca4cb0d6c68e82c525ee1dbc81a864f254d1cc6949873124c951ce00c8106a8e3162c32e90dea8df2a4c3988a9aa1bf172c86f85d2a8db025c2a183a10efe244c5e6890d056a318c05e88370c721ed43d8880b0fa61fcc09e870122f603b2a35c3d5089d45ee15d83a11f020f548bd41fb8e2207ec3355469964e1e1c0ff866aa86b2b248e78ad1286a2902754c2ab1d51519e50d8a13192a27d2a32c52309b92ede2b69383174a2edc3c654639592518652c8ca7144d517e5638a57194e2892a2ecba50f1a19ac13883c8a8b7017426e5459836e2822a2bc01b0c8a32faa2ac5d727e9514e64a8a04a8a32a545208c951415481e9038a68a89f0cf452b544d9a321e3290cc07d2431512e1fe87a0a78301f400c84d302a2174a754d3c11d521072a24ceeb0b9a511e138816d00c14eae04c827a96cf4eac2b3427b882e106413d818116cd51165268a2f18c227e2a21ca3b0c5a28f2a20c3d5202550fe1cd8a40a87b2b443558a24a877016c10052fd996a4bf2a1cc5270a4610fc03c543780fa01ec3a94d9f8e8e367aa1ac635279950ce5d0921ea1c7149c8714b4b814e2d2c2e984f30b9950c63b7925f03ae01d4100814b1bfa17329cfd0691bfa4e7aa17c26b16394e7e26c9069273e45520c8c6370c721ec44f581910af150b63e08ac6a57b44ac95e80769b5f18d46d7542b89ae24224adc4d712b550a60cb81a1025d509e37d8f80a84b1dec3bf83a11bed3d4600880131ea222b2a11cac91a9e2aeaa10d1cf25522962a0fc5010b9550761fd937f00e94a0e0c981692505506e0ff91050b5d50660b683cea82f13cc2e9541594c64d346ea8a4ca82717342b6819d23b14fd69fa85cca823190c8f186e3045219aa92bc4d724ad3b8e1d08ba110b23e041b986eb1dc5503e197893aa81b004c00a88aca8171c7440c5403a80629f29b9c5c526e550266fe936aa80f4f1c8735405953e294c9fc8a04a7f74fec551540395762a3c99c8a9ea80329dc53c8a330a864f32651d283002a328a9ffcf8114d14ff65108ca714a54fee5048a5727f306dc5b24b8b87360d2415a8b8aa3fb49fc8fe8ac2a7ef0fe438a8076a7eb47642b6402b8c9e13640154d73829e35cc29e4d238ca2348c371538380b64e0a9f9c2ed13654fc65548bad14c94fbe1fd91ef002a004447853ed81ee00e2885c79f2216174a7f1d2910ad921b64368fe2a7d71da45e253e78ad24f9c2b353e99dea15a29f3cef523494f96125853ca7c7053c03c43e387c6071a9f0c4d900ed4f7e2fc90cea7bb134488d4bd19a822f4452453db96261e329ecc34914794f5e3c382769b23051c6c89076a7ab13242668498a7a703542565257921209f28c3c14f05aa461a19bc33718ed05ce0b8817305f5352e6a59256a5cb27ec9728a0aa7a327ec5d68a0ea07f168c81f51a19cba46843d653cf852a0e429e6c2b5106d4f2e121838ea793150c52653c7998e4c9a9e2cb270b8617149e1c3c1049649ec3b6839488370e6c664841b036a04f29e0c39b0692105a9dfc08b010e18a29dec13319914eee2388dc49a2f0f4c3758d16a30f03148c353b980f213728aac01b0c9e45529dbc64f09b224229dacbad14d54ece5d68a60926f134449b5077858e41dc03053b184962c9a9d7c60b04a2004238ac65105a61c529bfc2d526fd09f6882827ca75b021c044841ca35f004476b45738ae636248d750a780161e322b9c391071e051c12580608a232c9c13e447984d6429a216c5110ae610b423c53ab8ada168c77a53a9820611fc01e435586a60d544fa53a7819615b29d2d3a503fe2c9c77553a584e21c1432181fd0016134412a53a383fe4e86593878ca73f174c0b78f3e95e7168c579539d81ea00e229ad391220a14d29cdcd43115d4e666a188eea707034c9c15397874e0ad41b94357808e29aa1a6c34d06ae27da9cac2370f9d4e4e3ca8791263a1c9c98d5391a20a17329c7c4dd20a948ce9198b36a71b0acc519869b14254dc69b88b0ea0fb190c138926b20fa3baa9c5c8f90dc54e261fa83f3002549de4958bbd23863f8c93b453d85aa14f29c3d0a503fe2c9a9c2c8230f254e0e882856ca6d70b1c0a7936b166d4e062e685cb028e1334030537f829e2cdc79583910ba644140bd84f30bd53cb67968396a6fb44147bdc56d1ef6159a23ec47d00f14d9e47c9367040139a60088e68a04f0b34813537b85663dda9bccda507253f8600a8d5d1fc10ede1db877e8b5f159c2b680d10b5d4dde0ff9238a6eb45749b653739e5644129b8c4d300f14dbe26980149bfb017c6fe536da6ca164a9b5c5d309e640b49b4cbc1072a0a5412b536784e20e4a9b2c6450c8e00e29b1c015029a174a9b0c3db1d213ece4cd8fb2a6bf14ec53b4f97a3823e5a9a6ca1b041a293299ad239058e09ac99a507da4f6092c2e384d7269a3cac83e8392a6bb00f401c8590a6b7174c9a68f2b05aa485a9acc26d0dcd4d5e5138adb157e29bc5208a0b03e20d2c57e535594361a84547535394c2298c6a38a6aa6a34c3c90d534f94c2286453f8ca714954cee14b933a96930f045a4534d85a6091c1cb534b8f1a174477c876f07063fea9a4c6070c1600529a3c5290ea94d165438a2b0d4e2b0a9a1ca870d3e2b0a1b3c367064d))))) (q (q (q (ReplayFast.packedGroup 6 0x498467094a50c861dbc9cf8c85074250c424c81331ab605140b782d71622004c0eb87490cce345c3d044998ba6135c9718499122612ac5e6884f08825332a18d39f0c8650c433386690dd611043be8913179a213ca66ccb1257152966429433109a5184a2f92b90c6a1bbc73e4ed7896612d479785271b2f48643d0427b83224bbc2d3877504f6523c67094810c864e7ca2b876f233a4e641658d9700ee00741d088f71dad5206a4794412946511c3b682cb1ab6017402d816f0e3252042e554a38b9a174c6fe84f30bd643c438c817905f61db41659481a42e1992a20c07d286e1e840ce923f0b9a174c6fe84f30e321374a11c6450cc909ee1d0827b07a61e84a1194812942528c00787492881528e642877f2866244c432884518a637b2a50c3d513f15206a1b81410296190c9cf8f3f00ea1dbca3fc1d70ccd508e1e987a10b9a174c27985eb0a4605d4a1186430e921dbca2081a70152042a13dd47f190a0e848e88375026609eaa3fc85d12324b8a13dcc85074216cc2e685d309e617ac97181591226243448c8bcd10ae1f1c1b983751bda531c75885431072511431a8639066240dc13d5243a55e29344ff833b2485515e321939f24bd508e2e685d309e61374a5b9456a4872a2c52689ff1926476e5e58c9185760cec6484ff988da14b42554ba995b629cc1cd8ba9141e0d749214ba987360ad419781b701762ea20c8c19123912ea61718bd310ca107c1558a2a832306445d4835b06be476c7fc94a0a3b729aca118a0714aa24643e38dc29ff306445d4835b204a3fe466c8ce11cee535c1af835b284a24643e391db0d3e27f46e18a4aa3b70e844a74ff9a3b618b4344947e975306443bb8ba915762afc7fc85a729d13fe692389190f8e245c5fb8913179a2a3c5348abf140a06dc6e1862914a614ec1628a7d288e337454f94a319512ea63bb8ba90b3e169ca528ff915922a848568a7e9ff352043448ff8a94b1ddc2d38a911887522454a4ba983222ea46218a6b1592508c50386fb074206dc48b891917ee1f1c3148dc30a76295453f82c519ba511c5508415294717340578dfd21e20bea863c5d31bfa13cc87890c70bd5310e6218cdd185d4ece50593098d3e27f2621cba9284a244c5e6819118860ac43b494d5288e156405782fd04e243c42e64c43a84a244c31688390d12473a5d4ca63152a0e8437d877d113f52d448c43a7a55e5334526419183222ea4a71889f19b2338462193b31752227c1d394e2988706445d48eb50b3e163406f94a2874f4c242cd84b5226e0e9c5208a311bda0a1c4b943a7990a0e9c4e789fa874f1a241d34ba9865e29ac5648abb147a25bc511489fa9c60cbc5d48abf14d22a7c51d83a1056a227c502835d1e512ea6a71862d294a0d745d48c850df639f462154a58c5a3f741d8877f12262f3484889fb056a533a0c8c19119ba51c42cf94a529a329ac5488a3d29a2281aa52c19119ba51c42cf94e326134c249d9ca69147653445025309a612244c34693b2a6132f346af90911b6f36dc5054191832229ac5648a91157628f455082b5139e52945038f2714fd0646a7192e3122624645e68c110f8e4c243b2862d288625544cc8abf13b229a454f8eb114420d140c854e98d2629f2984d4e329d253b498454ef85be1562a76c2b5148253ae3448a3aa9d34b8c48988390a862a7c51b94811e4e533aa73c2bb1e66329aa72c2bb192627e21d3cc8514822964505929f074e0cd405d8b9ca9c7479c54754e18b36085c2c654df90723e62a6ec2bb112221344bd4e019b62380448f5447a9b20bec17e91fb288d536e1388060a9b3028c0b580d6a48b0d6c3bb859b2489535e3468a60a9ab0ac43b48b4196820bea922c2c505f605e406b801922ba040c3a8849316d60a6492254d393d615e2a68c2b5139d533e97189131072150c5ee54cd8676324aa65c62d089a52aaa64c5f91c4d531e5328a8b089e2802a62ca1b089e27d2a61d1d729832f5497d4b97944e29bc5648abf14822e5ca305495944e29bc520943f068a0ad4a4a54bf953e52f63508a1ca97728ec3768a3ea97328ec3508a12a3a3474454a54b7803251942e954b58f8e0ddaa59c103206952c654486a7145952be5348a3b158a2a3c50283db089d52b6946844e9d8b298c51a8ec51e1a3502a55ce8d0aad52a634f8a889c2328b45108e71142a1c9c6a0862d1c21529e56291c514a60aec106833919a9529654890ad159923d647a9006a947528ca50524da49a29caa51d261190a3954a4f86fb1f02244c427868f1d3628525cbcb97125d52867948abe975318b453791cf144e290415a8ba8832338ac37e83d70321527e5378a27148207c41a28afca93b17342e5865d2459526e9668adca933174c48480ab02a24a8603e92a0a92f140438d5495954a2a5444f8a0aa927289c34d8a82a923247c4688daea91f191c30c50ef83fe466c877866a994701d403c807719453ca67948a68a7a700f403c93d2a91b49f438f8ad6a2e70b143b793c1087a45cc86f8baea91705bc6ad54898d2629da97ed2fd14d9521e1648c68a90b4a9c49d5483954a105454a540d80225032a40c68d14f13fe6541844d1ff25092a3fca2714b250844268ca6a5df2a549778a1aa6134c24537547d8f1e1e9aa3dccb117de4ed2a3cc9131759361650e8a4f140236145e58ca6a3e3) (q (ReplayFast.packedGroup 6 0x47de8fb927d1646350449091e9248a2a8452a8543057620e2922c35f23ee491479394358d1253a2922d27d14de2b2454a91cf15a247046a08e2512422f34a6a4549a73e00243c3878b164e176c2a481ff0cce19b43b6864505f20bfc23280450eea53642e984ef1236147c2594549a73e00243c591d7286a491472a91f724fa4d846a089270f8e15242fe946d940e44b451145fd9a82249c3e39441225a20a22a4d27d1a8224945fb8921109e247c591896113ca2b2454a8a0b15a229640db82bb067639d42a4862306120fbc2fe8b04a86b47dc72a927d286a30ec6a0892517ee17e431181b728af281ca20c689140950d650591c120b235029d4c59b0b1a4ea42c553bd95364ef453a5419a3ae4d42a00c3db23a14ef65558a110836291a9cfd1d72607526c023849906ad21b61ed886ca5eb529c51052f38d122b12973d4b11589475e3d180089ad3531c51b41919e122f2c42a40b79ad22a2a004c0b7001206448eb90250eea16342c58ce128e2437c73b8d4b09062f5c48d5255a4aa437a8ebc0b70012475c3ba947097532a645d48a44a3af02dc19780090322166c2c6858b01be120c23f87a721be4954321876f05620c5c054935d03ae199c37586cf0f420f4c930924d24c24b9c56493b5050e475a973d2e714de292450b83b1041a0aac47a52e79f02244c48c884f0f8e0c2c98152559696246c26e936521dd36e66dc92518d361a4c5134db995061a5450c40b7816e1e9a61bca5d108f329c51540b7816e00240c887770b3e52043218e9f28ae4e7c3b7853f233a207205bc0b700121ddc2cf8cdd1b7229cc5228a0f150e0e6c15a80bb036e314c4238803186e28aa6dcc009016e1ddc2cf8cdd29a236e497a51f18d2629826dccd5f056a273c6dc43a7939e282a05bca9914c600240c887770b3e27fc54880b7074e4b9c43250ef89ea1992815c1fd20550eae5bf8ba1112232a41d586370c7202cc3d64ed789fa19926f0cd2d17de318a398c7311411320605d83351901345e5508c69954a23ce34a8a1c906329b4398c5f91c49104e198833b13ed00260c88009082647cc56d8aa914e631a452e873107aa32443fbc84f10ce44b45154731a866283a209c00914e6291454c8aa9159a2b6c5d487770836104a13dce8f082e02d413d441b87360ad405d83471d1d104e50785a7050b1a4c543427b827a0a9c6f04009832216cc0048a6b15222a84a3d93b50882244c48b8919179a2fdc3e38ca9015e09ec53f8ac919ae14ec2fb85fb0c5206dc503828506be43bc20982c51aa20bec8a28643079e05b4a51441394aa0154511428595424ed448b8bf70c5206dc5038913179a32a405789190f8e243442b891511ce51ec220854314d627744ce8a3d056a3ac4398835d0fee199468b86eb081a104c74e841b050a37823fbc76d0c8a191c45780f5064e02b41e993bc8e6329ac51e82b5276a244c550854314aa20e4198862b1a2d09ee00493b512321f1c489884f154229ac0c88ac904f631a452a8c912866281a13dca6b29a2259c979400980121e9a0c7c84f194e2872078c0c305f50026078819123e200241ad82c50eee16ac6a8864328821cc48ec925105f607fca0c400981e2002497a418ba67215fc0c7946c8013064407891f104f64b8c4898ed70222002431592551abe150c15a883880134b8c4898c11179a24341d083030b6650d4004876f273e0b3c16888f280131acc32a85431962248c22086650dd63cfc0ac87f70d261f9442b8a3328020ad475886370c721edc00487b9101a21dc418845100a213a41208249031604f23fbc543124632c43f28a41150646fc15a8eb1267211142bf8e7d0bf603b431c87f6a86b4b8c489890d24aa357c2a182b5107250d431a869315013b5e0c891f11dae09ea8f8c0f123e24bd697a8a60a3e303c48f854c9949e511e1d088f7143947c65d68913109e4d3c3499460a18f213c41c863528bd3d060fe8b5e9b0b48a4208d2a504521b9a13dcc4301e3064424d827b29c653b42088a7501e20d6c16289671b0903c653285f9239627144a08a491b563d04490891f124a41c45e68c1117422fdc3218cb10af21dfc7bc8a6d09d211dc1d986ef01e11046a71943329c610441ad82c51b0b511c398d0c70b9910460c8827b29c653243988643291e4e7c3b78411059636148f888928e632eb448694d712560aec3988a5ea9db50cc54d8a8b14c60f6c5f5892517ee17e466d89fea9c709eca718a6314ca29d451892e30bf224347b2892b13f6259c6d554e384f6011aa6bc913121a24ac3988e9315ae18d441c54c99402532450854cd93fe0f6ca52cf0b1c5a2faaa19c35f1e4d09ee13d943194de126634a8a1684f7064413d8c690932259c76bced70c864e7c3b782b1059e0b4445a89cf11653b5e1d094330efe22e44898bcd108a3b5c520893912fa27dc51b8a3f19f606dc654863516aa08f411b86290c4602e42fd81c69daf0e8415a8c53141218d4a674c6986b60b147938c69288e528c74fc6431aa1126613d81911d3e1ddc1ae84989d3f09ec0c885a7093327fc05bc0b70c864e7c3b782cf05a223c205bca35068e06dc15a83a1152a26344a48a93239a50cc377871f16aa08f411b88651172015c37e80b7038e18a213dc19125de09ec3bb832f19c23b5c81284989a2f2bf45f881e71d3d2fc65f892e28933) (ReplayFast.packedGroup 6 0x11d4453450991aa20d2173c81505ce1ed2120c80b105a3b6412043a98a2a14243b1418b8752244c6088bcd00a2150c2ac8eb10aae1eb4438845108e2062a979c7cf0fa61eb440a82e7816a0b8c173834503e90f661ec8cc8a5cb02f42ac52d595be2ec4560450f8a8a143a963c78f261d47963c791e4a21b005c8864c818566320291dc01724752edea348bb6a4270b54909520f8c16483a33ec3fd0cf945f60d2917ca5871c349e152498c9e49228d5c5450b7d45be168916e98cf00dc63350bd85a242f2754c30b01d603a48d5450f8042143a5edc08717b5371e3b48dc699eb476467a434d869a3aa291ed11b247936466c88060995b1e3c6564e398a8638e2898c64d226139ce1a38e7296eb00d45ba48f5866223d292ac02727a53a7615a8e9ca21b44340ab473b88ee1cea91dc2d129652d9e2eb8b66a4271db499151f7858e4da233ec74d0cf942ce32690b2a2fb01ec8be4f219e4e3c825ddc61117753c761638f1c9ea300547a851f180be4cd28ebc56525fd435e00d90d6a1c318248704057856a015a74dc2b31d35470e3a493f6a32f19bca465145a47641a2633c27518cd32963268ca4a1f3190434050cf8a0243e2744c21f1d1140161b4936083f7191c0fd4f8d8bae159a7a6c2c922893b160c992c69cc710d4802403784ea00da696c2b51e9a34b26c2c3d9035e18126acc5330c4135060438089083d34fe00483cc986302f47474bdb835e187ca6948618bf617f60d78622879b2b641abcacb0d2a28a208dc5f91aad00fe7a692e2801300248eb803f06ae4e7c0fc8d1d079a51c42cf877524ca52743c58787186234fc08d8a6313f629845348861036e113429d82cb17b5046e00491d7007e4e7c0fc83571a3a0f34a389265293a1e2c3c38c311a7e046c2cf93611a8251c43ba859f0bfa29fc55d939b140e113429d876d036e2f6e18d8bda8bfb1c9c2fe4d41952227fc9af8727036e18a45f08d409a7f002401f8357273e07e41e68abf199730bc56443cd8b3616343bb90df204a13bc1e684b499071a7c5304c318c9e41a426c91550ede1774a4c4c2ba5aa28cc22789fc912b075c16b4357801200fc08d889517620d5c6158a7f0d3e2aea615c009007e046c44a8bb1286a0d5e1ab8ac89763190c38286651b0a199a44ad39f2866002401f939f03f2126c08d91d7112a30ac5d88a6b14ca472c4fd8a490e4e17e46ac90ce97634d845d891e515222a848e18a551242150c60892c29857002401f81f924c92ec661d87271a822484427945719221a24529489594de25844d28ac9152a473c5528a0b23822afc31681b71b6224844928bcd182220e45fb8deb0af20b041618627199611d43d8889492530e6c5d14473a80229ba08dd1d7007e00245678add02364bcc0fcc6430e0a4e94333411ba3ae486a01fd1d7007e046c2cf8c010b1a162ca38835f08fe120c92a9350823700fc8eb811b06ba1ddc2d391bd03f224a423989ef98622aea4b6c69f14fd24a6162902b206a03d442ed3651aa111cea1a835794de473c5528a8307b6305a0fcd1d706ae00fc08d835d0eee169c8eb8d5f237a07e402391f084f70f6c6a08e63199107e653782b504f5046e8eb81f90c0649f408d8a6b12b226744ee8a9115422b2494691c3158e29546a085430576248448f8925182221645fb8ea10af2400c3f580eb01d21734099837506f20e7411e823f0fa6276c23987b4823700fc08d835f1e4e36e2418c35f0d263c9c53b4731a842247a301cadd062f35fc567411ba3ae16cc642811b106216cc8eb89ef023509ee8e78ad12382389208dcc8515562a6c5678a7512da26c44f88ad71d262b747488a5f148e18d4198839b19064f343b585f70bf62264431885d02c209ec1ba403f83f200248eb8c2b007e15c42e685cb23ee12dc181811b01be37bc053816d26ca1e343b78d510dd60c5c66e860324fa3b143988a6b125229ba398d40124fa1cc449494ad147924a649487931242247c3ff88d11b5e4cf2494c69325a91cc65038a0929224b92301ca9b159e284456b8add148e36bc8cb8c94823716347c68592807f30ac0fc80090e6224a490993bd14d6298c53291cb14de27ec5368a310bf22dec0db80bb068e34fc490892514c22f343ff8c1117ee2ec408d85790c4e110401f8602a4270d6c16287770b9a172c6a894d909de484c17d866100164f5481053bda3ae011a494c73123ae30ac0fc93bd06b60b14815876f0b9a191446e80a720691cc68eb8731294629d2398d1d726c224a48f28921124e30443e38e1f0e6228048968a1c8e63475c9b0892923ca24846088e1f109e491449387c70a86477c15d8c910e62281a70fd1cf154a282c8e08e1e92532aac5678a1115ae3a4c52f8635125130ae0fc941918561734a6c92f723ef5384a4e4c2ba83207e4615835b058a17342e5876f29b210f432981d905f930ae8eb8b2323ee49f4a518d411242247c4279245284230ac5298a0519222a7a615cd41124230ac60885432901528e53291cb14de27ec5248a6d0bf235645bd54818d12470ca3dd2c314a9491654589ff192229328fbcaab14ea28447498a5f12530aec7998c90906329ac53291cb1061152627a871683f300248eb8b270f161e1c9cf854906be07e460091f703fe24a433351f7a3ee39520fcc35f0f162c9c162877705f20bec0fc811f2069))) (q (ReplayFast.packedGroup 6 0x4aa486387a315b62f345da8a411192213c42283b1212232c47588441141627945138db912ce29647378ba3041a079c0f490070cd20f7431589eb0ced073e1598331039e221a968c9e515ba470462d8579150611dc23a89671e522962954ca9507cb473454843e3868e06dc3138761083e10741d683af07ca0f8a8f3ca1b068a29349a6937aa3bf0ec420f8c5d98ba21928e6c6951435470e29c86211a062c2a863cf8520e32aec820cabf1fbb1a545104f859bbe3e147d5c6a114453e163448ddf9bbe2b2249bc3d3263a0b346c4857313662c9c38584d1126e415400e4f2985660f841988ea89e37331c7874ee5947638467ee8a3c992f325c16a814f1f5538060a693171bf701ec307941d1be713649b14ddf8d1e289a64bc74904a2470c3278c6989b21ba2625c3f927dd305e6fe949693570b3464b832c916b1c544d988b492730d747938a86910f0acca6f47c58f8a2c2a423c2bb1be51cc65bf8ba1208232c21d5c20d0a860cfc07383ab074f2134186411f823e0f32173cb270b99063e0db833b1922212c5b2418b841a0cfc07389aa823f00242f6818b023e1d940c7899d152225644ee8aa114d628f456482e71b1a2b3c65d8db112422494493884f18222fdc3e38ea10af2400c3f580df085e2ebc52a80e914460fb448887b5073a1f4a18bc6331ede1ed43e7880b073a3b6468f42e78bda1834307808f04f21e8c4ee899d159a4ed44898917179a30445fb8ca910221fac43086210c46025c29981b71bbd063e08f87650c5600242f6818b0c5a18d41738a651462298c5348a6d14de063c53a87270f2207e48388a72831f29bc00485ed062e063c52442e7823e18d431687670eca00242f6818b05ce363465d80470f4e0e9c0fc91cd15462b5c968892118223a8406f8baf218d0e9e6c68cbb0bda2a3c54f8ac51b6224846088ea101be2ebc97a42e7801217b4306860f074e1e8c004862b0bda0b9c5528aa91aa25322173c62b05ce35443b284c314ba22a450794331dca22ac6b28846898718e431b862d0eca0e843bf8913122e2f346088bf719622ed465493391246204431080971f0a380a173c2e715310e9e49c89bd146e28d44df8279074e1e8c52243a78c721d941d0877f1226245c5e68c1117ee32a4408857910c2025c4f5411f801217b40c5811f15222a845358a3d0a860e9c6c68acf197636c4490891f18223a8406f8baf255229521d3ca9114d600242f68aa117ba4f0a08fc11f28610c5e00485ed0c1a183c86683fd175e037c2be87a3114a29cc5d08bf125b5063e9a98d33286627ea08fc18b074e063c0048dfb1b1a32ec023835b1de22ebc1118017189626bc08f8776831f062c1d38dfb001217b418b8aab149e4e4c0c78920862f062c00483a71bf638042a18c69200a17b42d9873103f2384418b91972726305c39d8921123e2494493884f182223445fb87c7269e517c75089230af23834801830508ea130ca1989971d52477a261c2c305821ed43d688870fd64e542614e1195ba518466993928e63062c00483a71bf617b497a87310d1e3842398cadd0e624e4a700c5430bda291c6428df11e3537ee3d18c689a7f281452988a9996e22a46484c69975231a400485ed17b92fc674f926497bb150c5d68913122e2f34608883917ee2ed46588ca912461f7416182c10fd6188c3d681b70fce02fa5d4cadb13cf1a54515489f9a06335a418c6891e5119d60e98222874f00242f6818b146a0e9c6c68a9b1b62248454a8cbb23ce2a3c33a835b1de240ac1114675909e20c492243a79c260b9e54a83a129121dfc977889e8317062c1e6422d958a1c1456b41cf8cea3dda0c5cd3f0bda16cc11687650ece062c4ce8a9112b22a8453582e707361e8c567928d1b62402c490891f18222164750857906ea0dcc2178ebf1db2073c6fd42e783162a8454885ed159a29ac4ac87651836244c12483a7179a30442bc85071689090645488548317062c31687670bda0b649008241130a29944a08a7514de1c9c7028790850b1c1464482290dc509064f3818b8f463804307860d0bda50c431c86370c6a18b43b385b303160a144a6899127e20e6c489890d12322ea4422884f10ae1f1c5278ba31d3631bc1ea833118fa06d41738240850b16cc0c582850c5a0e9e3b282d925c62fc41248913004a2f346088b750af1062e3b3930f26d209e45ee86390c6e18b43b383a71bc238a412489b512ea24c40d781b50316071a987d009139e23b2700ca631c02384c9b08a949c031e8c9878a98845b34fc1168aa11522150c53585ed27a6380456753d3954229ac54885431a5a4f0e3d18acca57f29b453986ef212920b6008801510592ea61ae8aa527e2245c5fb8cd71e4e29e2116d43105b2011c69f822d17524afa9dec7a315512ea63d1828585b22b6c5d48f2705094e7e0088015002622fa95fcd3f045a4afc3d19368a7370d1c4fc53699552106c50752bf8bda2a5495f8a9b07b636c449387c71c56286a95fc22d1c271e8c54c482d802623c20f6c33117460b8c0f68e128a9b0e6c50d837717aa24ba116d4310bda4da4416854d154a4afc4898917109e2fdc66b8a7912ce3c9c527832f04594da654a930f26c34bbca4453358032006c16b532389f60352987c5ed1ca627fa97fc4551c894bbe4b392ee905b0ad416c94ce8a9b150c69645158a9a) (q (ReplayFast.packedGroup 6 0x116488d4f91974a1e243c390229eaf162c2c684391d6b085c2e942899b060a226b9c27507a1131e27f846a85130a2408d84c72391224e1668eb501fa0d747208607271240d2263c4c70eda224c0a78f57174e0e549d78d72912719443278892898f1dbc26382d505a6224e44988af0d1e22b27abc78b2236134482a4f4f80e20ca2794c03900760ca2263c4d9098e2c4c3c38f30898f00ac9e28d3885131e9c26386430e0a446c144878c9e3b08b493d4e8f88b21992746ce8d18c139d623c838e9b232cac6544d3598762a9208dcd170236431a62ecc5d1a433eac55d4c5d98ba318e6ef8abe98bb1a247ee4c0da8b2419a5f5d48315b5105620a8ac296732ce455f4ba9857e1ed259cd4e9157527ae5478a950d42286a4b6c68912d921d693e87988e57053c6b9872b0ba51d6e2a18c0c8e7b0b1c1df873d27ca362401d807700ea00e483a473d964e42943858d908e571344816411b8ee2047c08d8d2b0eb621d439e872b255122d68e68a948e7b191c3228771023e046c3398939116a0d7c39e805f1bfa415459b852109b922d632386450ee2047c163919b05f240bc3bb80c3077616ac9b5845f1b6619b427d90208e5721d4323875b0ee2047c08d872b1a5619cc45a89398c8e1914470cfd5003922d60ff8771023e0b1c0a7936b23ee17b4307839905ee02b406f810d102250cc4528ba10efe47ca43ac771023e34a408d47bd80ba016c38c475b8ee2047c08d872b1a560b1c1ad83f70f062ebc3ad86450c8e4d94953814f23e23e441cb475b8ee2231408f47598a8634ca39ec2c726d6053c6da91f705ea02b2395c11b0ee2047c33987a6898f190c38384d1254a4c4468d9267098e174c0a793128e530b1c816902f05f607fc06680608ce70b1c1df87a30a2619cc39487870bba2c9c9c392ed029e14f45dc824324ea19b2394c3bf214a2e943878711028e41dc5dc8f1d049a2ce420246738a260efc163835b20560be49c38ba5028e3c72289c6430e0a4e1c3334289964e092c93d926b045b171c1c9411b9a2e431c3b8811f2552150c08d8959133a277451e822d0f462b341d88289158e1dfc4898917179a21145fb8d211d62218456485130e3a1c943918b010ce629541598ba3107239d40e287b08ce7259c40c905f14fd144e08d8771023e431c9548a3d045a1e8c56683b10efe244c5e68cb1088221142a185131f6a2952144c643192e0a241fd808f0e8e3ca2289ca3d0f462b341d889dd133a25642a183f705122b1c98a93190dde244c48a8917082a2f344738bf7017a34844b38a7f10c2335c29d844b0bee3cdc3b14289992e003c700808e845b150c3b8811f159e08b41448acd18362434495851317d60a2c63142898e3a49f432187050dc21b8c268824b127108b65678ac9045a17e480589dd133a25642a193df07c20acc1988921124a249c5e68845109e30445fb87c71cde401c18585792006098407487d30512083c3da842319610a264ac899d038e1882116c5f9133a256432a8a55059a2f5c5638b7b124224945e68c1117ee400c6588eb119ae38143ee818d856e380a08dc771023e431c08d822d0e3a4aa42a1907d0f1e2ea40c68a4107621ca415982890ce617dc2fd89e5134a1ef4470873d0c6a3d3a144c27f05160a2447a467385660ec42a18d35182215e433988388e530ec42a187290bda3d945058a5912ce1dfc8df8ce4862701bc00a8d5d2026409c1894729903229620c6c771023e1c7432a871f031a1ca451f8643192e1cac3068f9c8e57325c3d083fb1e5226fa394c7290e561c741d883311f322f344278c110eb2022c0438d411d2a18a23acc543124639bc65882b307620cc474780b5004230c43ef88750eb217b43d083d3200e084474c870118ba40da3accd470fba114427591c2831b1c7c3b8811f0e3a063451f8a2f0c860b341fb8f0f11690636394872b0e3e1c742a18f99179a30445da8cb121223ac449184410eb206343ad857d0c8617b440c8a568eb3022c04387591ead1d6e7cc8c1112461ca4395818d0afa15fc2fd89eb037e39120c6c3b1113606bc430818d117223045d087c70eb62c2a83ec771023e431c08d822d0f4d318e2fc854318363d94489890d122e2f34608892b17ee3ac44918ea118322184706889a845b1c743d1822d15ba49f4321870518c508b63d1871d0caa1c7c3939197045a190c631cc630dc21b8c914824b04a62ca2794d42b09ae2d6c6bfd10b0dd1318e38286430f463224332845508be41f449cd11b2741156e79582568237046c23bca130d2a290208dc11b0f4611dc4898c1b1751046e23b89211272494423b811b1242244c2ad8c1b15c50f8e1d88e3c823711dc4908771023e046c1f193df1afd2e0e86186650cda12d4138826b03f6191429e802687c722ec4338695145a4b4449a897913ea17e41f149e787ba0a9c20e49398ab6291a49bc3b10cce199422081e719622e0c5d1411b95ba470408d8799126e2b42443c93914b911de44392ef110e1a4c34a92a913ce30444278bcd0a862ed451689b90bf215e423b84751e524b4463192c093cf221c4f392ef8d2a284a4f3c7a3110e279c44390c725520ec44228bcd0a86424465884410d2a36e44fa8967142a3ed61598ba303ce3ed433452d19432259c50a48879482221c9548c11109e2f342a18bb525a22f346318a0a910f) (ReplayFast.packedGroup 6 0x52fc9c3854326f652a48e2537580122d349ba53298d02086c0ed9329220d4e8659b85cb246a00f401384ef095d3c762ed911b164e1774589824b1e394dee2fc937aa6eb1dbc2e585cd26ea484a5a6c76f0a222d34386878ca7371934325801d115a1a7c45f5395964e10e42e3867f16921d529c4caa5239e470456e937b14b147164aa91c514754e1e525869f14a54dee60993dea38b2a3c54f8ac5238a266470293de9a732c4c69c5375887205349b6c68317ea19fa116c0090c8208b446290c30ede0b548e6916b21ad08b611687a6a6d7006c8349234845b0024320822d222e4da403f86412546172a9b4c5230a3e19fa951c5db2236231482551178d02149c3414f9da546445c332422d801219047ce93690a2608b29b4c64126d22c9c7cd845524261dba9b4c5cd028e2e9433293690f1908b63828c8926d61e2c47c822d0dcd4dae3828eeb0cca4da622f911a9f3b00247ce80090c82176c59388c50ede3e6c232920b21ad3e763208b370b9a051c5d286670cca3e7490594750d054d86209939aa6a7174c0a7838926061dba640c3fb07f20f4c4df8c4b062623b48a88c8120114d2e0418326a693147c25553158d2a2892989c20d1b3532061d88c80a62341dc29e82d300ed37c61598df0a61f19143238076a60719143238078a5eb1ef46b94bfb85aa2fea951c6691c8a23e495152d1841a1c9c6cd52a385a60e3a93ac2c717820e3c0a3814f08f24bb2936c32d01060e5a935c01b1c89499e7cd866509ea0182907d3c9149d3f86a208a0a9f3719a4139866496730acc1988f9a9273046c0a6937f262e01d208dc07b00fa37ca004c11b01ba182400489390b3649b42c6848308fe1e8c6708e011aba0fe49bf91cd05a6430c66c8b39020e3f763bb812109692ce67a780451ced24e649c89ef967230bc4f74e0180fa2cfc1fd8e01286d24e608d80dd0c1200243d190c324ce52746fe926b12722e9c6fd8fe09273046c06e860900121e8ca4e8dfd24d647cc12b920f12723f746d2853c974f2f5c0078389174d49ae3d1860907f2325c9bf91f31272483a933d0c30f4618241fb88c526fe4dd4322803ca4a325cc94f495da8de2a423e8c95d134227843e8523d92aa26644ec87d0a41f430c3b782c70402199a8f9c5010e31473601e80390b253d3e07e835d1e9e39028e1ccd31b55442e9da8acc986f30dc53950f38eda0cb2395c2c70ede3c0401e814f0e56182c8798011015a0bd483b50c38c8e2df283bd3cf0729408e2c6858b01ee11fc9b28b7d1b753d5e21e843b1ead3f7632386450236408c01e936c9eaf48b42e94f0185a63c0275aca0f192a2912346c68d140931de2c5858d1eae120c7ee44998b16163432e8eb48657306c51740dd8c0631dc195811b01ba00242f692a312422494493884f17ee1f1c83a907720ce3374197849907b61a544fa81b70c4e1d8420e507d896612c427b80d4a0ef4a34a365075a8c629ba6a4c689151d31de06e906728664c0a615c9ff06762932436cc2b14c115361448a3486571e9c06e811b0656419c2cd8ae517fa486c6a484730a9a2a4454989ff146a298c0db839b10d9153683a804709310cae08d80dd0012181c83b859b20fa499490d80dd023641dc2cd80090c0e41f4932860b18ee0cac23994af218628d42a68a62a187046c83b859b01ba00243058c770656181c83e926508e652bc34490748657166c07e835d0b1e0cac91d847f043200ea83ec6430e0a1dbc7879311059e13646dd507781ba046c5d8926515ca52bc0238a610d4e285a195c32906561db416782d108060a5414e8c6900ed41d69468a07147a113c53540dd81ba1e9a833cdb920bf2b24813ca230d5a29fa811c11b28125272810c25707253f7610b8edd8ba63b742e64fd595b61a845154f91a8b238ec3134b4b957e2af45028a7d036e14ec5a54f218b9614ac2ed82ae88d312c421b846898ef181c3058013241d037606e90c691c33eac56448b386620ce450948af8d4228b2449ca5314b21a7c5254673a9762902144c33118ed037644988e10c8e19143b686730512046c2cf859b115e03742ed85dd164e310488d8ba50a7a09ac33640dd829e2cdc82a86070b0e1374056805d01b922be461801d11ba22bc03c807700ea22cc45f8fe1036e14ec2f68b4b8c4e2f846ab489391c2191c322876d0ce60a2408d8dbb029e2d2c303860b0022224c6ba86450c8e36ec0a78b4b0c0e182c008876d01ee469c0568cdd024a3c8482a891b09de39da449c14f1126040c1f980ad072205dc06e4f21964e1e2c121853c970728bc64a89f890eb21d498d88751aae4caa5a5c58b0b1a2d2c28f85d291c3046c3b782d505a6231433982891706167c2cd80d91e42182c0dd88e126923e442f68fdd164e17145a483d3237a21d44928db917ee2b2466b8a7e91c30b5416988e09e43166ca4e85db1c8a485c23285d3086648b25c1c8c50ce635d408d82890ce61dbc16982d51faa181c81085dd174a176c06a8dbb1e4211545c150218ede0b541698dbb0ce63f745d281470ba2246c7224f219336046c3b782d505a636ec33988c51faa4d242f682b10512176c2ee8b27247a171406d8f4304860e4c790812907a60cbc06f902110ea46f2810c921124a213c5fb830b14b2335c5254fdda6961e34266911a9fab36ec2c58fb5886639127cec6650f1a)))) (q (q (ReplayFast.packedGroup 6 0x52045cb5129a90217b46af912925fa4c644898917109e2fdc66b934ea9031694857546f8d26292aa34d45b1bee1bec5028a9f2882294a81ec60d0c1240f4a34546d8b423c7c23090c50baa418c06a84aaa8d31e8c3049434a8c729cc52e83d5032140f602290670b423c7c81e85d501a9516e5058a59154a29bca20d1db1b8550d68e48bcb1062281c5118aa114d629548ed80549797282c52c8a6f20ea2f2c6e15329990a244c48c88450f8e4ca46f64fa79f4e37b20c8ca7314ba283c522819115513db6a008c851226246442287c71eda37b2a0ec531276a1b92a00cf81161628c29dac53105d21ba29c7c56d252200a421e945aa5f74bec535537988b63912994c3b105c144a6a498ac892b71d0c4ad502189224db2232cb5f1c8a080402f84649f7f298453786ad142d37169b4843926d932e665c893a9b4b1bac33291ec9aeb1d143744d39807a00ec03b8d0b0d0a19243aa4c8b94de375452c4415801208b420a860f07f6467c3d191f50a8305341fd860f00f6156c16385cd276a37f48104415845a002420a8303059a0fdc64585410032053c69c83910c1a0c4c3d19143192e0d6c6d24c8b87ee1934624821d22821a022a0c415060608b400485410c1a0c4c3a68077043e192c3404beb8036004c248874d136d228e50d8a770d4e2a3a20ac22d2802183430485ed00123d0c6ba801905aa053c00890770e9a0fe464b839917f61e8c14993d51b4a1a14320846d092250cc4f591ed029e0b5408680ad015e2fac20a8fbf19162aa45158a5d141e0aac48088a31b893efe3ad8aa29917322c4898919179a1f1c65491289e871934169801323de1d349944d75845a500430680091aea1904685936d1a523ed26bac22d0f4608b4a008609283a043c3068009286a1d341fc8077134e192c21c93d51a52266c7df8f431ae93efe9bc85d09e87051c6bb938f1e863efaa1ac015284350349cf869f0039507611694010c1a0024a0b94198f36441aa0bc74d00ee12044d35401845a0024a048d39280105ce0b981b89a7300241169409002e053c59b80110ba6135c26487a31a7150261fc90a8a80300242a0864d045a004c3a593690f424d4c2a0801300121934116874b011a30fa9d0c377152947863bd8b51123228648f089fca71f051c6bb81b9025135d62d58d748a8308b40048bbf0c961924320801d007a009c03b8079281a1a7c45f93a10a8212bc27c80d4977f342c14b92132152005214bc74b091619fa116c009045a2efc325864d0c920a5c0a681a527bd36966d18da5271d4fde32084870b3611a42c78777024201129cac84f05110a5e0048bbf0c8208b414b85250c3a121c61f5321a6420b8a14bc009177e1904324864d0c9608b414b807f0a3601e49ca9232852f0a5c0388fd50d090a5e14b91070d0a01dc9f7c29317f50a5e9a3829717f601da9efc07b00ea0b542ad4d139a261e42235c4fd08d54c9e1f08a5ca41f293c9078578a64b1494294867e977f00248fa87a7264e4c9411693df029a069403a93ef1e3a2efa9f7c8c5264a4f7c004807b0eaa088434053e5954a473c2bc53df80124c9c11693d78c3a45ac9b6455b8ab60e5a9eac293052e1a02992c22d001201fc992876f118a42d242aca9f14a6215450253d39556291c52f885514214f3ea5f8aa4a6f74dec54a53c995061c8454053c59cf22b123e4c14f0f922cda9dacda50b99368e02e8da29a7337f42f5825702f614f2116cd39045a0024326864b00f2053c2e9851f09de190459b93958a8243ac61f535b89ae1d0c5ad52798a46147c6525271848e0e52116c22d1a7201fc03e92788f93505c3e44d399a721e9a909d36d00e22d4c3404d39801234e432092709a7308b400491f51a713f5614e87549a734c9c685876f16fa0e242ee85d31a7210e493a4415882a2a7a790c1bd034d342e01d803d0d052df62e585cd029a4db421c803c960f1214875493989162c1a147cfd51585090e53c8a8316f62a02116c009045a090c9ca828f26fe305c66c92a3127236645be49398012090c147937f254608b466c9395182e24e45becb7d1bfa48ac8b5843f09e617ac7b0933b04ad24e69bf893912c611f600a801323990a3e0048243272a08b42ed911b051e123c2c585930b36342c9518f20851f176c14786490f924a8a147cb270bb63c74462876f0f920b4c909847d22d64d6c1475395966e173423e92a38c9619348e6447d8ede2314169916b2459090e004824308fa1db4325864d00f2053c9bf8b371e562c9a23ec24300fe01f41168009272a1214046851d276a4a8c9bf847d00361504875447d99b211f2951d3b50012090c03f92a3222d4ed6121800926d2172a9d7d28515b94e6e15588f49e4300249cd807f00fa176c235876f05a60b54909943909164dbc790539b9b323c7460b5395845a30fa9c4c07f00fa4dbc2e5537594760acc52952859cbe28b2121c2430f4d49d6341867f05361d52121c22d0012090c938c64b0c9a192493885db250a03543e4939b007a43aa938c0090c9219343258b370b9648d49cd803d09de43aa121c00926ea3c74462876f2426090c8e2c48121ad0a3e5938f1d087e171c5a487551f29090e9ba8f1d00122c9c3b79213045a49c415888c50bb6446c93a939521ae4d8c23682430d021c748e2424384860a3c9eb537b8e422a4a8e2c9eb2712) (q (ReplayFast.packedGroup 6 0x4d5c8f6898f1c7f28ac6dac6a11585263e90f891312321ebc3e3898f074236d4155841f0d423f8a6dac9f51ca6284a4c7ce3f14d11e5e2d08441230247b4485832f0f2e18ac3b680ad01be36d4a19898f15b6297453983d51e35263e90f89130f5e21144279187131e29228c3cc8506160f549a08e3f9c7e196a3cbc76f26da350c05484a70f2e0d82635c32f0b42159c2b585d5015e035425a9025226e04947b69462906309642d0800f23ea31ac4189409230e1d2c88491db903208828c3c7c91be737cc2298027007a41f26f9c5670baa495406a8481095520c6635800f23ea09642d0860d0c1e1e7c3cd9107282e0b540a79373234a159a12cc00f04b218245b09135091e12344188def0c92467c5e492129bdf437c26e8edd00ba37ba418c00f0c1244d4246848f0b2e47d463587c91b7509660078259106219243a08c6b230e18343078df300e6482c99d8e1d276a1b8a8c3c7410c92467c763914509223fc485982991f2937ce4188c6b001e2cb43a086490c1a183c3458beb00e615b494880a527c131ae007893f965a1d043248f01192e0b54635895f1c0237ca418c259001e24fc61f86410ede20c48c3845b23923b1c90590210d0601ec85a51c98c1a183c81051879f3619a488282eb03ae15b405282d69063003c320876f23ea34a416a8830a2e7435c3b751718c960a5c9b151298baa41449b650cda0264544804818f219944060da8418a0470b1c91c83bb04d60e5249fc00f127e30fc320877708b61dbc2b091a50156342c0ee911724161a0a49fc00f127e30fc3208f9b0cca44143d1856d0e3213d49484fe3836e28127e9c7a1033a3b742e98f5f8872269a7a9c07b0f42067476e85d30036192c21c8f949ea329745548a2b14e6283c1ea8f2fa3b644b2763c74b1b2d39b6a2d8ada92d7192c3b7493f801e47d461f86411a52391224cc3b112d5096600787f704b219243a08f0f118a257c26c8909220a1e8c4bb8fe284b3003c3fb849906b60964320893e84b3126400782590a6239b4763860d24163cbc2ea877526153cbe23390511c021d3477b4ec79ea64a2c3258f5f0edd39b6298800f0fee0c0c462864b20a24a2c2ea860d0c1e415403b831284b30d6c1ae8e6d0eea003c3fb82051f1a159c2b591710baa3bd416880a104b21834307801107fa4a3a12cc0191dba01fc12c80910e26488a736c35b06ba0fdc16687751f1a159c8b8937326fd126600787f7093219046a9893f9e1e20c69bc8d0a8933003c02784990a621ddc2b091a50b963be4587808324164db43cf8e148933003c027849910621834307879f0f364b4c10f8ec7260d20c600787f722661e8c389809110620b149c1893f22e63ca2418c3cb0da614d23fbc2cf236d1b4e12c92048127024c705449987ee2314166864d064e450c041855a83c7335c5194093a6de49e49dc400f8932003c304809327523bfc8634093801e182489a8597093251dc1fb88c508764b82007c4990f46419c2d0809303c620c493287f7065e0d7489b86d31caa003c26b83d326ae3c6c30685d3026639b278dca2b158629cc52282ab03e20e6c15a91389cdb39b478ad4eb147939b61d8877f121a246442b87c7104e10640db89fa9cab3cbc83e46d389321fdc89b835d20ce024c0f192651e0608142d091710da612c400c8db28db34ab450289011441024e2d0877708c244dc049946c83c7126483387a30fee0d741ad86d908a6078c9ab91c920e2487c4898689108a4bea0f1c3f7118a0b3432981e303be49b2663c08306591fde48590668db3126478d90670b421fdc8b846d39caa1e8c24c8831079615ac8b88ef51e1e174c36c86d30dbe1e8413b83fd012120c618183f7192e3c04007883098ef0d144fa491d8b4a24723fbc499058a0d6c3b78cc70fee077c63b4e018c1a183c00a4c7784460a6c7e99035135e1e823fbc35b058a2dac78a832489331fdc3d18f510c12165c5b08e012202126463b9023218d12663fb8f510c122d842cb8499230e44a48618dbb08b639b47dd51b5a07a2902894d13516c23d4c7dd811d1801440664b8f0118d6357281ec3b116712e761d88b0b05660cc45ce4f5388664a2a7a8c7f7218e419c2d08461218a51b43069303029e174c27793489bf70ecc0e34c6b8c1a1d1c26b92570ba6193c9f148bf8022005401348ad837205c488048319bf60c4a3fbc7a3115a1fdc2d294810eee4984926883116c251dc08e8fbb08c222fa418c7f70f465204930924d117e3d4483347f7915a1e8c635859716c251dc3bb80df18ee0cbc6fb883114e62b6c52e8a0f05760f543fb830a9bef190c8624bcb876245949cb8827036a070c9d54973a53e50044b98df690632f2c4188d2098d7419c6358f518b4222b478f846128da43142ea856b00fa4864321930323b252dc3d04e55a72244149f44c6b8f4650d25cbc6430282052c79f947f05ad24ce00c801b05ae26ca456c7a30c121834307879b207a22b4a40924e915b5204456946d117f2e5c72a88bf07aa20c4a6148bf94aa294c3478a14915b52042d29129115a190c3b7868b0ad2031406782d71e7e44aa456c5ed115a29bc5308df71ea522b62d28933236a4bf445f86eb1ea21bec635912b1ba6193c4569105246122fe49985ed1f0245ec48b813317ee1744868868b19ae19443279051117e520e062856aa5fb) (ReplayFast.packedGroup 6 0x44a49b982d521990eee2e285d5220a096416390231ca60eec83b856324492e2e007924b17154896307860d1c02004c92a50cda20a0964230930f1f352f3e987876e971709345c5803b03210d0e8a8900906260d0c0db8af1179e2d927e9c6410edd00ee30482591d86168c23093a7135e4e0c2b680af0c1e18345db8ba50f3e1db43238645261e429401d832d21992e2e126825908c21e6c89490fb1fa61a445208b8b14dd46ce3879170a1f730e487c81d321f544a612c824d08c218242b68ec30b463bd42e890c321f62152365ccfb0d9543ee3208e449ab7429c68c87171ab6405a0d9c1b3035b06b40e3485589de2152126c00f049a3f3e5608ad91b671a84514424d8f3647f41264c4587863112126c60f0c1a3f3c12c800f049a36cc16593a7019611748d2814500c21eac80bd0a7001643ea6d9c00f04b2093457394170786186242ad01b087236ca274c4e90c410d9e240843e849b093412c9129202e48948d280ab0c12020c007885507fa0d9a42ad24f236623ec58b88550d3a46e242aca5326822152912c00f003218342b6929109ba13d43d59171998a1e32894c24d04b2003c894845323ae01dc2b484a522bb42cc573512984b2003c2b68f7b02ee34643c687aaa03701142574cbf9dee32fa7fdc05d08ba3dea126c60f0c1a09347e7ce010022004c7e7940c90631dbc1e1c64b0c9a01da126c00f0f5609341fc860904b242943c6839922360f041e1845d26fa3fec7c7801705aa405c5fd80af254e0a4c1968341249e23f44828bd3100650149908a3713ee4fe4517424d87f2003c3898d1910620b1c81c8bb9049a053c03b876f0c962b9a418c3f90c1e183412c8ffb2036137488d9055106201da80dc45d09ea2d9c2e84ffb8032114c9be8b6716913db64978a289b5b06743d046978c863e6a28ac6370a2909660078259244236b434b8f6c9b5b09646d64fd3947a2e2c5354eef9b5a3bbc7b6c69115053bbe34b8dad94fe1aa456445738f361e7c2eb860f192e48cc7808e0101021dbc2b98d630e161b942e883850f19330652192251dde369a5a7c5d70b9617340a38b4f10320fdc81c929b1dea3e3a651ccf919452f2e4cd812696fb2e94030878d04e2199a5a7c385169e1e324b9d30f0cc920c61698013049a47bc1c745af8d222b1a18accc11ff651346d6425984b20c543048599a3fa467c3248b110b9a067490943158b32190412c8609062a16bc41891050bae495c7cd90df0ac21632418c6410ede172c2e6929b22e202ac9fa916b259116be320876f0c12430c16a91cd08b625ca18ac59904b20c548fe8d450c821dbc30485cb0b9a44a40ce80ab1062441a049c60900fe123c763915d012516668fe8b7d0b5e096430485cb0b9a14c49fa901b03364a8c5c8858d091a00f42cc946500be1dbc164853496fb16bc12c86091fa62df414b928b28aa06425bec6091fa6003c88387ab0bae44a22d7c2590c12003c18a874b0f924a8c92585cd16fa05347a143158c1250240078b3f0f56441c2eb8bca84b33db48fe85af062a09648cf91450e82192458890469edb16bc18a8f6d233e4514945919f23fa504a2d7c5af0321495e3209369123619943de92668b5f30fc3208f6d062a003c2eb85cb0b5e4da448d524f86821dca918c6a914f9488e3d08ec72446192c90952238f421004763829909221a127e9c07d1fa5481634f8ac0a3ff192c3268074a3fb175c0c85187a5b64f445548c9114b945c600d81d728ca13d433545af8b9a16bc9fa814128b944a62e5807f00f6246c9fa4cb5a3da2e844688fe323fe32d45ab93fe9fc72b6c56a89d315853e9e5e98ba123f93db661f82598c1a183c5f5864104b2116c8e4494b9496244450c493f8dde252a18ac93f06293cbe306860f00e5394e06590229273192c49c801498d70b4c0404315862a255c6358e5292af190422d90c312ae1dba729d409251614c48b84c6b862a18343078de91e86482c9b6864b0c8244a482a807728312f2e2e58b3710611e5e1108684852f192c14b4315862a1e5c4b9c641218619947cd876f219e4e044abc2d51a151e5e18a94090322175c2e685cb166e05349b7879710634da432693708f2f3d0c345c95728190c56306860f1e86096461f429fa50e0b9212cc00f0c823e6c334941b040106463d5800f801e09640c886091ad5064612c85a1001e1e8c8c0890b065e16cc418829f0d6619243a08b2d0cfe1a042408485062a077401d80a51a8602a42b58569094e4414345825b233e0f4c038819702520644a348f6d12e6243448c932910ae1f1c6f683b11b4e2f2c4fd429f9062003c12c890b0f2e0a7c3a58ec72212263e18c87a0853f1e5c12c800f0b4246043d191ed1062242c1978c6b08a6475c76e8def02660a7c0a58011115a1d3489990a907a601c434284a7025239b44c78df394ba2aa45158a731e5e283a4c7d27f121a246442b87c7261a0e84a728374853f1684485918123da31ac8eb8569220a114c76e8def12361c4c1978df31c1619348db81e10fee075c0ee819305921a0c1e584a704ee04a414f9463243e24643e38ded1f4e0ec420f81b7294227ea3cbc259001e16848c087a323da20c4485860d0c1e1e6c8838c6b08a61e5c03b864d236e077434047978b42242c8c091ed18d6475c2b485c5088222b42f6832f0f2e3c3c5fe835d0c56))) (q (q (ReplayFast.packedGroup 6 0x32f651b8a9f143a25bc5544ca38a8615ea622c8a511562e844028f811d692fae6428c0f297e0f542a18beb0c5618bc3408a3b255a081c1cd88f4981f4c7c5294beb87aa22cc453876b08da3594607868495e7003c004874d082a183c30686090c822bcc70e91c9241637143328f9b0f461dbc3de91f325d52ede1ad82c522851efe9218e128b331d3451a839b26aa19043408207043e2934957939b14350bb6304800f0b320bb45db811f07f22b9c163876f0f7e43f25dbc2ed169f257c588cac910631a6451347bf829e2ee43d542ed8b3220c45888a7115b21efc0078a970c122a9c2a1860f0c1a17b43208af30b522a1429d8d530ede296c1ea88a9141a28a44cd82ab06720bb40d486271d2a1072176c2cb021e04a4176904296231664307860d162215cc55f8af316932a0c3578a269623183c30686a90d561a745108a1915e719049b6885589024672418c3f9058e1eac5dc814f106116662cc83cd0c12166400785ed15ce2bcc54a91cf154a2b445208ac9184e18d447e88fb11024f344088a6f01be2c441fc82b310aa2962588c6090c6a003c8e7889090ab0b3442a876e95e716644afc6912299215698793ef0659172615882b3065a29522ccc74d0b92166456c8a4314e20e6c6d98ac121f2081c10f8a5b14520f549cd46d981be15ea2ccc5c90e9a166400786090c1e18342f686d921f21904103821f04364db46428ae906c63ba4a0b846d11f62c5c44090fb0ede483c25384a5014a02a4184812d07aa487236cd1b10db2473c5688abf14de309c31793cd11f51b6634e86ab144117262cc86d90b923f3a3dfc9a314511b66307860d1e86505c16a8fd28b930fe43a68599001e1824307860d0bda46c47a1941717f60a4c342846d0b924f9465e8c268b931a745478a9f1d4a309a2ccc00f0c1216642e48eef023d1a965418e5127c917569af8a948b931d3430686090c1e2fac61f86410cfe482c72245998f360fe430687ab0d4a16642e48019029e2fec82a84dd258a13d49e388f90cd917261fc87ab0d4a16642ea85c88d4b2c9c2e28b488bab16649878ae68b931eac2e485d1258a1dbc1fc8b490bda0ac416982cd00ee133488d8061223a1c5c334922103ce2ba43b988fd120a2f4c5fb8d5f05ca02bc7a5817c8b93182430684970f56003c2e481470ede0b4c1c180770f1a10fc5d284c68b330fe430686090b3200645fd84911f71166630686090c1e2fac1fc87ab00ee0f0c4d3920b1f3a30fa1a1ca770d262a4212cc07b00fe467c32492128433011425a41919716174a0c7c3fb0f4105461fe8219059e0cb201dd3fd14d1003e0c88343031e09640a884610076003c2eb85cd01562cb457345738d4a289a2b1ca2b0df6289a1a1c00f0f56063c306860f0022003c01d81510e920d0c12c846115cd151e36c8abe868709643248b2d014a01ac252867e831f003c12c815108c2063c57385990075063e007825902a2118401d845315ce19243a08f2f188a257a0a8d1fd031e00ec12c8b1120d217342b1903f27064e9c2a3856d015e05441a193f51a3a01d21a1c00f029a0d0c734415180f6325c0a8456384b2063c2b1434da406413a0c7c1910c1e1834304803b04b2175c7c68f8f0b4615cc94884d9031e21520d9c0a50101063e59686490e8202940408c4500e500ee01d81b3069a2d3c00781b3069a00ec0c785d515cd063e1a687bf001e063c162876f21fe06442eb93a6831f0d3401d87bf0366003c538825915e628346b58aa714b61eac7c780af031d1efe3df803b03660d345a7c00f04b2118422e87ab23ae175c2e685cb2502356a2ead383291e2d3c88285d503fe3e6c3368645006e328a5a7c5cd16ce4fd23dfc191069a06cc01d85d70b9a51545b385d70b9612dc7c780af04b2151ca0993a728aa2bcc8ff87a1176e1dbc38e82c505e20d043c686eb0ee623f448288d1100650149fd862f0d850d3600787ab001e06cc1a68a7114862d3c8eb803b04b2175c2e685cb214604cc94d8a0d07361efc660434d801e1eac5a7803b0bae09640d991d70b9a04cc8518461001e4a741e98dd90ee6482447e890710b21f1c8dc8cc9069a284a65fc6411f352e2e28f84391db92d3e8fe8b4e96cf50dc6d64b4f84b200ec2b1c5cd001e2d9c3d5424d80ba133403a8150836709340d9825908c24e0c1dd81908a9307f480e43bb8bae2e94852424d832206cc12c824d08ba40b4163803b001e175c852903f265a09cc5a78cec849b0644007803b0366096457982c70bae0efc8528b4f0b9615241398cec8367096401d81b308c247f42e68b37028e3dea0d9d1fd0076003c2e58259166e17340a38f7b253648d448d851f22b900ee12c800f0bda09342308b8b15a62b641dd81b315e6283401d91050bae07fc56f86ef1f3643f467c8399036e3b243c0403b84b211840078ad90ada00ec948925706ad06ce0078b8b077629c4632827915b226a44b2824d0bda09645218563220a175c12d8adf197e283412481b31c5132fe23085a30ad6031487e8f9a8ac7003c5698ad904b21184306856d252212dc2b1801909ba13d48d98edb15be45d45658bcf8dde245446a8dae8ac70964230856d2522003c76185a315b231943068ffb271e137400d84390f3632fc1ab43bb801e2e2c6328259049a11842b183bb058e4e9c5e74563801e2e2c63283f9049a) (ReplayFast.packedGroup 6 0x42a43a688310c820a64343860f1bde3b748ce83631336163467a85b092df2b64560896f15cd183600c860c92df20c4491c69f150920c603d807f21521d342438299103a183c6f746098d262a121e6c21b28120f34122c2450f55097603f8def02a201da122c21b10620974304824515cd20f659390a68c13086c12c825c855b320c534425d906201ec03f821b124625bc12e944b07fa2fd485e8e0b096e246c5778ad1055a1dcc5738349261e354452042ad959218d41fe807f00f6512c5fa90bd0e3a23f446886c30dd625cc57342a3903a162c07e901b0b61097610d807f1062248c4b7827900f6003c5778a95134a25845648a6f15a22964958863505760cf4578869911fa23ec483885911222c5c3e38c8b0616084406f8e5d103a163441e86091dba124c099859d04ba282c15682a295df25bc4af4609803218224b7c923106201ec03f821b001e42a43a683fd0532183c6f78edd103a16348ec84870b6225bc34e86a3957e1a8c541496f8c821dbc8ce8ec51f651a7634e9230924704f410d8aa5224a42a43a6829921f21a7454f4831843650245a7481b964e4e02306c47f21cd17ee2fd8f8a85cf2bb43b9424580f601fc3a486430e0a34041229155257a0b9a2fbc8fb162e23f419e83d50576321c185889101d218ec31e87b110361aac10a413d827a0f3409e8b4e89871a4441842ed84361e820e0c4ef231504f63a6821b21520a64a0490f90986150c1fe83d304f218342fd85f7027a25944d489e914e22b6452d8ac116020aec17680951d4620dc44c88631bd607041b8c339145104f63a6829921f20ff41e982790b660bb404a813d118507060b088ec827b17dc2fd8543067a1dcc47e88fb120e2dfc42c8b1711021f1c5da892302c24eb43ea87db101a04f490382bb1baa097464881c10f9d09761ce841704ba0dc20e0c7d50fda1dcc47e8bd316fe014462a8e99017e070463648eda75a3cdc3d9839d082d18be1ce87b28c1f006432586090d0d1836261821b21520ff414c874d21f2183c30690a907fa296ca048a7105761d3414c90f91582150c317825915a518be31788a68c1f183c461ca590d3a294a307c74d067a1dcc47d88811056183623686848c1310e470544c3843642a414c874d001e2a5c54a90f90d3a2a3a176c07b00fe0f0c909421b801e17b4304860d0c1e086c4168e0122a201bc0088013004e150c01e82ed00123fc400e88c312de503457788ed0f8242b458d8917273e11045fb84c295df1e8c176496f8c824db2261ce49095d0bb610d860d0c1e004c7008011003a086c63282ed0c1a183c261482f83ce3222261c691011d0bb610d8c650c1a183c0098e01002200740088013007a01bc34e8b6d2819086e176821b0986003c00486490e923df2261c4c305da086c00780090f46192464b82790c1e183430485ed12de2bbc41793f1149e2a9450e8b8d874242aa417c96f001e17b4304860d0c1e09e41768c970436002432487a309862bbc00780090e9220bc52c8a2725622eb415d8339183a244a417c3a1175a244c48b8919179a30445fb87c71962335c3108441129614b441790ea95df26144e28a6f14ca4db4236882b114a30445bf8ba1117635645c6496f89860bb410d800f00121e8c3248749192e18242f68aa914e6297451582bb07aa0ce44b7846d105622ac6b28b99061125be00780090c92183c306936c89870bb410d800f001219243a48f7d001e086c00482ed152a286c64b8a630f462a641d086490e92293495782bb12223b8c432421b801e182410d82ed192e047c261910f1541130e007860904362bbc2f682ed192e047c6668d2f1b6633043b98699069228ac261896e9983003c30482ed192e086c08f8aef1a5e36cc66088fc9b671a6450b4d2fa216244c5e38ced0ee53336007860905da325c575811e99831a645d08bad14552e365da8a6f14e61fac65888610c4213a40e38cc119992bbe176821b1a5e0bb464b8609001e086c08f87490c1e1834573870503f23224895824522aa2bbc0f38b2700ee1dbc7758f0f05620e645748b8c84371eac17686490e92086c56c93d514521b8c38289a284370bb432487491b661dcc9ea86811dd20cf4374821f043613649cc4db385da192400786090e92325c2f688fb162e22046d98a6f27ca11b47f88ef7040e4ac452c833d191536ce47d888105da192400786090c1e18342f686ab26da39c42368579143936b60078d5b8d56286a4b7c96f145533b61a98a2297bb130c5ee4cc18fd621848244b158c6a2f72579ca6324862a624b7cbdd142d1efe728882a8b3318bc7c442ed8c1217b400782ed001210545798c3f0b32473c5528ad1157e29bc3178b15157e29bc5208a27125e211448987a324fe2b6a2ccc60905da003c0048af3187e10542f68599176e50cc3df896f297e150c5f586a11a7d2fae4fa88a9142925be4fd81b70f464afa3dfc7bf14c516662cc896f157916662cc930d0bda1d345f545998b32298a58acbb72866296458a8a0a95e7003c004874d0c1a18243208e1d15e61a0410f821b0f46391490584a7094a1dbca0b845f0eee02a405580a506c24b1409481750bd525be5368a3f144a0d144b78c458f462b5260ec543109e304441c8309105618ac60e4beb97d6087c1fe86810d0a1e8c3b6846d23da450c196832f06ba037c65e8c451945)) (q (ReplayFast.packedGroup 6 0x130c32187051b3d130e573800d05da1d1c2cc84d70c9250ac37486bd0d010bb6176800d04362a9409e84c300e64492261c2ed0b3229940068a4f09860cf43b988fd17a607e46448a3703ce24a2261c2ed22222a7a176c00d0436166409e82ed00e617dc0fc8c8903ce130c53593d9147a449c3b945f7801a086c09e82ed15ce01ce8cf87410c920ffc03942ed801a166400782ed0e8217dc321870503f2199457484410ee623f45bf8cb115d517de00682ed0e822b9a176c599001a04f41768ae70c860a12176c599001a04f43248285001a086c176813d0b3210048a283d31186192419e877311f62c5c3408207200e375492f8a30831f16a4734811b07f617dc0c745998b321eaa2d4c7470b5117de0a693170c0a01d436d8bfa8b33086c00685f70b32190c3ce86059e3a2d322fbc21b001a16643d086430e0a439437193b11dd5166610d800d027a166457345a989ae2c3c288878704961b922ccd19f0e8219241fd807309ae4d6ca158d7e8abf1f4c3e787b50b3203a476a45418a82053400d8edc89df03bc187436391fa0b9a1abc6410e610d3e3208d28801b00343d543138ea62062151c76f0546174a0dfc26b04ad00360df8ad9001a06fc1ab42a3829e4c0a0fbc753031e39a20dfc00d1622257c006c00f001a06fc0fb8a95154a2b645378ad1239e0a8c18984ee854725844d289e5060619bca1f8a410692309c15a8c311b0a23f447d8f89069e2dfc5e988810c7618f417180b5144e1ec476087f310f603b46588f731dda15fa0fbc1bf027a07dc151831314520d8c734874b23061ab454243639452190478783ff22fe1ab41b18a8488370e6c15a83d7047a40cc7154363a5fe23a20fbc2a3062637640fb43139aa606fa0fbd43d001e0a8c0df8303001a086c09e831302fe0ffc6ad81f706c61aac3b988fd10b2285c1cd8cc9298a181409980f90352069a0fbc1f706c71aac50941f78ee623ec47e8bd30d5622041138a17143a39c449a89b9056a0e6c20d83d703ed0c4e345874b23061a8a113c03500623f5c4c841f7a79a0b8c31d863d016a1ed43d887df0fe603b47b941bf801a003c2d981bf152a26944b08aa515b229bc56892b114b2473c15d833d0ee63e2447e88fb120e18ec31e8b7f10b22c5c3e38c910616058407487b50f5a202c3f38ed9199202fc62a41bf86c6296c1b8836315a600345388a5b07aa0aec0078a9713d226a410d813d1d8e0c4c345822705b2024451482ab037e07dc47288e311d6213c42c87c7190e0c2c20b841d040e037c1cc81a921f21e740d3813302820de45d282310f1a2c9c0ff827683ef28a41558a710c8207dc2af853b150a2154341455f8ec61ab43758665150a199c22f81ff107907de51482ab14b60f54103822103ba074c6ea884d109e2dfc4338417225a0e6450682ff015e03342d4855e837f0aac1ea821b027a1a2c0bf86550e3a1c9439190f90fbe081c11087cd102a37540df8851109e2eac4338417225a0e740fb822f0d5a010a113ca7107aa0aec521839b14520aac47a822722710d8e57683628b331f6c3d680e91ee50d8e2cc8363057640421b1d011001a0c4c10d813d1d8e1a2c6d68599104e1dcc47d8b170cde321c1858207184a43e43ce911f0ee623ec58b830b01be321c01989070f8e23f442c8543287a17dc11e836313cd209e1ea90108d1719040088013177d16a65d28e7e8b3300343558a1686c70de40d48133034d0c4e006800f05462a545528ad914de2b4452c8abf05760cf42cc425d94da0f5452b400d843604f412e830310320fdc166874b062605345dc83970ab6076c624800d0f05097610d813d001e09741e983fb0ae619043ce91831a520d8c2d4868b0d462a545528a5914822cd4505468b8d162a5a2d4c99b0b52410c0dc85dd02e22cdc087913c8d471aa43558a188d3b14ec0db89fc848b0044122446b85a611ac03c468b954e296c5218b351419183e23591b700f111ae007938908d624e22b9c2a3237113be2b98abe8547268c75c8a2884bb086c3d0874b0f92097415190c30c8234a468584551f390a8e10d87a10e961f2409e82a3029a47fc2e98edd171645ca151c74b002a004c345425d84361e843a587c9027a09748618641054605349ef85cd0ba6206c21a87870f1619ac1358392854739a400a92e9273d0a6635591ae84bb09743518ad884bb1a749028a84848b00540099420827b086c007813d0012096409e821b048a003c0048b0900f61d3420a90a90532183c3d183fd07a601fc6f78edd0b1a04cc8ec859f0eea484c3b686410c9a24ec9a291d124fe243448c88570f8e0ab44138dec848b086c007813d0012096403f800f027a00243a6821b21520a6403d84150c1e43e43d191ed07fa0f4c76e813323b2091490986850c561db4326846d04ba0a8c1e6cadb22f62962151c2a31be649fc917917b123227e451787c7281e324a151cf2728660cbc78d922f22f628ba12ed1cb14ca29cc5248e6b24fe32144899433182231e44fd424580f61d3485483fd244504f63d58245079a086c09e8aa7001e01ec03f883128960ff43a48bf5217a382c12e84ef123610e41514831827a091455388310e9235144b986430e0a478a4b9c245027a2a9c56c883115ce2b043a48d4505323fc44b7c487124520c612283cd04362b6409e8aa712de0d5c03d807f001e) (ReplayFast.packedGroup 6 0x150c43283a123c2151a126c0111dba093470542a38e26003c20a85cd0b96476412680790992051403092f707960244369424d8022093426e4285801e003420a818f048a002409e821b19b224e40fb840107a612440c8851f2482476470585cb21be005c6fe90f11fda0a8c1ae8285140a4d1454f8de114750a8e006800f00120ca433d8f0e850b47b4197835d18664d148f08543197909168e58a6f14d229cc5a88a6083ef00340078415001204f410d87a10e962d741228011002622fc0e08e0a831f1e8c006414b951e1a7c53b410190d244b206dcbcf0f8100363d580db031e003c006877902022b640a584d721c2120c49192d4829704040c780db001a04f410d800f1cd2052c082807307fe20742c68d450b322b9c3218bb1094a19920a5ca7114b639a40078a9707aa052c0fc8bb1148617dc2278a0c82972b9c7348ad9233e1d0432481a1050a25bc40e410181b6063c007800d027a086c0a5807d21c635142a685a903ee2074616913f063e03f426988e902022d1c02281c083ef2b642d48acb090618220a5c0db001a04f410d8e69068235143a9814b020a456440e8c4922de3c4a0a5c0db0436003409e8e69068235143a98ad90e3a2b4c0c781f7158219043b7814b103a438407d82171236173465f8b26829719040078487091a3b745af919d029622520fbca5b02fe003c54b89a912ca1a7c54285f7090e283440e90e1067606dc06f8217096e17344e98b2711a6235c46c825b0ffe2fdc3e381150c52279c8ab418f81b6003409e821b03ee1eac40c818f05da1d2c1518ae685db0b3440c8e6906260a268ac8fe483ef1eac06d8a5b001e2a5c006813d0436063c17690c303ee150440e80df066e1324269852322364ee49538d450a7a053c07b83d304ae28348118a430512212c64a4337a18611ac565854100fa2b642e9814f21ce18220fbd0c3043604f406d818f1cd21f240fb814d11d2174c40d891b197d0bb60c78ad315822b643768337103a16c4176869f280e2a12176ce6901be296c0078a971dbe0bb41e98a0d042e436c19d85d30b9a1324593902314860acc64a87fb162e0c2a2d8c0df001e2a5c1fd8b3f029a03ec38e85d30b9a2ee450684b70f16290c1c98c9504621ff446886c6866f2b640c7833703ee1a7c2418a84866f123c2468e69020f053476e409380fa123c04984c921c1036e3d580db001a086c08383370546438c2d884d70c863c8a2d8c21b001a036c083833705463bfc03e813d0b6230b489f84c909a64ee22d8c21b001a036c0838337054616a424190668b5301f42478093099230b2151c819059a148c1514337820e036c006821b0a9a2e9c19b454da1c648646a24337820e036c006821b00fa04f400790c308d6150440e858b01be1534306859d21ce4a9c10b853f166e174c3b7855b164e176c3c584b70c560f4c811853d249e08c447e88fb120a234458b880306e24cf45c183370d95153600680db020e04f4861846b20cd1506293851f26a63512235c48f0e964662083c0db001a086c08384d70b5243842478ae6820f2b9c06d800d027a3b7c247874b103a041c89f83232311041e006821b01b6123c40e80df1dbe0f4c007807d027a3b1c1768107042e14fc86d924f166e174c47e88fb120a2c9c2ed878b096e234458b880320460e547e4933d04620dc45c183370ce61b221b8c54d14990bb6247858b103a01f407b859d08d6183a080c00f0b6251c206dc7ab01b6086c09e800d06e20bb42a08101228a0684842881d0b1a2c9c24984a50d2e1812080c21b027a003406d82ed06e2003c6a285990c0a190c64481f9176219943b785f708aa117c0eb9179289247345cb85dd02023c82302c54115cd17de07d8f828b331b3c7734541843604f400680db05da0dc4007919f0e82192403991450342065c842881d0b1a1e1c69184870ede497c8e685b1014a3eca288c3031b41036e006821b027a0dc41a080db0f550d060d0819d0322207206dc21b027a00341b88d450ea6036c08fd16922b2207462490bd22d5036e09e800d1a8a086c3a9811f06e2003c1a08def1dba20742c6928302960504243867922d616c430c80db1f650ab61568a6e868304f40068d4504361d4c38e811f06e2123432590e1172212dc94d80df01f6066c2e68341249e2c9c65f88fd11f61dbc4688b170562481c647847d94ae294c4e98a5886e3004423e42ed8a221c3412583c10a7a2c741768d552399047e006813d0436003c3e482ed023e150423e42ed87f647bc00a91cc823f003409e821b1a8a1d4c176814d0ba62e2c5c88105043604f40068d450ea60bb40a685cd0f0e1f2495185d325363b7440d878b072609ac335823117162e4407d80df096e003c5dc871d249e047c47e890511a2200c99e94510d8e1bb4a2994ba85db35745ae881c823f086c00687c9027a35143a992a3001e20b454a814d1dba174c2e6881b25361e2c3c3839304d619ac9aa400d827a003c006859905da047c3a0864906e2135ca1586e915b21af43438485150a1eac34f828486e300342cc821b001e0bb408f919f07a61d043248a71027a01cc52d82bb0bee2b7c771884d0d02081c1b88c868bef19248cf8e69228a0f4c3a08a7115b20a1492f8a430c0a17da142c285158118165e98f6c8bef21947158a2885db0bb43d544c383b60882176c00d05da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a8a436ca3313fa21b400687a314f641bc5434c178b12068c9b6486d951228cc2aa89fd10da08b453d8c158a8a303e2f98cb298070874590450f8a1e1e4245fc2c5059214fc8b588be97f7165c1af853d01a23dc20b9c35f058a33fc720819702e52fd62438cdf17ce147493a4bcfa1da372a46dc6411c3a200e86a86828fdb1db481692390e9e0e5483b86d51b0d1f3627e82ff24a615942f2470394be2aac50888a914e91ae601b817b0c9e13f421a935900c1195e22d856d006e19aa002cba116fe15143bf877b0aae099c0b284eb0f9e1eec02987ed10ee236c35c8005017e0b743e6880311210016002809b0cae114235ccb7f0a8a155c275888f089a111438187cd017e026c04c88910d7246aa3e6cb7f0aae13ac75887cd0f59143600280992356317c28684c4977f17e42f78a5f001a29425d5cc7f0ad6118c2f442ed9a86523c6948dbb08b60bb475e4ba7836a057c20f4b979c6e24925c8ce1d091a2fa432089df03a611925c5c05b0bd12e0e1888a0496db08f41b9462f873e18ba5aeca051eaa491a4b8c971114925ee4bd8a0e96af06dc84a4b4f87a62f0223ec47d157125ee4bd8a5c969b3d7c59a9369208d2cd632691ff078601e48834b219276028465c49af858a0d6c6c68cbb1de22ebc10e9485003226ba4bdcae3238e25ea58dc5f912f725ec60f4b0f983e334c6484041941e28ac52e8ab7150e2aa40db83110082039c75b497b9242213c608897a960f485c6148075246a4842578c2c9236d25ee6bc897a95df19246944ae98bf230524e9ce93001a24a24d1c395071e06747d64973949a2a2c54d80b7151a3f7c5b98792925324a42d48a8a92df3a44802929892b7262c54e493987c22942494c5a91a75248e66d8a0091eb40146ea48eb836e27fa474c6411a86342a41fc2b3107d23967958caf072123760c981b8918730641f09395124122fe0d1858a912b214486d483f873620fc6374893a0ee101243dc2d324e121a603585d71df521562cb8ecf16c1214603e81a3180644d2425c5a5290520f60ff8060906322a452f482d83a63882413c2d518d520764228bcd1536314c15a8a75045a3f9c55c481b89f23c7a40ac5451965200e7b7863b0e051f3678282b70e061f2631e88908e2732a4369c0af12751b2e79e80d10f16002c22e856e8d1711e417c4679987e169c5fe4619a6d2137230bc1a30b8d183e2408455095d18260308ba5164118163b6843e8bd72aa46108ab68b8f185c006861c8b6315642d4c5450a862a722cccab31fb22a922a6c913179a468a2a0c7a9145a50cc54486ad15b911f62a5847c8a7b034c1af85a5220604c226bc5cb1df24f5a269ca8909931ab4516446b8a8a2ae21ddca5f14220cec0738add077611ac53a8c91109e219c8968a2c88d72b7450881b7077e08b42eb878d08d612443ba8a2d00d644b405788670ffe0452248c2c705f640bc069827300c111ae11683bf0bae1e3450884ff0ace15b42d0846b23790eee1e98e91058e40e45dc83bf045a051c2eb83bb0f1a2c4c137871708f213fc17c87750acd11f62b88dd71a6511ae057846b022a3acc7ec446b957208b40658d2923ea192c46e43cd83c21db44c386e309ea1ba21a0c3b105563ec420b433787620f8460d8f991232211442787c705c23ea47bb431f801a299a189c84f1f310c462a58f9e81531e6c3ce81a68073162c2c786110c2602a401c8d5d0e92261a176c6431e7e19ac0ff81fd04aa13cc030421ba85e45520c7c00d031d07de0c281830615063e303848724e904f600687a8823f07fc33340938e92512a039d1ed0ef5003e320919c801b003c10d813d001a00240498741031e387408f807303ed047e0078009090a047a0fbc00d001e002404987410c921a0409e90b51659063e007800d082a04f410d80090126467c3a0818f03ee3d1c32486810b9a37f460b86bd0dc507de324807309ae3664a0f895a8127086c006800f0012063c20a80930c82495c3b785cb0ba607dca454225844a401a14bca9914c6293454a8a1b048b0e846398054823f003c0048641052e445c08f8b5f1e1e51d20fbc00f001a00240c7809324ae190410d85cb0ba637f48f981411dae018208fc00f082a3b1c0044093801e0034004821b01260bb41a081f7023e003c00680090436024c17681f7031e2c2438e889300fa1054156824507aa0aec0998edd0322174c7ab881d096e037c65a8683109a081c18842ed86261e7461f818f001a024c00784150012086c66c8ce105da01f418f8def1fee3b7218fc48121d50bb6006821b001e063c6708cd9062630fc049807d082a002418f8edd026647b4176828f261a45ec607431f8e3a47b4240864b087e12ac25b85a7196a1dbc579884d10ca0ac418f9187122a23547f1847d1b8628245ab8a04863f29945348a731c1239f2189c00d0126086c0fb42ed95b639b455f9433293d0a8e92992ec850b10e4248424d87aa0cc41834245a3da0f348f6938722f64d0a0fbc7a107fe01f40078f530011024e007800d082a002409e81f70f3a09140499106848b07dc0c7800d001e002409e821b0f3a09148838cd919c22c1a122c00f1146003c0068009027a063c10d8cd9127233848f6841503ee10043ce83d3048a0a1465282a31bfa43c412692410a5601e426485c70bd605e47f680ad01ea47446b48fa7268a) (q (ReplayFast.packedGroup 6 0xa66309861105311cf601880332142260238bc79105161e5227cc399111a091e48b877e84330ffc008403b909e20e4316803a83b32a7c69f8a6881af13fc2b340a1877e0b1c3d180d7002e00640ec866f09f2091c05080cb04320bec7f6835b204a1dd402f856b1ca6119c0a48e55092301fc20240a189f2091c1e981d90cde09ac06b80170f46150416383bf0e7a02bca6c80a120ee1d3c3b784910e2e101403e8d8b232a1e662c6859b20c91c5e2a080d704d6076427c873d002e53643a7866f24c91a2e22689fc892319bc38b9265092113e613580d7002e0b1c34584f917ae1d3a27cc26b0d1615040ec866f077e0b1c02280d70286028c5d282fb214a1dd42f284f909fa12d4833474f858e0efc1ca91f700b61d3a0ecc26b0f46150416383bf0ede0764345864117ae281c5678a91155e49f40db85f30c4622e445b888f1256317c3cc8133169d07660ec82c701ae1dbc13580170f4615041df82190e7a02bca6c80c7072a1d3c8fb8649140e2b3c5488aaf036e15142f98f628e9f017c13785e521491cf613580d7002e0b1c1df8fed00be016c2f290168433091c06b826b0f460b1c1df80cb19f2165c5e492f708f210141ca807f014e416a0ecc1d9154a2a8410c94be8e2f2aac6eb8923177a22da27dc35b05f5086627d80d683b308640ec868b81ae0b1c1df80cb19f20bec0ff877519ce15a20ecc3bf058e150406b8219002e076417c82fb03fe53645eb91f683b315043d180d70432006400b835b03b2003c46d44fb8c82350a10cc7a304d6375c06b8541058e0efc12383d304322ae4508854b036e13ec54d8d330c46297c45d835b179a2d0227dc0cb05f60d6c6998a5e84d7035c00c80170f4608b44df8b3720aa4e9c39e8de8848f035c00b82c7077e2ee405191f11fd908666eb80950432006400b82c7019633e417d8fed06b6017c139826b2046268c0998149080a01fc26d86e5095a13ec5598a0b048e296227dcb7b123e249c44787c709f6287c2a585ba89f71a848968a04895b28245588a57048f152c699421992520b1c1b4821914062a346328a5106b612b210ccfdb1242247c4928c11111e2fdc2bc87eb1da221842dd85b70c46141c09d842b036e202c505887d1efe11ea06bc541058e0efc10c824701ae12b617c82fb29b223c2248c1d91bae24a42488a5f1a662842248c491151a2a5452680b70e4e00f2248c49114a236447ed449198ca3f820ecca0709222b3a06bc2470432105406b90a50f460b1c1df835b03b24bb402e805b0fda1dba248caa11522319452a41d9858e0efc1398479040640e41ca89a311de006c0ec819d00ba346420286e900fe136a123c24701ae42943888705077e0b1c10c854129b22d1c8fb4247858e035c8528fcb0cbe1dba10cc0d7214a0efc10c8ba50e1e034c2488fcb0eea198c2b74219848e035c85282c7077e12b43458c3f0432018438b80d304a63fb210cc54109fe13ec10c468b858e0efc3ba868a895b091c06b90a50f46150416383bf20720e541e9819d095a0bec248900d0e1613d427f85cb20323e342f68d8d0c3a168420293470a4a267c79489a7237a49dc45b8679185e2d2a33cca071592200453f44ad858e0e543ba82a38ace15a427f874e848f035c85287a3058e0efc02f805b04de1c442489039072a23bc1ad814d080a1dbc1e190c681af1e8c2a082c7077e1e1c4df8ff301ae339c2f085df04d6091c02282f90f9a31b41ad877518de19b43b7807d0876192c06a84ad13dd035e15181d504d631b406b86790c8a1dba06bcc6d01ae01847f684fd284526fe2eb822c8cf3016c0bc8fec8a830b1c1df835f05f6030c17c9015082a033447781d518da09ac03087a30cf215046358dd718de01ec12b8b13099e193c370871d0f2224845e682c7077e0d7c17d80cd202a105406188ef05f2075413587a30cf231bc03d8257162631b43278061214a13f43328c6b1252375c05789be98df0b1c0a99077080a2f02636c07900ee01d40134c6b858e0d7c17d80c3019a405420a859f18d601e403a861b26b931ae163876f1b9a193c07d815323ed23be16383bf11dd15063d185408cf30d7c1df82c705f20bec06180cd0cf21ca40fe8ba51e52191474749bf937e2a346548a9c93af1a8450f49bf923e223c16383bf06be0be42dd813311e311e41ca48efa24640e2037c597090e35ac00ecdcf20f9005666b8c091665004e5308a7913fa22a4525401180260054008806f00391a6627485568533009c7348699235d023e38286431e3101be01382991cd100f67ef86011c5d009e636939f0026004400a803d004e41f4047800d002a004c0088c6b22a2275c2f7854b18da4e7c6ae806f0b4e168480488f10eb232cc477408f8026004400a801d22be34e4047872718d6457c0088013002a31b49cf8d3922a217e401e80270f22248483e8bcd1822169c4df8c6f201232dc8094c6f98d645440098015002200f4013854311e2168483e49bf9aba01bc5b589bf00260054008803d004e259c83e90090b4223c40048fe713ad23be4778b6b137d31b60098011002a31b400e4c6b98d6004c00a8011003a166c9cf8c6d8d5a46ba635c013241931960738fc31d41314e2f78d3298630acc84d4c2d8a8a33448434c2780b6092c8744c258ad613f463f497b92f62aa2259d07d0a3a12ca60ec67f231e) (ReplayFast.packedGroup 6 0x12fc88a472b87aa1caa748c5f315193a3e5578545152139fe53d854514ed39f650f8545143539c64ff8545140539a62a58a7b143e1a6c5574ab99556152c55c483194ea20c45084e5d953e07642a58aac9cab28e47ed8a36815b02b403a40dd81ba17442e6852109ba192c6034e539d5e28ea724ccb3140d390653a82b5148d11ae2358a9a9c7f295c8438ab097972f2c2d54e37954218045574e319d9a2ab201dcc85108a00ec97d4e2f8b36121c5848529182d38a62cd84870f4e1e6c3bb859122d2450407d83608c5f18bc5804e138d3e28ca6c3cba1111e1dfc2dd839902660e4a345c68b13fd23b656e8a6f15662a943008db09007200c33f482187b63284716840e8f9706dc19d8d8684ab0b2412a404386720f5415588b71042218c76888610a6614e447687cb1602010c105822e835b188c0d6862091af223446b4c65940a294c6328a9f1c17166c24380451bed2e5e5cb8db09bcf28dc6f385f9001a291a704c1dd236d3806073803c9bfb17bc6a34df7803a162a6f9c59b19be121c5f4851d20f937c6246800e9bdf51bc52a4deb8036191c7a04de188b219aa6ead01f0b6d373e07a93650edd373620893691cc5372e50b8a1f0bde2faa6e0c3c7174936ee82c8db0853711b46058aa506be40ac3d180a1237e190470e868305362ec493a807d08062ebc46d4dad85920b2c03a40cd819a0d6417d47cd8f9a1e32063c0c700e9047e388811e9b431ab453b4d9f93fe06dc9d087a710d600345fb8c21151920f641e82f89b3b183c24080d50a3a387212ac2c70596095421a8074915317bc4544d999b22190c20a84db0a464e2a6c8c6431e2d361e7a28c589b0b4c4483b81e11aff0b5403a4d798a4a068c0084d6b850e107a6b4c6610ad9356e6818f7e9ab316846fb4d538c861994333841111f2351673185230dc5255e4ab8e449a7f445c3418e21241649aa637ca0b14b22a9407388f0892301f42484c298b3616323ccc2c707291cae15d8f331ba90a7637185230dcd080e1638203165a1e62101c2c700fe094483b838f07e60a7410b8c2905fe0bec780876f0e56080c637864f0b2e017c6e9841509b534ee37186e909ea136a395c07f058e3c043b7858f040631bc327872b00be136c6e94c29858e41dc128838f07e6085c1fc80a329b2165c4d98b611e0230a23ccc2c70f320be417d8479071e0e540ce8d3b00211e66163835b1a8a11e412982ff0ede193c03a92a701460e4469f8011034a1e644774d3f80fa34fc2024d45871e0e5466c819d042e004469fc6110eea163228fc51f0dd134ee051816b29b2054c2cb860724ca43724c5cdf1183115fe2bc857f0bde262a17ad02d05ea15a469cc4fd0ad534be1f98fb69a4716941af80d1025913262479325226912ce5168a47014229d45088555096613241ad82c512021dbc6a991b725ee192c32489af1642536476e91dd175d240615581b71572375c31188b91182223c3e38c5f12020dac89644c993a62aac0508d228967291c2aa84c9151250cc2cd8487008a4fdc259867e9a471c0c1dd8dd69a37346c2788b7d0a61342e7188fea9a130f4c8974cff8a8a2acc53d869f155933e65418a7d0d1229fa67acac914fe005455d4ce595062ccc55f4ce1996628024f9c961134a2acc4f98adc99b30e541c7819d0809222662f85b72006141643086210276141444449f38566421c616900b1186248448f8e05089203a4608844d13e533461fd83f9002133363098010999329dc5468a8b12523dfc6928c5a998329044fb8c59146532f65199339146d32ee0648074997341a459b8074996b35dc4724c9798222f3449485b12565324e162835b206a01ec0d082231de1323e753877a9917114c2554c178b1e305c2c548bf8c823f4c6a188be990f28443908a0899074cdc0084c6f84e6080a609d32526d922fe45f8c1298db2844501803d14011af632487410d7a3fc25dec64909ea42fc5de4c6b958a17cc5564c518cfe50e493a4c2fa2d61a1c477807098270b2490a48ef834a314203cc76d05920b2c91540778a9623ba03ac07500f201dc0084bbd8d9e19fa0a0c1410ba12dce5358a551922281a5a7caa9140228dc50e874f98360a1c1f140ff814e19fc2368b4f187e403c5f3808d05a215cc1ff80ff064e2ebc1ae800d0f460c6471f898f0e9e52fa5aeca0513af1a844fa498f93ae2ab23a7c54b0bde33946a78dc086332acc5528a4114162b6c2f781b71a11029e324864b166a19043a7857316e630fc0539109154a0c643bb8b7b131d0c660068ab30b4e282c2f787a3036e47b484a8ada814f2dcc5a7864b166a19042b9874f0c9a19243b6800d187e442424280a707ee0c644858f27008a1e7c3d181c123da14ac2968b5d0d4228745158a1f0ef6340c7684b5d9586381c5ae40a78f4217b43d18b7b0b4e1dd42d0832701be5214053855b1f4e1ff4a3386a116ba2b0a5bdc777226e373a5b9cb4f0c962cd432085730eda00448b783ff01fe19ec1938c3f0eea44dc83e4b4f80fe01ec899867d0b8d2d0694891ad0ba126fe1ac8e4093471c746ce499f83a608821d3c0df074d23c67ed8b731fbd23be3008c131fb51fb627e817b0bd11d3e081864d0eda1d3c7f2832d07fa454c89f474f8cf6087c89f46bd8d7a1ba2384c00d0e121b8c37090c900be42fa384c00d0e0e1c2485f90c90dd1))) (q (ReplayFast.packedGroup 6 0x1dbc055932505ee49d46f98433188102ae00680ab08664f0493a40ab8c3201d405585d285ef36349928011268e49d4340843322f20882156c47315b903c617b8081164e00a400482ad078a0eec3b680f104f50eee0408b27055a047c1dd431594f20c5454f43298a762e5a18ac69f15490ab61568029001a08b406e42f7855a0034014822d06be03760238fbe81030c5406e80290012003411682f70ede0b1404042f786ba00343b6827b01ea0c9c1e1832881030c5401480090fee00341168f0f0102172c99284d681030bdc04043bb855a30fa18ac00d01ba0ab40148009045a30fc3208fbf008e37ac4018d43001e10e424584d685ab1ab453042ad8052003411694331e4e0d744b78c85031e4d4490080470caa28c44a0898514ca486c966826b0bf238120c7c02900122c249fb818e84d73e8c94940dd8052002413580dd062a003400c80790792350c00b822d07761dd449d929129b217342f6852109ba13d43c6839905aa4b9c1568cad124e265c3e38547193a4eca16ac04512de18ac9fb81c104e20b54236850313d50eee022800d005208b44b7862b001230fc9fb846908da27ac138850307762aaa281cc6515d252f21e4c017001a08b41ad8b21001a2ebc5b583c3a10a2fe218ac00d005208b406e935085ef13d48b840dd84d600a4004800d045a19047878d430ede02ac2e885cd01ba37a487742d593a61c0a138cadd14de2a945058a59239e5372135c029001209ec135800d045a09c4975876e84e300a4004827b04d609c499285ca84e300a4004826b04e20b5400d827b008a017406a82f70ede337c0eb8b5e85ef09ac2e5826b1df2171a16ac27b00ea3be42e58c13264a12342e34271801a00a4116827126a109ee325864d00e909c6138805d1a32429a138c26b00520024006822d25d609c44b5807484e309ac0068029045a4bac8db800884d7003401480090102133403a826b0f1a08b46628079236d09ae0148009001a13d40404145805200341169350810302047af8b350c31032624689a68103148c3aa946500f60f0c6e24029801a175c01480811f1a40647c785a50b424a4425b81450f1a1bac1358ba50e22034c06485350bda36349a38b4d237a49f4997891f124a23445fb8f91207619e2135c0811f1a07662d08c3e828b02047c685a100523e3c3c481450cda30fa0a2c17704e20bdc1e440818052175c00691d7234a01ac63f81330b4a1dd42d0808303b2118c13580810f12002c0b68d5f07922df41d2876d206a09ea040c00d0bae4694135845b0266475c3c682e9174a198c3b78145060202046af8eff04f7180c6be927d04f5076601491d700d616842eb91a50a623be42e583150bae00a48eb806b0b4214c42e58c7f1df2171c294800d23ba17b48d285a501061dd409984410aaa4c94315876d05d24144193878d073233148cd81e703b22b5c5368aa314122c3c52b41d9801a25bc0ec8a75186a20c45088a5f1b8e0cec0738c7b10b50766656891f10b2076416a8a6f1a3e29620ecc1d914d2371c52942d592421ebc376865a84d7175c22d84630c8238845be876f03ba0514040402984d6175c00680290c3a2afc28186590b2e168416a8b371f1e4694298814d0b9636342e393470a4a2d2c66545038052187455f800d15ba09ac52085d70b4a159c03580c50a06289c4b68075246a10dc21985ed118a163c52c80df118525b68fa868f1591140e014861d157e140c8fa8dde8a0700340148add154a47042eb85a50ace46940a6806b018a09ac52089e512c201d491a8421086e171c4628503195a296498e892106620acc4278ea9264a2b2230ec5d70c3a16942b3806b019e314230ec26b1482003450586590b2e0b5430e46598bae4f9a30ecadd0b2e2a948e090c300ea19144628a5901ce230a014c26b0bae003458385970b4a25b47c786591dea36347a4861d210a0b540149001166e016c1c990c304ad0b562eb801705a92cde0149001289925b658385a10b4a165c59b85d7001a46940a3814f029a314429885cb0bda36342e393470a4a2d2c997892517ee25b25a5d1f5134e01d24b6c67912da2d2a583c5d70ace46940a38c5118ba175c2b391a5029a053c00691f5246a2c1c325843318252cde2eb800d166e159c8d2814718a24a1259bc00d0bae165c2d285a115121a4c56791f5166d31462318ba522392cde16a80750c961dbc59b8433242e4dac77c8c12966f01d4325800d1f1e314421c8b4085ab00340a782d5166e3d246c6861d210a156a65bc6271a4a32da775c39520ee095a774c4d315b93b9e3568a1e9dc72a5476eca770d5a286a19bc2b3068a0cda76cca411daf28cc767c6ad14252e161598b8498c331842ab868b14093b3697a86668bff17fc5204c779d9a31dc4fb4ecd868e0d445094ec99e1238ac4fa441388264d845174ec7998229148458d049d8b2b6c5078c59150d3b0e5078a5d148a2a64a358a729d831d1c3a480109c2729047098a3a9d5f3f9c6728d91a6122812413ceaf15250bae9608a0683671c146448d911d72165c3bb8bd705d6075c0d9882700d6354a75cc6430e0a19946448bb12452028478b4d918c861c143328c8908b610d45d880a11b213ade5038ac915223a3c53f8ea71d6b302462c4eb38f462b5a757ca0915623f9c51f4ea7940e318451e4ea5858a0b2c8b588029d27) (q (ReplayFast.packedGroup 6 0x1562116c2b315ba2acc2f98a270f2a0ccc1164195832a2acc00687a70b4a06545598503001a11bc09780f500d600a42eb8b13018a260c68d4195832a290448e8a59066211bc159812f01ea2b24513827b041a2b6c7cc8ac91506213c60890a11fd6037c42a8aa48a07033c2ec856888df16942378adb1f1a2acc0ca8a41123a29645138333056603d413dc7a315ba17cc13d446f832a290448e8a59025e2a0c07a8ac908de0034559903d183602bc4898fbb182213fe7f58aa488df289c0ca8a41123a296419b8adc862700345594195923a04bc087c0d106be16944cd853d1a2a348c0ca831317f6043c7d082cb08c63ceca6d82fc8627348c1af85a51a2a06544259191021d089629889771fea1b82097ca2701ea2b24097868f157d04be4b38a5906260f741ef812f08de00345598a27067208941b480f5159227944d289610caa50cc52083b105662ce460d8d37015e244c48681ef03d22f7c422886f152a15145e280b5107218dc97987b510161f7c25d8f92862704bc51380f51592259c52c820d28662904189900688df360c097429b86721622112c96701ea41d44268ba125b204be0978aa5044a302c520422595b60b643d1949b025e2a9411282b315ca2962112cadb0f462b7407a8225156617cc0978aa5144e0d14572827b95ba2b2452c931d272608b66698b30844b169c0048f8d0bb6117488d412f95b650cc520857101ea2b244b387a3144e296498e8add23820834982879481f33b6c23087871c362e9207ac22d09fe16942aa827b01f24704097889912562b741128db1157e03d4537422d84f603e48e0812f16fe22e444c886f110224ac56e8aa5022227944d28a95239e3a8414d8a410a6a2a0c6d8846f14de08b4559908718be1c5c4308ebf11350a6e07c87a704f603e48e0812f113224ac56e85411b6229ba097c12f01f209ec8e08503157e1e9c27f8a95148250cc07c8add04f62a942a08a6f17620f6c6d8802915d22484559829b1822037c7ef450384f604bc27f8a95148250cc5418aa5089a32c227fd481148104be16c80f904f604bc55f822509fe2a9454a8abf0c820b6465884410a06430c722450395662b745528601134a258453788ed056a381227fc0f909fe2b72112c2d901f22b7413d85a50eee0d7452c82b30eee0cbc5528225040e3f147bb42258c82431469f412f85b203e456e8503152a169496680f5844a29641ae82cd1e4e266c09780f5228e2312097c327025e04b4a1480cf0371089613d80f9152a089456d91c1144e0d140f88add154a04444d28961056643d42e58399075e176c5599087209a230c49086310c6603a442287ad1c460b922edc5a50052175c03580cf27b5172e0f88ba319c62102281c503089a2a0c29ac55505b203e456e827b154a3c9c8e0835d259a008c52c822d13e5140e13d8cb1154913fe11692cc844b360c07cc00d0f46089428184ff06ba03e227fc36915662b6c27f85cb1226245c6088bf714b209ec55285ef0a963f642bc80df08da14d22e5cc1b0efe29041cc835f202914d651383390c4618840d4852d0a6a266c875943308c2290455f858987620acc68645358252348c05791b489ff296413d8ab315b62a942f7854b022227944b08a9509ae229445c8fd927ca17ec3f5862101d211b429684ff1962110487586a489ff22645e6886f122616dc2dd877f09c613fa281c22506d2003455987a315b609ec55285ef0a9604444f289610b4e1dd42d28a83152a03e452c84d7114a22e47ec86a50bf61fac72380e9196222645e6886f122616ec3bf84ff82760ecc75d44d7952a2acc56d89e5134a25845bf80050b6103e63c182cd07ee087c19380f501f245046ae914722da19fa112c00d15661e8c56d827b154a17bc53782250b4e169454a8bad1226245c5e68c1117ee1a9465842258f462b6c537866f09ae0ad460d89131232211442787c709fe1ddc197835d144e2bf452c92b103d2089227fc7a315b629bc26b8c1b122621144978a2689af42bc520427b84f61e8c6058a41079229641598adb09ea09ec0068331076234dc0f38b39015e135c2cf8a27133607c455f84dd0cce19a45af84ff099231fc5d581750f7a04a45968741130e4fb226bc3c914b2302c52082b304f6167c3208777157e289c19787a303e2135c56d44f59d1602ac07b914684f7302c1e48a5914820cc41598add0b3e289c27a876d0c921904326827b157e03dc0f8858d0b1e135c2478adb00524b1c30d807b033e06942ad44f58792167c56e92cd0ede49cc24690d689bb006c24688da89af33f460d447397ce1e8c7144469890e268c5f343c986ba167c7268af9091e0f240d284690eda3d3a1e4c751079111a62cf8af9091e39340d28f4f16a60b3c1688c2e879345ac2c48c4887874fdc05543bb87c21f12138c0290f4d063e1f08a46828b27dc58d8a3681e32efc52740ab9c5e2f9a040c02900f300343d3402981e2011401480ab028a0024006822d031e01e43b7827b01024bdc5fe89af21a653642d5867b0382174a040c0ab0102176c0148009028a0034116818f00f21dbc82b862b236e03c416c896f04e227ac61f84b30a0611b487580d50a3a01fc3cb4079801a1db41648079058a200c2408c3e85ef0b24752418f831e30fc055c0f10102176c2ee8b2700520024006822d0c821c4433283a5008a) (ReplayFast.packedGroup 6 0x118499180d517e619b402f90c092db50c4535481b896a12c428c881b01a91436393850c92d7191403a48f590aa15aa479c5ef1a623faa02cc5ef00b2353a476c5a70b3627ec69e8a6491b71044333450d868a0acc1f09312863f0c7c53a41659b5a0bfa034c9410a8a15643bf81650aae1dec27589c504ce1f3c44188070b6e109403487c114dd01a62a285bb0b6e143409d806909891e9600687a4903f0ae405a82e4842b207c10a489b8c96193495346c78d8e1b2439287231725217631e86c487cf0aec3da87b10fbe0f9c5b6485b8346456a24ec49d0aad0c5e01883168cb724a432d4173879205ca01cc00d0071212e3c79392907f2ed45a243ab8ae20eaa418c0cb252911f658d847c86830d141a047e3866220fa3e5c30311e9067e0cf8b6681eb1d0407a424d856a09323a8c14927bd033616280cc85a30b3469742cf858a26fa06cc741199d032e16780d880eb032c03a4143828601d20a4c14900e9040e0818074818b031403a40c3818601d20a7c14f00e9029605280748147028c03a40d985a201d204ac09500e9006600c80d882af00640ab41538032054a085c0190215005e00b81528213005c084452f858a14bc309861100e21d42297c2c50a5e1f2c3a8c3270ea221723e5c3ff00e114be297810326063542297c52f00fa521c162914f206914be16289bf01fa14bc1ff83fd230a453ca4782228eab120c2ce85908d7b225c56845e3941627d471589fa812701fc03d85c70125177655b85ef1551176e002831887970f2c5084287850e37b22a6c3d50f9512a62a58c5289471e446d892268803001450543cb93fa128c72d42d7943e4b4455742d39d4e2a4214cd32715c5093e34a8a1481ef1c143d380410e0a190c3aa87e309520b4c6428777065e498492692df1a6e079c07b8c0716bd03de3f182d3095201043bb8361000a1c14930924d25be1bac13d8755280224643e38401065e244c42782970bba190c6428d3703ce19a42208cb12572245c5fb8499015e0f2c2f18f3f0e0e115414c807f0e92136c374876f049e0a5401c82d70f42129c07b85ed1e9604a2200ca55144624445354299853215343d084011e8e065c0be454d8e8e17dc01342d38c861dbc02087e309521ddc1b080050e0a09ec3aa86eb0c860b4c0978e450866110422a86bd0f0a15344188de50bb62bfc8d1454d959a28f4548854d161520c666485db234622645e6888112262c2c65e47859ba2162a254c4a920cd1af613d87070c8601fc3a4898708ca391499a84351f5d176e5668ab7155237f454344a98f1e1d542cd89d30b4e1f8c382827b00823cfc37586430bb60c6435e90c31c8a110425484a508aa01d409781430f0a0e441cc8d9f19622dfc5e688b912261dec3d785ea8f0b1bac1e9879d0f3e320429586d7072a0e646cf8cb111322f3458b89130f0a49ba35ec5dd0d7a51123f1c0410c86419c77f8e4508aa3c3c03a47c592ce419a3d7c1b7141d1e5e62d8a7a8eab3564833471791e62a82388c7e30215176e5a78aa48b1329ec4fe8c53149515fe06785a502510eaea3d92b70afa316c07389fc8597265c4278c112572316c5b9404197ae0b241658075058e0b1413d8f3f0e0a1bac1d580d308b615ac2d285a10b2e39b44cb80410cf239a42bf43ab8b121c1413d8bd705920b2c03a82c7058a0ac423787070dd601141d585db132e1a7c38886bd1bdd1c4622a8e768d7b265c35e871114e62b345078c3707aa498a388c2ab179e1a5453546bd8d7a285a381c3d522951af651586a587aa452c4fa469f95b629bc50592b122950eae3c782d913a62bcc73685dd0ab200841d586798cf2293a1d5c3ab1b961a7c5248a5d17ba295234fc69f0eb227ea34fcf51132e0aac5e743ab81e20eac33ccaa91542511c53243ab8bde372c4ea8ab7155e280c4ca83ab14cd196e5548a8b18ae1dea32cc695155d18764a58a608aff1dec489884f18224d3c95c8b7308e215fa30cca9914c6452c4ff45dd91322f3458b891322161dec61b45db81aa146c90c91488b97350c4d980748b1350cc83345418c02444a29acac914d62abc5118a0709ff0aac41044d78be6287a251c5f3140511be38287a6888b31bc55943a7a67635d2189cf0f1e0601d213dc70500f1031e06382fa845b150c2518772832b2f5c097c2d31afd04b62b885ef0626470207ac64912121af2002c195152a04bc54180050b3e2a9407a800915662b242388fe9114a2dfc658844b088a17bc60889211176223c3ad8111025a2b743d184d6825b17bc2a28c5f0b6e1fac6ab8db101321412002c00514b20d740968add01ea06540048ab30be62a540978a831592266c0b98aa508e241fc3ad8c11015e22ec7a58130800b04b456e800501ea06540048ab315920c0c98e9087124208b44278a410a8241d2096c7a3000b03d40ca8009156604bc5418ac9025a229427f8c0b148230041ae8a5905660012096cb7f01ea06540048ab3152a2b6c2a2811113ca26944b0827a800b25844d289e501ea2b240978a83032a2a540048ab315b62964513846f14820d7c19c820d133615140028fc711322c5c41b90750c5634a2002c0f5032a00245598a95022227944d28961015e00141d3812c88df0ce42a283b10566306c8368d37122602f405a8bcd107241ec31b8b1882e703f41ae899b247605cc8ea427b800a)))) (q (q (ReplayFast.packedGroup 6 0x3243178a6f025e3f4c619462f9b7610021f7c0d50e5a2b6c0148c5324fa17cc3978a5915a21cdc39c8401000a27944b089a517360cbc0228361195a01bc0508921124a249c9e48069109e2fdc3e38e470576253c1f7862e92830114037472f81aa1cb456d802918a610040db85f31a1203543968adb08021e3c0148c5324fa1cbc4d08eab13c229bc2f981b70e3a297c31188bb11723044447894094bf0b340648597236e040c3a88a5f0b1d25061668aa50b32152c6c080df0b7611b462481331282156a4f0cf0d1941268606a872d15b600a462985f3080202846dd80688e5f03543968adb0052314c200872f014201a42f98dba8e5f1e3c75580d50e5a2b6c0148c5326f6151460784008e5b1e3c6c1435786ae22e2390c64b0c9a01d206ad47d0e4200a4396927d0f1e1cbc64389a1144a01144f085a117fa03545ccc6a1278927863908a250d5a4f224d0ce3f2656249c3e38c568e5f00a4629878f24fa1cb42f987210e3a013c197835d06be289452b8eab0d420acc73c8cd50c822e62396c02918a61cb4397872124fa1c749bd8c5b18ca2a8c4d08967279238ec7bf8e39117639e46088e1d08da36024d0c5f30a8a27844d08e3f14ae4cac490891f124a30b44788c11111e2fdc27487dd01d637742db4c658052314c93e8c5b0be61c841e484f51c7e3da49e44c5b8052314c9bd85450e421e3c64394590be6188c65988c11d561f1c050928918af44b45124c5395661c84558424188022acc1208aa4988331045414c5188022acc5528a4104832964120831084370d7c10d4acfa32e2b3a620ca7f0e3e2a0261bcf5d1579153e2a7835b148130d65668adb0e3e2b523fbc7f725ed0b4616689b3118a3c0c65c814f05a217447a48011210a358a617cc5914f530561cc84fa96772cec83b85cd0ba214840084b3b829a2cea5d9c1330b7d2bf677a88e48a9f100403483b1065e1dfc48c8afd144e1f1c2a743c585fa07fc5d9856b05f6116c6d642fd85fa0f14180498388c216844c14657825e3f4a27dc2c509f50f163b686571b5907ee67383c503f525ae323896a83f717846738ba503fe07ec17f876d1b5a116c33541fb99ce07fc2f08ba50aca07ea3e6c2c7182a339c2eb878703fe1f3417f81fb8cd607ec4b54c15858e42945d2870f01a648e46b4876e982717bc7308fd883bb121c0ee4bf9942a2efe3568a4a83bb1904341880303ba2d1a5ddc12f0edd2e4e4c9877a97232d4c5218a130d5629025a9c361145e284c4fb8b5314662db63568a4096cf14ec65b4b5392161ddc51a859b146e379c3ac447788ee28f25a6cab308023f9c5204b4b8d1241c25a2c69515652ce686d947308ce15aa59bc16b03352cd60bb8392964f09bc1c94b218a1a2b1a587c84f16612c1e8b0931893c728f45578a9113c6281a57fca13143e286c4f189f495f338cc69f434b95622a4c5048a3f144a0d2c4f14af3940602ec5464a75841a1caa539c649118929a62a58c8f0d7639aa533d3ed1f79298623f8c8a946313f48284a1786b23cea4fdd05d0efd26163088ccc92db0c0c33e8bba8647329408183230c961a1a4a0c21f21e63bda305c54b217215e2303c60b0c0e0042476ccd318091f264068f928da71ad42db453d882a0cde023806885370af43e4421b81a2169429e8f6a8337086c0cd801684374b2c0cd815280d301a457c40c78da61562034cfbf00d2292414d8a6312da19044b389fb066e1e8c53a80c71462086c60a8a6684370cdc4b6864100d2292410d8028866f3efc0348a4928fa29d40068a6714e6259c4fd829b14c60cdc5fe906f14610cde4b68fbf28fa29d40068a6714e6190414d8a630b3623b4532831f8e6222e210dc27b15fe086c33340c792ce047c162835b0c1240ac022805d078e3674063406992821e9c18f894114e60cdc537829b14c625b40068a670a8a01a45348b511c162982034c29b14c60034533831f128229cc19b8a6f12da19044c291930e82298470e868113be01a40e985ed0e121e824c2c9fb14de25b496d891717ee31640228df314c10c7e19b831f13f5250619b89fb12820c7e18f8a6492830cdc4b68e0b066e1e8c53789fb14c2316446087c7060625bc8968a16866f29bc19b8a31181650cc5328a610a7625043d18a751ef23f0445b494194de0a6c5318a730f4e003453385ef00d10cde4a08331066e29cc1598303053625b43d18a7512de3efc9fb846892830a6c532833714e60acc5378a63128226143d18a1714ea307c2fc86a11c090cde537930d12da190415982d925be0cc469b81e70cd2110414d82d925be1dfc4898bcd14c625b43208a6f142e0cdc53a8cb114ca1ab42398a6085ab2e44340429b94de0a6c0228a1712da2be457980d505a92bfe324831281ab168423084b1096a121406a429b923a285c5798a3114923efc57f8a73053640f453480af17bd2bfe4b68fbf15f203e62d280f895f3285c53786a114d12bce57c8af3021f50cc08741ab87be06ac20e4af395e6409457c8a4913f625b418f8a6500de3efa18fcb1b09520c7a57cc35b15e7242c7df432586b60b1410e83248fef0b143fb876f0c9601d2192c32516d606840844a5f9d120cb24f9cd1d00e926fe2b68567135f169484b49a3836634fa4c3cdad0edd05ce2cf817280d3335c45d88b9179a2e844478068930712d4258851901ab) (q (ReplayFast.packedGroup 6 0x3164504401f84fe003c5cd805718021ddc2cd801f001a1e8c8f68073063a384c0a584430c9a1db467f80c6863b47b42a6401f801e1ddc2cd801e80af003c3bb827f0e3a167c5f3800f1736032403980570102007c3d1876f23da0ac4065812f0886104c7618ec709320c747578af280af09fc38e80c9130d007e06a92e6801f015c13f871d001e007c16ac64105a91536221831d19fe3182221cb7f179a22e4489877b1d890c7654c89ff26be3d62007c27f0e3a007c064800f1c39007e00f827f050f382c61f40578b0e110c00f832f04fe1c74064831d0eda1904326854d0d0a121c30980af01464a9c03a8b610f3e25b4472806900ae1ebc52287e314b9015e8f68057050e487a309c59718fe28c42b5454d8c9a19042cb867b252e31fc2b584fd008a01bc233431d8886007c13f871d019219fc340831d16c2184c3b78e891b5a0d8218ec59704fe1c74064927300d21a041038be70b0e007c039832f01be0c7435f86d31456286450a83a10a991b4e5df83d50576498c18346bf93fa1ad635689f48cc31bbc122462f861e1bbc1d08f81122e24645fb87c718b218722c3c7a308871c7406a827f003e110c269807288872f9c4a093f6803f09fc03980d509ea007c19ac7a309a5007e3d3827f09ea01cc00f830f950e1ab4515401f861e01cc377800d06be09fc27a83c90e460cbc00f806925be0cd42c38935137225e450f8a19142a284c29d93191d3a48bc4fd8bcf122a243435f823f030204e409a8f3710ae0f9c22188328b0f2c1c5b4401f80e600341af827f09ea007c20ecee714f50cd603483d517f10c3e13f807301aa2b5c0068ab1061e0f241af8a25147e1e8c56a801f04ba0d02187c07301aa2b5c19a8c45061e282219aca0900e6035456b827f06b628941558335081e09743d1834f15aa382c61b8a80866b282413f80730e3a21944358ba117ee0cd456a8d4f18b22af45f48a80866b0354759427f80e60354567827f0f4630d213fc33500e61c7c13f433580e60354567800d158e2abc377841d140e0cd40db8aa10bde152c254862314aa22e45d0888f1f02306c3c085bb14d633ec1cc813307ee2f0220ec41d00e62b1c37780d5159e00345578cfb06be302c3bb8aa10ef6169c2f7891720a6310220eca2300e62b1c3918725133a277406a8acf0e3a0ec460d8341068a244c486891907a6211443787c7050606d40d787df0f8a288c4ce89dd12b200345578a5505662e8c4e581e90f423a4c72b85ed0b6d0cd6039871f1446281c20e83350e9e33ea20ec7770b36419a19ac0d500e62b3c38e871f140e0d4415586ef06b6295419a87a107a644b48478864866b01cc0db871f133a256439285ed066a245c48c8bf70f8e31c420f8c75036237ea19ac0730e3e50b213fc073262a2b1a00fc3351836244c5e6827f0e3a032420e86851c3a19fc0ef801f130a307458491351d5e27fa00fc12f122e2fdc486886f0ae250241fc82930bda0e5c09992cb18be163c00f859b24b9107638e8b3f091e121c00894090b0a1074250c641187d107638e80c924e50cd613f807319f627dc27a8ed684ff01cc088830f04fe33ec0db893f1982188c2cd84871a9909fe039830f04fe1f02187ca3f183609fe1a3891712322fdc3e3871d076206dc8b2841f07a61d7c3d085ed0c4901ce06a871d08022b743d18adb00e6290413f830f036e306c4898917179a2fdc8488a951736153c5ff8818861f035456e80730e3a1e8c56d8a410802296419a83b1036e306c4fd891705eb0f4c5fb8f8684ff1e8c00685da80e7035456e800d15662b443d18adb080206dc039827f154a17bc2a5862311722e8444785b70b761ad40998f810f02427c537427f80e62ff41ad840101aa2b740db871d0f462b6c0068ab31736166c54a8a830a8a09fc96d8913122e2f345fb8557094218a213fc81907ee161c5d7407381aa2b7438e8ad10f462b6c0068ab3080229643178a6f09522a9403983d30f4217b407188b91742223c6468abf04fe2a543bd85450da509fe1638b9b0b2e1dbc17a866081c7336c20040738802035456e800d15662b443d18adb14b218bc537833b036e27944b089a500e61da415f827f0dee1be48f686b513f60ed43e78a27069e2b243998735041a1f6c07185f5061e16dc446885284ff06dc3bd89190f8e106420e83b3076a09fc39685f1097e323a396c77b122e2fdc486886f036e1cb42fa86228e5b1f54749880d027616fa039c40101aa2b740068ab315a21e8c56d8a5909522a943178a6f058e0cec0db872d08320e6403985450ede2a545cd8661204a47b46198a270ef601bc4898b0f159101ce06a8add080206dc56887a315b6296419d872d083a09fc20c83b50766003455989e512c2269403985f10bea1f6c03687cf11be1bdc39f86351cd501ce2008a5901aa2b7419d8ad10f462b6c0db872d08320e640068ab309522a943178a6f0c4622e45d08073058e0034559834f159234a43308a950a8a225a330c59712d615ac33082fe8e5b100456880d515ba1e8c56d862f14de0b1c52c833b10ce21944278ba1191a2afc5138b311fa62b2235bc0df026602b2317ca5905764ac41d08dc310ca2e8442c86b70f010fbe52c833b0d3d035606a84010e5e29641f78b1b15490fbe1f7927d0e3a18bc9fb8be68c5f03543968adb24fa00a462985f30e3a) (ReplayFast.packedGroup 6 0x291c508830f082a01a41cd881d10ce38f2187c9d31bae496a17ac2c5238a36b216bc6491aa10a962b48567019e2c4c88c42979c8634fa13fc0d1078904660db8351023109c62cb91350b1e068c59c4245818a15a2121c45b0329077637186e70a46136a0b4c38f07ea0fcc00841218566389206ec029003a003c06e8a7b12ce0d1452889390566366c16b82070c821a0c234846d15d22a7206ec5550caa00742a285f301ba259c0b98989128a090c53c8921123e381434a8c11111e0ae415b882b138e16da06ec01d0be60b6432a800f0242190400f8989128a292c159908701ba381453c84dd0b3e49ca090c5f30a8a21d4490891f124e211444787c70b6e1a544ac89dd133a295498d82b30666366c155820b18ea09845e28e92803f169c00e85f30a8a0b6400786410eee0cbc07f80230f2201a4490891f124e430c5e6888f1c8a16ec2db84411962007c52740ff890e2fd493a8121264a1d5200fc84f0e7a1f1c42282b310721b0415281dd05b20acc95d89d105562e9c4e58c751d2500761388d8315c6007400f407388c22e6c0928fba803f180c54d8add145a1ab454485a12302397a00ec60315ba134c56e8555115e2b14320801d003e169c4b38f2700e62fa46f98487024249d4294859080e719045558dd72436430c7228803088211b40ef401f88d6011492d8df31bad007616c94330965003e00780d5003a2aac9de801d001e0354555800d1546007c03987790dde03fc5278967169e280450e835b12161dec32d8919015e1f1c27d83991c7903fe007801d01aa2aac0398aa30dde007c13f871d143a03fc1228069069605a434091090c9a192c00883fb0ea105a61818af1044103fe007801d143a0ce403982ab060603545558aa30dde1de413f871d146e0ec435082b306822f3c54f8d3707a601a432090f903ce0d2c766904a818f110429684b4803b031c00f807301aa00745128a2d0dde003450f85ef01fe28544b38b5713e903fe2f786ef095227d4a198a13056629a200ec27f003e0bd4a19801d01fe0034063877900e60d5c0b486eb0dde47b493490931526190449b4169801e007407f800d05ea0d5c13f801f2866169c06380730e3a1a8418782970c82387487c8e4307d235dc253812902d2237214bc0c701fe00343bd8913179a1de400f800f04fe1c7418786411c3a43e4721848509021104658829718960d2c861812f0ab50d5e06380730ef2007c007827f00ae50cc8f686a1061f2ab4703937514d22af217ac01d01fe265c03982ab018e003c13f830f001a1c7417a89b5141224c44ba8a030e4a1c8c37787c10a9617bc647891914d213043e382bf057a31d458142f5801a039c0db84a915621f04489891705ea31ea1a5c07f00f6171ca04430f94ae03c44fc8f550f8103fe6c180c6803b031c3bc8079018e1de43d3801f04fe1c7400e83fd07fe460c07f401d84fe007c38e8967008a003c3d0830f0eda1904326801d1136185c97b8b7b0b4201fc063800f01aa274c30b851b010601cc3bc801f1af2156c03492df21d6367c79c834a803b1db41968e150cf61dd400e430f8e3a19fc240818981961dba063c01f001e01cc06a8189018e0c3c3d189670f5e0c74485835b226e28ac4c18db4863b259c50785dd153217ac7b288bb118229145e687c7195202bc27d83991c7a28aa187c0d50312031c00f800f04fe01cc5718dd712ce28441878a9b1eca12ca187c0d5003e28b44b38073008a242c1ad898317310626006802915c5031e00780d5018e2ae42a587a3156d031e06387a3031201cc06a88af2789062600f827f00e6035438e86411c3a120402b87a31536062416c8bbb2435077e4b8882a831312cca198a46818f1c7413f800f003e126c56a8969135a297455b85dd051e195470e846d00ae2a642bc875b114a2dfc4478cb10b7616dc272809909821aec70182bd114d015e2d09180803f01cc007814b00e6007c3d1830f031201cc13f801f018e00343378057150225145258a7b0dde17bc3bd8a69191e244c15f82bd1822271c2bc40578e3a01cc13f801f001a062402b841d0bde3dfc45d88b918222e84447857d0af2306c6a785bb01be11b409986851c3a19fc4d381df14761db406180ac80af01cc0c4801f001a031c00787a300ae2a1c52e85dd141e1ebc5b340578312007c063800d0b12015c039800f003e031c0c4800d0b120c742f783358f8212b218ec00d122e2fdc7bf891318221ffc5288a0312b631e419d81b7093e04620c4c073001e007c006814b0a9629ec02bc057143d052e53c86ad1439031e00f87a304fe003c06380d513a6007c0068073029606245498ab115aa2a8c5a88f7f06ae2af20c4c6ad143a287c5158d5b0f81052e5408a7914f62a1c3e0891717ee1d7476840c7803e00340078073123a1e8c0638a81131225144e489fd14f2286453d8a870e4a06dc15583510bde152c3778623117223045d0888f0f8e1e042dd85b7081e06c41d981891d25031e00f891d00e61ad4039853b001a003c0db8057144a287450f85ef0c4e22e45d087c10f4628aa02bc6ad00e5007e03980d509a5003e13f807301aa1c7400f8be9066a09fc00f871d17d201cc187827f0e3a0324007801f0f4e195c0348b9b0c821a044ef81d318022fa403992db122e2fdc02b84650a5e24643e383a10c5e1ad430e40579502))) (q (q (ReplayFast.packedGroup 6 0x8be26b89b0815726944bc80ab0d422662055c22f133a25e432080ab13121ab44d24445934a1ab44bc431f8c8a3542189c595127908be4d2869512f1086e32386450889074e320848717ce12ac28e8c1682d30af45d4413f87f60e441c78d55029204fc5898d8b0f46092c8cf878d1626018432784fd02cb1994573410180f601f40b48cd88117222c262408981e2483a042c0ff082a2f42033c66908662d7a032cab714ba283c2548aa880c7261442f404d83f615b4231845b00160592024c0491371012e4cd821a8093018c032804b00ce0124026808513b61a544f24087858e326477881d3044601fc1498168810b021411789e9010e022c4f2800f011227b401487a313aa27c42f98be28113021404489bd0096019c02680650092018c3e886ef063d022604485fd062502260428513058e27144da810113da180c04480290f46275441089f08203012c033804d00ca012403180850fa20224045860313ca003c37781010ec518be22985668c0727a42fec5130d5e0bd44e441018a260b1c4e282c513820f5408089b48a27012c026806300ca019c0248fd30bfa48f2252c7a301a90c7e1d8834518e63502189c9e906be3c9c4e486ad13c9021604289e9045f1aac4f24085862627b404289e50c921a8435689d9139250cc0228df313a2015c4e6831f277d0216033806500c60134024804b13ca0214350923c810b021418989ed137a19240448087045e0e6433386eb0efa0d146b5422f845e2794042831313da26f4324808901161294333871d0dd642c43b144a5810a1924333827b177a1ba2117c9e5010a26f418989ed0c92022404393d5094a1a040ed822107620d1420f88651da61aac35689c513d22724117805717da0352252c0850c92364a117c6490cfe08bc79f8143027e122c008422f8cda1b8421984f1029e42fa042c8f903ce0c4c4f689bd0c920224042808707620d1420f886710ca20944228ed3045e2f6417089c5040e27041588681222e1a0c0b48cf11e590c4e2fe89d90c921c143328313023e09547e944119912129408f87050cca10441a584f12452339c85344a58a264e92189c5fd13b207e6035813d02c501ae3828c890c921e8c0fc816311f20c4c58e806b01aa3ae20fcc6490e0a199464480a103f23732189c705191219240b188f90dc62c743a284a50626267a252c6490e0a199434184a5134517f635089e48bd7114c2b545998c921234343858b10b6163a2c8cfb521ad161e26c812e8a9b18b454f454193522594581453da13a088228dc2d926c10c4e321831289af00344ca4427884e3a1a269c4290b6e20ac27289c30a16114443c847a8977114c84b856a8967003400e44af8bae1e9a253d2351bd2174224fc2dd1add126629985f10c4111be2fa85fc88d70b0441b44698ad215ac35c846688cb1eec3e9880d0f6a10947c9414182f605dc0a084d90159117e98392dd064d1116062856a83bb006c32881dc80d700343b781d7014a01ac3d344438c86199c20884d1001a1e9c2eb93a50ede2df40eb943a881f053c2e893dd16750fce31881391c1e3a8c25d8b0081ff1e4407f879286af38c43448e36844f31ac11385f30d122aba113c5f31565010e321866700861992090ca0b14b2324455240ff8a8224e206ecd8f1515035600f87a6808723e422f845503b9007e00e8043044e058c00f80d512ce03fc23b80dd1446135c50a8e7d0242289206ec0ff000a259c24d835701ba2c8452b40ff81fe33721abccdd065e28d452683e105661434548864108d103560228df32552035426b8a131cfa32cc4fa40d582c603540228df306ae2f345a686951d1e3a9a1abc8bb12420d5c3c885f316890d5e5038d11155d007e00e8043044e058c06a83570086089c00f81638c86322438288f90cca3514373401f92ce00142d382271bae010c00e8cad1242247c4928927179a21144278c11111e2fdc3e3816307d228dc54e8a1d1546007c38b43e9996211043108ff91055058e4948a4d139a2a4c4a4898d143628d45458a8d07c20ccc15990071cde0aac2db89cb0416058c749418d924a2fdc4908c11179a32c45da90030fba3ac40c68e0486af375c49480450f222cac1ab43c599c228da1abc791124224946088bf71246188c31085790a5a11b425784410aae23aa07fc64101fd089e29e80438142010c0fc802880870074050943306960354021862b0eda19043228647044e2ff41ad90350b36037c95389291bae31b417d84a3073224844938c110f8e15f42cc826b9c7a2872113c01d01aa01a45e885351242213ca30869509ae285473e88468087010c3348455130d010e08f860902b20174a19804503ce07f44c38d9d00860b145fe835b192640d42cd90ba808702841a59433008a126c113801d00d2265c02142278b3611fc6fb404392de1114494826b1242249449587ff109e30445fb8001248a089c6eb8e0d0c46248c0db8beb13f2010c501434b8c863224382830f88221994731845f08aa01fc11481dc803b28b477493af15ba0074321834b15360d5c332866708be1e9c187943301424e940228a1100d2104448090bf0b3637da187ca2d15ba3ba49d7801d0556190c1ab866703ce199422a845f0696291c6cc834500d239046a9839b227200244b7896701560c3a1abd3af08de00721a5c6430f4e1c145f9430f95ba) (ReplayFast.packedGroup 6 0x2a341988ab3048e2fdc60d8913108a420c0578bdf185d091e1d88246852f03e400e87a3156e0a5c54e8ae514060f8c6b88a8c87c72b9416c8ab3143e01144c187d4852f0a5c54683e308b61fec40043e3852e2a3407c801d15661e8c55b88011c2e24743758a03161624643e383e3143d200614b8a8d0ae21dc4557880114f622f4485881da26e1462400c69315650a5e2b880f9003a1e8c55b82d91566306c4898bcd212232c4501844112ce29ec14b8693155d0a5e4b38641052d03e607c947c8ff719040c440f981f22acc3c78a1f0faa03543efc1fb1e3d1f6e32287b302061dd48d347d78f2e03523eac6ad14f503e63ea8aaf0f1e2acc50f86ad14f603544c180f900891f565598695143d1f4e0db8d068fa31814097428d80fe01ec2e341cd8e4a1cf20e4c1c9039a0a323e7c641105a199a3e2c23d046e1cf23ddca4b13fa510453c4661949e2aa450e86611545173e2f685cf1bad1ee644a88548f6f36a472c83ea8f6b014c43b47b38196040c81a451988c212c425a851920c64312365c85110a909fe2d2835f04fd00ce02585a100661b2a3d2cf750c351e5e4c1807300891a5e5fc8a588c2318448354607841a05022f1c05f171517663a08dbe8ba70fdc6638bec8b1301d42b4454197f6165c45f44cd80fe01ec810412d825a2a92253ca01100229e21fecaad1706294a14fc36117350a4614893ca828b0514517424194824ac412042998f46007210cc06907b63c2c2f1407380e6260a0d2ca790d5a2a920ccc1910d5a162453c419194162a9455984a914b105365038aaf095229520a0d08719a63dda091c3fd04310476067817c8237068c29f4107859a048c008404f80f60534083801b0236013c163855b034a174c21e876e809f046c02780290279013e08d810700361a5c0a6807b001a1e942a0804f0bda06940cc81a322fa156c3b682b10282064448f8ba1023a129c2b3411d972625ec08e84530aca458a0c8c00d003a064443a4141820e006c08d814d00f6013c0d2855b0eda00343d2854122fa17b400e869700fa16842d2897b02823be42b08b93087e243424b892b03231e441108b8e8283046c083807d0b86246c2b684cd00b6425a027c07b029a046c3d28541001a007434b8107003601f42e685d30322176448d843d118a1dbc158804f023a264c5c9890d028216940de81a707a64e1493b871d134d05060068b93121a24ac00e856b015e0504006801d100621d208ec01d238e29144bd829914ba2b0c3ca83310b4a24842b58845015e0a7a027c10b023a013a2a0c607032244d208dc107023613643278ef9220a092c93d82751ee9048e1fa855a823b048c08e856a820f053408385cd0bae01e20a0c0f1183e1502083c107025e06940d1937302823be2083c12f00fa041c0d2814d072e4ccc3a84141829a0e4479584d1262e050403044cd803601ec88282571df215b47ba84cd223632ba34bc14d00f6430c34b910527223be40d287970ada1ecc26684d900c2095c0bb8f748f67430c0ca87508f2f116c0ca91a48d2f053434b845b025e065491f8f2a8d2f430c0a686971e561db416393670cd609d45934697834a01f47cd86970c8a041a37fc14f0ba110ae55391bb0bde003455a404381ee010a045c88f17421f043bd877f0b7616dc38086ff02be10ac28580530115146e3b8801d1bae212c4908c11125214342be8305107224945fb80050a364acc2bc87971efe126451987b192422f3441f85fc8f2f1e5c557451b800a007406a851b0c5a3eaa286c01d15422a9451b850d14391eb65b98aa08a27144c53c477d88621d7e37b880c8ebb0ebc880475b946e152c51c474f959218b455f454d8a9a2a823a2c6b90c051cfe34686028a372aec510850d14750c3628d8db70566039c39f862d0ed622446b288a5061a4eec1068a188e7f288434d8a7c8a832aa481e8a3686af2a845578e01140d05a669a860106ae2aca017c02f02d10126024854088cb00bc024846487e700bc02483f2831b00bc0c643e7805e01241f346c7809200bc363473d809200bc74941ad805e06b239cc049005e2c62287c02f0092143a2afc02f0092157a0f6c02f03d90c5e02483168e6f00bc7014735805e012479b4733805e4682397c02f0092383a396c02f009237fa391c02f00923a0a38fc02f00923a620e3c02f038d1be601787b88def00bc3db46d3805e1ec235dc02f0f691ae601787ac8d6b00bc0248b008d5f00bc02487de8d1b012401787da80db00bc024806c8cf701243dd466d80921f5a029c04900a5196e02487d28caf01243d9460380921f3a2fec02f1c0917ae0178049189d16560248b428b030124582451d87763b9226bc4d71241144e58d89fc89af30449dd868c895710044548aa4888b4aac538422f8dd2148469d41198336163a068c20b0426288a055ca1b0d562a5201acba5274500ce6d685a301a217aa017c9a512f200bc35589a88063121c3208be90e961a0c8ac936c805f00bc44080ab006a2642017c7fb121a11144c480ab132200cc0188119130200bc4ba943312fa0acc198830d109e24841178c1f136108be3d18c1b135900d601880350b023f642fc822e805f00bc0188df482331fec2228989005e00c4255897d28660462255c4ab131a1fec2228989006232544b3897489571fec0178031123a04664bc811912e9)) (q (ReplayFast.packedGroup 6 0x30fa18fcae50aaa1074197831f18ee1072227c55701ee190c822441d883a15541ad831fa90e0c7c3d9441d9b0615543bc841d059a0fdc65a844f1b060fdc166800d010e430c46293a90c8a17b44c28103015a0cb4099829318be13e4496444f9b06003404385551d6e357c8378db6883b360c00692e312262f345a68d83001a155403489e30d2a2bfa1e5c5451226243448b8bcd10de2fdc2ac85bb19b61fac04c80be867f28cc4b389f6857b24945fb8cd714f2063451941e3803a021c5a683cb0be63f9c0f1427b8012190420a827a853302640ae813a848f0d7c12341f1867e07c45c24043801a010a13dc27b083a48a470b42638be633dc6d4401386d20c0c2aa83d5132e004c35f914b089e01945c8829914321a541318a7e8533316445b892b210e0a62131c4dd1bd623a2009c06907aa004c5008a79143a316474a912c802701a42a283e317d61ab400940b9817202cc0db833b0a8a1dec5d6826309d601a423282bd058e1dbc315883a8bbb3a446ca90868adf29044fb8a33146a28ec75a8b328a6f27f44ff8a051ce2532a276c1710379112e2258537097a13b2287c8a518222dfc4908cb10ab2112428744c38e3a210c0074333923e223c4908bcd0ab205742dd431d91da0faa147c0990b75019603287a6824b3c9c2d384610a3204942b5406595b628ac032869515990796163864703fa47bc37d81e50f41077e26d86e480cb0ccc032943312ce121456a828f063a077a242c00d0c921d04340867f090a120469d84b58526130a18ec33300ca50cc2b7828e80cb2b6c199800d010e283c3d786cb1c16177455480650a9616844858a2b008a0bd45fe832f14ba3d441888cb7115614b440287c7096a2d948968e3d08ba118405783d3073239d491c40658666382c55487af15b6003418e80648d970ccc365894108e74fdc23946cb955200343d78adb0666019418e804513060a3a112c3f70e2906ae0d586130c9e194406241ab835608943658ec0835700340d5901900be13cca4b86e1254a1d1c4c2801101f62d82199ca2b150e1ab456d41df801a021c54c85450c8228ac24d8a4512d2221c159833308e61774554900b0e3211048d194ab03be2264450842f0c7a2c5c440886f109239bc2db84bd1396157a38cc6410e13391497c8c388adf3b6c230890b1306168465f8045024a47cc2b745b1851a1e822bfc6451a510b261649072883b09ec46d4351a3ea19044ab41b18362244c2d88dd7025a17b41f18d4f1c0e1f0420e82590e2d06c62d880870bde06c212cc6430e82467c12c8e1d0d02340485f86e112121ba489891db219106c60d885b11bae04b41a887410e2d0d462d881b106a2190c6eb812d08f217b43d083d30682379c38483990742196403482c721b20fec34a80110afe1a049b48b5b23191c262d88dd7025a11e40d885ed0f420f4c1a08de706a2190c5e682ab173e44b420b8a01067209fc0788a8b291e20648d1870908823874020941086a316c423c8351025906c60d8812c86a31a8470341b1883a1bbc23c82ab0b62375c00780870f82245448c88e70f8e1d8c1f185f50c3e25340d287191bce50cc50083511c7a06c41d98659038e279c078471985560d148ef470782da066a37dc64301ee199a2fcc5f909f519661cc83a109f601a42fcc3f717da2cdc5d745b18ef201e22c3d0bb254d15fe1f18aa088f30f8c50e42158df20852221c27b0885107655183e38bf217bc00e800d010d051e2eb93db028e3cc42c38b3a875342fc24985270dc10e8e2ef8ce70bae446c886887a8437118410d8bf28637092c7f64087810e263c55942978df63f42123c2c705f60be423c8799020253640b5801702a6030a0f4d0190f7231fa0d5c5972032250c2f440f98f46375a043c77103d228e41238a7b2866011404388bd08c2206a043c0f9003a2acc50f81e91472091c53d9433008a1e8c04387750356110414b831a8357254407c801d0f462adc55981e91472091c53d94331406287c546808706b629440d58045234637cc32c41ab86a20aac0db88a116fe1f1c45c8e3d036206ac4f386290766071a18dcf9b0cca12d418d8c470e310c6e33284b509621c1c44e408781f200741238a7b151a1e8c55b8cdd153a0e8c398831b048e29ec66e8a9d01f200740f48a392866280c3d18a1f06a22acc15581b7156e254443288b91c7a06c4896862919b621841cc83a107660f4c0e385ed00d2279c8cf808714a10c6e1d1824714f6337454e80f9003a07a451c943314062a343d18a1f15662adc55887310f8221944898e3d0d2a2f341cc8aaf05ea0c6c2d843a3943e2acc14bc6410cb1091e7738ab283d303e400e87a3156e0ec416c8ab3052e2944198824714060e8c54e8a1f055607a460d8913123221143e3908300aa107c057806903520f8a0f4c0f9003a2acc50f82ab052e294415983310f462adc1d88951151a306c69b903d0682244c48a891703ce07a40f780bd016a0f741ef8bcd11ce2fdc38f81c70c420ea437586ef0cce190c55843e38b3e01cc7dd8bab2186266c22d93ed0afd0e8e07c801d0f462adc1d8829714a20f8c48988451746079c5e68571056610745468929074632c220ec0f9003a1e8c55b829714a20f8c48988450662420c0578ab317be10721f1c0f9003a1e8c60d8ab6848f03e400e87a3156e0a5c52882b3139e) (ReplayFast.packedGroup 6 0x121c6fb40639b061554031943308e606c46c180630b4e00140468485001a021c2a280a70eda19343258641297e2e4c489890d122e2f344378bf7195232c42dd8ed1015e1104099852d1fba02b2053c0630362360c04684852866029c00680870a8a019c3a5874d002203d440184810ea203cc96f92e3121a21bc68385bb0352032207acd830ef20234053806300ce1d2c3a68011036200142429433001a021c2a291f50ede01a496f92e3216a1984489890d0d063044437846d1a0e15ec2dd81a901be032609980a880cf16c434090b50edd018e0028d83014e023400680630e8219248cf867f0d024c9403380c9130a4f5411740678b6214f2031c0a70aaa018c0338c0b05aa30fa033c08d1b0615542d88c3d0c823874340899f00cd018e6c180a7011a15543a5874d002203d40d4819300c606c461e8d070c4619041cc88b915f22f0498040639b06167c03140f59b061d343a580111336155407a859f181603ec0948d77015103d66c1874d0e96266c046800d010e15142aa8779036230f43208af906be40ac401846d2416019c6d2876f1a521dec17980691226049c3308c110db1029e0468d83001a021c2a2879d000a029c27a84850362027c87c86850d022e4ca5f846d09021db43268913121a2f34608886f0ab2328c2dd80af0d6d039639888a51055029e6c1879d014e128434040a7811a027e704918c811b360c046879f013e03946c1808d0f360d7405382cd0f06117c193821d0a4a269c9ce40a781ca027c4b3808d1b060f240d8835d001a021c05380f5284a4b8c1628dcf175d03d64cd8555051a1514489890d122e2f344378bf70ab216dc31180af096e06a409880f51af22f2a053c069013e03941e48d83000a06c4337800d010e151400792db1226243448b8bcd182221bc5fb87e50ab2155c2dd8cd7013229e454086ef09a61cb2046c09f01ca0f240d8835d1b0600340438545226602343a0874b000a048c22f801105620b14166817f12ce487c96f80691226243419f8d07108a21bc4a28a19150228cc0da85b71396106c39e408d9b060c7c40c809f2266072448b8bf7014e03946c18005013e0f240d88cd707fe0f4c0468a1906823544519431f8f42360a072c09f1b06039418f83238cfa261218fcd83013e12240724239976e261418f81230e9608e218fc35b058a2ebc778852f180508e60918229891e0c8c2c941c9801a4b6c12c942481cb027c6c1800d01ca1dfc3bd83990dd607245db8c990bf208a496d87411cf507266c1809f01ca00343bd86eb0efe0e643bc85db25c6353c49691f911f23992072c1b1122e2fdc071891717ee06c449186210a5a188c6c189130a7600340438545179a155c2208c11178620ac4fe846d21d5027e18f81b10472039404f8913122e2fdc311892301c62f0ca2b409f81ca027c3ba8d83063e08e400694250efe13e41cc85f881cb027c3ba8239063e155407282c5290e07243bf839905f640d464985868393195404f8d83063e08e42aa85ab093606c400680870a8a244c4868917179a21bc5fb87e50ab2155c2db85bb0c46248c07181c9013213942128bc303021cdc31c8a0681cb195404f87751b060c7c11c85550b56126c0d8800d010e151427c891301ca2f3422744f98efe4b8c1cc82cd07ee4d2c5f640e58a8a1554489890d179a304443787e50ab2155c69388270b6e16ec04c84e5084a114431a815d0e6e21c441c8807056e0b044fb8a3701ca04ea11cc09f1b06169c11c84f9001a19641d88a3289f30c7c04f85a7047229e453f811103620c0c6c1800d010e15142aa80050efe341c489890d179a304464b886f0aae204408b85b709ca10940c180ed0fe621cc344845084730c7c0d88239067d0f2e6828cd6867f1dfc44f80048473027c2d3831f0362360c00680870a8a15541cc800519ae22ec45c8c97111e02bc2dd84fb02662fb496f41818a8a1dfc6838913121a245c5e6886f17ee1f942ac85570b6e16ec24c84e919ae0264212818108a21cdc438880711061a3414c84c50e4a08e45aa409f813e0c7c1cc8d83036200340438545067e22e40e4889910de16ec0998bed074201a219fc399001a021c44785bb02662fb45fe92de83930e640d880e319ae0ec466d84eb195202bc27d833e813f360c18f81b1001a021c2a2877f1226243448b8bcd182221bc5fb85bb01c6335c0e484f9106e027c35f8bfd07951afe32a81b11b0600340438fe7056e13ac5da8cb10fba13a439b44f9839219546c1831f001a021c3bf891717ee06c40718cd7122630445e68bfd07963f9c1f484eb940210764b38a7887d320ac5da8b751da10f2e51b83e91465072618f81b10efe245c5fb80e3083a0724a219265164507266c1800d010e0c7c0d885450efe243441b841d0a8a1dfc486886f0b76027c2db891717ee244c5e689151a0e1f942ac8557093213a40ad8181084a0f2c39a87e7100e220c34686b90532131439283d7039110766c1800d010e0c7c0d885450ef21dfc486886f0b7616dc48b8bf7122630445e682d90bb6335c27c8d2d106e01a415883f7083a13aa27cc54d10562ed47688ebf13862dd2275c32701be1dfc4898c111fb230ea20ec35d09d50c7e20e8ae5063e2ff4275cd83001a021c2a284dd122624645e687c7169a3a9c97783b12122275c2a344dd9ac21dea20ec31f0b36))))) (q (q (q (ReplayFast.packedGroup 6 0x244c48c8bcd11921f1c04f80b3286601144cb8df708da2f5c0078c0d0172281c0db828281731bbc2a280db098218d434a8a151cd619dc15f85808167004c62e409f804a00842ae405380263e146c1801300c6016404585ed074201a42cd8d4b0732436404f895500a5027e2cd94330afe01146fb8483002207947ff8c2880a7014c031801328660baa029c3b3076a018c6c180590b36022c2f68d4b001a021c2fa808d022206dc4cb805311422dfc5e687c71172244c314877b038e279c5298bd724d1014e02c8d83022201140db83b3076a0e8424d800d010e022c2fa85f10a8a15642ab80b30882014c44788b90c5214b473b40538a8a027c48a891711aa2fdc31485390cf6014c3e4409f8a8a35ec3e0867b0c0611944068883000e13147c9408b9b06003404385450116027c24d8cdb036e22ec45c8d07179a2e8444783b507661f942ab8d4f0191027e04580631b06004c046800d010e151466d88bb117223045fb8bcd1742223c3e387e50ab2155c05c8dee8117022c00982ea8117018c605805880a71094228873710e221dc441868d00a6131439282330e02217202cc1b1011601a408580591246340c5d64059821603d43bc8d83001a021c046801300c606c404580e500d20b6402c809f01ee190c18786fa821703d4a19806281eb1de4046801300c606c404580e500d20b6433c8bdd14fe0e841e54059821603d450380591575042e529805913f103d615d8e97140a28840c583fc81cb0014736408b8116029e00990668117018c6c181b10026023400680870a8a03d4a1980a70fca155c2208045011622946088ba111760392045c545032204a445c808b1fd21c5a07ac0f500c6360c16381b1001a021c2a285550d66347408581310302060c2ac80af05f63fb417f902500be092c13986e5217e07020c1c1b1011a360c006889916fe2f3444088b91226019c6a780e2821734ac03140f580c60b1c07a8bd71b0603d43a4874700220fec2aa800d00c6347435982c7011a06c404381310302362c1c7810b063506061b48545073240b43bf84e11226243448b8bcd182221bc5fb85590aae16dc2dd89230fd6045c2128504821713b4a6c81a702164a9a098c0631a3a1acc163800506be24ec05780c30842360c1b480130362003404385450ab222645bf8bcd110221bc45c891319e616dc2dd8d351af63afc28240f580c650cc6c1800d010e151403180a70ab202bc2ab8441036201143ce91f101ea430c6758d87114a22e4094c621124614b465540f5802602346c1800d1726244c6088f8500cd029e0d88b7f179a22e448980e30c461f04a2c409fa8f2265c427945f0f5a2c5495c4063802611dc0099067013e018c009808d1b06003404385450aaa010c0538f990566004c6c1800d010e15145e6884510723f9c5ec863503ce1bec50440a786562fbca224043800a010c12782b31836244c41c86352629027e0318013011a360c00680870a8a29544ac82b318360ec4198903d139e244c48a89191a6e02f4503883911ce1f1c0f3862b000a288c1418341055607bc0d783dd038e419c0218667001e15d2031cd83001a021c046801300c615c404f80f511c2360c0068087011a004c0318571013e029c07ac54515762554529937509ba0cc481e89cf1226243448c80b5109e20e443787c70c6e18e436986bb0fe6202c07a85bb025207dc1ef9164825303bc74d829881eb1fcc2f885f50d6a03bc76a40a7811a360c00680870a8a1a2452c8005144e07c4505409f80263b92031c0131b06003404381b1013e018c69a8f150a8a306c489890d122e2f34608886f17ee1f942ac8cb11d623f642db85bb19ae188c3ee80a7030620e46968299056e1d7a053c82b1d62270c1f44063800a018a04fc063000a027c51b808d149e0acc0098aa10362360c00680870a8a306c1d88913079620e453c863500862a8a04fc09f00c606c400286551b0600340538086819335ec2db84250f6a1142053c54520da182c60d83b10042022c4898181114a22e45e683e8813f018c009800525de28f2031c08d0362018c04f8a2f0eb228da04fc0631b060034837808680cf0ff454f40639402004c503808d0aaa06c46c189f50d1e281403186351412010c4fe8d47165d018e00680870a8a27e4503893113ee27d43478a05041a0acc28a88910ed620e441b88a729562294458889908e20eac2fd85b71d624b9402184e50e6e1ce450481d1047608d439e4013814e018c00981b1011a360c00680671726244c48b8c1117ee248c66d80e313ae0ff2033c7410c92019c04f8680814f004c0468d83001a1904053874104b21e7c03340a79b06029c03180130362023400680870a8a0324220855716fe2f3445c891301cb248c19a80e281931de432086691b4a07f43bd8803122e11b45fb80e51245029e32a80630aaa004c0d8808d1b060034043877916a6306c1d88913122e2cbc5a78bcd18222fdc1f481808027018c02280a7187e03246c18063008a029c250800d01ea004c3a082590b0a19fa07ac7791b0602340318997001a021c505869f20de0d3c5a940139b0602340318045014e003404380f5149621b4009834f00d103d629d80f50f82245c5fb86ad170227d207ac6ad144903266c1808d00c60114053877706c21de44cb800d010e30fc1a780690d3e004c34b40a78b36) (q (ReplayFast.packedGroup 6 0x5ce6c18065003e0b343b780a10c8205cc3cb890b0b4220720b9c2cd0ede19048334163859a2d1c8fa90c681eb24844928c1117ee3f64491409b9226245c6088bf71fbe248a00fc01f0f4e007c0328013082a0fdc54a816312321f1c04d857102e628d407a8659274105ce00983b115ca0dda04dc415003e019404d81638026306c3bf86591469026e00f80650362004c545841512522a54043890d122e24644378bf70f8e16ec7bf813314ee2fb44b383992741007e0b9836b02c627ac3d1809b003e0d0a0b1c17302c60dac00780a1082a021c18a87a3003a375c3c883291c6a0cd408884eb0d12063415e80d514750cd64928bf7003a38d419a892301aa1a240c68a3a820f01f403d8106862b058c20a87a3062a00721b5c4151252028454a8401148204b46594163882a05cc49480a1010e058c5398c3f12ce1e8c00e8dd706d62a542008a411eca2a921b5c04523d20dac75687271c910dae3c88be1025304a44914367917622dc608892b1b021e441acc46d098500565528a9f1516005453c4353969a2a520b1c0a1082a058a0b9c7a302e6028404d87d7118a430c3ed43358a8a17cc71a8a33196627f20b9c0a1082a021c0b983c3066a003c3d1801d0be627ac194879112422f345a58b4c866b05cc2cd83c3082a2314780864f2752040c4188483066a01ec1fa814913550cd63d1861a83c7193c36a8143072905ce19a81730142105404383530f4600742f9932f124224945e68bf7003a021c2f981e324b90d4e20a8358866b23141668b2d066a1dd41a943598f46007418a89ea86a73c0432787b2867f38d4393803d14f10cd64628f010c9e040c9678830865711d439b4315810e155404d831512ce0f0c6eb800f008a4f3c094cfef124224945e68c1117ee32c42208128862b15540098065013602840438315079215bc6198d910be6205404343158026019400780a106d21dc404385451bae0c5401e8fef060a248448f8333179a30444478ce5057a32c459985bb0b6e112457b8a328653003c2a28ac9147a17cc6598a0723d619544b38ae5057a1e420a9c76f086e26fa080c0290f46375c3b88317265e247c468888f0c2a179c00782cd01421e2c2f085df049e1dbc329843b087a040483b81070a560abc2d0891d09750406043813302a616ec080854b04622a945518b59153d0c7e39a8331083e279c1d6873e863701a45384317803a2b82187c4c1097a1d1217acce703a10bbe0f3802c819b0ebc171404d8ada01342318663214d026e32088c480b3026c02c400b86b20b1400580cd10790bae3b68dad05de378216ac57f25950b3e163835907ee03345f6819b064d0a363c3828c857f1e34146c4090496339a142c2b90d75096630693ec849f17841d141e18e82194459690b303c2147c1e642358c620c5a0e8c62f03a108be317858884370d645dc94d91f95085e383839684270f7c35a40879566021c55a86ab143d07c6489890d109e24ac3ca93d283cb190486285a3008a118465f8c3917e6084c0f28ba519ce15b497c8cba83cb079417a8b2d03e1084e230864117e6183c1b38517264507c62308c3903fa32fc3208bf3219e1ef42b6926706ce01d20f2c64108c21c220e8c5670ad2117465d80608057013c015812f029e0e5c7a482510021051e2eb8147025e103a036c06d07e10726022890b0b42118428c84b106c211fc8ce896b127907063ef8982832744b41b58e3c830b0d8448541839682060a0a3c5d7028e1e24015405780ae29340098a5d0f4629340098a5d14b228540c28a4b003e1a845294057942a29643508a530d2e015c34a8a5483173af42b48567018a033c231864716f9061624d86968307136432490690ada26ec21983a7002106062d1821a827b244c486885710de16ec2db81370272130425f88390c7a0f9a098c21307ba0c22085c417030a107a07aca35059e2a2a01ac10b159600d407a877311f624ac5ca813d155d042ea19827f001229fc5488aaf002617cc56680a114d60ca4564403581ea0f4c98d928d059e00d4566810b159609fc0098a90821703d498d928d07a60b3c01a8acd080e2a8201ac3590e52017416280a1077e2b2c50b82fb05f22a4405780350b52315207ac10b01ea04c40c08aaf1d1e0f4c98d840d030617cc1678133154216ec7658c2081eb042c5488acd002603d20c1c3d317724a320c0c131155e17cc6768acb28662b2492c8a7e8263042c00480f4821709fc07aca2306a62b2a072c7491309032606480db9522004c9e140c981b6281c3d180c881b7419c13f80730249032656681b71592004c54880c90c4618a462c85ed036214b453f859716c2298449e90c50c8e4a9a064cac900262a4445c8ba1285a190c07b8bf3204d031e1598ed4817312f42db40a795fa15a4053856a8167004430d858d21b6085c2b4856b0fda41da053c4fd0bd205bc59e403988c6116c230800d01ee190c3b783a90071027e1298d551b460772046caf50329018e9b4828480b3025c185405396ba1002009c7791b060234009806300b2014c0028a0b014e0fbc63180051416166c0db8a591592289c1068045001a021c2a28d2b1bee003c568846d0c6a19dc46388cb16fe2fdc2ab80c70c51022e0fe8f4d203a02bc83c4053814e018c6c180590b36022c2f68d4b001a021c2fa85f1002602342a280530efe) (ReplayFast.packedGroup 6 0x27cc47240a7814e02b207fc083002e007c38a876f0c9218ac5eb89b3009e021c12580570286028c1c280611fda027c0808ce709fa01940d8856b0b42169407f4101803e1c543b78649002e26cc05180830496050c030809f17ae0e147f686d50c56013c0438057037215a43c685a100ca06c407fc5db297e2e442a58c310755013e128824b009e09f488280110a423d2437f838d1365020e00f8715010602443b68c69025d02464d9814f072d020e00f871501060244059c9b301460e5a048c0910106007c3b682c7025e1ba421a85670b4a425c77a8b348123020c00f8f610166024458985e881231c5420486e3205a446c3b6864f01462392041c091010602ce28084f30dc9020e00f80911ec2020a048c5690ada1684121941c8107020c5dd90e912ee17a42b64083803e01843b686431b1217a4059401f802e007c1c4838b033a26cc780814f0146050c5eb80910166020c3d18b130bbe12440ef4083803e0e2c78083891366028c5eb8017033a02440598143029e020c2f484cb21ee1b92059c5690ada1684a0e4083802e007c1c5838913663c040a780a30286067404880650ede19245eb837f00ae041c00e80830dca1bac87b806104e60bfc77282270775020e26d8e6309e615b200fcf01003e005c05989b30c9e0e1c0418bc901221ba421c84d5226a041c30d4083816626cc1c3837b0562193c041801f010e0f4c00b805701fe1e8c6eb801d09221e5448f888f021204043c391e30dc61b9c3ab84b7087216dc3ad83310282081c34141018f46007400b8795124a2fdc48f888f124221144d982b10c9e0da49ed817d023a02bc209814505c60b9413281010dd21c740a98922820312dc08085b68213065c45685a5037503fe05989b3070e193c00f801700ca042437486e70e3a024437583fb003a208c07f410980ca02cc4d983870c9e020c00f808707a6005c02b843509aa041c00e81090ad602bc25b8087207a28dc3ad86011baa3f6a084c017003a01941b485a50362104c3ca81f1124a1dec5fb86eb0dc6051438e8923076e054a083c3fb07f2009a059c083003e0f4c00b812f032a2eec32481070dbe0e540a3815b0166368c26d85210211056e1cc8bbb0c92005c02b87a322361e2c00e84f1037247942b68413124202bc0a288452101051e0978bbb020e1b7c1ca814722361e2c2789018828f165c0978bbb020e1b7c1ca8083003e02cc6d183f9130a42fc2c54107977619240ca812f0106007c1e98017020e0fec1fc80110f461e7c084c06500ae042405792a7018a40f45b08a371bce1d6c69989f68213019402b80ad01be04242ed8d671e2904263088612820f04245dd812f002e124405992c319ce041c00881a1249232ec58993db06fa1b92083c29520ee2c9437240b3802e12440978083003e0f4c0328107028e165c5e480b2828f00740d881f118360512083c12f002e03140dc80ad0bc60684083889282132eec324801701220fec95040a7813e04342d28d390371027e2cb8c2481070b1c4d980171e0234a469589f3015a06840418091013e092c1be8fec813f1e6437290f7205902467608fac81071b7c3cc902d09e613c42b6401f802e00340278405003e0a543cc902d09a2434200fcf01009e00341e98017092210147d6801f0b9a174426c8bbb0372192402780170b8e06140f4401f801a0074780814700ca005c88293b7177636143248399006e1dfc6e9890d0b8624ac3ca81b10b2e2d842c593ed030a197200bc01f002e003404184af05a1020e040801781221e8c00b808301220fdc16685e3013e05ec0838ef1175e066c1cb829304462cb42ad409f87ee0b344968bed02de066c196829304462cb412b4017810602441fb801f059a093c2f1809f23ea029c0838bed033e05bc00b410782f60f42053c09107ee0b347788107175d027e6aa865104a62d8a041c09107ee0b343d18083014e08946aa931704a63b040b691a9175e35cc04f40a7803e0244166808313661e8c1fb876f03722cb45eb926515fa029c63f856d0b42024c82882231b46174a041c09107ee007c16681090ede056c0418103086e4062041c1632596020c21b916682c70e5c795855b19d616c20adc091003e0b343d183f7175e0c9c1ae8775014d042604883f7059a47d4084832d02a235b44d5816d033e005a084c0910f460fdc00f82cd020e1e0c778835d15fa056c63f810882b750dc0d18818820f076c10b8d6c8123021c00f82cd003a360c03280a102c61dbc0b9809114e6192c007815b279e041c0dc803d01be081477a81d90f1a0e541c8826f1f4907660b98d8300ca007c0b181d907820bd461f41d9803e05cc0ec4205803e0b343b785690ada02b42d082e90eea1e341bf83268373169412241079b06019400f85e102b6375c0b9809114e6003c16681630ede192c043801d279e152c7f7891f111e16ec0998107037208141ae939d018a169409542059b0601940508173003e0244539800f02b64f3c673825b003a021c1b48c7702a5056e00f82cd02c61dbc048864b14e6165c0818b610b1e45f478341538be6152c7f78925111a16dc2dd8bf712421ffc01e80010c4618840ad8df909c6201c30141018a96248a048cd8300ca058c0b99067003e0b343b780a10b42081417a805b0122194c0a984bb15ca0402048c3c10e1a092c13b82910121))) (q (q (ReplayFast.packedGroup 6 0x335201bc421003a021c02b8dd7006e00041598e1126e900de02b8f9508da120400a83e100ed00066eb8929003a015c28d884b082624845e687ff109e304416980010a1a3ddc2be873b0b29006600f8415010e1e8c00e801700ae1e1c5898b251e02028469d87a50dd212dc21c876f00320e4c099922d1252375c2e0888f123e306200cc2b1082a005c02b8389006e01ec0cb88ef02fa00647ca851a806f0ac402b80710d0e00ac28d81bb003205f2015c58b0b26167c29f401f80be020c38e801f1e0200ac01b812f1776050c0a781490db63b041c7804f073200746eb808d0bbe344c032408da23617a2027cf01006e06e401580a3177615a42d0805f029e020c0a48ec1003a005c324871d00ae36e41ab40378056007c4d9864f071a00dc3738435009e3d84779404f805626cc1c6864f006e1b9c21a84cf096e3c0402782c7026626fc043805f01061c742f487a3003a375c2de901f0f2100de00f802b13660e3401b8f6116261404375805f01061c7403281b10bd2343c259403793660b1c01580370ada159c0b589ae806f114c22d8c3e8057020c00f80e513660b1c01586d1072609d401b8b25011a115c22d871a811b15b42b38177135d00ae00f808301ca26cc780802b015202442b5856d011a1694059409188ae024403040b38b42013c032805f0362005c327871113660b1c041871d003e15842f485e31652133c95287d10a4e125c3a0801d0166035a054cf01003e020c072804f010e00ac4d982c70562193c210805f002e015c05790970b4a02a403281b1019e03cc12586dd00c2138422b87d1165203ec3a08005207a3c5207dc46d0e3a007402b854b00ca1dc43c88921123e343c6898c111072223c13391f90b0616ec319830501d2057c3a240f38c9e0e4c3738b63086a159a027c04f1639033e02f89b3058e28dc00f85a50152019400b903d00ad02a6152808d8f16339c12583928057007c04180e50c9e3c0402f8017011a05dc0bc80cf02e20e4c015878d0e22094436e80a908a6116c04d80d780ca06c438e8057003a18540d380270e861e441ab8d3509ae33e2054c01f010603944d9805f0fa2250c29385a1092e00443a08106811b007c04180e5011a10d436e8f610ad9023600f808301ca26cc163864f1e02017c00b80570dce013c043808d0b42169405487a301b21d1c03284970362243c07f83188153017c00b801f01060394327808d0b4a1c4478086e7009e26cc1c092a50e3a007430a8dd7015205f4059c1a917c902a62b081750fa2069c2938026811b007c04180e5128602342298c3e813702a4760405f8106007c00b8f010136017c059814301c902ce2cb894300ba193c229845b086a10cc13892a50b1e162c281878501f614a430d405f81363c04041801f00be018404f80b301ae03960978ce91775035e780809b00be01844d9864f08ae133c16387d1165211fc24689ee8167028c4d9864f099e4cc202fc09b1e02165c00f824b00be159c63f80b301231db4097843524f5017e00f85970136035c1e0824b00be0244795812f163a17a2048c01f0b2e026c06b83c10496017c7808383012217a206bc24b071e0e4c3b6812f24f62c7421c81188137165c041801f002e015c36680d70da21b3c633876f1a522eec1c9809b00c22c4c79f806501ca03cc3e8856b091a02bc81e8ee481e7165c219858b0b8a178a072c5970ace10cc2c580e50f4d026e02d8f610545020e00f80170e2a020c125825101361db409780f30b2e040406b80611286114c22d84330b1e162c0d18c8313dd035e28080d682031b8457d84cf12860182079c08301360e0409782c70eda007c38a804f049603cc3708afb1652133c21c8061128616842d282bf00ca06c4043801700ae176c4d380ffa97e2e442a5830d029903ce041809b071a0e04097876d003e1c540278251002e03cc0138101086604243d1828d162618542b680ff02e21c440d34109813604bc0808433010603cc163876d003e1c541258017021215b42b385a10b4a125c84b805d0b221c6a084c09b025e0404219808301e60b1c3b6801f0e2a013c1258017014e168424b8591292d041e30a81a68203026c09780830dae243c00b90d7218d03fe2d282a481e7020c36b809b025e007c38a804f01e61e8c382870b0c2a03fc302852b08a60aba07fc48b218d03ce04186d70dd6026c09782c70eda007c38a804f002e015c03289771b7a1f443d0848b003a03dc0b4851c814f159c4bf850109e61b8204dc01f0e2a020c12589b30ede2f5c07f83910136029c2c4856703a241446d1801f0e2a1dbc3248017013626cc0dc80830496029c0e881e9092a15a49538cbb17ae159c82884f701fe1b7c02782510f4618540de852b034e009a053c01f0e2a26cc04d81b901fe020c00b876f0c921b7c315804f010e015c2cb85a1014e02843d1801d0b9e212c7cb847712422494159883917ee152c25340a7803e1c544d980ff014e040405640a78b2e01940d8801f0e2a020c0278087002e26cc04d81b901be04340d187a1003a005c02b80f51831026e00f80ff07220e6438a89b30106013c0438251049605ec673806100ca029c0138107015a027c06f80f30c2e06c43d0801d01361dfa083c083003e092c67380ff13660402053c01f0e2a020c1258ce701fe0e440bd80611366005c03e80a70203) (ReplayFast.packedGroup 6 0x20c00d800100521e3c6eb808706d21dc401b40838142005423b40678106248448f884f18222e84042808d00ce306c00089930dd6005c02b83e10036005451e81450302284c459938d1661019e00b80831242213c6088085011a00044c9801504fe0724033408d8026005c02b83e10f1e006c00a8415152224a406e81cf146a4acc000801512ba105400d8017286625ca042c8230107005400b801b000206c443a404f957a09fc504401b80360054863401b8036013c04180648037006c00a84a500ca004c954408380361294033c01520cd013e009801b143629dc00a80130d362a4200dc04f0036191422d806704fe3912033c597009e116c2b589430c8a34a484b404fa186013c09785970002019c95385690106016c0bd8eea8107019c953809f00c24ddc03393ed002e0a7a033c04f025e165c00a801716c2163c0568525018a0724249404f8b2e005486180a325960c4c47a4015809e1bac0338641002a385c22d8bba80f719043e78d3f099a0882033c04f00ce000400b805706d21dc44c98065005219cc04387a3003a17cc03d8037279d013e027801500ce0d42027c04f0f4600040278029010e01ec0338015002e015c1b48771003a375c61f8185000a4f3ca5c80378a9600da027c079010e005461f890b065e01ec03281b100ce155400b805706d2176c9e7877b211e152c489890d10ca323c422886f297216ec1598b7910720ec45ce804f17b101fe27a894080f700540338017187e242c27a836080cf02843d38017002a043c02280a100ca0b1c006808700ce01ec000801700ae06c40c8807f0dde12b4551407f8322423c0a588a50a96066403e406781420004006808700ca005c00a810f00ae07947058993211e2294033807d0d42064203ec9f50622287203dc5410ede1c84038c597013e15ac233843304e100ae310869d0c45005600a801300ca1e8c00a801300ca005c02b801d0002003c0508415010e15141b4877107c21e4c4908bcd06a617cc01b8a131dae03542ff4015802a2a5450d89eb01aa368200ac015003f1e8c032401594361054043801700ae005451a8a950d5a29dca1989ff1c1612a4545401580022a4c00b805705b2005437a933f211900561d8801700ae0acc19c800112922a3c3208c1b1a6e245448c81e703de08ac47387c70cce31d420f84170dd606d41ee800f152a071c3b1400180020194009801f002a00ac5778a908057005400f800100ca004c54a8d2b1a91005600f800100ca004c00a802b152a15c44a48415010e005c02b8369146a0acc60d83b1066240f4489890d122e246469b884f119221bc5fb87c700e22a44098807b00fa0f4c03f85ed0be21e8435786b50e3a21f44048299010602143b285510b0219dc349842c810b20e42df81c508621aea041c84f06620acc2a98097107219c4850407f80fe154c147407f8662020c03f8c71036e14e4299831e80ff01fc0604083836a18943b0841e80ff1f9c24c868c80fb28d419883710eba01646d380c10fd203ba03dc1f707be27ea038c1e70e824cfc4ef8a8e809f057404c81c508621aec35c880b0fce0a6406083df1b4d00ae00080650026007c4a48415010e005c02b8369125206c4545802b146a0acc60d83b1066240f4489890d1a6e213c41c886f1cde07142dd85b701321df414c402b803e00040328013082a24a40d8801700ae2a2c69989ff002a021c1638d1d06be013c1cc83bd0efe244c4868c1110de16dc25b802b018624ec79f8f2701b24aca027c01f000201940098415125206c400b8057151634cc4ff835f1a3a0b1c17d80c30057193c694401580020194009801f1292105404386b3002e015c1b4801d1d22422460c8921123e30445d0888f0efe306c1cc83b3076a28d416380151252347454585bb0b6e11f409984e713fe0e4483b860306be1014403888305f605fc061813b084203a4262850b0b05005600080650026007c20a801700ae00747488c19123e2e8460d8a350efe0e64695801f082a091c1014001803e105400a87a3003a005c02b8f01000202840278071124201ec5dd802b082a0284427801d002e015c1b4877108ee021c01b90b70a8a4d34747407b909e021c315864908ee0acc41c854523ce3a3a038c84b0f2219244b1871d00e22eea027c7710032007c20a85f3010d00ae2468802802b1e8c0158015003e10544948087002e015c1b48771003a00de15983311832230c4c58cd51242247c18281cb108a223c2dd85b7013a061c21886bb10160a64066813a8057005400f84151252028404386b3002e015c1b48a35146e29043d1801d031e395403b88f1185a247c492833301d2108c4478bf7111100663d18316802b007c20a80f880033c045928b1300f61c1400f8083025e000400c807f006d0006041812f08420ac400f84150f46005c3828b2501421b3c368802b0f4a0004027848d1612131c3024001802e007c20a80a10f46020c09784210e3a0ac4043801d1e022c94589807b0e0a375c000808512423044401846d0902360400a402b856201f429485270e8600ac00040839e022c94589876f00f71db40f140198e0a3c0400f801904a22eec01bc7a30142105400b80370ede0ac40278071891a3e52027c087003a17cc02b884b12422f341a9804f00bf393c547404f979a0d4c04385451072510c69083310ce2)) (q (ReplayFast.packedGroup 6 0x168468e822f136627cc03a808500f2178a042c00121e23fb203ac00100d2015c15d8033132e006c2eb87a3010e007429a86071052289a01cc033003600e404281b31a3a49940388b9b27e601d2042c0390f460074019801b17e2015c020851308f21ab4096403980721e9a020c01d000225bc4cb804080bf334c0424041a386021201cc0650066006c0008069001a021c020835b00721eec736867903623dfc2a582cb1175010602f87770b2e00cc00d808b0082190c0fe81ff0cca09542e5408b80ca06c40008069284a0e8448b8d0717ee06dc015840080bf01940068087000200cc00d805f0b2e06c437d94251226245c6088bf70056248c5648cc31505017e00680330036000402f84ed01a6022c64c82f900721db46d6871102ae026c4bb80a68117034c006800123f60bc41e789b3205209b40ee807480bf0bf402f830080675204019405fa3f611a2019c35f1e4e00cc3d1805e81032a446f28cc880bf006c032801301222a42019c00100d20074019943304fe09ec04385f300be00cc13f94331dc6000400d801d006650cc13f8643008209ec0028081010e17cc251892517ee247c4478921109e2f341af8cd7011616dc9a784b7246e002a040ce7f0d5a39f201ec087125200f202fce2700c900f600e85f300020014251892118224acca01868919e900ce00d926518160004034801d006601940d88dc91b5500ce000896f00ae006c6058069003a0d7c019800523ca00244908925010e24a46eb8bcd109e2fdc423805f0a9a335c4788ca90c464d3c06f80af0352169c095401b803600f432082f71fa500f600d8c0b050e006e01e877100360062035c6c50f8a1b0a00dc01b143a00f4552800100d21e3c1ed806b058a02945008081225a375c431892b189a2cb400740a58036029450e406b803600f450e806b14020296a1981a480d72a94000806900ae0ce41ed82ab0f1e44b4410886710c6021c427892b00521f2c5868649040e2e3a01ec01b000201a40328013007a01ac54581b129020e845008aa5094e23043e3826a80d701ac605835b173608e43d3406b98160156032899700ae0004034869f0d4a2e345d6404d80ca004c0008069255e186201ed4331c1650cc0328013003600040348a8b1402242c197835b0e06015a00dc00100d201340358087003601940098a9507422eb448b891917ee1f1c7bf8a7728664e8200dc571009a00f405280550b561e8c00d40a58ae2013401e806b1252021c1f1800100d2029454a84ab00ae038c1ad82c5064a22ec5e68712814b013401e806b010e000403480a513fe1e8c00e84ff14350296052803d0166011405440b380d6021c01e83e30ee2281466d8367003102a603580870ae2013401e89290ee200641f185710a1e0d9c09483590af101563bb87a300a902962b8804d007a0004034806b010e0f8c451802b117622e44608bcd1822223c3e38ca92346317c05780a50d1611340c98a18814b0ff460a8546807b01ac04387a3003a01342b88001007a25bc1f1806900ee11b44948057108e18ac5788802807b1e8c1628b2d003a50cc1af800100d6021c0078fef007a248406f8c1116d62ebc6c0821d043e4774201899b08da3f540cb8127134e030a035c00d0f4e0004026806b286600a45d88c3e80d70134006801d07c615c400080690f4e02046d8806b1242304470f408185ae00a2035c92517ee247c42c89211822213c5e68571009a003400e85b307c600040348057248a004c5da854310223f3480187eb00ca211c0748235005218ac2088a0480ab00741f18571000201a43b8832f06be0d6c02b896f1b620aec18e8921124a249c18280b701ce03ac5e6884f18222fdc3e38543105610044fa8161108e400c1f68911085e0e742af404d809a0034000948101021924578876f1b5a12bc26c8ef90305013600094810ae201a4043804d014a015c05481e500d6019473687bb1efe22ec4608c110f8e015403e40a9814a015c00094810ae201a405487a3003a3014490884f0242021c0528057000201a4602892118220c44a408b5c8153029402b800100d252042b880651cda265ca128b8d0d4902960268649290215c416283250b950136a4080a90ee2029418280870a960f8c2b8800100d2015c0738a09095602cc032804d13ae3972026c64103f61dbc0268dad05e6116c61c40b385760e84377813d0f01029605280a9858a3f4c3fb40a5810e3f644558d65000201a402b89971935028e000833680cf019c79240378146288c53f86a7006d028e0518aa50f462d3a051c0a3150610040068087036e23ca051c00d010e17bc00080690f4601941d08d0b0fa627f2050ced3003d02460098c42810b0004034805705763ff41f584b92571019e39392d6807300042cb80670c8603dc01c876f128615ac33581d705da24cc05240678f462e6c0d5807106c24fcc4f9404f880200040348ed3211e424c377804e8037168406a401783aa06fa00ac01900c9000600a8f85002a1dc40008317006e006c00a8d170ee2000418b800d010e019c3d180652082006c0d8801700ae12a42008d0b0d2a0212046c5a10a31021600d8015143204944fa40678ee2000418b80670107004c00f4067802a1dc40008317116a00de0648aba8003006c00a800100ce005c02b83e100ca02840148c510e2e005c02b806700ca) (ReplayFast.packedGroup 6 0x219402a80230086252a002c01b000201a4023800f000a00746dc4005803a417c00c80050caa165c00e85710012006c32084c9182e12340138065053e15dc0c5899b0aca339c2f08787074a299a013c00100d2002402b833107360f5400d8c851da61c0c4fd884d10ca40f469b8e9d080206bc488903703860a040fa824d10261fc41dc4005800a006600d801d1466284c00d8b6c802b002402b800100d20f5400d92df052d001600d80010012321402b806907360cc400c80051442005417180af004d00560048057000201a43b88841108a24ac58b89130f6e509c00a40278b2e0074004801b0002184c04f856b180e119a002c01d0012015c000800500d1006600e800900ae00040348019000b00142008071036e02bc3f140198012015c198800100d20f543b88e2b10ce2194431884f1da624ac03287b70031008e0048057003622cc000806907aa32143b892df0efe38646b389fb11ee40f44898305012e06d45108845007615440f6401d8036002402b8033002601fc000806907aa1e8c032805524c2001403983410081004e019800f803e002402b800100d20f5400d8013152a28d41a08a1a8013006c0008069008e020c0048023004e003c54883c31db9003e004800f0a22003c0138023003600040348a3d01920e6c48e8a07036e0d1c1418bd525f5003e0118001003a003c946891d003600048e98867108a011482f898325f5003e3d38009079201140378597003600a4015800f1db2007404385f3003a000403482191c5a3132015c5970c922cb40c4848d0b320c842c740298036000401488691f1a110c29840278046006c0008ac9152a009c966801c804f00240008323226a2d843d1848f091a041403280270196153c8a14023916a006c01a866f0046000403292df0efe24643e3891d0a8e1a249ab40238012006c57280451306419a004c02b0046002401b800500722a2c6f2803d12ce29da01eca910012342c04340398056008c00d800100d200e406d80468073004c032802b0046002401b8005007200f43d1801d1bae38d201ec41d006d00e600980650056008c0048087006e0014000806900961dc41f180191bfa36c4344818c806f00ac000806900460024043892900960ad43b88037003a375c0298db1007a248449280f510722fdc182862d0bfa248a01bc02b0046020c00d800107ca5252011c02b006e2a2c1f1804f0baa012c01c804b000201a4011801c809f013c043800d0065014ea668a8a809f00ac4b385b300960004034804f152a37944ff839b036e188ca5a88c0809f259c015805f00ca16cc494800100d2012c15a801b0f4600746eb82ad078a32cc1ed836712621e5403b904d09321ec2025c02b003628d401bc013006d00f600080691542281c94694a48073000403487a304920192015c91d005500de03280358f4600ca015c01b006a2904509802b128d00d601a83e3006e0004034801d1b6238b410c4037803601140158037011a431a01ac0450056006c00080690ee22a8451b8a01143a2a94033839b062e38f401b8867011a21144978a9e805700cc00d800100d20034043802b12ce07943d180650bb606c492894bf121a152c4378efd000201a400d925112321f1c96f8035142638f44fb40358036000496f806924a224643e38547122e2fdc489884518ee0ad469b805316f23b240f983d7035900ae48e87a300560034000864901261d0459681e10cfe018c2ec402b801a006c000806900ca176c96f81b1187e00ac32a88b91182013c76987c71c7a284a019c0a3003700e41af8f270036012c00480870066003c01c8005000201a43b88c0b010224a400980650f46007401e8dd70f2200d41ed8b97067e195471a8921123e38ec29c830514f22f3444b8ae919620b04161832a8097012c01c404d801a021a01cc01b20ce00e4026835b1216129403a404d808a00e402a81c1094901067c28a208073006c8634033803600040348033007201f40428041152227fc54a92af1436498ca0a4041803600e40048087010a0104019807d009a01e42a2800100d2015c15d87a3003a25bc2f9884704c61e543a78921124a2f344278bf70ab22dc42ab87cb07d607dc24c8059022610a42c08a06810b00cc03e899680830004034807d00ae0aec00d8039001200cc020809106760212020c0330072006c004807d009a06cc3d18dd70081021600d8033007200240008069010e01f402b82bb0122022c04240918a6e281a045c057000201a41ea85450576417c0458867117602443a78a75144d02468968c591431022e42788390c5a4ff2042c0390066006c004807d009a015c043877113fe2a549af81b70bba0062026c065009a004c615407d80fa000400d803900663a7c04287a300ca004ca1289ff152a4d7c7ad40858012021c00e85f3000201a404284a3124224945e68bf700563392042ca9526be2e5a03ec35b003600e4004803300ea499403cc001069501d60328cdd00bf004c0008069175a245c5fb89ff036e06c43114039807216845fe801b007200cc0228075011a01e4019899700ea006c00087a3003a25bc02f91e480f300040328079001a021c03e8913284901f602b800100d2213c60887ad194e01f203cc1b1008101d601c8d5900ea00e46ac801b24c901d601980390b4201d46d68d4b08fe046c5b740758072)))) (q (q (ReplayFast.packedGroup 6 0x13406083630cde151432a82d916fe223c2ab82e700fa23ec4828907162e22045fb87c708de021c52c80f10112293c47f8cd70c42032c6ed40878a8a2dfc2ac855716e2223c04383d50576327c07d80591122040421381cb01fe035a080c12d154a1efc080408794ca29bc2f784991efe1f7404340df8012006c026878f01822a4c526833d0ee623ec58b810301be041e06092a881bf00240608a4d0c820d3c5318c9f1936081c06f8df10b261a1c3a6898481ff0aec72588d1111e216414d889101fe0e740828139026e1cbc1b6830f0de21b1a082c5bf0d820de2081c33d0ee6241c3e3890517ee23ec44088fd111e2f1c4a489d315160a6c2f785fb1fd23f6406787c30c4216dc074850709820c3c36986f70d6a02e48308c7d0466203415087d9073a04ea043c3111fd23f6406780e9010d04062a28a6f025a2a9415d811709a63e22042c2c3010a0b0425e84c10d52009207fc2bb01b224441ba8139042903ee0da839f0831037644785450b6e03e426080dd101503e62a28b7f111e156414c8c5e81ef4fac97240f58e0a1b8c37088f9245200b2079c7eb1e22180a076c54525c903ae260804881cf19046ec8355023e002c02e860881cb1fc434683dd01d9038e19e8c9e81c302740c386c68183038400d80c103ca0152060c0c101c3006c04980e103ca257a070c1e51621011e3828643008d02c605880e10229037615b828481b704dc1ec40d987ae3a1206bc6f90c7d026604c862881ab0b3403240d38c46188424c85390131025e04b8030819f06d461040cd898212fc02440cb8fba0202064c2c7027e3b046134077809a01dc29085231b2d03163b485be818717d435a40b987ba084a053c20b014d02de12887490dc5029e07580e90091028623587328123192c246843e811718d4a73405b90de2102029c6ad0081010e2ce80fd014e1d540a8875302461e8200ec01d00a900d62a285b718be1304228815d0f69009e02182fa803b02e4045801d01420c5c3758053006a009c02d864118450196048806480b7190402686671fa6032c0eb845b08b2080402d807916f9009e01c80a1062e014c01a80b9004e022c00e8641009a1bac06081e51c2e00a433384410a8a079c2ab88a110922e8c1cc839b0f1a02dc18d40c18066010435680368173022c00e86eb006e02e46d68e170082115404640b981163f4c00e40b78cce199447c84fd0f1601e402d816f0402075c1ca40a589c2029473340b387320ec43c6803480ff01fc2ab400f801e0efc17d82f929b2026a054c695006d029e726858d0bee0962052c23122360e3a051c695003d02863c78008813f1bcc378860281371e6483b8016813306d40d7873e812f0d14020408b8caa022a049c6a316910246091874b064608a2046c6ad0065022e01d80370dda007203fcc0919b501961918edf0f4242a4144801080a700ec3778036806300c403280271bb201340488053146e152c3b988fd0116394c4484053806211dc0468a3300ca009c6ec804d2326121c729807f11fa22442a28a3516ee1d344db89a700a62e42048c0271bb22e24018847700ca01340458e531122152c2888a36811711dc0468a33004e376402686490e82464c03f867f146e23ec2368cee8103141c2a5847b10fe1fe40768ebf0b7500c623b808d1466009c6ec866f009a079451a854522761dcc47e88fb120a2dfc4408bf70aae02443108081006228dc7f481170fba141c0454081809a11dc013808d1466079451a8dd90ee624145fb80910a8a23f45bf855709d2223c89d865500ca28bc2428a3f1c960a6c04085ba812301340468a3308ee079451a8545004e37643b988fd16fe155c2208de70062074c2ce8b90811b3b3c520408b804e44ec51b8de7045a304c3f5808788f602fc3f7887e80cb019423b82b11fa50216468888f0ed21d9c364836f0b7d020e31e863b16fe223c6548cb100e2317c040c099004901fe3b9802680fb2bb401c8339008101ee2f783e880f316cc2f240778b66137a03ac5b302a901ce0108464801b003416740718a8a02e2037c6f108950096012873680d3190c2084067a24200aa032d1b1004d018ea27803a80bf376402040578c8a191c0814055806e007c34a804080a74fb458f400180020d32027c0010855012e000844480930004024404780020592021c00106c901060008a28807f00044b2403d800216b201dc00115a500e60008a5a806f000456c403580022b7a019c001150900ae0008aa68053000454b40278002290a011c0011419007e0008aca803b0004560401b800215ca00ccbed29b20b2200ac0010f55004e000896514e22b4c09c8135061d003e1df87cc801300043d4400585763cd2000c03300260014004801b000201a400680870482003c00c80150caa07943208d3f0f46390c032845b25be01ec375908f10ca22e430e8f7f004e28da00ac01b000a00040348009001a090402b88b3003a28ec5098015003d007600d8005000201a4004800d0482015c45983d5010e32141cd801d0dfa244420b8a1d08f2288449a82a9054e152c3d180650ac600fc8bd8c8f0c660fca00ec00100d202844324019801e006c002800100d200240068241147a4bc45118e2b01925302007c01b000a00040348009001a090404380130aaa015c33787a300ca498433c92df03623b4c2a594411a16) (q (ReplayFast.packedGroup 6 0x14e4768402596fe03e4758875e80431514159800d007e20e441d876b29563a3445888bb170e359423784991d6215640108571004e202432b84bd1f2500862a28559007e00ac0278f7f0d3200d200bc6d3004d002e002800900620d243b988fd16fe009400d804d004215142ab8441008e0024002803106921dcc47e804d004215140168025007a1a44002800900620d243b9890517ee0134010802511fa00b42a2803d0932002c181913b016a11bc5bf8fe717a64aec5638a07002e392c448863d0d761abc13c8985009500f635e8ac880170014004803106921dcc47e8b7f009a00842a285570882009400d8655008e1dcc47e913b016a24145fb88fb11022c5c01e8691158e002c52a403d94b2002c568402d800a002401883490ee6241c3e3890517ee23f45e98b7f004a006c026878f05621da415982b5056e041c07b913b1fce2dc423782dd0aae1104022809100ae126401e8279054e105c1e98691158e281c00b802d01fa19d42e4405780362f5c568404580120014018804d069200943b988fd120a2fdc083846f16fe2dc47f382b50d6603742f685ef008a015c3488a0700962a8202bc5ed0d66282c096804b80863bba022c025000a002401881070566011452c4025804a00242888303009a001401883490ee623f45bf80210a8a24145fb88fb1102223c3378058805f006c00281f8804f1fcc35a80ef018d0096004804d000a00c41a4877311fa2dfc0108b7101da15144828bf71206239c00d8655227611bc05a85570882009c0178a5914ae12640228e4b112218f436986b90d6a027c15387250d521d8c29c8024808b0024026800500620d243b9890517ee126447e8b7f0a8a155c89d80b508de2dc407689070f8e240c47388d1111e1e3c1588767190a0ad415b849f01ba00f41538725083e105c30f83d30ec602943798072807b1c8c0369030805f44ec05a877311fa24145fb88fb11022c5c32a800b2879009e00d8641000a00243828741271600b2005c2b308de2dfc7f38b710a8a392c14d88910da61aec03d87f3101603bc74d8ed5001603e200cc01b0c82001400480c10e822fa407a4011836e02c44f386bb0da61abc00585330c4d003e1a2805e801b02f41d78ee0800b00340048005001e010416280650152007a007c01b001e01a4008401388820bba008c00d0022007c004804d001e0c6c01c80c10052151400c803a8023006c00480110e0a00ba008c00d0012006c01b800f009600e402680c1005200142a28077113222845bf88cf162e215c43787c7117201f4020846f06360f5407d803b003a00fc488839d002218f40828c9b06da004c0704011807e01ac38e8be90119003e006800f0035002e2f880c2800b00140068054800b0024002800d018200a4026801b0082151401b808d0c8200a4027811f0c1201740058023007a011403f84411ecd001600d801100d2001200cc08b00810016006803b00120134015801b00220c6c0258655018200a42a28039009e00dc03e8041000a18ec31e86ad0106213445c8c9f193612640534005a56a001441d94ab0e56108c0748bf71ca213a4104802480230034007c041006e0d3c051400d803600441628bd700c2009c004801b002200640068061058a013447e8b7f001e15142ac8557015e11040438d510c8a015c056819f00ea0f1c0b782ff0cbe1e3200cc0610032009e00882c500361dcc197902b06aa373c81a4019818200240268011060601843c789d3001e005c47e8b7f0ab224145fb82d908de443c4828bf711f622042f78fd9019e304c08b90ca802f24145fb88fb110223f44478b7f154211bc013400f81820184575400d858a002406083bf07ee00344968bed0032003c10d801705260b54196406180220b141818009003601343c780c10cde01944e9802100c21dcc073809280c323f447d890511022fdc5bf888f00b311bc03380278aae15642f78fe91fb23b4460987dd093a0202010c0c10155004600d802100d2002402680590a8a006c01087050c860b641b483bf058e02dc064813f15da322476080110ee607f462a86e109aa132c47e8095015e12dc030888f004e056408880bf0fce201c7c940598182002400d80210e0a2bac017c6430e821b8c25a90f880430b9c01080890012013406f88fd11f624144838b1717ee1f1c2a28b7f0ab2155c5b8802f15a2295c0318a6d04ba2b1c2378499193e0aec02c84270b0100be2a28b7f16e2024419e8101159229ac97880e301f603fa010c089001202142b8804d01be151400d83bf058e15fc5768c55015e3f2c164802701360254088876f026618ac3b9890517ee23ec58b854518aa008447e846f005e024652c869114a900be01785af15a100be447829b0b7616fc44885f1098200bc36986af0fe602e406884ee8113021406f801b00ee2dfc1b14077869e002402685450aae11047e98dad012201dc38784f305d61e32043c2c91b821522042c0cb0112002402680df0036195416c82e70a8a23f45bf855716e224145fb88fb1102021c52b8a59149203c45278a550c6a225c04287eb0fba028404f4087920a2fdc47e89070f8e23ec4408b17067a021c06b88fd0a8a040644b82bb1b65032e04480df001201341df82c715da44ec3b980af11fa3f2c447809b0266032a06bc69115a1032e3e18d168113002400d80df069e) (ReplayFast.packedGroup 5 0x1264357868d05521fd407985ef0771000e0088009000a00c402680c1001600a42a28039056600040068037007e0da40018ee1017602d4003884d10ca229445c846f0932004c02882a9063e105c1ee80b90d5e202444287f5027600ac2b8801901de007c850820d008100ae028804d09321acc01c8545007e00ac0278f7f1da220ac0198485003e2f6c23a81eb098a2e8c02d85b88027002c004804d018200a424c846f000a00c42a282b3001a006c32a80570ae2006400f81310d5e1fd402c80ef04224282003c009009a030400580290a8a006c002803116fe2f4c2ab80131745000e00880050002002c01c80370096213443288a51172002c004804d018200a424c846f000a00c41d685450566003401f801b0caa0174001800700ae15c400c8045003e14e42c086290816401a02ec00b00120304014801b000a00c41d680591d622284424882f103d01660058009009a0304014849908de006c00280310a8a0acc006865500ae006400f8195026210840244057893211bc2a2803f0056013c6998fd91efe3b4407980d301ca14e409883090cae082c46686b08097006c00480050062002c00887050166013406080290a8a2dfc2ab84410036190c3828005001201340608953011e0a742798cd11ec201e2008c009000a00c402680c1001600a42a28039056600040068037007e00ec008831b07360f547708e73016a011c426886511721bf406c841709321abc34682a90fea03cc2f780ef1d35011e1cd854516fe216444780db06e608dc11f823d0bd617c438f4011801600240028031009a03040148039000200dc00d83690021011600182b30cae0c7c3f980b90d6a06dc077820f060d00b61878027005a14e42238e81007b2f34407402d8cae19ec35a880d0e4a04ec36188d70b7d009e01d801d007e1aec024865b054e1c9429c8762802f15145bf85590aae3ac4447803d1d0201ca008c03b0a8a0acc006803f0caa004477080bb016a005c31d863d0d761b4c405802d109a22e423784990532009c2b88020805b0acc01f8bd3007a00964e58040804300fc015804f0f86009445888a511722f3403d40178566151401d80111dc202d400e803f106a20e43b5802111aa219c45d884908de12645d1826104be07ac1ee80eb0d8d00462a282b3001a00fc1d680210c7618f40168571007a1ff44268865117211bc24c8011002e3ac444c88a110de212440f80450a7212f431485bf0816027418540458cae19b405c86b5102e0c2410581f4807b15145bf888f1d62156435d830f10163e4a016c5450566003401f802b009e00b42378d250bf500b61598545004a213445288b90abe))) (q (q (ReplayFast.packedGroup 4 0x304004804d000a00c40058029006e00041b4801b000e238c45c846f093219540018019004a00ec00e8545007e18f400888370386426200bc0c1001201340028031001600a401b800106d2006c00388e3117211bc24c8655000600640128545002e02d404b8ee0802f00ec013863b002d00963b382b9056e005a00cc04d007600740da80ed017a1fac44c88a1009e233c0b385110b6a36bc00f4017807600742a2803f0059004e223803c800f19540148003009a15145bf8559000e0aa400b82db0026042c74a846e80270adc1b4803b009a00fc06e85f10025005e5e98024802701342a28b7f0ab23ac446883690076007401f876705be03743f085ed04662064024871d09821b0a003c04d0a8a2dfc2ac855701da234444783f7059a0da401d801d007e005c00385f500e2014c01a40078c7a0134006823104760e5c39e8bb28007013401d801d007e0e641d783ad17da24b40998231000622e4237800706d2013401d801d0a8a00fc00886350c7618f400f80d50041004641a88d5001b1b140e686c8800f151415c82b705ba0c3c2ac8de30189000e1b4804d111e234400b8c5f0c7a17b4a0586c48003002c01b8009009a03040148545007e0014018803900020acc008800306360e6c1ea8ee1000e39cc42688651172326c37e80d9082e) (ReplayFast.packedGroup 3 0xdc2a2803f000e219445c84990032003c77080d9002202ec0e380d30c7a08fc01180990bda013c0068511119e010c0378032802312641cd82b50a8a00fc77080d9016a1cf40e3871f0092004c04c4007856a01342a2803f16fe223c46880ed1d62011c1eb873d1b5e16dc00f8511009d000e004804d001600ec00e80c10052000418180370a8a006c32a800500621e3c1b48003000e219445c846f0932006400780110552105c036828b0466005c77080b5004a18f41b4804d007600742a2803f004a18d431d801f0dee0354406813b0041009628486c4802f1d9c36288d311b22f34a778268801f003c0184011802e)) (q (ReplayFast.packedGroup 2 0xad41cd800700020aa411b800d10ca22e400784991dc2036435a80b500221b4c0f5917705c10046026803b003a18ec26085090d91003611b82a907360ad401f8b7f10b223443f08eb106e607ac1eb80cd0d8d001e23780db10ae22da000c009000a00c4005800306360e6c15a803b003a013406080290002) (ReplayFast.packedGroup 1 0x540058001005e0152000c009009a03040058029006e151401f80050062007401d80030636)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3436,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z892 u84 84),Z4022,(R Z892 u84 84),(R Z892 u84 84)⟩,(R Z1581 u96 96),Z2394⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3653,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),Z4108,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1775,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z513,Z3861,Z513,Z513⟩,(R Z1321 u122 122),(R u70 Z1951 70),Z2768⟩,⟨⟨(R u7 Z688 7),Z3949,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1459,(R (R Z2195 u44 44) u59 59),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3508,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z945 u84 84),(R Z4041 u84 84),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1640,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3715,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u32 Z1165 32),Z4126,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u52 Z1811 52),(R u52 Z2660 52)⟩,⟨⟨Z561,Z3883,Z561,Z561⟩,Z1362,(R u71 Z1999 71),Z2808⟩,⟨⟨(R u71 Z729 71),Z3969,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1485 32),Z2263,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3563,Z161,Z161⟩,⟨(R Z1027 u5 5),(R Z4059 u120 120),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,(R u121 Z2516 121)⟩,⟨⟨Z443,Z3764,Z443,Z443⟩,⟨(R u57 Z1234 57),Z4150,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1869,Z2719⟩,⟨⟨Z610,Z3911,Z610,Z610⟩,Z1384,(R (R Z2063 u112 112) u120 120),Z2843⟩,⟨⟨(R u1 Z795 1),Z3985,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R Z2302 u61 61),Z3333⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3613,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z4078,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1733,Z2577⟩,⟨⟨Z477,Z3825,Z477,Z477⟩,⟨(R Z1291 u58 58),Z4166,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z644 6),(R Z3931 u120 120),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1422 u84 84) u96 96),Z2154,(R u52 Z2878 52)⟩,⟨⟨(R u65 Z835 65),Z4005,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1541 32),Z2374,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3443,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z4027,Z900,Z900⟩,(R u32 Z1589 32),Z2420⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3666,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),Z4112,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1783,(R u52 Z2648 52)⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,(R Z1344 u59 59),(R u7 Z1967 7),Z2786⟩,⟨⟨(R u7 Z700 7),Z3955,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1466,Z2214,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3517,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z963,(R Z4045 u84 84),Z963,Z963⟩,(R u1 Z1650 1),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z408 65),Z3722,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u32 Z1178 32),Z4130,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1836,(R u52 Z2664 52)⟩,⟨⟨Z575,Z3895,Z575,Z575⟩,(R Z1372 u123 123),(R u71 Z2004 71),Z2812⟩,⟨⟨Z739,Z3973,Z739,Z739⟩,Z1490,(R Z2270 u112 112),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3570,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z4063,Z1037,Z1037⟩,Z1701,(R u121 Z2525 121)⟩,⟨⟨Z454,Z3787,Z454,Z454⟩,⟨(R u121 Z1251 121),(R Z4154 u120 120),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1880,(R Z2725 u61 61)⟩,⟨⟨Z618,Z3917,Z618,Z618⟩,(R u32 Z1388 32),(R u57 Z2074 57),Z2847⟩,⟨⟨(R u1 Z806 1),Z3991,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1528 u96 96),Z2317,Z3341⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3617,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1079,Z4083,Z1079,Z1079⟩,Z1744,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z490,Z3830,Z490,Z490⟩,(R Z1295 u58 58),(R u6 Z1918 6),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3935,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R (R Z2166 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z847,Z4009,Z847,Z847⟩,Z1546,(R Z2379 u112 112),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3486,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z4031,Z913,Z913⟩,(R u32 Z1599 32),Z2425⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3674,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),Z4117,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1794,(R u52 Z2652 52)⟩,⟨⟨Z527,Z3875,Z527,Z527⟩,(R Z1348 u59 59),(R u7 Z1976 7),Z2797⟩,⟨⟨(R u7 Z706 7),Z3959,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),(R Z2221 u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3524,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1004,Z4049,Z1004,Z1004⟩,(R u1 Z1659 1),(R u57 Z2496 57)⟩,⟨⟨Z424,Z3737,Z424,Z424⟩,⟨Z1216,Z4135,Z1216,Z1216⟩,(R Z1849 u116 116),(R u52 Z2671 52)⟩,⟨⟨Z579,Z3903,Z579,Z579⟩,(R u32 Z1376 32),(R u48 Z2016 48),Z2817⟩,⟨⟨(R u32 Z751 32),Z3977,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1494 32),(R Z2275 u112 112),Z3319⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3577,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1045,Z4068,Z1045,Z1045⟩,Z1716,(R u121 Z2532 121)⟩,⟨⟨Z463,Z3803,Z463,Z463⟩,⟨(R u121 Z1258 121),(R Z4158 u120 120),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1886,Z2730⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1392 32),(R u57 Z2081 57),(R Z2854 u120 120)⟩,⟨⟨Z814,Z3995,Z814,Z814⟩,(R Z1533 u96 96),(R (R Z2327 u105 105) u125 125),Z3373⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3632,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4087,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,(R u52 Z2598 52)⟩,⟨⟨Z500,Z3837,Z500,Z500⟩,Z1301,(R u70 Z1938 70),Z2756⟩,⟨⟨(R u70 Z670 70),Z3940,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1449,Z2170,Z3052⟩,⟨⟨Z860,Z4013,Z860,Z860⟩,Z1560,(R u48 Z2384 48),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3498,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z4036 u84 84),Z935,Z935⟩,(R (R u32 Z1610 32) u64 64),(R Z2431 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3707,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),Z4121,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1798,(R u52 Z2656 52)⟩,⟨⟨(R Z552 u44 44),Z3879,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1353,(R u71 Z1991 71),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z721 71),Z3965,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2253,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3540,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1015,Z4054,Z1015,Z1015⟩,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨Z434,Z3759,Z434,Z434⟩,⟨(R u57 Z1226 57),Z4139,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1853,Z2706⟩,⟨⟨Z599,Z3907,Z599,Z599⟩,(R u32 Z1380 32),(R u48 Z2025 48),Z2821⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z3981 u84 84),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1500,(R Z2298 u46 46),Z3325⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3591,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1056 u69 69),(R Z4073 u120 120),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1725,(R u52 Z2557 52)⟩,⟨⟨Z471,Z3809,Z471,Z471⟩,⟨Z1269,(R Z4162 u120 120),Z1269,Z1269⟩,Z1895,Z2738⟩,⟨⟨Z633,Z3927,Z633,Z633⟩,Z1404,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u52 Z2860 52)⟩,⟨⟨(R u65 Z828 65),Z4001,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1537 32),Z2362,Z3380⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3642,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4103,Z1110,Z1110⟩,Z1768,Z2632⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,(R Z1317 u122 122),(R u70 Z1946 70),Z2762⟩,⟨⟨(R u70 Z677 70),(R Z3945 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1454 u61 61),(R (R Z2191 u44 44) u59 59),Z3158⟩,⟨⟨Z876,Z4017,Z876,Z876⟩,Z1575,(R u48 Z2388 48),Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z894 u84 84),Z4023,(R Z894 u84 84),(R Z894 u84 84)⟩,(R Z1584 u96 96),Z2395⟩,⟨⟨Z315,Z3661,Z315,Z315⟩,⟨(R u7 Z1124 7),(R Z4109 u120 120),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1777,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z516,Z3862,Z516,Z516⟩,Z1322,Z1958,Z2776⟩,⟨⟨(R u7 Z691 7),Z3950,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1460,(R Z2196 u59 59),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3509,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z947 u84 84),(R Z4042 u84 84),(R Z947 u84 84),(R Z947 u84 84)⟩,(R u1 Z1644 1),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3716,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u32 Z1168 32),Z4127,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1821 u44 44),(R u52 Z2661 52)⟩,⟨⟨Z563,Z3884,Z563,Z563⟩,Z1365,(R u71 Z2000 71),Z2809⟩,⟨⟨(R u71 Z730 71),Z3970,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2264,(R u128 Z3291 128)⟩⟩,⟨⟨⟨Z163,Z3564,Z163,Z163⟩,⟨Z1032,Z4060,Z1032,Z1032⟩,Z1694,(R u121 Z2519 121)⟩,⟨⟨Z450,Z3773,Z450,Z450⟩,⟨(R u57 Z1235 57),Z4151,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1874 u5 5),(R Z2721 u61 61)⟩,⟨⟨Z612,Z3912,Z612,Z612⟩,Z1385,(R u57 Z2067 57),Z2844⟩,⟨⟨(R u1 Z798 1),Z3986,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2304,Z3335⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3614,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1073 6),Z4079,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1736,Z2586⟩,⟨⟨Z480,Z3827,Z480,Z480⟩,⟨(R Z1292 u58 58),Z4167,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z647 6),(R Z3932 u120 120),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1423 u84 84) u96 96),Z2156,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z837 65),Z4006,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1543 32),(R Z2376 u112 112),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,(R Z4028 u120 120),Z903,Z903⟩,(R u32 Z1590 32),Z2421⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3670,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z4113,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,(R u52 Z2649 52)⟩,⟨⟨Z524,Z3868,Z524,Z524⟩,(R Z1345 u59 59),(R u7 Z1971 7),Z2787⟩,⟨⟨(R u7 Z701 7),Z3956,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R (R Z2217 u105 105) u123 123),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3519,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u52 Z964 52),(R Z4046 u84 84),(R u52 Z964 52),(R u52 Z964 52)⟩,(R u1 Z1653 1),Z2488⟩,⟨⟨(R u65 Z411 65),Z3724,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u32 Z1181 32),Z4131,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R Z1846 u116 116),(R u52 Z2665 52)⟩,⟨⟨Z576,Z3899,Z576,Z576⟩,(R Z1373 u123 123),Z2005,Z2813⟩,⟨⟨(R u32 Z745 32),Z3974,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1491,(R Z2271 u112 112),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3572,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z4065,Z1039,Z1039⟩,Z1704,(R u121 Z2528 121)⟩,⟨⟨Z457,Z3791,Z457,Z457⟩,⟨(R u121 Z1252 121),Z4155,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1881,(R Z2726 u61 61)⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,Z1389,(R u57 Z2076 57),Z2849⟩,⟨⟨(R u1 Z808 1),Z3992,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1529 u96 96),(R (R Z2323 u105 105) u125 125),Z3352⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3618,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1089 70),Z4084,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1745,(R Z2592 u122 122)⟩,⟨⟨Z493,Z3832,Z493,Z493⟩,Z1297,(R u6 Z1924 6),Z2753⟩,⟨⟨(R u70 Z664 70),Z3936,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1431,(R (R Z2167 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z850,Z4010,Z850,Z850⟩,Z1547,(R Z2381 u112 112),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,(R Z4032 u84 84),Z916,Z916⟩,(R u32 Z1604 32),Z2427⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3675,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4118,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1795,(R u52 Z2653 52)⟩,⟨⟨Z528,Z3876,Z528,Z528⟩,Z1349,(R u7 Z1977 7),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z714 71),Z3960,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R (R Z2222 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3528,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1008,Z4051,Z1008,Z1008⟩,(R u65 Z1670 65),(R u57 Z2497 57)⟩,⟨⟨Z425,Z3739,Z425,Z425⟩,⟨(R u57 Z1220 57),(R Z4136 u120 120),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1850 u116 116),Z2700⟩,⟨⟨Z580,Z3904,Z580,Z580⟩,Z1377,(R u48 Z2019 48),Z2818⟩,⟨⟨(R u48 Z752 48),Z3978,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1496 32),Z2276,Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3578,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1048,Z4070,Z1048,Z1048⟩,Z1721,Z2537⟩,⟨⟨Z466,Z3805,Z466,Z466⟩,⟨(R u121 Z1260 121),Z4159,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1889,Z2732⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1393 32),(R u57 Z2083 57),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z821 65),Z3996,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,(R (R Z2328 u105 105) u125 125),Z3375⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3633,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4088,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1757,Z2606⟩,⟨⟨Z501,Z3839,Z501,Z501⟩,Z1303,(R u70 Z1940 70),Z2757⟩,⟨⟨(R u70 Z673 70),Z3942,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),Z2181,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z863,Z4014,Z863,Z863⟩,Z1571,(R u48 Z2385 48),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3500,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,(R Z4037 u84 84),Z937,Z937⟩,(R (R u32 Z1611 32) u64 64),(R Z2432 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3708,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1155 71),Z4122,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,(R u52 Z2657 52)⟩,⟨⟨(R Z553 u44 44),Z3880,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1354,(R u71 Z1993 71),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z723 71),Z3966,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1482 32),Z2257,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3543,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1017,Z4056,Z1017,Z1017⟩,(R u65 Z1682 65),(R u57 Z2505 57)⟩,⟨⟨Z437,Z3760,Z437,Z437⟩,⟨(R u57 Z1229 57),Z4147,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1854,Z2712⟩,⟨⟨(R Z601 u5 5),Z3908,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1381 32),(R u48 Z2028 48),Z2823⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z3982 u84 84),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1512,(R (R Z2299 u46 46) u61 61),Z3327⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3593,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4074,Z1057,Z1057⟩,Z1727,(R Z2566 u58 58)⟩,⟨⟨Z472,Z3817,Z472,Z472⟩,⟨Z1272,(R Z4163 u120 120),Z1272,Z1272⟩,(R Z1900 u69 69),Z2739⟩,⟨⟨(R u6 Z635 6),Z3928,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,(R (R Z2141 u44 44) u58 58),Z2863⟩,⟨⟨(R u65 Z830 65),Z4002,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1538 32),Z2363,Z3382⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3644,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),Z4104,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1769,Z2636⟩,⟨⟨Z507,Z3858,Z507,Z507⟩,(R Z1318 u122 122),(R u70 Z1947 70),Z2764⟩,⟨⟨(R u70 Z679 70),(R Z3946 u84 84),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1455,(R Z2192 u44 44),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z878,Z4018,Z878,Z878⟩,Z1576,(R u48 Z2389 48),Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3439,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z895 u84 84),Z4025,(R Z895 u84 84),(R Z895 u84 84)⟩,(R Z1585 u96 96),Z2399⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3663,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1126 7),Z4110,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1778,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z519,Z3863,Z519,Z519⟩,Z1339,(R u7 Z1962 7),Z2784⟩,⟨⟨(R u7 Z694 7),Z3951,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,Z2201,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3510,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,(R Z4043 u84 84),Z952,Z952⟩,(R u1 Z1647 1),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z402 65),Z3718,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1170,(R Z4128 u120 120),Z1170,Z1170⟩,Z1827,(R u52 Z2662 52)⟩,⟨⟨Z567,Z3885,Z567,Z567⟩,(R Z1370 u123 123),(R u71 Z2002 71),Z2810⟩,⟨⟨(R u71 Z732 71),(R Z3971 u120 120),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2265,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3566,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1034,Z4061,Z1034,Z1034⟩,Z1695,(R u121 Z2522 121)⟩,⟨⟨Z451,Z3778,Z451,Z451⟩,⟨(R u121 Z1246 121),Z4152,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1875 u5 5),(R Z2722 u61 61)⟩,⟨⟨Z613,Z3915,Z613,Z613⟩,(R u32 Z1386 32),(R u57 Z2070 57),Z2845⟩,⟨⟨(R u1 Z802 1),Z3987,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,Z2306,Z3337⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3615,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4080,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1741,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z481,Z3828,Z481,Z481⟩,(R Z1293 u58 58),(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3933,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1426 u84 84) u96 96),Z2161,(R u57 Z2926 57)⟩,⟨⟨Z840,(R Z4007 u120 120),Z840,Z840⟩,(R u32 Z1544 32),(R Z2377 u112 112),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z4029,Z907,Z907⟩,(R u32 Z1593 32),Z2422⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3671,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1132,Z4114,Z1132,Z1132⟩,Z1786,(R u52 Z2650 52)⟩,⟨⟨Z525,Z3873,Z525,Z525⟩,(R Z1346 u59 59),(R u7 Z1973 7),Z2788⟩,⟨⟨(R u7 Z703 7),Z3957,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1471,(R (R Z2219 u105 105) u123 123),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3521,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z970 52),(R Z4047 u84 84),(R u52 Z970 52),(R u52 Z970 52)⟩,(R u1 Z1655 1),(R u57 Z2490 57)⟩,⟨⟨(R Z417 u105 105),Z3733,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1186,Z4133,Z1186,Z1186⟩,Z1847,(R u52 Z2666 52)⟩,⟨⟨Z577,Z3900,Z577,Z577⟩,(R Z1374 u123 123),Z2011,Z2814⟩,⟨⟨(R u48 Z746 48),Z3975,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1492 32),(R Z2272 u112 112),Z3317⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3574,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z4066,Z1041,Z1041⟩,Z1707,(R u121 Z2529 121)⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨(R u121 Z1255 121),Z4156,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1883,Z2727⟩,⟨⟨Z622,Z3919,Z622,Z622⟩,Z1390,(R u57 Z2078 57),Z2850⟩,⟨⟨(R u1 Z809 1),Z3993,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1530 u96 96),(R (R Z2325 u105 105) u125 125),Z3353⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3619,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z495,Z3833,Z495,Z495⟩,Z1298,(R Z1926 u46 46),Z2754⟩,⟨⟨(R u70 Z667 70),Z3937,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1436,(R (R Z2168 u105 105) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z854,Z4011,Z854,Z854⟩,Z1552,Z2382,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,(R Z4033 u84 84),Z921,Z921⟩,(R u32 Z1608 32),(R Z2429 u112 112)⟩,⟨⟨Z368,Z3690,Z368,Z368⟩,⟨(R u71 Z1150 71),(R Z4119 u120 120),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1796,(R u52 Z2654 52)⟩,⟨⟨(R Z550 u44 44),Z3877,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1350,(R u7 Z1978 7),(R Z2801 u120 120)⟩,⟨⟨(R u71 Z717 71),Z3961,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1479 u125 125),Z2251,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3530,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1011,Z4052,Z1011,Z1011⟩,(R u65 Z1673 65),(R u57 Z2499 57)⟩,⟨⟨Z431,Z3756,Z431,Z431⟩,⟨(R u57 Z1223 57),Z4137,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1851 u116 116),Z2703⟩,⟨⟨Z590,(R Z3905 u84 84),Z590,Z590⟩,Z1378,(R u48 Z2022 48),Z2819⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3979,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1497 32),Z2291,Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3579,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z4071,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,Z2541⟩,⟨⟨Z468,Z3806,Z468,Z468⟩,⟨(R u121 Z1261 121),Z4160,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1890,Z2733⟩,⟨⟨(R Z630 u69 69),Z3925,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1394 32),Z2117,(R Z2856 u120 120)⟩,⟨⟨(R u65 Z824 65),Z3997,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1535 32),Z2360,Z3376⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3635,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4089,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,Z2607⟩,⟨⟨Z503,Z3840,Z503,Z503⟩,Z1307,(R u70 Z1941 70),Z2758⟩,⟨⟨(R u70 Z674 70),Z3943,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),Z2183,(R u128 Z3097 128)⟩,⟨⟨Z868,(R Z4015 u84 84),Z868,Z868⟩,Z1572,(R u48 Z2386 48),Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3501,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,(R Z4038 u84 84),Z939,Z939⟩,(R (R u32 Z1612 32) u64 64),(R Z2433 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3710,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),Z4123,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,(R u52 Z2658 52)⟩,⟨⟨Z556,Z3881,Z556,Z556⟩,Z1356,(R u71 Z1994 71),Z2806⟩,⟨⟨(R u71 Z726 71),Z3967,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1483 32),Z2258,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3545,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1019,Z4057,Z1019,Z1019⟩,(R u65 Z1685 65),(R u57 Z2506 57)⟩,⟨⟨Z440,Z3762,Z440,Z440⟩,⟨(R u57 Z1231 57),Z4148,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1860,Z2713⟩,⟨⟨(R Z602 u5 5),Z3909,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1382 32),Z2034,Z2830⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3983,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1513,(R (R Z2300 u46 46) u61 61),Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3596,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z4075,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1730,Z2573⟩,⟨⟨Z473,Z3823,Z473,Z473⟩,⟨Z1275,(R Z4164 u120 120),Z1275,Z1275⟩,(R Z1901 u69 69),Z2742⟩,⟨⟨(R u6 Z638 6),Z3929,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1411,(R (R Z2142 u46 46) u58 58),(R u52 Z2865 52)⟩,⟨⟨(R u65 Z832 65),Z4003,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1539 32),Z2365,Z3384⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3645,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4106,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,Z2639⟩,⟨⟨Z510,Z3859,Z510,Z510⟩,(R Z1319 u122 122),(R u70 Z1949 70),Z2765⟩,⟨⟨Z682,Z3947,Z682,Z682⟩,Z1456,(R (R Z2193 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z880,Z4020,Z880,Z880⟩,Z1578,(R u48 Z2390 48),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z4026,Z898,Z898⟩,(R u32 Z1588 32),Z2419⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3665,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),Z4111,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1780,(R Z2646 u123 123)⟩,⟨⟨Z521,Z3864,Z521,Z521⟩,Z1343,(R u7 Z1965 7),Z2785⟩,⟨⟨(R u7 Z697 7),Z3952,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1465,Z2203,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3512,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u52 Z955 52),(R (R Z4044 u84 84) u120 120),(R u52 Z955 52),(R u52 Z955 52)⟩,(R u1 Z1649 1),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3719,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u32 Z1172 32),Z4129,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1829,(R u52 Z2663 52)⟩,⟨⟨Z574,Z3886,Z574,Z574⟩,(R Z1371 u123 123),(R u71 Z2003 71),Z2811⟩,⟨⟨Z735,(R Z3972 u120 120),Z735,Z735⟩,Z1488,Z2269,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3569,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1035,Z4062,Z1035,Z1035⟩,Z1698,(R u121 Z2523 121)⟩,⟨⟨Z453,Z3786,Z453,Z453⟩,⟨(R u121 Z1249 121),Z4153,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1879,(R Z2724 u61 61)⟩,⟨⟨Z616,Z3916,Z616,Z616⟩,(R u32 Z1387 32),(R u57 Z2072 57),Z2846⟩,⟨⟨(R u1 Z804 1),Z3988,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2311,Z3339⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3616,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4081,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z484,Z3829,Z484,Z484⟩,(R Z1294 u58 58),(R u6 Z1915 6),(R Z2751 u125 125)⟩,⟨⟨(R Z656 u46 46),Z3934,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R Z1427 u84 84) u96 96),(R (R Z2164 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z845,(R Z4008 u120 120),Z845,Z845⟩,Z1545,(R Z2378 u112 112),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z4030,Z909,Z909⟩,(R u32 Z1595 32),Z2424⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3672,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z4116,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,(R u52 Z2651 52)⟩,⟨⟨Z526,Z3874,Z526,Z526⟩,(R Z1347 u59 59),(R u7 Z1974 7),Z2796⟩,⟨⟨(R u7 Z704 7),Z3958,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),(R (R Z2220 u105 105) u123 123),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3522,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z4048,Z972,Z972⟩,(R u1 Z1656 1),(R u57 Z2493 57)⟩,⟨⟨Z421,Z3735,Z421,Z421⟩,⟨(R (R (R Z1214 u84 84) u96 96) u120 120),Z4134,(R (R (R Z1214 u84 84) u96 96) u120 120),(R (R (R Z1214 u84 84) u96 96) u120 120)⟩,(R Z1848 u116 116),(R u52 Z2667 52)⟩,⟨⟨Z578,Z3902,Z578,Z578⟩,Z1375,(R u48 Z2013 48),Z2815⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3976,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1493 32),(R Z2274 u112 112),Z3318⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3575,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z4067,Z1043,Z1043⟩,Z1710,(R u121 Z2531 121)⟩,⟨⟨Z460,Z3801,Z460,Z460⟩,⟨(R u121 Z1257 121),Z4157,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1884,Z2729⟩,⟨⟨Z625,Z3920,Z625,Z625⟩,Z1391,(R u57 Z2080 57),(R Z2853 u120 120)⟩,⟨⟨(R u1 Z811 1),Z3994,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1531 u96 96),(R Z2326 u125 125),Z3372⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3620,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1093 70),(R Z4086 u120 120),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,Z2594⟩,⟨⟨Z496,Z3835,Z496,Z496⟩,Z1300,(R u70 Z1935 70),Z2755⟩,⟨⟨(R u70 Z668 70),Z3938,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1445,(R Z2169 u122 122),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z856,Z4012,Z856,Z856⟩,Z1553,(R u48 Z2383 48),Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R Z4034 u84 84),Z924,Z924⟩,(R (R u32 Z1609 32) u64 64),(R Z2430 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3696,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z4120,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1797,(R u52 Z2655 52)⟩,⟨⟨(R Z551 u44 44),Z3878,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1351,(R u71 Z1988 71),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z720 71),Z3962,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),Z2252,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3534,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,Z4053,Z1013,Z1013⟩,(R u65 Z1676 65),(R u57 Z2502 57)⟩,⟨⟨Z433,Z3758,Z433,Z433⟩,⟨(R u57 Z1225 57),Z4138,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,Z2704⟩,⟨⟨Z596,(R Z3906 u84 84),Z596,Z596⟩,Z1379,Z2023,Z2820⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3980,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1499,(R (R Z2297 u46 46) u61 61),Z3323⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3589,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z4072,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2547⟩,⟨⟨Z469,Z3808,Z469,Z469⟩,⟨Z1263,Z4161,Z1263,Z1263⟩,Z1892,Z2736⟩,⟨⟨(R Z631 u69 69),Z3926,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1395,(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z2857 u120 120)⟩,⟨⟨(R u65 Z826 65),Z3998,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1536 32),Z2361,Z3378⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3641,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4102,Z1105,Z1105⟩,Z1763,(R Z2620 u59 59)⟩,⟨⟨Z504,Z3841,Z504,Z504⟩,Z1312,(R u70 Z1944 70),Z2761⟩,⟨⟨(R u70 Z676 70),Z3944,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u61 61),Z2188,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z870,Z4016,Z870,Z870⟩,Z1573,(R u48 Z2387 48),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3505,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z942,(R Z4039 u84 84),Z942,Z942⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2444 48)⟩,⟨⟨(R u1 Z385 1),Z3713,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1163,Z4125,Z1163,Z1163⟩,(R u52 Z1809 52),(R u52 Z2659 52)⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,Z1360,(R u71 Z1997 71),Z2807⟩,⟨⟨(R u71 Z727 71),Z3968,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1484 32),Z2259,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z141,Z3548,Z141,Z141⟩,⟨Z1022,Z4058,Z1022,Z1022⟩,(R Z1687 u105 105),Z2511⟩,⟨⟨Z442,Z3763,Z442,Z442⟩,⟨(R u57 Z1232 57),(R Z4149 u120 120),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1866,Z2716⟩,⟨⟨Z609,Z3910,Z609,Z609⟩,Z1383,(R (R Z2061 u112 112) u120 120),Z2831⟩,⟨⟨Z792,Z3984,Z792,Z792⟩,Z1514,(R (R Z2301 u46 46) u61 61),Z3331⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3611,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),Z4076,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1731,Z2574⟩,⟨⟨Z474,Z3824,Z474,Z474⟩,⟨Z1277,Z4165,Z1277,Z1277⟩,(R Z1902 u69 69),Z2745⟩,⟨⟨(R u6 Z641 6),Z3930,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2869⟩,⟨⟨(R u65 Z834 65),Z4004,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1540 32),Z2372,Z3385⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3651,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1120 7),Z4107,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1774,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,(R Z1320 u122 122),(R u70 Z1950 70),Z2767⟩,⟨⟨Z686,Z3948,Z686,Z686⟩,Z1457,(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z889,Z4021,Z889,Z889⟩,Z1579,(R u48 Z2392 48),Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
