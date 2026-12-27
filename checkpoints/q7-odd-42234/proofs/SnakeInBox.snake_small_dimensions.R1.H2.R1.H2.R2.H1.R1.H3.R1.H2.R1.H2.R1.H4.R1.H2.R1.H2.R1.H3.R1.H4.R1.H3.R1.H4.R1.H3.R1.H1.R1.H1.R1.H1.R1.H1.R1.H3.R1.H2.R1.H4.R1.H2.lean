import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2466004 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 61030076833871) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 833265998702641304) (lf 14295916691)) (node (node (lf 385055) (lf 16980484285) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 13422878792) (lf 128105521160359) (lf 128105521160359)) (lf 4228309039) (lf 122610245001371)) (node (node (lf 1237015) (lf 3211559) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 100066832859176) (lf 11879702699) (lf 11879702699)) (lf 8412634141899923931268) (lf 15772459235)) (node (node (lf 2214830107) (lf 3178833) (lf 2214830107) (lf 2214830107)) (node (lf 101716973625493) (lf 835670) (lf 101716973625493) (lf 101716973625493)) (lf 7315529805) (lf 131407546245323))) (node (node (node (lf 873787397950718084) (lf 62129722499121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 1089543) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105016045559979) (lf 121510330785989)) (node (node (lf 401425) (lf 3187075) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 16644104312) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4228358193) (lf 12839492372788570325020)) (node (node (lf 819738705199775878) (lf 3244337) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 62125695672361) (lf 12080300084) (lf 62125695672361) (lf 62125695672361)) (lf 113263121064070) (lf 128108474425541)) (node (node (lf 12684861589) (lf 3277149) (lf 12684861589) (lf 12684861589)) (node (lf 11437233557518980268054) (lf 15704342630) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436465223) (lf 62129722712109))) (node (node (node (lf 1237127) (lf 132507057660081) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (lf 4094124077) (lf 52232641470535)) (node (node (lf 82814444134824463330082835) (lf 3260685) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703019) (lf 14228267092) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 139103053717661)) (node (node (lf 88520954912905) (lf 3473719) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 131953610063926) (lf 3557187603) (lf 3557187603)) (lf 1044945627757707400) (lf 1612349146651181126)) (node (node (lf 10805829787) (lf 3539303) (lf 10805829787) (lf 10805829787)) (lf 9076653868811560468630) (lf 16040714439) (lf 132507057873125))) (node (node (node (lf 630813) (lf 16712130743) (lf 630813) (lf 630813)) (node (lf 783718705347707014) (lf 16912449541) (lf 783718705347707014) (lf 783718705347707014)) (lf 103916399665325) (lf 52233044189259)) (node (node (lf 83417800140907063963435012) (lf 3227927) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906250925) (lf 16912621692) (lf 15906250925) (lf 15906250925)) (lf 55530505183301) (lf 1826977)) (node (node (lf 10404224882845128286226) (lf 3457347) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6863008549520194945170) (lf 125357748158536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129206375243971) (lf 1117024664621449384)) (node (node (lf 10805813401) (lf 3482023) (lf 10805813401) (lf 10805813401)) (lf 66524279119913) (lf 16174948557) (lf 9298240007368016167116)))) (node (node (node (node (lf 548883) (lf 7449927759) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 3441021) (lf 15235113123) (lf 15235113123)) (lf 1531963) (lf 1744981)) (node (node (lf 1433745) (lf 25636487262) (lf 1433745) (lf 1433745)) (node (lf 128104447385737) (lf 1106006) (lf 128104447385737) (lf 128104447385737)) (lf 516127) (lf 999920078253801626)) (node (node (lf 47830836387863) (lf 3408169) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 11274993704) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 15772442787)) (node (node (lf 4093911069) (lf 3342675) (lf 4093911069) (lf 4093911069)) (node (lf 828761849185206420) (lf 16912449622) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027432139) (lf 131407411962027))) (node (node (node (lf 303109) (lf 13577312605488510795824) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 10200743941) (lf 99517413499043) (lf 99517413499043)) (lf 103916399583387) (lf 120960574963908)) (node (node (lf 1450129) (lf 3260675) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 10201735192) (lf 102815948431523) (lf 102815948431523)) (lf 1441185969646010416) (lf 14832853149)) (node (node (lf 18143619768341) (lf 3227955) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318524526761) (lf 128654940913716) (lf 97318524526761) (lf 97318524526761)) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 1302559) (lf 3342687) (lf 1302559) (lf 1302559)) (node (lf 135802505339063) (lf 131957099724906) (lf 135802505339063) (lf 135802505339063)) (lf 6375989323) (lf 68726792478797))) (node (node (node (lf 40134926082057) (lf 8892402629997261095088) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 14630469637) (lf 56628003282983) (lf 56628003282983)) (lf 33539064504349) (lf 12617996332616565440534)) (node (node (lf 14161191059) (lf 3211535) (lf 14161191059) (lf 14161191059)) (node (lf 3288703013) (lf 14630920282) (lf 3288703013) (lf 3288703013)) (lf 14161584323) (lf 52232909938719)) (node (node (lf 720660063086346376) (lf 3440955) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959840803) (lf 116560715481146) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 13208364209366475784230)) (node (node (lf 12819095707) (lf 3457387) (lf 12819095707) (lf 12819095707)) (lf 31339772813337) (lf 62127843434573) (lf 139104127639781))) (node (node (node (lf 1417361) (lf 16712130793) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 1187975) (lf 1384489) (lf 1384489)) (lf 139100906021021) (lf 52232909905947)) (node (node (lf 117108257235091) (lf 3244315) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 102264782405656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926681079912863791333380) (lf 1712289)) (node (node (lf 120407194837147) (lf 3342661) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 136352864600136) (lf 33538661834789) (lf 33538661834789)) (lf 129207314800843) (lf 1925227)) (node (node (lf 2885984291) (lf 3424627) (lf 2885984291) (lf 2885984291)) (lf 8120639513) (lf 5839167571) (lf 9298226494919463764140)))) (node (node (node (node (lf 1335429) (lf 132507192090799) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 3383707) (lf 55528088969251) (lf 55528088969251)) (lf 34638576115755) (lf 51132995625029)) (node (node (lf 1695879) (lf 210014103650366) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 15301927012) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4228309039) (lf 51133398294605)) (node (node (lf 47832446984211) (lf 3162411) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 128654135607336) (lf 16040452263) (lf 16040452263)) (lf 56630687899719) (lf 55531981545509)) (node (node (lf 6241624093) (lf 3359063) (lf 6241624093) (lf 6241624093)) (node (lf 31339772796967) (lf 131956025983066) (lf 31339772796967) (lf 31339772796967)) (lf 14027432133) (lf 1071986469458690218))) (node (node (node (lf 1351813) (lf 16175194345) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 12080021509) (lf 125905692598437) (lf 125905692598437)) (lf 102816351084699) (lf 990909030104334484)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 12080783412) (lf 129204361715875) (lf 129204361715875)) (lf 1441184869865881632) (lf 139103053766861)) (node (node (lf 3825410069) (lf 3391797) (lf 3825410069) (lf 3825410069)) (node (lf 797232803100295312) (lf 102266795671606) (lf 797232803100295312) (lf 797232803100295312)) (lf 12101424440460528091144) (lf 1062977070778040516)) (node (node (lf 6375612447) (lf 3424613) (lf 6375612447) (lf 6375612447)) (node (lf 135802505322663) (lf 138554572243056) (lf 135802505322663) (lf 135802505322663)) (lf 14027448523) (lf 62129722662957))) (node (node (node (lf 7379454313395251101828) (lf 203416228479026) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540203047) (lf 835589) (lf 56628540203047) (lf 56628540203047)) (lf 4094074925) (lf 8120885321)) (node (node (lf 14161240211) (lf 3326223) (lf 14161240211) (lf 14161240211)) (node (lf 7315234853) (lf 1187942) (lf 7315234853) (lf 7315234853)) (lf 15235342531) (lf 6376054815)) (node (node (lf 828750302635262088) (lf 3375425) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550840499) (lf 12483084346) (lf 12550840499) (lf 12550840499)) (lf 58829979607107) (lf 136904835899593)) (node (node (lf 14966841503) (lf 3342701) (lf 14966841503) (lf 14966841503)) (lf 8120639543) (lf 114912858317001) (lf 139104127639725))) (node (node (node (lf 1679493) (lf 136905708339384) (lf 1679493) (lf 1679493)) (node (lf 26940786663433) (lf 11275395112) (lf 26940786663433) (lf 26940786663433)) (lf 1135011022429913260) (lf 12765570287405265141786)) (node (node (lf 99516339658901) (lf 3522847) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 119856968712216) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 102815008776339) (lf 3342663) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 125358553464916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053962173398212802) (lf 59930565173291)) (node (node (lf 3422871587) (lf 3375481) (lf 3422871587) (lf 3422871587)) (lf 136901614297269) (lf 6107619411) (lf 7584211051)))) (node (node (node (node (lf 1597575) (lf 131407344681134) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 3506559) (lf 55528894308389) (lf 55528894308389)) (lf 11584834534455803985946) (lf 6241820693)) (node (node (lf 927837191354318982) (lf 2072817) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 15704580202) (lf 1400875) (lf 1400875)) (lf 105015844192430) (lf 68725718605853)) (node (node (lf 100615582834835) (lf 3309867) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719401) (lf 100067638165556) (lf 3288719401) (lf 3288719401)) (lf 98530627489893313900199942) (lf 1603336999258325028)) (node (node (lf 14832345243) (lf 3359067) (lf 14832345243) (lf 14832345243)) (node (lf 30239992635415) (lf 128658162139236) (lf 30239992635415) (lf 30239992635415)) (lf 15906611405) (lf 1941613))) (node (node (node (lf 188423) (lf 16175177961) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 12482723845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 846779546229620890) (lf 5839151127)) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 12483436602) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 14832803997)) (node (node (lf 101715094462613) (lf 3522869) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 119858981978166) (lf 1466419) (lf 1466419)) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 4228112407) (lf 3408231) (lf 4228112407) (lf 4228112407)) (lf 9076653869361651925158) (lf 13893198023) (lf 68726792429613))) (node (node (node (lf 237573) (lf 1859795) (lf 237573) (lf 237573)) (node (lf 96218610196643) (lf 16107044869) (lf 96218610196643) (lf 96218610196643)) (lf 8389107741) (lf 5704851481)) (node (node (lf 46732801122323) (lf 3195157) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 16107315312) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 122610177917086)) (node (node (lf 50031738724379) (lf 3522881) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388643) (lf 138550948364346) (lf 12282388643) (lf 12282388643)) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 2214830105) (lf 3375473) (lf 2214830105) (lf 2214830105)) (lf 3825639465) (lf 132505178595529) (lf 139104396091597))) (node (node (node (lf 918828892453732484) (lf 208915598770236) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606218145800) (lf 12214919222) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1564735) (lf 121510733439131)) (node (node (lf 6641530511650192507012) (lf 3178789) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 131951596797976) (lf 7449468971) (lf 7449468971)) (lf 125907840344261) (lf 6913024067)) (node (node (lf 837756402579759250) (lf 3244363) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 136353669906516) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755211) (lf 13355938164705535475754)) (node (node (lf 11208532131) (lf 3473785) (lf 11208532131) (lf 11208532131)) (lf 101716973658265) (lf 6107586579) (lf 62129856897071))))) (node (node (node (node (node (lf 548869) (lf 61030076833839) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 3375485) (lf 12013854883) (lf 12013854883)) (lf 1116994424628740264) (lf 14698569923)) (node (node (lf 647199) (lf 16980353213) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 14227767303) (lf 128104447402121) (lf 128104447402121)) (lf 4228309023) (lf 120410684874907)) (node (node (lf 30238247673875) (lf 3227943) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 102265856147496) (lf 11879702695) (lf 11879702695)) (lf 8412670170696942895236) (lf 15369789635)) (node (node (lf 1946378261) (lf 3211601) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 15704342614) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 131407546245291))) (node (node (node (lf 1089541) (lf 1657386792662171728) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 1187845) (lf 95119098552483) (lf 95119098552483)) (lf 105016045559963) (lf 121510330785941)) (node (node (lf 663569) (lf 3195139) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 16912449543) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4228325425) (lf 14832853205)) (node (node (lf 819742003801809030) (lf 3309873) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 7583703085) (lf 119858847760436) (lf 7583703085) (lf 7583703085)) (lf 113263053914246) (lf 128108474425509)) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579666835849238) (lf 16107044966) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6376005711) (lf 68726792478821))) (node (node (node (lf 1368199) (lf 16175145169) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 14228168788) (lf 30239321546787) (lf 30239321546787)) (lf 4094124061) (lf 52232641470487)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 704529) (lf 3020251173) (lf 3020251173)) (lf 97322144410151951708749891) (lf 9298154428528259072156)) (node (node (lf 101715631349909) (lf 3522871) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959873587) (lf 136351656640566) (lf 3959873587) (lf 3959873587)) (lf 1044949476249747592) (lf 1612349146651181094)) (node (node (lf 10805829783) (lf 3359083) (lf 10805829783) (lf 10805829783)) (lf 1515577) (lf 16040845519) (lf 139104396091627))) (node (node (node (lf 630829) (lf 16645021878) (lf 630829) (lf 630829)) (node (lf 819747502366670982) (lf 16912523388) (lf 819747502366670982) (lf 819747502366670982)) (lf 103916399665309) (lf 52233044189211)) (node (node (lf 83418980732527781374738436) (lf 3490073) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 92369177608216) (lf 12684992677) (lf 12684992677)) (lf 55531042054213) (lf 1810641)) (node (node (lf 10404368998033204142098) (lf 3178821) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 13422608456) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 1080992018976014504)) (node (node (lf 725166411895472272) (lf 3539313) (lf 725166411895472272) (lf 725166411895472272)) (lf 66524279119897) (lf 16174948553) (lf 9298240007368016167084)))) (node (node (node (node (lf 548899) (lf 7449927727) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 3473789) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638710399027) (lf 6241820755)) (node (node (lf 1695889) (lf 25636487230) (lf 1695889) (lf 1695889)) (node (lf 128105521225897) (lf 14630469639) (lf 128105521225897) (lf 128105521225897)) (lf 4228341815) (lf 990912328639266970)) (node (node (lf 47832447000599) (lf 3424553) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 119858042454056) (lf 12819226795) (lf 12819226795)) (lf 56629748359235) (lf 1053967672365564066)) (node (node (lf 6241394717) (lf 3375445) (lf 6241394717) (lf 6241394717)) (node (lf 846776247694688404) (lf 125358956118106) (lf 846776247694688404) (lf 846776247694688404)) (lf 13758980293) (lf 131407411765419))) (node (node (node (lf 565253) (lf 1657386792661942320) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 10201636888) (lf 125905692565667) (lf 125905692565667)) (lf 105015911276715) (lf 990909030104334484)) (node (node (lf 1712273) (lf 3293443) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 11274616849) (lf 129204227498147) (lf 129204227498147)) (lf 1441185969646010400) (lf 121510733455565)) (node (node (lf 2214797335) (lf 3277107) (lf 2214797335) (lf 2214797335)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (lf 5436416071) (lf 130307766132901)) (node (node (lf 2214846491) (lf 3514795) (lf 2214846491) (lf 2214846491)) (node (lf 135802102669479) (lf 136355146301546) (lf 135802102669479) (lf 135802102669479)) (lf 6375989319) (lf 68726792478765))) (node (node (node (lf 110512261243017) (lf 811091) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540153895) (lf 14630821978) (lf 56628540153895) (lf 56628540153895)) (lf 68723570860085) (lf 5839167561)) (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 15301640209) (lf 4094042157) (lf 4094042157)) (lf 15235326147) (lf 6376087631)) (node (node (lf 828750302635278484) (lf 3522875) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959840787) (lf 12482953274) (lf 3959840787) (lf 3959840787)) (lf 50033081278531) (lf 136905372803301)) (node (node (lf 14966579355) (lf 3178861) (lf 14966579355) (lf 14966579355)) (lf 66524279136309) (lf 62127843434569) (lf 130307900350669))) (node (node (node (lf 1679505) (lf 16712130745) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 10200743943) (lf 26940786663461) (lf 26940786663461)) (lf 139100905971885) (lf 12765570287955625001034)) (node (node (lf 99516339626131) (lf 3277083) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 109961363914776) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 122060556337312)) (node (node (lf 102814874558611) (lf 3162439) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 138551887888456) (lf 33538661834773) (lf 33538661834773)) (lf 129207314768067) (lf 61030211084387)) (node (node (lf 3422855203) (lf 3473779) (lf 3422855203) (lf 3422855203)) (lf 66524279021593) (lf 6107603027) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597573) (lf 131957436268750) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 3408255) (lf 55528894275619) (lf 55528894275619)) (lf 34638576115739) (lf 51132995624981)) (node (node (lf 1433759) (lf 210014103650366) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 835591) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4228309023) (lf 68725718605909)) (node (node (lf 47832447049751) (lf 3195179) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 131952670539816) (lf 16040583343) (lf 16040583343)) (lf 56630151012419) (lf 59930162274341)) (node (node (lf 10805813403) (lf 3424599) (lf 10805813403) (lf 10805813403)) (node (lf 34638441930791) (lf 136354072559706) (lf 34638441930791) (lf 34638441930791)) (lf 15906513101) (lf 1071986469458493610))) (node (node (node (lf 1613957) (lf 132507192074449) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 12080685108) (lf 125906229469349) (lf 125906229469349)) (lf 855787295844221098) (lf 120960574849172)) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 12214255633) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 139103053766813)) (node (node (lf 84626873552489231146975240) (lf 3424565) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1080961229026328720) (lf 109963377180726) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 128106595147973) (lf 1062977070778040484)) (node (node (lf 2080595991) (lf 3457381) (lf 2080595991) (lf 2080595991)) (node (lf 135802505322647) (lf 138555109113976) (lf 135802505322647) (lf 135802505322647)) (lf 14027448519) (lf 68727060930637))) (node (node (node (lf 237585) (lf 2023651) (lf 237585) (lf 237585)) (node (lf 88858040197222780681601030) (lf 1089638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4094074909) (lf 5839069209)) (node (node (lf 7748434236364146507923) (lf 3424531) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315365933) (lf 15704342545) (lf 7315365933) (lf 7315365933)) (lf 14161633475) (lf 12913148743045081579550)) (node (node (lf 1269787) (lf 3408193) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 128655343566906) (lf 12148170915) (lf 12148170915)) (lf 12175256455500821782594) (lf 136904835899561)) (node (node (lf 8191210140627843104918) (lf 3285391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 31339772715033) (lf 14027448525) (lf 139104396091621))) (node (node (node (lf 1417373) (lf 2072701) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145828) (lf 12080021511) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1135011022429913244) (lf 122610379350227)) (node (node (lf 117108525703317) (lf 3178785) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 125354526933016) (lf 7449485359) (lf 7449485359)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 120407194820755) (lf 3424585) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 14227914836) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1679437) (lf 61030076801099)) (node (node (lf 6644097059) (lf 3408249) (lf 6644097059) (lf 6644097059)) (lf 101717107875993) (lf 5839151171) (lf 62129856929871)))) (node (node (node (node (lf 1335443) (lf 1974385) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 3539327) (lf 55528894341157) (lf 55528894341157)) (lf 11584825526706189451290) (lf 5704818709)) (node (node (lf 1187857) (lf 2040049) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 16107044871) (lf 58827831877675) (lf 58827831877675)) (lf 105015844192414) (lf 68725718556749)) (node (node (lf 100615985504407) (lf 3326251) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695688745) (lf 102266661453876) (lf 62125695688745) (lf 62125695688745)) (lf 98531217785703672605851654) (lf 13134568224772871192612)) (node (node (lf 10805813397) (lf 3391835) (lf 10805813397) (lf 10805813397)) (node (lf 34638307581975) (lf 131956697071716) (lf 34638307581975) (lf 34638307581975)) (lf 8707854109071898132676) (lf 62129722712165))) (node (node (node (lf 319495) (lf 132507057856721) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 12483338298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 855786745484361882) (lf 6376054855)) (node (node (lf 5570224147) (lf 3178765) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 13422362641) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644342851) (lf 16980353229)) (node (node (lf 88520954929289) (lf 3359031) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421747) (lf 125356540198966) (lf 3691421747) (lf 3691421747)) (lf 1044949476249747652) (lf 61029808365607)) (node (node (lf 6375596055) (lf 3424615) (lf 6375596055) (lf 6375596055)) (lf 9076653869361651925142) (lf 14966972619) (lf 110016382146554406048989228))) (node (node (node (lf 368645) (lf 1859763) (lf 368645) (lf 368645)) (node (lf 100616656707747) (lf 16107217008) (lf 100616656707747) (lf 100616656707747)) (lf 68723570810925) (lf 8120868889)) (node (node (lf 29139004497941) (lf 3227925) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 16643981329) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 1827037)) (node (node (lf 50029859659795) (lf 3547567) (lf 50029859659795) (lf 50029859659795)) (node (lf 12282388627) (lf 116561655005256) (lf 12282388627) (lf 12282388627)) (lf 120410416455883) (lf 132506789159081)) (node (node (lf 10625473221738958618640) (lf 3408241) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 3825639449) (lf 16174948559) (lf 139104396091565))) (node (node (node (lf 253969) (lf 208915598639164) (lf 253969) (lf 253969)) (node (lf 10920724719606218129416) (lf 12482723847) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 4228341815) (lf 121510733373595)) (node (node (lf 7822122132367603810436) (lf 3227941) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 136349643374616) (lf 4228243495) (lf 4228243495)) (lf 125908377215173) (lf 6913024035)) (node (node (lf 981871590655615122) (lf 3293515) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996995733) (lf 138552693194836) (lf 103915996995733) (lf 103915996995733)) (lf 7315497035) (lf 13355938164705535279146)) (node (node (lf 11476967587) (lf 3506553) (lf 11476967587) (lf 11476967587)) (lf 136901614280873) (lf 102157552558725185994768402) (lf 7584211023))))) (node (node (node (node (node (lf 286727) (lf 7449960527) (lf 286727) (lf 286727)) (node (lf 15235080355) (lf 3391869) (lf 15235080355) (lf 15235080355)) (lf 1116994424628641944) (lf 14698569875)) (node (node (lf 9961593105864873607174) (lf 139104060407996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289445) (lf 14228185172) (lf 128104984289445) (lf 128104984289445)) (lf 516151) (lf 999920078253867210)) (node (node (lf 47830433718291) (lf 3309863) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 109962437656616) (lf 12819243183) (lf 12819243183)) (lf 8412670172895966150788) (lf 15369789603)) (node (node (lf 6241361947) (lf 3244369) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163571364) (lf 16107044950) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497029) (lf 130307900137643))) (node (node (node (lf 73733) (lf 1657386792662171696) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 1089553) (lf 99517145063587) (lf 99517145063587)) (lf 103916399648939) (lf 117112149942421)) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 16912539772) (lf 102816082665643) (lf 102816082665643)) (lf 4094107697) (lf 14832853197)) (node (node (lf 819742003734659206) (lf 3162419) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7583703081) (lf 125356405981236) (lf 7583703081) (lf 7583703081)) (lf 1646665) (lf 130307497681093)) (node (node (lf 14832607389) (lf 3277151) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579116744491030) (lf 16643981414) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449747535) (lf 59930565189709))) (node (node (node (lf 1630343) (lf 16175145137) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 704517) (lf 56627600613411) (lf 56627600613411)) (lf 8389107771) (lf 47834326425623)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 1187926) (lf 4094009387) (lf 4094009387)) (lf 13356277955) (lf 1826911)) (node (node (lf 101715094446217) (lf 3359035) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691405347) (lf 138550679928886) (lf 3691405347) (lf 3691405347)) (lf 1044949476249731208) (lf 1612345298024710182)) (node (node (lf 12819112095) (lf 3391851) (lf 12819112095) (lf 12819112095)) (lf 3825655861) (lf 8781650092566125297862) (lf 132507057873101))) (node (node (node (lf 9887797121271134814212) (lf 2039929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 819750800968704134) (lf 1187847) (lf 819750800968704134) (lf 819750800968704134)) (lf 139100906021045) (lf 51133398278171)) (node (node (lf 86321931657363) (lf 3162395) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 98966247473176) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 14832771233)) (node (node (lf 87421711769747) (lf 3195205) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286643) (lf 128656283091016) (lf 33538930286643) (lf 33538930286643)) (lf 120410416439491) (lf 1117020815994978472)) (node (node (lf 1335331) (lf 3359091) (lf 1335331) (lf 1335331)) (lf 3825541145) (lf 8855378520966094717072) (lf 8855504637150434525356)))) (node (node (node (node (lf 9518817198302440767492) (lf 110620845065368920025317422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3539325) (lf 1351717) (lf 1351717)) (lf 34638710399019) (lf 5704933445)) (node (node (lf 1302663) (lf 25636356158) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 14630838362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4228341807) (lf 999919527894007962)) (node (node (lf 30238650327059) (lf 3457321) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040452267) (lf 125355600674856) (lf 16040452267) (lf 16040452267)) (lf 47834058006599) (lf 1876069)) (node (node (lf 4093878293) (lf 3391829) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 14630568026) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 129207851638955))) (node (node (node (lf 1122437) (lf 1657386792527724592) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 11274616837) (lf 125906229436579) (lf 125906229436579)) (lf 105015911276699) (lf 120960574963860)) (node (node (lf 1204243) (lf 3326211) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 11275477032) (lf 129205167038635) (lf 129205167038635)) (lf 1441185969645944864) (lf 139103053766869)) (node (node (lf 3825410071) (lf 3309875) (lf 3825410071) (lf 3825410071)) (node (lf 132503030849705) (lf 136351522422836) (lf 132503030849705) (lf 132503030849705)) (lf 5436416069) (lf 128108474179749)) (node (node (lf 2214846487) (lf 3375461) (lf 2214846487) (lf 2214846487)) (node (lf 135802102669463) (lf 138554169589866) (lf 135802102669463) (lf 135802102669463)) (lf 7449862223) (lf 68727060930661))) (node (node (node (lf 6198790635083801870468) (lf 811059) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003266595) (lf 15301640197) (lf 56628003266595) (lf 56628003266595)) (lf 68723570860077) (lf 8120885333)) (node (node (lf 14161207443) (lf 3260687) (lf 14161207443) (lf 14161207443)) (node (lf 7315267629) (lf 15302008932) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 6376087583)) (node (node (lf 828746454143238280) (lf 3277117) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 92484965266054652776169490) (lf 119859250413626) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829174300739) (lf 132506789388489)) (node (node (lf 12819095703) (lf 3195245) (lf 12819095703) (lf 12819095703)) (lf 3825655849) (lf 62127843418185) (lf 130307900350637))) (node (node (node (lf 1286277) (lf 136905775456441) (lf 1286277) (lf 1286277)) (node (lf 31338833174565) (lf 10201653272) (lf 31338833174565) (lf 31338833174565)) (lf 139100905971869) (lf 12765570287955625000986)) (node (node (lf 117108525670547) (lf 3293467) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 116558433779736) (lf 3288719403) (lf 3288719403)) (lf 117111478853827) (lf 1859683)) (node (node (lf 120407060603027) (lf 3211591) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 14227783764) (lf 29140480991253) (lf 29140480991253)) (lf 981897982156300482) (lf 61030211084363)) (node (node (lf 6644080675) (lf 3539315) (lf 6644080675) (lf 6644080675)) (lf 101717107974313) (lf 5704933443) (lf 1957999)))) (node (node (node (node (lf 1204359) (lf 131957436268718) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3441023) (lf 29140078370853) (lf 29140078370853)) (lf 11584834534455804051498) (lf 46734814781461)) (node (node (lf 1695903) (lf 16980582641) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 1106022) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309487) (lf 51133398294557)) (node (node (lf 84022336846697872777953286) (lf 3244331) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 136350717116456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687883331) (lf 1603340847750594628)) (node (node (lf 10537361557) (lf 3473751) (lf 10537361557) (lf 10537361557)) (node (lf 31339772698647) (lf 138553095848026) (lf 31339772698647) (lf 31339772698647)) (lf 14832738501) (lf 1062978719843958954))) (node (node (node (lf 1105927) (lf 132507192074417) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 12214255621) (lf 125906229502117) (lf 125906229502117)) (lf 855787295844221082) (lf 6376054867)) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 12215001142) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 14832804045)) (node (node (lf 88520954929301) (lf 3473717) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080961229026295952) (lf 116560447045686) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 128107132035269) (lf 1044961022799544484)) (node (node (lf 4228112411) (lf 3539301) (lf 4228112411) (lf 4228112411)) (lf 135801968320663) (lf 14966989007) (lf 68727060930605))) (node (node (node (lf 368657) (lf 2023635) (lf 368657) (lf 368657)) (node (lf 88859811084653856798556166) (lf 15704342533) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8389107765) (lf 8120885273)) (node (node (lf 1220629) (lf 3490067) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 15704662122) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 14967070927)) (node (node (lf 32437673631771) (lf 3440961) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170899) (lf 131953878499386) (lf 12148170899) (lf 12148170899)) (lf 12175328513094859710530) (lf 128108474212521)) (node (node (lf 1318945) (lf 3309935) (lf 1318945) (lf 1318945)) (lf 66524279136297) (lf 132505178595533) (lf 132507057823949))) (node (node (node (lf 1679517) (lf 68726792364093) (lf 1679517) (lf 1679517)) (node (lf 10920688686960707141640) (lf 12080701492) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1135011022429847708) (lf 122610379350219)) (node (node (lf 117110136316053) (lf 3211553) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 10201382936) (lf 3154468903) (lf 3154468903)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 120409073901723) (lf 3162443) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 128657088397396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448843) (lf 61030076801067)) (node (node (lf 3422904355) (lf 3424633) (lf 3422904355) (lf 3422904355)) (lf 136901614297257) (lf 5839151123) (lf 7584211047)))) (node (node (node (node (lf 1597587) (lf 62129856946257) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 57349) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11584834533905444192282) (lf 51132995510293)) (node (node (lf 139273) (lf 16913465584) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 16107233392) (lf 58827831894059) (lf 58827831894059)) (lf 105015844126878) (lf 68725718556701)) (node (node (lf 100615985488019) (lf 3178801) (lf 100615985488019) (lf 100615985488019)) (node (lf 7583703087) (lf 109963242962996) (lf 7583703087) (lf 7583703087)) (lf 113812943986883) (lf 1603340847750348836)) (node (node (lf 12684894365) (lf 3440987) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835947558) (lf 136354743648356) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1695823) (lf 68727060930667))) (node (node (node (lf 581639) (lf 16175177937) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 13422362629) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1548349) (lf 6376054807)) (node (node (lf 3422773267) (lf 3195149) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064422562) (lf 13422960712) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033746499) (lf 16980353181)) (node (node (lf 101715631349911) (lf 3408183) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 12214648886) (lf 3959857203) (lf 3959857203)) (lf 936859236700815496) (lf 56631493189671)) (node (node (lf 6375858207) (lf 3457383) (lf 6375858207) (lf 6375858207)) (lf 9076626847213796245654) (lf 16040714443) (lf 110016824881924623630434348))) (node (node (node (lf 630789) (lf 1728691) (lf 630789) (lf 630789)) (node (lf 100617059377319) (lf 16643981317) (lf 100617059377319) (lf 100617059377319)) (lf 68723570810909) (lf 8120770585)) (node (node (lf 46732801155093) (lf 3277077) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 16644186232) (lf 11879686309) (lf 11879686309)) (lf 55530505150531) (lf 14967087265)) (node (node (lf 50031738740763) (lf 3391811) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 13422477384) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 136904835670185)) (node (node (lf 10805829789) (lf 3441009) (lf 10805829789) (lf 10805829789)) (lf 8120639541) (lf 14027432137) (lf 139104127590605))) (node (node (node (lf 385041) (lf 1711436585126035516) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 12483354682) (lf 92919941079177) (lf 92919941079177)) (lf 4228341791) (lf 122610245066955)) (node (node (lf 7822230220957683957892) (lf 3309861) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 138548666662936) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 981886983818403986) (lf 3342667) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447589) (lf 14630469718) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 13355929156955920744490)) (node (node (lf 12013838499) (lf 3539321) (lf 12013838499) (lf 12013838499)) (lf 136901614280857) (lf 14698586323) (lf 7584210991))))) (node (node (node (node (node (lf 286739) (lf 7449960495) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 3416479) (lf 12013887651) (lf 12013887651)) (lf 1116994424494424216) (lf 981901281160872082)) (node (node (lf 1302673) (lf 7449862207) (lf 1302673) (lf 1302673)) (node (lf 128105521160357) (lf 704519) (lf 128105521160357) (lf 128105521160357)) (lf 516143) (lf 999920078253867162)) (node (node (lf 30238650343447) (lf 3375401) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 116559507521576) (lf 16040468655) (lf 16040468655)) (lf 8412670172896167501956) (lf 15772442819)) (node (node (lf 2214830101) (lf 3342673) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163571348) (lf 16643981398) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315628109) (lf 131407411962059))) (node (node (node (lf 172037) (lf 13577312605488510795824) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 1187973) (lf 125905424130211) (lf 125905424130211)) (lf 103916399648923) (lf 121510330671253)) (node (node (lf 1319057) (lf 3227907) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 10200743953) (lf 129204361732267) (lf 129204361732267)) (lf 4094042145) (lf 16980353243)) (node (node (lf 1253401) (lf 3195187) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 12080431156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120453701) (lf 125909316706469)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015777091751) (lf 16912449638) (lf 105015777091751) (lf 105015777091751)) (lf 5302214727) (lf 59930565189677))) (node (node (node (lf 1122313) (lf 132506789224625) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 1089622) (lf 30239724216359) (lf 30239724216359)) (lf 33539064504365) (lf 52232641372183)) (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (node (lf 7315234859) (lf 14630469649) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 6376087639)) (node (node (lf 6789122479188201341064) (lf 3391803) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405331) (lf 109963645616186) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 10671579287) (lf 3441003) (lf 10671579287) (lf 10671579287)) (lf 31339772813353) (lf 1712209) (lf 132507057873069))) (node (node (node (lf 1286289) (lf 25233924152) (lf 1286289) (lf 1286289)) (node (lf 819750800901554310) (lf 1105937) (lf 819750800901554310) (lf 819750800901554310)) (lf 139100906021037) (lf 52232909905995)) (node (node (lf 99516071190675) (lf 3195163) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 100065759117336) (lf 15906349229) (lf 15906349229)) (lf 97926090784102505085681668) (lf 1810593)) (node (node (lf 102815008792731) (lf 3227973) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638579237) (lf 131954818023496) (lf 31339638579237) (lf 31339638579237)) (lf 129206509461699) (lf 1117024664621220008)) (node (node (lf 2617548835) (lf 3391859) (lf 2617548835) (lf 2617548835)) (lf 8120639529) (lf 1728595) (lf 9298240007368015970476)))) (node (node (node (node (lf 1204357) (lf 132507192090831) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 3359103) (lf 29139809902627) (lf 29139809902627)) (lf 33539064487979) (lf 5704933397)) (node (node (lf 1433735) (lf 210014103650366) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 15301640199) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4228341791) (lf 1810525)) (node (node (lf 47830836371475) (lf 3522857) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226791) (lf 11275124776) (lf 12819226791) (lf 12819226791)) (lf 56630151028807) (lf 59930162520101)) (node (node (lf 6241361941) (lf 3424597) (lf 6241361941) (lf 6241361941)) (node (lf 1499191) (lf 128657491050586) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 1071986469458690250))) (node (node (node (lf 1220741) (lf 16175194349) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 11275378728) (lf 99517413531813) (lf 99517413531813)) (lf 105015911211163) (lf 117112082825364)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 12080021521) (lf 102816082649251) (lf 102816082649251)) (lf 1441185969377509408) (lf 121510733455517)) (node (node (lf 18143619751945) (lf 3375413) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 138550545711156) (lf 132503030833321) (lf 132503030833321)) (lf 44535120437257) (lf 130307497435301)) (node (node (lf 4228128799) (lf 3391845) (lf 4228128799) (lf 4228128799)) (node (lf 105015642742935) (lf 136355548954736) (lf 105015642742935) (lf 105015642742935)) (lf 100949364644900102929465414) (lf 62129722662989))) (node (node (node (lf 7379382255801213173892) (lf 679987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540137507) (lf 15301910628) (lf 56628540137507) (lf 56628540137507)) (lf 68723570860061) (lf 5839167513)) (node (node (lf 12013756563) (lf 3293455) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 835601) (lf 4094009381) (lf 4094009381)) (lf 14161600707) (lf 6376054863)) (node (node (lf 828750302635278472) (lf 3350935) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12282405043) (lf 125356808634426) (lf 12282405043) (lf 12282405043)) (lf 58829979639883) (lf 132506789388457)) (node (node (lf 14966579351) (lf 3309933) (lf 14966579351) (lf 14966579351)) (lf 3825655833) (lf 12396576851988690042896) (lf 139104127639757))) (node (node (node (lf 1417349) (lf 16712016057) (lf 1417349) (lf 1417349)) (node (lf 31339370061863) (lf 11274616839) (lf 31339370061863) (lf 31339370061863)) (lf 851282596235411612) (lf 12765561280206010400794)) (node (node (lf 117110136283283) (lf 3490079) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 10201251864) (lf 3288719399) (lf 3288719399)) (lf 125907571876035) (lf 6913040483)) (node (node (lf 120409073885339) (lf 3227975) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 119860995244116) (lf 33538930286629) (lf 33538930286629)) (lf 1053955576194228418) (lf 61030211084331)) (node (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (lf 101717107974297) (lf 5704933395) (lf 62129856929895)))) (node (node (node (node (lf 1335431) (lf 131957436039342) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 3473791) (lf 55528357437477) (lf 55528357437477)) (lf 11584834534455804051482) (lf 6241820741)) (node (node (lf 1695919) (lf 2072825) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 15704342535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309471) (lf 68725718605901)) (node (node (lf 84023517438318590189256710) (lf 3260715) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 138549740404776) (lf 1450033) (lf 1450033)) (lf 56630687948871) (lf 1603340847750594596)) (node (node (lf 12684861595) (lf 3490135) (lf 12684861595) (lf 12684861595)) (node (lf 34638307680295) (lf 15301656676) (lf 34638307680295) (lf 34638307680295)) (lf 15906480325) (lf 1071985919098699946))) (node (node (node (lf 73735) (lf 16175194321) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 12214902838) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 855787295844155546) (lf 5839151175)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 12482723857) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 16980353237)) (node (node (lf 84122774184073) (lf 3506485) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080961228892078224) (lf 12214517814) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 114912455598217) (lf 1062975421309026468)) (node (node (lf 6375596059) (lf 3359079) (lf 6375596059) (lf 6375596059)) (lf 7010591510958326464662) (lf 16040730831) (lf 68726792429645))) (node (node (node (lf 630801) (lf 2023603) (lf 630801) (lf 630801)) (node (lf 88859811120685952352403462) (lf 15704563818) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8389107757) (lf 8120868937)) (node (node (lf 29138736029715) (lf 3178773) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 16107044881) (lf 11611234469) (lf 11611234469)) (lf 8338874188302428700867) (lf 14967070879)) (node (node (lf 50029859676187) (lf 3473729) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550856883) (lf 136351925076026) (lf 12550856883) (lf 12550856883)) (lf 12175328519692063703115) (lf 136905372803273)) (node (node (lf 2214846489) (lf 3342703) (lf 2214846489) (lf 2214846489)) (lf 66524279136281) (lf 14027448521) (lf 132507057823917))) (node (node (node (lf 1679533) (lf 208915598770268) (lf 1679533) (lf 1679533)) (node (lf 10920724715757726105608) (lf 12214255623) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1135011022027194524) (lf 121510733439179)) (node (node (lf 117110136348821) (lf 3277089) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 128653061865496) (lf 4228243499) (lf 4228243499)) (lf 117111747322053) (lf 7181492323)) (node (node (lf 120409073868947) (lf 3195211) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 131955623329876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5167996997) (lf 13355938164705535475786)) (node (node (lf 6644129827) (lf 3449251) (lf 6644129827) (lf 6644129827)) (lf 136901614297241) (lf 6107586627) (lf 62129856897103)))) (node (node (node (node (lf 1597603) (lf 62129856946225) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1105925) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105016045559987) (lf 12544200348022960848916)) (node (node (lf 270353) (lf 3162371) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 16643981319) (lf 58827831861283) (lf 58827831861283)) (lf 105015575691422) (lf 12839352759550854397980)) (node (node (lf 711652314142883974) (lf 3211569) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3288703017) (lf 116560312827956) (lf 3288703017) (lf 3288703017)) (lf 109964519030918) (lf 130307766132963)) (node (node (lf 14832378013) (lf 3490139) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835947542) (lf 138553766936676) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436465227) (lf 62129722712141))) (node (node (node (lf 1122439) (lf 16175177905) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 13422862408) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4094124085) (lf 5839052823)) (node (node (lf 5570256915) (lf 3244301) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 14227767313) (lf 1417261) (lf 1417261)) (lf 5570617411) (lf 139103053717709)) (node (node (lf 101715094462601) (lf 3424567) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187619) (lf 128655075131446) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 86441664369572614550798358) (lf 3506535) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9076653869361651826838) (lf 14966972615) (lf 110016824868412175078228012))) (node (node (node (lf 368669) (lf 135255098540210) (lf 368669) (lf 368669)) (node (lf 100617059360931) (lf 16644087928) (lf 100617059360931) (lf 100617059360931)) (lf 95509714816837451367415836) (lf 1794139)) (node (node (lf 46732801187861) (lf 3162391) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 16912449553) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 1827025)) (node (node (lf 50031738707987) (lf 3424579) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 119860189937736) (lf 12550824083) (lf 12550824083)) (lf 120410282221763) (lf 1117024664621449416)) (node (node (lf 10805829785) (lf 3457393) (lf 10805829785) (lf 10805829785)) (lf 31339638497305) (lf 132505178579145) (lf 139104127590573))) (node (node (node (lf 647185) (lf 16980484317) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 13422362631) (lf 128104447402149) (lf 128104447402149)) (lf 516155) (lf 122610245066907)) (node (node (lf 7822230220957885309060) (lf 3162407) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 98967321215016) (lf 7449600047) (lf 7449600047)) (lf 7822338331541218279556) (lf 7181459491)) (node (node (lf 1286173) (lf 3457359) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 15301640278) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 13355938164155175485482)) (node (node (lf 15235063971) (lf 3187075) (lf 15235063971) (lf 15235063971)) (lf 136901614182553) (lf 14295916739) (lf 7449960551))))))
set_option maxRecDepth 524288 in
private def p2466004 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b66338a02804b0e6c1e18a5d025a28a4518802510aa21844348c41146a290452285e9078604b45148101143e00ac01383cd0c7a192c5168c1d147a283c02588971172053c530898b0dce31f430f402594620e6c52e8a45078621c40968a290202288c50f8029004a008c1ca8a351926312c23c82411136296463f8a2d064a09d448488b1135e312451e8051029a03d43258a4098ff09046404395872a0f345168753196229345288a3d0dde14446718d0b0e8931263a88cf2873729741cd8a310202312444b889b14c2296464d8479090a11fc51a8a3910c2327a624c39b146204b451483f707fe28d45168485189231fa684cc6d06f13076242888c932300a40128990932727dc4c94991849609da31cca1113210e6e52281010736307451a439b948a18f40148025090a223450788b9120e26b431c8d0914b20e6c5168c4904ed18e64c589070c7204b451483fd0202287c015802710e221546208a410c96187c51e868f113629646868897145a29840258c7d8d2631f45244d0d805200944d94c7d829e1b8437486850a86151426385b90a45310642b8a23004603d4620838705c60e224d9c32504f50e6e3a989b3149a29441cd86ef0fea31f46714d0b988626b2684c74b19e526ce3a98a4d14a2338c3fa89b3111622d450b4d0784821d1a682c8531a0708cc3a787329a031bdc67fc5110e8133f6380885e99f708cc3a787010f821cca669c5a319a526a64d488d1810a22bc4684cf98896105a67bcce9111130764308c9318960fc443884790482307267ac85b0f2133ce5288ce3149933c61f88870825b04ac0968a4499df05dc21d4ced8faa01e2487c8b7121d33ae4048888921727dc4854ce998ce26b2673cce110f533963cc887899c700ac0148c608fb713ec39847d98fb21f6a670cbc91265337e3fa8cdd8dde1d0266dc6ef0e8932ce37787f50e8504b60858a35020200a401386550ca618f40968a5d147a218444b889b1966298452c847908fe324c51c8a3106ae11541dd837907ea24c451688b1064a254c2584cb3912e226c5308a59111a283c45c8951095612bc22a8325196628c266cc30f0131335e4a984aa99ab33444a94cd38b4a222263acc7510cd33465038930999f32e44444ccd940e26ba3edc7db00f1238e4d588e29997219c3fa8c6a999331544454cc78fea222a662ccb91119330e3ff874899831ad465fc4f70c5124ee49d8a1112a132f645989f491cb27fc4724cbb911632e650788b913e2219a65bc955196b22cc4fa8866996728b4658c75d18e132be0e8849e995b22342d6888a919302140b188c911cf28044734cab8f5a30fa654cc691119329e3fd8888994b22e4651ca0f111932862328434993f0d5c1dd4c1d990228b460e8a50993b283c45c89d91049326e014802708aa0de44978931193624ca640c7530eba29445268a3d190214443778a17181a1d1264dc8b9116222cc50789531412222c254881f10f1326611987550e65325e4fc8c0d0e85325627e8078992721841a783f107753246222887a991f22d44864c8d89e218a2645c7df00f132264f98c87940e2812642cc67125d320e49888b1121209da60ec029004a320413b8c1d141d320644d888b0fea296263fc029004e0cec1ba839d17ba24ba63ec9af0e8631ee45889b898bf317c4864c778bfa31da63cc8b9141e222a63bc6a30d0d24e645b893898eb27cc503893106e931ce1a783ed07792636503898c98e30fec4384c6f8dde0dd438c8c6d980a24d2635c88b18d327c4633ca11141d319662189f098c727d44fb89dc98c31bbc38c4c5f93c227e2481c9ef1205317620a89459172251262dca23143e125c24a809898b300a4013837498af13ec2a24c5593ee2852629c8cb12df27bc4b74c518dee2142627c5090e81305660a8930989b17ac5204c4b869e21841f883bc9893092c5284c478a2e1bdc4008740922f23ac4e98916988b0cf42258370988728444db4c4190ae2154316862f070e06942ca8078987f1bbc38b4c3d8676283c50a88b9116624bc4a8893f06e612ac094839e98770bb41504c3992ea27fc4b14c378e6a1ccc2cb87d700f130d639a87330b2e13fa619c2b50f2d30c6378879b0ef130be106838a985b1bc43d1877698571bc43d18bd50eee30a65018c279422270a612c6f10efd308e2c782db00f130862c7868a983f09cc4db8c1d9422241a60dc85d084e1a1a60cc70510bd305e4d78c15940e27ca609c11302222f42608c39d0e86303e4a08c0d93c226f2605c20d0e6d302621a81d10d0d301e0bb8686980b22d44d94c0382160e7a600c24b07392ffe458893106e52ff6451800c97f71cdc3988753046d2f8e006821b17c52fe6358807897ef11a45ed4bf58f221e5c173858f00f12fce187820a97e3232445ec065114a22f25f7c7ef0e852fb644f800c97d71c1c2b5879497d31c1c384802097cf037c5f2c00d17c7019444f89ff11752f861ce8bdf93e22f76508893a97b71f443e7807897b3122c4454bd78f5a2f5622a887897a714742b284d697a3093c1288bcf801a02144518a0111912f364648084979721dc5e4c8b314112f1e428886713ca28444f84bc58996131c3c74bc381de18ba5e0c22507112efe07a862e977b08cc39a4bbb87ce2c025dcc0f701ea01e455483cf15692ede5998651166d2ed61e883dd1631) (ReplayFast.packedGroup 6 0x342c38a4e09834218b2703c33d06e126c620986a7136137263ab8dc89363104c35189b09c0b0c944164dd78156029428485111bad37463778dd09c070e0439a49b195c22b0456880ab014a29a4045868f11362b647018abd1c0a2b3437787ad117221dc2848a090a7a27dc26c89b10e2938163a885450a8613bc2914e038c962b124c7c9f7131d38064fb89b0937b26f450b4dfb890a37ea6ffc78d0d1937f619284ae9bf70cec68c83c51bed22e63d688b919bd25ce4fb897297d302240348a2714d22fa26fcc6f70ffe361a6fbca09127e0e7a4a1c95b128537d63c6843a97d308245f482b89be7033c0bc4df1810e019c1ab835b02f137be1a7885e9a3f1bbc3d68d1e9bdb0d5c42f4ddb8fda1e426dbc6ed1b6e2b426b2c4791115104e033806b08262b0436188971aca2b72209c6b70825372605580a514d2022c2a1854509da148a6e3c6ef0fea3156428888918aa27a26c7caad0eba150a4faccdf1afa2232209c9f515921a3c2098add1b1e2b12209cac5014e104c1e180a50caa2aa40a880f507ba2ac2209cac915c227d43478ac51b1e2b7443389f3140e281443b887b0f3210f42094d8f95c22b3444d8ad90f5a1b1c6c74db78fea1d026cbcda91921358e3f6888a9ac30d4467e4a0f87ba358a4facac900ce01ac3b986c30d1e283c4fa4c578ea2315a507c43d158a1b1c570887b1406284450788891ac22af43288add113635ea6b0cc570e9a35ea4facac515921b1c2f8806700d61dcc3618ae10d1e358450a8a1313ee281c4fa8a05133619b40a98db719222ae41ab8d191562365c56e889d1b8e37226cbc86107e221c41c383850c461c8c42f4d9388f2121423f8d969ac30224043806900ce022c035888d1112307423c847f0fda2ad455c8357086610d40bd8d610036007415c856d0e021e3c42f87c110c222723b9c89715ba1adc6ed44138d8e17c44f989f513e2281c4fb8a11133628543b9866d111a0ce40a984790826364a6f5ca171056277e4f089de9ac7358c5584de986aa217a6f3c74d0fb5379623f888a9bc7144466e4de18f363542303c01b003e181a6efc84d073937761cf8c130739232e4658084937b27844de87409bb735945604dd98f3a21da6a7c01d02ee353a6ebc53d157930a661487789bab36a468c4dd390ba15ac5f584310d1937463d687149b9f029c05283fd1b65373610687169b97112c43d4d6f87ba219a6b1c3d107d235bc55a8aa9023203d46b148b19162281468c4dc99b86315e05580a518ad371e433865107ce371a45cc9b71172280c43b4dc7957a1d6c5564dc58caa2aa26e1c65115792f2e43387ad179537066d4887a9b7f310c5014dbd904636ee5078db9942227626c7cd8f10ed36de55a8089010e127c60e8a0f1172280c43d843d08aa11145588ab91b6b0d4421a4db381ea05426d8c12d10f536be43b8dad825a22226d5cbcb10cd36a665a8a089b1f363c5014da78fde1bdc3a04c338e1230ca6d2c33b06e1368e0a9866c9b4303bc1c54d9f880603d42024d9d9ae2217a6cdc219187d366626c853c8f131e2421d4ca3917211e46514d9795722ad41ab84349b2b20644244d93886a2ae26c8c7ed111122ce4dd88b3142a22226c7c8b9141e35e66bc88889b1b205c3c74d8b8f321c52629c51918a602126c4c0dd06e9361e12587429b0b092c428874318f731ec4f34d83890a30746c0c39d1aff285449fc9f7127d35f650a89e593ee26ea3b9c99913ca283c33588511112151c37687730fda1e3c56a4d7b95b235e63fa8ad09aef10fc20b4d75867635ce45c89e510a135c600d801d0e1535be05380a507860fa40a78aa89adb2aa43278ac49ad708641bc4d69864a09e26b3c4d90a1214f26b2c64d1589358e05380a5010e29a408f812507de05426b0c08700ce357e068817a9abb0c944124d5b8fe222226acc3f50779355e21e88849aab305c38b4d538fca22126a8c6f10e2d353e2b7868c92b3286c25588b7916e25626a6c7ff0e81352e45989b10e2d35265e48d309a8f042c1a1839e9a8b09ac4124bc9979226c26a1c3f1069e0e126a0c7ff0e8534fe27087149a7b17cc4504d3b821634e623d839e9a6f1e644424d3584961d12699c6f10f4a139438a4d318f4621e2697c6f117fb1e6c38a48a39402228a452c8a509be2ff25f8cbf1010922be48d8553115e25f2696c33b073d34ae3bf87790af6154a694c7a317a9349e3ff8a2281b7036c1b94d2587ba0cf421f83709a470834690c799187d22ee45d806497972f2c4fa4d1f89c61c5268ec88b17db11e421948a191422fb268dc7a310ed346622a887a9a2f03741b94d158e2a344e5e589b09a23021440688cf134e2752687c29b053e19b4335815902be15442a48be4911f11fc447497593fe25d2239c4c70b161412238c47300e611c2686c5fd0d0d327e3778ba4993721ec50188b9141e2f62640c59509fd2fe62ca850493871acc5fc487d90fa280c45c89c313ca1ddc3338850921b216431748b584ee243445a8c7f93f2219a63ec64d1481262e12c82929263262c4984c4989f618ca620ca550f462932511c485111526be62f827a931722c4484c9f310cd0e6e3fa8cfe84eb09041de402587362974012827510c20f1451a427584ea0f6451687530eb229345288a5919c626c44598a0917ae225c5304395825a21da13ac3c310e1)) (q (ReplayFast.packedGroup 6 0x8e2531c5fd0ad6158c33a85010c51292e19e83d904320dc2513c47b079a12a250fc56b09ad28463a88870940f1e3c16d879694030b5c11b493b868611ec1e6824b073a24ec25449ff842e30fa010ca5b004127de52389f693df290c4f749ed946e27b24f5ca6313d527a652f89e893c3295c4f049d3947e274a4e6ca33139926ae51589aa934f294c4d3499f949e267a4cdca2f1335266651d8998932f292c4cb4989944e26224bfca2512fd00fe016803e806b288401a494f8046253a11ec031047902661808ea880a300b4028404d805a0132027c02d009d006600c8098802f005c04c4015802a0262010ca9d004127de544802093df2a1401049ed94f200824f5caa5004127a6550802093c32a6401049d3950200824e6ca75004126ae5368020934f2a54010499f952200824cdca710041266653e8020932f2a34010498994d200824bfca670041023e0478020811b02340104045808a0082021c043004100fe01f8020806b00d4010494f943e0082048c09100410106020802080cb253c032400d929e003248dc94f123502164d380849157269c455497b934e25ea476c9a711d923064e988c0915b274c45648a993a622a2469c9ef11a5229e4f788a691f727bc47d48e193de238246dc9ef11b523be50088ee92ef28044e64961940225da489ca011225236650088d891ab27fc46a491193fe244247fc9ff11fd237e4ff88de925327dc49448f193ee23c2060c9f70181257e5038e18924b281c492495d940e266a4a3ca07128d256e5088998837f256c0df494b92b6252a466c9ab119923164d588c4925b26ac4cf492b9356265a2d7c9e10b5d130e4f084c290a327b4428492993d22142493c9eb10a117ee4c485fa8b5f25fc2d744c392c2130a492c95d098523c64af84c2869b24ac1a648ef924e0d3246ac9250699234e494834c919f24b41a641bf91e206fa466c8ef037d030646980c0918b23540604085919e0212460c8cd010901964628064917f22fc03248ad91820192006c8ad001922ae455800c915322a400648a7914e003261ec3c91879342e3778d0a982700e46094bd180762f42068c0cf01a1353e3028d4e977300bc5dc489f8052227a712c6ef1c493aae3f78d0099871bdc6614e6187fe3982650c3511941045e01c8116864f028419341db813e076a071c02701c508860148220843b00a410e421f8052087a08ac0390229095601d825484a700ec12942578076095a28cc03d0a31146e01e851a89d300ac27444e78056139a2e7c0a30b9d038601380e0847b0b5c11e4ea981523aa2640c03319012fe60198bf88a470114291451f808a147a290c0450a41140e019850280a300fc02845e58156179207cc02f01f103ee01780fa81fb00bc07e433181520cc219ac0a906690cde054833683c7029c0f1404d807e0132027c03f009d30ee1608c3a823f010408f41238082048a090c041024109960218264824b010409244ff806613fa07fc02f01fd0cce0548332847f00c411f42638086098a133c04304cd098602182608a0b00cc282450180661402283c0330a0d08e60188238847700c411d4237806208da732c02f1cc9382e2c58e0a88e700cc239489f8dde1be437d800d043e227c4ff88f89d530b541994ea780ee11da752cccb16e53a8e2b4868498a336ec44549e7940e279c62845278a4e208a750c04b0a853a7e2b485c49d3b1d4c4384e9b8792300a4e4c9e113913a6636286ea9d2f012c0a84e9586e224ce4fb89329d271b1c5b749c5940e2712748c2a506293a3e27c8738940b28144f94e8d839610d2745c5f116d93a263e287c700f13a1e1568432918f231c0424e858aba1e3a741c2db05713a062ca87369cff162c39b4e7d88ba21ea73dc2ff05fa0e7273bce7716b539e60c78372918701944d388c29cef19445b64e7583461baa739c85d086939c63ce88789c7738ec4114e6f9ab639b60968dd89cd71bbc5b848a39146003267accf50865259e4f789669cd310f4219496594022592733c79b16e93996062819501f908f60fd823c9cc714242a14203840608042194e618096053a72fc04b0a89397609688789cb710f4502ca07140a21e272cc2d70865395e12786fb0e8539562ee86ea9ca71ffc4444e51856a10ca727c6c5111139361a884329c97136438c4e4989de1cc2723c717104a1d0c106831704820a32722c5091b71390e5b6865515d9390614c8c309b73171c29e49b79b7226da71fc5f116dd38f64128e3b90f2321c4ed4d9d89f21cc2676c43b0866065c5fa47e38fae33b23f0c7e100ee1f8a068c0d11b3925ae4ff896a937727dc4dd874289370d0c2458416893301d403987e4877f126c0498498876f0efc42b83b69c73124c71bc6d1111938d66de8bd89c6721344de888a9c631d1c664ccc9137538be192847f0951357e1ab885f086610e424b8d5e9c5b30541b84e2b8d821afc03c46bd8d761af403c4e2980ea01dc2374e2783a21272712c86718ca1d12711c389070a068407d4e21888a2d4a61acc351c3f00cc39a4e1d879a386e1a1847b073938664f3885098231bdc6084e17844e1cca66cc04319b1385601780330c5d384e3a587389c230cf419d8b3098db08646368d9a9c1f1a1c34484d30add383637786f1174131ee288885118f61d02463c9ff118d31b663683709c17131c2b74d0b8e82) (ReplayFast.packedGroup 6 0x10fc43389f313e233444a38c67088e34941b98417082a32b4445820f036e02c40c182f9010a23045e688a3123223ac1518f3302c540c61ec9031206711fc8148f1f111940c679e8baea05f2ecc816cb890ca22daa815c5630bc93ca6794843f1f9b25544a989511266251c63384471c0e105c7e68414a05310fc79350278caa2e22812c6a30bfa3e72794c43f1e513f761ac8fdca0471134810c7b510f1351665987ad1a8a30fa80fc7ab10f1355e3478d569dd3092c774501d8df609143a1501b8c52406626390178b1614027b3c8531ecd40561518414921b1d4427d890d0e69404e35686289d031c0474087010e6e1ccc418874d178a13fa808c0d50c61403e079862c9fbf3f7c0ed500d91d624643808beb0f2a158c802820d06ee03643098163125202047d2c1f71f49402e49983729f2b08647ca8f889f9b32b4445820f036e0be45e687f11f9940262c5868a9f933f244455007990e24f2802c7330e6e1d4427f500387be345a670cce106e526f6404850f137a33aa800c4fb0c5d0c8619087b510493ffe050882a9ffb264c3244ffb90c22cf279aca511e693fe606a8fb69fef11fc78ec43f1e393fd6763868a9fe716e42b74fe19fc21a127f8c7c10e613fbe50087949fdb1bb43a14feb8c0a0d6c42f4fe997561bc45ce45cd8b9a1e7c4114fe786b23f96384885e98330d6460c4fe38cda15e43384fe183961a2a7efc8c111ed3f7612f83b89fb7065406280f89fb306543184fd7928e254a7eac7f517193f4e125886717be3ba273cc33d1cf1232619e8373082e105406c81b711913f463e488849cf3112473c4fcf8b0e22f27e6c91305453f2e3e4873681b70cf422480da9f931fd45874fc785321e427e2c44d10f20b1c20a4fc38f7227fa7e0c3431a713efe20a84190696058a5f0c24b17c2219a7decab1002a006400b89cc9f7704b44464fb9836602dc0b14fb78d1e18b27a8c33d1ea13ed619e844b1b9621e42c38c5d1f6606140c7841706e624cc4a44fb38d3e22b44d04fb1831e3ebe49883729f5b005c4cd4fab802e27a262ec33d18b93bfe77f80e29d8b1da47624fa9979221e27d3c7010e6d3c2e7858baa9f4b1dc41514fa389f61ce27d0cb791f3f17f43164f9d89f618a27cdce07088e3e661078be49f2f13d43144f9581b20dda7c7c33d0896230446388eb1f1e372c43c869b0d3a22ec62ec447058e31744974f8f867a28245018933128a3e3c20b4f938eea0a8a7c8c0df06ed3e3e19e8f6506e603640b14f8d981a249a7c5cb2b0fea2c9a7c4c6f50de6228a7c3c5ed0bde228a7c2c7010e653e0e10082b69f030274050827a9eff105c7bec1530d0d3dee17982fd04e512ee25d895e9ef3054c20b48e1997a252208bc39f1cf6238408b4f779eda0a8a7bac5e71ae53dce271871c922f058c48b82a29ee32e6c3f88b989edf09046a04f6d8bda3dae37e89289ed31c247b3c2ab0f213d9619e84491ec7037c1b94f61803200540214f5f8ef215ec3bf4f5d8e021f3439b4f5b8ffe2e9a7acc6f10f4a1de27abc2191eab24c47034f5384321c727a8c3731e9f035431648c985f223227a6c5bb1c153d2e2fe86ad0c593d264a58a1a9e8f0f84223c33d088d18561ba884b0c2a1c627a2c7f517b13d0e2848cde9e8317b42f788a09e7f3ccc4af85f98bf2229a79ec47f1e770f9c6624f398f7a01944e84f379dde219a79acacf15262fc2799c6fd1e6317dc4af4f2f849209145e74f2d8ffe333a795c7350e620b9411b4f29962a3c745d74f27864a12a2223c4471e4b08541b84f23864a20aa790c97511753c7e45b8a1a9e3b0c941ec84a89e371d445b14f1991b623a278bc3c506e5315637b87ff18a93c562ff84f509ad3c4e5cc86f7172d3c465cc87ff172d3c3e247848d17e13c3642d83ba9e171ffc5d24f0991123c1e3ff8b809e0b038c45488dc9e071ffc5934f0182be2f9277fc8db117d2b265648019002a005c4cb493b864a24ea77ec6ef164d3bee19e895e9de33bc40b04ef98f4e27fa470c8e111953bde75f897192be284a28dc03d0b4e146c00689709deb229c4bc4ef38dde257a778c8e717993bbe1f383dd15fd3bb64338eeb9dd60f541f08b189dd72bfc1e58b00949710fc5254ee986860e72773c2a70f253b962da85bf0a853b8e15a8cec87af0f5c58083eb15cd0f5e1eb83d515c53b8659f87a316753b7e0e5817a9dbb1f8c03c8edb89fa1cda76cc30d0622082a76bc2b51d121e4276ace890f1d3b4e04b85bb0f2e281c15b4ed1839e048a767c5bf0a45350637b8d409d873b0c766c47f11193b2e75f8b411ab62cfa764c7ef0eed3b1e0e581789d8b38343d187149d8730745984ec18de21c52552caa517521e8c5cd4e1f8062387a75fc48b11193af65a88b3d0686122c20a4ebb8126205a75cc031005e0e2275bc70906a6217a75ac83110721e3a759c5ff1d631c1c42f4eaf839e047a756c4f70a793aa61a9885f03fe0e12028c0a500a1386670c8b01079e2b8a70cc3e5079a2b9a552c79d0f5a2e62550cb3b14da2c6254ecaf102162ce254cc7070e12008254ac62f034618a2548c3550c02217a546c4c709e229e2534c01b06aa29a2544cdcb10ee1eb45924a8599c221e2540c07502f129f6018802f071929e63c78a070fd529d63c88a718e6e28060fd8a0094db08646224a6981de299e1c4838705c6))) (q (q (ReplayFast.packedGroup 6 0x148a86cc5150a2e2f3a86bc46b08da01e2865c2e3219543560b7868aa1a7282443c50d18bc6150a867c4c50a4543364af893ca197065c23b50c993721d0a863c2db087143161cf8bff97fe24f2861c857086a10ec16c8476a18310d416c843a98db0cec22a8c6ca17f111449d4df7821637da85ec8232177318c43350b983821baa85bc2f503de0a8285acdb508720c2c74150b384661cca858c45507b2086485150558dda216482a8714a15f121419d8df717a916963d683251426285c64389df0b4a20b2856c6f10fe21c54855cd5d215333344ed50a788b2076425845a58f5a21e422b8459088a21dc852857f0106167c2d085a50b463ecc45d8d5d0be223944ee89db132625743388161016e1922852c87910ee116422b857f2075428e700893321431c5c84fc84d06e1298e2fe90630d463f6c3438a630d1542761f8886118960ee40618497023d426e2bb84e6a0af415c38a50998dea0cfc4944be384262f8a6a2c45b11731ee443c45278dea0cfc4af44e18f5a1bbc3fa852709c21d0468588b9137227940158583199a321c4ee8c3f10f23ffc4118191059e019466989870a5a173a270c7f50a4e222437787ad09c216ac6a289dd13b63804643871510ee12d484c896d0c76146284cc58312ca185c273509587e20ee2849c03d212935163fa8527111216ac270803d1116424c0de86ef0f5a3ffc41188c71302351438a8c05141621dc84bc57f0b9d35162d5857d0b9d149e3fa86ef0f5a28545098a171c02279464389df187e1c546718cb31a8a21dc43c8fff059e079c2c18191118623f45ea821c89c31fd437787ad09c2222450a8a171c02277c293871489c3144456187f50f5a1384295882289c300f43fa86ef0f5a27744ed89d91c02321c6338c3f0e2a338c43b887911160b3c27081912126425645e908ea1271fd43d682fb05e232cc848c9b71049423e2d5908d837a2f32845c0d706820dca64ac62d0c5e069464a50898eaa012c2a04bef8dee2fba843c72b0e5a166a842c01700320102841c6cb19d53d5e1f08f56a10300bc0198632a0ff19743298b86a0f319545ae5077949e1bbc529506798c2415626c8628a0731b2c44450378d8e2dfa806c65b15e53f262f5866c9f6b2e543638b889f371fb46674f9591322e22794c899174d305644c8b94841f1adc3518b9483ef3ca40028b1308fe07dc1078b151f9218245168aab08960cf450a8a131266321c4a38dcb10f2408c20a84170d261a6c34e87990f5a1e7414c8b0b115a230c586900d162119a660a8372841f083c0fbca6f145a2aac0fb866914263f227c7c1e905860a8a0fbca2d1556112c19e888d142a284c4998c87128e372c43c9023082a105c0c287b30f5a3ecc45688c30cca237447e892903ee087c622837702623f327bbd0551415083e3268b0883db07b410f40059e524204107847f000931e663c8a02800b0f640024c5d9f2a2f32334c44b067a321c4a38dcb10f2408c83f84170f66111e0c28fb2800b317433484471eee00144978f9a800b372c34e90230d36230c48c844b10f21e74349833d128a319c7c78415209a00141514f9b888e41dc6e544479eee31742234f77867a31646688953206d317656787f518a23ffa223c4470cd340e450644479f6a1b1c543907e841f420423f8ad714b22a6c33483d908960cf462e8a09140624cc4a28c67188a0dcc2238415082e222c656820f01b206dc17c88cb010a229c48c8f7698bb112c19e8dcb10f21a6c34e8c5d118622f44e78f9b0f7629b4497894518ce105420b888b195a06dc17c8bcc9f370cf47b589331eda0dcc06c8f9a9ed7252450a90788cd30f645bb8ad714b22a6c225833d20ce28245018933128a319c6228373088e105420b888b195a083c06a80b1036e0be44658085114e418c48c8b91054619a47b5506795ae29648338fb4a10340cc225833d1536296456b847f111a28545098c87128e372c43c8fc5082a105c1ec81850b0e230c4e788bf1266112c19e8a6d188a0dcc3dd820f01621dc44538f3f1eda3eca83fc6cd0d96112c19e8dcb2046198c34b8699082e22f44a58bcd1436413283ec6d1170d3e3e225833d128a319c20b904d195a06dc7c7507b8d9e2e1a83cc4150ede222a83bc33d089618641b9507596ee41ce3268b84a0e30a8c1758816a0df1a5c34c8f0ea0db280c4ad866aa0d719345415069929628327e6c15f02b2038a794cf291f9a225c58b4d1787b6345a830c5e9160d3f36794833d20c2225c5518adf176211fc21f83d91f99419e3638b84a0cb14cc2628500a0c717f4351862c935326a436950619e52225c5d8903387b240ca6f0c2191bc1417e4448d5b0fea2e82794cf29162a2c4c777847f19723f2282ec9810b9d416e6978ce91ab540a63268b069f9b3f348145059881a222a82bcc05124d41564ef8822a0a72d8432b8b70a0a3195c5b94fff81463ffa827cb650cae2dd2826c48d20971ff44454c8b8fba322a824cf8104322b2a823c64d16b5411638087c9006200cc39b5043805e00cc52186b70c65410632b8b76a07f1fc4445503d8c9a2dda81dc5cf00ca261a7c8c6710cd6057c0ac869117c9112619e84491f2140d632a8b84a063196c5bb4f29867a0f64818903520762a7c56d847f1e5140ee43389fd207322dc81bc47f205140d61ec833d175e2a6c52c8ad708fe) (ReplayFast.packedGroup 6 0x21044cd90e910ce27e44ef89f3190e385401083251f9620943f789e1208a444a7e5c0130022003c420899b1c2a008419290e9134a00bc018843d0716273422a886713d627e482289df1f9538560098011001e21044cd90e9134a00cc01780311c2a1cdc3cc87d313d6219c4f98c8710f22f5421e838b146538560098011001e216470a8a430cae274c3a6910ca24b0d044af50e9934a0f0c1f091249f97295c3f78824908300440078013004621041f98a3fa29226aa420c033005e00b40188fcb22661d3c39a829710b2210451f4fcb8022003c00990e9139a0f747e589eb08aa00840958a05940a219a7e5c0130022003c7e5912721fa1d544e950e980462694017803107da0e227e5c7d3226528de17d8a3694b707c40f38370946f0bbc2544a258e023f2a510c3470bde257a4a1c0af17c904ae0098011001e43a2011c00f0022004c0958a33146e250c1a1899922be27ac4d2802f00620e241c5843d0046008451090e910f1288651b848514b604ac5198a09141a32f445b88670952297c19283fb145d008e0958a33134a00bc018838b087a28dc00780110026250c1a1899922be27ac52d802310f6282465e88671441008e0958a33134a00bc018838b087a008c510c89b14bd008e0078011002604ac5198a3712860d0c4cc915f13d61a3c8408a430d361a742428a5b144a2884011886713e627c44fe8c8718ce22dc43c888b195a223425584a905e606c41668bf0a2bf26940178031222f11941c5510f82160e8a4a1ca37090a250a874c79d0f5a43a44f08701149d250e4a18a5b825628cc4d283c31d71250e0958a33134a00bc0098011001e00c4887893f128625544fe886714be0e241c583fb087a266c25483251136296a887ca37073e0e740958a33146e269401780130022003c0188389222e28ac1fc910ea22f28dc0098011001e445a8abc69310f53c962288f24a2a311441b8914d859212a28a3c2b30875444647d821e9c7316ac3a048b19162254a62eccc7134d291e18487908ed70c4c24f412b801e004c00889f7228e004c008800f148e28ac8a8914d07fe266c0958a430bd228dc19d83c5090a455c4f5915d111632b471c876b22220e723b5ca2514422f344bb8455004624f449f8c8719a2257c4aa8bd510f60dc43b58c5d22aa207c168869b0f7544460098011001e291c515914d07fe44444cd515d88aa121419d83c5142a286c8adc933127e22dc1b8839d04d645528acc6930d8e3eec68c5157912e45428a3c0130022003c5238a2b22a245341ff899b146e0cec1e284810632091c1ce893f12aa451c254515588aa12a28a9c2b9087145460958a4300260044007864d13d1453e19d83c50906044c1cf4f99842a3e627b1c4531ec504ae0098011001e182482189eb21021a8c4cb85f11c2a4204347812aa29b00bc016800f029a054483bc1c3024904ae51b83c50676375452f885908aa34645048a0d127e24a445b9077146e0cec1e280330026004400780310e6a1d2c3a98021134e266c192824b096204ac1d0514b911a32b44d451498caa27da523ca472292193c8215149801e004400989eb146e291c08591490d1e37ea8a4ca47006600bc319864f1485451e0098011001e115444b89eaa28b193c4fb50c9849643228a1c805118d450666985ce97db0a645f6449389260e7c0dd888ca27f1edc7a9913d8b0621da89dc0b102c144e618482b8a043116c81041078926041c1cf51378eb6443289ac7991b554436019802d221944ce01980310e9e1ce2898c5fd0c612536456894ca25f1a6c43b512d91923eca895c4b70aa544a66068c7e992f092c1ea8c9710cd449e32b9042a24b3ae45195123904614ac3a04d858fde1bdc6c251218ff61b3c4484189895e0624254511f93e2319c60e4e7b863a39ec412510fa21e266a874c033006243a288ec21b08a20dc288dc4911cf6222a88cc2b30f21445e08589f682570754080802f005a04ac0a48a2aa22b12141ce4a3f8c5e15145218657147d28ee30e8374934b004c008800f10ba28ec4d2511390f227aa888ca37221f092c529510d8bc61512885c2191aab3554433510983a2072c21b4a3b802600440078a3b13d2441e32689f6934b38544f746d39182269432686d2a20b19544d5510391f20872880c6f30dea228287ec06f005a00c4149829706060cca637c21918dd43ee4ef8824a1f30c9413950f380260044007889b21e543d622a90f1864a438e3fa8e3c9c3f43e40104a3b802600440078a4721c6290c51d90f4950b07543754a7d950a0dca51dc011001e004c87889cd112e27ac51d845507fe266c1fb8a3714fa216c44d886f0042387c2428a4f0f5a43da51dc011001e004c87889cd112e27ac42b802f005a05440a688711136077c010812506ae28ec87d81f6a1e3225c87e90f1145543f687190fd148543fe1928a26a1fb193c5234a7d912e01bc03683c321fa28cc1a88a7ca1fb0f0c00780110026225c4f5885710e2226c01083d9145e43ee3a98a4f21f313844d350f784320c948518955095143d632789aaa1e700842708a52a1e301bc036835107fa29f623a8a7ca1df037c876c4e509be2f92875c325133543a63cc87ad0e6e293a873cd73140543962dd868aa1c7217470a4d5184363542870c7cd0f9601e286fc111114d43761fe90db81ea0e1a267c4cf0b66)) (q (ReplayFast.packedGroup 6 0x1fb423c847f1b262ae46f88681086605dc5f4878e813727c463389f9181a1c3453280ab014e026c3b988990dd62b643b086c50fea32cc66f8269112228ac28b8487236702148d8c90504a546be05380a50112021c045886707861954554815101ea46b61ee8fbca3571f2c279878f0b82135a8d4c351069e469e2228b30a34b119472651a38f361dda80bcbc5202d46865988df916a5467e50d88b70951004600883bc9faf11ec1a18a271fae10528cec2b50f2946561c48385034246528cdc351070a4666230846300f1465e1a9870507120e1439987350342165c8cac2e700f12fce384878105ca2fcc676519386ba0d7c4f6518fa31e1a14343856902ea45ec8c8c2b308660c4c3c8518fa31a0acc8c786810ad210d40e8917aa31f1e3c34585c302ea45ea8c6c4390d021e52825c2f12095462e43b887b0f66113c45d518990ae10d421d81a505b201e28c3c3fb07fa0132496c92d1431318e192886718c620928c2c7050e6d460e3808b3b09c22cf28c0c6050c0627b22fcc599034a01e22fbc5f70bf145fe0c9817a9de319c433581b5030a3bc28bece011266427c38c4d3f8f6e34fa8bdcab5002e005400c89eca2f31c0c38289eca2ef222c65681b105e62f328bac02b00521c72510ca21068a229a8b9c06513a21eea8b8c70f213d45be4338c171a5d43962fe90e51a193abe0668eaea2db2aa400b8019002a26aa8b5c33b078a0e728b4c85d10aa0ee41de81cd023d133e2a284cf0a81459e0d080f8a2cb1fbc59451379dd20e741cf824b02162bd2774cb811dd22d2a86bc32317e1003e00790d6a10b003c8424c8b801e322a870c00f21c132560078c949ec3003c7b04edd801e3b7276bc00f1dad3b8e0078ee2811f003c0474ed5801e3b52046c00f0119010600780408123003c0484043801e010a022c00f008938ae0078e2a8fc7003c3f146bd801e1af2676c00f19d93a260078e889c47003c71147d9801e1f624e1c00f1385308e0078c22986f003c61b4bfb801e2fea03cc00f00f12fd60078bf497b7003c5ed4bf7801e2fda87ec1a5033210da636c3c718d90dee2cb8500805f003c87e899f06f6262489b87d917b6225c01789e8a26f217435b89f70c5a03cc4d58655112e27a287ec00f0d6e0dec42e809113121f4c64587dd1f3a179431690fd03361baa87ec00f01220dec3e487dd0ade262464586b710ba023431681950d161b62846c65113a54206363888886f71adc44b888506f627a279fc58b0ad93ae616f833286f72174316837b1d72273466883dd12113ae621e833901aa0dec4e68e5b87ba0dca716c19702f1347637b892897c70b5c15b4a5f833205ea521c3cb067638b44334a3f8b464232017c02113c21fc43cc803512fe253c378802f1ab6222c0de8a3f10ce42f44f989f919a633344e289df0e2e1c543bb8c31104a07a42be84b705ee23440428bcd119625f448c88a30aa630ec1a58f3e947f003c4f087f1111611e4021804107860edc4cbc48513d900be0078045007e285450b8e0113be1c5441184d90a5a00ba420c00f13122f6c236889713d221043e18021147e219c0958996947f0f0c1f4838701e226aa4cbc9f118ce265c4fb4a33890a32ea420c89713d21f0c0108351069e26644f6848b07a2219c42089f0945f0e1c1c583fb0471265e00789891bca26641a88465145e1f243e88bdb146622446dc86c5132e05bc21c878513861a22519c00f08ca0d44021804108f2121465089ed032a0edc1c583ed047128be007808f1d063472515c6d1091222424d2c4e509be2f8a011c6ef005a008c01889a4804730fc4ff8022934b3cbc5e68273059a22f2018c2491ef61d0a016c217004708445f2401384260cfc1ba401180e20eea007c02300260044007802d146600c41f883ef147e27a2018c9a5005b004c008800f00620f0c1ee8a5f07b628ac0168a431cb6274c1ec8a2f226e1d7487e403180260044007803113d2441c75c4e5b802600440078a4f8c9627da018c031149e004c008800f112e396a75cc0130022003c4f790811d72297a840c00f002600444f7908122ca27ac3478dd4a2cb1adc84051638d8e3cf28b0c1c7023d457e3638d5aa293114410d837882bb057423e81bea267116434c887aa24f1b3444651138d9e33aa886c4e10041291e1308311148d26964d28a32a1e71ffc4455043862e212213ac10104e93ae6008800f002618240188a4f2086396e87989ea9c2712245f84db98d8e2232017cdb913a500b6017802d02a21b9c84049a5934a3ae262ec7ff134d2fb63428a578b861e3a0d8c1af03622232529c305066521066338c5c82571fd44d34071861e0982018c0311082225c52f406f87ee047a018c011001e004c4208a5f14a627344f58031004201c40958753133601b687a89a680671bb43a184331cb626e2018c00f0022004c4f5884114be294c4e689a500de01b401980311c261d2c23b87990f821cd45ea8a570dda269c5058a030ffe27246338de50ef2222c5f68998a1d31fbc822c32508aa38f2529c023134a00bc01883f1071101c6037803300e200c439c87350e021f9a420c84114a53f2e25488791c2b321c4a94841802600440078841133643a44328033005a00c470a8021064a219c4fc89df181a3f2c3cc87370e721bb4380876714ae1fbc4158e450e813f2e0098011001e) (ReplayFast.packedGroup 6 0x5c7b05217846e1cda90aca0910f5484e43083f71421484610684d90e71483e00d822d1c45483622a920b878a3692904c43d1485481e1ae885e9b13006c07c4c838092320c6c45203869e388c8e7801b0021477e22290fea38f03d48e2c3f90711470e2258878a36f12148b54e15888a478c70a90fe9e2f07ec11c494d88ca221222fc94d08bd3a6e627853c9b9f03d43184dc9856a1e426e2c0f5071535ee22a90b121a531fe6028c7e98db096c1dc4c5787f203d474b4c518f5a31b25dcc4ab09620bc41934ae1803607e47114add89da18a256cc33b07412b5622b887895a31bd40f38716959b231c562c80b11160bec3b948b9889a22e2560cccd0e292af619d8e9a9573007407c4ab59afa2242558cdb111152ab6668837895530b3416984b0941f0b2c1934989891222323b9c6ef0e85104e11f820a81570d3c84a40a98f461bc46988717087a08341c240a783f208e2052c3e710cd026e3d888ba81171214377824b19921d0a044c7f118a23572043c24b1375019e8ef8ae1014a2b040338abd01362b7444d8c57236d01ae3cc8c0a80d3062c255406780ce2ae420980ab014e1bac3628069142a3b32034c06915ba262465a4069958a019c55c847f014e104c05580a515821bac362889b15b2283c8ef8ae1088a223450d88b700d201ac55683251e3a12a455880a91b9e2aa2035c89b15b20fd45688e9d0ee501a60338ab908fe029c20980ab014a2b0437586c523be2b844468a15127e24cc04580870db2418c06a844501122ad41a180691e2e3ef2034cab500d201ac6e78bb923b62aa2507d20315ba21ac6e291c6931302945078ac080cf029456091df15c20224043808b01362b7444d8ad900ce0f0c0548aa91b9e37147de887107b22622033c09b15ba35ec6e4806693132ab43a991c48ee7470c5664067814e104c05586eb0d8a22248ef8ae10116022404380a515822aa46e78fbd08aa019c034847711362b64053841301561bac3b98a15142624cc6438bd717aa2b343cc879d15aa1b642fe90630c52035407484f506e6262419c82b52319481622a8d9386760dca6bdcd7b1136364a901c6511589480634c869711792a3627a8a8c8827029456086a3082547fe22c8d6d8d3a21ea052c0a51b2526c626c861e814b35b48ef8ae10c1202ac05389b10dd61b1405283fd23fe37164308dc4a3ff029c6b691df15c218244d880ab0dd61b1405283fd11362b645628ad10c96470c55e8a1115990296044808701163ef405283f707fe2ad455691fda2ba3072052c0a7014a019c0a8814f018603f28fdc3f710e147e60a98db4a3ef0f441d150d7863a435a8fac201087547ce301885ea3e30f3c06e845506762ffc8ed40a9815202941e183e507b62ab45588ad109c22b341198753052d47be3fe8491111547b606e8378980f181460351eb845a0e2a8f4c48723cf202c44551e5891206fa4d9c04907ca26ca8f1c44510f147862d185ad1045477e44b8d92a3bb1fc46f251db890a300a8ecc56b0d09475e23f8ca8a3ab0c9425851d3902e1e42519c3d1146547462328d36a39f0e240618e22a39b134429151cb8696257a8e4c2cd0951207e3cc881f110a10f425451bd87820a041dd4db782ee10e26cac7a30e2d1dce3b98d9395ba026e04d8ac49b1f1a4c6ec4d158f5a34526bcc69310ed1dce0358859136246f45608629099647242808acd1b2a2b6431680d509b202ac0528089010e022c5688db70e12262407480ef15523ef46c98d79142a380449989e507b61dcc66f82191b1d36de5688ad51b2a2b643f791c9159a1e6c0358859136246f456086290996140405580a51b26356c50a8a1713ca277c6db8d5d1b1f14246c751c990b226c48de8ac10c52132c31687051f3a262455e80e9238f2aa46e4c6531589365642c89b1237a2b0431480ab015202240458dc9159a1c0439087251b2937260358859136246f4560862909961c346e48500a37f385425551bda37e46f48e2cacd15a2470e44b84e115c147062658504a37b46f48dfc89b15b146f63828703131201ac04587010ade2b544d888590156029c0448087112e2b843ce86eb0d8a356c5098c8710ee21e4349844515922ae48ddc1770d1546e64ed8c871bb146de56c8acd09c22b428dac4cb0a0146be265837a9d330d0c7c64df192be24f46014dd78be225c46dc4dc5814e02940438dc2869b22a41a64dc382a2053c06181248137026c5684d938156029c74c409b8156029c043808b0c9a19445608abd01362b3481286d908261baa532c0f50c591dce38c884d06e9026e04d91af0ee5026e04d84130d461dce3268ac0813727c46338865013622745328ab10156029c043808b0dd61b1436c88890fda1ffc56a8dc301560294045877317d3150c86785448ee71c3405580a5011601ac41c87730a7a2f1428285fd0c5a03d46e247738a461344266878e813727c463389f9181a27cc66686ef0156029c052877311321bac56c86c50fea32cc66f88910a1214446eb8485157a13642a1871903ce026a532c9f118ce27e460689f3199a1bbc05580a7014a2994570877311321bac56c86c50fea337c44885090a22375c2428abd09b2150c38c8213013529961b189f118ce27cc64380ab014e021c0348067011621cc22a8bd51a3234c423b87990d1e2b5437586c50db23074444888d156a)))) (q (q (q (ReplayFast.packedGroup 6 0x356c3f8888b1e0e0a640fd82a925c24b745c452e19bb21e74330877aa5bb4a9c2fe8b7d1ab61b2c36687f115862a1c5228edb02fe11a44428799104a1dec82583230a922fc276dc85900f2322c76d4f0788f217f430085ff13ee217442a8859086610ec21e819702f6071c7388b8919164b2c27e84850e6e2cdc0fc83c0959b17f45c292d513e2319c30085ff10ba216456689f7056a10cc21d92e519d920f696a89f118ce27e44ef89f3138a102430085ff13ee07942fe8b7d15862a1c42e870d1e0e20f45c292dd25c22e0c96f87ed111611e421d92e5832e05ec971c0951d754b86378879b1ab61fc43bc86cd0d9620941768bcd122630ea96fc85918661e445fb82e70b1e1faa96ecb8510ba10cc566c4791116297e3fa8b80907b17f45be8f0725aa27c463389f9181a27cc4e28c8715862a1c522860110ba216444c8b89159a10f452f84390866072423c817b22fe222c656888d02fe1fb436286cd107a2e0c37887a31a36201c34b8661118e1df416288ba907b216441e8790959b2b0c5438a451a6221e443d8b830f321ee43db86990f2222ec3f6888b11122e040de86cb15994b6e06a8632a5b313643194f95870a367c1c54f078c0217fc4fb82b517064b544f989c51e0e18042ff89f7056a2e0c378829918621de45c287a31f294b5e3788d310f4630a296ac86725a34b441e88b36a5a34b44969c3dd16414b461e186010bfe27dc42e885525a60ef48b480f5257a4b42969c25b25a30f9c58452cf8a221b1c5af4d11911632b468851c985a647228a6c2cf22994b361e6834504864452965c17b00f2072423392c9855210ca963c80f10220052962d2c50e0e1c244cd52c58f1e1e54186880f121d2fce074862c80cf019c5f945f980ce17e28c3c067230d46260339188a32b019c8ca519b80ce466a8cbc067232d003e033800ea10b019c8424c8b80ce322a870c06721c132560338c949dbb019c76e4ed780ce3b5a771c0671dc53b560338ed4802f019c00b401580ce005200cc067003138ae0338e2a8fc7019c3f146bd80ce1af2676c06719d93a260338e888fb3019c3ec49c380ce270a611c067184530de0338c36809b019c026404f80ce013a03cc06700f12fd60338bf497b7019c5ed4bf780ce2fda52fc4390866072452f52c3843630fc1698370a58336e45ca52bf80ce1abc3558078a57b21742ff860107120894020419f81ea06740cf90db10ba18b295dc33d07ba2f1a7d6c0f51f594ae645f8155119536563788d94a56f0f6c84552b58e061c144f452b385ca0e2a7d5c06700323eaa958c8a3117a0cfc79252af90b2165c2cc8630a55b019c11990b30e6a165c8ca52ab87a2219a954c85310aa4a4a8ccc06723313eb686d83891d1b0b8c0d28474936b0b9c172838c91b3236447a493980ce2f6c3c8490f80ce00647d644a183a23a32139c3c704961bbc10c8719135a26d45ee890f12720e7413984a106e14a9e03386b50d7201e2952c35b0036312c1f880c314cd4a8e4488d7d0ee52ad63fa8ab519654a86355868aa53f1214448529d80ce005400c8840a5371e543c7830d056d4a660338017002a00644cc52978f1e1e4c384929586160ada949c06709f63e743988735152a16641728078a523007c2b382b8a51f019c2b180790d5205a4343528d844e3b62945c35f06ba2732944c01d023d48c60e39230907b20f43755287841a0ba2942c19b03c54a0e3ce8b28a4ff074493f52818de234c43d18d1b100e1c5c69f8191059e22b445e89a1179a1b3434f527f83921a1a93ed0f3164d49ee0b78438a4f3012c6e152778bc61baa93acc671b7149ce2229156a4e323fc47c526f88ae0c8c254513b8cde19ac0db913aa4db012c29e526b839a034a452c34b114949a61ff8e96874b122c1a183a4a4cf497c592526590ee04b460e526389c22caa930c0bd02c1497e2708b26a4bb0a643bc525b9bca496609691e2a4af14246a6525589c6342a929cdad1a35494605688a0a49f07d4151523fa47e187a0dcc6d1111a06e4324524d8a22492e3ff8d0aa493019c2b5856302de05dc03c8bf3011d3c0e7818b28a48f2c6c922d1e3248704b476652418ffe022a91fc64f01c148f6271923b8a22342a91ccb1b06862c6269cc3c51a7148de873887698a32d545a78b0316a231445984aa195422c0291ac3c507b22c02919cb550f5a2d3a918c0cb02f148be3d6922d9a322c9268fcb2b163e2c9c68f8b1ca457019c00a9084a4531bbc38a51659656459459352279f1a369a912c25d0771488e0d08476a4430fd421d820104c12ffe5ff8c02a43f019c00b8019002a27aa90ec04b0529476e1888f6180ce3d828d7c04300820f02858d0b1161d00161348004a15b1e6c85645598e0e15628d5c3cf23b535463d38d50902b019c0ca80789027204c04b88149f2317ac7c84a21909a288287bc3d921ed00b6014802c934b00a44d250d9807a43620fbc36303ed3a063e08e809e5f00ec79745598ab246aa857c3c5215d42761ab909ca2170f848854a8d89962a328d1c6f123453c961ec8f248a3712f428d4ed38b863b4a6a6c6f71a9928fe0518a3ea11f00f4847519d8e12467284dc4b721353e961638fa49e2b1c0c78a4f8386123e0a392c725235d2f8e0fd8be2a43715042d98544a433019c00b80150032269a8b0c0cb22c133660338cd89ec3) (ReplayFast.packedGroup 6 0x4b8444e537188d201e29b7c6d7038a1baa9b6c3c307960ef48bd42cb85963eca9b5c16f034210e2942c6a30bc6418c94286eaa6d32f441ce510da21a267a9b3c5990f1d3b5603c85631da949ee8cc927aa6cb07340e3843aa6c70c3c24f5361838e032c092535f974e1a4c5c6535d82a23a74028535b84320f6413b5359a2521dca8ecc60323b14d5e3ce87ef0dee1d049aac779138a26e29a9c2491007200c3a152278dee489a88bc351222d4d462fe90e51c161a2a9a7c64d166d4d361ee8da917ad4d2e1ee8da8a6931d3c956534790b60e229a2c22f07193c060ac8f009e4f0f9c79353438232101a9a0c79d208937866f0879b21554cfe02183c0a67b112c8e19069082d4cee2258e70a67309741db53378db618a299ac56b0f1d4cce22a84aaa6630fcc0288148a65f151c335532d8b8607441898016a65723ec45f53298fc62122993c56b2535497692e8432a64b0c9471e5323833a078a990c019002a005c4fb50fb8f3a43ea98fc68f1ef94c763cc8f8486670a5414982dd06654c6e1a783ed24494c6603c931789fa18a298ac07503364c4e2f286eaa623388c07d807304714c3e953862ca61b08b41c44c8999123242985c235232a1cda984c05102994a3e36b928ea60f204419688489f9f079c17a82c31f9d4c163c9878f04120ada8a1c80722854c0e0788386a60319345bf52ff812e025403c817b0ad24bf419a87e105d14bf6422883905d14bee2cb8078a5ef4bdc34352f98bfa343497bc68502de158c03c527188aa28dc254837122a209ac7e7c25524e2087a4a1c4850e761be44a142cd88aa25545048a1522aa12ac5ea8d19059a45dc0c58fcea5eb180c30289a6a5e712a466a8370a5df0fdc1fa804c9d0f119c74352e98eba4b561fa8870a5a30fb41a79194a5770fa41e88ae6a4b30fa457b5201a2d2096c021494388aa0f1419d888b142a284c50d8933127e321c45b839d073e34645ea915106e6296c0c78587128541be113873494bf11fc52f4f098ffe22cc6a04a5f9e12222c2208b871136297c5c24f098bce17f47848b89088a2df430085ff13ee07945618a87148a285450989e5190e251c92c879920de21ec90086cd0d961a5c34c8663109a106416388bd179a0be417a8743170141be42c85e70bfa3c245c48a1320de11142208b870c0217fc4fb81e510ba49149008343067a2cdc59083f111362e143d68b7f045a1cdc3128388a4032df434c86971426251c6438a1515862a1c522841712523f140af88bf114e1be45c0506f990e32427aac22507093c262208897170d3ba659b8ee9161120f6116873688834b445228a87158617f45be883d169611045c492d513e6321c4f88c6713fa22dc222847f1922478c25584a90d2e1a648e488bd22ed103e50a8a13138a24a4207877891c327cc4f88c8718ce41344708f090ff640e2784c48f204641bc463918a91c327c4633904d13e6321c811888d195a1b344638bcd2402462a310c2b1002d11062208899107a2d2c30085ff13ee217442c862116420cf41ee843f11c1369614c820a8c4320f45a5844111322e14310893190ce27c46338a5f1bc9188642e8da4888320f45a5820d08822c841ee89311a49110630085ff13ee089458482291c5608343108b7f11322e1441e8b4b0bfa2df45618a87148a0f9c192847f10ce3cf44f989f913e227f436686cb199a277c63388b7209a222c2548189118e207c22088bb105a15f438e4edf90ba08a4235838a9b4b0f0c1f4838901ea2bba310c83d169618042ff89f70c4208b4590822716120f84106822b1c56179c6d28885087a3d526d2c22d16420cf41138b0907c21f245c18b81178f1bdc5e34621907a2d2c2f38acd1642369431087c917063b7c5c0462190b2221431087369dbf1bdc95d4da590b220f45a58acd164222641ee843d067a18042ff89f710ba23866d2820b053211fc43388e108293b6e12d87669b4b0f74120847f03ee219c12d89f1166e2f748b54acd959a11ac2368eda959b21741c592e70c46322c442483d8bfa2df45618a87148a216496a89f313e2321c6688c67107a2dfc5668f09087a369423c8421111632b444688990fda1b345c4887910f61e642c386990f222e0c3d5880717e1369696a89f319a227c4633883d16fe2b34784843d13f2303464386010bfe27dc5618a4510ba21646d2817f08d2065c5c4843b10f221ec15a81fb0f32161c5c187330f561d3c5c088bd16121ffc6a08d4d21e62224124908e9b4b4b544f98cd113e2319c41e8b7f159a3c2421e85fd190e4b4430085ff13ee217442a92e9087622640bd8edf1712071c0e0887b0d1e4bbc10681f9045a0f045908da5166d4bbe42c8c3725db210c37552e990b24bb2784c6010bfe27dc2fe885d10b23c24974843325db07ec1548edca5d311e4976920d887207240bd4f098c0217fc4fb885d00e63c2423c888d0d8a22649538b8925da10e40e4819325de08341168b2125d2005c24a920d166d4bc61de849ea5df217442c820b061e4ba400b52ed856a4bae5c190f317013c2630085ff13ee21742198435055e0ad40cc816703262e0c00b8f0925d3176c3754f098d8a3c22973c85d01ee0e2a972c8590e6e13f431092e1910a4b762348f0788ce01e2566cb85107a2dfc96a89f118ce27e44ef89f3138a321c30085ff13ee17f45be8acd1706)) (q (ReplayFast.packedGroup 6 0x4a941c3811f026a504aa0cc4cb10bd505e1a194158bd23612525c09327aa14e426c875b0eae11e467486c5077e292c9f0834f111a1b841068a15197a219c1e19413029e299c0628e22a827032c08f93d302a150463018605011d503e5cf8bad17fa2ec2a06caa510f1502e2708baea8132deca01c64d1711292e6748eef10ce27cc4f88ccd19a2319c4458f1127722d645978a4b162d4f562818507003a2a029c9c5350b22141a9c8c64d16f54bfe9808b70a50f19345ba4ff580ea01dc23a45338a6613142814413a5fe104c9fb80171fea4e449ea9286a7231c1439693daa50f3fd497f841327ee005c9a88423110a17f470586850d8a125423c84d9250e4e4478994030eb2501c5cf8bad176222343cd9392a80f2a944468a1514263804643871510f2501622a8b24a80709cc44693e5142a38049dc540184520ba29c8c86f10d23aa2943cff508264d4421188850bfa4bfc70586850d8a05bc9fb8017092a0c14185847909b233a49fd8a65250e4fcc3af84f700f2088c1745287a802136427b875b00f24a1c9c8540189b233a4362888d27ff28545db93fd997a4aaa9fdcca927dd3fd697f841327ee3fd400b53f996d22e1c3298afaa7ef07440e48d0ca7db2a949f68b9e9feb3fd49eac70927cd3fd604984130bfa006c9ea935088274bfc00f8ff508261c1439693db002e05d40e886891c16158c15a84ff0f221d3440b53db86ba0c3c9e8c2af0415104e7fa835d25fe007c23c84d90a0a11cc281807500ee467429c93d103a2005c66c82af092a4f6c3ae875727ea25349ef8412a7eb1b149f9cf1327ca223450a8e010e2a2a949f6cbad0f362ec29edc1d1002e12541578cd90d8a46741ae801b08f24f6c4a680fd27be082c106823f050e1d6c092814d27164fb49f793f1970e193c57d53efa576219a9f6cf1313e627c46668c670e323c4444853df90b22214211868aa7b74674362847919d24f6c3ad938b111a2854700864d27114f6e23c919d19d21b141ae93e1041a082c42c868b0846223450a8cbd1dda219c1e18384a7a346741ae8479270e1a243428175085e216400b8cd9092a082c10693db0eba1d5c78993e50e324f7c4d68bad27a22e9a9f2cb0d172e2e6459d90f31afa37e29efc719135a319c9ef93dd161d4f7e27090f317514f765d190ad17414f6e9eb875b11394f5e6748f1327be1c644d68c0518ce310c4fc888d26de4f7431d8b751a9a2dca9b7c0a516113fd600f801b26de2164390850508e601d47fa8684a6df4bfc9ed853527ca1cb43aa87510e9a4f5c70593e726de005a9f5c65b15d14f9e189830b0f214f5e23c93d727ce1b140e8801719b20c2c105835306b2223450a8cbd1dda4fa658a8b57000a2cb29f3c68902d2005c66c830b0416217434253e5a5fe4f6c00f84d90a0a11cc9ec807527ae083400d801702f20c4c344878f0d8a4f943ab88971e2611e44468a15142638046438719169e2e645cf8b9b088a39c29f2d3e5110a22643b082251c514f96106847927c14f8e3ce9244a7c33c4c36293df194a1c629efcb7116fe4f763268ce8994b32944d653db803e140c27f87050e5a01d42c593d7a7ae4f660e881c90d114f5e00d801719b205e4185868b10ba082a9eac62d27a706540bc53d198ce43ca9e7c33d19f14f365938b2116523aac58e52ffa5fe4f2e04b809509394f268398baea78f05340a7819b01f94f1637b8742a7872ddc2f48b84a7832dd437b8b72a77f1fbc9dec6f7192d4e8e5a593998ca62ba29bdcb4b0bd22d229bac17900ea064c27f85350dd54bfe04b835d26ea4dec87285fd085e4bfc382872d0e9e4e8a97fd37b26ea007c97f87570a02162c9cc53bba7763c4c70089e50e324eda9ddca1511194ee678993a6a76f2e645bf8b9716c214446a653a78e323b14594821916214bfe36a92fea7372eac5ce8ec517654bfe9ba937b21ca108c442816f085e17f400f801b08f21364342855b0ad2140403c875b25fe0834114939199d23bbc789939099d32eac5ce8ba5176643cc6748ec4a723219c4f989f1199a319c38c937d9e22222a9bdc6d526ea4dec3a6883126f94dee36a801f26ea11cc418937a8763217c10583b110c54dd61ae809727364dd487285fd085e4e44382872d0ea64e9c42f53b584963c229d9c3fb1ea94ec61fd8384a4972a945d18ba917362e149d4924a84e72e7c5d38b17168a2cbc19d8272a75f2e8c7848ba8a75b2dac9d5cb890ca62bf29d4cba30a222d9a9d3c861274b09941054f139c1a3c4a9d1c20b04ca0ec442f53a1975a3c245d3539b86ba02549c887050e5a4dd487284fb085e082c76d9362a6eb1b549cd85330a6a4dd49cfd19d102617129cdc01f09fe4df42c5919d10254e4600f939121ca4e6c2ad868126ea14029cec6f122154e6e9c893998bfa4e5e36a8684a72b22349c9cce90e294e4636a8473003e4674409937aa71f218c42f538d97622eb482d8b9ea7172dc45ba905b16ed4e265bf8b851a5e2e0a9c3c689084622129c2cb21165a4e0e3288b1ca7030cec5f0537f95ca2c8432a8b2ca6fb007c27f858b0b22147c2e25377a6ee2cb29bdc6850bfa141428185910a6617129bccbb1175a2e7c1ee916ea6ef2c645958b29164a0f448b753758ab60d7400f801b26e61a1c217842302de221444e88690ea21d7442f81ff25fd4dce2fe85050ea2) (ReplayFast.packedGroup 6 0x51641438406a52f11cc9ec8a4b27c64fcc3428ed30b86470403b9296a7c711cc54080190d16141442c93bb80ee4a6a525c3131dce4a5a038c41314961cb4a2193bb27c601c4442842308ce11a420f935100f2162c27c84f323761a2c021804110aa127c1de886f290d01c62098a4b0e5a4eec9f194430e4211e403884f50bfa13ec9a88177085a274c42f94950e961d4c4309492a92b02444f4948d8ca24c82038c41314961cb49dd93e328861c8423c948d0e961d4c3a89465237601c4a49860300321b54a45549393da2784010899b134e5246a0f948f9afa43ca038c07106ae218442f860327e64bd44f589e10042266c02087ff0f3a312c8228fbca123507c19287ef0f3a4242a46c41314961cb49dd93e328865234a44943129055236603948b0c06520aa45cc07287e1a129f1c09706160c14a088e0b23761a2c047842302de13cc9f15489802a16ec8dd5487a8ca46eca39548586ae180c279885f0752466a8ddc6052375423684689f6a90727a4883d10713dd49c652d9270a6772d5c5d58bb3175e4cec5964da186aa36827b5d0f316a20cf42258f6b238552063b78414a8bf4f0c2f4945ea8ff2eb45a28ba71bf22c5aa0bce7116ed36166c294171641361670881f716a64dec5988b51160636145aa541796562c6c58c8b29163e2bfca0b8b26a8fb0e349e9868aa8f72d448d08b02a8f31b5400c801528ef4c84a3ac64d13dd51ce4fb908d13d151c69cd8e76a8df194482354658b16131c27f545796a21fd45aa53bba886292c3968721082611e41df849d012e504470594570d8a4eec442868b087a065c0a993d302f200741ad885f28260ea4a1d8f4b1c5213fc4468755142a284c65e89471e6e51765ab8b2d067a105a9ddd443093a104ca0883050616292c39693bb09ea13f4047862d28b303bc076847127c70ba403c53bba886127404b8e0b082650441df8a4b0e5a11e49f1886107521a2c0a993d328765104a2e93baa7c7515c3629443093a0c3c1df8a4b0e5a11e4a2c874b0ea61d44a3293e328db2d640fb8b2ea7c74f8ca36888d28d62854325863f13ca2d8c6a68b64a8db223450a8a1b132622dca3585e90c9651845a38b1d1e3a2c12a35cb4b03ee2c82a32cc4b07e20d3c0808385087a5194a34cb7b28cf2e243258b6aa8cb4f8c4468a151426264c643887b10f2182ca30879d28c72d943258b82a8c32e149d48648a7c72dd45a493e316ed517e3ce8b82a8b3515c3628a4b08f251649dd888d142a32f4433945d9dde1d541ee9384a8b3104ca2c8a4aa8b71b149cd8b491e7a2c1aa2cc72128861274a088def077d515ea21849d012e382c20994110d0951565d58b69170e2e94a29d0f30a2251466be8d4ca89f2d4c3ce8b54a89b4e645a3544b96da2d6ca24c65315d9511e5a594458caa2ba2a21c0951c164f62a20d3bb10ce27cc4f88cbd128e319c4458f031aee28e453d8ab7059a2d626bbc33d1aed4eee5bc8b5717562e1c5d28b2d067a17a49cac6f71f3f25c487940cf90be1a1c34280cf287d292e52585fd1f3e104c9a88177287e1a14211888502de10bc9fb847909b24e5424f8305011e13b4278807905d2083436293baa72b1b1423c84d9092a1b5400c9394a87f382c2638090a87b4f4c7a5543b869e0e22a1cca15286f38044f28715276d50962fe9424a86b2e745d58bb316d22e1c5d2924d8f464932a19cbad168a2cbc5c48ba715fa1ffc55e8d7f11254e5690f899f13c21bc43d19394a85f4d44a14d3d320c550963449423a7a618b2a0cc0cb023d4f867ad8baca1ef115487b53d596a62d3c5ab916f16a94e1e1fc83869f3f292c9a881c927a63e7a525ca4b08e64f549f0841309b250649c386c527b250baa0cc89927ab4f84525847327b2104c23c9423284a50a4a0c93d528631b5400c53d58d8a13649ea8502a85700540105419a8460d5c430942b0c065062a15c70b1bda181497a910d13d537b64308deca85311cc60386850c06387e4f58e1f133d50962098a4b27c2508c23987570a06180c265868b085a504aa11c47327b211e426c9429284a50c4a11542589b2509436286d5003200547d5917b0a0632943ad83d5121d50a623993d908f21364a14942b28631b14a17c6d500320054a16c9e1133e416c010542b86ae301c34288550c0601044f4804313c2267c01083bd078645baa14c4d9284a1b1436a8019002a3eac281875b194a509e1f3890ea84b11cca11cc070d0a180c9f989ef284327a43269320a83f092c5f753e1949611cc209847906160c1424a94110d161a140bb842302de10b4047888527c150761ee83c51685506e49f8cbd10ce34b45a153e189961364a0d84eb00f20ba410693e1254a1d749fa52a58d8a4a929f0c75727c1506e3629413194a33a49cd83d116694e6e326865716b93296652888d142a32f4433939aa82721a442f4a4b949611cc9ec849ca7e7180c30280909503006400a8a810a09292e239841328221a2c5258093077e4fcc43080d1280f38b444253f388e6104ca088a4b0d0a1b1423c84d911324a969c58f1317fb223450a8e01271219345ce8bab17fa2eba525c47308265044345868514964a929eac75d27e54f4e06293d2a54b11cca08868b0d0a024c9ea85390d8a0c3c23c84d9077e22743ae8f13071e223450a8a131c02321ca07940d280e10f48d483f11896))) (q (q (ReplayFast.packedGroup 6 0x1fd43f88ba0a90b2e8c3ff8ba89f77529c6df94bc8dbb01446f6868f08f20c14a4294cf087a108c233885f0d1a21b436286dd024a053c9d68fbb10f553e603886a3077e532ca4b860327f6132c26383b300e2165426c85070eae1d7400f860329f21a3c23c8ded29f653f2a7fc6d50b8953f69f68f131da6104c4dc947ea9f737b4233849f290a528ca0954f988f2270c03c816f034a1a348a993f4a99701c42ca83b329f21c8439694caa9f301c4a75c5950d461412a61cf131412282c70089c90e2a2e645cd8ec9172d528e1a894ea998f1d2c3ab85008767528c663872d077e180ca4b93fb0996131c038859529861aa403c83b310c6217c216841f0d1a50c4a42c30b060a0ba273bc64b170d0ece26384c50996180c9fd84ef09ea1aa400e8479092a0d5ca42801910be204ca2a80fd0daa0ea41d985c50dca052ca4e8e76a987331c39683bf2946131c03885950d5201e436d86030d1a10bc21192fca2a712541ab9152998f0efca518cc7292f132c26386030f2a4f9c5e2842f0d1a0744a4b4cc780e21a9c03894c30d1e11e426c93ed1e263b4c2098ba71762284c66354f7a7da53cca7acb7116fe19345ce54f38e2a30146668a0b13b620945d88d1b1751530e03886a32985536e1568794a987530c3538070a98701c42ca8507077e528c263875b0996180c00e868f09b2530c34686a9085e2faca6d54f18b8a0062a6dc42d0846217c23c8ce910c64f5ca6d820d2975528e03886a3294553be3a7875b0a0153b624f93fb83a24fea9c0cba116224e0459f54eb86ba08eaa2cc85b0e125162a74cd630f21539e5d58b69174a2ebc5c38bb31bb236fc75554e597122cbc5a28abd15f944161a89104a94701c4a518bf8a9c74f9c15694e18f221e54a6fc569102d5376a688bb2a9b73bbc43389f313e2321c63394ad0c9a2c8468c8b88a9b310bc346549197562c545d28baf29222d0aa6bcb3f0f3a2d02a6acc8729a73464a5e54d197562c545d28baf165a43a63ce90e8a99f10ac20f82e8a947528c64054cd8cea1e3c2e18816a9971a8c8025069888a41a2a64cb571b962cb2a63c3d517c1531642f8eb706aa02321dfc3bf29871b6c03854c18d5201e2a5fc79d2751513ea5f944f10ed4df6a4f93e90c9a51aa1dfc07126fa007430183bea95b52b45ba54bf9b9652f65958dd9165152ee1c5838507de03eaa5ccb79296f2e1ca5ac64b16d152ce3258b88a963280c63394afa09e4e6ca56d0f316e552ae0d181a507154df603886a326f952a61f6943aa94f4f3459554a5975a2dac5c48ba71d562ec29bed37d0e5a1c84038859519024014a51c74d0d4e2272a50c20b011d527e5a481f7163d527632d864d15dd4fc69f88b78a9330fbca1d54978b860062834cdcb20d21052a2cc0d301193f4e5ac8b45174e2ecc7e98b16a84332445a7537d80e21a8c9be43bf898e0efa209d3ed08250efe1df868ca7f702540e48e0b0d194df603886db26f94fde1a19056a7bb2c3c9ee8b96a6fb01c42398bf9003a0efc301868ca35b2dd43268b829da73c4c769500996f62e243268bb29da721dc5048a031c02319c38a937c882733346438877281d0efe0cc81c902f101c62098071077e4024390872d27ce3b4c27a85fd27ee13ec8d694890122274c9dd874b102e1e442159412a35b4f9c60392f91a1a024415684230f220ba441a8816a3073f442338469084201e42c587949da701c4804872127ce0efc209918303a25224769875109de520a769d18303a20efc03890090e424f9ca44841328ca525c2e1801913a63b4c9dd518380e2402439093e70e5a0efc20991d9180e3a8c94b89ef0122158c8029420a20b46641c55009877e52642fe9105110a119c2348423201201e2882d49927ee0efc8829183291201c4209847927f613b44cf809113d627dc8d687570042138490c51ad81221b142fe8fab111a285465e88670caa26ac53291aca7f74fdca4486c50bfa11e480c94970d161fb42e1842f00321e544e986ed2432224c50a89e519fe4c828c1d1050d8a52642fe83bf00e2104c23c84d906260c2c24a93e728b2525c42d81770ac6406421c8bf3087a466431680ed00f2119c9fd87570eba09cc4468a13190e21e4a4d87ad23062c948ae8b0ca9372d04589915d16554fee44e875b04e64fec5968b1523fa2d0a882d49927ee17f41df80710826476460392f91a1a1a14047899f01220ab42119019110a487c4fb921909c200843ab875b1f564bf411d8a65220952661df8071082611cc9ec91bb1d465164a4b85c30032140c04894830eae205aa4bc78f0f262164217868aa8b30c4c5e2808e9d471a143448859085e1e521dfc3bf1d464fdc038872127c74f9c24e53bb802a5252769c74b102d3a8e03883bf0e424f9c2098ea303a23b4c00c90170ea2074400a801929053a8e03883bf0e424f9c20991d9202e1d4494b94830c0a3a8c00a5297839202343028686a02f51949dd84fe877f0efc2098071252e4fdc24e4a4b8bfa508c34343bf882601c494b93f70bfa0c4c185830527ce292c5e2901710a6216c2b1808f17e618b49e980ef1a1a1b141df875d0476225ca2c43bf8bfa18b406180ef01aa0c3c23c93e3110a10f41df83bd07863314a43cb57165a3b3419e9443a01628529f1d3e3077d502e5ce8bb328162e929f1c0c301de0c14185830f077a) (ReplayFast.packedGroup 6 0x27329cbc569272d52863c891db2942205aaacceab1695555e20a81b502c554d642e885507823d84a9a8042a7e34fc4721d49d1c8555568ea8b0eaaa7106c20b82f705454ac662c8a3088074ac45e641478806051a774cb4b166e11ec774553590ba215412f83c0856f01cc0b6808f056d525e5ab8b15174a2ebc85f8b428f0f4cac10e40d1aa6a525c06886050bfa4e4c239850500ea552c3c34bfd864a2c323c3c0d10bfa141403b807508e6181442c9535292e1e1c3c787952a924a6a3c3d53501a217f423994970c0a141403a81790d121b14442885d10aa1e1c03884d90daa4e2c71487611e262ff4aa8c3ed2a4954161a18b42a90f0d0c4af40d1aa6a525c0688fe1203214d436b90b90d0d0346a9a94970f0e01c40689551110a292c21e86c50daa418c06a952d0342158c80c8079001e14e416f82e305b21d84a43934312722a04429885b237a41dca828b57165a3b34a0e9442aa0b41dca828bf32576333c662847f28ad521e3f691db051a0f0c6679486aaa30344a9a94970f0e01c4282850308e601d403b85390d0a1a2ca9687611be605e491886c50daa006c94d8853210a1b840a49447a7e2511c4f893eea88f319c7669446aa0b27b44e686699ade0f443344a8181860102068d535292e1e1c03895050daa382c34595190a0a2a0403a80770ec203440bc4bfd97fa553c2458b4f16a6416c5aa40d1a4622214068886308de0fb499c554f96762cfc82d8b40aa9b5524aa5c6d72a4555260bc86210b861a22aa1d5432a8f2c8432a8ae4aa6355142b193430f220a9ca9855458f1e0c343ca554387960f8c5735541969e2f6459d553faa7e1fd45a08ebf16a954fe5a88ebf1679443600a921f2432005c886553d854e023ca9dc2590415374600a921f2432005c4cf8dd1004154a6111820aa833024c40b81729d771a142b4862d14963aeca945085a10a09741dc83c107e65062a9ac787113954ce1178384aa5f2cec2708b40a85350749bb46dda8521b72a95c5bd1c15549e36b951b8daa005aa88cff507151e1e44c878699ef1214598478799ee1e1c42c85fd08e63ad2a62c44b08354d0e38486210f211e1ea7587869fa71c2415587948f0f1e1ca77875b0b16140c7abd52d0c593cf67f0856302e6367e36b8d0c82e705a40b9952700f12a861e083b9268601023c3ccf70eca14e479e8aa11eae3f8423987870c5a367c36b8687032a031491881c1029e218ca6280f89eaf2a8467b87651eae13dca9a862c9eaf11cc7f04aa19e7a33dc55087ed10224b1c4078017121e48647d5917b133e0f9c1259358954333dc3b28f3d1fa614e40388aa109ee18b4525952d0d8a15a4a9795330e121e34a888f5704c601e4195831495433f4c282847300ea1a14345952d0f1e1b140a98df324621bb4384951b080641dc761814d142a284c70c892915424dea79eccf70eca01c4a9584f70c5a3cf44189534aa733bbc66755379afa3792a9ac6d72a514fde4339239982e318279eccf70eca4fdc038952b0c5a54b42b484f714961b1479e952f2a6611c442987090f1a48e411d92fd00f13cf640892c7121e4a6479e8faaaa671e44a9786212a620a9c7ab921eaa6301e415b80ed011d54be07b80ef00f23da44cd89991e7a27a2a96c6852a0e1a2aa95c50508e601d403b86850d16072c7638df32462006c963929b0f26214c7c183c09eaf005448792991f563ef44cf84451ead54a63438a4b102a0314a93cf690119546e282847300ee3fd434582392a2b4f4c1c5551180ea141431680f301ee03b470c9077134e266c4cc89e913da2f8623d8be0a7ef0d3c1ac835b139a27ac4cd899f133211147ab89e8a47301d4282862d01e603dc07684072a4941de708923899ef01c426c8cf70bce215442e85fd0c0a2fe42828503272611cc3ad889920ed4f5e42e885507820ee41f78eaea0ef3c4c03a95230d8a546c83b8b57173a2eac5d98b430f464fda83bd5112a2a3bb41e18ff51fa63b0c1c28a15041a380483b93d6aa371b1436b86d52a4a53ec1e1951aaa4b0eec1dc804104be48aaa91c689217205e267bc89919ed54862458b34aa334d447a5950783964f4a67bd5072a321d6c26c86c52a422e745d58bb3174a3b143ff8cf6aa4353ac36b942f09b253ac36b86d51c161414345807700ea1b1476393d3003608e47fa951faa360f0c1c68eeeaa3b22241dc8a15078632d2a8dcca510ce53e494289f313e233346338ec51eb62222a8cd50729d650a4281551795de19445755515994a219ca8589f3199a41daa14c6d51c161b5ca14868aa10b00548428f610781544e1e8941d163154464f989f1199a319ca8690771119543e2458b42aa172d642458b44a0ef5424245950a94d305445349077029954365ac8ba7175a2d143ff8bd8aa17542c5a75509aa122ceaa85cec516a5542659f8ee11d81541ea7595058d0a1b742394aa1928e334455084450935540e34486eb03825092942c47f169d0efe5328685077e4a12a80d0190a02165434254fd88fe2d62a7dcb5708fe33a2a7cc47f16a5532e10c8b2ea92f1ab45fc5421802a05e27e9cb5917662c5c5a283d508f63f4a36ec68514960efe04a8e0a8767508443d8d1b1c4101c60388595077e0ecca65801d0c06131c265949727f653e439684ef0ea637b4a6086dd093d533e5b38b850ca62be2a42d485297b)) (q (ReplayFast.packedGroup 6 0x24a450a8ec286c3548c1b0554b9b1a1e3c94d87950c0a5532a91c86110de03441dd956b24621a2434586d50c0a5492a84ca09140638044f28c672a122f64a3d5017819e081c281875d0eae141403b807508e64e4c5fc80711fea405cad281ff0471405e5fc84730a0a01dc03a8ff5066e569411c81fb03f2006c3ca954b2a46204c36a83152219081e1038897019d081e80b86a3040d542e83b8b59174e2ec458b8b2f168a542c12587f517b20f1c6c054258fea45745115419890a38c2103d425202e13f406787510ea61d2c3968721040e50641b0d37506c207dc2228b2b164e2bfc49d8b18a89b17f4a9693511c164f4e04a93d2a833033c390874b0ea6405c2fe9425285d0d865818b5116aa2c6c8748b52840f17f4a178bed08e218b4a0c8d0d0d8a556c0638361040e1e4440b830705d201e4079946b1d86285449f944d2b2f07dc5938aff1c3a2c62aadc5fd282550be430955b10bd509680b85fd019e1d2c39095971b1a50ba2dac5e5012a16d4a1255a9967e2e8449d8b10a85f17f47f0942e9b1b55145f68d8cab2f033c390874b202e56a43a995971c160254a1755978bfa21a45488eb72b2d56a62fe88611bdd405e06787510e961cb43908071200a320480b95a8a82b2e9c5d88b17175a2e245bd9415168956a62c8875128ca3204396872100ea03443a9874b1fea5694ad4885f10c23612ad4c0d10e96204c3a887530c0a147ca7f8d852a46552cad3c8552a4a54d41fb8eaeab4b03446f9838b2b471814a964c5198a22c6aad0c34f07e250ec42f81ff14cd567e58e8b210ca62b92acbc99b133200844f689a7217e27aa6f9c38b070a0ff407d40d190ba1a2c7f08df2819f033c35380d0ab2322dc78e40d1819e0344ac8874d2b2d56766a08baaa487490c6485591819e1a3cac88ba5175e1fd4acdcbb316ae5666648812d1bc9564606780d12b22565e3518c80ab2b1fd46f255918d1e13ec3aa9590ab270f846675591a81232267c68c892a213e367c68b489c3b092c70e558f90f6558e2228455163532d65048eef1969546643d88771c421e746488b54aa23219c900c3e7205340a458442a79e3e3792067c2a701a2033c4429511240255d2a1ecb53168e2d444fc87ff0dee303467f8b4aa4030a9c06880cf110a544403888990ece48042fe93512a321a14705809528794806409872d28ca13fc2c88e290a3e53fc900948514662edaaafcc67144548061a794a907da54b442a86052aa246f408d9200aa2f27c44fe8c67116e37945818b5516620b0e2428f26854f034406788852a2210f4396872100e2545c134874f202e17f427e800f054e2a7c5ab8b69174a2ebc5968b870fea0cf423f85111bca28545098933132627944a38cff28ba105442581530d0e1b143248f4b016e03541bb82c3113d0a9e1539421968e19445a542a78bfa2214aae800f054e544c431886710be27c4aaf8c670d0e1b1476642a78bfa2fb4153886720f20f0c7a580f301d2561403c95632a790a9e5f689f118ce3b343628687032e508403c82a712721fb46f25517910a544439687210ece20c475a879128ca0b6476e81a11e95544627d875509f21d34007937ca8b73bbca20c86713e2319c94ccde51f1b19345a540cf81a24a6444e874d0e9e544406785fd1f194dd6a3f8d7d2a193e36ab6907914ca3bb44f989f913e232f46438c0d18ce51eca3f8f8d17422cf4593848b1ed53e367c690f309162eda85cc10b1f813e365a98b1117c22cfa067d29901a222743a795110e9a3e34a3280cf1f1a3bb44fc8c0d28f63baca2d847f0d12054ca204f8d96ae2eac58a8ba516f22d0c5c383431bf21bdc2f48f8c819f4a64068889d0e9a1d3ca8890b909fe519439687211fea516c06786890c0a4dd2a88d0b9253250bca884139877204e41e04c658ffe319467f5079aa2e41fc83c558d88fe2d1aac3c18b09615446068889d0e9a13fca32874f21724a6439695112b0d562e00b9589802a4232ac3d4652aea3bbc43389f118ce561c3628ccf2a2b2234a8a94f8ab0f1a249ba86050d095446a8893d32b061a22ac2cf6124560edaac1d45b2ae954c61f793f0aa2b1ffcab85511869e5442a3ec79d1049033ea3e83c310ce27c46338ec30d8a1a24a8a885706a6033aa0bd4a52736505a765cecb2a622d4aa87cb572a1e5242ac0d485199d55fe5a98d4116a155f61ee8cceaaf71814a9a557996aa07dc59542cb8f3a39c46ec87f1104a208c0c8857f059555de5a981f71651032e0658040a5074a0c595556f84be3d8285cc0d1113a4a6404a8e0b0e9a55bc85c557596ae11fca2a50b9812a382c27f85910dae42e4344557388fe2d5aab8c47f16a155be2fe8fe0aab32d4c5a38b512ab22d52ab5c1cf2ad555b65ab950f28a955ae0e38688aad354fc44455319ab62d5294cc0d10e4255a444e874f0e9a55ac2fe8bed25324d0c316953127770054963d3bb13a54a663f68811258e4a644878fab1bca0f9c65c556b81a255a427e889d02e71b5c686883102e555a6068889d0e9a1c84a328eb4aacf03cc9874bed8ad22fb25f0c34307aa2f82ab2c6052905188631094a094af15a452b556386b2023aa0cd41927a555861a783ed0709552673c8fb2a02f519427f90170f1e1e54aa280750036552404a8816aabf065c6f9555da72e1b5ca0c8686aab70d641ad899903ee) (q (ReplayFast.packedGroup 6 0x5c11e82852b9f09fc18a556593d227340218041011e267c048808d004227849b6916ea7cb01c406791d52b9e17f4282807706c2140c3ad823f00ea14cc239939327ca5592a65d4cb162d55962fe9564ab9f17f48ea853308e64e4c3028859019e01c43b08e1f2b5e204cae094ff221a0e5c15782592b9b0a1418a55cb97662e745968bab08aa3522ae4c8870599571e2428b40a6ab34049aa5373890a2cf29aacb631a4e2cca8eac72d0c0a17f48ea937326aa293e4f78a4f13a54d5606785fd28ca13fc2c8807700ea147c1b0807126aa4f9623b95c110ba216410193d1106253fa9aac5fd28ca033c8ce95c106c213fc2c8807700ea147c42e80710ece0e5ca7f87ed08ee4e14219829927ca2ecc5b48b87174a2ebc5d586f71d561e749aa555d938a1de29f2cd6f13e627e464389c5181a5294aae95c50dee4f943bc879d170957165d194bf88aa39c29f2c6f70e8252fc3bc53738bfa475427f85910a3e5194396860510b2033c44c95c10ece56bc40994ff28e60e5e42e8859072d47563a684f926e6033a72ccba923aa2c4262ec2b508750d86067807106a20d8462e85950c4e4afc8cc8e592209320659d848527c931761b08c5d20c603bc07b80710bfa299406795c5129a136464090192a023f8436a95c71136387aae3c04f129a0d448ce8017055e10cc21e838306fe226ca098763275a4fb4102828d24960c5ca428e3c99030d4427b8757190157161a887210e5a13f442f886d2335554627e9104a77f4b2403c4c5d86c2033c4a680710bfa18b462e80ef14ca4efcaa890190eca013ca808fe10daa51cc1a88225002e0abc12c832d08660dfc14655518bfa18b49df80ef01ee29941a884f70eb6466403c8433055a0aa44f489e1291626ac4d3899b0d8a0fac79653bf98ba03bc07b83510ebe13dc640d19900f210cc1548e1e98bb03bc07b85fd06a21cb427e919b233201e41e18433055a0aa44f489e129161b1462e8cce86c3033c03883610b2a2fe464091990ea21d346da8177277d319637b8c64a35f21543424397802e09649e84361819e01c41b084d9072e141428193930a6601dc8d787570eba5542ad9c7ef1ab955468dd894d06a2570470f919d1e26204ca7f910d055e10cc21e8337290a4f7418a824104be1d0ca8589b9190e5032a7ac20d0e3935266a48ec4a54b2ecc58b8ba70ffe56ca920cb9d161a3c44ad951f5802e097c9e851af872e141403b80cf129a140c038836123760d4426c95c1254a1d6caa891f5235e214c42c870b0d0a0814a7a86d5248254941e083ef2a9947d67898351041a08e405381fb086610f41be94f50e3226b46028c6713f2282c8fa86850d8a2224ab787ff1a622e9aab7cbab014a2c428fac855077249028d7c4d9019e01c41b0894d23760e5c28292a50a061d6c9c9955100ea14ccae091bb06a253d48d786850daa520c00b93d104be49028d7d1bb29ea0d4442a9241297647d48d75241aade56ec3269240ab872b145f8524197022c245c19241166d56ee5b98b0716ea490459a556f99d24f5e2428b42a3eb0d44ab7867f23ea4f5aab7d5c10d1210a4418820b29fe55baaa8d19d29054a96067807106c257041cb894d0a664e4c8dd835109b21d8470f919d044a204ca7f95bb10a62164aa88685254a1b14242954eab8305d436b8688ab774f4412c910cab4f2dcca49c64d17010e5e067807106c246ec1a887210e5a0e5c3a587530ea2401403a80770b2237cc21e91bb129a0d44ad795a71bda1a2c21495bb0482082c4cb9492ab7b28544f294a4ab4f147c40994ff087a46ec1a895bd0dae19fcad3843b2b7609049e895bfa8220ae2adec43d10aa147c40994ff23760d443448175085221bca9295bb0482082ca498485230156eea4294192b76288c50a8a1313ca321ca528d411ce22e8aaddcb3d16822d145f795b99b7e39c2a0ccb6517422e0c59f8511283156c63f79324a7a34f4400b4397819e0d4403883612b6246ec396874d09fe01d42c8874f0e423ad41cb86d50dae51cc00b82af0876082c33f825f271d0e5e28f86850d121bac2f3817503c620c4a7f95b9026a5574abd95b5176e56dc95586f713f227c46b98c0d18ce35041cb90f2ab73179ca4c95b52a22413c5db89f313f227c46068c672b6e3504879839713cd56de5b18651170156d65a1848528a956ce1f38cceab63033c4a6889cab5f467404895ad8f1e551440b55ab976656965bd865716d5565e7388a0913ca32f45f792ab174955768278baaaab72edc5a153bf8e5a0d443aa84f9233244142198db502de2054a5d82ad055227a44cd89e1134e00849df89ec86c30d442c5847323321cb42198db5220a05dc40a82ad055250fa067c0cf112e0d82aa6d56b023d552e2fe8f56aa172e9c5cf8bb1162e2d14a17c7f50115405e2708b4e98a307dc5924361819e0d84831820729d617f462887571d7531461b09063040e53ac2fe8c511d774064a964c51840e0d8483194eb289a081c067875d202e0d8427b906329d617f40388ebb2aba4e5c362910d285e3b0ca858a15127e565c628542f90c221bca178fdd10b6548e5408010a02f033c1b0906301de17f410394eb09ee21a4a26955d272e3adc047910c86c3405c06782070a061d743ab850500ee01d4239939317f201c4a91836120ee552ca4f86ed10b251ac34285e90d8a) (ReplayFast.packedGroup 6 0x3b52728c35d1ca1490663f8765051603e406780712482216c219843509420ab4159817702de27a403c84f728f1490663f828b01f214cc067836100e21b1426c92410d0210d41af91d498ff0a2c07c853306c2033c03887210e5a2fb463f874f26ee4e7e6e8858b106b37443408c5d17da1b14212843b055a0acc03c81a123ea20d4a4451f593d247d44e6442586be10948e9c08f23a54dde9bb92c58d8a56b4340843506be4a2c4f491f5804257449cf4c7f8e5a1c8414580f90a66033c1b0807118fe47d43a692c526ef0d7415a820304154b1636292410d0210d421b835f05660234a4a89d2a48346ec7f0878f258a27a44e687ed2b2547d607c8c7f0a661c845f6828b0d8a033c1b080712b5a1a0421a8c5d10ae4f9263fc721051603e429980cf06c201c463f874d1ba2162c340946518ba1b148fa923986be0d5c21289e91dd63e6c3c851f59ba21a0421d82ad1c13382403c4dd18d1610a43ca4c7f819e1d9c27c92dd113931761ae8c5c906b073c069428b81f214cc067836100e2136460386850d0e4bdcab2858b0ad205d4156828b106a53bc6e8843306ba4a2c4f4808f2ba231fa6e8c2ad02ea301c60d82e329421c2470f4c7f98fe374241ac28b06c203e4067853325ee0ab434381750d0a15a403884d90ec247d42198cf5294620d417451f5980e306c17191d50e123b8c76c8016a3ab27a44e6899f134e266c79b821924710a2e07c80cf0a664bdc1568c0700e21c84396828b0eaa4754219835d28e5475634285690d0e05d497b82ad0f22476c6038c1b2a7a54a4963428b819e03e429992f7055a1c843c8872d05160ba441a830706690a2e07c80cf0a661a142b4868702ea4bdc15687210f22476c39683612aca0afc6038c1b0b2227a44f58f3713e627c46438c6705161d34a50428b934e25fc01a8361139a1c843c887ed0e1a1da43b3881b29d2121c68c8bd5111206f42c387bb1396231c88989f681f303e444c828a9e5b096418a428b8a66033c1458f4d1fc23cb41ae8071285203e48ea94ef00ee0d84067853305163d34345816f08ed4756acb8361019e14cc1458f4d1fc23cb41ae807123aa10cc1018a01041257728eac6c509b210f4920938d175635245d9428b81f2033c796835d2b2e14cc1b0807109b2540434286872bb214d43ad854708e605d40b782a9086610f423382e30dd6078c14593771e6e4e348fa82410b22214c8ea538d9e6e27cc6668f1324824e9ca658718a6ef2cb45d58bb3173a2e943ff8c2aa3eb3c4c4f989f9199a30348fa8d410e8a18ec5c151f5974e4ee45cb51d590be18b41028138851732041398d4923a903e6acb80cf1e5a14cc1b0807101f23d347f09377110a01c406783612b2e3cb429980f91e9a3f8434588130ec20d74214828b10a61b5400b886304b257348fa428b819e14cc03883612b2e3cb407c8f4d0d1605bc3af8fe126ee119c03c84f7085214e4409876106ba006c36a8017210a09649b083150516574a9bbc6c506ba13649c69377281a10f4a14c433055e546a9bbca0318ce2816a42888881f31d841ae84d90d0a1a1caec847302de0aa4219843d08ce0b7ca0580f910a654a412d93772852281207cd40b0ec2088c3af853909b2006c42f862d040a03e41468139078628149bb537997562ecc6a48b9c940b4fb45029378a987530ca065597ab2e2264390872d1e5a565c3a7874d019e14cc1ae885f06c257547a68fe106ba218c36a91f4abab0d740f284090d0a57642a38e0b057e16442ce82412bb65754aef95e1970619445b255df9e1256daaedca9f15b62eac5d294550dee12242438d410ffe02144dc8919138a0a843bf55d59dde219c4fc8cbd181a57545948ad3152e2e8452a8b83175a2d9428882cd110e1d1aaeaceef10ce27e46068d412b6d565e06785330e423cb41ae885f0e5a0d840389597110a119caec86d50dae47d443155978e420d7442f872d2baa1d54acb95d91e9a3f84aed95dd8daa4f42aedcedb10c5576634286870b1605bc03c559786ba0aa42c8843304823b6c21e95d92b2e2d0aaecd51310ce27e44f88c0d18ce52144459373278a575e2428b3eabab1c84396876709f613e4aea86c5290a54e4a6e55d58ece14e41ae885f00361a143438e0b02de025c03c859104ca0ed41d595d3a78e4fc2acbcbab175e565c5d94f2d8a66033c1b0807129161b147a691bb13d227344d389e11e5a5746020804307860f2c1db89eca7cb217c1af93e4a85b50b403c55658a66033c97b942d88ce22129f2c9e9139a00844cd812b2b2547f636294891f7a45ec90f91fd121d4e7e0958ccea3ab2eac5cc8b2916222cfc10c8a42993b356c3f88c9c949f1364a4586c528591646154820a8a67475444b86050b2217f48ea85030eae387c282807706c21d7411f80750a6611cc9c980cf00e2570423b939e8b2317f48ea8605019e1d44a328591233a293a2c8d1d5112e21648ea85fd0e5a40142c8807700ea1d4428f94650e96033c1b0807127ca204cab2539f90ba216421a82030cfe4e7c9e8556590ba2164ae094ff27a211dc1014c298f3a30a473853e58c0a217442a85e7139a010c4e9804125ea27dc01089e1078214448c0833b244d47569f28899019e17f48ea84730c0a2164ad791d50ec2033c2fe853308e64e4c302885d10aa0d8403884d92aca204cae094ff072e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7427787530d8a281450a89e510261a2c763807305760cdc18a824104c64ebcabf88611bde07dc9e640ab90c202aaa14c6d50dae0062a0cc35110bd503e5bb8b850c9e2be29dac0cf098e132c07c807106524e8436284d9276a1d743a993ed280f3c4ca1c8a04a76b180c2638fe10daa0064345816f0d8a132c26c93b51bda4f929fad3ed142a284c7008c87274a2e7c9fa8b9aa74b4e947608b28a7eb2e64a5f8b24a7cb4f749fa8c812a161384ae353b58996007c27784f31bda204c1318079075652141528a15142e0c544f289df062e0b7ca52843306a2526c412879d17422c4459f824b28314e967608f5316214e8644d8328a71b4e349cfc64b0c9e2baa9c6cb5d0cb22bba9c5cb09170237e459b537791121ffc63f4329819e131c30183290d09400e4999002a49b4a1476294fc8dbb53e4ab88d41181a27e479b95728653033c2638603003a0ca436e868b1fc2501a861c47b169d1b7644e80cf0652131c26580f92186180c345801d1d8e01cc7f08e2d2a5a1b1400f84d90dba1d6c11c951f29f51b7606783290c06131c26580f90d16007476390c300ea1b7428350c3913a13d4277874f2b053d6ea8a88889cef39dc5bc4329819e131c301868b02de0ca47ad90c309d649343af5309963e08645834f07910a13c4783524d91320ca2920d5b52a26413c8fec86713e2319c667888d0ffe4dca861c0cf098e180c345816f285a0ca27adc4f32859374618182e8998f466421943ab911a31fc6ad95c686530eac06784c7099603e436284d906521d7c276938b28163c4c9f68cc7142a2812663ce010e2a4c02194c0cf098e132c07c83ab1026180c345816f1fc201c427784f30ece1b5403c8019065247f41528315084e0974652c86321850eae06784c7099603e43018fe107561a2a613cc1d16750eae422883102de1b1403884d9184e10f4213842907564de4652919909d613c436a8019209e0c548b382411a924e82652c4d9087a2114418807126f21b149c68ca50daa00641dac25d06290eae42288310c06007c00e84ef09ea1d3c27990c30daa466400c80fd062a098c1d583b526124fc2613c071198e0d4421982991ba23c4c26c8f5b17662eac5d28b9d1d8a1e8c3ff89ad184e1de27adc3510866374426c8f5b09d613c4827916727362dec5b68b5b249a2dca8b3cb610ca22dfa7add16700f1331e6e88845106201c426c8cc70eb61b5400c91fd00f213c43629435209e3d6c92092c9111255f450a8b2f1c023b12964cf030ffe11545d35241964a3c44abe4f5ba48255f47888d491eb549065928b2f1a922ca28fec2a52b9e0ba2663cdd1003e1d9411d84eb198d459e15294309ba31cb42798cc78daa01e400c82a525f92eee1e88bba994b4de4a898867194a333c4f893730ffe319c63fcc1d167d2fb65c38533942a1bdc145c9e519fd03e63018fe117da551400c40cf81f214cc067836100e213641458c7f087a374460386850d0e522caec8c1b0a8e162c705842908ce0b8c663809723fa540423993ed0eba18b46c8916710a6081409c94c304e547f639087531b21374607c88971ba147d65958b412b8e0f1425451d59bd62222861c72110bd3746067853301f231fc1458f4d0d16109c21e86c509b237448618f13290a222450a8a131c02321ca06940ea1871c84a094f9b9706193c57b4dd18516033c1b0853301f231fc7a6868b02de3a9c6634d919bda4e9263fc28b01f214cc0678071110a31fca4595d906ba4b2263fcf4d1fc236446e88f4d23761b144f08e1f23761c843a98c7e9b233d347f086c51b2237461ae94289b231d643a591bb0e16278463fc9a7133637b49da89ec851703e429980cf051631fc60386850d0e4bdcab28c1b02ea10a4171858b198e15a46c887090c4136462c58cc70ad2023c40b87910e42387a63fc0f9112e31fc1458071019e47546c88f3d1b2201c406791d50a660d842dd86811bea11cc31684250342430c42f4d9180e2033c8ea80f90a660d84390875117da3744a3284250d0210ec67e82ad2186068464a4c7f851603e429980cf0e961d5c80c868b085220c43c9428b8a66033c0388e510516221463f8c0725ee023c04882ad102e33d263fc28b00e2033c7288c7f1b223cf68dd8e1e9b231a0421a835f1c3d31fe1458071019e394407c853306c21c843a98bed1bda36343408435086e0d7c159808d23f90a2e03880cf1ca2221407c874b019e1d5c80c91bb133e1d644cd89a709b20d844e6821918c226b46338091011e010402185332a021b147f08cc700ee01d40388d9110a6216c1e091fc81f303e429980cf06c201c414591d518fe3cf49cf8df523761a2c04780910852205c3c94f3d98fe01c406780f90516475436283611e7a37d48dd91f49e7b03e42998bed18fe01c4067828b23aa0d849624c7f80e2033c07c828b23aa1b142998361248231fca77858b23761a2c4f489cd085257447cd879298ff490403880cf01f20a2c8ea8c7f0a660d8479e51d5a33a1a0462e4f3d887a3cf4429885b1bea46ec4f489cd008601044cd899f07820864521ca4313d937d642d86811be93cf626c8dd108e6374434086c5247210ec159878b23aa3cf4a44524185161b1407c80cf06c201c4728924129de01d403b858b237627a44e680430082574443389f118ce3644429885b078230744f64d919b22) (ReplayFast.packedGroup 6 0x4ad442f87370c0608b44f449978e9e1d34a8889f9181a01c44cb8e8107720f041f7811f03864bb24cbc9972b6e413c3ff90f3142a27946a092fd0c9a4a1a4cbcc8910be1cdc301822d132d322624291788947322423c8dd506ae128cada4dd5a9723cdc4fc8c0d09463754740c2412b6e35048274dd587720f04203813d25d9128e79b89f118ce3bbc65e84a313f23034a3f943726e6221c97e94a118fa4d5401d8ad316ca2cfc594894319fd3196603885310aa215c39b86850d0e05bc6ea8235045a01e42af89e913ee269c4e989e118ca54426eaca01065210cc23c8c89a8aa211e777886713e232f463384a391163c0c1b090f3159e2a4c52882cd174d0d865698a9714aa0b345d6432985c611da15ec74d2b5601c43a7874d0d4a1aa403c83610d1e0af46ea84a30652147c1ab860309a2217a15ed19906a208d48cd838b0e6e0f0c381870515020af4423847928aa219c4f88c67295a1934975484786a236d41e08177220e56d2251c3610d1e37542518a09142a21ec748843d06520d5c4238c888653128c5048e9110f62854a3992c906524d549b94c898dca1a3c860843302ee19ec0ba82d719121c0c26b44a3997a128c79b8ba50a222da2644c43305520a9415e89e1134e02444e9899b15421bdc288917b28e634d2423c4790651128e4f28cbd1e6e081a213c2e3086d104e381870500810d86347885310ae1cdc11a8a0105c610cc23c8361174e2eb45d9934b1e6d0d8623c945529623cdc43d8e9113e2319c194d2c91115081e5d28d4d1755033e301801902ea1a32038c0cf0d4e104c19480cf0b2a081c28383610eba50b42828603003e00748e08473084e1a3c03884d90d1a1aa49188179012a024cad6826110de0edc9ba94852a120eca209c329019e1654103850706c21d74a1685050c064e4c8e0847320ca109c347807109b21a34354817500f2536c40985c500320a9440993ed1e26104ca4293dd1372276c3a18241062a0c5ca79882517350d8606785950652081c2828603084e1aa4239868d003a141c8e0868f09b20d840bc809509463ad4ad644a3913a1d6c64494fa86c3033c2ca8329040e1aa403c847323821a3c26c94db1e260d84a0593ed0826502476989f3290a219c25194f686c30ca40678595040e141c3ad91c108e6141421386a900f2536c00f90650d1e01c426c836123320d4421982d7057a20c44234361a0120d849bc8dd188aa2cb21b0cf3713e6333464393b92459081e06786a7040d0af66e88260840f033c2ca842706521cb41b082070c06131c740942d0ea6007c00e87210d1e1a340cc923102f201e404a80932b5a098415e833505d211c462593752a3252145048a0313ca319c6f2947a9d03033c3538e80a70b2d4c5a88d271661051e0288146a6971ffc63552fd96122e045c18b3704964f12823c87b2011322664490089d030d8410384c70c06109c346801d019e06640bc8095065213bc390868f1d0256b4a739009290a56647c64e8186c2081c067832909de1cb43a78e810d1e402464495748dcb217433c90c086c3411c39687210652109c067859500e20d843a98751200a519400e8603098a37b4346819902ea01e4a6d8ca50d4e066403c93610dc947d65c18cb58c962dd2652d19906a237ca372c813003e098c00e868f01fa1b942e28019054a0c5418b82df08660ce4a0a8fbb29a6283445b923508aa47d42549485194a38f2372c0510d1e171c3728149299e32d45bd939f171132d6a698a0b1406277c63394851116208c652c4850f3a2cfa1b0c0cf0d4e0ca421380cf0b2a01c41b0807902de069487e843510ba0d741af868d287e15ac2b482b3011a4bf21b0c071019e1c848238ca509de0aec1b0875506521a3c65a9008a5fb3eac00b9476996b534465a94d2994b0ca4067859500e6411c390868f28ca13fca6d801d0c063294a5c9009270a4d2ca6950478e961cb41948427019e16543a6946509fe007430184c50d1a06640ba8079194a411c2338843106250d497e4ca58e5a46641a894bb194950e6a3f8d7d287151ce4dc8c0d190e27e479b8d1916594a1e583824b16693a4668c8b28908f180c3468175108e51cc7488018a08f0ca4390874d28ca033c2ca842709fe180c346819900f2536c3a7872d0d1e4024a4a87ed1baa411c5d2864d16e537565c38eef1ba9411e8238c0d13f23cdca5a8b789bab2e1c6ea8b20a08f4a1c680904716d14a1e9438baaa9434f143a3851116c952560678595084e180c346819900f205d4262868f00e2211ca398019054a0c541748241087a21ec50489e5197a3cdcace8ba4a8e7176ca7f4847908e0caca784cc7845e0e22212d10506a20b5c66342bba9b60ab433d8569057643042128436a8732e9c5d68d27168950de8fe8c7ea86b0a94a7854318d1a0aec860835f287d50b63a587570a0d501e16c8794a7eb2c4c5d18b4104964eba9f2ca1314094ed65a38b0516c638745995041a0822d9a6e8c3091ba141461a794ba9c5b41445b144278db6033a194c6a3019d0aee1ae82a90875033e067801d0c06131c2658329084e0aec3424427910a1a2c7f09413084e38b29d0cd5d162d0aee9da93a1019e131c26580f9065201c436284c70c06136415d94070eba1b14a9693e510c22814ad093f4a80f4fb426c94069d8f3c4ca1b42bba852132c2638603003e)) (q (ReplayFast.packedGroup 6 0x4f9c40b4ef58c061814ad786830ad2217442a820d139a023c02089a70042205c3fa87911116280423c91bd086a48248c04e6d80e2051c1428fa70e0220cc25195af1cda158c2b482b504561e4497b8079102e4f9c87e44a386be05dc8658c070d1a538c9f385630ad201e425180149cdb01c44198091011e205c3c882ad26a920ce2b584d70f1e1704ad642bda33a0ad410585690f220c4440b4285828e01c432f9485050a0af437688330d8a281450a8a13142e27944e289df1cda297454f8ba5175e2ecc5d592b5040e3c243ce80ad0eee1de4411859f0aea12f42a981ef1de939b63628a051426321c50a8cbd13ca1c8c42c8351290a333c1e1838923360e1403b843d269618a47368755282e413a736c7030e0a2a041e1885300220f449f780e722f120ce1a89485106639b2644c395111520ce39187050e0621641a888330786466c03b923918520244046808f0eaa509a419d48510ce20cc4f8875518ce30a44458479219520ce43389f118ce222c23c90cb1da90af61428147290a1024038865f0e6e08cc41986c5140a28545098a1713ca27144ef82bd174a2c545d78bb31756081c80e879d0dee32743bb8779104630ec2cf8575097a22ba15ec0710e6e08b415e86030bfa1814a08808d28f10af60a380710e6e08cc3b3822d046a0d4442f8071269618a415e8177132e0e0c632c0d310c62f4e08c93f0857b0d440388bd3132e1a2c15e919897a701c40b7868117a601e2419c28500e21cdc116823506a2051c4198baf17662eac3ce8c6510aa18146444c65976648e44f49109247227a41a8868f18ca19ec43b84d7141214244f28206906708cc3b3822d046a20cc883c6030bfa18148834833a47220ca9dcd2bf0c6148e61a8817718ca301a419d34b0d0e1a140b78079057b157c2c48045007e14f2142c14700e20af43aa828527721b145028a1513ca48e47698832a773216ca4293b91cdb2ebc5d98bab256a432c60384790d1e39b444553b990b6521461490cb180e11e4347888b211b285450989e5190e534ca524c298e0a1c0c8464285857a1d540a3807127720a1423c945518521cdc113934b180e4eec30185fd279b4e6c4f753bba696301c343868502de05d403c855f0ab6023c9bc53b98d8a281450a89e5247220cc2fe86290e6e08c495f5239974a2da45d78bab20833aac5c348338d8a281450a89e5290a4104abe93cc850b0af43aa814700e220cc42e835d06be1cdc118828504fe48e44f4934b221148e642e923926961a1a91cc35f06ba2174409816f02ea10c403c831524724ee29c9c60322131a1c342816f0abe01e2419c2bd221220cc1139393087610cc0b78328a7270ae4a08885f21964e4c343868d0b1a46229c9c2b928224e4a9dcc9d3012252329c9c16f00f20ae404792398abe4d2c3425109857a01c4614c2310e6d109e34785470d090af60a39485057a109c376885310b61c1476a8177219610ec86084350d8a0a6415c843d140a0c2450a8cbd22122ebc5d98c29175544266678eed07860ee276aced52569432e0bb8c0721824d2a76ac7050e06216c42986ed0826269c021899b0782325c8bc4bd38bba166a213c147057a01c45e981750e6e2804213835d08750af615e94dc97a720cc03881470ece2f4c11b835d140210cc865843a9d03244c8474bd39402204c16e82e30456537415e843310ba0d7c1ab82631dda0c544fc8c0d14e2006448792191d0245ea538cbd3012120ce03887368ce7321c73842bd88f2211a0a3c2bd0e024464975874f00e2051c41993c502ea07440e78c5d04c229c41a88db50e6e43043394a7183a21cdc213ca01084e08da419c147057a1c0488c874d0e9e01c453883510e6e08d41168261221207440e784a10ce7118c8cc837d1daa158c1db88330b36218c339885ea2131c0488c92eb00324eea538c70122324bac53886c517d61e443ca87ed0d0248c40e8910918ba48e421d52318d8a005c00a8fbd2b26266a0a3c2bd0e024464975874d0e9e01c491893c5028e0d4439b8235045a4ee2251c1cd2725051e38092eb22324f1439b81750e0208345008beb0f2a50542b1823700f250b41ae8c5d26d64be49b28497038a051c251542d9402505411b807906ba069421c541585c608ac21c835f13d14f1600a8faaa4630af4380874d00e248c439b8235045a0d44380911925d64de49dcd3b90c06181404653b982ea33f497b868d10c6158c24b9188a727068c0695231857a1c0488c92eb0e9a1d3c0389230a6f3005c00c9588a4631c0439b8ed3246247029aad34b25ed48c64fc8c0d14022fac3c887950fda31ac23c9355246205d442e843aa463280491893559402486400b8015264208dc4cd89d30a220b8c3a384330496464e1ab9192a233204488c534b8d4a5302975c569101e1e3a918c175084e4a3a15ec2bd0d8a1d34038923125933b4ca385231974a2da45d58b870ffe48b64598d009da717f4769501f88b6407a8e0d02910ce4e6c1f08b1ea0cb0b8c95f42bd857a40262fe80711da71a8c3144eb5a56a1cdc11a822d102a157c4f44e819bf227826eac5650031320ea5594ba98cb1a342c69199132f36d421c830b0571128e5d28b79162a2da45968b4315f60f1c19d824b19050af615e8c070e9a1d3c0388c6509460d443a7874d00e23224a8889f118ce265c23c94ae9913) (ReplayFast.packedGroup 6 0x395c3a086570a1600342fd4c6b8f321cdc42d94850cbe535c1a1848b17b228545098cbd190e251c4338fc507860e1421e8c9b09364e6c7698587030a2afc5208fb285975084a4282cb174e2eb45b58bb12a1a2d1471a8a1513ca14ac6a642cb8cbe5084a42955b09162f647698a17209e52c49cd89df16ee2afc52082ca98cb291c962825f29c1314e53d8ab716a22c0c59887f5192e092c8f7849311121be41d087470c8e16ac629406b99a2321c8e1806b188929d652b82b714ea48245f0c755259129d63b3902526f90eb632d8ae4856f3ad43e0870114ae482453a8737046a08b494d85630ad601e49c082b713d218141aa816d01d6319442f42b7a41229d475a87c10e021cdc11a8a57045a4a6c2b1807927021d3c5f08f8d20520f9c380834f046a1f04116929b0ac601e42b5886713e2319c23f8c6b111a1fb4362879117c60adca08808f0d0e37bc07581a501a60eb41c34be1a53615ac8e08863271e4ee45f0899b0c0a37a29dcd2f51bd2269a9c0c5fd27014e3e8c08de913d94e0607b93b8a5e305b434351c1933218141aa938e94eb295c75a87c10e9a1d3c40d920923822ecc53a8b689817192c7698b7894eb2cb45ab833d08962c545d287010ed21c3423f92c7126627945c38511181629d45968b57067a112c56d8a5d11161d1c509826d190e251c1bb94c91f8a21e40c7858722e5302e4998c0b18894b1e4a48a15082a222c6edc2991bb5470652b8eb50f821d343a79209284247043808a751ed54b161008a46a56b112c19e8414a3833b4c8e04a758fda29d2817c1d917e13ad63a68eb5205d3d1e2fe86a314c93ad67a38a570e9a482495a8a5d153e2b6c5d28bab16d22d5c3ff86f728aa2e1c68089b9181a321c4e28a171112444c3628f5f16ae2b6c54f8a5d10f621e434787990b0e1eac787869d16f217f463b86310d0a03bc75a4f5f889a113c2068f5f1e1d4ad63a69209259149065888b050ffe3404584523196060f5459852098e5201c27a3ca570e9e1d347a38ba717662d645d68b17165e1ffc1f08f6b10cd3d1eaba8f47225b2c743288b209ed727c46338de49e8f3d1c43383e1160a19445844f478cbe27cc4f88cbd190e33444a38c67287a372c8e185871ed63d1c58887ff1bc93d1e225833d08fe3d1c1f090f3111622346568c591cf22b4c54b912ca27330345a38b5116a61ffc6808b4a9ed72e8423f8f6aa10f10e43c291bb0d16217430185fd08720ad4a414ef5a5ee1a2442e878508713b5644688892b8e1fd49b94e77a90a222a6dbc2db086535962fe8628985327143bb4bd3942a284c4f28c87294a2a865ea94a694af227441c814689474afc686441fa912301a15dcb6b0a222e220a3c071028e107c38087370946295c41a82bb13863f4423480790ac646ecad742bb8e020b8ca7182bb1fa1295e380874f106228043c8441f9dea051ca42841f10a6216c381870514ae2e945d78bab256a2a843aa8bd316d12fb62a3877e97a71a9c60386c517da356a550cbab174a1a9c4a68b2d162a1a9c60386c50daa1b5c1ec8f09002a303c1208b43092a2a8252bca570eaa107c38188591dea051c03886a7129a2214234846700f22f4c21193df24fe1a1c2ad86c5266e562c24a924097a71d54382885b10b2214ca428c2902ee301c21d86c5266e0ae4920825d2a39295e20f8ef5028e01c43b387050e06216c42994850d4e2534442846908ce3cdc03c89f10bba319c2cd8a570d8a1a04142889108f236da52bc859180e1a1c2118ed4883f051c0388737083e295c3aa822704622da44e1888508d201e484389e90c0a301c99b8e7694af107c5d58ba5028e01c439b8ef510261d9c58a84a314022cb4353888508d2119c19b83d900f208dc60785dd03f22d0c2cd855b14ae290e24b8495002d107e0a380710e6e128c1068ef5290a35943aa8227046209fc14389c3110a10f42348079210e290c23c8423083e2f4c3628891221328544f2957d294d2f4e60392970d0e023c020885525e1290e521835f0c0a301c99b885f10c62f4c1db4a438122023404789cd2b0a290a843c6032212157c36f90869acb051c038873709463bd4a4288130ece280489c822b03f2270c44284691dde0cdc03c88670bba27c42cd8c670ab6359452b51398e6e128c11b82e3220f1a9c4424ef59132051a6dbc43b22722a82142ceef23fa575c1424c0f849637e419d8c0f2229295e1ae843b062a05d400b467586be36da251c94d046a270a142d3811651051e0388147050a1c0477a8675094520d630188328947128c52b95ad0ac61a042b589e906be3e9c41a919908693e9e9f381d127893bd6380835d233a0ad415e85630ad21e441158079102e05bc9f38c5c8947128c3018e6d8c0a27a2251c833094627a233ac2850e02051c0388e6d06a21cdc1198235045a1d9c883883326aa295cad685630cea46648c884a129124094a414e6d850a1c040a38e6d14ae56b433a856b106a4f9c0e892192912005c01087f524621d54963483594ae56b42b586810cfa19d42b18c5d106a4b12736ce6d050a1c040a388671f4e180c30295af0ad21a0c9048ef49f4f051c43382850e0201c441984a32b5e15a47d38ef504564d5277ac9cd011a023c1f093790eaa266a736c2850e02051c03889f118ce3e9c73686030c0a56bc2b486831dea482615a8c5d0f22))) (q (q (ReplayFast.packedGroup 6 0x1f7ca42816f0d6611a45f083512702328485a843908f24f6c14c8c0b002e1b54344854714ea2e945d590f31c5e1dea65dcd5d1621302e04a86d71c1d2f8615b8147191611a4359816f14ae1f243ef879918161d545f08357087210d414c830b08f2125c8a99455002e1b5487286890a8e29d6a428a75142627143bd91ac97c356d4a898be094eb39dc53a8a0497c32f844334c0b856e051c64584690d6605bc52b87c9290a1e646058ba517561bdc65d8357087210d414c84790ef243cc717c9c9142d32ee9eb9490981752146058357086a3bbc23c8cba98173bac7768be193e2319ca428ccf1cee29d636284791ce61a1a52bc899056d182ea3d8d7d27090b2e34e869b11750ade16582b70eaa2da490485fb98162e1a18dc7010ad620cc8ec81998d1a066487042b794ae0b2c5ab8bb3056e2ebc58a860b143622dc18d83c3088a38ba18dc60b143622dc18d82cb056e295c5ab81f7165a0d3c58a85fb0e022ebc9048f45106a287411a822d253627a42b1860500f203ac0b6838701a610f408c8afb064a11fc1f284a88c170b2c15b8a5716ae2e94aca8bae8bf70c6c1658ba5056e2ebc5d98a570cbe2eac2fd875516d2182c119834f07da0e1421e95b92081182e5b48bab174a2ebc3fa8b5715b62a7c99d8a091406279463382071d562814445904d0a1e123c4d445fb856e0b2c5d98a5716ae2c545d78bab0f3a2e943fa83d487af321c4e28f5f1ce10f56222932486370b2c5d282b7175e1fd452b8b57176648245a1848b17b2285450989e5190e251c72b831b0eaa0f54119956d0e02182c39b43d596ae2ecc5d78adb14ba4cec59694c920461da438091c3279e4ad42c38799030a0a643c88795118615a448c907086370b2c5a18ba5056e2ebc3fa8a5716ae2f6450a89e51cae285c4ef8a13190e24fc5d98adb153e29743b38b150a4a092c19083a50e861d1c37c8b870a2e044c08890d91146228418d89832316209441585870b9d0b2e9048be107aa29d4165834f14ae0adc904876707ae219c1e190252052390ca0485fb0e023d1450e9141046a08b49f3929525364706a6f8790a2831c0441a8a1d18ca08b41db8635823201022fdd0252b4e41d43fa88670bf646b450a8a170f3a27944ef882504de35022fdd0252b4e39dc50285fb091e123432f9025235a1e7471a8f6b0c7618d49ab8411244d3dae5618a87135128761a787370712214c38187052a4517ee5c2864d204a2dda1ebc5fb07ae2e24812939087af27c463389f3190e48247b5860b1d9a1c0439b82350fda1e3c2b18079045a20d436283d70fea4d2c97a92f1134d182e3cc91e287af1c0441a87370f221e3c11a822d17c6158c9a5802128220f5a2fdc9f118ce27e460689f3290a39dc502848d091e17ec5308adf174e2c5c5d6901d0dee35345c48641239643622fdc9f118ce2814247848d290a27e44ef85250bf63ffc50e879d0c162e8250ec9f3190e408c4fc89df1ffe27c4633887910ee208c8f0844f0afe45044c08983118e287445e460b93e6321c811848f091a27c463387b30f3a2a5c52a8b832226231c787902523161a745ba45fba90a27e460689f315ae29645898ba3175240746a68b850c8243641a589e687ab295c1ea875528410f5652b8b5914ea0adc9048767160614941ea886707d62ba45a58bbf0c9a2d221eacb5116aa1fd455b8a392412197c4f989f913e2321c4e289df181a319c44588890d8a0f545a591130bf61e6485288228bf71c0441a8737046a08b494d934b1332158c30283d7a5e201e21eacb510fea2adcabf8b5304921bdc3ce8d4d1bb21ddc8478e35097a15e44b08552859729d452b82b724120b2c29287550c1617ec43383d7177e3ad49048bbf10ce0f548144f458e561f2c8ca4eb5a69e2cd2635c0f1071917ee2fd89f118ce31ac5d38bb11e8a2d12635c9f118ce31aca9f85ad110e3ad45a0904f8fea2cf275ac7ed13e22f7463389f3128e321c1a18fc51d6a1e6487087cd10ee05fc9c0904f0fea1ff45878b7307aa1a6c2498f34a09f2c4ca638ba29d6b0d0c4f88bdd13e6251c65e8701106a1cdc3c8878f258e08d4116829917c6158c21e841d2822023c03c815306aa03ac069838702020f0c7e04c6b93e2319c4fc8c0d13be27cc6438bd9111622245808a77146a2acc5a08b3d091a0c8480e8c6b10f221dc41191e1089e15fc7874c6b967a2d045598a3514ee1c043cc87b3106a1cdc11a822d253627b42b180ad00f205fc45f9093114e314e37c87408c172d445aa8b03166248c43fa8c9710ce21344fc89f1181a319c5ee8c528bf7197ca4293750bf631ac43383d7177e3ad45098c87209e21e443b91c1167e2cf459a86f70c16103a8e0c34307aa2c3c5888b070c16279a827d4d707aa2c4c3ce8b109d6b52145028e7717b212342478b3f14ee2acc5a08b3d29ae2cd471a86d2977f17f45df4e35a3c216ac4ee89e51a9931aea4289f313f227c464389c513be319c5028e7717b22cfc53b8a3515662d0459e94d70dee39c48f08f5e8bf72d445818b53277a2cc2165ca7514ae0adc904876704660b2c3808f5d0e6e43849c085fb2b4a08cc380873718d6219c1e88bb698d71e644f98c8723c517ee5a3865716910b2e32f948528420b2c3cc87370dda1c0c3828c6b14c22a8c5d38b6b2a1a2d144f58651142a0d0c05689e51252) (ReplayFast.packedGroup 6 0x197c3ff83bf081628b455589cb1112333c50a89e5197a35346358b1707d229d45714c6b9112284c4e28c87142a38049298d951d8a34c46168583059e06442d38f212255272e44c89ca94eb54442fe86ad14c925be3ff886726b227cc4fc89f1181a319c6a690f31a4e16ac24381bd010a232c482896f04a629d40f8895e93971b145558a2d0ffe2c5c4e58867078630944dc8d4d0c762c22612c8ef10ba109a4e5c9f313f227c46668c87181a319c6ca8ec51a3634c46a68ac521e60b3c2c181912125102e789852507ce102a477cccd190e02a2205c89910ce27c463390f313f230346a689f313fa22dc3ff9359048a092c1248ccf06c6272c47785fd0d8a197c205842715bd102e0de85ab138a321c01d908f1196244c4b78a7512be102c315806305423d6253ac5ab0c8212fc28c49cba1e606f42d58ccd19c6091412582490ffe34cc23c89c500760d8c32f89cb179a027c0508ab315be12c41a78de50f4610f492e8ab693972714643803b1f0e257c315840b8812102c69894fc8c572584489862a91df219c4f98c87199a1ffc5bd8abf1d8a346c2c18610877f051c58687ff050a1d9497f83e7077d22be2cb8070877f17f466786c50d460efc314484784320f8443389f3199a1c6426f910b0b0a27e46068c8f006227f445b89f118ce33443d3880900461224423402387c2231c4e587bd00be4b0c1a08022908f47243de89cb139e231c46181b108a612aa3d3c21907c2219c4f98ccd0e32137c4fc8c0d191e00c41f0886713f2303480e87410e8627c463389f3199e222c2d581bd211e3cbc7c39124850b226414247a58382064c0f1467380e218a2315c8ef0012154c3bb877f0f4e42da308c86713e2319c4fc8c0d199e1d04445908f096a25942734285828e3c4c32f88471e6e27cc4fc8ccd138a30341428adf174e2e7c5d694fd162e4a949f08b2f1a823534a658409090e354488585ab211e1c643d2891312c212d485b855318490a160a38f3713e633446438ccd1dde3c4c14285fd0c222e645948b111d224e9c22a82190d1e136480883788c230a140a38f3713f230344f98c870eca29d43ff8d4d2a72142436283b2884f27146438d1b084e30b21d9c5fd18ee178c35192ed107207040c9807103c614f40a0862a850b051c79b89f118ce27cc6688c87199a3bbc6358a750ffe37940a38f3713e6321c7778ccd19a231ac53a865f050a211c3398c87199a0ce41ab89e7076649343088b488ce7051c79b89f3190e3bbc6668cd118d629d432f828513f2303442384791e261d942f188af0ce635046a682410a120ee41e08407027e14f2457c855115d31ae7898b9916522c445ba8e91274e115410c861d06f122be79b89f3190e22bc53acb271a522e5a457cf3713f230344f989c5190e197c3ff8d411a9a54e417d85ab0d8a06f47b58c7d0c82257c0f888af0d1e1a142a38c2d15962c941a090d8915f21ec68d94048ce720e403842859e6e27c463389f9181a27cc4e28c87199a211c7898c81050a11fcaeb937328fe4e9c5628d95110e1e8c6a08d4d1a3634c425a8583059e079c61687790b5622bc150440f9426103c3394a579bca0c9487d8a168caf2e8c6a08ba88c1701dc98545fba5a23fd4ab044119762496c5aa42b787ce0fa4571429b96a21ffc5a9428781de44c20a3c2b72412295c0a3829b0e021f2439b8287174a2ebc3fa84110eaa17ec5b44411962a2d5c5d787c9220e379423f8411143656445964287a4120adc14d87c90e021cdc0a3860b044e08c414482872536270c2b18fd100f206840ce913102a24fc2305d209056e0a6c3e487010e6e295c0a387670f921c04883902508222804a4f87910fda516a208c2e30f921c04116800f0ac64a6a14dc4111756051c5ab8a57175e2e94305838f290a11fc6f28a151426285c50d89e5128e277c45b82071a820a6c5968a750cad1ac663987031501195e5d782b724122c54192882510561e642e39107087a003c25484ad0d62166c1e183e503aa157c50e8afb045a0e0c0a5811913d10a6e56d8a9f14ba0cf46bb843f1e3a105458a82f503de0a6c3aa825316d2240c2e6850f257110463058147056e482432b834f08220fb411983892ac211b40078c8b0d621cdc42988590e061c14a968a810ab646f4639927f19b110462088a15197a295c3b390252a2110463058657069e0adc904841119161f7439587df270254c48ca4411828e295c73b94f91eb61d9c32b9485056e4824883800f0d6240942ee859b0a8e10425f0cde516911046ab895110dee06f432f89f313f2271460687770efe35346a082c705ee07bc2d58f6b0c82257c2088ab71d020a8236ec5fd2025195e36e875514ae2f8450a865697c332f44f28d6f294d195e36e814714ae39dc3aa958d2412195c3288ed316d91b7652b81470ece1494a4295771e6e55e4a9c89f913e2277c6068c671ffe39dc6f281bd0dba55c417d8a7b16061bdc3a083251e4616ac4128581118e4172305ca57028e182c5ab950f1686122c53ac75528a9182e52b81470c161d54a4293ff0d65182e53a8a57028e0adc3058c8b0e5611b4a4286b3142a32f443393ef078631aa305d4850d4e221421e95170c161acc23f8a1b116e4aac5a08f27160129d652b9485028e544c65c86b39bca4e120a3ca57056e48240a387990f921c7c64587dd0e56)) (q (ReplayFast.packedGroup 6 0x1e4a2efc70906ba3b8a201c5df028e008c5d28403028e008c58a8b9d165a08645d98ba51ba20f647938b7917661bbc56d8a9f14ba2e1c2f48f170dde2f9c50a8ceb13852f9e499917d213224a41bc84df06822f9a790c35f2195100e58a8b9d16f22cb45d986ef15b62a7c52e8dd107b22e1c36786d10bd2100c78bc69b07d62f2482344039e4e086437789c3126627948be892906f21df426f834101be100a4e1ca09059a259624389c28bbf01c476985de91e3202428b87408bbf008c0a38b9d174a1d945bc876917661bbc58a8adb153e297432f8f270bbe25945ab92451d9a490c3db8a1514261a744f28065117e25f45c388f10aae169c404874091e31bbc2f4895f06960d2445384df0a2a23c2751c497092a4f124b2c5e312ca46644fd8ea30dae1b549e28fa705661c24383867513d1177e78b85df12c93c5e5d98b790d8a3c9c3b48adb153e29747518b5708fe111478b869d0d3622f47ac8a15142627943be907b1e413d6623f8adb153e32b4445880b20fa2f32793cfc317920efa790cccd128e3f0c46188bd12322f340db8419249e105a78bcb57088a1da43778adb153e297432f887b2b32282450185ad101638041f58b870da217a45e68d7312c20d2c1a485571146436426f88f09d4746644fd83511e2e301c8ec8ea313d215a438482b5223210e40ba8faa9e2f4d2c1568beb0cea10e44f4867b2339390e95f92f89c270aaca0040239072008a6b6d2bf0bfa03dc3164023a012008a56ad38100f1287e04f80a1095d008ead388990045243e3e18884908f005448746478b421d02142c96d1d0e4dc20ddc00f1109008e0a392ff20520f9c14281470eca178c4b280230376191c55f86d38c9a2b0a323c86713e2319c76689f9181a1df43778e8113e63334671881b0c8e2dec5b68b490f4e3f0c8898ccf111a30743f6847909122cd45e68357117a05fc7448079055a430434087928c8f219c37789f9181a3a044f98ccd19c627c46338769111a211c7e186d28377051c43389fd116e27e464782850eca008c0dd864693f746641a8896d886a10cc0b78270837706ec721464790ce27c46338ecd13f230343be86ef1d0227cc6668ce30bc625943238b7b16921e9c7e18ccf19d6223460e87ed08f2122459a8bcd06ae22f40bf8e8900f23da486082ad02ee2fac4f746478dde219c4fc8c0d1d0227cc6668ce30bc625943b4881b12da3f0c369864692db219c2f189651036211e4fc8c0d0efa1bbc74089f3199a338c4f88c670ed233ac446896d0da71b4c4238b2e92db321c3d389c28047226401195a692cb1f140388eea91c70fac45e4023804640a21dfc7b915a904ce3838a1e804702940a387651c261bbc362828513e627e44fe8ccd191e22dc53a802306c60efc09994088efb092440587728da711e4a7e8351233210cc7288435055a08e440a838a8c8f27f445b89f3199a1df2136c5870e2904ce2f18eeb026609b21dfc3e70377028404e827904962acc1a780a1013e2594257413393e61e9c4f88c6713f2303456286ef1d02197c6b6888b195a1fb432686d303620f9c36281bb13e61bbc4fc8c0d1d0227f445b89fb11c627c45ee865f077e04ca138c2ad00f104ce6668fc30dde3a046718c870a4a47fc25784ab117a22ec222896d0c8e3d044af88d5016602b400485190e8a09ac138871702661e645a58aef1e2e4d2c03c81e125d93c5e1568f6917d627da775c7c50ac639ce352859a92cb028404f847908fe12c455b843d0866394421a82ad02ee4d2c8ec897e84db27cc3d389f118ce27e46068ac5199a3f0c67186ef0a4a197c13683e713e2319c6568abf13f230347408b6d0da22f3445e861193fa22dc4f98c8708b201a443d426d957e1bbc4fc8c0d1d0227cc6668887037a1dcc3a085ab211e26a44b2851509ce318413686108f4f321c66687b7227a48a2308cabf13e633347e18ce313fa22dc643909309ce1164630904704d6561a011c6ef13f2303474089f3199a338c6478cd10ed2206c7218611165e2deca6583e10f4e442c01887191012161426f80230da22e22308c6ef13f230347408e730c213a0601e803b0e8939ce4f88c670cbe35b465685250c9a2c8437789f3199a0fac7e18ce313f2303464382191a521c6445e88bb117e137c4b686471e8244944534d6d8dde27c463389f9181a2b1444381bd0ee61d0401d8d6c9c872abc1f090488c2327c463389f9181a2b144f98ccd19c6321c65e86ef0a4a2c7c5419309157e0f8489f87192b921842709c14725fd362e2b1859a9adb16ac3694d2988ba35b2142c1471e260a145cc91ad2ade320e4f98ccd18e73b4c53ac4d91b1601c24e5c2d71e2d270e8ff8e128efb47244ff46478016091428c874487d713943db8714877f092c3a283a30c8e06ec4d44285850a051c1df8b0f172e1df44e583eb174e270c79d49cb93e602921f5ca5115262b3c6668c871b2a3b1468d8d31042e13642c181911396285465e88670c2e0fac5b98bbf15e9272e45d8889111a12248a1477d972e3c4c32f89cb13e61df479449c388f24dccab8834f08ca4694650817702de1f644a689c30d5a0b5c64149cb90ce0fac57a8f472b4d1df63d18a51159e333464389c51b2a3b1468d8d31059e08442c181911186019448c897d081630b43be8807088a0a82205c5a922550efe14281470eca) (ReplayFast.packedGroup 6 0x1d8402583f901a22e945d787f50dde3cb44208bab0f3622bc7cf846516ae379450a8a171c0227944ef8e469f3f2ebc5d5879b00960fe45d286ef110a12647a38b79170e17a47719561070a4f5c19c8f9e9dc72e94377820d045e1c5c03c89ad0bba165c6218ee30a7922be3538f2c908344c489240d19e5a051c011875f0ec203447a390631da603dc03884f7224a22043f28f13045e29d4ab08c0513f24fba068cf2d028e008c3af876101a24fc2140c075037611b4ab094470d8a4764140835506a62102140d1d900ea06ec236838507160a04075819510821a24384878504150a163538075037611b4039835102de0a147ac8ef506160ad436a86d7253903461fc804b2262449478980d1001e22bc00785dd00961a9c29e86b31102166a359c55b0abe148a068c6a70a4a22143cc80d1045e4bec89e40d1a90a09a4ab0838520f60d4406886b30a8e284c4e291a3235944f6106822f0e2e01e44d685dd188614f483a8f432b4d44963538bdb00e24494442513187f203c40f08e96a24b1a9c007888121f717746c550cb910a4e1c0788bdaa10f521456b8a9b17462be45d483e912df25bc667507d845e01e283dcad715362e8c5a08ba907a225bc8fe5071936a4afa6b2c5fd14ca03d45df8d65257d40368068b70a0932bd432a8b80a08f1bac29a8ed2a083222c4af82fb03e246ca1e5c3cb1a5940b615a820a9f571c241054f2d8046227278bcbb12b2a2d62773c19b033a0e1a762cb7709c22dea721cb8509c22e226b2c9b500e133a612093588b230d742c8447d800e0d240f48415083611f40b14c838a2a2492636c35d087131ae185843497cf4d448984bc9999a29d256acaad13e520ee74488111dcd18566668cd10c2a257a41cc01b01f519ce6b8835f10bd109e80c86dc876724a42f48b8682e746ec4f740239132008a0b4cb4b067a2c82011c1470cbe05a40b98023173a2f245d9402382e605a40a380230eb6197c81683b31e2222cc9db43b3ab6e109c32883b28c57062c5dc43b39706291456183b2884f28f455d8b6507671ffc4448c6b28a10ac61ac8c6c82e70ac40b48ba5028e2e743778173084e2d5c76683b314290ac60a380230eb6459c0b980230eb60ac450a8e010d4656dc377862a8563109c0b4867305611d967668b1a8ce719447668b4a884f05cc0a380230eb617f43518d6500e2406486a8e88856305cc0b4802305621d6c5b186ef0d46109c50a8e010c5729d46b244278eb6563444643b39c0231ca158c02302e60ac43ad8b630dde0ecc641886687670f7458e42b18bfa100c95f82b10f8a19ca158d2bf13f63d6403c842f27020ecc038417380461d6c31594b882d3051c011875b0cbe1d945ce8b6902d22eac0b98b79174a1ffc5d98b69084e26e46808b8682e72e945d587ff173a2ecc3d18adb153e138c92a8ce91d8a48ec2d581bd135a26a462182fb1a8105a63b28bb3028e2e745d286ef0d8a008c41c85fd10762cb456a8b57067a05cc95f84a323b21a140a985630ad201e40b4816d278a27a4408832d05623cb47d584790f324cf20b9c6c502e52b565968bb315b62a7c52e86c51c861f1c5f38b4306764f5ca0e82cd283624a43218b86907720e42fe86c500461d6c0a3883b257e476434295010ac62b5241dc0230d8a20e441d81738f8e05ca41dc4031c8520e63b28b7900461d6ca5b44038f8e100a3b2c14700461d6c8b380230eb640b431587650bfa051c78986c500461d6c769807106f629d480c87991076007c6028a0b10ee1a3ca459502900b118411783510709109e6438ccd0bfa182436287a3084e45d43ff8805159e2a4c9408b628ecb20e478b80710d8a1d942fe92bf09461a142b18815226140a66a288ba9f571c249758fab002d404e00f8707264d1d960118f1700e21b143b2934b00f2404c30292f0a0271b149a591d900e21d9403c875b279a20c438492eb268607749764fab90224d0a78bc6c51e2e18ac0b9c5fd00ee1a8c63b91d902e6508a7afc0e723893c5e41c86c5028e3eac8098e4300ee17f47af86a302e6301c9cb8f17133d404e0a38fab00461d6c82950118ac646727d5c0230c5617f430486c51ebe1d6c32f86a318ee4e5c60392f702ea0afc2018f17134e00d44a789cd13a625fc4f583dd1b521bbc5ea83dd1a321edc4338fb313f218446068887037a121c3a08cff0b5626a27d3c35f219649ac00a4f879eb2158c3ca4f5f8e0e15ac9759119019d3d661a8927b00f13c5e3849119002d3bae42c867729b51d962f08eea8807118419784028c57008c3ad947088070ab411782e8804720e401143b386a2466484340239132008c0a38b9d0eca197c5d98403179218ac2fe865f17921b145d58ba50ffe109c4dc82070a120eca5e4cba517561ffc56d8a5d18d622246be82068c572de458a8147173a2ecc5d587a3174a1ffc92d8b570c56366c471cbc917a918ae0a3865f08122e1c5d28b9d17561ffc0458bb31e4e1bbc56d8a9f14ba1b3c36885e90c56121c5e6891311c60a8480e81f513ce26e2471c7a30ef24b5c4e384591c02238a315cba517561ffc5ce86ef15b62a7c67490f309ca285450989e5125227146a09353203a18ac5e64ee38a12081a201d00908052f9e1ab85fd17ce3c84771880f10224f140ba90c109453b8e2ef89e90e0e4cd25f3c497092a4f142b4880f29b2)))) (q (q (q (ReplayFast.packedGroup 6 0x11e49428b3b06a246941dc8c23235d03460688b2507622bcc1f1886713e2319c3538b9717361fd46f28b4f075a2f6c3e88bf702de393c77a43b197362e5c0688b250d4e1fd40258d6f13e2319c6f28b4f075a1f3c5ed87d117ee05bc0f08ef50d8a1b5436b929f1dc60fcc59d43ad8d4e01c487d92e081a3449403991311ada403202cc0590796034479686a720620f2c9f8406192b243ca02cc059174a008c5d787f501a20f2c79681470ebe01843cc8bdb27e2418c7698fdb01da14e42768c7713d2304c3628de511222d5c23c8c5c80c33cb43538059174a008c5d780d1028e1d84134875f00e243ec3b48885087a4b7425f40598796034401181470cbe3df43cc805915262e8c5938af507c6219c4f989f913e233344e289df18ce0184789948517421c5485e88252346356c445857d19a6412c8958961147d0186796805900463df40a3875f01a20f2c3538bdb164e2bd41f1886713e633343cc865b16e617f48318ed320aa3f6c0d0819b01da1364276868b1ef21c744d38785041a31741ae83b080b3008c0a3875f1e5a03441e587610a4a3df43538a75290a0eb43cc826920f635bc37789f313f227c46718ccd13be30345ee805300b2018461f9229104a208c7408cdf1966084c17785a10b9e12d44c088ff12d6228446382530a320d041e884831bb941ee3778525210d0eb61d69031a0c63b4c7cfcfdb26a129d601181470ebe3cb406883cb1efa1e645ed817f20f6149453a8d6f19c71fd44f989f9199a277c6068ce3187e48a47ff882319be086c2be8f9e94eb1bbc57c83e310ce27cc6668a751da640c283dcb2b15ca196c58f8ed30a7244f41f488669f3f168481d43ad875a2c7a7bec3cb00e23b4c9f84e9b867641025f9cb1b07c62ba2527c2ad0ce92106184820104cd0f2e0118841175e0f2c5d5879b174a52140a3875f0ec2012c0688f2d0d4e304c6f290f316ae11e49eb83f306ae293c21992dd0bba2204038859b0d6614f2527c299013208f4618828d138e0904457c9e51a81210601181470ec209a43af852501a20f2c78988af290a197c4208b2717420f743cd8bf29083051c011875f10821d84134852501a20f2c78988af290a012c7968a4f00e23b4c8b3879b165235bc4f989f913e233346068c671d3637942ee92dd16a5210601181470ec209a43af852501a20f2c78988af290a197c4208799149e2c9c5d083dd17e745bc43390bd199e27cc2be85a3138a173c3bb898112ea44aa527c799028e008c3af8f2d0d4e1d84134852501a20f2c78988af0096459c89e85fd20c62fcc769886709ee13b4a2683c32a261f9452782e505c225be12d828c915f521456b8a9b17462cac5d483dd12dd0f2e0688f2d028e008c3af83cb174a2ebc5968f7d115d12fe3fa86ef165a2a7c52e8b5708fe0cf46f28a15142624cc4f28929128e32cc66f84bf28ba105405f81ef05ea22ac482891904a63e3c9054f7d91021a9c3fa86ef00e243ec76992dd16f22d5c19e8de507662852457c3cb00462ebc5d287f5028e1d7c3b0804b1e5a1a9c420879917b61f444578b571bca304e50a8a171c0227944ef907a915f07840b78ef5034e1b5436b80e5278a0acc21c885d06ba1a2c2b5808e9083441c79643cb9efa210421e80d11e5a197c1e5879917b62fdc8a9916718250f2e0a380230ebe3df4420843d115e1d8402580d11e5a197c03890fb25ba3b4c60987f5079611bc0f081a102a205241e183f30202219c4f88c6717ba379458d8f9f1661304e5678a93164e2dccab88b5107ba0cf44338faf13e627c406f8cd1128e319c6f2888d195a23221e5d14d0fea1bbc16f82e313e627e44f88ccd13be30346338bdd19c63ffc6598cdf04820a341f98de516362d2c59888f10a2a121460983ca9efb210445780d11e5a051c011875f17462cac37783dd10ce27cc4f88cbd199a251c6338a751ef946ce2b192dc9efb220421e90fb25ba2d54103847f067a3b3420b88590d8a3df27cfc4850795210645780d11e5a051c011875f0ec2210414281e1110a1e647cf8f7922a6459a7bccb272ae22d441ee843f067a219c7d789f301aa251c7bc81a6a2cf051c011875f0ec2012c068913d2299454e0799062a29b35bc8a0cb1f227f1934590513d8fea27cc4fc8ccd13be303483dc8230b8e3a6a7cfc1e100e601d4025816f1dea1b1436a86d71dc60f0c1f9886713e2319c76a4e9b8dde1fd453a8e9a9dc7053c6e1922b06ae12544b64e479bca288c59848418cbe2b5c54d8b2b07ba219c4f989f119a2251c633828502fe21045aa847f087e0cf46f28ecd195a105c46486c502a631dc5bb484183c205bc0d380f320e90a165ed888485030f74593420788fe10fc19e92c681a3051c01187610cbe09a41b180d1175e210457d8281040e0fb41a78f2d0d4e2eac3cd8ba50fea1bbc142846516ae379450a8a131c02271453a87170eee3b4c10685472876568c7114285828e008c3b082852ac1081e5d5879b174a1fd43778b4327ae0f3c8798a151426285c50d8e0113ca27144ef88b70e2a1c5c1038e570eee208c2be914d0b420874895897b11f90a1601181471e5a221424c8baf17561e6c3af876105123b8a140c0d110822e940118baf0fea1bbc79681470ebe1d84353912500ea01cc14281bb1ada2d5c3cc8de5142a380438b820d050121060a380230ebe) (ReplayFast.packedGroup 6 0x5e40118dff1439388637b8c7a9bff1d443a9949f28d6292c93f8da18ea607da525c64b1639287650e8e9b1496287268fd4851a01292e2fe86a31da6292c80c8fe0998f390c2708ec516ce4ea492a4a1d943a008c3ae926d28d232d697884e12549314694e8b60943b49b40bc89b5aaf251b480b84e118a121b63fa8bb08e3f1fd45cd43cb9a3e2c9218dcdff15f90a1e2cc87ea82f30c6c6b6871f063649b47bc802307f61d742fe926d02f24064a8080710d0a13c43f58627136905e6011875d07f617f493683cb02f20a1c70f870906a608949d986290d564afc8ca953d1fa6537c8234287850e0d540778cc7257d05e609981790a411c7e18d926d1ef249b43b185fd00463b4c03884f709da1fac17382e51b42387c1a98eb710da4652208c7230e3e2872207d0bf16910f5e00b942a8637008c208875128d20c6c01184110ea61d44936865f07ae103c5ae8b650dee3a62207d485081e32d45a98b0323421e744f289dd23f932d6a42840f196a38845c192fd1afa4132710d0591c4132d63ce8e20881f2d545d486f721910f5e1a78861290a4bc465a8a3d14fe2aec5ad8b4716ba2d942f486f70f3a103c445911308f20f5c84a89b91edd32d6978948523ea32d45a58a45150e2db45848b830dee413450a8a13142e103c4f289c513be17bc2f68d4d203a3b242e688a70a1e25e42a9504d9112222c8268e35091e3daa65accb52617192c5a44cb5996a416637b8eab1372303464389c5142e39c482c8778a3eb1e748fa53099896324c1208479291e2fba18dc02308221d44904926d06364c2441a8b8916d643843298c1315f94c26936841100461d4418d9209106a438460994cf0fea1e64984925b168d4c263a88c132746483e3fa925a9bd30d4c9074c1387fa03c40f0935c8637008c97d87010ea61d44028920910aa215c436831b0c163d1439b822d253615a42b18c1300f2024c0478ee701d605b46e1812301a520d63808737106a08d4116929b0ad2304ca088de9011d304e40b8c12a5f71c043a9920910c20fc41a78def1e8a1814301873718ca08b497cc041189549ae5408a66a4970b7416f838a882310445bd8b8924da2ec4011864b16d61d7458b924b27da2eb4a7e8088a49749b45d887f500462c5c78b950b142e4b0c4ef88591aba1e649764411a4da10449f6901724963c4492d524b882249b4011926b0eba13847628b6709c6492a935d26d202e104478988a5004649b4935441188222dc45bf802325f21d743258b60a5f349b45cd87f5169e008c586844507aa24ec3cc8b3b25da21649614411804610443ae926d09c24bc65c28b770c962d9a7bbcf7710ed1046011926d202e1bbc20888a589c24baa208d2c310b2179c30286031c3e0794976879909c21bbc5c28a5915362b5c5bb8411248a478c40588090da228245e68e011252229438a52ed869e21846328c4b212a07349f150c996262d047e390c8a5d72c4c5a08fc7127a387285fcb77160e42fc59a52d1841a0354a1d5017a02e2d52935c3f109c249ac5d45137927e44da964cb6316e64b1e3258b8094d303d41fe8a68a58b194c57152c390c249ea952cb6116e24a763258b7ea51f192ca24528183f2010a93fc64b168d41868308b08a4f70fc475b834f2b42217c0088707150149b644d8022a4d721843ff834f184a26e45098d4121e6090423c9094a4bb54845a44e99960a2d945ad8b47166617a474c8df8a49f1ffc5c1524d8c962d8a919c7ff16c948c63ff8b74a18b0f4c1d0414781be051a7bec11101b2431233bc8590cee3df453c52278fbe08ac39b51fd96aa357458151ef9746472e5a08e1d162547165d08b3f1c3a2c428decc8b110a1cdc171846ea35f08cca54513d88d644f28b3c3d1167d05e604a801d0aca05e4346514d9fa21a1c48bc2e3032e01e22c1c4a909560bb40d5891684db160c1364efd9dfa2c9289ec22f2ac1449619e89e69c433884ad44cf9867a321c4a3944f263e33e2883c5c10b7a135c04850fba6964a3c342508783c21baa0ccc56b23b206648094c138e02304a764c6f71d91338e8708ce29b7f36fc3b9507b887e3eba82ad2ab1d69411e5fa82d908e941060e281cd029d40c63d691e2a01b21dc43d844524653f1e9e1948716813df62b193669ef31f848044e9b8d463a6c63b4f2d980a3b8e4fc8d6e9d373a6c0e090469d371a8c5254e4fa4da4fc26ffcb7b0c9e2e2253aca751749377638092ea9adb48247694ce38e024f9c609c79117c61cda5fbc5970c5129d670e8b4294db1114643894723c610543cc8fc693d319445b049a987c229b24d2c11321b123fe3a283991ae5224615684be81f31c1c2b580f88b5721640bb8dff0ce912fe3c8885b08750f2e03993808763215c1c341338c0604ca1d6cc0d13be1fe43b982ef1049051e06c89a481a306b40ed4059942a24fc8d5402380b2051c01187610ebe3cb45ce8b9717361fd45478acb04d2197c0688f1317320ec457983ad164a0f8c4338ccf13e627e44f88c0d18ce35345f790f30b5606f417d89a90c823a6c5e343ad8d4e0fa443389f913e230346338bef21e6349c1208479250a2cec650894d07da05bc1d643b18fea2a3c56582690cbe0ec45928d6f07ba27cc4fc89f1199e30346338d4d17de43cc69385ab037a121c820864113510ec67a392fe875b394c8798d270d8a)) (q (ReplayFast.packedGroup 6 0x2adc51c951916a61a6c3ce8e7113ce1bdc3bc8457068e0d1446188bb1232228485b8515198533e60bc88a51276226c67c8701033247f423f8f7f167a2e8c587834323be254c4a88a6d18ce358a7bfc47f0e0243ac1e1887110aa3dfc426834306920d2c9758a35156629dc3fa925b2b3238cc3d987b50d3a22ec4508515166d43ae23f8701088a49447bf86050c06471423f84451bca496c50a8a1b0f3224fc45b8733239612a411690eaa4a311fc426834325d62c043fa8325233e37927bfc47f1efe47163f687f514da24f48e54f7f888a3dfa0ccc70107f60664956885719614596429935699f34dc467c8c9ba6fa52146f2925b142a1e64a6b83431252471437690b2927705e449d8c2526ce326c574864f1691326e0bc893b184a4d9c44d8c9b1b0b2c7c68ec64f15c9326e4308c9a99f3517ca42925a99374b540fb493b9136229483b8cf9127628e455b8b5114f64dec58d8b31090a347249dc4450e0205e464d893b148a2e145618a87166e2c843fa847b078a496c166879912661ccc106920a99371114380907714a22a4c5678b73164e2cf4993957103ee0f1457a89b5059a0ffc080893324160dcc10680d50e66052c0f090e092771114380907702f2197c64d85e91b0a2cac5188a73155e2c643fa893b1bca496cacc8aff142a1e643d987b50d1e1a74494873323b222ec37c86fb044e49444e64d858cbe326c2f4844520ee05e43278d8510aa11fc8b287f51eff3794acc8a130d1e251c7bf516594b22a6c56b8d1d1681361623f81f71c2a2b9c5148a6b154e34761e282cd127e24a44a1916a993711145208abf15062c7c59a952116ee1fd464d83c5059a496c2c389330f6a552267cd07719f228e455b8b5114f64dec58d8b3116a612141e28d1c99f3226c6c2937d19f22e14927935d170533e68b2817924aa0ffc67c8870a2cb2cac8b2935d16514df65d08ba3290a4d7267cc855290a11fc6f28cf914254dc65b98b7716ea48c49aec79d24b5495692a935d14a22a4c5679370a6eb2b9457c8af726822b8a9b8cb27264e2bd29b3cb6d169629145618a8716424c9c5774fef8e021f04398873328ca3fba92ad25526c22cd451a8ab314ee2cc458c8ae7264f11fc9935361878a0f3c5725255a0ee49545a48b1b166247c45745255888a4d749b08a35156629dc58c925515cd4d8623d85e926c234ec49e8cd113ce345c594536195ca28a45358aa715ee347668e82cca6bb290455f8a83163e2cd4a908aed021626d20ccc70103314d5e42b92aca69f1c043e087310e66519411882272535471649f89290dee47120ccc233255a42cc61a885d0f9a066299ed54517c61e5299dc3fd142146861f88a109f730ffc5084d39976221b4a9b8cde914b22945bd8b890bd22e9c5cf86ef16b205e444d8f17142a284c4948efb06862cbc5a291a1196b218443849b586860f1469c48a5a64a22945bf85e9172e2d3c222889b17362b2c52681790cbe1c7c942888b24b6566450a8a130f661ed434e8947115a230c4758919122e26d459d4917927e0d0c24d8929082a3ee47d282510749229644d88a5202e2d42452d325114a1134452889b1969229644d8179122e22945d18c250f5a478c50688b7167a477c99d8b0e914b245c0bc8c25122e226c0bc88a52677012c93683ff266a21c2936c6e324da151299ac8550d0a1a1c23993612669229637788a4a66b012c73086e90a89245e992889b02f2245c5288a93159e2e8c5c08af50f5a111443c8a09140624fc6338d3b1ff62cf4ab88de5290a4c9c59383f118e2388c9615327888a0cf484a4d3b86860f3c69d4917913605e448b89b590c221c41fa83f11369245e44d8e430dde4c9444d8179122e21ac9938c711149245e992889b02f24c9c438817910aa215c48b86870d1a1b8c239853b099a16e429153278bd241dc4948a0923c61eb457c8b4123e22caa992c89b263f43245b952c796964a963278ae8a53b2dfc3278af2a4db150c26294eaa4ab11fc84a44479f8a111c20b51fd881e2dca8facd87160546861f883fb2a1543267628b70a17f24a41664d39859a24fc69c509587b6037482cd00b059941362f48fe19d9a3f4e77d8a12922f3a6c1c383891fea245a7b7c2e300f1388e1a786050c0645a49408e229d3703140ca80fa9d3321846784e1587fe21c2612c86123f5292e5258b20950b2c943cd8b288b9b357457f417982f2225c01145b58c962e12044c79b011105e60bc8d6d24da05e43518ed31d36406403885970b6a540a1eac32525e505e60bc8b7307aa2c9c0bc8b5124da008c0fb875d089b4b1c5b143d5a4da05e45d38b511746008c5428ba1290a1e74226875307a91136011817916a249b45d18ba7150a2e84a42879d16e62b3c5498a51172e3c4c70a875d07f62d8c61284e313b6284c6a48d150b9a208c0c8844d0b963c3c4454e1582f22d449368ba3174e2a145d094850f3a0f561ea8b0e950b05e45b98023150a4b1c78d4a8582f22e040bc8b73004649b45a88a85167a3a645d38ba3172e1eb470a8b0e950b05e45b9802317022a1474cc75d24992a160bc8ba724da2e8c01192fb172e1eb44308b51161e49ecab8844524b60c948f187ed1416283433b89df116e381425685c7150938868308b05161238845884a1da45600549e34179943a482476981789bff193c57e4179a4da) (ReplayFast.packedGroup 6 0xfc4430910d088a490c922940d0d1e1e6475880f9061e0c4c62593431c3e49ac08c8cb1273d2a265448ef7168a138459d5069912e405644d90c89a3b066436a86d70d8a28c45578b27163e3ef4175847f1a3a213437b86fb112e226c5978b2b1f1611149219245111e1ed434d869d142622ec4a38911202934760cc8b210d8a41a458f85e91dee2c643258b1d24263472834cb27164a41a444b8b2ea0d3138444d8b2a9def0d0c77b4ef388fe2de42f48ba515b629745a18a750686193c9658b1515f60f0c025904d1de62e72826c23319f20a5c149830304cd3ac698d834f07763f7493594111d613fc63808ff098a30fec74e4a89a5aa3b522f6d1a31a66154a224c3f3267105b622486c50bda21340b68b510dde1be437d889716b22d2455b8a3914f6226c5aa87f5111228545098933190e11545ea91ff1a3240842c38850888f1bbc628416d912e213436a86d70d8a197c223816d14a22b3c90c8ba705d655c49219245111a1a6c34e8a13190e251c7e292b51277230c48c8fa482db197c3628447109a1bb41b186ef0dee05b449d81f718a21d4ca338ecd1426321c50a89330896372c8f187990e66083430c8376927731443a5893b28c5069e3258b6482db197c362844706c611c442686ed0daa1b5c44d8ecd03ee2854509875d1266321c4a386e10db61b7c544816d087e345c57e921307fe49e20b6c44b23c61e64398873309f2433c277820d0462089c2a1837700f200fc06a816d034d2a2637d86f90dde21341b18b9f250a2b2c5478a4d17362a242258d291f8a1a6c42850138dc2370a2f7c943222917b622486c50bda2dcc5c0904d16a117b622486c50bda2d2c9bd8b49112e49fc5ac836311362d5480b87f50ea2222450a892920ee309495245ed912e1124362833d0cbe111c8268ac3148a2a1c5c4924308fe10fc34d869d1d9a285450989331252321c4a385ef0bda184c7e2841506ee22fc0f488a6888f0cf455f8a4116f610fc921847f248a3b342c38a13190e251c2234f0594263b32750cd9b1625398e00a80191cc539b600a8019002e274a731c01713dd376e1e2920b06e6084c782447d966e192c599444983322e940bc836308921a9c23e86ef0dee2e745d5889926ba3f448ec8e2927d245341138e6c88fb11240cc8b57170e2de42f48ba511322ebc77d87f514263792224c199174a11f437b8bab0dde2e7437d86f916ae2ecc5c38b790bd205e432593f116d2376c5d78ea11cc605fc06f869d23fe4384504898f1266187c90884489d431bbc5ce833d057e1ed4191902326962824505893313be3c9458a804b105a171c375854503c213e403c4e63975e2ecc21f833d153e2b6c52e87f524b637943d98a15126621426eec6a921c1376e0cc8ba508fa1bdc5d586ef173a1bec37c86ed17662d5c21f833d16f22a7c56d8a5d0f82377410389331bb61a6c34e88509bb711fcacc8ddb20d137763e0819916ae05e4103893316f22b6c52e8a9f264e2bec6ee833d06c60afc7929013162a148c49d894b8bc63a82428c8bb117e228447d80d906e60ddc1ec821e88fb06645ab8bb3087e0cf45c38b790bd22e9456d8a5d02f2197c6b98851124e280c497894b181a345c57d8879192247fc2c386190c960dcc1bb8b6907860f6410682d1162a22b445f804b11d623ec149847d0482087c3d68baf0e8a178c731539b8f62086c61f49178916245a84ac455212936461ae8d90a317408c8c54a578fe2295a8c1c7c9230505f600d817ca6db48ac9b64c6387ce318a1e4c33b07911046390841080cf0d7403353698e0e4e6a965c39f022604449b448c98b5a2322019c85b0065429605190a4936b12144da4fa782ee3e9a4a1c03b128545de0509176a0d30cf4834417da59605f29b6cf6126d9303e1ec8c0e932f0d444cb510d8032443296fc2b525bd4c560d19314a4931e149244067856a019a85ac351216900161b1800494e34fcc538442580ee10929d3c62728994e8e304945ea52f074494b539b90b251629c8c6032af54e3e1ae93d0a6a71bdc9a95331a662052a41dc07310754e1619e94c4a7030d4c9d9528d8e0a4a32950c5fd25413b5e3848ed6a44f1c14913440b8aee102a83cc86520f14c361a9930ca6e321849745291812e4a42895c57722554a2e1a8928aa2ff07048bf4f3f898e3cfa2fcc2e70bf14d9e04f80a109614d763e48f848ff31fe451b87429bbb1f046ee53578162554a0ccc89703314d3e23f8de51e9235da975c8590c0630d296acfc714254b1e4408e8f001d495626a870aa4a32db45768d3b166947f62c787e4a38b16e42a15197a58e2d228b2cb451c3a2c5a875c58f0e613fbe11995609a7b17d469e4def8e0237ba67cc22d232d2ffe6ff8b88914b193c57343c981ba0f245ff4199914a05e40cc8b59174e2e2467c889b10da379450a893f1efe3a645a24f7f9a76387457e8b1707fa3df68b28c7099f306645d38b8916f62d640bc8b2f067a10fc44d8cf9184a2bf468b892f18ce3c5a67ccb59165e10fc19e8b7b0bd22e9c5518b4508f60f147be8f17000a285450d8933125222dc7039151113d24ee9a78fee833305e449d8e99114a24ec44d817919f22d445a48b4b26f62d5459887f5090a222c50a893f13ca358c0cc8b031bbf092c1e68ddf1b0d358e2428b550fea222c5098c8723fe271450a89e514f6))) (q (q (ReplayFast.packedGroup 6 0x2fc652a8a9715a62fc2a41ca4d151e2b2c5f8547f8b321f9aa3dc49d2b0945968b28b58a8f30fd474e52078e0a481a635cc6b087148ce9198b60984330843c9523396c648cc582808b166551ce4458d7d1a81518e3d18b289fcb0d747f25377a6ee4dcc446509586764252a2fc509286947be8f78b54a8b712141cf54598c1e0dcaa28caed079e2cd2a27c75307f64132a24d449189551363b18870a893336464954479ec20cca607cbad165e2e9c58b8c0f168950fe5d68b2f1762378458b543d890a50d2a16d48516761214a16543793ca277c66e942b174148961ab8495244950d6a478d4ca85b2e5c5cc8cc91a9950ae5d18b0f284f1e6c6ae54239742022c588541b878a0f3457f5417910a166c96e4a85950a2caa696c3c51a59505624f8432a517068407f519386be0d744f0928b2326266c60789a6a4f32cfc5a092791601500624a849722194ffe171823ea7c70ad4632919d0f2244542b48313102d4f7e172823ea7a336c476a53cd85ce11da021c04100860ef29dec7011b1a4f0c3454d819b02222a670cce110f515669de8558a78705bc87045598e021f2c2b1855927e656b29dec7cb20214eee4778a12a77328844bc53b5972e2c345cf95b117314ece1a388a6a7434e845d8537d82ee21642d58c210d194dee1fd875d066530862b19198850f1fac1438c20a5f321847f5883500864be2935c7d51b3945e63f7926aa1231c143819179004227844f5899b2122269a98dc07526354ce639987350b2e329498dc0730fcd46063028603004227848c089eb133642449dc52398e020d44116902c9da30d4491c81771da2265c1bf80d2a5f701cc11a8c36a5e7466403c816f132d4bb61a8919923360e1c11a8e9b132d05ce2c584f30b2a05ca96ac5111c664e52952c86107e20d449108ded1fd600443018040a4ff1e7493cc325193949aea0f89b71ab949461fe92108ab31c043e585632a8a56b46c694cd0ab21a340bb95aea4431d4c1fd92aca4230d448cc919b070e08d40788078a3eb1c041a8822d056a0af43e687cb1eb147cea7687389c1f11944a68c8b0fba1f7c0b78f59194242d4157849f03a2025470751a18e6e01c4399514da1820ae2240c481063a12ba88ac86106ae0ee285fcb4524262daa629c51518a53fb61208feca1571d2c7f8506982de10ea2f7c33b078a17bc4764fc7867624a27bfcb0707b22cd4943833b22293df645b84ae80631fd475887b10f5e0c941ec86ef1c02242c4f287190062337c478901d096a139c4b18969118e228403284890682114c9794eb1a156366a6b8c33b090a0f149654d639ae23faa69cc75d1c29033e2b580ce9a3b15ac3cb4c9b93ca24fc19d914f125217cc2fa90d9114e1d043fb88ca951321841ab83bb24420f02536c88d111211e449dc7ed0bbd23b619d8485078a42fa41ac70723e518862b582b50119103e7218b7e873754bc5a2419983321b5c1cd8b4b16a22c6c9bd8b49074a225c5ac889b0c962d1c20788612341103e3628b4b16aa1fd44448a150c962d1c3a8893f1662358c380864f15d20ff43708dc3081e012c4268b0304960f3488a440f93ca24a419c92ad23e90e9644b8b5116b2226c80b439b83321b543628d1d0c42225c1cd8ba708fe490c922888d0d1e1e6450d88b711362e8c9be870101f256b42b1900504662c3c97691df16790e6e0cc86d50d8a0e6c37b889b1d9a284c64383a510c20fc4508840f1d62192c5448b82881f21841f88a1116da2d6c9e092fb184a4a3a1d2c39b113606643628ecd1426251c6438a15127e213436a86d708fe103c1d28ac3148a2e249908c9123c611148ff8fc505d61a6c49d8414874b1b147668a15127e1bdc42586d50c9620d447683a51efe2d121d2c47f0d8a3b345098a15132624fc1d248ed8ea21d4c9da43a5928e321c4268fc510961bb4362865f1922478c22291ff14da1a3c34d8799082a105c40b80f92b5a1ccc0a982eb0cfa158c11a822d1f4a01e40478919122203ac056835501a623b408081630c9201ec39e88bb074a28d241acb65175a1d4464d439b83321b54362889b1d9a285450989e5190e34e443083f114220e6c758864b17122e1422291e31ce21e6441a8b829d632d9c5b5844523c639c43cc8b65106b20d438094652b590e6e5b68b7707362d6a69cc89b03321b147668a13190e285449f86d5081e34e45c48b85166e11149228e711c3a1e645c18b090e0237be3a990b29a7334e438085e91d9a192c5098c871dee3f1c4af8a35156629dc5a28b3306960d2464891e323fe408c3a8869b0f3222fc39895ad114e13642a38c829a7317a47668a13190e3bdc5a294d723c5103e5bd9251081e0ff43a98f7c95134bec6f78c251c4518863108a89112e2e9a544cb9703321b1492287ad122f226c5d146219a3a225c3108b7f1136390a310c19920d21b5436b86c50cbe17a454486ed109a1bbc37b86f90df63c4c5cf8acb149a2a3c2229243248a11fc766868f0d361a743cc8a15142603e464389471f8a105445f88bb00ca0a6445388e5122227443ca80ad122e1eec33e899f1676206c9618353044a1882544d0690bd2066436a86d70d8a226c54488611d9a285450b892913be192c1a583491d6229845518b9f16d62ec44368d390a2e145465888a3162e260c1928d5d219f20ac3d785ce9d633b345098c87069e) (ReplayFast.packedGroup 6 0x50f4a7f85c70ba601e41548433087a0b8ca0685911412282c12089e513be208c32b44d18aca225c09e948527da4c7ca3380fb1bda134423c849525aa222c1f88a13190e503443b843d0d1e3aa43428dd50e1513466f68565027a19cc44b881306ae4c7ca3380fb09a2387c104820508760f049fd911489a352149f684d109aa1a34342868f25e221dc5048a0b13ca277c6078d5d276e331c5874c0fa10a1b8ca7f456586ae225c09e931f28ce20d425f88590c0a387c15a856508f250042b495af0f2e1e643f6888b181e284c1f88c871c4621e46128d4f887a4e043b14c0f911628545098e01190e2f541e545658c0a387c42c8c5d1ca205bc34195af279a02ac1f8825b1c461d8c61244bf86ae20d47f28e1f02ee3c843468569280104f607d813d2696303c710849f097e2164a08822b27b512fe09e86a5097e03ec6078e21093e025c6a7847926961a3c44b9207267e1c0c42f833906a210b42b2868d0ea6519407f4e21897e303c23c813d26961a941ab8e2110b2180c302867913c20aa411584390bf24012710cc0f08f204f4352868f112e12fc9038e21211a39da710c3f124a24bb2607c13d26961a3c25f88971e421b949038eeb25f21c0c42f833906a215943a982310e661e64a4292d526e6571caeb86f7181e21dc63dca091f4e279459b8eab1665303e5c48b7b16d617a463d4565a90a303c7dd856526e6571caeb93411c411596607948525aa222ca6b949b1f4e1e74748413d912e12fc07d8c070aca21642f3813d08f22784828849f27b608b41139485181e4b54445949b29ae28543ce893f1742295454b8ad30bde2ca2828c897180e11e44f086030a3e217442c8813148643c40b78683084653fc2e9807904564144802879925ab52145e9888aa1e3301c44b868928ca16c42ad90f100e60aa41158439200a32949e650f180f21f9c39b86eb03f6067421c49e18c06179c97a89e113a600844fb94bd25a904f62b286030a3e217460384bf102603ec44b813d25f2514c0b7868321e210cc15482af00f2005c2e994fea1e3180c42c843d21e211dc19493cd00ee4012878c85d10b2488411692eb241246143cc943921e22e8c59e8ba11f4e39c2878d43921e23e9c43c50f1968243c458054538d12430421d9465055e07ec00b91850ab61f9a09ec6030a3e2174603813d02de1a0c98a943d29fe174c03c84ff055208ac21982e7230950f642e95252a6a4fee1fb9160a62b180c9f99314827b21746038689218210ecadf82af0402005c54491150b62047c09e86ea8acb301c25f92070aca37b4775870327b311e499fc9e113a6269ca2989f68acb12fc903948b0d0e05bc3428c0701f6049497c87030aca157c9c9885f0bca03fc1a887530dd6399402881e310de053297cc9e113a6269c4fb89ed23a71444a1e4eeba40e0d5c6f6870308264cfa25fc70123a61aa49a590e11dd6536c15694e3240e15a433d856b097e3c840478816a3a71c0460391d923a64be40b7868321c256ba97cd1d310ba15648ec84ff180e1c0407d88970d1215a42f289ab18b6127c9f38c6b21c206743755003836212aa62dc70118ba27ec860843b0f0a2fea4d5c85d27b211e4521849518b64be44e98021006a27bc4d389f713d625fc021812b1f7a14441e183f507ee11541668e33108e400c4d553d998ba4c560209534a3a747646038701272e1a1c97b920719fa10c43e691d281f7225c0ba948f01f6214c42a88570d0e1a3434786a526964624a32886901fe4c7c452946720564fb47d38876a057538c15685f9087103fe39a82e50e6103ee44b948f02ea03ec98f88a528ce03fc5528f13290a3e9ca068877087a1a3c60395c10d0e302c2af85e710ba01d40468435087207ec23c8df311162854700892906760f2a7d3ca0318ce288ea428a228cef05d4a5195c081ff03ec04a8093102e225c06780fd205643ac33b86a50d524d2c7f282ad1c3e19d47d3919901fd43ae0678175180e4f6434392970c42217496f8438a057225c07e80cf01f64c7ca33948f114a0254049881720561a3c33b934b1fca0ab470f86751f4e039c21e80d51cfd40ae0e2809527b240ac3754e7f90f628247008891079522961cd8b3c91230cec1e28ce083bb229459a40fd819e05d47908c5d0119033e0498095019d03ee44b948f01fa05d404a889121d652140ee8479038a222c50a8a1313ca321ca5280fb29464f6207dc68f0d4a1aa49a58d1910f6353c07d94a7087a0d4411a838a83bb225ca4781751e42424409081d303ba4c5442e860308764304046934b00f207ecae0858f1cfd4c563738686a1d705d404a875321d61b9c352934b1a9e08c409092eb03a61a349fd856f0e061cd2875c1752b821a1c605946510b243aa448c0950126205c0ba8559292207740e290e1112201e207ec09503be5244a4a8051294241040e683fd02924c5407e8c070d4a353aa50d49503be05d444b8f2103a64244a50885d21824d2cab594a38dd6162460554a1a92a0144343868d10be481c354946506a203f4795886f02a152561ff8e9ca9230254049881702ea1c042ac85e50dd61aa49a590e1055a538c25f548f82ea024c1ab8497151210ec8608f21086a046c9a593932a9a02343108201181602aca46c07508ed4ed69f693b51735498e5938b2f24c62c92a44c07500e61faaa43d23116e5)) (q (ReplayFast.packedGroup 6 0x50c407f4869a4261d4402583ff10d2024c6e186e11e4204949e348698666099c11382031d720a5a033c89b00cd1c8e15784292b7e1a2a38dc35d08651c2e7638a1526ed1a368cc84230bf2163c344468386a236d4219816f02ee272c6f9468196e63dfc58f467d887a19ee72e888c8ce7458421d452182de4f3228fc2e51949140e5bf8a4d151e2b2c59285e911d913fe0ba8c072b82302c343862110b21e42268c4851dc1111e19882d505be10ca209cb8916f62cbc1e48afc87972b943278b20846f2d142429432834f487c9908e6322f645b48f88fbc833321847908eeb023e4e42033c86500ce05b60b681988153193c09e406781521b6c03341738e020ab487087948153019c36a85210dae1b14204865f02e602a41e58f13290a225c886931f27da229428f840f05d60eac26882371b5e17a450a8a1306a210f434d895f1c02271463583450c9e069c0b781770cfe1a0409e87770ef2115c6f983fd0542083448c897b0826214c2238e1f044a23bc64044479e2612cc26b855309b2169c38d942c88270ff443886e10ec60a246e143cb815205cc03386d70daa1b1444b910d263e0acca33840f07960d44327813d07fa104c429844723323d648cd82e52319111e1a880770ac63e1c3cb87990ed639a411b441380ce1b140b980a9112e4c7ca3383cb081e193c09e83fd06a21b5c41a85030dbe1b844388dc30ec60a249d8919b087a362c3cc82368797229498f8ed5081e285450985e91c02321c1e5833b1252111c5cb8bd7174502a60b980670d8a0d5c2098897263e4fb42079467140a134450a8a1307e238044f28c87034e02a49db441386ae21840b980670daa20d444b94010ce637d43848f3c82e7019c362870d112e05cc429885710c2104c28f94851daa13fc50a8a17244227944ef93f525fa069c3ce8d5d0b572c1c3258b04834f069c5ba44ff8a3e3b542d584d1142a286ca6b8587250621d4499893f116e0cec242915d22d60f1490581e70956287c62c91c9043e062c995441382e6218442b885510a6225c03386d70d8a15649de94650d02316c24f93e718d61e6421e82379daa284c643887928d105ce44b80670dae1b14209804f02e608dca259485140a28544f284ff289e4e7c97e44ff940a284c64393ad289616ac2688875281e39c47cd44d1940a285450989e5190e2a8211bc55909a20d448fa89fb19fa504424f4173a8f2104c0b983f11bd2480c4388723254905ce03388970cf61b14a3c8a05142a2794a528a13190e521420986d70daa529c9ba8bd50f3219f4437823710b2180c7578731272213fc5218172846f019ca3c83570daa481c42f870302e615bc8dd93d91dd505ce03b82370e7251940b991bb228919f61ab8871241219f442c86030c0a45a439b81f9008519f61ab920710be0044381916124561a2c24a8c6b0ade4304a46467b8e0219ca209c89700ce1b5c362867b292a0144209851f07564fd433e83fd202519f65098c87142a2794a538bd5297e535c8ae8b1088271b5c36a83f70dc2053c08c8413245637b424a8fdd282119ee03386d7112e1c042ac92510ce6134633d8cfd1fca4ef41af856b09a119ee30186050cfe19f42688c330ed63172339c0670dae1b541ab8ded1fd620d433f89aa8caf03fc398858f00f115963298ae68a0f04f4327840f881e2e0209ecaf515f2138457940fba3b2301c38095af27861a22033c89701f604f442a88610a0e4c7c452946700ce4fb47899485090a39dc7d38a1310ee271434786850a8e1ddc5d08ba909c22e62033c85710aa214c03386a526960ab4099876b093e538c815924914f104ce42b885312da46242fc867b0f29019e6038685272e4bdc099801700ce464417182bc8a0f04f4430885710aa214c07d88970a0e159400e81771e42301c346849f0d4a025c2b74565912e03ec09e885310aa215c43085070cae1a142b28673003e214c1168869186919cea3285470a3e16ac33992d51cee1e64a6b8875142a1cdc49989e5041a482ca534673a90a4dccae395d70dee1e743bb89c7139227945058aa08acb225c09e886101f6214c42a88570a0e195c2b292f88caf1a3c35286a9269616ac2e9c235194916ae28f908d1cee4dccae395d718f637622b2c85510a6522c9c9886901fd147e5c48ba716d62eb48e98b448a0f141c24f93e70f9a4d52283c5591e4225b44fd81ff09a231740b790e106524012268c9cd13de27ac4f689d30042253c01a89a713ee25fc3fa85110bd2121447689431c6107fe2b591d9269617e4a6d413d81f6225c09e931f28ce1344452850727da3e9ca068877087a1a3c603848525aa39dc50a81ff13c24e049198c8109c63b1a0ffc351180e1a1c342816f1be6217c0ff92548a0f229498f94670a0e216442e86030c0a387c15a851f0ed6127c3cb92df0d0631aa28fc6050c06216462e85df1ca21a0c3f6843d2b5e1e6443c955f1405141e98f94671fca04cc1af81771e42301c42f84790d1e16ac9be843d1cfe0354069810110f62824700893f1a5a0f2a099ce1f0e0e15ac8ec86a50a0e29e409991070a41134644b813d263e519c07d856510264fb4a4284d10c06181470f851f08f24b5444583f11426388c6438c251a9e503228fc60500de1a0c33c851e80df0d5c21d82af04022a2403791148a3f180c28f860510b252141ab868902de) (q (ReplayFast.packedGroup 6 0x1b488686d50266125c24a910d06ae218423c8835097e15a40cc88590c0a4fcc1d395af056a4f7c105406d80ce07fc44b9371009a00cc24a849710c211e43a88a11074e0af419a804d1cee284c643841310ee1a3c20f806d0daa175c2a186eb0b721e94344406d803201b2209c3950f3a503a1cacf9b16e90cd65d38bad243e175ca2f8542857b0d5c3808cfd106a3fac26782bd066a1e643e6934b00da1b542b480fa80db3ef400b884700da008219ac7010e6656bc50091c0857b1c0490f89eb0ad20ad4105872f233907fe03393710066125424b847924260fdc44b910d0daa0664099d3ed290a04ca0ccc861097e15a442c93f318664f8c3f68799026701bc054c88b1426285c64389df10f211542e68b2a80df2e9c5cf8bb1165e3ac458b4033833200cc03781ff112e4c7c45280a92a1604f4242840f0bd2069c362813327da521473b8a15142e526c49f89df157a1732054c033033207fc44b88a5263e103c2f482bd1e2602a45978a2306530cec4b842bd833200cc0ff8067112e4c7c11d843d081e1d7403782b3057a1b1472886751daa387c5098beb190e1e643278a7115f90af60ff88971e4201bc1598033033208ec21e8e510866387c19c885723b2374c438868f0f320af211dc40f114a4c7c194813d090a0f249338b2a83ff01bc0498097006606640338897263e2294090950b090a103c2f481a70d8a04cc11d41a7914a542c2428ed5142a526c49f813b0f5a138433d8455164d04ee5cb8a4d151e2b2c2f78b2482670acc79081331ca210cc70f885b0ad647646e987970d1e1e643f68c8882673c84159813b0d4a4d2c2fc81330dca2fac0d3413b9e42476460d808f13c21c2476c85de82431d7402583ff17d21ba46e1406f80660664033806f112e4c7c45281210eba0994a85813d090a103c09d8e7727da521450b949b13be47c42e6412180ce01bc44b8033033207fc4098121221a1b542eb8f2103a6387c1ae8335086a10cc3d282a926961baa19ac43d26461bac34788a5290a0ca42428ab08653121420941d38bae14746ea94fe8243025436b81751e4204840e986e70dd21a246058e0b0d6507fe0378897033203f488686d50ad23c840ff8e1f1ca23174290919c83ff15a436a88970066066438391d903fe1a3c352934b12da536c19c88570f3221c415ec3c306362294207813d090a37dc43b406f806606640338897263e229403782652a16121420785e9027608ee78993ed290a39dc50a8a17293624a44ef833b0b9904ee19a80fd221a1b54790813b06ba394415a870913c2082a09dc5d70daa387c11d851d0e0e476474f81ff0d1e4d2c3f682ad05d2222c3cc839480df1d7402583ff24da21c419993352a4e099a019c19900ce21849b8806f012604ec44b82af290a00cc6b1811e80670abc9f68093012e4dc41ab886127220f046f68241061210cc21e803327690abe049809706ae21841598835087605dca1e81a79fca023a09dc35710c20fdc44b83b907763f7412083090232387ca088433106a37b421e93ed276a5214019d43f00662e8c5939045161d01be9b8835710c201bc44b871b221a1b542eb8f21023e2a241e0816f0f4a098410181f9040211dc37582050dca3642037d37106ae218461283f7112e0ee41dd871b04c23d8410181f90402046403782050daa175c21e8d9102de19e49e686eb18ca01c409d93ed276a14f4a428509287e21e45049437141506660338751112e1c8c419804d034e025c04989f717d21b8c36f8c0703320aba0d3c8330e46225c0338751057a19fc1328869034e1b5479083288cff225c38d867f1e421b5400a467f912e1c6c4308eeb023e2a249c887a50cf219fc4d3c5d70dd51c6e36b948e857b20cc39188970e02156407e871b1bda0d5c302931512da01bc4f0816f21c20af2419c723112e019c3a89371134e024c0918833046e18141af817701a64a2c6354237846e1c0c382808e846f024c04b8237011e0964113938e846f197c277873101fe1e649a593930fce1b142b98ed5046e284c643887910ee06445388a41157e115c7d94a7197aa0f2a4e9cb272b8a2e82419c2b313a650444198c35011d20ce380856b09de20cc6ee93bc93a70d7494685de934f019c9b88723112e1d4438d8869034e1b547908aa1134e29c4113931b13a61cd410184f90b2201e2550c7030e0a0242538ce17134d274e98d93cc934f29c4277809090d31d4436b81751e4204840e986e70dd2302cae084f90d671acc29d471b81fa069c36a871a81fb1b5c07e4723912e019c3a8921310d2269c4e9809713ee0abc00e835f02ee31ac860843b08ee01d49a5856f0e450abe8488c0f06ba0abc219843b13c205bc9e6873293ef025c38082b313ee0c445508c0f186b0d7c6774aa195423942607cf2b09de023a4fbc2b30e0233b41af89f695430d744f0938e93ef0acc38085df0f2e3cac263808e93a7484c1328751112e269c4e986d51e420ca438dc56901f61aa40b9934a865342441948aa10e3613bc27c872f13ee024238dc7351e56280438d4aa18e621ccc2778a01232610ca194caa10e6a1cc498d8328954313bc27c91930122278439989f78b221f9a4f0ca0120d20ca24e9c019002e3ef490c801522f6211c91a8021090a0cec4e6c24b13571fd46c049a78dae05d407e81df1e4219dc848934b0dca) (ReplayFast.packedGroup 6 0x4d045d044ff96aa2c0c5a98b5926822c6a275d31114cd12fe49f8d2c883f38bc3bf43a7812602341af83a6882736c444443b1890a2d121d3d14d08750e665bf8b3b157a2bca1cbd43f173d04ce0998b76866b0ab43e3879082432d142428120855f01d4753423ba2ba222a0e9c6f10fe204ea0d3c2a9087105b63f8879b0de204ee3bb8e2f111504ce3f88b7481f712146c040cf8fa22212054c4f925b901b63ae83ff243900ce432803302d9019e09e8afc8067226c019806d01f602a423c80cf00ce225c09188a51902521473b8a172846277ca1580fd89c2022c5894067806603ec05480cf00da019c44b813b263603f48cc87e70ba60b6c33a40fd80ce00cc03680fb0152033c09d8799112e048c3a884790ae61a942ee84f90b1e104c29d91bb093e1424099809710aa148c34284b30d8a03f209dc8970ea20d4411d885310b21c14848933b142205dc7688461046a31ac8f940fd9cee28545098a17127e264c4f289df24f2321c33d88770322074ca4280fd049635746618ba881fb2c248308b110c92330c1cc89e6819f225c07e80cf027646643f58073149e147a09dc6a50ac657048dd876b093e30cc1858e1f0e0e1e5a067c0fd06a2033c38487071c3e05dc9be86d50dae44343b5830b184231aa07ec7010ab2033c3e6934b1eb20acc3c295c1093d033e9f394e3019e3e1c24f934b0c0a1884ae040a981f601b401980fd0d0610f4232919908c22294a8580a91f4e5032054c6a52a16158c8dd813b0f32229424280a910f21b14501939318ce387c49d888a8277158c8dd901101f2387a07ec0fb00da00cc0338751112e03f440981230276214c11d82af0bba13e42a281a700990abe1a891991b6e1f9a11dc7330e6208b411a84f925e5069ea42813b10aa214c3a8925107fa01d403b85730d4a177427c8cf9066e195c398853b04c61a143cc85091d9e1b14259942911120c545098299138a069c5d181991751069ea4288891426321c43c88770322285c4ef89c5142a264c49f9279034e074e5288a93159e2e045b98b0f0bd2115c966864921be22fa0d3ccbb03331bdc3bc413b8ea20d4499d8a110266006c302817721823b42099c89706a2424442f9181045a4ce2091cba717622c5c5a28bad144635f4a0f40fd8ab227ea07dc06d0066019c44b886107e21c6c50880fb08f21254a0086d50bae03f440993ed03a604841f883511cee284c643940d10ee10f43478385070e107c3759281213a04d46254121973e2ec458b8089175903f636a83f110c20d4496188350ad221643028e2327e656bc15a868d070a10e41c381f90cf2312c09a86ea81f7218403383f11422225c1a883b907761a0c8cc84610d4a177405391cf0712046409a86eb0daa4434a9282af09d6157c3f08e7280db00cc1a8806719624dc44299221112e4c7c03681990a0e2ffa067d3e729c6127c9a586d725ed01b6019835100ce32c44299221112e4c7c9b8806d019e225c1a88cb110a648843f093ed114a121473b8a13190e503443b843d0d1e4ec46da9381045e05dc70f92f309d617742af859a819f0d44658885324420fec44b931f00da229442a89fb01fa01dc352856325ee4e5cad6868b0d8a04843cc8e9b076210f4054c4850cf501b61a88cb110a6488444b88a50cbe2e245d38a6115462e7c5d885e910da1bbc242806d175a39dca1a8a151426145428b8e01125227149dc85ec80db225c5c48cb110aa27ec07e86a5272e04846ff403380ce00cc23c806d019e03ec0cc80a9112e04ca054c067006601b407d8199019e11e444b88a5263e0af420785e9034e048c11d80a91f162f5419d8455141224cc49f8929241604ec3778219161d08ee3cc93e70dda140c3d68ad7153629640ffc8ed1655048e3628479093e02540ba81cd102e43ac347934b055a048c0548f8b0c7a37ea091c7990f221bb442d93690a0610e406a87ad087a224459540fb819e01b444b831b0476501422a925f1655033e036803308f2019c3a8889702460af406783a71cee1a3c50a8a132936104c49f8c87093e1a044e98097061603ec43c843d0cea4244607801f27b6148c1cb822b02de01e42ee84f90a7503eea6b92830f3a4e8c52a8a9715a617ba067c70108f2033c189830b27ce1e5c3cc87cd21c215ac9a5816f072e10f433d88790d8a28245018a0d25ee24cc63388b710aa50444458a1127b63e2c1e1820d0669033e2ac870108f2127c13280950dae05d4067881703fe1e643e6934b21f603ec77a929710aa21743c2843d1422082c43c83c3041a28245018a0d1266319c45b888b1f160cd6905915516820c9458042bd974e2d145978b1710da506c19d823784963602091c89700ce1d44036803308f2066418d82bd074e1a3c209849f02460c2c19a823706be05dc33a928b01a5104e36b81c50ced0e9e73b94d514250af6019847900da225c033819906361c0415e831306164f9c3cb87990f9a43842b5934b02de0cd434386c50cfa0e5e635867506ba023a19ac093012e50441138396857b1564380803308f201b444b806703320c6c24f80950dae05d4067881703fe1e643e6934b21f6570494b8ef510ba1e14113843d0416090443c8a09140624fc633888b1f1645ac0eec1dd166d07fe36b94e3269613fa0ccc04b07fe410424f8097024101b6019847900ce125c24a9371112e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x266e00c8017002a299407a868f0d6e18bc90f84fb1796267a372c99b22f64f14990865522da005c00c80150c9a27bc9bc8f5d185e008419d886713e6321c7ac899f0dca26645eb921e93331adc31646e581aa03cc7d786e5087a10fc4f58999005e1adc442849f17b63a0c219499ba78a4c8432a916d002e006400a864d13de4de47ae8c2f008a00fc4cd83f307de211c7de886713e633347ac899f04321d842a084d918c248627acc019002e00547ac499ba78a4c8432a916d002e006400a864d13de4de47ae8c2f004200fc9158f61029e05341db81d503c203d423c8fbd10ce27f445b84ab266612bc21e89eb062e0c947ac86b7133618a4442828d09ee2f6c17287e49ebb005c00c8015007e48ac1e183dd07d23ef48b6814d264203d4a3a4c2fa78a005c00c801528ee3d749e28023002e006400a8045007e30bc9bc8e1d8bc614f2617cc2f22da19549904c2f89b22b2490c8019002e005401f922b185e3dfc3129379029205343a6875b09ee07848bf83c3133e211c03c88670032005c00a89f313e233345ee8c6104323ef41f7868d22f638744cc4c2f89b2005c00c8015007e48ac34786b70c4e487c0a683c326424de42f8874d133e219c6e086ef13e610f422a8ccd12be3ef46308339185d3dfe26c8019002e00545328fbd26f21d343ad899f108e0f8410c93f69ebb4f149bc801700320054022803f21a1383e3288e0e9eb313ec022808d0122023c01f90251592150429e93210e9a1d542e392190042211c1928f4b8d8e1fd48ea4f3d8d6e3e72795c073055a24e237ec5f30dfa257a11ec23d01320a3272ac6b51ca93c861a792ac9e3301342a24ef5888218b2779c86128f120062a788010eed3bae2fc81a50e0e1654263940700f13b862ff84f50c6217e439b4ed18b2a18b2763d0a321a53ac63d690f689d700cc59c40c394ce030c2754eafa34e2d12754c439086607243b54e3f88f210cc67b4d1b9c7e346c5b64cf788fe33da753cee116893a7e5c58b950f462e3a73fc485167138fe68d8e3e9ce721b44444e6988aa29f2731d0c1244610d225fcc1d090a12fc50a41a786ba069a72fd53300f117b630085ec81371ebc04d4e2f846a01e2711c20d06f1388610c87ad2145387e285850f179d383e2208628859330fc4128ad1059209ac3c34dff99a2257c29383790682228422988ba8dff1bfc4af4dfb88aa4162651cca3140537de86e80f51106003c6f4c4f70c6537766ae8dbb1bc937567b895409b6f12a42558319205d36c603c8c8b1b39135e42d885d09ad2fbe5d78ba517de2eaa68dc5eb0bd22df2686c22504b60a4a634c01d0249307e6668d950426354464386f11a3634c4136836908ba257c45f85f71f652ede106933d0dda1c625dac0f707e233c4a1d83870e5a0694319491b8ea24aa20cfc0f707fa067c0a848b186620c0418284328e370f341258c1f1b0d1b861a88387233603dc17280788dbb1824019444388aa0c9445884a8884f11542428d19059a456c506439f87b612148d581d3927e0b320aac155175a2d145d887f1146505562fe81550d5a343434284270d5a3b4c7a58e0b0b1613b49d38195018a025404b92dd0e361f9ca0a41af80961d5482641ad835e06b41cf415582aa074c5d986c5075628544f2893f14262eac5d286f727ae2d0c56d8a5d004650d43539455170e409447885151ae22cb47078ef316ad074e36b86c50756285465e93ef10ce2ed47a386e1176d0556362865f0dba297454f8adb17562d0c5d793d7173a2e943f7879b075650d49518c9d03a6284c50b82510646169c25e8947138a277c61888230aea154c4be891b11a2019485b81550886126a36ec6c518d21b746db4c699682521463446dd8d8a1b741d58a15197a415236ec6c50dba13646d84dd3864a062463d4bb790ce4fbc1e18dc307a254440258bb69b6f2ecc5d68b4507a21fc46674db1aa9e36c46db8d5b20b628549fe8b9c9b6f2eac634d2ab18d24a7a6d8d54f0fe22eac88f92aa9b230f3c57d4d8b846a1cca6b1c5d71cbd0f5e00c83d69a9f06ac0c08fde99df0cf468b4cc78f521eac45f4cbb8b9e208a652c7b3225d31ee0ed84ae98cb08b43994c5b864a091c7ef84ae81c33c640704c398fae2122165d0230596462a61ac24b04f10b5e0b1841a85730b5c15c49e1869e046c4f04c238c9a2a1a610d2ab1669274e21e8fae907f17d442783d113a64b2a1dac83f06021e42196c32d0769306e0258be887330e645924c0f8bf24aca605cb9f19ba2e9a5ffd41d176a2cb25f5c75520dd2f462eb85b90dd6050429e4bbf845a4612550d09b187244aa544c1bb001e4aca538ce0d0e290e6659d90c30731293e11a8f5c81ff1c0407f49fb9a7a257a4fbd229173d27861f783ba93a7120c5e848ed865e08bc14b48698e0a08ac3994833991601e444282e30e651f9e2148c2311091c96197829705ca2122391cb9f165e442c58b471b86ba00ba374cbab173a1e8c5d946e588aa3eba359cbaf17362ea4595939d16251a361a8910508c20b5c21c468387b22b8a340c9e52ab119fea4a8b168cf311544484677a80a4ed233acaf51702194c5b14657970a18f63298b668c431c0494945ed81d218ba2e9c5fd14ca03d41fe907107fa2efc03888708b9b2ccc3298b368ab340643c990190e4a1e5a290c3fb1009147e39280708a07) (ReplayFast.packedGroup 6 0x3ea67d4871ca3834d8457383db16313e7e76986a31f3d46ee03a849903752f061fd8bc0a34f0684171838308dd467e36284be861f0c3c13240fb8fea03ea01fcaff1f16121401f442786760f64213519387b22f5c22a8e2114113abe757866ca31b3c5c5d3518b92a63fda8c4c7b508ae438a341d1890d062b928c4c3db07ca2bfa8c3c167087546161208f08a3032c149628b08a2ff2e342f58b72a2f72e2c2f58b70a15b2c2c2f58b069a6b2d7c3298af08a5325046068c8f127a3334377824b1a6a08649ad852918c140de9cf944a9a9711fc5a6411d9b722c82069c0d30119010608e804092f72e043638b8c929f40dc5c5421786a2119488b8439018a06544a742118f3635744ee8cbd014a37845968211164645ec26c90ac842337844bd8487091229cc557879b1aba276c4e28c312346153c5e689131a96085c10882a0a2f73b4c019497b8f3635746f089d918ce49f22d4c5a9054224644bd80850d9a102a6a5c6f10f3635746a589dca2eb1d34935516d96221e8c586516996aa2e445c2915b8d8e3b3281dc59f207545363f68bf4a28f24b4335514586622122897c35306aa023288fc68f0cd9441e07891068e370c9438d510787de0e1a075c0eb011943ee3039206a1ef214c42b922080b301644454e2f9c5e0e12878c3fd260543ae00f84d325350d7e1af808ca1bf231c6ffc91d1771204640788110029366e1ec82190dde33346688d9b0e3245241ba858509be213c6ff506d838a070c1e047f7a0da21da323c7f70c8e208a4f7c09513dd43765918b1916422c7c857c6c70d26499254eca9d215e2ce226ec8a309ba22f2869c3510871434642c87910b7a1e52861c7910f2e163c2b643298652307284dc45523d9424642c919906fe18b4846c5950c5d422e24a9146834b03cc0d2862c9a1f0ff407a814c993b1bbc26f84e5005627942f58cb30fea337c4948e81111207c45098a1712ba27144ef8fc90cd63ffc05e85a7114e24544bc85550f3632746188d0f1875421682d92290f5e1552838c1f10dde1a4434a82c9117e43b448187190f0e0da483842c9a7361ec4164507183e21e1c19d83670ff2094a837cb6716d62d842708b62a0d33e2c8404e73887210cc0e4849e9be71fd48404ceda05e18b47cb80ed81da0232603d1d9180e0232141c4e12752336a021c89b140a309444d835710c2010c019888d111229b423c87ed07720eec08081191a360234383941319da134c184878f04c21e649748e9d050609fc98f840f14f201d48348df3087a39cc43c8a09132651843fa924c9ce739cc5d350699cca0544157917f0869010e1ab88611d6622345368479008604641dd4e659cca398a23ac34f29320e1c533822908e94186430834f07e2004404981cd04c202aa636c2b518d94166405848d11153cc637c8f30a0ab18042ff808d10b2414627d8beaa06b40d457c4bc38a022f0c0465041a0f24fe2817d2a7263140ae0e186eaa0271ccc398823509fa01e2808c0f7200b1ae43164feb8fe22bda7efd17514993ef642b83849f771814301808c9d9727c46338eca9f4f03dc3184f9b96f21a4c5c949d7990e2f3446888bd13ae1edc3d3880d10ee15fc7024f87814a2c0a7bfcaef16ba19645b64f6188262eca7aec4cb003e01dc2cb929a9eb335fc6dc4f1f81ee01e2022c04b00893bfe07a89989d63084c003801306e2063477f4eaf92b6280a0d7c3f9035d2b6601c803b15b229da756c88905fe2232736c7550fb5399e8408b369c073abc67b919f1c8d1b8e3a88a1d09f6461c2a286e31f3a18cc42c8e029b7b2c441fa8b3e985f36e45c04ac99b7a391a4f7c097093d27b61f88386933f025c2b640918e5e18ca047c6290c5a165c40a408d8122023c0468014929f0d44232894e92ff410424f494fa41a469249bcb610f362d92462ce6716e10f5e34d87a910ed0e7e426833f0682229c79788cb10161d0a095c66f0af621da043c3dd059901162f1875b0a8500fe125888b1b0200d650a884d010d00be4458f1f22a9006619e85f102be041406b908b118a24da00bc33b073d0056095801511360f5a00ac12b264200bc73680450ca645b444b921f133e45ec4f78019002e00544bf803f129e00d4915814d01ea03544238fbc933f006400b801510c2010c1ab947a908f12141e2833b1bf501160178e6d2642194c8b6812b10de486444b921f184a0ff41ff917b1f7a5094423402f903627bc095801700320054022803f005e21bc2a0889709f64432017c019002e005409589ef143a267c90c881b24563d8461788471d5a2b244f68c4b00860edc7de802f08f23ac490f4ead90c250bc8bd4c2f8032005c00a803f0eba511a564c019002e005409589ef143a267c90c88710eba50bc4234a1d923628424f7c12b002e006400a8045007e48ac7b089ef2642192c3278e6d22da1b940108c2f029e28740ea944926f645ec0198847064a2b241e686c7090a307478f84ae985f04ac00b8019002a27bc990864f22da0fdc8bd83fd1f7a0cec1ff8847078600cc90c8ac9049627ae3638d828dcb1d5c868412b8dca217442a8017002a00646178021278a00fc91593210c9a19544f7916d0bfa2b24363812b1112285465e886707864db40a680f51f79266e2ee8eac8dcb4f147ae8017002a0064617802126424de4326865513de45b44cd86e51f79)) (q (ReplayFast.packedGroup 6 0xd7e3cc856b0f0a07fc21d843908f219f21aad0e102de1f342fe92bf0d1615ac3c281ff08724dac64a4275a1c205bc3e487c10f9a128c019889c83ff0d741af41c3887a388a092c6c5140901c63388fe30aa9010e3ee84fd0d7e166a010c02116ee01c42da8b668043010c5a08021165604945c881a595ae2a6c52c906301aa211c8e9412580422cac0218b4117462b5c54d8a59170a17c43638ed5142a24fc44b85ef17610086021807101ea046409281a50c5e21742ff8bc10041069603880430232049407a83fd09b2069442e885706a62994638808d0b2a070c1c6843d11063bac5d88ba91a923a745cd41c3845e0a240cfc19f00f1069607a83fd238e436c5e0822f011a132427881a500f1049600d801d06aa18042f68f5f14ca08cc2ca8bc2823303d41fe8051033e36cc68781c302320494534835509fa436c7b783888233343c1fe8db3038617b4092404380e221841fb8871023217b40218b2b01ea0d3c141862f0bfe00841168bc10ec5010e5c2807116ce2e8c2888363023217b443083f710e2225c7698bb117221b1c0218a15142627946438d4d17aa2ea43cc81ff12761d4cabc4043912e0fdc0219168823321841fb887104ea1cb41418b2b0ea607dc08c8b54850703d4a4c4119912e21841fb887104ea48245c88071170a1b1c394875317462d9c1ab80430232285449d89e51a3e2ea213ac897173601c45c284d916ce2e8c13a93ed290a48ea13ac07110c20fdc438876312422ec480c8b9b170a0a0c6f682750d8a1b1c8f84283953246d40748ed084eb2d9c5d1851116aa11fc92182750d1e3d5c5c842758be21bbc6dc8dd7142a0ce44c989e50c9209d4141492197620fdc4308ba317361bbc0388b670bce217430085fd0bfe18945c28b910a0200845e085110d8e01d415782b104b62cac23c8d591fc250d408d9017175205ec63641ff80e230943b183f717622d9c5d18ed30bda2e4454c8b850a221b1c2f881ff10ba17fc01082b104b611e46ac8db9020211d67fe8a1483ff18a434792431bda405a09bd019151a0dec3c7407180e204dc9b88b40826f01c43ae804b07fe0e3c0ff8b91026e413450e8b2b16ee2e14ae391d4826f07fc5c8838f00e2012c8e98ba317361bbc09b8475165634e45c2885310ae571c6eb86c7068649949e890170f322a9421e919127022246133937a88eb04dc5d18b9b0dde474c0ff8b9100e209a454d8a5908aa0cec1e28d191122339c5048a0d01aa086c1098929116e49a42fb81d512422ee20ffd1d315ae2a6c52c81fe826f474c56b8a9b14b204dc5c881ff80663d1c8318b2b01aa211a09bd1d300e21a3c5d18b9b0dde2b5c54d8a590d262ddc69c8b8510aa17c453281fe80e32c4c5d180711682092c1e6847523a62b5c54d8a592b8e04dc3a881d316560ff499d9251143a214c27c8b8516ee00cc3988b910f3242ba0e9c1d322d504de52c8a9b15ae474c58980711682571c5cd813716562e8c045880b04960f345c289a517223d1c01949a58dde36e46eb8a15068a0d1c49f89e50746269466d4137879a0cec8e7407188ea2c4c8e9886107ee484c1ab8119026e2cac6128b9b04320f640388b91173608641ec8455174621cc56b8a9b14b23c9c7638799154a24ec76285eb22ae1a4c5048ce7126642648be834121de0de249dc35707ee21847598fdc80e311540198ed300e21e6476343af8cda19ac0c184b717c904de8e9887308ea2e141fb886119e235945c885f123e6046c080921317360d5c08c86c700862854509899311de19245d4850925860ebc533802101e204dc264817b0a7a422c2eb910c875f0d5c50988ef175228544f28ba31a4609041d7893b0ee5348e00f8357174628545098e0111de2ea454c82b51fba348c10551f386ae0fdc43083bd002207e4102949901ea00cc303941288eb474c5aa8445024e47cc5aa81f716560ff44308cf108ea2e446b2cd65006511d68e98873242621845aa81f7165633c45c283fd0d8e490c347869316ee03d423a86330a72067a8f9cb5508fe2c4c5d18ad715362d048f78343079a092c6c0893d127e2024405894712aa105c6a784aaa3e305e45c851ed9afe300208cc01b023200427eec35710c22a640469413056a43443c8881714863f728ecc0f30c6520360408083101947568ac91d3912e2ec28e7c2191d2941962dd8c3299cf339c1b84e95859a115474a4f9f8bfa4afc314862d26a213dc40a498b9136262a685c3fb0bfa174c07a8a6510ae4e1c8328388931700cc44b87e1201200cc4c583ff07f63e7c8314a7d84460a5a4c5c98b0066418c76986a310e2215c43093a726a2031453e953327024bcc278808c94fb00cc76986a326a2225c452840f09b2418c9f685fd24c63f6c19d8a7d1a161a1436291c5890a115433d4d0ba032382c2d8804b238929f69f68f13175a2e7c5d893e1174e416c685864120ad262e44b80331da6103c26c93ed1e26262c5d68b9f17624f845d38a7d24c6416c685923b0c8241bc82b9371239d29f601988971da6418c7a393a7233213dc9d6498b912e1f840198ed300e2418c35185fd274e4d440ba80c514fa3d1c1fd8383100a4664aec84f709e21b54027808d1316005253ec033112e1f84769807120c64fb421e80d523a62184452926306760f1453e51d398e221c493183c307ea29f48e7c33b1149) (ReplayFast.packedGroup 6 0x8b40bd43d7a3fe0f5c45d89652286222a6ffc18b1bfd38f63d395c29c771ec4228821b214138de2448e369c471ff4708c487111537761a080d906e91856425884f0c2936de482825489bb3e2438b8715042613726d9d0e1202505964cc86b701e60d6c645902f10d203a2020c04102ca034a691c62d06b603a2676c17b10bd316e1e68c5a875f009c1d748c987ca36da164cf651191018e03182c883a70f140e9483f8be620fa323c6ef0c8d19de4398676989305ec676444387b2110a548c17b152120061ed909a876b1bdc4004307860e0ed21d3c171074d304e7dd948a92430d4c4904bc186a62f025dac34f220d18061ab908a86b717fc7cb417b8bfe0d6a077c35902f50236077808c82d705ac046416582ca02320b8c17101190396072808c81d303a404640e781ce02320bbc1770119031e063808c81930324046435b8c020232062c0c5011905ee1ad808c819b033404640ad815a023200ec01d02f5006e00d817a823f006c08f4a9d96161a4c583486d90da0ec44454605a0aa3e720eec0f30d723122048c27521c21f243e0879901220f7c2f281dd165e2e545bd8b890d8e192c5b58ef3168a12fc18d810103c239820eec75303ba008461290dd0c0a1fd45ea8a0318ce26ae44584851cce39fa0eecef31786437430287f517aa280c633888b090a0772310c1ff19f917964d587cd21c2559c1ef85e5012209d43e487c10f323bcc31049ab87be215477994950bca024413a87c90f821e64310d3ad0c422c8459b8b85090a26aa310c6210d8e2a7459146219daa284c64386210ca62f5458e462197aa2b922f2c753089b415431043df98260f7c5da87c10f921f2c8708c1307be09d43cc8701089a17945d3886d1e2e36ec9d045e58e021f043e590e104ea304c1ef844d01221e64a3585e50d8e347e59181f716991796ab18e5d094722247669456889b1ae443083571bda3acc300808d0326113437585e50b6216dc619444d856a0d5c226819702ce10cc36c932d20c9113662e84a30b76290a0c9c19d032631b21efc7c904ea1f043cc83df174e2e5443693a113b2319c8408b8887bf09d404887c10f320f7c5958b231f162bfc58f8d791416277c6ae43df982609d43e487c10f321c0422692130ea2347c7088db303ee2c4c57c8b911a4603741ef86931bba35e2708d17f171a2c3c5348af51af203741ef8ddd9412263c499861f09b21cd4106909a9b6709d4870817f0f821e6438081f71a461fd49098bd508aa41145048a031c7a38ec5558a2d14de2c2c571898f18ce1a4c06e861f2106222c2be848921ad348e2f385eb1bda2d3268fc7c10f32347a226c7c10f32113468fcb7716e643d4583444d8f8209d43cc8d1f1a4635e45018c67089a35943fa90f51aff42045844d6580422be2691cb91161643d45c64d1f8f321f0432c8b6716c643d458249cd961627345c64c138f921e643e082750122347c1d88c711826571a68fc2bd1a3e296454d8ad7174600845958b1316821a0c12581d29a3f347c58c8b0121ea2cf268fd41b135600fc59349ab97aa1154501867b18ce26ac4454c1398264dca638c4851631304e3fa8485208a2c025e1ca5915362b5c5d8802116562be45a08485212a2dda5dad2130ea213ec02684cf0c412a66347863295231ae46764921845a082a2f6ca911d660232048c5ed06a202441f88f451d31024638085ed06a248843e5925104ea43843e487c10f32024454c8e7f12422b263638485166d248654c95c70c0a1fd44908ed49533503c30287f5111624865098a17190e277c6ae8b17160e35e45854605974e2cf45b9935f12f64992048c0f70d72024488245ed8bda181413a90e10f921f04490834f1769248667b80f70f321ae46288633202219f4394872f10e24b9c1e1843d10f219ec5048a0312f624fc6338a991b723ba22f6c6050f9209d487087c10f322f0c1a78cf715921d443a9867d124229a46098a990d2651442f64ac998a22b244384bc38c0a1f2413a87c10f321c049108ac91e8a21c2564c3c307e233dc33e892114d217b43498a988bdb4a1c2f64a9997222c2c5a687f51bb929a69af8b72924321dc6448a09141a24fc45b91ef0fea2d4459e91df161d18163e4827521c21f043cc885510ae218487b86050d1e52ac3978cf7152a24ec33e8921191226ae3fa897a8c0b215c42a827521c21f2c3e487c10f3221ac8ca872f1f4e215c77390f710c233dc33e89210d8a1bac2e3860512770084a07492190c2215cab4867b142610f464390f123c6465a33ecba722ca35fc8c646058c0a2d444bd92448c0b1fd4564460390da2e9a13ad0e106be09d48129153208109d61af87c10c060d7c3e482750f3218143e482752b4e50247c68799241d18165d98b57241e2e92301d3c916ed17b65a48b7724ba2cd45b98343135516d6113953a86bf1f349a5835f003618142da435f8f9a4d2c1af808d0c0616d6676803286bf43842da835f006603dc83145b58f9a1f2c40a906300650d7e1af85fd00650d7e3e6934b21c21a1c362835f0066454c83180d504ea1f243e0879906aa491c597435f90c230621aad5691c2233dc8e08a151cd224fca72427584ea0d54019427584ea1b5c36a90e102de1f349a580150b6a15ac0ff82b326d61f24362835f17662e24326906316f516d625194110d15128e62e932d1865))) (q (q (ReplayFast.packedGroup 6 0x3b12360c6c11c56322c11a8d0d0716216c8978d8589ea1cda686ce2b046a1b0464586270e6e489c76246e580ee1f7490b4401a6fe2c846c28aff16322c9c125804d08022b94a0d8d0d164a567c6388b2102160e8c4a08c0d19b61dcc28486e51f1534365728a1d1a192696125877d134937e622a8df91d0239c26fcc81b08aa2dd45c78df9297a104c3638b829d03282c4e48a030f3a1bdc8748ec9145a2aac5378b0b215a153c2a88c671c4635cc4c48341067e2f3a6fcca9d0d262e448748b8e94d313848c98b0e936f52146ff8a9d14d20c944db869327822cd49438b75090a3c243ce8661027526de59c8b8f28fa26dc6fc4dff9bfe2c0459e8b3f29ae46e4ad94dff890a521473b8c89142a1e7449f89e51742377c588403f964e2c64a0d803e857b0ec415e4dbb8d3222fa31ec63d1ac9363e9628b049a8f11145048a0d127e22dc8f784a9064a2c046a38ae29a1b2c843298b1c954b2e9c5528ba29883363c5c14aa590e62e845348dd8923f455c5c747a395e203745b746e9853210e232dc033163e35e459144d19aba0d866dd9080838f2a944398f4510ca1ba47af87a31e262a94439865b13e627e44f88c87181a319c0e380230eb638e474f916d131244cc7f041c78dd23d7c55285e30cb627f445b89f118ce27e460689f30f463c4c3cc8873038e45b47ab83611c723f8424481b1111612bc3f6904286c3071c4398f570dd23d7c55285e30cb627f445b89f9181a27cc64387a31e261e6422c91ff10f63e9c347869903163a7c2fe84b1062e21243f68ccf0e821b1428486852a5614ea0e3c36107d234340e3436184d21e8c32d89f118ce47a44fe88b713f230347899065154a206c7408e3909a212241b08ffd038e017c029845903b2437a268c7a30cb627c463391e913fa22dc6209065154a206c50f8611239222f47fe891f0362422a1b0c36104d237fc78b86e91ebe2a944a584d09bff196c4f88c6713f2303478987a31c723a048f489fd116e27cc6438cbd18824194552881b08aa34649b3808709123ff4463805f1bfd0d8632d89f118ce32f43d1887307e60fe475384d11e2e349c1b0465b8dd23d7c552887320061d6c32d50039eae219a32dd0031f4e196c0e388671a1b1ba47af8aa510e60f0c1e883dd1d4e3c5c4a5c04b1a1a178c4a58545098a039c31a814c81930334064814ca0071ba47af8aa510e6219c1e18f5707d20f743ad81c71e2e012c07a88ed029a4a9c95e8a6485fb1d1417e87409fbb122480146e990e6405c37486511fb942861f790daa13746fc43d509581d20532849c7ab1ca643cc8498d4c9fc33c4c3d18e81188241947fe8fe126a62e6273ec6991cf9422e19384aea0cb1edc3d48b988b7f16fc2dc86848f472e5c3d18ba0a09b17c45bf476d8eda19aa80bc89b15491bfe1a286fe9ffb3ff45cc87b917e13ff63d587a329053f8e95386329fc31e8c3dc8ad31c7a2e827eecb830f462dfa7d3cb750f462dc27afcb650f462d827abd3ed1ebe3d5c58b4f97a9662dea7b2c6e911364fb27afd16d27da3d5e1f38f4591361ba278bd4631649071e57b87a315e5032e06581c70035032e06581c700392f960198d1b10c2215c64389c510f221dc78b8f45087a06443ff86f70332279c1a183470eee0a6416281f500b215e45f28a49158e230c48c82a105d639ca5f2c5790d26154455f8a8314822f927a2cb351af22ce278bcb751af22e3a786c033174e29a4a42897b1b5d3ba642a86289dcf214c78645958b2a140271ccceb101238e2334cb1b00b22d5c59890770cd12626366898886d31bbc6668c8712be32ac1b48878947711548ab47118e2228ea768d05525252436106890c9b0f1ccc8098235045a2a42687c1d7095d329e0e6811e94f73adc0464681887a12b227fc6cf194d0e96600884d1b0d0166340805900662d341d286c716950e9627f83a524262cc46878a7b16060f345a8824b0fea307401a80fa9a1f226c5aa468180b2465a27fcb4716964c2c02cc3a509fe179438080590ea21f6a02cc3a51da2226c5aa889716b22d443fa805916061a0458d90450f660c948c483d92ac613fc38085e514722adc5a38b4b0a22343c77391a1169a17c43638df30ca6104c50a8a1b0d32264c45b88bd0c9212c447a80d09dcf1cb461293989a1f2d2c5a3805916061a0458d83d9112e2d64ab183a509fe1c042f28b5111362d543fa8ed30e6e2d341068df3142a24cc4f2909f19fd1a061d28ed111362d5402c8b510dc63a645a380511ada2d345a585110be21b1c6f98653142a2ba44c98d0f0202192227fcb51074a226c5aa87f5112e2d6402c8b03064a2d4c27f947d0dc61a044ee4ed180b23b9c1d286e31da13b9e5a8805916062cc444d8b55163608de3fa82369da32d2c5a38119273101665a58ed11dce0fec83b83ff15d22d44598889b16aa33dc3fa80589dcf0e945a58a1d168e29ec9cc4ed19de60e9267ccf21235e33e4762c7030119342e3a9873294f7342c5a68b5114f6225c5ac4a7b90e6226c5ac8b5514722adc53d90170fea3bcca4a8e47166243dc50a8b4b163624fc2f885ee9a172d4451c8ab714f600cc39e8b1b112e2d6444d9063202e0354779884716611cf668580328743213439e83a0846f0f6419d8485046d185610986150a4d39a62d682f3118d3986897838a9cbb08c435e4acd959a) (ReplayFast.packedGroup 6 0x1ae668844b067a01ac06a8e5a80d73edc563805700a601f403f805500f601aca41833d159e2a644af4acf8dde2b3a7dbc6d3157e321c22585fd1f6e21ea035c8650da62afc6688c8708960cf4204806b158e17f48e1887b0f321a3c011862d1ea303541bb820d23421ce438093a69b9733447a8406b80d62a662f88ac280d7321c8e1833d12be1bb43698abf0f32372c3698abf00d613ec54c4dcb87c22aac7368a999576194456146d3990e372c3048693158e1b4c0198ada83db1c3c0f644bb9532346225cc4b90975416e34c8dc0a09f44ec30f503b87de3a6a801c6a300653f5e87b8c509f133eec6098f4d0d15373e56686c11b9d3dd607b8c8a8deb1bd41a48d729d3323f410f4e939eea18a26cfc6a302ea367a721c0e90c5d37e600f87091e1935d63d490929a270b8c0d0807899933eec0bb868b23663022096d00d025a3b0a2d0c4851b7115de091852500664c7c664893b0aee222450a8a13142e2794643895d13be344c5308aa315be2c5c5cf8b95174e302c1928d5d0efa20ac3d787b10b42173c4c08983118e22f434a81571f91344e8ff8ca50fee2b2c5c58b97149a2ff48bd8693231220ac81d866a8aef4c7c3f886030fea45fc9af8b8d14a22b3c5498b970f5a15dc3fb4cc9824600cc6ba8b9b17222e8c3638e428efb1df4405848719910fae3db8d1307d535d60918033193b103c4a7897b0d8e247e2708b948fef13843d6935f10ed15de3fb8a0312b619b43d688771406319c504898f1112223475687fb036a2f344b0891f0aee137c2aa491f9a2a187c0588f889053416c64e8a14872b193c59b412382460e5444b8829290a00cc18d891f16562c7c5908b2325062ca48af8c41825a35e248fcc41123e2ddc6ba8b90923f37e45b9891f1406319c327908115e1247e22a94bf123d31065c28df9170120a6019882895931a4c363924290530e543a880910e0242fa1cac033072919f657c8b411a762e121cac89702460c6c09187511d32503c33e94850a4a0e545f18a9d1116284c50b8c8713be2b245858b7d14922e3c367879d064a42944144ac98d8e310254ecac91cfd0e5633e81230ea23a641d58a13190e0e547498a9d142e277ca42879d1ab93a4e5c7869316e90e56a078dd9072919f63a88e990cf9380e2ee84f90a892f8e7498b6c8cfb1c041ef87510e661cc411a822d17c613e403c84ef13de19f48cc816b1b6919f609188970e020f7c3a887330e6208d41168be3009a19f43c885c10b6e150a5f1c0331e7e56b233ec05900660a647c192950156386433e844517c647bc5bb8b91200624f25f1c44517c62c3c54e87f52b312f8e1928fd7209e380a091c8970ea2048c38090d707be00cc399873109f213bc9288f0d267a2f8c04b8f3ea1af225c09187010ea20f7c01990bf8e661cc450084f909de3c32857c1ff10bd42b607a90db0c5e13dc8cc50918bfe18b431480f317b63c1a845c0f507192feea6d8bfaa0cb03a43164ed990c237b41ab8eb302f60ad478690d11db1410e3b18e98a0730d443849091011a0e2a7dcc3510bda0ad45fa8c6c9e1b1e443ca85bd0ad93b661578aa49bff3b6440b4d7588aa351e3498be58d8e104a1b0c3611055281e3cc87e10fd6103c03982e505b60b9c1c58e3f17ca10cc7548e7308724f6c5038093018a492400e4be580b219f46a391e2954b10cc24b89b7892a0052275c09701261b6211dc38f164e2c845918c7115fe47b46dc4123847618240918aa504761824091921309d6008411d8609024652149098be5006626da5f2cfb921ee00cc5918c79171d2a960198b948477484c11d8b7b0dc628741ff82bc847752149098aa50dc628741ff8be5167e575c594823b16212f9650e83ff0dc600849098be516022c648748b3c97cb52145f28c79890a31e4a5f4be58dc600fa552c021290a484c59a8b750f3a12144458a13190e2f5432d933b17ca3c32091c6090bd60084a4292132072048c552879d0d2637645018c6722be3c345908e670dee35d2552c123207218242f594850cbe484c29290bf165e0cec1d8888b1426321c4f38aa482470084909933b21ee048c3498dfea0730084a429213175a1a4caeb8ab108aa2ca499d90f71bfd04160848105179d405e0468386a007321c8ab4ffd8912075c9994fe197221fc45c7415d821205727d3c1871e693d7e390862e9eaf402443848358bfa21847f38f5706ae37d441a86ad257e05dc5d882ad0872069423092629eaf1a8c7ab4df590c20d5c41a8df49eaf3b4c83185fd10c23f9caa5856b203202349b895789beb17f44308ded1fce301c0bb86010d16439400a92971be93d165a08b3f1b4e2cf2604cc0918d61a1c34585bb002930260ba8c089e2f025c12c938e900f1fc48d1431990ba18a2017c3d90632121c403802e9d03262446391432071069622a8363004200cc74089331da61a8c8318f17034a3f6c5898b4126a24dc47798a629e2f00cc2fe8d6507b60d8c0108ed30d46418c0d280d51fb62d041bc93511bda08643808b9a9d0300cc6b283db06c62b5c52c8a9b004221cc16684792b8e0d5c8318c959fb6398a1c6c389046a3254317838709ea44ba1c4c3891d020e32770c0e3000e4d5a762cdf31afa32ca753cdb90d8e33dc53683aa9d3f1fec3658cce93db0d3c4f64e8190b63b8489746c19c5611ac3604d0d8e0a)) (q (ReplayFast.packedGroup 6 0x15403f805300ae3cd405080a304321eb465590a910590c2603d807d00aa01fc02980571e6a028404e83c7186909861a88d43015607e4130809706122a924d4cabf0c962b0a46ec86718be3e02454c4ed0c5d1ff632a864d157e03d455347718d9e1b2c5be470fa7c2302a369c7011b151996046862c850f09d41438613855a10e2246c7070ad603e4a6d934a8837106c34c86971185106e43d887708b21edc46142d790aa3302168c079254e32fa165d2a700f213dc77442c78e621ccc27e822704622a4403c41ed935a280c38b8879041a10f49d841b5844e08c462440d78eba0ffc8a9804b01d229f403c40bf8ad607fa05ac7e30fae559a035c06b036a321c225887b19a20d8c77780d7058d01ae0da8c87089621ec668826900d60f7473c406b990e470c225887b0b0e02d4014806b067a27ec4af847f190e112c43d80b5128e4ad49e781e90cca02fa0dacc870cc6470c225887b0b0e02d4168802903da01ac4a3833d153e11fc95a93cf03d2061446188ad1176273c4d081b512be3d0436941b585a21c3c3b887ba817f02d464391c305a2112c43d858700d600a44618919117e23ec45688eb128e0cf410f8d312aa602fc0b18081036a424a163ce79067a01ac05a8029190e112c43d91c30b0e27ec4af85e705a233441b986131f660b2c6e58a8281af02d464391c305a2112c43d8587005207b4035894719a20cf44d4847f07c24f3c1b98e7922e60b1c30980d6859702d464391c305a2112c43d8587005201ac5698dba826305ec98740d78cca3eca05accd1067a112c1bb80271c0e07b40358947190e470c43d8587031e035c38680b5026222b48b988eb11ba0b2c1f1895f0ee2105420d81b5016212340b142cb867a198c05a806b03da321c225887b2386161c6688377004e035c386818f026231148b942c7990e470c4a3833d12be11fc3b892b482630cf44a38c8708fe3f1205accd1067a112c1bb8c8710f6063c34791c301aa381c331806b128e184c05a8131058e3f1420d81b50cca058c47488db01c60f8c7d08b92826302d430985e7031e1a3c2c380d5004e22b446e80e307c618b45bc40d799a20cf42258377190e21ec0c780271c0e035c30980b5059604c407142cb990e112c43d91c30b0e01ac4a3833d11ae237447288ad058e3f1420d848f0cca058a06bccd1067a112c1bb8c8710f6063c8e18587004e381c331806b12be0b2c1f180d7153e2e74880902885970cf44af8c872386071c3b48cd108960ddc43d818f0b0e009c0f6806b128e0b2c5479173058e3f1420d8b9701621bec37c88a9115623ac46e891905ae12368ab80e28597321c225887b031e470c2c3802700d6251c19e8d450a4e22b446188eb11ba246477095530d261ff20f6c06b128e3344643844b067a470c43d8e712042161c1658609091a1a640f68e0706ee009c45688c311ba24640988ee083db12344a38c870896206c738902110f6470c2c3806b0d3200a446189191f6e199447e833d12be00140f6448d85961824643844b10f6470c2c3902100d633442468f9b00523d7c1f095489ebf12347cd8c8723861eb4225887b204239c44a390a49ea31c048d0448d8812321c33191c30f321eb4225887b0d1e0b2c3048cd1067a2e4c5ce80231ea23e82165cc8700d6198c85f8a5d10362de4165891111ca34a47af844b10f6470c4a38cd1067a00147d2848d06ed42fe7af8c871036470c3d69021089639c443d89471f360014852cfa5030a4e147db81e9222224527d2c029190e470c3d6844b10f6161c8108e7100d6251c19e88ad118627ec47588fd1232257c10f8fb7017e07a4aab47fd990e34a4225887b2386251c19e861301b2257c0b181b50ff93e6e643844b10f6470c2c390211ce201ac4a38cd1067a381c1bb83e3004e063c45688c311d6237448c8ee1091b184c06c895f0ffa0b5e246848f1f4a0b5a3fed2b5279e1ff47d24f5f990e112c331881b10f6470c2c390211ce201ac4a38cd1067a197c8ab86991f36290454188ad118622fc46e8919000a2b4c703837707c63b82569cc87089621ec34c91c30b0e01ac4a3833d15a63d7a849cf8f25693ede225833d082e4e1417b8f8e9ebf27ec4af4e998c9a2df26e5cc87089621ec3478dca9a2f2dc43498b8a9a171bbc5bf4bcf953e29745e74c4593ce2e92567c0d5159d2b4e33285f703d24e12567c5e70c5927ee168932b03d925462dd8792911f21647af47fd8102058a369cc871a32251c23f93cf030a2f542c3833d12be199434f46639136321c68c894708fe4f3c0c28bd50b0e4ad419e8fc500d6334422586d3004e02c446188bf117623f448c88db11ca27ec3fe8bd70cc6381c1ed80e324e6184c0b180811f4a257a331c1e90cc6087a3fecb771a2e3592331cd19030a11fc1b1840904d255e4a5f8f1d1f1e254404087fd18ce058c331888e93f7321c5ea8d190b0e251c23f93cf030a0cf47e2806b0896334495a86d3004e22fc46d88c311fa22ec058860901c60f6c62281e9000a087c0f687ad153627ec5c246d386e60ddc1ec83db005207a46b288c317ae3a62035ccd1190e112c19e809f01421b4c55f806b15b62f5423f8fb70f3212b456b895117ae52fc6338acb15a62b3c38080d506e60ddc1ec820d1a162aaa7dbc06b1cb7226c56d4acf958636e48318ac695332aec5618653154d) (ReplayFast.packedGroup 6 0x20540ca8cf7055221a49e68e3e916b21844398ffb10360e6c3ff8b3712362ccc4548b391da613f483190030a22215c42a8853142a284c4f286631e8a01641af8f511a26463a454c7ff10c22cdc7fd887310360e6c48d8b330a22214c32f86c70be237cc3298a1514262b9c4f2895d0cc614c47a2805900ee1f34a6d82ad0a8e3c34335868f06b51ffe4398861166e3fec42b885300662cd459c86930d8e1ffc599889b07362d0409187f52442104c22a8b188fff218459b864b16691cf62e186d8884f014c01b8a4516422c245c48427166d1cd60298037163a2dac51e8b05084e2cca1a6c037069916b68ce858d1bf1124e1de8ca70771122e9538f1f0c5910763298d64878f54145ab427796ae2e945ce8b430dde3bda128d12f04ed02ee0298037128e0d0c5ec8ebf09163f0488d84930b5a045c04280bb016e24644af849b083a0b147c94247848e0944587427781ce0e1a051cb910d262dda050c1d10db100f6897885d01ea22a201bca93006e2a1a01dc7350e72216c38287030fc603ac1c540398faa3a3a01bc0a3151617c401d8039007a00dc54f86c70c92265460687470fea226c54d409f88ea37ca01bc0a3151617c401c803d18462a0c3288a7f006e26fc49580a0806f00dc01d803d19b61d1454786ed09f6027c94940a381462a7c83586a30bfa028c54f803b007a194453f9025151e389432a8a6b14ca0f7453940a3806617f4351889b153609dc5358897154613845478f9d014509de01b803b14ca30945398a77078a0cec07d40a38ca629fa01bc03b007a00dc54f8277151e1bbc66d89b9199a0f1c54d875714fe192c54180a318e62a2a051c03d007609dc5478cdb137e24ac01c80a2878f09dc5478037078e2a7a13bc037153e1d4453f874b153600ec01c803d0fea1d1c4df892b0c962a0c6b68276878f138444b8aa284ef2a2c051c5f101431b1c3244037807600f40508a73006e2a3c66d8c0d1dc500de32a8a6b0c9a2a0c3288a7f014229cc3a6875509f600dc05140a1807600f4328864d0caa29fc5418a6b01422a3c66d8c0d13f209dc0528a6e84ef03d462b897300960fe40ef912f069e31a40a640a18c9a2a0c32a8a6b0ca229fc3aa84fb006e0282051c0a30eaa194453f40a395362194537876707c213ec32a8a6b03ba028c39b816790b21c143818e42814700f48708a972252369a050c0f50c5e223c319885d0e6e303c9534037841a00dc539822d01ea05ec317403794de00ec01b83e11169027e42a8859151e133c3988735013e05ec541864d0c9e2a7c5358897113634e42bb409f841a21542f38a8f045a089c5398a6f009a027c54f8a1107be484c1e18a9714ee2b6437b833b2199027e01d8037007a19341f08a8304ee077448387e321c2310c54d8da7152d02761a293b280ff1ffca1a84bd027501f615a82ad02e2059c2b0807880f7024c04a8aa51ce5015e917887680ab498c658906e80a70154029805700f601f403f80a115b63cd455f8adf01462b1c019809d1576409404f8ab6813b29f404e409f8142396a04ec0a115b62a9c04e8033013e2b1a04ec09d0147028456d809f8146226c56b409d81422b6c04e8aab158e1cf455785fd1586027c5599371078d027e55f8adf08aa027c1e2848515963fe484d4acb957e2b7c22a83c526ce33549024abf8142225c56d40a3958601ec03e805500fe014c02b80a31e692adea4184e115ad2a46360863109fa13d40078e6084f31e6c85e40a181422acc242827891bb3434318427981422acc46e82792555287e0b580788a63215498780f3205d028646e809d15562b0c32a864d154e2afc1f980a110aa05ec1588479196e287a050cac30c9a2afc2988aaf11ba028404f8a9113fa22dc9b384af186a10f421f847915be2adc35b888506ae10cc21a8a9985b6023a548c8dd10cd1ff61f6875519f114c63fe8531154d1ff61a7809d0ffa2aaa4b9c9a912e5278e3aa8f209353471c112817a92e703d48e3822f261d237604e8aab07d20f441ee8aa715662abc1a787fd958619343fe8abf238e08941178130861303bc2768318813b0c2456d83e7013a25cc553409d86122b6c433809d04f3027c0508f7d13f9027603d807d00aa01fc02980571e6a028404e830915b626a444c8adf10ce27e4647827904962acc12089fd116e2374106847908fe4d9c61a8ab7087a2abc1a883ef1f7a0ee24b9c30912e526a603d807d00aa01fc02980571e6a0c2456d8ad70fea42ec7ff497395b614c632a8ac286130c2444b8ade81471fd405080a306c10c2603d807d00aa01fc02980571e6a09a4439889b15ae0c2455785310aee13843718aca8a632b0c1e3c89b15ae2aec03d807d00aa01fc02980571e6a1444050809d01461fd47ff836113ba2b1c4b980331da61364298430991362b5c03d807d00aa01fc02980571e6a02840518a9113c62aec4d4889b15ae0f1c565807b00fa015403f805300ae3cd448583091566218454c83f710e22b0c05080a31ada3d2c5634a9993c62a6253ec6531585278e44d8ad7078e2b2c3a88a7d041a2b4c4ee89e3121622dc1848ab310c228441e18c3588aa4d9a569cad70142028c416882b0f323e14a424a7d91362b5c1e38acb0ea201ec03e805500fe014c02b8f350142028c53e890b152327743fa882a94fb0c247c08ab3078632d21e3c07b00fa)))) (q (q (q (ReplayFast.packedGroup 6 0x41c20d8ed51426321c50a893f081e159434792a70c4e22cc0338d3b00b222a4290950a9167218442b885512e60ff408c90ad1f5922a606b856510c2214c8069265084a071c4f78f3f29b521ae1d0889710c2035c083841b1daa284c6438a15127e103c2b2885710aa214c774862f0d1e4a9c32380f500ce34ec02c852108c2542c93281c7055a46447394647890a498c19d8d190c172e9c5cf8b950dde375a1d0c89710c2035c083841b1daa285c4ef8a1513ca24fc5098565090a103c42b879929120e3417282e70c161a3c435926307420cec55e91c5005612e46b28ba7173e191c535486ba7624994a85460b820e225ca44838d05ce0b943cc80d708361594430885710aa18a426c83a114ca4ec44ca43a19daa28547009263238a27dc5d3438d90aa4a9c5fb8078820f225c48d80d710c2215c42981070ea648841638799012252145e989aa820f035c2b28861020e2e045c28b090fea12141e6824b13563604123ca15109a26ea083c0d70aca2184435838d007e0af431f810700421fd44d58a15127e279472b91b7048e092c5168943147d041e48d80d723020e84083438d81ae246c2b2886110ae2154429901102320e348178e1900ee182c11a84f51152466c1c2808d00b233dc16c892106863c3412094851b0118fe9b98b0f171a45746dc43d3961e138458643a18d8e34d2083c91b0aca041c3fa94ce820f092c4448a15127e27943a18e570e8e213431f8a4516ba2bbc1e98d81020e0e842488103152518fe125851115d618fc862441b881e1b1c64e8b90813b2e9c7da8603057622cc6054037806e0272029c05308352b0e0298bce93f7014c4fd4abf80a645ca082c03700a6041255dc0531ae92ade01b80532295269602989a4956700dc0298e8089bb014c01b84dc955f014c01b8e689557014c01b8e3c875f00dc02983ae83a700dc02981d2954f014c01b8e9487af00dc02983d68b5300dc02985a880c7014c0314aa3806e014c838409b80a6026a54fc0531d612a6e02980371f312a5e01b80531b352a4e01b80531c3d275e01b805313ad0e7e0298037073d021e0298037010d2a3e01b805321d9211e01b8053108d2a2e01b80531bf5232601b805311912a1e0298037183d005e0298037002d2a0e01b80531a9d1e1e0298786907f014c41f4a7f80a600dc62d4a7d80a6331a53cc053259529de01b8d3c90a300dc029885094e700dc6ed4a6f80a63ce2535c0531ae128fe01b8053193526d601b8053136900c60298037006117be01b80530bdd28f601b8053264d051e0298037028d270e01b80531385259601b805312c9250e02989429443014c01b8d10940f00dc0298f00859b014c01b82cc937f00dc880496d806e014c8a148e180a600dc470492b80a600dc95c445f80a6117a468c03700a63bc22fbc0370bed232e01b8a20918f00dc8bb402d806e014c01648c3806e28fa460c053211d22fe01b80531f2122f602990d88b4b014c2d248bb806e3d02164c053006e0b2245ac053006e3c3a456c0531f65045e01b8053022d22ae01b88aa801b00dc00648a3806e228a453c037114d228601b88a0913f00dc0298bcc90d300dc02988ca8fd7014c01b88c68f0300dc02988d08e1700dc02988c0810b00dc029808487f7014c456435f80a6230a032c05300c90d5602988be850f014c45e420780a622ea0d2c0531e5d048601b889e81af00cc430885710aa214c80190631da6035c9a893a702ea04843cc808f05ce0b9416d8433034a0d6c06293630415069676984d913160c3c2c88177182613b4362870a824300cc769900301ae4d448319009034a226c09041a5832a21541ad902f10d20312090c0d7290a00cc8318ed3274e1364801889710c2103c4c593ed024232040d293dd24c6138491d88b516cd035e019906301aa225c2b2885311360d7c14383fb24c60cec06b892b00b20f14103843f2015035e1af889b200621549cb80331da6225c42b85970fd60b9c06b88170f020c4c4b6954a81af226c44b835f00663b4c2cb87eb05c20b9c3cc828707f6498c83180d52006218442b885510a604dc54680d71fb631dc60486c506a90fee0198ed310ae215480883fb137e165c83e9194937f0fec01988552022226c801939720c6225c42b885301f236340468563044a4e048cd8dff208d0a1e1af889b200621549cb80331da6418c44b885710a60a1c8088f47132a03e46c6808d0ac601e41148dff1ed12656430885710a6165c03c82e705ca3ef41e18a06850f0d7c44d900310aa4e5c0198ed320c6225c42b885324c607dc02c8d9f002a0acc9b5892b0b2e01e4173828712da49241898a789257400c42a93970066367c00a82b31136418c44b885710a603e46c693e723221e442b18e631a2637fc062435f9136400c42a939700663b4c831886110ae214c1af8d6d09fa0b1c7a88d871402344c3c88817232201640fb803e834b29a40d248b580663e7c03b88550c5218b49a884ed274e03148cc82a9045222d2454c85709fa1cbc8ca47ff9afa378a2b2c8610aca225c5a2456590c2159444d8b408acb1ffc4398861166e3fec42b885310360e6c48d8b3311522c6491081190ac922d6430885710a639cc9ed8e4c91531ffc4308ffb10e6206c1cd87f510ae21541b188a91672400c8318ed31ada0d6c27e88b5111622243628687018a) (ReplayFast.packedGroup 6 0x2ac88a8b2310de43a4822931d171d273644d812311fb1d442a04221912e1e8c5858af107ca226c5c8890d171a1fd41928b951492285450b8a1b121627944ef88b7203a3574415832128fa429c3cc87b3171e081c1af870111fa08841b18ffd22aa347c2438ed90fd6048c2e58b5e8443226c5c8870d00da2c8c11083f1136628445af490d971a1fd45858b391cfe092c4e68247848e222a1efc70107be3b623d1cef30f4601b4a4a804f112e2e54486944f164524365788b391492005c5be47a3912e2e540368a491a722bc47eb8b2307b631a459c8e7f0676211c55380d5121a1e8a634c06d07ea284262fc0cd0c41316e450886098af21a44818252988b2abc1034c35a26e2552339c93f2171124e1f8823523320e121acc359092516ce3398c928a8313ec2a085450b6647342679292984701b41a882b519d9307e2688b208a730ff45e1419f80da0ff443884f70a72067a609d2e30939273e1af89cf0f7d25ae01e8df6828b13ec50e8f9d0ea2133c3199055028915d607a8e2b11062f3228cc17b0c61055e3fa86c72102285450b8a1913ca337c25e85a713be1fd441283ad10460c8c2ba85cf1302260c4b587eb050e14640ab81d7091204244664c0b8fea134213ac2751ea130263808db297a70894a544bcf869e42825e6c3f926892f0e07a908b261a05ea43fc87f201e2f6a56fc79929e92b6e20a82990f292b66319862f1c56489c0bd49a990ba26a256bc0f507f208cc1c449bb89fa26ea0a2c14500992b4e3a783ed19f12b2e54184aa907b216441e817a958f08cc3aa8fa290af1fac82e4553a34e1cda252c74d1f450e4e42e83e907ce2bcc4d48b0c84df1c243ca400385de1bdc3fa826f0726356c00189c7138a27944ed91228727285450b89e513be448a177c6f70fea38d44448a15142627944e287410b4e3b22137c7f510ae2b1c6ad80031392271450589db10ee425c411400385de12940de886912061e044be889f0fea3b240cc80031412282c4f28cbd13be35044338825072607bc1378252800721e443b8191058a15e433082870006154a563ca13142e321c4e289df10ee3b2441185790b9d215e25282ef130212243f544a58fea222c6658a13142e321c4ef8879094a2092177c6f70fea0bbc50b903f20960bdc42b947c85df1fd44ef8c0d104a0bbc6a04ab58fea27e44f889df18ce412c4124aa382ee3e2251fc7030e0a039a4fbd2e701ee2a4201cc23307da00e48cd49bb8faa1ce24cacaf30caa2dfa4bcd19918d5250e167893b832222b248dc1c710ed232e5d98d31173922ce2fe84f50c424d422d8c5fd0daa1a142d886ea91230ad47d5486b878e35ca430c7ab0f52081a42bd55d13b5210600a8cd9061624823fbc5fd18111d761df91ff040d196e45388688c172c842f88b228acb39ac5b943339a162e02083cc4317ba0e9206bc64b20dd01b606b81071a36159442b88530c161fdc0368a41090a225c5bd82cb163e226c2bb9221219101b6036889701ae218473f8a490fee182c0838d1b0aca215c4298b9505962c8c44d8b910aee13849108b8a85970f14166893f0bdd01b62b284850fee182c08380d70aca218442b8853112e01b444d857724420b2c20d893b0d261384096926527a21e649f6843d253a4e048c8804b11210b2e5cf86ef14c23ed45c48d1b176221b43018577285e2ad44fa8dd7142a284c50b8a1b06361d7402585090a2a145c1a38e0113ca25744ef88b70a82232c551866b09b225e4842406d912e1fdc06b856510c201b41998b890596226c50a886c866701b444b87f7020e1a4c19987f5113624ea199cab108aa099e44d926280db225c3fb860b020e226c3a8856510c2215c4298bc302461fd44458a13190e01b419d907716422cbc32d91570f324a0c327843d0e662b948c8822707fe012c133833280db21845e187f51116286c45b8a13190e285449f893302461d4406b8d1b10a624a44f38f310df621ac04887310e6613e42778231044e02b47868079108202640bf806d2382539493792b1194a22a6450820690d72eb45c1915916511fde305810710c24dcc44d88971702035c5c68b7310d62bd40108db91426321c42b8853174e1fdc8ac8b97164e4884091486b8c9e2e02305c86b0c16041c81b486b8c16041c7bf460b9136182c4358897081d21ae2b2860b090a21ac44d802111521fd406b888b142a24fc52281071a36215c4299221112e2c842f794688c1721ac44d802111521fd406b81071a36159442b8853116629045b78b5b090a42042888a151c6624fc3058897244251a42f78b1e916721ac44d80d7020e159442b88530c962d7c24288b32442225c58e915928d122ce44b906e9153041c964486b820e035c2b2889b006916ae3258b6e806b008496484850fea16ac584824b079a03ec01a888a8b5716ac323c7f504960f3471892cf253e285449f89e50749182e6eb864b1cd5041e44d8106879f17045f443a1948a2e244238b2085972e9c5cf8b95165e1bbc2f88fc6820f035c2b2886110ca21540838897081e106c76a84851426321c16592630c8e0cec25f83c50d1e009431680d51516182a165c86b112e218406b810708363b5450a893f0aca1214207885510a640441d0862d14ca019c0858d3b079e0e8c02c8653048241bc16584ed011a08a42c843a190d60e8444b886101ae)) (q (ReplayFast.packedGroup 6 0x226c018409d937e1c62037c70b11ed00c601893ab013a2c5c18d8b9f174e01bc3be8bb1064a0304377860300622bf45308273203a2e2464e8df306c2302c4788c531436160408285cf13021fac450815b03ae4792139cba70efa2ec41928603181a279450b89dd210626246ae882b0fd61ebc82e42218b9e01944c3409d80de030418d8b9f174e1bbc036809d0a4a4dc402a8b4507620cec6eb8b88813b00c49d6406f863601bc837860300da027411087e11eae542c1f883968443180c18d806f20de027476984ed09b21a8c83185fd00da29eca368df504e50276831803100da32c49b88fdb07622d1463b94e50d8a24fc50a929e80df4eac018c31b173e00c45d386ef04421d64301806d1a722dac5c4809d1bc63b4c5e489b880630c6c03682bd07ee0aec018889b0c0601bc3cc8f5680630c6c5cf82bb29962cbc15e806d23f618240608ba7162e0c6c5c4803111361d8a018c31b173e29842928757176237cc0188a1485772e9c15e83f7063601b42e9834f01ea0a0c0608a67045207e462580ab17123ed408084790be24b0450a89930c920aec0cf8fe2857b0e0418d82bd02321d5ca8542bd962e2d145d3824b06362e7c59782bd236e1d5c2948b6a870301b443883fd0b7d0c6e5d3862507621acc18d946901221c04036889b0c8e400c83185fd1ada03e413a8f570702217c16381ff28d9191e18d8ba711362ec431283b1168a2e2403693ad0c8e19fa312c31b0c4a1dc444d8ef328da14e49d64771863651a2359cbad06360aeca1a4625974e2e2418d8b6b0c4a030432586531de6226c5bd8afd176214e46f983df2b79189603680331da6400c2fe84f51bea3064551431b863617fe0368a1107ea4bbc4e6431b80da0c6c69c933b0b7f226c15e45b18fc6059a18dcb4517122bf4085831b0dc640945978fb5097d14de8d780108a6b15b43c945238e06131c398435386a647aa0cac3e503b505f6489889e8197065c06540d981b2037c4544155915636da05fc5fd0d5a0a140b790d5017e1fda011cad50d6e21940aa8023208203cc14287d910ce27cc4f88ccd18ce05f426c8ed31c1e2d7c5ae8b6522be2d9a0bed3890ca22d945b0916f16cd055635b888480472b5435b87991132008c76983190c5221642f38855088205ec2ff8155093205f44a78f71199d05f60be80f50a4a182443281950d662ea45958b9100961bc436383291682096c1f9823d2a5204e46af80792796148c4cd419590ce27cc4f88ccd138a319c82f87710d8e3f845c791a315423b020bec655206a2bc47f586c7199d055632a8bdb01e606545788c6d10ce1b1c8eb8ae880471e6456a84d900462f6c079899510ce27cc66692292091008e27685970c4a136444c879915aa126463487e51dfe03a417082e505b614d401193a710ca4f5443389f313e23334633938914e231cc10580ef13563a9c7f0402381d21adc4398865034e07fc0be8155154a16fc2d881410046150a29ac4ed09b2226435b85c70a6a175c29b86df1c161a1463a81a703fe05f263ac86527aa219c4f989f913e233344ef8c6714e20a4435993a517fa20b2538ca71164a375412d81f698e71bb438a894f1eb531a64ca903522de2e0c32a8af695ab035435b886515aa10f40d08c691e7a18a4817904108d6119c0b2920910ce27c46338c730ca22d7c8ad8b4698e705a47d78b2098d3322c2fe8441159a189444c88670c4627c45918c6720d12b5635b8ad518d211044428655191603cc83c860515c531a635b886518e52b5635b886515aa31a4639cf3d0c5241040b28729110931a635b8fd110b217f422086250e6e226432a8799191603cc5788af7206a1fc42684ad58d6e219456a885d088205ec5668885113219540fd8c8b01e606545728439000a2ba256ac6b71e7a18a4820872d02c9188e56c80d510b2188c39b8885041a10f456a886682cf13ec0b38de68ba31afc71586ad055637e21f0c3e10ba1305e42c862c92af0fcc31a83bc929705ec316471d90ce305c38e490d86be248a2e8c21918e912ee22a8379213e035438c84d909750b761ee916f17050a5602583f30ba201e490d84ed052a096c31a9094852b0a4c16e82948ba313dc2e8854491870fcc74b43a58fea0e92437caaf095d212e3ad894a8f473a645b745cb8f5a0c947e545ab86a20e1c1c289cb21a601ec74d81950036007407343219c0a42a47a940c180922e2c44d889701822e42110c06d1c29030648f8b8c8093012444d8b90809301243d18b0b00da3f5406083c307b228445918b5f0a7216ac5be40c180921e8c11089e5171a243490983f716be2df428887470482030423c91151a95030644b8b950f462c2c1928b8d04422794024890d24262d7c5be8cff231214443a38249048221344258c53203a049c524888b142e286c4ef88b7105635748aa84a9095e06242c085cb164610f45418207189627b4450810101aa0302110c8970f462c2c1928b9513ba282450a882b1aba0c84a3e8581171e01243d18897172a29244868de51116334c02c896516de14e41ef40498f462c2c44b8b9514922bc41f2889b17220c945c687f50442388c44588890092323c485895713ba429c6ae882b06421ecc14388c280932bc43d18b0b009a27345af804911362e445c687f5112e088444584791bca01641f2890d172a26cc6b4820d0482) (ReplayFast.packedGroup 6 0xc6c45283230182106c1ca83971be610721cbc357018217c4288836300da21cc50a8a1313262794643864910f2194c08087991aca356476c87f51fd90e5602c84a30cc6284a191c6a31da6418c2fe8df51d750c6e1b1830f0d46298c06e802109c22932187c48510e6103c43280c1083617c425f802505950a260248873038e2f545018c670512226c163c98b08362812144c2890092071c5ea8a091c020d8c44d867709c23a82144c049038e2f545048b972162012444d898b0182071c5ea8a0318ce21cca429081081d012622a80a300da226c0248269292a3bcc74e82c7290a0c3c1448ba318f22cf2163c7530bca1c04163428980923bcc03694951136115418d8af91682571c144431b88aa028c44d804904d201b4a4a8ef31d3a0c3c37b948506c647043ce94bf18f2496c5048a0b1406283451a8ae700b224cc4e48c67116e4adc7fe831b1d920eac71180c10aa2153c3338661113e48dc19f88a2861f36f4aeb8af7051330f473b40498146226c22a836310e60a2419181f700b20c6c02483df290a0e541cb8a5516220f6419280d721c61ecc1ff8a13142e286c643895d13be22dc187882b1cb2455434c8489090e0fec1aa8bf111d623dc365859f03b6285449989e5203a17dc33892b702c10ffe8408b82872f52fc8748a0318ce35fa1cac0a305120c8c44d81f700b221cc1b1831b07be0e541cb43d583ae122403043cb88aa282450a8d1910f209fc34c8860872f008457c81450cad0e5644d948503ee016418d804908aa1a3c20986c7170a2c248748b8286470a24051889b06c621cc5d18b0f0702016418d83df06450e06331918a8647521428142898146226c0fb805906360a2459e863f17010c6e03686a31da617f4459835b240e05da144c0a3113611541b1887300920a2434793d10d8e109a144c1f700b248d41b1806d10e60d6c0ff826516822c043fa90e9208a2cfc3cc870119da0ad46fc8791055e3aa2132c4550676121406e802914b20f5451640dd890a211c56782ca814700d4520803316e6099414480dd01462cd494380c9890a074a051c03501ba2c1c1b1806d06461d2c3a880a3293e01443fa90e9208a0c6c1ab8b750f320fdc67e870121f6032426484d317f50c8e01a8c25025a0c6e01a8aed1036048c5ad865316d9037601a80dd006a29042428d1b05950a2601a8873264909fe4c490830fd5099601a8d191406319c5b9803316de226c5bb8df316d904b644d8b7681bb3bcc59a40ab890a2cd201ac2650c1201b406e889b0156216c18d83fd10e200d414487090e0e039c0198763268e04b413f8956806b01b418d80dd07fa21c40558fd7082200d2144c89b290a18240e3828900660c6c132889b004202ac37680c10d2635e47bb8d15140614b4633908116b90a2644d86090066345c4a7839681af0c8c8c440ab8156226c06e82650c120a241f880d7170a2dfc5ae86dd0f5a138c0608d1b1af21a4c5048e01131e3dcc968861e81af02ac44d826501ad0a260558609063600cc096426196fe2cdc5848445079a172a096c89b10e6103c060869300da03741fe887111360994363812d04c2284c6dc864b090a2cca130c3510d261824643895d22ae3f2421e81530b560e146358db5051225fa055c0ab006b0374132860911363f5c019831b006a11f2055c26501ba182444d8fd700a20fc418d8021184a053c01980c11a361a4c05586c724860164908857304c2284c6dc8a0514da11e4048838084c31a4c06e834f04ca263464386251af2455c6ec91ff0c961e643da843d00ca2c1478d8b652322261c19287f5002a0d842ce85ce8157037418d889b0042182401980c10d26346c7eb81271702174c58487f5064a566402c80ab131a321c8ab843d13da098406a84790c3e222c2968dea8157182401980c10d262e043fa959900b22c2419280dd13b6284c6ae947d11161e645c184791bda02ac3038a46829f077c08d814e81bb03741328873113641bc325840e861f376474840dd872a0c3c36e80c10d260994439806d10e203741ff83cb084d0e5618786dd01821a4c13288730ea60e541e5c64b0e690e56060869310e6109a187c26514960e543a9874b0dba0304132860900da368402c83570796359418783f71476280c633844316ba37cc78d44439476282c4ef8a0913ca1a4c3258b091702110c19287f508f220ac1dc852b1a0d0f2e093831a872b309418dc26527190c3e577928f15d50996304831b10e60994036889b0c120c3c09193711a7203761e580dd15de2b9c242915881bb1a4c06e86790729099644d806d04ca34e4439850684cb21cc304889b061e00cc06086930a4a498c32380210d060994595430f80da32c42bb42659a321154504893304ca193c4008b7f04322c22132cd6515c63884579426384c6099418783110bbd191e68c8a0318ce282c4ef83d3064a29a42218b970e3e12242438d5d21061fac41587b320b9189601580270c3d174e577921316b916fe7298af681af21cc06b45298162060c0b04397a90a36b448d4381948e02aa18dc03301810af644b8030820b228c4538983122a173c61d88268063226c08282bd26e2041403682bd19622cbc0188b7b006603042f5831b173e2d1419d8ba70dde25c443642bd806215dc08242bb93123ab444f427384b62242037c06f03b504165b58f970063))) (q (q (ReplayFast.packedGroup 6 0x21541c686290b1609ba176c2ed15e115de2c185770b9a2dba323c17b191a0e6a30ec2250706252a2e6c0c117260f9c1e883e916162ce4578834f12e517263778e391555160e59180c107ba2e4a1b7c71706de21e20d7c7550466095c79081ae82cf03045c98167014a2c2a0b3c0c117262df432686550b0619445b78af10fae059a2c1c0c117262df4326865116de2d7c953860482cf059c5af444d84da24ea176c0c1172619545be42798eaa11320f4c7551da106ae1ab830d0622180421980cb0781058e30e843f01822e4c1ee864713fa22dc255833d13e633441b981870b9a3c7425491511a4a251c52484151aee07a40d580b105da160c0b188e911d623ec1fd870b043e17243f982788b9b2e4420480c117260f742e64647818235bc5c9463f80d624222e6c5cd10cd18762048d4a8ba7247419345cd969a27cc0358c148b571d3439c457f8182219c5c9457781823a645c9457581822e4c43392ab07ba0fa459c8b2315e20d5c4b987a28ae71954578452f86ba40b2296c7950f224b8c2de91da8a071c1482844e383ee2bfa241c1cf205503b60bd86290c5a13dc0768078873705ec33240bf8d5a02fc0ff8cc882571bbc66d82fd18ad046634b812a81f30af459e80f910e6226c1cd40f98a06120c08c8ae70b9a013447e40bf8d5a02fc44080f8890701b415e889b10e6229462880171631046624184e30a0614e429681190eae25ac452452d8a0614e459d80f509c61d645e08b41167a05ec3778a650c5e1a3c2ba84d91a2a2d12271c06d09c621c2283c6ef0fea285450b8e01121627944ef871904f6337c41584d9008e3912281cb35006a0af2272c4e509be333454b939b01b1138e1fe8483872e2c6223ec35b0c5a18a407480f309fa1c1441943af867e0d04499917d12b60ebc1bc444389fa373a095c99d141204aa213cc4d0bed0ffe4fe88b713e22f7424181ad09550fd61aa81e722210c861f3824b10ce2f7c8fb42ff88b2561a161c6990d2e37cc3fa8a151426285c4f28c87128e25744ef8c53203a408c1038a07122225d4450867106963154aa9855510ea167c4114257947e4d1a04ec2c304ae02745cb8f2907b2219c4f98cd1199a08643478a5108aa1ee41b8909f06f20cfc1a0871901aa063c54784d90c662dca12bc09d0d1e2e5c10c83d904d20d8c12b90a314120c8466889f310f23cdc17f432184320f6484f910b1af60bfe5d28895174d095e5cb843d08aa2e9c44a8ba52216243c789409d972e08641ec826914a22e8c192809d05fe15fc1cb8ba510ce27cc4fc89fd199a334464788b71c7643e413d8257032201944b4832122163d4c42686f30a5e1c44273432184d20f6410c857f10ce27cc66889fd116e333471d89f9191e43e412b91930f32355c5d342ff97460c945cb826904320f6434783f505fe24d44ef8c8f105638147bd87990f5a161c3d88ba7110a207c21e95550ff612240c58f3485ff0fd404e8ba3064a2e5c10c83d90d1e0bfc416832113ba13647008717109a1c441ba92db16e50bfe10c83d904d21a3c3cc87ad0b0e1ec45d382ff13ba242c87c8885087a095e51b825685ff0c9410c83d904d21a3c4158e050b0e1ec417f425794a255541bc8a5b030e095c481835485ff1e64442881f087a0bfcaaa83790ff612247d343f587b2255465e886705870e5c5d2409d872e0cec1c783d906c61a3c5d1826914a22e9477689f313f2333466889df1e4a0b0c5cb821923260f849058ba7087a027469b8e04813b063c2bf8065040e268c3508ddd0c3a0272161c36317462e941c782691dda27f445b868f07fe0fd416143ff86c62e8c1c782691dda27e44ef832507fe521441543ff86c62e8c1c782691dda27e44ef83ff290a35721ffc81d14650fd621e84551fa22e9a1cbc01705790e563a684fb0bc60c6c2a2823100990c8e64580f315b10c6e3a684fb0bc64a9c3028f18861f03c451f8c3685134b747e88e5d26b909962a486910cd5090e4f88bdd18ce27cc70d8243017504f65369376814708c47d14049856a39441578df8802f028c0248017172e294409e8b3d1136211c5d180d50f5a418c4bd91c4827b012400b8b9704ca4dc409e4265802e012414480a30646030413280592ae2198c5098c2e84cb028c02482890646030400b8a51172e1154036887308120d5c759826511360fd45d187ad17ae32742078a09140619ec2f889932132319c4ad8479090e29b444483bb015a1fec08088d10576192425e88a284cb012400b8b97027b29a448b40179136005c02480a310e604f4452923504ca1a8c187413d8512005c0fb80590092028c1b1806d10e604f442c85fd02f63b6415a9489279a357a09ec0a30512005c0fb805910e60124207831b072e04f218dc0a30092005c0fb8059051201b41ab8eb31fca37b418d8873081e0e5409ed06f0ec63094329813c863721cc207817708360c6a1cac35706c621cc63b860108360e5431680e901da398c24b801503c6269a1cbcded00da3f941ab8eb308aa0d8c43986c5063618041ca862d0c5237d40768e6309ee11e424b80790cf6005439e82ad0f3225421cac68f254e346465190c08637054c0bb80c50182305c2f8868f1d5e346200bc04908aa01b4439889b06364dc469c88a5027a121461e888b0fea296400b840e8637028c44d828900921154439906f081e) (ReplayFast.packedGroup 6 0x2d5a2e8cd0d0a3115262a885491151173671580ec8b7b1c4477a457fa3221e543c88e730b7a2a922bbc3dd223915d6229837287c3086488583e106e2063404d4537869e0ef457080108a3318c454884fd0e5e06ea275c7091b91137645e83410be9133e2c28a6e8973094c0f7800b1a55129e1a7800f176a397a160c47f118e129c473828705823efa248c3ef069e003c5da8e2e822f1d3442440bb995a0d0c05d8007022d113668687272aa1112642c86c109fa23721ffc70510a628fc31a83ef0a6d0e3607a9386864f1c0c6c242fd8682229a178c49123cd0bb65ed888125cd0b6e3e485d1045a06ec27e8a24842f394462e81cb032e006a107c2ad0d79064e106822f0e2e1af48e841678fda33a2060c4891ed5011e0608b931d32011a0b1d19909fa1cdc11683830a31051e1f78bc282632a4c3a240ff80ea03cc31990910a0102be4f88bdd1a5a0cec4fe88b713e6334466684ab06e60ffc09480af03b6137447a40a186a604c2023c66516de03045c98a49171a011c59c83d101fe2e4444c8b951cfe15fc4f989f113fa32f46438c67116e021c693888b16462e3c3f680a10d1e1ad4953887b19221f1c21e8b4d06a20ab419a8e730f261c1c4cf40a1814222645ca85e30ae61bac0ea84ab088a2d340c98ed6826b4a9c07640ff81822e4c59c83d11cfe332a023cb8d16de0e3c1788b91008e2e2c37780ff019604d435b816301822e4c5c58b8f0f360bbc3f78b4d129a22145918211087a0f746b78147199e4d6455a833f16fa1b4462b4135864e2e52065cb8b171a2e4448f8b8d17222e2c07f8135254e0c2407688850e12058c5a6894d25ba11a415a919d09ee2fd429685bd0c66082c52188171b1208fc065844882c703045c9847f02c504d603b807309c22e5410782850376119c36e40ff97162e4407f81350fa2247a09ac0ff17162e4448f92a70f3203045c987cf17b61fd4076813518c62c2a076c17b15ba03b209ac0c1172604d43198bd309b22c8c7969228826b20540d080f718da1b7207fc79901822e4c5c880a1171e1f8424c87ef0d6e0c2407f87e5071a395427b86290c66318c0bd8b0b04b641b40f183f3026a0ef207fc0c117260b9c16d82e501fe2d346a5816382c6173466540ff81822e4c219821708f22c8c1ee8cca808f2e340608b9305e22e445b780ff0f32011c3ef87cd172a000c5c7404796de0bc45c880ff0f3213ec5c692a70c0a3e74585817b008e059c591828305d9059e0608b931ade27e44ef87f51ab9011e19280c117260f9c106822d0e562c8c2678d6f008e26ba07fc4fb01822e4c07f92a70c0a3e743198b0b10b205ec06a83e70e6e08341168b231ade188c4f982fd172903fe27d8b8d01822e4c0518b0b07ce03fc226873710a6216c3828703111e2a040b38010889b03045c9820d045608d40bd8b231e7a40046b78b9501aa27cc17ec455155903fe0518b0b09f61f6c7d180ff10b208d45c78f3d164643a45ca40a38eaa028a178cb8d16de0bc45c5874d09f63fc45c785e30a7614242bb80c11726219c4fc8c0d1a990bc65b78899172a15dc0608b9310360e3c5c6852514921bbc43389f313f227c44fe8c87181a319c45b832705fa21e46e087b90f6e1a3c456861103160bfc1788e390912352c23f8869010a259c4918bb9089a08641358b230ee615cc4438a6c889b33446438ccd09761c6427380090016233c25c42fd81822dbc44c8b9517262e3437783270aee219c4f98ccd071e1494524843d088a116422b8455169a2c8c2268dab0f321edc103806512d20bf438c84e70012002c46a84b885fb0d5c8508af10ed203045c98899172a15dc43389fd116e27c463389f9181a277c4f986ef149208341c2956107162c2c02680f709d638742848cdd0e8a0bf471c826b13ae122468744eb89da13dc81c8678864f03045c9857710ce27cc6438ccd0e1a29245c7891b1b2a34c41368942814302845c6416781d2023420340a18cca1b7c2758b7d01421acc36283270cce27c46338ecd1c6e394c6758b4d1d5a2e3c1ab816704d2111c3858b8b0e9a1f042ba470b8d8a1cf433389f118ce33ac5be8e37064e3ab40b38ecd169a1acc0508e53171e177c3f5888913f2277c4f98cd1190e3334332857714921e9c1df875d13ae2dbc22c887b0d1e15cc591869f843212ea2b9c17b15ba0e6a193c5771cfe1c2a0b3c7811346021449181671646199436f8b0b01822e4c5be83ed109615ca0b3cb0b0cca1b7c39e857701822e4c40d8b7d0d8a11543268b6f064e2e2c0b3827913e22e3c6338e52864f219c6e089f313fa321c3d388b7077e1a7c19382fe8ccb03043328b928e7b2e5444c86de8b9b1734591473587de328474d91168e23424407446df81822e4c2bb886717221b144f88c671faa22222bac6df1091032e1ab8aa5019610ea050c575012e0282385c0c1198a2e4a2bac4790d8a03045c98e270aea3cec58545758d8a32a42ba46dd9646058c5a641d388aa074c19d92708d671fb436280c11726222450a8cbd0aee219a2fac5f512bd19fe03b8075254e1bac2c4902f233a05ea33cc2711e1919de23c903e8abb06f417d8f6a828f2e3c0608b9317161bc43cd916f10ce3ebc6aa84d913e2051c7498b6e80fb0acc156807d002a15749488a1e8ccf15dc2bf466596be19445be46578f6e0a1a2c1c6b500ee)) (q (ReplayFast.packedGroup 6 0xd4411d862e8063066c0368eb3086204dc3f680bf00221e640e290fd17b6068c018868f20c636bc54e8c88834702fc0cd806d1d6610c40e290fd06a204dc3f680d51572189c76981a2838b18a43cc806d1d660d4427a81c517b63a2431680d515720d44018806d1fca04dc3f6801101f2068c60386c5047d07160cd8431017e07120cdc06d026e02fc133819b0f0610dc17385f90c5213c4704419b80da02fc09b82671d66066c18c862f09e2081403c431980da02fc09b826703363acc1a8823b81aa2ae40368eb3026e1fb424681a380220af41a881a3125e319c445801718e1068e036889706a2004407c823b28360f140d1423b80da225c15e83510672004407c92050476068e44d949524c5066e03680bf026e099c38390050342068c0cd84370f160abc44d95ac855f170c2db86ea84cf07fc3c490ae840b216c0ff84c729b5071603990fd011d05ae2cc8bf6826f07140b581ff10b602fc2ef82ad02f604dc3c78bc50ac22a5403c413782d607fc09b84c5017e177c0bd82050c5104de0e2878502d607fc42d8f1509ae13b444b889b026d08fe8e2926282d701b405f85df038a0ab40bd8eb319da33f40b58435040a0e6c31480ed236a225c1574205838a0ab4953416b838a01b405f85df02f63acc156816b018a01e4846806d017e177c6768eb30393031460b41c5817e177c03681c50392216c68e81fe83933acc0bb843a838b02fc2ef806d038a072475980c5087507260e480bf0bbe05ec42d81ff0f2e131c31441c9838a02fc00880f90d1e43f4102807903920b9c5ed84330062216c1a88797090a08fa0e4c5df19ea1e448cc92dd10b61c1c0628e62838b07240e282058b3216343c941c5817e072487e81c4839302fc2ef894a838b02fc2ef817b00da01e40e290af12720cd4546862e838b02fc03c842510b61c0474380c2817f004403680bf085a10bc0e48eb3038a05dc0628ced02d61dac60b820517b61afc4f78534840b00444f78011017e10bc036842d1d6607140bd8177018a05ac0e4876b19da33f421182050f264abc03c82e50716030a102c56d1e7e163431841c5817e10bc0368fe50bfa10b47598709039200443b589ef218502fe03680bf040a07147f28709056a31b41338df909d64f9c86882af112a205a133c1c5017e0ad4384801f002227bc861876b105e4b8a11cc2b50bf216b20e2c89700da08e4759842b0e0e05ec23c80110062099c3cb87950fda1dac3cc882f012a07140e88c890d1e18a427684f12625099e018806d04723acc10280bf08f2131c18c868f047f151c02380171642182c36391471b7108e644b806d02f6188410280c3818600c2102c0bf112e01b423c8011040a21640bd8c2318da10f48cc84631f721fb4996876b038a222c5098c87047216b48ce85890dd508e66728030840b01b41a88eb300223f94a0c8d6114f6034c0e682050ed608e41568421145d08e68698793255e4662102c78d21a646642c6858b0c6102fe0088d9f093e02fc18590d32332158c95040bf80da17f47f280bf00621a8c345856b0c42030e00b82668023004406182050d4637d2102c0c300220d5c44b823907e20fdc11f8c95040a430495f8be6840b030c44b8357002201b42fe885f04720fdc1f8823f192a45841e0820502ee132c317423f84720fc406183f70022367c24a8015047e3f6c831423f8d46439211cc0c3112e00440368239143a21c43ab8f7884730044061835700da17f442f806d1da6147c4384049a79a0122061c0c30579033e0d593ff019e08fa0d5c7090a5d048e5368a04823f466437040c3802221cc023801701863bcc44d811f1f162cac57f83df2506307a08fc0111de601b444d85ff008e0d5c1f8853919e21044091948503564a9c624822d261a0e140b18799213a047c8c082410d8e13449d7411f823e2e120d5c35700ee124a08fc0110a720fc41ab806d19da0d645c08b8304024c249b2811e824700441ab806d0bca308c676852d1241030e0088017018621cc0238357164a2e5c44d8b9b02462c340d58c0b081d06ae008806d0f32071c93d885902f6308c27590d10356205a091cb25113601b402a897315e6194c20740c390e61c341cb826710e6030c091870d06ae0fc444d80211746106c11c8ba92776281211cc3f10e1a00441ab806d24f621640bd8c2306b216cc120852d03f211e49519489229a0e12091c70d26e2226c5b3841d081d030e386801110e60d5c036881b09c21eb4061839712f6498c29092a702463c4c82f8c6703d9048e1ab8eb30736089413940c38f5a138440d870d002221cc023860900da2e041e9839712f629442689263290a33c493d876302f614942d28a6c8023181401880350022048c58f4011802201b401986df0c0e199c1ab83f120c214dc9448c5f0185048e00b803080230fdc302803100da00cc36f8607006a2db45f18d1b0cce2c1c02383570022040408d86350e0e217c26984c90246204419a90ab0f1e2dc411c87990f8a35ec8ca8b1e824700c401a8b73160e2ddc98f83251be61fd40918a1506c22d6c4c9852b0c911c2e00b8b1e8dbf00cc3338605006200d45f18b75160e226c93f8b76835712540d546078c0e3f9a36ece8500f11ace8c187308ccf181444d86668cf3420c15d46679de600c401a931e8ccb009c01483788c0b21cc15e45f580b2) (q (ReplayFast.packedGroup 6 0x2fcc2fa4421a812074a20ed16703ed106e63e81fa883356dc0cd4411a4b207da203ceef03f9101632681fa87fb22ac8d843f78d12011a1f8c24f117500460088f0a87bf00445ff43d38022232a1e3c01110d50f1600883c6876700445614277802209da1d2c0111fd10e86008959a872f00447b0438180222fba196c0111c9d0c660088ea285cf004453a42c780220eca161c01127ad0b060088dd0857b0044a0e42b98022502a159c01128b90a9e00893f885470044ab742758022525a133c0111f29098600893e8847f004476d423b8022327a11cc0110809085e0088406840b004444e41fd80222c520fdc01114b907de0088baa83e700445a141ed80222eba0e9c011176507260088b68838b00445c341c180222de20dbc011165906d60088afa83470044431419f80221d9a0cdc0111749062e008875e82fb00445ce417980221d820acca410c9a29120a5c66b0cde06dc930414582f602341cd85950c5d04de3ad8c1a825b0044aad412980224aec6c88b4281fb004482040f998a6316a06ec0112b95032e789886713e627143bc8b111732442c59440c780222ecc5d592d71739030e00893f0816f1c0c264873681231364560407d8f2201f43c7406d856612541964059a04e2bf202ac01114ba2d5c5d5815f02b2152201fc01120fd00d60ea814a806701ac7824021926e2d9a00bc0551fed004615e8035002e00441cb8b1f057a00d4439806d1136314498f4011802e0af401a8b071482004402c8b6d11362ddc0198b73008e2f8c68d80ca802f226c010803f0122004400b8ef319ee03e40369495238202da00bc021007e024400b40b7857a0044ab1887300b229145908aef0742198c4da812919ad024615e887300da3144207403f80420044036803f1962314404885fd20c61a8c75d8ed28123004402c82bd10e601b4010803f18a21114658906f0836194c033897301ea21741a7862d0d1e4f4201fc01700420af4008805900da3bcca4a80f919ee41dc8e0803f008e36e450a8a13127e198c6018ae4807f004483186a31da606d413a93a680430af4008805900da008404881f7007e55e42718a5716521c0405b85fd20c61a8c13a835b10be07f406340b79462004402c82bd008e182c3638f8b01862c9a01fc091004200fc06e80b70c79037629c8d8e816f14e40088059057a111423f806d064a02dc6788d6d008e1b1c2f88db9143622dc25483e514522bd4065c7f501870b0cacc40b78a72004402c82bd088a11fc07c8e19068630d487f409181220044abc80b7072e2bfa05bc01100b20af41c08b208123004402c82bd088a11fc010853916122e14577832507ca2e0425480558fea0a9a010c02100aa004402c80c30579008602a803f00222c4c01080b7208655e202ac03f00da0f0ca26403f857a21cc008803f00aa024406583d3079a0f9407c8067069e0a0c85080f51d1a0b8c0cf8632819735941f28b12812300fc0088059057a21cc036809110e211fc065888d0d8a05e420d40cb857a00fc008805901862c4c5cd8ba31e4e1df43778a591aca111423f8055142a284c50d893f13ca321c4a388b7239634c4a0691e3201a12ac41a80cb0b0e1a3c0eb80530ae6232448c81e510120a8c3a084190a26281a061c44508fe0f4c2e58325172e12a438f82a68123004402c82bd0186111404840c380aa0fc41fe803f162602de0088059057a111452c80f919ee2e1433e893d127e321c4a38955142a478c8068a27095638dc6dc858703160b02048c01100aa0fc467b80f907fa00fc02c82bd04c202445718b0d2172401c81840918b96477c579867312a9015601f8017857a21cc00b9262807f0af437180170bfe00fa018c1fb0571004644d80b701221c34018806d290a004415e8897002e0b1c20787ff00a902fe0be82a0802300c4a4280b70122004407c80fd057902de04880311742226c5d1879b1c1a1c3400880f9057a225c00b8a2324c612146338351011207b45874091857a004407c8485012228545098a1b1266321c45b80b7018602fc096833b1a320f1462c81d30d1e0372096c03111364a0a05fc01101f212140488a15016e030c01881c71136521405f40c3806200d45ba879d025902de00880f9090a02445098c87142a279401a8031016e030c0198b6f14822dd45b98b6d278221dc43c8dd71cae04ec34c8457068e1522061c031002203e424280911426321c5ea8a1513ca01b40618c81164a32c49db40c3802203e42428091142600c46438bd5016e28544f2889b017e529c644868f028902fe4f2893f002203e4242803100da14e462886e30cea377c92040b78062226ca4240918062226c73b4049867629ca018c01101f20af401a803100662dcc0248b0717c612141e68c1d142a24fc4f283a50259012602480910e020af401a80311bde1c2a024c2bd006a00c45b982bd006a225c0189014804b0cec1e28c1d097e0ca46c18a15142600940f9893312ba19b433580b70366130445388e90a5215d40b04031817e00c40bd8c5d0bfa39440cb801b038208e410b88970dd601248cc85930b124672024cc5d1ca2065c0244031817e01b47f2819b006218840628137112e4a9c21280c2826f01b47f2819b006207248574031833602fc0368eb30e0e10c40188795098e04dc87e8fd8826f066c0368eb308621c1c0188795098e) (ReplayFast.packedGroup 6 0xd44217816f02ee05d4382822d06a620e410182a9271e0e140a180790baa16dc375429f83e607ec14f42e986a20b0c0f981fb086601ec21c89ef0a2605dc14fc4b3006e0a7a0a5c79900c2040c08681d3094a3d941a8826b029610cc03d843913de144c15ec16f02ee01e42af85e109e6166a0a5c79900c2040c08682990206074c16181f700aa07040f981fb029509ae3cc8061020604340e984a51eca0d4416181f700aa07040f981fb05aa08d417482990297066c00886f7272a43cc5588345068e28545098459131e2714430861f0efe25d4450854d225504362d9894c8207018402a81c103e607dc0fd87990bd6052c0e9832b0d1607b4161903f142a263c08181b7129a1a3c35e86bb046a441406a861f09b21cdc51f80c2820740fc50d88b70bd6284c37f8a15127e24cc3cf87a106760af48db8d2d12be3ccc7b180270dc60a1c1ba88a111ea135c135810d020631ea195c14b1132074a16ac2d5065639ca23dc1c907eb192c0e2414b802201540e086930bd6018420481f703361eac0f981fb05862ac4445845914262184472814a8737192c0e443898c9e06d214fd39503350a462668ff2843f1b142ff418194b62142030c1f30bea0f1402a81c103ee066c37b847b0d9243ca02ac06100aa1d643cc818106720f1410f8235045a4a9c1ad839a843f1134133919908c2118c35a84fd1dba20f446e418183ee066c37b80610f3207cc3ac80551132074c3d487ab0e3607240fd821f0bea111423d829f0e9e2b5c11984f513761ce40da804f02520604056838904820a44197807902fe07144308a771be10e2623d86f71c3624f44a08947181a105c20a876f053a1d24287850b0d850a7e0f9847b033607f41e682e7049624f460889472901087e0cd81f3089a07f41e6824b033607cc0fb82c3002230420c0c47b03ca093c14f808d082a0e244a483c3127e386a030c1f70eb2015444c81d3036e0b041ef81f306761eac38681fb090a03244238aa7059a079c49f819b00c230040c3821f11f629f202ac75903ee1e6425281ed03a61adc161903f142a24cc0e184fd03761d643cc84a503a61adc0fb81ed058640fc50a893303e624fc0e184fd143622dc5098947142e52143cf87a10e1a1c6c0e481b707be46dc69680551332035444281b703f610f496e84ab09520acc1bc832503020fd202ac1f70f321adc3d0859502f622140f281c5087a4b7408586c7095612a451b82b310422a0c02a850d0b5d070e319862901aa21645668737110a06dc1ef81c28ec3071432981c88ebf382c1fb475d8d8e071238dc1f30e361d667b288990d151c6e0fb87990636066c25281ed0dee074c3f78f3d10b213ec0f6819b1cda1cdc0fe820d0e351d5e21f85f48ea7166430247518e9e1ce23a5c32f18711cf621e843f1fde06da126c6f71a82395c478824d09711ce63828e16817f0bdc05f44f58e0613d4398472f99fe0712226c74f08991cae21e8455110a074a393c96521e511361198d03089a1ce2391c233159a1b04ab09317001d1c460bd92e5003e07e411382170b61110e22184908e1700441d046e38f421e7c10346e180220e5a36fc5470c091b664ad876c8daf434c63580308dab024c018807a8da711948d28ca11d360e1c1c583ed13951b261638a148d87229c49546ad8c5a165435786ad0c511abe3029507008d1ab67a68e0b27a617fa355c1b703e60f7c6c946a986ae119485046a78bee0d52352c95d0d4a154433546a592ba257c7e48349140d1a8e07e868d828e51c2345c1f703da1e6c0be468997061e6c5bf4687918a2dda2d8c359019a0ef2252c1f70f3a07b21cac6f7146e200a18dc31b03ba16c218dc39506361f5c25245498d26365a0a5c95d0dfe279c1a3854902951a1639887370eaa2802211c36307c6108c0358afc8ceb17ac8739156879b2eec0f983cd03f919ce41285811055199e0f085b50dd5198e66f8d7d1be514f62ca85a50c091396025853d211217742eb823d25ba134a015c02b09c9018e02f806280030cfc000414b909e052a32fc707207118f62dd8bd082bb075c0ae462780ee2a2203ec4eb00f90996566826480071e740014621959a2a421aec70306b905ce03981728c17197c36c46078cbe1b0a00dc65f0035007632f801c8adb197c2b645718cbe15c2023c68b008d181634280468bff1a1c023417782ee011a2fec6ab008d1796357804682df05bc023417582ea011a2e5c6ad008d157e2af80468b871b5c02345b78daa011a2dac6a9008d16ce35380468b5b1a9402345a58d46011a2b4c569008d156e2ad80468ad715ac02345638ac6011a2cccfbb008d16562fe804680c7016c03142cb890a0b2a000c001153d164e62188fe84231fc4108415d8d9205722c6c313182516261ed8ffc8aeb0f7471d45399842070228cc72303a505660ac81fa84cb1b0428c40d98bd60992013c02701b114de077895680731d3401c404181de010229ac3ef109514be42c90ea805300a454d452b80562a3a294c0290f0d148603b868c894f4dbc0e243ff87de129a1aed12f07fd09ce1ae82728a3f11b44fb45138e0a2102271c3ed13c5135e01489fa89a70d5c55244cb81263c5a263c7050b6913062c58f5c89271c145f541af87f206ba246c99502f910de824819a88633ad40f9442d8f9a1b4a215c70512410a06140819a8847)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e405981d105d61fac4c7896310c213a434e861e83a3444c367847481f307140cd86f703f6379450a8a1313ca321c67f81c90636070416391ff06960d2407c41cf98a622820c0c1c503a607ec3cc81cf063607042f481d10bea0e8423f81810d3a4e5428a886106960d2445041d18e9e071401c82c11a8e181439c85230199073e0e281d3039214440c085f50e9e07140e98739039e0b040e884f50a4607046a3860483a307140668d47027e07020e7c74f0e7242cc5698fef0e06070421e8d47019906063a78de5142a284c4f2806b198606dc12090b3235e341439c86b0827f419407e40cd82ee17fa05bc5f50dee07ec3a09435137230344f284870912271450b911321020bac44f86050bfe07044898547032e1dfc15081e502ee157c7b783268063299407e402f91323d940fb87991132074c3d487ab006e004401780cd016d00be3cc81f71132074c3d487ab002221640cd86f7005e1ccc3a681c90062165408bc1c5210235f467f4031839216740fd81c1053e0baa017c1f71132074c3d587a9012e00442f3819b006200bc0bd859903821a4c0e282bd07422f943639081036e10f450990d312ba368a017c20d0dee07ec0f28227045a07f40db82c107b200bc08b81c1063616540e481c505160f2a08bc59d0dee07ec175893313ca0de43a080270a2a071205bc03710ba21540cd81f7016e1b1400a81d1039e46141e040b7806e00440fb885d10aa066c37b803b03f61e6444c81d30f561ea40668015103204fc08b88430e9a1d3c0e481fd066217d40c081b7005e02dc9b2843b078205d412088af0795060642e885510b227840c080b7806202dc1018201074d080e42e885520da1baa0c0c1b5039201ec0b186590381045e0e9885d10aa21640fb86f70e6600c408b85f50daa4d9417181810655045e42c8de50662284c0e4806b0bc6045c0db413f90b211e418c888b0bea284c198806b039206dc2f1874d022f340c97d9144819b066c37b80cd092a0c1418985f5066207242f18116819b22640e9819b0dee07ec066837d0391033642e885510b2178c3a6873109920c34424830106060f041dc80cd040604fc5f4430d90ba2154186831107820ee40668203027e03221bec1c519fe30344f28a172102444c2ca82eb03810cc61988de4853f279414f4331942a2794397432b812a11c423b83570632461a0c0c37d077500ee44c803a829717ac23f88931426257406c86a48077074c7b2868f006e0044373803b0302052c2d241818dce00ec0e481fb03ee06042ce81d30f561ea40cd81c105d62794008829f9a02071201dc1f703361bdc00881d30f521eac7b281810bb61674347803703f61e6418d874d03820e841758357131e0a7c2d68103007606dc1608397156211e42448e650656121c7b588c307110cae2ce809703f61e640fe802f088e3dac3f588490bd221842e080df136214ea01dc68f046a118401d9105038a136406a85e90c3d0a7e34783a103821d342ce8097053e17ac494832b00720cc442485c10a8614ec02684f906eb0fbc908432b83a656640db82c11a320d0419f83971562282c3668487139202fc1d985510efd0bae5048a150e4d052e0a581c4854b0044916429f80ee01cc3034181830209ac44c81d3038a07043478037071e07dc14f85ad02060a9468c887b192206dc21e91a90bea08d418c9105070a40ec86042a5806e07dc0e9829f06561b3c3688a09131e1c2c2f481fb0f320d5c18c90c102ea005417582a50fd6134c43082e3233206dc06f861f0c9613642d581c88657074c92185f506ae0c648608175002a0a94269843d0dc10a7e2f481fb0d8e490c2fa8319057a06dc14f843d08b221841958a1312ba47e4336432b9d5a2aca14fc6c717ca0a7c43d42bd8d8e115468c8be5053f1b64501426b91323d92101c42b098e085a0c0c68f006e169435b8f650636074c0e28011029703f40a382c117c9040e2d685b500f103261e7854280c3192c0e04055886a21742ff40378eb207cc01b81b706760f7c08182c303ee01540e081fb0f321c3403081d30b66226439581ed290a40fc3d0879f1b0228544998f6d1ec60602030c1b7067607ec3d587a905820b34064884712663db452d80df10a100de08182c303ee018402a81c103e607ec3cc8351021a3d940e980370d1e16b42da919900f208d41c583850336004406a83c3156209ac22c884f10c20fc46c040378f320184081810d03a60b0c0fb8055038207cc0fd8037033600448798a151426279464391ff10c2395c45d40378f320184081810d03a612947b28351029600dc06a838b06a608d415e86d6829707dc3cc8061020604340e987ab094a3d941a882c3081201540e081f303f610f48cc85e104060a7c5df859b0296066c00885990abe4e545588177068a1a7421d85ff10c232bc174c91105d60a8214fc2c303ee162c279829f02ee10ac120819b002251ca14fc3510876011c1fb88590b3232bc11693da840746642f082990852052c2c5804707ee21642cc85c30b6e08b4100938e829707dc2cd819b0022151c37b841f21e500de3cc8061020604340e984a51eca0b0c0fb8055038207cc0fd814b0d3a29f41748299053e2efc0cd80110b321bdc9ca90f3006e284c25989c504061dfc2a38046853f07dc174835105860a7c1018c6b1b6a27bc657875e8407) (ReplayFast.packedGroup 6 0x5f4195834f0786023c36380fd0d6e25cc14180f50d522f3c3198a6703fa272c2fa800f20323b342cb8899142a285c13781ed197a277c1519485284d023e1e1833101ea06d41f2808f03f90cde07b85950b961194402810d054201e42c784f1266e1812047c5950b9618a480c86af008e2014047894c866316542e5862c865704a41e6832793523bfa18ac0111bc6066a189c59506223f6c02385ff0b164cda188c5950c5900865b18b61004248a2186c7e5060701e4715862d03422212180c3fb13410bae2b48604857b007c76b8c3300ea15b2152c28d051e1d6c02742a1a25e3d54046429f90b61c243839016853b158c3ca427d82de09e476b817684f315ac383878e84d709e401b425f83363aac0e2420386b6165490380cc83b355148ce80150b32170c30241cf8ad205cc8ce808081f303e40f641818d8a18120b2c78f066a158c03c414b8676257c6b9892720ae276c50989ad139220946ad8bd90e2e35443bc88072096084c2d441259b8e066a08acccd190e0dba07cc7f50335028e02587550bae3a5c7728e74813f1b1c2f88511013d0206081859900b315a42db8604807716942ca8f9c806f415479e90551f3a1d5482a9293007600dc01d800d00b200ec34792a7226a028a01dc68f03ee07b40e981c51cde1b1c2d240378786140c381905520022a04062885b10a61d542a0868f006e0034aa183bd0776097413e84791f461e642fc8e83087200ec5098e768077321c2118877165d00de3aa905509f62b1c5de885b1a1a18c4607947e802f07141f18aee801b1d540258540800f1e6401b80070d1612940e9800d03821adc4428017033652140fb86b7038a00ec79e81c91a0214446069435142e11fc50290810bea1b141ab92dd08d218142ff855b0abe05d43f38177098e005201dd0550b2a07242999080802f1e6401b80070d1612940e9800d038207dc0f6819b0d6e221421e948503fa0c940e2803b10aa21740bd8acd0b2a007c0db908106c2005c50a85c70bea279496e87111d5613f402181c90c6618f42b8403b83da07f4192819b03f63cf40e4819f1a0214440b289c1181a50d40da88b7142e121c24483e5096213fc3f581d90dc500363cc8037000e1a2c25281d303ee07b43d081c50076066c3f786f70f3e0e3c0fd8081063217d4006868f0b661b1c0a5400d801a2212040c799006e001c34584a503a607dc0f681c50076204c0cd87ef0dee1e7c1c780810b66221400685f525ba0434233839b09f217742cd85470abe02e414c86850efe216438289c9019a285c09240b986ae10ec0ba8177002a124c12f8337062900360cd87ef0dee07142f481fb1bca28545098a1713ca0b1c4e28efb13be3aac1a58349036e072400784f90bba166c6a08c5311e2151c00688ab0efe261c482829d0b9e3c8c12940818f32001c34584a503a607dc0f687a1038a17a401d819b0fde1bdc0fd86c72102315450a8a13067227944ae864b0392020444280b90bea052c1a583490d2a073c37140b9a5ba253427c85dd0b3615c400f87030a461d54372408183f61a3c35d814b1f9217d40a992dd086900ee003948503ee11ec0f6868b094a074c0cd88130076020205bc8a7130902062eb81c50bd2020434785b30db61b1c8408a15142627944ae866b0a8e495c2e240818bea1bdc2f487a103f61e64442894d25ba06dc27c94170a8e156c363908118aa284c19f834112ba271433586710efe1a5437188e51222058404082a0807707dc0cd86f7000e521423d85d7038a17a40f687a1094a074c34581fb0f3200ec6f28a1514262794163895d1df60d240db81bb09f2166c62985470ab61b1c45f403b83ee066c37b8007038a17a40f6879f0f4212940e981fb0d1e16cc36386a527c900be2d987528053067c39840278e7a33ba003c26b000e009c0e081c503360c6c0e486c5054a07da013c1c5006e09ac44c81d30c12001c36281f70f521eac0cd81fb00220c043258027039207f46a68509008a030a013c1c50336192c0e4874d0bc60e3c0fd80f9004e1424327802e804f17d41348e53142a192c0e48a13190e47fc49985e918aa1ea43d5838f03f614ec2a184f9009a049c017851506ea06dc16083d9067e009c1a0802906f100be7298a13190e47fc43088df142a264c2f48c550c9250d405c84890229001e0fb8799006e00ec017826b1132074c3d487ab03360e3c008818101f217d41ab80b7000e070205bc5f5038a0c6c0e48511286a02dc23c80fd0c5218b41ad84fd01e64efc0744007838a074c3d487ab03361bdc0fd8301000e074667f81c8800f074c0fe80f90bea07143d487ab0e1a066c37b81fb0f3214942f1874d03a2142428a85170a760bac26c84ef131e0b1c10190f31426321c8ff8a7d11b6001c4538341015a06dc3828c64800f17a40f28007067e0334349923e840717d40e987a90f5607ec243848912ca1fac501886118ce0a7c84081e5019907460fd819b03a61eac3d481c506021bdc6618249048a074417582c7286a122410182bc83a307ec0e987ab0f520c0466182450bd21b3c0e88c5501720af4a1a4301981a279450b911305d50af624484870bd2074c3d586f703f60a7c43088d50fd6228422a91130d9e153450984130c2e249214fc48903a61a7422c91ff17ca0e5c50586cf1392181405f8bec840717a43d487ab0012)) (q (ReplayFast.packedGroup 6 0x69e2ca901b0c0905b635b80ff21220a145ed92dd02a205b43638a6d02f603a44cc416d8d6e0a1496e84410b7a0ad42c18fe4823b31c408e41518ac60c4406dd19d01d1029e02786b7014e00f41ef80db015e078c096ccb904bd036e1ef84410ca204b45b3848519962d8a057c62908fa13f439492e0814f00f41ef886713e2319c35b825f0b2a18a480c86050d8a0eaa027c89901fa00f41ef804f03e60b0c0f681c5036e0cec0da86b7235624f449f8cd1142a40fc6dc81f70b2a266406a80730eae0dca028d2dd03fe0c348638884809f03f401e83df00a2013c79e84fb04d61f243118400809f00f49f789f1009e27f445b8bdd18ce27cc6688ccd00a203f41ef86b7014e41dc67b82db0732391c95882651b722c8459b8b4b0aea207c21f80db015d029e039862d1dea05ec3638a6c80e73f6c03981a108ce36242e64073850a31b403985cc809f319c02880fd0d6e00f42ca8629133213b47ed80470bfe15a436285c3002a3b0c02781ff18d5014601e805127de27c4633825e80a31adc2ca862913323f6c14b404f8d6e0c4c96e403f817e30c201ec03d001e1afc01f81a7054203d412e8465087a013c77f832702da029c32386331dea305c42a885d1132014480c81bf05060fbc0fc933d02a20ee40ea847912b20cda0dfccf7037e1e3c3f695ad055e391c0ea8958837f1b1c7658866834f06fc1a7803d001e1afc236846b01fa13dc16882d7034e191c31988591d6622643e7837f0b62080429642ed95de456c57442659b722bba0dfc1bf007a119467b846d08d600fc027826501fa0b44154c441197236e2132c00f0d7e11942ca85630d5e05b20f1c5950d5906fe01e80fd034f003c35f846d08d613dc16885dd0c8e165400f88810b3615c42dd809503c639520b6c6bf062100f635b81bf02da00f407a838b041a0e340d38265007e013c53288850c663bd42ca87990f861364154416d8d6e069c14280f7110a1f0c3cc8fd1037e00fc02789990c6615cc77a859505da05b426c8bd3041a0aa638e8b9b161a302c5cb41a7837e0dbc0d3416d90ba05ec0b692e6852f011c7a685fe834f1adc1be85730c5a18cc76f84f71132354a00dc2a9034e01ec00d425f852e097a1becacd1e790dbe0278023007d0ce6427866e837f1adc0df4337866e2e0c5c291dd16950cde3638db91d9a53e48af8b548657007c85a801d01263a0c03d41bf910a06fc07e80a781ea3bfc053863285b719f45aa42978d8e0eaa12fcb83166e2e14242903e837f3dd4132403f807e06fc12f8465110609744408297001e220c15084f708ca2204236846b069e226416882d70c662164297837f0b623e0c29642a181ea37a214bc2a7050603d43198c1720324cf212fc1bf007e097c35b8899110a0a140f6857320221e6407b8bd30b2a07f40e28c0b0335097e01f8bcf036a06fc1a781c9113207b435b828501ee0e2c1c381c5041a0fb40fe89b3120e18b463385951be6066a0dfc6b7007e06fc07a86a9179e051c2fa800f02fa37a444c825e837f001c01f81b5113207b40df800f08d611b414b84f705a218cc0e2859506fe0cc40fe948509a10a5e01f81b5113206fc12e817d08ca17d412fc1c9038a52146f28a1513ca0c5212ec00f08ca2b343ee84fd0892154c31841bf84ba0e940be948503da001c0fb825f0bea11fc6f28089037d097e0be948503ee07b48dd825f03fa509c044828d93b611e44e28e412349097e1a783ed227a558411283870542265c36a801d066d0976a4281ed000e2b347f78f3d03fa07246ae89dd121626cc10686210a3e3434645819f202506fe50a81fd1c023734ab040a789920dea01fc04f014e05f444c81ed0d6e0b0c01f80f51dfe0c9c319885d0b2a07f40e284d91b720c9450a8a1b1c0222dc254843d110a2b7c6e2403f807e0b0c35b81f3036a0a9c2b981bf08ca11ac23683c50bea0b4452f85951eb246aa0dfc01f225e0a1407b838b02db0e1c112823882173acc53d838a807f07dc053817d03e6013c242889903da521481f816d011228545098a1b03fa24fc4c989c518620c9c35b82990a8e07cc24281b5038a46ac085884f078a0d1c1a283a308ca434c17a8153007e1b1436385950c0900fe0e2810b03f6192401f851b117a075c0df41bba452066a053c6c1014e3f4416d8647001d029e0fb80a703da2b340f98485207e28544f28f3d0317097c0e440a78fa61b0456681bb04ca1744442807500ee0e0c76e409987d22baa047c293051a1d6c04c404f86de01dc047832b069e0f0c35b833908ca013c14180f5028e25cc77f820d014e3bd460b863310aa16541dc84d90b16165c99e84791e260e4c38c92751359013e19c86b7011e0adc30e836f00ea01dc1e1832b011e0adc19882d106722264817804f03160a5c149825d1d710ce635b836f011e0cac1a783c3179e0e1419c82b686df023c195834f0786003c5e78387070a03dc03c822f056d0ce61128646852f013c0c5829686632154198408f8656023c22181b507ca1c8c0fe408f8656023c19c81fd07ca06d414180f5179e0b8c0078e2b1bd10ce6047832b069e0f0c89e8e2b06de215419c436f87860cac047913d1c560d3c1988339867203dc1684339870e18c427b800e866305ec4d4830584b60d62047c08f03890a8e3238078839b096c15883bd051a0734182849c811f) (ReplayFast.packedGroup 6 0xcdc50a94851c0232f479b8ccf00960fcc14081cd07ba08345928a85187d01260288017088200f40bd859510aa0034024886713e2319c32a82ec80a3005c0108051088200f40bd859510aa0034363809f14da0ad450a8e01197a3cdc433827300960fcc140820d029e48941ee8015164a3484868409f8d8e2814a428f13142a333c70089e507863bbc14082b100960f743a08a43014e14242eb8d9880a3005c220817b0b2a003401e88550092219c4f88c670d8e29b442a958100930f0c1828eee802f1adc0068021061200f479e89990c5213b402480170bea09840db81c5067a10fc23f805101e603a402583f305a2096c11e82232a52214c0e64051836e03540da8fdb07b60dcc4978c671b72087c4464017807a003401080490d6e18a427689990612005c07980e905a201441428bdb0e120aac8d3852d0415014601086b70c52003479e803d009213640f18337142a380465e8d6f014d005e4cc80d5007a027c00b86c700a2128a053cb2516522a14760409f933200f47ed80d50d6e17fc36284a3002e014650a8cbd0caa35bc57240498d6e18a427684f713323cf418492dd110a012407f80f301d20144186812d00360b9417085d70b6e18143758291028605042a1896f02f1012631484ed09ee01cc7ed80508043003401e8609004207ec0f681b7038a012442c885d0b2a05ec363809f0bea0cf421f847f1d9a40cc50a8a1303fa24cc4a3825b056610540af829904160834113817d1bae381c1bb89bf07b6235c7e6409f82f6165442e885510b207140f681c9001a1adc0148a1513ca029c07e80db03fa066c0cf87f50a22027c7558c0b0e8e04040fb879904821acc1e040a78b2a07140f681c902fa066c2888662809300f401081b7001a1adc02485f5067a10fc23f80a7054e0d6c4cc847d0c5203bc07480f30e4208fc396902f04160a64155841503c63d2419b40a78bea11fc01e81b7087e0cf40e286b701fa266431480f320321abc6dc8dd714261bb41d2894717b62b6a024c6b7009207140f681c90d6e05f407e89990c5203cc26c819b0fea48ec2888799000e198c4428f0702a24b72010c00d007a0084053885910aa21742ca817b088203f405780bb142a32f479b83f304b6089c1de83b90416046c9e5830b002902be07e80a708820084006803d01b63cdc4f88c67015d036e0bd885d10aa21641f9825b044e0ee4972859114a60c8c394828e815f1654363812302f5029e010800d0d6e03f41ad899908fa18a407780e901e61ca43968721047e40bc10582d91109012605780fc804705bc6454021807a00842ca8441037e27c463380490175008607e86b7007a266431480f309b2406401086af00462f6c1428e2908de0b6405340238046285419b40239c0232f40df938880431adc07e8629203213644cc803d02aa008443f909101b50086a428023142a38049c486510041008e0119081170a0b745bf41558d6e03f4314800d203200f40d380470d8a16dc09692dd110213c40a8948522122812096c8851532134a08ec47f169502ee36384a2802f05a4590801720f62d2a027cdb919962e02011c023164101262ca817b088200a6363812280472ca48af8b2a801b2264014804f007a008c0f981ed036e0124006819b046e07f2024c0bb007a008c0db81f3067607140f6817d0092179c2ca86c70249012601e81b70052013c35b89990c5203fc06a80f309da17d414282d101d210fc16c87090d5624e4024892e817700f401181b703e60cec0e281ed058600a402783df0d6e07dca42903f1b022854499893f1a5a044405d84fb03ba322c0e140bb83ee40fc50986fd138a28540fd817d074a0224618892905ea07bc322864313ea0552011c029009e00f41ef86b7004602ec08e907719ee04b41548594825b1adc4cc80d501e6274c142411d807a0f7c07f859502f611043638cb914d903fe65f887f25c102ee02780290046049c01e83df0d6e2cac6388b2110ce27cc4f889fd128e319c45b811d224216544cc8cbf01aa03cc142843d25ba12ac33490771c462a0c20b4023807a0f7c35b802303c632e419b4023807a0f7c011812d0b29008e01e802907be1adc4cc8cbf25ba008a014c8990051012663387ed1c8d00a601481c5007a00a40db804f05860f7c0f980bb009217d421f833b03da03fc380816d10ba16540bd8db913d61b1c50982412066251c0fe8415044e36920b6c03d0d6e3f4471487c90e020d6c21f833b07be266418180d501d20aac3c887ed2886391a07fc1b70bea10fc19d81ed03f605f400280ff0bce16540bd8db913d61b1c6eb81e5142a285c25f8dc70de624cc49f89df022205548b88e7a81ff1adc4cc862901aa40641b986af24ea24ba024c1c503e600f41ef86b700923f443e480af25ba165427e8db9190a070a024c6b7212206dc19d81fb024e18240be80ff050a2f6c21e92dd02a236e43638dd7142a286c25f86f3126622dc088804906e6061c25540bb83da07dc81f8a1513ca062a053d019236a1e52014c6b7009e029c05d802919ee00f40b68595088236e450a8cbd037f19446b78b1c82db00f435b8fd120ee10f41ef899901aa3ebc89640298f921c047e880af25ba05ec97284fd044e00a205dc03d07be219c4f88bdd18ce27cc053804f024e1adc0b68cf71d86222c36281a71b721b3459b80bb1695))) (q (q (ReplayFast.packedGroup 6 0x1fc3638a151426285c50d8e0113ca25744ef88b703361bbc6598c531b8e018c0f8807307860e441c2834d041a02f438c86170cd901ce65981c50d8e17a46e381f10dde23c46298cdd06c607ec3b4887300e601c40d484890c9e06d405d81f3069a2ed405e911f050902ee0e281fb071e26940fe90cb07f2012c3738dc280e7121c18e87f9031219cc22f4071917a227c05e896100e100ae07c802980524c040608029014e01cc05d89f313f227c46068c670c9a2c841ee8ccd1116388c30a8489090a2e0419993591c72315c10c802b18c104962b1859a819b07c412940c18052029c00d800d00fe28547008cbd260211941a8864d10ce129c1e183850666064a03fc02f06a2222c23c84851d0e399c35e81248053029c039800d14822dc45b6807f163e0f7443389f313f227c46068c67145615945b980290e8100f643389f319a233343f583e118ae2b4401e8a5a805322247118641005101fe0068b6d16e2029c00d835108ca00bc03f90810d8e1bbc50a8ccf1c020f0c1f3838503262c1a05dc64d25a6219a053c0730fea524c03fc00d16e501ce0069074805f11942d9810d005e0a143c1816f21a500be23283510b66043414287d102de00bc63584a10b6e005200dc01b013e003403f8073038252141d281c5036e17d46f285e91fa501ce97f91ad20ea14943cd807301130f748a0407f8036027c0068f13290a029c0fd800703ee07b40e0817d033617d423f8de5011201fc50a8a1713ca0b1c1d6838106860d241a583fc814f003497f800d235a0034a4290751e2614943cd807307ce0fa405380bb142a285c70089e513be34bc326882309b22c245c085c7189e0cb205dd4852531029e3cd9485001a2f845a48b7302722c1c5768a1508fe012c1ff8e01286a17746b3922880e71fc44338ccf22de42f44f989f10b4615f42e789c518ce2604403833712ea102a01fc33f18ad006e04f800d003600fc0398689170901ce00d800d013e00fc003864d0d0d00fe20485251e2600fc0fd81f703da0704a42817d038a066c0db821105de17a40538a151426285c700807313be34cc4c28cba814f07dc2f481ed290a052c0cd82ef03f642045158e23113e02144348961120a01cc4dc838118ae12e484c89c680e733344af8ec109be010a01fd48500e62e0c5c28b6d16fe2e0459082ef07ba35bc01f8ccb199e2ad42f580c080e740f43268072807f27cc4fc89f1199a271429389df18ce354401f407381762dd200dc00d014e001c0fb81ed038252140be81c5033603340fe801b129a043434786c71052420200dc499003601ca066c089051a56ca039c49900e647f40a0820d044a30fc4d68c67140a4204066414188ca0d440a7407388ca0d4417280730c4d029e0a0894d021a1af4006948520ea11941a8814317061a245bf8a33166e029c1e183e7070a08bc58441438d8e333c1e183850c9a08bc0a1414fa22e01ce1c283f900e5050604f800d290a1e64789846506a241d40a08b8316fe2e045198b37014e0f0c1f383e9070a2c24577819307fe26b42ee8597065a310c7a14141a90a1e64789815108f2469414c864d08ca2dd45b88139028230c4ab0814f138d05463268f1308ca2dc409c8141295a558450a814f9c02064a0a1c8c50281006e23283510d7a16cc607801b0656039c03941418266318c5834139826628cc59a412d86a211944a6820f0afd04961ab84650da62ed414241238c02005207fc5c3002903be110882a805f16cc01785630ad64b7403c805102de31b206dc233033d00be619802e81ab1c043e481cf0b66033c0ec856325b9033e2d98884819b1b1401740bb918a2dc458f86f107ba219c6aa89f313f227c410d8213138a277c633803e815f219c1928e9f199e27e44f886cd13be319c3398f231c46215a053c6f106a211944338d5513e2083463383850cee1cd204fc09f039207140068060813f0034a384055991622040b780548137008c086403f9ab640fc3f891e1037a00fa039c8391d3642d2028c59901990126106935c80870cfc17e403d88a6026a014c52709b900862b18047003309f40ba8810801b2264006401796421b1c3b2400d801a1adc01e80210612005c42c885502f6006427d8633244e00a40ee8323237a01e497285dd03f2010c09c863d148500a601086b7003213ec319826b002e05ec42a800d061200f434182171fb636241ac81a104023f4421c82610b2a110436395808033005c0bd85950bce2164010803d009207b40db81c502fa1b1c00c80290bea0cf4092402982fa00f40db81ed0d6e00341848029142a3804028819b0cc63b1437785090482033c0d583f309ca083472540519426271450a8e0102fa07b400381f7074a52146f08c3103fa0a6412d8dcd0415006602481c5002e1654363817d007a06dc0f681fb02f607940da83db00a217d419e843f08fe3b3400c8dd7142a284c50d86f10de624cc4a388b7114e0dc420a84a9122a0c747c74051809205f40e2803d002e05ec2ca86b7004200a450a8e0100a201cc31984d909ee4b744428799037501460e28029142627140da817d03da07ec292800703ee201c0ab819a809300f400b817b0b2a2154010800d0d6e1104028804906121b1c04f84a3142a380465e88671e6e0f0c140804b039a0ac40a783dd041a4f2c2c693431a422c9204fc6c70612) (ReplayFast.packedGroup 6 0x277c19f80d91d9206641da8551014d00961ab8055019e284c64589c502de1ba40cc4023800e0d5c23280a9070a07f436b8c0b0135003e002801f003600340448357078611940548387070a0adc07886d7045a1b54128801d0135001600f801b013e003401281ed038207142f480230bea11fc039819b0fea379450a8a13142e286c49989df116e003c02481b7087e0cf40028e071df64d3c8a8815f024101263fa87010ed217d423f81fb0e1a21cc27181fd064a302c0c486732392273a007c7c90bea16cc067802f087a003c0db804904c101ce2fa847f001a07040e285e903da001c0fb9485207e284c50b89df03361bdc6ae8efb03fa06dc0d780c28047003401281c1038a17a40f681fb003e006c386809f0a4a21cc01187690f921c0406a804f025a1b1c0cd81fd036e023c3fa8df3064a302c50a8a1306c224cc4f2895d0b02314c03985cf0b3a167c40b867102a61802011c409001a00940e081c50bd207b40fd801f0036027c292800703ee5214409819b00461b1c8408c0b18aa284c50b81fd12ba27144ef80a901b23b240cc83b5036e15440fa80a786820412011c1f7001a07b4a42819b000e0d5c02a8a13142e27144ef81991aba0a640fe87550186012c70192dd019e008c21c4073930626144bb80431e4a1efa027c7010f921d546ce8288804b0034053802520ea219c4f88c67009e128c363811c804b029c00d80250f92027c00685b3019e00bc21e800f20ea01cc43389f313e233444a38c67094602bca2040499c0e1d5402440af8fea221c7c582c916a101ce0068072814f006c01287010f92007c04f8525001a0d5c06a812d011e1fb483a886713e2319c840888b08f2029c74387551b6201d41444025804a00340579073016e24c45a540b7804a003432680af96ee01ce5a4847f1d49009600f801b013e1494012907300e619345c187f1014e32e413487f10bd619341c789891c46222436588691206219c5c089f313f21bdc4f38c0d019a1d0a054c4651fdd029e0578b0880e7027c00d801f1026219c4f88c6700ab16cc5028e770d8a11e402a894d019e119c96e85dd09f2166c2af855b00a202e41048684804b00345ba813316da009458f8b7502662ddc52093c116e6219c6658ccf13f2122424386cf181a21a43a08c53008619045e3402596da2ddc2328fef10ce2c1c4fc89f1064a277c633882522be1e64086401f8036027c00f83df025206bc1e6401f80361c3404f800d00e607b40e081c5058607cc00f85f5078a00940fb80a71b7227ac6eb8a151426286c3278933127e251c45b81b51f82044405481b7087e00148a88e07082a04847e740a98bea06bc17381fc814f006c38087c9001a070404f85b3019e10f4017800f036e09841e487550e7206d49ae88330b32012c8d3819d032e05242ff8101233d00be2ee84f9024900962f481fb207e00bc50a8a13143606dc49f8f6d0dfe22dc7e08d3b022604440da88a1035e23cc6e981fc803f00340e085e903e60b0c0fd801b0812007c3e4870101aa04b46dc86c7033606dc50a8a1b097e009419486fb0df20cec49988b702221a5434891511151007e20481f3058600340e081ed03f6006c04f8873000e07dca42903f142a284c50d893f12ba271445b802f036e007c36380d90c9e06d40d781fd064a062425484af08be0b143bc877b109a153c4f581ad14fd00be81f8a1b116e17a450986ff142a24fc499833b229e34b48db8abd0dfa24a47b18111114222ac37b88f3120a00bc0ed8dfd04a9023e38087c91e561e4435e868501523f42039c00d00e641cc3268b3717021214665407396ee2cd42428ea4803f16cc1a884650136043421a8c6b216a1f7465789ef003e15bc1fb40638d96169c335402b83b62aa2014c4af141e12aa00dc09f0a4a0034014801b03f607b40e0817d038a17d42f4802b1bca28545098a1713ca277c039806303fa0c94415867303361bbc629901d11e2257c2e7834b016d018e1c781ed1bca285c4ef8a1513ca3804509817d03f61494134819b0dde32cc629806311e2257c77d83490696228445588f91302241410e8253187e0c74867407382fa0f1411d8928805f0c74240818901a100ae07c801b8052006c04f80a7001a4bfc006907500562d2c5c0847f1bca332c50a83c307ba0f9c1f483d11c0227945908b0915de2cdc66e8cb300960ffc28482410bba1f3c19684d908e613045db94a9011e09bc073402b801a106c0158a15142e38044f28cbd13be0294433864d07ba2d242b28b730a722c1c0618b1f0e861d0462983ff00c6142431d86370bba371c19683490696136445091030e3100ae3268be08053006c04f8525001a00a40fd81ed038205f40e285e9005600bc0db8073142a284c50b8a1b1c0224fc4f289df116e066c3778cdd1966314c4788509048229ac0f980c10176149c16383411146240412983250432141a060c1b702fa00341e183db07b206d40fe804b09ca08f426c84730e321c54106879903561e5442987070a6d02ee243831d031220943d8807e80e706dc00681c102fa07b400d819b03f61da4039407f8ce603ba039ca2b2102222471184ff00e626e431d8cdc80e7227c4b088690dde17a4666852712be137402184df124a1c542bd8556805f00ac0068029038207142f4817d03da07ec204801b013e0d8c1a88465005e)) (q (ReplayFast.packedGroup 6 0x84c009857706e230fc38c818d099d027643389f117ba27e460689f30dde1374712812b067620fc4af4019800a2e9c43389f118ce27e460689f314c24f845d6870f199e222c0de88c112c22e2471c886912062714840824d09b9005e00280010166005c43389f3013a02e42708b1313e218e463389f9181a103c3778e39199a33cc00c85950b4a086483340b9a69a2e8a04ec86713e6321c6668cf313fa22dc4f88c6713f23034000809d0dde38e4562881b0172321c6a28b091c6e346455587eb0ba60bfa05cccd1190e333434f409d961e027468c40198dde17c44af83410171005e00280cb016600049318efd164e005c00c8b2080d3219c4f88c6704fe081c22c905a80332c6c43389f9181a27c46338e3915fe27cc6668fc3146238dc555817f08b218447448dc108f231c4347869906ae165400c8021218201e200bc40901662c9c57f886713e633347e189fd116e27c463387a7190e28c400086092b1e558c00b847f00d222b2065c0b30002182406581c71e26219c88589f3145a2a1c58840cb838e2c9c5948aff1e06219c9ac8ccf019627cc4f88249048a333464389c518ce48a44ff8879185a222c20685a8816700145d386ef29962c5c5978a6100021824433851913e627e44f889fd199a33446478c0d18ce22dc6308ac51c7202cc06c8bb10c0633746658cb3192e333c25a81bd073e00f206cc0050ed22e9c58b94cb18c216143778e39158a2cbc304881b01b238dc5c440d98f0227443de8451063e2aa48a480cf025e09ea059c005174e333463085850dde38e45628a6127c21c3c5d68ccf1116407477c879b037a13740598f6a81ab1ecc34b8daa819f017c10a831f1e4a0de4258834103b6236407140b3800a219c4f88c67131227f445b89f312ba33446668a61019e035422991711ad60dc438c80b30306061c427833f067212ac33684b7090e1b2c32d40d5800a26245308a6f040e25b47088ab2819f001453080cf01a3063c0c88378819f0c0435040cd81d218ca013c1910e2e09b416788ac800300140138001057103060029402804f00040e0847b000a009c000817d03361bbc0e081b703a607ec2f180c105820f641ed81fd036a1d6c0258045058e04dc2a2894914121674772851d0b7219d41e98d451a322f545fc83f703ee1a6c3cc81530032259415940c18bc6009c1e18001038206dc19e836706ca17d41ec83db03fa06d43ad804b008a04dc2a280c90a3a16e426c87250a0a165c002817d03361bbc0e980dd0e32467460280811416455a013c001038211ec00280c1000205f40cd86ef038206dc0e980270c1a185c6b98a031a31009e00280c10bc600040be819b0dde07040db81d3018603340fe875b009601142a28509058211cc262867501ba009c5fc8505137201dc2cb8741260e1fb498284eb0b320082066c6ef0432318463789ad0c1e35ca060c00102fa00140db85e303a6033426c80cf018635ec0fe875b0181033e002833f0682070430b861b03a61ee4389852b08ba0de44998a091a31033600281b703361bbc0e980cd11c61c52066c005036e07040cd86ef019a0cec0f981d30f721edc06182c1019e342438c40cf800a178c0cd86ef03a607ec106821903fa1d6c025804507e60a4c09b8509048216743a289e51385033600281d30c320db41b5917d242903066b1813681771a6c1f540b788ba1a7406f8ce0815f116c10d8ec6814f35346a090f305f622f2000c0a7163e159405b8b7116e600145bd8a4110ce27cc6438cd10f4e351405d884f015e081c5b68655000229da05dc86713e2319c4fc8c0d1c7227cc4af833b068200145bd886713e6149c52089f9181a27c46338ac5190e351431c87a719a22db405c8d19148222b449d818f1ad638dc45e812a8173149c5628c871a8a1e9c035895d0d8e39f46dc82071556234445084bd037102de1ee8b1e815f11747d88dc0815305bc7448018814f4c0489f83dd013e219c4f989f913e232f46668c87181a319c6798d4529261bbc3d38e391385027e00284208137185c38a408f800a2e7c0e38bd481130bac2ff8175002901d62f58e8a80e7178c09b4055a2f2066a027cd27167501262028a44806b0b0c445402799a251644af40258a6a51c2011cb7f1e22420200fcc6717ba006c7238cad131247a4a2d839d10d2093c39f873b084e164a00dcc6717ba262488d8a20801f2dd43788b70801b05d42e185fe800b226400d809f001a007c00283c3001e00943e48701009207b40e085f5033611fc3fa888b142a285c50d893313be22dc0118261036e1d54013873926ba1cc40da823109de012c6d8863501ca0532011c7c90786008c0fe83e5064a06d441584910b8e01d435d84f9050a28945df859b087a0e0c2b084ad0c6a00d2024c00d013e006c00f800f000a009404487010f920f0c01182b7092201d435d85dd09f22efc2cd8a470ac218d41db858d19c50096006802503da07040e2800703ee52142fa85e91bca284c50b89df009206dc892819a8093008c6ae81fc804b0034044800d2402008e3aa8233258e3fba007c0050036027c00787c90e02013c09684071dde0f640db400f881200141e1801f0036027c292800d001e07ec0f681c1038a001c0fb94850bd2204c0cd8023036e0f6c1ec81b503fa012c3aa8e0325ba00946f986c71426285c62a895d138a) (ReplayFast.packedGroup 6 0x21dc3bb868f0dbd00fe00991410026001401f95a70182021c43389f313f227c46438c0d18ce01246948bd523d22aec8d6408794822db45ba8087014a030c583946f0bc61d340398045009616dc2e08e030cce1d2c03c408788aa27cc4fc89f1190e33446068c6717aa346480f8e370b0e22b40c78373067e0d04053403f8026569c002806f0026027c38687690f82073c01f87012232021c433403f90362db401f80a5018651bc0398b06810f1f040e780150b8602a44f98cbd190e01240438d1908f21a3c62e8599011100fe01f89f280df004c06881b7033607042fa80f100d6284c4a9844b067a07ec05b8a3d08fe37947ee84ab195a202c03740d1802651c400980050bc61d3406880c181820392068d1412ac600147c6806b12a6284c061847f1d9a379425486c50fda0c5c33393288027001418d801301e2066c0e482c101a2034c0e281f7000e004437b887905162822068c0f1036e07ec2d285950bea0cf423f8f4f1515004e002831b0026219c4fc8c0d01a6034406e8b2716422c747818d011651034606c80d101960474680810081bb034c18d85a50b2a03f418d88670e1a206c6918705240e14c4115859104820372071cb811a822e0a06ec9f9181a27cc20c8d41007e2e0a069c5a50b2a003406387010f8220440d18279215d004e002831b0e1a206c433912d00da004c3b489f300d62d4401f8b4a816b02d43a88d2280db034432880ca802727cc4fc806b227100160098113002606dc0be80f103f6066c37781c5000a07cc161833b05960b342f9893f13ca23c453c4005802607ec078817d036e0b0440d814d000a07140cd86ef0bea000430480c70d8e17c4057806d03fa08646bd877d1e4e1edc0a7869900460d5433c88db142a286c49989e5125222dc6b588f10682038c2c4889e815f17d4078868f254e21ec09987c7055a282450187ed1012202c3c9892918ce256c2a3834111a22232036c013038a00040fd80f102fa06dc160881b029a17d400280c70d8e0d5c0cd86ef00da034c05780fc81a72f5433d8a0908f238040a492d90e2902be2f180c706ae1e640578095092e120c0a4863309da13dc2b6919d02f605c406940af8eb6178c3cc881109d6212419780ec80db000400981fb01e205f40db82c1103605342fa8005018e066c37781370392017c3cc8e8917aa02bc0bf80dd1411017e1f983570002017c24b811b03be3b9c998812f039601f441b86ea80bf204403684eb002a017c3c781512032476202fc70700bd054619a86dc826f178c3ad804b026e0a547729086829f21ec6738a09075e280a0a5c7070ad9031e2ca85a502450016009819b01e20b040db817d03f60004304800703ee004400280af1d8e2a1c61580c70426254c4dc8a13072a052a091c00d01520164091414d867a01ac23f8953142622348aa888b154e3f7455782f30432086c2e9414b8b52394a06ece011a7e1c5c38a83550426136c2fb80431251001600280dc818f00140634149800a32520a1c0051d19019e0028066828300141d84139800a0e82099c005072d04be0028e62825b00142074125800a411a090c0050bf5047600293e08227001415c4111800a53f2086c0051fe904160028204820300145d640f9800a2d12078c00503a503be0028afc81cb00145bd40df800a2ec206cc005174d03460028b6a819700145c440b9800a11da059c0050fd102760028b16811f00145ac40579ca63c2450990b72ab9008e3dc8656802700140098b9f164a2e5c0118b9b10ce27cc0358b4f190e40844fe88b713e2319c6688a4d0002182438f800311122e6436280571c462f5434787b300d2165429e88ad011217fc2b582ff01a205dc5fe820d0e12132a011c00500262e5c5928b9f000202747888f131732071c0478a0b1406272463387770046394c2a385950b4a060204ec909000a1da40098b7f173e206c5cb8b25007e219a02fc0e9182d00fe6438d1917aa161c4f889fd18ce22dc8898e3723d2227c3f5897711e61eec02f8aa90caa076a010c867199e36ac4f986611851005e2fe87c50041004e00280010c12005c1348013007e498c43389f3199a33cc05c80290dde219c4f98c871a8a33343d68bcb06d232ac43c826d04260644353893a807f004c00b803f10ce27cc6668cf3013901b6408806c813b206c134802990ce27c463389f9181a2b144f987a70dde3334643803d13fa22dc04e81b1091218444868028813b1bbc71c8ac50b92021422c89230c56370201fc01312122c9c22a8a5100021824643806b1a6235145ea8d1916a22e843cc87b70d1e00fc2ca88ad001a02a4010817f031e20442ff816500f2211c2db885b218226dc59e403f964e206c0008c871a8a29445ea87b71cfa0fec475805313aa0d541438cd108aa45c4698806b12ba333443384bb13e227f465e821318ce22dc04385f71fba121c4af8f350682010c3658867199e27c44068c6702c20aec2a58670807b1ee443c82cf0e2d006643389f118ce27e460689f30032113c82d4019990e22e43778e390f4e2aac45a9126802700145d386ef165e298400b826910ce27e44f88c0d18ce2b1471c801900262ec43018ccb1966333c0de8485007e00f2009c0050ed2219c4f98cd1199a2cbc530881b00262e24377886713e2319c4fc8c0d1c722b1471b809c802700143778a61067e)))) (q (q (q (ReplayFast.packedGroup 6 0x206c386876919f601f40528b01160e0d0c8ab801f14050176000800500b601d4598805d19f602e203ac05b19ee0104002807500c200043868cfb10ce032c4fc8a35145a323c4c8407580b62cc403a80b9853628ca03ac00100b62cc451c8cf70082001438087c119f6379c7c38b03168e27c4a638321020e319c426884f068a0d1c2c9880b13122a4a02dc041000a016c5a880750a922dca03ac00115a62c3c8b18b8080b7010402d806100e902de0008233235e0c3c06140758002001403a8b4900ba08cc8d7874f061e4faa03ac00100b601040028ad300ea0186433847f13e627c44fe80cf190e319c45b91e31922420c879806120b247242c38bf080eb010451c829b16a63e1c58189f900ea30343d587a926a601a202dc00110360104002870d0ed233ec02d805d10ce01f623f844513e627f40678c87116e455c8f18c91148202e202ec04114722d247c386930bd602da02dc0050ed2206c020870d10ce27cc4f88c8718ce420c4c491e90f02274403e808f23c6016c02e87ba80fb1f043808de72841010608280d12b4e010403e81a301a2001404087ed1972391a040c0010f821c0413c878f225e217c2cc822d177e1ccc3a6946480fb0344ad380d1000a010400a94708083219c4f88c6713f23034002870d01b2034c7ad802f8c76353200ac0010bc61d3438087c1005e3fc4216873309de01e411680eb0b3202040208015060e01f206cc0050e1a219c4fc89f1181a319c7ad80d30dee35048798e390ab9034ea7c8b5314aa032a068c001000a165401d80318b4a00c2047c47f0195017e02f80ee811b000480980db0e6d0016002802b81b2023c0888ccb10ce037c4f88c671d9a379401586c50fda047404f80010b2a169429e856b0ac6122c31687c714f63d9c04640cd8002031c2f182d10e12384c5f48831024900160028b97169e293494280cb9996219c6cb89f313e227f40678c8718ce22dc8f190f30173472400cc587157d00160028a5116a255c45c088671b2e02e44f989f1019e321c63388b923c636e43db88ac800b1bbc43389f313f227c44fe8ccd190e303463388b719e600f45628019000a3e3200cc86713e2319c37789f9181a2b144f98ccd190e00f467989fd116e032c002c019019a00142e480cf88fe1842066c44508fe3f7455b40cb8002219c4f88c670dde27e46068ac513e63334643803d19e61e9c5a58e3700d217242ca84591b821a3c5329444818f15cc00040bf927621e205cc44510ce365c4f989f113fa184434d8c8718ce22dc45c8ecd1bca3f7462284a8816b00041178225254e0a8a057c3630001028e7118a2b09fe227a000c0010209021e2d687010f96158c0e781d8805f16b43e5802e80d71b140244061891e449a02fc6550195010e0068033855a040a006c00d00b20052002c6d1091e2232000c005010e06dc00083db0369000604381c5036e03c400283df07b20b040fe8001014607240308033008616542d280b480671d3c3e0870109ea1d44399817b01d208c49874001810e06dc00283d903fa07140fd80f107be00040be86090172072401981f7062a2a1c4dc4033810e066c0e2800507be06dc1ec81fd000202e40e4851102fa1bbc07882c1071e00cc2fa80c70be21b1c05789bd00be1e645ea81150cf628244dc84870912426462b8cda80671bbc23f833d00d600cc6eb89b90d8a1b4436785a50a7a04ac80c856b03ca0332043c0bf010e551a05fc087164200141ef8eef017e028c9c140bf800a3bbc0438b2107be00049c180b980e61d6c14a86b9026d021e1ee800480fb1f04408884880570444009cdb9019500160098005010e00ac07881b703360b0402187010f82071436385f100fa07043498d4714761fb4501878f12b64cba03ec1fb01e206dc0e285f1059607cc36387c1063602e407e8497012a0d5c38080f10582077c08d933101e604bc0e5807d0cfe1fb403c813302e61a3c1ad856c81730c6c38087c1223202e44088015254e13ac3c7817b0ace04fa021c19b03f603c40fb800700221bdc5ea8a0b140627246338199076a1ddc4c48e5321e60bdc2a8866110d2010c43e40899882222203ac6f713e627c464389c518ce21dc3bb86611ca500ae009807500da44b420c80fd024e219c22a89f313e227f46438cd118ce22dc73e8d1917aa19944c491e904fe1a5c479802b040d01d600980050636450418d809f0636569c18d8075011236a451d408996da19540444075863601d405f8a3b1412030c326893f014629142f78b36817f0c6c03a8a4105962cd406180a38e9a178c039804500960fcc2e08e030e4a01e40f080a281731c044088334816f37046d589f313e2115c22c898d12ba319c8f490831312029e034889f0b0a15ec473904e811329045838455014a37044f989f113fa1a5c6688c67116e47a44c480cf00d1021e009808701124504002831b225902260028089014e18fc04f40a7863618fc03640899f1a001418d9420810f03c40db85f500d6284c23f8db9038901be1fa81c0807f0b7c16a4013800a004c0378409007e03c40fd81b7033607040e285e9059607cc1ab808703ee001c00886f717aa28245058a03058e2724633833f033238dc889888b017e0a6423c82bf086610ec0b780b8810f0d5c38087c10152073c88c8319002a430462e81030b320032024cc87138a) (ReplayFast.packedGroup 6 0x2088d12f000104368098000820f434c0004103823e0002080c0af0a5103fe8d7800081f3303c00040f7a472000207ad131000103ce477800081df100c00040ed900a0002075c425000103a69c3800081cb299400040e1a20a000206fc267000103768cc800081b7466c00040d9815e234a069ceb7000103466da8000818303dc00040b181ea0002053c3850001027e1a88000813b1184000409b88c6000203ec235000101ee116800080db08cc0004033844a0002015c3ed0001007e1f78000803b0fe4000400f803a01b4007801d0056030200ec00100f600740028351001e007c386881b00fa2eec43389f913e23034633803303460234af093770d8e4e2a046c00106a21c0413192390bd900ce5dd886713e22f7463389f9181a00cc5208b0716b62cd45b980ab13120bc412592cd180221341a3813080fb000400e868d001d01ee00e806128e101a65ad8b6d24624f0467f401f80020fe41198257003d00fe00087c10e0244642169144803b000400e800f035e00140098bbb00561c3440d886713e2319c0198b350b422db2019c0af10ce27c463389f312ba321c4c68cbd024e001420485eb0d2618946bc915705a626248ff8033195a0f5c55f81190b0a15ec30f913b01620382019c86713e6321c8ff89f118ce26246bc915705a617ac349898d0c4a25740028409090e4dcc84180a6801b040c006401d8002001400785e3035e004c5dd874d0056219c00089fd116e27c463380051776003c1a88431090a307444586c50fda199c3f18849062e00fc254843d1161004e000835d22ea0dd2007c00f013e003c036800f011a027443389f118ce001406880430282004a007c069011a003c00e8bbb10ce27f445b89f118ce27e460689f3190e00cc03d8dc11b560b4c8298ccd19e638b44c480d880f7049c34986990d2e29045b88b35077e26241fd8207090a307447b888b03b621ba034c001011a003c00e8bbb10ce27c463389f3190e333400280f500d200041a8868f254e246c2308c0f24960ab47098e730afe051426a883a80d3000403080f5000a29943198ef502f6136480c84c906f61b1c8ce8c2718fe071c7604061800216942ca8a64803b003c046801d00c200041f7800506a203d41418bcf14ce08344e582e3087a466495386331dea136480c859704de071c7d489e8803b003c0189470801f0234007806100020234034800f01ea00045dd800506a2219c4f989f1190e319c03e868f254e1ae435a891b08c20ab42198e7300f610e44f7883b003a15b203ec005018e3bd4363813c80d3003c04680050086018603092012b4e05644338dab1b8211644f989f913e20b4c6068c671312172497f40618d261a5c5208b0716e201f45b98f270efa01a2021c00105062f3c171846300c1003600083510019003e046800f000a0344019c001177600141a8886713e63334643803310f6246c21e80a901a631ac8698599008500ce00083510d1e00cc006c0a901a60032019cc81038e3c4c04d95ba801f0014068808d24020004002886713e627e44f88ccd190e3034633800f10f6246c21e80a901b600cc869400f99e6569c002868f01b6071c78991ad10f238e4879800f08ae12241eb40db81a6166409140d988b21722068c00101ea1654532862f0bca17f42768079220a08a40bb8520811b0344000800506a20232068c001000a0d444b9875b0bc6012c2a28045098a2fe4000875b07f2012c476913100f2178c2a28597008a131429a800506a225cc0688ecf0862032443386eb090a21244fe81d5062e3df2007cfdf16e2003c013404780020d4420180a901a6040c006c599008e00342b1897881a7000405480d281ab0004112827281a70ad4636870923321f1414e4005800a041205ac3e900cd02364b99470804b00048d783311a1a13f40b5808c800b00140128cf7016a0014068c3d1086102d600080b502522eec4b989a915ae03d48978a65261e18bc3478bcd09b210f47758ab1083a352478840b587a203e2012c0050786009415b805d240101f61f38b0680bb00041a780f5179e0a0c0a38a67021a0b8c0a181f9261e01e402e88550b2a07842f183b90dd601f4713402580020d3c00280b507d203bc4b98024816b02d40618001016a0092067c3e915e502d60008005069e25cc0658001000a0f0c5698331069e25cc07e848d012602e405a875b0bc60b44347838502420cbc21e82a5109221ec12087ed1b7d032e1f48af4816f0004198834f12e602da05cc00106620d3c4b980fd016f024c2b982d1016a096c19782a4813b0f9c04e40b38b6e03fa052c74d1c91025e2ec880f1091024e8088000806300042ca8030811f40d43d6848c80fb025c049860a80eb00042f181af07f2012c47685450b2e02ca030c001254e0a8403c405d800203d45e78a650c660434264850080b74a9c7ce404199320002015c00109f603d4800863302f620f42fc8352803f4d240004005800a00aa00dc74f016d001600d8041000a29445a8801f1745001600d8041000a1c3402d847f19962964047405b94722d5466580d501ae121c034401f91c2219a00dc81b0082001402d8cf7003e2d4459e8445068601745b9869322ae19d4acc8a03128a006c3ba8ebc80bb000418d8b630ca2197457a8ad7161e090c433401f80b633dc020800500ea01740308001088a)) (q (ReplayFast.packedGroup 6 0x370c0288317116e075401980990959005e0108003004a007c0e28409033605f4377860900c206d401581fd002e3c9c3be83e503ee001c00880590d8a394c0278a1507aa3804013802880b3008400185a50022001c0fb859503361bbc02485ff13721e9418a92770391013e7298057142a24644f28c47010900ae0018021004a18240e2801f013e066c0be86ef001a16940fb8007002200ac1618035191204ec5098579190e0efc05f402b8006008401580b70392378c07989b8809b420c4048a15142627944ae80630e8100b63c989ef0295007e0018021004a066c0be86ef0bea11fc02781fd1e4e1df400f81b5038a00b43638db9248a490c50a8a1b0f6e1a644f2815d050e23c444f402d8006013c00f804d03fa17d401e817d005a07042ca85a501fa01642f18be901263a2442280cc803f000c010804f03fa17d40be812700ce007c0e2805d03822b24016c021004a000c0e285e903361bbc05d877d0bea00f43b4802d0272490c64888090da228245058a030f020b1c37a897d069622f41d9855709be130a016c003004200940cd86ef017607143be8f270d3a0a1c01680698da21b3c44f402d804a0084001819b0dde02ec793869d040e25d40e285e9007a1da47668a151426185c70089e5058e3184478834b005a155c64140678042000c0cd81fd0efa11fc22281f3079a0b9c045893d127e20244a389551596126a027c04f0186000c0108025009e07042fa847f088a066c0be86ef038a17a403383c5078e09dc1638a030da21b3c4a48a1523c647fc20a8e4700460be444f4067800604641cd404f8042000c2fa803d009e019c0e285f10d8e490c13b868f005602dc07e4067800617d401e804f0b2a169407e80c701a6068c01580b6809f02c4090812501ca4c3c088862f1dd604c201ec0030042001c008925a8053000c01081f70022494a012c00303f5008600180f080371c0c052400f8b2a00f2004c0c1023e1f8c0864005800204cc09a400380420014014800f01960adc094801b00060024380812f028d006e004800f056e006c09440038822000c1f48af8800b013c01483c30012003c00282b7025201b409580ff01b60304012404f805200240078005009e0ada02fc09f0b3203dc15a826304b2017c06e8e7280bf1c043e5829c8073037404f8038805300a4082403981a210cc0b782708053003ca4e886713e2319c4fc8c0d13e62714004800f000a027c014806716e629045b6948727822dd402f806923d235046a691131c6e4204629874d0072090428485e30f020134583853f12fa06942778d2b015a0a64382807b0415019e014886713f23034004800f000a013c035823900ce01dc0d1886713e2319c004800526ee1b1436392a7040501de5c0924f25f901ae004831b028d019e03b807d01b5017e05594ac809f01b43a7814d13761f8c06080e0805300240028145009e00a400487010f82379c0a3403d829e18c2014c1a301190036006809d013e02a4309800c80130024010c00f00bd0026027803d00123c4c0e38029001e0adc0108437001e0244433844113e219543638c670b7d00f601e804e808f01ac729403d8b2a002478981c70052003c15b8091091900260078047001e030c002800f00520134004823900ce1a3c047803d0f8a040a004c0050052005c00782b710ce27cc666895d009a027c0048dab1b821e6421e808f007a4a9c156857f09a610e437688590e0e1c240a4811d101e054c062820d0f2618bc2a384d90cde1c64826408f801e03f2004c38f000a00a400b800f056e219c0ac89f3199a33cc004403d8bc6031c27588310191002634c86970d1e321c6668609001e001420480fd091a149406386ef03ca00f41aa89670bee257c06c800909ce48a438c8799041a13ac0b381aa802f027c2ca80170152037408384351396037c05383a90215019e014800f04720adc002809f1b5637043cc843d0292464473989cb01bd00a6014804f801e030a014c08f04d2003c014804f00ce011a027cf130c12003c09493ef1b5627cc4fc89f1199a321c6068c6719e621e40c8804f04da00f438b810103ce07ac6b980270be2038a027c04f172d019e002802b01da02d2014c00f0052011e0338655025900a6134800f1036011c05c812927de27cc4f88ccd18ce0564679802881730014077802b016b4a9c05c4099887a029a010cf13001e2e6478880cf004102466d588670d1e27cc0488628809f013c5cc408f801e026440d808e8133003c81a81c7001e001407780b5078604a41f48aef0ca2055404c40b5816a09a443389f313e233346338cf302b2055c014c02902a10566007843682af219c4f98ccd19e6071c00280ef005609a40148b7f0ca22d840aad2a7016d02d60e38269001e011c5d18b9b016a29640144047808e00120a1c0b1028601dc03e80e082870284953814282a32dfc3638c26801f003c082414f8bfa1794070807d00f100065df8000829b1134000410b821600020a4c29f0001051e3518000828b33ec000414382c600020a0c1af000102860508000827f2ef4000413d828e000209bcad7000104ce527800082632f34000403980720002097c4e3000104ae3fe8000824b25cc00040af815e0d32091c42d000104864d48000823f3434000411d8cbe000208dcbcf0001046629a8000822b302400040e781ce) (ReplayFast.packedGroup 5 0x263a684fb0012003a00ec00d002b00940108003038a002c386819b103617d4222847f003a070401e8769028a07f400f87ed1bca2ac492d8a1514261a6c34e893f13ca321c4a38abf05ce3f1400a884d03a1007e00185f5003a00f400581c1038a02040d180150735007600185f508fe0714005819b002e379450a8a1313ca321c4a3803d0033000c0108025088a1c3440d87690e021f046f381c919fe213464891e31f8a105c0c28018802f000c00580110e021f046f380308017000c0108025033605f4377801f0812071400b85f10d8e009c0e0869300521da400e81fd1e4e1df405d804d001628545098993190e25746bc91ff1f9219ac0118065113e25f40d985550a2a1922005c021004a000c34981c50d8e17c40cd8c1d1c6e36e433c886912ca25845048a03058e256c7e4866b017a155400580d8803b00840128003004e05f40e280170d8e070434980290336192c0e485e3003e1024377875b003a351c8408089087a115c22c8a1514261e643db83fb058e257498388eb1f92054c05e80d102c206a40618119093d007601387ed0186008400181c5002e1b1c0be802703821a4c32581c90eb600a400f809f003a04640398045009603d40f982c3012a358c2628e891dae30746e1809701ce286c0ea831701d222dc34040278006008401281c5002e1b1c00f8409033605f4377802703ee001c0088e531426321c1df80531232015a013c0250006071436385f1081205f43778769005e07f43be80272102022c50a8a13143207cc4f2892912ba33fc80e8c530e8223c40e480af00e2010c0ad810f091206d40eb88cc804f000c0be81c50d8e17c43f6802d004e1a3c953809d0f8e0ab40838cf502a611e4336892d1b7100b604f80b100664a9c35a809d01f20cd415680eb023600b2019c0b101ca18cc0bd82b50bbe0af42ac804313dd00be00181c5013e03bc09292a7036a009c8408a15127e27946f181c9018e035401981ab03e604a41618241221d009e0108027077e1fb4404880b009e00bc43b404f8042009434c8697005e0a1c0274027800607143638a0318ce29b4013404f800600840da81c50d8e227c15d848903ae042450c867b119a03f421e815318da031a017c79909d6009e06380fc802f000c01081c5003e10240cd817d0dde005c0e0800d03ee001c008802703fa3c9c3be80bb009e00a448d8a0913ca00ba027c021004a1a74015835f123201a402b4027802e009c061402b8042009434d869d050d009e001819b003e005c0068007038a05f40e08011247a07243ad85e3013e007408c8073008a012c6b18075058600d404a85b70b8213145fc88491436))) (q (q (ReplayFast.packedGroup 4 0x12b40418194800b0004003800303360024135803b03fa001460581c4800b000c000802109f61e6400284a4801300040018112800f000400181ec8003000c010800b0002002400681c1038a1b1c00380030736008401281450e021da436386930bd61c3440d874d0bc645d4091803f00f21fb40bf8d472102022422b8a13157e25742bd866a800f001c0088088801b000c000800b033600340fb80110dee0c6c08b81c8801b000c004800b0e021f046f381c9038a194c0a181b48013000c01080010bea00240e086930eba490a004c0030bea002c0cd800908fe379450a8a1313ca321c4a3803d00320712004c0030bea000400580110e021f040a28de703fa11fc0e28db9142a03f449f813d05cd0006001819b038a005400481c10bd200340fb80070022003c000839a801f000c01080250dee070404f840903e60b0c01a8c89272a284c34d869d068a321c4e288790ef210f422b8299040e0ba4739400180060084005874d002a002400681f7000e00440cd86f7002600040078479092a222c09d8c890166284c2a3868f00920fdc42c859902de01ec61b400f81ba03440b78e9b01d601e2000c5e30e9a1f542d684f90036000429d8ecf00a100260018021002a0714005819b0b2a005c00e81f7000e1bdc00481c919fe26e46068a17008d) (ReplayFast.packedGroup 3 0x30404d80a0801b00040108003000a002c13a8009011a215427d813300b5002e0018009026e06d438081e90ec100160018005039201bc0028009027a03f2002c003000e00240cd87f5000a0704005800d03fa0c946ae89db13b2321c6338021004a001c001819b0fea329406b90e308b20a1c05181c4801b0504061400b8002000c0108025000e00140e0819b0fea14940048799094a1ed4380812f03fa0c940e285e90016003434986c72102351c1b08a13142e11644ae89df0cd6167c03f400d8006021c0e783190071002e0018021004a001c19285f50272111423f8de50d3a00ac50b8a1b11ea277c45b807f0952)) (q (ReplayFast.packedGroup 2 0x92c1e682c30fea091c07d400980121c043aa8041027e1e6427780070042000c004870100160704002819b05861fd4644925b0d2617d402f81a3215d002e00080030012002c00681fd006e04dc153400d80420004001800703ee1294002805503e5002e010800100060024002800b04ea00340cf81150246) (q (ReplayFast.packedGroup 1 0x724005806e8003002400080070042000c0cd81f70fde1bdc252800b0382001401e80350bea2854007884f058d00260048003000e066c00281f303fa) (ReplayFast.packedGroup 0 0x30002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466004 : (runProg 6 (evenMask 217) (s2466004,get4 s2466004 0) p2466004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h63 h64 h107 h112 h115 h122 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466004 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2818,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1422 u96 96),(R u121 Z2100 121)⟩,⟨⟨(R u7 Z295 7),(R u128 Z3199 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z3956,Z986,Z986⟩,(R u32 Z1539 32),Z2317⟩,⟨⟨Z474,Z3500,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4033,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1742,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z635 6),Z3689,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1309,(R (R Z4126 u107 107) u115 115),Z1309,Z1309⟩,(R u6 Z1921 6),Z2729⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,Z3897,Z870,Z870⟩,Z1456,Z2148⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3318,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z3974,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u32 Z1589 32),(R Z2355 u48 48)⟩,⟨⟨(R Z524 u107 107),Z3547,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1176,(R Z4053 u107 107),Z1176,Z1176⟩,(R (R Z1797 u107 107) u115 115),Z2570⟩,⟨⟨(R u70 Z676 70),Z3746,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1346 u59 59),(R Z4153 u115 115),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1965 7),Z2757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3917,Z898,Z898⟩,(R u32 Z1483 32),Z2181⟩,⟨⟨Z391,Z3376,Z391,Z391⟩,⟨(R u6 Z1060 6),Z3994,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),Z2374⟩,⟨⟨Z564,Z3577,Z564,Z564⟩,⟨(R u57 Z1226 57),Z4073,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1849 u108 108),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z714 71),Z3792,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1374,(R u71 Z2003 71),Z2780⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z3029 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z947 u115 115),Z3935,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1512,Z2278⟩,⟨⟨Z442,Z3425,Z442,Z442⟩,⟨(R u70 Z1099 70),Z4012,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1705,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R Z601 u5 5),Z3627,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1263,Z4106,Z1263,Z1263⟩,Z1884,(R Z2695 u115 115)⟩,⟨⟨(R u112 Z778 112),Z3830,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1390,(R u112 Z2051 112),Z2800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z2823 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3876,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1428,Z2117⟩,⟨⟨(R u71 Z302 71),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z993,(R Z3960 u107 107),Z993,Z993⟩,(R u63 (R u32 Z1544 32) 63),(R Z2326 u125 125)⟩,⟨⟨Z481,Z3509,Z481,Z481⟩,⟨(R u71 Z1148 71),(R Z4038 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z647 6),Z3706,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1319 u122 122),(R Z4130 u107 107),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1935 70),Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3903,Z876,Z876⟩,Z1462,(R (R Z2164 u108 108) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3323,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z3980,Z1035,Z1035⟩,(R (R u32 Z1609 32) u64 64),(R u112 Z2359 112)⟩,⟨⟨Z528,Z3557,Z528,Z528⟩,⟨Z1190,Z4058,Z1190,Z1190⟩,Z1803,Z2579⟩,⟨⟨Z686,Z3757,Z686,Z686⟩,⟨Z1355,Z4158,Z1355,Z1355⟩,(R u7 Z1973 7),Z2761⟩⟩,⟨⟨⟨Z161,Z2908,Z161,Z161⟩,⟨Z905,Z3921,Z905,Z905⟩,Z1487,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z403 65),Z3384,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1069 6),Z3998,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1675 65),Z2395⟩,⟨⟨(R Z575 u108 108),Z3593,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1234 57),Z4079,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3806,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1378,Z2014,Z2784⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z3083 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3942,Z951,Z951⟩,Z1517,Z2289⟩,⟨⟨Z451,Z3445,Z451,Z451⟩,⟨Z1105,Z4018,Z1105,Z1105⟩,Z1716,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z610,Z3641,Z610,Z610⟩,⟨Z1274,Z4110,Z1274,Z1274⟩,Z1892,Z2700⟩,⟨⟨(R u1 Z798 1),Z3837,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1394 32),(R u57 Z2067 57),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3881,Z849,Z849⟩,Z1439,Z2122⟩,⟨⟨(R u71 Z310 71),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z3966,Z1000,Z1000⟩,(R u63 Z1552 63),Z2334⟩,⟨⟨Z490,Z3517,Z490,Z490⟩,⟨(R u71 Z1155 71),Z4043,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1754,Z2551⟩,⟨⟨(R u6 Z653 6),Z3716,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1324,Z4136,Z1324,Z1324⟩,(R u70 Z1944 70),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z2890 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3907,Z884,Z884⟩,Z1471,(R Z2168 u122 122)⟩,⟨⟨(R u1 Z373 1),Z3331,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,Z3984,Z1043,Z1043⟩,(R (R u32 Z1613 32) u64 64),Z2363⟩,⟨⟨(R u44 Z543 44),Z3564,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1210 u96 96),Z4063,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1822 u52 52),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3778,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1366,Z4163,Z1366,Z1366⟩,(R u71 Z1988 71),Z2766⟩⟩,⟨⟨⟨Z190,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z190,Z190⟩,⟨Z916,(R Z3927 u115 115),Z916,Z916⟩,(R u32 Z1492 32),(R u44 Z2231 44)⟩,⟨⟨(R u65 Z412 65),Z3390,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1076 6),(R Z4004 u115 115),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1682 65),(R u63 Z2401 63)⟩,⟨⟨(R Z579 u108 108),Z3614,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1249 121),(R Z4084 u115 115),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1869,Z2687⟩,⟨⟨(R u71 Z732 71),Z3817,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1382 32),Z2038,Z2788⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3102 u108 108) u122 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z957,Z3946,Z957,Z957⟩,(R Z1529 u96 96),(R Z2302 u61 61)⟩,⟨⟨Z459,Z3467,Z459,Z459⟩,⟨(R u7 Z1118 7),Z4023,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨Z618,Z3651,Z618,Z618⟩,⟨(R Z1291 u58 58),Z4116,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1904 u69 69),Z2707⟩,⟨⟨(R u1 Z806 1),Z3858,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1405,(R u57 Z2076 57),(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2858 u115 115) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3885,Z860,Z860⟩,(R Z1452 u61 61),(R u44 Z2130 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 (R u112 Z3304 112) 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3970,Z1004,Z1004⟩,(R (R Z1582 u96 96) u127 127),Z2339⟩,⟨⟨Z503,Z3524,Z503,Z503⟩,⟨(R u32 Z1168 32),Z4048,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1768,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z668 70),Z3733,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1336,Z4148,Z1336,Z1336⟩,(R u70 Z1951 70),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z2896 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3911,Z894,Z894⟩,(R Z1479 u125 125),(R u44 Z2174 44)⟩,⟨⟨(R u1 Z382 1),Z3341,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1053 u69 69),Z3988,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),(R u112 Z2368 112)⟩,⟨⟨Z556,Z3570,Z556,Z556⟩,⟨Z1216,Z4068,Z1216,Z1216⟩,Z1841,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3786,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1370,(R u71 Z1997 71),Z2771⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u121 Z2942 121),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z925,Z3931,Z925,Z925⟩,(R u32 Z1497 32),(R u44 Z2238 44)⟩,⟨⟨Z431,Z3413,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4008,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z590,Z3619,Z590,Z590⟩,⟨(R u121 Z1257 121),Z4088,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1879,Z2691⟩,⟨⟨(R u32 Z751 32),Z3826,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1386 32),Z2043,Z2793⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u52 52),Z3950,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1534,Z2309⟩,⟨⟨Z468,Z3488,Z468,Z468⟩,⟨(R u7 Z1126 7),Z4028,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1731,(R u57 Z2502 57)⟩,⟨⟨(R Z627 u69 69),Z3665,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),Z4120,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1914 6),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3862,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1415,(R u57 Z2083 57),Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2819,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z832 65),Z3873,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1423 u96 96),(R u121 Z2107 121)⟩,⟨⟨(R u7 Z296 7),(R u128 Z3200 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z3957,Z987,Z987⟩,(R u32 Z1540 32),Z2320⟩,⟨⟨Z477,Z3501,Z477,Z477⟩,⟨(R u71 Z1142 71),Z4034,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1743,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z638 6),Z3690,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,(R Z4127 u107 107),Z1312,Z1312⟩,(R u6 Z1923 6),Z2730⟩⟩,⟨⟨⟨Z35,(R (R Z2880 u52 52) u64 64),Z35,Z35⟩,⟨Z872,Z3900,Z872,Z872⟩,Z1457,Z2150⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3319,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z3975,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u32 Z1592 32),(R u112 Z2356 112)⟩,⟨⟨(R Z525 u107 107),Z3550,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u32 Z1178 32),Z4054,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R (R Z1798 u107 107) u115 115),Z2571⟩,⟨⟨(R u70 Z677 70),Z3749,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1347 u59 59),(R Z4154 u115 115),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1967 7),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z2902 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z900,Z3918,Z900,Z900⟩,(R u32 Z1484 32),Z2183⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),(R Z3995 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1661,Z2380⟩,⟨⟨Z565,Z3579,Z565,Z565⟩,⟨(R u57 Z1229 57),Z4074,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1850 u108 108),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z717 71),Z3801,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1375,(R u71 Z2004 71),Z2781⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3050 u107 107) u115 115) u127 127),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z948 u115 115),Z3936,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1513,Z2280⟩,⟨⟨Z443,Z3437,Z443,Z443⟩,⟨(R u70 Z1100 70),Z4015,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1707,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R Z602 u5 5),Z3632,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,(R Z4107 u115 115),Z1269,Z1269⟩,Z1886,(R Z2696 u115 115)⟩,⟨⟨(R Z786 u96 96),Z3832,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1391,(R u112 Z2054 112),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 Z2824 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3877,Z840,Z840⟩,Z1429,(R u44 Z2118 44)⟩,⟨⟨(R u71 Z303 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z995,Z3961,Z995,Z995⟩,(R u63 Z1547 63),(R Z2327 u125 125)⟩,⟨⟨Z484,Z3510,Z484,Z484⟩,⟨(R u71 Z1150 71),Z4039,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1749,(R Z2537 u115 115)⟩,⟨⟨(R u6 Z648 6),Z3707,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1320 u122 122),Z4133,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1938 70),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2884 u52 52) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3904,Z878,Z878⟩,Z1465,(R Z2165 u108 108)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3325,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z3981,Z1037,Z1037⟩,(R (R u32 Z1610 32) u64 64),Z2360⟩,⟨⟨(R u44 Z534 44),Z3559,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1193,Z4059,Z1193,Z1193⟩,(R u44 Z1804 44),Z2580⟩,⟨⟨(R u7 Z688 7),Z3763,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1357,Z4159,Z1357,Z1357⟩,(R u7 Z1976 7),Z2762⟩⟩,⟨⟨⟨Z187,(R u57 Z2926 57),Z187,Z187⟩,⟨Z907,Z3922,Z907,Z907⟩,Z1488,(R u44 Z2225 44)⟩,⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4001,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1676 65),(R u63 Z2396 63)⟩,⟨⟨(R Z576 u108 108),Z3596,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1235 57),(R Z4080 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1863,Z2684⟩,⟨⟨(R u71 Z727 71),Z3810,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1379,Z2017,Z2785⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3085 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z3943,Z952,Z952⟩,Z1525,(R Z2297 u61 61)⟩,⟨⟨Z453,Z3446,Z453,Z453⟩,⟨Z1110,Z4020,Z1110,Z1110⟩,Z1720,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z612,Z3642,Z612,Z612⟩,⟨Z1275,Z4111,Z1275,Z1275⟩,Z1895,Z2701⟩,⟨⟨(R u1 Z800 1),Z3839,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1395,(R u57 Z2070 57),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2853 u115 115) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3882,Z854,Z854⟩,Z1440,Z2124⟩,⟨⟨(R u71 Z311 71),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,(R Z3967 u115 115),Z1001,Z1001⟩,(R u63 Z1553 63),Z2335⟩,⟨⟨Z493,Z3519,Z493,Z493⟩,⟨(R u71 Z1156 71),Z4044,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1758,Z2560⟩,⟨⟨(R u70 Z661 70),Z3719,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1327,Z4137,Z1327,Z1327⟩,(R u70 Z1947 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2891,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3908,Z886,Z886⟩,(R Z1476 u125 125),(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3333,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z3985,Z1045,Z1045⟩,Z1640,Z2365⟩,⟨⟨Z548,Z3566,Z548,Z548⟩,⟨(R Z1213 u96 96),Z4065,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1828,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3780,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1367,Z4165,Z1367,Z1367⟩,(R u71 Z1991 71),Z2767⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2936 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z919,(R Z3928 u115 115),Z919,Z919⟩,(R u32 Z1493 32),(R u44 Z2232 44)⟩,⟨⟨Z417,Z3405,Z417,Z417⟩,⟨(R u6 Z1077 6),Z4005,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1684 65),(R Z2404 u48 48)⟩,⟨⟨Z580,Z3615,Z580,Z580⟩,⟨(R u121 Z1251 121),Z4085,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1874 u5 5),Z2688⟩,⟨⟨Z735,Z3823,Z735,Z735⟩,Z1383,(R u112 Z2039 112),Z2790⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3158,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u52 52),Z3947,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1530 u96 96),Z2303⟩,⟨⟨Z460,Z3469,Z460,Z460⟩,⟨(R u7 Z1120 7),Z4025,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨Z619,Z3654,Z619,Z619⟩,⟨(R Z1292 u58 58),(R Z4117 u115 115),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1905,Z2712⟩,⟨⟨(R u1 Z808 1),Z3859,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1409,(R u57 Z2078 57),Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3886,Z863,Z863⟩,(R Z1453 u61 61),(R u44 Z2132 44)⟩,⟨⟨Z315,(R u128 (R u112 Z3307 112) 128),Z315,Z315⟩,⟨Z1013,Z3971,Z1013,Z1013⟩,(R (R Z1583 u96 96) u127 127),Z2346⟩,⟨⟨Z506,Z3525,Z506,Z506⟩,⟨Z1170,Z4049,Z1170,Z1170⟩,Z1769,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3735,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1339,Z4149,Z1339,Z1339⟩,Z1952,Z2754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3912,Z895,Z895⟩,(R Z1480 u125 125),(R u44 Z2175 44)⟩,⟨⟨(R u1 Z383 1),Z3372,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),Z3991,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1650 1),(R u112 Z2369 112)⟩,⟨⟨Z558,Z3572,Z558,Z558⟩,⟨(R u57 Z1220 57),Z4070,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1846 u108 108),Z2607⟩,⟨⟨(R u7 Z704 7),Z3787,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1371,(R u71 Z1999 71),Z2776⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u121 Z2943 121),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z926,Z3932,Z926,Z926⟩,Z1499,(R u44 Z2239 44)⟩,⟨⟨Z433,Z3415,Z433,Z433⟩,⟨(R u70 Z1093 70),Z4009,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z593,Z3620,Z593,Z593⟩,⟨(R u121 Z1258 121),Z4102,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1880,Z2692⟩,⟨⟨(R Z761 u48 48),Z3827,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1387 32),(R u112 Z2045 112),Z2794⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u52 52),Z3951,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u32 Z1535 32),Z2311⟩,⟨⟨Z469,Z3491,Z469,Z469⟩,⟨(R u7 Z1127 7),Z4029,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1733,(R u57 Z2503 57)⟩,⟨⟨(R Z628 u69 69),Z3668,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1301,Z4121,Z1301,Z1301⟩,(R u6 Z1915 6),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3863,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1416,Z2086,(R u63 Z2814 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z2820 63),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z834 65),Z3874,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1426 u96 96),(R u121 Z2109 121)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z990,Z3958,Z990,Z990⟩,(R u63 (R u32 Z1541 32) 63),(R Z2323 u125 125)⟩,⟨⟨Z478,Z3505,Z478,Z478⟩,⟨(R u71 Z1144 71),Z4036,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1744,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z642 6),Z3691,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1317 u122 122),(R Z4128 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1924 6),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2881 u52 52) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3901,Z873,Z873⟩,Z1459,Z2152⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3320,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z3976,Z1032,Z1032⟩,(R u32 Z1598 32),(R u112 Z2357 112)⟩,⟨⟨(R Z526 u107 107),Z3553,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u32 Z1181 32),Z4056,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1799,Z2573⟩,⟨⟨(R u70 Z679 70),Z3754,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1348 u59 59),(R Z4155 u115 115),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1968 7),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z2903 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,(R Z3919 u107 107),Z902,Z902⟩,(R u32 Z1485 32),Z2185⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),(R Z3996 u107 107),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z567,Z3589,Z567,Z567⟩,⟨(R u57 Z1231 57),Z4075,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1851 u108 108),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3803,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1376 32),Z2005,Z2782⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z949 u115 115),Z3940,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1514,Z2283⟩,⟨⟨Z448,Z3441,Z448,Z448⟩,⟨(R u70 Z1102 70),Z4016,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,(R u112 Z2476 112)⟩,⟨⟨Z607,Z3633,Z607,Z607⟩,⟨Z1270,Z4108,Z1270,Z1270⟩,Z1889,(R Z2697 u115 115)⟩,⟨⟨Z792,Z3833,Z792,Z792⟩,(R u32 Z1392 32),Z2060,Z2802⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2829,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3879,Z845,Z845⟩,Z1430,(R u44 Z2119 44)⟩,⟨⟨(R u71 Z308 71),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3962,Z998,Z998⟩,(R u63 Z1549 63),(R Z2328 u125 125)⟩,⟨⟨Z486,Z3512,Z486,Z486⟩,⟨(R u71 Z1152 71),Z4041,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1751,Z2541⟩,⟨⟨(R u6 Z650 6),Z3708,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1321 u122 122),(R Z4134 u115 115),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2885 u52 52) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3905,Z880,Z880⟩,Z1466,(R (R Z2166 u108 108) u122 122)⟩,⟨⟨Z368,Z3327,Z368,Z368⟩,⟨Z1039,Z3982,Z1039,Z1039⟩,(R (R u32 Z1611 32) u64 64),Z2361⟩,⟨⟨(R u44 Z537 44),Z3560,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1196,Z4060,Z1196,Z1196⟩,(R u44 Z1810 44),Z2583⟩,⟨⟨(R u7 Z691 7),Z3775,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1358,Z4160,Z1358,Z1358⟩,(R u7 Z1978 7),Z2764⟩⟩,⟨⟨⟨Z188,(R u57 Z2927 57),Z188,Z188⟩,⟨Z911,Z3925,Z911,Z911⟩,Z1490,(R u44 Z2226 44)⟩,⟨⟨(R u65 Z409 65),Z3386,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1073 6),Z4002,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),(R u63 Z2398 63)⟩,⟨⟨(R Z577 u108 108),Z3602,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1237,Z4081,Z1237,Z1237⟩,Z1864,Z2685⟩,⟨⟨(R u71 Z729 71),Z3811,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1380 32),Z2023,Z2786⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3087,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z953,Z3944,Z953,Z953⟩,Z1526,(R Z2299 u61 61)⟩,⟨⟨Z454,Z3447,Z454,Z454⟩,⟨(R u7 Z1113 7),Z4021,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1721,Z2488⟩,⟨⟨Z613,Z3644,Z613,Z613⟩,⟨Z1277,(R Z4113 u107 107),Z1277,Z1277⟩,(R Z1900 u69 69),Z2703⟩,⟨⟨(R u1 Z802 1),Z3841,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1403,(R u57 Z2072 57),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2854 u115 115) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3883,Z856,Z856⟩,(R Z1450 u61 61),Z2126⟩,⟨⟨(R u71 Z312 71),(R u128 Z3301 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,(R Z3968 u115 115),Z1002,Z1002⟩,Z1571,Z2336⟩,⟨⟨Z495,Z3521,Z495,Z495⟩,⟨Z1158,Z4045,Z1158,Z1158⟩,Z1760,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3721,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1330,Z4138,Z1330,Z1330⟩,(R u70 Z1949 70),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z88,Z2892,Z88,Z88⟩,⟨Z889,Z3909,Z889,Z889⟩,(R Z1477 u125 125),(R u44 Z2171 44)⟩,⟨⟨(R u1 Z377 1),Z3335,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z3986,Z1048,Z1048⟩,(R u1 Z1644 1),(R u112 Z2366 112)⟩,⟨⟨Z554,Z3568,Z554,Z554⟩,⟨(R Z1214 u96 96),Z4066,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1837,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3783,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1368,(R u71 Z1993 71),Z2768⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2937 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z921,Z3929,Z921,Z921⟩,(R u32 Z1494 32),(R u44 Z2233 44)⟩,⟨⟨Z421,Z3408,Z421,Z421⟩,⟨(R u70 Z1086 70),Z4006,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),(R u112 Z2410 112)⟩,⟨⟨Z583,Z3616,Z583,Z583⟩,⟨(R u121 Z1252 121),Z4086,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1875 u5 5),Z2689⟩,⟨⟨Z739,Z3824,Z739,Z739⟩,Z1384,Z2040,Z2791⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3178,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z974 u52 52),Z3948,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1531 u96 96),Z2304⟩,⟨⟨Z463,Z3470,Z463,Z463⟩,⟨(R u7 Z1122 7),(R Z4026 u115 115),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨Z622,Z3661,Z622,Z622⟩,⟨(R Z1293 u58 58),Z4118,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1909 6),Z2713⟩,⟨⟨(R u1 Z809 1),Z3860,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1410,(R u57 Z2080 57),(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3895,Z866,Z866⟩,(R Z1454 u61 61),Z2135⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 (R (R Z3312 u96 96) u127 127) 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1019,Z3972,Z1019,Z1019⟩,(R (R Z1584 u96 96) u127 127),Z2348⟩,⟨⟨Z512,Z3545,Z512,Z512⟩,⟨(R u32 Z1172 32),Z4051,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1773,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u70 Z673 70),Z3737,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1344 u59 59),Z4150,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1958,Z2755⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z2899 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3915,Z896,Z896⟩,Z1481,(R u44 Z2177 44)⟩,⟨⟨(R u1 Z385 1),Z3373,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1056 u69 69),Z3992,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1653 1),(R u112 Z2371 112)⟩,⟨⟨Z559,Z3574,Z559,Z559⟩,⟨(R u57 Z1223 57),(R Z4071 u115 115),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1847 u108 108),Z2610⟩,⟨⟨(R u7 Z706 7),Z3789,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1372,(R u71 Z2000 71),Z2777⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u121 Z2944 121),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z929,Z3933,Z929,Z929⟩,Z1500,(R u44 Z2243 44)⟩,⟨⟨Z437,Z3417,Z437,Z437⟩,⟨(R u70 Z1095 70),Z4010,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1699,(R u112 Z2465 112)⟩,⟨⟨Z596,Z3623,Z596,Z596⟩,⟨(R u121 Z1260 121),(R Z4103 u107 107),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,Z2693⟩,⟨⟨(R u112 Z769 112),Z3828,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1388 32),(R u112 Z2048 112),Z2796⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3183 u58 58) u61 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z3952,Z980,Z980⟩,(R u32 Z1537 32),Z2313⟩,⟨⟨Z472,Z3495,Z472,Z472⟩,⟨(R u7 Z1129 7),Z4030,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨(R Z631 u69 69),Z3670,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1306,(R Z4123 u107 107),Z1306,Z1306⟩,(R u6 Z1918 6),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z826 65),Z3864,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1417,(R u121 Z2096 121),(R u63 Z2815 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z2821 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3875,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1427 u96 96),(R Z2112 u107 107)⟩,⟨⟨(R u71 Z301 71),(R u63 Z3231 63),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z992,(R Z3959 u107 107),Z992,Z992⟩,(R u63 (R u32 Z1543 32) 63),(R Z2325 u125 125)⟩,⟨⟨Z480,Z3508,Z480,Z480⟩,⟨(R u71 Z1146 71),Z4037,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1745,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z644 6),Z3696,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1318 u122 122),(R Z4129 u107 107),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1925 6),Z2738⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2882 u52 52),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3902,Z875,Z875⟩,Z1460,Z2161⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3321,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z3979,Z1034,Z1034⟩,(R u32 Z1601 32),(R u112 Z2358 112)⟩,⟨⟨Z527,Z3555,Z527,Z527⟩,⟨Z1186,(R Z4057 u115 115),Z1186,Z1186⟩,Z1800,Z2577⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,⟨Z1353,(R Z4156 u115 115),Z1353,Z1353⟩,(R u7 Z1971 7),Z2760⟩⟩,⟨⟨⟨Z141,Z2904,Z141,Z141⟩,⟨Z903,(R Z3920 u107 107),Z903,Z903⟩,Z1486,Z2188⟩,⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1067 6),Z3997,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),(R u63 Z2394 63)⟩,⟨⟨Z574,Z3591,Z574,Z574⟩,⟨(R u57 Z1232 57),Z4078,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3805,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1377,Z2011,Z2783⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z950 u115 115),Z3941,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1516,Z2287⟩,⟨⟨Z450,Z3443,Z450,Z450⟩,⟨(R u70 Z1103 70),Z4017,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1715,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z609,Z3635,Z609,Z609⟩,⟨Z1271,Z4109,Z1271,Z1271⟩,Z1890,(R Z2698 u115 115)⟩,⟨⟨(R u1 Z795 1),Z3835,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1393 32),Z2064,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3880,Z847,Z847⟩,Z1433,(R u44 Z2121 44)⟩,⟨⟨(R u71 Z309 71),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z3965,Z999,Z999⟩,(R u63 Z1550 63),Z2329⟩,⟨⟨Z487,Z3515,Z487,Z487⟩,⟨(R u71 Z1153 71),(R Z4042 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1752,Z2548⟩,⟨⟨(R u6 Z651 6),Z3710,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1322,Z4135,Z1322,Z1322⟩,(R u70 Z1941 70),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z2887 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3906,Z882,Z882⟩,Z1468,(R (R Z2167 u108 108) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z3983,Z1041,Z1041⟩,(R (R u32 Z1612 32) u64 64),Z2362⟩,⟨⟨Z538,Z3563,Z538,Z538⟩,⟨Z1202,Z4061,Z1202,Z1202⟩,Z1812,Z2586⟩,⟨⟨(R u7 Z694 7),Z3776,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1365,Z4162,Z1365,Z1365⟩,Z1979,Z2765⟩⟩,⟨⟨⟨Z189,(R u57 Z2928 57),Z189,Z189⟩,⟨Z913,Z3926,Z913,Z913⟩,Z1491,(R u44 Z2227 44)⟩,⟨⟨(R u65 Z411 65),Z3388,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),(R Z4003 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1681 65),(R u63 Z2399 63)⟩,⟨⟨(R Z578 u108 108),Z3613,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1246 121),Z4083,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1866,Z2686⟩,⟨⟨(R u71 Z730 71),Z3816,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1381 32),(R Z2033 u48 48),Z2787⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 Z3096 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z956,Z3945,Z956,Z956⟩,(R Z1528 u96 96),(R Z2301 u61 61)⟩,⟨⟨Z457,Z3465,Z457,Z457⟩,⟨(R u7 Z1116 7),(R Z4022 u107 107),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1722,(R u57 Z2490 57)⟩,⟨⟨Z616,Z3645,Z616,Z616⟩,⟨Z1280,Z4114,Z1280,Z1280⟩,(R Z1901 u69 69),Z2704⟩,⟨⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1404,(R u57 Z2074 57),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2857 u115 115) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3884,Z858,Z858⟩,(R Z1451 u61 61),(R u44 Z2128 44)⟩,⟨⟨(R u71 Z313 71),(R u128 (R u112 Z3302 112) 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z3969,Z1003,Z1003⟩,Z1572,Z2337⟩,⟨⟨Z496,Z3522,Z496,Z496⟩,⟨Z1163,Z4046,Z1163,Z1163⟩,Z1763,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u70 Z667 70),Z3722,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1333,(R Z4147 u115 115),Z1333,Z1333⟩,(R u70 Z1950 70),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z2893 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3910,Z892,Z892⟩,(R Z1478 u125 125),(R u44 Z2172 44)⟩,⟨⟨(R u1 Z379 1),Z3339,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z3987,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),(R u112 Z2367 112)⟩,⟨⟨Z555,Z3569,Z555,Z555⟩,⟨(R Z1215 u96 96),(R Z4067 u107 107),(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1838,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3784,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1369,(R u71 Z1994 71),Z2770⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2938 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z924,Z3930,Z924,Z924⟩,(R u32 Z1496 32),(R u44 Z2237 44)⟩,⟨⟨Z424,Z3412,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4007,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1687,(R u112 Z2412 112)⟩,⟨⟨Z584,Z3617,Z584,Z584⟩,⟨(R u121 Z1255 121),Z4087,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1876 u5 5),Z2690⟩,⟨⟨(R u32 Z745 32),Z3825,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1385,(R u112 Z2042 112),Z2792⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u52 52),Z3949,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1533 u96 96),Z2307⟩,⟨⟨Z466,Z3472,Z466,Z466⟩,⟨(R u7 Z1124 7),Z4027,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1730,(R u57 Z2499 57)⟩,⟨⟨Z625,Z3663,Z625,Z625⟩,⟨(R Z1294 u58 58),Z4119,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1912 6),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3861,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1411,(R u57 Z2081 57),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3896,Z868,Z868⟩,Z1455,(R Z2142 u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3317,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,Z3973,Z1022,Z1022⟩,(R (R Z1585 u96 96) u127 127),(R Z2351 u48 48)⟩,⟨⟨(R Z522 u107 107),Z3546,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u32 Z1174 32),Z4052,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R (R Z1796 u107 107) u115 115),Z2568⟩,⟨⟨(R u70 Z674 70),Z3739,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1345 u59 59),Z4151,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1962 7),Z2756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z2900 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3916,Z897,Z897⟩,(R u32 Z1482 32),(R u44 Z2179 44)⟩,⟨⟨(R u1 Z386 1),Z3375,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,Z3993,Z1057,Z1057⟩,(R u1 Z1655 1),Z2372⟩,⟨⟨Z561,Z3575,Z561,Z561⟩,⟨(R u57 Z1225 57),Z4072,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,Z2613⟩,⟨⟨Z709,Z3791,Z709,Z709⟩,Z1373,(R u71 Z2002 71),Z2778⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z935,Z3934,Z935,Z935⟩,Z1506,Z2276⟩,⟨⟨Z440,Z3422,Z440,Z440⟩,⟨(R u70 Z1097 70),Z4011,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z599,Z3625,Z599,Z599⟩,⟨(R u121 Z1261 121),Z4104,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1883,(R Z2694 u115 115)⟩,⟨⟨(R u112 Z772 112),Z3829,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1389,Z2049,Z2797⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3198 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z3955,Z981,Z981⟩,(R u63 (R u32 Z1538 32) 63),Z2315⟩,⟨⟨Z473,Z3498,Z473,Z473⟩,⟨(R u7 Z1130 7),Z4032,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1741,(R u57 Z2506 57)⟩,⟨⟨Z633,Z3684,Z633,Z633⟩,⟨Z1307,(R Z4125 u107 107),Z1307,Z1307⟩,(R u6 Z1920 6),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z828 65),Z3866,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1421,(R u121 Z2098 121),(R u63 Z2817 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466004 ok2466004)
