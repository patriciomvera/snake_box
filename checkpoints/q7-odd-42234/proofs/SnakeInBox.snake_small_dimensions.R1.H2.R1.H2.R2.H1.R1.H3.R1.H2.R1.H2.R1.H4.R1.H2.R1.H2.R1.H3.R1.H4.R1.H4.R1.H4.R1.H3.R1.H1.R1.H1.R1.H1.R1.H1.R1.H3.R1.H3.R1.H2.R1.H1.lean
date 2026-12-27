import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2470634 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3391797) (lf 548883) (lf 548883)) (node (lf 10920940892388331929636) (lf 131956697071716) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 12101532530700077006856) (lf 7181459523)) (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 16040714443) (lf 7449960523)) (node (node (lf 7969822190145161576584) (lf 2080901) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638710399003) (lf 123709622509781) (lf 1153054011731804336)) (node (node (lf 6509830175) (lf 125356405981236) (lf 6509830175) (lf 6509830175)) (lf 1441185969645944864) (lf 139103322218701) (lf 3260675))) (node (node (node (lf 1351813) (lf 3375425) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 16913465468) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 58829040083011) (lf 57731273252903)) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 132505178595529) (lf 7181475917)) (node (node (lf 120409073901723) (lf 16107233392) (lf 120409073901723) (lf 120409073901723)) (lf 4094124085) (lf 136903761928345) (lf 17249018089)) (node (node (lf 11208532131) (lf 16644522042) (lf 11208532131) (lf 11208532131)) (lf 46734412128323) (lf 52232909938767) (lf 3195149))) (node (node (node (lf 6198790635083801870468) (lf 3408201) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 981897982156300482) (lf 57731273269289)) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840787) (lf 5839151171) (lf 62129856897071)) (node (node (lf 10537361557) (lf 2080913) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 122060556427466) (lf 140754468700348)) (node (node (lf 125905424130211) (lf 123159530176596) (lf 125905424130211) (lf 125905424130211)) (lf 125908377215173) (lf 53332690051153) (lf 3277077))) (node (node (node (lf 1695903) (lf 3539285) (lf 1695903) (lf 1695903)) (lf 12684992683) (lf 990906280989769924) (lf 132506789388489)) (node (node (lf 1261025489527685140) (lf 13422362629) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846777897163456660) (lf 120960776315076) (lf 8855513644349823500462)) (node (node (lf 6375596059) (lf 109962437656616) (lf 6375596059) (lf 6375596059)) (lf 516143) (lf 68725987057693) (lf 141304359002337)) (node (node (lf 56628003282983) (lf 17047404630) (lf 56628003282983) (lf 56628003282983)) (lf 98530627489893313900199942) (lf 123709890896033) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 128658296356966) (lf 128104447402149) (lf 128104447402149)) (lf 128107668906181) (lf 6778806309)) (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 8781650092566125297862) (lf 13355938164155175485482)) (node (node (lf 50031738740763) (lf 12080701492) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051482) (lf 136904298930391) (lf 1153054011328954544)) (node (node (lf 87046200935750735069642768) (lf 16644472884) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5033730115) (lf 9298167940976811344076) (lf 3416479))) (node (node (node (lf 319495) (lf 3522881) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 12175328513094859710530) (lf 13208337187768711561254)) (node (node (lf 99516071190675) (lf 3309933) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 132506252353741) (lf 8389533797)) (node (node (lf 981886983952629915) (lf 2080775) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064504365) (lf 9150562459341049888920) (lf 16712016057)) (node (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (lf 55531042086981) (lf 123710025195727) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3539273) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053944579064422562) (lf 5436448837) (lf 62129453998121)) (node (node (lf 5838675991) (lf 3375485) (lf 5838675991) (lf 5838675991)) (lf 1387141674136125476) (lf 1744981) (lf 140203907735787)) (node (node (lf 12684894365) (lf 117657945423896) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 122060489179290) (lf 17249067231)) (node (node (lf 99517413531813) (lf 131955623329876) (lf 99517413531813) (lf 99517413531813)) (lf 8412670170696942895236) (lf 1585320401457348688) (lf 3424537))) (node (node (node (lf 270353) (lf 3473751) (lf 270353) (lf 270353)) (lf 846773498580123812) (lf 6376005711) (lf 128108474212521)) (node (node (lf 119307817394327) (lf 14362001413) (lf 119307817394327) (lf 119307817394327)) (lf 170428463464470) (lf 120960574849172) (lf 7584211025)) (node (node (lf 10805829783) (lf 125355600674856) (lf 10805829783) (lf 10805829783)) (lf 140200551866527) (lf 123709890978005) (lf 141304224751841)) (node (node (lf 6912598055) (lf 16644784218) (lf 6912598055) (lf 6912598055)) (lf 8486466154191170060422) (lf 8302034753247350751392) (lf 3408169)))) (node (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (node (lf 128104447385737) (lf 17047535718) (lf 128104447385737) (lf 128104447385737)) (lf 8560262142083443769540) (lf 13134550210374361710628)) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 62128917192783) (lf 130857655943338)) (node (node (lf 10404369013426501156891) (lf 14227767303) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916399583387) (lf 136904298930389) (lf 203416228479026)) (node (node (lf 725166411895472272) (lf 116560715481146) (lf 725166411895472272) (lf 725166411895472272)) (lf 97322144410151951708749891) (lf 9298154428528259072156) (lf 3547567))) (node (node (node (lf 1368199) (lf 3490115) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 129206509478091) (lf 15638257831)) (node (node (lf 117110136283283) (lf 3441009) (lf 117110136283283) (lf 117110136283283)) (lf 434227) (lf 8855446076609906966672) (lf 8389533741)) (node (node (lf 6241361947) (lf 13422362641) (lf 6241361947) (lf 6241361947)) (lf 68723570860061) (lf 12765570287955625001034) (lf 141303956054201)) (node (node (lf 55528894275619) (lf 126457259802696) (lf 55528894275619) (lf 55528894275619)) (lf 112713432342723) (lf 140202833862815) (lf 3260687))) (node (node (node (lf 918828892453732484) (lf 3178833) (lf 918828892453732484) (lf 918828892453732484)) (lf 368683) (lf 630853) (lf 128108608659625)) (node (node (lf 87421443301523) (lf 3473789) (lf 87421443301523) (lf 87421443301523)) (lf 1387141674136010772) (lf 1531274456545771588) (lf 140203907735759)) (node (node (lf 14832607389) (lf 126454038577176) (lf 14832607389) (lf 14832607389)) (lf 1135011022429913260) (lf 68725987057755) (lf 141304358756543)) (node (node (lf 6641602578041397330052) (lf 119861129461846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 47833655337027) (lf 123710025212113) (lf 3195163))) (node (node (node (lf 1319057) (lf 3391835) (lf 1319057) (lf 1319057)) (lf 4228259887) (lf 7449731143) (lf 136904835670185)) (node (node (lf 119307817394325) (lf 15435874309) (lf 119307817394325) (lf 119307817394325)) (lf 136901614280873) (lf 52232641372183) (lf 141303419363561)) (node (node (lf 12819095707) (lf 138549740404776) (lf 12819095707) (lf 12819095707)) (lf 139650795946142) (lf 121510733455565) (lf 1157564759124345056)) (node (node (lf 1035920284480454790) (lf 126458870415456) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 44535120453701) (lf 9445746396616225063072) (lf 3162411)))) (node (node (node (node (lf 303109) (lf 3391803) (lf 303109) (lf 303109)) (node (lf 128105521160329) (lf 17047568490) (lf 128105521160329) (lf 128105521160329)) (lf 8560262142083443769480) (lf 127558718357668)) (node (node (lf 46732801122323) (lf 3539301) (lf 46732801122323) (lf 46732801122323)) (lf 7583703087) (lf 101553310987325458780586000) (lf 8389533803)) (node (node (lf 120407060603027) (lf 15301640199) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844155546) (lf 136903762026649) (lf 2089191)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (lf 111063963566275) (lf 53332690034767) (lf 3227913))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167038635) (lf 120410416439491) (lf 57731273498697)) (node (node (lf 117110136348821) (lf 3424627) (lf 117110136348821) (lf 117110136348821)) (lf 483379) (lf 6107603027) (lf 13429788190295175299116)) (node (node (lf 4093878293) (lf 15435874321) (lf 4093878293) (lf 4093878293)) (lf 8389107757) (lf 122610379350219) (lf 208915598639164)) (node (node (lf 55528894341157) (lf 138551887888456) (lf 55528894341157) (lf 55528894341157)) (lf 125907840311491) (lf 140202699612319) (lf 3522835))) (node (node (node (lf 1302663) (lf 3391829) (lf 1302663) (lf 1302663)) (lf 368677) (lf 14832738507) (lf 136904835915977)) (node (node (lf 1253401) (lf 10201636888) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 121510599237829) (lf 140203773485263)) (node (node (lf 2214846487) (lf 138548666662936) (lf 2214846487) (lf 2214846487)) (lf 1564735) (lf 53332555767885) (lf 140203773386943)) (node (node (lf 1368103) (lf 128657222615126) (lf 1368103) (lf 1368103)) (lf 47834057990211) (lf 141302345490649) (lf 3211553))) (node (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 14966989007) (lf 9150634525732254580904)) (node (node (lf 6789122479188201341064) (lf 2031621) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136351858458792) (lf 1540282755446259734) (lf 141303419314353)) (node (node (lf 14966841503) (lf 116560312827956) (lf 14966841503) (lf 14966841503)) (lf 4228259873) (lf 139103053766813) (lf 3187075)) (node (node (lf 57727112241189) (lf 138553498501216) (lf 57727112241189) (lf 57727112241189)) (lf 12101424440460528091144) (lf 6778806307) (lf 3211569))))) (node (node (node (node (node (lf 548899) (lf 3424565) (lf 548899) (lf 548899)) (node (lf 10920940888539839889416) (lf 16644866148) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 128106595147973) (lf 7181459491)) (node (node (lf 3422740499) (lf 3408225) (lf 3422740499) (lf 3422740499)) (lf 12819243183) (lf 14966972615) (lf 7449960491)) (node (node (lf 7969822190145161560200) (lf 10200743943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487963) (lf 119311441764553) (lf 1085498367650955440)) (node (node (lf 2214830105) (lf 126455917625396) (lf 2214830105) (lf 2214830105)) (lf 175926021586976) (lf 139103322218653) (lf 3293443))) (node (node (node (lf 1613957) (lf 3408193) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123400) (lf 2081016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 58829979623499) (lf 56631493189671)) (node (node (lf 83417800140907063963435012) (lf 3506535) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318524526761) (lf 132506252353743) (lf 7181475885)) (node (node (lf 120409073868947) (lf 2031623) (lf 120409073868947) (lf 120409073868947)) (lf 4094124077) (lf 9150593986187843240136) (lf 17249018073)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (lf 55531042021443) (lf 52232909938719) (lf 3244301))) (node (node (node (lf 7379382255801213173892) (lf 3424585) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837765199746654370) (lf 1053955576194228418) (lf 62129454227529)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 5839151123) (lf 61030076833871)) (node (node (lf 12684861595) (lf 98966247473176) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 122060556427418) (lf 16980345020)) (node (node (lf 99517413499043) (lf 125358553464916) (lf 99517413499043) (lf 99517413499043)) (lf 125908377247941) (lf 53332690051105) (lf 3227927))) (node (node (node (lf 1695919) (lf 3359063) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 1695823) (lf 132506789388457)) (node (node (lf 1261021641035644936) (lf 13422862408) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3422871575) (lf 990910679573102740) (lf 9372026984762097385646)) (node (node (lf 6375596055) (lf 116559507521576) (lf 6375596055) (lf 6375596055)) (lf 516127) (lf 68725718556749) (lf 141304358969569)) (node (node (lf 6912548903) (lf 123159932829786) (lf 6912548903) (lf 6912548903)) (lf 98531217785703672605851654) (lf 141302345441441) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 131956831289446) (lf 128104984289447) (lf 128104984289447)) (lf 119310502109321) (lf 7047258181)) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 1712209) (lf 131407411765419)) (node (node (lf 50031738707987) (lf 12483354682) (lf 50031738707987) (lf 50031738707987)) (lf 11584825526706189451290) (lf 136903762043081) (lf 811091)) (node (node (lf 123705863954589) (lf 138550545711156) (lf 123705863954589) (lf 123705863954589)) (lf 5570601027) (lf 8265136760400524181660) (lf 3449251))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (lf 58827831861283) (lf 12175328519692063703115) (lf 13208364209916567142438)) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (lf 797232803100295312) (lf 132506252353737) (lf 7584129101)) (node (node (lf 1286173) (lf 2080903) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 9150593986187843141784) (lf 16711884985)) (node (node (lf 29139809902627) (lf 119860189937736) (lf 29139809902627) (lf 29139809902627)) (lf 97926090784102505085681668) (lf 140202833862875) (lf 3162383))) (node (node (node (lf 1417373) (lf 3162443) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 6241787981) (lf 132506789404901)) (node (node (lf 5838659603) (lf 3391869) (lf 5838659603) (lf 5838659603)) (lf 1387141674136125460) (lf 51132995624981) (lf 132507192090831)) (node (node (lf 14832378013) (lf 119856968712216) (lf 14832378013) (lf 14832378013)) (lf 139100905971885) (lf 1810525) (lf 17249067199)) (node (node (lf 125905692598437) (lf 16644735060) (lf 125905692598437) (lf 125905692598437)) (lf 8412670172895966150788) (lf 1585320401457348640) (lf 3490073))) (node (node (node (lf 401425) (lf 3490135) (lf 401425) (lf 401425)) (lf 1433647) (lf 6375989323) (lf 136905372803273)) (node (node (lf 101715094462601) (lf 14362386518) (lf 101715094462601) (lf 101715094462601)) (lf 170427658059798) (lf 1761367) (lf 7584210993)) (node (node (lf 12819112095) (lf 126455112319016) (lf 12819112095) (lf 12819112095)) (lf 105015844126878) (lf 123709890977997) (lf 141304224686305)) (node (node (lf 96218610196643) (lf 138553095848026) (lf 96218610196643) (lf 96218610196643)) (lf 8486466157489772093574) (lf 9445746397716005191840) (lf 3424553)))) (node (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222793) (lf 131957099724906) (lf 101716705222793) (lf 101716705222793)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 29138736029715) (lf 3424613) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 53331750395977) (lf 15772237994)) (node (node (lf 102815008792731) (lf 14228185172) (lf 102815008792731) (lf 102815008792731)) (lf 105015911211163) (lf 123709622493337) (lf 2089209)) (node (node (lf 1008894837821505680) (lf 117660227125306) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 13356277955) (lf 9298167940976408625308) (lf 3383707))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 8855446076609906933904) (lf 8389435469)) (node (node (lf 2214830101) (lf 14227767313) (lf 2214830101) (lf 2214830101)) (lf 4094074925) (lf 104575551798932480008470554) (lf 136904835801273)) (node (node (lf 29140078370853) (lf 128656283091016) (lf 29140078370853) (lf 29140078370853)) (lf 117111478853827) (lf 140202699612375) (lf 3293455))) (node (node (node (lf 385055) (lf 3211601) (lf 385055) (lf 385055)) (lf 3288703013) (lf 761933) (lf 136905372803303)) (node (node (lf 963853893275631750) (lf 3506557) (lf 963853893275631750) (lf 963853893275631750)) (lf 103916265447589) (lf 1531274456545771540) (lf 140203907735727)) (node (node (lf 8117414157133615939732) (lf 128653061865496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135011022429913244) (lf 53332555816989) (lf 17114718431)) (node (node (lf 8412490009117514285188) (lf 123159664394326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 47834058006599) (lf 141302345490653) (lf 3244315))) (node (node (node (lf 1450129) (lf 3440987) (lf 1450129) (lf 1450129)) (lf 7449485359) (lf 7449862223) (lf 9150666052579048063176)) (node (node (lf 101715094446217) (lf 15436128358) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280857) (lf 1540282755446358086) (lf 132507192074449)) (node (node (lf 14966579355) (lf 17047027752) (lf 14966579355) (lf 14966579355)) (lf 1144019321196232862) (lf 139103053766869) (lf 1157564758855909600)) (node (node (lf 1035923583082487942) (lf 128657893703776) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 57729259987013) (lf 6913040483) (lf 3244331)))) (node (node (node (node (lf 565253) (lf 3440955) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 16644964464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8560262142083443753096) (lf 15369535652)) (node (node (lf 29139004497941) (lf 3359079) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 101553901283135817486237712) (lf 7584178253)) (node (node (lf 120409073885339) (lf 15301927012) (lf 120409073885339) (lf 120409073885339)) (lf 103366643761306) (lf 136904298930377) (lf 2089175)) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (lf 1613893) (lf 53332690034719) (lf 3293449))) (node (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082649251) (lf 129206509461699) (lf 57731273498665)) (node (node (lf 6641530511650192507012) (lf 3473779) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 417827) (lf 5704933443) (lf 1957999)) (node (node (lf 6241361941) (lf 2031633) (lf 6241361941) (lf 6241361941)) (lf 8389107741) (lf 122610379350171) (lf 141304224522429)) (node (node (lf 88255274378863047984037892) (lf 17047289928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377182403) (lf 9371954918370892693662) (lf 3178773))) (node (node (node (lf 1433735) (lf 3424597) (lf 1433735) (lf 1433735)) (lf 499757) (lf 14027432133) (lf 136904835915945)) (node (node (lf 18143619768341) (lf 11275378728) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524820) (lf 121510599237781) (lf 140203773485231)) (node (node (lf 4228128799) (lf 17046896664) (lf 4228128799) (lf 4228128799)) (lf 516155) (lf 68725987057749) (lf 1153061708313116862)) (node (node (lf 2751782947) (lf 131955757547606) (lf 2751782947) (lf 2751782947)) (lf 56630151012419) (lf 123710025113761) (lf 3244321))) (node (node (node (lf 1812111379) (lf 3211615) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 16040730831) (lf 9150666052579047833768)) (node (node (lf 7969714099905612644488) (lf 2031749) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136351858458776) (lf 12617996332616565440534) (lf 132506789224625)) (node (node (lf 8191210140627843104918) (lf 117659824472116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441185969645944864) (lf 123709890928845) (lf 3195139)) (node (node (lf 26940786647049) (lf 17047486560) (lf 26940786647049) (lf 26940786647049)) (lf 99135754491495030974873608) (lf 7181492323) (lf 3244337))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473717) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920940892388331929608) (lf 138553766936676) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 119311039013061) (lf 1876069)) (node (node (lf 3422773267) (lf 3440993) (lf 3422773267) (lf 3422773267)) (lf 16040468655) (lf 16040714439) (lf 7181459531)) (node (node (lf 1269787) (lf 10201653272) (lf 1269787) (lf 1269787)) (lf 94902964506261946789871642) (lf 136903762043093) (lf 1153054011731607728)) (node (node (lf 6509830173) (lf 128654940913716) (lf 6509830173) (lf 6509830173)) (lf 175925887369248) (lf 139103053717709) (lf 3326211))) (node (node (node (lf 73735) (lf 3440961) (lf 73735) (lf 73735)) (node (lf 8560118009301034107016) (lf 17047715964) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 58829979639883) (lf 13208364209916567371846)) (node (node (lf 83418980732527781374738436) (lf 3539303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849709) (lf 123709085556937) (lf 8389484621)) (node (node (lf 837756402579759250) (lf 2031751) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124061) (lf 8265118743802991411352) (lf 17249018041)) (node (node (lf 11476983971) (lf 17047175226) (lf 11476983971) (lf 11476983971)) (lf 46734412161093) (lf 12913153249393756454942) (lf 3260685))) (node (node (node (lf 7379454313395251101828) (lf 3457353) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 1679437) (lf 62129454227497)) (node (node (lf 47830433718291) (lf 3187075) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834773) (lf 6107586627) (lf 61030076833839)) (node (node (lf 14832345243) (lf 102264782405656) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 999920078253801626) (lf 140754468700348)) (node (node (lf 125905692565667) (lf 126458065109076) (lf 125905692565667) (lf 125905692565667)) (lf 7822338331541218279556) (lf 53332689952801) (lf 3375385))) (node (node (node (lf 927837191354318982) (lf 3408215) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 5436465227) (lf 136904835899593)) (node (node (lf 1261025489527685128) (lf 14227767301) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228177943) (lf 120960776315028) (lf 9372022478413690945710)) (node (node (lf 6375858207) (lf 117659019165736) (lf 6375858207) (lf 6375858207)) (lf 4228341807) (lf 68725718556701) (lf 141304358904033)) (node (node (lf 56628003266595) (lf 125358956118106) (lf 56628003266595) (lf 56628003266595)) (lf 113812943986883) (lf 141302345375905) (lf 3326245)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 16644882534) (lf 101716705222821) (lf 101716705222821)) (lf 128106595131529) (lf 7047258149)) (node (node (lf 10403111059) (lf 3539297) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 53331750412361) (lf 15973834954)) (node (node (lf 10404224882845128286226) (lf 13422362631) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559979) (lf 136903762043033) (lf 811059)) (node (node (lf 123705863954585) (lf 17047126068) (lf 123705863954585) (lf 123705863954585)) (lf 6644342851) (lf 9298167940976811344028) (lf 3482023))) (node (node (node (lf 1122439) (lf 3424579) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 113813212455107) (lf 13208364209366475784230)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 1080961229026328720) (lf 8265082710607389065360) (lf 7584129069)) (node (node (lf 2214830107) (lf 10200743953) (lf 2214830107) (lf 2214830107)) (lf 68723570860085) (lf 1794139) (lf 141303956185305)) (node (node (lf 55528088969251) (lf 123158724870216) (lf 55528088969251) (lf 55528088969251)) (lf 97926681079912863791333380) (lf 123710025195679) (lf 3211535))) (node (node (node (lf 1679517) (lf 3195211) (lf 1679517) (lf 1679517)) (lf 3288703019) (lf 663629) (lf 136904835916005)) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (lf 1387137825643986964) (lf 46734814781461) (lf 132507192090799)) (node (node (lf 12684861589) (lf 123155503644696) (lf 12684861589) (lf 12684861589)) (lf 139100905971869) (lf 53332555817045) (lf 141304358887647)) (node (node (lf 125906229469349) (lf 138552693194836) (lf 125906229469349) (lf 125906229469349)) (lf 8412670172896167501956) (lf 1585320401457250336) (lf 3522841))) (node (node (node (lf 663569) (lf 3539287) (lf 663569) (lf 663569)) (lf 3288719403) (lf 7449731147) (lf 136905372803241)) (node (node (lf 119307280507017) (lf 15301640197) (lf 119307280507017) (lf 119307280507017)) (lf 170428463366166) (lf 52232641470535) (lf 7583965233)) (node (node (lf 14966595743) (lf 131952670539816) (lf 14966595743) (lf 14966595743)) (lf 139650796044462) (lf 139103322218715) (lf 141303956250849)) (node (node (lf 127004935774371) (lf 17047437402) (lf 127004935774371) (lf 127004935774371)) (lf 8486466157489704943750) (lf 9445746397716005126304) (lf 3457321)))) (node (node (node (node (lf 73733) (lf 3522871) (lf 73733) (lf 73733)) (node (lf 128105521225897) (lf 16644915306) (lf 128105521225897) (lf 128105521225897)) (lf 8560226109437932765320) (lf 15571132612)) (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 62128917192781) (lf 130857655943338)) (node (node (lf 120407194837147) (lf 14362001415) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637226) (lf 136903762026697) (lf 2040039)) (node (node (lf 1008894837821472912) (lf 119859250413626) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 13624713411) (lf 1826911) (lf 3178761))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 129206375243971) (lf 1908841)) (node (node (lf 117108525703317) (lf 3359091) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 8855446076609772716176) (lf 8389435437)) (node (node (lf 4093911069) (lf 14362001425) (lf 4093911069) (lf 4093911069)) (lf 4094074909) (lf 12765570287955625000986) (lf 1153058409375531192)) (node (node (lf 55528357437477) (lf 131954818023496) (lf 55528357437477) (lf 55528357437477)) (lf 125907571876035) (lf 122610245099679) (lf 3326223))) (node (node (node (lf 647199) (lf 3342673) (lf 647199) (lf 647199)) (lf 401453) (lf 14027432139) (lf 132506789404873)) (node (node (lf 963857191877664902) (lf 3539325) (lf 963857191877664902) (lf 963857191877664902)) (lf 103916265447573) (lf 1531270608053633044) (lf 131407411994831)) (node (node (lf 1302559) (lf 131951596797976) (lf 1302559) (lf 1302559)) (lf 1135011022429847708) (lf 68725718605909) (lf 17114718399)) (node (node (lf 8412526040113556504708) (lf 125358687682646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56630151028807) (lf 123710025212065) (lf 3277083))) (node (node (node (lf 1712273) (lf 3490139) (lf 1712273) (lf 1712273)) (lf 3154468903) (lf 14027448523) (lf 9150666052579048063144)) (node (node (lf 119309428007061) (lf 15704563818) (lf 119309428007061) (lf 119309428007061)) (lf 136901614182553) (lf 1540282755446358038) (lf 132507192074417)) (node (node (lf 12819095703) (lf 102266661453876) (lf 12819095703) (lf 12819095703)) (lf 4228358193) (lf 121510733455517) (lf 1157563659344281824)) (node (node (lf 1035923583015338118) (lf 131956428636256) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 40136939708425) (lf 7181475939) (lf 3260715)))) (node (node (node (node (lf 1122437) (lf 3522875) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 138554572243056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1663051) (lf 127558718357668)) (node (node (lf 46731190542357) (lf 3408231) (lf 46731190542357) (lf 46731190542357)) (lf 7583703085) (lf 132505178595533) (lf 7584178221)) (node (node (lf 102815008776339) (lf 15436144742) (lf 102815008776339) (lf 102815008776339)) (lf 104466155389082) (lf 123709622395033) (lf 1892567)) (node (node (lf 2886000675) (lf 128655343566906) (lf 2886000675) (lf 2886000675)) (lf 46734143692867) (lf 53332690001999) (lf 3326217))) (node (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361715875) (lf 129207314800843) (lf 62129454243913)) (node (node (lf 7822122132367603810436) (lf 3506547) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 417811) (lf 5704933395) (lf 62129856929895)) (node (node (lf 6241624093) (lf 2031761) (lf 6241624093) (lf 6241624093)) (lf 68723570810925) (lf 121510733373595) (lf 17181941980)) (node (node (lf 95119098552483) (lf 117661971955796) (lf 95119098552483) (lf 95119098552483)) (lf 117111747322053) (lf 9371950412022486253726) (lf 3195157))) (node (node (node (lf 1695879) (lf 3473749) (lf 1695879) (lf 1695879)) (lf 11879686315) (lf 14832771277) (lf 128108608430249)) (node (node (lf 18143619751945) (lf 12080685108) (lf 18143619751945) (lf 18143619751945)) (lf 101167217803412) (lf 119311307415701) (lf 9372026984762366017742)) (node (node (lf 6375612447) (lf 98967321215016) (lf 6375612447) (lf 6375612447)) (lf 4228341807) (lf 53332555767837) (lf 141304359002361)) (node (node (lf 56627600613411) (lf 16644751446) (lf 56627600613411) (lf 56627600613411)) (lf 56630687883331) (lf 141302345490593) (lf 3391779))) (node (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 13893198023) (lf 9150666052578913616040)) (node (node (lf 7969822190145161576596) (lf 16912523388) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136351858360472) (lf 14967038103) (lf 141303419117745)) (node (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (lf 175926021685296) (lf 139103322218709) (lf 3219847)) (node (node (lf 57727649128485) (lf 126459138850916) (lf 57727649128485) (lf 57727649128485)) (lf 12101532526851584983048) (lf 6913024067) (lf 3309873))))) (node (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331913224) (lf 17047519332) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 128107132035269) (lf 6778806341)) (node (node (lf 82814444134824463330082835) (lf 3473761) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745452199) (lf 16040845519) (lf 7181459499)) (node (node (lf 50031738724379) (lf 11275395112) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455804051498) (lf 119311441764505) (lf 9445818464106941382832)) (node (node (lf 6509830169) (lf 131953475846196) (lf 6509830169) (lf 6509830169)) (lf 4765294659) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 188423) (lf 3473729) (lf 188423) (lf 188423)) (lf 1400875) (lf 58829979607107) (lf 13208364209916567371814)) (node (node (lf 83418980840616371454885892) (lf 3441003) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849705) (lf 132505178579145) (lf 8389484589)) (node (node (lf 981871590655615122) (lf 16912539772) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107771) (lf 9150593986187843240088) (lf 16712016089)) (node (node (lf 93469629776035) (lf 116561655005256) (lf 93469629776035) (lf 93469629776035)) (lf 55531042054213) (lf 123710025195735) (lf 3293453))) (node (node (node (lf 630829) (lf 3490121) (lf 630829) (lf 630829)) (lf 1053944579064430763) (lf 5436448843) (lf 57731139051561)) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 6107586579) (lf 132507192090855)) (node (node (lf 10805813397) (lf 116558433779736) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 120960977551514) (lf 17249067247)) (node (node (lf 125906229436579) (lf 128657088397396) (lf 125906229436579) (lf 125906229436579)) (lf 8412634141899923931268) (lf 53332555735073) (lf 3408153))) (node (node (node (lf 139273) (lf 3424599) (lf 139273) (lf 139273)) (lf 12684992677) (lf 5436465223) (lf 136904835899561)) (node (node (lf 1261025489527668744) (lf 14228168788) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170428463464486) (lf 118761551593620) (lf 1974385)) (node (node (lf 10805829787) (lf 119858042454056) (lf 10805829787) (lf 10805829787)) (lf 140200551866543) (lf 105180088500219139439820828) (lf 141304224751857)) (node (node (lf 6912532515) (lf 126458467762266) (lf 6912532515) (lf 6912532515)) (lf 8486430125394151096454) (lf 9445746397716005191888) (lf 3375401)))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 138553901154406) (lf 128104984289445) (lf 128104984289445)) (lf 128107668971721) (lf 6778560549)) (node (node (lf 84672462880915) (lf 3375461) (lf 84672462880915) (lf 84672462880915)) (lf 16040452263) (lf 62127843434569) (lf 15973834922)) (node (node (lf 10404368998033204142098) (lf 13422878792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559963) (lf 123709622493385) (lf 679987)) (node (node (lf 123705863938201) (lf 109963645616186) (lf 123705863938201) (lf 123705863938201)) (lf 6644359235) (lf 9298167940976811278492) (lf 3514795))) (node (node (node (lf 1237127) (lf 3457347) (lf 1237127) (lf 1237127)) (lf 10994736881380318609451) (lf 120410416455883) (lf 16040927463)) (node (node (lf 117108525670547) (lf 3408241) (lf 117108525670547) (lf 117108525670547)) (lf 1080961229026295952) (lf 8855378520966094717072) (lf 8389533773)) (node (node (lf 1946378261) (lf 10201735192) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 51133398278171) (lf 141303956185273)) (node (node (lf 29140078338083) (lf 125357748158536) (lf 29140078338083) (lf 29140078338083)) (lf 97926681115943859833552900) (lf 140202833862863) (lf 3244303))) (node (node (node (lf 1679533) (lf 3342667) (lf 1679533) (lf 1679533)) (lf 3020251173) (lf 6241755205) (lf 128108608659657)) (node (node (lf 84023517438318590189256710) (lf 3441021) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464594523139899412) (lf 51132995510293) (lf 140203907735783)) (node (node (lf 14832345237) (lf 125354526933016) (lf 14832345237) (lf 14832345237)) (lf 851282596235411612) (lf 53332555817037) (lf 141304358887615)) (node (node (lf 125906229502117) (lf 17047388244) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 1585320401323032608) (lf 3162395))) (node (node (node (lf 1187977) (lf 3359067) (lf 1187977) (lf 1187977)) (lf 3288719399) (lf 6375989319) (lf 132506789159081)) (node (node (lf 119309428007063) (lf 15301910628) (lf 119309428007063) (lf 119309428007063)) (lf 101716973658265) (lf 52232641470487) (lf 13577312605488242360368)) (node (node (lf 10671579287) (lf 16644374568) (lf 10671579287) (lf 10671579287)) (lf 139650796044446) (lf 123709890977949) (lf 1157564759124410592)) (node (node (lf 127005338427555) (lf 125359358771296) (lf 127005338427555) (lf 127005338427555)) (lf 1646665) (lf 9445746397715736690848) (lf 3522857)))) (node (node (node (node (lf 172037) (lf 3359035) (lf 172037) (lf 172037)) (node (lf 128104984289417) (lf 138554169589866) (lf 128104984289417) (lf 128104984289417)) (lf 8560262138234951729288) (lf 15571132580)) (node (node (lf 29139004465171) (lf 3506533) (lf 29139004465171) (lf 29139004465171)) (lf 3288719401) (lf 62128917192777) (lf 7584178277)) (node (node (lf 102814874558611) (lf 14362402902) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637210) (lf 119311307448473) (lf 2040023)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (lf 13624729795) (lf 53332690034775) (lf 3211529))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 129207314784459) (lf 62129454243941)) (node (node (lf 117110136316053) (lf 3391859) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 5839167571) (lf 13429734147099646853164)) (node (node (lf 6241394717) (lf 15301640209) (lf 6241394717) (lf 6241394717)) (lf 8389107765) (lf 12765561280206010400794) (lf 2072701)) (node (node (lf 55528894308389) (lf 16644636744) (lf 55528894308389) (lf 55528894308389)) (lf 117111747289283) (lf 140202699612367) (lf 3424531))) (node (node (node (lf 9961593105864873607174) (lf 3375445) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094009381) (lf 13758980293) (lf 132506789404841)) (node (node (lf 963857191810515078) (lf 3383707) (lf 963857191810515078) (lf 963857191810515078)) (lf 103915996881045) (lf 1531274456545656852) (lf 131407411994799)) (node (node (lf 2214846491) (lf 16644243480) (lf 2214846491) (lf 2214846491)) (lf 1135011022027194524) (lf 68725718605853) (lf 17114587327)) (node (node (lf 8412526040113757855876) (lf 126458199326806) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 56630687899719) (lf 123710025179345) (lf 3178785))) (node (node (node (lf 1204243) (lf 3539291) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 14027448519) (lf 8855486620552901755048)) (node (node (lf 101715631349897) (lf 16107217008) (lf 101715631349897) (lf 101715631349897)) (lf 101716906541208) (lf 1540278906820018198) (lf 141303419314385)) (node (node (lf 14966579351) (lf 109963242962996) (lf 14966579351) (lf 14966579351)) (lf 4228358177) (lf 139103053766861) (lf 3162371)) (node (node (lf 1384489) (lf 16644833376) (lf 1384489) (lf 1384489)) (lf 12101532530700077023300) (lf 6778806339) (lf 3309867)))) (node (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 17047617648) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 50032947060803) (lf 1892455)) (node (node (lf 46732801155093) (lf 3424615) (lf 46732801155093) (lf 46732801155093)) (lf 7583703081) (lf 123709085573321) (lf 8389484645)) (node (node (lf 120407194820755) (lf 15704580202) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 136904298930329) (lf 139654621610198)) (node (node (lf 87650737709102135901454371) (lf 131953878499386) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55530236715075) (lf 53332690001951) (lf 3178765))) (node (node (node (lf 110512261243017) (lf 3375433) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 129207314768067) (lf 62129454243881)) (node (node (lf 7822230220957683957892) (lf 3539315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 6107619411) (lf 62129856897103)) (node (node (lf 10805813403) (lf 2080785) (lf 10805813403) (lf 10805813403)) (lf 68723570810909) (lf 122610245001371) (lf 17181941948)) (node (node (lf 99517145063587) (lf 119860995244116) (lf 99517145063587) (lf 99517145063587)) (lf 125907840344261) (lf 1843297) (lf 3227925))) (node (node (node (lf 1433759) (lf 3490133) (lf 1433759) (lf 1433759)) (lf 11611234469) (lf 14832738501) (lf 136905372803301)) (node (node (lf 10330320810210796666888) (lf 12483338298) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103366241058964) (lf 121510330671253) (lf 9372026984762366017710)) (node (node (lf 2080595991) (lf 102265856147496) (lf 2080595991) (lf 2080595991)) (lf 4228341791) (lf 68725987057741) (lf 141304359002353)) (node (node (lf 3154452519) (lf 138552827412566) (lf 3154452519) (lf 3154452519)) (lf 56630687948871) (lf 123709890961617) (lf 3178789))) (node (node (node (lf 5570207763) (lf 3342687) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 14966972619) (lf 1925227)) (node (node (lf 7969822186296669536392) (lf 2080773) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 999917878962077846) (lf 1153054011731804368)) (node (node (lf 2214846489) (lf 123157382692916) (lf 2214846489) (lf 2214846489)) (lf 175926021685280) (lf 123709890928797) (lf 3227907)) (node (node (lf 57727649128457) (lf 128658162139236) (lf 57727649128457) (lf 57727649128457)) (lf 12101532530700077023240) (lf 6913024035) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p2470634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4442c84f297d306cc19982b505912f9e15982c8912b134444a861097cb2f2c2794be394d60b9a54ac637074e0fdc54a84d097c3061c1bf4bdf853e1bba5eec2410d252f6e56984d090b7230c42d4bd9887e1a32449c8c31125217e42f888b100e2e4a3e4c8c30f912f5e1588bd716392e262f9863b1711210e461884297af233c40782e8902b20ac40a4bd5839a186a5e9c33705952f4635d868e979f0f5c5e6c4f30c4a2f2e5348868919723344658b1c979310743464bc78c7a2f161eb8bc3892e0fda5e0c7210e7d2efe38a86e2977b193c5164bbb897e165c5dcc3d716fa2e942794bb78cc228b254bc85f152e0b2a5dac0f505d12ece38682e697630ba453782e68f5f1ebc02b4baf8c9618525d6c497030e173a5a9c4bf0b2e2d62444c88b1111219e007812316a5218e56d82c88f27218c3c988c90e711e2e24b878b10cd2eae196873897531d4c3464ba796ea0c5a5d2caf511012e8e35d8704968b17cc5a24ba18e7206dc46a880905912e7e371868c973b02dc0814b9b8b961ce45cccaa911052e5e35e8b958bf618925c9c2b105912e2e0488b8a97231fac4424b8f81620b7a5c6c2f9016e0bf25c5c39b09cd2e260db8610970f1bc43464b858c9a1b8a5c1c4d114fa215a5c0c09f05992dfe0f1862696fb125c2e44b7b8f2622d41588710954b078c3888627154a22da407c8c3101d227e461889e96f306dc1648a9114f12dde190830881eb21ac445881281df03d4077808e90b3219446688b68f131e2442c4b73896e0f5c1d384f314a6134249ecb7312792dd618f873895ef2bdc5aa4b738e2625025b8c1e316df0a7c1024b6d8192061c27a8b6b90c61e4c44085ca96d32bec1654b67896e2d8a5b2c1870b952d8e04f8b5510ae03243c9886309e92d6e5ad82ca96c312dc2684b5f892e2d762cb85c896b72bd43ff4b59819213d25abc31f0e852d5625b84d296a7110c2a44b518ebe1cfa414c75f0e791e463c88828969f1e4c45a8b3c961b061c5864b4d87ae18a25a5c0b705bd2d260648b4786b60ba25a2c1e30c512d0e25d84bd14912d06072880b9016235c3e24b3f8ece1cf259ec2b90e212cee3ae873c967315cc39e4b378306026c070477b918e1dea59ac18707091e863d080569667032427b425784ae094c1c24b3181920baa597c89b07ed2cb60c0836307052cae04d82ca956b027c55a4b2986420dfa593c2b306420b223cfc79f00912c9625b8b23813e134a526c2b70ef31de45264b2187ae13ca58fc8d30f1e134a58ec3370e7108ae04f82ca845308a411585350a62041c085842708462922425c8c510950d4e1ca845707950d461a9804b06a12c6e25487089633116c30a4b1794ee110258ac45f07892c4e4f7850913a92c4622f83ca961f26ec3238a06961b00dc0734b0b93c214144e747ad8af21eb2584c51d0bdd2c1e1ad837e960b1c24581c2850dfd2c060e086168f131e2444185ca908b22cc4224aff838e185a57ec26700a123c631a86650cb223c257dc31f0e7d2bce57988f895f3230c4334af794a613ca57ac8d710c51e2e3c585c895e71c4c47f4af184ce0b72577c29f040d2bb631a86530cbe23c64788a8b11d92bae1a5873e95d30f5c3124ae7868a2b962b9874291d3073454e47b591d223e23c3c0570f0e1ed2474c0c911d12b8e24b85cc9137226c46b883e95c32164466888291d31c5c4744adf8e1e135256ec3450e851fbe3c887ee8fd7230c3f54adb946a1ce256cca9b14f12b5e0288ad58786186a545c01b00322a2a51aca3510052b4e51a885a95a317cc3124acf8be618a2566c28d00c91e2e3c588849597208c400c8cd1001224646688908f97222c3e54ac9877a1382563c80b11ae20823e7c8c50f9d2b160bc83708fa3231c3e84ac3868a0c5a560c2d70c352afe00d801715692af636884a30e092aee0e686690c2d2ae63b5873c956f0f0c0284ab5896e13523f6c3270e711e363c687ec956715f4558c7610e792abe38887ff11ae22d2556c3b709c12aae2c2873c955323344654aa7948a1ffa552c78911392a8e1a2873e9543073430b4a9f8ad2150a404c79110112a7633186168f1f1e3c42f4a9b89aa225644a88b310b92a6642f8a979116201a54ac8411527233442c4a9194c22012547c3c10c392a362a88738951717cc30848178f26205a544c019002e0b32423c78f108d2a1e2be873c950b0f7c27984730c492a0e2fd8710950312fc2d083df09e51fd63ea88ad0fe929fe159832d059129f646b889a94f7117c0284a79874e184253bc4590e7929d6120869494e7189c100889b11ae1f9a538c231063129be06680cb147529b6173862714d72044534c8b31141299e04884d294b71e7c52d4a65862e05e42a14a638246150a530c78d1129297e06482e894bb078c1734a5394a6218a52dc6ad009129663a3873e94af1e2440082ca94ab02642694a538f26215a528c61b0c2a199c0e84a47800a06e452347ad8aee01423d0c7ad0efb01243be87a0949f1af43134a4d8eee0012525c43f0d2529260028a4780921ddc462879e948b235c4054a43868e1d0a520c43d147f16dc2a04a3d87ca10e41cc4a3b83ce07a451cc00500ae1dec46387ac946f1eb402b4a358f16233a519c3950d1928c60d4861a945f0f0430d4a2d87821852515c0b709cd28a60e68618944f280c50686371435) (ReplayFast.packedGroup 6 0x1b4233802b036e12e463185f70bf220f442b88611056202429a853117ce041c0858447183d20f62fc85f70be600ac2688b55074e026441e4c63897231861598c5f8e22202446b4c5d9002235a41ec3e3000a20f2614c5590752134260fc32914912ff63e88a3696f312fc27a48d78642235a5a2c9fb13c2165c4f64b1585720b9a588c2330d21284e4fb855113d1120e23c8483083124ae24a84910f41249e20284090e0524960ea869f1115248606484f8923f27ec2a889ec923b0a2c14781a692371a7c50a491784821a3a489c17701a901d623c8074921f05cc092490b9432242634f8a0691df23bc509869f1401241e5038973168a2842482c4870dc623f602f85ba91ef017402c85ba91eb03d417548f382ee035a037c64514050116037804491df1a6435489fe91d71aa450148e789ce053c27048e384ba1a3a46dc00d11b5237e02681249187068c46148dd836e29fa46dc0b111b30b7416d826703a5235e15981b7059123361ad837c918f0eec462c43f0731230e12f81d091830ae41ad81e305ce22fe563837c917b078c1028b590075004e47b8012917723ac46048b991ce22fa45ac8fd117922ce47d88ba915b240445c488b91ea22d243ec8e3116521d646e88ac90e32364445481f91e621f20eac8ef10e901ce46d8870805b237c40f401d803a00b2010c02103a9019613f8072808b00740224041803a0102021c01d008500ee033803a8073019c01c403d80ce00f201dc025007500e60128038807b009401e400b80160192004c00900c9001e00380648027248400948c1922e004a45fc913002522f649380129177249400948b99256004a45ac91f002522ce4878012915b2424009488b920a004a43ec91d002521d648d801290e3241c009481f9216004a02dc05b0025016602c8012806300c4009402d805a004a02ec05d002500be01780128093207c0244005903e00123f2c81f0fc91e7640f879c80af21f402b478390fa1e0a3cdc87d0f351e9645687a48f0b22b43c24781915a1e023bfc8c10efd1f8646087e08f8723043e147bf91821efa3ccc8c10f312136463884c8f7b231c3de47f1918a1fc23eec8c30fb91ece46187b2810f230c043486f919a2ff20cfc8cd033d21ae46688709033233440c47b991ae1ee2415c8d710dd1ea641587a8903b20ac40e47cd90561f323d8c88b0f6120c64458874905f222c435439191660e42388c8bf0e2120b645e87108fbb22e438847b9916a1c423dbc8bb0e210e4641783908f6720b41c847b190620e420cfc7dd033d021e3db80868f531ee404340578f66015a3d2c7b100ad01263d480488f471e8c02447858f4a0122002c78500091e0e3c180048f031e04002477f8efe0012537c64716f128ee0138a6e8eef00a451d44b580321dda259c2f5185112c617a8c1e819f009c06742a180d60a820c4c0690311029600b80a4814f005c05341bb803206ea1f0c02b07c10f8e01583e2875b006c1d643ab80360eaa1d7c01b075d126603684988077005401d4039802a00e224dc06d093500f600a803c8147005c05141d584be0752039c07318b9008e0118b1487db008c588407580ea12ca019c03307d90fa601983e887d700cc1f543e780660f9a1e4c023079101160168044895f01d425a44ad80ea12b2157c075096102ee03a84ae803f007c05d40bd803e02f205fc01f017d0aae03982aa832301cc157407180e206420cac071032901060168040808700b402140d5805e0352069c02f01a507ce01881f281af00bc06b43c580460f12060c01f01810ab603982ac83af00840eb419380e2064a0f8c03103e107d601881f48797008c1e543c780460f1a1e6c0230799074e01081d283a300840e84c27803e309a5f6c45717d90d4e01183528fbf06fc0e482448eef17cc2fe85ff000a06ec3bb88c50fbd317612e82ac98b705442c98c59809e0d5a62bc43d0a812a0e21e8692916f233445b8a8298ab10f43464c538e0211ec3844c518d761c0236ac43d0daa1a32627c43d0911200e4618802989b072c30b4c4b84620a4a624c68d08ae1852623c173062d311611c83148f571eac02b4c4387ae304a5cac3d7172931062b0833f867e1ce213ec27d04f60b9a61fc09b067e0b2a61ec13b05951e9e024887d0f4d30ee25f84f2987315444df4c378c2a0e6c1fb4c35852a0892605cc0b138530ce554886498630e5c346477b8ef6001241bc8c1106d30be11f8314985b02441654c2b90a620d64638834985319c42908734984f022c0a080be83ab068c0ea4c25807e03e2611c3cf083130860d28314983f00fc2908100983b097c18a49c78d3e271a60dc1e70bfe189a60cc2410629305e1da86149827304c3124c0d939230344e648a191661aec450862a982b12fc4df4c138e1613da608c3bf0c29303e02b87ab0f2920ee462883a981b1aa44e14c0b8d5227225dac0c906df2ed4599436d86de017c1b64c0985160912603c5870b0a01422c1c5810b060142602c59d0b9a119c2794c03809a013c1a74c0185ba0b640a680bc97ff0ae41ad82e697fb22dc3884a6d8bf629b25f1c1e317c61892566c03115992fee15386d30e0d2fe60db83a711292fde141870097eb0a0c3824bf38a0a13925f8c92500c92fbe3898b3d8e362772504c5f30bea282242ccb3d10b22d623d5c8c50f552fb61ca844297d7)) (q (ReplayFast.packedGroup 6 0x34861e88d0a9a3f061409d85ca9a3b032c3bf4d1b8d2e286268cc50309c1033e03c80ce9a2f141c2724d158ae61392689c617035229fa688c4570a8d343e30b861b0cca0f1251aca35175534361e084e69a1713042794d0997562e642e4492b80da24aa683caf5107d34165d58c410abe1ad43cf4d03896e13ca680c82b110121e643c83290ef931ce1908c7299ff14546754c3d987a150267dc2610d1d338630d8cdf91861a4a667c4950b911ae645486b898d3154c6344cbd942a17d45014cab8d2e285264bc32117c131a60838534987b05cc2a34c398282022c00f4bf385660c845f083091032208a195c2b3065630f2595cc99146d21e6159832b1655119e1598cce883f0cbc18343f980720ffa197c2270d1d014e029898c84a30cbc128830687a7198430b4153815e054a1d7c455095906ae1938be080a7119c0298973065a247c5d588c9102e0acc1ad89ed0612041c08583af11a6222441588cf101e200c4fd8be706520b2c0d58a2303f20f4c63482e887a724fc49488ff014a1c5c3dd87c113c21de43c284bf083e14c21d7ccdf13f50e2e2ad8c3883f31c5c5a2415f8efa1e8c41b838a81b7052c081405399c225cc49f88ff13f614b41598467065a0d6c65580530ffe2024522881711aa0c241838bab04a2157c3c287d505d202060af8081021d014e4e78a23195624fc47f82b3065a2f9c16588dd140e014c46788c911a6203c421881711120c240fc80db197a338a0fcc07b014a1eec3e782e902be043a029c32d05660b2c0488cab127e24a447f8bab0a96157c5f984e509d2278428c85150736256c4dd8093006e33a426083d110f20ca43d387f717ce06ac1598309060e338c029816119e22faa06dc55f012206a44e783af161614544dd80370926173c06d83d3073610040fc82ea87a70f4c1ff83d7192e28421e9c6350c310ebe273839b078226ec01b849319f50e2e67e8a37091a0f4c1fc84f307fe182c1c583ae87f312341e983f899fb05942ce8a3699f710043208ccc99f317cc31d861090f3206c4218af907f2170427945678ace1e1443c4073801201ca67bc009116532ae159832d1882233c4648803102e32aa67ac8d31112172a646c55f191933ce24685cc99e31a1c11647b5802e00543da80e299df10dc2564ced900e1f2c0714ceb87821382674cbe7065206ac5244ce78986020427a4ce587761382671c2b306520b2c3c2807b0faa043a670c46713f625cc66fc55b1756233c401885b127e24a447f82b3065a2f9c65783290596237451181a903560264503871713c212dc5b087dd07360e3430c87790cca1e7c66ec3a51375336e3e7879e94ab12f452a4cd994d21eda66bc5f314dd3356358879e87431eac1d08a3688cf119c4c643a18f3e0e843bd446788ce27ea25dcc99164612ec25e877a99a71eac51b87af0efe1e7c64c83a0834b06941214cc581961de2650c7e90401119e6508cc508cd33463cc81dd0076080a667c321197533161ad8973144624fc49488ff0a5a0c8438b89e1198a2f9c0d48ccb11ae281a665cccb0c2d333638a8a109997197c3268a1f07e22842662c32105661ffc4038801148a205c3c7882305d20b9c1848cb306fe0df406581db025a0a6c662810e999312dc4f04cc7952e2d52662c7d30faa1dfc3c285590741330e082854284e709cc13d820099831eac51b879f19320ea426b43a189760e842684cbf89a20e6c30d47f5821e1fd41164cbd82be0ba265dc09f17c232e656582ca996f08dc3474cb5896e13d2659c32103020dfa658c4b70fb932be159832b195b028416540318016001c0184cab859604bc1844ca991861a3a653c0370801329632586169947280c34b8a1a9943119c5128b39139d327e38b89bc993b11fc5f64c9b8c9a185264cc55d0ab21df2194c2b306511336166870b099a1842553caa711ad2f7e24b8bde992f193430c4c9599121bfa649c4c70efd32460db8b8b912220043088b8b0599119e2338a22991f07840ee8a38991b124c2e44c37908a30da645c39b0c29322658c84ac86530ca4640c1b30591119e38b8466962f2c5c63dcc070e792c5e39f826704c2186c34786930776120458b446788ce32045128c7b1445321e44485c898f72d144fd89e1139e12dc63d8c848453206c4398229060d321639e873f0c2a117c641c1510b1532062338a23144a2d144fd89e113da12fc4a0890118f631fe30b873d0e7e099c6034c7d8352185a63dc65f0c9a199450f8a1113760f5c2798af51102307c5be4c7983c62c5263bc5fb179d31d632f861698e70a7c1be4c7189161aec37f4c6f8782199430a4c6d8c9e1852635c3bb0731317634e877c88cf281c17f8467168a31744f04c6981b6172a62ecc5d13d9319e05287810f81317662e898c98bf042c5244c5d92e6317451282b3097e317c25f85f50e7a24f44808a19180e235c3ff873f10560984298841d0d2531762a5873d144920f603680690b99119e62e84670e262682233c4670e2627a44fb859713b9119e3898a03139627744fb898913d220f44b743f1853e23021f1c3ad000a20e21c7c38f08ce134c268809907e211241f14c65857221ba631c697143931764d2898d139e317450343e3875a20cc41d87790bfe0f8a62ec9ed12e62d144f0883d13f5307e2a5873c907b12e42a68c5d10ca220c27985c915e6) (ReplayFast.packedGroup 6 0x1ca43958a250126281c30b8d5312b606a41cd82b10586250448082f7066e07040e5827d0592273c3ff83c107860eec57a89bb00a222b41eb8b33015e12fc272857513d9354e0498a070e52185c0d48a2505620b0c38a8a1105ea25cc46181e3066e0b243ff8a4505ce0d641ad89a5063a0c54676c2671aa52c1e2ca85e713f509f625b809f152e135206fc4ab0831024e51286a90e2a1c5c4f08b690736080c17a895b01920ac419b8a1101be024c16587ff148a34f44008823100e1f2c57a81b9036207dc49f892911fe1acc13e8ced13760f5c5998b3709862c1a676c7150e2e27845b4839b040607dc1f7803d19d9355e1c9803299db1c5438b89e116d20e6c10182f512b60324158833719da0b2a236c4ab0be1024e0dc81b1019217cc158893f125223fc04d80931aae204c4518d3d05d21acc30683630f461df43bf8a3709820f74312846d08e60e4443484fa9aaf032449f892911fe2c1a6a6c4bf0fb931462ce8920960f20bc2f986b30f461e7c3bf84c107ba13ec3d8846b1a8a060e437880c81bf27840648a25066e07dc50885f307360ac449f892911fe0b2440287ff100e20045308a4515ea1f2c411861105d634f417486a90d6a1acc31c862103ce0d8c13e803d01be1df43cf8a3701c6024c3bc84c1072211ac27d40df8136060c06f427d866e1e5c3cc877d0ff6060c1508384840728442f98605056224fc494897303c606dc31d8cf9111e226453e8a450fde241c31382eb04060f5c1ef827d019a03245834b6985621c5450887290e4a2da45128d5d05ea25cc0f18d4d066e0b24402878d14d2185450385f30c761aa41008627143e0a546284d5382860d5a5b4c7150e2e278439487250e562da46a94d558192256a6a9c9731a9a28440f182b10e7e185418f8a07059218ec402878d14d2080c6aa89069aa30f3c1eb8d5296d31c54508871713c21ca4392872b05ea2da26a6c1a9036e357a5b4c2b105862504480895b019235346b189a516d21f1c40682e906b235444e78d5701c20ddc1654b6992b635344008b689ac70ac41ad83211ac30ba452bca571019357e30c8a069abb1cac4ad8d4d0e2e278406482b105861c545088729144a2f4c3ff8d57148a273c17484e711ce0d6461c8d591ab70d6c4d24d59862e0c74130835697a70ac45e94d57896e1ffc4038af50f9613dc0718d55879e0f5c01a8d53882e26ea6a8c4e709c230e46038d4f862e098418e4d4d8122027c27389ce9a970c9c1f84d4982ce17a26a3c33b03060e126a2c2e91a7a0d8c3d54d438e1a0b226a0c16d00e1291e0d88a469a7f17e415a886e95330b2c54c84d282cb059451b4d3d85d209e41754d3b89820f4427b4ab789ca139c0a88ab69a7319a401f8416949f17ec5274d378c261182017c009001600ba547c661151d34d632f86149a671c241318616975f0f0c5d74d31897214d2127c19b049e08b2098c1310acd347e3e6886c9a0b1a6450a4cf58f9e0202678c78f105933a614c837c99c7100c1c983c699bb15a42724ccb95321352657c1b704053106036806b0ddd30fe0a385f097e70e941fb4b998ada1cf2586c02b004e13da583c7ab0f2a00ea46ec04910a9233634b8a02915315f4675487991ae27923b8c50f0ad233aa029c05313190cc6312870b09e50ca62b083310e710a6e1cd8b60852f061c1c141ff8bfe077431341fd872a115c1e3415f8a8630e4274405380a6057c66541fb8d52281a0afc97314460cb449f88ff13f60acc0af8a07036e237440287ff100e20244008a61102e1f2c44488d510462eac6208d050f9e1fc40fe81fb12b507f64fd855b139e152c28c84e1073633e466641fb93f6156c4e788ff0abe24fc35a877d1252061c0d58b3506ba0d7c51b81fb161614542ce8cf3137507ee4fd855b139e1ad42a8854b1a5a1384048839b01ce03840ff80810c220c2c2fc8cf082bf288c4fd81fb100a1ffc40388091002211457a87cb11aa208c5d58c410a9627ec2ad89cf0e6e2504480815f12b6146469684e1015602d41dd83c3115a01440e286170cbe1dc20afc54b13f6156c4e78cff1376157c1968973127e24a447f803703fa2c2c0d58b3506ba0d7c14d815e83fb152c4fd855b139e33fc4dd8d2d01222c320fdca2313f607ec4e7855b1756233c196897314fe06a4698885b05660b2c04c8caf127e24a447f84d10fba0e6c1c6861919d2199466e41fb852e25cc5118a7f03520cb41598d291376132449f892911fe27ec0fd85191616256c2cb859f0b3a30fc0c381fd0abe124c5d58b990b9d07f643c8ce3146e0d745f941fb94fe06a419682b30596024469489bb12e627ec69684e717560e6c46788d510861e4446681fd03f610042e28b06852f1cdc3b886e712e6288c53f81a9065a0acc1658d29137613241948605127e24a447f89fb052e1464585895b187e024c0c38cf50abe1e9c67488a909820f445f586018c021ada67accf517550a5e048832d12e624fc49488ff13f634b45d58d0911a62354249848d11121e4468f85cb119a1df40c08297146d34b62a584e49a5319945474ccb92e6014c5128a230ece287c190829f1a5a25cc3b38a1f053e0c84694897306422f9c0d48cca9a6312dc697c71713c134b65038d2911ad34ae3cc87a29a53200441188cc9a4f341c1fb415d8b9205742e74d2594660f12691c4b909a1))) (q (q (ReplayFast.packedGroup 6 0x163649e814100a1162636e80630dbd06b62c4804d0b19006600c81ac948f006452349418056250263bc6bd18ed10b62168df8850f18f46b8416580da0592049c7130125069614381a49ba3068c6e84e51927a0024003800b103d318e6318a169c9f02ac0474acd927a2b32018c0090061393607087cd10c12b6e56d8b929c97156c724cc8b16c1391e19b8b929c8b2a4c5b04e438d4a1e82720c8c3062938fe17782dc9c7b0ac46c5cd8b114938ee0d181d29c73303c01c4e378a2e139271ac35b035531461ef8c5084e30dfc1c28271054138ce338841a91830c9c4604e3185620baa717c31f05b5329e1588a5e8c8f191c01b8187053e125c2e688850fd6210c103860f194d38b653d8d57083138ae12a825b070938a63cb803a9c4f17cc3134e2583ae069a711c27b146d388619d85650e71387e2b183a509a1342e14c8d0a99ab1de466a4bc9979214c270ec6070759386e39282da95df192401b8aee9c3310fc2a04c778c7a31da6ddcdbb0b99385e15c8b4695bf027c56f4b578dd62d5a70ac1230635384e0fa821a91bb02ac29541338266237424d4e1190a6126a5e7c4b7179d383e6df837e9c1b048c2a34e0b853e125c37788b1113e2dfa704c63d179d381e44888649c0b0ae466c4e0390de203452f4e0199161342044c1010206022406b4dff893617326fec0b709c937ee20c8d57083530c661880329bf30ee43468485073137de1a283149beb0b646f9c341068601426f8c23f0db61a3a6f7c317063a05441308050866329f457a83309bdb0bc41798040992713146494deb8e7a160c6f4c3470e7d379e44988031a861842646c4ab0a1e179a09acc8d0b92172c24681350f41379602488ab0d6d18263048d429aa7354c2a14ae1814237845708b54925f24bc004800b000e21c26c6c2b11b19378e15882e69bc306142ae85ca803f053400f4dcf92ba260c4c383f112e9373620480229a170a743d048fb870e342a101c8fb04051cae47d872a805f23ec0174afd91f62bf255bc8fb156d00c647d803095af23ec56b4b1791f62c5a02dc8fb00b523de47d88f680b323ec02c405d91f60172603c8fb180d160e47d8582980323ec60047ad91f61eb2528c8fb14a1014647d80508977027c0c38dcf1b9a039c25d87970079377e0a881450631377628b801e9bb7145c07d4dd988ae11026ebc265055937560a181249ba717ec3ee4ab98afa2ae26e8c25f048511a60a2812682cb11a40b24c8f85b60b7c17881d2948f0ea41d18a4688df01c42f641e18be606b40da81e084e713dc23784f483c3323c51b820104aa1df20dac1e104e6189a0d6c1b5035a292209ec4b709aa06dc6e783a3059a0b4415b813d0efe096c3d14dcf83620ad41664a9b8192038251aca3514fd1b5e36b8ba28bef191c1d38a9b0bed373619981b905a1372e1eb8ccb897e165c27940dd81ba0e0a2fbc1b719961c3453c439f873e17dc3084dc9830e03826e3c55b16c1371625b84f69b8715046e0c4870d1936fe554882284f31a0c183426f84f209bc1be4dbd8b9e36ee37683849b7312dc1bc4db7868a0b7a6dac5550e71240625c855509a523ee47d89009b67125c3774c81866632026d8c3670629094e19982c904a60df23d4c0990f5136be3ae873e91f71c4c47d4dad8ab62eaa283c50709cd36ae2ad8b1c9b5334ac01c4da78fc206ea6d2c8cb1045368e14883709b4308fc1b3831c9b3f152c2f54d9d8ed22e626cdc2b106c603341744cad866a32b2594c35b165136663b08b989b2f05a406b4d95866e027c2ad8d9299e716746794a97813e2a5c5924d938596200c4678b1c9b2319ac6b34ccb836e191c6654d8f8ae613a26c6c5f317d5362e40a82ea80271a640094d89819a13d26c3c5b90a8136162fe8a3a9b071af42fd8aa499670d7c659444b8892112c5b04d81827a0dfc09b813316a904f609e813916a92d5e5ab837c9aff02641654d7d84f609643d04ba3847e1a3a303ca9310de181c26842058be6078c58a88110f1a211453482050802189c14a848b174535ee2fb85f90ef1332e1d38a79059a1c2c6654d79952e135a1f3c06107cd35de2fb85f9149135d62f6872d0bd135ce416882f166535c61eb8b9696b712dc04f8b5b16b135be08180ff02d2064a5dcc4b7177135b634b80129ad7061c3c48b249ad3018c1b54d678d52004a6b2c0a11ac70ea41d18a489abf1ee44644d5388fe151a692c50109c934760f185fd1a3a0baa63fc2f318f702dc16d4b6989ee2c1e5e586289137226c1ff437983c603241eb8641006e2ccc434886d0f1a1f3440a820501ca0de41764a7b8cd6106a4a0c3dd07be28e2395c34b069a0142101c73f0e7a0d2c1a68a7a81271c54508871713c21ca4392872b128224045b4839b012631ec4ad82f512e6078c63f8203140e2c1c4dd83bf15fb1cfc39e861702a22bf2583c9cf07360fbc1eb8641160e18a431585fb0d7628646248d24960f12dc44e88a31526211c4178b6107ee13cc2a5848b0b822c1a63fc39b128224041018c7f140d31ee0498b690e2a284438b89e10e521c94064839b0562354c63d89cf096e027c13e84d510ae218452287cd05d20ddc0704c7b940e17cc4a08901167227b425f8d5d134a1cfc1a38c7a9abb0d6c0c182e89aa70e6c4a089011aa631fc4e74d5385622bec13e409396d21c54508871713c2) (ReplayFast.packedGroup 6 0x3d8620484e49ebf260c4bd8985050e25da105c20b1ebb018c030836a9eb71a645104f5981fe04040a380be9eaf17ec3134955933e261c4fa846712a93d564e484b713b5354e4c984b7132118ce2db85448417018c1058d53062618cc30986630c963d0a319c20b002218cc33583c708ae28fc5ee8d53061e3d52319cd53061e1d0c319847f1e7f2f747a94633841618cc6a9830f1e7e150421e8f558e863d2a7a9ca1514061a7c5104f3f9aa6046c03080110b6e28fc2178475078e1024206866f0e363cfc7a8c7650bcd3cfe028819309ca2e340448c39038637d2319c20b00c601847a883710cc216dc3688f3f0c653d461a98a3f1e893d3e3088a029e9b018c7a14f4b921628927a4c69f14053d1e3338f429d9f23bc5124c7785e23b3a4c5c2f105b125c65028a0f12e2262c1bac2b106e9082e1058f44941327844dd8a1f143231dc50849ff941227fc2fd89fc9e8b018c03083709e8707cc0d34f419e822782682cd0514353d064fd8dc7139d3cfe3098063002215042a1871d085e0c4c1e281a70cd207ca79ec631034d3cee2d48f3996b63cde3b9873c9e6b0b6416f82ef0179082e2db8f350e26082a79acf31085e3b12798c545061e1d0a105cf310c263cd46a983c107860c4c187811b0e3219ec0d38051041609a279acf310c2616dc03187191e6a19a40f981a70626150a79ac011078a115c2a04f3385620f5c72c4e7b9cf6261a36fc2b10dbd18ce3098011078a115c22d854509120c4c1f48633034d3cc6798830f1aa53cc638c86750ce63cc46a983bd0626046c02881bd04d2082c0d34f3186a63cbe5ee8b5a9e5b20344ab8ca713b92d6e4778b5a9e57280c794ca1b1e4f1aa45104f2580ba33da791c77705cd3c8608d87170a8616d478fc00719ed3c761b883169e37359c0ea4f1980a23c5e21b868c9d0b37cc742416f851a0dc2046c16f011a035a78ac3d7096e0fdc423882c9de300247784e598bf63962789cd5317da151a788c7050dfe09fc12e866305553c3e5b084d109722742786c2370d252c262558b089e17073432886169e1307241704da9830a061c6d44f078f2e00e2283c0b70a0d317e0838c5e9e0b1d7c7684f0395261342780c3bb0c29271e4e689c7138535b60ea8d6d11153bce19b837e9ddf3bbc7794eff8d32289277ec6a914493bee30b8a069df33bb450f4ef7883a14c277ac5d90bae1c12779c179090e0a44778c007001622b2777c48702f20a440044eed94323bae34b8a069dd310fc74e4ee78026222a772c00b000e002445d4cc38fda0c242a58cc2855b088c110826305593b8e02883c309c13b862898ea109c93b7e0e7861a8bc7011407f80f90bc6148a745c5ad1d153b7636682a70e053b6e0648dc897e7112c5f94ed981660b6a76bc5550a6d3b5637c82689da7150c2a0811b086e01426cfc337104a233c1bf8b1d02fa367a5d8c80f0fba17f45d84acb86fa2b2c1644d41868e31122f8c5f11a82179a768c73f0e7a16143954297853e0a5a767c1bf05b12a1e3b48a869d9b0d6c183423d847a0022765cc070e853b2618d8171024d3b1e03183709d8b1d0c761c3491d830d1c0284ebf88461e8275ec75f10523aee39f8eb9868e301a75bc2d9171a0b7a75ac76b1bd53ace11a83149d631b2c36680069d5f02ac71b4ded93ee15344f4493d927a37b26f7c93d1bdd37d649e8df49bd724f46f54203927a080a395c93d0e552bf649e8afc956f24f455b4ad7927a2b5a58bc93d162d002649e8008800f24f4003400b927a002a603c93d180d160e49e85828f5b24f43d64041927a0102021c93d0085014649e805088d30c6c18a817108d13ab649e85750ae20142755c14918f53a5649e8e9499ef24f40058cf697e324f42db85b917e12fa63bd8be90ef93aa653e8a451d1e1c341754ea78bd617bc22e80ba9d4b2e5c53582e89be724f46f94c47927a0d241a3830f00a21eb421b854480e724f40058072913305e462347ef87aa12341ff437583c618ec2f981b70c22223c44c8a450fde2024173820106ea0b22693cd2709ed3a8e27284e90a1e0f1a750c93d0af615fc0284e9f8ae2151a74ec6930d1a0a2c121402d927a0024003800b00593a6e3aa868c9d330a241214e97927a15dc74ac72b0e7d3a4e0a782da9d2324f46088afc9d1f078c320862897970f5c1438bcb09f13a36008843b04893a2e49e843700a215bc08a85429cc705bc7314e89828e01c2743c1791d013a1608d831a9d0708e43474d718cde35c2740c1710a8539fe5428bb09cfb0ce414e837c9cf71a644c24e79854a1c1273bc8cf10b62d8273ac175011d38b6716893d042601021d7c475075d39ce3808e7184ba0aaa737c267062939b615c89749cd705d41b54e698a9215040a281249ccf012c2c94e65933e1aa44cc4e63811a04925e1c64313c70e9c5e1402f927a001c017438b871627042aa89e29cc308ec18a4e5f88ea11541574e5d86a615242a0814508be164a72dc3a31761396666c8b968f13061c3c48b229b93027c6e44e57832606540a3803f01fd395625b8beb0e220f7c1ee88151761394e144868e9bf312dc31b83d7074e125c6938b2081c30ac4064809f030e297c40580e094af295c52f4d83927a00240058007116935c601f822298c70a3c018c93d00612d6e6318a04871f1c2c1c746df8c7e360a36ec2b116b5)) (q (ReplayFast.packedGroup 6 0x398c6e780fb056226847d0c30910323cb2773c45f1a1e3de2566cd9117962b342a44b858e7231e446748df890e002a1a4c3490416237c29c8ee702f20daa46fc8df06d92a0e11b8a830011237e105834911be2e141d98f8989be3e227c7c0091f0d3e267568755196e3a6c729853d06d639ac7b34f879b06001c78d4f67811e0162792cc79119e1fb44d04c79901e26844b78c791419237e22f88de97eb0a445fa48df83fa237c1e3434986920db26b3c4ff1cc615221a4c20b069215cc2b48d670b6e3d8c2db87590ea205e47c48f219b0624960058009000e24926b3c20b1ace3a06007839506e5359e6c8820b08be0f1c6b3836a9b2301840b88bed0a91359e1058349080e15cc14882830e963e1a1a4c20b06a60fb400783490a9230fe3ab836c912f225c3c789cb16c227725c2c3ed06a6237e00783738a920d260a281710249082e10588df06e60d243098e53170a0eec74383c10786359c6c8847f00ba3a6432f864d01761b8c347823900a21c8479087270b7630fc2724d919ace394c5318ed30a86017411c830f0d1e09a437a862f0dc5359e3ab8ed31a2308e43aa868e970b237c1a48e5306e6082c688817908fe2e1433283b511652e16688817911be0d247298d6704163e6c346848700162e1474c4d1191be0d24729861306e6082c70c8a630a823a046884d678eae0dcc1b488df0692394c309820b1c32298c2a08d1180ba10dc6878cf698af37cc16f434986e6315c3a1834706920c3c688805098af315c74383731ace3e3c23f88df04163d9c1d981d5116a36447924f6783fa151c18986929acf3a1c1b988df041638645318ed30a82075411c81fd1ace1a3c02d805d1f2a33da6b3c20b11be0dcc5318e1900b601747438543061e1d0c6c18ed30472386434786c91acd315e1b988df04160d4c7b38e0d0a82315c3468759090e002c1e4805d11663e5633586590dc5315e1488a3300b50dce74388df1ca6315c1b94e99800e22ca62bce8711be082c3ab8e530a86315c092804b1d321a3c3aa8372970b197c5c24c5798ae001a798cf9b1e620f127b0c5410a8607f45e58f609f1f394c46f4f7b9406262430888911e593cc60278e9c9dcf0a4434648df8416237c3098f8f1ef63e54773873d0e860d1c1a4805108ae3cc43a883709dcf082c46f8f7b1dce0eec7898f9f02461d5c4564ee78416237c3098f7b1f2a3e3c7d0865f0cca3e6c1b88e0d147e002c7738d829f43082c46f86131ef63e547d08f8f06e13e56031828905062fb4706854700b60c3c08d83b91f2911fe003847f1c193e861b38bf11f3f298c50e85409efb3df45124f9d9f162892076c0ed04353e6e22b839507893e666788b609ef73dec1b64f979342262415983089f2b09a40284f93943226ec50f89e114220f5c25b85fb0d7a2f327bdc7571ef53e4677388b49f1f01845f68f6696ef0acc5bb4f8d80a626927c5ca191efb1a6450f4f7b8a8615040b88acd9ad22fb246fc8df04163c4c0918a1d061e1d0c7438f4b06ce28fc0058f7a943b2fb41ca805c91bf237c7438acd1e261cf45e58d15081207f450e8540959b2b341b6472d9ec61c14396876e959b082c7898171159a16dc3ac87510b563d8c7be8f8985063e1e3828b5a9f070bbc16d4f63880e116c2564acd91be3c4c0b88bcb0a82115c1ca8f6291bf237c1a98f831e621cf43a88acd1ece0dc27c1cf8316b53e1678d88b49f072b347a983531ece277c335866d07920f34005804f0a82121c3908f8185561c127bfc925116931de0f18a4e959b237c1a982910506151c187874313be2d6c38287211ea5237e1a98f6704162b347bf88df06e52676029899d13321a5c4cf48df86a63d9c51f88df18ee15127bfc3531ece0dcc1a98a3f11be18cc7bec00b000e3dee4928d829eef1a7c0ea48df8016001c46f83ca959b0d4c2a08acd18ee0db27b2cdd50e8538960a1874298ef1d4439e4acd86a615045668b5a9797022c7b24acd85060a444ef8705143b1d441b649df880e116c1e6490b809a013c1aa420b84163a1c00489df051a394c485428d8c260a32485c9df04163894743800906ce3c4c187874302360a0c14482910736287438a8acd121619b45ad490b921625c2566c71500221c845668c770cee0ef402881c304d12b36335870508b60f1a50ec9df1e260c3c3a18f5293bf082c743800905122b347bb8613034d25664dc8a17141e277c50e895901922f2a7bccd0514413dde729805f1c4a00440068f13024a3d940268f639ec20f1a712c20b00223d8c71286131ed60a34004812102f215145f6843704820f14347864f0cc21b8a146c28d1eeb08ec0d34f6b86ce0da40044e259ec6082c00883cb06a60f240278bdd0a8205e40048acd04760d9c7b586711e962b747124f6b82f200241b3823b159a2f7479f8add034e075c3378ef89ed3286c6558a029ec7082c7b486131ec62fb4729800902f2394c74080089ca70a447294f639ec63dd40bc8f6a9eeb151408a8f6b80122b3414481a69ed3082c7b4840700220f2c1a98f67009a0024148868d1ed60db27b9ca251ee33db45034f6f944a3db63548a1e9ed70034092854500120a0c14887510e0a1cf45ad4f6980220f1402684571ec73d8c7b3c17902e215127b1c00d024a151a732cf6300a639927b2c14102493d8e02989a2969b27845088b4d1375) (ReplayFast.packedGroup 6 0x39b25f1cf131a2a05ce0b98bca97830f7427948cb9196288a46dc10311b6365c07f436d8a820db41a9495983fa0f1c22f854091973d4c414874f8ae60fb22eac5b70b723c822e8c007024913f62b483ec86db15047b0806117d90d2638c81fd078e0f2433c804d08b6117c74f8a3f1b0e150409280070da60a9c146c7490e09082e1ad89a0805f082c22f8349005e0a34007839502f236442e88613076a0eec32f864d0cce1c4c3a78371008a152c1ac863509fa0c7c1878df3068e152462d87270e2e1ca42ca85d501ae04044ac8739119e227c1b68f5e8e9f1eb47ce45d186920a340bc820b0ba215cc5ad8349005e0a3410585d10ad205e46c8871306e21c846f445d186920a340bc802f0416117c1e6866b0e2617445ad86f5868e2f022e8c7ad1e950a3601783490416117c108828d0ba2184c3268d0f1d5a1c4c6e645d1851a082c22f802f04220d2467183cb078e15cc75684070cb237341b38369189e232a146c02f1b221c4c146837086db28444dd8a1f13c228644b985fb07ae1af41588be2851b0d24017820b08be0db43098d0f0e26137c2b4828d1bb50db6105845f005e084446f83ca8423197c33583c6805f0d24105845f005e0e541c981791b22084430983b506da1eb42b683470e7e13f400585d1095e1dcc37a874f09111746017834902f23644108861304160db43d6834709fa2d441b8436d805e0d240bc836d1ef113f6144828304d10db61088613069200bc0bc8d9107260e54105845f06da15bc02885d10a920c4c18782690df613f21b6c2110416117c1a4802f072a0e4c0bc8d9107763cb41b3836d001611e42518549028a164a108c349005e05e410582111ef6237e2b98b5a82f30e543498e5314660c4c2a4817911bd3dee10589df042200bc1c98395069236447bd87ad068e3e1c623c7ad068e15b46234f8786ce002c2db84890e9e1cfa7bdc21116b51bd61b385b70015084601783950692082c37a8ead1d32082c37a857307360d240178395072615a42ba84df09b23ab41d98d9104223cb63b78de906e1084600783590c6a0d9c38d836d0016064c06b86fb08f21c642a4867913fe0c4c1878269035208440e480fb1ef53a6611c86928deb0d244ef802f07260e541b68a2289fb3b541348bf50dea0dce244800a86db0d9c1b4800b0b6e1b44244402f8692082c22f802f0ae63ab41b9836d15063a643288dcd1ef10a361a4820b08be018c146805b0246023c27e88669d33082c017837308be0db45418349078e19742b98ead1cd737345ad4a838cc619bc1e348cb95063e1a1b6c36d06e6082c0178ead0ad20d2422f88cb078219ec38e83e71bb60dc46c8c1791b21376e031805f051a16ec433805a9197082c1a4802f1d5a15cc1b6867516b60f9e11c862f0d1d0db6105802f0ae6376c32583c10ad20dcc1b6876f1bd21c7c46583e706e137a60318f6317e9376e105845f078e19542038ce306e600bc2b9856906da1dbc5fa871f11970dc40ba817909fd0dce105802f1d5a15cc2b4834908be0d9c1b483730782232c3288663095e1c6c1f48f79150639aa465c34904160db4017836906e60f0402285690aea064c26f845f0c26315c17c81030e3615cc2a58359131228844658f2c86e7082c0178569069215d41b4819306ce3ab42b984df06da117c2a583590736338c1e3840d080e1c6c6f4826704be0dcc6ed81bd16b639ae6278e989bb71c6433a43738cde0dcc16d831b05fa02346ed4de98e36315c6f44c4f8b6e1b646274de986d20d9c1ac837316b608e4541868f0db23a621b9c6550cde25c417c810306e531e6364868e86e727744c4895701922f5a017c20b06da0d2422f83ed0046100c327866106e600bc2b7805118f2373672982390d1e1a4c21e86e2805f37347298955005e10f434983130a9100be729871f09fe05d40174dcd9ef234463d68347188f1dcc39f4acd9bd21eb21b9c20b07da008c33086690c260d2422f8acd06e615bc688805086e70d9c0c883731b9a1eb4623823904d137361b483670b26046c2a4843d1e3d31e62b68f78959b3de43d683470e961cfa4aac5390d1a121c371436d89b237321a4c36d159a082c1b9871306910dce29c87590d190d26566820b06e60d242b480231b9a101c729895498e726845d5898892ab0dac0b5874b0bdd0d261058acd06e63e2456683490c26082c22f80231b9a103432786690cc23e94729835905f20dac735816b020231e441289551322258c4e48c7312f1255663c882512aa26847d1896e9f4b1d2c6b48e970b250dce007843f06e5174e4fd89cf131a1e244ad45d18b52174c2e88bf5001530fe2b78050959b30fc5664e8180b63c7a566c20b1d022b32752c9cb134228544ee8a0d131212dc5b085fb056633c26bcc9cb1342255c4c4809f056635e26b4c14f02a20b7a566c36d159a35a438d87130e32082c756857309be0d241e086130c6a3a9433d4f5f9ebe261a752cd9106b20dac144828304d20d4416e82ef134228544ee89b7141a286c4ab83d7057203247524d6984162b346c885691f4a35a47b14b85970a28827d2cd9106d60a44141874b0e092b361a486130416008c6e6840d0c9e19a43308acd06d93e8e63989889dcf069c02d4acd88be343c38d8ee70f5a15b42bc8acd1b220d640c9836b00c60a241418bed04d2152418f872b020a)))) (q (q (q (ReplayFast.packedGroup 6 0xfc44b94f219f26273a773c72905b93a0607686670c9a197c6f48e77965e28926a5c1731e262fb40308bca973f3c6c1238b9e965f26945088a1f1a9625ca2f4c0ed0cca193432f8de9004617a433286670c9a18d438b8b2e9bd31c4c0764dcf93fa25ac46b89829b83352c4b44d878ffe29145ff4b85896e2252105c2df05b20bcc05e40ed9446082c0768b850ae6008c334864f0a960e6c38d89a1141a25bc4e589dd17fe39144064b8594461c6451180ed0416361c6e083c10e36137c2a586130736268451089dd1b9e198c193835b17092ffe0f18bfe9b9f28344db83d713ee288431a867b1436125c1fb8841108a2aa44438c730b9e061c71f89569b871ce4193833712e92d2615c8b489b83117c2a586130736164c38d8a21139627745b0885b119e35a46394d8781da0e6c38d85691396277451089a10a96332673b87ec965f269450c8a1112e61dd415c81e30bf62cbc3db4ba98a2637f2597ca6916991dd666489ce8e3f3c443474247887a370a11ec23d048d1a2e21e8dc08bd33e6c1e28f310d1a1a4c78d804d001a3c8403086e28b4f3b8417e40ed81da288a206c5a70e3d0c2e21e85a90a81091e3478c631dce1b8a076c20b01da1cf43a1882915621a2c12386c70e361d242a084570e561c64082831f073618d42f48409081a19a418546c78a86151c2db8bec86170c7c6e78d91020a050c5e5808d03260c2a345c0ed0e7a1d2407687430e7a150c2a0814308ae014413087470d1d17a64d089b713ee28344ee8a1b092e0f5c1ad83f7108220647cb44b586b62dda185c0fb13420d6c7d0425584aa1bba13bc30b061209dc116436d896a350a076c0ed0b72082c07782470e32017c0308613073618d46c3854308ae059c08f85b500b21aec345871b0e8e069c7a181d90cd202ec2f689b713ee28344ee8a1b092e0f5c597862a848f16e40308bed0a8103be2dc80611b0e150c22b8bed0d9216d2076c20b005e0db41e180ed0b56150c0778a411bd2090e0038119034b39b402840ef8b5615047bc85ab0eca17a4364875a81db082c1b683c10c2600bc12382430e321c6c5d4867b14821dd46f480070db639b4363868f0eb6069427280650a7e14ac07780ed011d37a677a8cf684870db41238a411ec6082c30986c90d1e090c2a187491e21090e364868f09fe090c6f48ad6848f3de4105836d0782198c0228f1317961394309802f048e16cc2db852b1ec61d243a9808d0e0a3a0456b82a50ba13a060a1813f05be03e617c80f8848f0f04331864b1e260414309854117da17a438d806303e6091c56b8125001a092476a831f1bb7268450a89b712de28344ee82b90bf60f5c1ad8e8f061220744524a8387ae3a3a487c9c5137a2c844d3436d84161c641b68a41121e2a0c3348dda9bd339b42e842438096046402d82429bb728846a4c9a112de28346a58a1a97532ea42a04a839f363cc478d8008921f198436484ff1e6123062db8e8086db0db47bc424797da018c0258119048e069c50e45e997da0d242db875a86db082c330864b0cc63e6c1e285410a8e013422d85b70ba21b4c3a48705052a28844d0896f11822832105cde90e9e082c1b68c3d03fa1024203873d0bd21dcc2d68d490a8517a66f4874f06da30f41a981fd0812345439e806117da10dc2dc87471bb50db61b685e914450db61b68de90e9e082c54186730812243c3a183bd1a2a1cf47b0872b029a1dcc1a7874d19f5243e3a78353121e1502541c36d1bd21d3c36a8a831ec22f8e38e87190b750db66f4874f06da3cb42d585a90b4e2fb42a3817317c63d7c38f4be397c6176439e4f5f87960f24026804f0812103432e81251cc6003439e87430bba0d3c07d82fd11b13cb66f4874f06da082c79b8f258e921cf2790c125047a121c2a246c79e3610dc27f868f04661b1a78dc68d05161a4a2f4c4fd0b5625642a085430812101c1a985e902ce3d82786c6db1621360e6c18ef58db63ac627f805a921f0fb41e58353009a013c2a3890f001a3a7274fc541087a13947b08ddb00be1b8a736c6db04661a3a6c1cd8300123c6a6f4c20b1e55365e65b805095071b541f683cb06a6013c3498c3d047a3a72465c1c905b10d262408bec8417232c105874f06922a0c337804d08ae25642a38c3d121e3ac4346434991960d24204820b0e9e1cf43a186f11d3e0ef468a872b029a238e67d834e8e5b0cb418544ff847a1a3a105c20b119613fc22f83ed09be3ab427e83c71506101c32a88e300be1cb46cb853d0d1639b46f48059011e236406882fc9bd3070c7a14d979e1a016408f85490edf05dc047472d8ede1cb2471c76f0e5a1b3475886cb001222ca396c8e30e0913fe10588cb09fe2a0c337804d009e115c1e489590a8e05cc61e890f001a3ac4348824309ca018c1538ef50e5916d608a811f1b2e014227fc20b11960d2432a8403081237a461e835309ca13fc2da871e89ff150c0a08e6309fe1c7a6f4c8cb1bd21b3475886cb19ed37a6465834908123a7c1de84e502e610f46f44e9f86a61a32736c053134137a6347823d0d8e08cc78f46c780a2090c057805a82e715040b98546869307f433c86c70d19082e1a48a2108be1c64541854b04163c921a4c3490cde101c20488cb0d921a34347843706a613946ed87490e0a09fc7384ddb8a863d842c6808b1b2f32dc02c4d918562) (ReplayFast.packedGroup 6 0x1a3a1f3c0ef1e6200bc076865d07ce176401780ed0cba19f433c867d005e03b410d853f06a607f420484e5029a356233ec02f01da03bc10d86650baa3e6c29f831d04721c9c6ac814d156d0f9e2ec80ef01da197c33581fd0a8e0c4434886c907cd1766076802f0e8617646228ed28caf1b8c7ca864d03f9176607787130cae00bc0768c190cfa176433c467d8cae00bc07680ef0c9a17645cf4657805e03b460c80ef0e260f9e077865f01da19ac0fe81d79c1a017402d8c3d1de103be07780ed005e075c32b83e68cf338347c2465d97ba14fc1f443e781de03b40178c1903ae03b401783e68caf175422b85d50a7e0fa418e8239047e01440a688b30ede11fa1f3c5d907cd18c627f88b28bb314fc18b45d58a8e0c44349440d8b72048c6d0847e83af03bc0768ed30472150c0908541087a00bc18a8a6304ce22cc48b891d001103be51185d9081a03b401786c7024218c4077866f03fa28fc00486d3047607ac153829281df18c407685d9081a075c10d802f0cf2101c07788290d8e046c2ea86d304760c541ab828d854a0a32077c0ed005e194411a8e6f01dd10360eb86130bb210343318a2301df03b407786570b6e16ac3a48f631f0d195e2a0865117da08d47a6440d81da075c3188f791e6e1d0c1a3840d0ca315042a1845702360142318c0ed0bb200bc31885410e921cf47bc46318d8e046c22b8051046a0c541a38f788c5f0d843d545d981da3e7c64e83e683db290c02841d783ae03b40f6862f122d07b60eb80ed0dae1c6436a802f03da0f9c22b853f062e0c741308051029a3bc40bb8f6687cf383445941ed83ae03b41f38ed283af03b410d85d903da195432b81fd078e3c4c706804f03ae22cc318874306223cf2318c5d91ea507b62ec80ed005e18c4789812102461c646b686510cba256479c81ed0b5200240f7823b041e3e22328cf13023619f41de8051046a0c541a38b5a8c631764076821b07960f241a9804f0cba383461e854103ae1c646b68f3b03df23040f780088bb303b430985d91e260f0c09081230236014431886510dbb08d40d3465180ba24922ecc64f0ca20114076864b0c26086c1e28f9b009a38342a38541017e165438c871d0c623de439e87431e6e17642ee831f06220be408181a710e222e443a86dd1175249631888c1116523de5088973137627841bc895a8dbf287c36f89728413082414945f1819239321f4c2410639086e076802f07d2086c22f84df1d5a0fb66f98c1d18ad086e10d872707d2139405885f101da086c1f68add005e24944ac87130e2e23dc10d80ed07d22b741f6802f09ca24940fe871317ba3d2a492c0b101720fb449245f187d2086c2888cdd016202e40178ba901da0fb456e892503fa0f1c22d8b8d1f0a1db42f84b8d95ba2f742f8876d16b524961de866b1d3d0fb630983c30e5237d210dc0ed15ba0fa410d840909ba0fb40fe8f7487db184c1e18c5684370fa427280b91bd200bc0768add04360fb4058892512b207f461e8f3f00ba2f8a492c3bd1be6014418a8317046a08e41188121116a017449243ed8c260f0c3288b8d1be9086e1f484e5016222cc07683e9005e2b746fe84e5017202c41f68f2f08ae0ef40218679187a3a0410d8bdd147e3d2a797cdf300a20c5411a82391efd0fb630983c315ae37cc1f64e819e5e0f0c6f98051062a08e411a8f909bd30fa427280b1017237f40768add005e3a046f48f7b0caa07f41e38959187a116c45985a91f261be42f84f7b805e03b41f48add1bd2139474080b11ef607f433e8959187a16a445981bf03da23027bdc4e51d0202c405c83bd1be6014418a8239046a35b26f4c4e51d0202c46fe8f7b1bd207f433c804312b230f42d488b3043706fc004823b03d60a9c18a82d5043537a627280b101720ef46f44f7b9d0202c405c8f2f8ce60ef474fcdf300a20c5411a8f849d0302c405c83c31bd337cc02883ed9d020c521f4c0ed005e0fa422f83ed004637cc332831702463a7a1f4c0ed005e37a47068add07d20f247bd866b1e5d3e4e00481ef04763e2631782929f0f0024460891d05021c127bdc3e901da2b740178de91eeb38347bd8f529e5f3cbc7c243e981da00bc6f483e90cbe19347068add0e263b9c7ce43e98c2603b40178de915ba0fa46528f790c5e1a32460cf7500110fa6076802f1bd20fa44608a229ef72f7445948c181de19841e2845b0c2603b470685410ea616dc3a488c10e0a3c440048281034d3d462d58f509ebf1b2478c43e981da2b740178de91c1a0fa47bc8ee797ba0174627c68d1e361b8a1f4c0ed005e37a47068add1d3e0f1422d871b07d23de46278f1b17ba016467b4e9f8c260efc6f98c57062a0c5c2c68e81846a22ca6f4c45706a637cc3098315062e315c091858d047208d450e40ed9bd217a43a78f3101d937a6076871501da3a042f48de90cd608440fe8e9e91fb018c47e4de981da3a042f48de903fa0f1c74fc45f0e4e39960b984e49bd303b43388de91ebe17a473280ed1d023a7c26f8ead0e523b9c13382da9d3f102474084e51a963a041de80ed0812139405c805101623d7c2f48de91d3e1c5c47b8905196d3d7e0768e810a2233742f484fd1ebe19ac0fe81729ebf37a42f48f729d0303b42f483c90cd637a47b945e981da3a042f48f438e422ce2798c7210e793cb64d28a11143e)) (q (ReplayFast.packedGroup 6 0x117c07680bf06a6081472e856f0ede014205fc0bf0e26004c22f820501da184c0f685e9072a02fc32c86670022003c2a48145024a0144030805f189e09240c88269095f0c7c79644078e4e1c8475342178b3a28ea05fca230026101c3d681ed0bd202fc070ca331496098452c40bf944607b42f483b5005e004c2a5820501da101c2bc856d072a1524731800f024a059c38d84af0cf6148c02f80610f5a004430982490dc21d6c39d8f3504d202fc10b80fb13962fbc4d08957131227dc1ad80e0895f0ed4291800f0736198c3af8b51008a080c18f80bf01f635e207cc04501f1101e0f680ed0026152c511871b07362884201c9cb134233244ee423592ca275c4ec81e31ead07b636b8713002600bc36387ad1a8200bc00986c70f5a353c29e86d7046a1b1c203840300261eb41a3820508be00bc52c8315091208c40f642358d8e004c3d686d70ada08d4076820508be00bc7cd83c5095e0e4c2a48121068e29641b9c37306291b5e11a80ed040a004c22f86d70cca3e6c2a4814500a23a6437a8f9c90eb1dd447b48719be6082a36bc2350026311c36341ed876a219c0f646c78026117c01786c700a2046c6f746c7805e004c11a887083db33dc09081ed00b108d607682050026117c017865f0cc619845118f9b078a00441c98def10ea07c40a281210016014436982a5189508467ab862b07ae26ca076c2350e26081400986d7042215cc2ba86c701da003c1ca8549111704940308c4f1d9d1b1e00986d7042215cc01786c68daf004c10885731d5a00bc1dd80ed0cba3e72108c2350026197c2b98f4b046a197c33581fd0026117c33682110ad23ab426f8a4b1d32098412f82df1f1913662f98ae8846b004c2b9845f005e08d436b8673076603b426c8b5a8daf288c00982350ae61b5c7a986c9146521d6368875b0dee122236bc02f0026117c11a85731d5a03b46f7853d0edd08d6009857308be00bc1dd80ed046a3de426ccead0dae3a6211ac0130ae60eec1e08569005e288c26c871b01da184c75684df0aea117c2a586631bde011404681230242064c07d88b3046a069c18a81d9063e283451089dd136e25bc4ab83d70e72032475488c88d8f1b1c5ad48719ef2197632e8e988edf3a647a9437384620dca36bc53d1bdd1b1e75682391d5a1a4c32ec53d1a9d196632f866b07990b861308692840b0b8438b82048c8f28444b98a19134a31dc5358bfe840b0b843898204847b3a645ad4205840a0b84009853b08be00bc11e87ad0ada15cc47e8647079a19c432c89551a9e195e4ce87210405191e009823d0ada23f42b9820505c2165431a864d0cca2554790423d840a0b84009845f0cae08f447e8647079a19644aa8f9c8c8f195c1028b5b047a004c756865d07660b84363865b008a137c26c8657040a165434585bb02ee05b407d8a1f13f6281c4dd89730c8e256a363c23d00263ab432b8205120a1b1c7a5465d802614ec017865c8d8f004c29c8a330d2208e4076423d8cae0814009853909fa08f478d8b5a8caf081417080130a72193432b89050d1a3e7232ecd4f01d9195e17086650c9a081400985390b2a18d42b485a9189e3c82102c2e10e261c5c00982e10cbe117c33583cd0ae63d2c00982e10cbe117c33583cd0ad23ab426f84d90cda011410886530a720e6c31a8a4b0d162e1c11c85bb02ee05b407d8a07137628444b989a51ab6256c01b820485f3263c4b08bff13610b8617c86d70cba3da436b801305c215b436386570b2a152c1da8a230e3227dc4e589dd141a286c5dc89b68e8b060451b471d868e29c236bca2300260b842b687ad0cae16dc2dc875f1ec6002c3698e7885c319747bc82e105f316cc51142e18026117c36386d50b2605440a5814f0cba195c2a58f53001e0e6c30983b50cc6192c291804505f23a9417088f301f60bf217cc0450a46165462b88f305f203fc4c489cb13ba2d9c4ab46d58b56288a363c65d002615cc32b83bb1ea519f629d8d4f1d5919e65c3873e8cbb195c00985391e361a2c00585b91445195e009853b08be00bc6f780ec83db08d418e401383da3cc400945d9817a236211ec5a90b5a002a009c1ed0e26004c1ca823d01de3e72146c265062908f60f68b3f00260e540f6871301de08f20f6c013072a15040098395001e07b41468547187a3d92146c013072a03bc7bc8a2300260e5461e85b301de07b400785471baa05cc1468f5287630d6c4cc428d8c260ed43258663020a0b7c51089a11bb60cb44c441ed80260e542a3811b051a07b461e802f144616dc0058719105219cc33a83b100a20d1c15187450e9a086a1dbc743076e3b020f6c3b903d90a3600983950a8e046c0778a230b5630f42db800b1ec60a3223cc33714dd0a367a983b900a23de4369828c87cf12dc590421b8462082413441ef88f2121c38240ef987a091c78d800a802703bc07681ef0026086c2a085431f3e194422b8bed06221c541a382670422018c7a38b5a843703bc79880ef0e2607bc7ce81ef01da086c0778013193a151c08d8c590421004e0f780ef01da00bc3a180131f3e3acc3284013993a383461e83e70b6e004c73080088027222c45a80130cbe3dda1f3cf9d047b197c7a541ef81de03b42ec83e714c615042a18ed302420c44133871308ae084421e80ed0cae07bc11e465788ae084421e805b0cae) (ReplayFast.packedGroup 6 0x1b24347826116a10c3e025830e8eaf013c7af43138eae0c4c2a14ea98ebe3932293c52708250c4e2da831306d538de05a8e3682bb1b04374815d146d3a9e11c8e751d3f292c4564e938132291a0acc15903113a162728e8109c11e763ce88389d0330e47894e799cbe0abc23d868c9ceb08e470a4e6f8a2e1382733c5770e790a8e03282a30d1e1a4c24086e29cc30d646fb4e4d9d2e1cf271dc1e70ef1389e28b8dfc9bd3273c4f087751f3137760e981a318b52a465ff89728c2318445488b9285130a2418b4ddb85661ee26eac231062935e63668b10899b224440084cd10dd35b63858a3b0c5124d60368067126a0f5c1ff4d6787ae24825c3c4a9170d2d0e0f48e2689af135c26880a1168534de1a088ca84373ab410d8541086e16342744d118b1234440044d1d80223ba2688c6cd09fd33de0de823704d1338e3f6899a999310dc5ee4c9d8dc239d40034c8d887e162432c80be98d73a4c0284c5b98b610dc3494c5b9d0a014255ec4a91579312e1a082a9047207241344c4785621f72622c91717b222ca61fc49b0b9130ce2c4800a985f20345ff4c1d9d5a3b4a230c437094e0ef42b88460981301a4035838297c7014c4cc4073800e01ca099c54b0f5a134c2e585c9049604ca5c6c72b0e852e266f98acd862e0c5408d8acc970f038455e4acd8472014255ec4370ad6118253fc02b005218a2538c7ad1da528f621b84609463097c71d4a2b830a173a4efc16713b304fc03849b389d2145c61c488b8ad232323aac6a50ef91bee05884e88c671eb43a145e38b5a150a23fc1cf038e1eb474e8743086e1caa219c51714550fe62fe862486af1abc3be42d390020b4a188c79907f10c3e05c888a85a728c453f4293865a0acc183423d8bfe347211ac5691751086e7568542842330cc58e41f18422288c070861b046a071c0f8836706d2086c23f8a628437086c67b41f181c2186c11a81c7039e08443308a2305a637cc11e86f708c207c43a4854283e337cc21781c70246048418881f0847b288c149831d047a11542a3429382460484188821b03e3198c0f88cf70da6016c14984330df634da169c205062a048c08d82450436014402d843307321c6c1f5423581c2186c10886631446230c16981d106ae08d40c8811b0e960c7211ac1d1001a230c24e8367061e08d415586330da211d4382449d8dae0c721abc9b309390b4e33188c31446099c0e28e15043608d418a421b86ae28fa108c6610cc6288c070861b04221d540e781c71d5a276416b82d304361d2c18e871b011a178c506896f136e272c5f78db912ad086e18887490435276610281230a7a1c6c3a58315048a018c02d83eb07311d563b2866311861d547568c5b13671d2c18a47558cc6099c3a58e408423038430d854b0cc6288c51089b3039e071c3aa831f1be6117411e8739119e227c108836706d20aac78f86d10e0908461088a229367198c51188c313660744756861313b126ce33188c31446098c13389b3157a390470a823586ce0da467b42118cc2198c31a831d024614ec090875b0e361aec36986d1046a01cc72881e304211d56102811b0a76014422e89df06ce1d547c049df862a1d6c369824493b3316c24ec31b062a046c1b38f6b00a20aac368849d0e0926ce33188c31446098c13381c504923854720836706d222cc00586d108721c1423b8c6a8cbb099c6e6865d0e852496566873c923b344479b48f395ba073c3d648b5887e0e643468485189d225e5ee8241034e10f4347828f0dc5222e75684e88edf150c2a0811b0866014237ac1cb0c351b860918a631a9e0c5c2a48ead0c26054422c85928daf046c0c846c789d237742704679947a0172076c8c301da074232cc6cd1745195e7298c2e8c2715ac61f4589887a1b2c346452389c213a405b852a8813073c62b43cb84ce3ab21abc43900b90c6621c800a8493013c733423d98123c4210dc54908b237cc102c31706360a24122419184ce0d5a076c26706310386009871500261c6451140bf801604842a4402f937627ec6d98a1e802700bc3898191005e0814076801308be02fc1e683cb0ce219641a985490ada15e400780e1024a0184627865681c3004c01781910dea1eb2017c0ed017e004c22f83cb03221eb42a5802f0e36086c0708f6884370f341cd875f0cde080c291402f81da02fc1a9801308be0f2c10281910a9215e4007802f024a018410d8c4f1ed1086e07680bf06a6004c22f83cb040a06442a4800f0af200bc092805f19c60f342048d670f5a152c10d8a4b04c219e210dc3cb00220e6c31a89ff0492225c75282030e563b540d48f4e805f03b405f83530026117c1e58205032215243d689df19c600bc1a38e99024208f433a85890912002c151821a847b03b405f83530026117c1e582050322152409087ad068e277c671802f047a1cfa291c89706e728344b78a031712262211ec6f106e506460c88713047a03b4009845f017e064432c83cb001e0d4c1028e5d0a9215bc445423d81da004c22f80bf032219641a982051cba15bc11e8050832303b405f801308be0f2c00783cd0812277c1a982051cba15242b78523032204940b385ef0eca3caa2f4c6d30eb5148e009845f01da02fc1e582051cba15bc1a98549001e0f3420489df0322049403081670bde3d4c5c38c4e83db0cdc4c441918026))) (q (q (ReplayFast.packedGroup 6 0x181e24b8a0d0d7a17ec49d892311f227745ca83d7096e228c44f8bcd108e2224458859f0b3a0ffc377869b04aa36a414c8b2b0b9d07c65118133043636644fb8a1b03e2181c33489b7092e07dc5068a150d7a2684009893b124623e431a835b1d9e27745ca83d7113a228c44f8819108e222445883ff0dde1a6c12a8da9053233cc2e785cd0a96167c2a18743146e041418f8c991f2e148c4e5460792de04cc10d89a1142a286c31a8403941a31145358c76843707c400989a10266286c506821b0c3611fc4c4832108060fc44b744038c361bd40e087ad1d3a10dc702421b83e2004c51184030db21b6c78f821b1c32150c2a0811f022a10dc4598f0700a1100e5118b85043707c40098607043628840998a1b141a3b3c2014607944204cc6a444039396277425b854b13420c9c39c88cf15f2216c49d892311f219a44db840307ae0e741d284f716aa181c5ea89888c0f01e425b83270e72232415980a10f7217fc66a41f182663da478b81f114461fd40708a0d140617cc0998673134226241598ecf0c0e150c08289b3139632c41ad881b16ed181e0f88f1713123b3c5068133143627744d083210566280c356867f0d7617cc31a852d0a9615cc4e58cb1096e181c1ad8cc71036209444e8b77060e33d40508c1b04d932ae5498b2483e3280c0998a1b03e232aa6b0c0a11d2533d606580991ac107c651181f1170b150421b85430ceb290470c85b504863c7a10cc81b061107c678b87ad196e092c2a58a2303e2272c5068a030be626840998a1b1276248c47c86350a5a1a34347843f044e22cc38d80770432277415c835b131212dc1908cc7014219d45238b848ceb0c841ad82b916c2215c3558a45102e1e7c5a38cf50609086651181f11b3219cc33a871b04312e165c98b85100a1ffc1d18a69148a2bd473f4f17940604cc7944cb199622772783c1c50c353b0676f87ac958313a456087429d172ffc4b64e5b8ae61be271dc13f032538163a185430287099c0a1805098ab10dc2a049b3936613823fac7471c9909b61be837f04da055c3fa45279e2e2e3210cce4d14461eb42bb85790e7607240708cb718aa01841578c31118a016416f82d9015208642934c55839239b462a80071e6933ee67d873e83e315cc0f84399890a12041cc805c883f15a420f4cfd8c263a2c2a0436586ca33f210dc6f5043533f62fe85ff0ef6250467e84f29be308f43d1424389fe090c02d4cef9d5a186c12f868e86ab1b6462a41758d1e09841aa410182d605d40804c659eaa31920f8c541086e150c70c85b503e10ca621b85b483e33d8437c4133944604cc194834719de2fc432c81f099df288c0998329068e33bc0f883470d9237c2677c133144633bc1944df19be232343478f1f04821d5a677c3470b1207c2194c9a1026619844db866312de283451183291d661c6c50a89dd0bf62482194c9a1026619844db866312de28345118a210e3627741eb82b9141a246c622835b0bf6203450a86c9065131165ff8a0c969f1d7c59c492187ae246e5ff8a6b1d1d1d5e1b486e100b11c7e364875719de1c7a2e8c167027e17423f7c99b064e3cb23a8c4b7116d10be21780508de31b24104441f8a8613a40b88bca8413394c3478dd10c3504ce5118133068e288c099820917e219647a9431397e21b4c1b38c450cfa1032104ca230266288450182090dc20c4c3788c4512350826511813306ce0da478f8a211406162448d4133944608243af871b13ba2ce44e584b71342283450185f3127623e43738751083e16542d589f705723acc099441f8ebe2ce44e584b71c0a107a3a8c2090ea2280a099ca150fba1ee45f5888510ae0f5c1ef86a1026620a23a8ca230ebe0d6438d8b390c6a3acc414854b0f5a2bac50685f313ba272c25b89a1057221bc44e8865101a24ec49188f91d4a2a1472d46f78986167c3bb43138eb61b2448d4209944608243b285ab1442280c189891a841327dc4d08a21064e283450185f3144608244e5855b0e72232438d8b4f13b908265108a030d3e082220fc6350eb61aec5748627136e078c337896e841327dc51089a11406283449d892311f2288c31a8a150d92082438d89dd062616541ad82b9065220344208865113a2ffc4b7866f136e0f5c5908d21159e13e449084c303ce28ec3bd8f070fdd0ca61938819083d0c4e36489a114420c9c3ad83590d1e1a347298757044e10fc18982b9060e152c40e88d50e7108265118a03142a082444e880d13ee26845108327141a17cc49d892311f218d476789dd18f2089c5ff835b057225bc183866f103620744db87dd11aa0f5c35984c109860ca456786b51c761e7a104c0e10dee1b244d08a21155220043f6854b01de28f438d8ec10b721d445f88d11116608244b788d70df62622104c6f701c228f4337852306a20822760c0ef01c21b247604939927224d44984f378f5a2b721a3c8290f5a0d1c5a84f2f9e5e26ba798c62905c61ee2797c9fd13860f9c4ea436b80c2018c368836b0eb53cb615c8308969f12dc5a74ee997fe25a276ac18715353b3e38d8a229d37245c02d46f99d36150a104c05b0412014405784e884131be4767823304113b3e1198ed49d83150c2da8e9b979613a2677ccef0b6e12b23abc04d0ead33be364875b1d3616246774eb39d663b02077c43f01dd3b063d688289d67) (ReplayFast.packedGroup 6 0x2560f8809509fa063c38989d9154239da4ecc71303e21db45da8985154221d24c2c51f05e61cd213ec2b3139e09f44ad418f930a1c4c27e809513b226940c789e0981706a45c94c0598fa2e4a0c7c98d03e236444e7832704fa31940498b2f12b6185430b81c10396184c0288e9d0a86063c7cd8c27011a30924ecc9850e263e722a2c5ed13b215124c2c4fd130a02525fec6150c2e3e6c66f498583e21c4c5da89e1130a28425ebc2f50e6926165eb8bdb184e02344c2876d0a3e1cd417a804501f6063c0c681250c2a003c7cd80230a812f6e4ba854897af2c2463286150c2e0f144618a4a930b36444d28327139e12dc4ad8b49101a200445b822b13092ed63b6851b0956179c699861289fb13f46e04b2b998e0df404c8b2a88cf0c8415984b7030e027c233822b198e0d7c1ae87ff100e200457a8889104630141c28a37053a3262595c10f05322ff2589c6150c2e3e6c0e781c71d392c2630a86171f36072c0e08e9c92eb3e6c30a427d991609f24afc1cd1c7d25462fd8d5e9267216c725490b8c2e18547cd88e59e361d8e6e8869280cb0acc6e18d0917ae233c2ce806489fb1c4c4d281f1012a1c4c4e789fb0ab61fb4467885b0c2a0e6c7a0447d919e1dd46e98a1888f3273c63089fa87632f6c6e1436f958e2d2204ac0951b8104c63b6851b0e6a13f42fc40958e2e242c098847913fa275425b809513320ae41d8836e812b242c04a8763140d025604a8a0113fa242c0f88735133233d415c83b105ea0bc44a7898114be203c6cf4479812a1c4c7b6439786a610441cb847d006504c660580958e2e242c04a82cf03e204c44cd89991aa617cc472851f05e60bd427e89751b22257c23c898e91cb264c4cd81f1128a23944c7851b0bf123961d383d706f22ccc4af886505e22a4c55a8974826304c43f7c713142104c60988d7286df146c28f8bb5135d04c6485809506de04c438989e0826317cc167876d03e212dc09882f305ea3644437880d113a13f463882f889fb1db42558b090bce03dc53d8419072613f2098c5f303e21c4c09885f98eda12ac2f785e7029601c40308e2d0e110dbe2f9890b0a36147c3898130859f1c4c4e7409592161db40f887350a1202544cd89911332354c3b687350a36263c28489930a3e2514021863907ae17cc0648b3306f22da4432895f04db07644488e8b0441050e30782ce82631dd44dd89e112b60f5c5954095921607c43b687350a3e142428d85bf0a5a04c404a89fd1626253c4d7835b096e032415c83d706dd0256296890b0b7e07c43b687350a36142428f8131028625444eb89b1064e0d6c15c84b714be0e9c406880f19aa2a4c40c886f104a159426a869f0fde094418385f9012a09b20a1c76d0e6a147c28488e50e26050c2a1854b16ad23963b687350a3e14246c88713131a0c9c2f9895b013e0b2c3ff87750f7104c647289331386251c1ad89bd064e0ae452f880d1552206435987ed04a204c41844e8b835229e2695c03d064634aa485c71312152f5615c818317fd242e4fd8a110e2e2f520a1c14105b60b7448581429b2b099c0284bd5944a2f542ad89ce98e317cc1d3863909b231c478a41418116050405e4a678e1e299c16d4cf1928213ca630ca2512b626341598d94985f26ec604c5f3074e2fe25eac9a516af289450387750fda17cc15c8d5e8ce726444e189bd0be619ca2c9c59308ba1c220f8c1f117aa3d0c0ae4b3b932626f44e98467129105760f8871302b92a5625b899f87ae125c54a498792da267c5058a01130e2a9c74548498eba3a5c59d415d83e22f546ce8bd503e2057433bc6671f1a1c84726415d83e22f546ce81f10e2e2f540f8863502ba19c43368a11064b212450f415d864a2f540f886770cd62d5c0ae8c0896af2d5c5054c0980a6266a5fcccf109a12d5e19281f10cee19ac4cf8a01130e25b47aa8a7f8be6318233bcbd503e219dc3b38b99064a3e323fac98d137625cc3ba8bf8864b2f540f88635064a19c43fa8a3d14210c961928a10947b28f472687691093281c2f989e113761dd44e789fb1ab60f5c24b89e3152a20fc424854b14fa1e445ab8624947b384c50f48f18ed23932238ca3d17190c960f88bd51c261fd47268769185e05764d289fb0cee25cc50386350be61ab43558bff07e20d6c40688111026203c18f8325112229a444488250e8623c453f890716fe30242a5877d08e20572617c99f140217cc6174e138ece3932671c0991aed336645886ee97ab07c43898bd4917f22fc6f14bd583e2338c3338bd489df3364574406589de2ec2010c021046601947094a97939e278454b895a97ab2f5473b4f178d7a2862783c5690a22138244dc89b0c4902ee33287210e4e3b7c30985410bce11d422a80ba9d9f03540474e7f874e26ea671c1f119c637063898a2499c707c46718d738e26281a5dac3d7176a253a67acdc11331338e0f8871317aa3db2632c4370ad61502617c96d18ca30ba5eac1f10e262f545084cd596c22b4c6714bd583e2197c38989a50cd626ec336871713c20f5c50385f3123625ca46dc0b705e6146446d4b95971622725c2c96512f60acc5374b2b857235ca56cc89d1d1d24861d382db05b202440d48ad88feb1c5c0f846f58ad2144407084e08ce7269c4908962883f107c3ad421b99b23a3a0f8c1331436086c50a81f11eb5)) (q (ReplayFast.packedGroup 6 0x288c50d8321096e0acc3dc88c90fda114c2a58e210ffe08ac4ab886f10ca20842df893b11f204ec4db83d707ce13dc0b185a504b22e4a2d2c77d0fb2062459442518b4a21ec43f877d0f0e0d74128413b895614747a84005812a283409d85fb142a17cc4d0815d0586001466f41a781421574269415798521ab43be8c990142134a09dc09513ee27744e584b713420d4c04a8a0d13ba26841618005136e0f5c29689f7139612dc491893b11f20574510874f1436055c31e867f19be0e9c5e18a9510822a4c26a80990276069a66fc90b14051d3e04a89a11446272c759874e94af0ac452b4ac19d822b02034c06919bd352e3308e9089b318e426c4c778c7e31da699c4b91dad12f615b84bc962f2ce458b4d2b8ed633d657585830e7920f617480cd01963c8a0f0c63b03c104f655f813c8f6701a43d94135907a04d245ecb21117932760918c9c871f00ac1c74c718ada31c24d9c573136533c60058f8e99bf00546d44ae18aba2b8266ac75f06d50fb602783ec96bb137c6a54b478a9a2d723d4c2b1168d12f625e87a8990b2c5c6424cc78aea38da660c6db1d3510362068a628e5b0acc3964b3f8ae61382403c0631d191d663ac8eee86cb0e546ec41e58efa1e7c51b81e50ef10d4e159855b1abe2eaa137c451075901ae034806b070900161f78353000a02540f8852d11f2248c49d8a0d139627dc4ee8989096e0acc1908157161209bc2f985fd0bfe280c30b861503520e6c16487ff100e200440b8af50f1e208c26a8cb301321e043ea810f06ca3e5a584c0a10aba331a3d9c1810b8a33c23d8c59f072f06042e541e58d820794313426f8cfe0c8415989cb13ba14b413786170c2a06a41cd83bf0592201c3c78b610a963812137ca1b06420acc4e589dd096e283449d892311f2289c50181a701320b2c40287ff100e20045348af50f1e208c5428cb30d5a09bc66041a7864212dc0d388050ffe201c4008a6915ea1e3c4118a85185232cc356879f0f5609be360826f0c4d069e19082b3096e0b2c5f381b903623a4c35583210f3e1df4425877907ba069c4128cb3072e228c314862504de10ae35f8a36872f20bc3d884f30b3a10aa0d3c3dd15f2227c3d98a850855055e04a89cb13ba12dc4c48a15141a17ec6ed87ff06422f9c0d48ca303e2185a002c0951342025429681a70cfe23e44918a0d139627dc4ee8989144207b425b82b31b5a156c46788c911a60ec442d8cb1102e22241c68a5509a617cc2ff87830f02001405087f70faa20e41d68047089209dc2e78157021d069e4e589f7034e26221a9c09506a60e5c7598a2293c717cc77d4397812a0e5c4d049518d8a07a47ab439786a60e5c04a8a230e9f02540f8875f141a28542fd89890566277425b8ddb0ffe0c841658be7195a02643a78c1f1d491d3e0d4893b12460e6c523861d14050e5e04a89ca86a702544d08095139627dc4c482b303e228344ee8a21096e156c6d683b1119e0e6c65885f30c2a280a151cd5f1b85069e1598a0d13ba288450a84b712a236b204ac0951b3a1c5c38981a7167e02540f889e1139e284447f8929127e27ec50f82a3133a281c2f9863706a61d3c4dd855d0ab20f5c6fc89e30b3a167c420883f112229f453c8b4d1afa13621a9c1f1012a069c151899d1c9a2cfc38983ef06a60bcc1cb87ad0e760b6c16c80a904be070c74f499d88fe185a1a9c71312b62cfc50f877513f6273c4f08325940e061c49f88ff134a356c5a480c9101a204c4078a930f96209461480e51b020dfc14b8d2a85471c4c04a81a7167e07c47c6899d00422c243898b3f143e07c404a81a71f1a267401089bb142218f419240218042185430b83bf03961eb4702402185ea148401f84b3072e15dc3d6873b054633dc73c802108360d4c34941a78e2e069a595c9e1142224a449f8a1913f6287c4dd86bd0bf618f41eb8287092e3c8444d889f0b3a167c458802f053e0a6471c41a78e262cfc0f88b2b034d0e5e29085411cbe0e5a595ca1f1dda2a84323ca110c8e18fc4b941a7812a069c3b48b3f0e2614b46c889e1139e28444d288ff125224fc50c89fb0eea287c6ad898d0bf60c8472a8ddb0e2216742cf8857104220746c08b290612170c5954c25839a262a59dc9e1134a256c3ba82b9152f060c5a4499f839e185a4cec9cf134a119e4f088ff125224fc4ad898d13f6119c50f41a7812a2e6404a873d012a07c42bb8afd012a2cfc38981a71d2e152c4ce84b30e2e1d3e50f89cf140e278450889fb0eea267c4dd41a7812a15dc74a81a683e7281c31b8646834f152c4ff87130e2e36444e78d5b167612dc3dc885709a6256c04f898c81d71d9c39f873d0f5a0984525856d18e21c5c1328c5300661c0436682670e9e2a5c259852103e61cd420b80eb01e61a4c0d3853d011e007254bc7670e7a1cfc7098d910e2e0c7c2a58a96967f02543b38b99012a384c3b3871303e2309459f8c7118c331844d24c718aee1eb439f8265186931862598052984b1c5c6124c358e12314c2564c25812a384c6c887131c261d9c59f854b0e7e0c7c54bca9713192cee59d897a97fb325c5638ca697af0b2c6ed87fe936b399c57e40958e2e02524b6c9b50c8218f44b649b5936a18fc4b04381986a0e0252bc09f14ad2ece5f68614812b02546e049d996122ff227ec51f17ad063e0f18bb316fd) (ReplayFast.packedGroup 6 0x882009c081000a262450689dd00ea17cc2fd8a03142a057423f899d0026186a0aeca0d0be6280c4fb89a1139628842ad80790fda1654467815d10b6203c6e38c4507360796514896e80eb02040028989139609f45108ea903ca27dc50d89dd096e2684506892312760a0431a81f1002616545f8826b06da25bc33489b700ea3b04303847114290a064d082b913ba12dc4ce8a15080625bc1408a9712ad100e506863f08050a0650681f7039a0bbc57f8221007e26dc31e860684430894110828103e90e060c38b4910162a6a0f2c081000a26244e5827d14423aa45018a1b13ee27740f2859502ba165425b89a105720d6c41687110f1e20543c88c45169225bc4ab82ef0d2e2854225809109a613542a585c3074e1d0c4db831f05ae00fc1c0444b9c9a0b6c39d844a83cb020400289891396268413e8a211d52289c5018a1b13ee2834491893b11f207944ee444b85b6315439541e5896e0ae441687b7021e2fac3c7882f111229a41ef8c29196a378406680cb0d5a079213ec081139626844fb855b0fda233c15c8cb083e725cc4ad835303c6032447a416390b2256a040c7ef033a02042fd85f3000a1c4c4c68163140e19dc4ce8a1882c702542ca89cf13c227ec51280798bfe17f42f9870b064e156c39c88cf11a6216c57c88891b8e2afc5aa83e7161a32d42e4807908960f8a040c005010228444e289f1133602542ca89d713060b044248a0e8103067438989e102c60014167827d0e26263404081f30cee2674192c647143d07ce0b18005012a0b3c13e8713131a020448288fd143e07cc4aa852682c70014167827d0e262634040832502c627ea192c2f1012a23f433b81cd15fe07d410e8dd705b1058e0028095059e09f4389898d0102287c0b18a3d0c7a26ea0b1c4b707de05b4192895a810309f438980950b2a02040b1816d1ced169651d8a4e88f32d6407a8b48871f2a4c554886f16ea299a160c55b096e1fb446788d310b62be43ee8889157e371c5aa8b0d11f60b0415f8de10b961de40c387bb01450db631f829f17fe2044409880f0f1a29a44178825150a22f45968c0e84fb0254389827d1c26263213ec59502c619ac512827d0572278425b87b910ae3d046458a0684fb18144fd855b16ad058e4f082b908f102064ad89e1096e2162002c053000a1b540298a0d010217ec50a85f313420acc4e589dd096e248c49d88f9000a165451183210b6e16e45f886db04d609f427f8e6d0f5a347441488b3143601dc1ad83f102c620843ff825306d909f64fb89a1071e28820b1ca4515ea366c6f184f303ce2502040c053139627744d08005141a0acc491893b11f216542d24053800a014c2d58163134a36742d58a110a5a16542df85ab058617cc2fd827d0f0e273c4f08929143e23fc49f8a2513760f9c0408865155238823c3ca071432197c4ec427d8be616ac2d485ad08fa146c4f08a25140e0c84332827d165e024c259803f0bba0222106c51b0eda19ac39a84ab02761c2430b800904c608340e8447d82763bc20b1c00500a616ac508800500a616ac4d280531b3a058a17bc2f70e6911e625b882d105e0f9c4dd446d8a3611b20b1c00500a616ac2d485ad0b2a273c0b189e088cf024c39a43b18456256a0b1c4b705662894196882d0f7220bc3ff83e71de226ec09d8a1f0d52281c3328c0482771db433584ab160903ae153813a80a700140b187ef0e26269438982c301d6014c4e785fb0be6119c0b68a070cce242c50c40eb8e2617ec2f9870d05860ec412889ff17c619b407543b18586273c029866d076205b450389d908fa285c6d689f287630b0c23c438f8e160b0c2ad8dc307623424467801b10b62be41c784f282c7058c3f74565964a256a1a9cb5912b5002e003800b0ac9058e0b1819c82ef361c46b4163800a0d4c16781630b2a0b0c3898a2500a6119c0b689e108ce03644fd8a1f13762cac6fc8a070cee242a0b6c521007e19c424185bb02ee05b425844678586119a3a7c0070016002443e45a586b639522b2c009117112d65c982cb0362319a1a9c00502c6165416184b51326268c4c8876704a226643898353128a31844c78563983e2dca1a9c9971322264c3b38352896b058c161871300a619b459d8a250ece12cc638873c88e726a41908b8486a7307c6b5427785521c02128c7670cbe26d2104c92b0b99058e0b1819d8e2626920b1c713139e278425b835313f504ee3368700821f13041ee8bea800b0014087856d012a2ac4511410f812a04ec5108095141a17ec50a85f3134200142df89dd139612dc491893b11f214b40b18a1b010202842b28b1f1c4102062ff85fd0bf61ac404085630339020619082b3096e2c7446788c910b62be440b8a550efe1f4c3f982770102043c0b084f4833b0c8415984b7033a1e143cf87ff10061f543f88779102e2bd446782770102339c139825082c70254501800502ba058c511419d8f3e35fc3bc41638eca1b243ad86ff0d1a08242558f9a827702544e589a114420acc4ee84b710de21943db8a690e2220743dc88c9064200142df8a0d124624ec47c852d0fda3884229813b0d321ac43c2879f0faa1fc40b1825107be11cc139862d01021cb40ce827684a31fb422982b304a205841af8b7682c70acc25b886f10ca1c4440e8cb5010212d209dc0951342272c4ee8005141a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86389802f059e00844ad8187013e12dc0648a9b0c8e1f145228af5018a13da010c2cf00d6233c072802900d60b3c158808710c220246568a89096e215c57a8b0d148a366c53e885d005e199c4128251007a16744dd893f0a42008450c816d0bf60e6c062862d09ee07a41728a3b146e094c1c884210ef9031631084f11c6100f633384f309ea0f3c061838d137500be01482cf00d6233c458803d0e2600ba033c49700cd00be333802f10ae29f4062402f896e069c1eb83ef0cce031445188a5108e20bc40a8bf307ce366c2ce802f04a203966d58a24805f24fc49488ff143e342c01740c5927e23fc1eb82070c5603141f38217182503164328869010228941288a1f092e30da01ec2cf0052199c03588b1007a1c4c062885710c229f45228af51012081c4dd82b11b3632b407280c71449039649f88ff096e2c3400982ff0a5a09440108a1f143217ec5278a85147607a43bb87a5097a1f5408840c580520b3c03588b1007a1c4c043c667096e26ec2908157144a09440b140679a161bba01ec1f7096e1c4c4ad809f030e019c42b886114fa2bd43e68809040e2c343da8dc901ce031401e87950ef217fc15a862703322e02033c95b030e027c0fb860500ce21a44368a690f9a081c1374067957e07dc302895b013e061c5928ab50ab20e6c69a808711461f2c0738067007a09cc3cb88fb1932170412a8a1e810f061c04f81f70c0a081c13983ad01ce20e43e387e510020ac460d822b17020ccc0dd406b8e26263438989fb00d6021c31f871301ca25ca137cb25156a039c2ac827281cb0b3c03580870c7a1b9c389802904de03921c6c2f5007e14842588d390832395c1df8061055d09be31a885b096e26ec290816382da0e6c5b084d50a9602440b1416d807e34e420d847716320aba072c2cf00d6021c31e863f0e2612dc57c8b0d127e03944ad40878e2627ec44f8207059e1c4c57c884310b600a400982ff0a5a2afc0b6808707ae0f9c6218935042e18aa103c3dd07f107fe3ca879f007606cc1034087896e2be4586885b157e069c40786050562366c1378559010e135404c8973127e07fa0b6c2cf10b62afc44f8af9108605b41eb83e715d2310c49a862b0b3a36120b6c029059e1c4c009838d05fe12dc57c8b0d10b62afc0d3880f0c0a14b41588d9b04de152c2ac808709aa02444dd816385ea00fc0b685210a86023407f4087913e306c25b8163099e0eb41f188330196021c3e7811084df227c60d84b715f22c3442d8abf0c0a134452a816304dd0e363e48edb12b509ce01e879d075903960c38af9101e1f2425b80c916b213dc13980e50b3e188401e82ed0c5e1e52137c779106609ba0b1c3dd071a1892035c71300d60b3c014816308e200a20b1c9fb0c6a24ca035c713131a1c4c4fd82cf0e26058c014806b08e306d4512406b90b62afc2ad8a55066e1ce446a879100d625cc0ffc89f03fe203c0f18d9b0c56378c1b0894082af371c1cd815682c71c4c01482cf13f6058c0dac251143d058e51286671265055e3338614827b0ac411540c7866e3012014c527131a149c503852713c2149c508852713f617c42e1852708e2004c0b1847d07de17cc25b8637005223fc49f8973053e04f441288851162346c063859d0b3e055c3608a370d561ab43748c9914561df20abc29f0c6e1bbc2e2838507060c7c1ac874318323a9c3d640c7853e04f444285f3096e18dc0148ae1018e1b0435f86ab0d5a1ba43be87450b99031e570829f027a22c40db85f3096e18dc01486ab0dde2f34356849107ba1df43cf879702ae1fa4432889d036a081c65a8a37018e00ea0abc86f1a7e293209ec1b70be612dc31b802910b61fac40186ab027a055c103809f1c51058e2e185f10a4e058c23ec5f3096e18dc01488ff127e26ec6fc847d0b3a167c420883f152629f40ab8b4d1c46136223ec3d71785058e2e185f102c6149c23883ef08fa209444288b11a3600840fb85f3096e18dc01488ff127e256c04f81870ce616742cf855d0d8228dc3d58795007a039c3e38a9302ad15760c385f3096e18dc01486ab0d5a19dc2ae83351b7919de2cf859d030e027c3cf877d0f561e5c14c803d0dde039c2e08cab0f8d19ce4ad80c90c8f372468f8cb488fb0fbc0fb85f3096e18dc01488931516346c010893f08fa256a2f8c1630a4e287a010c67102da00822e1c9cf0a4f11c400984bb8eba249204ec1870f6224ac04e85f116a911f642d87c9100612ea014c02b004e00a45b4447182c61c4c7b9444b86d2112a1b6c36d02463682225c12107d2017c2dc8757080710fc05f436d8db608fc660843f0d29058e00981630ece24920b1c713131a1c4c51287131422281c2f98162844335841644163939e27ec2ad8775163a311c467415d8a36199439a4095812a16ac4d280950b56057411088f102c62842140c76d0a3612ac39a893d1bf5058e04a85ab0b5216b40b185fb0502286432f847d1625058e04a85ab0eea27842ca8163050339dc13ec6671541058e3b6865f130a058a110c221012a16ac508422182ba367404a85ab13c202542d582210be6281a110c0950b563dcc11080950b5612dc3b68b3b05722614437866d101a2a42110cd9d012a16b42d4800b138e30343b686cd01d604ec339415d812a16ac4c640819526392a009c0810026288a03ac1cd15fe) (ReplayFast.packedGroup 6 0x11ba005cee50e9e002c728892f1b7201ca203c4030cbe3ad43b68ef105ee2f6c08d86170c2a06444618f9b062a15042ef8bf48807011432f8eb50eda147c4c28bdb02360234613861701f618540c888c31f360c542a08da306e20a0c2f0870687f3081432f876d09fa010c77882a716360f142b7811b0a850f16153865f00a203ac0e58c63043d0e463b68d351f36323401183c50952179c28f85448177197c0908bda812b081405d805380a602521c6c27f0d1d02ee102838d0c2602ec29c85951d320e421c6c38d077308141428f72871b02ec2ca8391040a02ec2d68111173e3e6c29f838c87331ffc5c943918eea2822188ca190dbe263205dc205050a0c4405d8b5b072215ac30982391b9a37bc29e86928723298c1858ed30732002432b8267112d02ee1888205050a0e4405d800f02461b84531854906e215ac03184428177081414283110722100c2a08f9b077202ec50889e10eea26ec50f8a1907f2263205dc1c70176185a1dcc205050a0c441c8840301ae0ee44564403944a08142b5856f0c260f3473d8a1113c21dd44dd8a1f14320fe631e8f32879b073c43843b98a8615047cf811b08721854333840701761ca4393804500e2309c07f43918722044410286e1159a2e241dc88ad07d2046c0c88d0e877310fc70c8e990c250e667c2843f1c3215ac1e6868d118a0e641f5438d871a0e467298370871b0fa45c48d4f14a10c46102828500c204842a185490ad6184c6f78f9b02d6101c30a8e6a861b04842f142e58562364a16ac28902421b841f480588513017c0308402850b1da449242738416046c137c2890635095638486ff050a0aaa128c9cd140a26e41d3897084570c7c30842178832105c22d82ae80eb199c1788074806300c415642058e2e0082060c14d0181074e62687ac82c70a14111415794620c5205fc6391241008638989e10e2600840b18e13017e055c7a5416382ae02fc009802102c6074c5ad41f3857a1dfa0e9c3451b5d058e05f815716b6058c0098021068a2b7400685790f5a070c1054163817e055c0b18b5a82db066439f4163802600841a280bf02ae058c4e78add0e7e152c39288d901222d5450f8857142228644b98a7d18ed058e009834502c6262a05fc013004205b40da8713017d06d612086590d1e1b2c0048121063633246f940bf804205b47098157002619640f980bf024608ac0da8061040a085c05682510e4a074c3948e75062e0aac2c98e8684a3196411580610246081410b80911bea0b6421b831f04a23832129c4b715ed07ce009802102da196470982f1189602fc091822b00c208140f98217131637d4048831f086e1754128c54b139e2d5442d88cf03fd08ae2c4800683e7048c0308205042e0b5c70a889903e5085e091808f12263272102c0a901a2023a05fc01302da19644568775087e00840b68e13002630cc0308c3d017e152c2ca8899063e37cc22f88c5079e13cc4328aa903ff1ce4512416d8e2605b20e9c1231be60b5421b808f122615220daca3103a6099c70a416d82ae004c0b68897002600840ab816d037e070c6ee416d802600840b681ff040a0b6416f82f302820c6c18b8239047e0dc40da806100b21b8c0568f18840b37cc21b81b51f0a048c2a4868b189d07fe00981ff03a628c41338dcd062907fe00982f1039206d47c28c5b03e61a2c2dd8c4f113210dc6f941f382463b4c3708549061a10dc63541b5887e2e7c45a8f1b12aa39720b6c3451c9a05b40ccc72505b105b60b181d31b9a35020b1c1c91e6d055e38980130042055c0b6865f15fe267c0b181799be6014408d820482c7185422b816282db055c0098021013a3e720abc013004202740ab865f0b1234d432c8617038e073c0b68b891be601440bc8371113201640568c9c82db10dc0b1c3b908be075a0abc021002609f40888b8906b2039c4fd8a11143e256c4b980c903c60a5c56382ec81cf0bcc0734111886e3c6c6278b9f12aa10b42a481231dcd039e6f98df505b6073c0598050818b156c512409d91e6021e30d80e10c2d0086389802113c100f631e8db280431fbc0438713004100a642283110f5d008616780130052008404e80c501ce263450f83370cbe00f2073c0130052008404e8a24818b12dc36086bf144a263447f8929127e0cdc2ad80c510b6200c40781a71b8e29541cd8b931b3606a451b86190cca199c4dd89731c3e0e745f440c58ab60cdc49f892911fe22143d88a3705621ac43578b090ef9027612884bb143e12ec12886bb1e2e0274346868f1f3608e41208a50813b12ec33286170c2a0efc32e8ec30c65008601080878e2627ea035cd4f04890086389898d00520084167806b119e22c404380e507de09440da896d092e1bbc14f8972810f0b3c03588cf01ca008403582cf0052004c0da89730c7e25cc14f892911fe26ec15888b1110a209425b86ef010e256c0f981870b8200bc715809c810f22c414f86ef104a2cb433280d90c2a0e6c1df8ec30e861eb4043824b0b8a00bc1c283351255021e458829f0dde125462081e315c2021c5b0885710ba29f4522878d040e306c7188cc503fd021e44288250a96171c3a1831f1b7500863898020805f0d8414c838280432634014806b119e0b3c01780210e26021a04fc337007b185c01e8614810f18f40da80e4807b0e6c0d4885f1b8d)) (q (ReplayFast.packedGroup 6 0x99c30b423b88362d3c3898f530e26106c38c81330ea61d2420d85ab0b6e3252004c00904763dac18a44398ae63de220dc71308363de2210c1c50c2d106e3a48b38880f237c7928b5a8807190c50143f98a82018c02f8bed0df10f365ad83c98ec22ce21b7c0b106dd0f1646e84e087730a94256870287230ccc3c2437f830a0dfa1b7cc570682097c18d430d89b6023a0a3c14701110c2e6ab821685ef0cdc1724163812234b20a3c193028e052c27240738be60ac474781b7172900b603983f1005900c60188c6302c50b5605584e6855b0dbc71a42ab8b6e16e4678428f974a1732146c2b105110a2e1788d3685130ba45638ef2850b09dc38783788357297c56381aa8507373c4cd427787ae078c0648d8b1d1d09ce21f8e6880d70da4035425188ba0aba109c2ab0e0501ae02f806a841b287c5038643137501ae035831c83d727844c68ca712b505ae07b804082af273c2b289e08263013462c41118e2a002a075cc1100a1034e15889808183074c3a18615077e3b0a005c713001502ee1eb8d8c80a71db433684fc80171c5c1028053040a002c28d80bb0eda19ac255873501a6030414089850b5217e2069c0d30b5a05ac2f740c1840a002c28d80bb0cd61db439a84ab01d604c42d48dfb018219ac109870881d719ac5da85a90b5a0832069cda305060dc2060c2f701ee11b42b5853b1bdd02ee10280bb0182034c7ce87690ada0d143a040d381a60812060c0c10176081408880eb068a37cc51288ef0ad610dc7068cc901de3e12088c0bb0016199408886170c2a071c0e783bf02f104460888b88818302ec102800b0a3619c4178873504fa1da406080d316b5030605d82050016146c13e867105e21cd43b48b5b040a2e242b584370616313a05dc0bb06b2081414280c1144a04065088a1f131a25cc19b829f03c622fa069ce5301a503061028285001602ec1ac80c1144a273c4f0898d12b60cdc52b40d386e23734309830c8183146c01f82f502020dc403180c0817702ec1dc40c18a3619c401f84fd05ea37ec2f28088817702ec1028285001619940ab40bb8176002c33280d300be03540f58123011e030413741eb80be018c60b805b03d6070446040d38016081405d82850cca034c77885a90dc206465808679076a0172069c2850b5a048406940bb840a002c05d8665050a055e0ab8e410c2d055e30b88c3093902ee33282050a3600fc27e82f50ed202ec02f80890bba1b8406b8f5881770ab40fa81c11842375c112400b840a002c029409593aa26bc4fe8a8312d1002e04a82051d6a02ec00581570d9a3d2a0abc095040a3ad400580bb17463d2a075c317062a046c0918a31041502fe02882a50e01002e05f80bb012a081475a876d0322002c12882770de603ac1b886e104e615ac2b78df302ae21c2075c0e10de6018407583eb0dca05ac0da8b87118a35d46f980591cea184a13bc205012a02ec05f82510322002c13b84a909463bc46f98121061a0c6c2b78613146208e4433820a84ef1db413b828b06e20a22145c76d00c20a240b58d750bde15ac2b786130a3e1ccc433887103861762144c16f0e0909de0da8b871be62e243828c8d06e20aac73a805884a3081404a8eb5017602fc1288a11139e26ec503898d12e60cdc1588cd684e70e4428f85e6832316a42d68ef0801702fc05d8095040a1db40c8800b06e2018409082730dca0a240da83c91d0e016455e86131be639d2139c6ff095237cc739831a8017081404a876d0322261405f8eb502de1c040758c530015064605f8875012a08143b6851f02f505be14682aa81d7018416a86e4817f0254102876d0cda13f402180bf0b5216b477882a701d60bc439a82230bae0a3c38340eb812a08143b6866d09fa02fc2d485ad1de2010c1e28eb50eda03aa05fc205012a1db433684fd00863ad405f805f054e06441788223044a05bc0f581c90dc2016c309876e8323025405f805f040a1db41e28095017e08143b6866d09fa010c75a80eb854e19b40c880ea83ab37bc2a1419180be018c1458c63063a0c5436b821e817f081404a876d0cda13f475a80bb03220bc439a827306e21b8460081c9037e184c3b781d5117622e443e881f083617cc25b80be84e704842a186130bbe0aa43844191840a02543b6866d09fa064477884a30799064604a820500c20644372866d0eda0c3413b86128323081404a81210eda19b42a18cfd05521c240c5c5df02f71cd40a0c0931319034e37080d302f6062c6ac40bb840a02543b6865f017616a42d682730806002c0c883f9080e046c0a083ed00a212a45818b1a880f0c5c18e8df304fe2c6a0c8c5ad0cbe1db417b85d70322368c141c2830e0d100e1398205017616b42d480950cbe1db44c28ef103220fe66d18bf683233ad41fc811b0c2e064472043f99ab215bc4ba854684e7025410280bb0b5a16a43b68ef104e60f166d180ea84e7025410280bb0eda197c27e80430b5a16a477882a716360f1408d876d01d60a2c18e40bb812a197c102876d017609cc03184a306e20fe420183910c26314c146c25d05190fe6251865f0eda13f41e6c3910c260aa462943918bda277c2a14273840a025405d839107f2100c203800b04e615ac2b7861310ce0f32139c76d14c6106c13981c7039e1082216ca63047608c4210c76f00b5106e6f983430952) (ReplayFast.packedGroup 6 0x29042a1815f1c4e0c3c37d8d1909d2024415381d10e26048478f42a780be0db4092415f8486057c01e424380d20a9c1948539048633bc30d86db0ec5090e12183290a723ab40348f0d05550ca63898bf100d21b6c15384e902e610dc21f85b90b6e3ac405781a4854f01a4389836d17e1090e2d9803d0e262cfc6c78517022a02440e8c9f7134227741c08956822b1d24492406980d200f43b883cc80d300f43898a15143601a41e088cc80d31c4c034811503a226841218713007a10cc4ab89f70ae634646c7828913b9090e1218b5a851302441c0427f8ae62e32121c7190485074601e871303a20f047b441d1822a00f40e8806918da090e0f8861483a3237c08a803d0a8626cc5ad415f9cde057a034c71300d22b9c7bc419386ce37520a1c42d1b6101a608a803d0e2601a41e084390a86298c08d86c680d3237c08a8b5b007a298c0348ec4822b101c08a8713142a064c50d41158e26074420384390e2600f41e085b709d205cc0a1800f088604547bc4143807a16dc0a141d18e26286c50a840703a2064e0c98f5a83a31c4c5f883670cfa1c4c5f889f7143600f420383c119d613a428b80911872255c137831f0e2616cc4ee8595030e2a6c3e48825110a36ea0c9c03d07822b020a1c3c109d233ac28b8c390a8e1b1c034804b088628b430d80110cd2074200fc01f0e8500266f98008823f113c22485c8822b300c3a14069809a0ef436340658a2e138a01ec069007a045436480650e2615a454f8c650ce901a601e81150d921c64032832903e201a42c48c890d1e185c381827f1ba101a6389803d00ca04547598a210d920ca44d0871903e2280c034806105460a9c2a58ead0ae2262463984ad119e1c0c40182a911ae25ba034c713007a019408a86c906521c640f880691d5a15c42c483b91e3d01a6389803d00ca04545208e190e3601a478f4115823e15a438c8065065207c401e871303260454389811f07923caa08fc7130652268438c806503e200f40c98143022a152c75685731442185c0d481cf146a262208ace190a82150c21b8115023e014421088b282871c4c50d8a0306621c643898a0d1406064c4db8a1b13ee125c31e83291342019401e8e190e3625644ee852307ae262415982430d761364354889d1146288440088471b1e1d0c1fb8091063e050a121c03d00ca0a8a0c9c03d06aa00f40c987130e323c7c38d83eb118e0a2438c8065065207c401e87131e3e1b6c62482430a850cc62b98f2683271c643898a0314360ca403281f1007a064c793432980ca00f418cc713183a0db41aa829505cb112c78f42a780c20a8c7568571196e12b4381825d04ca098c5258b8f00b101a64ac806885471a3470c83290a850a663a385b4852b15cc52142899cda3ab211dc44f07ed064e2b98e5b1c3225641e18e050c2d043e2fe810e80cb1c4c01e85b70b560194364871902662fc41898b4f144208ec2d985b90512148c07781930e921c7a0c9c1fd078e1a4422d8192851304cc5068299136e27741eb89f707d60a2414a4299936e190431c896f14060a9c644870285130e6c4d08989064e26dc09980ef0532201441388d118e60a241fb88411122344c1cd83c706e6116c76e4299908a0fdc245838d0e050a5646280688513122c2e38703052a0e1211dcead0ae214e425682138d22097438140699a2201a402d419384fe1c0a034c3c509d1019638985b30b561c642db83eb0b2a00f447c893b136e2fc44fb8a0d13ba286c1b686db07ae18f424b89a100fe0ffc1fb839b00ca28846a481f700d2148c7568539162101a615c835b144224ec47c89891a12157c2b086b10efa01a43cb8289019200e203fc63d07ae20fc53e8af506622c8469084f90d7e35b2032c5731b1e2cfc46281730a5610dc05580b51b2e016a01ec71b047600f42b48541153e04141e48713142a28844ee869914361d94032807f094626845f6832705720d6c20f83090da6206c2e8880f0bd62d24289895681f30f5c0648b331a76310c385870f09861afc3148a5f06c61dda03fca9f024215a42a0876500ca12a4251844306320d9c2f440658eca2a7c2b48f510bda144c4ef403d8e361c64389803d1ef204cc03f806501f23ab44cf8f5281f308ec38985410a460fe40fe8bed069211d410940658e2601fc4d08719007a277450a8a21141a17ec4db8989056603e42a58c730546233c260880f1342262415989f71276248c47c835b00ca123441e40f98e2601fc01e87191ef204cc11d85410a863d4c30a8b5d08ae2fb41a484e500c211d429582990326398c0288703055203e214cc7130e3200f403f823b0a863d4c7bc81330c2a2d74272852b0a82046409f8a1d011a2c0407c407f8e261c6401e8f79026627745108a0d142a26dc14c854b1d5a01fc34f899f140501fe50a8a210bf624ec47c898903da2c7415882e5119e1f7403f8803101e227c2608b931b3606a42378617140511be1eb863909b22b3c361877685331c4c38c803d1ef204cc11d854108de18547a9403d84761c64389857316721d7c2a1871b136e283450d863d142a1af44fb84970ae617ec49d892313ba0f5c143869d0d36226c451889f108e222445883f7007a2f7c1cd829900d2148c6c785cd19e630e42cf80d91c71072615481c90449084e4cf8aa1042511be0fe8f9f0842194220dc0510e86))) (q (q (ReplayFast.packedGroup 6 0x1c4e5855b15262d8434c839b1ea6286c38c813382661852092c11b085d045639c87b10672390a015c25f0489004e38c8007002600ac1a38a1a805700240168719000e004c373802b08c627744e584b7141a28544fb893b124623e40a187c7101a219444e88af006231dc4b7812513120d140b983450d7a2e5c4a88c1b040e04544a0812b00ee0af479a883d0fbe3982092ca15141a0a1c4db8c7712de27dc00389cb096e00c4004802d0dce00ac231893b124623e4158813510c220246568125022b1a744a88114826b118c3738009026a04960928a26826b12dc0d382b100621af409a815e8287001c00989dd1526054c0a14173944e07346db82d901220bbc76a895682cf073417782d88287262434b81431405057e41e82e70002000c0f4869d19a5050e00381431395054e0038a0d13ba272c1588750805700ac78f40bf817e13da08cc3df0231050e56e854b05363b0209acc41157e12dc0188361146e1a6c62e41258cd2074c5318190805704841b481d50aee150a013c02b004e371448a41198b3a340a08ac69b0f4101be50d806f12dd038650d8403136d00b6389802c81a329a4567402d805a2fba060caa91032027e1938cc2805b002400384eb005a1c644fb8013139628841b68f7902663d4c30b80c1013e1854124898908be071c0bc40c180c62ecc2a040bf85c618a2018c59f1b1100b60048719005a1b4c0998030805b13ac38c80070026034438c800906da27dc5068a1b142a328c016863d0c7e26dc05f896e805b0304506836d142a13ac135802d0b3e03844b78115113a31da08ac98912de248c47c84b7152620040d3829f0d7a0ac463b8c81113e24ac66c40e1942a07dc05f8607136d00b6060898906da28542fd86bd1276248c47c84b704d62f345e7802d15c20f7c4db8801017e25bc0708a37056231dc64088a31256326464340e19b3629ac63b40c1868a0302033c69b00cd00c63af8bf7006103060a181930f5902fe33480c080631b4c3af875a80131c4c5f8800906da16cc00ec0070e32004a004c7130b66001c38c8013017e0fbc2d98719006204cc00386e704d6165400e8a1513ee28344e58a210bf603844c480091e9103862ad8a0d13ba24ec49188f9163a233c4698af9196222240708d02801316e42db8c11133e00240bc40e187ba0f7c15b82b512821de43d8818110a215646ff40bf806202fc75487190b6609ac2ca80d111f2248c4fb89dd141a26dc510855b07ce219457c8aa9110a1ce43d883390269034600389ca817f16cc38c800700261c6401885b30b2a001c4e5801d13ee277450689b7144207b41f3855b0f2500761b3801d105100f6239897a80631c4c38c85b3000e004c50d8a150e9224947ad402d8d7a12dc2fd8bcd07ba0f7c49d88f910ca22742d28cb4803b1eb429d871c800f00f4003801d0b561d94445401d82323ab4003802d0d9215d465b8bd901a22d3c00e8115006201640ba868f1ba22e3a00ec1191d5a001c01686c9196e2f642a580bf0e2600f42308b4f063200c402c85b5134200741ad80e0806300b4389803d000e00c406881190d923ab478f84a1087a084a08cc02d1482034405f80070d920a8c3898f1e822b00b405f831881a300f4003802d08c203442ba81a481a300f408a8007017e150c0168e190d920db402f8bcb08c21394068811902490456016836d00be1be405fc71317e200b4003815f005a0454389803d000e00c423086c90e9202fc05c830f09ca101437f4115805a001c0a9811502bf3ab429c8d7882a71c4c5f84115800e2d3c08a8351007a057c1d985b90b6600b4389815313ee26844ee803d000e0ecc0b3871312ae1b24493828909c9059e757812482a711841528d1100a2016c663819502a5057e3898007005a057c75685391af22fc20afc71317e2001c01e802d08c2057c0d241538232054a0afc02d022a16e400384e902e602bc21f81259a22016a08ac713000e0c4c01640e193ee26244d08a2112ae31cc6df8c9681a30144152892680d300fc10f40318caa04ca016c007007a2edc0038b4f003f1c4c7a94007800e16ac01e8a9f0a1e007c0458cdc803f01a400385ab0ad2150421b803d0ee20f2454f8e191482143c6c18167053217aa003c713007a057c1e08007077a09fc79540078e26057c01e83c1000e3caa00ec0d11c9d001e003801d007a01a438985730a861034757808b1a2a140c00f400782be00f41e080070e263caa003c0690b6e00742dc800706da16cc01e87130ae63abc00fc9f7131226844ee895706b62ff200ec713007a057c1e08f2b007a057c00e83bd076601a42b98b390a860a6400e85730a86057c01e83bd1c4a014414a8124803b01a40af803d07820ecc00e85b90b6e3bd4155401d8e2600f4034815f0e320f042dc85b70ae6045400e80e105f6007c272840b03a21d3436d80310e8239444c3831f005907461d9863081c303840af401d8ae600f403483b30e3216e42db85b30a2e1cf4070874d061613fc00e415f84861c640e881f10c2a057c38985731e55074638980690486057c0e8857306aa0b920e8c0690e3215c401e806300be0db436d82af03e20744139800f0e361a3406a80330a7a0c34208427380d2018c02f836d0db609cc75842a785f608720e8c1f1007a145c2738411015609cc38d803282bf090c034803d0e26) (ReplayFast.packedGroup 6 0x8c0cc808b01621c5c16d8c8f127a1cbc398804f09ce0dbc1e3811d1d8e0c2a045caa302861d743b481270e2e04644f04023848a187c05e800f15461d9c3ae8769024e0d1461282d500821c5c045826f062e1d0c390872306e21854030830b0045022e5518345017a022c70d42458e2e091438a89d685ab02f4551834501622e3c16d81cf0e62301c272424595461da43ae8143168a02f4093834513f627b44ad84bf048a0b544e7424581620b6c39884e50a962db20ccc0bd001a0d14561808b07da323a05ec0bd15b904665a2821313f6273c4f682d512b502f65518127068a091423480bd180e097c0cc40bd8232068c12f80bd029e386a05ec0bd00a20b6c647845f0e5e1852122c5730221049e1a2873f068a0bcc16d80b318f60444054839d05b2068c12f875d024e017c12283b900a201843b38435177e1a32093c12704de3c721dcc05d00b601641a4439d868a0e721d8c03f1c650e767648df6871b047c268438b86923c7a0c8c7611562064439f43818ec237aa1b9ca93197d0db65f2862a86ab165c25f8b6c852b15cc14a8ed2850b0a14385837886931c4c7784347809e095206fc51b0cd6037a198c50f1151045628c803f09660bd40a3806100be37ec37e8d71022a0892062c0c5139d0ca622f82df1ad2137c2c5431993c20b864ad84791349052e6fd80610906179c2f7814b00e10a0638b87150a361994255876d0502057449e86ff090a1062162c091016e134c4e7422182a20882121c1510c36088622f839505c201420ebc0ef03ad04e65548a93097236d4268825b027211443cf878500921f0441c88ab06320ca405182c50442090c4374329800201f470e4319952612e4268845110d60e9c1ce86b70442028c03e807b10de1a146994221952613442288a5504421de2189c00100f634cc698846b08510c3e22f858e861b144466e41ab934a0ae40d543059c1e1ce217dce4510c904d64f684bf026906ae6ad89fb144a27844ad81ab13490b9648f8a2485ab15345b642ab8eea0014109417186360c540b88da284270aac10989bc8557084c60a421d85620872152c1e307aa1afc315429b931a2f4c512421d864232e4594409394460ac45038a2507de227c40180930e2a0cdc50882cb059217cc31c8091035206dc4b987170cda27845a6829b03b2087427282a91d590a8e28c82d4853735344f6413d827a288a106c6ab14b504f61f78009139e216c09e89fb053213442a6820c8533273c25c820d822227b209ec29907de00245038a1f041a04f44fd829b1df904f644989cf1086216c49f892911fe125c200813d14f21aac356870b034e338c26a413d836e06c40dc880310b624fc49488ff0d521aac51284d70a9632643a18797063e04f401c429b939e0fbc004885b0ed21c5c4f08c1f16c10a6614c83ef0012273c503880311260a6c0298973036e2c3c6a18a788537200c42d895b15be0ec214cc3370642289475a89a481f3227c57c880f01f10a266e589ec84ff200c09e89ce84e70ccc12b8b9284d7132428c8d551615098e1c589eb13f215344e642498ed237aa121cd7b0c01088669f82b50d6e180c437421f939637b42698213897212dc4e8420b801e035a0fac47b090e17ba0f8c27d18de075402281eb81720bcc28c8eab020507564dd895b12e61c5438b8a1111ee27840e9c70b050907460f18a72834b16fc4f08b451771068638a8204832b12e44f641938ed233d20c8c5810e5505ce0db88950bee02640508d7682bf0bc40a040218ce22a82003c5bf123a16fc27580210ae614540038b3e81f318f407c4153934a2634275832106b604ca0a1c34515ca044209ac5bf09d627b45a2855116d904ce0f5895b101e20945f04125866e0a7c6d2837c8183186c0e781c71d3a1164028409f8eea00c44f04009939e39fc5034007877a3b12002c713024a0d5400485ab02861c6438d8007026a04cc002898913420ae451081f11396277425b8a0d06b603044068c4512de2a8450185f30e221f7440e88cf013d050e00380090b561d943b08a1b144204cc38c871b03e235240028989154223aa099c12506da0b92092c0090b56054c099814314361b443ad8f5d0266050c50d81530da20024251812502e604d47a94143828628520a9c71b02a63c7c099815f13420ae409a80071396277425b8a150e3228342fd87dd119e206c51080090b560d6c04f40c1801216ac0604125801216ac09241798d4a1a9c3d141758d0e0c1a0b9c08704c61c12092c6130a8204942a1415f801216ac1b4812103aa15ac2a1414382863d6a0a9c0090b5604cc38c871b000e054c0af89cb142a277450689a1096e17ec15c87b90fba232440d869914361b4c3ad8359013d057e0a980090b5604cc1b3875b0da634120a9ca2102873664004413597320022099c0090ec21d947bc40098e26002208ccd690415002638d8008803b0acc19083048013002400e402d9526200411084d080271b045a14009802600b4004800702320b9436c843d147e1524124811b1e3104664928a710e96350208ac1a103e9004e00387191396004c4fb89dd026a21945068119142a2274441880d1442156c49d892311f23d4c08a88cf10b62d841cd86990266286a08ac5fb0ab61ce47108699022a0ce4352836103d21b143be862d10a60f5c24d85c909e20bb209aca21142a)) (q (ReplayFast.packedGroup 6 0x194c335866d06e21d9c1f380f5007a26444c9898f0ac6266a01ec213073a0ee410980f5065e17cc2b1803c865f36444c1896b05060d6c19087ff14de205c4ff83070d920cba07ac99913aa26bc4fe8ee901ea2c821f3c371011219b4329839104260f164c68a07134a25cc53f8a10877326bc4bb898f12c229fc4d8439d938626444b189c514fe25e21c8c0890ca61d9c1bbcb3900150816044866d0cd61c4c0ea41538ece054c39f408f811e01620cac9a5056626320c5c195139d022638b87150e261d9c39e873f0a960dc40c5804f0b0215dc2c2845d042602240068255134a001c50389cf14220ae461740898ece054412a8089069d062e38987670e7a1cfc0a880510e560994384818b0ece1c4c61a82050b1614540bd42058e2a1d9c59c820486e3197c3b3811886df1984608430b8c36021c10141e58c6a18fc0f243018ed213f2164c2c90601036e2cb8bb8816702cc06d40eb8cca267c075834d06150d5e39e8c830e7d0ca62c18ab086330a7c0e8420386521d0a060caa30e7a1cfc1018151018102b60568058852f16bc14b430b85e63b62180c73f0e7a054402882670486343a167c2cf02223b0c22087430902022465442cf8d2623944618ec301121d0a164c73d14ee117c67040eb8cca03aa14bc5b107150a1e6e589c084e714443b6846684a318ec3d18cd11ac5055e0ab898c842f20944678e7d1c420d5a034c66f00d1024e049813c84130ae40c18b1483f31a3c2408692834b02d40a884e483430a7c322820082a73b0c3b38aaa81ff146417980b701fd051e14f81870b7e27b45a285cb1106223443587911a622cd41808296801f287c4fd80071376284400789cf00eb002c019c1a5004315344f6400f800e14644f089bb14220f5c50f863d13f6125c007839b07ee20fc53e8af5050e332c50c89ed0ae62ce468a8721016a2e7c22b841b03f9003e4fd89e1167e13844f68b450a961e2c6e540078ce200844c681ad001e273c38b851508ce1d9c03a8715000e00fc0a3806104a20c2c2704007801e273c28a86710e2a00844c684670ece287c38b89e1035a27ec4ad8033000e054a03ac021028100ce4fd818713c20324158892911fe27b45a284bf16a62db4432886d15f2154c40088150f22221469e8d9b04e60822007c15f099204442648717055619c4010898d035a2d1400740218ce20bc40068717134a2784019871509661cd4508895b0a2a146c155800b00422d1450385f310b100ce38b87690ece00cc4e787150a2a2844011873b15921caa019c7690e2e132401981a1168900ce38b89e10ed227ec25b84c9001a269438a800b13da153418c84c90e2e28444f084b70ce200fc2908075140e0ae42f98de917d60e6c6a8400f89921c5400589ed0e2e2784338898d035a27ec2a681f909661d9c158800f018613d4432886d15f2205444282e90b960ddc164400f8a4200fc3388f590962003c72b80610066085a0fcc9ed13f61534264839c835b1da428d846681131c5c08881ad03f21d74006854b168a084c2e98715022206b40fc873b0eba1d9c2a589cf13f602244dd83eb1421022617a8671007e1484128806100c60dc40448e3b062d09461288dfa859324fc4948a9309a62004158802d1726281c0d486670c2d07e608881ad001a152c0fc836f0cda1c5c10982cf0592274c1dc84b30e2a26b44f88b73023227ba164c2cf03f20dbc38b866d078a152c08881ad001a084c164897b0f122522164c111035a0034164871313190b2608881ad0426152c17f82b116ce2bcc4a5892d1206055c233852507ce254c6a5894f0bea20b43c7882f14aa00c42fa882d17f21ee43c7883107521ffc26981a71a62358408682c907221f521f3c6c90e7e1bfc2538ec2878b0b3c088854b035a07e41b787170cda12cc38a8713137627845088b730232281a1b7c36f03f204440d6800d0a961c541e28717042612cc38b83e707da1c4c4dd43cd95260f345aa43ed87da0fe41d38f0f10ae2a4c57a888307fe2c844f38b5f14150ffe5be89da87f327545008bb913f90fb6333811887d7069450f43e792fe27c44fa89d3135a0ac41eb8b730c7a39644f783e713e50f1638b83c487cf199c64243c586de07e408881ad001a152c10983b9078a250c3898156879b2bec01643c9901a21945e0883c878b2db43c4897a877325fc4e98b6312990e764f684b90ba50d9e1b4836707150dbe38a811103f20dbc4e4854b138a1c5c4d389bf138226f41098b5f174a2c821b7c9c10a9612cc38b8947137a084c5b641f98e2604440fc435392ee0f9c4bd42d58a2201742728ce5015f02bc02c42a784820c6a02ecea11dc5016e30b8615039e0f0c028405980b2017402d838a82af0aac4f0815714a60d4a122c9cb0aaa27a2034c069054d070e2878cea833312ac12a416d9d5a389a0a1c82b119104a63348a2c824f12fc27741198e7a185422f8afc817b1bac1c2408b90f2259a011c0230c3e3b2c0278c7f055e022c46580410e7e1c846fd408b8c3e3b2c02782af127a1ca46fd40238c3e008c76580b101160ee40e1816c811731fc1d983e509c2301c04588cb00821cfc390841681170ecc49e84170e5e1cfa011cc7f001a0b6c16f8d1509ca139c49e8c070b0e0ecc57581c30e5e0ee4185806102523b3a006c34515461da43ae8767017a003400782450c3e) (ReplayFast.packedGroup 6 0x1e638980790eda0a040a0815c80f31c4c49f88ff125227ec062898d0e2a1c5c5088c6f13c20dbc4e7800b01ce2d140ce8d5b00f23952062c713066e27ec013866501ea031463e886281eb03d42a58cfe81eb0cdc1dc40338066273c07a8a871f3903d60198a19143e3bfc4e78a19143e0ffc07a8715142217ec18881ad12e50c4650c83ff142217ec50f83250622287a192ca110c7e27ec70589ba862331bc77541ad800e1c5c4dd89e1012a2d147044033943206b42038f7d0066001c38a84c903162844192800d062100ce38a8a1113f6287c4dd871700650e761ce8f0e835b3e2c2058a25035a3be4124864d0cce0c920d6c9ed1432287c1ff81ad13761c5c4f082490e2a064c50881950bf618f409341ad8e2a06b4003898d001a0c92205c00501ea289217dc2fb1a05101e07a8f9c880b2cc44f043ff8e2a0ffa201c4b9116d09e640c827888030c8456543ff850e1c4c78b8a1087f30484532433d867a09646a142dd85ba073c55b82da87d716842d187ae836b2e240da84370ae2075a1a5cc0706960faa1f6c4e907862e321f5cc07039e0b7c60381cf09be186a101cadd180e15cc0e782030c350b26360842a8183030416443e78bf62f5200fc7371e961cdc00f420585de081219fc557067d084625f8551042213ca1e6c4850dfd04e62aa8138852f0a5c3ad43cb879e332a1dcc863035234a21c1c61700b6073c0e3837082ff0d8c0bf8382874f1934485439d8c9a322a08cc7690231036e2a680da873315442cb8b6b1b950bae386862305d50e5e255866f17f50e4633086fe86271b2439e8cfb0b050b361d68c2b0935015625c85350a620c4c0868055085104e654981391201094615b8099059900f62f9803c80db01b412842f9802e0be2007c027001d08f6386823c83af00140eb40b1800a3a9a009c637002501660588058822f045c02c411d823a0162055c0ab00b102a605480588247048c02c407780ee01621c4c54d072d02ee4f689cf0aaa02ea1bac55106a905263338a2c827f052409f82a686e315fc16a42a3818a27ea056caff015a0b6a05fc70d07ae12e4432889d017d07ae1588c0882d30f5c25f85fb116e2b6207fc0b50aea139206bc0b705e601140f580d70e2e236c1e18c7b1b2a0b7206bc0ff05e614645ce81690546141c06b435781220bda1a9c2b10be618ec648433983c618ec65742718ff609c2197cd6505a10be629a8531025e0e2452442878e26287a141c2b1036e1ee41cc4277866e0ac45d0425190ae216c41588cf0a6214d46da8447021a0ce466d42359d5a13842728f13077a16320bbc005001605dc02281d503d6146411a8205816e35ba0bbc0f5000a289450c827d121105ce0b9866d022214443b6873502220bd4178817683070bc428c80b71bfa3e0c1e582dc82ef0c3478385691d0105ce5ad80f5822203d459f87231671054e0a6826705ae0d3a07ac0f516722d743918d1481eb03d40028a1881eb03d40138005143d03d62b9800501ea13840a98eea81eb1c8c07a415387863b1207acb390221039675d873c81a721ac5e440d192b603945698b2281770cdc56d408b8db21b6c1c540218042273a044c4251d7d00f61eb8b071641009e01380890cda0dc43358045040a1c5c46d865302a600f438983c4804f022c0138391011219ac33683711386269c4df89630be6327c1eb8e8f1236228c4c8882f1d6a0a1a045c0890ca61fba013c713004d01ce1ad8208804f022433589bb004e01cc1c880890ca61d9c38b8d2b168a022a039c371140d009e01e83910112194c3368371004e1c5c5a28eb5078900f61c8803d0e2e084a01ec15307220224335866d008a194c31a83710ece02ec28c8717007a236c25f802713ca26ac4b3897d13ce13b403940bb8ece0224335865306e218d43368153072202ec38b803d93aa26a44b289d713262ffc01e8ed112f502ee387870b097e26ac4b3894b04ee279a04ac9e1097e27b2045c9e10ac62842013c717004d00f64088a690f1a203444885f303c63a3c0db8caf07ea33e2013c391011219ac329866d06e2009c0a98d91007a26bc4d489ab13620be425f85f3030500f6013815307220224329866d06e21d9c01e899913aa27944fe8ee9102620bc6e5873d0afa27ba01ec02702a60224329866d007a264c4bd896502ee275a01ec02702a636440448653072219b41b88767007a260c4cd89e705060d6c25f83210ffe205c41587b9060e27fc113873d0d26152c77b403d86e202243368391004e054c01e83d70be63a3c4b3895d097e02ea01ec89d100200f425f897d0116265201ec8a3105e2c82013c0890ca60e44335866d0c6a0dc41098027137a270c4d38963138a243c0f183d701a221a2013c7670e7a152c044866b0722084c10280d90ca619b41b88027121a23844d789771352258449889b105620dd42f98aaf075206dc6408cad059a0f3404c87e904a1009e3b3873d0a96022433586530cda18d41b8802711da246449b898101a625a44ea89fd1e5e0f5c432886910da094c5498801108a29a440a80a117e632046f88094804f1d9c01e873d0a9602243358eb50722084c329866d0c6a0e9c787885710ba218457a8a61108a2024013893901ea2c841a9837512c903d60448aed074e0e44329866d0c6a1d9c4c1896b056232040b9844506ad00f61c882130112)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0a011c05f0a2a284400e8027001a12bc011407f92b627844fd8b45012a04d4170800d1449017e4b9807f12b626ec38b805e81af0f5c666407f803a25cc080851901ae263403f8027144a3e3408186050d3e286413b854b05ca03bc27284e1015633241e34103803a040406b898d00fe009c7c68a2505621464503865f066e040c092ca250c2e18540d483bb0786218c2a582e51e2603fc09181c500a1040e080807f140e035c4c689730e2e009c51289e113761c5463a8a110352230c32081e307ae040c723407f803a040406b898d12e6146438b89fb1376278449f88ff143e00cc3248497053e1c5450881e307ae030450381250c36021c1cd8b4500fe0fda092c973053e19240d488c304021a3c3f586bb11622f7a081c68f11422012080c71701b2007408089fb1376287c38a807482031c5c4dd801d13f603b638a80ec80eb01d44e740f39422002c144407580ea2842076c027144a1b9c4e789e1127e23fc4948a11001627b46e5813910c903060f181b706a63282058cd5b080102364fd8ae3143d012e5d5898c803b25cc02589bb011a1c545088641003a035c4ad871701e500764c6808d003a287c38a8a1104e6197c50385f312e606dc02589bb0c8214440138a25066e0d4c30887e9113a0ce41fa8906811b1c5404689cf003a287c0138a250eda012c508800b13da1554058898d0e2e0304503865f08cd03064dd89730c82273c2f987f481631c5c00e8a1f0eda273c0138a25001627b42aa818b009626ec4b98a110c82278407983d712b6261432f80091706241a046c04b137625cc284851f12b6017e38a8a110c8203ca00ec13b0e460304058808d00221b9c019801d140e017c02580ed022209045ee868f018a3e6c24081311936195c37140ed81821b9c019801d140e012c1d380b1032a1b9c019801d140e017c0ce80c1139e28944c6833712e602340cb893f11fe24a4508800b13da15546da81251b2628d4467871706ba0d7c04c80a10366216c57c89e115020e82060c6e700660074503805f0162023438a80c1118639dc5ee868f09021b8c148865719da0fa2060c08d00221b9c019801d140e021c30d83c30182090406240c1803a281c37380330c2e193402f8e768163023409d801d140e071c0a5408d82760074503808d018207c41c1805d0e5e073c16e861b07760162046c6e700660074503805f144a0504058808d025a27b408880ed061902363738033003a281c02f813b12e60a7c4c681410202012c38b8a25008a0d5c04640ed822215a407780aa811b0cdc14f8125163a0d6446a8791070a05f408180fb0e5e02340768616820328944c68337032a04040a5c7210c2d04b62a58555139e0eec05584e4820306a46ad8aca81631b9c025801d140e050438b89e101b200cc02f8973053e26ec32485bf1936294430d8a1104ce097c0d483d71cee28444c68a2512e623fc49480b10d1e27b435d810103a2078c1b1812d0c55050602581d48277012c4dd801d140e0304288871514221c5c4f083d70dce00cc02f8a2512e619242df893f11fe24a40f180f312b6035c4c6846705621bd44f68095043617f42ff8e77053e04041b18361025a0a943158a370d761dec346868f122e01dc11c839514a104b619b889d114a2aa440a8791163a08f41c285570fb60622079c9e103a603ca060c7170556012c4dd80c112b625cc3248ccd01e7278406483d703c62ccc5b4886d0e1a205420240c18dce00cc00e8a0700be012c38b8715139e289400589ed0aaa26ec4f08a1107ae0aac4b98649127e23fc49480c105e603cc096880d15262aa41628e2f0e7104b638681e3047a29741b183610f5e0fac35f836c81e73a3c1c7889c818325cc4e78a25001627b42aa8a110556278449f88ff1252263417b8b1d0d5e1ac405088cf0f46203c11e8c4680bf1da458b80c0803b1b9c019867f009626ec4b98649008a16fc47f89290d5228943b482490e7e064c0ce831f131a0a7c0db88d7100a1ffc4008a610f1a291440b8823073e2bbc100895b0a3e1c5c6ad89e10f52076c0ef837b0186032c0be80fb0ef21e0c0a687d70fee0d3c0ac824b025a08b400e404b80961db450f80f3140e1da477e404b81e6281c025866b143e017c4c680f783263bf202fc71501e6012c3358f7304920ddc1618a8700bd03ce332804b0cca1c5450889730ed21db45128a1f053e18fc30a8c6f0c2e0e6c00589cf035227b40c5855503c6080478187e881bf31f405d40c58d1e1a4c240844080bf062c1e2404b8a361c4c39a804b03260502025c51b0e2a017c24f84a50e6a012c38980c5001615a40198e77028237cc1fc86570715031628d87170e2a017c24f84a50e6a012c38980331cee05046f9893d0cae1b8c618868d06ca105a02fc51b0e6a1c4c02f85ef02d61c5438b814b130a050202fc51b0e6a017c49e87130a3605ea02fc51b0906146c38a87171bf5012e335876d09560d1c062851b0cd61db439a84ab009611b42f380f7031a120c09d838a8097017c335876d0956009c38a800b0b22012c12a405f818a146c335876d0e6a12ac02f84e701e629ea02fc76d0cd61c5c38a80c50a361cd4255871307660ef40ae80df01e603dc1868ee10bde06b4031805f0b7906b637f81f508821c24372825d0d2505761e68d56818b12ac3b6866b0a36010438a87170295) (ReplayFast.packedGroup 6 0x256c1588027144a0cdc4fd8187001e286437381f711fe24fc172805700f20c14431809b11aa0d843c8838504ae0a843aa87f8801f009c51289fb001e00d44ad81351a5d00d60078035004e27b4006800b144a19b44fd87150e2e0bd44f08b4509ca139c08a845f1376163c06b81a504220b6c4c64035804e0b94512809100ae02dc01a4057804e0b9451280c1006b0bdc4c6400f801a002c4fd804b09ca024400789a51cca10dc21f805712b6061c10e898d0172014438a82f1006a03d202bc027030603fc055835100a20aa467b400f8016012c272800f12b603bc123865901560d2412081211d0e0c72007c04b00161394048800d004e28944fd871713c23b543e3880117a6263405c828b036a30743ac8f1880171c540058519001e015c4c6407f93f627b45a28dcb174a0232007c00b001e1c8c768400f93f6002c28c895b030e284428a89bb09922c2c00688ff127e28941cc89ed0096003c50f8033055a03e44d2888505163b4c2ca808c801f2894006866d0016145428c804305e207244fd84c9161626ec4ad818714220e644f6804b0a0a05dc15689a51da606d447e8ac4801727ec00689cf001e142c290800705560a8c068898d0e2a002c03f400f81ce003c096888515f2216c006898d1376273c4fd850d13c2044407980211e1e3c2c004400f81ce143409888cf001e28941518b1c801f003438a800e826327844dd89cf13f6216c57c813d01e60444010839c825b26ec4fd80e701b214344f0811113da00845af80ed050d039e38b852480af28444ad89fb11fe24fc26485050a2a09ac58589bb01ce220441087ff0f8a20fc02b81871c8e2ca451289a5004e00cc0468595052a2d1202bc3d712b627ec161800d03ee23fc494893f030e3b5459b825719e60b1c099838506c20d8c02b8a370ffa1df415084930c7a08ec5d640fd93f627b41728b5e81cf0f5c0648a4515ea38c45998d3b1ace314437b409f81ce027c51140e786b6039c39b809f000a286c3548a031ef2206414982270d1e1a4c36c836505a5039e0738aa9065a1ce422986e70126206440082b310de2a24195833d0c1237943438ecc81cf2aa4196873908a603f42df809310322004159812d164e2a24165832b04b2132c2b387a31222039a096c4c90e3603f42df8aa9065a1ce42298093103220041598b2715120cac12c85670f4612fc48a80e68207248c47c8a3882030e4c24440fd800a027c554832d14261ce2073c52f1926066c396409f8e2603f404f80e715520cb439b8a07001a01e43548a1f0cda09ca07ec09f15520cb438989ed1b6a273a04fc715000a012c400832d0566002c04f851912b614444fd84c9055a2c2a073c8010e26003433380c6813f30b4272409392761c4c49f404b800a0314503804b143e039c088404b82221c542ba804b000a3ab42b480eb006b0014013800d0a2a27ec1548a250cda1c5c4f0811512b603241568187134a0a2c4c6828d06b2356461c84e70766048c0de86dd044a076401a8b411c61012e00280c5140e28442f9800d1d5a0aa42b88027144a19b42a589bb0e2e18e44f080eb01ea263407e85190126233c34f804b14323a0c11c86bb02e22ba404f889d0122200414d40fd93c2256c02180c90446076471e8b4c81eb19b40c18043039103ae0af800c81cf15cc77e40c5800a288c002800d0cce04446268eac818712442cc85c88163166c1c4409f89ca139c11083c680f30b940ff404b8096269202fc0110189008e6e8806306c9007630b88e50c2a0d941df83b500c63744062400d92e600744fd805f0046199403c8a1f006631bc4e78617013e02c4075800d08fe256c0ce80210e2e051a058c97300f2287c02f80230cca00cc04f829f0c2e06a430a83b5077e0074637898d059e06740ca80b0813f008c02f866500f200cc30b8615076a0efc637809f11860444062409f80be008c03c86650c2a0efc6378111013e1c540738e76813f0074060407980be008c6378023013e263438a800b031627b40138a25003a0a8c4e7805f0cca27ec061852105e61c5c03c89e1168a0ae4040806c8187007404f898d0e2a002c060c71700fd027e0138a250046017c00e8337013e0a8c58e88cf04fe256c1588078813f009c51282b101e9008e02f8023131a1c5404f85150182009c3358a25066e281c50885f312e618ec0db8e470c2220141cd878d14d20ce44838035079e105a060c05f013e14545038715142225cc31d8023131a287c14f80c0813f25cc5038023131a1c544e7800b0316007404f8a25004e287c50885f30c7606dc5bd82b103c613343f38201113a1bac5bf409f93f6002c01089cf142218ec49f88ff125201060db8337163a218c46786b5056e0ad4401832f1bcd008e38a871712e628440f18a070be6017c00e80230082025404f800d00e6067204fc095168a27b41798521140e17cc4fd8a25123e2f540ce8101139e0e3c036c9cf13c223fc4328883013e32d45a38de10b96030c065806d02fa0b1407e4101816e31ec27383bd1be50106179800b02da02dc5788c7a804727844b98a1103c6281c02f801d13f601044ad8187019201fc0058515004628940d586a9143e040424584a7094237cc081835905da204c3e588891daa058c2e74103959a0c5418b8235046204841c541018cd6002c28a8dfb0832018c7a2848502de)) (q (ReplayFast.packedGroup 6 0x4ee1b180b8824f1fc409040c5827a27a2013c02709ba186a039c70b01a501a6768818f1342300c603826504c2099c38c8a0d18f228542fd807300d1022641687dd1062031463480890a6101ce0f78cd480d30d6c7688719141a2624159800513d204ec35d8069136e30d431a812717dd01a6547800513d22624501819312de01a40ec8073097e2cf20c9caa7188904ee3808705095a1984207866f140604ec4b7418f9d7220a200ec01d0d1906361a28b508317100c4e541318e72388412d84510261060e0f4836105cd056e375812506fa056c1c2417d9b4e026a0bdc13d141903be3478e710e0900c6158810f0be636340db886f0e221ee45fc83df0fd2219444e880910ae0ea40188251034e03ba03dc07b025e0432068c2bb01a20432071c2e91016038a0bcc4990092215209dc2b1027629720bbc3950c2905ce04c80a10205017e2c28c070ae608dc02f40b3807e0bbc059820482e32e8c14b416f815e048206bc33501ad05b61478b2082d725bc4ab8bef06f226da0b2c14f069a0b6a0a0c70f14fa2bd40a0416381220b420afc86b10c905760248838813b027435c408986ba0222033c1850302019a0acc0b7180e1cec1778f0882af0164272414d8e8609a4603414b816e257a0a4c05d0f71051e4fb89dd1446165c00289e882833cc427b413d8e26001a09dc353101900960248024827310d434640d181a21f5209ac33506fd04ce53e8a45031d040e05d808c80a702bc046404b80a6012a049c093020504c60498de4825b014c04981388083024c0298040824b014c04982c88113024c02980888247014c04982f88243024c106411d8126085a08dc0930791046602980931ac503e604980f8805b024c029802c822f024c0bc406780a6024c033411580a612d2089c05307c5044602980931a1503fe029809318bd03f60298093176103de04980531ca903d60298c928033014c049801881e7014c0498a4681df024c02981e081db014c0b240eb8126014c6a240e78126250206fc05301260e8206bc053125503460298780818b024c02982288183014c3bf40bb80a61de205cc053012628da05ac05301261eba057c09300a61eaa055c0930f09027604987a68093024c024409b81261e8a04ac0930ef90236049879e810f024c51d408187ae094a03fc64115d101e64498cf880db01b450640759d423492036c9a117aa25ba02ec2b91341015e255839080a724a4389892280970aec0f9404386d20c5418b803314b21a3201ac6350c2a289a019c24104720474089843500a100964278428802b024c00a80250f4100a62a68354804f0d2c27483c30e560b7a010c11700a1007653b8ec2801f144c77080b500b9003653b868c8017185c005899f0c2a239400e84571f36301c5c6400b813a11fa004c0511d422b22003c00d001219c40038a2500160cdc00789cf02220a644f68db511921c5405d8b7b142206a44f1400f801a00240038a250042287c0a481fa801700340048007144a002c338851b131a0bc439a827d0eda3dc2004c00d0012003c13e898c801f0024007800d0cce009c512811101bd009e00686670232002a004c00f0012281c4e789bb0016003438b871513c20aac50886390be6009c3368a1f0d5228941248193032a3c5437484ee804f281c38a8a11001e1c5c15589e101d6273c005800d004e014c1808f72804f17cc4dd863907ae256c02180c916662da41368864801f002c0068021143e003c3b48a250e4207ec30a8617078607040e5837100a1003e007800b004200cc50f85111376003438b871501d6278404a8a110e6a18f43338a070be6009c4c682b109de1aec34681fd09c215f477e4027940e008450f80f7001500860058511001a1db433680eb0e69003e0078a07001a002c2b480870382072c16a400f80163c1c2b48511001a18140b981fd1cca2f740eb400b8e2a00840078a1f001627ec0068a110e2e27840138a070cce052430b8615137607040e5839b07760f0c31e8051178a02bc42284e5110e031460380fc804f1c5c5088021001e00cc50f800b001a07dc30285f30c6e009c00389bb0052012c59f81fd0a82151c7328905023629d41db8122805327841eb8a1f13f6125c494893f13da02545a2807f1b962f340c0818710d21b0435f8028804f003c7b740218e2e1c54006802113f6002c08889ed139e003c0198a1f13c22d140138075137600fc0038a2503f6020430a8865077e332c73c8c2280431c5438b800d02222d144fd8021001e287c03a89bb000e28943548a0704fa055a013c00f143e27ec00686670ce2196c50389bb1bf22842007c9fb004e003c4e781110546062c01a80d10182263201ac00f00160034088818b13da009c151815f139e289437389fb11fe24a449f80d900ae263438b8b45006a04e43f6806c80af003c01382a3144a2c7438b803591a62224467885b01b2002c006800f022227b44e78027144a27ec4f08f41168e0e6c24583b101da26ea007c00d0016009c512866d001e286401a87150e2e28444f0811513760f5c02b898d066e0ac403c804b09c213945ae869f024a281a03cc9e113f627b45a2821080af0bd405b8c7b1bfa060c27381a5061d00d6007800d0016009c51289fb12b600d438a82f10e2e03044f08177055a08d469b89a4806b002c007898d006a012c7424035801a) (ReplayFast.packedGroup 6 0x21ac4378d31057e03fa0a4c06100aa1a5c00e414797222dba069c5550972034a0a2c6150c3619a446141438972357c6da414185662f5a09fc44d0ddd0316062873c80e71584039413d8e1a0502098c52d0b1504662968440818b15b4062402d805a2a62073c0cd01cd00262878008822b0d2c1f64005800a069a089c4490599005e00b8172822318fc152401b80360462083c01b022501a609e8068806704f40194101827a062a037c13d00dd03ee09e814681eb04f40a440f1827a05aa02ec13d00b9024e09e8092806b04f401a40ef827a32f2074c13d03c9038609e80e081ab04f462240b3827a32c2048c13d03d9023e09e8d48810704f475b4081827a0bf203cc13d12dd01c609e89f680c704f43b94061827a285202ac13d1435013609e8a20808b04f44db4041827a277201ec13d1395009609e8988804704f44ab4021827a19ea00ec13d1405006609e8a268023001c006c13d0cfe1b9c00280c50d92008c022800d0e321c6c00c8263002223e44fb8a21140628344ee8147139600845b980730d660e6c00e8b60804304f40028263018a1b9c47c89f71442280c50689dd028e272c359807316e626dc337801d1e1e0e8c010888511062be44358a810d6a00940e94021827a23e42e48b650916255c096803f10ca0f2c20a401d90ae2a4c57a88831502172435a81ac802304f4155800504c6031433f88f913ee28845018a0d13ba051c00889cb12de1acc2f9807316e618ec02086b5011a026c16087cf10961efc0ce891700ee007442b8a9314fa2bd44418a8500c1007609e89cb028e27dc10f8f0f01460e8c5b28d0100a9006638d800d008a1b2400c8011827a1a3421d841d0022001451081d300c6284c418802106ce234c5d34019827a00340228023000a006400e8a21140625bc4c48a1304ed007609e81f7003200140628023008a003438c86e713ee288450181ed14261ce446a87910039006600280c50046011400687190e3605ec36486e7003204f44fb8a2113ba284c01e835512ad00f609e89f7016606944db831f0f26372a00cc13d000a03140bd84c913ee288450189dd028e25bc509813d097e17cc47c801900ee01b448b8865009a268200cc4bf0d661ad4039808d0f9e00641ee8ccb10ca2be4554886b110a1fb429a87b10219006604d88370c7612fc00c80c103ba00f41d5807119f2381c5404073867606145cd40718032026c0d688370b920eac03c888480db2de425f808319ce20b44188534803b04f40f68739119e200c4c48a0d0be623e41588b930fba06c40dc801d01ea06141384063827a001451089a11426074c0a187ec803b04f426284c709721c3c47c81ed131209dc7238115036206e40c380f504e100365a8875f0e7a003400e86c902a2238a006c75f0d921cfc006872a80c306b42e4404d90d614d45548073151a0c0c4374045827a1b2401187650e36018402281710e3205ec14b8005018a27744d08a03097e0d6c2f9804d072e01b2030c7650625011609e80450e322832022c13d06b21d9438d8023000a031430f804506ce0c4c02684ab00ba27744d08a03097e17cc437806d101a2d244ab866f007e14746fd404d8e3619fc09e8005018a013406c85bf11f201744ee89b71342288450184bf0c720c9c2f98209038221bc3dc87dd03d2079c06680cb1046223c40d86b3060e0c2408380610fae02340c4824d06f501863f880bb049e0e7a026c04d027a12fc4ee404d827a280c09e85f300ba27747018956808b04f436487650e36008c03085af09460dac02285e70bda018c04080710a523a2402684e91d4607f408040818d921d942d7836b01d203c448b868d004210ec047406380c2147406a807113be3a2409f808f08760f9424440458d921a3409e84a30b5e1d941b58eb50d923a0c7508045028a0544153814f0e360aac2a5806300c2008c21d808f0e0a1bfc07780d50cde083c71f89b71396280c0f58988808b1b2400281110b21008e09887650d921a3463c80051e22128c1b280231ca60e2c1b486f0804704f409887650d9231e478884a30d1a001425484410e36015c38c81710eb60a5c18985950bb6175c2d88233004606cc1058663055601144ee89b7141a28844e58245010205ac04880fa8047185c011861482631c6c364868d000a04c422a8475075e11043308176826304f447c86c90d1a107430280050cfe1b9c0ea8a2103a6075c509887310622edc42d88d3139604c478741d7827a26dc20e8005018a27740a384bf0e322834590815f03a5075663c86c90ebe3c420e9c13d000a03144ee84bf028e28845098530839704f47a941c9827a3412010c0210d1d05c63b28170821704f447c89a1142a042c0838102838b0d1410141c1857235720dec639007906de2f980f6836b0f5c25f8bea83470014062402b834600aa0d9c68d146610d44738050822311643464109856604243ee8218805f04441c2802f0666014a0cec19d1341001e0038a228207109c211810280cf0f5403385ce835b025470841ab8a2e34320d3c71b0425069605b8f82823f047c1d5419b8e860c5411c8c06803b1b243af801d16a10656043862680430084346405f80be071c56a8b8c832737cc1e1861b05ae13a2019c2df05b607342d34021847e08e4019838b0862201c010418f955a055a059c5170166389a073c0cb01cd))) (q (q (ReplayFast.packedGroup 6 0xf40008af30eca1c6c38c804102f600dc35d86c30d8a1a0402b804500ce01e447480c70049019e1eb85fb0aaa12e40f181690c820aec15e8b69027a02fc066885710d6037c480812f1a6500de0e480010e3205ec3b2871b0082000c00f8061006e0ac401288e900f20ac401280850bf61a640338a7d1eae01fc31a8045133e0662033c079007a155425c8af310ae019c31a866116fe011444e82850259019e700803c806f1c640bd85fb0e36010401e855509721ee442b87ff006e00944748079154a18d472440379c8e031c0d483d3008900ae0018061005600dc0a480550d3a1a6c0038605033a0094190835b007a2bcc0d184b90e3205ec2fd8bd51bb6050410487ff0142079c0be8b92806f00ac012819d000600f403080370396013400381a30972027c40686a70c0a0c841ad8af31bc61c640bd80d50bf6079c6ed81410ffe02840598e46806f00043b580c5033a00ac012832106b60174001803d00c22bcc25c803700fa05ec2fd810101ea04240a087dd041222743ff80a1103607a40f38b93060e06a412c868300ce1a843068017011a18941ed80ae80cf2a7400e4037800600f425c819d00560094190835b00ba018403c803707ce05ec65281a917261ffc40b81751bb500de03c803d09720674190801d01de0a0a015c0010056072c695814880570674001803d00c200dc0338ca5005601b2033c0010392013402cc191000d00de0e68079033a000c01e806100fa00ae0bd85fb17aa12e4007c1a3000d000e000806115e6132400180450056019c55c804d01a20b0c0078baf0c9632947858f0100b6267c0e3807900b204ac03b807500663b8408b80411be6008c3df80c9033a017401b80a706b6038a007c0d100ce00ac0018045000205ec007805d11d201e404181cf038e3a845d48023050a01042808ce502ad020e474808306820d0c56b400f80c20344000802b00ce2ae40268003008a003c0ce832711d20d6c0bd807901aa19040f1880d04f229b2007c17b11d2001c0d1871b008212fc0788ba9016e003c2bd840881a30184000802b00ce2ae40268003008a009400380c783460ac438d8719008205ec25f81690bf61ee403c87ff0cc6031a059c1bb0fc2045a033c00103920134018cab3000d00ae015800080070004001802b83962ae40a4400380022edc0e48331009900060308031003a01f40bd85fb0056015435e800100060114024c3c100aa05ec094861b006a01e40d48318805320ac3ff400380fa00a4003806102f617ec0d1871b07de0342000c06100fa05ec0158055000e068c01480710002011401e84970c7a153425c86bd15e6040472c8883115e019a000c3ef000e00c401481a300c201f40bd85fb0056015434e869b016613ac038803d020222742fd84b90fba229c41688310f72215c2a686bd15e62fe426980d90b36166402480010006109c1c385370d1218b4097827501bd01261cd801d15e60eb44198839107601241f080a1172e03a401240d9897214c4698842701b102ce038803d0a9a12e40bd8af3008203ec0598bf9021e21cc3dc80d11a62215c1f784d301b30eb4097815c81a303ec02281b5008100ae030807d02f617ec00381a3005200c400e8071015601a402685510112010407d84bf0f7220b4464882f10621fb439c8dcb0a6a067418f8045020a00ac54740698ebe01a2055c6e700c201f40bd85fb000e068c01480310e36028e038803d0a9a12e40bd804101f602cc5fc810f110a2fac5a383d707be044a044c71b000d01f638c8006805300a4003404b863e0cdc3a1804c80531c6c0d1804b004600c400e8071008201f4014803c80fb01c4011804100fa01740e2808880fb068c1ba804c8097012c01e8031003a018402e82b105760af401281c5009a072435386a5176e001c022804d00e22bcc0d1871b008203ec039809b0206030403e81d2810b0ac40f1802500db23a403c404b800e1c6c387870d00620074038804101f6012c02682b1004a001c0d1854d010a216c3f58af909a213cc27a806d08a223ec02e82bb05c60d14083816716a20fcc1fa807916de0152042c1a30a9a1c3c0308873110a14d42988de10162109c02e808515e60bfc068404b81f60104038806115e61a6435386a500e60124055809b10aa1f04158855b00e6036457982bd0096028c5aa825315260f441ec8883187d0226158802480fb057c690402b863609bc01540318062001a035c5171591014e0c2818100a500c6302814903961d7c018803d00d31cfc03488288063181403081cb029200c40358bee806300c438d80fa80632fbc03881a30a9a12e4264875f15e61c644148b5102f605445b98131008a117437f866f011201e4018802480d701c40d1854d0c0a01840a486a30d4217d427580fb0da61b441c5810b034612fc0308af3152621ac437814f16aa1344698819d00fa048c082819700d5042e30281490da61b441c580710346153425f80610d4617d427580fb15e62194441806d02e2182c5b08bf910ae20ac2988d31020a042c03581971bc2040a085c19d057e042a0b8c6cf02f6068c27580fb10ca30ec1ee84bf09ea2a0444e86bb0bea2bcc0ca4089834612fc3af86a30d4217d427580fb00e22bcc782873d0e7e00f42a5831f068a06740a7888301620174044414f90d6053c213853082d70f741d182fa829f) (ReplayFast.packedGroup 6 0x2c742a8807100aa1aa400e854b0385006631e8045001e04a400c4013817a056c09b8094801b306c006401180061aa400e400d81ce18aa000c0110001002e0b08530800701340098605000e002c01281a3004e006c373800d00c20ac400187190e3605ec2fd80a28007001c005802500360ac40d1800d00c2004c414854b16a20c7c3af8027007a12e46f58583033a099c652817b07ce000c021401b80aa001c0d18027007a12e4579800b004a0ac400d854d00520674190835b153200b465d880d1046220c70b8cb300ae0df406180b5015e0a743e180630b2e033a014c001000e002c01281a3004e00f425c82b100361534029805515e60bfc0248a99013200b44118865110602c4061804b008e0a74017837d06c200dc3e8884d021a1c6c02381a30a9a030c33f85bf09722bcc02080fb168e340c38c817b0f660f740d78429172600a4299402d800e068c013803d097200b400940498002006c02a80491106002c01283330097001c0d18027007a1534009867f0016009425c82b100a6181439b871b15e6010402f8b468093004c003800b004a000402583330cfe068c013803d09720ac400d854d00a616fc57986050e6e2a4c268839b009201141d2809c8093004c30a800b000e068c0138669028a33840fc845906ce377c098401b8026002c00381a300e21d846f5873f1806006c0004043897217ec5fc871107362024605861c805b002c0128801172606a41b9401b80a22ac419486d904c20122009c043004e001c009800d0155004e00e807d000e068c0218071004e002c012805502f600f42a684b915e60ac400980530036220c05880c302dd006e01e84b90562014c00985f315e62a4c080802d0d5a295426883210242006c07987f103ce08bc0cf405381420cd454c4043800e068c013803d09720074579800b004a0ac4000867f001a1c641c0805502f6067400985f30f721f741ad83210ffe206c5f38307195a049c127400b800e1c6c02080070346009c01e84b915e6016403880fb0a9a014c021819d00ba0d6c000800d00aa1c640bd80db021e011455d800b00f203dc406881307e217fc549886b11120c8c03480ff1a61010e03880070346009c01e854d0972010407d8b6d00460d14035816700aa01e414f800100860c2c38c808b035205ec34681e3001e107410087e910d614c2029c04100b201c400381a3004e00f42a684b901f62db4579801d00ce01b403c8001001a0154037807d02f6078c0b5807502f6078c2a684b915e6004c3568053110a216c3f584d10c1e068203ac2bd057602ec356879500c600ec0a3406d803a010402c8071000e068c013803d0a9a12e407d8b6d00462bcc03e817b000201b40ce805d06b606da036c2ef000e068c013834500861d0c7c182d90116059409881bf027202a2033c071000e068c013803d0a9a010407d8b7300cd01ae0c6800680d315641c6406589722a4c43584d300f634c2028c73d0e7e0544347868d04c229dc02840639bc202342ac8cce80931a4c08c82670485002e0ce800b1576193c06a8078806304fc018403f810e18aa01ac1f7004100c60bc86ee804f009c018803f004a01c4003806900c60f04000861b028a06a434786bb0116055402a812900f20a7c5de83c1006a05ec57982b10092078c10087e90fce1fac4008a451162350c640818301ae1bba031c027006200fc00380690e321c6c0bd804500aa068c0388025008203ec25f8b2117762194434854b100221140258bc70736186c0d4816309d1017e24a809c807f01f40138007004a00fc0188071003a068c2648069003201545f7817b033a0acc009835b0be60c8457984bf1c0603d4104886f0382042441087ff03ce227407380cb026a0b2c56880a50f7a049202bc35d19d100fe003871b007d004e0098a6b030500fe01880fb000e3af40208071003a015c013802503461c640bd801900020ac401f84bf10ca13cc1ee8a8116f2220c40685f315e60fbc264811b0306039c1ac8037036220d408f822b033500fe01880071d7a015c0208719000200740bd801901f6009c0128ebd00aa1ab40188071056217cc0d184bf15e600fc6658bcd10da2be436086bf102a22146cd80530172153c2a98094807f009c0128ebd00aa1ab407285f300e22bcc0d183cf07be019401185171922018c5c58079180e161c2c2873b035200fc11c805f029a1064209821509be35ba032c4bf16da2d64064854f0aa621b4046881501d5014e2e585c9018612540294057800e3af40d1803101c22bcc022801d00e2010402a80fb00ce12fc24b805680c701ac762405f855e397c36c869080af17cc5dd83d7037a05b42a98bcd04f6060435f816e804f3b440138761000d009e02f805500023b44013801d00c6019402b8c070e76056403c806f053e2d2c38c81a904be05ec2f98bd103a1019e38c817a80af02dc03880551a2e01043a1872b00ae01140d184e90e320e6c0bd8dcb1a0e2f1a032c05f1da2018c0d18071004601942a5835517dd019602f8ed100c6068c56e819d0e36008c02084bf01f611e202fcf05000d009e1a580010e86045402f83450e56054c013818e80af0ef4032403786c204ea015c0710aa22eea00fcaf3015e024c04b808c801f18fc03c40038cc601e2000c00f00560004001804d0702001a001c00700c21a9c0e4801f0006)) (q (ReplayFast.packedGroup 5 0x7241f7801500022bcc0018027011e001c38d8041001200140d182ff00f20a7c0bd800f007a1ac435780130b7e005c00c808d0016003409988570fce208448080dd16e1002e0138009007a05ec35d86bf0d821a3420e80af001605fc3c888768033009c0018079053e002401e8e211b7e351a00bc0010006009c579807902f6003c04782ff000e1c6c00985bf0d5e1ac40208009000a068c01e8017001a04cc46487e7003900360138af302f6078c14f83610032203c44f8b7f0c560034175401980062bcc0138361001200f42aa88731162233c3778e210055005e0138af3000e1c6c0208009000a05ec03c81e3001e1aec35f86c10d1a107400b8019101e227c07e82ed0e1a0aec07386288033000c5798027000e068c004803d02f621cc08e800b0249005e5798003004e05ec36086bf0d5e1ac40078079001200f41b18037015e02543ca8e210076233c3f58b7080272bcc01380030d5e1ac40208009007a068c2aa817b00e203ec0098073013602343cc87cf00762dc43f480d300ca0554045401580320042009c3750005002600180010022005404780170036004c0048021010200e47808042802f000c008817b00e2001c0d18bef0aa20d540148023002e011200acaf3004e000c35786b1002205ec01280470032007c30d8023008a18d41cd800703461c6c02084bf01920f5c07c8b331a4e209443486ed0dd2123c4228a6902fe351c1fe862b03d20052005c0030aaa12e40058d328057025401880ed08ca14c2014c0030056009a008c011004f000402a4009805e00a40044013805a004c02780270069004e0198ea100250076710801d16e1004e0c98012806700cc00940478296004a021c0ad002500e602d8012806b315c009402f9be6004a016c0b7002500a61a18012804f073c0094025839a004a00fcaa10025007604a8e2880370f040e180131dbe3a8200ccabb0025005e00980b7035500261e1804f0012004c02d861b039a0082009c07d0002001c0d180250006024402a817b0562004c01e855502860bdc2fe85ff0d5e1ac400b401382f6000402a8019000e0094158817b0002015457980030346022402084bf0d52007400988cf1006203c421889f0fba391c5e981831b3617f42ff81a9145e01141eb80f9008a06a400e817b00aa000c35786b10c36009c00f839b0fc60444247879b00720fea009c007004a000c000805502f60ac40d18089008212fc354801d01222bcc3588b1d067e1abc04d808d0fc2006c02283d7002617f42ff80c10196009c5c987ff148a2bd407585a109f5009e0d481bb006a185a009c7dd09de2094009401b800e068c00180250002) (ReplayFast.packedGroup 2 0x1f40008027000605ec00280450c7a002401e8011001601e40038021053e078c0d186170c2a15540d4839b04021fa45498d228017009c000800315e600440e4817b000a011431e8009007a009430d839b1f36001c0d185550d1a1aec38d804107ae348c17d88570b4229f457a8c13040e00fa002c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470634 : (runProg 6 (evenMask 217) (s2470634,get4 s2470634 0) p2470634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  intro h27 h28 h32 h44 h54 h58 h59 h61 h63 h64 h91 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470634 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z973 u28 28),Z4149,(R Z973 u28 28),(R Z973 u28 28)⟩,(R Z1825 u44 44),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z379 1),Z3758,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R u71 Z2000 71),(R u54 Z2703 54)⟩,⟨⟨Z578,(R Z3938 u63 63),Z578,Z578⟩,Z1431,Z2250,(R Z2907 u118 118)⟩,⟨⟨(R u32 Z749 32),Z4056,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R u32 Z1611 32) u64 64),Z2369,Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3614,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1001,(R Z4165 u60 60),Z1001,Z1001⟩,Z1858,Z2604⟩,⟨⟨Z440,Z3789,Z440,Z440⟩,Z1186,Z2043,(R u54 Z2759 54)⟩,⟨⟨Z622,Z3972,Z622,Z622⟩,(R u32 Z1482 32),Z2269,(R u123 Z3083 123)⟩,⟨⟨(R u65 Z821 65),(R Z4087 u60 60),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1698,Z2393,Z3373⟩⟩,⟨⟨⟨Z188,Z3653,Z188,Z188⟩,Z1048,(R Z1900 u69 69),Z2657⟩,⟨⟨Z473,Z3854,Z473,Z473⟩,(R u57 Z1235 57),(R u57 Z2078 57),Z2813⟩,⟨⟨(R u70 Z664 70),(R Z4014 u63 63),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,(R (R Z2323 u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z875,Z4115,Z875,Z875⟩,Z1733,Z2437,Z3417⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3715,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1091 70),(R Z1952 u118 118),Z2685⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3915,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1321 u122 122),(R (R Z2164 u105 105) u122 122),Z2855⟩,⟨⟨(R u7 Z701 7),Z4036,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 (R u27 Z1539 27) 32),Z2345,Z3293⟩,⟨⟨Z905,(R Z4131 u63 63),Z905,Z905⟩,Z1768,Z2476,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z4153,Z981,Z981⟩,Z1839,(R u54 Z2548 54)⟩,⟨⟨(R u65 Z396 65),Z3762,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1150 71),Z2005,(R Z2726 u61 61)⟩,⟨⟨Z596,Z3948,Z596,Z596⟩,(R Z1451 u61 61),Z2255,(R Z2911 u118 118)⟩,⟨⟨Z761,(R Z4060 u60 60),Z761,Z761⟩,(R u1 Z1647 1),Z2376,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3619,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1013,(R Z1875 u5 5),(R Z2618 u59 59)⟩,⟨⟨Z450,Z3816,Z450,Z450⟩,Z1202,Z2051,(R u54 Z2764 54)⟩,⟨⟨(R Z630 u69 69),(R Z3977 u63 63),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1486,Z2273,(R u123 Z3087 123)⟩,⟨⟨Z845,Z4103,Z845,Z845⟩,Z1710,Z2410,Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3660,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1056 u69 69),(R u6 Z1918 6),Z2666⟩,⟨⟨(R u27 Z484 27),Z3873,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1291 u28 28) u58 58),Z2117,Z2834⟩,⟨⟨(R u70 Z673 70),Z4022,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,(R (R Z2328 u105 105) u125 125),(R u123 Z3243 123)⟩,⟨⟨Z882,Z4119,Z882,Z882⟩,Z1743,(R (R Z2456 u44 44) u64 64),Z3434⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3721,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1105 u118 118),(R u7 Z1967 7),Z2689⟩,⟨⟨Z560,Z3919,Z560,Z560⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2168 u105 105) u122 122),(R u54 Z2862 54)⟩,⟨⟨(R u71 Z717 71),Z4041,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1576,Z2356,Z3302⟩,⟨⟨(R u27 Z916 27),(R Z4137 u60 60),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1796,Z2483,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z993,(R Z4157 u63 63),Z993,Z993⟩,Z1846,(R Z2565 u58 58)⟩,⟨⟨Z421,Z3776,Z421,Z421⟩,(R u71 Z1156 71),Z2019,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R Z604 u5 5),Z3957,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1462,Z2261,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z786 u96 96),Z4079,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1661,Z2380,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3629,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,Z1881,(R u123 Z2629 123)⟩,⟨⟨Z457,Z3828,Z457,Z457⟩,(R u57 (R u27 Z1220 27) 57),Z2061,(R u54 Z2768 54)⟩,⟨⟨(R u6 Z642 6),Z3991,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1491,(R Z2297 u61 61),Z3097⟩,⟨⟨Z854,Z4107,Z854,Z854⟩,Z1720,Z2418,Z3386⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3689,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1924 6) 54),Z2677⟩,⟨⟨Z501,Z3877,Z501,Z501⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2138 u44 44) u58 58),Z2840⟩,⟨⟨(R u70 Z679 70),Z4026,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1529 u96 96),Z2332,Z3247⟩,⟨⟨Z892,Z4123,Z892,Z892⟩,Z1748,Z2463,Z3443⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3735,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1118 7),(R u7 Z1977 7),Z2693⟩,⟨⟨Z566,Z3927,Z566,Z566⟩,Z1416,Z2188,Z2890⟩,⟨⟨(R u71 Z726 71),Z4046,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1585 u91 91) u96 96),Z2360,(R Z3314 u96 96)⟩,⟨⟨(R Z948 u91 91),Z4141,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1800,Z2487,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3591,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z997,(R Z4161 u63 63),Z997,Z997⟩,Z1850,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z431,Z3783,Z431,Z431⟩,(R u32 Z1172 32),Z2033,(R u54 Z2755 54)⟩,⟨⟨Z613,Z3965,Z613,Z613⟩,(R Z1478 u125 125),Z2265,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u1 Z795 1),Z4083,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1687 u105 105) u113 113),Z2384,Z3353⟩⟩,⟨⟨⟨Z162,Z3641,Z162,Z162⟩,Z1039,Z1889,Z2650⟩,⟨⟨Z466,Z3837,Z466,Z466⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2070 57),(R u54 Z2778 54)⟩,⟨⟨(R u6 Z650 6),Z4003,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1496 32),Z2304,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z863,Z4111,Z863,Z863⟩,Z1725,Z2424,Z3410⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3708,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u54 (R u6 Z1076 6) 54),(R u70 Z1940 70),Z2681⟩,⟨⟨Z527,Z3904,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),Z2154,Z2846⟩,⟨⟨(R u7 Z691 7),Z4030,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1534,Z2340,Z3257⟩,⟨⟨Z898,Z4127,Z898,Z898⟩,Z1757,Z2467,Z3470⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3746,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1127 7),(R u71 Z1993 71),Z2697⟩,⟨⟨Z574,(R Z3933 u60 60),Z574,Z574⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2195 u44 44) u59 59),Z2903⟩,⟨⟨(R u71 Z732 71),Z4052,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1595 32),Z2365,Z3318⟩,⟨⟨Z955,Z4145,Z955,Z955⟩,(R Z1821 u44 44),(R u57 Z2497 57),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z975 u28 28),(R Z4150 u60 60),(R Z975 u28 28),(R Z975 u28 28)⟩,Z1828,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z382 1),Z3759,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1144 71),(R u71 Z2002 71),(R u54 Z2704 54)⟩,⟨⟨Z579,Z3943,Z579,Z579⟩,Z1434,Z2251,(R Z2908 u118 118)⟩,⟨⟨(R u32 Z751 32),Z4057,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2371,Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3615,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1002,(R (R Z4166 u60 60) u63 63),Z1002,Z1002⟩,Z1860,Z2610⟩,⟨⟨Z442,Z3791,Z442,Z442⟩,Z1190,Z2045,(R u54 Z2760 54)⟩,⟨⟨Z625,(R Z3973 u60 60),Z625,Z625⟩,(R u32 Z1483 32),Z2270,(R u123 Z3084 123)⟩,⟨⟨(R u65 Z824 65),Z4088,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1701,Z2395,Z3375⟩⟩,⟨⟨⟨Z189,Z3654,Z189,Z189⟩,(R Z1051 u69 69),(R Z1901 u69 69),Z2659⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,Z1269,(R u57 Z2080 57),Z2818⟩,⟨⟨(R u70 Z667 70),Z4016,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,(R (R Z2325 u105 105) u125 125),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z876,Z4116,Z876,Z876⟩,Z1736,Z2439,Z3425⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3716,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),Z1958,Z2686⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3916,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u27 Z1336 27),(R Z2165 u105 105),Z2857⟩,⟨⟨(R u7 Z704 7),Z4037,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 (R u27 Z1540 27) 32),Z2346,Z3296⟩,⟨⟨(R u27 Z907 27),Z4132,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1769,Z2480,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,Z4154,Z984,Z984⟩,Z1840,(R u54 Z2553 54)⟩,⟨⟨(R u65 Z399 65),Z3763,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1152 71),Z2011,Z2742⟩,⟨⟨Z599,Z3952,Z599,Z599⟩,(R Z1453 u61 61),Z2257,(R u57 Z2926 57)⟩,⟨⟨Z769,Z4061,Z769,Z769⟩,(R u1 Z1649 1),Z2377,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1022,(R Z1876 u5 5),(R Z2619 u59 59)⟩,⟨⟨Z451,Z3817,Z451,Z451⟩,(R Z1210 u96 96),Z2054,(R u54 Z2765 54)⟩,⟨⟨Z633,(R Z3978 u63 63),Z633,Z633⟩,Z1487,Z2274,(R u123 Z3088 123)⟩,⟨⟨Z847,Z4104,Z847,Z847⟩,Z1715,Z2411,Z3382⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3661,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,(R u6 Z1920 6),Z2674⟩,⟨⟨(R u27 Z490 27),Z3874,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1292 u28 28) u58 58),Z2124,Z2835⟩,⟨⟨(R u70 Z674 70),Z4023,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1525,Z2329,(R u123 Z3244 123)⟩,⟨⟨Z884,(R Z4120 u60 60),Z884,Z884⟩,Z1744,(R (R Z2458 u44 44) u64 64),Z3437⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3722,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1110,(R u7 Z1973 7),Z2690⟩,⟨⟨Z561,Z3920,Z561,Z561⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2170,(R u54 Z2863 54)⟩,⟨⟨(R u71 Z720 71),Z4042,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1581 u91 91) u96 96),Z2357,Z3304⟩,⟨⟨Z925,Z4138,Z925,Z925⟩,Z1797,Z2484,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z994,Z4158,Z994,Z994⟩,Z1847,Z2583⟩,⟨⟨Z424,Z3778,Z424,Z424⟩,Z1158,Z2022,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z609,Z3958,Z609,Z609⟩,Z1468,Z2262,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R Z789 u96 96),Z4080,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u65 Z1670 65),Z2381,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1034,Z1883,Z2630⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,(R u57 Z1223 57),Z2062,(R u54 Z2770 54)⟩,⟨⟨(R u6 Z644 6),Z3993,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1492 32),Z2298,Z3098⟩,⟨⟨Z856,Z4108,Z856,Z856⟩,Z1721,Z2420,Z3388⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3690,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1069 6),(R u54 (R u6 Z1925 6) 54),Z2678⟩,⟨⟨(R Z524 u91 91),Z3878,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1306,(R (R Z2140 u44 44) u58 58),Z2841⟩,⟨⟨Z682,Z4027,Z682,Z682⟩,(R Z1530 u96 96),Z2333,(R u123 Z3254 123)⟩,⟨⟨Z894,Z4124,Z894,Z894⟩,Z1751,Z2464,Z3445⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3737,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1120 7),(R u7 Z1978 7),Z2694⟩,⟨⟨Z567,Z3928,Z567,Z567⟩,Z1417,(R (R Z2191 u44 44) u59 59),Z2891⟩,⟨⟨(R u71 Z727 71),(R Z4047 u63 63),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1586 u91 91),Z2361,(R Z3315 u96 96)⟩,⟨⟨(R Z949 u91 91),Z4142,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1802,(R u57 Z2490 57),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3593,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,(R Z4162 u60 60),Z998,Z998⟩,Z1851,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z433,Z3784,Z433,Z433⟩,(R u32 Z1174 32),Z2034,(R u54 Z2756 54)⟩,⟨⟨Z616,Z3966,Z616,Z616⟩,(R (R Z1479 u89 89) u125 125),Z2266,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u1 Z798 1),Z4084,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1693,Z2386,Z3357⟩⟩,⟨⟨⟨Z163,Z3642,Z163,Z163⟩,Z1041,Z1890,Z2651⟩,⟨⟨Z468,Z3839,Z468,Z468⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2072 57),Z2806⟩,⟨⟨(R u6 Z651 6),(R Z4009 u60 60),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1497 32),Z2306,Z3200⟩,⟨⟨Z868,(R Z4112 u63 63),Z868,Z868⟩,Z1727,Z2433,Z3412⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3710,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u54 (R u6 Z1077 6) 54),(R u70 Z1944 70),Z2682⟩,⟨⟨Z528,Z3906,Z528,Z528⟩,(R (R Z1318 u89 89) u122 122),Z2156,Z2847⟩,⟨⟨(R u7 Z694 7),(R Z4031 u63 63),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 (R u27 Z1535 27) 32),Z2341,(R Z3261 u125 125)⟩,⟨⟨(R u27 Z900 27),Z4128,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1758,Z2470,Z3471⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3752,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1129 7),(R u71 Z1994 71),Z2698⟩,⟨⟨Z575,(R Z3934 u60 60),Z575,Z575⟩,(R (R Z1424 u91 91) u96 96),(R Z2196 u59 59),Z2904⟩,⟨⟨Z735,Z4053,Z735,Z735⟩,(R u32 (R Z1608 u28 28) 32),Z2366,Z3319⟩,⟨⟨Z963,(R Z4146 u63 63),Z963,Z963⟩,Z1822,(R u57 Z2499 57),Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3568,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z976 u28 28),Z4151,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1836,Z2541⟩,⟨⟨(R u1 Z385 1),Z3760,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1146 71),(R u71 Z2003 71),(R u54 Z2706 54)⟩,⟨⟨Z580,Z3944,Z580,Z580⟩,Z1449,Z2252,(R Z2909 u118 118)⟩,⟨⟨(R u32 Z755 32),Z4058,(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2372,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3616,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1003,(R Z4167 u63 63),Z1003,Z1003⟩,Z1866,(R Z2615 u59 59)⟩,⟨⟨Z443,Z3792,Z443,Z443⟩,Z1193,Z2048,(R u54 Z2761 54)⟩,⟨⟨(R Z627 u69 69),(R Z3974 u60 60),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1484 32),Z2271,(R u123 Z3085 123)⟩,⟨⟨(R u65 Z830 65),(R Z4089 u63 63),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1704,(R Z2406 u63 63),Z3376⟩⟩,⟨⟨⟨Z190,Z3656,Z190,Z190⟩,(R Z1053 u69 69),Z1905,Z2660⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,Z1275,(R u57 Z2081 57),Z2819⟩,⟨⟨(R u70 Z668 70),Z4018,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1514,(R Z2326 u125 125),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z878,Z4117,Z878,Z878⟩,Z1741,Z2444,Z3432⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3718,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),(R u7 Z1962 7),Z2687⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3917,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u27 Z1339 27),(R (R Z2166 u105 105) u122 122),Z2858⟩,⟨⟨(R u7 Z706 7),Z4038,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1545 27),Z2348,Z3298⟩,⟨⟨Z911,Z4133,Z911,Z911⟩,Z1773,Z2481,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,(R Z4155 u60 60),Z988,Z988⟩,Z1841,(R u54 Z2554 54)⟩,⟨⟨(R u65 Z405 65),Z3764,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),Z2016,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3955,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1456,Z2259,(R u57 Z2927 57)⟩,⟨⟨Z772,(R Z4062 u63 63),Z772,Z772⟩,(R u1 Z1650 1),Z2378,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3625,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),Z1879,(R Z2620 u59 59)⟩,⟨⟨Z453,Z3823,Z453,Z453⟩,(R Z1213 u96 96),Z2059,(R u54 Z2766 54)⟩,⟨⟨(R u6 Z635 6),Z3979,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1488,Z2276,Z3095⟩,⟨⟨Z849,Z4105,Z849,Z849⟩,Z1716,Z2412,Z3384⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3663,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1060 6),(R u54 (R u6 Z1921 6) 54),Z2675⟩,⟨⟨(R u27 Z493 27),Z3875,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1293 u28 28) u58 58),Z2126,Z2836⟩,⟨⟨(R u70 Z676 70),Z4024,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1526,Z2330,Z3245⟩,⟨⟨Z886,Z4121,Z886,Z886⟩,Z1745,(R (R Z2460 u44 44) u64 64),Z3439⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3724,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1113 7),(R u7 Z1974 7),Z2691⟩,⟨⟨Z562,Z3925,Z562,Z562⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2181,(R u54 Z2875 54)⟩,⟨⟨(R u71 Z721 71),Z4044,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1582 u91 91) u96 96),Z2358,Z3307⟩,⟨⟨Z928,(R Z4139 u63 63),Z928,Z928⟩,Z1798,Z2485,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3579,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z995,(R Z4159 u60 60),Z995,Z995⟩,Z1848,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z425,Z3780,Z425,Z425⟩,Z1163,Z2025,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z610,Z3959,Z610,Z610⟩,(R (R Z1476 u89 89) u125 125),Z2263,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z790 u96 96),Z4081,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u65 Z1673 65),Z2382,Z3351⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,Z1035,Z1884,Z2647⟩,⟨⟨Z460,Z3833,Z460,Z460⟩,(R u57 Z1225 57),Z2063,(R u54 Z2771 54)⟩,⟨⟨(R u6 Z647 6),Z3995,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1493 32),(R Z2299 u61 61),(R Z3104 u122 122)⟩,⟨⟨Z858,Z4109,Z858,Z858⟩,Z1722,Z2421,Z3390⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3696,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u54 (R u6 Z1073 6) 54),(R u70 Z1935 70),Z2679⟩,⟨⟨(R Z525 u91 91),Z3879,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1307,(R (R Z2141 u44 44) u58 58),Z2844⟩,⟨⟨Z686,Z4028,Z686,Z686⟩,(R Z1531 u96 96),Z2335,(R u123 Z3255 123)⟩,⟨⟨Z896,Z4125,Z896,Z896⟩,Z1752,Z2465,Z3446⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3739,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1122 7),(R u71 Z1988 71),Z2695⟩,⟨⟨Z569,Z3930,Z569,Z569⟩,Z1421,(R (R Z2193 u44 44) u59 59),Z2892⟩,⟨⟨(R u71 Z729 71),Z4049,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1589 32),Z2362,(R Z3316 u96 96)⟩,⟨⟨(R Z950 u91 91),Z4143,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1803,(R u57 Z2493 57),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3596,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z4163,Z999,Z999⟩,Z1852,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z434,Z3786,Z434,Z434⟩,(R u32 Z1178 32),Z2040,(R u54 Z2757 54)⟩,⟨⟨Z618,Z3968,Z618,Z618⟩,(R (R Z1480 u89 89) u125 125),Z2267,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u1 Z804 1),Z4085,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1695,Z2387,Z3359⟩⟩,⟨⟨⟨Z164,Z3651,Z164,Z164⟩,Z1043,Z1892,Z2653⟩,⟨⟨Z469,Z3840,Z469,Z469⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2074 57),Z2807⟩,⟨⟨(R u6 Z653 6),(R Z4010 u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1499,Z2311,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z872,Z4113,Z872,Z872⟩,Z1730,Z2434,Z3413⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3712,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1086 70),(R u70 Z1946 70),Z2683⟩,⟨⟨Z538,Z3908,Z538,Z538⟩,(R (R Z1319 u89 89) u122 122),Z2158,Z2853⟩,⟨⟨(R u7 Z695 7),Z4032,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1536 32),Z2342,Z3291⟩,⟨⟨Z902,(R Z4129 u60 60),Z902,Z902⟩,Z1760,Z2471,Z3479⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3756,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1130 7),(R u71 Z1997 71),Z2699⟩,⟨⟨Z576,Z3936,Z576,Z576⟩,(R (R Z1426 u91 91) u96 96),(R u123 Z2215 123),Z2905⟩,⟨⟨Z739,Z4054,Z739,Z739⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2367,Z3320⟩,⟨⟨Z964,Z4147,Z964,Z964⟩,(R Z1823 u44 44),(R u57 Z2502 57),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z977 u28 28),(R Z4152 u63 63),(R Z977 u28 28),(R Z977 u28 28)⟩,Z1837,(R u54 Z2547 54)⟩,⟨⟨Z391,Z3761,Z391,Z391⟩,(R u71 Z1148 71),(R u71 Z2004 71),(R u54 Z2707 54)⟩,⟨⟨Z590,Z3946,Z590,Z590⟩,(R Z1450 u61 61),Z2253,Z2910⟩,⟨⟨(R u32 Z758 32),Z4059,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u1 Z1644 1),Z2374,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3617,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1004,Z1869,(R Z2616 u59 59)⟩,⟨⟨Z446,Z3805,Z446,Z446⟩,Z1196,Z2049,(R u54 Z2762 54)⟩,⟨⟨(R Z628 u69 69),Z3976,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1485 32),Z2272,(R u123 Z3086 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4102,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1707,Z2409,Z3378⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3658,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1054 u69 69),(R u6 Z1909 6),Z2663⟩,⟨⟨Z481,Z3868,Z481,Z481⟩,Z1286,(R u57 Z2083 57),Z2833⟩,⟨⟨(R u70 Z670 70),Z4021,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,(R (R Z2327 u105 105) u125 125),(R u123 Z3242 123)⟩,⟨⟨Z880,Z4118,Z880,Z880⟩,Z1742,Z2450,Z3433⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3719,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),(R u7 Z1965 7),Z2688⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3918,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2167 u105 105) u122 122),Z2859⟩,⟨⟨(R u71 Z714 71),Z4039,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1575,Z2351,Z3301⟩,⟨⟨(R u27 Z913 27),Z4134,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1795,Z2482,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z4156,Z990,Z990⟩,Z1842,(R u54 Z2560 54)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3775,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1155 71),Z2017,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3956,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1457,Z2260,(R u57 Z2928 57)⟩,⟨⟨Z778,Z4078,Z778,Z778⟩,(R u1 Z1656 1),Z2379,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3627,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1028 u5 5),Z1880,(R u123 Z2625 123)⟩,⟨⟨Z454,Z3827,Z454,Z454⟩,(R Z1214 u96 96),Z2060,(R u54 Z2767 54)⟩,⟨⟨(R u6 Z638 6),Z3980,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,Z2283,Z3096⟩,⟨⟨Z850,Z4106,Z850,Z850⟩,Z1718,Z2416,Z3385⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3670,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1063 6),(R u6 Z1923 6),Z2676⟩,⟨⟨Z496,Z3876,Z496,Z496⟩,(R Z1294 u58 58),Z2135,Z2837⟩,⟨⟨(R u70 Z677 70),Z4025,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1528 u96 96),Z2331,Z3246⟩,⟨⟨Z889,(R Z4122 u63 63),Z889,Z889⟩,Z1746,(R (R Z2461 u44 44) u64 64),Z3441⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3733,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1116 7),(R u7 Z1976 7),Z2692⟩,⟨⟨Z563,Z3926,Z563,Z563⟩,Z1415,Z2183,(R Z2884 u64 64)⟩,⟨⟨(R u71 Z723 71),(R Z4045 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1583 u91 91) u96 96),Z2359,(R Z3313 u96 96)⟩,⟨⟨Z937,Z4140,Z937,Z937⟩,Z1799,Z2486,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3589,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z996,Z4160,Z996,Z996⟩,Z1849,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z427,Z3782,Z427,Z427⟩,(R u32 Z1168 32),Z2028,(R u54 Z2754 54)⟩,⟨⟨Z612,Z3960,Z612,Z612⟩,(R (R Z1477 u89 89) u125 125),Z2264,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z792,Z4082,Z792,Z792⟩,(R u65 Z1679 65),Z2383,Z3352⟩⟩,⟨⟨⟨Z161,Z3635,Z161,Z161⟩,Z1037,Z1886,Z2648⟩,⟨⟨Z463,Z3835,Z463,Z463⟩,(R u57 Z1226 57),(R u57 Z2067 57),(R u54 Z2776 54)⟩,⟨⟨(R u6 Z648 6),Z4001,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1494 32),(R Z2301 u61 61),Z3158⟩,⟨⟨Z860,(R Z4110 u60 60),Z860,Z860⟩,Z1724,Z2422,Z3405⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3707,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1074 6),(R u70 Z1938 70),Z2680⟩,⟨⟨(R Z526 u91 91),Z3881,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1312,(R (R Z2143 u44 44) u58 58),Z2845⟩,⟨⟨(R u7 Z688 7),(R Z4029 u60 60),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1533 u96 96),Z2339,(R u123 Z3256 123)⟩,⟨⟨Z897,Z4126,Z897,Z897⟩,Z1754,Z2466,Z3469⟩⟩,⟨⟨⟨Z368,Z3741,Z368,Z368⟩,(R u7 Z1124 7),(R u71 Z1991 71),Z2696⟩,⟨⟨Z570,Z3932,Z570,Z570⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2194 u44 44) u59 59),Z2902⟩,⟨⟨(R u71 Z730 71),Z4051,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1590 32),Z2363,Z3317⟩,⟨⟨Z951,(R Z4144 u60 60),Z951,Z951⟩,(R Z1820 u44 44),(R u57 Z2496 57),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3613,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,(R Z4164 u63 63),Z1000,Z1000⟩,Z1857,Z2594⟩,⟨⟨Z437,Z3787,Z437,Z437⟩,(R u32 Z1181 32),Z2042,(R u54 Z2758 54)⟩,⟨⟨Z619,Z3970,Z619,Z619⟩,Z1481,Z2268,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z814,Z4086,Z814,Z814⟩,Z1696,Z2389,Z3372⟩⟩,⟨⟨⟨Z187,Z3652,Z187,Z187⟩,Z1045,Z1895,Z2654⟩,⟨⟨Z472,Z3841,Z472,Z472⟩,(R u57 Z1234 57),(R u57 Z2076 57),Z2812⟩,⟨⟨(R u70 Z661 70),(R Z4013 u63 63),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1500,Z2317,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z873,Z4114,Z873,Z873⟩,Z1731,Z2435,Z3415⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3713,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1089 70),(R u70 Z1949 70),Z2684⟩,⟨⟨(R Z548 u28 28),Z3912,(R Z548 u28 28),(R Z548 u28 28)⟩,(R (R Z1320 u89 89) u122 122),Z2161,Z2854⟩,⟨⟨(R u7 Z697 7),Z4034,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1537 32),Z2343,Z3292⟩,⟨⟨(R u27 Z903 27),Z4130,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1763,Z2472,Z3488⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3757,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1139 71),(R u71 Z1999 71),Z2700⟩,⟨⟨Z577,(R Z3937 u63 63),Z577,Z577⟩,Z1428,(R Z2218 u105 105),(R Z2906 u118 118)⟩,⟨⟨(R u32 Z745 32),Z4055,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2368,Z3321⟩,⟨⟨Z970,Z4148,Z970,Z970⟩,(R Z1824 u44 44),(R u57 Z2503 57),Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470634 ok2470634)
